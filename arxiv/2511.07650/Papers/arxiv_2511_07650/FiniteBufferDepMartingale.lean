module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mingrui Wang, Prakash Chakraborty, "Fluid
   Limits for Time-Varying Many-Server Loss Systems via Discontinuous Volterra Equations",
   arXiv:2511.07650v2, https://arxiv.org/abs/2511.07650v2. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Probability.Martingale.Basic
public import Papers.arxiv_2511_07650.FiniteBufferDepFiltr

import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.CDF
import Mathlib.Probability.ConditionalExpectation
import Mathlib.Probability.Independence.Integration

/-!
# Finite-Buffer Queue Discrete-Step Promotion Martingale

Proves that the compensated buffer-promotion departure residual `promMartProc` is a discrete-time
martingale with respect to the step observation filtration `fbDepFiltr`
(`arXiv:2511.07650v2`, Section 4.3, `\label{eq:cond-Vji}`):

- `fbUsedSteps_mono_le`: monotonicity of `fbUsedSteps` in the step counter.
- `fbRunSteps_congr_of_eq_on_used`: simulator state, `fbUsedSteps`, and `fbStepPromInfo` depend
  on `W : ℕ ⊕ ℕ → ℝ` only through keys in `fbUsedSteps`.
- `depObsMap_comp_of_le`, `fbDepFiltr_eq_comap`: tower composition of `depObsMap` and exact
  identification of `fbDepFiltr k` with a single `comap`.
- `fbDepStep_martingale`: `Martingale` property for `promMartProc` with respect to `fbDepFiltr`.

## Formalization notes

None.
-/

@[expose] public section

noncomputable section

open Filter Function MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal ProbabilityTheory

namespace Papers.arxiv_2511_07650

section StepCongruenceAndFiltration

private lemma depV0buf_eqM (W : ℕ ⊕ ℕ → ℝ) : depV0buf W = fun r ↦ W (.inl r) := rfl

private lemma depV_eqM (W : ℕ ⊕ ℕ → ℝ) : depV W = fun i ↦ W (.inr i) := rfl

private lemma depObsMap_eqM (cap buf : ℕ) (t : ℝ) (k : ℕ) (x : DepObsDom) :
    depObsMap cap buf t k x =
      let used := fbUsedSteps cap buf x.1.1 x.1.2.1 (depV0buf x.2) x.1.2.2 (depV x.2) false t k
      (x.1, fun j ↦ if j ∈ used then x.2 j else 0) := rfl

private lemma depObs_eqM {Ω : Type*} (cap buf : ℕ) (t : ℝ) (N0 : Ω → ℕ)
    (V0srv V0buf : ℕ → Ω → ℝ) (A : Ω → Measure ℝ) (V : ℕ → Ω → ℝ) (k : ℕ) (ω : Ω) :
    depObs cap buf t N0 V0srv V0buf A V k ω =
      depObsMap cap buf t k
        ((N0 ω, fun r ↦ V0srv r ω, A ω), combSvc (fun r ↦ V0buf r ω) (fun i ↦ V i ω)) := rfl

private lemma fbDepFiltr_seq_eqM {Ω : Type*} [mΩ : MeasurableSpace Ω] (cap buf : ℕ) (t : ℝ)
    (N0 : Ω → ℕ) (hN0 : Measurable N0) (V0srv V0buf : ℕ → Ω → ℝ)
    (hV0srv : ∀ r, Measurable (V0srv r)) (hV0buf : ∀ r, Measurable (V0buf r))
    (A : Ω → Measure ℝ) (hA : Measurable A) (V : ℕ → Ω → ℝ) (hV : ∀ i, Measurable (V i))
    (k : ℕ) :
    fbDepFiltr cap buf t N0 hN0 V0srv V0buf hV0srv hV0buf A hA V hV k =
      ⨆ m ≤ k, MeasurableSpace.comap (depObs cap buf t N0 V0srv V0buf A V m) inferInstance :=
  rfl

private lemma promMartSum_eqM (G : Measure ℝ) (t : ℝ) (l : List FBDepRec) :
    promMartSum G t l =
      ((l.filter (·.prom)).map
        (fun e ↦ (if e.time + e.promSvc ≤ t then (1 : ℝ) else 0) -
          (cdf G (t - e.time) : ℝ))).sum := rfl

private lemma promMartProc_eqM (cap buf : ℕ) (G : Measure ℝ) (t : ℝ) (N0 : ℕ)
    (V0srv V0buf : ℕ → ℝ) (μ : Measure ℝ) (V : ℕ → ℝ) (k : ℕ) :
    promMartProc cap buf G t N0 V0srv V0buf μ V k =
      promMartSum G t (fbRunSteps cap buf N0 V0srv V0buf μ V false t k).depLog := rfl

private lemma fbRunSteps_zero_eqM (cap buf N0 : ℕ) (V0srv V0buf : ℕ → ℝ) (μ : Measure ℝ)
    (V : ℕ → ℝ) (strict : Bool) (bound : ℝ) :
    fbRunSteps cap buf N0 V0srv V0buf μ V strict bound 0 = fbInitState cap N0 V0srv := rfl

private lemma fbUsedSteps_zero_eqM (cap buf N0 : ℕ) (V0srv V0buf : ℕ → ℝ) (μ : Measure ℝ)
    (V : ℕ → ℝ) (strict : Bool) (bound : ℝ) :
    fbUsedSteps cap buf N0 V0srv V0buf μ V strict bound 0 = ∅ := rfl

private lemma fbDoDeparture_nil_eqM (V0buf V : ℕ → ℝ) (st : FBState) (d : ℝ) (kind : ActiveKind)
    (rest : List (ℝ × ActiveKind)) (hw : st.waiting = []) :
    fbDoDeparture V0buf V st d kind rest =
      { st with
        active := rest
        initDep := st.initDep + if kind = .init then 1 else 0
        directDep := st.directDep + if kind = .direct then 1 else 0
        promDep := st.promDep + if kind = .promoted then 1 else 0
        depLog := ⟨d, kind, false, none, 0⟩ :: st.depLog } := by
  rcases st with ⟨a, w, na, idp, ddp, pdp, da, ba, bl, dl⟩
  simp only at hw; subst hw; rfl

private lemma fbDoDeparture_cons_eqM (V0buf V : ℕ → ℝ) (st : FBState) (d : ℝ) (kind : ActiveKind)
    (rest : List (ℝ × ActiveKind)) (c : BufCust) (cs : List BufCust) (hw : st.waiting = c :: cs) :
    fbDoDeparture V0buf V st d kind rest =
      { st with
        active := (d + custSvc V0buf V c, .promoted) :: rest
        waiting := cs
        initDep := st.initDep + if kind = .init then 1 else 0
        directDep := st.directDep + if kind = .direct then 1 else 0
        promDep := st.promDep + if kind = .promoted then 1 else 0
        depLog := ⟨d, kind, true, some c, custSvc V0buf V c⟩ :: st.depLog } := by
  rcases st with ⟨a, w, na, idp, ddp, pdp, da, ba, bl, dl⟩
  simp only at hw; subst hw; rfl

private lemma fbDoArrival_eqM (cap buf : ℕ) (V : ℕ → ℝ) (st : FBState) (ta : ℝ) :
    fbDoArrival cap buf V st ta =
      if st.active.length < cap then
        { st with
          active := (ta + V st.nextArr, .direct) :: st.active, nextArr := st.nextArr + 1,
          directAdm := (st.nextArr, ta) :: st.directAdm }
      else if st.waiting.length < buf then
        { st with
          waiting := st.waiting ++ [.arr st.nextArr], nextArr := st.nextArr + 1,
          bufAdm := (st.nextArr, ta) :: st.bufAdm }
      else
        { st with nextArr := st.nextArr + 1, blocked := (st.nextArr, ta) :: st.blocked } := rfl

private lemma fbRunSteps_succ_eqM (cap buf N0 : ℕ) (V0srv V0buf : ℕ → ℝ) (μ : Measure ℝ)
    (V : ℕ → ℝ) (strict : Bool) (bound : ℝ) (k : ℕ) :
    fbRunSteps cap buf N0 V0srv V0buf μ V strict bound (k + 1) =
      let st := fbRunSteps cap buf N0 V0srv V0buf μ V strict bound k
      let depOpt := extractMinEntry st.active
      let arrOpt := if countingJumpTime μ st.nextArr = ∞ then none
        else some (countingJumpTime μ st.nextArr).toReal
      match depOpt, arrOpt with
      | none, none => st
      | some (m, rest), none =>
        if fbCmp strict m.1 bound then fbDoDeparture V0buf V st m.1 m.2 rest else st
      | none, some ta =>
        if fbCmp strict ta bound then fbDoArrival cap buf V st ta else st
      | some (m, rest), some ta =>
        if m.1 < ta then
          if fbCmp strict m.1 bound then fbDoDeparture V0buf V st m.1 m.2 rest else st
        else
          if fbCmp strict ta bound then fbDoArrival cap buf V st ta else st := rfl

private lemma fbUsedSteps_succ_eqM (cap buf N0 : ℕ) (V0srv V0buf : ℕ → ℝ) (μ : Measure ℝ)
    (V : ℕ → ℝ) (strict : Bool) (bound : ℝ) (k : ℕ) :
    fbUsedSteps cap buf N0 V0srv V0buf μ V strict bound (k + 1) =
      let st := fbRunSteps cap buf N0 V0srv V0buf μ V strict bound k
      let used := fbUsedSteps cap buf N0 V0srv V0buf μ V strict bound k
      let depOpt := extractMinEntry st.active
      let arrOpt := if countingJumpTime μ st.nextArr = ∞ then none
        else some (countingJumpTime μ st.nextArr).toReal
      match depOpt, arrOpt with
      | none, none => used
      | some (m, _), none =>
        if fbCmp strict m.1 bound then
          match st.waiting with | [] => used | c :: _ => insert (custKey c) used
        else used
      | none, some ta =>
        if fbCmp strict ta bound then
          if st.active.length < cap then insert (Sum.inr st.nextArr) used else used
        else used
      | some (m, _), some ta =>
        if m.1 < ta then
          if fbCmp strict m.1 bound then
            match st.waiting with | [] => used | c :: _ => insert (custKey c) used
          else used
        else
          if fbCmp strict ta bound then
            if st.active.length < cap then insert (Sum.inr st.nextArr) used else used
          else used := rfl

private lemma fbStepPromInfo_eqM (cap buf N0 : ℕ) (V0srv V0buf : ℕ → ℝ) (μ : Measure ℝ)
    (V : ℕ → ℝ) (strict : Bool) (bound : ℝ) (k : ℕ) :
    fbStepPromInfo cap buf N0 V0srv V0buf μ V strict bound k =
      let st := fbRunSteps cap buf N0 V0srv V0buf μ V strict bound k
      let depOpt := extractMinEntry st.active
      let arrOpt := if countingJumpTime μ st.nextArr = ∞ then none
        else some (countingJumpTime μ st.nextArr).toReal
      match depOpt, arrOpt with
      | none, none => none
      | some (m, _), none =>
        if fbCmp strict m.1 bound then
          match st.waiting with | [] => none | c :: _ => some (m.1, custKey c)
        else none
      | none, some _ => none
      | some (m, _), some ta =>
        if m.1 < ta then
          if fbCmp strict m.1 bound then
            match st.waiting with | [] => none | c :: _ => some (m.1, custKey c)
          else none
        else none := rfl

/-- Monotonicity of `fbUsedSteps` in the step counter. -/
theorem fbUsedSteps_mono_le (cap buf N0 : ℕ) (V0srv V0buf : ℕ → ℝ) (μ : Measure ℝ) (V : ℕ → ℝ)
    (strict : Bool) (bound : ℝ) {m k : ℕ} (hmk : m ≤ k) :
    fbUsedSteps cap buf N0 V0srv V0buf μ V strict bound m ⊆
      fbUsedSteps cap buf N0 V0srv V0buf μ V strict bound k := by
  induction k, hmk using Nat.le_induction with
  | base => exact Subset.rfl
  | succ k _ ih =>
    exact ih.trans (fbUsedSteps_inv cap buf N0 V0srv V0buf μ V strict bound k).2.2.2.2

/-- `fbRunSteps`, `fbUsedSteps`, and `fbStepPromInfo` depend on `W : ℕ ⊕ ℕ → ℝ` only through keys
in `fbUsedSteps ... k`. -/
theorem fbRunSteps_congr_of_eq_on_used (cap buf N0 : ℕ) (V0srv : ℕ → ℝ) (μ : Measure ℝ)
    (strict : Bool) (bound : ℝ) (k : ℕ) {W W' : ℕ ⊕ ℕ → ℝ}
    (heq : ∀ j ∈ fbUsedSteps cap buf N0 V0srv (depV0buf W) μ (depV W) strict bound k,
      W' j = W j) :
    fbRunSteps cap buf N0 V0srv (depV0buf W') μ (depV W') strict bound k =
        fbRunSteps cap buf N0 V0srv (depV0buf W) μ (depV W) strict bound k ∧
      fbUsedSteps cap buf N0 V0srv (depV0buf W') μ (depV W') strict bound k =
        fbUsedSteps cap buf N0 V0srv (depV0buf W) μ (depV W) strict bound k ∧
      fbStepPromInfo cap buf N0 V0srv (depV0buf W') μ (depV W') strict bound k =
        fbStepPromInfo cap buf N0 V0srv (depV0buf W) μ (depV W) strict bound k := by
  have hmain :
      fbRunSteps cap buf N0 V0srv (depV0buf W') μ (depV W') strict bound k =
        fbRunSteps cap buf N0 V0srv (depV0buf W) μ (depV W) strict bound k ∧
      fbUsedSteps cap buf N0 V0srv (depV0buf W') μ (depV W') strict bound k =
        fbUsedSteps cap buf N0 V0srv (depV0buf W) μ (depV W) strict bound k := by
    induction k with
    | zero =>
      rw [fbRunSteps_zero_eqM, fbRunSteps_zero_eqM, fbUsedSteps_zero_eqM, fbUsedSteps_zero_eqM]
      exact ⟨rfl, rfl⟩
    | succ k ih =>
      have hsub := (fbUsedSteps_inv cap buf N0 V0srv (depV0buf W) μ (depV W) strict bound k).2.2.2.2
      obtain ⟨hst_k, hused_k⟩ := ih fun j hj ↦ heq j (hsub hj)
      have hdoDep (m : ℝ × ActiveKind) (rest : List (ℝ × ActiveKind))
          (hc : fbCmp strict m.1 bound = true)
          (hmem_c : ∀ c cs,
            (fbRunSteps cap buf N0 V0srv (depV0buf W) μ (depV W) strict bound k).waiting =
              c :: cs →
            custKey c ∈
              fbUsedSteps cap buf N0 V0srv (depV0buf W) μ (depV W) strict bound (k + 1)) :
          fbDoDeparture (depV0buf W') (depV W')
              (fbRunSteps cap buf N0 V0srv (depV0buf W) μ (depV W) strict bound k) m.1 m.2 rest =
            fbDoDeparture (depV0buf W) (depV W)
              (fbRunSteps cap buf N0 V0srv (depV0buf W) μ (depV W) strict bound k) m.1 m.2
              rest := by
        cases hw : (fbRunSteps cap buf N0 V0srv (depV0buf W) μ (depV W) strict bound k).waiting with
        | nil =>
          rw [fbDoDeparture_nil_eqM _ _ _ _ _ _ hw, fbDoDeparture_nil_eqM _ _ _ _ _ _ hw]
        | cons c cs =>
          rw [fbDoDeparture_cons_eqM _ _ _ _ _ _ c cs hw,
            fbDoDeparture_cons_eqM _ _ _ _ _ _ c cs hw]
          have hsvc : custSvc (depV0buf W') (depV W') c = custSvc (depV0buf W) (depV W) c := by
            rw [custSvc_eq_combSvc, custSvc_eq_combSvc, combSvc_depV0buf_depV,
              combSvc_depV0buf_depV]
            exact heq (custKey c) (hmem_c c cs hw)
          rw [hsvc]
      have hdoArr (ta : ℝ)
          (hmem_a :
            (fbRunSteps cap buf N0 V0srv (depV0buf W) μ (depV W) strict bound k).active.length <
              cap →
            Sum.inr (fbRunSteps cap buf N0 V0srv (depV0buf W) μ (depV W) strict bound k).nextArr ∈
              fbUsedSteps cap buf N0 V0srv (depV0buf W) μ (depV W) strict bound (k + 1)) :
          fbDoArrival cap buf (depV W')
              (fbRunSteps cap buf N0 V0srv (depV0buf W) μ (depV W) strict bound k) ta =
            fbDoArrival cap buf (depV W)
              (fbRunSteps cap buf N0 V0srv (depV0buf W) μ (depV W) strict bound k) ta := by
        rw [fbDoArrival_eqM, fbDoArrival_eqM]
        by_cases hcap :
            (fbRunSteps cap buf N0 V0srv (depV0buf W) μ (depV W) strict bound k).active.length <
              cap
        · simp only [hcap, ↓reduceIte]
          have hv : depV W'
              (fbRunSteps cap buf N0 V0srv (depV0buf W) μ (depV W) strict bound k).nextArr =
              depV W
                (fbRunSteps cap buf N0 V0srv (depV0buf W) μ (depV W) strict bound k).nextArr :=
            heq _ (hmem_a hcap)
          rw [hv]
        · simp only [hcap, ↓reduceIte]
      rw [fbRunSteps_succ_eqM, fbRunSteps_succ_eqM, fbUsedSteps_succ_eqM, fbUsedSteps_succ_eqM]
      dsimp only
      rw [hst_k, hused_k]
      set st := fbRunSteps cap buf N0 V0srv (depV0buf W) μ (depV W) strict bound k
      set used := fbUsedSteps cap buf N0 V0srv (depV0buf W) μ (depV W) strict bound k
      cases hd : extractMinEntry st.active with
      | none =>
        by_cases hinf : countingJumpTime μ st.nextArr = ∞
        · simp [hinf]
        · simp only [hinf, ↓reduceIte]
          by_cases hc : fbCmp strict (countingJumpTime μ st.nextArr).toReal bound = true
          · simp only [hc, ↓reduceIte, and_true]
            refine hdoArr _ fun hcap ↦ ?_
            rw [fbUsedSteps_succ_eqM]
            dsimp only
            rw [show fbRunSteps cap buf N0 V0srv (depV0buf W) μ (depV W) strict bound k = st from
              rfl]
            simp [hd, hinf, hc, hcap]
          · have hcf : fbCmp strict (countingJumpTime μ st.nextArr).toReal bound = false :=
              Bool.eq_false_iff.mpr hc
            simp [hcf]
      | some p =>
        rcases p with ⟨m, rest⟩
        by_cases hinf : countingJumpTime μ st.nextArr = ∞
        · simp only [hinf, ↓reduceIte]
          by_cases hc : fbCmp strict m.1 bound = true
          · simp only [hc, ↓reduceIte, and_true]
            refine hdoDep m rest hc fun c cs hw ↦ ?_
            rw [fbUsedSteps_succ_eqM]
            dsimp only
            rw [show fbRunSteps cap buf N0 V0srv (depV0buf W) μ (depV W) strict bound k = st from
              rfl]
            simp [hd, hinf, hc, hw]
          · have hcf : fbCmp strict m.1 bound = false := Bool.eq_false_iff.mpr hc
            simp [hcf]
        · simp only [hinf, ↓reduceIte]
          by_cases hlt : m.1 < (countingJumpTime μ st.nextArr).toReal
          · simp only [hlt, ↓reduceIte]
            by_cases hc : fbCmp strict m.1 bound = true
            · simp only [hc, ↓reduceIte, and_true]
              refine hdoDep m rest hc fun c cs hw ↦ ?_
              rw [fbUsedSteps_succ_eqM]
              dsimp only
              rw [show fbRunSteps cap buf N0 V0srv (depV0buf W) μ (depV W) strict bound k = st from
                rfl]
              simp [hd, hinf, hlt, hc, hw]
            · have hcf : fbCmp strict m.1 bound = false := Bool.eq_false_iff.mpr hc
              simp [hcf]
          · simp only [hlt, ↓reduceIte]
            by_cases hc : fbCmp strict (countingJumpTime μ st.nextArr).toReal bound = true
            · simp only [hc, ↓reduceIte, and_true]
              refine hdoArr _ fun hcap ↦ ?_
              rw [fbUsedSteps_succ_eqM]
              dsimp only
              rw [show fbRunSteps cap buf N0 V0srv (depV0buf W) μ (depV W) strict bound k = st from
                rfl]
              simp [hd, hinf, hlt, hc, hcap]
            · have hcf : fbCmp strict (countingJumpTime μ st.nextArr).toReal bound = false :=
                Bool.eq_false_iff.mpr hc
              simp [hcf]
  refine ⟨hmain.1, hmain.2, ?_⟩
  rw [fbStepPromInfo_eqM, fbStepPromInfo_eqM]
  dsimp only
  rw [hmain.1]

/-- Applying `depObsMap ... m` after `depObsMap ... k` for `m ≤ k` equals `depObsMap ... m`. -/
theorem depObsMap_comp_of_le (cap buf : ℕ) (t : ℝ) {m k : ℕ} (hmk : m ≤ k) (x : DepObsDom) :
    depObsMap cap buf t m (depObsMap cap buf t k x) = depObsMap cap buf t m x := by
  have hsub : fbUsedSteps cap buf x.1.1 x.1.2.1 (depV0buf x.2) x.1.2.2 (depV x.2) false t m ⊆
      fbUsedSteps cap buf x.1.1 x.1.2.1 (depV0buf x.2) x.1.2.2 (depV x.2) false t k :=
    fbUsedSteps_mono_le cap buf x.1.1 x.1.2.1 (depV0buf x.2) x.1.2.2 (depV x.2) false t hmk
  let y := depObsMap cap buf t k x
  have heq_m : ∀ j ∈ fbUsedSteps cap buf x.1.1 x.1.2.1 (depV0buf x.2) x.1.2.2 (depV x.2) false t m,
      y.2 j = x.2 j := fun j hj ↦ by
    dsimp only [y]
    rw [depObsMap_eqM]
    simp [hsub hj]
  have hused_eq :
      fbUsedSteps cap buf x.1.1 x.1.2.1 (depV0buf y.2) x.1.2.2 (depV y.2) false t m =
        fbUsedSteps cap buf x.1.1 x.1.2.1 (depV0buf x.2) x.1.2.2 (depV x.2) false t m :=
    (fbRunSteps_congr_of_eq_on_used cap buf x.1.1 x.1.2.1 x.1.2.2 false t m heq_m).2.1
  change depObsMap cap buf t m y = depObsMap cap buf t m x
  rw [depObsMap_eqM, depObsMap_eqM]
  change (x.1, fun j ↦
      if j ∈ fbUsedSteps cap buf x.1.1 x.1.2.1 (depV0buf y.2) x.1.2.2 (depV y.2) false t m then
        y.2 j else 0) =
    (x.1, fun j ↦
      if j ∈ fbUsedSteps cap buf x.1.1 x.1.2.1 (depV0buf x.2) x.1.2.2 (depV x.2) false t m then
        x.2 j else 0)
  rw [hused_eq]
  refine congrArg (Prod.mk x.1) (funext fun j ↦ ?_)
  by_cases hj :
      j ∈ fbUsedSteps cap buf x.1.1 x.1.2.1 (depV0buf x.2) x.1.2.2 (depV x.2) false t m
  · simp [hj, heq_m j hj]
  · simp [hj]

/-- `fbDepFiltr ... k` coincides with the single pullback `comap (depObs ... k)`. -/
theorem fbDepFiltr_eq_comap {Ω : Type*} [mΩ : MeasurableSpace Ω] (cap buf : ℕ) (t : ℝ)
    (N0 : Ω → ℕ) (hN0 : Measurable N0) (V0srv V0buf : ℕ → Ω → ℝ)
    (hV0srv : ∀ r, Measurable (V0srv r)) (hV0buf : ∀ r, Measurable (V0buf r))
    (A : Ω → Measure ℝ) (hA : Measurable A) (V : ℕ → Ω → ℝ) (hV : ∀ i, Measurable (V i))
    (k : ℕ) :
    fbDepFiltr cap buf t N0 hN0 V0srv V0buf hV0srv hV0buf A hA V hV k =
      MeasurableSpace.comap (depObs cap buf t N0 V0srv V0buf A V k) inferInstance := by
  rw [fbDepFiltr_seq_eqM]
  refine le_antisymm (iSup₂_le fun m hmk ↦ ?_) (le_iSup₂_of_le k le_rfl le_rfl)
  have hcomp : depObs cap buf t N0 V0srv V0buf A V m =
      depObsMap cap buf t m ∘ depObs cap buf t N0 V0srv V0buf A V k := by
    funext ω
    rw [Function.comp_apply, depObs_eqM, depObs_eqM, depObsMap_comp_of_le cap buf t hmk]
  rw [hcomp, ← MeasurableSpace.comap_comp]
  exact MeasurableSpace.comap_mono (measurable_depObsMap cap buf t m).comap_le

end StepCongruenceAndFiltration

section PromotionMartingale

private lemma promMartProc_step_diff (cap buf : ℕ) (G : Measure ℝ) (t : ℝ) (N0 : ℕ)
    (V0srv : ℕ → ℝ) (μ : Measure ℝ) (W : ℕ ⊕ ℕ → ℝ) (k : ℕ) :
    promMartProc cap buf G t N0 V0srv (depV0buf W) μ (depV W) (k + 1) -
      promMartProc cap buf G t N0 V0srv (depV0buf W) μ (depV W) k =
      match fbStepPromInfo cap buf N0 V0srv (depV0buf W) μ (depV W) false t k with
      | none => 0
      | some (d, j) => (if d + W j ≤ t then (1 : ℝ) else 0) - (cdf G (t - d) : ℝ) := by
  rcases fbUsedSteps_step_cases cap buf N0 V0srv (depV0buf W) μ (depV W) false t k with
    ⟨hst, _, hpi⟩ | ⟨m, rest, _, _, hst, _, hpi⟩ | ⟨ta, _, _, _, hst, _, hpi⟩
  · rw [promMartProc_eqM, promMartProc_eqM, hst, hpi, sub_self]
  · rw [hpi]
    set st := fbRunSteps cap buf N0 V0srv (depV0buf W) μ (depV W) false t k
    cases hw : st.waiting with
    | nil =>
      have hprom : ((fbRunSteps cap buf N0 V0srv (depV0buf W) μ (depV W) false t (k + 1)).depLog
          |>.filter (·.prom)) = st.depLog.filter (·.prom) := by
        rw [hst, fbDoDeparture_nil_eqM _ _ _ _ _ _ hw]; simp
      rw [promMartProc_eqM, promMartProc_eqM, promMartSum_eqM, promMartSum_eqM, hprom]
      dsimp only [st]
      ring
    | cons c cs =>
      have hprom : ((fbRunSteps cap buf N0 V0srv (depV0buf W) μ (depV W) false t (k + 1)).depLog
          |>.filter (·.prom)) =
          ⟨m.1, m.2, true, some c, custSvc (depV0buf W) (depV W) c⟩ ::
            st.depLog.filter (·.prom) := by
        rw [hst, fbDoDeparture_cons_eqM _ _ _ _ _ _ c cs hw]; simp
      have hsvc : custSvc (depV0buf W) (depV W) c = W (custKey c) := by
        rw [custSvc_eq_combSvc, combSvc_depV0buf_depV]
      rw [promMartProc_eqM, promMartProc_eqM, promMartSum_eqM, promMartSum_eqM, hprom,
        List.map_cons, List.sum_cons, hsvc]
      dsimp only [st]
      ring
  · have hprom : ((fbRunSteps cap buf N0 V0srv (depV0buf W) μ (depV W) false t (k + 1)).depLog
        |>.filter (·.prom)) =
        (fbRunSteps cap buf N0 V0srv (depV0buf W) μ (depV W) false t k).depLog.filter (·.prom) := by
      rw [hst, fbDoArrival_eqM]; split_ifs <;> rfl
    rw [promMartProc_eqM, promMartProc_eqM, promMartSum_eqM, promMartSum_eqM, hprom, hpi, sub_self]

/-- The discrete-step compensated promotion process `promMartProc` is a `fbDepFiltr`-martingale
(`\label{eq:cond-Vji}`). -/
theorem fbDepStep_martingale {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] (cap buf : ℕ) (G : Measure ℝ) [IsProbabilityMeasure G] (t : ℝ)
    {N0 : Ω → ℕ} (hN0_m : Measurable N0)
    {V0srv V0buf : ℕ → Ω → ℝ} (hV0srv_m : ∀ r, Measurable (V0srv r))
    (hV0buf_m : ∀ r, Measurable (V0buf r)) (hV0buf_ind : iIndepFun V0buf P)
    (hV0buf_law : ∀ r, HasLaw (V0buf r) G P)
    {A : Ω → Measure ℝ} (hA_m : Measurable A)
    {V : ℕ → Ω → ℝ} (hV_m : ∀ i, Measurable (V i)) (hV_ind : iIndepFun V P)
    (hV_law : ∀ i, HasLaw (V i) G P)
    (hInit_V0buf : IndepFun (fun ω ↦ (N0 ω, fun r ↦ V0srv r ω)) (fun ω r ↦ V0buf r ω) P)
    (hInitA : IndepFun (fun ω ↦ (N0 ω, fun r ↦ V0srv r ω, fun r ↦ V0buf r ω)) A P)
    (hInitA_V : IndepFun (fun ω ↦ ((N0 ω, fun r ↦ V0srv r ω, fun r ↦ V0buf r ω), A ω))
      (fun ω i ↦ V i ω) P) :
    let ℱ := fbDepFiltr cap buf t N0 hN0_m V0srv V0buf hV0srv_m hV0buf_m A hA_m V hV_m
    Martingale
      (fun k ω ↦ promMartProc cap buf G t (N0 ω) (fun r ↦ V0srv r ω) (fun r ↦ V0buf r ω)
        (A ω) (fun i ↦ V i ω) k) ℱ P := by
  intro ℱ
  let Base : Ω → ℕ × (ℕ → ℝ) × Measure ℝ := fun ω ↦ (N0 ω, fun r ↦ V0srv r ω, A ω)
  let W : (ℕ ⊕ ℕ) → Ω → ℝ := fun j ω ↦ combSvc (fun r ↦ V0buf r ω) (fun i ↦ V i ω) j
  have hBase_m : Measurable Base :=
    hN0_m.prodMk ((measurable_pi_iff.mpr hV0srv_m).prodMk hA_m)
  have hW_m (j : ℕ ⊕ ℕ) : Measurable (W j) := by
    cases j with | inl r => exact hV0buf_m r | inr i => exact hV_m i
  have hW_law (j : ℕ ⊕ ℕ) : HasLaw (W j) G P := by
    cases j with | inl r => exact hV0buf_law r | inr i => exact hV_law i
  obtain ⟨hBase_W, hW_indep⟩ := indep_combSvc_of_indep hN0_m hV0srv_m hV0buf_m hV0buf_ind
    hA_m hV_m hV_ind hInit_V0buf hInitA hInitA_V
  let M : ℕ → Ω → ℝ := fun k ω ↦
    promMartProc cap buf G t (N0 ω) (fun r ↦ V0srv r ω) (fun r ↦ V0buf r ω)
      (A ω) (fun i ↦ V i ω) k
  have hM_obs (k : ℕ) (ω : Ω) :
      M k ω = (fun x : DepObsDom ↦
        promMartSum G t
          (fbRunSteps cap buf x.1.1 x.1.2.1 (depV0buf x.2) x.1.2.2 (depV x.2) false t k).depLog)
        (depObs cap buf t N0 V0srv V0buf A V k ω) := by
    let x : DepObsDom := (Base ω, fun j ↦ W j ω)
    let y : DepObsDom := depObsMap cap buf t k x
    have heq_k : ∀ j ∈ fbUsedSteps cap buf x.1.1 x.1.2.1 (depV0buf x.2) x.1.2.2 (depV x.2)
        false t k, y.2 j = x.2 j := fun j hj ↦ by
      dsimp only [y]; rw [depObsMap_eqM]; simp [hj]
    have hst_eq :=
      (fbRunSteps_congr_of_eq_on_used cap buf x.1.1 x.1.2.1 x.1.2.2 false t k heq_k).1
    dsimp only [M]
    rw [promMartProc_eqM, depObs_eqM]
    change promMartSum G t
        (fbRunSteps cap buf x.1.1 x.1.2.1 (depV0buf x.2) x.1.2.2 (depV x.2) false t k).depLog =
      promMartSum G t
        (fbRunSteps cap buf y.1.1 y.1.2.1 (depV0buf y.2) y.1.2.2 (depV y.2) false t k).depLog
    have hy1 : y.1 = x.1 := rfl
    rw [hy1, hst_eq]
  have hM_adapt : StronglyAdapted ℱ M := fun k ↦ by
    have hm_comap : Measurable[MeasurableSpace.comap
        (depObs cap buf t N0 V0srv V0buf A V k) inferInstance] (M k) := by
      rw [funext (hM_obs k)]
      exact fun s hs ↦ ⟨_, (measurable_promMartDom cap buf G t k) hs, rfl⟩
    rw [← fbDepFiltr_eq_comap cap buf t N0 hN0_m V0srv V0buf hV0srv_m hV0buf_m A hA_m V hV_m k]
      at hm_comap
    exact hm_comap.stronglyMeasurable
  have hM_meas (k : ℕ) : Measurable (M k) := (hM_adapt k).measurable.mono (ℱ.le k) le_rfl
  let Δ : ℕ → Ω → ℝ := fun k ω ↦ M (k + 1) ω - M k ω
  have hΔ_bd (k : ℕ) (ω : Ω) : |Δ k ω| ≤ 1 := by
    dsimp only [Δ, M]
    have hv0 : (fun r ↦ V0buf r ω) = depV0buf (fun j ↦ W j ω) := rfl
    have hv1 : (fun i ↦ V i ω) = depV (fun j ↦ W j ω) := rfl
    rw [hv0, hv1, promMartProc_step_diff]
    cases fbStepPromInfo cap buf (N0 ω) (fun r ↦ V0srv r ω) (depV0buf fun j ↦ W j ω) (A ω)
        (depV fun j ↦ W j ω) false t k with
    | none => simp
    | some p =>
      rcases p with ⟨d, j⟩
      dsimp only
      have h1 : 0 ≤ (if d + W j ω ≤ t then (1 : ℝ) else 0) ∧
          (if d + W j ω ≤ t then (1 : ℝ) else 0) ≤ 1 := by split_ifs <;> norm_num
      have h2 : 0 ≤ (cdf G (t - d) : ℝ) ∧ (cdf G (t - d) : ℝ) ≤ 1 :=
        ⟨cdf_nonneg G _, cdf_le_one G _⟩
      rw [abs_le]
      exact ⟨by linarith, by linarith⟩
  have hΔ_int (k : ℕ) : Integrable (Δ k) P :=
    Integrable.of_bound ((hM_meas (k + 1)).sub (hM_meas k)).aestronglyMeasurable 1
      (ae_of_all _ fun ω ↦ by rw [Real.norm_eq_abs]; exact hΔ_bd k ω)
  have hM_int (k : ℕ) : Integrable (M k) P := by
    induction k with
    | zero =>
      have h0 : ∀ ω, M 0 ω = 0 := fun ω ↦ by
        dsimp only [M]
        rw [promMartProc_eqM, fbRunSteps_zero_eqM, promMartSum_eqM]
        rfl
      simp [funext h0]
    | succ k ih =>
      have hadd : M (k + 1) = fun ω ↦ M k ω + Δ k ω := funext fun ω ↦ by dsimp [Δ]; ring
      rw [hadd]
      exact ih.add (hΔ_int k)
  have hstep_zero (k : ℕ) : P[Δ k | ℱ k] =ᵐ[P] 0 := by
    refine (ae_eq_condExp_of_forall_setIntegral_eq (ℱ.le k) (hΔ_int k)
      (fun _ _ _ ↦ integrableOn_zero) (fun B hB _ ↦ ?_)
      stronglyMeasurable_zero.aestronglyMeasurable).symm
    simp only [integral_zero]
    rw [fbDepFiltr_eq_comap] at hB
    rcases hB with ⟨B_dom, hB_dom, rfl⟩
    let obs_k : Ω → DepObsDom := depObs cap buf t N0 V0srv V0buf A V k
    have hobs_m : Measurable obs_k :=
      (measurable_depObsMap cap buf t k).comp
        (hBase_m.prodMk (measurable_pi_iff.mpr hW_m))
    let usedDom : DepObsDom → Finset (ℕ ⊕ ℕ) := fun x ↦
      fbUsedSteps cap buf x.1.1 x.1.2.1 (depV0buf x.2) x.1.2.2 (depV x.2) false t k
    let keyDom : DepObsDom → Option (ℕ ⊕ ℕ) := fun x ↦
      (fbStepPromInfo cap buf x.1.1 x.1.2.1 (depV0buf x.2) x.1.2.2 (depV x.2) false t k).map
        Prod.snd
    let timeDom : DepObsDom → ℝ := fun x ↦
      match fbStepPromInfo cap buf x.1.1 x.1.2.1 (depV0buf x.2) x.1.2.2 (depV x.2) false t k with
      | none => 0
      | some (d, _) => d
    have husedDom_m : Measurable usedDom := measurable_fbUsedStepsDom cap buf t k
    obtain ⟨hkeyDom_m, htimeDom_m⟩ := measurable_fbStepPromInfoDom cap buf t k
    let cellDom (p : Finset (ℕ ⊕ ℕ) × Option (ℕ ⊕ ℕ)) : Set DepObsDom :=
      B_dom ∩ {x | usedDom x = p.1} ∩ {x | keyDom x = p.2}
    let cell (p : Finset (ℕ ⊕ ℕ) × Option (ℕ ⊕ ℕ)) : Set Ω := obs_k ⁻¹' cellDom p
    have hcellDom_m (p : Finset (ℕ ⊕ ℕ) × Option (ℕ ⊕ ℕ)) : MeasurableSet (cellDom p) :=
      (hB_dom.inter (husedDom_m (measurableSet_singleton p.1))).inter (hkeyDom_m p.2)
    have hcell_m (p : Finset (ℕ ⊕ ℕ) × Option (ℕ ⊕ ℕ)) : MeasurableSet (cell p) :=
      hobs_m (hcellDom_m p)
    have hcell_disj : Pairwise (Disjoint on cell) := fun p₁ p₂ hne ↦
      disjoint_left.mpr fun ω h1 h2 ↦ hne (Prod.ext (h1.1.2.symm.trans h2.1.2)
        (h1.2.symm.trans h2.2))
    have hunion : obs_k ⁻¹' B_dom = ⋃ p : Finset (ℕ ⊕ ℕ) × Option (ℕ ⊕ ℕ), cell p := by
      ext ω
      simp only [mem_preimage, mem_iUnion, cell, cellDom, mem_inter_iff, mem_ofPred_eq]
      exact ⟨fun h ↦ ⟨(usedDom (obs_k ω), keyDom (obs_k ω)), ⟨h, rfl⟩, rfl⟩,
        fun ⟨_, ⟨h, _⟩, _⟩ ↦ h⟩
    rw [show depObs cap buf t N0 V0srv V0buf A V k = obs_k from rfl, hunion,
      integral_iUnion hcell_m hcell_disj (hΔ_int k).integrableOn]
    suffices hcell_zero : ∀ p : Finset (ℕ ⊕ ℕ) × Option (ℕ ⊕ ℕ),
        ∫ ω in cell p, Δ k ω ∂P = 0 by
      simp_rw [hcell_zero, tsum_zero]
    rintro ⟨U, opt⟩
    have hraw_obs (ω : Ω) :
        usedDom (obs_k ω) =
          fbUsedSteps cap buf (N0 ω) (fun r ↦ V0srv r ω) (depV0buf fun j ↦ W j ω) (A ω)
            (depV fun j ↦ W j ω) false t k ∧
        fbStepPromInfo cap buf (obs_k ω).1.1 (obs_k ω).1.2.1 (depV0buf (obs_k ω).2)
            (obs_k ω).1.2.2 (depV (obs_k ω).2) false t k =
          fbStepPromInfo cap buf (N0 ω) (fun r ↦ V0srv r ω) (depV0buf fun j ↦ W j ω) (A ω)
            (depV fun j ↦ W j ω) false t k := by
      let x : DepObsDom := (Base ω, fun j ↦ W j ω)
      let y : DepObsDom := depObsMap cap buf t k x
      have heq_k : ∀ j ∈ fbUsedSteps cap buf x.1.1 x.1.2.1 (depV0buf x.2) x.1.2.2 (depV x.2)
          false t k, y.2 j = x.2 j := fun j hj ↦ by
        dsimp only [y]; rw [depObsMap_eqM]; simp [hj]
      have hc := fbRunSteps_congr_of_eq_on_used cap buf x.1.1 x.1.2.1 x.1.2.2 false t k heq_k
      have hy_eq : obs_k ω = y := rfl
      have hy1 : y.1 = x.1 := rfl
      refine ⟨?_, ?_⟩
      · dsimp only [usedDom]; rw [hy_eq, hy1]; exact hc.2.1
      · rw [hy_eq, hy1]; exact hc.2.2
    cases opt with
    | none =>
      have hzero_on : ∀ ω ∈ cell (U, none), Δ k ω = 0 := fun ω hω ↦ by
        have hk_none : keyDom (obs_k ω) = none := hω.2
        dsimp only [keyDom] at hk_none
        rw [(hraw_obs ω).2] at hk_none
        dsimp only [Δ, M]
        have hv0 : (fun r ↦ V0buf r ω) = depV0buf (fun j ↦ W j ω) := rfl
        have hv1 : (fun i ↦ V i ω) = depV (fun j ↦ W j ω) := rfl
        rw [hv0, hv1, promMartProc_step_diff]
        cases hpi : fbStepPromInfo cap buf (N0 ω) (fun r ↦ V0srv r ω)
            (depV0buf fun j ↦ W j ω) (A ω) (depV fun j ↦ W j ω) false t k with
        | none => rfl
        | some p => rw [hpi] at hk_none; simp at hk_none
      rw [setIntegral_congr_fun (hcell_m (U, none)) hzero_on, integral_zero]
    | some j =>
      by_cases hjU : j ∈ U
      · have hempty : cell (U, some j) = ∅ := by
          ext ω
          simp only [mem_empty_iff_false, iff_false]
          intro hω
          have hu_eq : usedDom (obs_k ω) = U := hω.1.2
          have hk_eq : keyDom (obs_k ω) = some j := hω.2
          rw [(hraw_obs ω).1] at hu_eq
          dsimp only [keyDom] at hk_eq
          rw [(hraw_obs ω).2] at hk_eq
          have hdisj_w := (fbUsedSteps_inv cap buf (N0 ω) (fun r ↦ V0srv r ω)
            (depV0buf fun j' ↦ W j' ω) (A ω) (depV fun j' ↦ W j' ω) false t k).2.1
          rcases fbUsedSteps_step_cases cap buf (N0 ω) (fun r ↦ V0srv r ω)
              (depV0buf fun j' ↦ W j' ω) (A ω) (depV fun j' ↦ W j' ω) false t k with
            ⟨_, _, hpi⟩ | ⟨m, rest, _, _, _, _, hpi⟩ | ⟨_, _, _, _, _, _, hpi⟩
          · rw [hpi] at hk_eq; simp at hk_eq
          · rw [hpi] at hk_eq
            cases hw : (fbRunSteps cap buf (N0 ω) (fun r ↦ V0srv r ω)
                (depV0buf fun j' ↦ W j' ω) (A ω) (depV fun j' ↦ W j' ω) false t k).waiting with
            | nil => rw [hw] at hk_eq; simp at hk_eq
            | cons c cs =>
              rw [hw] at hk_eq
              simp only [Option.map_some, Option.some.injEq] at hk_eq
              subst hk_eq
              exact hdisj_w c (hw ▸ List.mem_cons_self ..) (hu_eq ▸ hjU)
          · rw [hpi] at hk_eq; simp at hk_eq
        rw [hempty, Measure.restrict_empty, integral_zero_measure]
      · let maskU : Ω → DepObsDom := fun ω ↦ (Base ω, fun u ↦ if u ∈ U then W u ω else 0)
        have hmaskU_m : Measurable maskU :=
          hBase_m.prodMk (measurable_pi_iff.mpr fun u ↦
            (hW_m u).ite (by simp) measurable_const)
        have hindep_U : IndepFun maskU (W j) P := by
          have hU_m : Measurable[mΩ] (fun ω (u : U) ↦ W u.1 ω) :=
            (@measurable_pi_iff Ω U (fun _ ↦ ℝ) mΩ _ _).mpr fun u ↦ hW_m u.1
          have hsigB_le : MeasurableSpace.comap Base inferInstance ≤ mΩ := hBase_m.comap_le
          have hsigU_le : MeasurableSpace.comap (fun ω (u : U) ↦ W u.1 ω) inferInstance ≤ mΩ :=
            hU_m.comap_le
          have hsigJ_le : MeasurableSpace.comap (W j) inferInstance ≤ mΩ := (hW_m j).comap_le
          have hUJ_ind :
              Indep (MeasurableSpace.comap (fun ω (u : U) ↦ W u.1 ω) inferInstance)
                (MeasurableSpace.comap (W j) inferInstance) P := by
            have hdisj : Disjoint U ({j} : Finset (ℕ ⊕ ℕ)) :=
              Finset.disjoint_singleton_right.mpr hjU
            have hind_fn := hW_indep.indepFun_finset U {j} hdisj hW_m
            have hj_eq : MeasurableSpace.comap (W j) inferInstance = MeasurableSpace.comap
                (fun ω (u : ({j} : Finset (ℕ ⊕ ℕ))) ↦ W u.1 ω) inferInstance := by
              refine le_antisymm ?_ ?_
              · rw [show W j = (fun f : ({j} : Finset (ℕ ⊕ ℕ)) → ℝ ↦ f ⟨j, by simp⟩) ∘
                    (fun ω (u : ({j} : Finset (ℕ ⊕ ℕ))) ↦ W u.1 ω) from rfl,
                  ← MeasurableSpace.comap_comp]
                exact MeasurableSpace.comap_mono (measurable_pi_apply _).comap_le
              · rw [show (fun ω (u : ({j} : Finset (ℕ ⊕ ℕ))) ↦ W u.1 ω) =
                    (fun v : ℝ ↦ fun _ : ({j} : Finset (ℕ ⊕ ℕ)) ↦ v) ∘ W j by
                      ext ω ⟨u, hu⟩; simp only [Finset.mem_singleton] at hu; subst hu; rfl,
                  ← MeasurableSpace.comap_comp]
                exact MeasurableSpace.comap_mono
                  (measurable_pi_iff.mpr fun _ ↦ measurable_id).comap_le
            rw [hj_eq]
            exact hind_fn
          have hB_UJ :
              Indep (MeasurableSpace.comap Base inferInstance)
                (MeasurableSpace.comap (fun ω (u : U) ↦ W u.1 ω) inferInstance ⊔
                  MeasurableSpace.comap (W j) inferInstance) P := by
            refine indep_of_indep_of_le hBase_W le_rfl (sup_le ?_ ?_)
            · rw [show (fun ω (u : U) ↦ W u.1 ω) =
                  (fun f : ℕ ⊕ ℕ → ℝ ↦ fun u : U ↦ f u.1) ∘ (fun ω u ↦ W u ω) from rfl,
                ← MeasurableSpace.comap_comp]
              exact MeasurableSpace.comap_mono
                (measurable_pi_iff.mpr fun u ↦ measurable_pi_apply u.1).comap_le
            · rw [show W j = (fun f : ℕ ⊕ ℕ → ℝ ↦ f j) ∘ (fun ω u ↦ W u ω) from rfl,
                ← MeasurableSpace.comap_comp]
              exact MeasurableSpace.comap_mono (measurable_pi_apply j).comap_le
          have hBU_J :
              Indep (MeasurableSpace.comap Base inferInstance ⊔
                MeasurableSpace.comap (fun ω (u : U) ↦ W u.1 ω) inferInstance)
                (MeasurableSpace.comap (W j) inferInstance) P := by
            have h := indep_sup_sup_of_indep hsigB_le bot_le hsigU_le hsigJ_le
              (by rwa [sup_bot_eq]) (indep_bot_right _) hUJ_ind
            rwa [bot_sup_eq] at h
          refine indep_of_indep_of_le hBU_J ?_ le_rfl
          let φ : (ℕ × (ℕ → ℝ) × Measure ℝ) × (U → ℝ) → DepObsDom := fun p ↦
            (p.1, fun u ↦ if hu : u ∈ U then p.2 ⟨u, hu⟩ else 0)
          have hφ_m : Measurable φ := by
            refine measurable_fst.prodMk (measurable_pi_iff.mpr fun u ↦ ?_)
            by_cases hu : u ∈ U
            · simp only [hu, ↓reduceDIte]
              exact (measurable_pi_apply (⟨u, hu⟩ : U)).comp measurable_snd
            · simp only [hu, ↓reduceDIte]; exact measurable_const
          have hmask_eq : maskU = φ ∘ fun ω ↦ (Base ω, fun u : U ↦ W u.1 ω) := by
            funext ω
            refine congrArg (Prod.mk (Base ω)) (funext fun u ↦ ?_)
            dsimp only [Function.comp_apply, maskU, φ]
            by_cases hu : u ∈ U
            · simp only [hu, ↓reduceIte, ↓reduceDIte]
            · simp only [hu, ↓reduceIte, ↓reduceDIte]
          rw [hmask_eq, ← MeasurableSpace.comap_comp]
          exact (MeasurableSpace.comap_mono hφ_m.comap_le).trans
            (le_of_eq (MeasurableSpace.comap_prodMk Base fun ω (u : U) ↦ W u.1 ω))
        let E : Set DepObsDom := cellDom (U, some j)
        have hE_m : MeasurableSet E := hcellDom_m (U, some j)
        have hcell_eq : cell (U, some j) = maskU ⁻¹' E := by
          ext ω
          simp only [cell, cellDom, E, mem_preimage, mem_inter_iff, mem_ofPred_eq]
          constructor
          · rintro ⟨⟨hBω, hu_eq⟩, hk_eq⟩
            have hmask_obs : obs_k ω = maskU ω := by
              have hu_raw : fbUsedSteps cap buf (N0 ω) (fun r ↦ V0srv r ω)
                  (depV0buf fun u ↦ W u ω) (A ω) (depV fun u ↦ W u ω) false t k = U := by
                rw [← (hraw_obs ω).1, hu_eq]
              dsimp only [obs_k, maskU]
              rw [depObs_eqM, depObsMap_eqM]
              dsimp only
              rw [hu_raw]
            rw [← hmask_obs]
            exact ⟨⟨hBω, hu_eq⟩, hk_eq⟩
          · rintro ⟨⟨hBω, hu_mask⟩, hk_mask⟩
            have heq_on : ∀ u ∈ fbUsedSteps cap buf (maskU ω).1.1 (maskU ω).1.2.1
                (depV0buf (maskU ω).2) (maskU ω).1.2.2 (depV (maskU ω).2) false t k,
                W u ω = (maskU ω).2 u := fun u hu ↦ by
              have huU : u ∈ U := by
                have h1 : usedDom (maskU ω) = U := hu_mask
                exact h1 ▸ hu
              dsimp only [maskU]
              simp [huU]
            have hc := fbRunSteps_congr_of_eq_on_used cap buf (maskU ω).1.1 (maskU ω).1.2.1
              (maskU ω).1.2.2 false t k heq_on
            have hu_raw : fbUsedSteps cap buf (N0 ω) (fun r ↦ V0srv r ω)
                (depV0buf fun u ↦ W u ω) (A ω) (depV fun u ↦ W u ω) false t k = U :=
              hc.2.1.trans hu_mask
            have hmask_obs : obs_k ω = maskU ω := by
              dsimp only [obs_k, maskU]
              rw [depObs_eqM, depObsMap_eqM]
              dsimp only
              rw [hu_raw]
            rw [hmask_obs]
            exact ⟨⟨hBω, hu_mask⟩, hk_mask⟩
        let ψ : DepObsDom × ℝ → ℝ := fun p ↦
          E.indicator (fun _ ↦ (1 : ℝ)) p.1 *
            ((if timeDom p.1 + p.2 ≤ t then (1 : ℝ) else 0) - (cdf G (t - timeDom p.1) : ℝ))
        have hψ_m : Measurable ψ := by
          have h1 : Measurable fun p : DepObsDom × ℝ ↦ E.indicator (fun _ ↦ (1 : ℝ)) p.1 :=
            (measurable_const.indicator hE_m).comp measurable_fst
          have h2 : MeasurableSet {p : DepObsDom × ℝ | timeDom p.1 + p.2 ≤ t} :=
            measurableSet_le ((htimeDom_m.comp measurable_fst).add measurable_snd)
              measurable_const
          have h3 : Measurable fun p : DepObsDom × ℝ ↦ (cdf G (t - timeDom p.1) : ℝ) :=
            (cdf G).mono.measurable.comp (measurable_const.sub (htimeDom_m.comp measurable_fst))
          exact h1.mul ((measurable_const.ite h2 measurable_const).sub h3)
        have hψ_bd (p : DepObsDom × ℝ) : ‖ψ p‖ ≤ 1 := by
          dsimp only [ψ]
          rw [Real.norm_eq_abs, abs_mul]
          by_cases hp : p.1 ∈ E
          · rw [indicator_of_mem hp, abs_one, one_mul]
            have h1 : 0 ≤ (if timeDom p.1 + p.2 ≤ t then (1 : ℝ) else 0) ∧
                (if timeDom p.1 + p.2 ≤ t then (1 : ℝ) else 0) ≤ 1 := by split_ifs <;> norm_num
            have h2 : 0 ≤ (cdf G (t - timeDom p.1) : ℝ) ∧ (cdf G (t - timeDom p.1) : ℝ) ≤ 1 :=
              ⟨cdf_nonneg G _, cdf_le_one G _⟩
            rw [abs_le]
            exact ⟨by linarith, by linarith⟩
          · rw [indicator_of_notMem hp, abs_zero, zero_mul]
            exact zero_le_one
        have hint_eq (ω : Ω) :
            (cell (U, some j)).indicator (Δ k) ω = ψ (maskU ω, W j ω) := by
          rw [hcell_eq]
          by_cases hω : ω ∈ maskU ⁻¹' E
          · have hEω : maskU ω ∈ E := hω
            have hcell_ω : ω ∈ cell (U, some j) := hcell_eq ▸ hω
            have hobs_mask : obs_k ω = maskU ω := by
              have hu_raw : fbUsedSteps cap buf (N0 ω) (fun r ↦ V0srv r ω)
                  (depV0buf fun u ↦ W u ω) (A ω) (depV fun u ↦ W u ω) false t k = U := by
                rw [← (hraw_obs ω).1, hcell_ω.1.2]
              dsimp only [obs_k, maskU]
              rw [depObs_eqM, depObsMap_eqM]
              dsimp only
              rw [hu_raw]
            have hk_eq : keyDom (obs_k ω) = some j := hcell_ω.2
            dsimp only [keyDom] at hk_eq
            rw [(hraw_obs ω).2] at hk_eq
            dsimp only [ψ]
            rw [indicator_of_mem hω, indicator_of_mem hEω, one_mul]
            dsimp only [Δ, M]
            have hv0 : (fun r ↦ V0buf r ω) = depV0buf (fun u ↦ W u ω) := rfl
            have hv1 : (fun i ↦ V i ω) = depV (fun u ↦ W u ω) := rfl
            rw [hv0, hv1, promMartProc_step_diff]
            cases hpi : fbStepPromInfo cap buf (N0 ω) (fun r ↦ V0srv r ω)
                (depV0buf fun u ↦ W u ω) (A ω) (depV fun u ↦ W u ω) false t k with
            | none => rw [hpi] at hk_eq; simp at hk_eq
            | some q =>
              rcases q with ⟨d, j'⟩
              rw [hpi] at hk_eq
              simp only [Option.map_some, Option.some.injEq] at hk_eq
              subst hk_eq
              have htd : timeDom (maskU ω) = d := by
                rw [← hobs_mask]
                dsimp only [timeDom]
                rw [(hraw_obs ω).2, hpi]
              rw [htd]
          · have hnotE : maskU ω ∉ E := hω
            dsimp only [ψ]
            rw [indicator_of_notMem hω, indicator_of_notMem hnotE, zero_mul]
        have hmap_prod :
            P.map (fun ω ↦ (maskU ω, W j ω)) = (P.map maskU).prod G := by
          rw [(indepFun_iff_map_prod_eq_prod_map_map hmaskU_m.aemeasurable
              (hW_m j).aemeasurable).mp hindep_U, (hW_law j).map_eq]
        have : IsProbabilityMeasure (P.map maskU) :=
          (Measure.isProbabilityMeasure_map_iff hmaskU_m.aemeasurable).mpr inferInstance
        have hψ_int : Integrable ψ ((P.map maskU).prod G) :=
          Integrable.of_bound hψ_m.aestronglyMeasurable 1 (ae_of_all _ hψ_bd)
        have hinner (x : DepObsDom) : ∫ v, ψ (x, v) ∂G = 0 := by
          dsimp only [ψ]
          rw [integral_const_mul]
          have h1 : Integrable (fun v : ℝ ↦ if timeDom x + v ≤ t then (1 : ℝ) else 0) G := by
            have hset : (fun v : ℝ ↦ if timeDom x + v ≤ t then (1 : ℝ) else 0) =
                (Iic (t - timeDom x)).indicator (fun _ ↦ (1 : ℝ)) := by
              ext v
              by_cases hv : timeDom x + v ≤ t
              · have hv' : v ≤ t - timeDom x := by linarith
                simp [hv, hv']
              · have hv' : ¬ v ≤ t - timeDom x := by linarith
                simp [hv, hv']
            rw [hset]
            exact integrable_indicator_iff measurableSet_Iic |>.mpr integrableOn_const
          rw [integral_sub h1 (integrable_const _)]
          have hint_ind : (∫ v : ℝ, (if timeDom x + v ≤ t then (1 : ℝ) else 0) ∂G) =
              G.real (Iic (t - timeDom x)) := by
            have hset : (fun v : ℝ ↦ if timeDom x + v ≤ t then (1 : ℝ) else 0) =
                (Iic (t - timeDom x)).indicator (fun _ ↦ (1 : ℝ)) := by
              ext v
              by_cases hv : timeDom x + v ≤ t
              · have hv' : v ≤ t - timeDom x := by linarith
                simp [hv, hv']
              · have hv' : ¬ v ≤ t - timeDom x := by linarith
                simp [hv, hv']
            rw [hset, integral_indicator measurableSet_Iic, setIntegral_const, smul_eq_mul,
              mul_one]
          rw [hint_ind, integral_const, probReal_univ, smul_eq_mul, one_mul,
            ProbabilityTheory.cdf_eq_real, sub_self, mul_zero]
        calc ∫ ω in cell (U, some j), Δ k ω ∂P
            = ∫ ω, (cell (U, some j)).indicator (Δ k) ω ∂P :=
                (integral_indicator (hcell_m (U, some j))).symm
          _ = ∫ ω, ψ (maskU ω, W j ω) ∂P := by simp_rw [hint_eq]
          _ = ∫ p, ψ p ∂(P.map fun ω ↦ (maskU ω, W j ω)) :=
                (integral_map (hmaskU_m.prodMk (hW_m j)).aemeasurable
                  hψ_m.aestronglyMeasurable).symm
          _ = ∫ p, ψ p ∂((P.map maskU).prod G) := by rw [hmap_prod]
          _ = ∫ x, (∫ v, ψ (x, v) ∂G) ∂(P.map maskU) := integral_prod ψ hψ_int
          _ = 0 := by simp_rw [hinner]; simp
  change Martingale M ℱ P
  refine ⟨hM_adapt, fun a b hab ↦ ?_⟩
  induction b, hab using Nat.le_induction with
  | base => exact (condExp_of_stronglyMeasurable (ℱ.le a) (hM_adapt a) (hM_int a)).eventuallyEq
  | succ b hab' ih =>
    have hM_succ : M (b + 1) = M b + Δ b := funext fun ω ↦ by dsimp [Δ]; ring
    rw [hM_succ]
    refine (condExp_add (hM_int b) (hΔ_int b) (ℱ a)).trans ?_
    have hcond_step : P[Δ b | ℱ a] =ᵐ[P] 0 := by
      have htower :=
        (condExp_condExp_of_le (ℱ.mono hab') (ℱ.le b) (μ := P) (f := Δ b)).symm
      have hzero : P[P[Δ b | ℱ b] | ℱ a] =ᵐ[P] P[(0 : Ω → ℝ) | ℱ a] :=
        condExp_congr_ae (hstep_zero b)
      exact htower.trans (hzero.trans (by rw [condExp_zero]))
    filter_upwards [ih, hcond_step] with ω h1 h2
    simp only [Pi.add_apply, Pi.zero_apply] at h1 h2 ⊢
    linarith

end PromotionMartingale

end Papers.arxiv_2511_07650
