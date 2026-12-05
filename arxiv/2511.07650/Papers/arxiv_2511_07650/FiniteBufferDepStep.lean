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

public import Papers.arxiv_2511_07650.FiniteBufferDecomposition
public import Papers.arxiv_2511_07650.FiniteBufferQueue
public import TauCeti.Probability.Cdf

import Papers.arxiv_2511_07650.DensityLaws
import Papers.arxiv_2511_07650.MarkedCountingHelpers

/-!
# Finite-Buffer Queue Discrete-Step Promotion Invariants and Quadratic Variation

Constructs the unread-service key tracker `fbUsedSteps`, the compensated buffer-promotion
residual `promMartProc`, and the single-step promotion event `fbStepPromInfo` for the
discrete-event FIFO finite-buffer simulator (`arXiv:2511.07650v2`, Section 4.3):

- `indep_combSvc_of_indep`: combines independence of `(V0buf, V)` with baseline independence
  into joint independence of `combSvc V0buf V` on `ℕ ⊕ ℕ`.
- `fbUsedSteps_inv`: waiting buffer customers have duplicate-free keys disjoint from
  `fbUsedSteps`.
- `fbDepStep_quadVar_le_and_terminal`: pathwise quadratic-variation bound
  `∑ (Δ M_k)^2 ≤ N0 + ⌊μ.real (Ioc 0 t)⌋₊` and terminal identification at `K ≥ fbFuel N0 μ t`.

## Formalization notes

None.
-/

@[expose] public section

noncomputable section

open Filter Function MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal ProbabilityTheory Topology

namespace Papers.arxiv_2511_07650

section StepInvariantsAndDefinitions

/-- Map a waiting customer identifier to the disjoint sum `ℕ ⊕ ℕ` indexing `(V0buf, V)`. -/
def custKey : BufCust → ℕ ⊕ ℕ
  | .init r => Sum.inl r
  | .arr i => Sum.inr i

theorem custKey_injective : Function.Injective custKey := by
  intro a b h
  cases a <;> cases b <;> simp_all [custKey]

/-- Combined service-time lookup on `ℕ ⊕ ℕ`. -/
def combSvc (V0buf V : ℕ → ℝ) : ℕ ⊕ ℕ → ℝ
  | Sum.inl r => V0buf r
  | Sum.inr i => V i

theorem custSvc_eq_combSvc (V0buf V : ℕ → ℝ) (c : BufCust) :
    custSvc V0buf V c = combSvc V0buf V (custKey c) := by
  cases c <;> rfl

/-- Combine independence of initial buffer service times `V0buf` and post-arrival service times
`V` with baseline independence into joint independence of `combSvc V0buf V`. -/
theorem indep_combSvc_of_indep {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {N0 : Ω → ℕ} (hN0_meas : Measurable N0)
    {V0srv V0buf : ℕ → Ω → ℝ} (hV0srv_meas : ∀ r, Measurable (V0srv r))
    (hV0buf_meas : ∀ r, Measurable (V0buf r)) (hV0buf_indep : iIndepFun V0buf P)
    {A : Ω → Measure ℝ} (hA_meas : Measurable A)
    {V : ℕ → Ω → ℝ} (hV_meas : ∀ i, Measurable (V i)) (hV_indep : iIndepFun V P)
    (hInit_V0buf : IndepFun (fun ω ↦ (N0 ω, fun r ↦ V0srv r ω)) (fun ω r ↦ V0buf r ω) P)
    (hInitA : IndepFun (fun ω ↦ (N0 ω, fun r ↦ V0srv r ω, fun r ↦ V0buf r ω)) A P)
    (hInitA_V : IndepFun (fun ω ↦ ((N0 ω, fun r ↦ V0srv r ω, fun r ↦ V0buf r ω), A ω))
      (fun ω i ↦ V i ω) P) :
    IndepFun (fun ω ↦ (N0 ω, fun r ↦ V0srv r ω, A ω))
        (fun ω j ↦ combSvc (fun r ↦ V0buf r ω) (fun i ↦ V i ω) j) P ∧
      iIndepFun (fun j ω ↦ combSvc (fun r ↦ V0buf r ω) (fun i ↦ V i ω) j) P := by
  have hB₁_le : MeasurableSpace.comap (fun ω ↦ (N0 ω, fun r ↦ V0srv r ω)) inferInstance ≤ mΩ :=
    (hN0_meas.prodMk (measurable_pi_iff.mpr hV0srv_meas)).comap_le
  have hB₂_le : MeasurableSpace.comap A inferInstance ≤ mΩ := hA_meas.comap_le
  have hC₁_le : MeasurableSpace.comap (fun ω r ↦ V0buf r ω) inferInstance ≤ mΩ :=
    (measurable_pi_iff.mpr hV0buf_meas).comap_le
  have hC₂_le : MeasurableSpace.comap (fun ω i ↦ V i ω) inferInstance ≤ mΩ :=
    (measurable_pi_iff.mpr hV_meas).comap_le
  have hInitA' : Indep
      (MeasurableSpace.comap (fun ω ↦ (N0 ω, fun r ↦ V0srv r ω)) inferInstance ⊔
        MeasurableSpace.comap (fun ω r ↦ V0buf r ω) inferInstance)
      (MeasurableSpace.comap A inferInstance ⊔ ⊥) P := by
    rw [sup_bot_eq]
    refine indep_of_indep_of_le hInitA (sup_le ?_ ?_) le_rfl
    · rw [show (fun ω ↦ (N0 ω, fun r ↦ V0srv r ω)) =
          (fun p : ℕ × (ℕ → ℝ) × (ℕ → ℝ) ↦ (p.1, p.2.1)) ∘
            (fun ω ↦ (N0 ω, fun r ↦ V0srv r ω, fun r ↦ V0buf r ω)) from rfl,
        ← MeasurableSpace.comap_comp]
      exact MeasurableSpace.comap_mono
        (measurable_fst.prodMk (measurable_fst.comp measurable_snd)).comap_le
    · rw [show (fun ω r ↦ V0buf r ω) =
          (fun p : ℕ × (ℕ → ℝ) × (ℕ → ℝ) ↦ p.2.2) ∘
            (fun ω ↦ (N0 ω, fun r ↦ V0srv r ω, fun r ↦ V0buf r ω)) from rfl,
        ← MeasurableSpace.comap_comp]
      exact MeasurableSpace.comap_mono (measurable_snd.comp measurable_snd).comap_le
  have h12_C₁ : Indep
      (MeasurableSpace.comap (fun ω ↦ (N0 ω, fun r ↦ V0srv r ω)) inferInstance ⊔
        MeasurableSpace.comap A inferInstance)
      (MeasurableSpace.comap (fun ω r ↦ V0buf r ω) inferInstance) P := by
    have h := indep_sup_sup_of_indep hB₁_le hC₁_le hB₂_le bot_le hInitA' hInit_V0buf
      (indep_bot_right _)
    rwa [sup_bot_eq] at h
  have hInitAV' : Indep
      ((MeasurableSpace.comap (fun ω ↦ (N0 ω, fun r ↦ V0srv r ω)) inferInstance ⊔
          MeasurableSpace.comap A inferInstance) ⊔
        MeasurableSpace.comap (fun ω r ↦ V0buf r ω) inferInstance)
      (MeasurableSpace.comap (fun ω i ↦ V i ω) inferInstance ⊔ ⊥) P := by
    rw [sup_bot_eq]
    refine indep_of_indep_of_le hInitA_V (sup_le (sup_le ?_ ?_) ?_) le_rfl
    · rw [show (fun ω ↦ (N0 ω, fun r ↦ V0srv r ω)) =
          (fun q : (ℕ × (ℕ → ℝ) × (ℕ → ℝ)) × Measure ℝ ↦ (q.1.1, q.1.2.1)) ∘
            (fun ω ↦ ((N0 ω, fun r ↦ V0srv r ω, fun r ↦ V0buf r ω), A ω)) from rfl,
        ← MeasurableSpace.comap_comp]
      exact MeasurableSpace.comap_mono ((measurable_fst.comp measurable_fst).prodMk
        (measurable_fst.comp (measurable_snd.comp measurable_fst))).comap_le
    · rw [show A = Prod.snd ∘
          (fun ω ↦ ((N0 ω, fun r ↦ V0srv r ω, fun r ↦ V0buf r ω), A ω)) from rfl,
        ← MeasurableSpace.comap_comp]
      exact MeasurableSpace.comap_mono measurable_snd.comap_le
    · rw [show (fun ω r ↦ V0buf r ω) =
          (fun q : (ℕ × (ℕ → ℝ) × (ℕ → ℝ)) × Measure ℝ ↦ q.1.2.2) ∘
            (fun ω ↦ ((N0 ω, fun r ↦ V0srv r ω, fun r ↦ V0buf r ω), A ω)) from rfl,
        ← MeasurableSpace.comap_comp]
      exact MeasurableSpace.comap_mono
        (measurable_snd.comp (measurable_snd.comp measurable_fst)).comap_le
  have h12_C₂ : Indep
      (MeasurableSpace.comap (fun ω ↦ (N0 ω, fun r ↦ V0srv r ω)) inferInstance ⊔
        MeasurableSpace.comap A inferInstance)
      (MeasurableSpace.comap (fun ω i ↦ V i ω) inferInstance) P := by
    have h := hInitAV'
    rw [sup_bot_eq] at h
    exact indep_of_indep_of_le h le_sup_left le_rfl
  have hC1_C2 : Indep
      (MeasurableSpace.comap (fun ω r ↦ V0buf r ω) inferInstance)
      (MeasurableSpace.comap (fun ω i ↦ V i ω) inferInstance) P := by
    have h := hInitAV'
    rw [sup_bot_eq] at h
    exact indep_of_indep_of_le h le_sup_right le_rfl
  have hBase_C12 : Indep
      (MeasurableSpace.comap (fun ω ↦ (N0 ω, fun r ↦ V0srv r ω)) inferInstance ⊔
        MeasurableSpace.comap A inferInstance)
      (MeasurableSpace.comap (fun ω r ↦ V0buf r ω) inferInstance ⊔
        MeasurableSpace.comap (fun ω i ↦ V i ω) inferInstance) P := by
    have h' := indep_sup_sup_of_indep (sup_le hB₁_le hB₂_le) hC₁_le bot_le hC₂_le
      (by rw [bot_sup_eq]; simpa only [sup_bot_eq] using hInitAV') h12_C₁ (indep_bot_left _)
    rwa [sup_bot_eq] at h'
  refine ⟨?_, ?_⟩
  · refine indep_of_indep_of_le hBase_C12 ?_ ?_
    · rw [show (fun ω ↦ (N0 ω, fun r ↦ V0srv r ω, A ω)) =
          (fun p : (ℕ × (ℕ → ℝ)) × Measure ℝ ↦ (p.1.1, p.1.2, p.2)) ∘
            (fun ω ↦ ((N0 ω, fun r ↦ V0srv r ω), A ω)) from rfl,
        ← MeasurableSpace.comap_comp]
      refine (MeasurableSpace.comap_mono
        ((measurable_fst.comp measurable_fst).prodMk
          ((measurable_snd.comp measurable_fst).prodMk measurable_snd)).comap_le).trans ?_
      exact le_of_eq (MeasurableSpace.comap_prodMk (fun ω ↦ (N0 ω, fun r ↦ V0srv r ω)) A)
    · rw [show (fun ω j ↦ combSvc (fun r ↦ V0buf r ω) (fun i ↦ V i ω) j) =
          (fun p : (ℕ → ℝ) × (ℕ → ℝ) ↦ combSvc p.1 p.2) ∘
            (fun ω ↦ (fun r ↦ V0buf r ω, fun i ↦ V i ω)) from rfl,
        ← MeasurableSpace.comap_comp]
      have hcomb_meas : Measurable fun p : (ℕ → ℝ) × (ℕ → ℝ) ↦ combSvc p.1 p.2 := by
        refine measurable_pi_iff.mpr fun j ↦ ?_
        cases j with
        | inl r => exact (measurable_pi_apply (X := fun _ : ℕ ↦ ℝ) r).comp measurable_fst
        | inr i => exact (measurable_pi_apply (X := fun _ : ℕ ↦ ℝ) i).comp measurable_snd
      refine (MeasurableSpace.comap_mono hcomb_meas.comap_le).trans ?_
      exact le_of_eq (MeasurableSpace.comap_prodMk (fun ω r ↦ V0buf r ω) (fun ω i ↦ V i ω))
  · rw [iIndepFun_iff_measure_inter_preimage_eq_mul]
    intro S sets hsets
    let Sl : Finset ℕ := S.preimage Sum.inl Sum.inl_injective.injOn
    let Sr : Finset ℕ := S.preimage Sum.inr Sum.inr_injective.injOn
    have hS_split : S = Sl.image Sum.inl ∪ Sr.image Sum.inr := by
      ext j; cases j with | inl r => simp [Sl] | inr i => simp [Sr]
    have hdisj_lr : Disjoint (Sl.image Sum.inl) (Sr.image Sum.inr) := by
      rw [Finset.disjoint_left]
      intro x hx1 hx2
      rcases Finset.mem_image.mp hx1 with ⟨r, _, rfl⟩
      rcases Finset.mem_image.mp hx2 with ⟨i, _, h⟩
      cases h
    have hEl_m : MeasurableSet[MeasurableSpace.comap (fun ω r ↦ V0buf r ω) inferInstance]
        (⋂ r ∈ Sl, V0buf r ⁻¹' sets (Sum.inl r)) := by
      refine MeasurableSet.biInter Sl.countable_toSet fun r hr ↦ ?_
      exact ⟨_, (measurable_pi_apply (X := fun _ : ℕ ↦ ℝ) r)
        (hsets (Sum.inl r) (Finset.mem_preimage.mp hr)), rfl⟩
    have hEr_m : MeasurableSet[MeasurableSpace.comap (fun ω i ↦ V i ω) inferInstance]
        (⋂ i ∈ Sr, V i ⁻¹' sets (Sum.inr i)) := by
      refine MeasurableSet.biInter Sr.countable_toSet fun i hi ↦ ?_
      exact ⟨_, (measurable_pi_apply (X := fun _ : ℕ ↦ ℝ) i)
        (hsets (Sum.inr i) (Finset.mem_preimage.mp hi)), rfl⟩
    have hinter_eq : (⋂ j ∈ S, (fun ω ↦ combSvc (fun r ↦ V0buf r ω) (fun i ↦ V i ω) j) ⁻¹'
        sets j) =
        (⋂ r ∈ Sl, V0buf r ⁻¹' sets (Sum.inl r)) ∩ (⋂ i ∈ Sr, V i ⁻¹' sets (Sum.inr i)) := by
      ext ω
      simp only [mem_iInter, mem_preimage, mem_inter_iff, Sl, Sr, Finset.mem_preimage]
      refine ⟨fun h ↦ ⟨fun r hr ↦ h (.inl r) hr, fun i hi ↦ h (.inr i) hi⟩, fun ⟨hl, hr⟩ j hj ↦ ?_⟩
      cases j with | inl r => exact hl r hj | inr i => exact hr i hj
    rw [hinter_eq, (Indep_iff _ _ P).mp hC1_C2 _ _ hEl_m hEr_m,
      (iIndepFun_iff_measure_inter_preimage_eq_mul.mp hV0buf_indep) Sl
        (fun r hr ↦ hsets (.inl r) (Finset.mem_preimage.mp hr)),
      (iIndepFun_iff_measure_inter_preimage_eq_mul.mp hV_indep) Sr
        (fun i hi ↦ hsets (.inr i) (Finset.mem_preimage.mp hi))]
    conv_rhs =>
      rw [hS_split, Finset.prod_union hdisj_lr,
        Finset.prod_image Sum.inl_injective.injOn, Finset.prod_image Sum.inr_injective.injOn]
    rfl

/-- Set of service-time keys in `ℕ ⊕ ℕ` revealed during the first `k` simulator steps. -/
def fbUsedSteps (cap buf N0 : ℕ) (V0srv V0buf : ℕ → ℝ) (μ : Measure ℝ) (V : ℕ → ℝ)
    (strict : Bool) (bound : ℝ) : ℕ → Finset (ℕ ⊕ ℕ)
  | 0 => ∅
  | k + 1 =>
    let st := fbRunSteps cap buf N0 V0srv V0buf μ V strict bound k
    let used := fbUsedSteps cap buf N0 V0srv V0buf μ V strict bound k
    let depOpt := extractMinEntry st.active
    let arrOpt := if countingJumpTime μ st.nextArr = ∞ then none
      else some (countingJumpTime μ st.nextArr).toReal
    match depOpt, arrOpt with
    | none, none => used
    | some (m, _), none =>
      if fbCmp strict m.1 bound then
        match st.waiting with
        | [] => used
        | c :: _ => insert (custKey c) used
      else used
    | none, some ta =>
      if fbCmp strict ta bound then
        if st.active.length < cap then insert (Sum.inr st.nextArr) used else used
      else used
    | some (m, _), some ta =>
      if m.1 < ta then
        if fbCmp strict m.1 bound then
          match st.waiting with
          | [] => used
          | c :: _ => insert (custKey c) used
        else used
      else
        if fbCmp strict ta bound then
          if st.active.length < cap then insert (Sum.inr st.nextArr) used else used
        else used

/-- Compensated promotion residual accumulated over a departure log `l` up to time `t`. -/
def promMartSum (G : Measure ℝ) (t : ℝ) (l : List FBDepRec) : ℝ :=
  ((l.filter (·.prom)).map
    (fun e ↦ (if e.time + e.promSvc ≤ t then (1 : ℝ) else 0) - (cdf G (t - e.time) : ℝ))).sum

/-- Discrete-step compensated promotion process at step `k`. -/
def promMartProc (cap buf : ℕ) (G : Measure ℝ) (t : ℝ) (N0 : ℕ) (V0srv V0buf : ℕ → ℝ)
    (μ : Measure ℝ) (V : ℕ → ℝ) (k : ℕ) : ℝ :=
  promMartSum G t (fbRunSteps cap buf N0 V0srv V0buf μ V false t k).depLog

/-- Single-step promotion event `(departureTime, promotedKey)` if step `k` promotes a waiting
customer, or `none` otherwise. -/
def fbStepPromInfo (cap buf N0 : ℕ) (V0srv V0buf : ℕ → ℝ) (μ : Measure ℝ) (V : ℕ → ℝ)
    (strict : Bool) (bound : ℝ) (k : ℕ) : Option (ℝ × (ℕ ⊕ ℕ)) :=
  let st := fbRunSteps cap buf N0 V0srv V0buf μ V strict bound k
  let depOpt := extractMinEntry st.active
  let arrOpt := if countingJumpTime μ st.nextArr = ∞ then none
    else some (countingJumpTime μ st.nextArr).toReal
  match depOpt, arrOpt with
  | none, none => none
  | some (m, _), none =>
    if fbCmp strict m.1 bound then
      match st.waiting with
      | [] => none
      | c :: _ => some (m.1, custKey c)
    else none
  | none, some _ => none
  | some (m, _), some ta =>
    if m.1 < ta then
      if fbCmp strict m.1 bound then
        match st.waiting with
        | [] => none
        | c :: _ => some (m.1, custKey c)
      else none
    else none

private lemma fbInitState_eq (cap N0 : ℕ) (V0srv : ℕ → ℝ) :
    fbInitState cap N0 V0srv =
      { active := (List.range (min N0 cap)).map fun k ↦ (V0srv k, .init)
        waiting := (List.range (N0 - cap)).map BufCust.init
        nextArr := 0, initDep := 0, directDep := 0, promDep := 0
        directAdm := [], bufAdm := [], blocked := [], depLog := [] } := rfl

private lemma fbCmp_false_eq (x b : ℝ) : fbCmp false x b = decide (x ≤ b) := rfl

private lemma fbDoDeparture_nil_eq (V0buf V : ℕ → ℝ) (st : FBState) (d : ℝ) (kind : ActiveKind)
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

private lemma fbDoDeparture_cons_eq (V0buf V : ℕ → ℝ) (st : FBState) (d : ℝ) (kind : ActiveKind)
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

private lemma fbDoArrival_eq (cap buf : ℕ) (V : ℕ → ℝ) (st : FBState) (ta : ℝ) :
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

private lemma fbRunSteps_zero_eq (cap buf N0 : ℕ) (V0srv V0buf : ℕ → ℝ) (μ : Measure ℝ)
    (V : ℕ → ℝ) (strict : Bool) (bound : ℝ) :
    fbRunSteps cap buf N0 V0srv V0buf μ V strict bound 0 = fbInitState cap N0 V0srv := rfl

private lemma fbRunSteps_succ_eq (cap buf N0 : ℕ) (V0srv V0buf : ℕ → ℝ) (μ : Measure ℝ)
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

private lemma fbFuel_eq (N0 : ℕ) (μ : Measure ℝ) (t : ℝ) :
    fbFuel N0 μ t = 2 * ⌊μ.real (Ioc 0 (max t 0))⌋₊ + N0 := rfl

private lemma fbStateAt_eq (cap buf N0 : ℕ) (V0srv V0buf : ℕ → ℝ) (μ : Measure ℝ)
    (V : ℕ → ℝ) (t : ℝ) :
    fbStateAt cap buf N0 V0srv V0buf μ V t =
      fbRunSteps cap buf N0 V0srv V0buf μ V false t (fbFuel N0 μ t) := rfl

private lemma fbPromDepCount_eq (cap buf N0 : ℕ) (V0srv V0buf : ℕ → ℝ) (μ : Measure ℝ)
    (V : ℕ → ℝ) (t : ℝ) :
    fbPromDepCount cap buf N0 V0srv V0buf μ V t =
      ((fbStateAt cap buf N0 V0srv V0buf μ V t).depLog.filter (·.prom)).countP
        (fun e ↦ decide (e.time + e.promSvc ≤ t)) := rfl

theorem fbUsedSteps_step_cases (cap buf N0 : ℕ) (V0srv V0buf : ℕ → ℝ) (μ : Measure ℝ)
    (V : ℕ → ℝ) (strict : Bool) (bound : ℝ) (k : ℕ) :
    let st := fbRunSteps cap buf N0 V0srv V0buf μ V strict bound k
    let st' := fbRunSteps cap buf N0 V0srv V0buf μ V strict bound (k + 1)
    let used := fbUsedSteps cap buf N0 V0srv V0buf μ V strict bound k
    let used' := fbUsedSteps cap buf N0 V0srv V0buf μ V strict bound (k + 1)
    (st' = st ∧ used' = used ∧ fbStepPromInfo cap buf N0 V0srv V0buf μ V strict bound k = none) ∨
    (∃ m rest, extractMinEntry st.active = some (m, rest) ∧ fbCmp strict m.1 bound = true ∧
      st' = fbDoDeparture V0buf V st m.1 m.2 rest ∧
      used' = (match st.waiting with | [] => used | c :: _ => insert (custKey c) used) ∧
      fbStepPromInfo cap buf N0 V0srv V0buf μ V strict bound k =
        match st.waiting with | [] => none | c :: _ => some (m.1, custKey c)) ∨
    (∃ ta, countingJumpTime μ st.nextArr ≠ ∞ ∧ (countingJumpTime μ st.nextArr).toReal = ta ∧
      fbCmp strict ta bound = true ∧
      st' = fbDoArrival cap buf V st ta ∧
      used' = (if st.active.length < cap then insert (Sum.inr st.nextArr) used else used) ∧
      fbStepPromInfo cap buf N0 V0srv V0buf μ V strict bound k = none) := by
  dsimp only [fbUsedSteps, fbStepPromInfo]
  rw [fbRunSteps_succ_eq]
  set st := fbRunSteps cap buf N0 V0srv V0buf μ V strict bound k
  cases hd : extractMinEntry st.active with
  | none =>
    simp only [hd]
    by_cases hinf : countingJumpTime μ st.nextArr = ∞
    · simp [hinf]
    · simp only [hinf, ↓reduceIte]
      by_cases hc : fbCmp strict (countingJumpTime μ st.nextArr).toReal bound = true
      · exact Or.inr (Or.inr ⟨_, hinf, rfl, hc, by simp [hc], by simp [hc], trivial⟩)
      · have hcf : fbCmp strict (countingJumpTime μ st.nextArr).toReal bound = false :=
          Bool.eq_false_iff.mpr hc
        exact Or.inl ⟨by simp [hcf], by simp [hcf], trivial⟩
  | some p =>
    rcases p with ⟨m, rest⟩
    simp only [hd]
    by_cases hinf : countingJumpTime μ st.nextArr = ∞
    · simp only [hinf, ↓reduceIte]
      by_cases hc : fbCmp strict m.1 bound = true
      · exact Or.inr (Or.inl ⟨m, rest, rfl, hc, by simp [hc], by simp [hc], by simp [hc]⟩)
      · have hcf : fbCmp strict m.1 bound = false := Bool.eq_false_iff.mpr hc
        exact Or.inl ⟨by simp [hcf], by simp [hcf], by simp [hcf]⟩
    · simp only [hinf, ↓reduceIte]
      by_cases hlt : m.1 < (countingJumpTime μ st.nextArr).toReal
      · by_cases hc : fbCmp strict m.1 bound = true
        · exact Or.inr (Or.inl ⟨m, rest, rfl, hc, by simp [hlt, hc], by simp [hlt, hc],
            by simp [hlt, hc]⟩)
        · have hcf : fbCmp strict m.1 bound = false := Bool.eq_false_iff.mpr hc
          exact Or.inl ⟨by simp [hlt, hcf], by simp [hlt, hcf], by simp [hlt, hcf]⟩
      · by_cases hc : fbCmp strict (countingJumpTime μ st.nextArr).toReal bound = true
        · exact Or.inr (Or.inr ⟨_, hinf, rfl, hc, by simp [hlt, hc], by simp [hlt, hc],
            by simp [hlt]⟩)
        · have hcf : fbCmp strict (countingJumpTime μ st.nextArr).toReal bound = false :=
            Bool.eq_false_iff.mpr hc
          exact Or.inl ⟨by simp [hlt, hcf], by simp [hlt, hcf], by simp [hlt]⟩

/-- Pathwise unread-service invariant: `waiting` is duplicate-free and disjoint from `fbUsedSteps`,
and all arrival indices in `waiting` or `fbUsedSteps` are strictly below `nextArr`. -/
theorem fbUsedSteps_inv (cap buf N0 : ℕ) (V0srv V0buf : ℕ → ℝ) (μ : Measure ℝ) (V : ℕ → ℝ)
    (strict : Bool) (bound : ℝ) (k : ℕ) :
    let st := fbRunSteps cap buf N0 V0srv V0buf μ V strict bound k
    let used := fbUsedSteps cap buf N0 V0srv V0buf μ V strict bound k
    st.waiting.Nodup ∧ (∀ c ∈ st.waiting, custKey c ∉ used) ∧
      (∀ i, .arr i ∈ st.waiting → i < st.nextArr) ∧
      (∀ i, Sum.inr i ∈ used → i < st.nextArr) ∧
      used ⊆ fbUsedSteps cap buf N0 V0srv V0buf μ V strict bound (k + 1) := by
  have hmain : ∀ m : ℕ,
      let st := fbRunSteps cap buf N0 V0srv V0buf μ V strict bound m
      let used := fbUsedSteps cap buf N0 V0srv V0buf μ V strict bound m
      st.waiting.Nodup ∧ (∀ c ∈ st.waiting, custKey c ∉ used) ∧
        (∀ i, .arr i ∈ st.waiting → i < st.nextArr) ∧
        (∀ i, Sum.inr i ∈ used → i < st.nextArr) := by
    intro m
    induction m with
    | zero =>
      refine ⟨?_, ?_, ?_, ?_⟩
      · rw [fbRunSteps_zero_eq, fbInitState_eq]
        exact List.nodup_range.map fun a b h ↦ BufCust.init.inj h
      · intro c _; simp [fbUsedSteps]
      · intro i hi
        rw [fbRunSteps_zero_eq, fbInitState_eq] at hi
        simp only [List.mem_map, List.mem_range] at hi
        rcases hi with ⟨r, _, h⟩; cases h
      · intro i hi; simp [fbUsedSteps] at hi
    | succ m ih =>
      rcases ih with ⟨hnodup, hdisj, harr_w, harr_u⟩
      rcases fbUsedSteps_step_cases cap buf N0 V0srv V0buf μ V strict bound m with
        ⟨hst, hused, _⟩ | ⟨d, rest, _, _, hst, hused, _⟩ | ⟨ta, _, _, _, hst, hused, _⟩
      · rw [hst, hused]; exact ⟨hnodup, hdisj, harr_w, harr_u⟩
      · rw [hst, hused]
        cases hw : (fbRunSteps cap buf N0 V0srv V0buf μ V strict bound m).waiting with
        | nil =>
          rw [fbDoDeparture_nil_eq _ _ _ _ _ _ hw, hw]
          simp only [List.nodup_nil, List.not_mem_nil, IsEmpty.forall_iff, implies_true, true_and]
          simpa [hw] using harr_u
        | cons c cs =>
          rw [hw] at hnodup hdisj harr_w
          obtain ⟨hc_not_cs, hcs_nodup⟩ := List.nodup_cons.mp hnodup
          rw [fbDoDeparture_cons_eq _ _ _ _ _ _ c cs hw]
          refine ⟨hcs_nodup, fun c' hc' hmem ↦ ?_,
            fun i hi ↦ harr_w i (List.mem_cons_of_mem c hi), fun i hmem ↦ ?_⟩
          · rcases Finset.mem_insert.mp hmem with hkey | hold
            · exact hc_not_cs ((custKey_injective hkey) ▸ hc')
            · exact hdisj c' (List.mem_cons_of_mem c hc') hold
          · rcases Finset.mem_insert.mp hmem with hkey | hold
            · cases c with
              | init r => simp [custKey] at hkey
              | arr j =>
                simp only [custKey, Sum.inr.injEq] at hkey
                cases hkey
                exact harr_w i (List.mem_cons_self ..)
            · exact harr_u i hold
      · rw [hst, hused]
        set st := fbRunSteps cap buf N0 V0srv V0buf μ V strict bound m
        rw [fbDoArrival_eq]
        split_ifs with hcap hbuf
        · refine ⟨hnodup, fun c hc hmem ↦ ?_, fun i hi ↦ Nat.lt_succ_of_lt (harr_w i hi),
            fun i hi ↦ ?_⟩
          · rcases Finset.mem_insert.mp hmem with hkey | hold
            · cases c with
              | init r => simp [custKey] at hkey
              | arr j =>
                simp only [custKey, Sum.inr.injEq] at hkey
                subst j
                exact (Nat.lt_irrefl _) (harr_w st.nextArr hc)
            · exact hdisj c hc hold
          · rcases Finset.mem_insert.mp hi with hkey | hold
            · simp only [Sum.inr.injEq] at hkey; subst hkey; exact Nat.lt_succ_self _
            · exact Nat.lt_succ_of_lt (harr_u i hold)
        · refine ⟨?_, fun c hc hmem ↦ ?_, fun i hi ↦ ?_, fun i hi ↦ Nat.lt_succ_of_lt (harr_u i hi)⟩
          · rw [List.nodup_append]
            refine ⟨hnodup, List.nodup_singleton _, fun c₁ hc₁ c₂ hc₂ heq ↦ ?_⟩
            simp only [List.mem_singleton] at hc₂; subst hc₂ heq
            exact (Nat.lt_irrefl _) (harr_w st.nextArr hc₁)
          · rcases List.mem_append.mp hc with hc1 | hc2
            · exact hdisj c hc1 hmem
            · simp only [List.mem_singleton] at hc2; subst hc2
              exact (Nat.lt_irrefl _) (harr_u st.nextArr hmem)
          · rcases List.mem_append.mp hi with hi1 | hi2
            · exact Nat.lt_succ_of_lt (harr_w i hi1)
            · simp only [List.mem_singleton] at hi2; cases hi2; dsimp only [st]; omega
        · exact ⟨hnodup, hdisj, fun i hi ↦ Nat.lt_succ_of_lt (harr_w i hi),
            fun i hi ↦ Nat.lt_succ_of_lt (harr_u i hi)⟩
  refine ⟨(hmain k).1, (hmain k).2.1, (hmain k).2.2.1, (hmain k).2.2.2, ?_⟩
  rcases fbUsedSteps_step_cases cap buf N0 V0srv V0buf μ V strict bound k with
    ⟨_, hused, _⟩ | ⟨_, _, _, _, _, hused, _⟩ | ⟨_, _, _, _, _, hused, _⟩
  · rw [hused]
  · rw [hused]
    cases (fbRunSteps cap buf N0 V0srv V0buf μ V strict bound k).waiting with
    | nil => exact Subset.rfl
    | cons c cs => exact Finset.subset_insert _ _
  · rw [hused]
    split_ifs
    · exact Finset.subset_insert _ _
    · exact Subset.rfl

/-- Pathwise quadratic-variation bound and terminal identification for `promMartProc`. -/
theorem fbDepStep_quadVar_le_and_terminal (cap buf : ℕ) (G : Measure ℝ)
    {t : ℝ} (ht : 0 ≤ t) (N0 : ℕ) (V0srv V0buf : ℕ → ℝ) {μ : Measure ℝ}
    (hint : (μ.restrict (Ioi 0)).IsIntegerValued) (hfin : ∀ S ≥ 0, μ (Ioc 0 S) < ∞)
    (V : ℕ → ℝ) :
    (∀ K : ℕ,
      (∑ k ∈ Finset.range K,
        (promMartProc cap buf G t N0 V0srv V0buf μ V (k + 1) -
          promMartProc cap buf G t N0 V0srv V0buf μ V k) ^ 2) ≤
        (N0 + ⌊μ.real (Ioc 0 t)⌋₊ : ℝ)) ∧
    (∀ K ≥ fbFuel N0 μ t,
      promMartProc cap buf G t N0 V0srv V0buf μ V K =
        (fbPromDepCount cap buf N0 V0srv V0buf μ V t : ℝ) -
          (((fbStateAt cap buf N0 V0srv V0buf μ V t).depLog.filter (·.prom)).map
            (fun e ↦ (cdf G (t - e.time) : ℝ))).sum) := by
  have hshift := restrict_Ioc_shift_jumpTimes hint hfin le_rfl ht
  have hq0 : ⌊μ.real (Ioc 0 0)⌋₊ = 0 := by simp
  simp only [hq0, zero_add] at hshift
  have hbound_st (k : ℕ) :
      let st := fbRunSteps cap buf N0 V0srv V0buf μ V false t k
      st.depLog.length + st.active.length + st.waiting.length ≤ N0 + st.nextArr ∧
        st.nextArr ≤ ⌊μ.real (Ioc 0 t)⌋₊ := by
    induction k with
    | zero =>
      rw [fbRunSteps_zero_eq, fbInitState_eq]
      simp only [List.length_nil, List.length_map, List.length_range, zero_add, Nat.zero_le,
        and_true]
      omega
    | succ k ih =>
      rcases ih with ⟨hcap_k, harr_k⟩
      rcases fbUsedSteps_step_cases cap buf N0 V0srv V0buf μ V false t k with
        ⟨hst, _, _⟩ | ⟨m, rest, hmin, _, hst, _, _⟩ | ⟨ta, hfi, hta, hc, hst, _, _⟩
      · rw [hst]; exact ⟨hcap_k, harr_k⟩
      · rw [hst]
        have hlen : rest.length + 1 =
            (fbRunSteps cap buf N0 V0srv V0buf μ V false t k).active.length := by
          simpa [List.length_cons] using (extractMinEntry_perm hmin).length_eq.symm
        cases hw : (fbRunSteps cap buf N0 V0srv V0buf μ V false t k).waiting with
        | nil =>
          rw [fbDoDeparture_nil_eq _ _ _ _ _ _ hw]
          rw [hw] at hcap_k ⊢
          simp only [List.length_cons, List.length_nil] at *; omega
        | cons c cs =>
          rw [fbDoDeparture_cons_eq _ _ _ _ _ _ c cs hw]
          rw [hw] at hcap_k
          simp only [List.length_cons] at *; omega
      · rw [hst]
        have hpos : 0 < ta := hta ▸ ENNReal.toReal_pos (countingJumpTime_pos hfin _).ne' hfi
        have hle : ta ≤ t := by
          rw [fbCmp_false_eq, decide_eq_true_eq] at hc; exact hc
        have hlt :
            (fbRunSteps cap buf N0 V0srv V0buf μ V false t k).nextArr < ⌊μ.real (Ioc 0 t)⌋₊ :=
          ((hshift.2 _).mp ⟨hfi, hta ▸ hpos, hta ▸ hle⟩).2
        rw [fbDoArrival_eq]; split_ifs <;> simp <;> omega
  have hqv_step (K : ℕ) :
      (∑ k ∈ Finset.range K,
        (promMartProc cap buf G t N0 V0srv V0buf μ V (k + 1) -
          promMartProc cap buf G t N0 V0srv V0buf μ V k) ^ 2) ≤
        (((fbRunSteps cap buf N0 V0srv V0buf μ V false t K).depLog.filter (·.prom)).length :
          ℝ) := by
    induction K with
    | zero => simp
    | succ K ih =>
      rw [Finset.sum_range_succ]
      rcases fbUsedSteps_step_cases cap buf N0 V0srv V0buf μ V false t K with
        ⟨hst, _, _⟩ | ⟨m, rest, _, _, hst, _, _⟩ | ⟨ta, _, _, _, hst, _, _⟩
      · have heq : promMartProc cap buf G t N0 V0srv V0buf μ V (K + 1) =
            promMartProc cap buf G t N0 V0srv V0buf μ V K := by
          simp only [promMartProc]; rw [hst]
        rw [heq, sub_self]; simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
          add_zero]; rw [hst]; exact ih
      · set st := fbRunSteps cap buf N0 V0srv V0buf μ V false t K
        cases hw : st.waiting with
        | nil =>
          have hprom_eq : ((fbRunSteps cap buf N0 V0srv V0buf μ V false t (K + 1)).depLog.filter
              (·.prom)) = st.depLog.filter (·.prom) := by
            rw [hst, fbDoDeparture_nil_eq _ _ _ _ _ _ hw]; simp
          have heq : promMartProc cap buf G t N0 V0srv V0buf μ V (K + 1) =
              promMartProc cap buf G t N0 V0srv V0buf μ V K := by
            simp only [promMartProc, promMartSum, hprom_eq]; dsimp only [st]
          rw [heq, sub_self, hprom_eq]; simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
            zero_pow, add_zero]; exact ih
        | cons c cs =>
          have hprom_eq : ((fbRunSteps cap buf N0 V0srv V0buf μ V false t (K + 1)).depLog.filter
              (·.prom)) =
              ⟨m.1, m.2, true, some c, custSvc V0buf V c⟩ :: st.depLog.filter (·.prom) := by
            rw [hst, fbDoDeparture_cons_eq _ _ _ _ _ _ c cs hw]; simp
          have hdiff : promMartProc cap buf G t N0 V0srv V0buf μ V (K + 1) -
              promMartProc cap buf G t N0 V0srv V0buf μ V K =
              (if m.1 + custSvc V0buf V c ≤ t then (1 : ℝ) else 0) - (cdf G (t - m.1) : ℝ) := by
            simp only [promMartProc, promMartSum, hprom_eq, List.map_cons, List.sum_cons]
            dsimp only [st]; ring
          have hsq_le : (promMartProc cap buf G t N0 V0srv V0buf μ V (K + 1) -
              promMartProc cap buf G t N0 V0srv V0buf μ V K) ^ 2 ≤ 1 := by
            rw [hdiff]
            have h01 : 0 ≤ (if m.1 + custSvc V0buf V c ≤ t then (1 : ℝ) else 0) ∧
                (if m.1 + custSvc V0buf V c ≤ t then (1 : ℝ) else 0) ≤ 1 := by
              split_ifs <;> norm_num
            have hg01 : 0 ≤ (cdf G (t - m.1) : ℝ) ∧ (cdf G (t - m.1) : ℝ) ≤ 1 :=
              ⟨cdf_nonneg G _, cdf_le_one G _⟩
            nlinarith
          rw [hprom_eq, List.length_cons, Nat.cast_add, Nat.cast_one]
          linarith
      · have hprom_eq : ((fbRunSteps cap buf N0 V0srv V0buf μ V false t (K + 1)).depLog.filter
            (·.prom)) =
            (fbRunSteps cap buf N0 V0srv V0buf μ V false t K).depLog.filter (·.prom) := by
          rw [hst, fbDoArrival_eq]; split_ifs <;> rfl
        have heq : promMartProc cap buf G t N0 V0srv V0buf μ V (K + 1) =
            promMartProc cap buf G t N0 V0srv V0buf μ V K := by
          simp only [promMartProc, promMartSum, hprom_eq]
        rw [heq, sub_self, hprom_eq]; simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
          zero_pow, add_zero]; exact ih
  refine ⟨fun K ↦ ?_, fun K hK ↦ ?_⟩
  · have hlen1 : ((fbRunSteps cap buf N0 V0srv V0buf μ V false t K).depLog.filter (·.prom)).length ≤
        (fbRunSteps cap buf N0 V0srv V0buf μ V false t K).depLog.length :=
      List.length_filter_le _ _
    have hlen2 := (hbound_st K).1
    have hlen3 := (hbound_st K).2
    have hnat : ((fbRunSteps cap buf N0 V0srv V0buf μ V false t K).depLog.filter (·.prom)).length ≤
        N0 + ⌊μ.real (Ioc 0 t)⌋₊ := by omega
    exact (hqv_step K).trans (by exact_mod_cast hnat)
  · have hstab := (fbRunSteps_isDone (cap := cap) (buf := buf) (N0 := N0) V0srv V0buf hint hfin V
      (strict := false) (bound := t) (T := t) ht
      (fun x hx ↦ by rw [fbCmp_false_eq, decide_eq_true_eq] at hx; exact hx)
      K hK).2
    have hfuel_eq : fbFuel N0 μ t = fbFuel N0 μ (max t 0) := by
      rw [max_eq_left ht]
    have hst_eq : fbRunSteps cap buf N0 V0srv V0buf μ V false t K =
        fbStateAt cap buf N0 V0srv V0buf μ V t := by
      rw [hstab, fbStateAt_eq, hfuel_eq]
    rw [fbPromDepCount_eq, List.countP_eq_length_filter]
    simp only [promMartProc, promMartSum, hst_eq]
    induction (fbStateAt cap buf N0 V0srv V0buf μ V t).depLog.filter (·.prom) with
    | nil => simp
    | cons e es ih =>
      simp only [List.filter_cons, List.map_cons, List.sum_cons]
      by_cases hle : e.time + e.promSvc ≤ t
      · simp [hle, ih]
        ring
      · simp [hle, ih]
        ring

end StepInvariantsAndDefinitions

end Papers.arxiv_2511_07650
