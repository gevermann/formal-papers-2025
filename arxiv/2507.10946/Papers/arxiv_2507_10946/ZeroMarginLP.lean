module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alina Ene, Huy Le Nguyen, Ta Duy Nguyen,
   Adrian Vladu, "Solving Linear Programs with Differential Privacy", arXiv:2507.10946,
   https://arxiv.org/abs/2507.10946. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2507_10946.ZeroMarginChain

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Utility Analysis of Algorithm 3 and Theorem 1.2 (Section 4)

This module completes the Section 4 analysis of Algorithm 3 (`alg:general-case`,
`main.tex:887-930`) under standard Lean axioms:

* Per-step good-event measurability (`measurableSet_goodPrefix`) and conditional failure
  probability bounds (`generalStep_fail_prob`).
* Deterministic feasibility propagation, dimension progress, and violation accounting on good
  transcripts (`extractFrom_good`), yielding **Proposition `lem:general-utility`**
  (`generalLP_utility`, `main.tex:970-978`).
* **Theorem 1.2 (`thm:general-guarantee`, `main.tex:158-167`)**: `theorem_1_2_general_guarantee`,
  literal-log version `theorem_1_2_general_guarantee_literal`, and unconditional non-degenerate
  joint-hypothesis witness `theorem_1_2_nonvacuity_witness`.
-/

open MeasureTheory ProbabilityTheory TauCeti.Probability
open scoped ENNReal NNReal RealInnerProductSpace ProbabilityTheory Matrix

public section

namespace Papers.arxiv_2507_10946

/-! ### Good-Transcript Events and Conditional Failure Probability -/

private theorem decB_and (p q : Prop) : decB (p ∧ q) = (decB q && decB p) := by
  by_cases hp : p <;> by_cases hq : q
  · rw [decB_eq_true.mpr ⟨hp, hq⟩, decB_eq_true.mpr hp, decB_eq_true.mpr hq]; rfl
  · rw [decB_eq_false.mpr (fun h ↦ hq h.2), decB_eq_true.mpr hp, decB_eq_false.mpr hq]; rfl
  · rw [decB_eq_false.mpr (fun h ↦ hp h.1), decB_eq_false.mpr hp, decB_eq_true.mpr hq]; rfl
  · rw [decB_eq_false.mpr (fun h ↦ hp h.1), decB_eq_false.mpr hp, decB_eq_false.mpr hq]; rfl

/-- Feasibility invariant at iteration `t`: `{activeList L₀ h t, accumW hU h t, x ≥ 0}` is
feasible. -/
private def IterFeas {d U k : ℕ} (hU : 1 ≤ U) (L₀ : GeneralLP d) (h : Fin k → StepOut d U)
    (t : ℕ) : Prop :=
  ∃ x : EuclideanSpace ℝ (Fin d),
    (∀ j, 0 ≤ x.ofLp j) ∧
    (∀ ab ∈ activeList L₀ h t, ⟪ab.1, x⟫ ≤ ab.2) ∧
    (∀ w ∈ (accumW hU h t).carrier, ⟪w, homogenizePoint x⟫ = 0)

/-- Single-step good event at index `i` (`i < k`) of an Algorithm 3 transcript `h`. -/
private def StepGoodAt {d U k : ℕ} (hU : 1 ≤ U) (ε δ β : ℝ) (L₀ : GeneralLP d)
    (h : Fin k → StepOut d U) (i : ℕ) : Prop :=
  let t := i / 4
  if i % 4 = 0 then
    (Module.finrank ℝ (accumW hU h t).carrier < d ∧ IterFeas hU L₀ h t) →
      (∀ w ∈ (accumW hU h t).carrier, ⟪w, homogenizePoint (stepX h t)⟫ = 0) ∧
      (∀ j : Fin d, -zeroMarginEta d U ≤ (stepX h t).ofLp j) ∧
      (((activeList L₀ h t).filter fun ab ↦
          decB (ab.2 + zeroMarginEta d U < ⟪ab.1, stepX h t⟫)).length : ℝ) ≤ genBPerc d U ε δ β
  else if i % 4 = 1 then
    |stepR2 h t - ((j2List (U := U) L₀ h t).length : ℝ)| ≤ genLapShift ε δ
  else if i % 4 = 2 then
    (stepW h t).carrier =
        Submodule.span ℝ {v | v ∈ (j2List (U := U) L₀ h t).map eqToHomVec ∧
          v ∈ (stepW h t).carrier} ∧
      ∀ x : EuclideanSpace ℝ (Fin d),
        SatisfiesSystem (canonicalBasisSystem (stepW h t).carrier) x →
          (eqViolatedCount (j2List (U := U) L₀ h t) x : ℝ) ≤ genBSan d ε δ
  else
    |stepR1 h t - ((j1List L₀ h t).length : ℝ)| ≤ genLapShift ε δ

/-- Good prefix event `GoodPrefix k`: all steps `i < k` satisfy `StepGoodAt`. -/
private def GoodPrefix {d U : ℕ} (hU : 1 ≤ U) (ε δ β : ℝ) (L₀ : GeneralLP d) (k : ℕ) :
    Set (Fin k → StepOut d U) :=
  {h | ∀ i : Fin k, StepGoodAt hU ε δ β L₀ h i.1}

private theorem stepGoodAt_snoc {d U k : ℕ} (hU : 1 ≤ U) (ε δ β : ℝ) (L₀ : GeneralLP d)
    (h : Fin k → StepOut d U) (r : StepOut d U) {i : ℕ} (hi : i < k) :
    StepGoodAt hU ε δ β L₀ (Fin.snoc h r) i ↔ StepGoodAt hU ε δ β L₀ h i := by
  have ht_le : 4 * (i / 4) ≤ k := by omega
  have hact : activeList L₀ (Fin.snoc h r) (i / 4) = activeList L₀ h (i / 4) :=
    activeList_snoc L₀ h r ht_le
  have hacc : accumW hU (Fin.snoc h r) (i / 4) = accumW hU h (i / 4) :=
    accumW_snoc hU h r ht_le
  unfold StepGoodAt
  dsimp only
  split_ifs with h0 h1 h2
  · have hx : stepX (Fin.snoc h r) (i / 4) = stepX h (i / 4) :=
      stepX_snoc_of_lt h r (by omega)
    rw [hacc]
    simp only [IterFeas, hact, hacc, hx]
  · have hx : stepX (Fin.snoc h r) (i / 4) = stepX h (i / 4) :=
      stepX_snoc_of_lt h r (by omega)
    have hr2 : stepR2 (Fin.snoc h r) (i / 4) = stepR2 h (i / 4) :=
      stepR2_snoc_of_lt h r (by omega)
    simp only [j2List_eq_filter, hact, hx, hr2]
  · have hx : stepX (Fin.snoc h r) (i / 4) = stepX h (i / 4) :=
      stepX_snoc_of_lt h r (by omega)
    have hW : stepW (Fin.snoc h r) (i / 4) = stepW h (i / 4) :=
      stepW_snoc_of_lt h r (by omega)
    simp only [j2List_eq_filter, hact, hx, hW]
  · have hx : stepX (Fin.snoc h r) (i / 4) = stepX h (i / 4) :=
      stepX_snoc_of_lt h r (by omega)
    have hr1 : stepR1 (Fin.snoc h r) (i / 4) = stepR1 h (i / 4) :=
      stepR1_snoc_of_lt h r (by omega)
    simp only [j1List_eq_filter, hact, hx, hr1]

private theorem measurableSet_stepGoodAt {d U k : ℕ} (hU : 1 ≤ U) (ε δ β : ℝ)
    (L₀ : GeneralLP d) (i : ℕ) :
    MeasurableSet {h : Fin k → StepOut d U | StepGoodAt hU ε δ β L₀ h i} := by
  set t := i / 4
  unfold StepGoodAt
  dsimp only
  split_ifs with h0 h1 h2
  · let key : (Fin k → StepOut d U) → (Fin L₀.length → Bool) × SubspaceCode d U :=
      fun h ↦ (activeMask L₀ h t, accumW hU h t)
    have hx : Measurable (fun h : Fin k → StepOut d U ↦ stepX h t) := measurable_stepX t
    let P_kv : (Fin L₀.length → Bool) × SubspaceCode d U → EuclideanSpace ℝ (Fin d) → Prop :=
      fun kv x ↦
        (Module.finrank ℝ kv.2.carrier < d ∧
          ∃ x0 : EuclideanSpace ℝ (Fin d), (∀ j, 0 ≤ x0.ofLp j) ∧
            (∀ ab ∈ sublistByMask L₀ kv.1, ⟪ab.1, x0⟫ ≤ ab.2) ∧
            (∀ w ∈ kv.2.carrier, ⟪w, homogenizePoint x0⟫ = 0)) →
          (∀ w ∈ kv.2.carrier, ⟪w, homogenizePoint x⟫ = 0) ∧
          (∀ j : Fin d, -zeroMarginEta d U ≤ x.ofLp j) ∧
          (((sublistByMask L₀ kv.1).filter fun ab ↦
              decB (ab.2 + zeroMarginEta d U < ⟪ab.1, x⟫)).length : ℝ) ≤ genBPerc d U ε δ β
    have hP_meas : ∀ kv, MeasurableSet {x : EuclideanSpace ℝ (Fin d) | P_kv kv x} := by
      intro kv
      by_cases hcond : Module.finrank ℝ kv.2.carrier < d ∧
          ∃ x0 : EuclideanSpace ℝ (Fin d), (∀ j, 0 ≤ x0.ofLp j) ∧
            (∀ ab ∈ sublistByMask L₀ kv.1, ⟪ab.1, x0⟫ ≤ ab.2) ∧
            (∀ w ∈ kv.2.carrier, ⟪w, homogenizePoint x0⟫ = 0)
      · have heq : {x : EuclideanSpace ℝ (Fin d) | P_kv kv x} =
            {x | ∀ w ∈ kv.2.carrier, ⟪w, homogenizePoint x⟫ = 0} ∩
            {x | ∀ j : Fin d, -zeroMarginEta d U ≤ x.ofLp j} ∩
            {x | (((sublistByMask L₀ kv.1).filter fun ab ↦
                decB (ab.2 + zeroMarginEta d U < ⟪ab.1, x⟫)).length : ℝ) ≤
              genBPerc d U ε δ β} := by
          ext x
          simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, P_kv, hcond, and_self, true_implies,
            and_assoc]
        rw [heq]
        refine (MeasurableSet.inter ?_ ?_).inter ?_
        · have horth : {x : EuclideanSpace ℝ (Fin d) |
              ∀ w ∈ kv.2.carrier, ⟪w, homogenizePoint x⟫ = 0} =
              ⋂ r : Fin (Module.finrank ℝ kv.2.carrier),
                {x | (subspaceEqMatrix kv.2.carrier *ᵥ x.ofLp) r =
                  subspaceEqRhs kv.2.carrier r} := by
            ext x
            simp only [Set.mem_ofPred_eq, Set.mem_iInter, subspaceEqMatrix_mulVec_iff, funext_iff]
          rw [horth]
          refine MeasurableSet.iInter fun r ↦ measurableSet_eq_fun ?_ measurable_const
          simp only [Matrix.mulVec, dotProduct]
          exact Finset.measurable_sum _ fun j _ ↦
            measurable_const.mul (EuclideanSpace.proj j).continuous.measurable
        · have hnn : {x : EuclideanSpace ℝ (Fin d) | ∀ j : Fin d, -zeroMarginEta d U ≤ x.ofLp j} =
              ⋂ j : Fin d, {x | -zeroMarginEta d U ≤ x.ofLp j} := by ext x; simp
          rw [hnn]
          exact MeasurableSet.iInter fun j ↦
            measurableSet_le measurable_const (EuclideanSpace.proj j).continuous.measurable
        · have hcnt : ∀ L : GeneralLP d, Measurable (fun x : EuclideanSpace ℝ (Fin d) ↦
              ((L.filter fun ab ↦ decB (ab.2 + zeroMarginEta d U < ⟪ab.1, x⟫)).length : ℝ)) := by
            intro L
            induction L with
            | nil =>
              have h0 : (fun _x : EuclideanSpace ℝ (Fin d) ↦
                    ((([] : GeneralLP d).filter fun ab ↦
                      decB (ab.2 + zeroMarginEta d U < ⟪ab.1, _x⟫)).length : ℝ)) =
                  fun _ ↦ 0 := by funext _; simp
              rw [h0]; exact measurable_const
            | cons ab tl ih =>
              have hst : (fun x : EuclideanSpace ℝ (Fin d) ↦
                    (((ab :: tl).filter fun r ↦
                      decB (r.2 + zeroMarginEta d U < ⟪r.1, x⟫)).length : ℝ)) =
                  fun x ↦ (if ab.2 + zeroMarginEta d U < ⟪ab.1, x⟫ then (1 : ℝ) else 0) +
                    ((tl.filter fun r ↦
                      decB (r.2 + zeroMarginEta d U < ⟪r.1, x⟫)).length : ℝ) := by
                funext x
                simp only [List.filter_cons]
                by_cases hc : ab.2 + zeroMarginEta d U < ⟪ab.1, x⟫
                · rw [decB_eq_true.mpr hc]; simp [hc]; ring
                · rw [decB_eq_false.mpr hc]; simp [hc]
              rw [hst]
              have hs : MeasurableSet {x : EuclideanSpace ℝ (Fin d) |
                  ab.2 + zeroMarginEta d U < ⟪ab.1, x⟫} :=
                measurableSet_lt measurable_const (continuous_const.inner continuous_id).measurable
              exact (Measurable.ite hs measurable_const measurable_const).add ih
          exact measurableSet_le (hcnt _) measurable_const
      · have heq : {x : EuclideanSpace ℝ (Fin d) | P_kv kv x} = Set.univ := by
          ext x
          simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true, P_kv]
          exact fun h ↦ absurd h hcond
        rw [heq]; exact MeasurableSet.univ
    have hdecomp : {h : Fin k → StepOut d U |
        (Module.finrank ℝ (accumW hU h t).carrier < d ∧ IterFeas hU L₀ h t) →
          (∀ w ∈ (accumW hU h t).carrier, ⟪w, homogenizePoint (stepX h t)⟫ = 0) ∧
          (∀ j : Fin d, -zeroMarginEta d U ≤ (stepX h t).ofLp j) ∧
          (((activeList L₀ h t).filter fun ab ↦
              decB (ab.2 + zeroMarginEta d U < ⟪ab.1, stepX h t⟫)).length : ℝ) ≤
            genBPerc d U ε δ β} =
        ⋃ kv : (Fin L₀.length → Bool) × SubspaceCode d U,
          (key ⁻¹' {kv}) ∩ (fun h ↦ stepX h t) ⁻¹' {x | P_kv kv x} := by
      ext h
      simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_inter_iff, Set.mem_preimage,
        Set.mem_singleton_iff]
      constructor
      · intro hh
        refine ⟨key h, rfl, ?_⟩
        simpa only [P_kv, key, ← activeList_eq_sublistByMask, IterFeas] using hh
      · rintro ⟨kv, rfl, hP⟩
        simpa only [P_kv, key, ← activeList_eq_sublistByMask, IterFeas] using hP
    rw [hdecomp]
    refine MeasurableSet.iUnion fun kv ↦ ?_
    have hkv : key ⁻¹' {kv} = ((fun h ↦ activeMask L₀ h t) ⁻¹' {kv.1}) ∩
        ((fun h ↦ accumW hU h t) ⁻¹' {kv.2}) := by
      ext h; simp [key, Prod.ext_iff]
    rw [hkv]
    exact (((measurable_activeMask L₀ t) MeasurableSet.of_discrete).inter
      ((measurable_accumW hU t) MeasurableSet.of_discrete)).inter (hx (hP_meas kv))
  · have hlen : Measurable (fun h : Fin k → StepOut d U ↦
        ((j2List (U := U) L₀ h t).length : ℝ)) := by
      simpa only [Function.comp_def, j2List_eq_sublistByMask] using
        (Measurable.of_discrete (f := fun m : Fin L₀.length → Bool ↦
          ((sublistByMask L₀ m).length : ℝ))).comp (measurable_j2Mask (U := U) L₀ t)
    exact measurableSet_le (continuous_abs.measurable.comp ((measurable_stepR2 t).sub hlen))
      measurable_const
  · let key : (Fin k → StepOut d U) → (Fin L₀.length → Bool) × SubspaceCode d U :=
      fun h ↦ (j2Mask (U := U) L₀ h t, stepW h t)
    let Q : Set ((Fin L₀.length → Bool) × SubspaceCode d U) :=
      {p | p.2.carrier = Submodule.span ℝ {v | v ∈ (sublistByMask L₀ p.1).map eqToHomVec ∧
            v ∈ p.2.carrier} ∧
          ∀ x : EuclideanSpace ℝ (Fin d),
            SatisfiesSystem (canonicalBasisSystem p.2.carrier) x →
              (eqViolatedCount (sublistByMask L₀ p.1) x : ℝ) ≤ genBSan d ε δ}
    have hpre : {h : Fin k → StepOut d U |
        (stepW h t).carrier =
            Submodule.span ℝ {v | v ∈ (j2List (U := U) L₀ h t).map eqToHomVec ∧
              v ∈ (stepW h t).carrier} ∧
          ∀ x : EuclideanSpace ℝ (Fin d),
            SatisfiesSystem (canonicalBasisSystem (stepW h t).carrier) x →
              (eqViolatedCount (j2List (U := U) L₀ h t) x : ℝ) ≤ genBSan d ε δ} =
        key ⁻¹' Q := by
      ext h; simp [key, Q, j2List_eq_sublistByMask]
    rw [hpre]
    have hQ : key ⁻¹' Q = ⋃ (m : Fin L₀.length → Bool) (W : SubspaceCode d U) (_ : (m, W) ∈ Q),
        ((fun h ↦ j2Mask (U := U) L₀ h t) ⁻¹' {m}) ∩ ((fun h ↦ stepW h t) ⁻¹' {W}) := by
      ext h; simp [key]
    rw [hQ]
    exact MeasurableSet.iUnion fun m ↦ MeasurableSet.iUnion fun W ↦ MeasurableSet.iUnion fun _ ↦
      ((measurable_j2Mask L₀ t) MeasurableSet.of_discrete).inter
        ((measurable_stepW t) MeasurableSet.of_discrete)
  · have hlen : Measurable (fun h : Fin k → StepOut d U ↦ ((j1List L₀ h t).length : ℝ)) := by
      simpa only [Function.comp_def, j1List_eq_sublistByMask] using
        (Measurable.of_discrete (f := fun m : Fin L₀.length → Bool ↦
          ((sublistByMask L₀ m).length : ℝ))).comp (measurable_j1Mask L₀ t)
    exact measurableSet_le (continuous_abs.measurable.comp ((measurable_stepR1 t).sub hlen))
      measurable_const

private theorem measurableSet_goodPrefix {d U : ℕ} (hU : 1 ≤ U) (ε δ β : ℝ)
    (L₀ : GeneralLP d) (k : ℕ) :
    MeasurableSet (GoodPrefix hU ε δ β L₀ k) := by
  have heq : GoodPrefix hU ε δ β L₀ k =
      ⋂ i : Fin k, {h | StepGoodAt hU ε δ β L₀ h i.1} := by
    ext h; simp [GoodPrefix]
  rw [heq]
  exact MeasurableSet.iInter fun i ↦ measurableSet_stepGoodAt hU ε δ β L₀ i.1

/-- Conditional failure probability bound at step `k` of Algorithm 3. -/
private theorem generalStep_fail_prob {d U : ℕ} (hd : 0 < d) (hU : 1 ≤ U) {ε δ β : ℝ}
    (hε0 : 0 < ε) (hε1 : ε ≤ 1) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) (hβ0 : 0 < β) (hβ1 : β ≤ 1)
    (P : IntLP d) (k : ℕ) (h : Fin k → StepOut d U)
    (hh : h ∈ GoodPrefix hU ε δ β (clipIntLP U P) k) :
    (generalStepKernel hU ε δ β k P h).real
        {r | Fin.snoc h r ∉ GoodPrefix hU ε δ β (clipIntLP U P) (k + 1)} ≤
      (if k % 4 = 0 then β else if k % 4 = 2 then δ / 2 else δ / 4) := by
  set L₀ := clipIntLP U P
  set t := k / 4
  have hprob_k : IsProbabilityMeasure (generalStepKernel hU ε δ β k P h) :=
    (isMarkovKernel_generalStepKernel hU hε0 k P).isProbabilityMeasure h
  have hsub_fail : {r : StepOut d U | Fin.snoc h r ∉ GoodPrefix hU ε δ β L₀ (k + 1)} ⊆
      {r : StepOut d U | ¬ StepGoodAt hU ε δ β L₀ (Fin.snoc h r) k} := by
    intro r hr hgoodk
    apply hr
    intro i
    by_cases hik : i.1 < k
    · exact (stepGoodAt_snoc hU ε δ β L₀ h r hik).mpr (hh ⟨i.1, hik⟩)
    · have hi_eq : i.1 = k := by omega
      rw [hi_eq]; exact hgoodk
  refine (measureReal_mono hsub_fail (measure_ne_top _ _)).trans ?_
  rw [generalStepKernel_apply]
  have hfail_meas : MeasurableSet {r | ¬ StepGoodAt hU ε δ β L₀ (Fin.snoc h r) k} := by
    have hsnoc_m : Measurable (fun r : StepOut d U ↦ (Fin.snoc h r : Fin (k + 1) → StepOut d U)) :=
      (finSnocMeasurableEquiv k (StepOut d U)).measurable.comp
        ((measurable_const (a := h)).prodMk measurable_id)
    exact hsnoc_m (measurableSet_stepGoodAt hU ε δ β L₀ k).compl
  by_cases h0 : k % 4 = 0
  · rw [generalStepDist_mod0 hU ε δ β h0]
    simp only [h0, ↓reduceIte]
    have h4t : 4 * t = k := by omega
    have hact_snoc : ∀ r, activeList L₀ (Fin.snoc h r) t = activeList L₀ h t := fun r ↦
      activeList_snoc L₀ h r (by omega)
    have hacc_snoc : ∀ r, accumW hU (Fin.snoc h r) t = accumW hU h t := fun r ↦
      accumW_snoc hU h r (by omega)
    have hx_snoc : ∀ r, stepX (Fin.snoc h r) t = r.1 := fun r ↦ stepX_snoc_eq h r h4t
    set W := accumW hU h t
    set Lt := activeList L₀ h t
    by_cases hcond : Module.finrank ℝ W.carrier < d ∧ IterFeas hU L₀ h t
    · obtain ⟨hdim_lt, x0, hx0_nn, hx0_L, hx0_W⟩ := hcond
      have hLI : LinearIndependent ℝ (subspaceEqMatrix W.carrier).row :=
        subspaceEqMatrix_linearIndependent_rows ⟨x0, hx0_W⟩
      have hex_piv : ∃ e : Fin (Module.finrank ℝ W.carrier) ↪ Fin d,
          ((subspaceEqMatrix W.carrier).submatrix id e).det ≠ 0 :=
        exists_submatrix_det_ne_zero_of_linearIndependent_row _ hLI
      have hstep_if : Module.finrank ℝ W.carrier < d ∧
          ∃ e : Fin (Module.finrank ℝ W.carrier) ↪ Fin d,
            ((subspaceEqMatrix W.carrier).submatrix id e).det ≠ 0 := ⟨hdim_lt, hex_piv⟩
      rw [step0Measure_eq_of_cond ε δ β Lt W hstep_if]
      dsimp only
      set kW := Module.finrank ℝ W.carrier
      set C := subspaceEqMatrix W.carrier
      set g := subspaceEqRhs W.carrier
      set Piv := PivotPartition.ofEmb (Classical.choose hstep_if.2)
      set H := buildElimHomLP U (genRep d U ε δ β) C g Piv Lt
      have hdet : (C.submatrix id Piv.piv).det ≠ 0 := by
        simpa only [Piv, PivotPartition.ofEmb_piv] using Classical.choose_spec hstep_if.2
      have hLt_int : ∀ ab ∈ Lt, IsIntBoundedRow U ab := fun ab hab ↦
        clipIntLP_all_intBounded U P ab (activeList_mem_of_mem L₀ h t hab)
      have hM_eta := margin_bound_homogenized (rep := genRep d U ε δ β) hd hU Lt hLt_int
        W.carrier W.isIntSpan hdim_lt Piv hdet ⟨x0, hx0_nn, hx0_L, hx0_W⟩
      have hM_rho : HasMargin H (zeroMarginRho d U) := by
        rw [hasMargin_iff] at hM_eta ⊢
        obtain ⟨x, hb, hm⟩ := hM_eta
        exact ⟨x, hb, fun _ ha ↦ (zeroMarginRho_le_div_cramerBound_sq hU).trans (hm _ ha)⟩
      set μP := privatePerceptronMainMechanism (d := d - kW + 1) (by omega)
        (zeroMarginRho d U) ε δ β H
      have : IsProbabilityMeasure μP :=
        isProbabilityMeasure_privatePerceptronMain (by omega) hε0 H
      have hutil := privatePerceptronMain_utility (d := d - kW + 1) (by omega)
        (zeroMarginRho_pos hU) (zeroMarginRho_le_one hU) hε0 hδ0 hδ1 hβ0 hβ1 hM_rho
      have hbound_le : percNu (d - kW + 1) (zeroMarginRho d U) ε δ β +
            3 * percSAT (d - kW + 1) (zeroMarginRho d U) ε β ≤ genBPerc d U ε δ β := by
        have h1' := percNu_add_three_sAT_le (d := d - kW + 1) (by omega)
          (zeroMarginRho_pos (d := d) hU) (zeroMarginRho_le_one (d := d) hU)
          hε0 hε1 hδ0 hδ1 hβ0 hβ1
        refine h1'.trans ?_
        rw [genBPerc_eq_formula]
        have hm_le : ((d - kW + 1 : ℕ) : ℝ) ≤ (d : ℝ) + 1 := by
          exact_mod_cast (by omega : d - kW + 1 ≤ d + 1)
        have hlog_le : Real.log (2 * ((d - kW + 1 : ℕ) : ℝ) / (β * δ)) ≤
            Real.log (2 * ((d : ℝ) + 1) / (β * δ)) :=
          Real.log_le_log (by positivity) (div_le_div_of_nonneg_right (by linarith) (by positivity))
        have hlog_nn : 0 ≤ Real.log (2 * ((d - kW + 1 : ℕ) : ℝ) / (β * δ)) := by
          refine Real.log_nonneg ?_
          rw [one_le_div (by positivity)]
          have hm1 : (1 : ℝ) ≤ ((d - kW + 1 : ℕ) : ℝ) := by
            exact_mod_cast (by omega : 1 ≤ d - kW + 1)
          nlinarith
        gcongr
      let GoodY : Set (EuclideanSpace ℝ (Fin (d - kW + 1))) :=
        {y | y ≠ 0 ∧ (violatedCount H y : ℝ) ≤
          percNu (d - kW + 1) (zeroMarginRho d U) ε δ β +
            3 * percSAT (d - kW + 1) (zeroMarginRho d U) ε β}
      have hGoodY_meas : MeasurableSet GoodY := by
        have hv : Measurable (fun y : EuclideanSpace ℝ (Fin (d - kW + 1)) ↦
            (violatedCount H y : ℝ)) := by
          have hL : ∀ A : HomogeneousLP (d - kW + 1),
              Measurable (fun y : EuclideanSpace ℝ (Fin (d - kW + 1)) ↦
                (violatedCount A y : ℝ)) := by
            intro A; induction A with
            | nil =>
              have hnil : (fun y : EuclideanSpace ℝ (Fin (d - kW + 1)) ↦
                    (violatedCount ([] : HomogeneousLP (d - kW + 1)) y : ℝ)) = fun _ ↦ 0 := by
                funext y
                have ha := violatedCount_append ([] : HomogeneousLP (d - kW + 1)) [] y
                simp only [List.nil_append] at ha
                have hz : violatedCount ([] : HomogeneousLP (d - kW + 1)) y = 0 := by omega
                simp [hz]
              rw [hnil]; exact measurable_const
            | cons a tl ih =>
              have hst : (fun y : EuclideanSpace ℝ (Fin (d - kW + 1)) ↦
                    (violatedCount (a :: tl) y : ℝ)) =
                  fun y ↦ (if ⟪a, y⟫ < 0 then (1 : ℝ) else 0) + (violatedCount tl y : ℝ) := by
                funext y
                have hc : a :: tl = [a] ++ tl := rfl
                rw [hc, violatedCount_append, violatedCount_singleton]
                split_ifs <;> simp
              rw [hst]
              have hs : MeasurableSet {y : EuclideanSpace ℝ (Fin (d - kW + 1)) | ⟪a, y⟫ < 0} :=
                measurableSet_lt (continuous_const.inner continuous_id).measurable measurable_const
              exact (Measurable.ite hs measurable_const measurable_const).add ih
          exact hL H
        exact (measurableSet_singleton 0).compl.inter (measurableSet_le hv measurable_const)
      have hlift_meas : Measurable (fun y : EuclideanSpace ℝ (Fin (d - kW + 1)) ↦
          (liftHomSolution C g Piv y, (0 : ℝ), botSubspaceCode d U)) :=
        (measurable_liftHomSolution C g Piv).prodMk (measurable_const.prodMk measurable_const)
      have hpre_sub : (fun y : EuclideanSpace ℝ (Fin (d - kW + 1)) ↦
            (liftHomSolution C g Piv y, (0 : ℝ), botSubspaceCode d U)) ⁻¹'
            {r | ¬ StepGoodAt hU ε δ β L₀ (Fin.snoc h r) k} ⊆ GoodYᶜ := by
        intro y hy hgy
        apply hy
        unfold StepGoodAt
        dsimp only
        simp only [h0, ↓reduceIte]
        intro _
        change (∀ w ∈ (accumW hU (Fin.snoc h _) t).carrier,
              ⟪w, homogenizePoint (stepX (Fin.snoc h _) t)⟫ = 0) ∧
            (∀ j : Fin d, -zeroMarginEta d U ≤ (stepX (Fin.snoc h _) t).ofLp j) ∧
            (((activeList L₀ (Fin.snoc h _) t).filter fun ab ↦
                decB (ab.2 + zeroMarginEta d U < ⟪ab.1, stepX (Fin.snoc h _) t⟫)).length : ℝ) ≤
              genBPerc d U ε δ β
        rw [hact_snoc, hacc_snoc, hx_snoc]
        have hviol_le : (violatedCount H y : ℝ) ≤ genBPerc d U ε δ β := hgy.2.trans hbound_le
        have hviol_lt : violatedCount H y < genRep d U ε δ β := by
          have hlt : (violatedCount H y : ℝ) < (genRep d U ε δ β : ℝ) :=
            lt_of_le_of_lt hviol_le (genBPerc_lt_genRep d U ε δ β)
          exact_mod_cast hlt
        obtain ⟨hCx, hneg, hcnt⟩ := recover_from_homogenized_solution C g Piv hdet Lt hgy.1 hviol_lt
        refine ⟨(subspaceEqMatrix_mulVec_iff W.carrier _).mpr hCx, hneg,
          (Nat.cast_le.mpr hcnt).trans hviol_le⟩
      rw [measureReal_def, Measure.map_apply hlift_meas hfail_meas, ← measureReal_def]
      calc μP.real _ ≤ μP.real GoodYᶜ := measureReal_mono hpre_sub
        _ = 1 - μP.real GoodY := probReal_compl_eq_one_sub hGoodY_meas
        _ ≤ β := by linarith
    · have hempty : {r : StepOut d U | ¬ StepGoodAt hU ε δ β L₀ (Fin.snoc h r) k} = ∅ := by
        ext r
        simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_not]
        unfold StepGoodAt
        dsimp only
        simp only [h0, ↓reduceIte]
        intro hc
        change Module.finrank ℝ (accumW hU (Fin.snoc h r) t).carrier < d ∧
          IterFeas hU L₀ (Fin.snoc h r) t at hc
        rw [IterFeas, hact_snoc, hacc_snoc] at hc
        exact absurd hc hcond
      rw [hempty, measureReal_empty]
      exact hβ0.le
  · by_cases h1 : k % 4 = 1
    · rw [generalStepDist_mod1 hU ε δ β h1]
      rw [h1]; simp only [Nat.one_ne_zero, OfNat.one_ne_ofNat, ↓reduceIte]
      have h4t : 4 * t + 1 = k := by omega
      have hact_snoc : ∀ r, activeList L₀ (Fin.snoc h r) (k / 4) = activeList L₀ h t := fun r ↦
        activeList_snoc L₀ h r (by omega)
      have hx_snoc : ∀ r, stepX (Fin.snoc h r) (k / 4) = stepX h t := fun r ↦
        stepX_snoc_of_lt h r (by omega)
      have hr2_snoc : ∀ r, stepR2 (Fin.snoc h r) (k / 4) = r.2.1 := fun r ↦ stepR2_snoc_eq h r h4t
      have hmap_m : Measurable (fun r : ℝ ↦
          ((0 : EuclideanSpace ℝ (Fin d)), r, botSubspaceCode d U)) :=
        measurable_const.prodMk (measurable_id.prodMk measurable_const)
      rw [measureReal_def, Measure.map_apply hmap_m hfail_meas, ← measureReal_def]
      have hpre : (fun r : ℝ ↦ ((0 : EuclideanSpace ℝ (Fin d)), r, botSubspaceCode d U)) ⁻¹'
          {r | ¬ StepGoodAt hU ε δ β L₀ (Fin.snoc h r) k} =
          {r : ℝ | genLapShift ε δ < |r - ((j2List (U := U) L₀ h t).length : ℝ)|} := by
        ext r
        simp only [Set.mem_preimage, Set.mem_ofPred_eq, StepGoodAt, h1, Nat.one_ne_zero,
          ↓reduceIte, j2List_eq_filter, hact_snoc, hx_snoc, hr2_snoc, not_le]
      rw [hpre]
      exact laplace_two_sided_tail hε0 hδ0 hδ1 _
    · by_cases h2 : k % 4 = 2
      · rw [generalStepDist_mod2 hU ε δ β h2]
        rw [h2]; simp only [OfNat.ofNat_ne_zero, ↓reduceIte]
        have h4t : 4 * t + 2 = k := by omega
        have hact_snoc : ∀ r, activeList L₀ (Fin.snoc h r) (k / 4) = activeList L₀ h t := fun r ↦
          activeList_snoc L₀ h r (by omega)
        have hx_snoc : ∀ r, stepX (Fin.snoc h r) (k / 4) = stepX h t := fun r ↦
          stepX_snoc_of_lt h r (by omega)
        have hW_snoc : ∀ r, stepW (Fin.snoc h r) (k / 4) = r.2.2 := fun r ↦ stepW_snoc_eq h r h4t
        let _ : MeasurableSpace (Submodule ℝ (EuclideanSpace ℝ (Fin (d + 1)))) := ⊤
        set J2 := j2List (U := U) L₀ h t
        have : IsProbabilityMeasure (sanitizeSubspace ε (δ / 2) J2) :=
          isProbabilityMeasure_sanitizeSubspace hε0 J2
        have hutilS := sanitizeSubspace_utility (d := d) hε0 (half_pos hδ0) (by linarith) J2
        set GoodW : Set (Submodule ℝ (EuclideanSpace ℝ (Fin (d + 1)))) :=
          {W | W = Submodule.span ℝ {v | v ∈ J2.map eqToHomVec ∧ v ∈ W} ∧
            (∀ x, SatisfiesSystem J2 x → SatisfiesSystem (canonicalBasisSystem W) x) ∧
            (∀ x, SatisfiesSystem (canonicalBasisSystem W) x →
              (eqViolatedCount J2 x : ℝ) ≤ genBSan d ε δ)}
        have hmap_m : Measurable (fun W : Submodule ℝ (EuclideanSpace ℝ (Fin (d + 1))) ↦
            ((0 : EuclideanSpace ℝ (Fin d)), (0 : ℝ), encodeSubspace U W)) :=
          fun _ _ ↦ trivial
        rw [measureReal_def, Measure.map_apply hmap_m hfail_meas, ← measureReal_def]
        have hpre_sub : (fun W : Submodule ℝ (EuclideanSpace ℝ (Fin (d + 1))) ↦
              ((0 : EuclideanSpace ℝ (Fin d)), (0 : ℝ), encodeSubspace U W)) ⁻¹'
              {r | ¬ StepGoodAt hU ε δ β L₀ (Fin.snoc h r) k} ⊆ GoodWᶜ := by
          intro W hW hgw
          apply hW
          have hW_int : IsIntSpanSubspace U W := by
            refine ⟨{v | v ∈ J2.map eqToHomVec ∧ v ∈ W}, hgw.1, fun v hv ↦ ?_⟩
            obtain ⟨ab, hab, rfl⟩ := List.mem_map.mp hv.1
            have hab_act : ab ∈ activeList L₀ h t := by
              rw [show J2 = j2List L₀ h t from rfl, j2List_eq_filter] at hab
              exact (List.mem_filter.mp hab).1
            have hab_int : IsIntBoundedRow U ab :=
              clipIntLP_all_intBounded U P ab (activeList_mem_of_mem L₀ h t hab_act)
            obtain ⟨aZ, bZ, haZ, hbZ, haU, hbU⟩ := hab_int
            refine ⟨Fin.snoc (fun j ↦ -aZ j) bZ, fun i ↦ ?_, fun i ↦ ?_⟩
            · rw [eqToHomVec_eq_homogenizeRow]
              refine Fin.lastCases ?_ (fun j ↦ ?_) i
              · simp [homogenizeRow_ofLp_last, hbZ]
              · simp [homogenizeRow_ofLp_castSucc, haZ]
            · refine Fin.lastCases ?_ (fun j ↦ ?_) i
              · simpa using hbU
              · simpa using haU j
          have henc : (encodeSubspace U W).carrier = W := encodeSubspace_carrier_of_isIntSpan hW_int
          unfold StepGoodAt
          dsimp only
          simp only [h2, OfNat.ofNat_ne_zero, show (2 : ℕ) ≠ 1 by decide, ↓reduceIte,
            j2List_eq_filter, hact_snoc, hx_snoc, hW_snoc, henc]
          simpa only [J2, j2List_eq_filter] using And.intro hgw.1 hgw.2.2
        have hutilS' : 1 - δ / 2 ≤ (sanitizeSubspace ε (δ / 2) J2).real GoodW := by
          simpa only [GoodW, genBSan_eq_formula] using hutilS
        calc (sanitizeSubspace ε (δ / 2) J2).real _ ≤ (sanitizeSubspace ε (δ / 2) J2).real GoodWᶜ :=
              measureReal_mono hpre_sub
          _ = 1 - (sanitizeSubspace ε (δ / 2) J2).real GoodW := probReal_compl_eq_one_sub trivial
          _ ≤ δ / 2 := by linarith
      · rw [generalStepDist_mod3 hU ε δ β h0 h1 h2]
        simp only [h0, h2, ↓reduceIte]
        have h4t : 4 * t + 3 = k := by omega
        have hact_snoc : ∀ r, activeList L₀ (Fin.snoc h r) (k / 4) = activeList L₀ h t := fun r ↦
          activeList_snoc L₀ h r (by omega)
        have hx_snoc : ∀ r, stepX (Fin.snoc h r) (k / 4) = stepX h t := fun r ↦
          stepX_snoc_of_lt h r (by omega)
        have hr1_snoc : ∀ r, stepR1 (Fin.snoc h r) (k / 4) = r.2.1 := fun r ↦ stepR1_snoc_eq h r h4t
        have hmap_m : Measurable (fun r : ℝ ↦
            ((0 : EuclideanSpace ℝ (Fin d)), r, botSubspaceCode d U)) :=
          measurable_const.prodMk (measurable_id.prodMk measurable_const)
        rw [measureReal_def, Measure.map_apply hmap_m hfail_meas, ← measureReal_def]
        have hpre : (fun r : ℝ ↦ ((0 : EuclideanSpace ℝ (Fin d)), r, botSubspaceCode d U)) ⁻¹'
            {r | ¬ StepGoodAt hU ε δ β L₀ (Fin.snoc h r) k} =
            {r : ℝ | genLapShift ε δ < |r - ((j1List L₀ h t).length : ℝ)|} := by
          ext r
          simp only [Set.mem_preimage, Set.mem_ofPred_eq, StepGoodAt, h0, h1, h2, ↓reduceIte,
            j1List_eq_filter, hact_snoc, hx_snoc, hr1_snoc, not_le]
        rw [hpre]
        exact laplace_two_sided_tail hε0 hδ0 hδ1 _

/-! ### Deterministic Correctness on Good Transcripts and Proposition `lem:general-utility` -/

/-- On a good length-`4 d` transcript `h` for a feasible `U`-bounded LP `L₀`, `extractFrom`
returns a nonnegative vector `x ≥ 0` violating at most
`(d + 1) * genBPerc + d * genBSan + 2 * genLapShift` constraints of `L₀`. -/
private theorem extractFrom_good {d U : ℕ} (hd : 0 < d) (hU : 1 ≤ U) {ε δ β : ℝ}
    (hε0 : 0 < ε) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1)
    {L₀ : GeneralLP d} (hL₀_int : ∀ ab ∈ L₀, IsIntBoundedRow U ab)
    (hfeas0 : ∃ x : EuclideanSpace ℝ (Fin d),
      (∀ j, 0 ≤ x.ofLp j) ∧ generalViolatedCount L₀ x = 0)
    {h : Fin (4 * d) → StepOut d U}
    (hgood : h ∈ GoodPrefix hU ε δ β L₀ (4 * d)) :
    let x := extractFrom hU ε δ β h d
    (∀ j : Fin d, 0 ≤ x.ofLp j) ∧
      (generalViolatedCount L₀ x : ℝ) ≤
        ((d : ℝ) + 1) * genBPerc d U ε δ β + (d : ℝ) * genBSan d ε δ +
          2 * genLapShift ε δ := by
  have hBP_nn : 0 ≤ genBPerc d U ε δ β := genBPerc_nonneg hε0
  have hBS_nn : 0 ≤ genBSan d ε δ := by
    rw [genBSan_eq_formula]
    have hlog_nn : 0 ≤ Real.log (4 * ((d : ℝ) + 1) / (δ / 2)) := by
      refine Real.log_nonneg ?_
      rw [one_le_div (by positivity)]; linarith
    positivity
  have hLap_nn : 0 ≤ genLapShift ε δ := genLapShift_nonneg hε0 hδ0 hδ1
  have hg0 : ∀ t < d, Module.finrank ℝ (accumW hU h t).carrier < d → IterFeas hU L₀ h t →
      (∀ w ∈ (accumW hU h t).carrier, ⟪w, homogenizePoint (stepX h t)⟫ = 0) ∧
      (∀ j : Fin d, -zeroMarginEta d U ≤ (stepX h t).ofLp j) ∧
      (((activeList L₀ h t).filter fun ab ↦
          decB (ab.2 + zeroMarginEta d U < ⟪ab.1, stepX h t⟫)).length : ℝ) ≤
        genBPerc d U ε δ β := by
    intro t ht hdim hfe
    have hst := hgood ⟨4 * t, by omega⟩
    have hdiv : (4 * t) / 4 = t := by omega
    have hmod : (4 * t) % 4 = 0 := by omega
    unfold StepGoodAt at hst
    dsimp only at hst
    rw [hdiv, hmod] at hst
    simp only [↓reduceIte] at hst
    exact hst ⟨hdim, hfe⟩
  have hg1 : ∀ t < d, |stepR2 h t - ((j2List (U := U) L₀ h t).length : ℝ)| ≤ genLapShift ε δ := by
    intro t ht
    have hst := hgood ⟨4 * t + 1, by omega⟩
    have hdiv : (4 * t + 1) / 4 = t := by omega
    have hmod : (4 * t + 1) % 4 = 1 := by omega
    unfold StepGoodAt at hst
    dsimp only at hst
    rw [hdiv, hmod] at hst
    simpa using hst
  have hg2 : ∀ t < d,
      (stepW h t).carrier =
          Submodule.span ℝ {v | v ∈ (j2List (U := U) L₀ h t).map eqToHomVec ∧
            v ∈ (stepW h t).carrier} ∧
        ∀ x : EuclideanSpace ℝ (Fin d),
          SatisfiesSystem (canonicalBasisSystem (stepW h t).carrier) x →
            (eqViolatedCount (j2List (U := U) L₀ h t) x : ℝ) ≤ genBSan d ε δ := by
    intro t ht
    have hst := hgood ⟨4 * t + 2, by omega⟩
    have hdiv : (4 * t + 2) / 4 = t := by omega
    have hmod : (4 * t + 2) % 4 = 2 := by omega
    unfold StepGoodAt at hst
    dsimp only at hst
    rw [hdiv, hmod] at hst
    simpa using hst
  have hg3 : ∀ t < d, |stepR1 h t - ((j1List L₀ h t).length : ℝ)| ≤ genLapShift ε δ := by
    intro t ht
    have hst := hgood ⟨4 * t + 3, by omega⟩
    have hdiv : (4 * t + 3) / 4 = t := by omega
    have hmod : (4 * t + 3) % 4 = 3 := by omega
    unfold StepGoodAt at hst
    dsimp only at hst
    rw [hdiv, hmod] at hst
    simpa using hst
  have hfeas_step : ∀ t < d, Module.finrank ℝ (accumW hU h t).carrier < d → IterFeas hU L₀ h t →
      IterFeas hU L₀ h (t + 1) := by
    intro t ht hdim hfe
    obtain ⟨hxW, hx_neg, _⟩ := hg0 t ht hdim hfe
    have hJ1_int : ∀ ab ∈ j1List L₀ h t, IsIntBoundedRow U ab := fun ab hab ↦ by
      rw [j1List_eq_filter] at hab
      exact hL₀_int ab (activeList_mem_of_mem L₀ h t (List.mem_filter.mp hab).1)
    have hJ2_int : ∀ ab ∈ j2List (U := U) L₀ h t, IsIntBoundedRow U ab := fun ab hab ↦ by
      rw [j2List_eq_filter] at hab
      exact hL₀_int ab (activeList_mem_of_mem L₀ h t (List.mem_filter.mp hab).1)
    have hx1 : ∀ ab ∈ j1List L₀ h t, ⟪ab.1, stepX h t⟫ ≤ ab.2 := fun ab hab ↦ by
      rw [j1List_eq_filter] at hab
      exact decB_eq_true.mp (List.mem_filter.mp hab).2
    have hx2 : ∀ ab ∈ j2List (U := U) L₀ h t,
        ab.2 ≤ ⟪ab.1, stepX h t⟫ ∧ ⟪ab.1, stepX h t⟫ ≤ ab.2 + zeroMarginEta d U := fun ab hab ↦ by
      rw [j2List_eq_filter] at hab
      have h' := decB_eq_true.mp (List.mem_filter.mp hab).2
      exact ⟨h'.1.le, h'.2⟩
    obtain ⟨x', hx'_nn, hx'_zero, hx'_J1, hx'_J2, hx'_W⟩ :=
      tight_constraint_generalLP hU (j1List L₀ h t) (j2List (U := U) L₀ h t)
        hJ1_int hJ2_int (accumW hU h t).carrier (accumW hU h t).isIntSpan
        hx1 hx2 hxW hx_neg
    refine ⟨x', hx'_nn, by rw [activeList_succ]; exact hx'_J1, ?_⟩
    have h_stepW : ∀ w ∈ (stepW h t).carrier, ⟪w, homogenizePoint x'⟫ = 0 := by
      intro w hw
      rw [(hg2 t ht).1] at hw
      refine Submodule.span_induction ?_ (by simp) (fun a b _ _ ha hb ↦ by
          rw [inner_add_left, ha, hb, add_zero])
        (fun c a _ ha ↦ by rw [real_inner_smul_left, ha, mul_zero]) hw
      intro v hv
      obtain ⟨ab, hab, rfl⟩ := List.mem_map.mp hv.1
      rw [eqToHomVec_eq_homogenizeRow, inner_homogenizeRow_homogenizePoint, hx'_J2 ab hab, sub_self]
    have h_negW : ∀ w ∈ (negCoordsSubspaceCode hU (stepX h t)).carrier,
        ⟪w, homogenizePoint x'⟫ = 0 := by
      intro w hw
      rw [negCoordsSubspaceCode_carrier] at hw
      refine Submodule.span_induction ?_ (by simp) (fun a b _ _ ha hb ↦ by
          rw [inner_add_left, ha, hb, add_zero])
        (fun c a _ ha ↦ by rw [real_inner_smul_left, ha, mul_zero]) hw
      rintro v ⟨j, hj, rfl⟩
      rw [eqToHomVec_eq_homogenizeRow, inner_homogenizeRow_homogenizePoint,
          EuclideanSpace.inner_single_left, hx'_zero j hj]
      simp
    intro w hw
    rw [accumW_succ_carrier] at hw
    obtain ⟨u, hu, v, hv, rfl⟩ := Submodule.mem_sup.mp hw
    obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.mp hu
    rw [inner_add_left, inner_add_left, hx'_W a ha, h_stepW b hb, h_negW v hv]
    ring
  have hviol_step : ∀ t < d, Module.finrank ℝ (accumW hU h t).carrier < d → IterFeas hU L₀ h t →
      ∀ z : EuclideanSpace ℝ (Fin d),
        (∀ w ∈ (accumW hU h (t + 1)).carrier, ⟪w, homogenizePoint z⟫ = 0) →
        (generalViolatedCount (activeList L₀ h t) z : ℝ) ≤
          (generalViolatedCount (activeList L₀ h (t + 1)) z : ℝ) +
            genBPerc d U ε δ β + genBSan d ε δ := by
    intro t ht hdim hfe z hzW
    obtain ⟨_, _, hBP⟩ := hg0 t ht hdim hfe
    have hstepW_le : (stepW h t).carrier ≤ (accumW hU h (t + 1)).carrier := by
      rw [accumW_succ_carrier]; exact le_sup_right.trans le_sup_left
    have hz_san : SatisfiesSystem (canonicalBasisSystem (stepW h t).carrier) z :=
      (satisfiesSystem_canonicalBasisSystem_iff _ _).mpr fun w hw ↦ hzW w (hstepW_le hw)
    have hBS := (hg2 t ht).2 z hz_san
    set Lt := activeList L₀ h t
    have htri := length_filter_le_three Lt
      (fun ab ↦ decB (ab.2 < ⟪ab.1, z⟫))
      (fun ab ↦ decB (⟪ab.1, stepX h t⟫ ≤ ab.2 ∧ ab.2 < ⟪ab.1, z⟫))
      (fun ab ↦ decB ((ab.2 < ⟪ab.1, stepX h t⟫ ∧
          ⟪ab.1, stepX h t⟫ ≤ ab.2 + zeroMarginEta d U) ∧ ab.2 < ⟪ab.1, z⟫))
      (fun ab ↦ decB (ab.2 + zeroMarginEta d U < ⟪ab.1, stepX h t⟫))
      (fun ab _ hp ↦ by
        have hlt := decB_eq_true.mp hp
        by_cases h1 : ⟪ab.1, stepX h t⟫ ≤ ab.2
        · exact Or.inl (decB_eq_true.mpr ⟨h1, hlt⟩)
        · by_cases h2 : ⟪ab.1, stepX h t⟫ ≤ ab.2 + zeroMarginEta d U
          · exact Or.inr (Or.inl (decB_eq_true.mpr ⟨⟨lt_of_not_ge h1, h2⟩, hlt⟩))
          · exact Or.inr (Or.inr (decB_eq_true.mpr (lt_of_not_ge h2))))
    have h1_eq : (Lt.filter fun ab ↦ decB (⟪ab.1, stepX h t⟫ ≤ ab.2 ∧ ab.2 < ⟪ab.1, z⟫)).length =
        generalViolatedCount (activeList L₀ h (t + 1)) z := by
      rw [generalViolatedCount_eq_filter_decB, activeList_succ, j1List_eq_filter]
      rw [List.filter_filter]
      congr 1; exact List.filter_congr fun ab _ ↦ decB_and _ _
    have h2_le : (Lt.filter fun ab ↦ decB ((ab.2 < ⟪ab.1, stepX h t⟫ ∧
          ⟪ab.1, stepX h t⟫ ≤ ab.2 + zeroMarginEta d U) ∧ ab.2 < ⟪ab.1, z⟫)).length ≤
        eqViolatedCount (j2List (U := U) L₀ h t) z := by
      have hfil : (Lt.filter fun ab ↦ decB ((ab.2 < ⟪ab.1, stepX h t⟫ ∧
              ⟪ab.1, stepX h t⟫ ≤ ab.2 + zeroMarginEta d U) ∧ ab.2 < ⟪ab.1, z⟫)) =
          (j2List (U := U) L₀ h t).filter fun ab ↦ decB (ab.2 < ⟪ab.1, z⟫) := by
        rw [j2List_eq_filter, List.filter_filter]
        exact List.filter_congr fun ab _ ↦ decB_and _ _
      rw [hfil]
      exact length_filter_le_eqViolatedCount _ _ _ fun ab _ hab ↦
        ne_of_gt (decB_eq_true.mp hab)
    have hcast : (generalViolatedCount Lt z : ℝ) ≤
        (generalViolatedCount (activeList L₀ h (t + 1)) z : ℝ) +
          (eqViolatedCount (j2List (U := U) L₀ h t) z : ℝ) +
          ((Lt.filter fun r ↦ decB (r.2 + zeroMarginEta d U < ⟪r.1, stepX h t⟫)).length : ℝ) := by
      have hnat : generalViolatedCount Lt z ≤
          generalViolatedCount (activeList L₀ h (t + 1)) z +
            eqViolatedCount (j2List (U := U) L₀ h t) z +
            (Lt.filter fun ab ↦ decB (ab.2 + zeroMarginEta d U < ⟪ab.1, stepX h t⟫)).length := by
        rw [generalViolatedCount_eq_filter_decB]; omega
      exact_mod_cast hnat
    linarith
  have hdim_step : ∀ t < d, Module.finrank ℝ (accumW hU h t).carrier < d → IterFeas hU L₀ h t →
      ¬ ((∀ j : Fin d, 0 ≤ (stepX h t).ofLp j) ∧
          stepR2 h t ≤ genBSan d ε δ + genLapShift ε δ) →
      Module.finrank ℝ (accumW hU h t).carrier <
        Module.finrank ℝ (accumW hU h (t + 1)).carrier := by
    intro t ht hdim hfe hnot7
    obtain ⟨hxW, _, _⟩ := hg0 t ht hdim hfe
    refine Submodule.finrank_strictMono (lt_of_le_of_ne (accumW_mono hU h (Nat.le_succ t)) ?_)
    intro heq
    by_cases hnn : ∀ j : Fin d, 0 ≤ (stepX h t).ofLp j
    · have hr2_gt : genBSan d ε δ + genLapShift ε δ < stepR2 h t := by
        by_contra hle; exact hnot7 ⟨hnn, not_lt.mp hle⟩
      have hJ2_gt : genBSan d ε δ < ((j2List (U := U) L₀ h t).length : ℝ) := by
        have := (abs_le.mp (hg1 t ht)).2; linarith
      have hstepW_le : (stepW h t).carrier ≤ (accumW hU h t).carrier := by
        rw [heq, accumW_succ_carrier]; exact le_sup_right.trans le_sup_left
      have hsat : SatisfiesSystem (canonicalBasisSystem (stepW h t).carrier) (stepX h t) :=
        (satisfiesSystem_canonicalBasisSystem_iff _ _).mpr fun w hw ↦ hxW w (hstepW_le hw)
      have hBS := (hg2 t ht).2 (stepX h t) hsat
      have heq_all : eqViolatedCount (j2List (U := U) L₀ h t) (stepX h t) =
          (j2List (U := U) L₀ h t).length := by
        refine eqViolatedCount_eq_length_of_forall_ne _ _ fun ab hab ↦ ?_
        rw [j2List_eq_filter] at hab
        exact ne_of_gt (decB_eq_true.mp (List.mem_filter.mp hab).2).1
      rw [heq_all] at hBS
      linarith
    · push Not at hnn
      obtain ⟨j, hj⟩ := hnn
      let v := eqToHomVec (EuclideanSpace.single j (1 : ℝ), 0)
      have hv_mem : v ∈ (accumW hU h (t + 1)).carrier := by
        rw [accumW_succ_carrier]
        exact Submodule.mem_sup_right
          (by rw [negCoordsSubspaceCode_carrier]; exact Submodule.subset_span ⟨j, hj, rfl⟩)
      rw [← heq] at hv_mem
      have h0 := hxW v hv_mem
      dsimp only [v] at h0
      rw [eqToHomVec_eq_homogenizeRow, inner_homogenizeRow_homogenizePoint,
          EuclideanSpace.inner_single_left] at h0
      simp only [map_one, one_mul, zero_sub, neg_eq_zero] at h0
      linarith
  have hmain : ∀ n : ℕ, 1 ≤ n → n ≤ d →
      let t := d - n
      IterFeas hU L₀ h t →
      t ≤ Module.finrank ℝ (accumW hU h t).carrier →
      (∀ z : EuclideanSpace ℝ (Fin d),
        (∀ w ∈ (accumW hU h t).carrier, ⟪w, homogenizePoint z⟫ = 0) →
        (generalViolatedCount L₀ z : ℝ) ≤
          (generalViolatedCount (activeList L₀ h t) z : ℝ) +
            (t : ℝ) * (genBPerc d U ε δ β + genBSan d ε δ)) →
      (∀ j : Fin d, 0 ≤ (extractFrom hU ε δ β h n).ofLp j) ∧
        (generalViolatedCount L₀ (extractFrom hU ε δ β h n) : ℝ) ≤
          ((d : ℝ) + 1) * genBPerc d U ε δ β + (d : ℝ) * genBSan d ε δ +
            2 * genLapShift ε δ := by
    intro n
    induction n with
    | zero => intro h1; omega
    | succ n ih =>
      intro _ hn_le
      dsimp only
      set t := d - (n + 1)
      have ht_lt : t < d := by omega
      intro hfe hdim_lb hacc_viol
      rw [extractFrom_succ]
      dsimp only
      split_ifs with h1b h2b h3b
      · have h1 : d ≤ Module.finrank ℝ (accumW hU h t).carrier := decB_eq_true.mp h1b
        obtain ⟨xStar, hxStar_nn, hxStar_act, hxStar_W⟩ := hfe
        set xP := pickNonnegSol (accumW hU h t)
        have hpick := pickNonnegSol_spec (accumW hU h t) ⟨xStar, hxStar_nn, hxStar_W⟩
        have heq_x : xP = xStar :=
          eq_of_orth_of_finrank_ge (accumW hU h t).carrier h1 hpick.2 hxStar_W
        have hv0 : generalViolatedCount (activeList L₀ h t) xP = 0 := by
          rw [heq_x, generalViolatedCount_eq_zero_iff]; exact hxStar_act
        refine ⟨hpick.1, ?_⟩
        have h1' := hacc_viol xP hpick.2
        rw [hv0, Nat.cast_zero, zero_add] at h1'
        have ht_le : (t : ℝ) ≤ (d : ℝ) := by exact_mod_cast ht_lt.le
        nlinarith
      · have h1 : ¬ d ≤ Module.finrank ℝ (accumW hU h t).carrier := mt decB_eq_true.mpr h1b
        have h2 : (∀ j : Fin d, 0 ≤ (stepX h t).ofLp j) ∧
            stepR2 h t ≤ genBSan d ε δ + genLapShift ε δ := decB_eq_true.mp h2b
        have hdim_lt : Module.finrank ℝ (accumW hU h t).carrier < d := lt_of_not_ge h1
        obtain ⟨hxW, _, hBP⟩ := hg0 t ht_lt hdim_lt hfe
        have hJ2_le : ((j2List (U := U) L₀ h t).length : ℝ) ≤
            genBSan d ε δ + 2 * genLapShift ε δ := by
          have := (abs_le.mp (hg1 t ht_lt)).1; linarith [h2.2]
        have hact_v : (generalViolatedCount (activeList L₀ h t) (stepX h t) : ℝ) ≤
            genBPerc d U ε δ β + genBSan d ε δ + 2 * genLapShift ε δ := by
          set Lt := activeList L₀ h t
          have htri := length_filter_le_three Lt
            (fun ab ↦ decB (ab.2 < ⟪ab.1, stepX h t⟫))
            (fun _ ↦ false)
            (fun ab ↦ decB (ab.2 < ⟪ab.1, stepX h t⟫ ∧
                ⟪ab.1, stepX h t⟫ ≤ ab.2 + zeroMarginEta d U))
            (fun ab ↦ decB (ab.2 + zeroMarginEta d U < ⟪ab.1, stepX h t⟫))
            (fun ab _ hp ↦ by
              have hlt := decB_eq_true.mp hp
              by_cases hle : ⟪ab.1, stepX h t⟫ ≤ ab.2 + zeroMarginEta d U
              · exact Or.inr (Or.inl (decB_eq_true.mpr ⟨hlt, hle⟩))
              · exact Or.inr (Or.inr (decB_eq_true.mpr (lt_of_not_ge hle))))
          have hnil : (Lt.filter fun _ ↦ false).length = 0 := by simp
          have hj2_eq : (j2List (U := U) L₀ h t).length =
              (Lt.filter fun ab ↦ decB (ab.2 < ⟪ab.1, stepX h t⟫ ∧
                ⟪ab.1, stepX h t⟫ ≤ ab.2 + zeroMarginEta d U)).length := by
            rw [j2List_eq_filter]
          have hnat : generalViolatedCount Lt (stepX h t) ≤
              (j2List (U := U) L₀ h t).length +
                (Lt.filter fun r ↦ decB (r.2 + zeroMarginEta d U < ⟪r.1, stepX h t⟫)).length := by
            rw [generalViolatedCount_eq_filter_decB, hj2_eq]; omega
          have hcast : (generalViolatedCount Lt (stepX h t) : ℝ) ≤
              ((j2List (U := U) L₀ h t).length : ℝ) +
                ((Lt.filter fun ab ↦
                  decB (ab.2 + zeroMarginEta d U < ⟪ab.1, stepX h t⟫)).length : ℝ) := by
            exact_mod_cast hnat
          linarith
        refine ⟨h2.1, ?_⟩
        have h1' := hacc_viol (stepX h t) hxW
        have ht1 : (t : ℝ) + 1 ≤ (d : ℝ) := by exact_mod_cast (by omega : t + 1 ≤ d)
        nlinarith
      · have h1 : ¬ d ≤ Module.finrank ℝ (accumW hU h t).carrier := mt decB_eq_true.mpr h1b
        have h3 : d ≤ Module.finrank ℝ (accumW hU h (t + 1)).carrier ∨
            stepR1 h t < genBPerc d U ε δ β + genLapShift ε δ := decB_eq_true.mp h3b
        have hdim_lt : Module.finrank ℝ (accumW hU h t).carrier < d := lt_of_not_ge h1
        have hfe1 := hfeas_step t ht_lt hdim_lt hfe
        obtain ⟨xStar, hxStar_nn, hxStar_act, hxStar_W⟩ := hfe1
        set xP := pickNonnegSol (accumW hU h (t + 1))
        have hpick := pickNonnegSol_spec (accumW hU h (t + 1)) ⟨xStar, hxStar_nn, hxStar_W⟩
        have hviol_t1 : (generalViolatedCount L₀ xP : ℝ) ≤
            (generalViolatedCount (activeList L₀ h (t + 1)) xP : ℝ) +
              ((t : ℝ) + 1) * (genBPerc d U ε δ β + genBSan d ε δ) := by
          have h0 := hacc_viol xP (fun w hw ↦ hpick.2 w (accumW_mono hU h (Nat.le_succ t) hw))
          have hstep := hviol_step t ht_lt hdim_lt hfe xP hpick.2
          linarith
        refine ⟨hpick.1, ?_⟩
        have ht1 : (t : ℝ) + 1 ≤ (d : ℝ) := by exact_mod_cast (by omega : t + 1 ≤ d)
        rcases h3 with h3_dim | h3_r1
        · have heq_x : xP = xStar :=
            eq_of_orth_of_finrank_ge (accumW hU h (t + 1)).carrier h3_dim hpick.2 hxStar_W
          have hv0 : generalViolatedCount (activeList L₀ h (t + 1)) xP = 0 := by
            rw [heq_x, generalViolatedCount_eq_zero_iff]; exact hxStar_act
          rw [hv0, Nat.cast_zero, zero_add] at hviol_t1; nlinarith
        · have hJ1_le : ((activeList L₀ h (t + 1)).length : ℝ) ≤
              genBPerc d U ε δ β + 2 * genLapShift ε δ := by
            have := (abs_le.mp (hg3 t ht_lt)).1; rw [activeList_succ]; linarith
          have hv_le : (generalViolatedCount (activeList L₀ h (t + 1)) xP : ℝ) ≤
              ((activeList L₀ h (t + 1)).length : ℝ) :=
            Nat.cast_le.mpr (generalViolatedCount_le_length _ _)
          nlinarith
      · have h1 : ¬ d ≤ Module.finrank ℝ (accumW hU h t).carrier := mt decB_eq_true.mpr h1b
        have h2 : ¬ ((∀ j : Fin d, 0 ≤ (stepX h t).ofLp j) ∧
            stepR2 h t ≤ genBSan d ε δ + genLapShift ε δ) := fun hc ↦ h2b (decB_eq_true.mpr hc)
        have h3 : ¬ (d ≤ Module.finrank ℝ (accumW hU h (t + 1)).carrier ∨
            stepR1 h t < genBPerc d U ε δ β + genLapShift ε δ) := fun hc ↦ h3b (decB_eq_true.mpr hc)
        have hdim_lt : Module.finrank ℝ (accumW hU h t).carrier < d := lt_of_not_ge h1
        have hdim_prog := hdim_step t ht_lt hdim_lt hfe h2
        have hdim1_lb : t + 1 ≤ Module.finrank ℝ (accumW hU h (t + 1)).carrier := by omega
        by_cases hn0 : n = 0
        · exfalso
          apply h3
          left; omega
        · have ht1_eq : d - n = t + 1 := by omega
          have hfe1 := hfeas_step t ht_lt hdim_lt hfe
          have hacc1 : ∀ z : EuclideanSpace ℝ (Fin d),
              (∀ w ∈ (accumW hU h (t + 1)).carrier, ⟪w, homogenizePoint z⟫ = 0) →
              (generalViolatedCount L₀ z : ℝ) ≤
                (generalViolatedCount (activeList L₀ h (t + 1)) z : ℝ) +
                  ((t + 1 : ℕ) : ℝ) * (genBPerc d U ε δ β + genBSan d ε δ) := by
            intro z hz
            have h0 := hacc_viol z (fun w hw ↦ hz w (accumW_mono hU h (Nat.le_succ t) hw))
            have hstep := hviol_step t ht_lt hdim_lt hfe z hz
            push_cast; linarith
          have hih := ih (by omega) (by omega)
          dsimp only at hih
          rw [ht1_eq] at hih
          exact hih hfe1 hdim1_lb hacc1
  obtain ⟨x0, hx0_nn, hx0_v0⟩ := hfeas0
  have hfe0 : IterFeas hU L₀ h 0 := by
    refine ⟨x0, hx0_nn, ?_, fun w hw ↦ by
      rw [accumW_zero, botSubspaceCode_carrier] at hw
      have hw0 : w = 0 := by simpa using hw
      simp [hw0]⟩
    rw [activeList_zero]; exact (generalViolatedCount_eq_zero_iff L₀ x0).mp hx0_v0
  have h0 := hmain d hd le_rfl
  dsimp only at h0
  rw [Nat.sub_self] at h0
  exact h0 hfe0 (Nat.zero_le _) fun z _ ↦ by simp [activeList_zero]

/-- Elementary algebraic bound for Proposition `lem:general-utility`, bounding the combined
violation budget by `2 · 10¹⁰ · (d^{7/2} / ε) √(log(2 d U)) log²(2 d / (β δ))`. -/
private theorem gen_utility_bound_le {d U : ℕ} (hd : 0 < d) (hU : 1 ≤ U) {ε δ β : ℝ}
    (hε0 : 0 < ε) (hε1 : ε ≤ 1) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) (hβ0 : 0 < β) (hβ1 : β ≤ 1) :
    ((d : ℝ) + 1) * genBPerc d U ε δ β + (d : ℝ) * genBSan d ε δ + 2 * genLapShift ε δ ≤
      (2 * 10 ^ 10 : ℝ) * ((d : ℝ) ^ (7 / 2 : ℝ) / ε) *
        Real.sqrt (Real.log (2 * (d : ℝ) * (U : ℝ))) *
        (Real.log (2 * (d : ℝ) / (β * δ))) ^ 2 := by
  have hd1 : (1 : ℝ) ≤ d := Nat.one_le_cast.mpr hd
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  have hU1 : (1 : ℝ) ≤ U := Nat.one_le_cast.mpr hU
  set LU := Real.log (2 * (d : ℝ) * (U : ℝ))
  set Ld := Real.log (2 * (d : ℝ) / (β * δ))
  have hlog2 : (1 / 2 : ℝ) ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
  have hLU_ge : (1 / 2 : ℝ) ≤ LU := by
    calc (1 / 2 : ℝ) ≤ Real.log 2 := hlog2
      _ ≤ Real.log (2 * (d : ℝ) * (U : ℝ)) := Real.log_le_log two_pos (by nlinarith)
  have hLd_ge : (1 / 2 : ℝ) ≤ Ld := by
    calc (1 / 2 : ℝ) ≤ Real.log 2 := hlog2
      _ ≤ Real.log (2 * (d : ℝ) / (β * δ)) := by
          refine Real.log_le_log two_pos ?_
          rw [le_div_iff₀ (by positivity)]
          have hbd : β * δ ≤ 1 := by nlinarith
          nlinarith
  have hLd_sq : Ld ≤ 2 * Ld ^ 2 := by
    have := mul_le_mul_of_nonneg_right hLd_ge (by linarith : (0 : ℝ) ≤ Ld)
    linarith
  have hsqLU_ge : (1 / 2 : ℝ) ≤ Real.sqrt LU := by
    calc (1 / 2 : ℝ) = Real.sqrt ((1 / 2 : ℝ) ^ 2) := (Real.sqrt_sq (by norm_num)).symm
      _ ≤ Real.sqrt LU := Real.sqrt_le_sqrt (by linarith)
  have hX_ge2 : (2 : ℝ) ≤ 2 * (d : ℝ) / (β * δ) := by
    rw [le_div_iff₀ (by positivity)]
    have hbd : β * δ ≤ 1 := by nlinarith
    nlinarith
  have hd_pow : (d : ℝ) ^ (3 : ℕ) * Real.sqrt (d : ℝ) = (d : ℝ) ^ (7 / 2 : ℝ) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast (d : ℝ) 3, ← Real.rpow_add hd_pos]
    norm_num
  have hd3_le : (d : ℝ) ^ (3 : ℕ) ≤ (d : ℝ) ^ (7 / 2 : ℝ) := by
    rw [← hd_pow]
    have hsqd : (1 : ℝ) ≤ Real.sqrt (d : ℝ) := by
      calc (1 : ℝ) = Real.sqrt 1 := Real.sqrt_one.symm
        _ ≤ Real.sqrt (d : ℝ) := Real.sqrt_le_sqrt hd1
    nlinarith [pow_nonneg hd_pos.le 3]
  have ht1 : ((d : ℝ) + 1) * genBPerc d U ε δ β ≤
      (128 * 10 ^ 8 : ℝ) * ((d : ℝ) ^ (7 / 2 : ℝ) / ε) * Real.sqrt LU * Ld ^ 2 := by
    rw [genBPerc_eq_formula]
    have hsq_rho : Real.sqrt (Real.log (2 / zeroMarginRho d U)) ≤
        4 * Real.sqrt (d : ℝ) * Real.sqrt LU := by
      calc Real.sqrt (Real.log (2 / zeroMarginRho d U))
          ≤ Real.sqrt (16 * (d : ℝ) * LU) :=
            Real.sqrt_le_sqrt (log_two_div_zeroMarginRho_le hd hU)
        _ = Real.sqrt (16 * (d : ℝ)) * Real.sqrt LU := Real.sqrt_mul (by positivity) _
        _ = Real.sqrt 16 * Real.sqrt (d : ℝ) * Real.sqrt LU := by
            rw [Real.sqrt_mul (by norm_num)]
        _ = 4 * Real.sqrt (d : ℝ) * Real.sqrt LU := by
            rw [show (16 : ℝ) = 4 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    have hlog_bd : Real.log (2 * ((d : ℝ) + 1) / (β * δ)) ≤ 2 * Ld := by
      have harg : 2 * ((d : ℝ) + 1) / (β * δ) ≤ (2 * (d : ℝ) / (β * δ)) ^ 2 := by
        have h1 : 2 * ((d : ℝ) + 1) / (β * δ) ≤ 2 * (2 * (d : ℝ) / (β * δ)) := by
          rw [← mul_div_assoc]
          exact div_le_div_of_nonneg_right (by linarith) (by positivity)
        nlinarith
      calc Real.log (2 * ((d : ℝ) + 1) / (β * δ))
          ≤ Real.log ((2 * (d : ℝ) / (β * δ)) ^ 2) := Real.log_le_log (by positivity) harg
        _ = 2 * Ld := by rw [Real.log_pow]; push_cast; rfl
    have hlog_nn : 0 ≤ Real.log (2 * ((d : ℝ) + 1) / (β * δ)) := by
      refine Real.log_nonneg ?_
      rw [one_le_div (by positivity)]
      have hbd : β * δ ≤ 1 := by nlinarith
      nlinarith
    have hlog_sq : (Real.log (2 * ((d : ℝ) + 1) / (β * δ))) ^ 2 ≤ 4 * Ld ^ 2 := by
      have := pow_le_pow_left₀ hlog_nn hlog_bd 2; linarith
    have hmul_base : ((d : ℝ) + 1) * ((10 ^ 8 : ℝ) * (((d : ℝ) + 1) ^ 2 / ε)) ≤
        (8 * 10 ^ 8 : ℝ) * ((d : ℝ) ^ (3 : ℕ) / ε) := by
      have hsq : ((d : ℝ) + 1) ^ 2 ≤ 4 * (d : ℝ) ^ 2 := by nlinarith
      have h1 : ((d : ℝ) + 1) * ((d : ℝ) + 1) ^ 2 ≤ (2 * (d : ℝ)) * (4 * (d : ℝ) ^ 2) :=
        mul_le_mul (by linarith) hsq (by positivity) (by positivity)
      have h1' : ((d : ℝ) + 1) * ((d : ℝ) + 1) ^ 2 ≤ 8 * (d : ℝ) ^ (3 : ℕ) := by linarith
      calc ((d : ℝ) + 1) * ((10 ^ 8 : ℝ) * (((d : ℝ) + 1) ^ 2 / ε))
          = (10 ^ 8 : ℝ) * (((d : ℝ) + 1) * ((d : ℝ) + 1) ^ 2) / ε := by ring
        _ ≤ (10 ^ 8 : ℝ) * (8 * (d : ℝ) ^ (3 : ℕ)) / ε := by gcongr
        _ = (8 * 10 ^ 8 : ℝ) * ((d : ℝ) ^ (3 : ℕ) / ε) := by ring
    calc ((d : ℝ) + 1) *
          ((10 ^ 8 : ℝ) * (((d : ℝ) + 1) ^ 2 / ε) *
            Real.sqrt (Real.log (2 / zeroMarginRho d U)) *
            (Real.log (2 * ((d : ℝ) + 1) / (β * δ))) ^ 2)
        = (((d : ℝ) + 1) * ((10 ^ 8 : ℝ) * (((d : ℝ) + 1) ^ 2 / ε))) *
            Real.sqrt (Real.log (2 / zeroMarginRho d U)) *
            (Real.log (2 * ((d : ℝ) + 1) / (β * δ))) ^ 2 := by ring
      _ ≤ ((8 * 10 ^ 8 : ℝ) * ((d : ℝ) ^ (3 : ℕ) / ε)) *
            (4 * Real.sqrt (d : ℝ) * Real.sqrt LU) * (4 * Ld ^ 2) := by
            refine mul_le_mul (mul_le_mul hmul_base hsq_rho (Real.sqrt_nonneg _) (by positivity))
              hlog_sq (sq_nonneg _) (by positivity)
      _ = (128 * 10 ^ 8 : ℝ) * (((d : ℝ) ^ (3 : ℕ) * Real.sqrt (d : ℝ)) / ε) *
            Real.sqrt LU * Ld ^ 2 := by ring
      _ = (128 * 10 ^ 8 : ℝ) * ((d : ℝ) ^ (7 / 2 : ℝ) / ε) * Real.sqrt LU * Ld ^ 2 := by
            rw [hd_pow]
  have ht2 : (d : ℝ) * genBSan d ε δ ≤
      (864 : ℝ) * ((d : ℝ) ^ (7 / 2 : ℝ) / ε) * Real.sqrt LU * Ld ^ 2 := by
    rw [genBSan_eq_formula]
    have hlog_san : Real.log (4 * ((d : ℝ) + 1) / (δ / 2)) ≤ 4 * Ld := by
      have harg : 4 * ((d : ℝ) + 1) / (δ / 2) ≤ (2 * (d : ℝ) / (β * δ)) ^ 4 := by
        have h1 : 4 * ((d : ℝ) + 1) / (δ / 2) ≤ 8 * (2 * (d : ℝ) / (β * δ)) := by
          have hbd : 2 * (d : ℝ) / δ ≤ 2 * (d : ℝ) / (β * δ) :=
            div_le_div_of_nonneg_left (by positivity) (by positivity) (by nlinarith)
          have h2 : 4 * ((d : ℝ) + 1) / (δ / 2) = 8 * (((d : ℝ) + 1) / δ) := by ring
          have h3 : ((d : ℝ) + 1) / δ ≤ 2 * (d : ℝ) / δ :=
            div_le_div_of_nonneg_right (by linarith) hδ0.le
          linarith
        have hpow3 : (8 : ℝ) ≤ (2 * (d : ℝ) / (β * δ)) ^ 3 := by
          calc (8 : ℝ) = 2 ^ 3 := by norm_num
            _ ≤ (2 * (d : ℝ) / (β * δ)) ^ 3 := pow_le_pow_left₀ (by norm_num) hX_ge2 3
        calc 4 * ((d : ℝ) + 1) / (δ / 2)
            ≤ 8 * (2 * (d : ℝ) / (β * δ)) := h1
          _ ≤ (2 * (d : ℝ) / (β * δ)) ^ 3 * (2 * (d : ℝ) / (β * δ)) :=
              mul_le_mul_of_nonneg_right hpow3 (by positivity)
          _ = (2 * (d : ℝ) / (β * δ)) ^ 4 := by ring
      calc Real.log (4 * ((d : ℝ) + 1) / (δ / 2))
          ≤ Real.log ((2 * (d : ℝ) / (β * δ)) ^ 4) := Real.log_le_log (by positivity) harg
        _ = 4 * Ld := by rw [Real.log_pow]; push_cast; rfl
    have hlog_san_nn : 0 ≤ Real.log (4 * ((d : ℝ) + 1) / (δ / 2)) := by
      refine Real.log_nonneg ?_; rw [one_le_div (by positivity)]; linarith
    have h3_le : (3 : ℝ) ≤ (6 / ε) * Ld := by
      have h1 : (6 : ℝ) ≤ 6 / ε := by rw [le_div_iff₀ hε0]; linarith
      nlinarith
    have hinner : 3 + (12 / ε) * Real.log (4 * ((d : ℝ) + 1) / (δ / 2)) ≤
        (108 / ε) * Ld ^ 2 := by
      have h1 : 3 + (12 / ε) * Real.log (4 * ((d : ℝ) + 1) / (δ / 2)) ≤ (54 / ε) * Ld := by
        have hmul := mul_le_mul_of_nonneg_left hlog_san (by positivity : (0 : ℝ) ≤ 12 / ε)
        have h48 : (12 / ε) * (4 * Ld) = (48 / ε) * Ld := by ring
        have h54 : (6 / ε) * Ld + (48 / ε) * Ld = (54 / ε) * Ld := by ring
        linarith
      calc 3 + (12 / ε) * Real.log (4 * ((d : ℝ) + 1) / (δ / 2))
          ≤ (54 / ε) * Ld := h1
        _ ≤ (54 / ε) * (2 * Ld ^ 2) := mul_le_mul_of_nonneg_left hLd_sq (by positivity)
        _ = (108 / ε) * Ld ^ 2 := by ring
    have hd_cub : (d : ℝ) * ((d : ℝ) + 1) ^ 2 ≤ 4 * (d : ℝ) ^ (7 / 2 : ℝ) := by
      have hsq : ((d : ℝ) + 1) ^ 2 ≤ 4 * (d : ℝ) ^ 2 := by nlinarith
      have h1 : (d : ℝ) * ((d : ℝ) + 1) ^ 2 ≤ 4 * (d : ℝ) ^ (3 : ℕ) := by nlinarith
      linarith
    calc (d : ℝ) * (((d : ℝ) + 1) ^ 2 * (3 + (12 / ε) * Real.log (4 * ((d : ℝ) + 1) / (δ / 2))))
        = ((d : ℝ) * ((d : ℝ) + 1) ^ 2) *
            (3 + (12 / ε) * Real.log (4 * ((d : ℝ) + 1) / (δ / 2))) := by ring
      _ ≤ (4 * (d : ℝ) ^ (7 / 2 : ℝ)) * ((108 / ε) * Ld ^ 2) :=
          mul_le_mul hd_cub hinner (by positivity) (by positivity)
      _ = 432 * ((d : ℝ) ^ (7 / 2 : ℝ) / ε) * Ld ^ 2 * 1 := by ring
      _ ≤ 432 * ((d : ℝ) ^ (7 / 2 : ℝ) / ε) * Ld ^ 2 * (2 * Real.sqrt LU) :=
          mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      _ = 864 * ((d : ℝ) ^ (7 / 2 : ℝ) / ε) * Real.sqrt LU * Ld ^ 2 := by ring
  have ht3 : 2 * genLapShift ε δ ≤
      (16 : ℝ) * ((d : ℝ) ^ (7 / 2 : ℝ) / ε) * Real.sqrt LU * Ld ^ 2 := by
    rw [genLapShift_eq_formula]
    have hlog4 : Real.log (4 / δ) ≤ 2 * Ld := by
      have harg : 4 / δ ≤ (2 * (d : ℝ) / (β * δ)) ^ 2 := by
        have hbd : 2 / δ ≤ 2 * (d : ℝ) / (β * δ) := by
          rw [div_le_div_iff₀ hδ0 (by positivity)]
          have h1 : β * δ ≤ δ := mul_le_of_le_one_left hδ0.le hβ1
          have h2 : δ ≤ (d : ℝ) * δ := le_mul_of_one_le_left hδ0.le hd1
          linarith
        calc 4 / δ = 2 * (2 / δ) := by ring
          _ ≤ (2 * (d : ℝ) / (β * δ)) * (2 * (d : ℝ) / (β * δ)) :=
              mul_le_mul hX_ge2 hbd (by positivity) (by positivity)
          _ = (2 * (d : ℝ) / (β * δ)) ^ 2 := (sq _).symm
      calc Real.log (4 / δ) ≤ Real.log ((2 * (d : ℝ) / (β * δ)) ^ 2) :=
            Real.log_le_log (by positivity) harg
        _ = 2 * Ld := by rw [Real.log_pow]; push_cast; rfl
    have hd_ge1 : (1 : ℝ) ≤ (d : ℝ) ^ (7 / 2 : ℝ) := le_trans (one_le_pow₀ hd1) hd3_le
    calc 2 * ((1 / ε) * Real.log (4 / δ))
        ≤ 2 * ((1 / ε) * (2 * Ld)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hlog4 (by positivity)) two_pos.le
      _ = 4 * (1 / ε) * Ld := by ring
      _ ≤ 4 * ((d : ℝ) ^ (7 / 2 : ℝ) / ε) * (2 * Ld ^ 2) := by
          refine mul_le_mul ?_ hLd_sq (by linarith) (by positivity)
          have := div_le_div_of_nonneg_right hd_ge1 hε0.le
          linarith
      _ = 8 * ((d : ℝ) ^ (7 / 2 : ℝ) / ε) * Ld ^ 2 * 1 := by ring
      _ ≤ 8 * ((d : ℝ) ^ (7 / 2 : ℝ) / ε) * Ld ^ 2 * (2 * Real.sqrt LU) :=
          mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      _ = 16 * ((d : ℝ) ^ (7 / 2 : ℝ) / ε) * Real.sqrt LU * Ld ^ 2 := by ring
  have hfac_nn : 0 ≤ ((d : ℝ) ^ (7 / 2 : ℝ) / ε) * Real.sqrt LU * Ld ^ 2 :=
    mul_nonneg (mul_nonneg (div_nonneg (Real.rpow_nonneg hd_pos.le _) hε0.le) (Real.sqrt_nonneg _))
      (sq_nonneg _)
  linarith

/-- **Proposition `lem:general-utility` (`main.tex:970-978`)**: for `d ≥ 1, U ≥ 1`,
`ε, δ, β ∈ (0, 1]`, and any feasible `U`-bounded integer LP `P`, with probability at least
`1 - d * (β + δ)`, Algorithm 3 (`generalLPSolverMechanism`) outputs a nonnegative vector `x ≥ 0`
violating at most `2 · 10¹⁰ · (d^{7/2} / ε) √(log(2 d U)) log²(2 d / (β δ))` constraints. -/
theorem generalLP_utility {d U : ℕ} (hd : 0 < d) (hU : 1 ≤ U) {ε δ β : ℝ}
    (hε0 : 0 < ε) (hε1 : ε ≤ 1) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) (hβ0 : 0 < β) (hβ1 : β ≤ 1)
    {P : IntLP d}
    (hP_bd : ∀ ab ∈ P, (∀ j, |ab.1 j| ≤ (U : ℤ)) ∧ |ab.2| ≤ (U : ℤ))
    (hfeas : ∃ x : EuclideanSpace ℝ (Fin d),
      (∀ j, 0 ≤ x.ofLp j) ∧ generalViolatedCount (intLPToGeneralLP P) x = 0) :
    1 - (d : ℝ) * (β + δ) ≤ (generalLPSolverMechanism hU ε δ β P).real
      {x | (∀ j : Fin d, 0 ≤ x.ofLp j) ∧
        (generalViolatedCount (intLPToGeneralLP P) x : ℝ) ≤
          (2 * 10 ^ 10 : ℝ) * ((d : ℝ) ^ (7 / 2 : ℝ) / ε) *
            Real.sqrt (Real.log (2 * (d : ℝ) * (U : ℝ))) *
            (Real.log (2 * (d : ℝ) / (β * δ))) ^ 2} := by
  have hclip_eq : clipIntLP U P = intLPToGeneralLP P := clipIntLP_eq_of_bounded hP_bd
  set μ := adaptiveChain (generalStepKernel hU ε δ β) (4 * d) P
  have : IsProbabilityMeasure μ := isProbabilityMeasure_adaptiveChain
    (generalStepKernel hU ε δ β) (fun k Q ↦ isMarkovKernel_generalStepKernel hU hε0 k Q) (4 * d) P
  let ps : ℕ → ℝ := fun k ↦ if k % 4 = 0 then β else if k % 4 = 2 then δ / 2 else δ / 4
  have hps_nn : ∀ k, 0 ≤ ps k := fun k ↦ by dsimp only [ps]; split_ifs <;> linarith
  have hfail := adaptiveChain_compl_le_sum (generalStepKernel hU ε δ β) P
    (fun k Q ↦ isMarkovKernel_generalStepKernel hU hε0 k Q)
    (GoodPrefix hU ε δ β (clipIntLP U P))
    (by ext h; simp [GoodPrefix])
    (fun k ↦ measurableSet_goodPrefix hU ε δ β (clipIntLP U P) k)
    ps hps_nn
    (fun k h hh ↦ generalStep_fail_prob hd hU hε0 hε1 hδ0 hδ1 hβ0 hβ1 P k h hh)
    (4 * d)
  have hsum_ps : (∑ k : Fin (4 * d), ps k.1) = (d : ℝ) * (β + δ) := by
    rw [sum_fin_four_mul ps (fun k ↦ by simp [ps]) d]
    have h4 : ps 0 + ps 1 + ps 2 + ps 3 = β + δ := by simp only [ps]; norm_num; ring
    rw [h4]
  rw [hsum_ps] at hfail
  have hgood_prob :
      1 - (d : ℝ) * (β + δ) ≤ μ.real (GoodPrefix hU ε δ β (clipIntLP U P) (4 * d)) := by
    have hc := probReal_compl_eq_one_sub (μ := μ)
      (measurableSet_goodPrefix hU ε δ β (clipIntLP U P) (4 * d))
    linarith
  set OutSet : Set (EuclideanSpace ℝ (Fin d)) :=
    {x | (∀ j : Fin d, 0 ≤ x.ofLp j) ∧
      (generalViolatedCount (intLPToGeneralLP P) x : ℝ) ≤
        (2 * 10 ^ 10 : ℝ) * ((d : ℝ) ^ (7 / 2 : ℝ) / ε) *
          Real.sqrt (Real.log (2 * (d : ℝ) * (U : ℝ))) *
          (Real.log (2 * (d : ℝ) / (β * δ))) ^ 2}
  have hOut_meas : MeasurableSet OutSet := by
    have hnn : MeasurableSet {x : EuclideanSpace ℝ (Fin d) | ∀ j : Fin d, 0 ≤ x.ofLp j} := by
      have heq : {x : EuclideanSpace ℝ (Fin d) | ∀ j : Fin d, 0 ≤ x.ofLp j} =
          ⋂ j : Fin d, {x | 0 ≤ x.ofLp j} := by ext x; simp
      rw [heq]
      exact MeasurableSet.iInter fun j ↦
        measurableSet_le measurable_const (EuclideanSpace.proj j).continuous.measurable
    have hv : ∀ L : GeneralLP d,
        Measurable (fun x : EuclideanSpace ℝ (Fin d) ↦ (generalViolatedCount L x : ℝ)) := by
      intro L; induction L with
      | nil =>
        have h0 : (fun x : EuclideanSpace ℝ (Fin d) ↦
              (generalViolatedCount ([] : GeneralLP d) x : ℝ)) = fun _ ↦ 0 := by
          funext x
          have ha := generalViolatedCount_append ([] : GeneralLP d) [] x
          simp only [List.nil_append] at ha
          have hz : generalViolatedCount ([] : GeneralLP d) x = 0 := by omega
          simp [hz]
        rw [h0]; exact measurable_const
      | cons ab tl ih =>
        have hst : (fun x : EuclideanSpace ℝ (Fin d) ↦ (generalViolatedCount (ab :: tl) x : ℝ)) =
            fun x ↦ (if ab.2 < ⟪ab.1, x⟫ then (1 : ℝ) else 0) +
              (generalViolatedCount tl x : ℝ) := by
          funext x
          have hc : ab :: tl = [ab] ++ tl := rfl
          rw [hc, generalViolatedCount_append, generalViolatedCount_singleton]
          split_ifs <;> simp
        rw [hst]
        have hs : MeasurableSet {x : EuclideanSpace ℝ (Fin d) | ab.2 < ⟪ab.1, x⟫} :=
          measurableSet_lt measurable_const (continuous_const.inner continuous_id).measurable
        exact (Measurable.ite hs measurable_const measurable_const).add ih
    exact hnn.inter (measurableSet_le (hv _) measurable_const)
  have hsub : GoodPrefix hU ε δ β (clipIntLP U P) (4 * d) ⊆
      (fun h ↦ extractFrom hU ε δ β h d) ⁻¹' OutSet := by
    intro h hh
    have hfeas' : ∃ x : EuclideanSpace ℝ (Fin d),
        (∀ j, 0 ≤ x.ofLp j) ∧ generalViolatedCount (clipIntLP U P) x = 0 := by
      rwa [hclip_eq]
    obtain ⟨hnn, hviol⟩ := extractFrom_good hd hU hε0 hδ0 hδ1
      (clipIntLP_all_intBounded U P) hfeas' hh
    rw [hclip_eq] at hviol
    exact ⟨hnn, hviol.trans (gen_utility_bound_le hd hU hε0 hε1 hδ0 hδ1 hβ0 hβ1)⟩
  rw [generalLPSolverMechanism_eq_map, measureReal_def,
      Measure.map_apply (measurable_extractFrom hU ε δ β d) hOut_meas, ← measureReal_def]
  exact hgood_prob.trans (measureReal_mono hsub)

/-! ### Theorem 1.2 (`thm:general-guarantee`) and Unconditional Non-Vacuity Witness -/

/-- **Theorem 1.2 (`thm:general-guarantee`, `main.tex:158-167`)**: for any `d ≥ 1`, `U ≥ 1`, and
`ε, δ, β ∈ (0, 1]`, there exists an `(ε, δ)`-differentially private probability mechanism on
`IntLP d` such that for every feasible integer LP `A x ≤ b, x ≥ 0` with entries bounded by `U` in
absolute value, with probability at least `1 - (β + δ)`, it outputs a nonnegative vector `x ≥ 0`
violating at most `3 · 10¹² · (d⁴ / ε) √(log(2 d U)) (log(2 d / (β δ)))^{5/2}` constraints. -/
theorem theorem_1_2_general_guarantee {d U : ℕ} (hd : 0 < d) (hU : 1 ≤ U) {ε δ β : ℝ}
    (hε0 : 0 < ε) (hε1 : ε ≤ 1) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) (hβ0 : 0 < β) (hβ1 : β ≤ 1) :
    ∃ M : IntLP d → Measure (EuclideanSpace ℝ (Fin d)),
      (∀ P, IsProbabilityMeasure (M P)) ∧
      MeasDifferentiallyPrivate ListNeighbor M ε δ ∧
      ∀ P : IntLP d,
        (∀ ab ∈ P, (∀ j, |ab.1 j| ≤ (U : ℤ)) ∧ |ab.2| ≤ (U : ℤ)) →
        (∃ x : EuclideanSpace ℝ (Fin d),
          (∀ j, 0 ≤ x.ofLp j) ∧ generalViolatedCount (intLPToGeneralLP P) x = 0) →
        1 - (β + δ) ≤ (M P).real
          {x | (∀ j : Fin d, 0 ≤ x.ofLp j) ∧
            (generalViolatedCount (intLPToGeneralLP P) x : ℝ) ≤
              (3 * 10 ^ 12 : ℝ) * ((d : ℝ) ^ 4 / ε) *
                Real.sqrt (Real.log (2 * (d : ℝ) * (U : ℝ))) *
                (Real.log (2 * (d : ℝ) / (β * δ))) ^ (5 / 2 : ℝ)} := by
  have hd1 : (1 : ℝ) ≤ d := Nat.one_le_cast.mpr hd
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  set K : ℝ := Real.log (4 * (d : ℝ) / δ)
  have hK1 : 1 ≤ K := by
    have hlog2 : (1 / 2 : ℝ) ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
    have h4 : (4 : ℝ) ≤ 4 * (d : ℝ) / δ := by rw [le_div_iff₀ hδ0]; nlinarith
    calc (1 : ℝ) = 2 * (1 / 2 : ℝ) := by norm_num
      _ ≤ 2 * Real.log 2 := by linarith
      _ = Real.log ((2 : ℝ) ^ (2 : ℕ)) := by rw [Real.log_pow]; norm_num
      _ ≤ K := Real.log_le_log (by norm_num) (by norm_num; exact h4)
  have hK_pos : 0 < K := by linarith
  set β_sub : ℝ := β / (d : ℝ)
  set δ_sub : ℝ := δ / (4 * (d : ℝ))
  set ε_sub : ℝ := ε / (6 * Real.sqrt ((d : ℝ) * K))
  have hβs0 : 0 < β_sub := by positivity
  have hβs1 : β_sub ≤ 1 := div_le_one_of_le₀ (by linarith) hd_pos.le
  have hδs0 : 0 < δ_sub := by positivity
  have hδs1 : δ_sub ≤ 1 := div_le_one_of_le₀ (by linarith) (by positivity)
  have hsq_ge1 : 1 ≤ Real.sqrt ((d : ℝ) * K) := by
    calc (1 : ℝ) = Real.sqrt 1 := Real.sqrt_one.symm
      _ ≤ Real.sqrt ((d : ℝ) * K) := Real.sqrt_le_sqrt (by nlinarith)
  have hεs0 : 0 < ε_sub := by positivity
  have hεs1 : ε_sub ≤ 1 := div_le_one_of_le₀ (by linarith) (by positivity)
  refine ⟨generalLPSolverMechanism hU ε_sub δ_sub β_sub,
    fun P ↦ isProbabilityMeasure_generalLPSolver hU hεs0 P, ?_, fun P hP_bd hfeas ↦ ?_⟩
  · have hdp := generalLP_advanced_privacy (d := d) hU hεs0 hεs1 hδs0 hδs1 hβs0 hβs1
    have hinv_δs : 1 / δ_sub = 4 * (d : ℝ) / δ := by
      dsimp only [δ_sub]; field_simp
    have hdεsq : (d : ℝ) * ε_sub ^ 2 = ε ^ 2 / (36 * K) := by
      dsimp only [ε_sub]
      rw [div_pow, mul_pow, Real.sq_sqrt (by positivity)]
      have hdne : (d : ℝ) ≠ 0 := hd_pos.ne'
      have hKne : K ≠ 0 := hK_pos.ne'
      field_simp; ring
    have hε_le : 2 * (d : ℝ) * ε_sub ^ 2 +
        Real.sqrt (8 * (d : ℝ) * ε_sub ^ 2 * Real.log (1 / δ_sub)) ≤ ε := by
      rw [hinv_δs]
      have hterm1 : 2 * (d : ℝ) * ε_sub ^ 2 ≤ ε / 18 := by
        rw [mul_assoc, hdεsq]
        have h1 : 2 * (ε ^ 2 / (36 * K)) = ε * (ε / (18 * K)) := by ring
        rw [h1]
        have h2 : ε / (18 * K) ≤ 1 / 18 := by
          rw [div_le_div_iff₀ (by positivity) (by norm_num)]
          nlinarith
        nlinarith
      have hterm2 : Real.sqrt (8 * (d : ℝ) * ε_sub ^ 2 * K) ≤ ε / 2 := by
        have hprod : 8 * (d : ℝ) * ε_sub ^ 2 * K = (2 / 9 : ℝ) * ε ^ 2 := by
          rw [show 8 * (d : ℝ) * ε_sub ^ 2 * K = 8 * ((d : ℝ) * ε_sub ^ 2) * K by ring, hdεsq]
          have hKne : K ≠ 0 := hK_pos.ne'
          field_simp; ring
        rw [hprod]
        calc Real.sqrt ((2 / 9 : ℝ) * ε ^ 2)
            ≤ Real.sqrt ((ε / 2) ^ 2) := Real.sqrt_le_sqrt (by nlinarith [sq_nonneg ε])
          _ = ε / 2 := Real.sqrt_sq (by positivity)
      linarith
    have hδ_le : ((3 : ℝ) / 2 * (d : ℝ) + 1) * δ_sub ≤ δ := by
      dsimp only [δ_sub]
      rw [mul_div_assoc', div_le_iff₀ (by positivity)]
      nlinarith
    exact measDP_mono hε_le hδ_le hdp
  · have := isProbabilityMeasure_generalLPSolver hU hεs0 (δ := δ_sub) (β := β_sub) P
    have hutil := generalLP_utility hd hU hεs0 hεs1 hδs0 hδs1 hβs0 hβs1 hP_bd hfeas
    have hprob_le : 1 - (β + δ) ≤ 1 - (d : ℝ) * (β_sub + δ_sub) := by
      have hsum : (d : ℝ) * (β_sub + δ_sub) = β + δ / 4 := by
        dsimp only [β_sub, δ_sub]; field_simp
      rw [hsum]; linarith
    refine hprob_le.trans (hutil.trans (measureReal_mono ?_))
    intro x ⟨hnn, hviol⟩
    refine ⟨hnn, hviol.trans ?_⟩
    set LU := Real.log (2 * (d : ℝ) * (U : ℝ))
    set Ld := Real.log (2 * (d : ℝ) / (β * δ))
    have hLd_pos : 0 < Ld := by
      have h2 : (2 : ℝ) ≤ 2 * (d : ℝ) / (β * δ) := by
        rw [le_div_iff₀ (by positivity)]; nlinarith
      exact Real.log_pos (by linarith)
    have hK_le : K ≤ 2 * Ld := by
      have harg : 4 * (d : ℝ) / δ ≤ (2 * (d : ℝ) / (β * δ)) ^ 2 := by
        have h1 : 4 * (d : ℝ) / δ ≤ 2 * (2 * (d : ℝ) / (β * δ)) := by
          have h2 : 2 * (d : ℝ) / δ ≤ 2 * (d : ℝ) / (β * δ) :=
            div_le_div_of_nonneg_left (by positivity) (by positivity) (by nlinarith)
          have h4 : 4 * (d : ℝ) / δ = 2 * (2 * (d : ℝ) / δ) := by ring
          linarith
        have hX2 : (2 : ℝ) ≤ 2 * (d : ℝ) / (β * δ) := by
          rw [le_div_iff₀ (by positivity)]; nlinarith
        nlinarith
      calc K ≤ Real.log ((2 * (d : ℝ) / (β * δ)) ^ 2) := Real.log_le_log (by positivity) harg
        _ = 2 * Ld := by rw [Real.log_pow]; push_cast; rfl
    have hsqK_le : Real.sqrt K ≤ 2 * Ld ^ (1 / 2 : ℝ) := by
      rw [← Real.sqrt_eq_rpow]
      calc Real.sqrt K ≤ Real.sqrt (4 * Ld) := Real.sqrt_le_sqrt (by linarith)
        _ = Real.sqrt 4 * Real.sqrt Ld := Real.sqrt_mul (by norm_num) _
        _ = 2 * Real.sqrt Ld := by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    have hlog_sub : Real.log (2 * (d : ℝ) / (β_sub * δ_sub)) ≤ 3 * Ld := by
      have harg : 2 * (d : ℝ) / (β_sub * δ_sub) ≤ (2 * (d : ℝ) / (β * δ)) ^ 3 := by
        have hlhs : 2 * (d : ℝ) / (β_sub * δ_sub) = 8 * (d : ℝ) ^ 3 / (β * δ) := by
          dsimp only [β_sub, δ_sub]; field_simp; ring
        rw [hlhs, div_pow, show (2 * (d : ℝ)) ^ 3 = 8 * (d : ℝ) ^ 3 by ring]
        refine div_le_div_of_nonneg_left (by positivity) (by positivity) ?_
        have hbd1 : β * δ ≤ 1 := (mul_le_of_le_one_left hδ0.le hβ1).trans hδ1
        have hbd_sq : (β * δ) ^ 2 ≤ 1 := by
          rw [sq]; exact (mul_le_of_le_one_left (mul_nonneg hβ0.le hδ0.le) hbd1).trans hbd1
        calc (β * δ) ^ 3 = (β * δ) ^ 2 * (β * δ) := by ring
          _ ≤ 1 * (β * δ) := mul_le_mul_of_nonneg_right hbd_sq (mul_nonneg hβ0.le hδ0.le)
          _ = β * δ := one_mul _
      calc Real.log (2 * (d : ℝ) / (β_sub * δ_sub))
          ≤ Real.log ((2 * (d : ℝ) / (β * δ)) ^ 3) := Real.log_le_log (by positivity) harg
        _ = 3 * Ld := by rw [Real.log_pow]; push_cast; rfl
    have hlog_sub_nn : 0 ≤ Real.log (2 * (d : ℝ) / (β_sub * δ_sub)) := by
      refine Real.log_nonneg ?_
      rw [one_le_div (by positivity)]
      nlinarith
    have hlog_sub_sq : (Real.log (2 * (d : ℝ) / (β_sub * δ_sub))) ^ 2 ≤ 9 * Ld ^ 2 := by
      have := pow_le_pow_left₀ hlog_sub_nn hlog_sub 2; linarith
    have hd4 : (d : ℝ) ^ (7 / 2 : ℝ) * Real.sqrt (d : ℝ) = (d : ℝ) ^ 4 := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_add hd_pos, ← Real.rpow_natCast (d : ℝ) 4]
      norm_num
    have hLd52 : Ld ^ (1 / 2 : ℝ) * Ld ^ 2 = Ld ^ (5 / 2 : ℝ) := by
      rw [← Real.rpow_natCast Ld 2, ← Real.rpow_add hLd_pos]
      norm_num
    have hratio : (d : ℝ) ^ (7 / 2 : ℝ) / ε_sub = 6 * ((d : ℝ) ^ 4 / ε) * Real.sqrt K := by
      dsimp only [ε_sub]
      rw [div_div_eq_mul_div, Real.sqrt_mul hd_pos.le]
      have h1 : (d : ℝ) ^ (7 / 2 : ℝ) * (6 * (Real.sqrt (d : ℝ) * Real.sqrt K)) / ε =
          6 * (((d : ℝ) ^ (7 / 2 : ℝ) * Real.sqrt (d : ℝ)) / ε) * Real.sqrt K := by ring
      rw [h1, hd4]
    rw [hratio]
    have hstep_mul : (2 * 10 ^ 10 : ℝ) * (6 * ((d : ℝ) ^ 4 / ε) * Real.sqrt K) * Real.sqrt LU ≤
        (2 * 10 ^ 10 : ℝ) * (6 * ((d : ℝ) ^ 4 / ε) * (2 * Ld ^ (1 / 2 : ℝ))) * Real.sqrt LU :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left hsqK_le (by positivity)) (by positivity))
        (Real.sqrt_nonneg _)
    calc (2 * 10 ^ 10 : ℝ) * (6 * ((d : ℝ) ^ 4 / ε) * Real.sqrt K) * Real.sqrt LU *
          (Real.log (2 * (d : ℝ) / (β_sub * δ_sub))) ^ 2
        ≤ (2 * 10 ^ 10 : ℝ) * (6 * ((d : ℝ) ^ 4 / ε) * (2 * Ld ^ (1 / 2 : ℝ))) * Real.sqrt LU *
            (9 * Ld ^ 2) :=
            mul_le_mul hstep_mul hlog_sub_sq (sq_nonneg _)
              (mul_nonneg (mul_nonneg (by positivity)
                (mul_nonneg (by positivity)
                  (mul_nonneg two_pos.le (Real.rpow_nonneg hLd_pos.le _))))
                (Real.sqrt_nonneg _))
      _ = (216 * 10 ^ 10 : ℝ) * ((d : ℝ) ^ 4 / ε) * Real.sqrt LU * (Ld ^ (1 / 2 : ℝ) * Ld ^ 2) := by
            ring
      _ = (216 * 10 ^ 10 : ℝ) * ((d : ℝ) ^ 4 / ε) * Real.sqrt LU * Ld ^ (5 / 2 : ℝ) := by
            rw [hLd52]
      _ ≤ (3 * 10 ^ 12 : ℝ) * ((d : ℝ) ^ 4 / ε) * Real.sqrt LU * Ld ^ (5 / 2 : ℝ) := by
            have hfac : 0 ≤ ((d : ℝ) ^ 4 / ε) * Real.sqrt LU * Ld ^ (5 / 2 : ℝ) :=
              mul_nonneg (mul_nonneg (by positivity) (Real.sqrt_nonneg _))
                (Real.rpow_nonneg hLd_pos.le _)
            linarith

/-- Literal Theorem 1.2 bound on `2 ≤ d * U` and `β, δ ≤ 1 / 2`: replaces `log(2 d U)` and
`log(2 d / (β δ))` by `log(d U)` and `log(d / (β δ))` up to a universal constant `5 * 10^13`. -/
theorem theorem_1_2_general_guarantee_literal {d U : ℕ} (hd : 0 < d) (hU : 1 ≤ U)
    (hdU : 2 ≤ d * U) {ε δ β : ℝ}
    (hε0 : 0 < ε) (hε1 : ε ≤ 1) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1 / 2)
    (hβ0 : 0 < β) (hβ1 : β ≤ 1 / 2) :
    ∃ M : IntLP d → Measure (EuclideanSpace ℝ (Fin d)),
      (∀ P, IsProbabilityMeasure (M P)) ∧
      MeasDifferentiallyPrivate ListNeighbor M ε δ ∧
      ∀ P : IntLP d,
        (∀ ab ∈ P, (∀ j, |ab.1 j| ≤ (U : ℤ)) ∧ |ab.2| ≤ (U : ℤ)) →
        (∃ x : EuclideanSpace ℝ (Fin d),
          (∀ j, 0 ≤ x.ofLp j) ∧ generalViolatedCount (intLPToGeneralLP P) x = 0) →
        1 - (β + δ) ≤ (M P).real
          {x | (∀ j : Fin d, 0 ≤ x.ofLp j) ∧
            (generalViolatedCount (intLPToGeneralLP P) x : ℝ) ≤
              (5 * 10 ^ 13 : ℝ) * ((d : ℝ) ^ 4 / ε) *
                Real.sqrt (Real.log ((d : ℝ) * (U : ℝ))) *
                (Real.log ((d : ℝ) / (β * δ))) ^ (5 / 2 : ℝ)} := by
  obtain ⟨M, hprob, hdp, hutil⟩ := theorem_1_2_general_guarantee hd hU hε0 hε1 hδ0 (by linarith)
    hβ0 (by linarith)
  refine ⟨M, hprob, hdp, fun P hP_bd hfeas ↦ ?_⟩
  have := hprob P
  refine (hutil P hP_bd hfeas).trans (measureReal_mono ?_)
  intro x ⟨hnn, hviol⟩
  refine ⟨hnn, hviol.trans ?_⟩
  have hd1 : (1 : ℝ) ≤ d := Nat.one_le_cast.mpr hd
  have hdU2 : (2 : ℝ) ≤ (d : ℝ) * (U : ℝ) := by exact_mod_cast hdU
  have hlogU : Real.log (2 * (d : ℝ) * (U : ℝ)) ≤ 2 * Real.log ((d : ℝ) * (U : ℝ)) := by
    have h2 : 2 * (d : ℝ) * (U : ℝ) ≤ ((d : ℝ) * (U : ℝ)) ^ 2 := by nlinarith
    calc Real.log (2 * (d : ℝ) * (U : ℝ))
        ≤ Real.log (((d : ℝ) * (U : ℝ)) ^ 2) := Real.log_le_log (by positivity) h2
      _ = 2 * Real.log ((d : ℝ) * (U : ℝ)) := by rw [Real.log_pow]; norm_num
  have hsqU : Real.sqrt (Real.log (2 * (d : ℝ) * (U : ℝ))) ≤
      2 * Real.sqrt (Real.log ((d : ℝ) * (U : ℝ))) := by
    have hU_nn : 0 ≤ Real.log ((d : ℝ) * (U : ℝ)) := Real.log_nonneg (by linarith)
    calc Real.sqrt (Real.log (2 * (d : ℝ) * (U : ℝ)))
        ≤ Real.sqrt (4 * Real.log ((d : ℝ) * (U : ℝ))) := Real.sqrt_le_sqrt (by linarith)
      _ = 2 * Real.sqrt (Real.log ((d : ℝ) * (U : ℝ))) := by
          rw [Real.sqrt_mul (by norm_num), show (4 : ℝ) = 2 ^ 2 by norm_num,
              Real.sqrt_sq (by norm_num)]
  have hlogd : Real.log (2 * (d : ℝ) / (β * δ)) ≤ 2 * Real.log ((d : ℝ) / (β * δ)) := by
    have h2 : 2 * (d : ℝ) / (β * δ) ≤ ((d : ℝ) / (β * δ)) ^ 2 := by
      have hX : (4 : ℝ) ≤ (d : ℝ) / (β * δ) := by
        rw [le_div_iff₀ (by positivity)]; nlinarith
      rw [show 2 * (d : ℝ) / (β * δ) = 2 * ((d : ℝ) / (β * δ)) by ring]
      nlinarith
    calc Real.log (2 * (d : ℝ) / (β * δ))
        ≤ Real.log (((d : ℝ) / (β * δ)) ^ 2) := Real.log_le_log (by positivity) h2
      _ = 2 * Real.log ((d : ℝ) / (β * δ)) := by rw [Real.log_pow]; norm_num
  have hLd_nn : 0 ≤ Real.log ((d : ℝ) / (β * δ)) := by
    refine Real.log_nonneg ?_; rw [one_le_div (by positivity)]; nlinarith
  have hpowd : (Real.log (2 * (d : ℝ) / (β * δ))) ^ (5 / 2 : ℝ) ≤
      8 * (Real.log ((d : ℝ) / (β * δ))) ^ (5 / 2 : ℝ) := by
    have h1 : (Real.log (2 * (d : ℝ) / (β * δ))) ^ (5 / 2 : ℝ) ≤
        (2 * Real.log ((d : ℝ) / (β * δ))) ^ (5 / 2 : ℝ) :=
      Real.rpow_le_rpow (Real.log_nonneg (by rw [one_le_div (by positivity)]; nlinarith))
        hlogd (by norm_num)
    rw [Real.mul_rpow two_pos.le hLd_nn] at h1
    have h25 : (2 : ℝ) ^ (5 / 2 : ℝ) ≤ 8 := by
      calc (2 : ℝ) ^ (5 / 2 : ℝ) ≤ (2 : ℝ) ^ (3 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
        _ = 8 := by norm_num
    calc (Real.log (2 * (d : ℝ) / (β * δ))) ^ (5 / 2 : ℝ)
        ≤ (2 : ℝ) ^ (5 / 2 : ℝ) * (Real.log ((d : ℝ) / (β * δ))) ^ (5 / 2 : ℝ) := h1
      _ ≤ 8 * (Real.log ((d : ℝ) / (β * δ))) ^ (5 / 2 : ℝ) :=
          mul_le_mul_of_nonneg_right h25 (Real.rpow_nonneg hLd_nn _)
  have hpow2_nn : 0 ≤ (Real.log (2 * (d : ℝ) / (β * δ))) ^ (5 / 2 : ℝ) :=
    Real.rpow_nonneg (Real.log_nonneg (by rw [one_le_div (by positivity)]; nlinarith)) _
  have hfac_nn : 0 ≤ ((d : ℝ) ^ 4 / ε) * Real.sqrt (Real.log ((d : ℝ) * (U : ℝ))) *
      (Real.log ((d : ℝ) / (β * δ))) ^ (5 / 2 : ℝ) :=
    mul_nonneg (mul_nonneg (by positivity) (Real.sqrt_nonneg _)) (Real.rpow_nonneg hLd_nn _)
  calc (3 * 10 ^ 12 : ℝ) * ((d : ℝ) ^ 4 / ε) *
        Real.sqrt (Real.log (2 * (d : ℝ) * (U : ℝ))) *
        (Real.log (2 * (d : ℝ) / (β * δ))) ^ (5 / 2 : ℝ)
      ≤ (3 * 10 ^ 12 : ℝ) * ((d : ℝ) ^ 4 / ε) *
          (2 * Real.sqrt (Real.log ((d : ℝ) * (U : ℝ)))) *
          (8 * (Real.log ((d : ℝ) / (β * δ))) ^ (5 / 2 : ℝ)) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hsqU (by positivity)) hpowd hpow2_nn
            (mul_nonneg (by positivity) (mul_nonneg two_pos.le (Real.sqrt_nonneg _)))
    _ = (48 * 10 ^ 12 : ℝ) * ((d : ℝ) ^ 4 / ε) *
          Real.sqrt (Real.log ((d : ℝ) * (U : ℝ))) *
          (Real.log ((d : ℝ) / (β * δ))) ^ (5 / 2 : ℝ) := by ring
    _ ≤ (5 * 10 ^ 13 : ℝ) * ((d : ℝ) ^ 4 / ε) *
          Real.sqrt (Real.log ((d : ℝ) * (U : ℝ))) *
          (Real.log ((d : ℝ) / (β * δ))) ^ (5 / 2 : ℝ) := by linarith

/-- Unconditional non-degenerate joint-hypothesis witness for Theorem 1.2 (`d = 2, U = 1`,
zero-margin integer LP `{x₀ + x₁ ≤ 1, -x₀ - x₁ ≤ -1, x₀ ≤ 1}` with feasible solution `(1/2, 1/2)`
and parameters `ε = 1 / 2, δ = 1 / 4, β = 1 / 4`). -/
theorem theorem_1_2_nonvacuity_witness :
    ∃ (P : IntLP 2),
      P.length = 3 ∧
      (∀ ab ∈ P, (∀ j, |ab.1 j| ≤ (1 : ℤ)) ∧ |ab.2| ≤ (1 : ℤ)) ∧
      (∃ x : EuclideanSpace ℝ (Fin 2),
        (∀ j, 0 ≤ x.ofLp j) ∧ generalViolatedCount (intLPToGeneralLP P) x = 0) ∧
      ∃ M : IntLP 2 → Measure (EuclideanSpace ℝ (Fin 2)),
        (∀ Q, IsProbabilityMeasure (M Q)) ∧
        MeasDifferentiallyPrivate ListNeighbor M (1 / 2) (1 / 4) ∧
        1 - ((1 / 4 : ℝ) + (1 / 4 : ℝ)) ≤ (M P).real
          {x | (∀ j : Fin 2, 0 ≤ x.ofLp j) ∧
            (generalViolatedCount (intLPToGeneralLP P) x : ℝ) ≤
              (5 * 10 ^ 13 : ℝ) * ((2 : ℝ) ^ 4 / (1 / 2)) *
                Real.sqrt (Real.log ((2 : ℝ) * (1 : ℝ))) *
                (Real.log ((2 : ℝ) / ((1 / 4) * (1 / 4)))) ^ (5 / 2 : ℝ)} := by
  let P : IntLP 2 := [(![1, 1], 1), (![-1, -1], -1), (![1, 0], 1)]
  have hbd : ∀ ab ∈ P, (∀ j, |ab.1 j| ≤ (1 : ℤ)) ∧ |ab.2| ≤ (1 : ℤ) := by
    intro ab hab
    simp only [P, List.mem_cons, List.not_mem_nil, or_false] at hab
    rcases hab with rfl | rfl | rfl <;>
      refine ⟨fun j ↦ by fin_cases j <;> decide, by decide⟩
  have hfeas : ∃ x : EuclideanSpace ℝ (Fin 2),
      (∀ j, 0 ≤ x.ofLp j) ∧ generalViolatedCount (intLPToGeneralLP P) x = 0 := by
    let x : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1 / 2, 1 / 2]
    refine ⟨x, fun j ↦ by fin_cases j <;> norm_num [x], ?_⟩
    rw [generalViolatedCount_eq_zero_iff, intLPToGeneralLP_eq_map]
    intro ab hab
    simp only [P, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hab
    rcases hab with rfl | rfl | rfl <;>
      simp [PiLp.inner_apply, Fin.sum_univ_two, intVecToEuclidean_ofLp, x] <;> norm_num
  obtain ⟨M, hprob, hdp, hutil⟩ := theorem_1_2_general_guarantee_literal (d := 2) (U := 1)
    (by decide) (by decide) (by decide) (ε := 1 / 2) (by norm_num) (by norm_num)
    (δ := 1 / 4) (by norm_num) (by norm_num) (β := 1 / 4) (by norm_num) (by norm_num)
  exact ⟨P, rfl, hbd, hfeas, M, hprob, hdp, by simpa using hutil P hbd hfeas⟩

end Papers.arxiv_2507_10946
