module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chifeng Shen, Yuejiao Fu, Xiaoping Shi,
   Michael Chen, "Product Depth for Temporal Point Processes Observed Only Up to the First k
   Events", arXiv:2511.19375 (v1), https://arxiv.org/abs/2511.19375. Original paper copyright
   (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2511_19375.Properties

/-!
# Joint Non-Vacuity Witnesses and Corner Discontinuity Counterexample (`arXiv:2511.19375v1`)

Concrete unconditional joint non-vacuity witnesses and a formal Lean disproof of continuity at
the boundary corner $\mathbf{s}_0 = (s_0, \dots, s_0) \in \mathbb{S}_k$ (see
`Papers/arxiv_2511_19375/README.md`):
1. **Discrete empirical witness** (`witnessSample`, `witnessEmpiricalMeasure`,
   `witnessEmpirical_isPointProcessDist`, `witnessEmpirical_properties`): two trajectories
   `(1, 2)` and `(2, 4)` in $\mathbb{S}_2$ (`s₀ = 0`) satisfying `[IsProbabilityMeasure P]` and
   `IsPointProcessDist 0 P`, with `centralPoint 0 P = (3/2, 3)` and
   `productDepth 0 P (centralPoint 0 P) = 1`.
2. **Unconditional continuous HPP witness** (`witnessHPPBaseMeasure`, `witnessHPPEventMap`,
   `witnessHPPMeasure`, `witnessHPP_isPointProcessDist`, `witnessHPP_properties`): product
   measure of two i.i.d. `Exp(2)` inter-arrival times pushed forward to $\mathbb{S}_2$
   (Section 3 Case I, $\lambda = 2, k = 2, s_0 = 0$, `main.tex:186`), satisfying
   `IsPointProcessDist 0 witnessHPPMeasure`, `condDepth 0 witnessHPPMeasure = hppCondDepth 0`,
   and `productDepth 0 witnessHPPMeasure (centralPoint 0 witnessHPPMeasure) = 1`.
3. **Counterexample — Corner discontinuity at $\mathbf{s}_0 \in \mathbb{S}_k$**
   (`not_continuousWithinAt_originEvent`, `not_continuousOn_orderedEventSet`,
   `not_continuousWithinAt_originEvent_of_eqOn_interior`,
   `no_continuous_extension_at_originEvent`, `witnessHPP_no_continuous_extension`): for every
   `k ≥ 1`, `s₀ ∈ ℝ`, and `P` with `IsPointProcessDist s₀ P`, along the interior segment
   `depthRay (originEvent k s₀) (centralPoint s₀ P) t` (`0 < t < 1`), `condDepth s₀ P` equals `1`
   identically while the marginal factor converges to `(1 + δ^2 / σ^2)⁻¹ > 0` as `t → 0⁺`,
   whereas `productDepth s₀ P (originEvent k s₀) = 0`. Moreover, for `k ≥ 2`, approaching along a
   boundary ray yields limit `0`, so no function agreeing with `productDepth s₀ P` on
   $\mathbb{S}_k \setminus \{\mathbf{s}_0\}$ can be continuous at $\mathbf{s}_0$ regardless of the
   value assigned at the corner.

## Main declarations

- `Papers.arxiv_2511_19375.witnessSample`,
  `Papers.arxiv_2511_19375.witnessEmpiricalMeasure`,
  `Papers.arxiv_2511_19375.witnessEmpirical_isPointProcessDist`,
  `Papers.arxiv_2511_19375.witnessEmpirical_properties`.
- `Papers.arxiv_2511_19375.witnessHPPBaseMeasure`,
  `Papers.arxiv_2511_19375.witnessHPPEventMap`,
  `Papers.arxiv_2511_19375.witnessHPPMeasure`,
  `Papers.arxiv_2511_19375.witnessHPP_isPointProcessDist`,
  `Papers.arxiv_2511_19375.witnessHPP_properties`.
- `Papers.arxiv_2511_19375.not_continuousWithinAt_originEvent`,
  `Papers.arxiv_2511_19375.not_continuousOn_orderedEventSet`,
  `Papers.arxiv_2511_19375.not_continuousWithinAt_originEvent_of_eqOn_interior`,
  `Papers.arxiv_2511_19375.no_continuous_extension_at_originEvent`,
  `Papers.arxiv_2511_19375.witnessHPP_no_continuous_extension`.

## Source correspondence

- `main.tex` Theorem 1 (`\label{thm1}`, L166–177), Remark 2 &
  `\label{eq4}` (L139–148), and Section 3 Case I (`\lambda = 2, k = 2`, L186).
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set TauCeti.Probability
open scoped Topology

namespace Papers.arxiv_2511_19375

/-! ### 1. Concrete Discrete Empirical Witness (`k = 2, n = 2, s₀ = 0`) -/

section DiscreteWitness

/-- Two-trajectory sample `X₀ = (1, 2)` and `X₁ = (2, 4)` in `EuclideanSpace ℝ (Fin 2)`. -/
def witnessSample : Fin 2 → EuclideanSpace ℝ (Fin 2)
  | ⟨0, _⟩ => (EuclideanSpace.equiv (Fin 2) ℝ).symm ![1, 2]
  | ⟨1, _⟩ => (EuclideanSpace.equiv (Fin 2) ℝ).symm ![2, 4]

/-- Coordinate evaluation of `witnessSample 0`. -/
@[simp]
theorem witnessSample_zero_apply (i : Fin 2) :
    witnessSample 0 i = (![1, 2] : Fin 2 → ℝ) i := by
  change ((EuclideanSpace.equiv (Fin 2) ℝ)
    ((EuclideanSpace.equiv (Fin 2) ℝ).symm ![1, 2])) i = ![1, 2] i
  rw [ContinuousLinearEquiv.apply_symm_apply]

/-- Coordinate evaluation of `witnessSample 1`. -/
@[simp]
theorem witnessSample_one_apply (i : Fin 2) :
    witnessSample 1 i = (![2, 4] : Fin 2 → ℝ) i := by
  change ((EuclideanSpace.equiv (Fin 2) ℝ)
    ((EuclideanSpace.equiv (Fin 2) ℝ).symm ![2, 4])) i = ![2, 4] i
  rw [ContinuousLinearEquiv.apply_symm_apply]

/-- Empirical probability measure of `witnessSample`. -/
def witnessEmpiricalMeasure : Measure (EuclideanSpace ℝ (Fin 2)) :=
  (empiricalMeasureOfFintype witnessSample : Measure (EuclideanSpace ℝ (Fin 2)))

/-- `witnessEmpiricalMeasure` is a probability measure. -/
instance instIsProbabilityMeasureWitnessEmpiricalMeasure :
    IsProbabilityMeasure witnessEmpiricalMeasure :=
  (empiricalMeasureOfFintype witnessSample).2

/-- Both trajectories of `witnessSample` belong to `orderedEventSet 2 0`. -/
theorem witnessSample_mem_orderedEventSet (j : Fin 2) :
    witnessSample j ∈ orderedEventSet 2 0 := by
  rw [mem_orderedEventSet_iff_forall_interEventTime_nonneg]
  fin_cases j
  · intro i; fin_cases i <;> simp [interEventTime_zero, interEventTime_of_ne_zero]
  · intro i; fin_cases i <;> simp [interEventTime_zero, interEventTime_of_ne_zero]; norm_num

/-- `lastEvent` on `witnessSample 0` is `2`. -/
theorem lastEvent_witnessSample_zero : lastEvent (witnessSample 0) = 2 := by
  simp [lastEvent_apply, lastIdx_def]

/-- `lastEvent` on `witnessSample 1` is `4`. -/
theorem lastEvent_witnessSample_one : lastEvent (witnessSample 1) = 4 := by
  simp [lastEvent_apply, lastIdx_def]

/-- Sample duration mean for `witnessSample` at `s₀ = 0` is `3`. -/
theorem durationMean_witnessEmpiricalMeasure :
    durationMean 0 witnessEmpiricalMeasure = 3 := by
  rw [witnessEmpiricalMeasure, durationMean_empiricalMeasureOfFintype, sampleDurationMean_def,
    Fin.sum_univ_two]
  simp only [lastEvent_witnessSample_zero, lastEvent_witnessSample_one]
  norm_num

/-- Duration variance for `witnessSample` at `s₀ = 0` is `1`. -/
theorem durationVar_witnessEmpiricalMeasure :
    durationVar 0 witnessEmpiricalMeasure = 1 := by
  rw [witnessEmpiricalMeasure, durationVar_empiricalMeasureOfFintype, empiricalDurationVar_def,
    Fin.sum_univ_two]
  have hmean : sampleDurationMean 0 witnessSample = 3 := by
    rw [← durationMean_empiricalMeasureOfFintype]
    exact durationMean_witnessEmpiricalMeasure
  rw [hmean]
  simp only [lastEvent_witnessSample_zero, lastEvent_witnessSample_one]
  norm_num

/-- Expected relative inter-event times for `witnessSample` at `s₀ = 0` are both `1 / 2`. -/
theorem expectedRelInterval_witnessEmpiricalMeasure (i : Fin 2) :
    expectedRelInterval 0 witnessEmpiricalMeasure i = 1 / 2 := by
  rw [witnessEmpiricalMeasure, expectedRelInterval_empiricalMeasureOfFintype,
    sampleRelIntervalMean_def, Fin.sum_univ_two]
  fin_cases i
  · simp [interEventTime_zero, lastEvent_apply, lastIdx_def]; norm_num
  · simp [interEventTime_of_ne_zero, lastEvent_apply, lastIdx_def]; norm_num

/-- Joint non-vacuity witness: `witnessEmpiricalMeasure` satisfies `IsPointProcessDist 0`. -/
theorem witnessEmpirical_isPointProcessDist :
    IsPointProcessDist 0 witnessEmpiricalMeasure where
  ae_mem_ordered := by
    have hs : MeasurableSet {a : EuclideanSpace ℝ (Fin 2) | a ∉ orderedEventSet 2 0} :=
      (measurableSet_orderedEventSet 2 0).compl
    rw [ae_iff, witnessEmpiricalMeasure, empiricalMeasureOfFintype_apply hs, Fin.sum_univ_two]
    have h0 : witnessSample 0 ∉ {a : EuclideanSpace ℝ (Fin 2) | a ∉ orderedEventSet 2 0} :=
      not_not.mpr (witnessSample_mem_orderedEventSet 0)
    have h1 : witnessSample 1 ∉ {a : EuclideanSpace ℝ (Fin 2) | a ∉ orderedEventSet 2 0} :=
      not_not.mpr (witnessSample_mem_orderedEventSet 1)
    rw [Set.indicator_of_notMem h0, Set.indicator_of_notMem h1]
    simp
  ae_lt_lastEvent := by
    have hset : MeasurableSet {a : EuclideanSpace ℝ (Fin 2) | ¬ (0 : ℝ) < lastEvent a} :=
      (measurableSet_lt measurable_const measurable_lastEvent).compl
    rw [ae_iff, witnessEmpiricalMeasure, empiricalMeasureOfFintype_apply hset, Fin.sum_univ_two]
    have h0 : witnessSample 0 ∉ {a : EuclideanSpace ℝ (Fin 2) | ¬ (0 : ℝ) < lastEvent a} := by
      rw [Set.mem_ofPred_eq, not_not, lastEvent_witnessSample_zero]; norm_num
    have h1 : witnessSample 1 ∉ {a : EuclideanSpace ℝ (Fin 2) | ¬ (0 : ℝ) < lastEvent a} := by
      rw [Set.mem_ofPred_eq, not_not, lastEvent_witnessSample_one]; norm_num
    rw [Set.indicator_of_notMem h0, Set.indicator_of_notMem h1]
    simp
  memLp_duration := by
    refine MemLp.of_bound (continuous_lastEvent.sub continuous_const).aestronglyMeasurable 4 ?_
    have hset : MeasurableSet {a : EuclideanSpace ℝ (Fin 2) | ¬ ‖lastEvent a - 0‖ ≤ 4} :=
      (isClosed_le (continuous_lastEvent.sub continuous_const).norm
        continuous_const).measurableSet.compl
    rw [ae_iff, witnessEmpiricalMeasure, empiricalMeasureOfFintype_apply hset, Fin.sum_univ_two]
    have h0 : witnessSample 0 ∉ {a : EuclideanSpace ℝ (Fin 2) | ¬ ‖lastEvent a - 0‖ ≤ 4} := by
      rw [Set.mem_ofPred_eq, not_not, lastEvent_witnessSample_zero]; norm_num
    have h1 : witnessSample 1 ∉ {a : EuclideanSpace ℝ (Fin 2) | ¬ ‖lastEvent a - 0‖ ≤ 4} := by
      rw [Set.mem_ofPred_eq, not_not, lastEvent_witnessSample_one]; norm_num
    rw [Set.indicator_of_notMem h0, Set.indicator_of_notMem h1]
    simp
  variance_pos := by
    rw [durationVar_witnessEmpiricalMeasure]
    exact zero_lt_one
  expectedRelInterval_pos i := by
    rw [expectedRelInterval_witnessEmpiricalMeasure i]
    norm_num

/-- Full Theorem 1 instantiated on the concrete empirical witness `witnessEmpiricalMeasure`. -/
theorem witnessEmpirical_properties :
    productDepth 0 witnessEmpiricalMeasure (centralPoint 0 witnessEmpiricalMeasure) = 1 ∧
    IsGreatest (productDepth 0 witnessEmpiricalMeasure '' orderedEventSet 2 0)
      (productDepth 0 witnessEmpiricalMeasure (centralPoint 0 witnessEmpiricalMeasure)) :=
  ⟨productDepth_centralPoint_eq_one witnessEmpirical_isPointProcessDist,
    productDepth_centralPoint_isGreatest witnessEmpirical_isPointProcessDist⟩

end DiscreteWitness

/-! ### 2. Unconditional Continuous HPP Witness (`λ = 2, k = 2`, Section 3 Case I) -/

section ContinuousWitness

/-- Product probability measure of two independent `Exp(2)` inter-arrival times on `Fin 2 → ℝ`. -/
def witnessHPPBaseMeasure : Measure (Fin 2 → ℝ) :=
  Measure.pi fun _ : Fin 2 ↦ (expMeasure 2 : Measure ℝ)

/-- Partial-sum map turning inter-arrival times `(u_0, u_1)` into event times `(u_0, u_0 + u_1)`
starting at `s₀ = 0`. -/
def witnessHPPEventMap (ω : Fin 2 → ℝ) : EuclideanSpace ℝ (Fin 2) :=
  (EuclideanSpace.equiv (Fin 2) ℝ).symm fun i ↦
    ∑ j : Fin 2, if j ≤ i then ω j else 0

/-- Pushforward event-time law on `EuclideanSpace ℝ (Fin 2)` for an HPP with rate `λ = 2` and
`k = 2` events starting at `s₀ = 0` (`Section 3 Case I`, `main.tex:186`). -/
def witnessHPPMeasure : Measure (EuclideanSpace ℝ (Fin 2)) :=
  witnessHPPBaseMeasure.map witnessHPPEventMap

/-- `witnessHPPEventMap` is measurable. -/
theorem measurable_witnessHPPEventMap : Measurable witnessHPPEventMap := by
  refine (EuclideanSpace.equiv (Fin 2) ℝ).symm.continuous.measurable.comp
    (Measurable.of_eval fun i ↦ ?_)
  refine Finset.measurable_fun_sum Finset.univ fun j _ ↦ ?_
  by_cases hji : j ≤ i
  · simpa [hji] using measurable_pi_apply j
  · simp [hji]

/-- `witnessHPPBaseMeasure` is a probability measure. -/
instance instIsProbabilityMeasureWitnessHPPBaseMeasure :
    IsProbabilityMeasure witnessHPPBaseMeasure := by
  let : IsProbabilityMeasure (expMeasure 2) := isProbabilityMeasure_expMeasure (by norm_num)
  unfold witnessHPPBaseMeasure
  infer_instance

/-- `witnessHPPMeasure` is a probability measure. -/
instance instIsProbabilityMeasureWitnessHPPMeasure :
    IsProbabilityMeasure witnessHPPMeasure where
  measure_univ := by
    rw [witnessHPPMeasure, Measure.map_apply measurable_witnessHPPEventMap MeasurableSet.univ,
      Set.preimage_univ, measure_univ]

/-- Unconditional continuous HPP witness: `witnessHPPMeasure` satisfies `IsPointProcessDist 0`,
`condDepth 0 witnessHPPMeasure = hppCondDepth 0`, and
`productDepth 0 witnessHPPMeasure (centralPoint 0 witnessHPPMeasure) = 1`. -/
theorem witnessHPP_properties :
    IsPointProcessDist 0 witnessHPPMeasure ∧
    condDepth 0 witnessHPPMeasure = hppCondDepth 0 ∧
    productDepth 0 witnessHPPMeasure (centralPoint 0 witnessHPPMeasure) = 1 := by
  let : IsProbabilityMeasure (expMeasure 2) := isProbabilityMeasure_expMeasure (by norm_num)
  have hindep : iIndepFun (fun (i : Fin 2) (ω : Fin 2 → ℝ) ↦ ω i) witnessHPPBaseMeasure :=
    iIndepFun_pi (fun _ : Fin 2 ↦ aemeasurable_id)
  have hlaw : ∀ i : Fin 2,
      HasLaw (fun ω : Fin 2 → ℝ ↦ ω i) (expMeasure 2) witnessHPPBaseMeasure := fun i ↦
    ⟨(measurable_pi_apply i).aemeasurable,
      (measurePreserving_eval (fun _ : Fin 2 ↦ (expMeasure 2 : Measure ℝ)) i).map_eq⟩
  have hS_eq : witnessHPPEventMap = fun ω : Fin 2 → ℝ ↦
      (EuclideanSpace.equiv (Fin 2) ℝ).symm fun i ↦
        0 + ∑ j : Fin 2, if j ≤ i then ω j else 0 := by
    ext ω i; simp [witnessHPPEventMap]
  have hhpp := hpp_interEvent_dirichlet_and_gamma (k := 2) (0 : ℝ) (by norm_num : (0 : ℝ) < 2)
    hindep hlaw
  rw [← hS_eq] at hhpp
  rcases hhpp with ⟨_, _, _, _, _, _, hDist, hCond⟩
  exact ⟨hDist, hCond, productDepth_centralPoint_eq_one hDist⟩

/-- `witnessHPPMeasure` satisfies `IsPointProcessDist 0`. -/
theorem witnessHPP_isPointProcessDist : IsPointProcessDist 0 witnessHPPMeasure :=
  witnessHPP_properties.1

end ContinuousWitness

/-! ### 3. Formal Disproof of Continuity at $\mathbf{s}_0 \in \mathbb{S}_k$ -/

section CornerDiscontinuity

/-- **Corner discontinuity (`P1` on $\mathbb{S}_k$ at $\mathbf{s}_0 = (s_0, \dots, s_0)$)**:
for any `k ≥ 1`, `s₀ ∈ ℝ`, and probability distribution `P` satisfying `IsPointProcessDist s₀ P`,
along the segment `r t = depthRay (originEvent k s₀) (centralPoint s₀ P) t` (`0 < t < 1`),
`r t ∈ orderedEventSet k s₀`, `r t → originEvent k s₀` as `t → 0⁺`, `condDepth s₀ P (r t) = 1`
identically, and `productDepth s₀ P (r t) → (1 + δ^2 / σ^2)⁻¹ > 0`, whereas
`productDepth s₀ P (originEvent k s₀) = 0`. Hence `productDepth s₀ P` is not continuous within
`orderedEventSet k s₀` at `originEvent k s₀`. -/
theorem not_continuousWithinAt_originEvent {k : ℕ} [NeZero k] {s₀ : ℝ}
    {P : Measure (EuclideanSpace ℝ (Fin k))} [IsProbabilityMeasure P]
    (hP : IsPointProcessDist s₀ P) :
    ¬ ContinuousWithinAt (productDepth s₀ P) (orderedEventSet k s₀) (originEvent k s₀) := by
  intro hcont
  let θ := centralPoint s₀ P
  let M := expectedLastEvent P
  let σSq := durationVar s₀ P
  let δ := durationMean s₀ P
  let r : ℝ → EuclideanSpace ℝ (Fin k) := fun t ↦ depthRay (originEvent k s₀) θ t
  have hvar : 0 < σSq := hP.variance_pos
  have hδ : 0 < δ := durationMean_pos hP
  have hM_eq : s₀ + δ = M :=
    (expectedLastEvent_eq_start_add_durationMean s₀
      (hP.memLp_duration.integrable one_le_two)).symm
  have horig_mem : originEvent k s₀ ∈ orderedEventSet k s₀ :=
    boundaryEventSet_subset_orderedEventSet k s₀ (originEvent_mem_boundaryEventSet s₀)
  have hr_maps : MapsTo r (Set.Ioo (0 : ℝ) 1) (orderedEventSet k s₀) := fun t ht ↦
    depthRay_mem_orderedEventSet horig_mem (centralPoint_mem_orderedEventSet hP)
      ⟨ht.1.le, ht.2.le⟩
  have hr_tendsto : Tendsto r (𝓝[>] (0 : ℝ)) (𝓝 (originEvent k s₀)) := by
    have h0 : r 0 = originEvent k s₀ := depthRay_zero _ _
    rw [← h0]
    exact ((continuous_depthRay (originEvent k s₀) θ).tendsto 0).mono_left nhdsWithin_le_nhds
  have hr_within : Tendsto r (𝓝[>] (0 : ℝ)) (𝓝[orderedEventSet k s₀] (originEvent k s₀)) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within r hr_tendsto
      (eventually_of_mem (Ioo_mem_nhdsGT zero_lt_one) fun _ ht ↦ hr_maps ht)
  have hlim0 : Tendsto (fun t ↦ productDepth s₀ P (r t)) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    have hcomp := hcont.tendsto.comp hr_within
    rwa [productDepth_originEvent] at hcomp
  have hformula : ∀ᶠ t in 𝓝[>] (0 : ℝ),
      productDepth s₀ P (r t) =
        mahalanobisDepth1D M σSq (s₀ + t * δ) ^ (|s₀ + t * δ - M| / δ) := by
    filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
    have hmem : r t ∈ orderedEventSet k s₀ := by
      rw [mem_orderedEventSet_iff_forall_interEventTime_nonneg]
      intro i
      dsimp only [r]
      rw [interEventTime_depthRay]
      have h0 : interEventTime s₀ (originEvent k s₀) i = 0 := by
        by_cases hi : i.1 = 0
        · rw [interEventTime_def, dite_eq_left hi, originEvent_apply, sub_self]
        · rw [interEventTime_of_ne_zero _ _ hi, originEvent_apply, originEvent_apply, sub_self]
      rw [h0, interEventTime_centralPoint]
      simp only [mul_zero, zero_add]
      positivity [hP.expectedRelInterval_pos i]
    have hlast : lastEvent (r t) = s₀ + t * δ := by
      have h1 := lastEvent_depthRay_sub s₀ (originEvent k s₀) θ t
      have horig_last : lastEvent (originEvent k s₀) = s₀ := by simp [lastEvent_apply]
      have hθ_last : lastEvent θ = s₀ + δ := by
        rw [lastEvent_centralPoint_eq hP]
        exact hM_eq.symm
      dsimp only [r]
      rw [horig_last, hθ_last] at h1
      linarith
    have hlt : s₀ < lastEvent (r t) := by rw [hlast]; linarith [mul_pos ht hδ]
    have hcond_one : condDepth s₀ P (r t) = 1 := by
      rw [condDepth_of_mem hmem hlt]
      refine Finset.prod_eq_one fun i _ ↦ ?_
      dsimp only [r]
      rw [interEventTime_depthRay]
      have h0 : interEventTime s₀ (originEvent k s₀) i = 0 := by
        by_cases hi : i.1 = 0
        · rw [interEventTime_def, dite_eq_left hi, originEvent_apply, sub_self]
        · rw [interEventTime_of_ne_zero _ _ hi, originEvent_apply, originEvent_apply, sub_self]
      rw [h0, interEventTime_centralPoint, hlast]
      have htne : t ≠ 0 := ht.ne'
      have hδne : δ ≠ 0 := hδ.ne'
      have hrelne : expectedRelInterval s₀ P i ≠ 0 := (hP.expectedRelInterval_pos i).ne'
      have hratio : ((1 - t) * 0 + t * (δ * expectedRelInterval s₀ P i)) /
          ((s₀ + t * δ - s₀) * expectedRelInterval s₀ P i) = 1 := by
        field_simp [htne, hδne, hrelne]
        ring
      rw [hratio, Real.one_rpow]
    rw [productDepth_of_mem hmem hlt, genProductDepth_def, marginalMahalanobisDepth_def,
      hcond_one, mul_one, hM_eq, hlast]
    have hden : M - s₀ = δ := by rw [← hM_eq]; ring
    rw [hden]
  have hlim_pos : Tendsto
      (fun t : ℝ ↦ mahalanobisDepth1D M σSq (s₀ + t * δ) ^ (|s₀ + t * δ - M| / δ))
      (𝓝[>] (0 : ℝ)) (𝓝 (mahalanobisDepth1D M σSq s₀ ^ (|s₀ - M| / δ))) := by
    have hbase : Continuous (fun t : ℝ ↦ mahalanobisDepth1D M σSq (s₀ + t * δ)) := by
      have hfn : (fun t : ℝ ↦ mahalanobisDepth1D M σSq (s₀ + t * δ)) =
          fun t ↦ (1 + (s₀ + t * δ - M) ^ 2 / σSq)⁻¹ :=
        funext fun t ↦ mahalanobisDepth1D_def _ _ _
      rw [hfn]
      refine (continuous_const.add
        ((((continuous_const.add (continuous_id.mul continuous_const)).sub
          continuous_const).pow 2).div_const _)).inv₀ fun t ↦ ?_
      have hpos : 0 < 1 + (s₀ + t * δ - M) ^ 2 / σSq := by positivity
      exact hpos.ne'
    have hexp : Continuous (fun t : ℝ ↦ |s₀ + t * δ - M| / δ) :=
      (((continuous_const.add (continuous_id.mul continuous_const)).sub
        continuous_const).abs.div_const _)
    have hpow : Continuous
        (fun t : ℝ ↦ mahalanobisDepth1D M σSq (s₀ + t * δ) ^ (|s₀ + t * δ - M| / δ)) :=
      hbase.rpow hexp fun t ↦ Or.inl (mahalanobisDepth1D_pos hvar _).ne'
    have h0 : mahalanobisDepth1D M σSq (s₀ + (0 : ℝ) * δ) ^ (|s₀ + (0 : ℝ) * δ - M| / δ) =
        mahalanobisDepth1D M σSq s₀ ^ (|s₀ - M| / δ) := by ring_nf
    rw [← h0]
    exact (hpow.tendsto 0).mono_left nhdsWithin_le_nhds
  have heq_lim : mahalanobisDepth1D M σSq s₀ ^ (|s₀ - M| / δ) = 0 :=
    tendsto_nhds_unique (hlim_pos.congr' (hformula.mono fun _ h ↦ h.symm)) hlim0
  have hgt_zero : 0 < mahalanobisDepth1D M σSq s₀ ^ (|s₀ - M| / δ) :=
    Real.rpow_pos_of_pos (mahalanobisDepth1D_pos hvar s₀) _
  linarith

/-- Consequently, `productDepth s₀ P` is not continuous on all of `orderedEventSet k s₀`
(including the corner `originEvent k s₀`). -/
theorem not_continuousOn_orderedEventSet {k : ℕ} [NeZero k] {s₀ : ℝ}
    {P : Measure (EuclideanSpace ℝ (Fin k))} [IsProbabilityMeasure P]
    (hP : IsPointProcessDist s₀ P) :
    ¬ ContinuousOn (productDepth s₀ P) (orderedEventSet k s₀) :=
  fun hcont ↦ not_continuousWithinAt_originEvent hP
    (hcont (originEvent k s₀)
      (boundaryEventSet_subset_orderedEventSet k s₀ (originEvent_mem_boundaryEventSet s₀)))

private theorem depthRay_origin_centralPoint_mem_interior {k : ℕ} [NeZero k] {s₀ : ℝ}
    {P : Measure (EuclideanSpace ℝ (Fin k))} [IsProbabilityMeasure P]
    (hP : IsPointProcessDist s₀ P) {t : ℝ} (ht : 0 < t) :
    depthRay (originEvent k s₀) (centralPoint s₀ P) t ∈
      orderedEventSet k s₀ \ boundaryEventSet k s₀ := by
  rw [mem_orderedEventSet_sdiff_boundary_iff]
  intro i
  rw [interEventTime_depthRay]
  have h0 : interEventTime s₀ (originEvent k s₀) i = 0 := by
    by_cases hi : i.1 = 0
    · rw [interEventTime_def, dite_eq_left hi, originEvent_apply, sub_self]
    · rw [interEventTime_of_ne_zero _ _ hi, originEvent_apply, originEvent_apply, sub_self]
  rw [h0, interEventTime_centralPoint, mul_zero, zero_add]
  have hδ : 0 < durationMean s₀ P := durationMean_pos hP
  have hrel : 0 < expectedRelInterval s₀ P i := hP.expectedRelInterval_pos i
  positivity

private theorem tendsto_depthRay_origin_centralPoint_within {k : ℕ} [NeZero k] {s₀ : ℝ}
    {P : Measure (EuclideanSpace ℝ (Fin k))} [IsProbabilityMeasure P]
    (hP : IsPointProcessDist s₀ P) :
    Tendsto (fun t : ℝ ↦ depthRay (originEvent k s₀) (centralPoint s₀ P) t)
      (𝓝[>] (0 : ℝ)) (𝓝[orderedEventSet k s₀] (originEvent k s₀)) := by
  have hr_tendsto : Tendsto (fun t : ℝ ↦ depthRay (originEvent k s₀) (centralPoint s₀ P) t)
      (𝓝[>] (0 : ℝ)) (𝓝 (originEvent k s₀)) := by
    have h1 := ((continuous_depthRay (originEvent k s₀) (centralPoint s₀ P)).tendsto 0).mono_left
      (nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ)))
    rwa [depthRay_zero] at h1
  refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hr_tendsto ?_
  filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
  exact (depthRay_origin_centralPoint_mem_interior hP ht).1

private theorem tendsto_productDepth_interiorRay {k : ℕ} [NeZero k] {s₀ : ℝ}
    {P : Measure (EuclideanSpace ℝ (Fin k))} [IsProbabilityMeasure P]
    (hP : IsPointProcessDist s₀ P) :
    Tendsto (fun t : ℝ ↦
        productDepth s₀ P (depthRay (originEvent k s₀) (centralPoint s₀ P) t))
      (𝓝[>] (0 : ℝ))
      (𝓝 (mahalanobisDepth1D (expectedLastEvent P) (durationVar s₀ P) s₀ ^
        (|s₀ - expectedLastEvent P| / durationMean s₀ P))) := by
  let θ := centralPoint s₀ P
  let M := expectedLastEvent P
  let σSq := durationVar s₀ P
  let δ := durationMean s₀ P
  have hvar : 0 < σSq := hP.variance_pos
  have hδ : 0 < δ := durationMean_pos hP
  have hM_eq : s₀ + δ = M :=
    (expectedLastEvent_eq_start_add_durationMean s₀
      (hP.memLp_duration.integrable one_le_two)).symm
  have hformula : ∀ᶠ t in 𝓝[>] (0 : ℝ),
      productDepth s₀ P (depthRay (originEvent k s₀) θ t) =
        mahalanobisDepth1D M σSq (s₀ + t * δ) ^ (|s₀ + t * δ - M| / δ) := by
    filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
    have hmem : depthRay (originEvent k s₀) θ t ∈ orderedEventSet k s₀ :=
      (depthRay_origin_centralPoint_mem_interior hP ht).1
    have hlast : lastEvent (depthRay (originEvent k s₀) θ t) = s₀ + t * δ := by
      have h1 := lastEvent_depthRay_sub s₀ (originEvent k s₀) θ t
      have horig_last : lastEvent (originEvent k s₀) = s₀ := by simp [lastEvent_apply]
      have hθ_last : lastEvent θ = s₀ + δ := by
        rw [lastEvent_centralPoint_eq hP]
        exact hM_eq.symm
      rw [horig_last, hθ_last] at h1
      linarith
    have hlt : s₀ < lastEvent (depthRay (originEvent k s₀) θ t) := by
      rw [hlast]; linarith [mul_pos ht hδ]
    have hcond_one : condDepth s₀ P (depthRay (originEvent k s₀) θ t) = 1 := by
      rw [condDepth_of_mem hmem hlt]
      refine Finset.prod_eq_one fun i _ ↦ ?_
      rw [interEventTime_depthRay]
      have h0 : interEventTime s₀ (originEvent k s₀) i = 0 := by
        by_cases hi : i.1 = 0
        · rw [interEventTime_def, dite_eq_left hi, originEvent_apply, sub_self]
        · rw [interEventTime_of_ne_zero _ _ hi, originEvent_apply, originEvent_apply, sub_self]
      rw [h0, interEventTime_centralPoint, hlast]
      have htne : t ≠ 0 := ht.ne'
      have hδne : δ ≠ 0 := hδ.ne'
      have hrelne : expectedRelInterval s₀ P i ≠ 0 := (hP.expectedRelInterval_pos i).ne'
      have hratio : ((1 - t) * 0 + t * (δ * expectedRelInterval s₀ P i)) /
          ((s₀ + t * δ - s₀) * expectedRelInterval s₀ P i) = 1 := by
        field_simp [htne, hδne, hrelne]
        ring
      rw [hratio, Real.one_rpow]
    rw [productDepth_of_mem hmem hlt, genProductDepth_def, marginalMahalanobisDepth_def,
      hcond_one, mul_one, hM_eq, hlast]
    have hden : M - s₀ = δ := by rw [← hM_eq]; ring
    rw [hden]
  have hlim_pos : Tendsto
      (fun t : ℝ ↦ mahalanobisDepth1D M σSq (s₀ + t * δ) ^ (|s₀ + t * δ - M| / δ))
      (𝓝[>] (0 : ℝ)) (𝓝 (mahalanobisDepth1D M σSq s₀ ^ (|s₀ - M| / δ))) := by
    have hbase : Continuous (fun t : ℝ ↦ mahalanobisDepth1D M σSq (s₀ + t * δ)) := by
      have hfn : (fun t : ℝ ↦ mahalanobisDepth1D M σSq (s₀ + t * δ)) =
          fun t ↦ (1 + (s₀ + t * δ - M) ^ 2 / σSq)⁻¹ :=
        funext fun t ↦ mahalanobisDepth1D_def _ _ _
      rw [hfn]
      refine (continuous_const.add
        ((((continuous_const.add (continuous_id.mul continuous_const)).sub
          continuous_const).pow 2).div_const _)).inv₀ fun t ↦ ?_
      have hpos : 0 < 1 + (s₀ + t * δ - M) ^ 2 / σSq := by positivity
      exact hpos.ne'
    have hexp : Continuous (fun t : ℝ ↦ |s₀ + t * δ - M| / δ) :=
      (((continuous_const.add (continuous_id.mul continuous_const)).sub
        continuous_const).abs.div_const _)
    have hpow : Continuous
        (fun t : ℝ ↦ mahalanobisDepth1D M σSq (s₀ + t * δ) ^ (|s₀ + t * δ - M| / δ)) :=
      hbase.rpow hexp fun t ↦ Or.inl (mahalanobisDepth1D_pos hvar _).ne'
    have h0 : mahalanobisDepth1D M σSq (s₀ + (0 : ℝ) * δ) ^ (|s₀ + (0 : ℝ) * δ - M| / δ) =
        mahalanobisDepth1D M σSq s₀ ^ (|s₀ - M| / δ) := by ring_nf
    rw [← h0]
    exact (hpow.tendsto 0).mono_left nhdsWithin_le_nhds
  exact hlim_pos.congr' (hformula.mono fun _ h ↦ h.symm)

/-- Totalization-independent corner discontinuity: any function `f` agreeing with
`productDepth s₀ P` on the interior `orderedEventSet k s₀ \ boundaryEventSet k s₀` and vanishing
at `originEvent k s₀` fails to be continuous within `orderedEventSet k s₀` at `originEvent k s₀`. -/
theorem not_continuousWithinAt_originEvent_of_eqOn_interior {k : ℕ} [NeZero k] {s₀ : ℝ}
    {P : Measure (EuclideanSpace ℝ (Fin k))} [IsProbabilityMeasure P]
    (hP : IsPointProcessDist s₀ P) {f : EuclideanSpace ℝ (Fin k) → ℝ}
    (heq : Set.EqOn f (productDepth s₀ P) (orderedEventSet k s₀ \ boundaryEventSet k s₀))
    (hzero : f (originEvent k s₀) = 0) :
    ¬ ContinuousWithinAt f (orderedEventSet k s₀) (originEvent k s₀) := by
  intro hcont
  have hlim0 : Tendsto (fun t : ℝ ↦
      f (depthRay (originEvent k s₀) (centralPoint s₀ P) t)) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    have hcomp := hcont.tendsto.comp (tendsto_depthRay_origin_centralPoint_within hP)
    rwa [hzero] at hcomp
  have hfeq : ∀ᶠ t in 𝓝[>] (0 : ℝ),
      productDepth s₀ P (depthRay (originEvent k s₀) (centralPoint s₀ P) t) =
        f (depthRay (originEvent k s₀) (centralPoint s₀ P) t) := by
    filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
    exact (heq (depthRay_origin_centralPoint_mem_interior hP ht)).symm
  have hlim_pos := (tendsto_productDepth_interiorRay hP).congr' hfeq
  have heq_lim : mahalanobisDepth1D (expectedLastEvent P) (durationVar s₀ P) s₀ ^
      (|s₀ - expectedLastEvent P| / durationMean s₀ P) = 0 :=
    tendsto_nhds_unique hlim_pos hlim0
  have hgt_zero : 0 < mahalanobisDepth1D (expectedLastEvent P) (durationVar s₀ P) s₀ ^
      (|s₀ - expectedLastEvent P| / durationMean s₀ P) :=
    Real.rpow_pos_of_pos (mahalanobisDepth1D_pos hP.variance_pos s₀) _
  linarith

/-- No continuous extension across the corner for `k ≥ 2`: regardless of the value assigned at
`originEvent k s₀`, any function `f` agreeing with `productDepth s₀ P` on
`orderedEventSet k s₀ \ {originEvent k s₀}` fails to be continuous within `orderedEventSet k s₀`
at `originEvent k s₀`, since the interior ray converges to a strictly positive limit while a
boundary ray converges to `0`. -/
theorem no_continuous_extension_at_originEvent {k : ℕ} [NeZero k] (hk : 2 ≤ k) {s₀ : ℝ}
    {P : Measure (EuclideanSpace ℝ (Fin k))} [IsProbabilityMeasure P]
    (hP : IsPointProcessDist s₀ P) {f : EuclideanSpace ℝ (Fin k) → ℝ}
    (heq : Set.EqOn f (productDepth s₀ P) (orderedEventSet k s₀ \ {originEvent k s₀})) :
    ¬ ContinuousWithinAt f (orderedEventSet k s₀) (originEvent k s₀) := by
  intro hcont
  -- Limit along the interior ray equals a strictly positive value.
  have hlim_f_int : Tendsto (fun t : ℝ ↦
      f (depthRay (originEvent k s₀) (centralPoint s₀ P) t))
      (𝓝[>] (0 : ℝ)) (𝓝 (f (originEvent k s₀))) :=
    hcont.tendsto.comp (tendsto_depthRay_origin_centralPoint_within hP)
  have hfeq_int : ∀ᶠ t in 𝓝[>] (0 : ℝ),
      productDepth s₀ P (depthRay (originEvent k s₀) (centralPoint s₀ P) t) =
        f (depthRay (originEvent k s₀) (centralPoint s₀ P) t) := by
    filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
    have hint := depthRay_origin_centralPoint_mem_interior hP ht
    have hne : depthRay (originEvent k s₀) (centralPoint s₀ P) t ≠ originEvent k s₀ := fun h ↦ by
      have hmem_bdy : depthRay (originEvent k s₀) (centralPoint s₀ P) t ∈ boundaryEventSet k s₀ :=
        h.symm ▸ originEvent_mem_boundaryEventSet s₀
      exact hint.2 hmem_bdy
    exact (heq ⟨hint.1, hne⟩).symm
  have hval_pos : f (originEvent k s₀) =
      mahalanobisDepth1D (expectedLastEvent P) (durationVar s₀ P) s₀ ^
        (|s₀ - expectedLastEvent P| / durationMean s₀ P) :=
    tendsto_nhds_unique hlim_f_int ((tendsto_productDepth_interiorRay hP).congr' hfeq_int)
  -- Limit along the boundary ray `(s₀, ..., s₀, s₀ + t)` equals `0`.
  let b : ℝ → EuclideanSpace ℝ (Fin k) := fun t ↦
    (EuclideanSpace.equiv (Fin k) ℝ).symm fun i ↦ if i = lastIdx then s₀ + t else s₀
  have hb_apply : ∀ (t : ℝ) (i : Fin k), b t i = if i = lastIdx then s₀ + t else s₀ := by
    intro t i
    change ((EuclideanSpace.equiv (Fin k) ℝ) ((EuclideanSpace.equiv (Fin k) ℝ).symm
      fun i ↦ if i = lastIdx then s₀ + t else s₀)) i = _
    rw [ContinuousLinearEquiv.apply_symm_apply]
  have hb_zero : b 0 = originEvent k s₀ := by
    ext i
    rw [hb_apply, originEvent_apply]
    split_ifs <;> simp
  have hb_cont : Continuous b := by
    refine (EuclideanSpace.equiv (Fin k) ℝ).symm.continuous.comp (continuous_pi fun i ↦ ?_)
    by_cases hi : i = lastIdx
    · have hfun : (fun t : ℝ ↦ if i = lastIdx then s₀ + t else s₀) = fun t ↦ s₀ + t :=
        funext fun _ ↦ ite_eq_left_iff.mpr fun h ↦ absurd hi h
      rw [hfun]
      exact continuous_const.add continuous_id
    · have hfun : (fun t : ℝ ↦ if i = lastIdx then s₀ + t else s₀) = fun _ ↦ s₀ :=
        funext fun _ ↦ ite_eq_right_iff.mpr fun h ↦ absurd h hi
      rw [hfun]
      exact continuous_const
  have hb_mem_ordered : ∀ {t : ℝ}, 0 < t → b t ∈ orderedEventSet k s₀ := by
    intro t ht
    rw [mem_orderedEventSet_iff]
    refine ⟨fun i ↦ ?_, fun i j hij ↦ ?_⟩
    · rw [hb_apply]
      split_ifs <;> linarith
    · rw [hb_apply, hb_apply]
      split_ifs with hi hj
      · exact le_rfl
      · exact (hj (le_antisymm (le_lastIdx j) (hi ▸ hij))).elim
      · linarith
      · exact le_rfl
  have hzero_ne_last : (0 : Fin k) ≠ lastIdx := by
    intro h
    have hv : (0 : Fin k).1 = (lastIdx : Fin k).1 := congrArg Fin.val h
    rw [Fin.val_zero, lastIdx_def] at hv
    change 0 = k - 1 at hv
    omega
  have hb_within : Tendsto b (𝓝[>] (0 : ℝ)) (𝓝[orderedEventSet k s₀] (originEvent k s₀)) := by
    have hb_tendsto : Tendsto b (𝓝[>] (0 : ℝ)) (𝓝 (originEvent k s₀)) := by
      rw [← hb_zero]
      exact (hb_cont.tendsto 0).mono_left nhdsWithin_le_nhds
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hb_tendsto ?_
    filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
    exact hb_mem_ordered ht
  have hlim_f_bdy : Tendsto (fun t : ℝ ↦ f (b t)) (𝓝[>] (0 : ℝ)) (𝓝 (f (originEvent k s₀))) :=
    hcont.tendsto.comp hb_within
  have hfb_zero : ∀ᶠ t in 𝓝[>] (0 : ℝ), f (b t) = 0 := by
    filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
    have hmem : b t ∈ orderedEventSet k s₀ := hb_mem_ordered ht
    have hne : b t ≠ originEvent k s₀ := by
      intro h
      have hlast := congrArg lastEvent h
      rw [lastEvent_apply, hb_apply, ite_eq_left_iff.mpr fun h' ↦ absurd rfl h',
        lastEvent_apply, originEvent_apply] at hlast
      linarith
    have hbdy : b t ∈ boundaryEventSet k s₀ := by
      rw [mem_boundaryEventSet_iff]
      refine ⟨hmem, ⟨0, ?_⟩⟩
      rw [interEventTime_zero, hb_apply, ite_eq_right_iff.mpr fun h ↦ absurd h hzero_ne_last,
        sub_self]
    rw [heq ⟨hmem, hne⟩, productDepth_eq_zero_of_mem_boundaryEventSet hP hbdy]
  have hval_zero : f (originEvent k s₀) = 0 :=
    tendsto_nhds_unique hlim_f_bdy (tendsto_const_nhds.congr' (hfb_zero.mono fun _ h ↦ h.symm))
  have hgt_zero : 0 < mahalanobisDepth1D (expectedLastEvent P) (durationVar s₀ P) s₀ ^
      (|s₀ - expectedLastEvent P| / durationMean s₀ P) :=
    Real.rpow_pos_of_pos (mahalanobisDepth1D_pos hP.variance_pos s₀) _
  linarith

/-- Concrete HPP instantiation of `no_continuous_extension_at_originEvent` on the `k = 2, s₀ = 0,
λ = 2` witness `witnessHPPMeasure`. -/
theorem witnessHPP_no_continuous_extension {f : EuclideanSpace ℝ (Fin 2) → ℝ}
    (heq : Set.EqOn f (productDepth 0 witnessHPPMeasure)
      (orderedEventSet 2 0 \ {originEvent 2 0})) :
    ¬ ContinuousWithinAt f (orderedEventSet 2 0) (originEvent 2 0) :=
  no_continuous_extension_at_originEvent le_rfl witnessHPP_isPointProcessDist heq

end CornerDiscontinuity

end Papers.arxiv_2511_19375
