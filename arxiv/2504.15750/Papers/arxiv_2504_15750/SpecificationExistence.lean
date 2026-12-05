module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Paul Hulse, "Unique Bernoulli Gibbs states
   and g -measures", arXiv:2504.15750, https://arxiv.org/abs/2504.15750, DOI:
   https://doi.org/10.1017/etds.2026.10330. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2504_15750.Specification
public import PaperLib.Probability.StatisticalMechanics.GibbsExistence
public import Mathlib.Data.Int.Interval

import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Existence, Uniqueness, and Construction of Specifications and Gibbs States

Weak-$*$ closedness, cluster points, existence, and uniqueness characterizations for Gibbs states
and shift-invariant Gibbs states of continuous specifications, exhausting consistent extensions,
the ratio product formula, single-site determination of positive specifications, and the cocycle
counterexample and repaired converse theorem.

## Source correspondence (`main.tex`, Section 2, lines 446–564)

- Lines 446–460: weak-$*$ closedness, cluster points, existence, and uniqueness of Gibbs states.
- Lines 462–474: Cesàro-averaged measures and shift-invariant Gibbs states on `ℤ → S`.
- Lines 477–487: exhausting consistent extensions (`Specification.exists_unique_of_exhausting`)
  and non-uniqueness without marginal positivity (`line477_nonpositive_exhausting_not_unique`).
- Lines 499–536 (`\eqref{eq:spec}`): ratio product formula and single-site determination.
- Lines 538–563: single-site cocycle counterexample (`line555_singleSite_not_specification`) and
  repaired converse theorem (`Specification.exists_unique_of_singleSite_cocycle`).
-/

public section

namespace Papers.arxiv_2504_15750

open MeasureTheory hiding cylinder
open ProbabilityTheory SymbolicDynamics.FullShift Set Filter Topology BoundedContinuousFunction
open scoped ENNReal Topology BoundedContinuousFunction Specification

/-! ### Auxiliary kernel and measure helpers -/

section KernelHelpers
variable {I S : Type*} [Fintype S] [MeasurableSpace S] (V : Specification I S)

/-- Measurability of `V.piEval Λ g` when `g` is measurable. -/
theorem Specification.measurable_piEval (Λ : Finset I) {g : (I → S) → ℝ} (hg : Measurable g) :
    Measurable (V.piEval Λ g) := by
  rw [Specification.piEval_def]; exact measurable_sumOutside Λ ((V.measurable Λ).mul hg)

/-- Integrating a measurable observable against `V.volKernel Λ x` equals `V.piEval`. -/
theorem Specification.integral_volKernel_eq_piEval {Λ : Finset I} (hΛ : Λ.Nonempty) (x : I → S)
    {g : (I → S) → ℝ} (hg : Measurable g) : ∫ y, g y ∂(V.volKernel Λ x) = V.piEval Λ g x := by
  classical
  rw [V.volKernel_apply hΛ x, integral_finsetSum_measure (fun _ _ ↦
    (integrable_dirac' hg.stronglyMeasurable (by simp)).smul_measure ENNReal.ofReal_ne_top),
    Specification.piEval_apply, sumOutside_def]
  exact Finset.sum_congr rfl fun _ _ ↦ by
    rw [integral_smul_measure, ENNReal.toReal_ofReal (V.nonneg Λ _),
      integral_dirac' _ _ hg.stronglyMeasurable, smul_eq_mul]

/-- Tower property `V.piEval Λ (V.piEval K g) = V.piEval Λ g` for nonempty $K \subseteq \Lambda$. -/
theorem Specification.piEval_piEval_of_subset {K Λ : Finset I} (hK : K.Nonempty) (hKΛ : K ⊆ Λ)
    (g : (I → S) → ℝ) (x : I → S) : V.piEval Λ (V.piEval K g) x = V.piEval Λ g x := by
  classical
  rw [Specification.piEval_apply, Specification.piEval_apply, sumOutside_subset_eq hKΛ x,
    sumOutside_subset_eq hKΛ x, sumOutside_eq_sum_patch, sumOutside_eq_sum_patch]
  refine Finset.sum_congr rfl fun η _ ↦ ?_
  let w := patch (Λ \ K) x η
  have h1 : sumOutside K w (fun y ↦ V.phi Λ y * V.piEval K g y) =
      sumOutside K w (V.phi Λ) * V.piEval K g w := by
    rw [sumOutside_def, sumOutside_def, Finset.sum_mul]
    exact Finset.sum_congr rfl fun ζ _ ↦ congrArg (V.phi Λ (patch K w ζ) * ·) <| by
      rw [Specification.piEval_apply, Specification.piEval_apply]
      exact sumOutside_eq_of_agreeOn_compl (agreeOn_patch_compl K w ζ) _
  rw [h1, Specification.piEval_apply, ← sumOutside_mul_left,
    sumOutside_eq_sum_patch K w (fun y ↦ sumOutside K w (V.phi Λ) * (V.phi K y * g y)),
    sumOutside_eq_sum_patch K w (fun y ↦ V.phi Λ y * g y)]
  exact Finset.sum_congr rfl fun ζ _ ↦ by
    rw [(sumOutside_eq_of_agreeOn_compl (agreeOn_patch_compl K w ζ) _).symm, ← mul_assoc,
      mul_comm (sumOutside K _ _) (V.phi K _), ← V.consistent hK hKΛ]

/-- Pointwise bound `|V.piEval Λ g x| ≤ M` when `|g y| ≤ M` everywhere and `Λ` is nonempty. -/
theorem Specification.abs_piEval_le {Λ : Finset I} (hΛ : Λ.Nonempty) {g : (I → S) → ℝ} {M : ℝ}
    (hM : ∀ y, |g y| ≤ M) (x : I → S) : |V.piEval Λ g x| ≤ M := by
  classical
  rw [Specification.piEval_apply, sumOutside_def]
  calc |∑ ζ : Λ → S, V.phi Λ (patch Λ x ζ) * g (patch Λ x ζ)|
      ≤ ∑ ζ : Λ → S, |V.phi Λ (patch Λ x ζ) * g (patch Λ x ζ)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ ζ : Λ → S, V.phi Λ (patch Λ x ζ) * M := Finset.sum_le_sum fun _ _ ↦ by
        rw [abs_mul, abs_of_nonneg (V.nonneg Λ _)]
        exact mul_le_mul_of_nonneg_left (hM _) (V.nonneg Λ _)
    _ = M := by rw [← Finset.sum_mul, ← sumOutside_def, V.sum_eq_one Λ x hΛ, one_mul]

private lemma volKernel_dlr_of_subset {K Λ : Finset I} (hΛ : Λ.Nonempty) (hKΛ : K ⊆ Λ)
    (x : I → S) {g : (I → S) → ℝ} (hg : Measurable g) :
    ∫ ξ, g ξ ∂(V.volKernel Λ x) =
      ∫ ξ, (∫ ξ', g (spliceConfig K ξ' ξ) ∂(V.volKernel K ξ)) ∂(V.volKernel Λ x) := by
  by_cases hK : K.Nonempty
  · rw [show (fun ξ ↦ ∫ ξ', g (spliceConfig K ξ' ξ) ∂(V.volKernel K ξ)) = V.piEval K g from
        funext fun ξ ↦ V.integral_volKernel_of_nonempty hK ξ hg,
      V.integral_volKernel_eq_piEval hΛ x hg,
      V.integral_volKernel_eq_piEval hΛ x (V.measurable_piEval K hg),
      V.piEval_piEval_of_subset hK hKΛ g x]
  · obtain rfl := Finset.not_nonempty_iff_eq_empty.mp hK
    congr with ξ; simp [V.volKernel_empty, integral_const]

private lemma continuous_if_of_isClopen {Ω : Type*} [TopologicalSpace Ω] {P : Ω → Prop}
    [DecidablePred P] (hP : IsClopen {x | P x}) {f g : Ω → ℝ} (hf : Continuous f)
    (hg : Continuous g) : Continuous fun x ↦ if P x then f x else g x := by
  refine continuous_iff_continuousAt.mpr fun x ↦ ?_
  by_cases hx : P x
  · exact hf.continuousAt.congr <| by
      filter_upwards [hP.isOpen.mem_nhds hx] with y hy; simp [Set.mem_ofPred_eq.mp hy]
  · exact hg.continuousAt.congr <| by
      filter_upwards [hP.isClosed.isOpen_compl.mem_nhds hx] with y hy; simp [show ¬ P y from hy]

omit [Fintype S] in
private lemma measure_eq_of_integral_continuousMap_eq [Countable I] [Finite S] [TopologicalSpace S]
    [DiscreteTopology S] [BorelSpace S] {μ ν : Measure (I → S)} [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] (h : ∀ f : C(I → S, ℝ), ∫ x, f x ∂μ = ∫ x, f x ∂ν) : μ = ν := by
  classical
  refine ext_of_generate_finite (squareCylinders fun _ ↦ {s : Set S | MeasurableSet s})
    generateFrom_squareCylinders.symm
    (isPiSystem_squareCylinders (fun _ ↦ MeasurableSpace.isPiSystem_measurableSet)
      fun _ ↦ MeasurableSet.univ) (fun E hE ↦ ?_) (by rw [measure_univ, measure_univ])
  have hcl : IsClopen E := isClopen_squareCylinder hE
  have hreal : μ.real E = ν.real E := by
    rw [← integral_indicator_one hcl.isOpen.measurableSet,
      ← integral_indicator_one hcl.isOpen.measurableSet]
    exact h ⟨E.indicator 1, by
      rw [show E.indicator (1 : (I → S) → ℝ) = fun x ↦ if x ∈ E then (1 : ℝ) else 0 from
        funext fun x ↦ by simp [Set.indicator]]
      exact continuous_if_of_isClopen hcl continuous_const continuous_const⟩
  simp only [measureReal_def] at hreal
  exact (ENNReal.toReal_eq_toReal_iff' (measure_ne_top μ E) (measure_ne_top ν E)).mp hreal

private lemma isProbabilityMeasure_of_integral_one_eq_one {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} (h : ∫ _ : Ω, (1 : ℝ) ∂μ = 1) : IsProbabilityMeasure μ := by
  refine ⟨?_⟩; rw [integral_const, smul_eq_mul, mul_one, measureReal_def] at h
  have hne : μ Set.univ ≠ ⊤ := fun htop ↦ by rw [htop] at h; norm_num at h
  rw [← ENNReal.ofReal_toReal hne, h, ENNReal.ofReal_one]

private lemma false_of_mapClusterPt_abs_integral_sub_ge {Ω ι : Type*} [TopologicalSpace Ω]
    [CompactSpace Ω] [MeasurableSpace Ω] [OpensMeasurableSpace Ω] {L : Filter ι}
    {μs : ι → ProbabilityMeasure Ω} {ν : ProbabilityMeasure Ω} {μ : Measure Ω}
    (hclus : MapClusterPt ν L μs) (hν : (ν : Measure Ω) = μ) (f : C(Ω, ℝ)) {ε : ℝ}
    (hε : 0 < ε) (hge : ∀ i, ε ≤ |∫ y, f y ∂(μs i : Measure Ω) - ∫ y, f y ∂μ|) : False := by
  let F : ProbabilityMeasure Ω → ℝ := fun ρ ↦ |∫ y, f y ∂(ρ : Measure Ω) - ∫ y, f y ∂μ|
  have hle : ε ≤ F ν :=
    isClosed_Ici.closure_subset_iff.mpr (by rintro _ ⟨i, -, rfl⟩; exact hge i) <|
      (hclus.continuousAt_comp (((ProbabilityMeasure.continuous_integral_continuousMap f).sub
        continuous_const).abs).continuousAt).clusterPt.mem_closure_of_mem _
        (Filter.image_mem_map Filter.univ_mem)
  have h0 : F ν = 0 := by simp [F, hν]
  linarith

private lemma abs_integral_sub_le_of_forall {Ω : Type*} [MeasurableSpace Ω] {ν : Measure Ω}
    [IsProbabilityMeasure ν] {g : Ω → ℝ} {c ε : ℝ} (hg : Integrable g ν)
    (hbd : ∀ x, |g x - c| ≤ ε) : |∫ x, g x ∂ν - c| ≤ ε := by
  rw [← show ∫ _, c ∂ν = c by simp, ← integral_sub hg (integrable_const c)]
  exact abs_integral_le_integral_abs.trans <|
    (integral_mono_of_nonneg (Eventually.of_forall fun _ ↦ abs_nonneg _)
      (integrable_const ε) (Eventually.of_forall hbd)).trans (by simp)

private lemma integrable_piEval_continuous [Countable I] [TopologicalSpace S] [DiscreteTopology S]
    [BorelSpace S] {Λ : Finset I} (hΛ : Λ.Nonempty) (f : C(I → S, ℝ)) {ν : Measure (I → S)}
    [IsProbabilityMeasure ν] : Integrable (V.piEval Λ f) ν := by
  let fb : (I → S) →ᵇ ℝ := mkOfCompact f
  exact Integrable.of_bound (V.measurable_piEval Λ f.continuous.measurable).aestronglyMeasurable
    ‖fb‖ (Eventually.of_forall fun x ↦ by
      rw [Real.norm_eq_abs]; exact V.abs_piEval_le hΛ (fun y ↦ by
        simpa [fb, Real.norm_eq_abs] using fb.norm_coe_le_norm y) x)

end KernelHelpers

/-! ### Weak-$*$ closedness, cluster points, existence, and uniqueness of Gibbs states -/

section GibbsExistenceUniqueness
variable {I S : Type*} [Countable I] [Fintype S] [TopologicalSpace S]
  [DiscreteTopology S] [MeasurableSpace S] [BorelSpace S] (V : Specification I S)

/-- For a continuous specification `V`, the set of Gibbs states is closed in the weak-$*$
topology on `ProbabilityMeasure (I → S)`. -/
theorem Specification.isClosed_isGibbsState (hcont : V.IsContinuous) :
    IsClosed {μ : ProbabilityMeasure (I → S) | V.IsGibbsState (μ : Measure (I → S))} := by
  have hFeller := V.isFellerVolKernel_of_isContinuous hcont
  rw [show {μ : ProbabilityMeasure (I → S) | V.IsGibbsState (μ : Measure (I → S))} =
      ⋂ (Γ : Finset I) (f : C(I → S, ℝ)), {μ : ProbabilityMeasure (I → S) |
        ∫ ξ, f ξ ∂(μ : Measure (I → S)) =
          ∫ ξ, (∫ ξ', f (spliceConfig Γ ξ' ξ) ∂(V.volKernel Γ ξ)) ∂(μ : Measure (I → S))} from by
    ext μ; simp only [Set.mem_ofPred_eq, Set.mem_iInter, V.isGibbsState_iff_isVolDLRCompatible,
      isVolDLRCompatible_iff_forall_continuousMap]
    exact ⟨fun h ↦ h.2, fun h ↦ ⟨inferInstance, h⟩⟩]
  refine isClosed_iInter fun Γ ↦ isClosed_iInter fun f ↦
    isClosed_eq (ProbabilityMeasure.continuous_integral_continuousMap f)
      (ProbabilityMeasure.continuous_integral_continuousMap
        (⟨fun ξ ↦ ∫ ξ', f (spliceConfig Γ ξ' ξ) ∂(V.volKernel Γ ξ), hFeller Γ f⟩ : C(I → S, ℝ)))

private lemma isGibbsState_of_mapClusterPt_volKernel_filter (hcont : V.IsContinuous)
    {ι : Type*} {L : Filter ι} {Λ : ι → Finset I} (hΛ : ∀ i : I, ∀ᶠ a in L, i ∈ Λ a)
    {x : ι → I → S} {μ : ProbabilityMeasure (I → S)}
    (hclus : MapClusterPt μ L
      (fun a ↦ (⟨V.volKernel (Λ a) (x a), inferInstance⟩ : ProbabilityMeasure (I → S)))) :
    V.IsGibbsState (μ : Measure (I → S)) := by
  rw [V.isGibbsState_iff_isVolDLRCompatible]
  refine ⟨inferInstance, isVolDLRCompatible_of_mapClusterPt
    (V.isFellerVolKernel_of_isContinuous hcont) hclus fun Γ ↦ ?_⟩
  by_cases hΓ : Γ.Nonempty
  · exact ((Filter.eventually_all_finset Γ).mpr fun i _ ↦ hΛ i).mono fun a ha f ↦
      volKernel_dlr_of_subset V (hΓ.mono ha) ha (x a) f.continuous.measurable
  · obtain rfl := Finset.not_nonempty_iff_eq_empty.mp hΓ
    exact Eventually.of_forall fun _ _ ↦ by congr with ξ; simp [V.volKernel_empty, integral_const]

/-- Any weak-$*$ cluster point of `n ↦ V.volKernel (Λ n) (x n)` along an exhausting sequence
`Λ : ℕ → Finset I` is a Gibbs state for a continuous specification `V`. -/
theorem Specification.isGibbsState_of_mapClusterPt_volKernel (hcont : V.IsContinuous)
    {Λ : ℕ → Finset I} (hΛ : ∀ i : I, ∀ᶠ n in atTop, i ∈ Λ n) {x : ℕ → I → S}
    {μ : ProbabilityMeasure (I → S)}
    (hclus : MapClusterPt μ atTop
      (fun n ↦ (⟨V.volKernel (Λ n) (x n), inferInstance⟩ : ProbabilityMeasure (I → S)))) :
    V.IsGibbsState (μ : Measure (I → S)) :=
  isGibbsState_of_mapClusterPt_volKernel_filter V hcont hΛ hclus

/-- Every continuous specification on a countable finite-spin product space admits a Gibbs state. -/
theorem Specification.exists_isGibbsState_of_isContinuous [Nonempty S] (hcont : V.IsContinuous) :
    ∃ μ : Measure (I → S), V.IsGibbsState μ := by
  obtain ⟨s₀⟩ := ‹Nonempty S›
  obtain ⟨μ, hclus⟩ := exists_mapClusterPt_probabilityMeasure (L := (atTop : Filter (Finset I)))
    (fun Λ ↦ (⟨V.volKernel Λ (fun _ ↦ s₀), inferInstance⟩ : ProbabilityMeasure (I → S)))
  exact ⟨(μ : Measure (I → S)), isGibbsState_of_mapClusterPt_volKernel_filter V hcont
    (fun i ↦ Filter.eventually_atTop.mpr ⟨({i} : Finset I),
      fun _ hΛ ↦ hΛ (Finset.mem_singleton_self i)⟩) hclus⟩

/-- For a continuous specification `V` on a nonempty countable index set, uniqueness of the Gibbs
state `μ` is equivalent to uniform convergence of `x ↦ V.piEval Λ f x` to `∫ y, f y ∂μ` along
`Λ : Finset I → atTop` for all continuous observables `f`. -/
theorem Specification.unique_isGibbsState_iff_tendsto_piEval [Nonempty I] [Nonempty S]
    (hcont : V.IsContinuous) (μ : Measure (I → S)) :
    (V.IsGibbsState μ ∧ ∀ ν, V.IsGibbsState ν → ν = μ) ↔
      ∀ f : C(I → S, ℝ), ∀ ε > 0, ∃ K : Finset I, ∀ Λ : Finset I, K ⊆ Λ →
        ∀ x : I → S, |V.piEval Λ f x - ∫ y, f y ∂μ| < ε := by
  classical
  obtain ⟨i₀⟩ := ‹Nonempty I›
  refine ⟨fun ⟨_, huniq⟩ f ε hε ↦ ?_, fun hconv ↦ ?_⟩
  · by_contra hnot; push Not at hnot
    choose Λ hΛ_sub x hx_ge using fun K : Finset I ↦ hnot (insert i₀ K)
    obtain ⟨ν, hclus⟩ := exists_mapClusterPt_probabilityMeasure (L := (atTop : Filter (Finset I)))
      (fun K ↦ (⟨V.volKernel (Λ K) (x K), inferInstance⟩ : ProbabilityMeasure (I → S)))
    have hν_eq : (ν : Measure (I → S)) = μ := huniq _ <|
      isGibbsState_of_mapClusterPt_volKernel_filter V hcont
        (fun i ↦ Filter.eventually_atTop.mpr ⟨{i}, fun K hK ↦
          hΛ_sub K (Finset.mem_insert_of_mem (hK (Finset.mem_singleton_self i)))⟩) hclus
    exact false_of_mapClusterPt_abs_integral_sub_ge hclus hν_eq f hε fun K ↦ by
      have hΛne : (Λ K).Nonempty := ⟨i₀, hΛ_sub K (Finset.mem_insert_self i₀ K)⟩
      change ε ≤ |∫ y, f y ∂(V.volKernel (Λ K) (x K)) - ∫ y, f y ∂μ|
      rw [V.integral_volKernel_eq_piEval hΛne (x K) f.continuous.measurable]; exact hx_ge K
  · have hprobμ : IsProbabilityMeasure μ := by
      refine isProbabilityMeasure_of_integral_one_eq_one (eq_of_forall_dist_le fun ε hε ↦ ?_)
      obtain ⟨s₀⟩ := ‹Nonempty S›
      obtain ⟨K, hK⟩ := hconv (ContinuousMap.const (I → S) (1 : ℝ)) ε hε
      have h1 : V.piEval (insert i₀ K) (ContinuousMap.const (I → S) 1) (fun _ ↦ s₀) = 1 := by
        simpa [Specification.piEval_apply] using
          V.sum_eq_one (insert i₀ K) (fun _ ↦ s₀) ⟨i₀, Finset.mem_insert_self i₀ K⟩
      have hlt := hK (insert i₀ K) (Finset.subset_insert i₀ K) (fun _ ↦ s₀)
      rw [h1, abs_sub_comm] at hlt; simpa [Real.dist_eq] using hlt.le
    have huniq : ∀ ν, V.IsGibbsState ν → ν = μ := fun ν hν ↦ by
      have : IsProbabilityMeasure ν := (V.isGibbsState_iff ν).mp hν |>.1
      have hdlr := (V.isGibbsState_iff_isVolDLRCompatible ν).mp hν |>.2
      refine measure_eq_of_integral_continuousMap_eq fun f ↦ eq_of_forall_dist_le fun ε hε ↦ ?_
      obtain ⟨K, hK⟩ := hconv f ε hε
      let Λ := insert i₀ K; have hΛne : Λ.Nonempty := ⟨i₀, Finset.mem_insert_self i₀ K⟩
      rw [Real.dist_eq, (isVolDLRCompatible_iff_forall_continuousMap.mp hdlr) Λ f,
        integral_congr_ae (Eventually.of_forall fun x ↦
          V.integral_volKernel_of_nonempty hΛne x f.continuous.measurable)]
      exact abs_integral_sub_le_of_forall (integrable_piEval_continuous V hΛne f)
        fun x ↦ (hK Λ (Finset.subset_insert i₀ K) x).le
    obtain ⟨ν₀, hν₀⟩ := V.exists_isGibbsState_of_isContinuous hcont
    exact ⟨huniq ν₀ hν₀ ▸ hν₀, huniq⟩

end GibbsExistenceUniqueness

/-! ### Shift-invariant Gibbs states on `ℤ → S` -/

section ShiftInvariantGibbs

/-- Shift equivariance of `sumOutside` under integer translation. -/
theorem sumOutside_map_addLeft {S : Type*} [Fintype S] (i : ℤ) (Λ : Finset ℤ) (x : ℤ → S)
    (g : (ℤ → S) → ℝ) :
    sumOutside (Λ.map (Equiv.addLeft i).toEmbedding) x (fun y ↦ g (shift i y)) =
      sumOutside Λ (shift i x) g := by
  let Λ' := Λ.map (Equiv.addLeft i).toEmbedding
  let e : (Λ' → S) ≃ (Λ → S) :=
    ⟨fun ζ k ↦ ζ ⟨i + k.1, Finset.mem_map.mpr ⟨k.1, k.2, rfl⟩⟩,
     fun η k ↦ η ⟨k.1 - i, by
       obtain ⟨m, hm, hmk⟩ := Finset.mem_map.mp k.2
       have : k.1 - i = m := by dsimp at hmk; omega
       rwa [this]⟩,
     fun ζ ↦ funext fun k ↦ congrArg ζ (Subtype.ext (by dsimp; omega)),
     fun η ↦ funext fun k ↦ congrArg η (Subtype.ext (by dsimp; omega))⟩
  rw [sumOutside_eq_sum_patch, sumOutside_eq_sum_patch]
  refine Fintype.sum_equiv e _ _ fun ζ ↦ congrArg g <| funext fun k ↦ ?_
  rw [shift_apply]
  by_cases hk : k ∈ Λ
  · rw [patch_of_mem (show i + k ∈ Λ' from Finset.mem_map.mpr ⟨k, hk, rfl⟩), patch_of_mem hk]; rfl
  · have hik : i + k ∉ Λ' := fun h ↦ by
      obtain ⟨m, hm, hmk⟩ := Finset.mem_map.mp h
      exact hk ((show m = k by dsimp at hmk; omega) ▸ hm)
    rw [patch_of_notMem hik, patch_of_notMem hk, shift_apply]

/-- Shift equivariance of `V.piEval` for a shift-invariant specification on `ℤ → S`. -/
theorem Specification.piEval_shift {S : Type*} [Fintype S] [MeasurableSpace S]
    (V : Specification ℤ S) (hshift : V.IsShiftInvariant) (i : ℤ) {Λ : Finset ℤ}
    (hΛ : Λ.Nonempty) (g : (ℤ → S) → ℝ) (x : ℤ → S) :
    V.piEval (Λ.map (Equiv.addLeft i).toEmbedding) (fun y ↦ g (shift i y)) x =
      V.piEval Λ g (shift i x) := by
  rw [Specification.piEval_apply, Specification.piEval_apply, ← sumOutside_map_addLeft i Λ x,
    sumOutside_eq_sum_patch, sumOutside_eq_sum_patch]
  exact Finset.sum_congr rfl fun _ _ ↦ by rw [(V.isShiftInvariant_iff).mp hshift i Λ _ hΛ]

section CesaroMeasures
variable {S : Type*} [Fintype S] [TopologicalSpace S] [DiscreteTopology S]
  [MeasurableSpace S] [BorelSpace S] (V : Specification ℤ S)

omit [Fintype S] [TopologicalSpace S] [DiscreteTopology S] [BorelSpace S] in
private lemma measurable_shift_int (k : ℤ) : Measurable (shift (A := S) k) :=
  measurable_pi_iff.mpr fun j ↦ measurable_pi_apply (k + j)

private lemma ico_zero_nonempty {n : ℕ} (hn : 0 < n) : (Finset.Ico (0 : ℤ) (n : ℤ)).Nonempty :=
  ⟨0, Finset.mem_Ico.mpr ⟨le_rfl, Int.natCast_pos.mpr hn⟩⟩

/-- Cesàro-averaged finite-volume probability measure
`n⁻¹ ∑_{i=0}^{n-1} (shift i)_* (V.volKernel [0, n) x)` for `n ≥ 1` (and `dirac x` for `n = 0`). -/
noncomputable def Specification.cesaroVolMeasure (n : ℕ) (x : ℤ → S) :
    ProbabilityMeasure (ℤ → S) :=
  if hn : n = 0 then ⟨Measure.dirac x, inferInstance⟩
  else
    ⟨ENNReal.ofReal (n : ℝ)⁻¹ •
      ∑ i : Fin n, (V.volKernel (Finset.Ico 0 (n : ℤ)) x).map (shift (i.1 : ℤ)), by
      refine ⟨?_⟩
      rw [smul_apply, smul_eq_mul, ← Measure.sum_fintype,
        Measure.sum_apply _ MeasurableSet.univ, tsum_fintype]
      simp_rw [Measure.map_apply (measurable_shift_int _) MeasurableSet.univ, Set.preimage_univ,
        measure_univ, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
      have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
      rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (inv_nonneg.mpr hn_pos.le),
        inv_mul_cancel₀ hn_pos.ne', ENNReal.ofReal_one]⟩

/-- Integral of a continuous observable against `V.cesaroVolMeasure n x` for `0 < n`. -/
theorem Specification.integral_cesaroVolMeasure {n : ℕ} (hn : 0 < n) (x : ℤ → S)
    (f : C(ℤ → S, ℝ)) :
    ∫ y, f y ∂(V.cesaroVolMeasure n x : Measure (ℤ → S)) =
      (n : ℝ)⁻¹ * ∑ i ∈ Finset.range n,
        V.piEval (Finset.Ico 0 (n : ℤ)) (fun y ↦ f (shift (i : ℤ) y)) x := by
  rw [show (V.cesaroVolMeasure n x : Measure (ℤ → S)) = ENNReal.ofReal (n : ℝ)⁻¹ •
      ∑ i : Fin n, (V.volKernel (Finset.Ico 0 (n : ℤ)) x).map (shift (i.1 : ℤ)) by
        simp [Specification.cesaroVolMeasure, hn.ne'],
    integral_smul_measure, ENNReal.toReal_ofReal (by positivity), smul_eq_mul,
    integral_finsetSum_measure (fun i _ ↦ by
      have : IsProbabilityMeasure
          ((V.volKernel (Finset.Ico 0 (n : ℤ)) x).map (shift (i.1 : ℤ))) :=
        (Measure.isProbabilityMeasure_map_iff (measurable_shift_int _).aemeasurable).mpr
          inferInstance
      exact f.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))]
  congr 1; rw [← Fin.sum_univ_eq_sum_range]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [integral_map (measurable_shift_int (i.1 : ℤ)).aemeasurable f.continuous.aestronglyMeasurable]
  exact V.integral_volKernel_eq_piEval (ico_zero_nonempty hn) x (g := fun y ↦ f (shift (i.1 : ℤ) y))
    (f.continuous.comp (continuous_shift (i.1 : ℤ))).measurable

private lemma isShiftInvariant_isGibbsState_of_mapClusterPt_cesaro_seq
    (hcont : V.IsContinuous) (hshift : V.IsShiftInvariant)
    {m : ℕ → ℕ} (hm_pos : ∀ k, 0 < m k) (hm_top : Tendsto m atTop atTop)
    {x : ℕ → ℤ → S} {μ : ProbabilityMeasure (ℤ → S)}
    (hclus : MapClusterPt μ atTop (fun k ↦ V.cesaroVolMeasure (m k) (x k))) :
    V.IsGibbsState (μ : Measure (ℤ → S)) ∧
      MeasurePreserving (shift (1 : ℤ)) (μ : Measure (ℤ → S)) (μ : Measure (ℤ → S)) := by
  have hinv_nat : Tendsto (fun k ↦ ((m k : ℕ) : ℝ)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.comp hm_top)
  have hbd : ∀ f : C(ℤ → S, ℝ), ∀ y, |f y| ≤ ‖(mkOfCompact f : (ℤ → S) →ᵇ ℝ)‖ := fun f y ↦ by
    simpa [Real.norm_eq_abs] using (mkOfCompact f).norm_coe_le_norm y
  constructor
  · rw [V.isGibbsState_iff_isVolDLRCompatible]
    refine ⟨inferInstance, isVolDLRCompatible_of_tendsto_mapClusterPt
      (V.isFellerVolKernel_of_isContinuous hcont) hclus fun Γ f ↦ ?_⟩
    by_cases hΓ : Γ.Nonempty; swap
    · obtain rfl := Finset.not_nonempty_iff_eq_empty.mp hΓ
      refine tendsto_const_nhds.congr' (Eventually.of_forall fun _ ↦ ?_)
      dsimp only; rw [show (fun ξ ↦ ∫ ξ', f (spliceConfig ∅ ξ' ξ) ∂(V.volKernel ∅ ξ)) = f from
        funext fun ξ ↦ by simp [V.volKernel_empty, integral_const], sub_self]
    let M : ℝ := ‖(mkOfCompact f : (ℤ → S) →ᵇ ℝ)‖
    let Tf : C(ℤ → S, ℝ) := ⟨V.piEval Γ f, by
      rw [show V.piEval Γ f = fun ξ ↦ ∫ ξ', f (spliceConfig Γ ξ' ξ) ∂(V.volKernel Γ ξ) from
        funext fun ξ ↦ (V.integral_volKernel_of_nonempty hΓ ξ f.continuous.measurable).symm]
      exact V.isFellerVolKernel_of_isContinuous hcont Γ f⟩
    let R : ℕ := Γ.sup Int.natAbs
    have hR : ∀ j ∈ Γ, -(R : ℤ) ≤ j ∧ j ≤ (R : ℤ) := fun j hj ↦ by
      have := Finset.le_sup (f := Int.natAbs) hj; rcases Int.natAbs_eq j with h | h <;> omega
    refine squeeze_zero_norm' (Eventually.of_forall fun k ↦ ?_)
      (by simpa using hinv_nat.mul_const (((2 * R + 1 : ℕ) : ℝ) * (2 * M)))
    have hIco := ico_zero_nonempty (hm_pos k)
    rw [Real.norm_eq_abs, integral_congr_ae (Eventually.of_forall fun ξ ↦
        V.integral_volKernel_of_nonempty hΓ ξ f.continuous.measurable :
        (fun ξ ↦ ∫ ξ', f (spliceConfig Γ ξ' ξ) ∂(V.volKernel Γ ξ)) =ᵐ[_] Tf),
      V.integral_cesaroVolMeasure (hm_pos k) (x k) f,
      V.integral_cesaroVolMeasure (hm_pos k) (x k) Tf, ← mul_sub, ← Finset.sum_sub_distrib,
      abs_mul, abs_of_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _))]
    refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr (Nat.cast_nonneg _))
    let bad : Finset ℕ := (Finset.range (m k)).filter fun i ↦ ¬ (R ≤ i ∧ i + R < m k)
    have hzero : ∀ i ∈ Finset.range (m k), i ∉ bad →
        V.piEval (Finset.Ico 0 (m k : ℤ)) (fun y ↦ f (shift (i : ℤ) y)) (x k) -
          V.piEval (Finset.Ico 0 (m k : ℤ)) (fun y ↦ Tf (shift (i : ℤ) y)) (x k) = 0 := by
      intro i hi hnb
      have hgood : R ≤ i ∧ i + R < m k := by by_contra h; exact hnb (Finset.mem_filter.mpr ⟨hi, h⟩)
      have hsub : Γ.map (Equiv.addLeft (i : ℤ)).toEmbedding ⊆ Finset.Ico 0 (m k : ℤ) := by
        intro z hz; obtain ⟨j, hj, rfl⟩ := Finset.mem_map.mp hz; have ⟨_, _⟩ := hR j hj
        exact Finset.mem_Ico.mpr ⟨by dsimp; omega, by dsimp; omega⟩
      rw [show (fun y ↦ Tf (shift (i : ℤ) y)) =
            V.piEval (Γ.map (Equiv.addLeft (i : ℤ)).toEmbedding) (fun y ↦ f (shift (i : ℤ) y))
          from funext fun y ↦ (V.piEval_shift hshift (i : ℤ) hΓ f y).symm,
        V.piEval_piEval_of_subset hΓ.map hsub, sub_self]
    have hcard : bad.card ≤ 2 * R + 1 :=
      (Finset.card_le_card (show bad ⊆ Finset.range R ∪ Finset.Ico (m k - R - 1) (m k) from
        fun i hi ↦ by
          have ⟨h1, _⟩ := Finset.mem_filter.mp hi
          rw [Finset.mem_range] at h1
          rw [Finset.mem_union, Finset.mem_range, Finset.mem_Ico]; omega)
      ).trans ((Finset.card_union_le _ _).trans (by simp; omega))
    calc |∑ i ∈ Finset.range (m k), _|
        = |∑ i ∈ bad, _| := congrArg abs (Finset.sum_subset (Finset.filter_subset _ _) hzero).symm
      _ ≤ ∑ _i ∈ bad, (2 * M) := (Finset.abs_sum_le_sum_abs _ _).trans <|
          Finset.sum_le_sum fun i _ ↦ (abs_sub _ _).trans (by
            have h1 := V.abs_piEval_le hIco (fun y ↦ hbd f (shift (i : ℤ) y)) (x k)
            have h2 : |V.piEval (Finset.Ico 0 (m k : ℤ)) (fun y ↦ Tf (shift (i : ℤ) y)) (x k)|
                ≤ M := V.abs_piEval_le hIco
                  (fun y ↦ V.abs_piEval_le hΓ (hbd f) (shift (i : ℤ) y)) (x k)
            linarith)
      _ ≤ (2 * (R : ℝ) + 1) * (2 * M) := by
          rw [Finset.sum_const, nsmul_eq_mul]
          have hcast : (bad.card : ℝ) ≤ (2 * R + 1 : ℕ) := Nat.cast_le.mpr hcard
          push_cast at hcast; exact mul_le_mul_of_nonneg_right hcast (by positivity)
  · refine ⟨measurable_shift_int 1, ?_⟩
    have : IsProbabilityMeasure ((μ : Measure (ℤ → S)).map (shift (1 : ℤ))) :=
      (Measure.isProbabilityMeasure_map_iff (measurable_shift_int 1).aemeasurable).mpr inferInstance
    refine measure_eq_of_integral_continuousMap_eq fun f ↦ ?_
    rw [integral_map (measurable_shift_int 1).aemeasurable f.continuous.aestronglyMeasurable]
    let Tf : C(ℤ → S, ℝ) := ⟨fun y ↦ f (shift (1 : ℤ) y), f.continuous.comp (continuous_shift 1)⟩
    let M : ℝ := ‖(mkOfCompact f : (ℤ → S) →ᵇ ℝ)‖
    let D : ProbabilityMeasure (ℤ → S) → ℝ :=
      fun ν ↦ (∫ y, Tf y ∂(ν : Measure (ℤ → S))) - ∫ y, f y ∂(ν : Measure (ℤ → S))
    have hD_tendsto : Tendsto (D ∘ fun k ↦ V.cesaroVolMeasure (m k) (x k)) atTop (𝓝 0) := by
      refine squeeze_zero_norm' (Eventually.of_forall fun k ↦ ?_)
        (by simpa using hinv_nat.mul_const (2 * M))
      have hIco := ico_zero_nonempty (hm_pos k)
      dsimp only [Function.comp_apply, D]
      rw [V.integral_cesaroVolMeasure (hm_pos k) (x k) Tf,
        V.integral_cesaroVolMeasure (hm_pos k) (x k) f, ← mul_sub]
      let a (i : ℕ) : ℝ :=
        V.piEval (Finset.Ico 0 (m k : ℤ)) (fun y ↦ f (shift (i : ℤ) y)) (x k)
      have hshift_sum : (∑ i ∈ Finset.range (m k),
            V.piEval (Finset.Ico 0 (m k : ℤ)) (fun y ↦ Tf (shift (i : ℤ) y)) (x k)) =
          ∑ i ∈ Finset.range (m k), a (i + 1) := Finset.sum_congr rfl fun i _ ↦ by
        congr 1; ext y; change f (shift (1 : ℤ) (shift (i : ℤ) y)) = f (shift ((i + 1 : ℕ) : ℤ) y)
        rw [← shift_add, add_comm (i : ℤ) 1, Nat.cast_add, Nat.cast_one, add_comm]
      rw [hshift_sum, show (∑ i ∈ Finset.range (m k), a (i + 1)) - ∑ i ∈ Finset.range (m k), a i =
            a (m k) - a 0 from by rw [← Finset.sum_sub_distrib, Finset.sum_range_sub a (m k)],
        Real.norm_eq_abs, abs_mul, abs_of_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _))]
      refine mul_le_mul_of_nonneg_left ((abs_sub _ _).trans ?_) (inv_nonneg.mpr (Nat.cast_nonneg _))
      have ha1 : |a (m k)| ≤ M := V.abs_piEval_le hIco (fun y ↦ hbd f (shift (m k : ℤ) y)) (x k)
      have ha0 : |a 0| ≤ M := V.abs_piEval_le hIco (fun y ↦ hbd f (shift (0 : ℤ) y)) (x k)
      linarith
    exact sub_eq_zero.mp (eq_of_nhds_neBot ((hclus.continuousAt_comp
      ((ProbabilityMeasure.continuous_integral_continuousMap Tf).sub
        (ProbabilityMeasure.continuous_integral_continuousMap f)).continuousAt).clusterPt.mono
      hD_tendsto))

/-- For a continuous shift-invariant specification `V` on `ℤ → S`, any weak-$*$ cluster point of
`n ↦ V.cesaroVolMeasure (n + 1) (x n)` is a `shift 1`-invariant Gibbs state. -/
theorem Specification.isShiftInvariant_isGibbsState_of_mapClusterPt_cesaro
    (hcont : V.IsContinuous) (hshift : V.IsShiftInvariant) {x : ℕ → ℤ → S}
    {μ : ProbabilityMeasure (ℤ → S)}
    (hclus : MapClusterPt μ atTop (fun n ↦ V.cesaroVolMeasure (n + 1) (x n))) :
    V.IsGibbsState (μ : Measure (ℤ → S)) ∧
      MeasurePreserving (shift (1 : ℤ)) (μ : Measure (ℤ → S)) (μ : Measure (ℤ → S)) :=
  isShiftInvariant_isGibbsState_of_mapClusterPt_cesaro_seq V hcont hshift
    Nat.succ_pos (tendsto_add_atTop_nat 1) hclus

/-- Every continuous shift-invariant specification on `ℤ → S` admits a `shift 1`-invariant Gibbs
state. -/
theorem Specification.exists_shiftInvariant_isGibbsState [Nonempty S] (hcont : V.IsContinuous)
    (hshift : V.IsShiftInvariant) :
    ∃ μ : Measure (ℤ → S), V.IsGibbsState μ ∧ MeasurePreserving (shift (1 : ℤ)) μ μ := by
  obtain ⟨s₀⟩ := ‹Nonempty S›
  obtain ⟨μ, hclus⟩ := exists_mapClusterPt_probabilityMeasure (L := (atTop : Filter ℕ))
    (fun n ↦ V.cesaroVolMeasure (n + 1) (fun _ ↦ s₀))
  exact ⟨(μ : Measure (ℤ → S)),
    V.isShiftInvariant_isGibbsState_of_mapClusterPt_cesaro hcont hshift hclus⟩

omit [Fintype S] [TopologicalSpace S] [DiscreteTopology S] [BorelSpace S] in
private lemma measurePreserving_shift_nat {μ : Measure (ℤ → S)}
    (h : MeasurePreserving (shift (1 : ℤ)) μ μ) (i : ℕ) :
    MeasurePreserving (shift (i : ℤ)) μ μ := by
  induction i with
  | zero =>
    simpa [show shift (A := S) (0 : ℤ) = id from funext shift_zero] using MeasurePreserving.id μ
  | succ i ih =>
    rw [show shift (A := S) ((i + 1 : ℕ) : ℤ) = (shift (1 : ℤ)) ∘ (shift (i : ℤ)) from by
      ext x k; simp [shift_apply, add_assoc]]; exact h.comp ih

/-- For a continuous shift-invariant specification `V` on `ℤ → S`, uniqueness of the
`shift 1`-invariant Gibbs state `μ` is equivalent to uniform convergence of the Cesàro averages
`n⁻¹ ∑_{i=0}^{n-1} V.piEval [0, n) (f ∘ shift i) x` to `∫ y, f y ∂μ` for every continuous `f`. -/
theorem Specification.unique_shiftInvariant_isGibbsState_iff_tendsto_cesaro [Nonempty S]
    (hcont : V.IsContinuous) (hshift : V.IsShiftInvariant) (μ : Measure (ℤ → S)) :
    ((V.IsGibbsState μ ∧ MeasurePreserving (shift (1 : ℤ)) μ μ) ∧
        ∀ ν, V.IsGibbsState ν → MeasurePreserving (shift (1 : ℤ)) ν ν → ν = μ) ↔
      ∀ f : C(ℤ → S, ℝ), ∀ ε > 0, ∃ N : ℕ, ∀ n ≥ N, ∀ x : ℤ → S,
        |(n : ℝ)⁻¹ * ∑ i ∈ Finset.range n,
            V.piEval (Finset.Ico 0 (n : ℤ)) (fun y ↦ f (shift (i : ℤ) y)) x -
          ∫ y, f y ∂μ| < ε := by
  refine ⟨fun ⟨_, huniq⟩ f ε hε ↦ ?_, fun hconv ↦ ?_⟩
  · by_contra hnot; push Not at hnot
    choose m hm_ge x hx_ge using fun k : ℕ ↦ hnot (k + 1)
    have hm_pos : ∀ k, 0 < m k := fun k ↦ by have := hm_ge k; omega
    obtain ⟨ν, hclus⟩ := exists_mapClusterPt_probabilityMeasure (L := (atTop : Filter ℕ))
      (fun k ↦ V.cesaroVolMeasure (m k) (x k))
    have ⟨hν_gibbs, hν_mp⟩ := isShiftInvariant_isGibbsState_of_mapClusterPt_cesaro_seq V hcont
      hshift hm_pos (tendsto_atTop_mono hm_ge (tendsto_add_atTop_nat 1)) hclus
    exact false_of_mapClusterPt_abs_integral_sub_ge hclus (huniq _ hν_gibbs hν_mp) f hε fun k ↦ by
      rw [V.integral_cesaroVolMeasure (hm_pos k) (x k) f]; exact hx_ge k
  · have hprobμ : IsProbabilityMeasure μ := by
      refine isProbabilityMeasure_of_integral_one_eq_one (eq_of_forall_dist_le fun ε hε ↦ ?_)
      obtain ⟨s₀⟩ := ‹Nonempty S›
      obtain ⟨N, hN⟩ := hconv (ContinuousMap.const (ℤ → S) (1 : ℝ)) ε hε
      let n := max N 1; have hn : 0 < n := lt_of_lt_of_le Nat.zero_lt_one (le_max_right N 1)
      have hlt := hN n (le_max_left N 1) (fun _ ↦ s₀)
      have h1 : (n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, V.piEval (Finset.Ico 0 (n : ℤ))
          (fun y ↦ ContinuousMap.const (ℤ → S) 1 (shift (i : ℤ) y)) (fun _ ↦ s₀) = 1 := by
        rw [Finset.sum_congr rfl fun _ _ ↦ by
              simpa [Specification.piEval_apply] using
                V.sum_eq_one _ (fun _ ↦ s₀) (ico_zero_nonempty hn),
          Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one,
          inv_mul_cancel₀ (Nat.cast_ne_zero (R := ℝ).mpr hn.ne')]
      rw [h1, abs_sub_comm] at hlt; simpa [Real.dist_eq] using hlt.le
    have huniq : ∀ ν, V.IsGibbsState ν → MeasurePreserving (shift (1 : ℤ)) ν ν → ν = μ := by
      intro ν hν hν_mp
      have : IsProbabilityMeasure ν := (V.isGibbsState_iff ν).mp hν |>.1
      have hdlr := (V.isGibbsState_iff_isVolDLRCompatible ν).mp hν |>.2
      refine measure_eq_of_integral_continuousMap_eq fun f ↦ eq_of_forall_dist_le fun ε hε ↦ ?_
      obtain ⟨N, hN⟩ := hconv f ε hε
      let n := max N 1; have hn : 0 < n := lt_of_lt_of_le Nat.zero_lt_one (le_max_right N 1)
      have hIco := ico_zero_nonempty hn
      let fi (i : ℕ) : C(ℤ → S, ℝ) :=
        ⟨fun y ↦ f (shift (i : ℤ) y), f.continuous.comp (continuous_shift (i : ℤ))⟩
      have hint : ∀ i : ℕ, Integrable (V.piEval (Finset.Ico 0 (n : ℤ)) (fi i)) ν := fun i ↦
        integrable_piEval_continuous V hIco (fi i)
      have hterm : ∀ i : ℕ, ∫ x, V.piEval (Finset.Ico 0 (n : ℤ)) (fi i) x ∂ν = ∫ y, f y ∂ν :=
        fun i ↦ by
          have h1 : ∫ y, fi i y ∂ν = ∫ y, f y ∂ν := by
            conv_rhs => rw [← (measurePreserving_shift_nat hν_mp i).map_eq]
            rw [integral_map (measurable_shift_int (i : ℤ)).aemeasurable
              f.continuous.aestronglyMeasurable]; rfl
          rw [← h1, (isVolDLRCompatible_iff_forall_continuousMap.mp hdlr) _ (fi i)]
          exact integral_congr_ae (Eventually.of_forall fun x ↦
            (V.integral_volKernel_of_nonempty hIco x (fi i).continuous.measurable).symm)
      have hid : ∫ x, f x ∂ν = ∫ x, ((n : ℝ)⁻¹ * ∑ i ∈ Finset.range n,
          V.piEval (Finset.Ico 0 (n : ℤ)) (fi i) x) ∂ν := by
        rw [integral_const_mul, integral_finsetSum _ fun i _ ↦ hint i]
        simp_rw [hterm]; rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, ← mul_assoc,
          inv_mul_cancel₀ (Nat.cast_ne_zero (R := ℝ).mpr hn.ne'), one_mul]
      rw [Real.dist_eq, hid]
      exact abs_integral_sub_le_of_forall ((integrable_finsetSum _ fun i _ ↦
        hint i).const_mul _) fun x ↦ (hN n (le_max_left N 1) x).le
    obtain ⟨ν₀, hν₀, hν₀_mp⟩ := V.exists_shiftInvariant_isGibbsState hcont hshift
    exact ⟨⟨huniq ν₀ hν₀ hν₀_mp ▸ hν₀, huniq ν₀ hν₀ hν₀_mp ▸ hν₀_mp⟩, huniq⟩

end CesaroMeasures
end ShiftInvariantGibbs

/-! ### Exhausting consistent extension -/

section ExhaustingExtension
variable {I S : Type*} [Fintype S] [MeasurableSpace S]

/-- Given an increasing exhausting sequence `Λ : ℕ → Finset I` and normalized, step-consistent,
measurable nonnegative functions `ψ n` whose finite-volume marginals are strictly positive,
there exists a specification `V` agreeing with `ψ n` on `Λ n`, uniquely determined on all
nonempty finite volumes, preserving continuity and positivity. -/
theorem Specification.exists_unique_of_exhausting
    {Λ : ℕ → Finset I} (hmono : Monotone Λ) (hne : ∀ n, (Λ n).Nonempty)
    (hexh : ∀ i : I, ∃ n, i ∈ Λ n) {ψ : ℕ → (I → S) → ℝ}
    (hnonneg : ∀ n x, 0 ≤ ψ n x) (hmeas : ∀ n, Measurable (ψ n))
    (hnorm : ∀ n x, sumOutside (Λ n) x (ψ n) = 1)
    (hstep : ∀ n x, ψ (n + 1) x = ψ n x * sumOutside (Λ n) x (ψ (n + 1)))
    (hsum_pos : ∀ n (K : Finset I), K.Nonempty → K ⊆ Λ n → ∀ x, 0 < sumOutside K x (ψ n)) :
    ∃ V : Specification I S,
      (∀ n x, V.phi (Λ n) x = ψ n x) ∧
      (∀ W : Specification I S, (∀ n x, W.phi (Λ n) x = ψ n x) →
        ∀ K : Finset I, K.Nonempty → ∀ x, W.phi K x = V.phi K x) ∧
      ((∀ n x, 0 < ψ n x) → V.IsPositive) ∧
      (∀ [TopologicalSpace S], (∀ n, Continuous (ψ n)) → V.IsContinuous) := by
  classical
  have hcons : ∀ {n m : ℕ}, n ≤ m → ∀ x, ψ m x = ψ n x * sumOutside (Λ n) x (ψ m) := by
    intro n m hnm; induction m, hnm using Nat.le_induction with
    | base => intro x; rw [hnorm n x, mul_one]
    | succ k hnk ih =>
      intro x
      have hsum : sumOutside (Λ n) x (ψ (k + 1)) =
          sumOutside (Λ n) x (ψ k) * sumOutside (Λ k) x (ψ (k + 1)) := by
        rw [sumOutside_def, sumOutside_def, Finset.sum_mul]
        exact Finset.sum_congr rfl fun ζ _ ↦ by
          rw [hstep k (patch (Λ n) x ζ), sumOutside_eq_of_agreeOn_compl
            (agreeOn_mono (Set.compl_subset_compl.mpr (hmono hnk)) (agreeOn_patch_compl (Λ n) x ζ))]
      rw [hsum, ← mul_assoc, ← ih x, hstep k x]
  have hexists : ∀ K : Finset I, ∃ n : ℕ, K ⊆ Λ n := fun K ↦ by
    induction K using Finset.induction_on with
    | empty => exact ⟨0, Finset.empty_subset _⟩
    | @insert i K _ ih =>
      obtain ⟨n₁, hn₁⟩ := hexh i; obtain ⟨n₂, hn₂⟩ := ih
      exact ⟨max n₁ n₂, Finset.insert_subset_iff.mpr
        ⟨hmono (le_max_left n₁ n₂) hn₁, hn₂.trans (hmono (le_max_right n₁ n₂))⟩⟩
  have hindep : ∀ {K : Finset I} (hK : K.Nonempty) {n m : ℕ}, K ⊆ Λ n → K ⊆ Λ m → ∀ x,
      ψ n x / sumOutside K x (ψ n) = ψ m x / sumOutside K x (ψ m) := by
    have hle : ∀ {K : Finset I}, K.Nonempty → ∀ {n m : ℕ}, n ≤ m → K ⊆ Λ n → ∀ x,
        ψ n x / sumOutside K x (ψ n) = ψ m x / sumOutside K x (ψ m) := fun {K} _ n m hnm hKn x ↦ by
      have hsum_eq : sumOutside K x (ψ m) = sumOutside K x (ψ n) * sumOutside (Λ n) x (ψ m) := by
        rw [sumOutside_def, sumOutside_def, Finset.sum_mul]
        exact Finset.sum_congr rfl fun ζ _ ↦ by
          rw [hcons hnm (patch K x ζ), sumOutside_eq_of_agreeOn_compl
            (agreeOn_mono (Set.compl_subset_compl.mpr hKn) (agreeOn_patch_compl K x ζ))]
      rw [hcons hnm x, hsum_eq,
        mul_div_mul_right _ _ (hsum_pos m (Λ n) (hne n) (hmono hnm) x).ne']
    intro K hK n m hKn hKm x
    rcases le_total n m with hnm | hmn
    · exact hle hK hnm hKn x
    · exact (hle hK hmn hKm x).symm
  let idx (K : Finset I) : ℕ := Nat.find (hexists K)
  have hidx_sub (K : Finset I) : K ⊆ Λ (idx K) := Nat.find_spec (hexists K)
  let phiDef (K : Finset I) (x : I → S) : ℝ :=
    if K.Nonempty then ψ (idx K) x / sumOutside K x (ψ (idx K)) else 0
  have hphi_eq : ∀ {K : Finset I} (hK : K.Nonempty) {n : ℕ}, K ⊆ Λ n → ∀ x,
      phiDef K x = ψ n x / sumOutside K x (ψ n) := fun {K} hK {_} hKn x ↦ by
    simp only [phiDef, hK, ↓reduceIte]; exact hindep hK (hidx_sub K) hKn x
  let V : Specification I S :=
    { phi := phiDef
      nonneg := fun K x ↦ by
        by_cases hK : K.Nonempty
        · simp only [phiDef, hK, ↓reduceIte]
          exact div_nonneg (hnonneg _ x) (hsum_pos _ K hK (hidx_sub K) x).le
        · simp [phiDef, hK]
      measurable := fun K ↦ by
        by_cases hK : K.Nonempty
        · simp only [phiDef, hK, ↓reduceIte]
          exact (hmeas _).div (measurable_sumOutside K (hmeas _))
        · simp only [phiDef, hK, ↓reduceIte]; exact measurable_const
      sum_eq_one := fun K x hK ↦ by
        rw [sumOutside_def]
        simp_rw [hphi_eq hK (hidx_sub K),
          sumOutside_eq_of_agreeOn_compl (agreeOn_patch_compl K x _), ← Finset.sum_div,
          ← sumOutside_def, div_self (hsum_pos _ K hK (hidx_sub K) x).ne']
      consistent := fun {K Γ} hK hKΓ x ↦ by
        have hΓ : Γ.Nonempty := hK.mono hKΓ; let m := idx Γ
        have hKm : K ⊆ Λ m := hKΓ.trans (hidx_sub Γ)
        have hsumΓ : sumOutside K x (phiDef Γ) = sumOutside K x (ψ m) / sumOutside Γ x (ψ m) := by
          rw [sumOutside_def]
          have hterm : ∀ ζ : K → S,
              phiDef Γ (patch K x ζ) = ψ m (patch K x ζ) / sumOutside Γ x (ψ m) := fun ζ ↦ by
            rw [hphi_eq hΓ (hidx_sub Γ), sumOutside_eq_of_agreeOn_compl
              (agreeOn_mono (Set.compl_subset_compl.mpr hKΓ) (agreeOn_patch_compl K x ζ))]
          simp_rw [hterm, ← Finset.sum_div, ← sumOutside_def]
        rw [hphi_eq hΓ (hidx_sub Γ) x, hphi_eq hK hKm x, hsumΓ,
          div_mul_div_cancel₀ (hsum_pos m K hK hKm x).ne'] }
  refine ⟨V, fun n x ↦ ?_, fun W hW K hK x ↦ ?_, fun hpos ↦ (V.isPositive_iff).mpr fun K x hK ↦ ?_,
    fun hcont ↦ (V.isContinuous_iff).mpr fun K hK ↦ ?_⟩
  · change phiDef (Λ n) x = ψ n x; rw [hphi_eq (hne n) Subset.rfl x, hnorm n x, div_one]
  · obtain ⟨n, hn⟩ := hexists K; have hWcons := W.consistent hK hn x
    have hWsum : sumOutside K x (W.phi (Λ n)) = sumOutside K x (ψ n) := by
      rw [sumOutside_def, sumOutside_def]; exact Finset.sum_congr rfl fun _ _ ↦ hW n _
    rw [hW n x, hWsum] at hWcons; change W.phi K x = phiDef K x
    rw [hphi_eq hK hn x, eq_div_iff (hsum_pos n K hK hn x).ne', hWcons]
  · change 0 < phiDef K x; rw [hphi_eq hK (hidx_sub K) x]
    exact div_pos (hpos _ x) (hsum_pos _ K hK (hidx_sub K) x)
  · change Continuous (phiDef K); simp only [phiDef, hK, ↓reduceIte]
    exact (hcont _).div (continuous_sumOutside K (hcont _)) fun x ↦
      (hsum_pos _ K hK (hidx_sub K) x).ne'

/-- Positive specialization of `Specification.exists_unique_of_exhausting`. -/
theorem Specification.exists_unique_of_exhausting_of_pos [Nonempty S]
    {Λ : ℕ → Finset I} (hmono : Monotone Λ) (hne : ∀ n, (Λ n).Nonempty)
    (hexh : ∀ i : I, ∃ n, i ∈ Λ n) {ψ : ℕ → (I → S) → ℝ}
    (hpos : ∀ n x, 0 < ψ n x) (hmeas : ∀ n, Measurable (ψ n))
    (hnorm : ∀ n x, sumOutside (Λ n) x (ψ n) = 1)
    (hstep : ∀ n x, ψ (n + 1) x = ψ n x * sumOutside (Λ n) x (ψ (n + 1))) :
    ∃ V : Specification I S,
      V.IsPositive ∧ (∀ n x, V.phi (Λ n) x = ψ n x) ∧
      (∀ W : Specification I S, (∀ n x, W.phi (Λ n) x = ψ n x) →
        ∀ K : Finset I, K.Nonempty → ∀ x, W.phi K x = V.phi K x) ∧
      (∀ [TopologicalSpace S], (∀ n, Continuous (ψ n)) → V.IsContinuous) := by
  obtain ⟨V, hagree, huniq, hVpos, hVcont⟩ := Specification.exists_unique_of_exhausting hmono hne
    hexh (fun n x ↦ (hpos n x).le) hmeas hnorm hstep (fun n K _ _ x ↦ sumOutside_pos K x (hpos n))
  exact ⟨V, hVpos hpos, hagree, huniq, hVcont⟩

/-- Counterexample showing that without marginal positivity, two distinct continuous specifications
on `ℤ → Bool` can agree on an increasing exhausting sequence `Λ n = [-n - 1, n + 1]`. -/
theorem line477_nonpositive_exhausting_not_unique :
    ∃ (Λ : ℕ → Finset ℤ) (V₁ V₂ : Specification ℤ Bool),
      Monotone Λ ∧ (∀ n, (Λ n).Nonempty) ∧ (∀ i : ℤ, ∃ n, i ∈ Λ n) ∧
      V₁.IsContinuous ∧ V₂.IsContinuous ∧
      (∀ n x, V₁.phi (Λ n) x = V₂.phi (Λ n) x) ∧
      V₁.phi {0} (fun _ ↦ false) ≠ V₂.phi {0} (fun _ ↦ false) := by
  let Λ (n : ℕ) : Finset ℤ := Finset.Icc (-(n + 1 : ℤ)) (n + 1 : ℤ)
  let phiC (c : Bool) (K : Finset ℤ) (x : ℤ → Bool) : ℝ := if ∀ i ∈ K, x i = c then 1 else 0
  let cOf (K : Finset ℤ) (x : ℤ → Bool) : Bool := decide ((-1 : ℤ) ∈ K ∨ x (-1) = true)
  let phi₂ (K : Finset ℤ) (x : ℤ → Bool) : ℝ := phiC (cOf K x) K x
  have hcOf_patch : ∀ {K Γ : Finset ℤ}, K ⊆ Γ → ∀ x (ζ : K → Bool),
      cOf Γ (patch K x ζ) = cOf Γ x := fun {K Γ} hKΓ x ζ ↦ by
    by_cases hm : (-1 : ℤ) ∈ Γ
    · simp [cOf, hm]
    · simp [cOf, hm, patch_of_notMem (fun h ↦ hm (hKΓ h))]
  have hcontC : ∀ (c : Bool) (K : Finset ℤ), Continuous (phiC c K) := fun c K ↦
    continuous_if_of_isClopen (by
      rw [show {x : ℤ → Bool | ∀ i ∈ K, x i = c} = ((K : Set ℤ).pi fun _ ↦ ({c} : Set Bool))
        from by ext x; simp]; exact isClopen_finset_pi_of_discrete K _)
      continuous_const continuous_const
  have hcont₂ : ∀ K : Finset ℤ, Continuous (phi₂ K) := fun K ↦ by
    by_cases hm : (-1 : ℤ) ∈ K
    · simpa [phi₂, cOf, hm] using hcontC true K
    · have heq : phi₂ K = fun x ↦ if x (-1) = true then phiC true K x else phiC false K x :=
        funext fun x ↦ by by_cases hx : x (-1) = true <;> simp [phi₂, cOf, hm, hx]
      rw [heq]; exact continuous_if_of_isClopen (by
          rw [show {x : ℤ → Bool | x (-1) = true} = (({-1} : Finset ℤ) : Set ℤ).pi
            fun _ ↦ ({true} : Set Bool) from by ext x; simp]
          exact isClopen_finset_pi_of_discrete {-1} _) (hcontC true K) (hcontC false K)
  have hsum_sub : ∀ (c : Bool) {K Γ : Finset ℤ}, K ⊆ Γ → ∀ x,
      sumOutside K x (phiC c Γ) = if ∀ i ∈ Γ, i ∉ K → x i = c then 1 else 0 :=
    fun c {K Γ} hKΓ x ↦ by
      by_cases hout : ∀ i ∈ Γ, i ∉ K → x i = c
      · rw [ite_eq_left_iff.mpr fun h ↦ (h hout).elim, sumOutside_eq_sum_patch,
          Finset.sum_eq_single (fun _ : K ↦ c)]
        · exact ite_eq_left_iff.mpr fun h ↦ (h fun i hi ↦ by
            by_cases hiK : i ∈ K
            · simp [patch_of_mem hiK]
            · simp [patch_of_notMem hiK, hout i hi hiK]).elim
        · intro ζ _ hne
          obtain ⟨⟨i, hi⟩, hζ⟩ : ∃ i : K, ζ i ≠ c := by
            by_contra h; push Not at h; exact hne (funext h)
          exact ite_eq_right_iff.mpr fun h ↦
            absurd (by simpa [patch_of_mem hi] using h i (hKΓ hi)) hζ
        · exact fun h ↦ absurd (Finset.mem_univ _) h
      · rw [ite_eq_right_iff.mpr fun h ↦ (hout h).elim]; push Not at hout
        obtain ⟨i, hiΓ, hiK, hxi⟩ := hout
        exact (sumOutside_eq_sum_patch _ _ _).trans <| Finset.sum_eq_zero fun ζ _ ↦
          ite_eq_right_iff.mpr fun h ↦ absurd (by simpa [patch_of_notMem hiK] using h i hiΓ) hxi
  have hsumC : ∀ c (K : Finset ℤ) x, sumOutside K x (phiC c K) = 1 := fun c K x ↦ by
    rw [hsum_sub c (Subset.rfl : K ⊆ K) x]
    exact ite_eq_left_iff.mpr fun h ↦ (h fun _ h1 h2 ↦ (h2 h1).elim).elim
  have hconsC : ∀ c {K Γ : Finset ℤ}, K ⊆ Γ → ∀ x,
      phiC c Γ x = phiC c K x * sumOutside K x (phiC c Γ) := fun c {K Γ} hKΓ x ↦ by
    rw [hsum_sub c hKΓ x]; dsimp only [phiC]
    by_cases h1 : ∀ i ∈ Γ, x i = c
    · rw [ite_eq_left_iff.mpr fun h ↦ (h h1).elim,
        ite_eq_left_iff.mpr fun h ↦ (h fun i hi ↦ h1 i (hKΓ hi)).elim,
        ite_eq_left_iff.mpr fun h ↦ (h fun i hi _ ↦ h1 i hi).elim, mul_one]
    · rw [ite_eq_right_iff.mpr fun h ↦ (h1 h).elim]
      by_cases h2 : ∀ i ∈ K, x i = c
      · rw [ite_eq_left_iff.mpr fun h ↦ (h h2).elim, one_mul,
          ite_eq_right_iff.mpr fun h ↦
            (h1 fun i hi ↦ if hiK : i ∈ K then h2 i hiK else h i hi hiK).elim]
      · rw [ite_eq_right_iff.mpr fun h ↦ (h2 h).elim, zero_mul]
  let V₁ : Specification ℤ Bool :=
    ⟨phiC true, fun _ _ ↦ by dsimp only [phiC]; split_ifs <;> norm_num,
      fun K ↦ (hcontC true K).measurable,
      fun K x _ ↦ hsumC true K x, fun _ hKΓ x ↦ hconsC true hKΓ x⟩
  let V₂ : Specification ℤ Bool :=
    ⟨phi₂, fun _ _ ↦ by dsimp only [phi₂, phiC]; split_ifs <;> norm_num,
      fun K ↦ (hcont₂ K).measurable,
      fun K x _ ↦ by
        rw [show sumOutside K x (phi₂ K) = sumOutside K x (phiC (cOf K x) K) from by
          rw [sumOutside_eq_sum_patch, sumOutside_eq_sum_patch]
          exact Finset.sum_congr rfl fun ζ _ ↦ by simp only [phi₂, hcOf_patch Subset.rfl x ζ],
          hsumC],
      fun {K Γ} _ hKΓ x ↦ by
        have hsum2 : sumOutside K x (phi₂ Γ) = sumOutside K x (phiC (cOf Γ x) Γ) := by
          rw [sumOutside_eq_sum_patch, sumOutside_eq_sum_patch]
          exact Finset.sum_congr rfl fun ζ _ ↦ by simp only [phi₂, hcOf_patch hKΓ x ζ]
        by_cases hceq : cOf Γ x = cOf K x
        · simp only [phi₂, hsum2, hceq]; exact hconsC (cOf K x) hKΓ x
        · have hx : x (-1) ≠ true := fun h ↦ hceq (by simp [cOf, h])
          have hmK : (-1 : ℤ) ∉ K := fun h ↦ hceq (by simp [cOf, h, hKΓ h])
          have hmΓ : (-1 : ℤ) ∈ Γ := by by_contra h; exact hceq (by simp [cOf, h, hmK, hx])
          have hct : cOf Γ x = true := by simp [cOf, hmΓ]
          rw [hsum2, hct, hsum_sub true hKΓ x,
            ite_eq_right_iff.mpr fun h ↦ (hx (h (-1) hmΓ hmK)).elim, mul_zero]
          simp only [phi₂, hct, phiC]
          exact ite_eq_right_iff.mpr fun h ↦ (hx (h (-1) hmΓ)).elim⟩
  refine ⟨Λ, V₁, V₂, fun m n hmn i hi ↦ by simp only [Λ, Finset.mem_Icc] at hi ⊢; omega,
    fun n ↦ ⟨0, by simp [Λ]; omega⟩,
    fun i ↦ ⟨i.natAbs, by
      simp only [Λ, Finset.mem_Icc]; rcases Int.natAbs_eq i with h | h <;> omega⟩,
    (V₁.isContinuous_iff).mpr fun K _ ↦ hcontC true K,
    (V₂.isContinuous_iff).mpr fun K _ ↦ hcont₂ K,
    fun n x ↦ by
      change phiC true (Λ n) x = phi₂ (Λ n) x
      simp [phi₂, cOf, show (-1 : ℤ) ∈ Λ n by simp [Λ]; omega],
    by change phiC true {0} (fun _ ↦ false) ≠ phi₂ {0} (fun _ ↦ false)
       norm_num [phiC, phi₂, cOf]⟩

end ExhaustingExtension

/-! ### Ratio product formula and single-site determination -/

section SingleSiteDetermination
variable {I S : Type*} [Fintype S] [MeasurableSpace S] (V : Specification I S)

/-- Prefix `Finset` consisting of the first `k` elements of an enumeration `e : Fin m ↪ I`. -/
def enumPrefix {m : ℕ} (e : Fin m ↪ I) (k : ℕ) : Finset I :=
  (Finset.univ.filter fun t : Fin m ↦ t.1 < k).map e

/-- Definitional unfolding of `enumPrefix`. -/
theorem enumPrefix_def {m : ℕ} (e : Fin m ↪ I) (k : ℕ) :
    enumPrefix e k = (Finset.univ.filter fun t : Fin m ↦ t.1 < k).map e := by rfl

/-- The `0`-th prefix is empty. -/
@[simp] theorem enumPrefix_zero {m : ℕ} (e : Fin m ↪ I) : enumPrefix e 0 = ∅ := by
  ext i; simp [enumPrefix_def]

/-- The full `m`-th prefix equals `Finset.univ.map e`. -/
@[simp] theorem enumPrefix_self {m : ℕ} (e : Fin m ↪ I) :
    enumPrefix e m = Finset.univ.map e := by ext i; simp [enumPrefix_def]

/-- Ratio product formula for a positive specification along an enumeration `e : Fin (n + 1) ↪ I`
of `Λ = Finset.univ.map e`. -/
theorem Specification.phi_div_patch_eq_prod_singletons (hpos : V.IsPositive) {n : ℕ}
    (e : Fin (n + 1) ↪ I) (x xStar : I → S) :
    let Λ := Finset.univ.map e
    V.phi Λ x / V.phi Λ (patch Λ x (Λ.restrict xStar)) =
      ∏ j : Fin (n + 1),
        V.phi {e j} (patch (enumPrefix e j.1) x ((enumPrefix e j.1).restrict xStar)) /
          V.phi {e j} (patch (enumPrefix e (j.1 + 1)) x
            ((enumPrefix e (j.1 + 1)).restrict xStar)) := by
  intro Λ
  have hΛ : Λ.Nonempty := ⟨e 0, Finset.mem_map.mpr ⟨0, Finset.mem_univ _, rfl⟩⟩
  have hpos' : ∀ Γ y, Γ.Nonempty → 0 < V.phi Γ y := (V.isPositive_iff).mp hpos
  let z : ℕ → I → S := fun k ↦ patch (enumPrefix e k) x ((enumPrefix e k).restrict xStar)
  have hz_step : ∀ j : Fin (n + 1),
      z (j.1 + 1) = patch ({e j} : Finset I) (z j.1) (({e j} : Finset I).restrict xStar) :=
    fun j ↦ by
      ext i; by_cases hi : i = e j
      · subst hi
        simp [z, patch_of_mem (show e j ∈ enumPrefix e (j.1 + 1) from Finset.mem_map.mpr
          ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Nat.lt_succ_self _⟩, rfl⟩),
          Finset.restrict_def]
      · have hiff : i ∈ enumPrefix e (j.1 + 1) ↔ i ∈ enumPrefix e j.1 := by
          simp only [enumPrefix_def, Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and]
          exact ⟨fun ⟨t, ht, hti⟩ ↦ ⟨t, (Nat.lt_succ_iff_lt_or_eq.mp ht).resolve_right
            fun heq ↦ hi (hti.symm.trans (congrArg e (Fin.ext heq))), hti⟩,
            fun ⟨t, ht, hti⟩ ↦ ⟨t, Nat.lt_succ_of_lt ht, hti⟩⟩
        rw [patch_of_notMem (show i ∉ ({e j} : Finset I) by simpa using hi)]
        by_cases hm : i ∈ enumPrefix e j.1
        · simp [z, patch_of_mem hm, patch_of_mem (hiff.mpr hm), Finset.restrict_def]
        · simp [z, patch_of_notMem hm, patch_of_notMem (mt hiff.mp hm)]
  have hprod : ∀ k : ℕ, (∏ j ∈ Finset.range k, V.phi Λ (z j) / V.phi Λ (z (j + 1))) =
      V.phi Λ (z 0) / V.phi Λ (z k) := fun k ↦ by
    induction k with
    | zero => simp [(hpos' Λ (z 0) hΛ).ne']
    | succ k ih => rw [Finset.prod_range_succ, ih, div_mul_div_cancel₀ (hpos' Λ (z k) hΛ).ne']
  have hz0 : z 0 = x := by ext i; simp [z, enumPrefix_zero]
  have hzn : z (n + 1) = patch Λ x (Λ.restrict xStar) := by
    ext i; by_cases hi : i ∈ Λ
    · simp [z, patch_of_mem (show i ∈ enumPrefix e (n + 1) by simpa [Λ] using hi),
        patch_of_mem hi, Finset.restrict_def]
    · simp [z, patch_of_notMem (show i ∉ enumPrefix e (n + 1) by simpa [Λ] using hi),
        patch_of_notMem hi]
  rw [show V.phi Λ x / V.phi Λ (patch Λ x (Λ.restrict xStar)) =
      ∏ j : Fin (n + 1), V.phi Λ (z j.1) / V.phi Λ (z (j.1 + 1)) from by
    rw [Fin.prod_univ_eq_prod_range (fun j ↦ V.phi Λ (z j) / V.phi Λ (z (j + 1))), hprod, hz0, hzn]]
  exact Finset.prod_congr rfl fun j _ ↦ by
    change V.phi Λ (z j.1) / V.phi Λ (z (j.1 + 1)) = V.phi {e j} (z j.1) / V.phi {e j} (z (j.1 + 1))
    rw [hz_step j]
    exact (V.phi_div_patch_eq hpos (Finset.singleton_nonempty (e j))
      (Finset.singleton_subset_iff.mpr (Finset.mem_map.mpr ⟨j, Finset.mem_univ _, rfl⟩))
      (z j.1) (({e j} : Finset I).restrict xStar)).symm

/-- Two positive specifications agreeing on all singletons agree on all nonempty finite volumes. -/
theorem Specification.eq_of_phi_singleton_eq {V₁ V₂ : Specification I S}
    (hpos₁ : V₁.IsPositive) (hpos₂ : V₂.IsPositive)
    (hsingle : ∀ i x, V₁.phi {i} x = V₂.phi {i} x)
    {Λ : Finset I} (hΛ : Λ.Nonempty) (x : I → S) : V₁.phi Λ x = V₂.phi Λ x := by
  classical
  obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero hΛ.card_pos.ne'
  let e : Fin (n + 1) ↪ I := (Fin.castOrderIso hn.symm).toEquiv.toEmbedding.trans
    (Λ.equivFin.symm.toEmbedding.trans (Function.Embedding.subtype _))
  have hmap : Finset.univ.map e = Λ := by
    ext i; simp only [Finset.mem_map, Finset.mem_univ, true_and, e, Function.Embedding.trans_apply,
      Function.Embedding.coe_subtype, Equiv.coe_toEmbedding]
    exact ⟨fun ⟨_, hj⟩ ↦ hj ▸ (Λ.equivFin.symm _).2,
      fun hi ↦ ⟨(Fin.castOrderIso hn.symm).symm (Λ.equivFin ⟨i, hi⟩), by simp⟩⟩
  have hsum := Finset.sum_congr (rfl : (Finset.univ : Finset (Λ → S)) = Finset.univ)
    fun ζ _ ↦ show V₁.phi Λ x * V₂.phi Λ (patch Λ x ζ) = V₂.phi Λ x * V₁.phi Λ (patch Λ x ζ) by
      have hpat : patch (Finset.univ.map e) x ((Finset.univ.map e).restrict (patch Λ x ζ)) =
          patch Λ x ζ := by
        ext i; by_cases hi : i ∈ Λ
        · simp [patch_of_mem (hmap.symm ▸ hi), patch_of_mem hi, Finset.restrict_def]
        · simp [patch_of_notMem (hmap.symm ▸ hi), patch_of_notMem hi]
      have h1 := V₁.phi_div_patch_eq_prod_singletons hpos₁ e x (patch Λ x ζ)
      have h2 := V₂.phi_div_patch_eq_prod_singletons hpos₂ e x (patch Λ x ζ)
      dsimp only at h1 h2; rw [hpat, hmap] at h1 h2
      exact (div_eq_div_iff ((V₁.isPositive_iff).mp hpos₁ Λ _ hΛ).ne'
        ((V₂.isPositive_iff).mp hpos₂ Λ _ hΛ).ne').mp <| by
          rw [h1, h2]; exact Finset.prod_congr rfl fun j _ ↦ by rw [hsingle (e j), hsingle (e j)]
  rw [← Finset.mul_sum, ← Finset.mul_sum, ← sumOutside_def, ← sumOutside_def,
    V₁.sum_eq_one Λ x hΛ, V₂.sum_eq_one Λ x hΛ, mul_one, mul_one] at hsum
  exact hsum

/-- A positive specification on `ℤ → S` whose single-site weights are shift-equivariant is
shift-invariant. -/
theorem Specification.isShiftInvariant_of_phi_singleton_eq {V : Specification ℤ S}
    (hpos : V.IsPositive) (hsingle : ∀ (n : ℤ) (x : ℤ → S), V.phi {n} x = V.phi {0} (shift n x)) :
    V.IsShiftInvariant := by
  rw [V.isShiftInvariant_iff]; intro i Λ x hΛ
  have hsum_shift : ∀ (K Γ : Finset ℤ) (y : ℤ → S),
      sumOutside K y (fun z ↦ V.phi (Γ.map (Equiv.addLeft i).toEmbedding) (shift (-i) z)) =
        sumOutside (K.map (Equiv.addLeft i).toEmbedding) (shift (-i) y)
          (V.phi (Γ.map (Equiv.addLeft i).toEmbedding)) := fun K Γ y ↦ by
    have h := sumOutside_map_addLeft i K (shift (-i) y)
      (fun z ↦ V.phi (Γ.map (Equiv.addLeft i).toEmbedding) (shift (-i) z))
    rw [show (fun z ↦ V.phi (Γ.map (Equiv.addLeft i).toEmbedding) (shift (-i) (shift i z))) =
        V.phi (Γ.map (Equiv.addLeft i).toEmbedding) from funext fun z ↦ by
          rw [← shift_add, add_neg_cancel, shift_zero],
      ← shift_add, neg_add_cancel, shift_zero] at h; exact h.symm
  let V' : Specification ℤ S :=
    ⟨fun Γ y ↦ V.phi (Γ.map (Equiv.addLeft i).toEmbedding) (shift (-i) y),
      fun _ _ ↦ V.nonneg _ _, fun _ ↦ (V.measurable _).comp (measurable_pi_iff.mpr fun k ↦
        measurable_pi_apply (-i + k)),
      fun Γ y hΓ ↦ by rw [hsum_shift, V.sum_eq_one _ _ hΓ.map],
      fun {K Γ} hK hKΓ y ↦ by
        rw [hsum_shift]; exact V.consistent hK.map (Finset.map_subset_map.mpr hKΓ) (shift (-i) y)⟩
  have heq := Specification.eq_of_phi_singleton_eq
    ((V'.isPositive_iff).mpr fun _ _ hΓ ↦ (V.isPositive_iff).mp hpos _ _ hΓ.map) hpos
    (fun n y ↦ by
      change V.phi (({n} : Finset ℤ).map (Equiv.addLeft i).toEmbedding) (shift (-i) y) = V.phi {n} y
      rw [Finset.map_singleton, Equiv.coe_toEmbedding, Equiv.coe_addLeft, hsingle (i + n),
        ← shift_add, neg_add_cancel_left, hsingle n]) hΛ (shift i x)
  change V.phi (Λ.map (Equiv.addLeft i).toEmbedding) (shift (-i) (shift i x)) = V.phi Λ (shift i x)
    at heq
  rwa [← shift_add, add_neg_cancel, shift_zero] at heq

end SingleSiteDetermination

/-! ### Single-site cocycle counterexample and repaired converse theorem -/

section SingleSiteCocycle

/-- Explicit positive, continuous, shift-invariant, normalized single-site family on `ℤ → Bool`
that cannot be extended to any specification because the 2-site cocycle condition fails. -/
theorem line555_singleSite_not_specification :
    ∃ (φ₀ : (ℤ → Bool) → ℝ) (φ : ℤ → (ℤ → Bool) → ℝ),
      (∀ n x, φ n x = φ₀ (shift n x)) ∧ (∀ x, 0 < φ₀ x) ∧ Continuous φ₀ ∧
      (∀ x, sumOutside ({0} : Finset ℤ) x φ₀ = 1) ∧
      ¬ ∃ V : Specification ℤ Bool, ∀ n x, V.phi {n} x = φ n x := by
  let φ₀ : (ℤ → Bool) → ℝ := fun x ↦ if x 0 = x 1 then 3 / 4 else 1 / 4
  let φ : ℤ → (ℤ → Bool) → ℝ := fun n x ↦ φ₀ (shift n x)
  refine ⟨φ₀, φ, fun _ _ ↦ rfl, fun x ↦ by dsimp only [φ₀]; split_ifs <;> norm_num, ?_, ?_, ?_⟩
  · refine continuous_if_of_isClopen ?_ continuous_const continuous_const
    rw [show {x : ℤ → Bool | x 0 = x 1} = cylinder ({0, 1} : Finset ℤ) (fun _ ↦ true) ∪
        cylinder ({0, 1} : Finset ℤ) (fun _ ↦ false) from by
      ext x; simp only [Set.mem_ofPred_eq, Set.mem_union,
        SymbolicDynamics.FullShift.mem_cylinder, Finset.mem_insert, Finset.mem_singleton]
      cases h0 : x 0 <;> cases h1 : x 1 <;> simp [h0, h1]]
    exact ⟨(isClosed_cylinder _ _).union (isClosed_cylinder _ _),
      (isOpen_cylinder _ _).union (isOpen_cylinder _ _)⟩
  · intro x; rw [sumOutside_singleton]
    simp only [Fintype.sum_bool, φ₀, updateCoord_same, updateCoord_of_ne (by decide : (1 : ℤ) ≠ 0)]
    cases x 1 <;> norm_num
  · rintro ⟨V, hV⟩
    let Λ : Finset ℤ := {0, 1}; let y₀₀ : ℤ → Bool := fun _ ↦ false
    let y₁₀ := updateCoord y₀₀ 0 true; let y₀₁ := updateCoord y₀₀ 1 true
    let y₁₁ := updateCoord y₁₀ 1 true
    have hstep : ∀ (i : ℤ) (hi : i ∈ Λ) (y : ℤ → Bool) (s : Bool),
        V.phi Λ y * φ i (updateCoord y i s) = V.phi Λ (updateCoord y i s) * φ i y :=
      fun i hi y s ↦ by
        have h1 := V.consistent (Finset.singleton_nonempty i) (Finset.singleton_subset_iff.mpr hi) y
        have h2 := V.consistent (Finset.singleton_nonempty i) (Finset.singleton_subset_iff.mpr hi)
          (updateCoord y i s)
        rw [hV i, sumOutside_eq_of_agreeOn_compl
          (by simpa using agreeOn_updateCoord_compl y i s)] at h2
        rw [hV i] at h1; rw [h1, h2]; ring
    have hy₁₁' : updateCoord y₀₁ 0 true = y₁₁ :=
      (updateCoord_comm (ξ := y₀₀) (by decide : (0 : ℤ) ≠ 1) true true).symm
    have heq1 := hstep 0 (by simp [Λ]) y₀₀ true
    have heq2 := hstep 1 (by simp [Λ]) y₁₀ true
    have heq3 := hstep 1 (by simp [Λ]) y₀₀ true
    have heq4 : V.phi Λ y₀₁ * φ 0 y₁₁ = V.phi Λ y₁₁ * φ 0 y₀₁ := by
      simpa [hy₁₁'] using hstep 0 (by simp [Λ]) y₀₁ true
    have hvals : φ 0 y₀₀ = 3 / 4 ∧ φ 0 y₁₀ = 1 / 4 ∧ φ 0 y₀₁ = 1 / 4 ∧ φ 0 y₁₁ = 3 / 4 ∧
        φ 1 y₀₀ = 3 / 4 ∧ φ 1 y₁₀ = 3 / 4 ∧ φ 1 y₀₁ = 1 / 4 ∧ φ 1 y₁₁ = 1 / 4 := by
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
        simp [φ, φ₀, shift_apply, y₁₁, y₁₀, y₀₁, y₀₀, updateCoord_same, updateCoord_of_ne]
    rcases hvals with ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩
    rw [h1, h2] at heq1; rw [h6, h8] at heq2; rw [h5, h7] at heq3; rw [h3, h4] at heq4
    have hsum := V.sum_eq_one Λ y₀₀ ⟨0, by simp [Λ]⟩
    have hsplit : sumOutside Λ y₀₀ (V.phi Λ) =
        V.phi Λ y₀₀ + V.phi Λ y₁₀ + V.phi Λ y₀₁ + V.phi Λ y₁₁ := by
      rw [sumOutside_subset_eq (K := {0}) (by simp [Λ]),
        show Λ \ {0} = ({1} : Finset ℤ) by decide, sumOutside_singleton, Fintype.sum_bool]
      simp_rw [sumOutside_singleton, Fintype.sum_bool]
      have ha : updateCoord y₀₀ 1 false = y₀₀ := by
        ext k; rcases eq_or_ne k 1 with rfl | hk <;> [simp [y₀₀]; simp [updateCoord_of_ne hk]]
      have hb : updateCoord y₀₀ 0 false = y₀₀ := by
        ext k; rcases eq_or_ne k 0 with rfl | hk <;> [simp [y₀₀]; simp [updateCoord_of_ne hk]]
      have hc : updateCoord y₀₁ 0 false = y₀₁ := by
        ext k; rcases eq_or_ne k 0 with rfl | hk <;>
          [simp [y₀₁, y₀₀, updateCoord_of_ne]; simp [updateCoord_of_ne hk]]
      rw [ha, hb, hc, hy₁₁']; ring
    linarith

section CocycleConverse
variable {I S : Type*}

private noncomputable def listWeight (φ : I → (I → S) → ℝ) (s₀ : S) : List I → (I → S) → ℝ
  | [], _ => 1
  | i :: l, x => (φ i x / φ i (updateCoord x i s₀)) * listWeight φ s₀ l (updateCoord x i s₀)

private lemma listWeight_pos {φ : I → (I → S) → ℝ} (hpos : ∀ i x, 0 < φ i x) (s₀ : S) :
    ∀ (l : List I) (x : I → S), 0 < listWeight φ s₀ l x
  | [], _ => zero_lt_one
  | i :: l, x => mul_pos (div_pos (hpos i x) (hpos i _)) (listWeight_pos hpos s₀ l _)

private lemma listWeight_measurable [MeasurableSpace S] {φ : I → (I → S) → ℝ}
    (hmeas : ∀ i, Measurable (φ i)) (s₀ : S) : ∀ l : List I, Measurable (listWeight φ s₀ l)
  | [] => measurable_const
  | i :: l => by
    change Measurable fun x ↦
      (φ i x / φ i (updateCoord x i s₀)) * listWeight φ s₀ l (updateCoord x i s₀)
    exact ((hmeas i).div ((hmeas i).comp (measurable_updateCoord i s₀))).mul
      ((listWeight_measurable hmeas s₀ l).comp (measurable_updateCoord i s₀))

private lemma listWeight_continuous [TopologicalSpace S] {φ : I → (I → S) → ℝ}
    (hpos : ∀ i x, 0 < φ i x) (hcont : ∀ i, Continuous (φ i)) (s₀ : S) :
    ∀ l : List I, Continuous (listWeight φ s₀ l)
  | [] => continuous_const
  | i :: l => by
    have hupd : Continuous fun x : I → S ↦ updateCoord x i s₀ := continuous_pi fun k ↦ by
      rcases eq_or_ne k i with rfl | hk <;>
        [simpa [updateCoord_same] using continuous_const;
          simpa [updateCoord_of_ne hk] using continuous_apply k]
    exact ((hcont i).div ((hcont i).comp hupd) fun x ↦ (hpos i _).ne').mul
      ((listWeight_continuous hpos hcont s₀ l).comp hupd)

private lemma listWeight_perm {φ : I → (I → S) → ℝ}
    (hcocycle : ∀ {i j : I}, i ≠ j → ∀ (x : I → S) (s t : S),
      (φ i x / φ i (updateCoord x i s)) *
          (φ j (updateCoord x i s) / φ j (updateCoord (updateCoord x i s) j t)) =
        (φ j x / φ j (updateCoord x j t)) *
          (φ i (updateCoord x j t) / φ i (updateCoord (updateCoord x j t) i s)))
    (s₀ : S) {l₁ l₂ : List I} (hp : l₁.Perm l₂) (hnd : l₁.Nodup) :
    ∀ x : I → S, listWeight φ s₀ l₁ x = listWeight φ s₀ l₂ x := by
  induction hp with
  | nil => intro _; rfl
  | cons a _ ih => intro x; simp only [listWeight, ih (List.nodup_cons.mp hnd).2]
  | swap a b l =>
    intro x; have hne : b ≠ a := fun h ↦ (List.nodup_cons.mp hnd).1 (by simp [h])
    simp only [listWeight, ← mul_assoc]
    rw [hcocycle hne x s₀ s₀, updateCoord_comm (Ξ := fun _ ↦ S) hne s₀ s₀]
  | trans hp₁ _ ih₁ ih₂ => intro x; exact (ih₁ hnd x).trans (ih₂ (hp₁.nodup_iff.mp hnd) x)

private lemma listWeight_append [DecidableEq I] {φ : I → (I → S) → ℝ} (s₀ : S) :
    ∀ (l₁ l₂ : List I) (x : I → S),
      listWeight φ s₀ (l₁ ++ l₂) x =
        listWeight φ s₀ l₁ x * listWeight φ s₀ l₂ (patch l₁.toFinset x (fun _ ↦ s₀))
  | [], _, _ => by simp [listWeight]
  | i :: l₁, l₂, x => by
    simp only [List.cons_append, listWeight, listWeight_append s₀ l₁ l₂, mul_assoc]
    rw [show patch l₁.toFinset (updateCoord x i s₀) (fun _ ↦ s₀) =
        patch (i :: l₁).toFinset x (fun _ ↦ s₀) from by
      ext k; by_cases hk : k ∈ l₁.toFinset
      · simp [patch_of_mem hk, patch_of_mem (show k ∈ (i :: l₁).toFinset by simp [hk])]
      · rcases eq_or_ne k i with rfl | hki
        · simp [patch_of_notMem hk, updateCoord_same]
        · simp [patch_of_notMem hk, patch_of_notMem (show k ∉ (i :: l₁).toFinset by simp [hk, hki]),
            updateCoord_of_ne hki]]

/-- Any positive, measurable, normalized single-site family `φ : I → (I → S) → ℝ` satisfying the
2-site cocycle compatibility condition determines a unique positive specification `V` with
`V.phi {i} = φ i`, preserving continuity. -/
theorem Specification.exists_unique_of_singleSite_cocycle [Fintype S] [Nonempty S]
    [MeasurableSpace S] {φ : I → (I → S) → ℝ}
    (hpos : ∀ i x, 0 < φ i x) (hmeas : ∀ i, Measurable (φ i))
    (hnorm : ∀ i x, sumOutside ({i} : Finset I) x (φ i) = 1)
    (hcocycle : ∀ {i j : I}, i ≠ j → ∀ (x : I → S) (s t : S),
      (φ i x / φ i (updateCoord x i s)) *
          (φ j (updateCoord x i s) / φ j (updateCoord (updateCoord x i s) j t)) =
        (φ j x / φ j (updateCoord x j t)) *
          (φ i (updateCoord x j t) / φ i (updateCoord (updateCoord x j t) i s))) :
    ∃ V : Specification I S,
      V.IsPositive ∧ (∀ i x, V.phi {i} x = φ i x) ∧
      (∀ W : Specification I S, W.IsPositive → (∀ i x, W.phi {i} x = φ i x) →
        ∀ Λ : Finset I, Λ.Nonempty → ∀ x, W.phi Λ x = V.phi Λ x) ∧
      (∀ [TopologicalSpace S], (∀ i, Continuous (φ i)) → V.IsContinuous) := by
  classical
  obtain ⟨s₀⟩ := ‹Nonempty S›
  let W : Finset I → (I → S) → ℝ := fun Λ x ↦ listWeight φ s₀ Λ.toList x
  have hW_pos : ∀ Λ x, 0 < W Λ x := fun Λ x ↦ listWeight_pos hpos s₀ Λ.toList x
  have hW_split : ∀ {K Λ : Finset I}, K ⊆ Λ → ∀ x,
      W Λ x = W K x * W (Λ \ K) (patch K x (fun _ ↦ s₀)) := fun {K Λ} hKΛ x ↦ by
    have hperm : (K.toList ++ (Λ \ K).toList).Perm Λ.toList := by
      refine (List.perm_ext_iff_of_nodup ?_ (Finset.nodup_toList Λ)).mpr fun i ↦ ?_
      · exact List.nodup_append.mpr ⟨Finset.nodup_toList K, Finset.nodup_toList (Λ \ K),
          fun a ha b hb hab ↦ (Finset.mem_sdiff.mp (Finset.mem_toList.mp hb)).2
            (hab ▸ Finset.mem_toList.mp ha)⟩
      · simp only [List.mem_append, Finset.mem_toList, Finset.mem_sdiff]
        exact ⟨fun h ↦ h.elim (fun hk ↦ hKΛ hk) (fun h ↦ h.1),
          fun h ↦ by by_cases hk : i ∈ K <;> [exact Or.inl hk; exact Or.inr ⟨h, hk⟩]⟩
    have h1 := listWeight_perm hcocycle s₀ hperm (hperm.nodup_iff.mpr (Finset.nodup_toList Λ)) x
    rw [listWeight_append s₀ K.toList (Λ \ K).toList x, Finset.toList_toFinset] at h1
    exact h1.symm
  let phiDef (Λ : Finset I) (x : I → S) : ℝ := W Λ x / sumOutside Λ x (W Λ)
  let V : Specification I S :=
    { phi := phiDef
      nonneg := fun Λ x ↦ div_nonneg (hW_pos Λ x).le (sumOutside_pos Λ x (hW_pos Λ)).le
      measurable := fun Λ ↦ (listWeight_measurable hmeas s₀ Λ.toList).div
        (measurable_sumOutside Λ (listWeight_measurable hmeas s₀ Λ.toList))
      sum_eq_one := fun Λ x _ ↦ by
        rw [sumOutside_def]
        simp_rw [phiDef, sumOutside_eq_of_agreeOn_compl (agreeOn_patch_compl Λ x _),
          ← Finset.sum_div, ← sumOutside_def, div_self (sumOutside_pos Λ x (hW_pos Λ)).ne']
      consistent := fun {K Λ} _ hKΛ x ↦ by
        let C : ℝ := W (Λ \ K) (patch K x (fun _ ↦ s₀))
        have hsumW : sumOutside K x (W Λ) = sumOutside K x (W K) * C := by
          rw [sumOutside_def, sumOutside_def, Finset.sum_mul]
          exact Finset.sum_congr rfl fun ζ _ ↦ by rw [hW_split hKΛ (patch K x ζ), patch_self]
        have hsum_phi : sumOutside K x (phiDef Λ) =
            (sumOutside K x (W K) * C) / sumOutside Λ x (W Λ) := by
          rw [sumOutside_def]
          simp_rw [phiDef, sumOutside_eq_of_agreeOn_compl
            (agreeOn_mono (Set.compl_subset_compl.mpr hKΛ) (agreeOn_patch_compl K x _)),
            ← Finset.sum_div, ← sumOutside_def, hsumW]
        change phiDef Λ x = phiDef K x * sumOutside K x (phiDef Λ)
        rw [hsum_phi]; dsimp only [phiDef, C]; rw [hW_split hKΛ x]
        field_simp [(sumOutside_pos K x (hW_pos K)).ne'] }
  have hVpos : V.IsPositive := (V.isPositive_iff).mpr fun Λ x _ ↦
    div_pos (hW_pos Λ x) (sumOutside_pos Λ x (hW_pos Λ))
  have hVsingle : ∀ i x, V.phi {i} x = φ i x := fun i x ↦ by
    have hWi : ∀ y, W {i} y = φ i y / φ i (updateCoord y i s₀) := fun y ↦ by simp [W, listWeight]
    have hsumi : sumOutside ({i} : Finset I) x (W {i}) = 1 / φ i (updateCoord x i s₀) := by
      rw [sumOutside_singleton]
      simp_rw [hWi, updateCoord_idem, ← Finset.sum_div, ← sumOutside_singleton, hnorm i x]
    change W {i} x / sumOutside ({i} : Finset I) x (W {i}) = φ i x
    rw [hWi x, hsumi, div_div_div_cancel_right₀ (hpos i _).ne', div_one]
  refine ⟨V, hVpos, hVsingle, fun U hUpos hUsingle Λ hΛ x ↦
    Specification.eq_of_phi_singleton_eq hUpos hVpos
      (fun i y ↦ (hUsingle i y).trans (hVsingle i y).symm) hΛ x,
    fun hcont ↦ (V.isContinuous_iff).mpr fun Λ _ ↦ by
      have hWc : Continuous (W Λ) := listWeight_continuous hpos hcont s₀ Λ.toList
      exact hWc.div (continuous_sumOutside Λ hWc) fun x ↦ (sumOutside_pos Λ x (hW_pos Λ)).ne'⟩

end CocycleConverse
end SingleSiteCocycle

end Papers.arxiv_2504_15750
