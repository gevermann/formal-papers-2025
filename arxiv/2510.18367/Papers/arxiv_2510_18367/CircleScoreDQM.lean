module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Naoki Otani, Takeru Matsuda, "Wasserstein
   projection estimators for circular distributions", arXiv:2510.18367,
   https://arxiv.org/abs/2510.18367. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2510_18367.CircularMoments
public import PaperLib.InformationTheory.FisherInformation.Multivariate.Basic
public import Mathlib.LinearAlgebra.Matrix.Defs

import PaperLib.Statistics.Semiparametric.TangentSpace.Basic

/-!
# Differentiability in Quadratic Mean for Smooth Circular Densities

This module formalizes a general differentiability-in-quadratic-mean (DQM) linear score-operator
theorem for smooth strictly positive parametric density families on `AddCircle (2 * π)` with
respect to normalized Haar measure `AddCircle.haarAddCircle`, wired to
`InformationTheory.HasLinearScoreOpAt` and `InformationTheory.fisherMatrix` from
`PaperLib.InformationTheory.FisherInformation.Multivariate.Basic`.

## Main declarations

* `Papers.arxiv_2510_18367.continuousCircleScoreOp`: continuous linear score operator
  `(Fin d → ℝ) →L[ℝ] Lp ℝ 2 μ` built from continuous coordinate score functions on
  `AddCircle (2 * π)`.
* `Papers.arxiv_2510_18367.fisherMatrix_continuousCircleScoreOp_apply`: matrix entries of
  `InformationTheory.fisherMatrix (continuousCircleScoreOp μ f hf)` equal the expected coordinate
  score products `∫ x, f i x * f j x ∂μ`.
* `Papers.arxiv_2510_18367.hasLinearScoreOpAt_congr_nhds`: local congruence for
  `InformationTheory.HasLinearScoreOpAt`.
* `Papers.arxiv_2510_18367.hasLinearScoreOpAt_continuousCircleScoreOp` and
  `Papers.arxiv_2510_18367.hasLinearScoreOpAt_of_withDensity_haarAddCircle`: general DQM linear
  score-operator theorem for smooth parametric densities on `AddCircle (2 * π)`.

## Source correspondence

* Supports the Fisher information matrices in Section 3 (Subsections 3.1–3.3) of
  `arXiv:2510.18367v2` (`West_circle_arxiv_v2.tex`).
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Real Set Topology
open scoped ENNReal NNReal Matrix

namespace Papers.arxiv_2510_18367

local instance instFactTwoPiPosScoreDQM : Fact (0 < 2 * π) := ⟨Real.two_pi_pos⟩

/-- Any continuous real-valued function on `AddCircle (2 * π)` belongs to `L²(μ)` for any finite
measure `μ`. -/
theorem memLp_of_continuous_circle {μ : Measure (AddCircle (2 * π))} [IsFiniteMeasure μ]
    {f : AddCircle (2 * π) → ℝ} (hf : Continuous f) : MemLp f 2 μ := by
  obtain ⟨C, hC⟩ := isCompact_univ.exists_bound_of_continuousOn hf.continuousOn
  exact MemLp.of_bound hf.aestronglyMeasurable C (ae_of_all _ fun x ↦ hC x (mem_univ x))

/-- Construct a continuous linear map `(Fin d → ℝ) →L[ℝ] Lp ℝ 2 μ` from continuous coordinate score
functions on `AddCircle (2 * π)`. -/
def continuousCircleScoreOp {d : ℕ} (μ : Measure (AddCircle (2 * π))) [IsFiniteMeasure μ]
    (f : Fin d → AddCircle (2 * π) → ℝ) (hf : ∀ i, Continuous (f i)) :
    (Fin d → ℝ) →L[ℝ] Lp ℝ 2 μ :=
  ∑ i : Fin d,
    (ContinuousLinearMap.proj (R := ℝ) i).smulRight
      ((memLp_of_continuous_circle (hf i)).toLp (f i))

/-- Defining formula for `continuousCircleScoreOp`. -/
theorem continuousCircleScoreOp_def {d : ℕ} (μ : Measure (AddCircle (2 * π))) [IsFiniteMeasure μ]
    (f : Fin d → AddCircle (2 * π) → ℝ) (hf : ∀ i, Continuous (f i)) :
    continuousCircleScoreOp μ f hf =
      ∑ i : Fin d,
        (ContinuousLinearMap.proj (R := ℝ) i).smulRight
          ((memLp_of_continuous_circle (hf i)).toLp (f i)) := by
  rw [continuousCircleScoreOp]

/-- The `i`-th coordinate basis vector maps almost everywhere to `f i` under
`continuousCircleScoreOp`. -/
theorem continuousCircleScoreOp_apply_single {d : ℕ} (μ : Measure (AddCircle (2 * π)))
    [IsFiniteMeasure μ] (f : Fin d → AddCircle (2 * π) → ℝ) (hf : ∀ i, Continuous (f i))
    (i : Fin d) :
    ((continuousCircleScoreOp μ f hf (Pi.single i 1) : Lp ℝ 2 μ) : AddCircle (2 * π) → ℝ)
      =ᵐ[μ] f i := by
  have hval : continuousCircleScoreOp μ f hf (Pi.single i 1) =
      (memLp_of_continuous_circle (hf i)).toLp (f i) := by
    simp only [continuousCircleScoreOp_def, sum_apply,
      ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.proj_apply]
    rw [Finset.sum_eq_single i]
    · simp
    · intro j _ hji; simp [Pi.single_eq_of_ne hji]
    · intro hi; exact absurd (Finset.mem_univ i) hi
  rw [hval]
  exact (memLp_of_continuous_circle (hf i)).coeFn_toLp

/-- Entries of `InformationTheory.fisherMatrix (continuousCircleScoreOp μ f hf)` equal the
expected pairwise products of the coordinate score functions. -/
theorem fisherMatrix_continuousCircleScoreOp_apply {d : ℕ} (μ : Measure (AddCircle (2 * π)))
    [IsFiniteMeasure μ] (f : Fin d → AddCircle (2 * π) → ℝ) (hf : ∀ i, Continuous (f i))
    (i j : Fin d) :
    InformationTheory.fisherMatrix (continuousCircleScoreOp μ f hf) i j =
      ∫ x, f i x * f j x ∂μ := by
  rw [InformationTheory.fisherMatrix_apply_eq_integral]
  refine integral_congr_ae ?_
  filter_upwards [continuousCircleScoreOp_apply_single μ f hf i,
    continuousCircleScoreOp_apply_single μ f hf j] with x hxi hxj
  rw [hxi, hxj]

private lemma lp_coeFn_finset_sum {ι : Type*} {μ : Measure (AddCircle (2 * π))}
    (s : Finset ι) (g : ι → Lp ℝ 2 μ) :
    ((∑ i ∈ s, g i : Lp ℝ 2 μ) : AddCircle (2 * π) → ℝ) =ᵐ[μ]
      fun x ↦ ∑ i ∈ s, (g i : AddCircle (2 * π) → ℝ) x := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    filter_upwards [Lp.coeFn_zero ℝ 2 μ] with x hx
    simpa using hx
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha]
    filter_upwards [Lp.coeFn_add (g a) (∑ i ∈ s, g i), ih] with x hadd hs
    simp only [Pi.add_apply] at hadd
    rw [hadd, hs, Finset.sum_insert ha]

private lemma continuousCircleScoreOp_apply_ae {d : ℕ} (μ : Measure (AddCircle (2 * π)))
    [IsFiniteMeasure μ] (f : Fin d → AddCircle (2 * π) → ℝ) (hf : ∀ i, Continuous (f i))
    (v : Fin d → ℝ) :
    ((continuousCircleScoreOp μ f hf v : Lp ℝ 2 μ) : AddCircle (2 * π) → ℝ) =ᵐ[μ]
      fun x ↦ ∑ i : Fin d, v i * f i x := by
  have hval : continuousCircleScoreOp μ f hf v =
      ∑ i : Fin d, v i • (memLp_of_continuous_circle (μ := μ) (hf i)).toLp (f i) := by
    simp only [continuousCircleScoreOp_def, sum_apply,
      ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.proj_apply]
  have hsum := lp_coeFn_finset_sum (Finset.univ : Finset (Fin d))
    (fun i ↦ v i • (memLp_of_continuous_circle (μ := μ) (hf i)).toLp (f i))
  have hsmul : ∀ i : Fin d,
      ((v i • (memLp_of_continuous_circle (μ := μ) (hf i)).toLp (f i) : Lp ℝ 2 μ) :
        AddCircle (2 * π) → ℝ) =ᵐ[μ] fun x ↦ v i * f i x := by
    intro i
    filter_upwards [Lp.coeFn_smul (v i) ((memLp_of_continuous_circle (μ := μ) (hf i)).toLp (f i)),
      (memLp_of_continuous_circle (μ := μ) (hf i)).coeFn_toLp] with x hx1 hx2
    simp only [Pi.smul_apply, smul_eq_mul] at hx1
    rw [hx1, hx2]
  have hall : ∀ᵐ x ∂μ, ∀ i : Fin d,
      ((v i • (memLp_of_continuous_circle (μ := μ) (hf i)).toLp (f i) : Lp ℝ 2 μ) :
        AddCircle (2 * π) → ℝ) x = v i * f i x :=
    ae_all_iff.mpr hsmul
  rw [hval]
  filter_upwards [hsum, hall] with x hx1 hx2
  rw [hx1]
  exact Finset.sum_congr rfl fun i _ ↦ hx2 i

private lemma ae_of_ae_withDensity_haarAddCircle {g : AddCircle (2 * π) → ℝ}
    (hg : Measurable g) (hg_pos : ∀ x, 0 < g x) {f₁ f₂ : AddCircle (2 * π) → ℝ}
    (h : f₁ =ᵐ[AddCircle.haarAddCircle.withDensity (fun x ↦ ENNReal.ofReal (g x))] f₂) :
    f₁ =ᵐ[AddCircle.haarAddCircle] f₂ := by
  change ∀ᵐ x ∂(AddCircle.haarAddCircle.withDensity (fun x ↦ ENNReal.ofReal (g x))),
    f₁ x = f₂ x at h
  change ∀ᵐ x ∂AddCircle.haarAddCircle, f₁ x = f₂ x
  rw [ae_iff] at h ⊢
  obtain ⟨t, hst, ht_meas, ht0⟩ := exists_measurable_superset_of_null h
  rw [withDensity_apply _ ht_meas] at ht0
  have hzero := (setLIntegral_eq_zero_iff ht_meas (ENNReal.measurable_ofReal.comp hg)).mp ht0
  have hnull_t : AddCircle.haarAddCircle t = 0 := by
    rw [ae_iff] at hzero
    have hsub : t ⊆ {x | ¬ (x ∈ t → ENNReal.ofReal (g x) = 0)} := by
      intro x hx hxt
      exact (ENNReal.ofReal_pos.mpr (hg_pos x)).ne' (hxt hx)
    exact measure_mono_null hsub hzero
  exact measure_mono_null hst hnull_t

/-- Local neighborhood congruence for `InformationTheory.HasLinearScoreOpAt`. -/
theorem hasLinearScoreOpAt_congr_nhds {Ω E : Type*} [MeasurableSpace Ω]
    [NormedAddCommGroup E] [NormedSpace ℝ E] {P₁ P₂ : E → Measure Ω} {θ₀ : E}
    (hP : ∀ᶠ θ in 𝓝 θ₀, P₁ θ = P₂ θ)
    {S₁ : E →L[ℝ] Lp ℝ 2 (P₁ θ₀)} {S₂ : E →L[ℝ] Lp ℝ 2 (P₂ θ₀)}
    (hS : ∀ v : E, (S₁ v : Ω → ℝ) =ᵐ[P₁ θ₀] (S₂ v : Ω → ℝ))
    (hDQM : InformationTheory.HasLinearScoreOpAt P₂ θ₀ S₂) :
    InformationTheory.HasLinearScoreOpAt P₁ θ₀ S₁ := by
  rw [InformationTheory.hasLinearScoreOpAt_iff] at hDQM ⊢
  intro v
  have hDv := InformationTheory.hasDirectionalScoreAt_iff.mp (hDQM v)
  rw [InformationTheory.hasDirectionalScoreAt_iff]
  have hP0 : P₁ θ₀ = P₂ θ₀ := hP.self_of_nhds
  have hprob2 : IsProbabilityMeasure (P₂ θ₀) := hDv.1
  have hprob1 : IsProbabilityMeasure (P₁ θ₀) := hP0 ▸ hprob2
  have hcont_line : Continuous fun t : ℝ ↦ θ₀ + t • v :=
    continuous_const.add (continuous_id.smul continuous_const)
  have hP_line : ∀ᶠ t in 𝓝 (0 : ℝ), P₁ (θ₀ + t • v) = P₂ (θ₀ + t • v) := by
    have h0 : θ₀ + (0 : ℝ) • v = θ₀ := by simp
    have hAt : ContinuousAt (fun t : ℝ ↦ θ₀ + t • v) 0 := hcont_line.continuousAt
    rw [ContinuousAt, h0] at hAt
    exact hAt.eventually hP
  have hprob_line : ∀ᶠ t in 𝓝 (0 : ℝ), IsProbabilityMeasure (P₁ (θ₀ + t • v)) := by
    filter_upwards [hP_line, hDv.2.1] with t ht_eq ht_prob
    exact ht_eq ▸ ht_prob
  refine ⟨hprob1, hprob_line, ?_⟩
  refine hDv.2.2.congr' ?_
  filter_upwards [nhdsWithin_le_nhds hP_line, nhdsWithin_le_nhds hprob_line] with t ht_eq ht_prob
  congr 1
  rw [MeasureTheory.dqmRemainderSq_def, MeasureTheory.dqmRemainderSq_def]
  have hQ_eq : P₁ (θ₀ + t • v) = P₂ (θ₀ + t • v) := ht_eq
  let Q := P₁ (θ₀ + t • v)
  have : IsProbabilityMeasure Q := ht_prob
  let μ := P₁ θ₀ + Q
  have hae : ∀ᵐ x ∂μ, (P₁ θ₀).rnDeriv μ x ≠ 0 → (S₁ v) x = (S₂ v) x :=
    Measure.ae_rnDeriv_ne_zero_imp_of_ae μ (hS v)
  have heq_μ : P₁ θ₀ + P₁ (θ₀ + t • v) = P₂ θ₀ + P₂ (θ₀ + t • v) := by rw [hP0, hQ_eq]
  rw [← heq_μ]
  refine integral_congr_ae ?_
  filter_upwards [hae] with x hx
  by_cases h0 : (P₁ θ₀).rnDeriv μ x = 0
  · have h0' : (P₂ θ₀).rnDeriv (P₁ θ₀ + P₁ (θ₀ + t • v)) x = 0 := by
      simpa [μ, Q, hP0] using h0
    simp only [hP0, hQ_eq] at h0' ⊢
    simp [h0']
  · rw [hx h0]
    simp only [hP0, hQ_eq]

/-- A strictly positive continuous density on a closed ball in parameter space defines a finite
measure at the center. -/
theorem isFiniteMeasure_withDensity_haarAddCircle_center
    {d : ℕ} {p : (Fin d → ℝ) → AddCircle (2 * π) → ℝ}
    {θ₀ : Fin d → ℝ} {δ : ℝ} (hδ : 0 < δ)
    (hp_pos : ∀ θ ∈ Metric.closedBall θ₀ δ, ∀ x : AddCircle (2 * π), 0 < p θ x)
    (hp_cont : ContinuousOn (fun q : (Fin d → ℝ) × AddCircle (2 * π) ↦ p q.1 q.2)
      (Metric.closedBall θ₀ δ ×ˢ Set.univ))
    (hp_int : ∀ θ ∈ Metric.closedBall θ₀ δ, ∫ x, p θ x ∂AddCircle.haarAddCircle = 1) :
    IsFiniteMeasure
      (AddCircle.haarAddCircle.withDensity fun x ↦ ENNReal.ofReal (p θ₀ x)) := by
  have hθ₀_mem : θ₀ ∈ Metric.closedBall θ₀ δ := Metric.mem_closedBall_self hδ.le
  have hp_cont0 : Continuous (p θ₀) := by
    rw [← continuousOn_univ]
    exact hp_cont.comp (continuous_const.prodMk continuous_id).continuousOn
      fun x _ ↦ ⟨hθ₀_mem, mem_univ x⟩
  have : IsProbabilityMeasure
      (AddCircle.haarAddCircle.withDensity fun x ↦ ENNReal.ofReal (p θ₀ x)) := by
    refine ⟨?_⟩
    rw [withDensity_apply _ MeasurableSet.univ, setLIntegral_univ,
      ← ofReal_integral_eq_lintegral_ofReal (integrable_haarAddCircle_of_continuous hp_cont0)
        (ae_of_all _ fun x ↦ (hp_pos θ₀ hθ₀_mem x).le),
      hp_int θ₀ hθ₀_mem, ENNReal.ofReal_one]
  infer_instance

/-- General DQM linear score-operator theorem for smooth strictly positive parametric density
families on `AddCircle (2 * π)` with respect to `AddCircle.haarAddCircle`, explicitly identifying
the score operator with `continuousCircleScoreOp`. -/
theorem hasLinearScoreOpAt_continuousCircleScoreOp
    {d : ℕ} (p : (Fin d → ℝ) → AddCircle (2 * π) → ℝ)
    (θ₀ : Fin d → ℝ) {δ : ℝ} (hδ : 0 < δ)
    (s_field : Fin d → (Fin d → ℝ) × AddCircle (2 * π) → ℝ)
    (hp_pos : ∀ θ ∈ Metric.closedBall θ₀ δ, ∀ x : AddCircle (2 * π), 0 < p θ x)
    (hp_cont : ContinuousOn (fun q : (Fin d → ℝ) × AddCircle (2 * π) ↦ p q.1 q.2)
      (Metric.closedBall θ₀ δ ×ˢ Set.univ))
    (hp_int : ∀ θ ∈ Metric.closedBall θ₀ δ, ∫ x, p θ x ∂AddCircle.haarAddCircle = 1)
    (hs_cont : ∀ i : Fin d, ContinuousOn (s_field i) (Metric.closedBall θ₀ δ ×ˢ Set.univ))
    (hfderiv : ∀ θ ∈ Metric.closedBall θ₀ δ, ∀ x : AddCircle (2 * π),
      HasFDerivAt (fun θ' ↦ Real.log (p θ' x))
        (∑ i : Fin d, (s_field i (θ, x)) • ContinuousLinearMap.proj (R := ℝ) i) θ)
    (hs_cont_x : ∀ i : Fin d, Continuous fun x : AddCircle (2 * π) ↦ s_field i (θ₀, x)) :
    InformationTheory.HasLinearScoreOpAt
      (fun θ ↦ AddCircle.haarAddCircle.withDensity fun x ↦ ENNReal.ofReal (p θ x)) θ₀
      (@continuousCircleScoreOp d
        (AddCircle.haarAddCircle.withDensity fun x ↦ ENNReal.ofReal (p θ₀ x))
        (isFiniteMeasure_withDensity_haarAddCircle_center hδ hp_pos hp_cont hp_int)
        (fun i x ↦ s_field i (θ₀, x)) hs_cont_x) := by
  let P : (Fin d → ℝ) → Measure (AddCircle (2 * π)) :=
    fun θ ↦ AddCircle.haarAddCircle.withDensity (fun x ↦ ENNReal.ofReal (p θ x))
  have hp_cont_x : ∀ θ ∈ Metric.closedBall θ₀ δ, Continuous (p θ) := by
    intro θ hθ
    rw [← continuousOn_univ]
    exact hp_cont.comp (continuous_const.prodMk continuous_id).continuousOn
      fun x _ ↦ ⟨hθ, mem_univ x⟩
  have hprob : ∀ θ ∈ Metric.closedBall θ₀ δ, IsProbabilityMeasure (P θ) := by
    intro θ hθ
    refine ⟨?_⟩
    rw [withDensity_apply _ MeasurableSet.univ, setLIntegral_univ,
      ← ofReal_integral_eq_lintegral_ofReal
        (integrable_haarAddCircle_of_continuous (hp_cont_x θ hθ))
        (ae_of_all _ fun x ↦ (hp_pos θ hθ x).le),
      hp_int θ hθ, ENNReal.ofReal_one]
  have hθ₀_mem : θ₀ ∈ Metric.closedBall θ₀ δ := Metric.mem_closedBall_self hδ.le
  have hprob0 : IsProbabilityMeasure (P θ₀) := hprob θ₀ hθ₀_mem
  let S : (Fin d → ℝ) →L[ℝ] Lp ℝ 2 (P θ₀) :=
    continuousCircleScoreOp (P θ₀) (fun i x ↦ s_field i (θ₀, x)) hs_cont_x
  rw [InformationTheory.hasLinearScoreOpAt_iff]
  intro v
  rw [InformationTheory.hasDirectionalScoreAt_iff]
  have hprob_line : ∀ᶠ t in 𝓝 (0 : ℝ), IsProbabilityMeasure (P (θ₀ + t • v)) := by
    have hcont : Continuous fun t : ℝ ↦ θ₀ + t • v :=
      continuous_const.add (continuous_id.smul continuous_const)
    have h0 : θ₀ + (0 : ℝ) • v = θ₀ := by simp
    have hAt : ContinuousAt (fun t : ℝ ↦ θ₀ + t • v) 0 := hcont.continuousAt
    rw [ContinuousAt, h0] at hAt
    have hball : ∀ᶠ t in 𝓝 (0 : ℝ), θ₀ + t • v ∈ Metric.ball θ₀ δ :=
      hAt.eventually (Metric.ball_mem_nhds θ₀ hδ)
    exact hball.mono fun t ht ↦ hprob _ (Metric.ball_subset_closedBall ht)
  refine ⟨hprob0, hprob_line, ?_⟩
  let r : ℝ := δ / (‖v‖ + 1)
  have hr_pos : 0 < r := div_pos hδ (by positivity)
  have hr_mem : ∀ t ∈ Metric.closedBall (0 : ℝ) r, θ₀ + t • v ∈ Metric.closedBall θ₀ δ := by
    intro t ht
    rw [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs] at ht
    rw [Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs]
    have hle1 : |t| * ‖v‖ ≤ r * ‖v‖ := mul_le_mul_of_nonneg_right ht (norm_nonneg v)
    have hle2 : r * ‖v‖ ≤ δ := by
      rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
      nlinarith [norm_nonneg v]
    exact hle1.trans hle2
  let φ : ℝ → AddCircle (2 * π) → ℝ := fun t x ↦ √(p (θ₀ + t • v) x)
  let g : ℝ → AddCircle (2 * π) → ℝ := fun t x ↦
    (1 / 2 : ℝ) * (∑ i : Fin d, v i * s_field i (θ₀ + t • v, x)) * √(p (θ₀ + t • v) x)
  have hderiv : ∀ t ∈ Metric.closedBall (0 : ℝ) r, ∀ x : AddCircle (2 * π),
      HasDerivAt (fun s ↦ φ s x) (g t x) t := by
    intro t ht x
    have hθ_ball : θ₀ + t • v ∈ Metric.ball θ₀ δ := by
      rw [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs] at ht
      rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs]
      have hle1 : |t| * ‖v‖ ≤ r * ‖v‖ := mul_le_mul_of_nonneg_right ht (norm_nonneg v)
      have hlt2 : r * ‖v‖ < δ := by
        rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
        nlinarith [norm_nonneg v]
      exact hle1.trans_lt hlt2
    have hcont_line : Continuous fun s : ℝ ↦ θ₀ + s • v :=
      continuous_const.add (continuous_id.smul continuous_const)
    have hnhds_ball : ∀ᶠ s in 𝓝 t, θ₀ + s • v ∈ Metric.ball θ₀ δ :=
      hcont_line.continuousAt.eventually (Metric.isOpen_ball.mem_nhds hθ_ball)
    have hline_deriv : HasDerivAt (fun s : ℝ ↦ θ₀ + s • v) v t := by
      simpa using (hasDerivAt_id t).smul_const v |>.const_add θ₀
    have hlog_deriv : HasDerivAt (fun s : ℝ ↦ Real.log (p (θ₀ + s • v) x))
        (∑ i : Fin d, v i * s_field i (θ₀ + t • v, x)) t := by
      have hc := (hfderiv (θ₀ + t • v) (Metric.ball_subset_closedBall hθ_ball) x).comp_hasDerivAt
        t hline_deriv
      refine hc.congr_deriv ?_
      rw [sum_apply]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [smul_apply, ContinuousLinearMap.proj_apply, smul_eq_mul, mul_comm]
    have hexp_deriv : HasDerivAt
        (fun s : ℝ ↦ Real.exp ((1 / 2 : ℝ) * Real.log (p (θ₀ + s • v) x))) (g t x) t := by
      have h1 := (hlog_deriv.const_mul (1 / 2 : ℝ)).exp
      have hp_t : 0 < p (θ₀ + t • v) x := hp_pos _ (Metric.ball_subset_closedBall hθ_ball) x
      have hsqrt_t :
          Real.exp ((1 / 2 : ℝ) * Real.log (p (θ₀ + t • v) x)) = √(p (θ₀ + t • v) x) := by
        rw [Real.sqrt_eq_rpow, Real.rpow_def_of_pos hp_t, mul_comm]
      rw [hsqrt_t] at h1
      convert h1 using 1
      dsimp only [g]; ring
    refine hexp_deriv.congr_of_eventuallyEq (hnhds_ball.mono fun s hs ↦ ?_)
    have hp_s : 0 < p (θ₀ + s • v) x := hp_pos _ (Metric.ball_subset_closedBall hs) x
    dsimp only [φ]
    rw [Real.sqrt_eq_rpow, Real.rpow_def_of_pos hp_s, mul_comm]
  have hcont_φ : ∀ t ∈ Metric.closedBall (0 : ℝ) r, ∀ x : AddCircle (2 * π),
      ContinuousAt (fun s ↦ φ s x) t :=
    fun t ht x ↦ (hderiv t ht x).continuousAt
  let K : Set (ℝ × AddCircle (2 * π)) := Metric.closedBall (0 : ℝ) r ×ˢ Set.univ
  have hK_compact : IsCompact K := (isCompact_closedBall 0 r).prod isCompact_univ
  have hG_cont : ContinuousOn (fun q : ℝ × AddCircle (2 * π) ↦ g q.1 q.2) K := by
    let ψ : ℝ × AddCircle (2 * π) → (Fin d → ℝ) × AddCircle (2 * π) :=
      fun q ↦ (θ₀ + q.1 • v, q.2)
    have hψ_cont : Continuous ψ :=
      (continuous_const.add (continuous_fst.smul continuous_const)).prodMk continuous_snd
    have hψ_maps : MapsTo ψ K (Metric.closedBall θ₀ δ ×ˢ Set.univ) :=
      fun q hq ↦ ⟨hr_mem q.1 hq.1, mem_univ q.2⟩
    have hp_K : ContinuousOn (fun q : ℝ × AddCircle (2 * π) ↦ p (θ₀ + q.1 • v) q.2) K :=
      hp_cont.comp hψ_cont.continuousOn hψ_maps
    have hs_K : ∀ i : Fin d, ContinuousOn (fun q : ℝ × AddCircle (2 * π) ↦
        s_field i (θ₀ + q.1 • v, q.2)) K :=
      fun i ↦ (hs_cont i).comp hψ_cont.continuousOn hψ_maps
    have hsum_K : ContinuousOn (fun q : ℝ × AddCircle (2 * π) ↦
        ∑ i : Fin d, v i * s_field i (θ₀ + q.1 • v, q.2)) K := by
      have : ∀ s : Finset (Fin d), ContinuousOn (fun q : ℝ × AddCircle (2 * π) ↦
          ∑ i ∈ s, v i * s_field i (θ₀ + q.1 • v, q.2)) K := by
        intro s
        induction s using Finset.induction_on with
        | empty => simpa using continuousOn_const
        | @insert a s ha ih =>
          simp_rw [Finset.sum_insert ha]
          exact (continuousOn_const.mul (hs_K a)).add ih
      exact this Finset.univ
    exact (continuousOn_const.mul hsum_K).mul hp_K.sqrt
  have hG_unif : UniformContinuousOn (fun q : ℝ × AddCircle (2 * π) ↦ g q.1 q.2) K :=
    hK_compact.uniformContinuousOn_of_continuous hG_cont
  have hdqm_eq : ∀ t ∈ Metric.closedBall (0 : ℝ) r,
      MeasureTheory.dqmRemainderSq (P θ₀) (P (θ₀ + t • v)) t (S v) =
        ∫ x, (φ t x - φ 0 x - t * g 0 x) ^ 2 ∂AddCircle.haarAddCircle := by
    intro t ht
    have ht_mem := hr_mem t ht
    have : IsProbabilityMeasure (P (θ₀ + t • v)) := hprob _ ht_mem
    have hP0_ac : P θ₀ ≪ AddCircle.haarAddCircle := withDensity_absolutelyContinuous _ _
    have hPt_ac : P (θ₀ + t • v) ≪ AddCircle.haarAddCircle := withDensity_absolutelyContinuous _ _
    rw [MeasureTheory.dqmRemainderSq_eq_integral_of_ac hP0_ac hPt_ac]
    have hrn0 : (P θ₀).rnDeriv AddCircle.haarAddCircle =ᵐ[AddCircle.haarAddCircle]
        fun x ↦ ENNReal.ofReal (p θ₀ x) :=
      Measure.rnDeriv_withDensity AddCircle.haarAddCircle
        (ENNReal.measurable_ofReal.comp (hp_cont_x θ₀ hθ₀_mem).measurable)
    have hrnt : (P (θ₀ + t • v)).rnDeriv AddCircle.haarAddCircle =ᵐ[AddCircle.haarAddCircle]
        fun x ↦ ENNReal.ofReal (p (θ₀ + t • v) x) :=
      Measure.rnDeriv_withDensity AddCircle.haarAddCircle
        (ENNReal.measurable_ofReal.comp (hp_cont_x _ ht_mem).measurable)
    have hSv_haar : ((S v : Lp ℝ 2 (P θ₀)) : AddCircle (2 * π) → ℝ) =ᵐ[AddCircle.haarAddCircle]
        fun x ↦ ∑ i : Fin d, v i * s_field i (θ₀, x) :=
      ae_of_ae_withDensity_haarAddCircle (hp_cont_x θ₀ hθ₀_mem).measurable (hp_pos θ₀ hθ₀_mem)
        (continuousCircleScoreOp_apply_ae (P θ₀) _ hs_cont_x v)
    refine integral_congr_ae ?_
    filter_upwards [hrn0, hrnt, hSv_haar] with x hx0 hxt hxS
    rw [hx0, hxt, hxS, ENNReal.toReal_ofReal (hp_pos θ₀ hθ₀_mem x).le,
      ENNReal.toReal_ofReal (hp_pos _ ht_mem x).le]
    dsimp only [φ, g]
    rw [zero_smul, add_zero]
    ring
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨δ₁, hδ₁_pos, hδ₁⟩ :=
    Metric.uniformContinuousOn_iff.mp hG_unif (√(ε / 2)) (Real.sqrt_pos.mpr (half_pos hε))
  let δ₂ : ℝ := min r δ₁
  have hδ₂_pos : 0 < δ₂ := lt_min hr_pos hδ₁_pos
  rw [eventually_nhdsWithin_iff]
  filter_upwards [Metric.ball_mem_nhds (0 : ℝ) hδ₂_pos] with t ht_ball ht_ne
  rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs] at ht_ball
  have ht_r : t ∈ Metric.closedBall (0 : ℝ) r := by
    rw [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs]
    exact ht_ball.le.trans (min_le_left r δ₁)
  have hpt_le : ∀ x : AddCircle (2 * π), (φ t x - φ 0 x - t * g 0 x) ^ 2 ≤ t ^ 2 * (ε / 2) := by
    intro x
    obtain ⟨c, hc_mem, hc_lt, hc_eq⟩ : ∃ c ∈ Metric.closedBall (0 : ℝ) r,
        |c| < δ₁ ∧ φ t x - φ 0 x = t * g c x := by
      rcases lt_or_gt_of_ne ht_ne with ht_neg | ht_pos
      · have hIcc : Icc t 0 ⊆ Metric.closedBall (0 : ℝ) r := by
          intro s hs
          rw [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs, abs_le]
          rw [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs, abs_le] at ht_r
          exact ⟨by linarith [hs.1, ht_r.1], by linarith [hs.2, hr_pos]⟩
        obtain ⟨c, hc_Ioo, hc_slope⟩ := exists_hasDerivAt_eq_slope (fun s ↦ φ s x)
          (fun s ↦ g s x) ht_neg
          (fun s hs ↦ (hcont_φ s (hIcc hs) x).continuousWithinAt)
          (fun s hs ↦ hderiv s (hIcc (Ioo_subset_Icc_self hs)) x)
        have hc_abs : |c| < |t| := by
          rw [abs_of_neg ht_neg, abs_of_neg hc_Ioo.2]
          linarith [hc_Ioo.1]
        refine ⟨c, hIcc (Ioo_subset_Icc_self hc_Ioo),
          hc_abs.trans (ht_ball.trans_le (min_le_right r δ₁)), ?_⟩
        rw [hc_slope]
        have hsub : (0 : ℝ) - t ≠ 0 := sub_ne_zero.mpr ht_neg.ne'
        field_simp [hsub]; ring
      · have hIcc : Icc 0 t ⊆ Metric.closedBall (0 : ℝ) r := by
          intro s hs
          rw [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs, abs_le]
          rw [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs, abs_le] at ht_r
          exact ⟨by linarith [hs.1, hr_pos], by linarith [hs.2, ht_r.2]⟩
        obtain ⟨c, hc_Ioo, hc_slope⟩ := exists_hasDerivAt_eq_slope (fun s ↦ φ s x)
          (fun s ↦ g s x) ht_pos
          (fun s hs ↦ (hcont_φ s (hIcc hs) x).continuousWithinAt)
          (fun s hs ↦ hderiv s (hIcc (Ioo_subset_Icc_self hs)) x)
        have hc_abs : |c| < |t| := by
          rw [abs_of_pos ht_pos, abs_of_pos hc_Ioo.1]
          exact hc_Ioo.2
        refine ⟨c, hIcc (Ioo_subset_Icc_self hc_Ioo),
          hc_abs.trans (ht_ball.trans_le (min_le_right r δ₁)), ?_⟩
        rw [hc_slope]
        have hsub : t - (0 : ℝ) ≠ 0 := sub_ne_zero.mpr ht_pos.ne'
        field_simp [hsub]; ring
    have h0_r : (0 : ℝ) ∈ Metric.closedBall (0 : ℝ) r := Metric.mem_closedBall_self hr_pos.le
    have hdist_cx : dist (c, x) (0, x) < δ₁ := by
      rw [Prod.dist_eq, dist_self, dist_zero_right, Real.norm_eq_abs, max_eq_left (abs_nonneg c)]
      exact hc_lt
    have hg_diff : |g c x - g 0 x| < √(ε / 2) := by
      simpa only [Real.dist_eq] using
        hδ₁ (c, x) ⟨hc_mem, mem_univ x⟩ (0, x) ⟨h0_r, mem_univ x⟩ hdist_cx
    have hsq_le : (g c x - g 0 x) ^ 2 ≤ (√(ε / 2)) ^ 2 :=
      sq_le_sq.mpr (by rw [abs_of_pos (Real.sqrt_pos.mpr (half_pos hε))]; exact hg_diff.le)
    calc (φ t x - φ 0 x - t * g 0 x) ^ 2
        = (t * (g c x - g 0 x)) ^ 2 := by rw [hc_eq]; ring
      _ = t ^ 2 * (g c x - g 0 x) ^ 2 := by ring
      _ ≤ t ^ 2 * (√(ε / 2)) ^ 2 := mul_le_mul_of_nonneg_left hsq_le (sq_nonneg t)
      _ = t ^ 2 * (ε / 2) := by rw [Real.sq_sqrt (half_pos hε).le]
  have hcont_rem : Continuous fun x : AddCircle (2 * π) ↦ (φ t x - φ 0 x - t * g 0 x) ^ 2 := by
    have hφt : Continuous (φ t) := (hp_cont_x _ (hr_mem t ht_r)).sqrt
    have hφ0 : Continuous (φ 0) := by
      simpa [φ] using (hp_cont_x θ₀ hθ₀_mem).sqrt
    have hg0 : Continuous (g 0) := by
      have hsum : Continuous fun x : AddCircle (2 * π) ↦
          ∑ i : Fin d, v i * s_field i (θ₀ + (0 : ℝ) • v, x) := by
        have : ∀ s : Finset (Fin d), Continuous fun x : AddCircle (2 * π) ↦
            ∑ i ∈ s, v i * s_field i (θ₀ + (0 : ℝ) • v, x) := by
          intro s
          induction s using Finset.induction_on with
          | empty => simpa using continuous_const
          | @insert a s ha ih =>
            simp_rw [Finset.sum_insert ha]
            refine (continuous_const.mul ?_).add ih
            simpa using hs_cont_x a
        exact this Finset.univ
      exact (continuous_const.mul hsum).mul (by simpa [φ] using (hp_cont_x θ₀ hθ₀_mem).sqrt)
    exact ((hφt.sub hφ0).sub (continuous_const.mul hg0)).pow 2
  have hint_le :
      MeasureTheory.dqmRemainderSq (P θ₀) (P (θ₀ + t • v)) t (S v) ≤ t ^ 2 * (ε / 2) := by
    rw [hdqm_eq t ht_r]
    calc ∫ x, (φ t x - φ 0 x - t * g 0 x) ^ 2 ∂AddCircle.haarAddCircle
        ≤ ∫ _x : AddCircle (2 * π), t ^ 2 * (ε / 2) ∂AddCircle.haarAddCircle :=
          integral_mono (integrable_haarAddCircle_of_continuous hcont_rem)
            (integrable_const _) hpt_le
      _ = t ^ 2 * (ε / 2) := by simp [integral_const]
  rw [Real.dist_eq, sub_zero, abs_of_nonneg
    (mul_nonneg (sq_nonneg _) (MeasureTheory.dqmRemainderSq_nonneg _ _ _ _))]
  have ht2 : t⁻¹ ^ 2 * t ^ 2 = 1 := by
    rw [← mul_pow, inv_mul_cancel₀ ht_ne, one_pow]
  calc t⁻¹ ^ 2 * MeasureTheory.dqmRemainderSq (P θ₀) (P (θ₀ + t • v)) t (S v)
      ≤ t⁻¹ ^ 2 * (t ^ 2 * (ε / 2)) :=
        mul_le_mul_of_nonneg_left hint_le (sq_nonneg _)
    _ = ε / 2 := by rw [← mul_assoc, ht2, one_mul]
    _ < ε := half_lt_self hε

/-- Existential wrapper of `hasLinearScoreOpAt_continuousCircleScoreOp` for smooth strictly positive
parametric densities on `AddCircle (2 * π)`. -/
theorem hasLinearScoreOpAt_of_withDensity_haarAddCircle
    {d : ℕ} (p : (Fin d → ℝ) → AddCircle (2 * π) → ℝ)
    (θ₀ : Fin d → ℝ) {δ : ℝ} (hδ : 0 < δ)
    (s_field : Fin d → (Fin d → ℝ) × AddCircle (2 * π) → ℝ)
    (hp_pos : ∀ θ ∈ Metric.closedBall θ₀ δ, ∀ x : AddCircle (2 * π), 0 < p θ x)
    (hp_cont : ContinuousOn (fun q : (Fin d → ℝ) × AddCircle (2 * π) ↦ p q.1 q.2)
      (Metric.closedBall θ₀ δ ×ˢ Set.univ))
    (hp_int : ∀ θ ∈ Metric.closedBall θ₀ δ, ∫ x, p θ x ∂AddCircle.haarAddCircle = 1)
    (hs_cont : ∀ i : Fin d, ContinuousOn (s_field i) (Metric.closedBall θ₀ δ ×ˢ Set.univ))
    (hfderiv : ∀ θ ∈ Metric.closedBall θ₀ δ, ∀ x : AddCircle (2 * π),
      HasFDerivAt (fun θ' ↦ Real.log (p θ' x))
        (∑ i : Fin d, (s_field i (θ, x)) • ContinuousLinearMap.proj (R := ℝ) i) θ) :
    ∃ S : (Fin d → ℝ) →L[ℝ]
        Lp ℝ 2 (AddCircle.haarAddCircle.withDensity fun x ↦ ENNReal.ofReal (p θ₀ x)),
      InformationTheory.HasLinearScoreOpAt
        (fun θ ↦ AddCircle.haarAddCircle.withDensity fun x ↦ ENNReal.ofReal (p θ x)) θ₀ S ∧
      ∀ i : Fin d,
        (S (Pi.single i 1) : AddCircle (2 * π) → ℝ) =ᵐ[
          AddCircle.haarAddCircle.withDensity fun x ↦ ENNReal.ofReal (p θ₀ x)]
          fun x ↦ s_field i (θ₀, x) := by
  have hθ₀_mem : θ₀ ∈ Metric.closedBall θ₀ δ := Metric.mem_closedBall_self hδ.le
  have : IsFiniteMeasure
      (AddCircle.haarAddCircle.withDensity fun x ↦ ENNReal.ofReal (p θ₀ x)) :=
    isFiniteMeasure_withDensity_haarAddCircle_center hδ hp_pos hp_cont hp_int
  have hs_cont_x : ∀ i : Fin d, Continuous fun x : AddCircle (2 * π) ↦ s_field i (θ₀, x) := by
    intro i
    rw [← continuousOn_univ]
    exact (hs_cont i).comp (continuous_const.prodMk continuous_id).continuousOn
      fun x _ ↦ ⟨hθ₀_mem, mem_univ x⟩
  exact ⟨continuousCircleScoreOp _ _ hs_cont_x,
    hasLinearScoreOpAt_continuousCircleScoreOp p θ₀ hδ s_field hp_pos hp_cont hp_int hs_cont
      hfderiv hs_cont_x,
    fun i ↦ continuousCircleScoreOp_apply_single _ _ hs_cont_x i⟩

end Papers.arxiv_2510_18367
