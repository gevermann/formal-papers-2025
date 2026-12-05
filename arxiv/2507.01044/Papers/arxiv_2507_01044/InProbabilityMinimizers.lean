module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vivek Borkar, Parthe Pandit, "Asymptotic
   convexity of wide and shallow neural networks", arXiv:2507.01044 (v1),
   https://arxiv.org/abs/2507.01044. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
public import Papers.arxiv_2507_01044.Notation
public import Papers.arxiv_2507_01044.SGDConvergence
public import Papers.arxiv_2507_01044.SquaredLoss

import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Pow

/-!
# First-Order Optimality and Convergence in Probability to Minimizer Sets

Formalizes the first-order optimality criteria and convergence-in-probability machinery underlying
Section V (lines 292–324, including equation `(5.1)` `\label{InProb}`) of Vivek S. Borkar and
Parthe Pandit, *"Asymptotic convexity of wide and shallow neural networks"* (`arXiv:2507.01044v1`),
under standard Lean axioms:

1. **First-order optimality and squared-loss gradients**: non-vanishing gradient criteria for
   convex functions and squared convex minorants (`gradient_ne_zero_of_not_mem_argminOn_convexOn`,
   `hasGradientAt_squaredLoss`, `gradient_squaredLoss_ne_zero_of_not_mem_argminOn_of_nonneg`,
   `gradient_squaredLoss_ne_zero_of_pos_of_exists_nonpos`,
   `gradient_squaredLoss_ne_zero_of_neg_of_not_mem_argminOn`, and
   `integral_norm_sq_gradient_pos_of_measure_not_mem_argminOn_pos`).
2. **Convergence in probability via the Urysohn subsequence criterion**: Chebyshev `L²`-to-measure
   bounds (`L2ToMeasure`), compact coercivity of distance to `argminOn` (`InfDistCompact`), and
   in-measure convergence for fixed and random objectives (`FixedObjInProb`, `RandomInputInProb`,
   including the strictly convex corollary
   `tendstoInMeasure_infDist_argminOn_randomInput_zero_of_strictConvexOn`).
-/

public section

namespace Papers.arxiv_2507_01044

open Filter Topology Set Finset MeasureTheory ProbabilityTheory Function
open scoped RealInnerProductSpace

variable {p d : ℕ}

/-! ### 1. First-Order Optimality and Squared-Loss Gradients -/

/-- Non-minimizers of a differentiable convex function on `D` have nonzero gradient. -/
theorem gradient_ne_zero_of_not_mem_argminOn_convexOn {D : Set (EuclideanSpace ℝ (Fin p))}
    {f : EuclideanSpace ℝ (Fin p) → ℝ} (hf : ConvexOn ℝ D f) {β : EuclideanSpace ℝ (Fin p)}
    (hβ : β ∈ D) (hgrad : HasGradientAt f (gradient f β) β) (hnot : β ∉ argminOn D f) :
    gradient f β ≠ 0 := fun h0 ↦ hnot <| mem_argminOn_iff.mpr ⟨hβ, fun y hy ↦ by
  have hle := inner_gradient_le_sub_of_convexOn hf hβ hgrad y hy
  rw [h0, inner_zero_left] at hle; linarith⟩

/-- Norm form of `gradient_ne_zero_of_not_mem_argminOn_convexOn`. -/
theorem norm_gradient_ne_zero_of_not_mem_argminOn_convexOn {D : Set (EuclideanSpace ℝ (Fin p))}
    {f : EuclideanSpace ℝ (Fin p) → ℝ} (hf : ConvexOn ℝ D f) {β : EuclideanSpace ℝ (Fin p)}
    (hβ : β ∈ D) (hgrad : HasGradientAt f (gradient f β) β) (hnot : β ∉ argminOn D f) :
    ‖gradient f β‖ ≠ 0 :=
  norm_ne_zero_iff.mpr (gradient_ne_zero_of_not_mem_argminOn_convexOn hf hβ hgrad hnot)

/-- Chain rule for `squaredLoss fTilde β = (fTilde β) ^ 2`. -/
theorem hasGradientAt_squaredLoss {fTilde : EuclideanSpace ℝ (Fin p) → ℝ}
    {g β : EuclideanSpace ℝ (Fin p)} (hf : HasGradientAt fTilde g β) :
    HasGradientAt (squaredLoss fTilde) ((2 * fTilde β) • g) β := by
  rw [show squaredLoss fTilde = (fun y : ℝ ↦ y ^ 2) ∘ fTilde by ext u; exact squaredLoss_def _ u,
    hasGradientAt_iff_hasFDerivAt]
  have hcomp := (by simpa using hasDerivAt_pow 2 (fTilde β) :
    HasDerivAt (fun y : ℝ ↦ y ^ 2) (2 * fTilde β) (fTilde β)).comp_hasFDerivAt β
    (hasGradientAt_iff_hasFDerivAt.mp hf)
  rwa [← map_smul] at hcomp

/-- Non-minimizers of `squaredLoss fTilde` for nonnegative convex `fTilde` have nonzero gradient. -/
theorem gradient_squaredLoss_ne_zero_of_not_mem_argminOn_of_nonneg
    {D : Set (EuclideanSpace ℝ (Fin p))} {fTilde : EuclideanSpace ℝ (Fin p) → ℝ}
    (hf : ConvexOn ℝ D fTilde) (hnn : ∀ u ∈ D, 0 ≤ fTilde u) {β : EuclideanSpace ℝ (Fin p)}
    (hβ : β ∈ D) (hgrad : HasGradientAt fTilde (gradient fTilde β) β)
    (hnot : β ∉ argminOn D (squaredLoss fTilde)) : gradient (squaredLoss fTilde) β ≠ 0 :=
  gradient_ne_zero_of_not_mem_argminOn_convexOn (convexOn_squaredLoss_of_nonneg hf hnn) hβ
    (by have h := hasGradientAt_squaredLoss hgrad; rwa [h.gradient]) hnot

/-- For sign-indefinite convex `fTilde` attaining a nonpositive value on `D`, every `β ∈ D` with
`0 < fTilde β` has nonzero squared-loss gradient. -/
theorem gradient_squaredLoss_ne_zero_of_pos_of_exists_nonpos
    {D : Set (EuclideanSpace ℝ (Fin p))} {fTilde : EuclideanSpace ℝ (Fin p) → ℝ}
    (hf : ConvexOn ℝ D fTilde) (hle : ∃ β₁ ∈ D, fTilde β₁ ≤ 0) {β : EuclideanSpace ℝ (Fin p)}
    (hβ : β ∈ D) (hgrad : HasGradientAt fTilde (gradient fTilde β) β) (hpos : 0 < fTilde β) :
    gradient (squaredLoss fTilde) β ≠ 0 := by
  rw [(hasGradientAt_squaredLoss hgrad).gradient]
  refine smul_ne_zero (by linarith) fun h0 ↦ ?_
  rcases hle with ⟨β₁, hβ₁, hβ₁_le⟩
  have hsupp := inner_gradient_le_sub_of_convexOn hf hβ hgrad β₁ hβ₁
  rw [h0, inner_zero_left] at hsupp; linarith

/-- For convex `fTilde`, every `β ∈ D` with `fTilde β < 0` that is not a minimizer of `fTilde`
on `D` has nonzero squared-loss gradient. -/
theorem gradient_squaredLoss_ne_zero_of_neg_of_not_mem_argminOn
    {D : Set (EuclideanSpace ℝ (Fin p))} {fTilde : EuclideanSpace ℝ (Fin p) → ℝ}
    (hf : ConvexOn ℝ D fTilde) {β : EuclideanSpace ℝ (Fin p)}
    (hβ : β ∈ D) (hgrad : HasGradientAt fTilde (gradient fTilde β) β)
    (hneg : fTilde β < 0) (hnot : β ∉ argminOn D fTilde) :
    gradient (squaredLoss fTilde) β ≠ 0 := by
  rw [(hasGradientAt_squaredLoss hgrad).gradient]
  exact smul_ne_zero (by linarith)
    (gradient_ne_zero_of_not_mem_argminOn_convexOn hf hβ hgrad hnot)

/-- Positive-gradient-energy property: if `P(β ∉ argminOn D Fbar) > 0` and non-minimizers in `D`
have nonzero gradient, then `E[‖∇ Fbar(β)‖²] > 0`. -/
theorem integral_norm_sq_gradient_pos_of_measure_not_mem_argminOn_pos
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {D : Set (EuclideanSpace ℝ (Fin p))} {Fbar : EuclideanSpace ℝ (Fin p) → ℝ}
    {β : Ω → EuclideanSpace ℝ (Fin p)} (hmem : ∀ ω, β ω ∈ D)
    (hnonzero : ∀ u ∈ D, u ∉ argminOn D Fbar → ‖gradient Fbar u‖ ≠ 0)
    (hint : Integrable (fun ω ↦ ‖gradient Fbar (β ω)‖ ^ 2) μ)
    (hpos : 0 < μ {ω | β ω ∉ argminOn D Fbar}) : 0 < ∫ ω, ‖gradient Fbar (β ω)‖ ^ 2 ∂μ := by
  refine lt_of_le_of_ne (integral_nonneg fun _ ↦ sq_nonneg _) fun hzero ↦ ?_
  have hnull : μ {ω | ‖gradient Fbar (β ω)‖ ^ 2 ≠ 0} = 0 :=
    ae_iff.mp ((integral_eq_zero_iff_of_nonneg (fun _ ↦ sq_nonneg _) hint).mp hzero.symm)
  exact hpos.ne' (measure_mono_null (fun ω hω ↦ pow_ne_zero 2 (hnonzero _ (hmem ω) hω)) hnull)

/-! ### 2. Convergence in Probability via the Subsequence Criterion -/

section L2ToMeasure

variable {Ω E : Type*} [MeasurableSpace Ω] [NormedAddCommGroup E] {μ : Measure Ω}

/-- Markov/Chebyshev bound `μ.real {ω | ε ≤ ‖Z ω‖} ≤ (ε ^ 2)⁻¹ * ∫ ‖Z ω‖² ∂μ`. -/
theorem measureReal_ge_le_inv_sq_mul_integral_norm_sq {Z : Ω → E}
    (hInt : Integrable (fun ω ↦ ‖Z ω‖ ^ 2) μ) {ε : ℝ} (hε : 0 < ε) :
    μ.real {ω | ε ≤ ‖Z ω‖} ≤ (ε ^ 2)⁻¹ * ∫ ω, ‖Z ω‖ ^ 2 ∂μ := by
  have hset : {ω | ε ≤ ‖Z ω‖} = {ω | ε ^ 2 ≤ ‖Z ω‖ ^ 2} := by
    ext ω; simp only [Set.mem_ofPred_eq]
    exact ⟨fun h ↦ pow_le_pow_left₀ hε.le h 2, fun h ↦ by
      have hsq := Real.sqrt_le_sqrt h
      rwa [Real.sqrt_sq hε.le, Real.sqrt_sq (norm_nonneg _)] at hsq⟩
  rw [hset]
  have hle := mul_le_mul_of_nonneg_left
    (mul_meas_ge_le_integral_of_nonneg (Eventually.of_forall fun ω ↦ sq_nonneg ‖Z ω‖) hInt (ε ^ 2))
    (inv_nonneg.mpr (sq_pos_of_pos hε).le)
  rwa [← mul_assoc, inv_mul_cancel₀ (sq_pos_of_pos hε).ne', one_mul] at hle

/-- Mean-square convergence to `0` implies tail probabilities vanish for every `ε > 0`. -/
theorem tendsto_measureReal_ge_zero_of_tendsto_integral_norm_sq_zero {Z : ℕ → Ω → E}
    (hInt : ∀ n, Integrable (fun ω ↦ ‖Z n ω‖ ^ 2) μ)
    (hL2 : Tendsto (fun n ↦ ∫ ω, ‖Z n ω‖ ^ 2 ∂μ) atTop (𝓝 0)) {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n ↦ μ.real {ω | ε ≤ ‖Z n ω‖}) atTop (𝓝 0) :=
  tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (by simpa using hL2.const_mul (ε ^ 2)⁻¹) (fun _ ↦ measureReal_nonneg)
    fun n ↦ measureReal_ge_le_inv_sq_mul_integral_norm_sq (hInt n) hε

/-- Mean-square convergence to `0` implies `MeasureTheory.TendstoInMeasure` to `0`. -/
theorem tendstoInMeasure_zero_of_tendsto_integral_norm_sq_zero [IsFiniteMeasure μ]
    {Z : ℕ → Ω → E} (hInt : ∀ n, Integrable (fun ω ↦ ‖Z n ω‖ ^ 2) μ)
    (hL2 : Tendsto (fun n ↦ ∫ ω, ‖Z n ω‖ ^ 2 ∂μ) atTop (𝓝 0)) :
    TendstoInMeasure μ Z atTop (fun _ ↦ 0) :=
  tendstoInMeasure_iff_measureReal_norm.mpr fun ε hε ↦ by
    simpa only [sub_zero] using
      tendsto_measureReal_ge_zero_of_tendsto_integral_norm_sq_zero hInt hL2 hε

end L2ToMeasure

section InfDistCompact

variable {E F : Type*} [MetricSpace E] [SeminormedAddCommGroup F] {D : Set E} {fTilde : E → ℝ}

/-- Compactness-based gradient-to-distance control on compact `D`. -/
theorem exists_infDist_argminOn_lt_of_abs_gradNorm_lt {gradNorm : E → ℝ} (hD : IsCompact D)
    (hgrad_cont : ContinuousOn gradNorm D)
    (hnonzero : ∀ β ∈ D, β ∉ argminOn D fTilde → gradNorm β ≠ 0) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ β ∈ D, |gradNorm β| < δ → Metric.infDist β (argminOn D fTilde) < ε := by
  let K : Set E := {β ∈ D | ε ≤ Metric.infDist β (argminOn D fTilde)}
  have hK_compact : IsCompact K := hD.of_isClosed_subset
    (hD.isClosed.inter (isClosed_le continuous_const (Metric.continuous_infDist_pt _)))
    fun _ h ↦ h.1
  rcases K.eq_empty_or_nonempty with hK_emp | hK_ne
  · refine ⟨1, zero_lt_one, fun β hβ _ ↦ ?_⟩
    by_contra hge; push Not at hge
    have hmem : β ∈ K := ⟨hβ, hge⟩; rw [hK_emp] at hmem; exact hmem
  · obtain ⟨β₀, hβ₀K, hmin⟩ := hK_compact.exists_isMinOn hK_ne
      (continuous_abs.comp_continuousOn (hgrad_cont.mono fun _ h ↦ h.1))
    have hnot : β₀ ∉ argminOn D fTilde := fun hmem ↦ by
      linarith [hβ₀K.2, Metric.infDist_zero_of_mem hmem]
    refine ⟨|gradNorm β₀|, abs_pos.mpr (hnonzero β₀ hβ₀K.1 hnot), fun β hβ hlt ↦ ?_⟩
    by_contra hge; push Not at hge; exact hlt.not_ge (isMinOn_iff.mp hmin β ⟨hβ, hge⟩)

/-- Vector-gradient version of `exists_infDist_argminOn_lt_of_abs_gradNorm_lt`. -/
theorem exists_infDist_argminOn_lt_of_gradNorm_lt {grad : E → F} (hD : IsCompact D)
    (hgrad_cont : ContinuousOn grad D)
    (hnonzero : ∀ β ∈ D, β ∉ argminOn D fTilde → ‖grad β‖ ≠ 0) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ β ∈ D, ‖grad β‖ < δ → Metric.infDist β (argminOn D fTilde) < ε := by
  obtain ⟨δ, hδ, h⟩ := exists_infDist_argminOn_lt_of_abs_gradNorm_lt hD hgrad_cont.norm hnonzero hε
  exact ⟨δ, hδ, fun β hβ hlt ↦ h β hβ (by rwa [abs_of_nonneg (norm_nonneg _)])⟩

/-- Deterministic convergence `Metric.infDist (β n) (argminOn D fTilde) → 0` from
`gradNorm (β n) → 0`. -/
theorem tendsto_infDist_argminOn_zero_of_tendsto_gradNorm_zero {gradNorm : E → ℝ} {β : ℕ → E}
    (hD : IsCompact D) (hgrad_cont : ContinuousOn gradNorm D)
    (hnonzero : ∀ u ∈ D, u ∉ argminOn D fTilde → gradNorm u ≠ 0)
    (hβ_mem : ∀ n, β n ∈ D) (hlim : Tendsto (fun n ↦ gradNorm (β n)) atTop (𝓝 0)) :
    Tendsto (fun n ↦ Metric.infDist (β n) (argminOn D fTilde)) atTop (𝓝 0) := by
  rw [Metric.tendsto_atTop]; intro ε hε
  obtain ⟨δ, hδ, hδ_imp⟩ := exists_infDist_argminOn_lt_of_abs_gradNorm_lt hD hgrad_cont hnonzero hε
  rcases Metric.tendsto_atTop.mp hlim δ hδ with ⟨N, hN⟩
  refine ⟨N, fun n hn ↦ ?_⟩
  rw [Real.dist_eq, sub_zero, abs_of_nonneg Metric.infDist_nonneg]
  exact hδ_imp (β n) (hβ_mem n) (by simpa [Real.dist_eq] using hN n hn)

/-- Deterministic vector-gradient version of
`tendsto_infDist_argminOn_zero_of_tendsto_gradNorm_zero`. -/
theorem tendsto_infDist_argminOn_zero_of_tendsto_grad_zero {grad : E → F} {β : ℕ → E}
    (hD : IsCompact D) (hgrad_cont : ContinuousOn grad D)
    (hnonzero : ∀ u ∈ D, u ∉ argminOn D fTilde → ‖grad u‖ ≠ 0)
    (hβ_mem : ∀ n, β n ∈ D) (hlim : Tendsto (fun n ↦ grad (β n)) atTop (𝓝 0)) :
    Tendsto (fun n ↦ Metric.infDist (β n) (argminOn D fTilde)) atTop (𝓝 0) :=
  tendsto_infDist_argminOn_zero_of_tendsto_gradNorm_zero hD hgrad_cont.norm hnonzero hβ_mem
    (by simpa using hlim.norm)

end InfDistCompact

private lemma aestronglyMeasurable_comp_of_continuousOn
    {Ω E F : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [TopologicalSpace E] [MeasurableSpace E] [OpensMeasurableSpace E]
    [PseudoMetricSpace F] [MeasurableSpace F] [BorelSpace F] [SecondCountableTopology F]
    {S : Set E} (f : E → F) {g : Ω → E}
    (hf : ContinuousOn f S) (hg_aem : AEMeasurable g μ) (hg_mem : ∀ ω, g ω ∈ S) :
    AEStronglyMeasurable (fun ω ↦ f (g ω)) μ :=
  ((continuousOn_iff_continuous_domRestrict.mp hf).measurable.comp_aemeasurable
    (hg_aem.subtype_mk (hfs := hg_mem))).aestronglyMeasurable

section FixedObjInProb

variable {Ω E F : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
  [MetricSpace E] [MeasurableSpace E] [OpensMeasurableSpace E]
  [NormedAddCommGroup F] [MeasurableSpace F] [BorelSpace F] [SecondCountableTopology F]
  {D : Set E} {fTilde : E → ℝ} {grad : E → F} {β : ℕ → Ω → E}
  (hD : IsCompact D) (hgrad_cont : ContinuousOn grad D)
  (hnonzero : ∀ u ∈ D, u ∉ argminOn D fTilde → ‖grad u‖ ≠ 0)
  (hβ_mem : ∀ n ω, β n ω ∈ D) (hβ_aem : ∀ n, AEMeasurable (β n) μ)

include hD hgrad_cont hnonzero hβ_mem hβ_aem

/-- Fixed-objective convergence in measure via the Urysohn subsequence criterion:
`grad (β n) → 0` in measure implies `Metric.infDist (β n) (argminOn D fTilde) → 0` in measure. -/
theorem tendstoInMeasure_infDist_argminOn_zero_of_tendstoInMeasure_grad
    (hgrad_lim : TendstoInMeasure μ (fun n ω ↦ grad (β n ω)) atTop (fun _ ↦ 0)) :
    TendstoInMeasure μ (fun n ω ↦ Metric.infDist (β n ω) (argminOn D fTilde)) atTop
      (fun _ ↦ 0) := by
  have hdist_aesm : ∀ n, AEStronglyMeasurable (fun ω ↦ Metric.infDist (β n ω) (argminOn D fTilde))
      μ := fun n ↦ ((Metric.continuous_infDist_pt _).measurable.comp_aemeasurable
        (hβ_aem n)).aestronglyMeasurable
  have hg_aesm : ∀ n, AEStronglyMeasurable (fun ω ↦ grad (β n ω)) μ := fun n ↦
    aestronglyMeasurable_comp_of_continuousOn grad hgrad_cont (hβ_aem n) (hβ_mem n)
  rw [MeasureTheory.exists_seq_tendstoInMeasure_atTop_iff hdist_aesm]
  intro ns hns
  obtain ⟨ms, hms, h_ae⟩ :=
    (MeasureTheory.exists_seq_tendstoInMeasure_atTop_iff hg_aesm).mp hgrad_lim ns hns
  refine ⟨ms, hms, ?_⟩
  filter_upwards [h_ae] with ω hω
  exact tendsto_infDist_argminOn_zero_of_tendsto_grad_zero hD hgrad_cont hnonzero
    (fun k ↦ hβ_mem _ ω) hω

/-- `L²`-gradient vanishing implies `Metric.infDist (β n) (argminOn D fTilde) → 0` in measure. -/
theorem tendstoInMeasure_infDist_argminOn_zero_of_L2
    (hInt : ∀ n, Integrable (fun ω ↦ ‖grad (β n ω)‖ ^ 2) μ)
    (hL2 : Tendsto (fun n ↦ ∫ ω, ‖grad (β n ω)‖ ^ 2 ∂μ) atTop (𝓝 0)) :
    TendstoInMeasure μ (fun n ω ↦ Metric.infDist (β n ω) (argminOn D fTilde)) atTop
      (fun _ ↦ 0) :=
  tendstoInMeasure_infDist_argminOn_zero_of_tendstoInMeasure_grad hD hgrad_cont hnonzero hβ_mem
    hβ_aem (tendstoInMeasure_zero_of_tendsto_integral_norm_sq_zero hInt hL2)

/-- Real-measure tail form of `tendstoInMeasure_infDist_argminOn_zero_of_L2`. -/
theorem tendsto_measureReal_infDist_argminOn_zero_of_L2
    (hInt : ∀ n, Integrable (fun ω ↦ ‖grad (β n ω)‖ ^ 2) μ)
    (hL2 : Tendsto (fun n ↦ ∫ ω, ‖grad (β n ω)‖ ^ 2 ∂μ) atTop (𝓝 0)) {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n ↦ μ.real {ω | ε ≤ Metric.infDist (β n ω) (argminOn D fTilde)}) atTop (𝓝 0) := by
  simpa only [sub_zero, Real.norm_of_nonneg Metric.infDist_nonneg] using
    (tendstoInMeasure_iff_measureReal_norm.mp
      (tendstoInMeasure_infDist_argminOn_zero_of_L2 hD hgrad_cont hnonzero hβ_mem hβ_aem hInt hL2))
      ε hε

end FixedObjInProb

private lemma continuousOn_unique_argmin_selector
    {D : Set (EuclideanSpace ℝ (Fin p))} {K_X : Set (EuclideanSpace ℝ (Fin d))}
    {fTilde : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin d) → ℝ}
    {βStar : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin p)}
    (hD : IsCompact D) (hf_cont : ContinuousOn (Function.uncurry fTilde) (D ×ˢ K_X))
    (hsub : ∀ x ∈ K_X, (argminOn D (fun u ↦ fTilde u x)).Subsingleton)
    (hβStar_mem : ∀ x ∈ K_X, βStar x ∈ argminOn D (fun u ↦ fTilde u x)) :
    ContinuousOn βStar K_X := by
  rw [continuousOn_iff_continuous_domRestrict, continuous_iff_seqContinuous]
  intro x x₀ hx_lim
  by_contra hnot; rw [Metric.tendsto_atTop] at hnot; push Not at hnot
  rcases hnot with ⟨ε, hε, hbad⟩
  let φ : ℕ → ℕ := Nat.rec (Classical.choose (hbad 0))
    (fun _ prev ↦ Classical.choose (hbad (prev + 1)))
  have hφ_strict : StrictMono φ := strictMono_nat_of_lt_succ fun k ↦
    Nat.lt_of_succ_le (Classical.choose_spec (hbad (φ k + 1))).1
  have hφ_far : ∀ k, ε ≤ dist (βStar (x (φ k)).1) (βStar x₀.1) := fun k ↦ by
    cases k with
    | zero => exact (Classical.choose_spec (hbad 0)).2
    | succ k => exact (Classical.choose_spec (hbad (φ k + 1))).2
  obtain ⟨b, hbD, ψ, hψ_strict, hb_lim⟩ :=
    hD.tendsto_subseq (fun k ↦ (mem_argminOn_iff.mp (hβStar_mem (x (φ k)).1 (x (φ k)).2)).1)
  have hx_sub : Tendsto (fun k ↦ (x (φ (ψ k))).1) atTop (𝓝 x₀.1) :=
    (continuous_subtype_val.tendsto x₀).comp (hx_lim.comp (hφ_strict.comp hψ_strict).tendsto_atTop)
  have hb_argmin : b ∈ argminOn D (fun u ↦ fTilde u x₀.1) :=
    mem_argminOn_iff.mpr ⟨hbD, fun y hy ↦ by
      have hlhs : Tendsto (fun k ↦ fTilde (βStar (x (φ (ψ k))).1) (x (φ (ψ k))).1)
          atTop (𝓝 (fTilde b x₀.1)) :=
        (hf_cont (b, x₀.1) ⟨hbD, x₀.2⟩).tendsto.comp <| tendsto_nhdsWithin_iff.mpr
          ⟨hb_lim.prodMk_nhds hx_sub, Eventually.of_forall fun k ↦
            ⟨(mem_argminOn_iff.mp (hβStar_mem _ (x (φ (ψ k))).2)).1, (x (φ (ψ k))).2⟩⟩
      have hrhs : Tendsto (fun k ↦ fTilde y (x (φ (ψ k))).1) atTop (𝓝 (fTilde y x₀.1)) :=
        (hf_cont (y, x₀.1) ⟨hy, x₀.2⟩).tendsto.comp <| tendsto_nhdsWithin_iff.mpr
          ⟨tendsto_const_nhds.prodMk_nhds hx_sub, Eventually.of_forall fun k ↦ ⟨hy, (x _).2⟩⟩
      exact le_of_tendsto_of_tendsto hlhs hrhs (Eventually.of_forall fun k ↦
        (mem_argminOn_iff.mp (hβStar_mem _ (x (φ (ψ k))).2)).2 y hy)⟩
  rw [hsub x₀.1 x₀.2 hb_argmin (hβStar_mem x₀.1 x₀.2)] at hb_lim
  rcases Metric.tendsto_atTop.mp hb_lim ε hε with ⟨K, hK⟩
  exact (hK K le_rfl).not_ge (hφ_far (ψ K))

private lemma tendstoInMeasure_random_of_unif
    {Ω E₁ E₂ F : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
    [MetricSpace E₁] [MeasurableSpace E₁] [MetricSpace E₂] [MeasurableSpace E₂]
    [OpensMeasurableSpace (E₁ × E₂)]
    [NormedAddCommGroup F] [MeasurableSpace F] [BorelSpace F] [SecondCountableTopology F]
    {D : Set E₁} {K_X : Set E₂} {Φ : E₁ → E₂ → ℝ} {grad : E₁ → E₂ → F}
    {β : ℕ → Ω → E₁} {X : ℕ → Ω → E₂}
    (hΦ_nn : ∀ u x, 0 ≤ Φ u x) (hgrad_cont : ContinuousOn (Function.uncurry grad) (D ×ˢ K_X))
    (hΦ_cont : ContinuousOn (Function.uncurry Φ) (D ×ˢ K_X))
    (hunif : ∀ ε > 0, ∃ δ > 0, ∀ x ∈ K_X, ∀ u ∈ D, ‖grad u x‖ < δ → Φ u x < ε)
    (hβ_mem : ∀ n ω, β n ω ∈ D) (hX_mem : ∀ n ω, X (n + 1) ω ∈ K_X)
    (hβ_aem : ∀ n, AEMeasurable (β n) μ) (hX_aem : ∀ n, AEMeasurable (X (n + 1)) μ)
    (hgrad_lim : TendstoInMeasure μ (fun n ω ↦ grad (β n ω) (X (n + 1) ω)) atTop (fun _ ↦ 0)) :
    TendstoInMeasure μ (fun n ω ↦ Φ (β n ω) (X (n + 1) ω)) atTop (fun _ ↦ 0) := by
  have hΦ_aesm : ∀ n, AEStronglyMeasurable (fun ω ↦ Φ (β n ω) (X (n + 1) ω)) μ := fun n ↦
    aestronglyMeasurable_comp_of_continuousOn (Function.uncurry Φ) hΦ_cont
      ((hβ_aem n).prodMk (hX_aem n)) fun ω ↦ ⟨hβ_mem n ω, hX_mem n ω⟩
  have hg_aesm : ∀ n, AEStronglyMeasurable (fun ω ↦ grad (β n ω) (X (n + 1) ω)) μ := fun n ↦
    aestronglyMeasurable_comp_of_continuousOn (Function.uncurry grad) hgrad_cont
      ((hβ_aem n).prodMk (hX_aem n)) fun ω ↦ ⟨hβ_mem n ω, hX_mem n ω⟩
  rw [MeasureTheory.exists_seq_tendstoInMeasure_atTop_iff hΦ_aesm]
  intro ns hns
  obtain ⟨ms, hms, h_ae⟩ :=
    (MeasureTheory.exists_seq_tendstoInMeasure_atTop_iff hg_aesm).mp hgrad_lim ns hns
  refine ⟨ms, hms, ?_⟩
  filter_upwards [h_ae] with ω hω
  rw [Metric.tendsto_atTop]; intro ε hε
  obtain ⟨δ, hδ, hδ_imp⟩ := hunif ε hε
  rcases Metric.tendsto_atTop.mp hω δ hδ with ⟨K, hK⟩
  refine ⟨K, fun k hk ↦ ?_⟩
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (hΦ_nn _ _)]
  exact hδ_imp _ (hX_mem _ ω) _ (hβ_mem _ ω) (by simpa [dist_zero_right] using hK k hk)

section RandomInputInProb

variable {D : Set (EuclideanSpace ℝ (Fin p))} {K_X : Set (EuclideanSpace ℝ (Fin d))}
  {fTilde : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin d) → ℝ}
  {grad : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin p)}
  (hD : IsCompact D) (hD_ne : D.Nonempty) (hKX : IsCompact K_X)
  (hf_cont : ContinuousOn (Function.uncurry fTilde) (D ×ˢ K_X))
  (hgrad_cont : ContinuousOn (Function.uncurry grad) (D ×ˢ K_X))
  (hnonzero : ∀ x ∈ K_X, ∀ β ∈ D, β ∉ argminOn D (fun u ↦ fTilde u x) → ‖grad β x‖ ≠ 0)
  (hsub : ∀ x ∈ K_X, (argminOn D (fun u ↦ fTilde u x)).Subsingleton)

include hD hD_ne hKX hf_cont hgrad_cont hnonzero hsub

/-- Uniform gradient-to-distance control and joint continuity of the distance to `argminOn` across
compact input domains `K_X` when each input `x ∈ K_X` has a unique minimizer on `D`. -/
theorem exists_uniform_infDist_argminOn_lt_of_subsingleton :
    (∀ ε > 0, ∃ δ > 0, ∀ x ∈ K_X, ∀ β ∈ D,
      ‖grad β x‖ < δ → Metric.infDist β (argminOn D (fun u ↦ fTilde u x)) < ε) ∧
      ContinuousOn (fun q : EuclideanSpace ℝ (Fin p) × EuclideanSpace ℝ (Fin d) ↦
        Metric.infDist q.1 (argminOn D (fun u ↦ fTilde u q.2))) (D ×ˢ K_X) := by
  classical
  have hex_min : ∀ x ∈ K_X, (argminOn D (fun u ↦ fTilde u x)).Nonempty := fun x hx ↦
    nonempty_argminOn_of_isCompact hD hD_ne
      (hf_cont.comp (continuousOn_id.prodMk continuousOn_const) fun u hu ↦ ⟨hu, hx⟩)
  let βStar : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin p) :=
    fun x ↦ if hx : x ∈ K_X then (hex_min x hx).some else hD_ne.some
  have hβStar_mem : ∀ x ∈ K_X, βStar x ∈ argminOn D (fun u ↦ fTilde u x) := fun x hx ↦ by
    dsimp only [βStar]; split_ifs; exact (hex_min x hx).some_mem
  have hβStar_cont : ContinuousOn βStar K_X :=
    continuousOn_unique_argmin_selector hD hf_cont hsub hβStar_mem
  have hcont_snd : ContinuousOn
      (fun q : EuclideanSpace ℝ (Fin p) × EuclideanSpace ℝ (Fin d) ↦ βStar q.2) (D ×ˢ K_X) :=
    hβStar_cont.comp continuousOn_snd fun _ hq ↦ hq.2
  have hdist_cont : ContinuousOn
      (fun q : EuclideanSpace ℝ (Fin p) × EuclideanSpace ℝ (Fin d) ↦
        Metric.infDist q.1 (argminOn D (fun u ↦ fTilde u q.2))) (D ×ˢ K_X) :=
    (continuous_dist.comp_continuousOn (continuousOn_fst.prodMk hcont_snd)).congr fun q hq ↦ by
      dsimp only [Function.comp_def]
      rw [(hsub q.2 hq.2).eq_singleton_of_mem (hβStar_mem q.2 hq.2), Metric.infDist_singleton]
  refine ⟨fun ε hε ↦ ?_, hdist_cont⟩
  let S : Set (EuclideanSpace ℝ (Fin p) × EuclideanSpace ℝ (Fin d)) :=
    {q ∈ D ×ˢ K_X | ε ≤ Metric.infDist q.1 (argminOn D (fun u ↦ fTilde u q.2))}
  have hS_compact : IsCompact S := (hD.prod hKX).of_isClosed_subset
    (hdist_cont.preimage_isClosed_of_isClosed (hD.prod hKX).isClosed isClosed_Ici) fun _ h ↦ h.1
  rcases S.eq_empty_or_nonempty with hS_emp | hS_ne
  · refine ⟨1, zero_lt_one, fun x hx β hβ _ ↦ ?_⟩
    by_contra hge; push Not at hge
    have hmem : (β, x) ∈ S := ⟨⟨hβ, hx⟩, hge⟩; rw [hS_emp] at hmem; exact hmem
  · obtain ⟨⟨β₀, x₀⟩, hq₀S, hmin⟩ := hS_compact.exists_isMinOn hS_ne
      (hgrad_cont.norm.mono fun _ h ↦ h.1)
    have hnot : β₀ ∉ argminOn D (fun u ↦ fTilde u x₀) := fun hmem ↦ by
      linarith [hq₀S.2, Metric.infDist_zero_of_mem hmem]
    refine ⟨‖grad β₀ x₀‖, norm_pos_iff.mpr (norm_ne_zero_iff.mp
      (hnonzero x₀ hq₀S.1.2 β₀ hq₀S.1.1 hnot)), fun x hx β hβ hlt ↦ ?_⟩
    by_contra hge; push Not at hge
    exact hlt.not_ge (isMinOn_iff.mp hmin (β, x) ⟨⟨hβ, hx⟩, hge⟩)

/-- Random-input convergence in measure via the Urysohn subsequence criterion: convergence in
measure of `grad (β n ω) (X (n + 1) ω)` to `0` on compact `D ×ˢ K_X` with unique minimizers
implies `Metric.infDist (β n ω) (argminOn D (fTilde · (X (n + 1) ω))) → 0` in measure. -/
theorem tendstoInMeasure_infDist_argminOn_randomInput_zero
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
    {β : ℕ → Ω → EuclideanSpace ℝ (Fin p)} {X : ℕ → Ω → EuclideanSpace ℝ (Fin d)}
    (hβ_mem : ∀ n ω, β n ω ∈ D) (hX_mem : ∀ n ω, X (n + 1) ω ∈ K_X)
    (hβ_aem : ∀ n, AEMeasurable (β n) μ) (hX_aem : ∀ n, AEMeasurable (X (n + 1)) μ)
    (hgrad_lim : TendstoInMeasure μ (fun n ω ↦ grad (β n ω) (X (n + 1) ω)) atTop (fun _ ↦ 0)) :
    TendstoInMeasure μ
      (fun n ω ↦ Metric.infDist (β n ω) (argminOn D (fun u ↦ fTilde u (X (n + 1) ω))))
      atTop (fun _ ↦ 0) := by
  obtain ⟨hunif, hdist_cont⟩ := exists_uniform_infDist_argminOn_lt_of_subsingleton
    hD hD_ne hKX hf_cont hgrad_cont hnonzero hsub
  exact tendstoInMeasure_random_of_unif
    (Φ := fun u x ↦ Metric.infDist u (argminOn D (fun v ↦ fTilde v x)))
    (fun _ _ ↦ Metric.infDist_nonneg) hgrad_cont hdist_cont hunif
    hβ_mem hX_mem hβ_aem hX_aem hgrad_lim

end RandomInputInProb

/-- Strictly convex corollary of `tendstoInMeasure_infDist_argminOn_randomInput_zero`:
strict convexity of `u ↦ fTilde u x` on `D` for each `x ∈ K_X` guarantees unique minimizers and
hence convergence in measure of `Metric.infDist (β n ω) (argminOn D (fTilde · (X (n + 1) ω)))`
to `0`. -/
theorem tendstoInMeasure_infDist_argminOn_randomInput_zero_of_strictConvexOn
    {D : Set (EuclideanSpace ℝ (Fin p))} {K_X : Set (EuclideanSpace ℝ (Fin d))}
    {fTilde : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin d) → ℝ}
    {grad : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin p)}
    (hD : IsCompact D) (hD_ne : D.Nonempty) (hKX : IsCompact K_X)
    (hf_cont : ContinuousOn (Function.uncurry fTilde) (D ×ˢ K_X))
    (hgrad_cont : ContinuousOn (Function.uncurry grad) (D ×ˢ K_X))
    (hnonzero : ∀ x ∈ K_X, ∀ β ∈ D, β ∉ argminOn D (fun u ↦ fTilde u x) → ‖grad β x‖ ≠ 0)
    (hf_strict : ∀ x ∈ K_X, StrictConvexOn ℝ D (fun u ↦ fTilde u x))
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
    {β : ℕ → Ω → EuclideanSpace ℝ (Fin p)} {X : ℕ → Ω → EuclideanSpace ℝ (Fin d)}
    (hβ_mem : ∀ n ω, β n ω ∈ D) (hX_mem : ∀ n ω, X (n + 1) ω ∈ K_X)
    (hβ_aem : ∀ n, AEMeasurable (β n) μ) (hX_aem : ∀ n, AEMeasurable (X (n + 1)) μ)
    (hgrad_lim : TendstoInMeasure μ (fun n ω ↦ grad (β n ω) (X (n + 1) ω)) atTop (fun _ ↦ 0)) :
    TendstoInMeasure μ
      (fun n ω ↦ Metric.infDist (β n ω) (argminOn D (fun u ↦ fTilde u (X (n + 1) ω))))
      atTop (fun _ ↦ 0) := by
  have hsub : ∀ x ∈ K_X, (argminOn D (fun u ↦ fTilde u x)).Subsingleton := fun x hx u hu v hv ↦ by
    by_contra hne
    rw [mem_argminOn_iff] at hu hv
    have hmid : (1 / 2 : ℝ) • u + (1 / 2 : ℝ) • v ∈ D :=
      (hf_strict x hx).1 hu.1 hv.1 (by norm_num) (by norm_num) (by norm_num)
    have hlt := (hf_strict x hx).2 hu.1 hv.1 hne (by norm_num : (0 : ℝ) < 1 / 2)
      (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (1 / 2 : ℝ) + 1 / 2 = 1)
    have h1 := hu.2 _ hmid
    have h2 := hv.2 _ hmid
    simp only [smul_eq_mul] at hlt
    linarith
  exact tendstoInMeasure_infDist_argminOn_randomInput_zero hD hD_ne hKX hf_cont hgrad_cont
    hnonzero hsub hβ_mem hX_mem hβ_aem hX_aem hgrad_lim

end Papers.arxiv_2507_01044
