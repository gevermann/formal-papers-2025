module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Eloi Tanguy, "Explicit Universal and
   Approximate-Universal Kernels on Compact Metric Spaces", arXiv:2506.03661,
   https://arxiv.org/abs/2506.03661. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Papers.arxiv_2506_03661.KernelFoundations
public import Papers.arxiv_2506_03661.MetricEmbeddings
public import TauCeti.MeasureTheory.Measure.ProbabilityMeasure.Convex

import Mathlib.Topology.ContinuousMap.StoneWeierstrass
import TauCeti.MeasureTheory.Integral.ContinuousMap

/-!
# Explicit Universal Kernels on Compact Metric Spaces and Energy Strict Convexity

This module formalizes under standard Lean axioms the construction of explicit universal
continuous kernels on compact metric spaces via distance-sequence embeddings into $\ell^2$, their
specializations to Taylor, radial, and Gaussian (RBF) kernels, and the weak continuity and strict
convexity of the squared kernel mean embedding energy functional on probability measures.

## Main declarations

* `Papers.arxiv_2506_03661.universalMetricKernel`,
  `Papers.arxiv_2506_03661.isUniversalContinuousKernel_universalMetricKernel`: pullback of a
  universal continuous kernel on a compact subset $W \subseteq \ell^2$ containing
  $\varphi(\mathcal{X})$ along the distance-sequence embedding $\varphi : \mathcal{X} \to \ell^2$
  (Theorem 6).
* `Papers.arxiv_2506_03661.setRadius_range_ell2Embed_le_diam`: set-radius bound
  $R_{\varphi(\mathcal{X})} \le \mathrm{diam}(\mathcal{X})$ on the embedded image in $\ell^2$.
* `Papers.arxiv_2506_03661.universalTaylorKernel`,
  `Papers.arxiv_2506_03661.isUniversalContinuousKernel_universalTaylorKernel`,
  `Papers.arxiv_2506_03661.universalRadialKernel`,
  `Papers.arxiv_2506_03661.isUniversalContinuousKernel_universalRadialKernel`,
  `Papers.arxiv_2506_03661.universalGaussianKernel`,
  `Papers.arxiv_2506_03661.isUniversalContinuousKernel_universalGaussianKernel`: explicit
  universal Taylor, radial, and Gaussian (RBF) kernels on compact metric spaces.
* `Papers.arxiv_2506_03661.kernelMeanEmbedding_probabilityMeasure_injective`: characteristic
  injectivity of the kernel mean embedding on `ProbabilityMeasure X` for universal continuous
  kernels on compact metric Borel spaces.
* `Papers.arxiv_2506_03661.kernelMeanEmbeddingEnergy`,
  `Papers.arxiv_2506_03661.kernelMeanEmbeddingEnergy_eq_double_integral`,
  `Papers.arxiv_2506_03661.continuous_kernelMeanEmbeddingEnergy`,
  `Papers.arxiv_2506_03661.strictConvex_kernelMeanEmbeddingEnergy`: double-integral identity,
  weak continuity, and strict convexity of $F(\mu) = \|M(\mu)\|_H^2$ on `ProbabilityMeasure X`.
* `Papers.arxiv_2506_03661.unitIntervalGaussianEnergyStrictConvexWitness`: intended-domain
  non-vacuity instantiation on $[0, 1]$ with $q = 2$, $\sigma = 1$, and Dirac endpoints.

## Source correspondence

* `sections/univ_kernel.tex`, Section 2.3 (`thm:univ_kernel_X` and Taylor/radial specializations):
  `universalMetricKernel`, `isUniversalContinuousKernel_universalMetricKernel`,
  `setRadius_range_ell2Embed_le_diam`, `universalTaylorKernel`,
  `isUniversalContinuousKernel_universalTaylorKernel`, `universalRadialKernel`,
  `isUniversalContinuousKernel_universalRadialKernel`, `universalGaussianKernel`,
  `isUniversalContinuousKernel_universalGaussianKernel`.
* `sections/univ_kernel.tex`, Section 2.3 (`A strictly convex functional on \mathcal{P}(\X)`):
  `kernelMeanEmbedding_probabilityMeasure_injective`, `kernelMeanEmbeddingEnergy`,
  `kernelMeanEmbeddingEnergy_eq_double_integral`, `continuous_kernelMeanEmbeddingEnergy`,
  `strictConvex_kernelMeanEmbeddingEnergy`.

## Formalization Notes

None.
-/

public section

open MeasureTheory Set Filter Function
open scoped InnerProductSpace Topology NNReal ENNReal

namespace Papers.arxiv_2506_03661

/-! ### 1. Explicit Universal Kernels on Compact Metric Spaces (Theorem 6) -/

/-- Explicit kernel on a compact metric space `X`, constructed by pulling back a kernel `kW` on
a subset `W ⊆ ℓ²` containing `Set.range (ell2Embed xSeq hq)` along `ell2Embed xSeq hq`. -/
noncomputable def universalMetricKernel {X : Type*} [MetricSpace X] [CompactSpace X]
    (xSeq : ℕ → X) {q : ℝ} (hq : 1 < q)
    (W : Set (lp (fun _ : ℕ ↦ ℝ) 2)) (hsub : Set.range (ell2Embed xSeq hq) ⊆ W)
    (kW : W → W → ℝ) (x y : X) : ℝ :=
  kW ⟨ell2Embed xSeq hq x, hsub ⟨x, rfl⟩⟩ ⟨ell2Embed xSeq hq y, hsub ⟨y, rfl⟩⟩

/-- Unfolding formula for `universalMetricKernel`. -/
theorem universalMetricKernel_def {X : Type*} [MetricSpace X] [CompactSpace X]
    (xSeq : ℕ → X) {q : ℝ} (hq : 1 < q)
    (W : Set (lp (fun _ : ℕ ↦ ℝ) 2)) (hsub : Set.range (ell2Embed xSeq hq) ⊆ W)
    (kW : W → W → ℝ) :
    universalMetricKernel xSeq hq W hsub kW =
      fun x y : X ↦
        kW ⟨ell2Embed xSeq hq x, hsub ⟨x, rfl⟩⟩ ⟨ell2Embed xSeq hq y, hsub ⟨y, rfl⟩⟩ := by
  rfl

/-- Evaluation formula for `universalMetricKernel`. -/
@[simp, grind =]
theorem universalMetricKernel_apply {X : Type*} [MetricSpace X] [CompactSpace X]
    (xSeq : ℕ → X) {q : ℝ} (hq : 1 < q)
    (W : Set (lp (fun _ : ℕ ↦ ℝ) 2)) (hsub : Set.range (ell2Embed xSeq hq) ⊆ W)
    (kW : W → W → ℝ) (x y : X) :
    universalMetricKernel xSeq hq W hsub kW x y =
      kW ⟨ell2Embed xSeq hq x, hsub ⟨x, rfl⟩⟩ ⟨ell2Embed xSeq hq y, hsub ⟨y, rfl⟩⟩ := by
  rfl

/-- **Universality of `universalMetricKernel`** (Theorem 6): if `xSeq` is a countable metric basis
of a compact metric space `X`, `q > 1`, `W ⊆ ℓ²` is a compact subset containing the range of
`ell2Embed xSeq hq`, and `kW` is a universal continuous kernel on `W`, then
`universalMetricKernel xSeq hq W hsub kW` is a universal continuous kernel on `X`. -/
theorem isUniversalContinuousKernel_universalMetricKernel
    {X : Type*} [MetricSpace X] [CompactSpace X]
    {xSeq : ℕ → X} (hb : IsMetricBasis xSeq) {q : ℝ} (hq : 1 < q)
    {W : Set (lp (fun _ : ℕ ↦ ℝ) 2)} (hW : IsCompact W)
    (hsub : Set.range (ell2Embed xSeq hq) ⊆ W)
    {kW : W → W → ℝ} (hkW : IsUniversalContinuousKernel kW) :
    IsUniversalContinuousKernel (universalMetricKernel xSeq hq W hsub kW) := by
  have : CompactSpace W := isCompact_iff_compactSpace.mp hW
  let φW : X → W := fun x ↦ ⟨ell2Embed xSeq hq x, hsub ⟨x, rfl⟩⟩
  have hφW_cont : Continuous φW := (continuous_ell2Embed xSeq hq).subtype_mk _
  have hφW_inj : Function.Injective φW := fun x y hxy ↦
    injective_ell2Embed hb hq (congrArg Subtype.val hxy)
  let V : Set W := Set.range φW
  have hV_comp : IsCompact V := isCompact_range hφW_cont
  have : CompactSpace V := isCompact_iff_compactSpace.mp hV_comp
  have hkV : IsUniversalContinuousKernel (fun u v : V ↦ kW u v) := hkW.restrict hV_comp
  let φ : X ≃ₜ V := (hφW_cont.isClosedEmbedding hφW_inj).isEmbedding.toHomeomorph
  have heq : (fun x x' : X ↦ (fun u v : V ↦ kW u v) (φ x) (φ x')) =
      universalMetricKernel xSeq hq W hsub kW := by
    ext x x'; rfl
  rw [← heq]
  exact isUniversalContinuousKernel_comp_homeomorph φ hkV

/-- The set radius of `Set.range (ell2Embed xSeq hq)` in `ℓ²` is at most `diam(X)`. -/
theorem setRadius_range_ell2Embed_le_diam {X : Type*} [MetricSpace X] [CompactSpace X]
    (xSeq : ℕ → X) {q : ℝ} (hq : 1 < q) :
    setRadius (Set.range (ell2Embed xSeq hq)) ≤ Metric.diam (Set.univ : Set X) := by
  rw [setRadius_def]
  rcases isEmpty_or_nonempty X with hEmpty | hNe
  · have hemp :
        ((fun w : lp (fun _ : ℕ ↦ ℝ) 2 ↦ ‖w‖) '' Set.range (ell2Embed xSeq hq)) = ∅ := by
      ext r; simp
    rw [hemp, Real.sSup_empty]
    exact Metric.diam_nonneg
  · refine csSup_le ?_ ?_
    · obtain ⟨x₀⟩ := hNe
      exact ⟨‖ell2Embed xSeq hq x₀‖, ell2Embed xSeq hq x₀, ⟨x₀, rfl⟩, rfl⟩
    · rintro _ ⟨_, ⟨x, rfl⟩, rfl⟩
      exact norm_ell2Embed_le_diam xSeq hq x

/-- Explicit Taylor kernel on a compact metric space `X` induced by a sequence `xSeq`, decay rate
`q > 1`, and Taylor coefficients `a : ℕ → ℝ`. -/
noncomputable def universalTaylorKernel {X : Type*} [MetricSpace X] [CompactSpace X]
    (xSeq : ℕ → X) {q : ℝ} (hq : 1 < q) (a : ℕ → ℝ) (x y : X) : ℝ :=
  universalMetricKernel xSeq hq (Set.range (ell2Embed xSeq hq)) Subset.rfl
    (taylorKernel (Set.range (ell2Embed xSeq hq)) a) x y

/-- Unfolding formula for `universalTaylorKernel`. -/
theorem universalTaylorKernel_def {X : Type*} [MetricSpace X] [CompactSpace X]
    (xSeq : ℕ → X) {q : ℝ} (hq : 1 < q) (a : ℕ → ℝ) :
    universalTaylorKernel xSeq hq a =
      universalMetricKernel xSeq hq (Set.range (ell2Embed xSeq hq)) Subset.rfl
        (taylorKernel (Set.range (ell2Embed xSeq hq)) a) := by
  rfl

/-- Evaluation formula for `universalTaylorKernel`. -/
@[simp, grind =]
theorem universalTaylorKernel_apply {X : Type*} [MetricSpace X] [CompactSpace X]
    (xSeq : ℕ → X) {q : ℝ} (hq : 1 < q) (a : ℕ → ℝ) (x y : X) :
    universalTaylorKernel xSeq hq a x y =
      ∑' n : ℕ, a n * ⟪ell2Embed xSeq hq x, ell2Embed xSeq hq y⟫_ℝ ^ n := by
  rw [universalTaylorKernel, universalMetricKernel_apply, taylorKernel_apply]

/-- **Universality of `universalTaylorKernel`**: if `xSeq` is a countable metric basis of a
compact metric space `X`, `q > 1`, `a n > 0` for all `n`, and `∑' n, a n * (diam(X) ^ 2) ^ n`
converges, then `universalTaylorKernel xSeq hq a` is a universal continuous kernel on `X`. -/
theorem isUniversalContinuousKernel_universalTaylorKernel
    {X : Type*} [MetricSpace X] [CompactSpace X]
    {xSeq : ℕ → X} (hb : IsMetricBasis xSeq) {q : ℝ} (hq : 1 < q) {a : ℕ → ℝ}
    (ha : ∀ n, 0 < a n)
    (hsum : Summable fun n : ℕ ↦ a n * (Metric.diam (Set.univ : Set X) ^ 2) ^ n) :
    IsUniversalContinuousKernel (universalTaylorKernel xSeq hq a) := by
  have hV : IsCompact (Set.range (ell2Embed xSeq hq)) :=
    isCompact_range (continuous_ell2Embed xSeq hq)
  have hR_nonneg : 0 ≤ setRadius (Set.range (ell2Embed xSeq hq)) := by
    rcases isEmpty_or_nonempty X with _ | _
    · have hemp :
          ((fun w : lp (fun _ : ℕ ↦ ℝ) 2 ↦ ‖w‖) '' Set.range (ell2Embed xSeq hq)) = ∅ := by
        ext r; simp
      rw [setRadius_def, hemp, Real.sSup_empty]
    · exact setRadius_nonneg hV (Set.range_nonempty _)
  have hR_sq :
      setRadius (Set.range (ell2Embed xSeq hq)) ^ 2 ≤ Metric.diam (Set.univ : Set X) ^ 2 :=
    sq_le_sq₀ hR_nonneg Metric.diam_nonneg |>.mpr (setRadius_range_ell2Embed_le_diam xSeq hq)
  have hsum_V :
      Summable fun n : ℕ ↦ a n * (setRadius (Set.range (ell2Embed xSeq hq)) ^ 2) ^ n := by
    refine Summable.of_nonneg_of_le (fun n ↦ mul_nonneg (ha n).le (pow_nonneg (sq_nonneg _) n))
      (fun n ↦ ?_) hsum
    have ha_nn : 0 ≤ a n := (ha n).le
    gcongr
  exact isUniversalContinuousKernel_universalMetricKernel hb hq hV Subset.rfl
    (isUniversalContinuousKernel_taylorKernel_l2 hV ha hsum_V)

/-- Explicit radial kernel on a compact metric space `X` induced by a sequence `xSeq`, decay rate
`q > 1`, and Borel measure `μ` on `ℝ≥0`. -/
noncomputable def universalRadialKernel {X : Type*} [MetricSpace X] [CompactSpace X]
    (xSeq : ℕ → X) {q : ℝ} (hq : 1 < q) (μ : Measure ℝ≥0) (x y : X) : ℝ :=
  universalMetricKernel xSeq hq (Set.range (ell2Embed xSeq hq)) Subset.rfl
    (radialKernel (Set.range (ell2Embed xSeq hq)) μ) x y

/-- Unfolding formula for `universalRadialKernel`. -/
theorem universalRadialKernel_def {X : Type*} [MetricSpace X] [CompactSpace X]
    (xSeq : ℕ → X) {q : ℝ} (hq : 1 < q) (μ : Measure ℝ≥0) :
    universalRadialKernel xSeq hq μ =
      universalMetricKernel xSeq hq (Set.range (ell2Embed xSeq hq)) Subset.rfl
        (radialKernel (Set.range (ell2Embed xSeq hq)) μ) := by
  rfl

/-- Evaluation formula for `universalRadialKernel`. -/
@[simp, grind =]
theorem universalRadialKernel_apply {X : Type*} [MetricSpace X] [CompactSpace X]
    (xSeq : ℕ → X) {q : ℝ} (hq : 1 < q) (μ : Measure ℝ≥0) (x y : X) :
    universalRadialKernel xSeq hq μ x y =
      ∫ s : ℝ≥0, Real.exp (-(s : ℝ) * ‖ell2Embed xSeq hq x - ell2Embed xSeq hq y‖ ^ 2) ∂μ := by
  rw [universalRadialKernel, universalMetricKernel_apply, radialKernel_apply]

/-- **Universality of `universalRadialKernel`**: if `xSeq` is a countable metric basis of a
compact metric space `X`, `q > 1`, and `μ` is a radial measure on `ℝ≥0`, then
`universalRadialKernel xSeq hq μ` is a universal continuous kernel on `X`. -/
theorem isUniversalContinuousKernel_universalRadialKernel
    {X : Type*} [MetricSpace X] [CompactSpace X]
    {xSeq : ℕ → X} (hb : IsMetricBasis xSeq) {q : ℝ} (hq : 1 < q)
    {μ : Measure ℝ≥0} (hμ : IsRadialMeasure μ) :
    IsUniversalContinuousKernel (universalRadialKernel xSeq hq μ) :=
  isUniversalContinuousKernel_universalMetricKernel hb hq
    (isCompact_range (continuous_ell2Embed xSeq hq)) Subset.rfl
    (isUniversalContinuousKernel_radialKernel_l2
      (isCompact_range (continuous_ell2Embed xSeq hq)) hμ)

/-- Explicit Gaussian (RBF) kernel on a compact metric space `X` induced by a sequence `xSeq`,
decay rate `q > 1`, and bandwidth `σ`. -/
noncomputable def universalGaussianKernel {X : Type*} [MetricSpace X] [CompactSpace X]
    (xSeq : ℕ → X) {q : ℝ} (hq : 1 < q) (σ : ℝ) (x y : X) : ℝ :=
  universalMetricKernel xSeq hq (Set.range (ell2Embed xSeq hq)) Subset.rfl
    (gaussianKernel (Set.range (ell2Embed xSeq hq)) σ) x y

/-- Unfolding formula for `universalGaussianKernel`. -/
theorem universalGaussianKernel_def {X : Type*} [MetricSpace X] [CompactSpace X]
    (xSeq : ℕ → X) {q : ℝ} (hq : 1 < q) (σ : ℝ) :
    universalGaussianKernel xSeq hq σ =
      universalMetricKernel xSeq hq (Set.range (ell2Embed xSeq hq)) Subset.rfl
        (gaussianKernel (Set.range (ell2Embed xSeq hq)) σ) := by
  rfl

/-- Evaluation formula for `universalGaussianKernel`. -/
@[simp, grind =]
theorem universalGaussianKernel_apply {X : Type*} [MetricSpace X] [CompactSpace X]
    (xSeq : ℕ → X) {q : ℝ} (hq : 1 < q) (σ : ℝ) (x y : X) :
    universalGaussianKernel xSeq hq σ x y =
      Real.exp (-‖ell2Embed xSeq hq x - ell2Embed xSeq hq y‖ ^ 2 / (2 * σ ^ 2)) := by
  rw [universalGaussianKernel, universalMetricKernel_apply, gaussianKernel_apply]

/-- **Universality of `universalGaussianKernel`**: if `xSeq` is a countable metric basis of a
compact metric space `X`, `q > 1`, and `σ ≠ 0`, then `universalGaussianKernel xSeq hq σ` is a
universal continuous kernel on `X`. -/
theorem isUniversalContinuousKernel_universalGaussianKernel
    {X : Type*} [MetricSpace X] [CompactSpace X]
    {xSeq : ℕ → X} (hb : IsMetricBasis xSeq) {q : ℝ} (hq : 1 < q)
    {σ : ℝ} (hσ : σ ≠ 0) :
    IsUniversalContinuousKernel (universalGaussianKernel xSeq hq σ) :=
  isUniversalContinuousKernel_universalMetricKernel hb hq
    (isCompact_range (continuous_ell2Embed xSeq hq)) Subset.rfl
    (isUniversalContinuousKernel_gaussianKernel
      (isCompact_range (continuous_ell2Embed xSeq hq)) hσ)

/-! ### 2. Weak Continuity and Strict Convexity of Kernel Mean Embedding Energy -/

/-- **Characteristic property on probability measures**: for any universal continuous kernel `k`
on a compact metric Borel space `X`, the kernel mean embedding
`μ ↦ hk.posSemidef.kernelMeanEmbedding μ` is injective on `ProbabilityMeasure X`. -/
theorem kernelMeanEmbedding_probabilityMeasure_injective
    {X : Type*} [MetricSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]
    {k : X → X → ℝ} (hk : IsUniversalContinuousKernel k) :
    Function.Injective
      (fun μ : ProbabilityMeasure X ↦ hk.posSemidef.kernelMeanEmbedding (μ : Measure X)) := by
  intro μ ν hμν
  exact ProbabilityMeasure.toMeasure_injective
    ((hk.posSemidef.kernelMeanEmbedding_inj hk.continuous hk.isUniversalKernel).mp hμν)

/-- Squared RKHS norm functional `F(μ) = ‖M(μ)‖_H^2` of the kernel mean embedding on
`ProbabilityMeasure X`. -/
noncomputable def kernelMeanEmbeddingEnergy
    {X : Type*} [TopologicalSpace X] [MeasurableSpace X]
    {k : X → X → ℝ} (hk : IsUniversalContinuousKernel k) (μ : ProbabilityMeasure X) : ℝ :=
  ‖hk.posSemidef.kernelMeanEmbedding (μ : Measure X)‖ ^ 2

/-- Unfolding formula for `kernelMeanEmbeddingEnergy`. -/
theorem kernelMeanEmbeddingEnergy_def
    {X : Type*} [TopologicalSpace X] [MeasurableSpace X]
    {k : X → X → ℝ} (hk : IsUniversalContinuousKernel k) (μ : ProbabilityMeasure X) :
    kernelMeanEmbeddingEnergy hk μ =
      ‖hk.posSemidef.kernelMeanEmbedding (μ : Measure X)‖ ^ 2 := by
  rfl

/-- `kernelMeanEmbeddingEnergy hk μ` is nonnegative. -/
theorem kernelMeanEmbeddingEnergy_nonneg
    {X : Type*} [TopologicalSpace X] [MeasurableSpace X]
    {k : X → X → ℝ} (hk : IsUniversalContinuousKernel k) (μ : ProbabilityMeasure X) :
    0 ≤ kernelMeanEmbeddingEnergy hk μ :=
  sq_nonneg _

/-- Double-integral identity for `kernelMeanEmbeddingEnergy`:
`‖M(μ)‖_H^2 = ∫ x, (∫ y, k x y ∂μ) ∂μ`. -/
theorem kernelMeanEmbeddingEnergy_eq_double_integral
    {X : Type*} [MetricSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]
    {k : X → X → ℝ} (hk : IsUniversalContinuousKernel k) (μ : ProbabilityMeasure X) :
    kernelMeanEmbeddingEnergy hk μ =
      ∫ x : X, (∫ y : X, k x y ∂(μ : Measure X)) ∂(μ : Measure X) := by
  have hint := hk.posSemidef.integrable_kolmogorovFeature hk.continuous (μ : Measure X)
  rw [kernelMeanEmbeddingEnergy_def, ← real_inner_self_eq_norm_sq,
    hk.posSemidef.inner_kernelMeanEmbedding hint hint]
  refine integral_congr_ae (ae_of_all _ fun x ↦ integral_congr_ae (ae_of_all _ fun y ↦ ?_))
  simpa using hk.posSemidef.isHermitian.apply x y

private noncomputable def doubleIntegralEnergy {X : Type*} [TopologicalSpace X]
    [MeasurableSpace X] (F : C(X × X, ℝ)) (μ : ProbabilityMeasure X) : ℝ :=
  ∫ x : X, (∫ y : X, F (x, y) ∂(μ : Measure X)) ∂(μ : Measure X)

private theorem continuous_inner_integral_of_continuousMap
    {X : Type*} [MetricSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]
    (F : C(X × X, ℝ)) (μ : ProbabilityMeasure X) :
    Continuous (fun x : X ↦ ∫ y : X, F (x, y) ∂(μ : Measure X)) := by
  refine continuous_of_dominated
    (fun x ↦ (F.continuous.comp (continuous_const.prodMk continuous_id))
      |>.integrable_of_compactSpace.aestronglyMeasurable)
    (fun x ↦ ae_of_all _ fun y ↦ ?_)
    (integrable_const (‖F‖))
    (ae_of_all _ fun y ↦ F.continuous.comp (continuous_id.prodMk continuous_const))
  exact (Real.norm_eq_abs (F (x, y))).le.trans (ContinuousMap.norm_coe_le_norm F (x, y))

private theorem abs_doubleIntegralEnergy_sub_le
    {X : Type*} [MetricSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]
    (F G : C(X × X, ℝ)) (μ : ProbabilityMeasure X) :
    |doubleIntegralEnergy F μ - doubleIntegralEnergy G μ| ≤ ‖F - G‖ := by
  have hinner_int (H : C(X × X, ℝ)) :
      Integrable (fun x : X ↦ ∫ y : X, H (x, y) ∂(μ : Measure X)) (μ : Measure X) :=
    (continuous_inner_integral_of_continuousMap H μ).integrable_of_compactSpace
  have hinner_bound (x : X) :
      |(∫ y : X, F (x, y) ∂(μ : Measure X)) - (∫ y : X, G (x, y) ∂(μ : Measure X))| ≤
        ‖F - G‖ := by
    have hFy : Integrable (fun y : X ↦ F (x, y)) (μ : Measure X) :=
      (F.continuous.comp (continuous_const.prodMk continuous_id)).integrable_of_compactSpace
    have hGy : Integrable (fun y : X ↦ G (x, y)) (μ : Measure X) :=
      (G.continuous.comp (continuous_const.prodMk continuous_id)).integrable_of_compactSpace
    rw [← integral_sub hFy hGy, ← Real.norm_eq_abs]
    calc ‖∫ y : X, (F (x, y) - G (x, y)) ∂(μ : Measure X)‖
        ≤ ∫ y : X, ‖F (x, y) - G (x, y)‖ ∂(μ : Measure X) := norm_integral_le_integral_norm _
      _ ≤ ∫ _ : X, ‖F - G‖ ∂(μ : Measure X) :=
          integral_mono (hFy.sub hGy).norm (integrable_const _) fun y ↦
            ContinuousMap.norm_coe_le_norm (F - G) (x, y)
      _ = ‖F - G‖ := by simp
  rw [doubleIntegralEnergy, doubleIntegralEnergy, ← integral_sub (hinner_int F) (hinner_int G),
    ← Real.norm_eq_abs]
  calc ‖∫ x : X, ((∫ y : X, F (x, y) ∂(μ : Measure X)) -
          (∫ y : X, G (x, y) ∂(μ : Measure X))) ∂(μ : Measure X)‖
      ≤ ∫ x : X, ‖(∫ y : X, F (x, y) ∂(μ : Measure X)) -
          (∫ y : X, G (x, y) ∂(μ : Measure X))‖ ∂(μ : Measure X) :=
        norm_integral_le_integral_norm _
    _ ≤ ∫ _ : X, ‖F - G‖ ∂(μ : Measure X) :=
        integral_mono ((hinner_int F).sub (hinner_int G)).norm (integrable_const _) hinner_bound
    _ = ‖F - G‖ := by simp

private def sepProductGenerators (X : Type*) [TopologicalSpace X] : Set C(X × X, ℝ) :=
  {H : C(X × X, ℝ) | ∃ f g : C(X, ℝ), ∀ x y : X, H (x, y) = f x * g y}

private def sepProductSubalgebra (X : Type*) [TopologicalSpace X] : Subalgebra ℝ C(X × X, ℝ) where
  carrier := Submodule.span ℝ (sepProductGenerators X)
  zero_mem' := Submodule.zero_mem _
  add_mem' ha hb := Submodule.add_mem _ ha hb
  one_mem' := Submodule.subset_span ⟨1, 1, fun _ _ ↦ by simp⟩
  mul_mem' {a b} ha hb := by
    refine Submodule.span_induction
      (p := fun a _ ↦ a * b ∈ Submodule.span ℝ (sepProductGenerators X))
      ?_ (by simp) (fun _ _ _ _ h1 h2 ↦ by rw [add_mul]; exact Submodule.add_mem _ h1 h2)
      (fun c _ _ h1 ↦ by rw [smul_mul_assoc]; exact Submodule.smul_mem _ c h1) ha
    rintro _ ⟨f₁, g₁, hfg₁⟩
    refine Submodule.span_induction
      (p := fun b _ ↦ _ * b ∈ Submodule.span ℝ (sepProductGenerators X))
      ?_ (by simp) (fun _ _ _ _ h1 h2 ↦ by rw [mul_add]; exact Submodule.add_mem _ h1 h2)
      (fun c _ _ h1 ↦ by rw [mul_smul_comm]; exact Submodule.smul_mem _ c h1) hb
    rintro _ ⟨f₂, g₂, hfg₂⟩
    refine Submodule.subset_span ⟨f₁ * f₂, g₁ * g₂, fun x y ↦ ?_⟩
    change _ * _ = (f₁ x * f₂ x) * (g₁ y * g₂ y)
    rw [hfg₁ x y, hfg₂ x y]
    ring
  algebraMap_mem' r := by
    rw [Algebra.algebraMap_eq_smul_one]
    exact Submodule.smul_mem _ r (Submodule.subset_span ⟨1, 1, fun _ _ ↦ by simp⟩)

private theorem sepProductSubalgebra_dense (X : Type*) [MetricSpace X] [CompactSpace X] :
    (sepProductSubalgebra X).topologicalClosure = ⊤ := by
  refine ContinuousMap.subalgebra_topologicalClosure_eq_top_of_separatesPoints _ fun p q hpq ↦ ?_
  by_cases h1 : p.1 ≠ q.1
  · let f : C(X, ℝ) := ⟨fun x ↦ dist x p.1, continuous_id.dist continuous_const⟩
    let H : C(X × X, ℝ) := ⟨fun z : X × X ↦ f z.1 * (1 : C(X, ℝ)) z.2,
      (f.continuous.comp continuous_fst).mul continuous_const⟩
    refine ⟨H, ⟨H, Submodule.subset_span ⟨f, 1, fun _ _ ↦ rfl⟩, rfl⟩, ?_⟩
    change dist p.1 p.1 * 1 ≠ dist q.1 p.1 * 1
    simp [h1.symm]
  · push Not at h1
    have h2 : p.2 ≠ q.2 := fun h2 ↦ hpq (Prod.ext h1 h2)
    let g : C(X, ℝ) := ⟨fun y ↦ dist y p.2, continuous_id.dist continuous_const⟩
    let H : C(X × X, ℝ) := ⟨fun z : X × X ↦ (1 : C(X, ℝ)) z.1 * g z.2,
      continuous_const.mul (g.continuous.comp continuous_snd)⟩
    refine ⟨H, ⟨H, Submodule.subset_span ⟨1, g, fun _ _ ↦ rfl⟩, rfl⟩, ?_⟩
    change 1 * dist p.2 p.2 ≠ 1 * dist q.2 p.2
    simp [h2.symm]

private theorem continuous_doubleIntegralEnergy_of_mem_span
    {X : Type*} [MetricSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]
    {H : C(X × X, ℝ)} (hH : H ∈ sepProductSubalgebra X) :
    Continuous (doubleIntegralEnergy H) := by
  change H ∈ Submodule.span ℝ (sepProductGenerators X) at hH
  induction hH using Submodule.span_induction with
  | mem H hH =>
    rcases hH with ⟨f, g, hfg⟩
    have heq : doubleIntegralEnergy H = fun μ : ProbabilityMeasure X ↦
        (∫ x : X, f x ∂(μ : Measure X)) * (∫ y : X, g y ∂(μ : Measure X)) := by
      ext μ
      rw [doubleIntegralEnergy]
      simp_rw [hfg, integral_const_mul, integral_mul_const]
    rw [heq]
    exact (ProbabilityMeasure.continuous_integral_continuousMap f).mul
      (ProbabilityMeasure.continuous_integral_continuousMap g)
  | zero =>
    have heq : doubleIntegralEnergy (0 : C(X × X, ℝ)) = fun _ ↦ 0 := by
      ext μ; simp [doubleIntegralEnergy]
    rw [heq]; exact continuous_const
  | add H₁ H₂ _ _ hC₁ hC₂ =>
    have heq : doubleIntegralEnergy (H₁ + H₂) =
        fun μ ↦ doubleIntegralEnergy H₁ μ + doubleIntegralEnergy H₂ μ := by
      ext μ
      rw [doubleIntegralEnergy, doubleIntegralEnergy, doubleIntegralEnergy]
      have hint₁ (x : X) : Integrable (fun y : X ↦ H₁ (x, y)) (μ : Measure X) :=
        (H₁.continuous.comp (continuous_const.prodMk continuous_id)).integrable_of_compactSpace
      have hint₂ (x : X) : Integrable (fun y : X ↦ H₂ (x, y)) (μ : Measure X) :=
        (H₂.continuous.comp (continuous_const.prodMk continuous_id)).integrable_of_compactSpace
      have hinner : (fun x : X ↦ ∫ y : X, (H₁ + H₂) (x, y) ∂(μ : Measure X)) =
          fun x : X ↦ (∫ y : X, H₁ (x, y) ∂(μ : Measure X)) +
            (∫ y : X, H₂ (x, y) ∂(μ : Measure X)) := by
        ext x
        change (∫ y : X, (H₁ (x, y) + H₂ (x, y)) ∂(μ : Measure X)) = _
        exact integral_add (hint₁ x) (hint₂ x)
      rw [hinner]
      exact integral_add
        (continuous_inner_integral_of_continuousMap H₁ μ).integrable_of_compactSpace
        (continuous_inner_integral_of_continuousMap H₂ μ).integrable_of_compactSpace
    rw [heq]; exact hC₁.add hC₂
  | smul c H₁ _ hC₁ =>
    have heq : doubleIntegralEnergy (c • H₁) = fun μ ↦ c * doubleIntegralEnergy H₁ μ := by
      ext μ
      rw [doubleIntegralEnergy, doubleIntegralEnergy]
      have hinner : (fun x : X ↦ ∫ y : X, (c • H₁) (x, y) ∂(μ : Measure X)) =
          fun x : X ↦ c * (∫ y : X, H₁ (x, y) ∂(μ : Measure X)) := by
        ext x
        change (∫ y : X, c * H₁ (x, y) ∂(μ : Measure X)) = _
        exact integral_const_mul c _
      rw [hinner]
      exact integral_const_mul c _
    rw [heq]; exact continuous_const.mul hC₁

/-- **Weak continuity of kernel mean embedding energy**: for a universal continuous kernel `k` on
a compact metric Borel space `X`, the functional `μ ↦ ‖M(μ)‖_H^2` is continuous with respect to
the weak-convergence topology on `ProbabilityMeasure X`. -/
theorem continuous_kernelMeanEmbeddingEnergy
    {X : Type*} [MetricSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]
    {k : X → X → ℝ} (hk : IsUniversalContinuousKernel k) :
    Continuous (kernelMeanEmbeddingEnergy hk) := by
  let K : C(X × X, ℝ) := ⟨Function.uncurry k, hk.continuous⟩
  have heq : kernelMeanEmbeddingEnergy hk = doubleIntegralEnergy K := by
    ext μ
    exact kernelMeanEmbeddingEnergy_eq_double_integral hk μ
  rw [heq, continuous_iff_continuousAt]
  intro μ₀
  rw [ContinuousAt, Metric.tendsto_nhds]
  intro ε hε
  have hdense : Dense (sepProductSubalgebra X : Set C(X × X, ℝ)) := by
    rw [dense_iff_closure_eq, ← Subalgebra.topologicalClosure_coe, sepProductSubalgebra_dense]
    rfl
  obtain ⟨H, hH_ball, hH_mem⟩ := Metric.dense_iff.mp hdense K (ε / 3) (by linarith)
  rw [Metric.mem_ball, dist_comm, dist_eq_norm] at hH_ball
  have hnear : ∀ᶠ μ in 𝓝 μ₀,
      dist (doubleIntegralEnergy H μ) (doubleIntegralEnergy H μ₀) < ε / 3 :=
    Metric.tendsto_nhds.mp (continuous_doubleIntegralEnergy_of_mem_span hH_mem).continuousAt
      (ε / 3) (by linarith)
  filter_upwards [hnear] with μ hμ
  have h1 : dist (doubleIntegralEnergy K μ) (doubleIntegralEnergy H μ) ≤ ‖K - H‖ := by
    rw [Real.dist_eq]; exact abs_doubleIntegralEnergy_sub_le K H μ
  have h3 : dist (doubleIntegralEnergy H μ₀) (doubleIntegralEnergy K μ₀) ≤ ‖K - H‖ := by
    rw [dist_comm, Real.dist_eq]; exact abs_doubleIntegralEnergy_sub_le K H μ₀
  calc dist (doubleIntegralEnergy K μ) (doubleIntegralEnergy K μ₀)
      ≤ dist (doubleIntegralEnergy K μ) (doubleIntegralEnergy H μ) +
          dist (doubleIntegralEnergy H μ) (doubleIntegralEnergy K μ₀) :=
        dist_triangle _ _ _
    _ ≤ dist (doubleIntegralEnergy K μ) (doubleIntegralEnergy H μ) +
          (dist (doubleIntegralEnergy H μ) (doubleIntegralEnergy H μ₀) +
            dist (doubleIntegralEnergy H μ₀) (doubleIntegralEnergy K μ₀)) :=
        add_le_add le_rfl (dist_triangle _ _ _)
    _ < ‖K - H‖ + (ε / 3 + ‖K - H‖) := by linarith
    _ < ε / 3 + (ε / 3 + ε / 3) := by linarith
    _ = ε := by ring

private theorem hilbert_strict_convex_norm_sq {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] (u v : H) (t : ℝ) :
    (1 - t) * ‖u‖ ^ 2 + t * ‖v‖ ^ 2 - ‖(1 - t) • u + t • v‖ ^ 2 =
      t * (1 - t) * ‖u - v‖ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq u, ← real_inner_self_eq_norm_sq v,
    ← real_inner_self_eq_norm_sq ((1 - t) • u + t • v),
    ← real_inner_self_eq_norm_sq (u - v)]
  rw [inner_add_left, inner_add_right, inner_add_right,
    real_inner_smul_left, real_inner_smul_left, real_inner_smul_left, real_inner_smul_left,
    real_inner_smul_right, real_inner_smul_right, real_inner_smul_right, real_inner_smul_right,
    inner_sub_left, inner_sub_right, inner_sub_right, real_inner_comm v u]
  ring

/-- **Strict convexity of kernel mean embedding energy**: for a universal continuous kernel `k`
on a compact metric Borel space `X`, the functional `F(μ) = ‖M(μ)‖_H^2` is strictly convex with
respect to convex combinations of distinct probability measures `μ ≠ ν` and `t ∈ (0, 1)`. -/
theorem strictConvex_kernelMeanEmbeddingEnergy
    {X : Type*} [MetricSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]
    {k : X → X → ℝ} (hk : IsUniversalContinuousKernel k)
    {μ ν : ProbabilityMeasure X} (hμν : μ ≠ ν) {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1)
    (hab : ENNReal.ofReal (1 - t) + ENNReal.ofReal t = 1 := by
      rw [← ENNReal.ofReal_add (by linarith) ht0.le, sub_add_cancel, ENNReal.ofReal_one]) :
    kernelMeanEmbeddingEnergy hk (ProbabilityMeasure.convexComb hab μ ν) <
      (1 - t) * kernelMeanEmbeddingEnergy hk μ + t * kernelMeanEmbeddingEnergy hk ν := by
  have hfin₁ : IsFiniteMeasure (ENNReal.ofReal (1 - t) • (μ : Measure X)) := by
    refine ⟨?_⟩
    simp only [smul_apply, smul_eq_mul, measure_univ, mul_one]
    exact ENNReal.ofReal_lt_top
  have hfin₂ : IsFiniteMeasure (ENNReal.ofReal t • (ν : Measure X)) := by
    refine ⟨?_⟩
    simp only [smul_apply, smul_eq_mul, measure_univ, mul_one]
    exact ENNReal.ofReal_lt_top
  have hint₁ := hk.posSemidef.integrable_kolmogorovFeature hk.continuous
    (ENNReal.ofReal (1 - t) • (μ : Measure X))
  have hint₂ := hk.posSemidef.integrable_kolmogorovFeature hk.continuous
    (ENNReal.ofReal t • (ν : Measure X))
  have hlin :
      hk.posSemidef.kernelMeanEmbedding (ProbabilityMeasure.convexComb hab μ ν : Measure X) =
        (1 - t) • hk.posSemidef.kernelMeanEmbedding (μ : Measure X) +
          t • hk.posSemidef.kernelMeanEmbedding (ν : Measure X) := by
    rw [ProbabilityMeasure.toMeasure_convexComb,
      hk.posSemidef.kernelMeanEmbedding_add_measure hint₁ hint₂,
      hk.posSemidef.kernelMeanEmbedding_smul_measure,
      hk.posSemidef.kernelMeanEmbedding_smul_measure,
      ENNReal.toReal_ofReal (by linarith), ENNReal.toReal_ofReal ht0.le]
  have hu_ne_v :
      hk.posSemidef.kernelMeanEmbedding (μ : Measure X) ≠
        hk.posSemidef.kernelMeanEmbedding (ν : Measure X) :=
    fun heq ↦ hμν (kernelMeanEmbedding_probabilityMeasure_injective hk heq)
  have hnorm_pos :
      0 < ‖hk.posSemidef.kernelMeanEmbedding (μ : Measure X) -
            hk.posSemidef.kernelMeanEmbedding (ν : Measure X)‖ ^ 2 :=
    sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hu_ne_v))
  have hid := hilbert_strict_convex_norm_sq
    (hk.posSemidef.kernelMeanEmbedding (μ : Measure X))
    (hk.posSemidef.kernelMeanEmbedding (ν : Measure X)) t
  have hpos :
      0 < t * (1 - t) *
        ‖hk.posSemidef.kernelMeanEmbedding (μ : Measure X) -
          hk.posSemidef.kernelMeanEmbedding (ν : Measure X)‖ ^ 2 :=
    mul_pos (mul_pos ht0 (sub_pos.mpr ht1)) hnorm_pos
  rw [kernelMeanEmbeddingEnergy_def, kernelMeanEmbeddingEnergy_def, kernelMeanEmbeddingEnergy_def,
    hlin]
  linarith

/-! ### 3. Intended-Domain Non-Vacuity Witness -/

/-- Intended-domain instantiation on the compact unit interval `[0, 1]` with `q = 2`, Gaussian
bandwidth `σ = 1`, and distinct Dirac endpoint probability measures `δ₀` and `δ₁`, demonstrating
joint satisfiability of all hypotheses and strict midpoint convexity of the kernel mean embedding
energy functional. -/
theorem unitIntervalGaussianEnergyStrictConvexWitness :
    ∃ (xSeq : ℕ → Set.Icc (0 : ℝ) 1),
      IsMetricBasis xSeq ∧
      ∃ (hk : IsUniversalContinuousKernel
          (universalGaussianKernel xSeq (by norm_num : (1 : ℝ) < 2) 1))
        (μ ν : ProbabilityMeasure (Set.Icc (0 : ℝ) 1))
        (hab : ENNReal.ofReal (1 - (1 / 2 : ℝ)) + ENNReal.ofReal (1 / 2 : ℝ) = 1),
        μ ≠ ν ∧
          kernelMeanEmbeddingEnergy hk (ProbabilityMeasure.convexComb hab μ ν) <
            (1 - (1 / 2 : ℝ)) * kernelMeanEmbeddingEnergy hk μ +
              (1 / 2 : ℝ) * kernelMeanEmbeddingEnergy hk ν := by
  have : CompactSpace (Set.Icc (0 : ℝ) 1) := isCompact_iff_compactSpace.mp isCompact_Icc
  have : Nonempty (Set.Icc (0 : ℝ) 1) := ⟨⟨0, Set.left_mem_Icc.mpr zero_le_one⟩⟩
  obtain ⟨xSeq, hb⟩ := exists_isMetricBasis (Set.Icc (0 : ℝ) 1)
  have hk := isUniversalContinuousKernel_universalGaussianKernel hb
    (by norm_num : (1 : ℝ) < 2) (by norm_num : (1 : ℝ) ≠ 0)
  let p₀ : Set.Icc (0 : ℝ) 1 := ⟨0, Set.left_mem_Icc.mpr zero_le_one⟩
  let p₁ : Set.Icc (0 : ℝ) 1 := ⟨1, Set.right_mem_Icc.mpr zero_le_one⟩
  let μ : ProbabilityMeasure (Set.Icc (0 : ℝ) 1) := (Measure.dirac p₀).toProbabilityMeasure
  let ν : ProbabilityMeasure (Set.Icc (0 : ℝ) 1) := (Measure.dirac p₁).toProbabilityMeasure
  have hμν : μ ≠ ν := by
    intro h
    have h01 := congrArg (fun m : Measure (Set.Icc (0 : ℝ) 1) ↦ m {p₀}) (congrArg Subtype.val h)
    simp [μ, ν, Measure.dirac_apply', p₀, p₁] at h01
  have hab : ENNReal.ofReal (1 - (1 / 2 : ℝ)) + ENNReal.ofReal (1 / 2 : ℝ) = 1 := by
    rw [← ENNReal.ofReal_add (by norm_num) (by norm_num), sub_add_cancel, ENNReal.ofReal_one]
  refine ⟨xSeq, hb, hk, μ, ν, hab, hμν, ?_⟩
  exact strictConvex_kernelMeanEmbeddingEnergy hk hμν
    (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1) hab

end Papers.arxiv_2506_03661

end
