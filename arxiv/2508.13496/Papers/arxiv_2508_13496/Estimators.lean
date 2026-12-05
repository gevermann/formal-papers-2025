module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jingfan Xia, Zhenwei Lin, Qi Deng,
   "Revisiting Randomized Smoothing: Nonsmooth Nonconvex Optimization Beyond Global Lipschitz
   Continuity", arXiv:2508.13496, https://arxiv.org/abs/2508.13496. Original paper copyright (c)
   2025 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Probability.LogSobolev.Gaussian
public import Papers.arxiv_2508_13496.Smoothing

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import TauCeti.Analysis.SpecialFunctions.IncompleteGamma.Basic
import TauCeti.Probability.Concentration.Poincare.Gaussian.Basic
import TauCeti.Probability.Concentration.Poincare.Lipschitz
import TauCeti.Probability.Distributions.Chi.Basic
import TauCeti.Probability.Distributions.Chi.Moments
import TauCeti.Probability.Distributions.Gamma.Cdf
import TauCeti.Probability.Distributions.Gaussian.Symmetry

/-!
# Zeroth-Order Two-Point Gradient Estimators, Sharp Variance, and Spherical Concentration

Formalizes Section 3.3 and Appendices C.8–C.9 (together with the polar Gaussian concentration
bounds used in Section 4.1) of Xia, Lin, and Deng (`arXiv:2508.13496`):

1. **Definitions** (`batchTwoPointEstimator`, `estimatorSigmaSq`): mini-batch symmetric two-point
   spherical gradient estimator and state-dependent variance proxy `σ(x)^2`.
2. **Unbiasedness** (`lem:unbias`): single-draw and mini-batch unbiasedness for
   `gradient (ballSmoothedFun δ f) x`.
3. **Sharp `2 d` second moment & mini-batch variance** (`lem:variance`): polar Gaussian Poincaré
   proof of `𝔼 ‖twoPointEstimator f δ x u‖ ^ 2 ≤ 2 * d * (α x + β x δ) ^ 2`, corollaries at
   `9 * d` and `estimatorSigmaSq`, and `1 / B` centered mini-batch variance bounds.
4. **Spherical Lipschitz concentration & estimator tail bounds**: Gaussian norm lower expectation
   `√(d - 1) ≤ 𝔼 ‖Z‖`, radius tail `ℙ(‖Z‖ ≥ √(d - 1) - √(2 log 2)) ≥ 1 / 2`, spherical Lipschitz
   concentration via polar Gaussian LSI, and the sub-Gaussian tail for `twoPointEstimator f δ x`.
5. **Deterministic norm bounds & coercive counterexample** (`lem:bounded_estimator` and uncentered
   mini-batch counterexample): sharp `d * (α x + β x δ)` pointwise and mini-batch bounds, plus the
   coercive witness `f(x) = |x|` at `x = 2`, `δ = 1`, `B = 50`.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2508_13496

open Filter Function MeasureTheory Metric Module ProbabilityTheory Set TauCeti TauCeti.Probability
  Topology
open scoped ENNReal NNReal RealInnerProductSpace

/-! ### 1. Mini-Batch Estimator and Variance Proxy Definitions -/

/-- Mini-batch symmetric two-point gradient estimator averaging `twoPointEstimator f δ x` over `B`
spherical directions `S : Fin B → sphere (0 : E) 1`. -/
def batchTwoPointEstimator {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (f : E → ℝ) (δ : ℝ) (x : E) {B : ℕ} (S : Fin B → sphere (0 : E) 1) : E :=
  (B : ℝ)⁻¹ • ∑ i : Fin B, NonsmoothOptimization.twoPointEstimator f δ x (S i : E)

/-- Definitional formula for `batchTwoPointEstimator`. -/
theorem batchTwoPointEstimator_def {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (f : E → ℝ) (δ : ℝ) (x : E) {B : ℕ} (S : Fin B → sphere (0 : E) 1) :
    batchTwoPointEstimator f δ x S =
      (B : ℝ)⁻¹ • ∑ i : Fin B, NonsmoothOptimization.twoPointEstimator f δ x (S i : E) := rfl

/-- State-dependent variance proxy `σ(x)^2 = 16 * √(2 * π) * d * (α x + β x (2 * δ)) ^ 2` from
Lemma `lem:variance`. -/
def estimatorSigmaSq {E : Type*} (d : ℕ) (δ : ℝ) (α : E → ℝ) (β : E → ℝ → ℝ) (x : E) : ℝ :=
  16 * Real.sqrt (2 * Real.pi) * (d : ℝ) * (α x + β x (2 * δ)) ^ 2

/-- Definitional formula for `estimatorSigmaSq`. -/
theorem estimatorSigmaSq_def {E : Type*} (d : ℕ) (δ : ℝ) (α : E → ℝ) (β : E → ℝ → ℝ) (x : E) :
    estimatorSigmaSq d δ α β x =
      16 * Real.sqrt (2 * Real.pi) * (d : ℝ) * (α x + β x (2 * δ)) ^ 2 := rfl

/-- `estimatorSigmaSq` is nonnegative for all arguments. -/
theorem estimatorSigmaSq_nonneg {E : Type*} (d : ℕ) (δ : ℝ) (α : E → ℝ) (β : E → ℝ → ℝ)
    (x : E) : 0 ≤ estimatorSigmaSq d δ α β x := by
  unfold estimatorSigmaSq; positivity

/-! ### 2. Radial Homogeneous Extension Lipschitz Helpers -/

section RadialExtensionHelper

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

omit [InnerProductSpace ℝ E] in
private lemma lipschitzWith_one_norm_fun : LipschitzWith 1 (fun z : E ↦ ‖z‖) :=
  LipschitzWith.of_dist_le_mul fun x y ↦ by
    simpa [Real.dist_eq, dist_eq_norm] using abs_norm_sub_norm_le x y

private lemma abs_norm_mul_comp_normalize_sub_le_of_norm_le (ψ : E → ℝ) {L : ℝ} (hL : 0 ≤ L)
    (hψ_bd : ∀ u : E, ‖u‖ = 1 → |ψ u| ≤ L)
    (hψ_lip : ∀ u₁ u₂ : E, ‖u₁‖ = 1 → ‖u₂‖ = 1 → |ψ u₁ - ψ u₂| ≤ L * ‖u₁ - u₂‖)
    {z₁ z₂ : E} (hr : ‖z₂‖ ≤ ‖z₁‖) :
    |‖z₁‖ * ψ (NormedSpace.normalize z₁) - ‖z₂‖ * ψ (NormedSpace.normalize z₂)| ≤
      (Real.sqrt 2 * L) * ‖z₁ - z₂‖ := by
  by_cases hz₁ : z₁ = 0; · simp [hz₁, norm_le_zero_iff.1 (hr.trans_eq (by simp [hz₁]))]
  have h1_le_sqrt2 : (1 : ℝ) ≤ Real.sqrt 2 := Real.sqrt_one ▸ Real.sqrt_le_sqrt one_le_two
  set u₁ : E := NormedSpace.normalize z₁; have hu₁ : ‖u₁‖ = 1 := NormedSpace.norm_normalize hz₁
  by_cases hz₂ : z₂ = 0
  · subst hz₂; simp only [norm_zero, zero_mul, sub_zero, abs_mul, abs_of_nonneg (norm_nonneg z₁)]
    exact (mul_le_mul_of_nonneg_left (hψ_bd u₁ hu₁) (norm_nonneg z₁)).trans <|
      (show ‖z₁‖ * L = (1 * L) * ‖z₁‖ by ring).le.trans <|
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h1_le_sqrt2 hL) (norm_nonneg z₁)
  set u₂ : E := NormedSpace.normalize z₂; have hu₂ : ‖u₂‖ = 1 := NormedSpace.norm_normalize hz₂
  set r₁ : ℝ := ‖z₁‖; set r₂ : ℝ := ‖z₂‖
  have hr₁_nn : 0 ≤ r₁ := norm_nonneg z₁; have hr₂_nn : 0 ≤ r₂ := norm_nonneg z₂
  have hr_sub : 0 ≤ r₁ - r₂ := sub_nonneg.2 hr
  have hval_le : |r₁ * ψ u₁ - r₂ * ψ u₂| ≤ L * ((r₁ - r₂) + r₂ * ‖u₁ - u₂‖) := by
    rw [show r₁ * ψ u₁ - r₂ * ψ u₂ = (r₁ - r₂) * ψ u₁ + r₂ * (ψ u₁ - ψ u₂) by ring]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul, abs_of_nonneg hr_sub, abs_of_nonneg hr₂_nn]
    exact (add_le_add (mul_le_mul_of_nonneg_left (hψ_bd u₁ hu₁) hr_sub)
      (mul_le_mul_of_nonneg_left (hψ_lip u₁ u₂ hu₁ hu₂) hr₂_nn)).trans_eq (by ring)
  have hinner_u : 2 * ⟪u₁, u₂⟫ = 2 - ‖u₁ - u₂‖ ^ 2 := by
    have hns := norm_sub_sq_real u₁ u₂; rw [hu₁, hu₂] at hns; linarith
  have hnorm_sq : ‖z₁ - z₂‖ ^ 2 = (r₁ - r₂) ^ 2 + r₁ * r₂ * ‖u₁ - u₂‖ ^ 2 := by
    rw [← NormedSpace.norm_smul_normalize z₁, ← NormedSpace.norm_smul_normalize z₂,
      norm_sub_sq_real, norm_smul, norm_smul, Real.norm_of_nonneg hr₁_nn,
      Real.norm_of_nonneg hr₂_nn, hu₁, hu₂, mul_one, mul_one,
      real_inner_smul_left, real_inner_smul_right]
    linear_combination -r₁ * r₂ * hinner_u
  have hquad_le : ((r₁ - r₂) + r₂ * ‖u₁ - u₂‖) ^ 2 ≤ (Real.sqrt 2 * ‖z₁ - z₂‖) ^ 2 := by
    have hr₂_mul : r₂ * r₂ * ‖u₁ - u₂‖ ^ 2 ≤ r₁ * r₂ * ‖u₁ - u₂‖ ^ 2 :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hr hr₂_nn) (sq_nonneg _)
    rw [mul_pow, Real.sq_sqrt zero_le_two, hnorm_sq]
    nlinarith [sq_nonneg ((r₁ - r₂) - r₂ * ‖u₁ - u₂‖)]
  have hsum_le : (r₁ - r₂) + r₂ * ‖u₁ - u₂‖ ≤ Real.sqrt 2 * ‖z₁ - z₂‖ :=
    (Real.sqrt_sq (by positivity)).symm.trans_le <|
      (Real.sqrt_le_sqrt hquad_le).trans_eq (Real.sqrt_sq (by positivity))
  exact hval_le.trans ((mul_le_mul_of_nonneg_left hsum_le hL).trans_eq (by ring))

private lemma abs_norm_mul_comp_normalize_sub_le (ψ : E → ℝ) (L : ℝ) (hL : 0 ≤ L)
    (hψ_bd : ∀ u : E, ‖u‖ = 1 → |ψ u| ≤ L)
    (hψ_lip : ∀ u₁ u₂ : E, ‖u₁‖ = 1 → ‖u₂‖ = 1 → |ψ u₁ - ψ u₂| ≤ L * ‖u₁ - u₂‖) (z₁ z₂ : E) :
    |‖z₁‖ * ψ (NormedSpace.normalize z₁) - ‖z₂‖ * ψ (NormedSpace.normalize z₂)| ≤
      (Real.sqrt 2 * L) * ‖z₁ - z₂‖ := by
  rcases le_total ‖z₂‖ ‖z₁‖ with hr | hr
  · exact abs_norm_mul_comp_normalize_sub_le_of_norm_le ψ hL hψ_bd hψ_lip hr
  · rw [abs_sub_comm, norm_sub_rev]
    exact abs_norm_mul_comp_normalize_sub_le_of_norm_le ψ hL hψ_bd hψ_lip hr

private def radialTwoPointDiff (g : E → ℝ) (δ : ℝ) (x z : E) : ℝ :=
  ‖z‖ * (g (x + δ • NormedSpace.normalize z) - g (x - δ • NormedSpace.normalize z))

private lemma odd_radialTwoPointDiff (g : E → ℝ) (δ : ℝ) (x : E) :
    Function.Odd (radialTwoPointDiff g δ x) := fun z ↦ by
  simp only [radialTwoPointDiff, norm_neg, NormedSpace.normalize_neg, smul_neg,
    ← sub_eq_add_neg, sub_neg_eq_add]; ring

private lemma lipschitzWith_radialTwoPointDiff {g : E → ℝ} {M : ℝ≥0} (hg : LipschitzWith M g)
    {δ : ℝ} (hδ : 0 < δ) (x : E) :
    LipschitzWith ⟨2 * Real.sqrt 2 * δ * (M : ℝ), by positivity⟩ (radialTwoPointDiff g δ x) := by
  refine LipschitzWith.of_dist_le_mul fun z₁ z₂ ↦ ?_
  rw [Real.dist_eq, dist_eq_norm]
  change |radialTwoPointDiff g δ x z₁ - radialTwoPointDiff g δ x z₂| ≤
    (2 * Real.sqrt 2 * δ * (M : ℝ)) * ‖z₁ - z₂‖
  rw [show 2 * Real.sqrt 2 * δ * (M : ℝ) = Real.sqrt 2 * (2 * δ * (M : ℝ)) by ring]
  exact abs_norm_mul_comp_normalize_sub_le (fun u ↦ g (x + δ • u) - g (x - δ • u))
    (2 * δ * (M : ℝ)) (by positivity)
    (fun u hu ↦ by
      have hlip := hg.dist_le_mul (x + δ • u) (x - δ • u)
      rw [Real.dist_eq, dist_eq_norm, show (x + δ • u) - (x - δ • u) = (2 * δ) • u by module,
        norm_smul, Real.norm_of_nonneg (by positivity : 0 ≤ 2 * δ), hu, mul_one] at hlip
      linarith)
    (fun u₁ u₂ _ _ ↦ by
      have hp := hg.dist_le_mul (x + δ • u₁) (x + δ • u₂)
      have hm := hg.dist_le_mul (x - δ • u₁) (x - δ • u₂)
      rw [Real.dist_eq, dist_eq_norm, show (x + δ • u₁) - (x + δ • u₂) = δ • (u₁ - u₂) by module,
        norm_smul, Real.norm_of_nonneg hδ.le] at hp
      rw [Real.dist_eq, dist_eq_norm,
        show (x - δ • u₁) - (x - δ • u₂) = -(δ • (u₁ - u₂)) by module,
        norm_neg, norm_smul, Real.norm_of_nonneg hδ.le] at hm
      rw [show (g (x + δ • u₁) - g (x - δ • u₁)) - (g (x + δ • u₂) - g (x - δ • u₂)) =
        (g (x + δ • u₁) - g (x + δ • u₂)) - (g (x - δ • u₁) - g (x - δ • u₂)) by ring]
      exact (abs_sub _ _).trans (by linarith)) z₁ z₂

end RadialExtensionHelper

/-! ### 3. Unbiasedness, Sharp `2 d` Second-Moment Bound, and Mini-Batch Variance -/

section UnbiasednessAndVariance

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private lemma continuous_sphere_twoPointEstimator {f : E → ℝ} (hf : Continuous f) (δ : ℝ) (x : E) :
    Continuous (fun u : sphere (0 : E) 1 ↦ NonsmoothOptimization.twoPointEstimator f δ x (u : E)) :=
  by
  simp only [NonsmoothOptimization.twoPointEstimator_def]
  exact continuous_const.smul
    (((hf.comp (continuous_const.add (continuous_const.smul continuous_subtype_val))).sub
      (hf.comp (continuous_const.sub (continuous_const.smul continuous_subtype_val)))).smul
      continuous_subtype_val)

private lemma memLp_two_sphere_of_continuous {G : Type*} [NormedAddCommGroup G]
    {ξ : sphere (0 : E) 1 → G} (hξ : Continuous ξ) : MemLp ξ 2 (uniformSphereMeasure E) := by
  obtain ⟨C, hC⟩ := (isCompact_iff_isCompact_univ.1
    (isCompact_sphere (0 : E) 1)).exists_bound_of_continuousOn hξ.continuousOn
  exact MemLp.of_bound hξ.aestronglyMeasurable C (Eventually.of_forall fun u ↦ hC u trivial)

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private lemma nonempty_unitSphere [Nontrivial E] : Nonempty (sphere (0 : E) 1) := by
  obtain ⟨v, hv⟩ := exists_ne (0 : E)
  exact ⟨⟨NormedSpace.normalize v, mem_sphere_zero_iff_norm.2 (NormedSpace.norm_normalize hv)⟩⟩

private lemma integral_stdGaussian_polar_mul (e : sphere (0 : E) 1)
    (ψ : sphere (0 : E) 1 → ℝ) (hψ : Continuous ψ) (ρ : ℝ → ℝ) (hρ : Continuous ρ)
    (hρ0 : ρ 0 = 0) {Φ : E → ℝ} (hΦ0 : Φ 0 = 0)
    (hΦ : ∀ z : E, z ≠ 0 → Φ z = ψ (sphereDirection e z) * ρ ‖z‖) :
    ∫ z, Φ z ∂stdGaussian E =
      (∫ u : sphere (0 : E) 1, ψ u ∂uniformSphereMeasure E) *
        ∫ r : ℝ, ρ r ∂chiMeasure (Module.finrank ℝ E) 1 := by
  have := isProbabilityMeasure_chiMeasure (Nat.cast_nonneg (Module.finrank ℝ E)) one_pos
  have hdecomp (z : E) : Φ z = ψ (sphereDirection e z) * ρ ‖z‖ := by
    by_cases hz : z = 0; · simp [hz, hΦ0, hρ0]
    exact hΦ z hz
  rw [integral_congr_ae (Eventually.of_forall hdecomp)]
  have hmap := (integral_map (μ := stdGaussian E) (φ := fun z : E ↦ (sphereDirection e z, ‖z‖))
    ((measurable_sphereDirection e).prodMk measurable_norm).aemeasurable
    (f := fun p : sphere (0 : E) 1 × ℝ ↦ ψ p.1 * ρ p.2) (by
      rw [stdGaussian_map_sphereDirection_prod_norm e]
      exact ((hψ.comp continuous_fst).mul (hρ.comp continuous_snd)).aestronglyMeasurable)).symm
  rw [hmap, stdGaussian_map_sphereDirection_prod_norm e, integral_prod_mul ψ ρ]

/-- **Lemma `lem:unbias` (single-draw)**: Under `(α, β)`-subgradient growth and `0 < δ`,
`twoPointEstimator f δ x` is an unbiased estimator of `gradient (ballSmoothedFun δ f) x`. -/
theorem integral_twoPointEstimator_eq_gradient {f : E → ℝ} {α : E → ℝ} {β : E → ℝ → ℝ}
    (hf : HasSubgradGrowth f α β) {δ : ℝ} (hδ : 0 < δ) (x : E) :
    ∫ u : sphere (0 : E) 1, NonsmoothOptimization.twoPointEstimator f δ x (u : E)
        ∂uniformSphereMeasure E =
      gradient (NonsmoothOptimization.ballSmoothedFun δ f) x :=
  (NonsmoothOptimization.gradient_ballSmoothedFun_of_continuous
    hf.locallyLipschitz.continuous hδ x).symm

/-- **Lemma `lem:unbias` (mini-batch)**: For `1 ≤ finrank ℝ E`, `0 < δ`, and `0 < B`,
`batchTwoPointEstimator f δ x` is an unbiased estimator of `gradient (ballSmoothedFun δ f) x`. -/
theorem integral_batchTwoPointEstimator_eq_gradient (h1 : 1 ≤ Module.finrank ℝ E)
    {f : E → ℝ} {α : E → ℝ} {β : E → ℝ → ℝ} (hf : HasSubgradGrowth f α β)
    {δ : ℝ} (hδ : 0 < δ) {B : ℕ} (hB : 0 < B) (x : E) :
    ∫ S, batchTwoPointEstimator f δ x S ∂NonsmoothOptimization.uniformSphereBatchMeasure E B =
      gradient (NonsmoothOptimization.ballSmoothedFun δ f) x := by
  have : Nontrivial E := nontrivial_of_finrank_pos (by omega : 0 < Module.finrank ℝ E)
  unfold batchTwoPointEstimator
  rw [NonsmoothOptimization.integral_empiricalAvg_uniformSphereBatchMeasure E hB
      (NonsmoothOptimization.integrable_twoPointEstimator hf.locallyLipschitz.continuous δ x),
    integral_twoPointEstimator_eq_gradient hf hδ x]

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private lemma twoPointEstimator_comp_projClosedBall_eq (f : E → ℝ) {δ : ℝ} (hδ : 0 ≤ δ) (x : E)
    {w : E} (hw : w ∈ sphere (0 : E) 1) :
    NonsmoothOptimization.twoPointEstimator (f ∘ TauCeti.projClosedBall x δ) δ x w =
      NonsmoothOptimization.twoPointEstimator f δ x w := by
  have hw_norm : ‖w‖ = 1 := mem_sphere_zero_iff_norm.1 hw
  have hpos : x + δ • w ∈ closedBall x δ := by
    rw [mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hδ,
      hw_norm, mul_one]
  have hneg : x - δ • w ∈ closedBall x δ := by
    rw [mem_closedBall, dist_eq_norm, sub_sub_cancel_left, norm_neg, norm_smul,
      Real.norm_of_nonneg hδ, hw_norm, mul_one]
  simp [NonsmoothOptimization.twoPointEstimator_def,
    TauCeti.projClosedBall_of_mem_closedBall hpos,
    TauCeti.projClosedBall_of_mem_closedBall hneg]

/-- **Sharp `2 d (α x + β x δ) ^ 2` second-moment bound for `twoPointEstimator`**:
For `1 ≤ finrank ℝ E`, `HasSubgradGrowth f α β`, and `0 < δ`,
`𝔼_{u ~ Unif(S(0, 1))} ‖twoPointEstimator f δ x u‖ ^ 2 ≤ 2 * d * (α x + β x δ) ^ 2`. -/
theorem integral_norm_twoPointEstimator_sq_le_two (h1 : 1 ≤ Module.finrank ℝ E)
    {f : E → ℝ} {α : E → ℝ} {β : E → ℝ → ℝ} (hf : HasSubgradGrowth f α β)
    {δ : ℝ} (hδ : 0 < δ) (x : E) :
    ∫ u : sphere (0 : E) 1, ‖NonsmoothOptimization.twoPointEstimator f δ x (u : E)‖ ^ 2
        ∂uniformSphereMeasure E ≤
      2 * (Module.finrank ℝ E : ℝ) * (α x + β x δ) ^ 2 := by
  have : Nontrivial E := nontrivial_of_finrank_pos (by omega : 0 < Module.finrank ℝ E)
  set d : ℝ := (Module.finrank ℝ E : ℝ)
  set g : E → ℝ := f ∘ TauCeti.projClosedBall x δ
  let M : ℝ≥0 := ⟨α x + β x δ, add_nonneg (hf.alpha_nonneg x) (hf.beta_nonneg x hδ.le)⟩
  have hg : LipschitzWith M g := lipschitzWith_comp_projClosedBall hf x hδ.le
  let KF : ℝ≥0 := ⟨2 * Real.sqrt 2 * δ * (M : ℝ), by positivity⟩
  have hKF : (KF : ℝ) = 2 * Real.sqrt 2 * δ * (α x + β x δ) := rfl
  have hF_lip : LipschitzWith KF (radialTwoPointDiff g δ x) :=
    lipschitzWith_radialTwoPointDiff hg hδ x
  have hF_bd (z : E) : |radialTwoPointDiff g δ x z| ≤ (KF : ℝ) * ‖z‖ := by
    simpa [radialTwoPointDiff, Real.dist_eq, dist_eq_norm] using hF_lip.dist_le_mul z 0
  have hF_Lp : MemLp (radialTwoPointDiff g δ x) 2 (stdGaussian E) :=
    ((IsGaussian.memLp_two_id (μ := stdGaussian E)).norm.const_mul (KF : ℝ)).mono'
      hF_lip.continuous.aestronglyMeasurable (Eventually.of_forall fun z ↦ by
        simpa only [Real.norm_eq_abs, id_eq,
          abs_of_nonneg (mul_nonneg KF.coe_nonneg (norm_nonneg z))] using hF_bd z)
  have hpoinc : ∫ z, radialTwoPointDiff g δ x z ^ 2 ∂stdGaussian E ≤
      8 * δ ^ 2 * (α x + β x δ) ^ 2 := by
    have hv := (poincareInequality_stdGaussian E).variance_le_of_lipschitzWith
      zero_le_one hF_lip hF_Lp
    have hmean : ∫ z, radialTwoPointDiff g δ x z ∂stdGaussian E = 0 := by
      simpa [integral_id_stdGaussian] using
        IsGaussian.integral_comp_sub_eq_zero_of_odd (stdGaussian E) (odd_radialTwoPointDiff g δ x)
    rw [variance_eq_sub hF_Lp, hmean] at hv
    simp only [Pi.pow_apply, one_mul, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
      zero_pow, sub_zero] at hv
    rw [hKF, show (2 * Real.sqrt 2 * δ * (α x + β x δ)) ^ 2 =
        4 * Real.sqrt 2 ^ 2 * δ ^ 2 * (α x + β x δ) ^ 2 by ring, Real.sq_sqrt zero_le_two] at hv
    linarith
  obtain ⟨e⟩ := nonempty_unitSphere (E := E)
  let ψ : sphere (0 : E) 1 → ℝ := fun u ↦ (g (x + δ • (u : E)) - g (x - δ • (u : E))) ^ 2
  have hψ_cont : Continuous ψ :=
    ((hg.continuous.comp (continuous_const.add (continuous_const.smul continuous_subtype_val))).sub
      (hg.continuous.comp
        (continuous_const.sub (continuous_const.smul continuous_subtype_val)))).pow 2
  have hpolar : ∫ z, radialTwoPointDiff g δ x z ^ 2 ∂stdGaussian E =
      d * ∫ u : sphere (0 : E) 1, ψ u ∂uniformSphereMeasure E := by
    rw [integral_stdGaussian_polar_mul e ψ hψ_cont (fun r ↦ r ^ 2) (continuous_pow 2)
        (by norm_num) (by simp [radialTwoPointDiff])
        (fun z hz ↦ by simp [radialTwoPointDiff, ψ, coe_sphereDirection_of_ne_zero e hz]; ring),
      integral_sq_chiMeasure (Nat.cast_nonneg _) one_pos, one_pow, one_mul, mul_comm]
  have hrew (u : sphere (0 : E) 1) :
      ‖NonsmoothOptimization.twoPointEstimator f δ x (u : E)‖ ^ 2 = (d ^ 2 / (4 * δ ^ 2)) * ψ u :=
    by
    rw [← twoPointEstimator_comp_projClosedBall_eq f hδ.le x u.2]
    simp only [NonsmoothOptimization.twoPointEstimator_def, g, ψ, norm_smul,
      norm_eq_of_mem_sphere u, mul_one, Real.norm_eq_abs, mul_pow, sq_abs]; ring
  simp_rw [hrew]; rw [integral_const_mul]
  have hdiv : d * ∫ u : sphere (0 : E) 1, ψ u ∂uniformSphereMeasure E ≤
      8 * δ ^ 2 * (α x + β x δ) ^ 2 := hpolar ▸ hpoinc
  calc (d ^ 2 / (4 * δ ^ 2)) * ∫ u : sphere (0 : E) 1, ψ u ∂uniformSphereMeasure E
      = (d / (4 * δ ^ 2)) * (d * ∫ u : sphere (0 : E) 1, ψ u ∂uniformSphereMeasure E) := by ring
    _ ≤ (d / (4 * δ ^ 2)) * (8 * δ ^ 2 * (α x + β x δ) ^ 2) :=
        mul_le_mul_of_nonneg_left hdiv (by positivity)
    _ = 2 * d * (α x + β x δ) ^ 2 := by field_simp [hδ.ne']; ring

/-- Second-moment bound with constant `9` for `twoPointEstimator f δ x`. -/
theorem integral_norm_twoPointEstimator_sq_le_nine (h1 : 1 ≤ Module.finrank ℝ E)
    {f : E → ℝ} {α : E → ℝ} {β : E → ℝ → ℝ} (hf : HasSubgradGrowth f α β)
    {δ : ℝ} (hδ : 0 < δ) (x : E) :
    ∫ u : sphere (0 : E) 1, ‖NonsmoothOptimization.twoPointEstimator f δ x (u : E)‖ ^ 2
        ∂uniformSphereMeasure E ≤
      9 * (Module.finrank ℝ E : ℝ) * (α x + β x δ) ^ 2 :=
  (integral_norm_twoPointEstimator_sq_le_two h1 hf hδ x).trans <| by
    nlinarith [show 0 ≤ (Module.finrank ℝ E : ℝ) * (α x + β x δ) ^ 2 by positivity]

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private lemma nine_mul_sq_le_estimatorSigmaSq (d : ℕ) {f : E → ℝ} {α : E → ℝ} {β : E → ℝ → ℝ}
    (hf : HasSubgradGrowth f α β) {δ : ℝ} (hδ : 0 < δ) (x : E) :
    9 * (d : ℝ) * (α x + β x δ) ^ 2 ≤ estimatorSigmaSq d δ α β x := by
  unfold estimatorSigmaSq
  have h9 : (9 : ℝ) ≤ 16 * Real.sqrt (2 * Real.pi) := by
    have hsq : (9 : ℝ) ^ 2 ≤ (16 * Real.sqrt (2 * Real.pi)) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (by positivity)]; nlinarith [Real.pi_gt_three]
    nlinarith [Real.sqrt_nonneg (2 * Real.pi)]
  have hβ : α x + β x δ ≤ α x + β x (2 * δ) :=
    add_le_add_right
      (hf.monotoneOn_beta x (mem_Ici.2 hδ.le) (mem_Ici.2 (by positivity)) (by linarith)) _
  have hsq_le : (α x + β x δ) ^ 2 ≤ (α x + β x (2 * δ)) ^ 2 :=
    pow_le_pow_left₀ (add_nonneg (hf.alpha_nonneg x) (hf.beta_nonneg x hδ.le)) hβ 2
  exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h9 (Nat.cast_nonneg d))
    (sq_nonneg _)).trans (mul_le_mul_of_nonneg_left hsq_le (by positivity))

/-- **Lemma `lem:variance` (single-draw `B = 1`)**: Second-moment bound
`𝔼 ‖twoPointEstimator f δ x u‖ ^ 2 ≤ estimatorSigmaSq (finrank ℝ E) δ α β x`. -/
theorem integral_norm_twoPointEstimator_sq_le_sigmaSq (h1 : 1 ≤ Module.finrank ℝ E)
    {f : E → ℝ} {α : E → ℝ} {β : E → ℝ → ℝ} (hf : HasSubgradGrowth f α β)
    {δ : ℝ} (hδ : 0 < δ) (x : E) :
    ∫ u : sphere (0 : E) 1, ‖NonsmoothOptimization.twoPointEstimator f δ x (u : E)‖ ^ 2
        ∂uniformSphereMeasure E ≤
      estimatorSigmaSq (Module.finrank ℝ E) δ α β x :=
  (integral_norm_twoPointEstimator_sq_le_nine h1 hf hδ x).trans
    (nine_mul_sq_le_estimatorSigmaSq (Module.finrank ℝ E) hf hδ x)

/-- **Repaired Lemma `lem:variance` (centered mini-batch variance, sharp constant `2`)**:
`𝔼 ‖batchTwoPointEstimator f δ x S - ∇ f_δ(x)‖ ^ 2 ≤ 2 * d * (α x + β x δ) ^ 2 / B`. -/
theorem integral_norm_batchTwoPointEstimator_sub_gradient_sq_le_two
    (h1 : 1 ≤ Module.finrank ℝ E) {f : E → ℝ} {α : E → ℝ} {β : E → ℝ → ℝ}
    (hf : HasSubgradGrowth f α β) {δ : ℝ} (hδ : 0 < δ) {B : ℕ} (hB : 0 < B) (x : E) :
    ∫ S, ‖batchTwoPointEstimator f δ x S -
          gradient (NonsmoothOptimization.ballSmoothedFun δ f) x‖ ^ 2
        ∂NonsmoothOptimization.uniformSphereBatchMeasure E B ≤
      2 * (Module.finrank ℝ E : ℝ) * (α x + β x δ) ^ 2 / B := by
  have : Nontrivial E := nontrivial_of_finrank_pos (by omega : 0 < Module.finrank ℝ E)
  have hξ_lp := memLp_two_sphere_of_continuous
    (continuous_sphere_twoPointEstimator hf.locallyLipschitz.continuous δ x)
  rw [← integral_twoPointEstimator_eq_gradient hf hδ x]; unfold batchTwoPointEstimator
  rw [NonsmoothOptimization.integral_norm_empiricalAvg_sub_mean_sq_uniformSphereBatchMeasure
    E hB hξ_lp, div_eq_mul_inv, mul_comm _ (B : ℝ)⁻¹]
  exact mul_le_mul_of_nonneg_left
    ((NonsmoothOptimization.integral_norm_sub_mean_sq_le hξ_lp).trans
      (integral_norm_twoPointEstimator_sq_le_two h1 hf hδ x))
    (inv_nonneg.2 (Nat.cast_nonneg B))

/-- **Repaired Lemma `lem:variance` (centered mini-batch variance, constant `9`)**:
`𝔼 ‖batchTwoPointEstimator f δ x S - ∇ f_δ(x)‖ ^ 2 ≤ 9 * d * (α x + β x δ) ^ 2 / B`. -/
theorem integral_norm_batchTwoPointEstimator_sub_gradient_sq_le
    (h1 : 1 ≤ Module.finrank ℝ E) {f : E → ℝ} {α : E → ℝ} {β : E → ℝ → ℝ}
    (hf : HasSubgradGrowth f α β) {δ : ℝ} (hδ : 0 < δ) {B : ℕ} (hB : 0 < B) (x : E) :
    ∫ S, ‖batchTwoPointEstimator f δ x S -
          gradient (NonsmoothOptimization.ballSmoothedFun δ f) x‖ ^ 2
        ∂NonsmoothOptimization.uniformSphereBatchMeasure E B ≤
      9 * (Module.finrank ℝ E : ℝ) * (α x + β x δ) ^ 2 / B :=
  (integral_norm_batchTwoPointEstimator_sub_gradient_sq_le_two h1 hf hδ hB x).trans <|
    div_le_div_of_nonneg_right
      (by nlinarith [show 0 ≤ (Module.finrank ℝ E : ℝ) * (α x + β x δ) ^ 2 by positivity])
      (Nat.cast_nonneg B)

/-- **Repaired Lemma `lem:variance` (centered mini-batch variance with `estimatorSigmaSq`)**:
`𝔼 ‖batchTwoPointEstimator f δ x S - ∇ f_δ(x)‖ ^ 2 ≤ estimatorSigmaSq (finrank ℝ E) δ α β x / B`. -/
theorem integral_norm_batchTwoPointEstimator_sub_gradient_sq_le_sigmaSq
    (h1 : 1 ≤ Module.finrank ℝ E) {f : E → ℝ} {α : E → ℝ} {β : E → ℝ → ℝ}
    (hf : HasSubgradGrowth f α β) {δ : ℝ} (hδ : 0 < δ) {B : ℕ} (hB : 0 < B) (x : E) :
    ∫ S, ‖batchTwoPointEstimator f δ x S -
          gradient (NonsmoothOptimization.ballSmoothedFun δ f) x‖ ^ 2
        ∂NonsmoothOptimization.uniformSphereBatchMeasure E B ≤
      estimatorSigmaSq (Module.finrank ℝ E) δ α β x / B :=
  (integral_norm_batchTwoPointEstimator_sub_gradient_sq_le h1 hf hδ hB x).trans
    (div_le_div_of_nonneg_right
      (nine_mul_sq_le_estimatorSigmaSq (Module.finrank ℝ E) hf hδ x) (Nat.cast_nonneg B))

end UnbiasednessAndVariance

/-! ### 4. Polar Gaussian Norm Bounds, Spherical Concentration, and Estimator Norm Tail -/

section SphericalConcentration

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- Positivity of the polar Gaussian radius threshold `√(d - 1) - √(2 * log 2)` for `d ≥ 3`. -/
theorem sqrt_sub_one_sub_sqrt_two_mul_log_two_pos {d : ℕ} (h3 : 3 ≤ d) :
    0 < Real.sqrt ((d : ℝ) - 1) - Real.sqrt (2 * Real.log 2) := by
  have hlog2 : Real.log 2 < 1 := (Real.log_lt_iff_lt_exp zero_lt_two).2
    (by linarith [Real.add_one_lt_exp (one_ne_zero : (1 : ℝ) ≠ 0)])
  have hd_ge : (3 : ℝ) ≤ (d : ℝ) := Nat.ofNat_le_cast.2 h3
  exact sub_pos.2 <| Real.sqrt_lt_sqrt (by positivity) (by linarith)

/-- **Gaussian norm expectation lower bound**: for `1 ≤ finrank ℝ E`,
`√(d - 1) ≤ ∫ z, ‖z‖ ∂stdGaussian E`. -/
theorem sqrt_sub_one_le_integral_norm_stdGaussian (h1 : 1 ≤ Module.finrank ℝ E) :
    Real.sqrt ((Module.finrank ℝ E : ℝ) - 1) ≤ ∫ z, ‖z‖ ∂stdGaussian E := by
  set d : ℝ := (Module.finrank ℝ E : ℝ)
  have hd1 : 0 ≤ d - 1 := sub_nonneg.2 (Nat.one_le_cast.2 h1)
  have hLp : MemLp (fun z : E ↦ ‖z‖) 2 (stdGaussian E) :=
    (IsGaussian.memLp_two_id (μ := stdGaussian E)).norm
  have hvar := (poincareInequality_stdGaussian E).variance_le_of_lipschitzWith
    zero_le_one lipschitzWith_one_norm_fun hLp
  rw [variance_eq_sub hLp] at hvar
  have hsq_int : ∫ z, ‖z‖ ^ 2 ∂stdGaussian E = d := by
    have hmap := integral_map (μ := stdGaussian E) (φ := fun z : E ↦ ‖z‖)
      measurable_norm.aemeasurable (f := fun r : ℝ ↦ r ^ 2) (continuous_pow 2).aestronglyMeasurable
    rw [stdGaussian_map_norm E, integral_sq_chiMeasure (Nat.cast_nonneg _) one_pos,
      one_pow, one_mul] at hmap
    exact hmap.symm
  simp only [Pi.pow_apply, NNReal.coe_one, one_pow, mul_one] at hvar; rw [hsq_int] at hvar
  have hsq_le : Real.sqrt (d - 1) ^ 2 ≤ (∫ z, ‖z‖ ∂stdGaussian E) ^ 2 := by
    rw [Real.sq_sqrt hd1]; linarith
  exact (Real.sqrt_sq (Real.sqrt_nonneg _)).symm.trans_le <|
    (Real.sqrt_le_sqrt hsq_le).trans_eq (Real.sqrt_sq (integral_nonneg fun z ↦ norm_nonneg z))

/-- **Gaussian radius median-type lower tail**: for `1 ≤ finrank ℝ E`,
`(stdGaussian E).real {z | √(d - 1) - √(2 * log 2) ≤ ‖z‖} ≥ 1 / 2`. -/
theorem half_le_measureReal_stdGaussian_norm_ge (h1 : 1 ≤ Module.finrank ℝ E) :
    (1 / 2 : ℝ) ≤ (stdGaussian E).real
      {z | Real.sqrt ((Module.finrank ℝ E : ℝ) - 1) - Real.sqrt (2 * Real.log 2) ≤ ‖z‖} := by
  set r₀ : ℝ := Real.sqrt ((Module.finrank ℝ E : ℝ) - 1) - Real.sqrt (2 * Real.log 2)
  set t : ℝ := Real.sqrt (2 * Real.log 2)
  have hlog2_nn : 0 ≤ 2 * Real.log 2 := mul_nonneg zero_le_two (Real.log_nonneg one_le_two)
  have hlip_neg : LipschitzWith 1 (fun z : E ↦ -‖z‖) :=
    LipschitzWith.of_dist_le_mul fun x y ↦ by
      rw [NNReal.coe_one, one_mul, Real.dist_eq, dist_eq_norm,
        show -‖x‖ - -‖y‖ = ‖y‖ - ‖x‖ by ring, abs_sub_comm]; exact abs_norm_sub_norm_le x y
  have htail := measureReal_stdGaussian_sub_integral_ge_le_of_lipschitzWith
    hlip_neg (Real.sqrt_nonneg (2 * Real.log 2))
  have hexp : Real.exp (-t ^ 2 / (2 * ((1 : ℝ≥0) : ℝ) ^ 2)) = 1 / 2 := by
    rw [NNReal.coe_one, Real.sq_sqrt hlog2_nn,
      show -(2 * Real.log 2) / (2 * 1 ^ 2) = -Real.log 2 by ring,
      Real.exp_neg, Real.exp_log zero_lt_two]; norm_num
  rw [hexp] at htail
  have hmean_le := sqrt_sub_one_le_integral_norm_stdGaussian h1
  set S : Set E := {z : E | r₀ ≤ ‖z‖}
  have hsub : Sᶜ ⊆ {z : E | t ≤ -‖z‖ - ∫ y, -‖y‖ ∂stdGaussian E} := fun z hz ↦ by
    rw [mem_compl_iff, mem_ofPred_eq, not_le] at hz
    rw [mem_ofPred_eq, integral_neg]; dsimp only [r₀, t] at hz ⊢; linarith
  have hcompl_le : (stdGaussian E).real Sᶜ ≤ 1 / 2 := (measureReal_mono hsub).trans htail
  have huniv : (1 : ℝ) ≤ (stdGaussian E).real S + (stdGaussian E).real Sᶜ :=
    probReal_univ.symm.trans_le <| (union_compl_self S) ▸ measureReal_union_le S Sᶜ
  linarith

private lemma measureReal_uniformSphereMeasure_le_two_mul_stdGaussian
    (h3 : 3 ≤ Module.finrank ℝ E) (e : sphere (0 : E) 1) {A : Set (sphere (0 : E) 1)}
    (hA : MeasurableSet A) :
    (uniformSphereMeasure E).real A ≤
      2 * (stdGaussian E).real
        ((fun z : E ↦ (sphereDirection e z, ‖z‖)) ⁻¹'
          (A ×ˢ Ici (Real.sqrt ((Module.finrank ℝ E : ℝ) - 1) - Real.sqrt (2 * Real.log 2)))) := by
  set d : ℝ := (Module.finrank ℝ E : ℝ)
  set r₀ : ℝ := Real.sqrt (d - 1) - Real.sqrt (2 * Real.log 2)
  have := isProbabilityMeasure_chiMeasure (Nat.cast_nonneg (Module.finrank ℝ E)) one_pos
  have hΦ : Measurable (fun z : E ↦ (sphereDirection e z, ‖z‖)) :=
    (measurable_sphereDirection e).prodMk measurable_norm
  have hprod_eq : (stdGaussian E).real ((fun z : E ↦ (sphereDirection e z, ‖z‖)) ⁻¹'
      (A ×ˢ Ici r₀)) = (uniformSphereMeasure E).real A * (chiMeasure d 1).real (Ici r₀) := by
    have hm := congrArg (fun μ : Measure (sphere (0 : E) 1 × ℝ) ↦ (μ (A ×ˢ Ici r₀)).toReal)
      (stdGaussian_map_sphereDirection_prod_norm e)
    rw [Measure.map_apply hΦ (hA.prod measurableSet_Ici), Measure.prod_prod,
      ENNReal.toReal_mul, ← measureReal_def, ← measureReal_def, ← measureReal_def] at hm
    exact hm
  have hrad_ge : (1 / 2 : ℝ) ≤ (chiMeasure d 1).real (Ici r₀) := by
    have hm := congrArg (fun μ : Measure ℝ ↦ μ.real (Ici r₀)) (stdGaussian_map_norm E)
    rw [map_measureReal_apply measurable_norm measurableSet_Ici] at hm
    exact hm ▸ half_le_measureReal_stdGaussian_norm_ge (by omega)
  nlinarith [hprod_eq, measureReal_nonneg (μ := uniformSphereMeasure E) (s := A)]

/-- **Spherical Lipschitz concentration via polar Gaussian LSI**: for `3 ≤ finrank ℝ E`, every
`K`-Lipschitz function `h : E → ℝ`, and `0 ≤ θ`,
`ℙ_{u ~ Unif(S(0, 1))}(|h u - 𝔼 h| ≥ θ) ≤ 4 * exp(-(√(d - 1) - √(2 log 2))^2 * θ^2 / (16 K^2))`. -/
theorem measureReal_uniformSphereMeasure_abs_sub_integral_ge_le
    (h3 : 3 ≤ Module.finrank ℝ E) {K : ℝ≥0} {h : E → ℝ} (hh : LipschitzWith K h)
    {θ : ℝ} (hθ : 0 ≤ θ) :
    (uniformSphereMeasure E).real
        {u : sphere (0 : E) 1 |
          θ ≤ |h (u : E) - ∫ v : sphere (0 : E) 1, h (v : E) ∂uniformSphereMeasure E|} ≤
      4 * Real.exp
        (-(Real.sqrt ((Module.finrank ℝ E : ℝ) - 1) - Real.sqrt (2 * Real.log 2)) ^ 2 * θ ^ 2 /
          (16 * (K : ℝ) ^ 2)) := by
  have : Nontrivial E := nontrivial_of_finrank_pos (by omega : 0 < Module.finrank ℝ E)
  set r₀ : ℝ := Real.sqrt ((Module.finrank ℝ E : ℝ) - 1) - Real.sqrt (2 * Real.log 2)
  have hr₀_pos : 0 < r₀ := sqrt_sub_one_sub_sqrt_two_mul_log_two_pos h3
  set μS := uniformSphereMeasure E; set c : ℝ := ∫ v : sphere (0 : E) 1, h (v : E) ∂μS
  have hhS_cont : Continuous (fun v : sphere (0 : E) 1 ↦ h (v : E)) :=
    hh.continuous.comp continuous_subtype_val
  have hhS_int : Integrable (fun v : sphere (0 : E) 1 ↦ h (v : E)) μS :=
    (memLp_two_sphere_of_continuous hhS_cont).integrable one_le_two
  let Φ : E → ℝ := fun z ↦ ‖z‖ * (h (NormedSpace.normalize z) - c)
  let KΦ : ℝ≥0 := ⟨2 * Real.sqrt 2 * (K : ℝ), by positivity⟩
  have hKΦ : (KΦ : ℝ) = 2 * Real.sqrt 2 * (K : ℝ) := rfl
  have hΦ_lip : LipschitzWith KΦ Φ := by
    refine LipschitzWith.of_dist_le_mul fun z₁ z₂ ↦ ?_
    rw [Real.dist_eq, dist_eq_norm]
    change |Φ z₁ - Φ z₂| ≤ (2 * Real.sqrt 2 * (K : ℝ)) * ‖z₁ - z₂‖
    rw [show 2 * Real.sqrt 2 * (K : ℝ) = Real.sqrt 2 * (2 * (K : ℝ)) by ring]
    exact abs_norm_mul_comp_normalize_sub_le (fun u ↦ h u - c) (2 * (K : ℝ)) (by positivity)
      (fun u hu ↦ by
        rw [show h u - c = ∫ v : sphere (0 : E) 1, (h u - h (v : E)) ∂μS by
          rw [integral_sub (integrable_const _) hhS_int, integral_const, probReal_univ, one_smul],
          ← Real.norm_eq_abs]
        refine (norm_integral_le_of_norm_le (integrable_const (2 * (K : ℝ)))
          (Eventually.of_forall fun v ↦ ?_)).trans_eq (by simp)
        rw [Real.norm_eq_abs, ← Real.dist_eq]
        refine (hh.dist_le_mul u (v : E)).trans ?_
        rw [dist_eq_norm]
        have htri : ‖u - (v : E)‖ ≤ 2 :=
          (norm_sub_le _ _).trans_eq (by rw [hu, norm_eq_of_mem_sphere v]; norm_num)
        nlinarith [K.coe_nonneg])
      (fun u₁ u₂ _ _ ↦ by
        rw [show (h u₁ - c) - (h u₂ - c) = h u₁ - h u₂ by ring]
        have hl := hh.dist_le_mul u₁ u₂; rw [Real.dist_eq, dist_eq_norm] at hl
        nlinarith [K.coe_nonneg, norm_nonneg (u₁ - u₂)]) z₁ z₂
  obtain ⟨e⟩ := nonempty_unitSphere (E := E)
  have hΦ_mean : ∫ z, Φ z ∂stdGaussian E = 0 := by
    rw [integral_stdGaussian_polar_mul e (fun u ↦ h (u : E) - c)
      (hhS_cont.sub continuous_const) id continuous_id rfl
      (by simp [Φ]) (fun z hz ↦ by simp [Φ, coe_sphereDirection_of_ne_zero e hz]; ring)]
    rw [integral_sub hhS_int (integrable_const c), integral_const, probReal_univ, one_smul,
      sub_self, zero_mul]
  set A : Set (sphere (0 : E) 1) := {u : sphere (0 : E) 1 | θ ≤ |h (u : E) - c|}
  have hA_meas : MeasurableSet A :=
    (isClosed_le continuous_const (continuous_abs.comp (hhS_cont.sub continuous_const)))
      |>.measurableSet
  have hsub : (fun z : E ↦ (sphereDirection e z, ‖z‖)) ⁻¹' (A ×ˢ Ici r₀) ⊆
      {z : E | r₀ * θ ≤ |Φ z - ∫ y, Φ y ∂stdGaussian E|} := fun z ⟨hzA, hzr⟩ ↦ by
    rw [mem_Ici] at hzr; rw [mem_ofPred_eq] at hzA ⊢
    have hz_ne : z ≠ 0 := norm_ne_zero_iff.1 (hr₀_pos.trans_le hzr).ne'
    rw [hΦ_mean, sub_zero]; dsimp only [Φ]
    rw [← coe_sphereDirection_of_ne_zero e hz_ne, abs_mul, abs_of_nonneg (norm_nonneg z)]
    exact mul_le_mul hzr hzA hθ (norm_nonneg z)
  have hlsi := measureReal_stdGaussian_abs_sub_integral_ge_le_of_lipschitzWith
    hΦ_lip (mul_nonneg hr₀_pos.le hθ)
  have hexp_eq : -(r₀ * θ) ^ 2 / (2 * (KΦ : ℝ) ^ 2) = -r₀ ^ 2 * θ ^ 2 / (16 * (K : ℝ) ^ 2) := by
    rw [hKΦ, show 2 * (2 * Real.sqrt 2 * (K : ℝ)) ^ 2 =
        8 * Real.sqrt 2 ^ 2 * (K : ℝ) ^ 2 by ring, Real.sq_sqrt zero_le_two]; ring
  calc μS.real A
      ≤ 2 * (stdGaussian E).real ((fun z : E ↦ (sphereDirection e z, ‖z‖)) ⁻¹' (A ×ˢ Ici r₀)) :=
        measureReal_uniformSphereMeasure_le_two_mul_stdGaussian h3 e hA_meas
    _ ≤ 2 * (2 * Real.exp (-(r₀ * θ) ^ 2 / (2 * (KΦ : ℝ) ^ 2))) :=
        mul_le_mul_of_nonneg_left ((measureReal_mono hsub).trans hlsi) zero_le_two
    _ = 4 * Real.exp (-r₀ ^ 2 * θ ^ 2 / (16 * (K : ℝ) ^ 2)) := by rw [hexp_eq]; ring

/-- **High-probability sub-Gaussian norm tail for `twoPointEstimator`**: for `3 ≤ finrank ℝ E`,
`HasSubgradGrowth f α β`, `0 < δ`, and `0 ≤ θ`,
`ℙ_{u ~ Unif(S(0, 1))}(‖twoPointEstimator f δ x u‖ ≥ θ) ≤
  4 * exp(-(√(d - 1) - √(2 log 2))^2 * θ^2 / (4 d^2 (α x + β x δ)^2))`. -/
theorem measureReal_twoPointEstimator_norm_ge_le (h3 : 3 ≤ Module.finrank ℝ E)
    {f : E → ℝ} {α : E → ℝ} {β : E → ℝ → ℝ} (hf : HasSubgradGrowth f α β)
    {δ : ℝ} (hδ : 0 < δ) (x : E) {θ : ℝ} (hθ : 0 ≤ θ) :
    (uniformSphereMeasure E).real
        {u : sphere (0 : E) 1 |
          θ ≤ ‖NonsmoothOptimization.twoPointEstimator f δ x (u : E)‖} ≤
      4 * Real.exp
        (-(Real.sqrt ((Module.finrank ℝ E : ℝ) - 1) - Real.sqrt (2 * Real.log 2)) ^ 2 * θ ^ 2 /
          (4 * (Module.finrank ℝ E : ℝ) ^ 2 * (α x + β x δ) ^ 2)) := by
  have : Nontrivial E := nontrivial_of_finrank_pos (by omega : 0 < Module.finrank ℝ E)
  set d : ℝ := (Module.finrank ℝ E : ℝ); have hd_pos : 0 < d := Nat.cast_pos.2 (by omega)
  set r₀ : ℝ := Real.sqrt (d - 1) - Real.sqrt (2 * Real.log 2)
  have hr₀_pos : 0 < r₀ := sqrt_sub_one_sub_sqrt_two_mul_log_two_pos h3
  set g : E → ℝ := f ∘ TauCeti.projClosedBall x δ
  let M : ℝ≥0 := ⟨α x + β x δ, add_nonneg (hf.alpha_nonneg x) (hf.beta_nonneg x hδ.le)⟩
  have hg : LipschitzWith M g := lipschitzWith_comp_projClosedBall hf x hδ.le
  let KF : ℝ≥0 := ⟨2 * Real.sqrt 2 * δ * (M : ℝ), by positivity⟩
  have hKF : (KF : ℝ) = 2 * Real.sqrt 2 * δ * (α x + β x δ) := rfl
  have hF_lip : LipschitzWith KF (radialTwoPointDiff g δ x) :=
    lipschitzWith_radialTwoPointDiff hg hδ x
  have hF_mean : ∫ z, radialTwoPointDiff g δ x z ∂stdGaussian E = 0 := by
    simpa [integral_id_stdGaussian] using
      IsGaussian.integral_comp_sub_eq_zero_of_odd (stdGaussian E) (odd_radialTwoPointDiff g δ x)
  obtain ⟨e⟩ := nonempty_unitSphere (E := E)
  set A : Set (sphere (0 : E) 1) :=
    {u : sphere (0 : E) 1 | θ ≤ ‖NonsmoothOptimization.twoPointEstimator f δ x (u : E)‖}
  have hA_meas : MeasurableSet A :=
    (isClosed_le continuous_const
      (continuous_sphere_twoPointEstimator hf.locallyLipschitz.continuous δ x).norm).measurableSet
  set ε : ℝ := r₀ * (2 * δ / d) * θ
  have hsub : (fun z : E ↦ (sphereDirection e z, ‖z‖)) ⁻¹' (A ×ˢ Ici r₀) ⊆
      {z : E | ε ≤ |radialTwoPointDiff g δ x z - ∫ y, radialTwoPointDiff g δ x y ∂stdGaussian E|} :=
    fun z ⟨hzA, hzr⟩ ↦ by
      rw [mem_Ici] at hzr; rw [mem_ofPred_eq] at hzA ⊢
      have hz_ne : z ≠ 0 := norm_ne_zero_iff.1 (hr₀_pos.trans_le hzr).ne'
      set u := sphereDirection e z
      have hnorm_est : |g (x + δ • (u : E)) - g (x - δ • (u : E))| =
          (2 * δ / d) * ‖NonsmoothOptimization.twoPointEstimator f δ x (u : E)‖ := by
        rw [← twoPointEstimator_comp_projClosedBall_eq f hδ.le x u.2,
          NonsmoothOptimization.twoPointEstimator_def, norm_smul, norm_smul,
          norm_eq_of_mem_sphere u, mul_one,
          Real.norm_of_nonneg (by positivity : 0 ≤ (Module.finrank ℝ E : ℝ) / (2 * δ)),
          Real.norm_eq_abs]
        dsimp only [g, d]; field_simp [hδ.ne', hd_pos.ne']
      rw [hF_mean, sub_zero]; dsimp only [radialTwoPointDiff, ε]
      rw [← coe_sphereDirection_of_ne_zero e hz_ne, abs_mul, abs_of_nonneg (norm_nonneg z),
        hnorm_est, mul_assoc]
      exact mul_le_mul hzr (mul_le_mul_of_nonneg_left hzA (by positivity))
        (by positivity) (norm_nonneg z)
  have hlsi := measureReal_stdGaussian_abs_sub_integral_ge_le_of_lipschitzWith
    hF_lip (by positivity : 0 ≤ ε)
  have hexp_eq : -ε ^ 2 / (2 * (KF : ℝ) ^ 2) =
      -r₀ ^ 2 * θ ^ 2 / (4 * d ^ 2 * (α x + β x δ) ^ 2) := by
    rw [hKF]; set c : ℝ := 4 * δ ^ 2 / d ^ 2; have hc_ne : c ≠ 0 := by positivity
    have hnum : -ε ^ 2 = c * (-r₀ ^ 2 * θ ^ 2) := by dsimp only [ε, c]; ring
    have hden : 2 * (2 * Real.sqrt 2 * δ * (α x + β x δ)) ^ 2 =
        c * (4 * d ^ 2 * (α x + β x δ) ^ 2) := by
      dsimp only [c]
      rw [show (2 * Real.sqrt 2 * δ * (α x + β x δ)) ^ 2 =
          4 * Real.sqrt 2 ^ 2 * δ ^ 2 * (α x + β x δ) ^ 2 by ring, Real.sq_sqrt zero_le_two]
      field_simp [hd_pos.ne']; ring
    rw [hnum, hden, mul_div_mul_left _ _ hc_ne]
  calc (uniformSphereMeasure E).real A
      ≤ 2 * (stdGaussian E).real ((fun z : E ↦ (sphereDirection e z, ‖z‖)) ⁻¹' (A ×ˢ Ici r₀)) :=
        measureReal_uniformSphereMeasure_le_two_mul_stdGaussian h3 e hA_meas
    _ ≤ 2 * (2 * Real.exp (-ε ^ 2 / (2 * (KF : ℝ) ^ 2))) :=
        mul_le_mul_of_nonneg_left ((measureReal_mono hsub).trans hlsi) zero_le_two
    _ = 4 * Real.exp (-r₀ ^ 2 * θ ^ 2 / (4 * d ^ 2 * (α x + β x δ) ^ 2)) := by rw [hexp_eq]; ring

private lemma preimage_one_mul_sqrt_Ici {r : ℝ} (hr : 0 < r) :
    (fun x : ℝ ↦ 1 * Real.sqrt x) ⁻¹' Ici (Real.sqrt r) = Ici r := by
  ext x
  simp only [mem_preimage, mem_Ici, one_mul]
  constructor
  · intro hx
    by_cases hx0 : x ≤ 0
    · rw [Real.sqrt_eq_zero_of_nonpos hx0] at hx
      exact absurd (Real.sqrt_pos.2 hr) (not_lt.2 hx)
    · have hnn : 0 ≤ x := le_of_not_ge hx0
      have hsq := pow_le_pow_left₀ (Real.sqrt_nonneg r) hx 2
      rwa [Real.sq_sqrt hr.le, Real.sq_sqrt hnn] at hsq
  · exact Real.sqrt_le_sqrt

private lemma one_sub_mul_exp_two_mul_le_one_add {t : ℝ} (ht : 0 ≤ t) :
    (1 - t) * Real.exp (2 * t) ≤ 1 + t := by
  let φ : ℝ → ℝ := fun s ↦ (1 + s) * Real.exp (-(2 * s)) - (1 - s)
  have hderiv (s : ℝ) : HasDerivAt φ (1 - (1 + 2 * s) * Real.exp (-(2 * s))) s := by
    have h1 : HasDerivAt (fun s : ℝ ↦ 1 + s) 1 s := (hasDerivAt_id s).const_add 1
    have h2 : HasDerivAt (fun s : ℝ ↦ Real.exp (-(2 * s)))
        (Real.exp (-(2 * s)) * (-2)) s := by
      simpa using ((hasDerivAt_id s).const_mul 2).neg.exp
    have h3 : HasDerivAt (fun s : ℝ ↦ 1 - s) (-1) s := by
      simpa using (hasDerivAt_id s).const_sub 1
    convert (h1.mul h2).sub h3 using 1; ring
  have hmono : Monotone φ := monotone_of_deriv_nonneg
    (fun s ↦ (hderiv s).differentiableAt) fun s ↦ by
    rw [(hderiv s).deriv, sub_nonneg]
    have hexp := mul_le_mul_of_nonneg_right (Real.add_one_le_exp (2 * s))
      (Real.exp_pos (-(2 * s))).le
    have h1 : Real.exp (2 * s) * Real.exp (-(2 * s)) = 1 := by
      rw [← Real.exp_add]; simp
    linarith
  have hφ0 : φ 0 ≤ φ t := hmono ht
  have hle : 1 - t ≤ (1 + t) * Real.exp (-(2 * t)) := by
    dsimp only [φ] at hφ0; simp at hφ0; linarith
  have hexp :
      (1 - t) * Real.exp (2 * t) ≤ ((1 + t) * Real.exp (-(2 * t))) * Real.exp (2 * t) :=
    mul_le_mul_of_nonneg_right hle (Real.exp_pos (2 * t)).le
  rwa [mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one] at hexp

/-- **Sharp chi lower tail at `√(d - 2)`**: for `3 ≤ d`,
`(chiMeasure d 1).real (Ici (√(d - 2))) ≥ 1 / 2`. -/
theorem half_le_chiMeasure_Ici_sqrt_sub_two {d : ℕ} (h3 : 3 ≤ d) :
    (1 / 2 : ℝ) ≤ (chiMeasure (d : ℝ) 1).real (Ici (Real.sqrt ((d : ℝ) - 2))) := by
  have hd_ge : (3 : ℝ) ≤ (d : ℝ) := Nat.ofNat_le_cast.2 h3
  set a : ℝ := (d : ℝ) / 2
  set m : ℝ := a - 1
  have ha : 0 < a := by dsimp only [a]; linarith
  have hm : 0 < m := by dsimp only [m, a]; linarith
  have hd2_pos : 0 < (d : ℝ) - 2 := by linarith
  have h2m : 2 * m = (d : ℝ) - 2 := by dsimp only [m, a]; ring
  have hchi_eq : (chiMeasure (d : ℝ) 1).real (Ici (Real.sqrt ((d : ℝ) - 2))) =
      (gammaMeasure a 1).real (Ici m) := by
    have hpre1 := preimage_one_mul_sqrt_Ici hd2_pos
    have hmeas1 : Measurable (fun x : ℝ ↦ 1 * Real.sqrt x) :=
      (continuous_const.mul Real.continuous_sqrt).measurable
    have hpre2 : ((1 / 2 : ℝ) * ·) ⁻¹' Ici m = Ici ((d : ℝ) - 2) := by
      ext x; simp only [mem_preimage, mem_Ici]; constructor <;> intro hx <;> linarith
    have hgam := congrArg (fun μ : Measure ℝ ↦ μ.real (Ici m))
      (gammaMeasure_map_const_mul (a := a) (r := 1 / 2) (c := 1 / 2) (by norm_num))
    rw [div_self (by norm_num : (1 / 2 : ℝ) ≠ 0),
      map_measureReal_apply (measurable_const_mul _) measurableSet_Ici, hpre2] at hgam
    dsimp only [a] at hgam
    rw [chiMeasure_eq_map_gammaMeasure (by linarith) one_pos,
      map_measureReal_apply hmeas1 measurableSet_Ici, hpre1]
    dsimp only [a]; exact hgam
  rw [hchi_eq]
  have hp : IsProbabilityMeasure (gammaMeasure a 1) := isProbabilityMeasure_gammaMeasure ha one_pos
  have hint_pos : IntervalIntegrable (fun t : ℝ ↦ t ^ m * Real.exp (-t)) volume 0 (2 * m) := by
    simpa using intervalIntegrable_rpow_mul_exp_neg (p := m) (by linarith) 0 (2 * m)
  have hint1 : IntervalIntegrable (fun t : ℝ ↦ t ^ m * Real.exp (-t)) volume 0 m :=
    hint_pos.mono_set (uIcc_subset_uIcc_left (mem_uIcc_of_le (by linarith) (by linarith)))
  have hleft_int : (gammaMeasure a 1).real (Iio m) ≤
      (∫ u in (0 : ℝ)..m, (m - u) ^ m * Real.exp (-(m - u))) / Real.Gamma a := by
    refine (measureReal_mono Iio_subset_Iic_self).trans_eq ?_
    rw [measureReal_Iic_gammaMeasure ha one_pos m, one_mul, regularizedGamma_eq_div,
      lowerIncompleteGamma_eq_integral hm.le, show a - 1 = m by rfl]
    have hch := intervalIntegral.integral_comp_sub_left (a := 0) (b := m)
      (fun t : ℝ ↦ t ^ m * Real.exp (-t)) m
    rw [sub_self, sub_zero] at hch
    rw [← hch]
  have hright_int :
      (∫ u in (0 : ℝ)..m, (m + u) ^ m * Real.exp (-(m + u))) / Real.Gamma a ≤
        (gammaMeasure a 1).real (Ici m) := by
    have hioc_le : (gammaMeasure a 1).real (Ioc m (2 * m)) ≤ (gammaMeasure a 1).real (Ici m) :=
      measureReal_mono fun _ hx ↦ hx.1.le
    refine le_trans ?_ hioc_le
    rw [measureReal_Ioc_gammaMeasure ha one_pos (by linarith : m ≤ 2 * m), one_mul, one_mul,
      regularizedGamma_eq_div, regularizedGamma_eq_div, ← sub_div,
      lowerIncompleteGamma_eq_integral (by linarith : 0 ≤ 2 * m),
      lowerIncompleteGamma_eq_integral hm.le, show a - 1 = m by rfl]
    have hsub := intervalIntegral.integral_interval_sub_left hint_pos hint1
    have hch := intervalIntegral.integral_comp_add_left (a := 0) (b := m)
      (fun t : ℝ ↦ t ^ m * Real.exp (-t)) m
    rw [add_zero, show m + m = 2 * m by ring] at hch
    rw [hsub, ← hch]
  have hpt : ∀ u ∈ Icc (0 : ℝ) m,
      (m - u) ^ m * Real.exp (-(m - u)) ≤ (m + u) ^ m * Real.exp (-(m + u)) := by
    rintro u ⟨hu0, hum⟩
    rcases hum.eq_or_lt with rfl | hum_lt
    · rw [sub_self, Real.zero_rpow hm.ne', zero_mul]; positivity
    · have h1u : 0 ≤ 1 - u / m := sub_nonneg.2 ((div_le_one hm).2 hum)
      have hle := one_sub_mul_exp_two_mul_le_one_add (div_nonneg hu0 hm.le)
      have hpow := Real.rpow_le_rpow (mul_nonneg h1u (Real.exp_pos _).le) hle hm.le
      rw [Real.mul_rpow h1u (Real.exp_pos _).le, ← Real.exp_mul,
        show 2 * (u / m) * m = 2 * u by field_simp [hm.ne']] at hpow
      have hmul := mul_le_mul_of_nonneg_left hpow
        (mul_nonneg (Real.rpow_nonneg hm.le m) (Real.exp_pos (-(m + u))).le)
      have hl : m ^ m * ((1 - u / m) ^ m * Real.exp (2 * u)) * Real.exp (-(m + u)) =
          (m - u) ^ m * Real.exp (-(m - u)) := by
        rw [show m ^ m * ((1 - u / m) ^ m * Real.exp (2 * u)) * Real.exp (-(m + u)) =
            (m ^ m * (1 - u / m) ^ m) * (Real.exp (2 * u) * Real.exp (-(m + u))) by ring,
          ← Real.mul_rpow hm.le h1u, show m * (1 - u / m) = m - u by field_simp [hm.ne'],
          ← Real.exp_add, show 2 * u + -(m + u) = -(m - u) by ring]
      have hr : m ^ m * (1 + u / m) ^ m * Real.exp (-(m + u)) =
          (m + u) ^ m * Real.exp (-(m + u)) := by
        rw [← Real.mul_rpow hm.le (by positivity),
          show m * (1 + u / m) = m + u by field_simp [hm.ne']]
      linarith [hl, hr]
  have hint_l :
      IntervalIntegrable (fun u : ℝ ↦ (m - u) ^ m * Real.exp (-(m - u))) volume 0 m :=
    ((Continuous.rpow_const (continuous_const.sub continuous_id) fun _ ↦ Or.inr hm.le).mul
      (Real.continuous_exp.comp (continuous_const.sub continuous_id).neg)).intervalIntegrable 0 m
  have hint_r :
      IntervalIntegrable (fun u : ℝ ↦ (m + u) ^ m * Real.exp (-(m + u))) volume 0 m :=
    ((Continuous.rpow_const (continuous_const.add continuous_id) fun _ ↦ Or.inr hm.le).mul
      (Real.continuous_exp.comp (continuous_const.add continuous_id).neg)).intervalIntegrable 0 m
  have hint_le : (gammaMeasure a 1).real (Iio m) ≤ (gammaMeasure a 1).real (Ici m) := by
    refine hleft_int.trans ((div_le_div_of_nonneg_right
      (intervalIntegral.integral_mono_on hm.le hint_l hint_r hpt)
      (Real.Gamma_pos_of_pos ha).le).trans hright_int)
  have hsum : (gammaMeasure a 1).real (Iio m) + (gammaMeasure a 1).real (Ici m) = 1 := by
    rw [← measureReal_union (Set.Iio_disjoint_Ici le_rfl) measurableSet_Ici,
      Set.Iio_union_Ici, probReal_univ]
  linarith

private def halfGammaCoeff : ℕ → ℝ
  | 0 => 1
  | j + 1 => ((j : ℝ) + 1 / 2) * halfGammaCoeff j

private lemma halfGammaCoeff_pos (j : ℕ) : 0 < halfGammaCoeff j := by
  induction j with
  | zero => simp [halfGammaCoeff]
  | succ j ih => simp only [halfGammaCoeff]; positivity

private lemma gamma_nat_add_half (j : ℕ) :
    Real.Gamma ((j : ℝ) + 1 / 2) = halfGammaCoeff j * Real.sqrt Real.pi := by
  induction j with
  | zero => rw [Nat.cast_zero, zero_add, Real.Gamma_one_half_eq, halfGammaCoeff, one_mul]
  | succ j ih =>
    have hj : (j : ℝ) + 1 / 2 ≠ 0 := by positivity
    rw [Nat.cast_add, Nat.cast_one, add_right_comm, Real.Gamma_add_one hj, ih]
    simp [halfGammaCoeff, mul_assoc]

private lemma regularizedGamma_nat_add_half (m : ℕ) {x : ℝ} (hx : 0 ≤ x) :
    regularizedGamma ((m : ℝ) + 1 / 2) x =
      regularizedGamma (1 / 2) x -
        Real.exp (-x) * ∑ j ∈ Finset.range m,
          x ^ ((j : ℝ) + 1 / 2) / Real.Gamma ((j : ℝ) + 3 / 2) := by
  induction m with
  | zero => simp
  | succ m ih =>
    have hm : (0 : ℝ) < (m : ℝ) + 1 / 2 := by positivity
    rw [Nat.cast_add, Nat.cast_one, add_right_comm, regularizedGamma_add_one hm hx, ih,
      Finset.sum_range_succ, show ((m : ℝ) + 1 / 2) + 1 = (m : ℝ) + 3 / 2 by ring]
    ring

private lemma regularizedGamma_nat_add_half_eq (m : ℕ) {x : ℝ} (hx : 0 < x) :
    regularizedGamma ((m : ℝ) + 1 / 2) x =
      regularizedGamma (1 / 2) x -
        Real.exp (-x) * (Real.sqrt x / Real.sqrt Real.pi) *
          ∑ j ∈ Finset.range m, x ^ j / halfGammaCoeff (j + 1) := by
  rw [regularizedGamma_nat_add_half m hx.le]
  have hsum :
      (Real.sqrt x / Real.sqrt Real.pi) * ∑ j ∈ Finset.range m, x ^ j / halfGammaCoeff (j + 1) =
        ∑ j ∈ Finset.range m, x ^ ((j : ℝ) + 1 / 2) / Real.Gamma ((j : ℝ) + 3 / 2) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [show (j : ℝ) + 3 / 2 = ((j + 1 : ℕ) : ℝ) + 1 / 2 by push_cast; ring,
      gamma_nat_add_half (j + 1), Real.rpow_add hx, Real.rpow_natCast, ← Real.sqrt_eq_rpow]
    ring
  rw [mul_assoc, hsum]

private lemma regularizedGamma_half_five_halves_le :
    regularizedGamma (1 / 2) (5 / 2) ≤
      1 - (1 / 2 : ℝ) * (Real.exp (-(5 / 2)) - Real.exp (-4)) / Real.sqrt Real.pi := by
  have hint4 : IntervalIntegrable
      (fun t : ℝ ↦ t ^ ((1 / 2 : ℝ) - 1) * Real.exp (-t)) volume 0 4 := by
    have h := intervalIntegrable_rpow_mul_exp_neg (p := -(1 / 2 : ℝ)) (by norm_num) 0 4
    rwa [show (fun t : ℝ ↦ t ^ (-(1 / 2 : ℝ)) * Real.exp (-t)) =
      (fun t : ℝ ↦ t ^ ((1 / 2 : ℝ) - 1) * Real.exp (-t)) by ext t; norm_num] at h
  have hint52 : IntervalIntegrable
      (fun t : ℝ ↦ t ^ ((1 / 2 : ℝ) - 1) * Real.exp (-t)) volume 0 (5 / 2) :=
    hint4.mono_set (uIcc_subset_uIcc_left (mem_uIcc_of_le (by norm_num) (by norm_num)))
  have hdiff : lowerIncompleteGamma (1 / 2) 4 - lowerIncompleteGamma (1 / 2) (5 / 2) =
      ∫ t in (5 / 2 : ℝ)..4, t ^ ((1 / 2 : ℝ) - 1) * Real.exp (-t) := by
    rw [lowerIncompleteGamma_eq_integral (by norm_num),
      lowerIncompleteGamma_eq_integral (by norm_num),
      ← intervalIntegral.integral_interval_sub_left hint4 hint52]
  have hint_exp :
      ∫ t in (5 / 2 : ℝ)..4, (1 / 2 : ℝ) * Real.exp (-t) =
        (1 / 2 : ℝ) * (Real.exp (-(5 / 2)) - Real.exp (-4)) := by
    rw [intervalIntegral.integral_const_mul]
    have hderiv (t : ℝ) (_ : t ∈ uIcc (5 / 2 : ℝ) 4) :
        HasDerivAt (fun s : ℝ ↦ -Real.exp (-s)) (Real.exp (-t)) t := by
      simpa using ((hasDerivAt_id t).neg.exp).const_mul (-1)
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
      ((Real.continuous_exp.comp continuous_id.neg).intervalIntegrable _ _)]
    ring
  have hmono :
      ∫ t in (5 / 2 : ℝ)..4, (1 / 2 : ℝ) * Real.exp (-t) ≤
        ∫ t in (5 / 2 : ℝ)..4, t ^ ((1 / 2 : ℝ) - 1) * Real.exp (-t) := by
    refine intervalIntegral.integral_mono_on (by norm_num)
      ((continuous_const.mul (Real.continuous_exp.comp continuous_id.neg)).intervalIntegrable _ _)
      (hint4.mono_set (uIcc_subset_uIcc_right (mem_uIcc_of_le (by norm_num) (by norm_num)))) ?_
    rintro t ⟨ht1, ht2⟩
    have ht_pos : 0 < t := lt_of_lt_of_le (by norm_num) ht1
    refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
    rw [show (1 / 2 : ℝ) - 1 = -(1 / 2 : ℝ) by norm_num, Real.rpow_neg ht_pos.le,
      ← Real.sqrt_eq_rpow]
    have hsqrt : Real.sqrt t ≤ 2 :=
      (Real.sqrt_le_sqrt ht2).trans_eq (by rw [show (4 : ℝ) = 2 ^ 2 by norm_num,
        Real.sqrt_sq (by norm_num)])
    exact (one_div_le_one_div_of_le (Real.sqrt_pos.2 ht_pos) hsqrt).trans_eq (by norm_num)
  have hgam_le : lowerIncompleteGamma (1 / 2) 4 ≤ Real.Gamma (1 / 2) :=
    lowerIncompleteGamma_le_Gamma (by norm_num) 4
  have hlow_le : lowerIncompleteGamma (1 / 2) (5 / 2) ≤
      Real.Gamma (1 / 2) - (1 / 2 : ℝ) * (Real.exp (-(5 / 2)) - Real.exp (-4)) := by linarith
  rw [regularizedGamma_eq_div]
  refine (div_le_div_of_nonneg_right hlow_le
    (Real.Gamma_pos_of_pos (by norm_num)).le).trans_eq ?_
  rw [sub_div, div_self (Real.Gamma_pos_of_pos (by norm_num)).ne', Real.Gamma_one_half_eq]

private lemma exp_neg_nat (n : ℕ) : Real.exp (-(n : ℝ)) = (Real.exp (-1)) ^ n := by
  rw [← Real.exp_nat_mul]; congr 1; ring

private lemma exp_neg_half_gt : (20 / 33 : ℝ) < Real.exp (-1 / 2) := by
  have hsq : Real.exp (1 / 2) ^ 2 < (33 / 20 : ℝ) ^ 2 := by
    rw [← Real.exp_nat_mul, show ((2 : ℕ) : ℝ) * (1 / 2 : ℝ) = 1 by norm_num]
    linarith [Real.exp_one_lt_d9]
  have hlt : Real.exp (1 / 2) < 33 / 20 := by
    nlinarith [Real.exp_pos (1 / 2)]
  rw [show (-1 / 2 : ℝ) = -(1 / 2 : ℝ) by ring, Real.exp_neg, ← one_div]
  exact (lt_div_iff₀ (Real.exp_pos (1 / 2))).2 (by linarith)

private lemma sqrt_pi_lt : Real.sqrt Real.pi < 1.773 := by
  have h := Real.sqrt_lt_sqrt Real.pi_pos.le (by linarith [Real.pi_lt_d4] : Real.pi < 1.773 ^ 2)
  simpa [Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 1.773)] using h

private lemma regularizedGamma_nat_self_le {n : ℕ} (hn : n ≠ 0)
    (hc : (2 / 5 : ℝ) ≤ (0.3678 : ℝ) ^ n * ∑ j ∈ Finset.range n, (n : ℝ) ^ j / (j.factorial : ℝ)) :
    regularizedGamma (n : ℝ) (n : ℝ) ≤ 3 / 5 := by
  rw [regularizedGamma_natCast hn (Nat.cast_nonneg n), exp_neg_nat]
  have hexp : (0.3678 : ℝ) ^ n ≤ Real.exp (-1) ^ n :=
    pow_le_pow_left₀ (by norm_num) (by linarith [Real.exp_neg_one_gt_d9]) n
  have hsum_nn : 0 ≤ ∑ j ∈ Finset.range n, (n : ℝ) ^ j / (j.factorial : ℝ) :=
    Finset.sum_nonneg fun _ _ ↦ by positivity
  have hprod := mul_le_mul_of_nonneg_right hexp hsum_nn
  linarith

private lemma regularizedGamma_half_add_self_le {m : ℕ} {s : ℝ} (hs : 0 ≤ s)
    (hs_sq : s ^ 2 < (m : ℝ) + 1 / 2)
    (hc : (2 / 5 : ℝ) ≤ (0.3678 : ℝ) ^ m * (20 / 33) * (s / 1.773) *
      ∑ j ∈ Finset.range m, ((m : ℝ) + 1 / 2) ^ j / halfGammaCoeff (j + 1)) :
    regularizedGamma ((m : ℝ) + 1 / 2) ((m : ℝ) + 1 / 2) ≤ 3 / 5 := by
  have hx_pos : (0 : ℝ) < (m : ℝ) + 1 / 2 := by positivity
  rw [regularizedGamma_nat_add_half_eq m hx_pos]
  have hp1 : regularizedGamma (1 / 2) ((m : ℝ) + 1 / 2) ≤ 1 := regularizedGamma_le_one _ _
  have hexp_eq : Real.exp (-((m : ℝ) + 1 / 2)) = (Real.exp (-1)) ^ m * Real.exp (-1 / 2) := by
    rw [neg_add, Real.exp_add, exp_neg_nat, show (-1 / 2 : ℝ) = -(1 / 2 : ℝ) by ring]
  have hexp_ge : (0.3678 : ℝ) ^ m * (20 / 33) ≤ Real.exp (-((m : ℝ) + 1 / 2)) := by
    rw [hexp_eq]
    exact mul_le_mul (pow_le_pow_left₀ (by norm_num) (by linarith [Real.exp_neg_one_gt_d9]) m)
      exp_neg_half_gt.le (by norm_num) (pow_nonneg (Real.exp_pos (-1)).le m)
  have hsqrt_ge : s / 1.773 ≤ Real.sqrt ((m : ℝ) + 1 / 2) / Real.sqrt Real.pi :=
    div_le_div₀ (Real.sqrt_nonneg _) (Real.lt_sqrt_of_sq_lt hs_sq).le
      (Real.sqrt_pos.2 Real.pi_pos) sqrt_pi_lt.le
  have hsum_nn : 0 ≤ ∑ j ∈ Finset.range m, ((m : ℝ) + 1 / 2) ^ j / halfGammaCoeff (j + 1) :=
    Finset.sum_nonneg fun j _ ↦ div_nonneg (pow_nonneg hx_pos.le j) (halfGammaCoeff_pos _).le
  have hprod1 : (0.3678 : ℝ) ^ m * (20 / 33) * (s / 1.773) ≤
      Real.exp (-((m : ℝ) + 1 / 2)) * (Real.sqrt ((m : ℝ) + 1 / 2) / Real.sqrt Real.pi) :=
    mul_le_mul hexp_ge hsqrt_ge (div_nonneg hs (by norm_num))
      (Real.exp_pos _).le
  have hprod2 := mul_le_mul_of_nonneg_right hprod1 hsum_nn
  linarith

/-- **Finite-dimension chi lower tail at `√d`**: for `4 ≤ d ≤ 15`,
`(chiMeasure d 1).real (Ici (√d)) ≥ 2 / 5`. -/
theorem two_fifths_le_chiMeasure_Ici_sqrt {d : ℕ} (h4 : 4 ≤ d) (hd15 : d ≤ 15) :
    (2 / 5 : ℝ) ≤ (chiMeasure (d : ℝ) 1).real (Ici (Real.sqrt (d : ℝ))) := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.2 (by omega)
  have hchi_ge : 1 - regularizedGamma ((d : ℝ) / 2) ((d : ℝ) / 2) ≤
      (chiMeasure (d : ℝ) 1).real (Ici (Real.sqrt (d : ℝ))) := by
    have hpre := preimage_one_mul_sqrt_Ici hd_pos
    have hmeas : Measurable (fun x : ℝ ↦ 1 * Real.sqrt x) :=
      (continuous_const.mul Real.continuous_sqrt).measurable
    have := isProbabilityMeasure_gammaMeasure (by positivity : (0 : ℝ) < (d : ℝ) / 2)
      (by norm_num : (0 : ℝ) < 1 / 2)
    rw [chiMeasure_eq_map_gammaMeasure hd_pos one_pos,
      map_measureReal_apply hmeas measurableSet_Ici, hpre]
    refine le_trans ?_ (measureReal_mono Ioi_subset_Ici_self)
    rw [measureReal_Ioi_gammaMeasure (by positivity) (by norm_num : (0 : ℝ) < 1 / 2),
      one_div, mul_comm, ← div_eq_mul_inv]
  suffices hreg : regularizedGamma ((d : ℝ) / 2) ((d : ℝ) / 2) ≤ 3 / 5 by linarith
  interval_cases d
  · rw [show ((4 : ℕ) : ℝ) / 2 = ((2 : ℕ) : ℝ) by norm_num]
    exact regularizedGamma_nat_self_le (by norm_num)
      (by norm_num [Finset.sum_range_succ, Nat.factorial])
  · have h52 : ((5 : ℕ) : ℝ) / 2 = ((2 : ℕ) : ℝ) + 1 / 2 := by norm_num
    rw [h52, regularizedGamma_nat_add_half_eq 2 (by norm_num),
      show ((2 : ℕ) : ℝ) + 1 / 2 = 5 / 2 by norm_num]
    have h12 := regularizedGamma_half_five_halves_le
    have hexp52 : (0.3678 : ℝ) ^ 2 * (20 / 33) ≤ Real.exp (-(5 / 2 : ℝ)) := by
      rw [show -(5 / 2 : ℝ) = -((2 : ℕ) : ℝ) + (-1 / 2 : ℝ) by norm_num, Real.exp_add,
        exp_neg_nat]
      exact mul_le_mul (pow_le_pow_left₀ (by norm_num) (by linarith [Real.exp_neg_one_gt_d9]) 2)
        exp_neg_half_gt.le (by norm_num) (pow_nonneg (Real.exp_pos _).le 2)
    have hexp4 : Real.exp (-4 : ℝ) ≤ (0.3679 : ℝ) ^ 4 := by
      rw [show (-4 : ℝ) = -((4 : ℕ) : ℝ) by norm_num, exp_neg_nat]
      exact pow_le_pow_left₀ (Real.exp_pos _).le (by linarith [Real.exp_neg_one_lt_d9]) 4
    have hsum : ∑ j ∈ Finset.range 2, (5 / 2 : ℝ) ^ j / halfGammaCoeff (j + 1) = 16 / 3 := by
      norm_num [Finset.sum_range_succ, halfGammaCoeff]
    have hsqrt52 : (1.58 : ℝ) ≤ Real.sqrt (5 / 2 : ℝ) :=
      (Real.lt_sqrt_of_sq_lt (by norm_num : (1.58 : ℝ) ^ 2 < 5 / 2)).le
    have hnum_gt : (0.3679 : ℝ) ^ 4 < (0.3678 : ℝ) ^ 2 * (20 / 33) := by norm_num
    have hsub_ge : (0.3678 : ℝ) ^ 2 * (20 / 33) - (0.3679 : ℝ) ^ 4 ≤
        Real.exp (-(5 / 2 : ℝ)) - Real.exp (-4 : ℝ) := by linarith
    have hpi_inv : (1.773 : ℝ)⁻¹ ≤ (Real.sqrt Real.pi)⁻¹ :=
      inv_anti₀ (Real.sqrt_pos.2 Real.pi_pos) sqrt_pi_lt.le
    have hterm1 : (1 / 2 : ℝ) * ((0.3678 : ℝ) ^ 2 * (20 / 33) - (0.3679 : ℝ) ^ 4) / 1.773 ≤
        (1 / 2 : ℝ) * (Real.exp (-(5 / 2 : ℝ)) - Real.exp (-4 : ℝ)) / Real.sqrt Real.pi := by
      rw [div_eq_mul_inv, div_eq_mul_inv]
      exact mul_le_mul (mul_le_mul_of_nonneg_left hsub_ge (by norm_num)) hpi_inv
        (by norm_num) (by linarith)
    have hterm2 :
        ((0.3678 : ℝ) ^ 2 * (20 / 33)) * (1.58 / 1.773) * (16 / 3) ≤
          Real.exp (-(5 / 2 : ℝ)) * (Real.sqrt (5 / 2 : ℝ) / Real.sqrt Real.pi) *
            ∑ j ∈ Finset.range 2, (5 / 2 : ℝ) ^ j / halfGammaCoeff (j + 1) := by
      rw [hsum]
      refine mul_le_mul_of_nonneg_right
        (mul_le_mul hexp52
          (div_le_div₀ (Real.sqrt_nonneg _) hsqrt52 (Real.sqrt_pos.2 Real.pi_pos) sqrt_pi_lt.le)
          (by norm_num) (Real.exp_pos _).le)
        (by norm_num)
    linarith
  · rw [show ((6 : ℕ) : ℝ) / 2 = ((3 : ℕ) : ℝ) by norm_num]
    exact regularizedGamma_nat_self_le (by norm_num)
      (by norm_num [Finset.sum_range_succ, Nat.factorial])
  · rw [show ((7 : ℕ) : ℝ) / 2 = ((3 : ℕ) : ℝ) + 1 / 2 by norm_num]
    exact regularizedGamma_half_add_self_le (s := 1.87) (by norm_num) (by norm_num)
      (by norm_num [Finset.sum_range_succ, halfGammaCoeff])
  · rw [show ((8 : ℕ) : ℝ) / 2 = ((4 : ℕ) : ℝ) by norm_num]
    exact regularizedGamma_nat_self_le (by norm_num)
      (by norm_num [Finset.sum_range_succ, Nat.factorial])
  · rw [show ((9 : ℕ) : ℝ) / 2 = ((4 : ℕ) : ℝ) + 1 / 2 by norm_num]
    exact regularizedGamma_half_add_self_le (s := 2.12) (by norm_num) (by norm_num)
      (by norm_num [Finset.sum_range_succ, halfGammaCoeff])
  · rw [show ((10 : ℕ) : ℝ) / 2 = ((5 : ℕ) : ℝ) by norm_num]
    exact regularizedGamma_nat_self_le (by norm_num)
      (by norm_num [Finset.sum_range_succ, Nat.factorial])
  · rw [show ((11 : ℕ) : ℝ) / 2 = ((5 : ℕ) : ℝ) + 1 / 2 by norm_num]
    exact regularizedGamma_half_add_self_le (s := 2.34) (by norm_num) (by norm_num)
      (by norm_num [Finset.sum_range_succ, halfGammaCoeff])
  · rw [show ((12 : ℕ) : ℝ) / 2 = ((6 : ℕ) : ℝ) by norm_num]
    exact regularizedGamma_nat_self_le (by norm_num)
      (by norm_num [Finset.sum_range_succ, Nat.factorial])
  · rw [show ((13 : ℕ) : ℝ) / 2 = ((6 : ℕ) : ℝ) + 1 / 2 by norm_num]
    exact regularizedGamma_half_add_self_le (s := 2.54) (by norm_num) (by norm_num)
      (by norm_num [Finset.sum_range_succ, halfGammaCoeff])
  · rw [show ((14 : ℕ) : ℝ) / 2 = ((7 : ℕ) : ℝ) by norm_num]
    exact regularizedGamma_nat_self_le (by norm_num)
      (by norm_num [Finset.sum_range_succ, Nat.factorial])
  · rw [show ((15 : ℕ) : ℝ) / 2 = ((7 : ℕ) : ℝ) + 1 / 2 by norm_num]
    exact regularizedGamma_half_add_self_le (s := 2.73) (by norm_num) (by norm_num)
      (by norm_num [Finset.sum_range_succ, halfGammaCoeff])

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private lemma projClosedBall_zero_neg (r : ℝ) (z : E) :
    TauCeti.projClosedBall 0 r (-z) = -TauCeti.projClosedBall 0 r z := by
  rw [TauCeti.projClosedBall_def, TauCeti.projClosedBall_def]
  simp only [sub_zero, norm_neg, zero_add]
  split_ifs <;> simp [smul_neg]

private lemma measureReal_uniformSphereMeasure_le_of_chi
    (e : sphere (0 : E) 1) {A : Set (sphere (0 : E) 1)} (hA : MeasurableSet A)
    {r₀ q : ℝ} (hq : 0 < q)
    (hq_le : q ≤ (chiMeasure (Module.finrank ℝ E : ℝ) 1).real (Ici r₀)) :
    (uniformSphereMeasure E).real A ≤
      (1 / q) * (stdGaussian E).real
        ((fun z : E ↦ (sphereDirection e z, ‖z‖)) ⁻¹' (A ×ˢ Ici r₀)) := by
  set d : ℝ := (Module.finrank ℝ E : ℝ)
  have := isProbabilityMeasure_chiMeasure (Nat.cast_nonneg (Module.finrank ℝ E)) one_pos
  have hΦ : Measurable (fun z : E ↦ (sphereDirection e z, ‖z‖)) :=
    (measurable_sphereDirection e).prodMk measurable_norm
  have hprod_eq : (stdGaussian E).real ((fun z : E ↦ (sphereDirection e z, ‖z‖)) ⁻¹'
      (A ×ˢ Ici r₀)) = (uniformSphereMeasure E).real A * (chiMeasure d 1).real (Ici r₀) := by
    have hm := congrArg (fun μ : Measure (sphere (0 : E) 1 × ℝ) ↦ (μ (A ×ˢ Ici r₀)).toReal)
      (stdGaussian_map_sphereDirection_prod_norm e)
    rw [Measure.map_apply hΦ (hA.prod measurableSet_Ici), Measure.prod_prod,
      ENNReal.toReal_mul, ← measureReal_def, ← measureReal_def, ← measureReal_def] at hm
    exact hm
  have hmul : q * (uniformSphereMeasure E).real A ≤
      (stdGaussian E).real ((fun z : E ↦ (sphereDirection e z, ‖z‖)) ⁻¹' (A ×ˢ Ici r₀)) := by
    rw [hprod_eq, mul_comm q]
    exact mul_le_mul_of_nonneg_left hq_le measureReal_nonneg
  rw [one_div, inv_mul_eq_div, le_div_iff₀' hq]
  exact hmul

omit [MeasurableSpace E] [BorelSpace E] in
private lemma twoPointEstimator_norm_le_sphere {f : E → ℝ} {α : E → ℝ} {β : E → ℝ → ℝ}
    (hf : HasSubgradGrowth f α β) {δ : ℝ} (hδ : 0 < δ) (x : E) {w : E}
    (hw : w ∈ sphere (0 : E) 1) :
    ‖NonsmoothOptimization.twoPointEstimator f δ x w‖ ≤
      (Module.finrank ℝ E : ℝ) * (α x + β x δ) := by
  have hw_norm : ‖w‖ = 1 := mem_sphere_zero_iff_norm.1 hw
  have hpos : x + δ • w ∈ closedBall x δ := by
    rw [mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hδ.le,
      hw_norm, mul_one]
  have hneg : x - δ • w ∈ closedBall x δ := by
    rw [mem_closedBall, dist_eq_norm, sub_sub_cancel_left, norm_neg, norm_smul,
      Real.norm_of_nonneg hδ.le, hw_norm, mul_one]
  have hdiff : |f (x + δ • w) - f (x - δ • w)| ≤ (α x + β x δ) * (2 * δ) := by
    have hlip := (lipschitzOnWith_closedBall_of_hasSubgradGrowth hf x hδ.le).dist_le_mul
      _ hpos _ hneg
    rwa [Real.dist_eq, dist_eq_norm, show (x + δ • w) - (x - δ • w) = (2 * δ) • w by module,
      norm_smul, Real.norm_of_nonneg (by positivity : 0 ≤ 2 * δ), hw_norm, mul_one] at hlip
  rw [NonsmoothOptimization.twoPointEstimator_def, norm_smul, norm_smul, hw_norm, mul_one,
    Real.norm_of_nonneg (by positivity : 0 ≤ (Module.finrank ℝ E : ℝ) / (2 * δ)),
    Real.norm_eq_abs]
  exact (mul_le_mul_of_nonneg_left hdiff (by positivity)).trans_eq (by field_simp [hδ.ne'])

/-- **Chi-calibrated sub-Gaussian norm tail for `twoPointEstimator`**: for `1 ≤ finrank ℝ E`,
`HasSubgradGrowth f α β`, `0 < δ`, `0 < r₀`, `0 < q ≤ ℙ(χ_d ≥ r₀)`, and `0 ≤ θ`,
`ℙ_{u ~ Unif(S(0, 1))}(‖twoPointEstimator f δ x u‖ ≥ θ) ≤
  (2 / q) * exp(-r₀^2 * θ^2 / (2 * d^2 * (α x + β x δ)^2))`. -/
theorem measureReal_twoPointEstimator_norm_ge_le_of_chi (h1 : 1 ≤ Module.finrank ℝ E)
    {f : E → ℝ} {α : E → ℝ} {β : E → ℝ → ℝ} (hf : HasSubgradGrowth f α β)
    {δ : ℝ} (hδ : 0 < δ) (x : E) {r₀ q : ℝ} (hr₀ : 0 < r₀) (hq : 0 < q)
    (hq_le : q ≤ (chiMeasure (Module.finrank ℝ E : ℝ) 1).real (Ici r₀)) {θ : ℝ} (hθ : 0 ≤ θ) :
    (uniformSphereMeasure E).real
        {u : sphere (0 : E) 1 |
          θ ≤ ‖NonsmoothOptimization.twoPointEstimator f δ x (u : E)‖} ≤
      (2 / q) * Real.exp (-r₀ ^ 2 * θ ^ 2 /
        (2 * (Module.finrank ℝ E : ℝ) ^ 2 * (α x + β x δ) ^ 2)) := by
  have : Nontrivial E := nontrivial_of_finrank_pos (by omega : 0 < Module.finrank ℝ E)
  set d : ℝ := (Module.finrank ℝ E : ℝ); have hd_pos : 0 < d := Nat.cast_pos.2 (by omega)
  set A : Set (sphere (0 : E) 1) :=
    {u : sphere (0 : E) 1 | θ ≤ ‖NonsmoothOptimization.twoPointEstimator f δ x (u : E)‖}
  have := isProbabilityMeasure_chiMeasure (Nat.cast_nonneg (Module.finrank ℝ E)) one_pos
  have hq_le_one : q ≤ 1 := hq_le.trans measureReal_le_one
  have hM_nn : 0 ≤ α x + β x δ := add_nonneg (hf.alpha_nonneg x) (hf.beta_nonneg x hδ.le)
  rcases hM_nn.eq_or_lt with hM0 | hM_pos
  · rcases hθ.eq_or_lt with rfl | hθ_pos
    · have h1_le : (1 : ℝ) ≤ 2 / q := (le_div_iff₀ hq).2 (by linarith)
      simpa [← hM0] using measureReal_le_one.trans h1_le
    · have hA_empty : A = ∅ := Set.eq_empty_of_forall_notMem fun u hu ↦ by
        have hbd := twoPointEstimator_norm_le_sphere hf hδ x u.2
        rw [← hM0, mul_zero] at hbd
        exact absurd (hθ_pos.trans_le (hu.trans hbd)) (lt_irrefl _)
      rw [hA_empty, measureReal_empty]; positivity
  · set g : E → ℝ := f ∘ TauCeti.projClosedBall x δ
    let M : ℝ≥0 := ⟨α x + β x δ, hM_pos.le⟩
    have hg : LipschitzWith M g := lipschitzWith_comp_projClosedBall hf x hδ.le
    let Ψ : E → ℝ := fun z ↦
      g (x + (δ / r₀) • TauCeti.projClosedBall 0 r₀ z) -
        g (x - (δ / r₀) • TauCeti.projClosedBall 0 r₀ z)
    let KΨ : ℝ≥0 := ⟨2 * δ * (M : ℝ) / r₀, by positivity⟩
    have hKΨ : (KΨ : ℝ) = 2 * δ * (α x + β x δ) / r₀ := rfl
    have hΨ_lip : LipschitzWith KΨ Ψ := by
      refine LipschitzWith.of_dist_le_mul fun z₁ z₂ ↦ ?_
      set p₁ := TauCeti.projClosedBall 0 r₀ z₁
      set p₂ := TauCeti.projClosedBall 0 r₀ z₂
      have hp : ‖p₁ - p₂‖ ≤ ‖z₁ - z₂‖ :=
        TauCeti.norm_projClosedBall_sub_projClosedBall_le 0 hr₀.le z₁ z₂
      have h1 := hg.dist_le_mul (x + (δ / r₀) • p₁) (x + (δ / r₀) • p₂)
      have h2 := hg.dist_le_mul (x - (δ / r₀) • p₁) (x - (δ / r₀) • p₂)
      rw [Real.dist_eq, dist_eq_norm,
        show (x + (δ / r₀) • p₁) - (x + (δ / r₀) • p₂) = (δ / r₀) • (p₁ - p₂) by module,
        norm_smul, Real.norm_of_nonneg (by positivity : 0 ≤ δ / r₀)] at h1
      rw [Real.dist_eq, dist_eq_norm,
        show (x - (δ / r₀) • p₁) - (x - (δ / r₀) • p₂) = -((δ / r₀) • (p₁ - p₂)) by module,
        norm_neg, norm_smul, Real.norm_of_nonneg (by positivity : 0 ≤ δ / r₀)] at h2
      rw [Real.dist_eq, dist_eq_norm]
      change |Ψ z₁ - Ψ z₂| ≤ (2 * δ * (M : ℝ) / r₀) * ‖z₁ - z₂‖
      have hmul : (M : ℝ) * ((δ / r₀) * ‖p₁ - p₂‖) ≤ (M : ℝ) * ((δ / r₀) * ‖z₁ - z₂‖) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hp (by positivity)) M.coe_nonneg
      calc |Ψ z₁ - Ψ z₂|
          = |(g (x + (δ / r₀) • p₁) - g (x + (δ / r₀) • p₂)) -
              (g (x - (δ / r₀) • p₁) - g (x - (δ / r₀) • p₂))| := by
              congr 1; dsimp only [Ψ]; ring
        _ ≤ |g (x + (δ / r₀) • p₁) - g (x + (δ / r₀) • p₂)| +
              |g (x - (δ / r₀) • p₁) - g (x - (δ / r₀) • p₂)| := abs_sub _ _
        _ ≤ (M : ℝ) * ((δ / r₀) * ‖p₁ - p₂‖) + (M : ℝ) * ((δ / r₀) * ‖p₁ - p₂‖) :=
            add_le_add h1 h2
        _ ≤ (M : ℝ) * ((δ / r₀) * ‖z₁ - z₂‖) + (M : ℝ) * ((δ / r₀) * ‖z₁ - z₂‖) :=
            add_le_add hmul hmul
        _ = (2 * δ * (M : ℝ) / r₀) * ‖z₁ - z₂‖ := by ring
    have hΨ_odd : Function.Odd Ψ := fun z ↦ by
      dsimp only [Ψ]
      rw [projClosedBall_zero_neg, smul_neg, ← sub_eq_add_neg, sub_neg_eq_add]
      ring
    have hΨ_mean : ∫ z, Ψ z ∂stdGaussian E = 0 := by
      simpa [integral_id_stdGaussian] using
        IsGaussian.integral_comp_sub_eq_zero_of_odd (stdGaussian E) hΨ_odd
    have hnegΨ_lip : LipschitzWith KΨ (fun z ↦ -Ψ z) := hΨ_lip.neg
    have hnegΨ_mean : ∫ z, (-Ψ z) ∂stdGaussian E = 0 := by
      rw [integral_neg, hΨ_mean, neg_zero]
    obtain ⟨e⟩ := nonempty_unitSphere (E := E)
    have hproj_sphere : ∀ {z : E}, r₀ ≤ ‖z‖ →
        (δ / r₀) • TauCeti.projClosedBall 0 r₀ z = δ • (sphereDirection e z : E) := by
      intro z hzr
      have hz_pos : 0 < ‖z‖ := hr₀.trans_le hzr
      have hz_ne : z ≠ 0 := norm_ne_zero_iff.1 hz_pos.ne'
      have hnormz : NormedSpace.normalize z = ‖z‖⁻¹ • z :=
        (inv_smul_eq_iff₀ hz_pos.ne').2 (NormedSpace.norm_smul_normalize z).symm
      rw [coe_sphereDirection_of_ne_zero e hz_ne, hnormz, smul_smul, TauCeti.projClosedBall_def]
      split_ifs with hle
      · rw [sub_zero] at hle
        have hnorm : ‖z‖ = r₀ := le_antisymm hle hzr
        rw [hnorm, div_eq_mul_inv]
      · rw [sub_zero, zero_add, smul_smul,
          show (δ / r₀) * (r₀ / ‖z‖) = δ * ‖z‖⁻¹ by field_simp [hr₀.ne', hz_pos.ne']]
    set t : ℝ := (2 * δ / d) * θ
    have ht_nn : 0 ≤ t := by positivity
    set Apos : Set (sphere (0 : E) 1) :=
      {u : sphere (0 : E) 1 | t ≤ g (x + δ • (u : E)) - g (x - δ • (u : E))}
    set Aneg : Set (sphere (0 : E) 1) :=
      {u : sphere (0 : E) 1 | t ≤ g (x - δ • (u : E)) - g (x + δ • (u : E))}
    have hA_sub : A ⊆ Apos ∪ Aneg := fun u hu ↦ by
      rw [mem_ofPred_eq] at hu
      have hnorm_est : |g (x + δ • (u : E)) - g (x - δ • (u : E))| =
          (2 * δ / d) * ‖NonsmoothOptimization.twoPointEstimator f δ x (u : E)‖ := by
        rw [← twoPointEstimator_comp_projClosedBall_eq f hδ.le x u.2,
          NonsmoothOptimization.twoPointEstimator_def, norm_smul, norm_smul,
          norm_eq_of_mem_sphere u, mul_one,
          Real.norm_of_nonneg (by positivity : 0 ≤ (Module.finrank ℝ E : ℝ) / (2 * δ)),
          Real.norm_eq_abs]
        dsimp only [g, d]; field_simp [hδ.ne', hd_pos.ne']
      have hle : t ≤ |g (x + δ • (u : E)) - g (x - δ • (u : E))| := by
        rw [hnorm_est]; exact mul_le_mul_of_nonneg_left hu (by positivity)
      rcases le_abs.1 hle with h | h
      · exact Or.inl h
      · exact Or.inr (show t ≤ g (x - δ • (u : E)) - g (x + δ • (u : E)) by linarith)
    have hg_cont_pos : Continuous (fun u : sphere (0 : E) 1 ↦ g (x + δ • (u : E))) :=
      hg.continuous.comp (continuous_const.add (continuous_const.smul continuous_subtype_val))
    have hg_cont_neg : Continuous (fun u : sphere (0 : E) 1 ↦ g (x - δ • (u : E))) :=
      hg.continuous.comp (continuous_const.sub (continuous_const.smul continuous_subtype_val))
    have hApos_meas : MeasurableSet Apos :=
      (isClosed_le continuous_const (hg_cont_pos.sub hg_cont_neg)).measurableSet
    have hAneg_meas : MeasurableSet Aneg :=
      (isClosed_le continuous_const (hg_cont_neg.sub hg_cont_pos)).measurableSet
    have hsub_pos : (fun z : E ↦ (sphereDirection e z, ‖z‖)) ⁻¹' (Apos ×ˢ Ici r₀) ⊆
        {z : E | t ≤ Ψ z - ∫ y, Ψ y ∂stdGaussian E} := fun z ⟨hzA, hzr⟩ ↦ by
      rw [mem_Ici] at hzr; rw [mem_ofPred_eq] at hzA ⊢
      rw [hΨ_mean, sub_zero]; dsimp only [Ψ]; rwa [hproj_sphere hzr]
    have hsub_neg : (fun z : E ↦ (sphereDirection e z, ‖z‖)) ⁻¹' (Aneg ×ˢ Ici r₀) ⊆
        {z : E | t ≤ (-Ψ z) - ∫ y, (-Ψ y) ∂stdGaussian E} := fun z ⟨hzA, hzr⟩ ↦ by
      rw [mem_Ici] at hzr; rw [mem_ofPred_eq] at hzA ⊢
      rw [hnegΨ_mean, sub_zero]; dsimp only [Ψ]; rw [hproj_sphere hzr, neg_sub]; exact hzA
    have hlsi_pos := (measureReal_mono hsub_pos).trans
      (measureReal_stdGaussian_sub_integral_ge_le_of_lipschitzWith hΨ_lip ht_nn)
    have hlsi_neg := (measureReal_mono hsub_neg).trans
      (measureReal_stdGaussian_sub_integral_ge_le_of_lipschitzWith hnegΨ_lip ht_nn)
    have hApos_le := (measureReal_uniformSphereMeasure_le_of_chi e hApos_meas hq hq_le).trans
      (mul_le_mul_of_nonneg_left hlsi_pos (by positivity))
    have hAneg_le := (measureReal_uniformSphereMeasure_le_of_chi e hAneg_meas hq hq_le).trans
      (mul_le_mul_of_nonneg_left hlsi_neg (by positivity))
    have hexp_eq : -t ^ 2 / (2 * (KΨ : ℝ) ^ 2) =
        -r₀ ^ 2 * θ ^ 2 / (2 * d ^ 2 * (α x + β x δ) ^ 2) := by
      rw [hKΨ]; dsimp only [t]; field_simp [hd_pos.ne', hδ.ne', hr₀.ne', hM_pos.ne']
    rw [hexp_eq] at hApos_le hAneg_le
    calc (uniformSphereMeasure E).real A
        ≤ (uniformSphereMeasure E).real (Apos ∪ Aneg) := measureReal_mono hA_sub
      _ ≤ (uniformSphereMeasure E).real Apos + (uniformSphereMeasure E).real Aneg :=
          measureReal_union_le Apos Aneg
      _ ≤ (1 / q) * Real.exp (-r₀ ^ 2 * θ ^ 2 / (2 * d ^ 2 * (α x + β x δ) ^ 2)) +
            (1 / q) * Real.exp (-r₀ ^ 2 * θ ^ 2 / (2 * d ^ 2 * (α x + β x δ) ^ 2)) :=
          add_le_add hApos_le hAneg_le
      _ = (2 / q) * Real.exp (-r₀ ^ 2 * θ ^ 2 / (2 * d ^ 2 * (α x + β x δ) ^ 2)) := by ring

/-- **Sharp sub-Gaussian norm tail for `twoPointEstimator`**: for `3 ≤ finrank ℝ E`,
`HasSubgradGrowth f α β`, `0 < δ`, and `0 ≤ θ`,
`ℙ_{u ~ Unif(S(0, 1))}(‖twoPointEstimator f δ x u‖ ≥ θ) ≤
  4 * exp(-(d - 2) * θ^2 / (2 * d^2 * (α x + β x δ)^2))`. -/
theorem measureReal_twoPointEstimator_norm_ge_le_sharp (h3 : 3 ≤ Module.finrank ℝ E)
    {f : E → ℝ} {α : E → ℝ} {β : E → ℝ → ℝ} (hf : HasSubgradGrowth f α β)
    {δ : ℝ} (hδ : 0 < δ) (x : E) {θ : ℝ} (hθ : 0 ≤ θ) :
    (uniformSphereMeasure E).real
        {u : sphere (0 : E) 1 |
          θ ≤ ‖NonsmoothOptimization.twoPointEstimator f δ x (u : E)‖} ≤
      4 * Real.exp (-((Module.finrank ℝ E : ℝ) - 2) * θ ^ 2 /
        (2 * (Module.finrank ℝ E : ℝ) ^ 2 * (α x + β x δ) ^ 2)) := by
  have hd_ge : (3 : ℝ) ≤ (Module.finrank ℝ E : ℝ) := Nat.ofNat_le_cast.2 h3
  have hr₀ : 0 < Real.sqrt ((Module.finrank ℝ E : ℝ) - 2) :=
    Real.sqrt_pos.2 (by linarith)
  have h := measureReal_twoPointEstimator_norm_ge_le_of_chi (by omega : 1 ≤ Module.finrank ℝ E)
    hf hδ x hr₀ (by norm_num : (0 : ℝ) < 1 / 2) (half_le_chiMeasure_Ici_sqrt_sub_two h3) hθ
  rwa [show (2 : ℝ) / (1 / 2 : ℝ) = 4 by norm_num,
    Real.sq_sqrt (by linarith : 0 ≤ (Module.finrank ℝ E : ℝ) - 2)] at h

/-- **Finite-dimension sub-Gaussian norm tail for `twoPointEstimator` (`4 ≤ d ≤ 15`)**:
`ℙ_{u ~ Unif(S(0, 1))}(‖twoPointEstimator f δ x u‖ ≥ θ) ≤
  5 * exp(-θ^2 / (2 * d * (α x + β x δ)^2))`. -/
theorem measureReal_twoPointEstimator_norm_ge_le_sqrt_dim (h4 : 4 ≤ Module.finrank ℝ E)
    (hd15 : Module.finrank ℝ E ≤ 15) {f : E → ℝ} {α : E → ℝ} {β : E → ℝ → ℝ}
    (hf : HasSubgradGrowth f α β) {δ : ℝ} (hδ : 0 < δ) (x : E) {θ : ℝ} (hθ : 0 ≤ θ) :
    (uniformSphereMeasure E).real
        {u : sphere (0 : E) 1 |
          θ ≤ ‖NonsmoothOptimization.twoPointEstimator f δ x (u : E)‖} ≤
      5 * Real.exp (-θ ^ 2 / (2 * (Module.finrank ℝ E : ℝ) * (α x + β x δ) ^ 2)) := by
  have hd_pos : (0 : ℝ) < (Module.finrank ℝ E : ℝ) := Nat.cast_pos.2 (by omega)
  have hr₀ : 0 < Real.sqrt (Module.finrank ℝ E : ℝ) := Real.sqrt_pos.2 hd_pos
  have h := measureReal_twoPointEstimator_norm_ge_le_of_chi (by omega : 1 ≤ Module.finrank ℝ E)
    hf hδ x hr₀ (by norm_num : (0 : ℝ) < 2 / 5) (two_fifths_le_chiMeasure_Ici_sqrt h4 hd15) hθ
  rw [show (2 : ℝ) / (2 / 5 : ℝ) = 5 by norm_num,
    Real.sq_sqrt hd_pos.le] at h
  have hexp_eq : -(Module.finrank ℝ E : ℝ) * θ ^ 2 /
      (2 * (Module.finrank ℝ E : ℝ) ^ 2 * (α x + β x δ) ^ 2) =
      -θ ^ 2 / (2 * (Module.finrank ℝ E : ℝ) * (α x + β x δ) ^ 2) := by
    rw [show -(Module.finrank ℝ E : ℝ) * θ ^ 2 = (Module.finrank ℝ E : ℝ) * (-θ ^ 2) by ring,
      show 2 * (Module.finrank ℝ E : ℝ) ^ 2 * (α x + β x δ) ^ 2 =
        (Module.finrank ℝ E : ℝ) * (2 * (Module.finrank ℝ E : ℝ) * (α x + β x δ) ^ 2) by ring,
      mul_div_mul_left _ _ hd_pos.ne']
  rwa [hexp_eq] at h

end SphericalConcentration

/-! ### 5. Lemma 9 (`lem:bounded_estimator`) and Coercive Mini-Batch Counterexample -/

section BoundedEstimator

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- **Sharp Lemma 9 (`lem:bounded_estimator`)**: For `0 < δ` and `w ∈ sphere (0 : E) 1`,
`‖twoPointEstimator f δ x w‖ ≤ d * (α x + β x δ)`. -/
theorem norm_twoPointEstimator_le {f : E → ℝ} {α : E → ℝ} {β : E → ℝ → ℝ}
    (hf : HasSubgradGrowth f α β) {δ : ℝ} (hδ : 0 < δ) (x : E) {w : E}
    (hw : w ∈ sphere (0 : E) 1) :
    ‖NonsmoothOptimization.twoPointEstimator f δ x w‖ ≤
      (Module.finrank ℝ E : ℝ) * (α x + β x δ) := by
  have hw_norm : ‖w‖ = 1 := mem_sphere_zero_iff_norm.1 hw
  have hpos : x + δ • w ∈ closedBall x δ := by
    rw [mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hδ.le,
      hw_norm, mul_one]
  have hneg : x - δ • w ∈ closedBall x δ := by
    rw [mem_closedBall, dist_eq_norm, sub_sub_cancel_left, norm_neg, norm_smul,
      Real.norm_of_nonneg hδ.le, hw_norm, mul_one]
  have hdiff : |f (x + δ • w) - f (x - δ • w)| ≤ (α x + β x δ) * (2 * δ) := by
    have hlip := (lipschitzOnWith_closedBall_of_hasSubgradGrowth hf x hδ.le).dist_le_mul
      _ hpos _ hneg
    rwa [Real.dist_eq, dist_eq_norm, show (x + δ • w) - (x - δ • w) = (2 * δ) • w by module,
      norm_smul, Real.norm_of_nonneg (by positivity : 0 ≤ 2 * δ), hw_norm, mul_one] at hlip
  rw [NonsmoothOptimization.twoPointEstimator_def, norm_smul, norm_smul, hw_norm, mul_one,
    Real.norm_of_nonneg (by positivity : 0 ≤ (Module.finrank ℝ E : ℝ) / (2 * δ)),
    Real.norm_eq_abs]
  exact (mul_le_mul_of_nonneg_left hdiff (by positivity)).trans_eq (by field_simp [hδ.ne'])

/-- **Lemma 9 (`lem:bounded_estimator`)**: For `0 < δ` and `w ∈ sphere (0 : E) 1`,
`‖twoPointEstimator f δ x w‖ ≤ d * (α x + β x (3 * δ))`. -/
theorem norm_twoPointEstimator_le_three_delta {f : E → ℝ} {α : E → ℝ} {β : E → ℝ → ℝ}
    (hf : HasSubgradGrowth f α β) {δ : ℝ} (hδ : 0 < δ) (x : E) {w : E}
    (hw : w ∈ sphere (0 : E) 1) :
    ‖NonsmoothOptimization.twoPointEstimator f δ x w‖ ≤
      (Module.finrank ℝ E : ℝ) * (α x + β x (3 * δ)) :=
  (norm_twoPointEstimator_le hf hδ x hw).trans <|
    mul_le_mul_of_nonneg_left
      (add_le_add_right
        (hf.monotoneOn_beta x (mem_Ici.2 hδ.le) (mem_Ici.2 (by positivity)) (by linarith)) _)
      (Nat.cast_nonneg _)

/-- Mini-batch norm bound: `‖batchTwoPointEstimator f δ x S‖ ≤ d * (α x + β x δ)` for `0 < δ`. -/
theorem norm_batchTwoPointEstimator_le {f : E → ℝ} {α : E → ℝ} {β : E → ℝ → ℝ}
    (hf : HasSubgradGrowth f α β) {δ : ℝ} (hδ : 0 < δ) (x : E) {B : ℕ}
    (S : Fin B → sphere (0 : E) 1) :
    ‖batchTwoPointEstimator f δ x S‖ ≤ (Module.finrank ℝ E : ℝ) * (α x + β x δ) := by
  cases B with
  | zero =>
    simp only [batchTwoPointEstimator, Finset.univ_eq_empty, Finset.sum_empty, smul_zero, norm_zero]
    exact mul_nonneg (Nat.cast_nonneg _)
      (add_nonneg (hf.alpha_nonneg x) (hf.beta_nonneg x hδ.le))
  | succ m =>
    have hB : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := by positivity
    unfold batchTwoPointEstimator
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hB.le)]
    refine (mul_le_mul_of_nonneg_left (norm_sum_le _ _) (inv_nonneg.2 hB.le)).trans ?_
    refine (mul_le_mul_of_nonneg_left
      (Finset.sum_le_sum fun i _ ↦ norm_twoPointEstimator_le hf hδ x (S i).2)
      (inv_nonneg.2 hB.le)).trans_eq ?_
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      inv_mul_cancel_left₀ hB.ne']

end BoundedEstimator

/-- **Counterexample to the uncentered mini-batch second-moment bound in Lemma `lem:variance`**:
On `E = ℝ`, the nonnegative coercive nonsmooth objective `f x = |x|` satisfies
`HasSubgradGrowth f (fun _ ↦ 1) (fun _ _ ↦ 0)` and has bounded sublevel sets for
`ballSmoothedFun 1 f`, yet at `x = 2`, `δ = 1`, and `B = 50`, the uncentered second moment
`𝔼 ‖batchTwoPointEstimator f 1 2 S‖ ^ 2` equals `1`, strictly exceeding
`estimatorSigmaSq (finrank ℝ ℝ) 1 (fun _ ↦ 1) (fun _ _ ↦ 0) 2 / 50`. -/
theorem counterexample_lem_variance_uncentered_minibatch :
    HasSubgradGrowth (fun x : ℝ ↦ |x|) (fun _ ↦ 1) (fun _ _ ↦ 0) ∧
      (∀ x : ℝ, 0 ≤ |x|) ∧
      (∀ ν : ℝ, Bornology.IsBounded
        {x : ℝ | NonsmoothOptimization.ballSmoothedFun 1 (fun z : ℝ ↦ |z|) x ≤ ν}) ∧
      estimatorSigmaSq (Module.finrank ℝ ℝ) 1 (fun _ : ℝ ↦ 1) (fun _ _ ↦ 0) 2 / 50 <
        ∫ S, ‖batchTwoPointEstimator (fun x : ℝ ↦ |x|) 1 2 S‖ ^ 2
          ∂NonsmoothOptimization.uniformSphereBatchMeasure ℝ 50 := by
  have habs_lip : LipschitzWith 1 (fun x : ℝ ↦ |x|) := by
    simpa [Real.norm_eq_abs] using (lipschitzWith_one_norm_fun (E := ℝ))
  refine ⟨by simpa using hasSubgradGrowth_of_lipschitzWith habs_lip, fun x ↦ abs_nonneg x,
    fun ν ↦ ?_, ?_⟩
  · refine (Metric.isBounded_closedBall (x := (0 : ℝ)) (r := ν + 1)).subset fun x hx ↦ ?_
    rw [mem_ofPred_eq] at hx
    have happrox := (abs_le.1 (NonsmoothOptimization.abs_ballSmoothedFun_sub_le
      habs_lip zero_le_one x)).1
    rw [NNReal.coe_one, one_mul] at happrox
    rw [mem_closedBall, dist_zero_right, Real.norm_eq_abs]; linarith
  · have hpt (u : sphere (0 : ℝ) 1) :
        NonsmoothOptimization.twoPointEstimator (fun x : ℝ ↦ |x|) 1 2 (u : ℝ) = 1 := by
      have hu : |(u : ℝ)| = 1 := by rw [← Real.norm_eq_abs]; exact norm_eq_of_mem_sphere u
      obtain ⟨hu_lo, hu_hi⟩ := abs_le.1 hu.le
      have hsq : (u : ℝ) * (u : ℝ) = 1 := by
        have := sq_abs (u : ℝ); rw [hu] at this; nlinarith
      simp only [NonsmoothOptimization.twoPointEstimator_def, Module.finrank_self, Nat.cast_one,
        smul_eq_mul, one_mul, abs_of_nonneg (by linarith : 0 ≤ 2 + (u : ℝ)),
        abs_of_nonneg (by linarith : 0 ≤ 2 - (u : ℝ))]
      linear_combination hsq
    have hbatch (S : Fin 50 → sphere (0 : ℝ) 1) :
        ‖batchTwoPointEstimator (fun x : ℝ ↦ |x|) 1 2 S‖ ^ 2 = 1 := by
      simp [batchTwoPointEstimator, hpt]
    simp_rw [hbatch]; rw [integral_const, probReal_univ, one_smul]
    unfold estimatorSigmaSq; rw [Module.finrank_self, Nat.cast_one]
    have hlt : 16 * Real.sqrt (2 * Real.pi) < 50 := by
      have hsq : (16 * Real.sqrt (2 * Real.pi)) ^ 2 < (50 : ℝ) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt (by positivity)]; nlinarith [Real.pi_lt_four]
      nlinarith [Real.sqrt_nonneg (2 * Real.pi)]
    linarith

end Papers.arxiv_2508_13496
