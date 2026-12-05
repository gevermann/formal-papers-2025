module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nishant Jain, Tong Zhang, "A Sharp
   KL-Convergence Analysis for Diffusion Models under Minimal Assumptions", arXiv:2508.16306
   (v1), https://arxiv.org/abs/2508.16306v1. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.KullbackLeibler.MultivariateGaussian
public import Papers.arxiv_2508_16306.Defs

import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
import TauCeti.InformationTheory.KullbackLeibler.ChainRule
import TauCeti.Probability.Distributions.Gaussian.Affine
import TauCeti.Probability.Distributions.Mixture.Basic

/-!
# KL-Divergence Decomposition and Forward-OU Initialization Bounds (`arXiv:2508.16306v1`)

This module establishes the forward Ornstein–Uhlenbeck semigroup property, the intervalwise and
multi-step Kullback–Leibler divergence decompositions of Algorithm 1 (Lemmas A.1 and A.2), the
squared `L²` midpoint error decomposition into discretization and score-estimation components with
its rescaled-coordinate algebraic bridge (Lemma A.3), and the forward-OU Gaussian initialization
relative-entropy bounds (`e^{-2T}` and `e^{-T}`).

## Main declarations

* `Papers.arxiv_2508_16306.forwardOUKernel_bind_noisingStepKernel`,
  `Papers.arxiv_2508_16306.ouMarginal_bind_noisingStepKernel`: forward Ornstein–Uhlenbeck
  Markov semigroup property for transition kernels and marginal distributions.
* `Papers.arxiv_2508_16306.klDiv_noisingStepMeasure_ne_top`,
  `Papers.arxiv_2508_16306.toReal_klDiv_noisingStepMeasure_eq`,
  `Papers.arxiv_2508_16306.klDiv_noisingStepMeasure_eq`,
  `Papers.arxiv_2508_16306.klDiv_trueStepMeasure_empiricalStepMeasure_ne_top`,
  `Papers.arxiv_2508_16306.toReal_klDiv_trueStepMeasure_empiricalStepMeasure`,
  `Papers.arxiv_2508_16306.klDiv_trueStepMeasure_empiricalStepMeasure`: Lemma A.1 closed-form
  conditional Gaussian KL divergence identities.
* `Papers.arxiv_2508_16306.klDiv_bind_le_klDiv_add_lintegral`,
  `Papers.arxiv_2508_16306.isProbabilityMeasure_algMarginal`,
  `Papers.arxiv_2508_16306.ouMarginal_bind_trueStepMeasure_eq`,
  `Papers.arxiv_2508_16306.klDiv_ouMarginal_algMarginal_le_of_bind_eq`,
  `Papers.arxiv_2508_16306.klDiv_ouMarginal_algMarginal_le`,
  `Papers.arxiv_2508_16306.klDiv_ouMarginal_algMarginal_ne_top`,
  `Papers.arxiv_2508_16306.toReal_klDiv_ouMarginal_algMarginal_le`,
  `Papers.arxiv_2508_16306.toReal_klDiv_ouMarginal_algMarginal_le_sum_midpoint_sq`: Lemma A.2
  data-processing and chain-rule KL aggregation across the discretization grid.
* `Papers.arxiv_2508_16306.discretizedTrueMidpoint_sub_empiricalMidpoint`,
  `Papers.arxiv_2508_16306.norm_trueMidpoint_sub_empiricalMidpoint_sq_le`,
  `Papers.arxiv_2508_16306.integrable_norm_trueMidpoint_sub_empiricalMidpoint_sq`,
  `Papers.arxiv_2508_16306.integral_norm_trueMidpoint_sub_empiricalMidpoint_sq_le`,
  `Papers.arxiv_2508_16306.exp_smul_discretizedTrueMidpoint_sub_rescaledDiscretizedMidpoint`,
  `Papers.arxiv_2508_16306.norm_discretizedTrueMidpoint_sub_rescaledDiscretizedMidpoint`,
  `Papers.arxiv_2508_16306.norm_trueMidpoint_sub_discretizedTrueMidpoint_sq_le`: Lemma A.3
  midpoint error decomposition and rescaled discretized midpoint bridge.
* `Papers.arxiv_2508_16306.klDiv_ouMarginal_stdGaussian_ne_top`,
  `Papers.arxiv_2508_16306.klDiv_ouMarginal_stdGaussian_le_exp_neg_two_mul`,
  `Papers.arxiv_2508_16306.toReal_klDiv_ouMarginal_stdGaussian_le_exp_neg_two_mul`,
  `Papers.arxiv_2508_16306.klDiv_ouMarginal_stdGaussian_le`,
  `Papers.arxiv_2508_16306.toReal_klDiv_ouMarginal_stdGaussian_le`: forward-OU initialization
  KL convergence bounds to the standard Gaussian distribution.

## Source correspondence

* `main.tex`, Section 3.1 (lines 237–262) and Proof of Theorem 3.1
  (lines 1133–1153): multi-step KL decomposition and `(d + m₂) e^{-T}` initialization bound.
* `main.tex`, Lemma A.1 (,
  lines 374–410): conditional Gaussian KL identity per discretization interval.
* `main.tex`, Lemma A.2
  (, lines 415–428): data-processing inequality and
  KL chain-rule aggregation.
* `main.tex`, Lemma A.3 (,
  lines 438–467) and Section A.2 (lines 480–501): midpoint `L²` decomposition and rescaled
  Exponential Integrator bridge.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal Matrix.Norms.Frobenius RealInnerProductSpace

namespace Papers.arxiv_2508_16306

/-! ### Private Matrix and Grid Helpers -/

private lemma posSemidef_smul_one (d : ℕ) {c : ℝ} (hc : 0 ≤ c) :
    (c • (1 : Matrix (Fin d) (Fin d) ℝ)).PosSemidef :=
  Matrix.PosSemidef.one.smul hc

private lemma posDef_smul_one (d : ℕ) {c : ℝ} (hc : 0 < c) :
    (c • (1 : Matrix (Fin d) (Fin d) ℝ)).PosDef :=
  Matrix.PosDef.one.smul hc

private lemma inv_smul_one (d : ℕ) {c : ℝ} (hc : c ≠ 0) :
    (c • (1 : Matrix (Fin d) (Fin d) ℝ))⁻¹ = c⁻¹ • (1 : Matrix (Fin d) (Fin d) ℝ) := by
  apply Matrix.inv_eq_right_inv
  rw [smul_mul_smul_comm, one_mul, mul_inv_cancel₀ hc, one_smul]

private lemma toEuclideanLin_smul_one {d : ℕ} (c : ℝ) (v : EuclideanSpace ℝ (Fin d)) :
    (c • (1 : Matrix (Fin d) (Fin d) ℝ)).toEuclideanLin v = c • v := by
  simp

private lemma grid_t_pos {t : ℕ → ℝ} {K : ℕ} {δ T : ℝ} (hg : IsValidGrid t K δ T) :
    ∀ j, j ≤ K + 1 → 0 < t j
  | 0, _ => by rw [hg.t_zero]; exact hg.delta_pos
  | j + 1, hj => (grid_t_pos hg j (by omega)).trans (hg.strict_mono j (by omega))

private lemma grid_stepSize_pos {t : ℕ → ℝ} {K : ℕ} {δ T : ℝ} (hg : IsValidGrid t K δ T)
    {k : ℕ} (hk1 : 1 ≤ k) (hkK : k ≤ K + 1) :
    0 < stepSize t k := by
  rw [stepSize_apply, sub_pos]
  have hsub : k - 1 + 1 = k := by omega
  rw [← hsub]
  exact hg.strict_mono (k - 1) (by omega)

private lemma stepSize_add_stepSize_pred (t : ℕ → ℝ) (k : ℕ) :
    stepSize t k + stepSize t (k - 1) = t k - t (k - 2) := by
  simp only [stepSize_apply, Nat.sub_sub]
  ring

/-! ### 1. Forward Ornstein–Uhlenbeck Semigroup Property -/

private lemma ouVariance_add_exp_mul_ouVariance (s h : ℝ) :
    ouVariance h + Real.exp (-h) * Real.exp (-h) * ouVariance s = ouVariance (s + h) := by
  rw [ouVariance_def, ouVariance_def, ouVariance_def, ← Real.exp_add]
  have h1 : -h + -h = -2 * h := by ring
  have h2 : -2 * h + -2 * s = -2 * (s + h) := by ring
  rw [h1]
  calc
    1 - Real.exp (-2 * h) + Real.exp (-2 * h) * (1 - Real.exp (-2 * s))
        = 1 - Real.exp (-2 * h) * Real.exp (-2 * s) := by ring
    _ = 1 - Real.exp (-2 * (s + h)) := by rw [← Real.exp_add, h2]

/-- **Forward OU kernel semigroup identity**: for `0 ≤ s` and `0 ≤ h`, evolving from `y` for time
`s` under `forwardOUKernel d s` and then applying `noisingStepKernel d h` equals
`forwardOUKernel d (s + h) y`. -/
theorem forwardOUKernel_bind_noisingStepKernel (d : ℕ) {s h : ℝ} (hs : 0 ≤ s) (hh : 0 ≤ h)
    (y : EuclideanSpace ℝ (Fin d)) :
    (forwardOUKernel d s y).bind (noisingStepKernel d h) = forwardOUKernel d (s + h) y := by
  have hSs := posSemidef_smul_one d (ouVariance_nonneg hs)
  have hSh := posSemidef_smul_one d (ouVariance_nonneg hh)
  have hSsh := posSemidef_smul_one d (ouVariance_nonneg (add_nonneg hs hh))
  have : IsProbabilityMeasure ((forwardOUKernel d s y).bind (noisingStepKernel d h)) := by
    have : IsProbabilityMeasure (forwardOUKernel d s y) := by
      rw [forwardOUKernel_apply]; infer_instance
    exact MeasureTheory.isProbabilityMeasure_bind
      (Kernel.measurable _).aemeasurable (.of_forall fun x ↦ by
        rw [noisingStepKernel_apply, noisingStepMeasure_apply]; infer_instance)
  have : IsProbabilityMeasure (forwardOUKernel d (s + h) y) := by
    rw [forwardOUKernel_apply]; infer_instance
  apply Measure.ext_of_charFun
  ext ξ
  rw [Measure.charFun_bind _ (Kernel.measurable _).aemeasurable]
  have hpt : ∀ x : EuclideanSpace ℝ (Fin d),
      charFun (noisingStepKernel d h x) ξ =
        Complex.exp (-((ξ.ofLp ⬝ᵥ
            (ouVariance h • (1 : Matrix (Fin d) (Fin d) ℝ)).mulVec ξ.ofLp : ℝ) : ℂ) / 2) *
          Complex.exp ((⟪x, Real.exp (-h) • ξ⟫ : ℝ) * Complex.I) := fun x ↦ by
    rw [noisingStepKernel_apply, noisingStepMeasure_apply, charFun_multivariateGaussian hSh]
    have hinner : ⟪ξ, Real.exp (-h) • x⟫ = ⟪x, Real.exp (-h) • ξ⟫ := by
      rw [inner_smul_right, inner_smul_right, real_inner_comm]
    rw [hinner, ← Complex.exp_add]
    congr 1
    ring
  simp_rw [hpt, integral_const_mul, ← charFun_apply]
  rw [forwardOUKernel_apply, charFun_multivariateGaussian hSs, forwardOUKernel_apply,
    charFun_multivariateGaussian hSsh, ← Complex.exp_add]
  congr 1
  have hmean : ⟪Real.exp (-h) • ξ, Real.exp (-s) • y⟫ = ⟪ξ, Real.exp (-(s + h)) • y⟫ := by
    rw [inner_smul_left, inner_smul_right, inner_smul_right, RCLike.conj_to_real, ← mul_assoc,
      ← Real.exp_add]
    have hexp : -h + -s = -(s + h) := by ring
    rw [hexp]
  have hquad1 : ξ.ofLp ⬝ᵥ (ouVariance h • (1 : Matrix (Fin d) (Fin d) ℝ)).mulVec ξ.ofLp =
      ouVariance h * (ξ.ofLp ⬝ᵥ ξ.ofLp) := by
    simp [Matrix.smul_mulVec, dotProduct_smul]
  have hquad2 : (Real.exp (-h) • ξ).ofLp ⬝ᵥ
      (ouVariance s • (1 : Matrix (Fin d) (Fin d) ℝ)).mulVec (Real.exp (-h) • ξ).ofLp =
      Real.exp (-h) * Real.exp (-h) * ouVariance s * (ξ.ofLp ⬝ᵥ ξ.ofLp) := by
    simp only [WithLp.ofLp_smul, Matrix.smul_mulVec, Matrix.one_mulVec, smul_dotProduct,
      dotProduct_smul, smul_eq_mul]
    ring
  have hquad3 : ξ.ofLp ⬝ᵥ (ouVariance (s + h) • (1 : Matrix (Fin d) (Fin d) ℝ)).mulVec ξ.ofLp =
      ouVariance (s + h) * (ξ.ofLp ⬝ᵥ ξ.ofLp) := by
    simp [Matrix.smul_mulVec, dotProduct_smul]
  rw [hmean, hquad1, hquad2, hquad3, ← ouVariance_add_exp_mul_ouVariance s h]
  push_cast
  ring

/-- **Forward OU marginal semigroup identity**: for `0 ≤ s` and `0 ≤ h`, pushing
`ouMarginal pData s` forward through `noisingStepKernel d h` yields `ouMarginal pData (s + h)`. -/
theorem ouMarginal_bind_noisingStepKernel {d : ℕ}
    (pData : Measure (EuclideanSpace ℝ (Fin d))) {s h : ℝ} (hs : 0 ≤ s) (hh : 0 ≤ h) :
    (ouMarginal pData s).bind (noisingStepKernel d h) = ouMarginal pData (s + h) := by
  rw [ouMarginal_def, ouMarginal_def,
    Measure.bind_bind (Kernel.measurable _).aemeasurable (Kernel.measurable _).aemeasurable]
  congr 1
  funext y
  exact forwardOUKernel_bind_noisingStepKernel d hs hh y

/-! ### 2. Lemma A.1 — Conditional Gaussian KL Identity -/

/-- For positive step size `0 < h`, the relative entropy between two forward-noising step Gaussians
`noisingStepMeasure h w₁` and `noisingStepMeasure h w₂` is finite. -/
theorem klDiv_noisingStepMeasure_ne_top {d : ℕ} {h : ℝ} (hh : 0 < h)
    (w₁ w₂ : EuclideanSpace ℝ (Fin d)) :
    InformationTheory.klDiv (noisingStepMeasure h w₁) (noisingStepMeasure h w₂) ≠ ⊤ := by
  rw [noisingStepMeasure_apply, noisingStepMeasure_apply]
  have hS := posDef_smul_one d (ouVariance_pos hh)
  exact InformationTheory.klDiv_multivariateGaussian_ne_top hS hS

/-- **Lemma A.1 (, real-valued form)**: for `0 < h`, the
KL divergence between `N(e^{-h} w₁, (1 - e^{-2h}) I_d)` and `N(e^{-h} w₂, (1 - e^{-2h}) I_d)`
equals `e^{-2h} ‖w₁ - w₂‖² / (2 (1 - e^{-2h}))`. -/
theorem toReal_klDiv_noisingStepMeasure_eq {d : ℕ} {h : ℝ} (hh : 0 < h)
    (w₁ w₂ : EuclideanSpace ℝ (Fin d)) :
    (InformationTheory.klDiv (noisingStepMeasure h w₁) (noisingStepMeasure h w₂)).toReal =
      Real.exp (-2 * h) * ‖w₁ - w₂‖ ^ 2 / (2 * (1 - Real.exp (-2 * h))) := by
  have hv : 0 < ouVariance h := ouVariance_pos hh
  have hS := posDef_smul_one d hv
  rw [noisingStepMeasure_apply, noisingStepMeasure_apply,
    InformationTheory.toReal_klDiv_multivariateGaussian_same_cov _ _ hS,
    inv_smul_one d hv.ne', ← smul_sub, toEuclideanLin_smul_one, inner_smul_right,
    inner_smul_left, inner_smul_right, RCLike.conj_to_real, real_inner_self_eq_norm_sq,
    norm_sub_rev w₂ w₁, ouVariance_def, ← mul_assoc, div_eq_mul_inv, mul_inv]
  have hexp : Real.exp (-h) * Real.exp (-h) = Real.exp (-2 * h) := by
    rw [← Real.exp_add]
    have h2 : -h + -h = -2 * h := by ring
    rw [h2]
  linear_combination 2⁻¹ * (1 - Real.exp (-2 * h))⁻¹ * ‖w₁ - w₂‖ ^ 2 * hexp

/-- **Lemma A.1 (, `ℝ≥0∞` form)**: for `0 < h`,
`klDiv (noisingStepMeasure h w₁) (noisingStepMeasure h w₂)` equals
`ENNReal.ofReal (e^{-2h} ‖w₁ - w₂‖² / (2 (1 - e^{-2h})))`. -/
theorem klDiv_noisingStepMeasure_eq {d : ℕ} {h : ℝ} (hh : 0 < h)
    (w₁ w₂ : EuclideanSpace ℝ (Fin d)) :
    InformationTheory.klDiv (noisingStepMeasure h w₁) (noisingStepMeasure h w₂) =
      ENNReal.ofReal
        (Real.exp (-2 * h) * ‖w₁ - w₂‖ ^ 2 / (2 * (1 - Real.exp (-2 * h)))) := by
  rw [← ENNReal.ofReal_toReal (klDiv_noisingStepMeasure_ne_top hh w₁ w₂),
    toReal_klDiv_noisingStepMeasure_eq hh w₁ w₂]

/-- Finiteness of the conditional KL divergence between the reference reverse-step law
`trueStepMeasure` and the empirical Algorithm 1 reverse-step law `empiricalStepMeasure`. -/
theorem klDiv_trueStepMeasure_empiricalStepMeasure_ne_top {d : ℕ}
    (pData : Measure (EuclideanSpace ℝ (Fin d)))
    (sHat : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    {t : ℕ → ℝ} {k : ℕ} (hh : 0 < stepSize t (k - 1)) (x : EuclideanSpace ℝ (Fin d)) :
    InformationTheory.klDiv
      (trueStepMeasure pData t k x) (empiricalStepMeasure sHat t k x) ≠ ⊤ := by
  rw [trueStepMeasure_def, empiricalStepMeasure_apply]
  exact klDiv_noisingStepMeasure_ne_top hh _ _

/-- **Lemma A.1 specialized to Algorithm 1 (`main.tex`, lines 374–388, real-valued form)**:
conditional KL divergence between `trueStepMeasure pData t k x` and
`empiricalStepMeasure sHat t k x`. -/
theorem toReal_klDiv_trueStepMeasure_empiricalStepMeasure {d : ℕ}
    (pData : Measure (EuclideanSpace ℝ (Fin d)))
    (sHat : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    {t : ℕ → ℝ} {k : ℕ} (hh : 0 < stepSize t (k - 1)) (x : EuclideanSpace ℝ (Fin d)) :
    (InformationTheory.klDiv
        (trueStepMeasure pData t k x) (empiricalStepMeasure sHat t k x)).toReal =
      Real.exp (-2 * stepSize t (k - 1)) *
        ‖trueMidpoint pData t k x - empiricalMidpoint sHat t k x‖ ^ 2 /
        (2 * (1 - Real.exp (-2 * stepSize t (k - 1)))) := by
  rw [trueStepMeasure_def, empiricalStepMeasure_apply]
  exact toReal_klDiv_noisingStepMeasure_eq hh _ _

/-- **Lemma A.1 specialized to Algorithm 1 (`main.tex`, lines 374–388, `ℝ≥0∞` form)**:
conditional KL divergence between `trueStepMeasure pData t k x` and
`empiricalStepMeasure sHat t k x`. -/
theorem klDiv_trueStepMeasure_empiricalStepMeasure {d : ℕ}
    (pData : Measure (EuclideanSpace ℝ (Fin d)))
    (sHat : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    {t : ℕ → ℝ} {k : ℕ} (hh : 0 < stepSize t (k - 1)) (x : EuclideanSpace ℝ (Fin d)) :
    InformationTheory.klDiv (trueStepMeasure pData t k x) (empiricalStepMeasure sHat t k x) =
      ENNReal.ofReal
        (Real.exp (-2 * stepSize t (k - 1)) *
          ‖trueMidpoint pData t k x - empiricalMidpoint sHat t k x‖ ^ 2 /
          (2 * (1 - Real.exp (-2 * stepSize t (k - 1))))) := by
  rw [trueStepMeasure_def, empiricalStepMeasure_apply]
  exact klDiv_noisingStepMeasure_eq hh _ _

/-! ### 3. Lemma A.2 — Data Processing and Chain-Rule KL Aggregation -/

/-- **Single-step Markov-kernel KL decomposition (data processing + chain rule)**: for finite
measures `μ, ν` and Markov kernels `κ₁, κ₂`, pushing `(μ ⊗ₘ κ₁)` and `(ν ⊗ₘ κ₂)` onto their
second coordinate bounds `klDiv (μ.bind κ₁) (ν.bind κ₂)` by
`klDiv μ ν + ∫⁻ x, klDiv (κ₁ x) (κ₂ x) ∂μ`. -/
theorem klDiv_bind_le_klDiv_add_lintegral {α β : Type*}
    [MeasurableSpace α] [MeasurableSpace β]
    [MeasurableSpace.CountableOrCountablyGenerated α β]
    (μ ν : Measure α) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (κ₁ κ₂ : Kernel α β) [IsMarkovKernel κ₁] [IsMarkovKernel κ₂] :
    InformationTheory.klDiv (μ.bind κ₁) (ν.bind κ₂) ≤
      InformationTheory.klDiv μ ν + ∫⁻ x, InformationTheory.klDiv (κ₁ x) (κ₂ x) ∂μ :=
  InformationTheory.klDiv_comp_le_klDiv_add_lintegral

private lemma measurable_empiricalMidpoint {d : ℕ}
    {sHat : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} {t : ℕ → ℝ} {k : ℕ}
    (hs : Measurable (sHat (t k))) :
    Measurable (empiricalMidpoint sHat t k) := by
  set c₁ : ℝ := Real.exp (stepSize t k + stepSize t (k - 1))
  set c₂ : ℝ := c₁ - 1
  have hfn : empiricalMidpoint sHat t k = fun x ↦ c₁ • x + c₂ • sHat (t k) x :=
    funext (empiricalMidpoint_apply sHat t k)
  rw [hfn]
  exact (measurable_id.const_smul c₁).add (hs.const_smul c₂)

private def trueStepKernel {d : ℕ} (pData : Measure (EuclideanSpace ℝ (Fin d)))
    (t : ℕ → ℝ) (k : ℕ) (hm : Measurable (trueMidpoint pData t k)) :
    Kernel (EuclideanSpace ℝ (Fin d)) (EuclideanSpace ℝ (Fin d)) :=
  Kernel.comap (noisingStepKernel d (stepSize t (k - 1))) (trueMidpoint pData t k) hm

private instance instIsMarkovKernelTrueStepKernel {d : ℕ}
    (pData : Measure (EuclideanSpace ℝ (Fin d))) (t : ℕ → ℝ) (k : ℕ)
    (hm : Measurable (trueMidpoint pData t k)) :
    IsMarkovKernel (trueStepKernel pData t k hm) := by
  unfold trueStepKernel; infer_instance

private lemma trueStepKernel_apply {d : ℕ} (pData : Measure (EuclideanSpace ℝ (Fin d)))
    (t : ℕ → ℝ) (k : ℕ) (hm : Measurable (trueMidpoint pData t k))
    (x : EuclideanSpace ℝ (Fin d)) :
    trueStepKernel pData t k hm x = trueStepMeasure pData t k x := by
  rw [trueStepKernel, Kernel.comap_apply, noisingStepKernel_apply, trueStepMeasure_def]

private lemma trueStepKernel_coe {d : ℕ} (pData : Measure (EuclideanSpace ℝ (Fin d)))
    (t : ℕ → ℝ) (k : ℕ) (hm : Measurable (trueMidpoint pData t k)) :
    ⇑(trueStepKernel pData t k hm) = trueStepMeasure pData t k :=
  funext (trueStepKernel_apply pData t k hm)

private def empiricalStepKernel {d : ℕ}
    (sHat : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) (t : ℕ → ℝ) (k : ℕ)
    (hs : Measurable (sHat (t k))) :
    Kernel (EuclideanSpace ℝ (Fin d)) (EuclideanSpace ℝ (Fin d)) :=
  Kernel.comap (noisingStepKernel d (stepSize t (k - 1))) (empiricalMidpoint sHat t k)
    (measurable_empiricalMidpoint hs)

private instance instIsMarkovKernelEmpiricalStepKernel {d : ℕ}
    (sHat : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) (t : ℕ → ℝ) (k : ℕ)
    (hs : Measurable (sHat (t k))) :
    IsMarkovKernel (empiricalStepKernel sHat t k hs) := by
  unfold empiricalStepKernel; infer_instance

private lemma empiricalStepKernel_apply {d : ℕ}
    (sHat : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) (t : ℕ → ℝ) (k : ℕ)
    (hs : Measurable (sHat (t k))) (x : EuclideanSpace ℝ (Fin d)) :
    empiricalStepKernel sHat t k hs x = empiricalStepMeasure sHat t k x := by
  rw [empiricalStepKernel, Kernel.comap_apply, noisingStepKernel_apply, empiricalStepMeasure_apply]

private lemma empiricalStepKernel_coe {d : ℕ}
    (sHat : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) (t : ℕ → ℝ) (k : ℕ)
    (hs : Measurable (sHat (t k))) :
    ⇑(empiricalStepKernel sHat t k hs) = empiricalStepMeasure sHat t k :=
  funext (empiricalStepKernel_apply sHat t k hs)

/-- Every Algorithm 1 marginal `algMarginal sHat t K j` (`1 ≤ j ≤ K + 1`) is a probability measure
whenever the score estimator `sHat (t k)` is Borel measurable for `2 ≤ k ≤ K + 1`. -/
theorem isProbabilityMeasure_algMarginal {d : ℕ}
    (sHat : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) {t : ℕ → ℝ} {K : ℕ}
    (hsHat : ∀ k, 2 ≤ k → k ≤ K + 1 → Measurable (sHat (t k)))
    {j : ℕ} (hj1 : 1 ≤ j) (hjK : j ≤ K + 1) :
    IsProbabilityMeasure (algMarginal sHat t K j) := by
  suffices ∀ m, m ≤ K → IsProbabilityMeasure (algMarginal sHat t K (K + 1 - m)) by
    have hidx : K + 1 - (K + 1 - j) = j := by omega
    rw [← hidx]
    exact this (K + 1 - j) (by omega)
  intro m hm
  induction m with
  | zero =>
    rw [Nat.sub_zero, algMarginal_init]
    infer_instance
  | succ m ih =>
    have : IsProbabilityMeasure (algMarginal sHat t K (K + 1 - m)) := ih (by omega)
    have hsub : K + 1 - (m + 1) = K + 1 - m - 1 := by omega
    have hs := hsHat (K + 1 - m) (by omega) (by omega)
    rw [hsub, algMarginal_step sHat t K (by omega) (by omega),
      ← empiricalStepKernel_coe sHat t (K + 1 - m) hs]
    infer_instance

/-- **Reference step marginal invariance**: combining pushforward invariance of the Probability Flow
ODE from `t_k` to `t_{k-2}` with the forward OU semigroup step of length `h_{k-1}` shows that
`(ouMarginal pData (t k)).bind (trueStepMeasure pData t k) = ouMarginal pData (t (k - 1))`. -/
theorem ouMarginal_bind_trueStepMeasure_eq {d : ℕ}
    (pData : Measure (EuclideanSpace ℝ (Fin d)))
    {t : ℕ → ℝ} {K : ℕ} {δ T : ℝ} (hg : IsValidGrid t K δ T)
    {k : ℕ} (hk2 : 2 ≤ k) (hkK : k ≤ K + 1)
    (h_meas : Measurable (trueMidpoint pData t k))
    (h_map : (ouMarginal pData (t k)).map (trueMidpoint pData t k) = ouMarginal pData (t (k - 2))) :
    (ouMarginal pData (t k)).bind (trueStepMeasure pData t k) = ouMarginal pData (t (k - 1)) := by
  have hfn : trueStepMeasure pData t k =
      fun x ↦ noisingStepKernel d (stepSize t (k - 1)) (trueMidpoint pData t k x) := by
    funext x
    rw [trueStepMeasure_def, noisingStepKernel_apply]
  rw [hfn, ← Measure.bind_map h_meas.aemeasurable (Kernel.measurable _).aemeasurable, h_map,
    ouMarginal_bind_noisingStepKernel pData (grid_t_pos hg (k - 2) (by omega)).le
      (grid_stepSize_pos hg (by omega) (by omega)).le]
  have htime : t (k - 2) + stepSize t (k - 1) = t (k - 1) := by
    rw [stepSize_apply]
    have hidx : k - 1 - 1 = k - 2 := by omega
    rw [hidx]; ring
  rw [htime]

/-- **Lemma A.2 (, general marginal-invariance
form)**: downward telescoping of `klDiv` across the reverse transitions from `K + 1` down to `1`
given `(ouMarginal pData (t k)).bind (trueStepMeasure pData t k) = ouMarginal pData (t (k - 1))`. -/
theorem klDiv_ouMarginal_algMarginal_le_of_bind_eq {d : ℕ}
    (pData : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure pData]
    (sHat : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    {t : ℕ → ℝ} {K : ℕ}
    (hsHat : ∀ k, 2 ≤ k → k ≤ K + 1 → Measurable (sHat (t k)))
    (h_ref_marg : ∀ k, 2 ≤ k → k ≤ K + 1 →
      Measurable (trueMidpoint pData t k) ∧
        (ouMarginal pData (t k)).bind (trueStepMeasure pData t k) =
          ouMarginal pData (t (k - 1))) :
    InformationTheory.klDiv (ouMarginal pData (t 1)) (algMarginal sHat t K 1) ≤
      InformationTheory.klDiv (ouMarginal pData (t (K + 1))) (algMarginal sHat t K (K + 1)) +
        ∑ k ∈ Finset.Icc 2 (K + 1),
          ∫⁻ x, InformationTheory.klDiv
            (trueStepMeasure pData t k x) (empiricalStepMeasure sHat t k x)
            ∂ouMarginal pData (t k) := by
  suffices ∀ m, m ≤ K →
      InformationTheory.klDiv
        (ouMarginal pData (t (K + 1 - m))) (algMarginal sHat t K (K + 1 - m)) ≤
        InformationTheory.klDiv (ouMarginal pData (t (K + 1))) (algMarginal sHat t K (K + 1)) +
          ∑ k ∈ Finset.Icc (K + 1 - m + 1) (K + 1),
            ∫⁻ x, InformationTheory.klDiv
              (trueStepMeasure pData t k x) (empiricalStepMeasure sHat t k x)
              ∂ouMarginal pData (t k) by
    have hK : K + 1 - K = 1 := by omega
    have hK1 : K + 1 - K + 1 = 2 := by omega
    simpa only [hK, hK1] using this K le_rfl
  intro m hm
  induction m with
  | zero => simp
  | succ m ih =>
    set k := K + 1 - m
    have hk2 : 2 ≤ k := by omega
    have hkK : k ≤ K + 1 := by omega
    have hsub : K + 1 - (m + 1) = k - 1 := by omega
    have hsub1 : k - 1 + 1 = k := by omega
    obtain ⟨hm_true, hbind_true⟩ := h_ref_marg k hk2 hkK
    have hm_emp := hsHat k hk2 hkK
    have : IsProbabilityMeasure (algMarginal sHat t K k) :=
      isProbabilityMeasure_algMarginal sHat hsHat (by omega) hkK
    have hstep : InformationTheory.klDiv
        (ouMarginal pData (t (k - 1))) (algMarginal sHat t K (k - 1)) ≤
        InformationTheory.klDiv (ouMarginal pData (t k)) (algMarginal sHat t K k) +
          ∫⁻ x, InformationTheory.klDiv
            (trueStepMeasure pData t k x) (empiricalStepMeasure sHat t k x)
            ∂ouMarginal pData (t k) := by
      rw [← hbind_true, algMarginal_step sHat t K (by omega) hkK]
      simpa only [trueStepKernel_coe pData t k hm_true,
        empiricalStepKernel_coe sHat t k hm_emp, trueStepKernel_apply,
        empiricalStepKernel_apply] using
        klDiv_bind_le_klDiv_add_lintegral
          (ouMarginal pData (t k)) (algMarginal sHat t K k)
          (trueStepKernel pData t k hm_true) (empiricalStepKernel sHat t k hm_emp)
    rw [hsub, hsub1]
    have hIcc : Finset.Icc k (K + 1) = insert k (Finset.Icc (k + 1) (K + 1)) := by
      ext j
      simp only [Finset.mem_Icc, Finset.mem_insert]
      omega
    rw [hIcc, Finset.sum_insert (by simp)]
    refine hstep.trans ((add_le_add (ih (by omega)) le_rfl).trans_eq ?_)
    ac_rfl

/-- **Lemma A.2 (, `ℝ≥0∞` form)**: under a valid
discretization grid `IsValidGrid t K δ T`, measurable empirical scores `sHat (t k)`, and exact
Probability Flow ODE marginal pushforward `h_flow`, the output KL divergence at `t₁` is bounded by
the initialization KL at `t_{K+1}` plus the sum of expected conditional step KL divergences. -/
theorem klDiv_ouMarginal_algMarginal_le {d : ℕ}
    (pData : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure pData]
    (sHat : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    {t : ℕ → ℝ} {K : ℕ} {δ T : ℝ} (hg : IsValidGrid t K δ T)
    (hsHat : ∀ k, 2 ≤ k → k ≤ K + 1 → Measurable (sHat (t k)))
    (h_flow : ∀ k, 2 ≤ k → k ≤ K + 1 →
      Measurable (trueMidpoint pData t k) ∧
        (ouMarginal pData (t k)).map (trueMidpoint pData t k) = ouMarginal pData (t (k - 2))) :
    InformationTheory.klDiv (ouMarginal pData (t 1)) (algMarginal sHat t K 1) ≤
      InformationTheory.klDiv (ouMarginal pData (t (K + 1))) (algMarginal sHat t K (K + 1)) +
        ∑ k ∈ Finset.Icc 2 (K + 1),
          ∫⁻ x, InformationTheory.klDiv
            (trueStepMeasure pData t k x) (empiricalStepMeasure sHat t k x)
            ∂ouMarginal pData (t k) :=
  klDiv_ouMarginal_algMarginal_le_of_bind_eq pData sHat hsHat fun k hk2 hkK ↦
    ⟨(h_flow k hk2 hkK).1,
      ouMarginal_bind_trueStepMeasure_eq pData hg hk2 hkK
        (h_flow k hk2 hkK).1 (h_flow k hk2 hkK).2⟩

/-- Finiteness companion to Lemma A.2 (`klDiv_ouMarginal_algMarginal_le`): when the initialization
KL at `t_{K+1}` and each expected step KL divergence are finite, `klDiv` at `t₁` is finite. -/
theorem klDiv_ouMarginal_algMarginal_ne_top {d : ℕ}
    (pData : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure pData]
    (sHat : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    {t : ℕ → ℝ} {K : ℕ} {δ T : ℝ} (hg : IsValidGrid t K δ T)
    (hsHat : ∀ k, 2 ≤ k → k ≤ K + 1 → Measurable (sHat (t k)))
    (h_flow : ∀ k, 2 ≤ k → k ≤ K + 1 →
      Measurable (trueMidpoint pData t k) ∧
        (ouMarginal pData (t k)).map (trueMidpoint pData t k) = ouMarginal pData (t (k - 2)))
    (h_init : InformationTheory.klDiv
      (ouMarginal pData (t (K + 1))) (algMarginal sHat t K (K + 1)) ≠ ⊤)
    (h_step : ∀ k, 2 ≤ k → k ≤ K + 1 →
      (∫⁻ x, InformationTheory.klDiv
        (trueStepMeasure pData t k x) (empiricalStepMeasure sHat t k x)
        ∂ouMarginal pData (t k)) ≠ ⊤) :
    InformationTheory.klDiv (ouMarginal pData (t 1)) (algMarginal sHat t K 1) ≠ ⊤ := by
  refine ne_top_of_le_ne_top ?_ (klDiv_ouMarginal_algMarginal_le pData sHat hg hsHat h_flow)
  refine ENNReal.add_ne_top.mpr ⟨h_init, ?_⟩
  rw [ne_eq, ENNReal.sum_eq_top]
  rintro ⟨k, hk, hktop⟩
  rw [Finset.mem_Icc] at hk
  exact h_step k hk.1 hk.2 hktop

/-- **Lemma A.2 (, real-valued `.toReal` form)**:
real-valued KL bound across the discretization grid when the initialization KL and intervalwise
expected conditional KL divergences are finite. -/
theorem toReal_klDiv_ouMarginal_algMarginal_le {d : ℕ}
    (pData : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure pData]
    (sHat : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    {t : ℕ → ℝ} {K : ℕ} {δ T : ℝ} (hg : IsValidGrid t K δ T)
    (hsHat : ∀ k, 2 ≤ k → k ≤ K + 1 → Measurable (sHat (t k)))
    (h_flow : ∀ k, 2 ≤ k → k ≤ K + 1 →
      Measurable (trueMidpoint pData t k) ∧
        (ouMarginal pData (t k)).map (trueMidpoint pData t k) = ouMarginal pData (t (k - 2)))
    (h_init : InformationTheory.klDiv
      (ouMarginal pData (t (K + 1))) (algMarginal sHat t K (K + 1)) ≠ ⊤)
    (h_step : ∀ k, 2 ≤ k → k ≤ K + 1 →
      (∫⁻ x, InformationTheory.klDiv
        (trueStepMeasure pData t k x) (empiricalStepMeasure sHat t k x)
        ∂ouMarginal pData (t k)) ≠ ⊤) :
    (InformationTheory.klDiv (ouMarginal pData (t 1)) (algMarginal sHat t K 1)).toReal ≤
      (InformationTheory.klDiv
        (ouMarginal pData (t (K + 1))) (algMarginal sHat t K (K + 1))).toReal +
        ∑ k ∈ Finset.Icc 2 (K + 1),
          ∫ x, (InformationTheory.klDiv
            (trueStepMeasure pData t k x) (empiricalStepMeasure sHat t k x)).toReal
            ∂ouMarginal pData (t k) := by
  have hsum_ne : (∑ k ∈ Finset.Icc 2 (K + 1),
      ∫⁻ x, InformationTheory.klDiv
        (trueStepMeasure pData t k x) (empiricalStepMeasure sHat t k x)
        ∂ouMarginal pData (t k)) ≠ ⊤ := by
    rw [ne_eq, ENNReal.sum_eq_top]
    rintro ⟨k, hk, hktop⟩
    rw [Finset.mem_Icc] at hk
    exact h_step k hk.1 hk.2 hktop
  have hrhs_ne := ENNReal.add_ne_top.mpr ⟨h_init, hsum_ne⟩
  have hmono := ENNReal.toReal_mono hrhs_ne
    (klDiv_ouMarginal_algMarginal_le pData sHat hg hsHat h_flow)
  rw [ENNReal.toReal_add h_init hsum_ne,
    ENNReal.toReal_sum fun k hk ↦ h_step k (Finset.mem_Icc.mp hk).1 (Finset.mem_Icc.mp hk).2]
    at hmono
  refine hmono.trans_eq (congrArg _ (Finset.sum_congr rfl fun k hk ↦ ?_))
  obtain ⟨hk2, hkK⟩ := Finset.mem_Icc.mp hk
  have hm_true := (h_flow k hk2 hkK).1
  have hm_emp := hsHat k hk2 hkK
  have hmeas : Measurable fun x ↦ InformationTheory.klDiv
      (trueStepMeasure pData t k x) (empiricalStepMeasure sHat t k x) := by
    simp_rw [← trueStepKernel_apply pData t k hm_true,
      ← empiricalStepKernel_apply sHat t k hm_emp]
    exact ProbabilityTheory.Kernel.measurable_klDiv
      (trueStepKernel pData t k hm_true) (empiricalStepKernel sHat t k hm_emp)
  have hne : ∀ x, InformationTheory.klDiv
      (trueStepMeasure pData t k x) (empiricalStepMeasure sHat t k x) ≠ ⊤ :=
    klDiv_trueStepMeasure_empiricalStepMeasure_ne_top pData sHat
      (grid_stepSize_pos hg (by omega) (by omega))
  exact (integral_toReal hmeas.aemeasurable (.of_forall fun x ↦ (hne x).lt_top)).symm

/-- **Combined Lemmas A.1 & A.2 (`main.tex`, lines 1135–1140)**: when the midpoint error is
square-integrable under `ouMarginal pData (t k)` at each step `2 ≤ k ≤ K + 1` and the initialization
KL at `t_{K+1}` is finite, `klDiv` at `t₁` is finite and bounded in `.toReal` by the initialization
KL plus `∑_{k=2}^{K+1} (e^{-2 h_{k-1}} / (2 (1 - e^{-2 h_{k-1}}))) E[‖x_{k-0.5} - x̂_{k-0.5}‖²]`. -/
theorem toReal_klDiv_ouMarginal_algMarginal_le_sum_midpoint_sq {d : ℕ}
    (pData : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure pData]
    (sHat : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    {t : ℕ → ℝ} {K : ℕ} {δ T : ℝ} (hg : IsValidGrid t K δ T)
    (hsHat : ∀ k, 2 ≤ k → k ≤ K + 1 → Measurable (sHat (t k)))
    (h_flow : ∀ k, 2 ≤ k → k ≤ K + 1 →
      Measurable (trueMidpoint pData t k) ∧
        (ouMarginal pData (t k)).map (trueMidpoint pData t k) = ouMarginal pData (t (k - 2)))
    (h_init : InformationTheory.klDiv
      (ouMarginal pData (t (K + 1))) (algMarginal sHat t K (K + 1)) ≠ ⊤)
    (h_int : ∀ k, 2 ≤ k → k ≤ K + 1 →
      Integrable (fun x ↦ ‖trueMidpoint pData t k x - empiricalMidpoint sHat t k x‖ ^ 2)
        (ouMarginal pData (t k))) :
    InformationTheory.klDiv (ouMarginal pData (t 1)) (algMarginal sHat t K 1) ≠ ⊤ ∧
      (InformationTheory.klDiv (ouMarginal pData (t 1)) (algMarginal sHat t K 1)).toReal ≤
        (InformationTheory.klDiv
          (ouMarginal pData (t (K + 1))) (algMarginal sHat t K (K + 1))).toReal +
          ∑ k ∈ Finset.Icc 2 (K + 1),
            Real.exp (-2 * stepSize t (k - 1)) /
              (2 * (1 - Real.exp (-2 * stepSize t (k - 1)))) *
              ∫ x, ‖trueMidpoint pData t k x - empiricalMidpoint sHat t k x‖ ^ 2
                ∂ouMarginal pData (t k) := by
  have h_step : ∀ k, 2 ≤ k → k ≤ K + 1 →
      (∫⁻ x, InformationTheory.klDiv
        (trueStepMeasure pData t k x) (empiricalStepMeasure sHat t k x)
        ∂ouMarginal pData (t k)) ≠ ⊤ := fun k hk2 hkK ↦ by
    have hh := grid_stepSize_pos hg (k := k - 1) (by omega) (by omega)
    simp_rw [klDiv_trueStepMeasure_empiricalStepMeasure pData sHat hh]
    set c := Real.exp (-2 * stepSize t (k - 1)) / (2 * (1 - Real.exp (-2 * stepSize t (k - 1))))
    have hc : 0 ≤ c := by
      have hv : 0 < 1 - Real.exp (-2 * stepSize t (k - 1)) := by
        simpa [ouVariance_def] using ouVariance_pos hh
      positivity
    have hrew : (fun x ↦ ENNReal.ofReal (Real.exp (-2 * stepSize t (k - 1)) *
        ‖trueMidpoint pData t k x - empiricalMidpoint sHat t k x‖ ^ 2 /
        (2 * (1 - Real.exp (-2 * stepSize t (k - 1)))))) =
        fun x ↦ ENNReal.ofReal
          (c * ‖trueMidpoint pData t k x - empiricalMidpoint sHat t k x‖ ^ 2) := by
      ext x; congr 1; ring
    rw [hrew, ← ofReal_integral_eq_lintegral_ofReal ((h_int k hk2 hkK).const_mul c)
      (.of_forall fun x ↦ mul_nonneg hc (sq_nonneg _))]
    exact ENNReal.ofReal_ne_top
  refine ⟨klDiv_ouMarginal_algMarginal_ne_top pData sHat hg hsHat h_flow h_init h_step, ?_⟩
  refine (toReal_klDiv_ouMarginal_algMarginal_le pData sHat hg hsHat h_flow h_init h_step).trans_eq
    (congrArg _ (Finset.sum_congr rfl fun k hk ↦ ?_))
  obtain ⟨hk2, hkK⟩ := Finset.mem_Icc.mp hk
  have hh := grid_stepSize_pos hg (k := k - 1) (by omega) (by omega)
  simp_rw [toReal_klDiv_trueStepMeasure_empiricalStepMeasure pData sHat hh]
  have hrew : (fun x ↦ Real.exp (-2 * stepSize t (k - 1)) *
      ‖trueMidpoint pData t k x - empiricalMidpoint sHat t k x‖ ^ 2 /
      (2 * (1 - Real.exp (-2 * stepSize t (k - 1))))) =
      fun x ↦ (Real.exp (-2 * stepSize t (k - 1)) /
        (2 * (1 - Real.exp (-2 * stepSize t (k - 1))))) *
        ‖trueMidpoint pData t k x - empiricalMidpoint sHat t k x‖ ^ 2 := by
    ext x; ring
  rw [hrew, integral_const_mul]

/-! ### 4. Lemma A.3 — Squared `L²` Midpoint Error Decomposition and Rescaled Bridge -/

private lemma norm_sub_sq_le_two_mul_add {d : ℕ} (u v w : EuclideanSpace ℝ (Fin d)) :
    ‖u - w‖ ^ 2 ≤ 2 * ‖u - v‖ ^ 2 + 2 * ‖v - w‖ ^ 2 := by
  have hsplit : u - w = (u - v) + (v - w) := by abel
  have htri : ‖u - w‖ ≤ ‖u - v‖ + ‖v - w‖ := hsplit ▸ norm_add_le (u - v) (v - w)
  have h0 : 0 ≤ ‖u - w‖ := norm_nonneg _
  nlinarith [sq_nonneg (‖u - v‖ - ‖v - w‖)]

/-- Exact vector difference
`x̃_{k-0.5} - x̂_{k-0.5} = (e^{h_k + h_{k-1}} - 1) (s(t_k, x) - ŝ(t_k, x))` between the
discretized true midpoint and the empirical midpoint (`main.tex`, lines 463–465). -/
theorem discretizedTrueMidpoint_sub_empiricalMidpoint {d : ℕ}
    (pData : Measure (EuclideanSpace ℝ (Fin d)))
    (sHat : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (t : ℕ → ℝ) (k : ℕ) (x : EuclideanSpace ℝ (Fin d)) :
    discretizedTrueMidpoint pData t k x - empiricalMidpoint sHat t k x =
      (Real.exp (stepSize t k + stepSize t (k - 1)) - 1) •
        (score pData (t k) x - sHat (t k) x) := by
  rw [discretizedTrueMidpoint_def, empiricalMidpoint_apply, smul_sub]
  abel

/-- **Lemma A.3 (, pointwise form)**:
`‖x_{k-0.5} - x̂_{k-0.5}‖² ≤ 2 ‖x_{k-0.5} - x̃_{k-0.5}‖² + 2 (e^{h_k + h_{k-1}} - 1)² ‖s - ŝ‖²`. -/
theorem norm_trueMidpoint_sub_empiricalMidpoint_sq_le {d : ℕ}
    (pData : Measure (EuclideanSpace ℝ (Fin d)))
    (sHat : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (t : ℕ → ℝ) (k : ℕ) (x : EuclideanSpace ℝ (Fin d)) :
    ‖trueMidpoint pData t k x - empiricalMidpoint sHat t k x‖ ^ 2 ≤
      2 * ‖trueMidpoint pData t k x - discretizedTrueMidpoint pData t k x‖ ^ 2 +
        2 * (Real.exp (stepSize t k + stepSize t (k - 1)) - 1) ^ 2 *
          ‖score pData (t k) x - sHat (t k) x‖ ^ 2 := by
  refine (norm_sub_sq_le_two_mul_add (trueMidpoint pData t k x)
    (discretizedTrueMidpoint pData t k x) (empiricalMidpoint sHat t k x)).trans_eq ?_
  rw [discretizedTrueMidpoint_sub_empiricalMidpoint, norm_smul, Real.norm_eq_abs, mul_pow,
    sq_abs]
  ring

/-- Square-integrability of `x ↦ ‖trueMidpoint pData t k x - empiricalMidpoint sHat t k x‖²` under
`ouMarginal pData (t k)` from integrability of the discretization and score-estimation errors. -/
theorem integrable_norm_trueMidpoint_sub_empiricalMidpoint_sq {d : ℕ}
    {pData : Measure (EuclideanSpace ℝ (Fin d))}
    {sHat : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {t : ℕ → ℝ} {k : ℕ}
    (h_meas_true : Measurable (trueMidpoint pData t k))
    (h_meas_sHat : Measurable (sHat (t k)))
    (h_int_dis : Integrable
      (fun x ↦ ‖trueMidpoint pData t k x - discretizedTrueMidpoint pData t k x‖ ^ 2)
      (ouMarginal pData (t k)))
    (h_int_est : Integrable (fun x ↦ ‖score pData (t k) x - sHat (t k) x‖ ^ 2)
      (ouMarginal pData (t k))) :
    Integrable (fun x ↦ ‖trueMidpoint pData t k x - empiricalMidpoint sHat t k x‖ ^ 2)
      (ouMarginal pData (t k)) := by
  have hrhs : Integrable
      (fun x ↦ 2 * ‖trueMidpoint pData t k x - discretizedTrueMidpoint pData t k x‖ ^ 2 +
        2 * (Real.exp (stepSize t k + stepSize t (k - 1)) - 1) ^ 2 *
          ‖score pData (t k) x - sHat (t k) x‖ ^ 2)
      (ouMarginal pData (t k)) :=
    (h_int_dis.const_mul 2).add
      (h_int_est.const_mul (2 * (Real.exp (stepSize t k + stepSize t (k - 1)) - 1) ^ 2))
  have hmeas : Measurable
      (fun x ↦ ‖trueMidpoint pData t k x - empiricalMidpoint sHat t k x‖ ^ 2) :=
    ((h_meas_true.sub (measurable_empiricalMidpoint h_meas_sHat)).norm).pow_const 2
  refine hrhs.mono' hmeas.aestronglyMeasurable (.of_forall fun x ↦ ?_)
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  exact norm_trueMidpoint_sub_empiricalMidpoint_sq_le pData sHat t k x

/-- **Lemma A.3 (, expectation form)**: under
`ouMarginal pData (t k)`, `E[‖x_{k-0.5} - x̂_{k-0.5}‖²]` is bounded by
`2 E[‖x_{k-0.5} - x̃_{k-0.5}‖²] + 2 (e^{h_k+h_{k-1}} - 1)² E[‖s - ŝ‖²]`. -/
theorem integral_norm_trueMidpoint_sub_empiricalMidpoint_sq_le {d : ℕ}
    {pData : Measure (EuclideanSpace ℝ (Fin d))}
    {sHat : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {t : ℕ → ℝ} {k : ℕ}
    (h_meas_true : Measurable (trueMidpoint pData t k))
    (h_meas_sHat : Measurable (sHat (t k)))
    (h_int_dis : Integrable
      (fun x ↦ ‖trueMidpoint pData t k x - discretizedTrueMidpoint pData t k x‖ ^ 2)
      (ouMarginal pData (t k)))
    (h_int_est : Integrable (fun x ↦ ‖score pData (t k) x - sHat (t k) x‖ ^ 2)
      (ouMarginal pData (t k))) :
    (∫ x, ‖trueMidpoint pData t k x - empiricalMidpoint sHat t k x‖ ^ 2
        ∂ouMarginal pData (t k)) ≤
      2 * (∫ x, ‖trueMidpoint pData t k x - discretizedTrueMidpoint pData t k x‖ ^ 2
        ∂ouMarginal pData (t k)) +
        2 * (Real.exp (stepSize t k + stepSize t (k - 1)) - 1) ^ 2 *
          ∫ x, ‖score pData (t k) x - sHat (t k) x‖ ^ 2 ∂ouMarginal pData (t k) := by
  have hlhs := integrable_norm_trueMidpoint_sub_empiricalMidpoint_sq
    h_meas_true h_meas_sHat h_int_dis h_int_est
  have h1 := h_int_dis.const_mul 2
  have h2 := h_int_est.const_mul (2 * (Real.exp (stepSize t k + stepSize t (k - 1)) - 1) ^ 2)
  have h12 : Integrable (fun x ↦
      2 * ‖trueMidpoint pData t k x - discretizedTrueMidpoint pData t k x‖ ^ 2 +
        2 * (Real.exp (stepSize t k + stepSize t (k - 1)) - 1) ^ 2 *
          ‖score pData (t k) x - sHat (t k) x‖ ^ 2) (ouMarginal pData (t k)) := h1.add h2
  refine (integral_mono hlhs h12
    (norm_trueMidpoint_sub_empiricalMidpoint_sq_le pData sHat t k)).trans_eq ?_
  rw [integral_add h1 h2, integral_const_mul, integral_const_mul]

/-- **Rescaled-to-original discretized midpoint algebraic identity**: for `z = e^{t_k} x` and
`score pData (t k) x = e^{t_k} • rescaledScore pData (t k) z`, the rescaled image
`e^{t_{k-2}} x̃_{k-0.5}` differs from `z̃_{k-0.5}` by
`(1 / 2) e^{2 t_{k-2}} (e^{h_k + h_{k-1}} - 1)² s_r(t_k, z)`. -/
theorem exp_smul_discretizedTrueMidpoint_sub_rescaledDiscretizedMidpoint {d : ℕ}
    (pData : Measure (EuclideanSpace ℝ (Fin d))) (t : ℕ → ℝ) (k : ℕ)
    {x z : EuclideanSpace ℝ (Fin d)} (hz : z = Real.exp (t k) • x)
    (h_score : score pData (t k) x = Real.exp (t k) • rescaledScore pData (t k) z) :
    Real.exp (t (k - 2)) • discretizedTrueMidpoint pData t k x -
        rescaledDiscretizedMidpoint pData t k z =
      (2⁻¹ * Real.exp (2 * t (k - 2)) *
        (Real.exp (stepSize t k + stepSize t (k - 1)) - 1) ^ 2) •
        rescaledScore pData (t k) z := by
  set h' := stepSize t k + stepSize t (k - 1)
  have hh' : t (k - 2) + h' = t k := by
    have hstep : h' = t k - t (k - 2) := stepSize_add_stepSize_pred t k
    linarith
  rw [discretizedTrueMidpoint_def, rescaledDiscretizedMidpoint_def, h_score, smul_add, smul_smul,
    ← Real.exp_add, hh', ← hz, smul_smul, smul_smul]
  have hexp1 : Real.exp (t (k - 2)) * (Real.exp h' - 1) * Real.exp (t k) =
      Real.exp (2 * t (k - 2)) * Real.exp h' * (Real.exp h' - 1) := by
    rw [← hh']
    calc
      Real.exp (t (k - 2)) * (Real.exp h' - 1) * Real.exp (t (k - 2) + h')
          = (Real.exp (t (k - 2)) * Real.exp (t (k - 2) + h')) * (Real.exp h' - 1) := by ring
      _ = Real.exp (2 * t (k - 2) + h') * (Real.exp h' - 1) := by
          rw [← Real.exp_add]; congr 2; ring
      _ = Real.exp (2 * t (k - 2)) * Real.exp h' * (Real.exp h' - 1) := by
          rw [Real.exp_add]
  have hexp2 : Real.exp (2 * h') = Real.exp h' ^ 2 := by
    rw [sq, ← Real.exp_add]; congr 1; ring
  have hsub : ∀ (a b : ℝ) (u v : EuclideanSpace ℝ (Fin d)),
      (u + a • v) - (u + b • v) = (a - b) • v := fun a b u v ↦ by
    rw [sub_smul]; abel
  change (z + (Real.exp (t (k - 2)) * (Real.exp h' - 1) * Real.exp (t k)) •
      rescaledScore pData (t k) z) -
      (z + (2⁻¹ * Real.exp (2 * t (k - 2)) * (Real.exp (2 * h') - 1)) •
        rescaledScore pData (t k) z) =
    (2⁻¹ * Real.exp (2 * t (k - 2)) * (Real.exp h' - 1) ^ 2) • rescaledScore pData (t k) z
  rw [hsub, hexp1, hexp2]
  congr 1
  ring

/-- Norm of the rescaled discretized midpoint difference `‖e^{t_{k-2}} x̃_{k-0.5} - z̃_{k-0.5}‖`. -/
theorem norm_discretizedTrueMidpoint_sub_rescaledDiscretizedMidpoint {d : ℕ}
    (pData : Measure (EuclideanSpace ℝ (Fin d))) (t : ℕ → ℝ) (k : ℕ)
    {x z : EuclideanSpace ℝ (Fin d)} (hz : z = Real.exp (t k) • x)
    (h_score : score pData (t k) x = Real.exp (t k) • rescaledScore pData (t k) z) :
    ‖Real.exp (t (k - 2)) • discretizedTrueMidpoint pData t k x -
        rescaledDiscretizedMidpoint pData t k z‖ =
      2⁻¹ * Real.exp (2 * t (k - 2)) *
        (Real.exp (stepSize t k + stepSize t (k - 1)) - 1) ^ 2 *
        ‖rescaledScore pData (t k) z‖ := by
  rw [exp_smul_discretizedTrueMidpoint_sub_rescaledDiscretizedMidpoint pData t k hz h_score,
    norm_smul, Real.norm_of_nonneg (by positivity)]

/-- **Squared-norm bridge from original to rescaled discretization error**: bounds
`‖x_{k-0.5} - x̃_{k-0.5}‖²` by `2 e^{-2 t_{k-2}} ‖e^{t_{k-2}} x_{k-0.5} - z̃_{k-0.5}‖²` plus
`(1 / 2) e^{2 t_{k-2}} (e^{h_k + h_{k-1}} - 1)⁴ ‖s_r(t_k, z)‖²`. -/
theorem norm_trueMidpoint_sub_discretizedTrueMidpoint_sq_le {d : ℕ}
    (pData : Measure (EuclideanSpace ℝ (Fin d))) (t : ℕ → ℝ) (k : ℕ)
    {x z : EuclideanSpace ℝ (Fin d)} (hz : z = Real.exp (t k) • x)
    (h_score : score pData (t k) x = Real.exp (t k) • rescaledScore pData (t k) z) :
    ‖trueMidpoint pData t k x - discretizedTrueMidpoint pData t k x‖ ^ 2 ≤
      2 * Real.exp (-2 * t (k - 2)) *
        ‖Real.exp (t (k - 2)) • trueMidpoint pData t k x -
          rescaledDiscretizedMidpoint pData t k z‖ ^ 2 +
        2⁻¹ * Real.exp (2 * t (k - 2)) *
          (Real.exp (stepSize t k + stepSize t (k - 1)) - 1) ^ 4 *
          ‖rescaledScore pData (t k) z‖ ^ 2 := by
  have hscale : trueMidpoint pData t k x - discretizedTrueMidpoint pData t k x =
      Real.exp (-t (k - 2)) •
        (Real.exp (t (k - 2)) • trueMidpoint pData t k x -
          Real.exp (t (k - 2)) • discretizedTrueMidpoint pData t k x) := by
    rw [smul_sub, smul_smul, smul_smul, ← Real.exp_add]
    have h0 : -t (k - 2) + t (k - 2) = 0 := by ring
    rw [h0, Real.exp_zero, one_smul, one_smul]
  rw [hscale, norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le, mul_pow]
  have hexp_neg : Real.exp (-t (k - 2)) ^ 2 = Real.exp (-2 * t (k - 2)) := by
    rw [sq, ← Real.exp_add]; congr 1; ring
  rw [hexp_neg]
  have hsplit := norm_sub_sq_le_two_mul_add
    (Real.exp (t (k - 2)) • trueMidpoint pData t k x)
    (rescaledDiscretizedMidpoint pData t k z)
    (Real.exp (t (k - 2)) • discretizedTrueMidpoint pData t k x)
  rw [norm_sub_rev (rescaledDiscretizedMidpoint pData t k z),
    norm_discretizedTrueMidpoint_sub_rescaledDiscretizedMidpoint pData t k hz h_score] at hsplit
  have hmul := mul_le_mul_of_nonneg_left hsplit (Real.exp_pos (-2 * t (k - 2))).le
  refine hmul.trans_eq ?_
  have hexp4 : Real.exp (-2 * t (k - 2)) * (Real.exp (2 * t (k - 2)) * Real.exp (2 * t (k - 2))) =
      Real.exp (2 * t (k - 2)) := by
    rw [← mul_assoc, ← Real.exp_add]
    have h0 : -2 * t (k - 2) + 2 * t (k - 2) = 0 := by ring
    rw [h0, Real.exp_zero, one_mul]
  linear_combination 2⁻¹ * (Real.exp (stepSize t k + stepSize t (k - 1)) - 1) ^ 4 *
    ‖rescaledScore pData (t k) z‖ ^ 2 * hexp4

/-! ### 5. Forward-OU Initialization KL Bounds (`main.tex`, lines 244, 1144–1148) -/

private lemma toReal_klDiv_forwardOUKernel_stdGaussian (d : ℕ) {T : ℝ} (hT : 0 < T)
    (y : EuclideanSpace ℝ (Fin d)) :
    (InformationTheory.klDiv
        (forwardOUKernel d T y) (stdGaussian (EuclideanSpace ℝ (Fin d)))).toReal =
      2⁻¹ * ((d : ℝ) * (-Real.log (ouVariance T) - Real.exp (-2 * T)) +
        Real.exp (-2 * T) * ‖y‖ ^ 2) := by
  have hv : 0 < ouVariance T := ouVariance_pos hT
  have hS₁ := posDef_smul_one d hv
  have hS₂ : (1 : Matrix (Fin d) (Fin d) ℝ).PosDef := Matrix.PosDef.one
  have hinv1 : (1 : Matrix (Fin d) (Fin d) ℝ)⁻¹ = 1 := by simp
  rw [forwardOUKernel_apply, ← ProbabilityTheory.multivariateGaussian_zero_one,
    InformationTheory.toReal_klDiv_multivariateGaussian _ _ hS₁ hS₂]
  have hdet₁ : (ouVariance T • (1 : Matrix (Fin d) (Fin d) ℝ)).det = (ouVariance T) ^ d := by
    rw [Matrix.det_smul, Fintype.card_fin, Matrix.det_one, mul_one]
  have hdet₂ : (1 : Matrix (Fin d) (Fin d) ℝ).det = 1 := Matrix.det_one
  have hlog : Real.log ((1 : Matrix (Fin d) (Fin d) ℝ).det /
      (ouVariance T • (1 : Matrix (Fin d) (Fin d) ℝ)).det) =
      -(d : ℝ) * Real.log (ouVariance T) := by
    rw [hdet₁, hdet₂, one_div, Real.log_inv, Real.log_pow]
    ring
  have htr : ((1 : Matrix (Fin d) (Fin d) ℝ)⁻¹ *
      (ouVariance T • (1 : Matrix (Fin d) (Fin d) ℝ))).trace = ouVariance T * (d : ℝ) := by
    rw [hinv1, one_mul, Matrix.trace_smul, Matrix.trace_one, Fintype.card_fin, smul_eq_mul]
  have hquad : ⟪(0 : EuclideanSpace ℝ (Fin d)) - Real.exp (-T) • y,
      (1 : Matrix (Fin d) (Fin d) ℝ)⁻¹.toEuclideanLin
        ((0 : EuclideanSpace ℝ (Fin d)) - Real.exp (-T) • y)⟫ =
      Real.exp (-2 * T) * ‖y‖ ^ 2 := by
    rw [hinv1, zero_sub]
    have h1 : (1 : Matrix (Fin d) (Fin d) ℝ).toEuclideanLin (-(Real.exp (-T) • y)) =
        -(Real.exp (-T) • y) := by simp
    rw [h1, inner_neg_left, inner_neg_right, neg_neg, inner_smul_left, inner_smul_right,
      RCLike.conj_to_real, real_inner_self_eq_norm_sq, ← mul_assoc, ← Real.exp_add]
    have h2 : -T + -T = -2 * T := by ring
    rw [h2]
  rw [hlog, Fintype.card_fin, htr, hquad, ouVariance_def]
  ring

private lemma klDiv_forwardOUKernel_stdGaussian_eq (d : ℕ) {T : ℝ} (hT : 0 < T)
    (y : EuclideanSpace ℝ (Fin d)) :
    InformationTheory.klDiv (forwardOUKernel d T y) (stdGaussian (EuclideanSpace ℝ (Fin d))) =
      ENNReal.ofReal (2⁻¹ * ((d : ℝ) * (-Real.log (ouVariance T) - Real.exp (-2 * T)) +
        Real.exp (-2 * T) * ‖y‖ ^ 2)) := by
  have hne : InformationTheory.klDiv
      (forwardOUKernel d T y) (stdGaussian (EuclideanSpace ℝ (Fin d))) ≠ ⊤ := by
    rw [forwardOUKernel_apply, ← ProbabilityTheory.multivariateGaussian_zero_one]
    exact InformationTheory.klDiv_multivariateGaussian_ne_top
      (posDef_smul_one d (ouVariance_pos hT)) Matrix.PosDef.one
  rw [← ENNReal.ofReal_toReal hne, toReal_klDiv_forwardOUKernel_stdGaussian d hT y]

private lemma klDiv_ouMarginal_stdGaussian_le_lintegral {d : ℕ}
    (pData : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure pData] (T : ℝ) :
    InformationTheory.klDiv (ouMarginal pData T) (stdGaussian (EuclideanSpace ℝ (Fin d))) ≤
      ∫⁻ y, InformationTheory.klDiv
        (forwardOUKernel d T y) (stdGaussian (EuclideanSpace ℝ (Fin d))) ∂pData := by
  have hconst : (Kernel.const (EuclideanSpace ℝ (Fin d))
      (stdGaussian (EuclideanSpace ℝ (Fin d)))) ∘ₘ pData =
      stdGaussian (EuclideanSpace ℝ (Fin d)) := by
    change pData.bind (fun _ ↦ stdGaussian (EuclideanSpace ℝ (Fin d))) = _
    rw [Measure.bind_const, measure_univ, one_smul]
  rw [ouMarginal_def]
  simpa only [hconst, Kernel.const_apply] using
    InformationTheory.klDiv_comp_same_le_lintegral
      (μ := pData) (κ := forwardOUKernel d T)
      (η := Kernel.const (EuclideanSpace ℝ (Fin d)) (stdGaussian (EuclideanSpace ℝ (Fin d))))

private lemma neg_log_one_sub_sub_le {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1 / 2) :
    -Real.log (1 - u) - u ≤ u := by
  have h1u : 0 < 1 - u := by linarith
  have hquad : 1 ≤ (1 - u) * (2 * u + 1) := by nlinarith
  have hprod : 1 ≤ (1 - u) * Real.exp (2 * u) :=
    hquad.trans (mul_le_mul_of_nonneg_left (Real.add_one_le_exp (2 * u)) h1u.le)
  have hexp_le : Real.exp (-2 * u) ≤ 1 - u := by
    have hmul : Real.exp (-2 * u) * Real.exp (2 * u) = 1 := by
      rw [← Real.exp_add]
      have h0 : -2 * u + 2 * u = 0 := by ring
      rw [h0, Real.exp_zero]
    nlinarith [mul_le_mul_of_nonneg_left hprod (Real.exp_pos (-2 * u)).le]
  have hlog : -2 * u ≤ Real.log (1 - u) := by
    rw [← Real.log_exp (-2 * u)]
    exact Real.log_le_log (Real.exp_pos (-2 * u)) hexp_le
  linarith

private lemma exp_neg_two_mul_le_half {T : ℝ} (hT : 1 ≤ T) :
    Real.exp (-2 * T) ≤ 1 / 2 := by
  have h1 : Real.exp (-2 * T) ≤ Real.exp (-2) := Real.exp_le_exp.mpr (by linarith)
  have h2 : (2 : ℝ) ≤ Real.exp 2 := by linarith [Real.add_one_le_exp 2]
  have h3 : Real.exp (-2) * Real.exp 2 = 1 := by rw [← Real.exp_add]; norm_num
  nlinarith [Real.exp_pos (-2)]

private lemma nonneg_of_hasSecondMoment {d : ℕ}
    {pData : Measure (EuclideanSpace ℝ (Fin d))} {m₂ : ℝ} (hm : HasSecondMoment pData m₂) :
    0 ≤ m₂ := by
  rw [← hm.second_moment_eq]
  exact integral_nonneg fun _ ↦ sq_nonneg _

/-- For any positive time `0 < T` and probability distribution `pData` with finite second moment
`HasSecondMoment pData m₂`, `klDiv (ouMarginal pData T) (stdGaussian (EuclideanSpace ℝ (Fin d)))`
is finite. -/
theorem klDiv_ouMarginal_stdGaussian_ne_top {d : ℕ}
    {pData : Measure (EuclideanSpace ℝ (Fin d))} [IsProbabilityMeasure pData] {m₂ : ℝ}
    (hm : HasSecondMoment pData m₂) {T : ℝ} (hT : 0 < T) :
    InformationTheory.klDiv
      (ouMarginal pData T) (stdGaussian (EuclideanSpace ℝ (Fin d))) ≠ ⊤ := by
  refine ne_top_of_le_ne_top ?_ (klDiv_ouMarginal_stdGaussian_le_lintegral pData T)
  simp_rw [klDiv_forwardOUKernel_stdGaussian_eq d hT]
  set c₀ := 2⁻¹ * ((d : ℝ) * (-Real.log (ouVariance T) - Real.exp (-2 * T)))
  set c₁ := 2⁻¹ * Real.exp (-2 * T)
  have hc₁ : 0 ≤ c₁ := by positivity
  have hint_sq : Integrable (fun y : EuclideanSpace ℝ (Fin d) ↦ ‖y‖ ^ 2) pData :=
    hm.memLp_two.integrable_norm_pow two_ne_zero
  have hint : Integrable (fun y : EuclideanSpace ℝ (Fin d) ↦ |c₀| + c₁ * ‖y‖ ^ 2) pData :=
    (integrable_const |c₀|).add (hint_sq.const_mul c₁)
  have hle : (∫⁻ y, ENNReal.ofReal (2⁻¹ * ((d : ℝ) * (-Real.log (ouVariance T) -
      Real.exp (-2 * T)) + Real.exp (-2 * T) * ‖y‖ ^ 2)) ∂pData) ≤
      ∫⁻ y, ENNReal.ofReal (|c₀| + c₁ * ‖y‖ ^ 2) ∂pData := by
    refine lintegral_mono fun y ↦ ENNReal.ofReal_le_ofReal ?_
    have habs : c₀ ≤ |c₀| := le_abs_self c₀
    dsimp only [c₀, c₁] at habs ⊢
    linarith
  refine ne_top_of_le_ne_top ?_ hle
  rw [← ofReal_integral_eq_lintegral_ofReal hint
    (.of_forall fun y ↦ add_nonneg (abs_nonneg c₀) (mul_nonneg hc₁ (sq_nonneg _)))]
  exact ENNReal.ofReal_ne_top

/-- **Sharp forward-OU initialization KL bound (`e^{-2T}`, `ℝ≥0∞` form)**: for any probability
measure `pData` with `HasSecondMoment pData m₂` and `1 ≤ T`,
`klDiv (ouMarginal pData T) (stdGaussian (EuclideanSpace ℝ (Fin d))) ≤
ENNReal.ofReal (((d : ℝ) + m₂) * Real.exp (-2 * T))`. -/
theorem klDiv_ouMarginal_stdGaussian_le_exp_neg_two_mul {d : ℕ}
    {pData : Measure (EuclideanSpace ℝ (Fin d))} [IsProbabilityMeasure pData] {m₂ : ℝ}
    (hm : HasSecondMoment pData m₂) {T : ℝ} (hT : 1 ≤ T) :
    InformationTheory.klDiv (ouMarginal pData T) (stdGaussian (EuclideanSpace ℝ (Fin d))) ≤
      ENNReal.ofReal (((d : ℝ) + m₂) * Real.exp (-2 * T)) := by
  have hT_pos : 0 < T := by linarith
  set u := Real.exp (-2 * T)
  have hu_pos : 0 < u := Real.exp_pos (-2 * T)
  have hu_half : u ≤ 1 / 2 := exp_neg_two_mul_le_half hT
  have hlog_le : -Real.log (ouVariance T) - u ≤ u := by
    rw [ouVariance_def]; exact neg_log_one_sub_sub_le hu_pos.le hu_half
  have hpt : ∀ y : EuclideanSpace ℝ (Fin d),
      InformationTheory.klDiv
        (forwardOUKernel d T y) (stdGaussian (EuclideanSpace ℝ (Fin d))) ≤
        ENNReal.ofReal (((d : ℝ) + ‖y‖ ^ 2) * u) := fun y ↦ by
    rw [klDiv_forwardOUKernel_stdGaussian_eq d hT_pos y]
    refine ENNReal.ofReal_le_ofReal ?_
    have hd : (0 : ℝ) ≤ d := Nat.cast_nonneg d
    have hmul : (d : ℝ) * (-Real.log (ouVariance T) - u) ≤ (d : ℝ) * u :=
      mul_le_mul_of_nonneg_left hlog_le hd
    have hy : 0 ≤ u * ‖y‖ ^ 2 := mul_nonneg hu_pos.le (sq_nonneg _)
    have hdu : 0 ≤ (d : ℝ) * u := mul_nonneg hd hu_pos.le
    linarith
  have hint_sq : Integrable (fun y : EuclideanSpace ℝ (Fin d) ↦ ‖y‖ ^ 2) pData :=
    hm.memLp_two.integrable_norm_pow two_ne_zero
  have hint : Integrable (fun y : EuclideanSpace ℝ (Fin d) ↦ ((d : ℝ) + ‖y‖ ^ 2) * u) pData :=
    ((integrable_const (d : ℝ)).add hint_sq).mul_const u
  calc
    InformationTheory.klDiv (ouMarginal pData T) (stdGaussian (EuclideanSpace ℝ (Fin d)))
        ≤ ∫⁻ y, InformationTheory.klDiv
            (forwardOUKernel d T y) (stdGaussian (EuclideanSpace ℝ (Fin d))) ∂pData :=
      klDiv_ouMarginal_stdGaussian_le_lintegral pData T
    _ ≤ ∫⁻ y, ENNReal.ofReal (((d : ℝ) + ‖y‖ ^ 2) * u) ∂pData :=
      lintegral_mono hpt
    _ = ENNReal.ofReal (∫ y, ((d : ℝ) + ‖y‖ ^ 2) * u ∂pData) := by
      rw [ofReal_integral_eq_lintegral_ofReal hint
        (.of_forall fun y ↦ mul_nonneg (add_nonneg (Nat.cast_nonneg d) (sq_nonneg _)) hu_pos.le)]
    _ = ENNReal.ofReal (((d : ℝ) + m₂) * u) := by
      rw [integral_mul_const, integral_add (integrable_const (d : ℝ)) hint_sq, integral_const,
        probReal_univ, one_smul, hm.second_moment_eq]

/-- **Sharp forward-OU initialization KL bound (`e^{-2T}`, real-valued `.toReal` form)**: for
`HasSecondMoment pData m₂` and `1 ≤ T`,
`(klDiv (ouMarginal pData T) (stdGaussian (EuclideanSpace ℝ (Fin d)))).toReal ≤
((d : ℝ) + m₂) * Real.exp (-2 * T)`. -/
theorem toReal_klDiv_ouMarginal_stdGaussian_le_exp_neg_two_mul {d : ℕ}
    {pData : Measure (EuclideanSpace ℝ (Fin d))} [IsProbabilityMeasure pData] {m₂ : ℝ}
    (hm : HasSecondMoment pData m₂) {T : ℝ} (hT : 1 ≤ T) :
    (InformationTheory.klDiv
        (ouMarginal pData T) (stdGaussian (EuclideanSpace ℝ (Fin d)))).toReal ≤
      ((d : ℝ) + m₂) * Real.exp (-2 * T) := by
  have hrhs_nonneg : 0 ≤ ((d : ℝ) + m₂) * Real.exp (-2 * T) :=
    mul_nonneg (add_nonneg (Nat.cast_nonneg d) (nonneg_of_hasSecondMoment hm))
      (Real.exp_pos _).le
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top
    (klDiv_ouMarginal_stdGaussian_le_exp_neg_two_mul hm hT)).trans_eq
    (ENNReal.toReal_ofReal hrhs_nonneg)

/-- **Forward-OU initialization KL bound (`main.tex`, lines 244, 1144–1148, `ℝ≥0∞` form)**: for
`HasSecondMoment pData m₂` and `1 ≤ T`,
`klDiv (ouMarginal pData T) (stdGaussian (EuclideanSpace ℝ (Fin d))) ≤
ENNReal.ofReal (((d : ℝ) + m₂) * Real.exp (-T))`. -/
theorem klDiv_ouMarginal_stdGaussian_le {d : ℕ}
    {pData : Measure (EuclideanSpace ℝ (Fin d))} [IsProbabilityMeasure pData] {m₂ : ℝ}
    (hm : HasSecondMoment pData m₂) {T : ℝ} (hT : 1 ≤ T) :
    InformationTheory.klDiv (ouMarginal pData T) (stdGaussian (EuclideanSpace ℝ (Fin d))) ≤
      ENNReal.ofReal (((d : ℝ) + m₂) * Real.exp (-T)) := by
  refine (klDiv_ouMarginal_stdGaussian_le_exp_neg_two_mul hm hT).trans
    (ENNReal.ofReal_le_ofReal ?_)
  exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith))
    (add_nonneg (Nat.cast_nonneg d) (nonneg_of_hasSecondMoment hm))

/-- **Forward-OU initialization KL bound (`main.tex`, lines 244, 1144–1148, `.toReal` form)**: for
`HasSecondMoment pData m₂` and `1 ≤ T`,
`(klDiv (ouMarginal pData T) (stdGaussian (EuclideanSpace ℝ (Fin d)))).toReal ≤
((d : ℝ) + m₂) * Real.exp (-T)`. -/
theorem toReal_klDiv_ouMarginal_stdGaussian_le {d : ℕ}
    {pData : Measure (EuclideanSpace ℝ (Fin d))} [IsProbabilityMeasure pData] {m₂ : ℝ}
    (hm : HasSecondMoment pData m₂) {T : ℝ} (hT : 1 ≤ T) :
    (InformationTheory.klDiv
        (ouMarginal pData T) (stdGaussian (EuclideanSpace ℝ (Fin d)))).toReal ≤
      ((d : ℝ) + m₂) * Real.exp (-T) := by
  have hrhs_nonneg : 0 ≤ ((d : ℝ) + m₂) * Real.exp (-T) :=
    mul_nonneg (add_nonneg (Nat.cast_nonneg d) (nonneg_of_hasSecondMoment hm))
      (Real.exp_pos _).le
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top
    (klDiv_ouMarginal_stdGaussian_le hm hT)).trans_eq
    (ENNReal.toReal_ofReal hrhs_nonneg)

end Papers.arxiv_2508_16306

end
