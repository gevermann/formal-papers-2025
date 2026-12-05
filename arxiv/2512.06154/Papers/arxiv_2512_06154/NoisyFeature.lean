module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Barproda Halder, Pasan Dissanayake,
   Sanghamitra Dutta, "Learning Invariant Graph Representations Through Redundant Information",
   arXiv:2512.06154 (v1), https://arxiv.org/abs/2512.06154v1. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.Entropy.Differential
public import PaperLib.InformationTheory.RateDistortion.InformationBottleneck.SideInformation
public import PaperLib.InformationTheory.KullbackLeibler.ChannelCapacity
public import PaperLib.InformationTheory.KullbackLeibler.ConditionalMutualInformation
public import PaperLib.InformationTheory.KullbackLeibler.Gaussian
public import PaperLib.InformationTheory.KullbackLeibler.MutualInformation
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import TauCeti.Probability.Distributions.Rademacher.Basic

import TauCeti.Probability.Distributions.Gaussian.Basic
import TauCeti.Probability.Distributions.Gaussian.Moments

/-!
# Additive Gaussian Noisy-Feature Mutual Information Bound and Variance Monotonicity

This module formalizes the continuous-valued information-theoretic analysis of additive Gaussian
noisy features from `arXiv:2512.06154v1` under standard Lean axioms:

1. **Rademacher ($\pm 1$ $\mathrm{Bern}(1/2)$) integrability**:
   using `TauCeti.Probability.rademacherMeasure` and its moment/variance theorems, this section
   establishes $L^2$-integrability `memLp_id_rademacherMeasure`.
2. **Additive Gaussian channel kernel and exact mutual information / differential entropy
   identities**:
   the Markov kernel `additiveGaussianKernel v : Kernel ℝ ℝ` sending `y ↦ gaussianReal y v`,
   identification of the joint law of `(Y, Y + N)` under `Y ⟂ᵢ[P] N` and
   `P.map N = gaussianReal 0 v` with `(P.map Y) ⊗ₘ additiveGaussianKernel v`, the exact
   Pythagorean KL-deficit identity
   $I(Y; Y + N) + D(P_{Y+N} \Vert \mathcal{N}(m_Y, \mathrm{Var}(Y) + \sigma_N^2)) =
   \frac{1}{2}\log\bigl(1 + \frac{\mathrm{Var}(Y)}{\sigma_N^2}\bigr)$, and the exact differential
   entropy decomposition $I(Y; Y + N) = h(Y + N) - h(N)$.
3. **Data-processing noise-variance monotonicity**:
   coupled Gaussian noise decomposition $N_1 + N_2 \sim \mathcal{N}(0, v_2)$ and the Markov-chain
   data processing inequality showing that $I(Y; Y + N)$ is antitone in the Gaussian noise
   variance $v \ge 0$ for both channels (`channelMutualInfo_additiveGaussianKernel_antitone`) and
   random variables in nats and base-2 bits (`mutualInfoRV_add_le_of_var_le`,
   `toReal_mutualInfoRV_add_le_of_var_le`, `toReal_mutualInfoRV_add_le_of_memLp_two_var_le`,
   `mutualInfoRVBase2_add_le_of_var_le`, `mutualInfoRVBase2_add_le_of_var_le_of_ne_top`).
4. **Noisy-feature mutual information upper bound in nats and bits, bound monotonicity, and
   non-vacuity witness**:
   the upper bound $I_2(Y; Y + N) \le \frac{1}{2}\log_2\bigl(1 + \frac{1}{\sigma_N^2}\bigr)$ for
   $Y \sim \mathrm{Bern}(1/2)$ on $\{\pm 1\}$ (`TauCeti.Probability.rademacherMeasure`) and
   independent Gaussian noise $N \sim \mathcal{N}(0, \sigma_N^2)$ via
   `InformationTheory.mutualInfoRVBase2`, strict decrease of the capacity upper bound as a
   function of noise variance $\sigma_N^2 > 0$, and an explicit product-space witness satisfying
   all hypotheses with strictly positive mutual information.

## Main declarations

* `Papers.arxiv_2512_06154.memLp_id_rademacherMeasure`: $L^2(\mu_{\mathrm{Rad}})$-integrability
  of the identity on `TauCeti.Probability.rademacherMeasure`.
* `Papers.arxiv_2512_06154.additiveGaussianKernel`,
  `Papers.arxiv_2512_06154.comp_additiveGaussianKernel_eq_conv`,
  `Papers.arxiv_2512_06154.map_prod_shearAdd_eq_compProd_additiveGaussianKernel`,
  `Papers.arxiv_2512_06154.map_prod_add_eq_compProd_additiveGaussianKernel`,
  `Papers.arxiv_2512_06154.map_add_eq_conv_of_indepFun_gaussianReal`,
  `Papers.arxiv_2512_06154.mutualInfoRV_add_eq_channelMutualInfo`: additive Gaussian channel
  kernel and random-variable pushforward identifications.
* `Papers.arxiv_2512_06154.toReal_mutualInfoRV_add_klDiv_gaussianReal_variance`,
  `Papers.arxiv_2512_06154.toReal_mutualInfoRV_add_klDiv_rademacher`,
  `Papers.arxiv_2512_06154.toReal_mutualInfoRV_add_eq_sub_diffEntropy`,
  `Papers.arxiv_2512_06154.toReal_mutualInfoRV_add_eq_sub_diffEntropy_of_rademacher`,
  `Papers.arxiv_2512_06154.mutualInfoRV_add_ne_top_of_memLp_two`,
  `Papers.arxiv_2512_06154.toReal_mutualInfoRV_add_le_of_memLp_two`: exact Pythagorean KL-deficit
  identities, differential entropy representation $I(Y; Y + N) = h(Y + N) - h(N)$, finiteness, and
  general variance-bounded Gaussian channel inequality.
* `Papers.arxiv_2512_06154.channelMutualInfo_additiveGaussianKernel_antitone`,
  `Papers.arxiv_2512_06154.mutualInfoRV_add_le_of_var_le`,
  `Papers.arxiv_2512_06154.toReal_mutualInfoRV_add_le_of_var_le`,
  `Papers.arxiv_2512_06154.toReal_mutualInfoRV_add_le_of_memLp_two_var_le`,
  `Papers.arxiv_2512_06154.mutualInfoRVBase2_add_le_of_var_le_of_ne_top`,
  `Papers.arxiv_2512_06154.mutualInfoRVBase2_add_le_of_var_le`: genuine data-processing
  antitonicity of mutual information in Gaussian noise variance.
* `Papers.arxiv_2512_06154.noisy_feature_mutualInfoRV_le`,
  `Papers.arxiv_2512_06154.noisy_feature_mutualInfoRVBase2_le`,
  `Papers.arxiv_2512_06154.noisy_feature_mutualInfoRVBase2_pos`,
  `Papers.arxiv_2512_06154.noisyFeatureBoundNats`,
  `Papers.arxiv_2512_06154.noisyFeatureBoundBits`,
  `Papers.arxiv_2512_06154.noisyFeatureBoundNats_strictAntiOn`,
  `Papers.arxiv_2512_06154.noisyFeatureBoundBits_strictAntiOn`,
  `Papers.arxiv_2512_06154.noisyFeatureJointMeasure`,
  `Papers.arxiv_2512_06154.exists_noisy_feature_mutualInfoRVBase2_witness`: noisy-feature mutual
  information upper bounds in nats and base-2 bits, strict positivity, strict capacity-bound
  antitonicity, and canonical product-space non-vacuity witness.

## Source correspondence

* Appendix B, Lemma 3 (`\label{app:lemma3}`, lines 559–574 of `main.tex`):
  `toReal_mutualInfoRV_add_eq_sub_diffEntropy`,
  `toReal_mutualInfoRV_add_eq_sub_diffEntropy_of_rademacher`,
  `toReal_mutualInfoRV_add_klDiv_rademacher`, `noisy_feature_mutualInfoRV_le`,
  `noisy_feature_mutualInfoRVBase2_le`.
* Appendix B (`\label{app:theory}`, line 576 & Fig. 6 `\label{Fig:MIvsN}`) and Section 3 Lemma 2
  (`\label{lemma:PIIF}`, line 289 of `main.tex`):
  `channelMutualInfo_additiveGaussianKernel_antitone`, `mutualInfoRV_add_le_of_var_le`,
  `toReal_mutualInfoRV_add_le_of_var_le`, `toReal_mutualInfoRV_add_le_of_memLp_two_var_le`,
  `mutualInfoRVBase2_add_le_of_var_le`, `noisyFeatureBoundNats`, `noisyFeatureBoundBits`,
  `noisyFeatureBoundNats_pos`, `noisyFeatureBoundBits_pos`,
  `noisyFeatureBoundNats_strictAntiOn`, `noisyFeatureBoundBits_strictAntiOn`,
  `noisyFeatureBoundBits_lt_of_lt`, `noisy_feature_mutualInfoRVBase2_pos`,
  `exists_noisy_feature_mutualInfoRVBase2_witness`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2512_06154

open Filter InformationTheory MeasureTheory PaperLib.InformationTheory ProbabilityTheory Real Set
  TauCeti.Probability
open scoped ENNReal NNReal Topology

/-! ### 1. Rademacher ($\pm 1$ $\mathrm{Bern}(1/2)$) integrability on $\mathbb{R}$ -/

private lemma lintegral_rademacherMeasure (f : ℝ → ℝ≥0∞) :
    ∫⁻ x, f x ∂rademacherMeasure = (2⁻¹ : ℝ≥0) * f 1 + (2⁻¹ : ℝ≥0) * f (-1) := by
  have hhalf : (1 / 2 : ℝ≥0) = 2⁻¹ := one_div (2 : ℝ≥0)
  rw [rademacherMeasure_eq, hhalf, lintegral_add_measure, lintegral_smul_measure,
    lintegral_smul_measure, lintegral_dirac, lintegral_dirac,
    ENNReal.smul_def, ENNReal.smul_def, smul_eq_mul, smul_eq_mul, add_comm]

/-- The identity map belongs to $L^2(\mu_{\mathrm{Rad}})$
(`TauCeti.Probability.rademacherMeasure`). -/
theorem memLp_id_rademacherMeasure : MemLp id 2 rademacherMeasure := by
  rw [memLp_two_iff_integrable_sq aestronglyMeasurable_id]
  exact integrable_pow_rademacherMeasure 2

/-! ### 2. Additive Gaussian channel kernel and exact mutual information / differential entropy
identities -/

/-- The **additive Gaussian channel kernel** $\kappa_v : \mathbb{R} \leadsto \mathbb{R}$ with noise
variance $v \in \mathbb{R}_{\ge 0}$, sending each input $y \in \mathbb{R}$ to the shifted Gaussian
law $\mathcal{N}(y, v)$. -/
noncomputable def additiveGaussianKernel (v : ℝ≥0) : Kernel ℝ ℝ :=
  Kernel.mk (fun y ↦ gaussianReal y v)
    (measurable_gaussianReal.comp (measurable_id.prodMk measurable_const))

/-- Definitional unfolding of `additiveGaussianKernel`. -/
theorem additiveGaussianKernel_def (v : ℝ≥0) :
    additiveGaussianKernel v =
      Kernel.mk (fun y ↦ gaussianReal y v)
        (measurable_gaussianReal.comp (measurable_id.prodMk measurable_const)) := by
  rfl

/-- Applying `additiveGaussianKernel v` at an input $y \in \mathbb{R}$ yields
`gaussianReal y v`. -/
@[simp, grind =]
theorem additiveGaussianKernel_apply (v : ℝ≥0) (y : ℝ) :
    additiveGaussianKernel v y = gaussianReal y v := by
  rfl

/-- `additiveGaussianKernel v` is a Markov kernel for every variance $v \in \mathbb{R}_{\ge 0}$. -/
instance instIsMarkovKernelAdditiveGaussianKernel (v : ℝ≥0) :
    IsMarkovKernel (additiveGaussianKernel v) :=
  ⟨fun y ↦ by rw [additiveGaussianKernel_apply]; infer_instance⟩

/-- Pushing an input measure $\mu$ on $\mathbb{R}$ through `additiveGaussianKernel v`
yields the convolution $\mu * \mathcal{N}(0, v)$. -/
theorem comp_additiveGaussianKernel_eq_conv (μ : Measure ℝ) (v : ℝ≥0) :
    additiveGaussianKernel v ∘ₘ μ = μ ∗ gaussianReal 0 v := by
  ext s hs
  rw [Measure.bind_apply hs (additiveGaussianKernel v).aemeasurable, Measure.conv,
    Measure.map_apply measurable_add hs, Measure.prod_apply (measurable_add hs)]
  refine lintegral_congr fun y ↦ ?_
  rw [additiveGaussianKernel_apply,
    show gaussianReal y v = (gaussianReal 0 v).map (y + ·) by
      rw [gaussianReal_map_const_add, zero_add],
    Measure.map_apply (measurable_const_add y) hs]
  rfl

/-- Mapping the product measure $\mu \otimes \mathcal{N}(0, v)$ along the additive shear
$(y, n) \mapsto (y, y + n)$ yields the semi-direct product $\mu \otimes_m \kappa_v$. -/
theorem map_prod_shearAdd_eq_compProd_additiveGaussianKernel (μ : Measure ℝ)
    [IsProbabilityMeasure μ] (v : ℝ≥0) :
    (μ.prod (gaussianReal 0 v)).map (fun p : ℝ × ℝ ↦ (p.1, p.1 + p.2)) =
      μ ⊗ₘ additiveGaussianKernel v := by
  have hshear : Measurable (fun p : ℝ × ℝ ↦ (p.1, p.1 + p.2)) :=
    measurable_fst.prodMk (measurable_fst.add measurable_snd)
  ext w hw
  rw [Measure.compProd_apply hw, Measure.map_apply hshear hw,
    Measure.prod_apply (hshear hw)]
  refine lintegral_congr fun y ↦ ?_
  rw [additiveGaussianKernel_apply,
    show gaussianReal y v = (gaussianReal 0 v).map (y + ·) by
      rw [gaussianReal_map_const_add, zero_add],
    Measure.map_apply (measurable_const_add y) (measurable_prodMk_left hw)]
  rfl

/-- For independent real random variables $Y$ and $N \sim \mathcal{N}(0, v)$ on a probability space
$(\Omega, P)$, the joint law of $(Y, Y + N)$ equals $(P_Y) \otimes_m \kappa_v$. -/
theorem map_prod_add_eq_compProd_additiveGaussianKernel {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {Y N : Ω → ℝ} {v : ℝ≥0}
    (hY : AEMeasurable Y P) (hN : AEMeasurable N P) (hIndep : Y ⟂ᵢ[P] N)
    (hLawN : P.map N = gaussianReal 0 v) :
    P.map (fun ω ↦ (Y ω, Y ω + N ω)) = (P.map Y) ⊗ₘ additiveGaussianKernel v := by
  have : IsProbabilityMeasure (P.map Y) :=
    ⟨by rw [Measure.map_apply_of_aemeasurable hY .univ, Set.preimage_univ, measure_univ]⟩
  have hshear : Measurable (fun p : ℝ × ℝ ↦ (p.1, p.1 + p.2)) :=
    measurable_fst.prodMk (measurable_fst.add measurable_snd)
  have hcomp : (fun ω ↦ (Y ω, Y ω + N ω)) =
      (fun p : ℝ × ℝ ↦ (p.1, p.1 + p.2)) ∘ (fun ω ↦ (Y ω, N ω)) := rfl
  rw [hcomp, ← AEMeasurable.map_map_of_aemeasurable hshear.aemeasurable (hY.prodMk hN),
    (indepFun_iff_map_prod_eq_prod_map_map hY hN).mp hIndep, hLawN,
    map_prod_shearAdd_eq_compProd_additiveGaussianKernel]

/-- For independent real random variables $Y$ and $N \sim \mathcal{N}(0, v)$ on a probability space
$(\Omega, P)$, the marginal law of $Y + N$ equals the convolution $(P_Y) * \mathcal{N}(0, v)$. -/
theorem map_add_eq_conv_of_indepFun_gaussianReal {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {Y N : Ω → ℝ} {v : ℝ≥0}
    (hY : AEMeasurable Y P) (hN : AEMeasurable N P) (hIndep : Y ⟂ᵢ[P] N)
    (hLawN : P.map N = gaussianReal 0 v) :
    P.map (fun ω ↦ Y ω + N ω) = (P.map Y) ∗ gaussianReal 0 v := by
  have : IsProbabilityMeasure (P.map Y) :=
    ⟨by rw [Measure.map_apply_of_aemeasurable hY .univ, Set.preimage_univ, measure_univ]⟩
  have hsnd : P.map (fun ω ↦ Y ω + N ω) = (P.map fun ω ↦ (Y ω, Y ω + N ω)).snd := by
    symm
    exact AEMeasurable.map_map_of_aemeasurable measurable_snd.aemeasurable
      (hY.prodMk (hY.add hN))
  rw [hsnd, map_prod_add_eq_compProd_additiveGaussianKernel hY hN hIndep hLawN,
    Measure.snd_compProd, comp_additiveGaussianKernel_eq_conv]

/-- For independent real random variables $Y$ and $N \sim \mathcal{N}(0, v)$ on a probability space
$(\Omega, P)$, the random-variable mutual information $I(Y; Y + N)$ equals the channel mutual
information $I(P_Y, \kappa_v)$. -/
theorem mutualInfoRV_add_eq_channelMutualInfo {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {Y N : Ω → ℝ} {v : ℝ≥0}
    (hY : AEMeasurable Y P) (hN : AEMeasurable N P) (hIndep : Y ⟂ᵢ[P] N)
    (hLawN : P.map N = gaussianReal 0 v) :
    mutualInfoRV Y (fun ω ↦ Y ω + N ω) P =
      channelMutualInfo (P.map Y) (additiveGaussianKernel v) := by
  rw [mutualInfoRV_def, channelMutualInfo_def,
    map_prod_add_eq_compProd_additiveGaussianKernel hY hN hIndep hLawN]

/-- Conditional relative-entropy integral of the additive Gaussian channel against the
moment-matched output Gaussian $\mathcal{N}(\mathbb{E}[\mu], \mathrm{Var}(\mu) + v)$ for any
square-integrable input probability measure $\mu$ and nonzero noise variance $v \ne 0$. -/
theorem lintegral_klDiv_additiveGaussianKernel_gaussianReal_variance {μ : Measure ℝ}
    [IsProbabilityMeasure μ] (h2 : MemLp id 2 μ) {v : ℝ≥0} (hv : v ≠ 0) :
    ∫⁻ y, klDiv (additiveGaussianKernel v y)
        (gaussianReal (∫ x, x ∂μ) (Var[id; μ] + v).toNNReal) ∂μ =
      ENNReal.ofReal (2⁻¹ * Real.log (1 + Var[id; μ] / (v : ℝ))) := by
  set m := ∫ x, x ∂μ
  set vY := Var[id; μ]
  set w := vY + (v : ℝ)
  have hv_pos : (0 : ℝ) < v := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hv)
  have hvY_nn : 0 ≤ vY := variance_nonneg id μ
  have hw_pos : 0 < w := by dsimp [w]; linarith
  have hw_ne : w.toNNReal ≠ 0 := (Real.toNNReal_pos.mpr hw_pos).ne'
  have hw_coe : (w.toNNReal : ℝ) = w := Real.coe_toNNReal w hw_pos.le
  have hdiv_eq : w / (v : ℝ) = 1 + vY / (v : ℝ) := by
    dsimp [w]
    rw [add_div, div_self hv_pos.ne']
    ring
  have hkl (y : ℝ) :
      klDiv (additiveGaussianKernel v y) (gaussianReal m w.toNNReal) =
        ENNReal.ofReal (2⁻¹ * (Real.log (1 + vY / (v : ℝ)) +
          ((v : ℝ) + (y - m) ^ 2) / w - 1)) := by
    rw [additiveGaussianKernel_apply, klDiv_gaussianReal y m hv hw_ne, hw_coe, hdiv_eq]
  have hnn (y : ℝ) :
      0 ≤ 2⁻¹ * (Real.log (1 + vY / (v : ℝ)) + ((v : ℝ) + (y - m) ^ 2) / w - 1) := by
    have htr := toReal_klDiv_gaussianReal y m hv hw_ne
    rw [hw_coe, hdiv_eq] at htr
    rw [← htr]
    exact ENNReal.toReal_nonneg
  have hsq : Integrable (fun y : ℝ ↦ (y - m) ^ 2) μ := integrable_sub_sq_of_memLp_two h2 m
  have hdiv : Integrable (fun y : ℝ ↦ ((v : ℝ) + (y - m) ^ 2) / w) μ :=
    ((integrable_const (v : ℝ)).add hsq).div_const w
  have hint : Integrable (fun y : ℝ ↦
      2⁻¹ * (Real.log (1 + vY / (v : ℝ)) + ((v : ℝ) + (y - m) ^ 2) / w - 1)) μ :=
    (((integrable_const _).add hdiv).sub (integrable_const 1)).const_mul 2⁻¹
  have hint_val :
      ∫ y, 2⁻¹ * (Real.log (1 + vY / (v : ℝ)) + ((v : ℝ) + (y - m) ^ 2) / w - 1) ∂μ =
        2⁻¹ * Real.log (1 + vY / (v : ℝ)) := by
    rw [integral_const_mul,
      integral_sub (f := fun y ↦ Real.log (1 + vY / (v : ℝ)) + ((v : ℝ) + (y - m) ^ 2) / w)
        (g := fun _ ↦ (1 : ℝ)) ((integrable_const _).add hdiv) (integrable_const 1),
      integral_add (f := fun _ ↦ Real.log (1 + vY / (v : ℝ)))
        (g := fun y ↦ ((v : ℝ) + (y - m) ^ 2) / w) (integrable_const _) hdiv,
      integral_div,
      integral_add (f := fun _ ↦ (v : ℝ)) (g := fun y ↦ (y - m) ^ 2)
        (integrable_const (v : ℝ)) hsq,
      integral_const, integral_const, integral_const,
      probReal_univ, one_smul, one_smul, one_smul,
      show ∫ y, (y - m) ^ 2 ∂μ = vY from (variance_eq_integral h2.aemeasurable).symm,
      show ((v : ℝ) + vY) / w = 1 by dsimp [w]; rw [add_comm (v : ℝ) vY, div_self hw_pos.ne']]
    ring
  simp_rw [hkl]
  rw [← ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ hnn), hint_val]

/-- **Extended-nonnegative Pythagorean KL-deficit identity** for an additive Gaussian channel with
square-integrable input law $\mu$ and nonzero noise variance $v \ne 0$. -/
theorem channelMutualInfo_additiveGaussianKernel_add_klDiv {μ : Measure ℝ}
    [IsProbabilityMeasure μ] (h2 : MemLp id 2 μ) {v : ℝ≥0} (hv : v ≠ 0) :
    channelMutualInfo μ (additiveGaussianKernel v) +
        klDiv (μ ∗ gaussianReal 0 v)
          (gaussianReal (∫ x, x ∂μ) (Var[id; μ] + v).toNNReal) =
      ENNReal.ofReal (2⁻¹ * Real.log (1 + Var[id; μ] / (v : ℝ))) := by
  rw [← comp_additiveGaussianKernel_eq_conv,
    channelMutualInfo_add_klDiv_comp μ (additiveGaussianKernel v)
      (gaussianReal (∫ x, x ∂μ) (Var[id; μ] + v).toNNReal),
    lintegral_klDiv_additiveGaussianKernel_gaussianReal_variance h2 hv]

/-- **Real-valued Pythagorean KL-deficit identity** for any square-integrable random variable $Y$
and independent Gaussian noise $N \sim \mathcal{N}(0, v)$ ($v \ne 0$):
$I(Y; Y + N) + D(P_{Y+N} \Vert \mathcal{N}(\mathbb{E}[Y], \mathrm{Var}(Y) + v)) =
\frac{1}{2}\log\bigl(1 + \frac{\mathrm{Var}(Y)}{v}\bigr)$. -/
theorem toReal_mutualInfoRV_add_klDiv_gaussianReal_variance {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {Y N : Ω → ℝ} {v : ℝ≥0}
    (hY : AEMeasurable Y P) (hN : AEMeasurable N P) (hIndep : Y ⟂ᵢ[P] N)
    (h2 : MemLp id 2 (P.map Y)) (hLawN : P.map N = gaussianReal 0 v) (hv : v ≠ 0) :
    (mutualInfoRV Y (fun ω ↦ Y ω + N ω) P).toReal +
        (klDiv (P.map fun ω ↦ Y ω + N ω)
          (gaussianReal (∫ x, x ∂P.map Y) (Var[id; P.map Y] + v).toNNReal)).toReal =
      2⁻¹ * Real.log (1 + Var[id; P.map Y] / (v : ℝ)) := by
  have : IsProbabilityMeasure (P.map Y) :=
    ⟨by rw [Measure.map_apply_of_aemeasurable hY .univ, Set.preimage_univ, measure_univ]⟩
  have hv_pos : (0 : ℝ) < v := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hv)
  have hlog_nn : 0 ≤ 2⁻¹ * Real.log (1 + Var[id; P.map Y] / (v : ℝ)) :=
    mul_nonneg (by positivity)
      (Real.log_nonneg (by linarith [div_nonneg (variance_nonneg id (P.map Y)) hv_pos.le]))
  have hsum := channelMutualInfo_additiveGaussianKernel_add_klDiv h2 hv
  have hI_ne : channelMutualInfo (P.map Y) (additiveGaussianKernel v) ≠ ∞ :=
    ne_top_of_le_ne_top ENNReal.ofReal_ne_top (le_self_add.trans_eq hsum)
  have hD_ne : klDiv ((P.map Y) ∗ gaussianReal 0 v)
      (gaussianReal (∫ x, x ∂P.map Y) (Var[id; P.map Y] + v).toNNReal) ≠ ∞ :=
    ne_top_of_le_ne_top ENNReal.ofReal_ne_top (le_add_self.trans_eq hsum)
  rw [mutualInfoRV_add_eq_channelMutualInfo hY hN hIndep hLawN,
    map_add_eq_conv_of_indepFun_gaussianReal hY hN hIndep hLawN,
    ← ENNReal.toReal_add hI_ne hD_ne, hsum, ENNReal.toReal_ofReal hlog_nn]

/-- For each Rademacher support point $y \in \{+1, -1\}$ and nonzero variance $v \ne 0$, the
relative entropy of $\mathcal{N}(y, v)$ against $\mathcal{N}(0, 1 + v)$ evaluates to
$\frac{1}{2}\log\bigl(1 + \frac{1}{v}\bigr)$. -/
theorem toReal_klDiv_gaussianReal_rademacher {y : ℝ} (hy : y = 1 ∨ y = -1) {v : ℝ≥0}
    (hv : v ≠ 0) :
    (klDiv (gaussianReal y v) (gaussianReal 0 (1 + v))).toReal =
      2⁻¹ * Real.log (1 + 1 / (v : ℝ)) := by
  have h1v : (1 + v : ℝ≥0) ≠ 0 := by positivity
  have hv_pos : (0 : ℝ) < v := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hv)
  have hy2 : (y - 0) ^ 2 = 1 := by rcases hy with rfl | rfl <;> norm_num
  rw [toReal_klDiv_gaussianReal y 0 hv h1v, hy2]
  push_cast
  rw [show (1 + (v : ℝ)) / (v : ℝ) = 1 + 1 / (v : ℝ) by
      rw [add_div, div_self hv_pos.ne', add_comm],
    show ((v : ℝ) + 1) / (1 + (v : ℝ)) = 1 by
      rw [add_comm (v : ℝ) 1, div_self (by positivity)]]
  ring

/-- Extended-nonnegative closed form for `klDiv (gaussianReal y v) (gaussianReal 0 (1 + v))` at
Rademacher support points $y \in \{+1, -1\}$. -/
theorem klDiv_gaussianReal_rademacher {y : ℝ} (hy : y = 1 ∨ y = -1) {v : ℝ≥0} (hv : v ≠ 0) :
    klDiv (gaussianReal y v) (gaussianReal 0 (1 + v)) =
      ENNReal.ofReal (2⁻¹ * Real.log (1 + 1 / (v : ℝ))) := by
  have h1v : (1 + v : ℝ≥0) ≠ 0 := by positivity
  rw [← ENNReal.ofReal_toReal (klDiv_gaussianReal_ne_top hv h1v),
    toReal_klDiv_gaussianReal_rademacher hy hv]

/-- Conditional KL integral of `additiveGaussianKernel v` against `gaussianReal 0 (1 + v)` under
`rademacherMeasure`. -/
theorem lintegral_klDiv_additiveGaussianKernel_rademacher {v : ℝ≥0} (hv : v ≠ 0) :
    ∫⁻ y, klDiv (additiveGaussianKernel v y) (gaussianReal 0 (1 + v)) ∂rademacherMeasure =
      ENNReal.ofReal (2⁻¹ * Real.log (1 + 1 / (v : ℝ))) := by
  have hhalf : ((2⁻¹ : ℝ≥0) : ℝ≥0∞) + ((2⁻¹ : ℝ≥0) : ℝ≥0∞) = 1 := by
    rw [← ENNReal.coe_add, show (2⁻¹ : ℝ≥0) + 2⁻¹ = 1 by norm_num, ENNReal.coe_one]
  rw [lintegral_rademacherMeasure, additiveGaussianKernel_apply,
    additiveGaussianKernel_apply, klDiv_gaussianReal_rademacher (Or.inl rfl) hv,
    klDiv_gaussianReal_rademacher (Or.inr rfl) hv, ← add_mul, hhalf, one_mul]

/-- **Exact Pythagorean KL-deficit identity for a Rademacher feature with Gaussian noise**:
for $Y \sim \mu_{\mathrm{Rad}}$ and independent noise $N \sim \mathcal{N}(0, v)$ ($v \ne 0$),
$I(Y; Y + N) + D(P_{Y+N} \Vert \mathcal{N}(0, 1 + v)) =
\frac{1}{2}\log\bigl(1 + \frac{1}{v}\bigr)$. -/
theorem toReal_mutualInfoRV_add_klDiv_rademacher {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {Y N : Ω → ℝ} {v : ℝ≥0}
    (hY : AEMeasurable Y P) (hN : AEMeasurable N P) (hIndep : Y ⟂ᵢ[P] N)
    (hLawY : P.map Y = rademacherMeasure) (hLawN : P.map N = gaussianReal 0 v) (hv : v ≠ 0) :
    (mutualInfoRV Y (fun ω ↦ Y ω + N ω) P).toReal +
        (klDiv (P.map fun ω ↦ Y ω + N ω) (gaussianReal 0 (1 + v))).toReal =
      2⁻¹ * Real.log (1 + 1 / (v : ℝ)) := by
  have h2 : MemLp id 2 (P.map Y) := hLawY ▸ memLp_id_rademacherMeasure
  have hpyth := toReal_mutualInfoRV_add_klDiv_gaussianReal_variance hY hN hIndep h2 hLawN hv
  have h1v : ((1 : ℝ) + (v : ℝ)).toNNReal = 1 + v := by
    rw [Real.toNNReal_add zero_le_one (NNReal.coe_nonneg v), Real.toNNReal_one,
      Real.toNNReal_coe]
  rwa [hLawY, integral_id_rademacherMeasure, variance_id_rademacherMeasure, h1v] at hpyth

/-- **Exact differential entropy identity for an additive Gaussian channel**: for any
square-integrable random variable $Y$ and independent Gaussian noise $N \sim \mathcal{N}(0, v)$
($v \ne 0$), $I(Y; Y + N) = h(Y + N) - h(N)$. -/
theorem toReal_mutualInfoRV_add_eq_sub_diffEntropy {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {Y N : Ω → ℝ} {v : ℝ≥0}
    (hY : AEMeasurable Y P) (hN : AEMeasurable N P) (hIndep : Y ⟂ᵢ[P] N)
    (h2 : MemLp id 2 (P.map Y)) (hLawN : P.map N = gaussianReal 0 v) (hv : v ≠ 0) :
    (mutualInfoRV Y (fun ω ↦ Y ω + N ω) P).toReal =
      (diffEntropy (P.map fun ω ↦ Y ω + N ω)).toReal - (diffEntropy (P.map N)).toReal := by
  have : IsProbabilityMeasure (P.map Y) :=
    ⟨by rw [Measure.map_apply_of_aemeasurable hY .univ, Set.preimage_univ, measure_univ]⟩
  have hv_pos : (0 : ℝ) < v := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hv)
  have hvY_nn : 0 ≤ Var[id; P.map Y] := variance_nonneg id (P.map Y)
  have hpyth := toReal_mutualInfoRV_add_klDiv_gaussianReal_variance hY hN hIndep h2 hLawN hv
  have hconv := toReal_diffEntropy_conv_gaussianReal_eq_sub_klDiv (P := P.map Y) h2 hv_pos
  rw [Real.toNNReal_coe,
    ← map_add_eq_conv_of_indepFun_gaussianReal hY hN hIndep hLawN] at hconv
  have hN_ent : (diffEntropy (P.map N)).toReal =
      2⁻¹ * Real.log (2 * Real.pi * Real.exp 1 * (v : ℝ)) := by
    rw [hLawN, diffEntropy_gaussianReal 0 hv, EReal.toReal_coe]
  have hlog_sub :
      2⁻¹ * Real.log (2 * Real.pi * Real.exp 1 * (Var[id; P.map Y] + (v : ℝ))) -
          2⁻¹ * Real.log (2 * Real.pi * Real.exp 1 * (v : ℝ)) =
        2⁻¹ * Real.log (1 + Var[id; P.map Y] / (v : ℝ)) := by
    have hc_pos : 0 < 2 * Real.pi * Real.exp 1 := by positivity
    have hw_pos : 0 < Var[id; P.map Y] + (v : ℝ) := by linarith
    rw [← mul_sub, ← Real.log_div (mul_pos hc_pos hw_pos).ne' (mul_pos hc_pos hv_pos).ne',
      mul_div_mul_left _ _ hc_pos.ne', add_div, div_self hv_pos.ne', add_comm]
  linarith

/-- **Exact differential entropy identity for a Rademacher signal plus independent Gaussian
noise**: for $Y \sim \mu_{\mathrm{Rad}}$ and independent noise $N \sim \mathcal{N}(0, v)$
($v \ne 0$), $I(Y; Y + N) = h(Y + N) - h(N)$. -/
theorem toReal_mutualInfoRV_add_eq_sub_diffEntropy_of_rademacher {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {Y N : Ω → ℝ} {v : ℝ≥0}
    (hY : AEMeasurable Y P) (hN : AEMeasurable N P) (hIndep : Y ⟂ᵢ[P] N)
    (hLawY : P.map Y = rademacherMeasure) (hLawN : P.map N = gaussianReal 0 v) (hv : v ≠ 0) :
    (mutualInfoRV Y (fun ω ↦ Y ω + N ω) P).toReal =
      (diffEntropy (P.map fun ω ↦ Y ω + N ω)).toReal - (diffEntropy (P.map N)).toReal :=
  toReal_mutualInfoRV_add_eq_sub_diffEntropy hY hN hIndep
    (hLawY ▸ memLp_id_rademacherMeasure) hLawN hv

/-- **Finiteness of additive Gaussian channel mutual information** for any square-integrable
random variable $Y$ independent of $N \sim \mathcal{N}(0, v)$ ($v \ne 0$). -/
theorem mutualInfoRV_add_ne_top_of_memLp_two {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {Y N : Ω → ℝ} {v : ℝ≥0}
    (hY : AEMeasurable Y P) (hN : AEMeasurable N P) (hIndep : Y ⟂ᵢ[P] N)
    (h2 : MemLp id 2 (P.map Y)) (hLawN : P.map N = gaussianReal 0 v) (hv : v ≠ 0) :
    mutualInfoRV Y (fun ω ↦ Y ω + N ω) P ≠ ∞ := by
  have : IsProbabilityMeasure (P.map Y) :=
    ⟨by rw [Measure.map_apply_of_aemeasurable hY .univ, Set.preimage_univ, measure_univ]⟩
  rw [mutualInfoRV_add_eq_channelMutualInfo hY hN hIndep hLawN]
  exact ne_top_of_le_ne_top ENNReal.ofReal_ne_top
    (le_self_add.trans_eq (channelMutualInfo_additiveGaussianKernel_add_klDiv h2 hv))

/-- **General variance-bounded Gaussian channel mutual information inequality**: for any
square-integrable random variable $Y$ independent of $N \sim \mathcal{N}(0, v)$ ($v \ne 0$),
$I(Y; Y + N) \le \frac{1}{2}\log\bigl(1 + \frac{\mathrm{Var}(Y)}{v}\bigr)$. -/
theorem toReal_mutualInfoRV_add_le_of_memLp_two {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {Y N : Ω → ℝ} {v : ℝ≥0}
    (hY : AEMeasurable Y P) (hN : AEMeasurable N P) (hIndep : Y ⟂ᵢ[P] N)
    (h2 : MemLp id 2 (P.map Y)) (hLawN : P.map N = gaussianReal 0 v) (hv : v ≠ 0) :
    (mutualInfoRV Y (fun ω ↦ Y ω + N ω) P).toReal ≤
      2⁻¹ * Real.log (1 + Var[id; P.map Y] / (v : ℝ)) := by
  have hpyth := toReal_mutualInfoRV_add_klDiv_gaussianReal_variance hY hN hIndep h2 hLawN hv
  linarith [ENNReal.toReal_nonneg (a := klDiv (P.map fun ω ↦ Y ω + N ω)
    (gaussianReal (∫ x, x ∂P.map Y) (Var[id; P.map Y] + v).toNNReal))]

/-! ### 3. Data-processing noise-variance monotonicity for additive Gaussian channels -/

private lemma indepFun_fst_snd_prod {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (μ : Measure α) (ν : Measure β) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    (Prod.fst : α × β → α) ⟂ᵢ[μ.prod ν] (Prod.snd : α × β → β) := by
  rw [indepFun_iff_map_prod_eq_prod_map_map measurable_fst.aemeasurable
    measurable_snd.aemeasurable, Measure.map_fst_prod, Measure.map_snd_prod,
    measure_univ, measure_univ, one_smul, one_smul]
  exact Measure.map_id

/-- **Data-processing antitonicity of the additive Gaussian channel mutual information**: for any
input probability measure $\mu$ on $\mathbb{R}$, $v \mapsto I(\mu, \kappa_v)$ is antitone on
$\mathbb{R}_{\ge 0}$. -/
theorem channelMutualInfo_additiveGaussianKernel_antitone (μ : Measure ℝ)
    [IsProbabilityMeasure μ] :
    Antitone fun v : ℝ≥0 ↦ channelMutualInfo μ (additiveGaussianKernel v) := by
  intro v₁ v₂ hv
  let P3 : Measure ((ℝ × ℝ) × ℝ) :=
    (μ.prod (gaussianReal 0 v₁)).prod (gaussianReal 0 (v₂ - v₁))
  have : IsProbabilityMeasure P3 := by dsimp only [P3]; infer_instance
  let Y' : (ℝ × ℝ) × ℝ → ℝ := fun q ↦ q.1.1
  let N₁' : (ℝ × ℝ) × ℝ → ℝ := fun q ↦ q.1.2
  let N₂' : (ℝ × ℝ) × ℝ → ℝ := fun q ↦ q.2
  have hY' : Measurable Y' := measurable_fst.fst
  have hN₁' : Measurable N₁' := measurable_fst.snd
  have hN₂' : Measurable N₂' := measurable_snd
  have hY₁ : Measurable (fun q ↦ Y' q + N₁' q) := hY'.add hN₁'
  have hfst3 : P3.map Prod.fst = μ.prod (gaussianReal 0 v₁) := by
    dsimp only [P3]; rw [Measure.map_fst_prod, measure_univ, one_smul]
  have hsnd3 : P3.map Prod.snd = gaussianReal 0 (v₂ - v₁) := by
    dsimp only [P3]; rw [Measure.map_snd_prod, measure_univ, one_smul]
  have hLawY' : P3.map Y' = μ := by
    change P3.map (Prod.fst ∘ Prod.fst) = μ
    rw [← Measure.map_map measurable_fst measurable_fst, hfst3,
      Measure.map_fst_prod, measure_univ, one_smul]
  have hLawN₁' : P3.map N₁' = gaussianReal 0 v₁ := by
    change P3.map (Prod.snd ∘ Prod.fst) = gaussianReal 0 v₁
    rw [← Measure.map_map measurable_snd measurable_fst, hfst3,
      Measure.map_snd_prod, measure_univ, one_smul]
  have hLawN₂' : P3.map N₂' = gaussianReal 0 (v₂ - v₁) := hsnd3
  have hIndepYN₁ : Y' ⟂ᵢ[P3] N₁' := by
    rw [indepFun_iff_map_prod_eq_prod_map_map hY'.aemeasurable hN₁'.aemeasurable,
      hLawY', hLawN₁']
    exact hfst3
  have hN₂_ind : N₂' ⟂ᵢ[P3] fun q ↦ (Y' q, Y' q + N₁' q) :=
    (indepFun_fst_snd_prod (μ.prod (gaussianReal 0 v₁))
      (gaussianReal 0 (v₂ - v₁))).symm.comp
      measurable_id (measurable_fst.prodMk (measurable_fst.add measurable_snd))
  have hchain : mutualInfoRV Y' (fun q ↦ (N₂' q, Y' q + N₁' q)) P3 =
      mutualInfoRV Y' (fun q ↦ Y' q + N₁' q) P3 := by
    rw [mutualInfoRV_prod_right_eq_add hY'.aemeasurable hN₂'.aemeasurable hY₁.aemeasurable,
      condMutualInfoRV_comm hY'.aemeasurable hN₂'.aemeasurable hY₁.aemeasurable,
      condMutualInfoRV_eq_zero_of_indepFun hN₂'.aemeasurable hY'.aemeasurable
        hY₁.aemeasurable hN₂_ind,
      add_zero]
  have hdpi : mutualInfoRV Y' (fun q ↦ Y' q + (N₁' q + N₂' q)) P3 ≤
      mutualInfoRV Y' (fun q ↦ Y' q + N₁' q) P3 := by
    let g : ℝ × ℝ → ℝ := fun p ↦ p.2 + p.1
    have hg : Measurable g := measurable_snd.add measurable_fst
    have hcomp := mutualInfoRV_comp_le (X := Y') (Y := fun q ↦ (N₂' q, Y' q + N₁' q))
      (P := P3) hY'.aemeasurable (hN₂'.prodMk hY₁).aemeasurable measurable_id hg
    rw [hchain] at hcomp
    have hfun : (fun q ↦ Y' q + (N₁' q + N₂' q)) = g ∘ fun q ↦ (N₂' q, Y' q + N₁' q) := by
      ext q; simp only [Function.comp_def, g]; ring
    rw [hfun]
    exact hcomp
  let P3_assoc : Measure (ℝ × (ℝ × ℝ)) :=
    μ.prod ((gaussianReal 0 v₁).prod (gaussianReal 0 (v₂ - v₁)))
  have h_assoc : P3.map (MeasurableEquiv.prodAssoc (α := ℝ) (β := ℝ) (γ := ℝ)) = P3_assoc :=
    Measure.prodAssoc_prod
  have hmapN₁₂ : P3.map (fun q ↦ (N₁' q, N₂' q)) =
      (gaussianReal 0 v₁).prod (gaussianReal 0 (v₂ - v₁)) := by
    have hcomp : (fun q : (ℝ × ℝ) × ℝ ↦ (N₁' q, N₂' q)) =
        Prod.snd ∘ MeasurableEquiv.prodAssoc (α := ℝ) (β := ℝ) (γ := ℝ) := rfl
    rw [hcomp,
      ← Measure.map_map measurable_snd
        (MeasurableEquiv.prodAssoc (α := ℝ) (β := ℝ) (γ := ℝ)).measurable,
      h_assoc, Measure.map_snd_prod, measure_univ, one_smul]
  have hIndepN₁₂ : N₁' ⟂ᵢ[P3] N₂' := by
    rw [indepFun_iff_map_prod_eq_prod_map_map hN₁'.aemeasurable hN₂'.aemeasurable,
      hLawN₁', hLawN₂', hmapN₁₂]
  let N₁₂ : (ℝ × ℝ) × ℝ → ℝ := fun q ↦ N₁' q + N₂' q
  have hN₁₂ : Measurable N₁₂ := hN₁'.add hN₂'
  have hLawN₁₂ : P3.map N₁₂ = gaussianReal 0 v₂ := by
    have hsum := gaussianReal_add_gaussianReal_of_indepFun hIndepN₁₂
      (HasLaw.mk hN₁'.aemeasurable hLawN₁') (HasLaw.mk hN₂'.aemeasurable hLawN₂')
    rw [zero_add, add_tsub_cancel_of_le hv] at hsum
    exact hsum
  have hIndepYN₁₂ : Y' ⟂ᵢ[P3] N₁₂ := by
    rw [indepFun_iff_map_prod_eq_prod_map_map hY'.aemeasurable hN₁₂.aemeasurable,
      hLawY', hLawN₁₂]
    let addFn : ℝ × ℝ → ℝ := fun p ↦ p.1 + p.2
    have haddFn : Measurable addFn := measurable_fst.add measurable_snd
    let φ : ℝ × (ℝ × ℝ) → ℝ × ℝ := Prod.map id addFn
    have hφ : Measurable φ := measurable_id.prodMap haddFn
    have hcomp : (fun q : (ℝ × ℝ) × ℝ ↦ (Y' q, N₁₂ q)) =
        φ ∘ MeasurableEquiv.prodAssoc (α := ℝ) (β := ℝ) (γ := ℝ) := rfl
    rw [hcomp,
      ← Measure.map_map hφ (MeasurableEquiv.prodAssoc (α := ℝ) (β := ℝ) (γ := ℝ)).measurable,
      h_assoc]
    dsimp only [P3_assoc, φ]
    rw [← Measure.map_prod_map μ ((gaussianReal 0 v₁).prod (gaussianReal 0 (v₂ - v₁)))
        measurable_id haddFn,
      Measure.map_id, ← hmapN₁₂,
      Measure.map_map haddFn (hN₁'.prodMk hN₂')]
    exact congrArg (μ.prod ·) hLawN₁₂
  rw [mutualInfoRV_add_eq_channelMutualInfo hY'.aemeasurable hN₁₂.aemeasurable
      hIndepYN₁₂ hLawN₁₂,
    mutualInfoRV_add_eq_channelMutualInfo hY'.aemeasurable hN₁'.aemeasurable
      hIndepYN₁ hLawN₁',
    hLawY'] at hdpi
  exact hdpi

/-- **Data-processing monotonicity in Gaussian noise variance (extended nonnegative)**: if
$Y_1, Y_2$ share the same marginal law and $N_i \sim \mathcal{N}(0, v_i)$ are independent of
$Y_i$ with $v_1 \le v_2$, then $I_{P_2}(Y_2; Y_2 + N_2) \le I_{P_1}(Y_1; Y_1 + N_1)$. -/
theorem mutualInfoRV_add_le_of_var_le {Ω₁ Ω₂ : Type*} [MeasurableSpace Ω₁]
    [MeasurableSpace Ω₂] {P₁ : Measure Ω₁} {P₂ : Measure Ω₂}
    [IsProbabilityMeasure P₁] [IsProbabilityMeasure P₂]
    {Y₁ N₁ : Ω₁ → ℝ} {Y₂ N₂ : Ω₂ → ℝ} {v₁ v₂ : ℝ≥0}
    (hY₁ : AEMeasurable Y₁ P₁) (hN₁ : AEMeasurable N₁ P₁)
    (hY₂ : AEMeasurable Y₂ P₂) (hN₂ : AEMeasurable N₂ P₂)
    (hIndep₁ : Y₁ ⟂ᵢ[P₁] N₁) (hIndep₂ : Y₂ ⟂ᵢ[P₂] N₂)
    (hLawY : P₁.map Y₁ = P₂.map Y₂)
    (hLawN₁ : P₁.map N₁ = gaussianReal 0 v₁) (hLawN₂ : P₂.map N₂ = gaussianReal 0 v₂)
    (hv : v₁ ≤ v₂) :
    mutualInfoRV Y₂ (fun ω ↦ Y₂ ω + N₂ ω) P₂ ≤
      mutualInfoRV Y₁ (fun ω ↦ Y₁ ω + N₁ ω) P₁ := by
  have : IsProbabilityMeasure (P₁.map Y₁) :=
    ⟨by rw [Measure.map_apply_of_aemeasurable hY₁ .univ, Set.preimage_univ, measure_univ]⟩
  rw [mutualInfoRV_add_eq_channelMutualInfo hY₁ hN₁ hIndep₁ hLawN₁,
    mutualInfoRV_add_eq_channelMutualInfo hY₂ hN₂ hIndep₂ hLawN₂, ← hLawY]
  exact channelMutualInfo_additiveGaussianKernel_antitone (P₁.map Y₁) hv

/-- **Data-processing monotonicity in Gaussian noise variance (real-valued in nats, finite-MI
form)**: if $Y_1, Y_2$ share the same marginal law, $N_i \sim \mathcal{N}(0, v_i)$ are
independent of $Y_i$ with $v_1 \le v_2$, and $I_{P_1}(Y_1; Y_1 + N_1) < \infty$, then
$I_{P_2}(Y_2; Y_2 + N_2)_{\mathbb{R}} \le I_{P_1}(Y_1; Y_1 + N_1)_{\mathbb{R}}$. -/
theorem toReal_mutualInfoRV_add_le_of_var_le {Ω₁ Ω₂ : Type*} [MeasurableSpace Ω₁]
    [MeasurableSpace Ω₂] {P₁ : Measure Ω₁} {P₂ : Measure Ω₂}
    [IsProbabilityMeasure P₁] [IsProbabilityMeasure P₂]
    {Y₁ N₁ : Ω₁ → ℝ} {Y₂ N₂ : Ω₂ → ℝ} {v₁ v₂ : ℝ≥0}
    (hY₁ : AEMeasurable Y₁ P₁) (hN₁ : AEMeasurable N₁ P₁)
    (hY₂ : AEMeasurable Y₂ P₂) (hN₂ : AEMeasurable N₂ P₂)
    (hIndep₁ : Y₁ ⟂ᵢ[P₁] N₁) (hIndep₂ : Y₂ ⟂ᵢ[P₂] N₂)
    (hLawY : P₁.map Y₁ = P₂.map Y₂)
    (hLawN₁ : P₁.map N₁ = gaussianReal 0 v₁) (hLawN₂ : P₂.map N₂ = gaussianReal 0 v₂)
    (hv : v₁ ≤ v₂) (hfin : mutualInfoRV Y₁ (fun ω ↦ Y₁ ω + N₁ ω) P₁ ≠ ∞) :
    (mutualInfoRV Y₂ (fun ω ↦ Y₂ ω + N₂ ω) P₂).toReal ≤
      (mutualInfoRV Y₁ (fun ω ↦ Y₁ ω + N₁ ω) P₁).toReal :=
  ENNReal.toReal_mono hfin
    (mutualInfoRV_add_le_of_var_le hY₁ hN₁ hY₂ hN₂ hIndep₁ hIndep₂ hLawY hLawN₁ hLawN₂ hv)

/-- **Data-processing monotonicity in Gaussian noise variance (real-valued in nats, $L^2$ form)**:
if $Y_1 \in L^2$ shares the same marginal law as $Y_2$ and $N_i \sim \mathcal{N}(0, v_i)$ are
independent of $Y_i$ with $v_1 \ne 0$ and $v_1 \le v_2$, then
$I_{P_2}(Y_2; Y_2 + N_2)_{\mathbb{R}} \le I_{P_1}(Y_1; Y_1 + N_1)_{\mathbb{R}}$. -/
theorem toReal_mutualInfoRV_add_le_of_memLp_two_var_le {Ω₁ Ω₂ : Type*} [MeasurableSpace Ω₁]
    [MeasurableSpace Ω₂] {P₁ : Measure Ω₁} {P₂ : Measure Ω₂}
    [IsProbabilityMeasure P₁] [IsProbabilityMeasure P₂]
    {Y₁ N₁ : Ω₁ → ℝ} {Y₂ N₂ : Ω₂ → ℝ} {v₁ v₂ : ℝ≥0}
    (hY₁ : AEMeasurable Y₁ P₁) (hN₁ : AEMeasurable N₁ P₁)
    (hY₂ : AEMeasurable Y₂ P₂) (hN₂ : AEMeasurable N₂ P₂)
    (hIndep₁ : Y₁ ⟂ᵢ[P₁] N₁) (hIndep₂ : Y₂ ⟂ᵢ[P₂] N₂)
    (h2 : MemLp id 2 (P₁.map Y₁)) (hLawY : P₁.map Y₁ = P₂.map Y₂)
    (hLawN₁ : P₁.map N₁ = gaussianReal 0 v₁) (hLawN₂ : P₂.map N₂ = gaussianReal 0 v₂)
    (hv₁ : v₁ ≠ 0) (hv : v₁ ≤ v₂) :
    (mutualInfoRV Y₂ (fun ω ↦ Y₂ ω + N₂ ω) P₂).toReal ≤
      (mutualInfoRV Y₁ (fun ω ↦ Y₁ ω + N₁ ω) P₁).toReal :=
  toReal_mutualInfoRV_add_le_of_var_le hY₁ hN₁ hY₂ hN₂ hIndep₁ hIndep₂ hLawY hLawN₁ hLawN₂ hv
    (mutualInfoRV_add_ne_top_of_memLp_two hY₁ hN₁ hIndep₁ h2 hLawN₁ hv₁)

/-- **Data-processing monotonicity in Gaussian noise variance (base-2 bits, finite-MI form)**:
if $Y_1, Y_2$ share the same marginal law, $N_i \sim \mathcal{N}(0, v_i)$ are independent of $Y_i$
with $v_1 \le v_2$, and $I_{P_1}(Y_1; Y_1 + N_1) < \infty$, then
$I_{P_2,2}(Y_2; Y_2 + N_2) \le I_{P_1,2}(Y_1; Y_1 + N_1)$. -/
theorem mutualInfoRVBase2_add_le_of_var_le_of_ne_top {Ω₁ Ω₂ : Type*} [MeasurableSpace Ω₁]
    [MeasurableSpace Ω₂] {P₁ : Measure Ω₁} {P₂ : Measure Ω₂}
    [IsProbabilityMeasure P₁] [IsProbabilityMeasure P₂]
    {Y₁ N₁ : Ω₁ → ℝ} {Y₂ N₂ : Ω₂ → ℝ} {v₁ v₂ : ℝ≥0}
    (hY₁ : AEMeasurable Y₁ P₁) (hN₁ : AEMeasurable N₁ P₁)
    (hY₂ : AEMeasurable Y₂ P₂) (hN₂ : AEMeasurable N₂ P₂)
    (hIndep₁ : Y₁ ⟂ᵢ[P₁] N₁) (hIndep₂ : Y₂ ⟂ᵢ[P₂] N₂)
    (hLawY : P₁.map Y₁ = P₂.map Y₂)
    (hLawN₁ : P₁.map N₁ = gaussianReal 0 v₁) (hLawN₂ : P₂.map N₂ = gaussianReal 0 v₂)
    (hv : v₁ ≤ v₂) (hfin : mutualInfoRV Y₁ (fun ω ↦ Y₁ ω + N₁ ω) P₁ ≠ ∞) :
    mutualInfoRVBase2 Y₂ (fun ω ↦ Y₂ ω + N₂ ω) P₂ ≤
      mutualInfoRVBase2 Y₁ (fun ω ↦ Y₁ ω + N₁ ω) P₁ := by
  rw [mutualInfoRVBase2_def, mutualInfoRVBase2_def]
  exact div_le_div_of_nonneg_right
    (toReal_mutualInfoRV_add_le_of_var_le hY₁ hN₁ hY₂ hN₂ hIndep₁ hIndep₂ hLawY hLawN₁ hLawN₂ hv
      hfin)
    (Real.log_pos one_lt_two).le

/-- **Data-processing monotonicity in Gaussian noise variance (base-2 bits, $L^2$ form)**:
if $Y_1 \in L^2$ shares the same marginal law as $Y_2$ and $N_i \sim \mathcal{N}(0, v_i)$ are
independent of $Y_i$ with $v_1 \ne 0$ and $v_1 \le v_2$, then
$I_{P_2,2}(Y_2; Y_2 + N_2) \le I_{P_1,2}(Y_1; Y_1 + N_1)$. -/
theorem mutualInfoRVBase2_add_le_of_var_le {Ω₁ Ω₂ : Type*} [MeasurableSpace Ω₁]
    [MeasurableSpace Ω₂] {P₁ : Measure Ω₁} {P₂ : Measure Ω₂}
    [IsProbabilityMeasure P₁] [IsProbabilityMeasure P₂]
    {Y₁ N₁ : Ω₁ → ℝ} {Y₂ N₂ : Ω₂ → ℝ} {v₁ v₂ : ℝ≥0}
    (hY₁ : AEMeasurable Y₁ P₁) (hN₁ : AEMeasurable N₁ P₁)
    (hY₂ : AEMeasurable Y₂ P₂) (hN₂ : AEMeasurable N₂ P₂)
    (hIndep₁ : Y₁ ⟂ᵢ[P₁] N₁) (hIndep₂ : Y₂ ⟂ᵢ[P₂] N₂)
    (h2 : MemLp id 2 (P₁.map Y₁)) (hLawY : P₁.map Y₁ = P₂.map Y₂)
    (hLawN₁ : P₁.map N₁ = gaussianReal 0 v₁) (hLawN₂ : P₂.map N₂ = gaussianReal 0 v₂)
    (hv₁ : v₁ ≠ 0) (hv : v₁ ≤ v₂) :
    mutualInfoRVBase2 Y₂ (fun ω ↦ Y₂ ω + N₂ ω) P₂ ≤
      mutualInfoRVBase2 Y₁ (fun ω ↦ Y₁ ω + N₁ ω) P₁ :=
  mutualInfoRVBase2_add_le_of_var_le_of_ne_top hY₁ hN₁ hY₂ hN₂ hIndep₁ hIndep₂ hLawY hLawN₁ hLawN₂
    hv (mutualInfoRV_add_ne_top_of_memLp_two hY₁ hN₁ hIndep₁ h2 hLawN₁ hv₁)

/-! ### 4. Noisy-feature mutual information bound in nats and bits, capacity bound
monotonicity, and non-vacuity witness -/

/-- **Noisy-feature mutual information upper bound in nats**: for $A = Y + N$ with
$Y \sim \mathrm{Bern}(1/2)$ on $\{+1, -1\}$ (`rademacherMeasure`) and independent Gaussian noise
$N \sim \mathcal{N}(0, \sigma^2)$ ($\sigma \ne 0$),
$I(Y; Y + N) \le \frac{1}{2}\log\bigl(1 + \frac{1}{\sigma^2}\bigr)$. -/
theorem noisy_feature_mutualInfoRV_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {Y N : Ω → ℝ} {σ : ℝ}
    (hY : AEMeasurable Y P) (hN : AEMeasurable N P)
    (hIndep : Y ⟂ᵢ[P] N) (hLawY : P.map Y = rademacherMeasure)
    (hLawN : P.map N = gaussianReal 0 (σ ^ 2).toNNReal) (hσ : σ ≠ 0) :
    (mutualInfoRV Y (fun ω ↦ Y ω + N ω) P).toReal ≤ 2⁻¹ * Real.log (1 + 1 / σ ^ 2) := by
  have hσ2 : 0 < σ ^ 2 := sq_pos_of_ne_zero hσ
  have hv : (σ ^ 2).toNNReal ≠ 0 := (Real.toNNReal_pos.mpr hσ2).ne'
  have hpyth := toReal_mutualInfoRV_add_klDiv_rademacher hY hN hIndep hLawY hLawN hv
  rw [Real.coe_toNNReal _ hσ2.le] at hpyth
  linarith [ENNReal.toReal_nonneg (a := klDiv (P.map fun ω ↦ Y ω + N ω)
    (gaussianReal 0 (1 + (σ ^ 2).toNNReal)))]

/-- **Noisy-feature mutual information upper bound in base-2 bits**: for $A = Y + N$ with
$Y \sim \mathrm{Bern}(1/2)$ on $\{+1, -1\}$ (`rademacherMeasure`) and independent Gaussian noise
$N \sim \mathcal{N}(0, \sigma^2)$ ($\sigma \ne 0$),
$I_2(Y; Y + N) \le \frac{1}{2}\log_2\bigl(1 + \frac{1}{\sigma^2}\bigr)$. -/
theorem noisy_feature_mutualInfoRVBase2_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {Y N : Ω → ℝ} {σ : ℝ}
    (hY : AEMeasurable Y P) (hN : AEMeasurable N P)
    (hIndep : Y ⟂ᵢ[P] N) (hLawY : P.map Y = rademacherMeasure)
    (hLawN : P.map N = gaussianReal 0 (σ ^ 2).toNNReal) (hσ : σ ≠ 0) :
    mutualInfoRVBase2 Y (fun ω ↦ Y ω + N ω) P ≤ 2⁻¹ * Real.logb 2 (1 + 1 / σ ^ 2) := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  rw [mutualInfoRVBase2_def, Real.logb, ← mul_div_assoc]
  exact div_le_div_of_nonneg_right
    (noisy_feature_mutualInfoRV_le hY hN hIndep hLawY hLawN hσ) hlog2.le

/-- The Gaussian noisy-feature mutual information upper bound in nats as a function of the noise
variance $v = \sigma_N^2$: $B_{\mathrm{nats}}(v) = \frac{1}{2}\log\bigl(1 + \frac{1}{v}\bigr)$. -/
noncomputable def noisyFeatureBoundNats (v : ℝ) : ℝ :=
  2⁻¹ * Real.log (1 + 1 / v)

/-- Definitional unfolding of `noisyFeatureBoundNats`. -/
theorem noisyFeatureBoundNats_def (v : ℝ) :
    noisyFeatureBoundNats v = 2⁻¹ * Real.log (1 + 1 / v) := by
  rfl

/-- The Gaussian noisy-feature mutual information upper bound in base-2 bits as a function of the
noise variance $v = \sigma_N^2$:
$B_{\mathrm{bits}}(v) = \frac{1}{2}\log_2\bigl(1 + \frac{1}{v}\bigr)$. -/
noncomputable def noisyFeatureBoundBits (v : ℝ) : ℝ :=
  2⁻¹ * Real.logb 2 (1 + 1 / v)

/-- Definitional unfolding of `noisyFeatureBoundBits`. -/
theorem noisyFeatureBoundBits_def (v : ℝ) :
    noisyFeatureBoundBits v = 2⁻¹ * Real.logb 2 (1 + 1 / v) := by
  rfl

/-- Conversion between `noisyFeatureBoundBits` and `noisyFeatureBoundNats` via division by
$\log 2$. -/
theorem noisyFeatureBoundBits_eq_div_log_two (v : ℝ) :
    noisyFeatureBoundBits v = noisyFeatureBoundNats v / Real.log 2 := by
  rw [noisyFeatureBoundBits_def, noisyFeatureBoundNats_def, Real.logb, mul_div_assoc]

/-- For every positive noise variance $v > 0$, `noisyFeatureBoundNats v` is strictly positive. -/
theorem noisyFeatureBoundNats_pos {v : ℝ} (hv : 0 < v) :
    0 < noisyFeatureBoundNats v := by
  rw [noisyFeatureBoundNats_def]
  exact mul_pos (by positivity) (Real.log_pos (by linarith [one_div_pos.mpr hv]))

/-- For every positive noise variance $v > 0$, `noisyFeatureBoundBits v` is strictly positive. -/
theorem noisyFeatureBoundBits_pos {v : ℝ} (hv : 0 < v) :
    0 < noisyFeatureBoundBits v := by
  rw [noisyFeatureBoundBits_eq_div_log_two]
  exact div_pos (noisyFeatureBoundNats_pos hv) (Real.log_pos one_lt_two)

/-- **Strict antitonicity of the noisy-feature mutual information bound in nats** on $(0, \infty)$:
increasing the noise variance $v = \sigma_N^2 > 0$ strictly decreases `noisyFeatureBoundNats v`. -/
theorem noisyFeatureBoundNats_strictAntiOn :
    StrictAntiOn noisyFeatureBoundNats (Set.Ioi (0 : ℝ)) := by
  intro v₁ hv₁ v₂ hv₂ hlt
  change 0 < v₁ at hv₁
  change 0 < v₂ at hv₂
  rw [noisyFeatureBoundNats_def, noisyFeatureBoundNats_def]
  have hdiv : 1 / v₂ < 1 / v₁ := one_div_lt_one_div_of_lt hv₁ hlt
  have hlog : Real.log (1 + 1 / v₂) < Real.log (1 + 1 / v₁) :=
    Real.log_lt_log (by positivity) (by linarith)
  linarith

/-- **Strict antitonicity of the noisy-feature mutual information bound in bits** on $(0, \infty)$:
increasing the noise variance $v = \sigma_N^2 > 0$ strictly decreases `noisyFeatureBoundBits v`. -/
theorem noisyFeatureBoundBits_strictAntiOn :
    StrictAntiOn noisyFeatureBoundBits (Set.Ioi (0 : ℝ)) := by
  intro v₁ hv₁ v₂ hv₂ hlt
  rw [noisyFeatureBoundBits_eq_div_log_two, noisyFeatureBoundBits_eq_div_log_two]
  exact div_lt_div_of_pos_right (noisyFeatureBoundNats_strictAntiOn hv₁ hv₂ hlt)
    (Real.log_pos one_lt_two)

/-- Pointwise strict decrease of `noisyFeatureBoundBits`: if $0 < v_1 < v_2$, then
`noisyFeatureBoundBits v₂ < noisyFeatureBoundBits v₁`. -/
theorem noisyFeatureBoundBits_lt_of_lt {v₁ v₂ : ℝ} (hv₁ : 0 < v₁) (hlt : v₁ < v₂) :
    noisyFeatureBoundBits v₂ < noisyFeatureBoundBits v₁ :=
  noisyFeatureBoundBits_strictAntiOn hv₁ (hv₁.trans hlt) hlt

/-- The channel mutual information `channelMutualInfo rademacherMeasure (additiveGaussianKernel v)`
is nonzero for every variance $v \in \mathbb{R}_{\ge 0}$. -/
theorem channelMutualInfo_rademacher_additiveGaussianKernel_ne_zero (v : ℝ≥0) :
    channelMutualInfo rademacherMeasure (additiveGaussianKernel v) ≠ 0 := by
  intro h0
  set ν_mix := additiveGaussianKernel v ∘ₘ rademacherMeasure
  rw [channelMutualInfo_eq_lintegral_klDiv, lintegral_rademacherMeasure,
    additiveGaussianKernel_apply, additiveGaussianKernel_apply, add_eq_zero] at h0
  have hhalf : ((2⁻¹ : ℝ≥0) : ℝ≥0∞) ≠ 0 := by simp
  have h1 : gaussianReal 1 v = ν_mix :=
    klDiv_eq_zero_iff.mp ((mul_eq_zero.mp h0.1).resolve_left hhalf)
  have h2 : gaussianReal (-1) v = ν_mix :=
    klDiv_eq_zero_iff.mp ((mul_eq_zero.mp h0.2).resolve_left hhalf)
  have hmean := congrArg (fun μ : Measure ℝ ↦ ∫ x, x ∂μ) (h1.trans h2.symm)
  simp only [integral_id_gaussianReal] at hmean
  norm_num at hmean

/-- For $Y \sim \mu_{\mathrm{Rad}}$ and independent Gaussian noise $N \sim \mathcal{N}(0, \sigma^2)$
($\sigma \ne 0$), the mutual information $I_2(Y; Y + N)$ in bits is strictly positive. -/
theorem noisy_feature_mutualInfoRVBase2_pos {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {Y N : Ω → ℝ} {σ : ℝ}
    (hY : AEMeasurable Y P) (hN : AEMeasurable N P)
    (hIndep : Y ⟂ᵢ[P] N) (hLawY : P.map Y = rademacherMeasure)
    (hLawN : P.map N = gaussianReal 0 (σ ^ 2).toNNReal) (hσ : σ ≠ 0) :
    0 < mutualInfoRVBase2 Y (fun ω ↦ Y ω + N ω) P := by
  have hσ2 : 0 < σ ^ 2 := sq_pos_of_ne_zero hσ
  have hv : (σ ^ 2).toNNReal ≠ 0 := (Real.toNNReal_pos.mpr hσ2).ne'
  have hsum := channelMutualInfo_additiveGaussianKernel_add_klDiv memLp_id_rademacherMeasure hv
  have hne_top :
      channelMutualInfo rademacherMeasure (additiveGaussianKernel (σ ^ 2).toNNReal) ≠ ∞ :=
    ne_top_of_le_ne_top ENNReal.ofReal_ne_top (le_self_add.trans_eq hsum)
  have hne_zero :
      channelMutualInfo rademacherMeasure (additiveGaussianKernel (σ ^ 2).toNNReal) ≠ 0 :=
    channelMutualInfo_rademacher_additiveGaussianKernel_ne_zero (σ ^ 2).toNNReal
  rw [mutualInfoRVBase2_def,
    mutualInfoRV_add_eq_channelMutualInfo hY hN hIndep hLawN, hLawY]
  exact div_pos (ENNReal.toReal_pos hne_zero hne_top) (Real.log_pos one_lt_two)

/-- Canonical product probability measure $\mu_{\mathrm{Rad}} \otimes \mathcal{N}(0, \sigma^2)$ on
$\mathbb{R} \times \mathbb{R}$ realizing the independent Rademacher signal $Y = \mathrm{fst}$ and
Gaussian noise $N = \mathrm{snd}$. -/
noncomputable def noisyFeatureJointMeasure (σ : ℝ) : Measure (ℝ × ℝ) :=
  rademacherMeasure.prod (gaussianReal 0 (σ ^ 2).toNNReal)

/-- Definitional unfolding of `noisyFeatureJointMeasure`. -/
theorem noisyFeatureJointMeasure_def (σ : ℝ) :
    noisyFeatureJointMeasure σ = rademacherMeasure.prod (gaussianReal 0 (σ ^ 2).toNNReal) := by
  rfl

/-- `noisyFeatureJointMeasure σ` is a Borel probability measure on
$\mathbb{R} \times \mathbb{R}$. -/
instance instIsProbabilityMeasureNoisyFeatureJointMeasure (σ : ℝ) :
    IsProbabilityMeasure (noisyFeatureJointMeasure σ) := by
  rw [noisyFeatureJointMeasure_def]
  infer_instance

/-- Under `noisyFeatureJointMeasure σ`, the coordinate projections `Prod.fst` and `Prod.snd` have
marginals `rademacherMeasure` and `gaussianReal 0 (σ ^ 2).toNNReal` and are independent. -/
theorem noisyFeatureJointMeasure_marginals_and_indepFun (σ : ℝ) :
    (noisyFeatureJointMeasure σ).map Prod.fst = rademacherMeasure ∧
      (noisyFeatureJointMeasure σ).map Prod.snd = gaussianReal 0 (σ ^ 2).toNNReal ∧
      (Prod.fst : ℝ × ℝ → ℝ) ⟂ᵢ[noisyFeatureJointMeasure σ] (Prod.snd : ℝ × ℝ → ℝ) := by
  have hfst : (noisyFeatureJointMeasure σ).map Prod.fst = rademacherMeasure := by
    rw [noisyFeatureJointMeasure_def, Measure.map_fst_prod, measure_univ, one_smul]
  have hsnd : (noisyFeatureJointMeasure σ).map Prod.snd = gaussianReal 0 (σ ^ 2).toNNReal := by
    rw [noisyFeatureJointMeasure_def, Measure.map_snd_prod, measure_univ, one_smul]
  refine ⟨hfst, hsnd, ?_⟩
  rw [noisyFeatureJointMeasure_def]
  exact indepFun_fst_snd_prod rademacherMeasure (gaussianReal 0 (σ ^ 2).toNNReal)

/-- **Non-vacuity witness for the noisy-feature mutual information bound**: for every
$\sigma \ne 0$, the canonical product probability space
$(\mathbb{R} \times \mathbb{R}, \mu_{\mathrm{Rad}} \otimes \mathcal{N}(0, \sigma^2))$ with
$Y = \mathrm{fst}$ and $N = \mathrm{snd}$ jointly satisfies all hypotheses of the noisy-feature
bound with $0 < I_2(Y; Y + N) \le \frac{1}{2}\log_2\bigl(1 + \frac{1}{\sigma^2}\bigr)$. -/
theorem exists_noisy_feature_mutualInfoRVBase2_witness {σ : ℝ} (hσ : σ ≠ 0) :
    let P := noisyFeatureJointMeasure σ
    let Y : ℝ × ℝ → ℝ := Prod.fst
    let N : ℝ × ℝ → ℝ := Prod.snd
    Measurable Y ∧ Measurable N ∧ Y ⟂ᵢ[P] N ∧
      P.map Y = rademacherMeasure ∧ P.map N = gaussianReal 0 (σ ^ 2).toNNReal ∧
      0 < mutualInfoRVBase2 Y (fun ω ↦ Y ω + N ω) P ∧
      mutualInfoRVBase2 Y (fun ω ↦ Y ω + N ω) P ≤ 2⁻¹ * Real.logb 2 (1 + 1 / σ ^ 2) := by
  obtain ⟨hfst, hsnd, hindep⟩ := noisyFeatureJointMeasure_marginals_and_indepFun σ
  exact ⟨measurable_fst, measurable_snd, hindep, hfst, hsnd,
    noisy_feature_mutualInfoRVBase2_pos measurable_fst.aemeasurable measurable_snd.aemeasurable
      hindep hfst hsnd hσ,
    noisy_feature_mutualInfoRVBase2_le measurable_fst.aemeasurable measurable_snd.aemeasurable
      hindep hfst hsnd hσ⟩

end Papers.arxiv_2512_06154
