module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Liang Chen, "A Law of Emergence: Maximum
   Causal Power at the Mesoscale", arXiv:2508.12016 (v1), https://arxiv.org/abs/2508.12016.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.Entropy.Differential
public import PaperLib.InformationTheory.RateDistortion.RateDistortionPerception.ScalarGaussian
public import Papers.arxiv_2508_12016.NoiseAndChannel

public import PaperLib.InformationTheory.KullbackLeibler.ScalarGaussianChannel
import PaperLib.Probability.Concentration.JohnsonLindenstrauss

/-!
# Linear Gaussian Channels, AWGN Capacity, and Continuous MaxEnt Interventions

This module formalizes the mutual-information channel theory linking the interventional effective
information framework of `Papers.«arxiv-2508.12016».InterventionalFramework` to the mesoscale
lower bound of `Papers.«arxiv-2508.12016».NoiseAndChannel` for `arXiv:2508.12016v1`:

1. **Linear Gaussian Transition Kernel**: The scalar additive-Gaussian Markov transition kernel
   $K_{s_\ell, N_\ell}(x, \cdot) = \mathcal{N}(s_\ell x, N_\ell)$ (`linearGaussianKernel`,
   abbreviating `InformationTheory.linearGaussianKernel 0 s_l N_l`) and the identity
   `effectiveInfoENNReal_one_id` equating one-step effective information under the identity
   coarse-graining map with channel mutual information.
2. **AWGN Channel Capacity Upper Bound**: For any square-integrable input probability measure
   $\mu_M$ with second moment $\int x^2\,d\mu_M = V_0 \ge 0$ and noise variance $N_\ell > 0$,
   $I(\mu_M, K_{s_\ell, N_\ell}) \le \frac{1}{2}\log(1 + s_\ell^2 V_0 / N_\ell)$ nats
   (`channelMutualInfo_linearGaussianKernel_le`), and in bits
   `effectiveInfoBits_linearGaussianKernel_le`. By shift invariance of mutual information, the
   same bound holds for any square-integrable input with variance at most $V_0 \ge 0$ without a
   zero-mean assumption (`channelMutualInfo_linearGaussianKernel_le_of_variance_le`,
   `effectiveInfoBits_linearGaussianKernel_le_of_variance_le`).
3. **Worst-Case Gaussian Additive Noise Lower Bound**: For any joint law $\rho$ on
   $\mathbb{R} \times \mathbb{R}$ with Gaussian first marginal $\mathcal{N}(0, V_0)$ ($V_0 > 0$),
   square-integrable second coordinate, uncorrelated residual $\mathbb{E}[X(Y - s_\ell X)] = 0$,
   and residual variance $\mathbb{E}[(Y - s_\ell X)^2] \le N_\ell$, Donsker–Varadhan duality yields
   $I(\rho) \ge \frac{1}{2}\log(1 + s_\ell^2 V_0 / N_\ell)$ nats
   (`ofReal_gaussianChannel_le_mutualInfo` and variance-parameterized
   `ofReal_gaussianChannel_le_mutualInfo_of_var`), with specializations in bits
   (`gaussianChannelBound_le_toReal_mutualInfo_div_log_two`,
   `gaussianChannelBound_le_effectiveInfoBits_of_gaussian_input`,
   `mesoscaleEILowerBound_le_effectiveInfoBits_of_gaussian_input`, witnessed unconditionally by
   `exists_effectiveInfoBits_gaussian_input_witness`), spatially extended multi-block
   Equation (3)–(4) lower bounds (`perBlockEffectiveInfoBits`) via product mutual information
   superadditivity
   (`gaussianChannelBound_le_perBlockEffectiveInfoBits_of_gaussian_input`,
   `mesoscaleEILowerBound_le_perBlockEffectiveInfoBits_of_gaussian_input`), and general microscopic
   coarse-graining bridges for arbitrary Markov kernels $K$, steps $\Delta t$, and coarse-graining
   maps $T$ (`gaussianChannelBound_le_effectiveInfoBits_of_macro_gaussian`,
   `mesoscaleEILowerBound_le_effectiveInfoBits_of_macro_gaussian`,
   `gaussianChannelBound_le_perBlockEffectiveInfoBits_of_macro_gaussian`,
   `mesoscaleEILowerBound_le_perBlockEffectiveInfoBits_of_macro_gaussian`).
4. **Exact Linear Gaussian Effective Information Identity**: Under a centered Gaussian input
   $\mathcal{N}(0, V_0)$ ($V_0 > 0$) and noise variance $N_\ell > 0$, the upper and lower bounds
   coincide, yielding
   $\mathrm{EI} = \frac{1}{2}\log_2(1 + s_\ell^2 V_0 / N_\ell)$
   (`effectiveInfoENNReal_linearGaussianKernel_gaussianReal`,
   `effectiveInfoBits_linearGaussianKernel_gaussianReal`), which extends to any mean $m \in
   \mathbb{R}$ (`effectiveInfoENNReal_linearGaussianKernel_gaussianReal_of_mean`,
   `effectiveInfoBits_linearGaussianKernel_gaussianReal_of_mean`); substituting
   $N_\ell = \sigma^2 \ell^{-d}$ recovers `mesoscaleEILowerBound`
   (`effectiveInfoBits_linearGaussianKernel_noiseVariance`).
5. **Continuous MaxEnt Characterization and Block Measure**: Among all square-integrable
   probability measures on $\mathbb{R}$ with variance at most $V_0 > 0$, $\mathcal{N}(m, V_0)$
   maximizes Lebesgue differential entropy (`diffEntropy_le_gaussianReal_of_variance_le`) and is
   the unique maximizer with target mean $0$ (`diffEntropy_eq_gaussianReal_iff_of_mean_zero`) or
   general mean $m$ (`diffEntropy_eq_gaussianReal_iff_of_mean_eq`); furthermore, the i.i.d.
   Gaussian block MaxEnt measure `gaussianBlockMeasure` on `LatticeBlock d l → ℝ` satisfies exact
   mean preservation (`integral_blockAvgRV_gaussianBlockMeasure`, Assumption A1), variance
   reduction (`variance_blockAvgRV_gaussianBlockMeasure`, Assumption A3), and the exact Gaussian
   pushforward law (`map_blockAvgRV_gaussianBlockMeasure`).
6. **Multi-Block Spatially Extended Product Linear Gaussian Kernel**: The spatially extended
   product kernel `productLinearGaussianKernel` on `Fin numBlocks → ℝ` satisfies the exact
   tensorized mutual information and per-block effective information identities
   (`effectiveInfoENNReal_productLinearGaussianKernel_gaussianReal`,
   `perBlockEffectiveInfoBits_productLinearGaussianKernel_gaussianReal`,
   `perBlockEffectiveInfoBits_productLinearGaussianKernel_noiseVariance`), and provides an
   unconditional multi-block non-vacuity witness
   (`exists_perBlockEffectiveInfoBits_gaussian_input_witness`).

## Main declarations

- `Papers.«arxiv-2508.12016».linearGaussianKernel`,
  `Papers.«arxiv-2508.12016».linearGaussianKernel_def`,
  `Papers.«arxiv-2508.12016».linearGaussianKernel_apply`,
  `Papers.«arxiv-2508.12016».instIsMarkovKernel_linearGaussianKernel`,
  `Papers.«arxiv-2508.12016».effectiveInfoENNReal_one_id`
- `Papers.«arxiv-2508.12016».channelMutualInfo_linearGaussianKernel_le`,
  `Papers.«arxiv-2508.12016».effectiveInfoBits_linearGaussianKernel_le`,
  `Papers.«arxiv-2508.12016».channelMutualInfo_linearGaussianKernel_le_of_variance_le`,
  `Papers.«arxiv-2508.12016».effectiveInfoBits_linearGaussianKernel_le_of_variance_le`
- `Papers.«arxiv-2508.12016».ofReal_gaussianChannel_le_mutualInfo`,
  `Papers.«arxiv-2508.12016».ofReal_gaussianChannel_le_mutualInfo_of_var`,
  `Papers.«arxiv-2508.12016».gaussianChannelBound_le_toReal_mutualInfo_div_log_two`,
  `Papers.«arxiv-2508.12016».gaussianChannelBound_le_effectiveInfoBits_of_gaussian_input`,
  `Papers.«arxiv-2508.12016».mesoscaleEILowerBound_le_effectiveInfoBits_of_gaussian_input`,
  `Papers.«arxiv-2508.12016».exists_effectiveInfoBits_gaussian_input_witness`,
  `Papers.«arxiv-2508.12016».gaussianChannelBound_le_perBlockEffectiveInfoBits_of_gaussian_input`,
  `Papers.«arxiv-2508.12016».mesoscaleEILowerBound_le_perBlockEffectiveInfoBits_of_gaussian_input`
- `Papers.«arxiv-2508.12016».effectiveInfoENNReal_linearGaussianKernel_gaussianReal`,
  `Papers.«arxiv-2508.12016».effectiveInfoBits_linearGaussianKernel_gaussianReal`,
  `Papers.«arxiv-2508.12016».effectiveInfoBits_linearGaussianKernel_noiseVariance`,
  `Papers.«arxiv-2508.12016».effectiveInfoENNReal_linearGaussianKernel_gaussianReal_of_mean`,
  `Papers.«arxiv-2508.12016».effectiveInfoBits_linearGaussianKernel_gaussianReal_of_mean`
- `Papers.«arxiv-2508.12016».diffEntropy_le_gaussianReal_of_variance_le`,
  `Papers.«arxiv-2508.12016».diffEntropy_eq_gaussianReal_iff_of_mean_zero`,
  `Papers.«arxiv-2508.12016».diffEntropy_eq_gaussianReal_iff_of_mean_eq`,
  `Papers.«arxiv-2508.12016».gaussianBlockMeasure`,
  `Papers.«arxiv-2508.12016».gaussianBlockMeasure_def`,
  `Papers.«arxiv-2508.12016».instIsProbabilityMeasure_gaussianBlockMeasure`,
  `Papers.«arxiv-2508.12016».integral_blockAvgRV_gaussianBlockMeasure`,
  `Papers.«arxiv-2508.12016».variance_blockAvgRV_gaussianBlockMeasure`,
  `Papers.«arxiv-2508.12016».map_blockAvgRV_gaussianBlockMeasure`
- `Papers.«arxiv-2508.12016».productLinearGaussianKernel`,
  `Papers.«arxiv-2508.12016».productLinearGaussianKernel_def`,
  `Papers.«arxiv-2508.12016».productLinearGaussianKernel_apply`,
  `Papers.«arxiv-2508.12016».instIsMarkovKernel_productLinearGaussianKernel`,
  `Papers.«arxiv-2508.12016».effectiveInfoENNReal_productLinearGaussianKernel_gaussianReal`,
  `Papers.«arxiv-2508.12016».perBlockEffectiveInfoBits_productLinearGaussianKernel_gaussianReal`,
  `Papers.«arxiv-2508.12016».perBlockEffectiveInfoBits_productLinearGaussianKernel_noiseVariance`,
  `Papers.«arxiv-2508.12016».exists_perBlockEffectiveInfoBits_gaussian_input_witness`
- `Papers.«arxiv-2508.12016».gaussianChannelBound_le_effectiveInfoBits_of_macro_gaussian`,
  `Papers.«arxiv-2508.12016».mesoscaleEILowerBound_le_effectiveInfoBits_of_macro_gaussian`,
  `Papers.«arxiv-2508.12016».gaussianChannelBound_le_perBlockEffectiveInfoBits_of_macro_gaussian`,
  `Papers.«arxiv-2508.12016».mesoscaleEILowerBound_le_perBlockEffectiveInfoBits_of_macro_gaussian`

## Source correspondence

Corresponds to `main.tex` (`arXiv:2508.12016v1`):
- Section 2.2, Definition 2 (lines 107–111) and Section 3.2, Assumptions A1 & A3 (lines 138–140):
  continuous variance-constrained MaxEnt characterization
  (`diffEntropy_le_gaussianReal_of_variance_le`, `diffEntropy_eq_gaussianReal_iff_of_mean_zero`,
  `diffEntropy_eq_gaussianReal_iff_of_mean_eq`) and continuous i.i.d. block MaxEnt measure
  (`gaussianBlockMeasure`, `integral_blockAvgRV_gaussianBlockMeasure`,
  `variance_blockAvgRV_gaussianBlockMeasure`, `map_blockAvgRV_gaussianBlockMeasure`).
- Section 2.3, Definition 3 (lines 115–121) and Section 3.3, Equations (3)–(4) (lines 148–156):
  `linearGaussianKernel`, `effectiveInfoENNReal_one_id`,
  `channelMutualInfo_linearGaussianKernel_le`, `effectiveInfoBits_linearGaussianKernel_le`,
  `channelMutualInfo_linearGaussianKernel_le_of_variance_le`,
  `effectiveInfoBits_linearGaussianKernel_le_of_variance_le`,
  `ofReal_gaussianChannel_le_mutualInfo`, `ofReal_gaussianChannel_le_mutualInfo_of_var`,
  `gaussianChannelBound_le_toReal_mutualInfo_div_log_two`,
  `gaussianChannelBound_le_effectiveInfoBits_of_gaussian_input`,
  `mesoscaleEILowerBound_le_effectiveInfoBits_of_gaussian_input`,
  `exists_effectiveInfoBits_gaussian_input_witness`,
  `gaussianChannelBound_le_perBlockEffectiveInfoBits_of_gaussian_input`,
  `mesoscaleEILowerBound_le_perBlockEffectiveInfoBits_of_gaussian_input`,
  `effectiveInfoENNReal_linearGaussianKernel_gaussianReal`,
  `effectiveInfoBits_linearGaussianKernel_gaussianReal`,
  `effectiveInfoBits_linearGaussianKernel_noiseVariance`,
  `effectiveInfoENNReal_linearGaussianKernel_gaussianReal_of_mean`,
  `effectiveInfoBits_linearGaussianKernel_gaussianReal_of_mean`,
  `productLinearGaussianKernel`,
  `effectiveInfoENNReal_productLinearGaussianKernel_gaussianReal`,
  `perBlockEffectiveInfoBits_productLinearGaussianKernel_gaussianReal`,
  `perBlockEffectiveInfoBits_productLinearGaussianKernel_noiseVariance`,
  `exists_perBlockEffectiveInfoBits_gaussian_input_witness`,
  `gaussianChannelBound_le_effectiveInfoBits_of_macro_gaussian`,
  `mesoscaleEILowerBound_le_effectiveInfoBits_of_macro_gaussian`,
  `gaussianChannelBound_le_perBlockEffectiveInfoBits_of_macro_gaussian`,
  `mesoscaleEILowerBound_le_perBlockEffectiveInfoBits_of_macro_gaussian`.

## Formalization Notes

See `Papers/arxiv-2508.12016/README.md` (`## Formalization Notes`, Item 3): the lower bound in
Equation (3) requires a Gaussian input distribution (corresponding to the continuous
variance-constrained MaxEnt intervention), whereas for general non-Gaussian inputs of variance
$V_0$ the Gaussian channel expression is an upper bound (AWGN channel capacity). All results in
this module are proved under standard Lean axioms.
-/

public section

noncomputable section

open scoped ENNReal NNReal
open InformationTheory MeasureTheory ProbabilityTheory Real

namespace Papers.arxiv_2508_12016

/-! ### Linear Gaussian Transition Kernel -/

section LinearGaussianKernel

/-- The scalar linear additive-Gaussian Markov transition kernel mapping $x \in \mathbb{R}$ to
$\mathcal{N}(s_\ell x, N_\ell)$, corresponding to the channel
$M_{t+\Delta t} = s_\ell M_t + \eta_\ell$ with $\eta_\ell \sim \mathcal{N}(0, N_\ell)$. -/
abbrev linearGaussianKernel (s_l : ℝ) (N_l : ℝ≥0) : Kernel ℝ ℝ :=
  PaperLib.InformationTheory.linearGaussianKernel 0 s_l N_l

/-- Definitional unfolding of `linearGaussianKernel` as a function from `ℝ` to `Measure ℝ`. -/
theorem linearGaussianKernel_def (s_l : ℝ) (N_l : ℝ≥0) :
    (linearGaussianKernel s_l N_l : ℝ → Measure ℝ) = fun x ↦ gaussianReal (s_l * x) N_l := by
  funext x
  simp [linearGaussianKernel, PaperLib.InformationTheory.linearGaussianKernel_apply]

/-- Pointwise evaluation of `linearGaussianKernel`. -/
theorem linearGaussianKernel_apply (s_l : ℝ) (N_l : ℝ≥0) (x : ℝ) :
    linearGaussianKernel s_l N_l x = gaussianReal (s_l * x) N_l := by
  simp [linearGaussianKernel, PaperLib.InformationTheory.linearGaussianKernel_apply]

/-- `linearGaussianKernel s_l N_l` is a Markov kernel. -/
theorem instIsMarkovKernel_linearGaussianKernel (s_l : ℝ) (N_l : ℝ≥0) :
    IsMarkovKernel (linearGaussianKernel s_l N_l) :=
  inferInstance

/-- One-step effective information under the identity coarse-graining map coincides with the
channel mutual information $I(\mu_{\mathrm{do}}, K)$. -/
theorem effectiveInfoENNReal_one_id (K : Kernel ℝ ℝ) (μ_do : Measure ℝ) :
    effectiveInfoENNReal K 1 id μ_do = channelMutualInfo μ_do K := by
  rw [effectiveInfoENNReal_def, macroJointLaw_def, pow_one, Prod.map_id, Measure.map_id,
    channelMutualInfo_def]

private lemma channelMutualInfo_linearGaussianKernel_map_sub (μ : Measure ℝ)
    [IsProbabilityMeasure μ] (s_l : ℝ) (N_l : ℝ≥0) (m : ℝ) :
    channelMutualInfo μ (linearGaussianKernel s_l N_l) =
      channelMutualInfo (μ.map fun x ↦ x - m) (linearGaussianKernel s_l N_l) := by
  let K := linearGaussianKernel s_l N_l
  have : IsMarkovKernel K := instIsMarkovKernel_linearGaussianKernel s_l N_l
  let eX : ℝ ≃ᵐ ℝ :=
    { toEquiv :=
        { toFun := fun x ↦ x - m
          invFun := fun x ↦ x + m
          left_inv := fun x ↦ sub_add_cancel x m
          right_inv := fun x ↦ add_sub_cancel_right x m }
      measurable_toFun := measurable_id.sub_const m
      measurable_invFun := measurable_id.add_const m }
  let eY : ℝ ≃ᵐ ℝ :=
    { toEquiv :=
        { toFun := fun y ↦ y - s_l * m
          invFun := fun y ↦ y + s_l * m
          left_inv := fun y ↦ sub_add_cancel y (s_l * m)
          right_inv := fun y ↦ add_sub_cancel_right y (s_l * m) }
      measurable_toFun := measurable_id.sub_const (s_l * m)
      measurable_invFun := measurable_id.add_const (s_l * m) }
  have hcomp : (μ ⊗ₘ K).map (Prod.map eX eY) = (μ.map fun x ↦ x - m) ⊗ₘ K := by
    have : IsProbabilityMeasure (μ.map (eX : ℝ → ℝ)) :=
      (Measure.isProbabilityMeasure_map_iff eX.measurable.aemeasurable).mpr inferInstance
    refine Measure.ext_prod fun {s t} hs ht ↦ ?_
    rw [Measure.map_apply (eX.measurable.prodMap eY.measurable) (hs.prod ht),
      show Prod.map eX eY ⁻¹' (s ×ˢ t) = (eX ⁻¹' s) ×ˢ (eY ⁻¹' t) from rfl,
      Measure.compProd_apply_prod (eX.measurable hs) (eY.measurable ht),
      Measure.compProd_apply_prod hs ht]
    have hk : ∀ x : ℝ, K x (eY ⁻¹' t) = K (eX x) t := fun x ↦ by
      rw [← Measure.map_apply eY.measurable ht, linearGaussianKernel_apply,
        linearGaussianKernel_apply]
      change (gaussianReal (s_l * x) N_l).map (fun y ↦ y - s_l * m) t =
        gaussianReal (s_l * (x - m)) N_l t
      rw [gaussianReal_map_sub_const, mul_sub]
    simp_rw [hk]
    have hmeas : Measurable fun u : ℝ ↦ K u t := K.measurable_coe ht
    exact (setLIntegral_map hs hmeas eX.measurable).symm
  rw [channelMutualInfo_def, channelMutualInfo_def]
  change mutualInfo (μ ⊗ₘ K) = mutualInfo ((μ.map fun x ↦ x - m) ⊗ₘ K)
  rw [← hcomp]
  refine le_antisymm ?_ ?_
  · have hback :
        ((μ ⊗ₘ K).map (Prod.map eX eY)).map (Prod.map eX.symm eY.symm) = μ ⊗ₘ K := by
      rw [Measure.map_map (eX.symm.measurable.prodMap eY.symm.measurable)
        (eX.measurable.prodMap eY.measurable)]
      have hid : Prod.map (eX.symm : ℝ → ℝ) eY.symm ∘ Prod.map eX eY = id := by
        ext x <;> simp
      rw [hid, Measure.map_id]
    calc
      mutualInfo (μ ⊗ₘ K)
        = mutualInfo (((μ ⊗ₘ K).map (Prod.map eX eY)).map (Prod.map eX.symm eY.symm)) := by
            rw [hback]
      _ ≤ mutualInfo ((μ ⊗ₘ K).map (Prod.map eX eY)) :=
            mutualInfo_map_prodMap_le _ eX.symm.measurable eY.symm.measurable
  · exact mutualInfo_map_prodMap_le _ eX.measurable eY.measurable

end LinearGaussianKernel

/-! ### AWGN Channel Capacity Upper Bound -/

section AWGNUpperBound

/-- **AWGN channel capacity upper bound**: for any square-integrable input probability measure
$\mu_M$ on $\mathbb{R}$ with second moment $\int x^2\,d\mu_M = V_0 \ge 0$, gain $s_\ell \in
\mathbb{R}$, and noise variance $N_\ell > 0$, the channel mutual information across the linear
Gaussian channel $K_{s_\ell, N_\ell}$ is at most
$\frac{1}{2}\log(1 + s_\ell^2 V_0 / N_\ell)$ nats. -/
theorem channelMutualInfo_linearGaussianKernel_le {μ_M : Measure ℝ} [IsProbabilityMeasure μ_M]
    (hμ2 : MemLp id 2 μ_M) (s_l : ℝ) {V₀ N_l : ℝ} (hV₀ : 0 ≤ V₀) (hN : 0 < N_l)
    (hm2 : (∫ x : ℝ, x ^ 2 ∂μ_M) = V₀) :
    channelMutualInfo μ_M (linearGaussianKernel s_l N_l.toNNReal) ≤
      ENNReal.ofReal (2⁻¹ * Real.log (1 + s_l ^ 2 * V₀ / N_l)) :=
  InformationTheory.channelMutualInfo_linearGaussianKernel_le hμ2 s_l hV₀ hN hm2

/-- **AWGN channel capacity upper bound in bits**: for any square-integrable input probability
measure $\mu_M$ with second moment $V_0 \ge 0$ and noise variance $N_\ell > 0$, the one-step
effective information of `linearGaussianKernel s_l N_l.toNNReal` in bits is at most
`gaussianChannelBound s_l V₀ N_l`. -/
theorem effectiveInfoBits_linearGaussianKernel_le {μ_M : Measure ℝ} [IsProbabilityMeasure μ_M]
    (hμ2 : MemLp id 2 μ_M) (s_l : ℝ) {V₀ N_l : ℝ} (hV₀ : 0 ≤ V₀) (hN : 0 < N_l)
    (hm2 : (∫ x : ℝ, x ^ 2 ∂μ_M) = V₀) :
    effectiveInfoBits (linearGaussianKernel s_l N_l.toNNReal) 1 id μ_M ≤
      gaussianChannelBound s_l V₀ N_l := by
  have hlog_nonneg : 0 ≤ 2⁻¹ * Real.log (1 + s_l ^ 2 * V₀ / N_l) := by
    refine mul_nonneg (by norm_num) (Real.log_nonneg ?_)
    have : 0 ≤ s_l ^ 2 * V₀ / N_l := by positivity
    linarith
  have hle := channelMutualInfo_linearGaussianKernel_le hμ2 s_l hV₀ hN hm2
  have htoReal : (channelMutualInfo μ_M (linearGaussianKernel s_l N_l.toNNReal)).toReal ≤
      2⁻¹ * Real.log (1 + s_l ^ 2 * V₀ / N_l) :=
    ENNReal.toReal_le_of_le_ofReal hlog_nonneg hle
  rw [effectiveInfoBits_def, effectiveInfoNats_def, effectiveInfoENNReal_one_id,
    gaussianChannelBound_def, Real.logb, ← mul_div_assoc]
  exact div_le_div_of_nonneg_right htoReal (Real.log_nonneg (by norm_num))

/-- **General-mean AWGN channel capacity upper bound**: for any square-integrable input probability
measure $\mu_M$ on $\mathbb{R}$ with variance $\mathrm{Var}(\mu_M) \le V_0$ ($V_0 \ge 0$, without
assuming mean zero), gain $s_\ell \in \mathbb{R}$, and noise variance $N_\ell > 0$, the channel
mutual information across `linearGaussianKernel s_l N_l.toNNReal` is at most
$\frac{1}{2}\log(1 + s_\ell^2 V_0 / N_\ell)$ nats. -/
theorem channelMutualInfo_linearGaussianKernel_le_of_variance_le
    {μ_M : Measure ℝ} [IsProbabilityMeasure μ_M] (hμ2 : MemLp id 2 μ_M) (s_l : ℝ)
    {V₀ N_l : ℝ} (hV₀ : 0 ≤ V₀) (hN : 0 < N_l) (hvar : Var[id; μ_M] ≤ V₀) :
    channelMutualInfo μ_M (linearGaussianKernel s_l N_l.toNNReal) ≤
      ENNReal.ofReal (2⁻¹ * Real.log (1 + s_l ^ 2 * V₀ / N_l)) := by
  let m : ℝ := ∫ x : ℝ, x ∂μ_M
  let μ₀ : Measure ℝ := μ_M.map fun x ↦ x - m
  have : IsProbabilityMeasure μ₀ :=
    (Measure.isProbabilityMeasure_map_iff (by fun_prop)).mpr inferInstance
  have hμ₀_lp : MemLp id 2 μ₀ := by
    have hsub : MemLp (fun x : ℝ ↦ x - m) 2 μ_M := hμ2.sub (memLp_const m)
    exact (memLp_map_measure_iff aestronglyMeasurable_id (by fun_prop)).mpr hsub
  have hm2 : (∫ u : ℝ, u ^ 2 ∂μ₀) = Var[id; μ_M] := by
    rw [integral_map (by fun_prop) (by fun_prop)]
    exact (variance_eq_integral hμ2.aemeasurable).symm
  have hvar_nonneg : 0 ≤ Var[id; μ_M] := variance_nonneg id μ_M
  have hle_var := channelMutualInfo_linearGaussianKernel_le hμ₀_lp s_l hvar_nonneg hN hm2
  rw [← channelMutualInfo_linearGaussianKernel_map_sub μ_M s_l N_l.toNNReal m] at hle_var
  refine hle_var.trans (ENNReal.ofReal_le_ofReal ?_)
  have hpos : 0 < 1 + s_l ^ 2 * Var[id; μ_M] / N_l := by positivity
  have hV_pos : 0 < 1 + s_l ^ 2 * V₀ / N_l := by positivity
  refine mul_le_mul_of_nonneg_left ((Real.log_le_log_iff hpos hV_pos).mpr ?_) (by norm_num)
  have hdiv : s_l ^ 2 * Var[id; μ_M] / N_l ≤ s_l ^ 2 * V₀ / N_l :=
    div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hvar (sq_nonneg s_l)) hN.le
  linarith

/-- **General-mean AWGN channel capacity upper bound in bits**: for any square-integrable input
probability measure $\mu_M$ with variance at most $V_0 \ge 0$ (arbitrary mean) and noise variance
$N_\ell > 0$, the one-step effective information of `linearGaussianKernel s_l N_l.toNNReal` in bits
is at most `gaussianChannelBound s_l V₀ N_l`. -/
theorem effectiveInfoBits_linearGaussianKernel_le_of_variance_le
    {μ_M : Measure ℝ} [IsProbabilityMeasure μ_M] (hμ2 : MemLp id 2 μ_M) (s_l : ℝ)
    {V₀ N_l : ℝ} (hV₀ : 0 ≤ V₀) (hN : 0 < N_l) (hvar : Var[id; μ_M] ≤ V₀) :
    effectiveInfoBits (linearGaussianKernel s_l N_l.toNNReal) 1 id μ_M ≤
      gaussianChannelBound s_l V₀ N_l := by
  have hlog_nonneg : 0 ≤ 2⁻¹ * Real.log (1 + s_l ^ 2 * V₀ / N_l) := by
    refine mul_nonneg (by norm_num) (Real.log_nonneg ?_)
    have : 0 ≤ s_l ^ 2 * V₀ / N_l := by positivity
    linarith
  have hle := channelMutualInfo_linearGaussianKernel_le_of_variance_le hμ2 s_l hV₀ hN hvar
  have htoReal : (channelMutualInfo μ_M (linearGaussianKernel s_l N_l.toNNReal)).toReal ≤
      2⁻¹ * Real.log (1 + s_l ^ 2 * V₀ / N_l) :=
    ENNReal.toReal_le_of_le_ofReal hlog_nonneg hle
  rw [effectiveInfoBits_def, effectiveInfoNats_def, effectiveInfoENNReal_one_id,
    gaussianChannelBound_def, Real.logb, ← mul_div_assoc]
  exact div_le_div_of_nonneg_right htoReal (Real.log_nonneg (by norm_num))

end AWGNUpperBound

/-! ### Worst-Case Gaussian Additive Noise Lower Bound -/

section WorstCaseGaussianNoise

/-- **Worst-case Gaussian additive noise lower bound** (in nats): for any joint probability
measure $\rho$ on $\mathbb{R} \times \mathbb{R}$ whose first marginal is centered Gaussian
$\mathcal{N}(0, V_0)$ ($V_0 > 0$), whose second coordinate is square-integrable, and whose linear
residual $\eta = Y - s_\ell X$ is uncorrelated with $X$ and satisfies
$\mathbb{E}[\eta^2] \le N_\ell$ ($N_\ell > 0$), the mutual information $I(\rho)$ is at least
$\frac{1}{2}\log(1 + s_\ell^2 V_0 / N_\ell)$ nats. -/
theorem ofReal_gaussianChannel_le_mutualInfo {ρ : Measure (ℝ × ℝ)} [IsProbabilityMeasure ρ]
    {s_l V₀ N_l : ℝ} (hV₀ : 0 < V₀) (hN : 0 < N_l)
    (hfst : ρ.fst = gaussianReal 0 V₀.toNNReal) (hsnd : MemLp Prod.snd 2 ρ)
    (huncorr : (∫ p : ℝ × ℝ, p.1 * (p.2 - s_l * p.1) ∂ρ) = 0)
    (hnoise : (∫ p : ℝ × ℝ, (p.2 - s_l * p.1) ^ 2 ∂ρ) ≤ N_l) :
    ENNReal.ofReal (2⁻¹ * Real.log (1 + s_l ^ 2 * V₀ / N_l)) ≤ mutualInfo ρ :=
  InformationTheory.ofReal_gaussianChannel_le_mutualInfo hV₀ hN hfst hsnd huncorr hnoise

/-- **Worst-case Gaussian additive noise lower bound parameterized by residual variance**:
for any joint probability measure $\rho$ on $\mathbb{R} \times \mathbb{R}$ with centered Gaussian
first marginal $\mathcal{N}(0, V_0)$ ($V_0 > 0$), square-integrable second coordinate,
uncorrelated residual $\eta = Y - s_\ell X$, and strictly positive residual variance
$N_\ell = \mathbb{E}[\eta^2] > 0$, the mutual information $I(\rho)$ is at least
$\frac{1}{2}\log(1 + s_\ell^2 V_0 / N_\ell)$ nats. -/
theorem ofReal_gaussianChannel_le_mutualInfo_of_var {ρ : Measure (ℝ × ℝ)} [IsProbabilityMeasure ρ]
    {s_l V₀ : ℝ} (hV₀ : 0 < V₀) (hfst : ρ.fst = gaussianReal 0 V₀.toNNReal)
    (hsnd : MemLp Prod.snd 2 ρ) (huncorr : (∫ p : ℝ × ℝ, p.1 * (p.2 - s_l * p.1) ∂ρ) = 0)
    (hnoise_pos : 0 < ∫ p : ℝ × ℝ, (p.2 - s_l * p.1) ^ 2 ∂ρ) :
    let N_l := ∫ p : ℝ × ℝ, (p.2 - s_l * p.1) ^ 2 ∂ρ
    ENNReal.ofReal (2⁻¹ * Real.log (1 + s_l ^ 2 * V₀ / N_l)) ≤ mutualInfo ρ :=
  ofReal_gaussianChannel_le_mutualInfo hV₀ hnoise_pos hfst hsnd huncorr le_rfl

/-- **Worst-case Gaussian additive noise lower bound in bits**: under the hypotheses of
`ofReal_gaussianChannel_le_mutualInfo` together with `mutualInfo ρ ≠ ∞`, the mutual information
in bits is at least `gaussianChannelBound s_l V₀ N_l`. -/
theorem gaussianChannelBound_le_toReal_mutualInfo_div_log_two {ρ : Measure (ℝ × ℝ)}
    [IsProbabilityMeasure ρ] {s_l V₀ N_l : ℝ} (hV₀ : 0 < V₀) (hN : 0 < N_l)
    (hfst : ρ.fst = gaussianReal 0 V₀.toNNReal) (hsnd : MemLp Prod.snd 2 ρ)
    (huncorr : (∫ p : ℝ × ℝ, p.1 * (p.2 - s_l * p.1) ∂ρ) = 0)
    (hnoise : (∫ p : ℝ × ℝ, (p.2 - s_l * p.1) ^ 2 ∂ρ) ≤ N_l)
    (hfin : mutualInfo ρ ≠ ∞) :
    gaussianChannelBound s_l V₀ N_l ≤ (mutualInfo ρ).toReal / Real.log 2 := by
  have hle := ofReal_gaussianChannel_le_mutualInfo hV₀ hN hfst hsnd huncorr hnoise
  have htoReal : 2⁻¹ * Real.log (1 + s_l ^ 2 * V₀ / N_l) ≤ (mutualInfo ρ).toReal :=
    (ENNReal.ofReal_le_iff_le_toReal hfin).mp hle
  rw [gaussianChannelBound_def, Real.logb, ← mul_div_assoc]
  exact div_le_div_of_nonneg_right htoReal (Real.log_nonneg (by norm_num))

/-- **Worst-case Gaussian additive noise lower bound for one-step effective information**: for any
Markov kernel $K$ on $\mathbb{R}$ driven by a centered Gaussian intervention
$\mathcal{N}(0, V_0)$ ($V_0 > 0$) whose joint law $\rho = \mathcal{N}(0, V_0) \otimes_m K$ has
square-integrable output, uncorrelated residual $Y - s_\ell X$, residual second moment at most
$N_\ell > 0$, and finite effective information,
`effectiveInfoBits K 1 id (gaussianReal 0 V₀.toNNReal)` is at least
`gaussianChannelBound s_l V₀ N_l`. -/
theorem gaussianChannelBound_le_effectiveInfoBits_of_gaussian_input (K : Kernel ℝ ℝ)
    [IsMarkovKernel K] {s_l V₀ N_l : ℝ} (hV₀ : 0 < V₀) (hN : 0 < N_l)
    (hsnd : MemLp Prod.snd 2 (gaussianReal 0 V₀.toNNReal ⊗ₘ K))
    (huncorr :
      (∫ p : ℝ × ℝ, p.1 * (p.2 - s_l * p.1) ∂(gaussianReal 0 V₀.toNNReal ⊗ₘ K)) = 0)
    (hnoise :
      (∫ p : ℝ × ℝ, (p.2 - s_l * p.1) ^ 2 ∂(gaussianReal 0 V₀.toNNReal ⊗ₘ K)) ≤ N_l)
    (hfin : effectiveInfoENNReal K 1 id (gaussianReal 0 V₀.toNNReal) ≠ ∞) :
    gaussianChannelBound s_l V₀ N_l ≤
      effectiveInfoBits K 1 id (gaussianReal 0 V₀.toNNReal) := by
  rw [effectiveInfoENNReal_one_id, channelMutualInfo_def] at hfin
  rw [effectiveInfoBits_def, effectiveInfoNats_def, effectiveInfoENNReal_one_id,
    channelMutualInfo_def]
  exact gaussianChannelBound_le_toReal_mutualInfo_div_log_two hV₀ hN
    (Measure.fst_compProd (gaussianReal 0 V₀.toNNReal) K) hsnd huncorr hnoise hfin

/-- **Noise-averaged mesoscale EI lower bound (Equation 4) under Gaussian MaxEnt input**: for any
Markov kernel $K$ on $\mathbb{R}$ driven by a centered Gaussian intervention $\mathcal{N}(0, V_0)$
($V_0 > 0$) with linear response $s(\ell)$, micro-noise scale $\sigma \ne 0$, scale $\ell > 0$,
uncorrelated residual $Y - s(\ell) X$ of second moment at most `noiseVariance σ d l`, and finite
effective information, `mesoscaleEILowerBound (V₀ / σ ^ 2) d s l` lower-bounds
`effectiveInfoBits K 1 id (gaussianReal 0 V₀.toNNReal)`. -/
theorem mesoscaleEILowerBound_le_effectiveInfoBits_of_gaussian_input (K : Kernel ℝ ℝ)
    [IsMarkovKernel K] {σ V₀ d l : ℝ} (hσ : σ ≠ 0) (hV₀ : 0 < V₀) (hl : 0 < l) (s : ℝ → ℝ)
    (hsnd : MemLp Prod.snd 2 (gaussianReal 0 V₀.toNNReal ⊗ₘ K))
    (huncorr :
      (∫ p : ℝ × ℝ, p.1 * (p.2 - s l * p.1) ∂(gaussianReal 0 V₀.toNNReal ⊗ₘ K)) = 0)
    (hnoise :
      (∫ p : ℝ × ℝ, (p.2 - s l * p.1) ^ 2 ∂(gaussianReal 0 V₀.toNNReal ⊗ₘ K)) ≤
        noiseVariance σ d l)
    (hfin : effectiveInfoENNReal K 1 id (gaussianReal 0 V₀.toNNReal) ≠ ∞) :
    mesoscaleEILowerBound (V₀ / σ ^ 2) d s l ≤
      effectiveInfoBits K 1 id (gaussianReal 0 V₀.toNNReal) := by
  rw [← gaussianChannelBound_eq_mesoscaleEILowerBound hσ V₀ d s hl]
  exact gaussianChannelBound_le_effectiveInfoBits_of_gaussian_input K hV₀
    (noiseVariance_pos hσ d hl) hsnd huncorr hnoise hfin

/-- **Multi-block spatially extended Equation (3) lower bound for per-block effective
information**: for a spatially extended Markov kernel $K$ on `Fin numBlocks → ℝ`
(`0 < numBlocks`) driven by an i.i.d. centered Gaussian intervention
$\mu_{\mathrm{do}} = \bigotimes_{j=1}^{\mathrm{numBlocks}} \mathcal{N}(0, V_0)$ ($V_0 > 0$)
whose per-block joint marginals $\rho_j$ have square-integrable output, uncorrelated residual
$Y_j - s_\ell X_j$, residual second moment at most $N_\ell > 0$, and finite total effective
information, `perBlockEffectiveInfoBits numBlocks K 1 id μ_do` is at least
`gaussianChannelBound s_l V₀ N_l`. -/
theorem gaussianChannelBound_le_perBlockEffectiveInfoBits_of_gaussian_input
    {numBlocks : ℕ} (hN_pos : 0 < numBlocks)
    (K : Kernel (Fin numBlocks → ℝ) (Fin numBlocks → ℝ)) [IsMarkovKernel K]
    {s_l V₀ N_l : ℝ} (hV₀ : 0 < V₀) (hN : 0 < N_l) :
    let μ_do : Measure (Fin numBlocks → ℝ) :=
      Measure.pi fun _ ↦ gaussianReal 0 V₀.toNNReal
    (∀ j : Fin numBlocks,
      let ρ_j := (μ_do ⊗ₘ K).map (Prod.map (Function.eval j) (Function.eval j))
      MemLp Prod.snd 2 ρ_j ∧
        (∫ p : ℝ × ℝ, p.1 * (p.2 - s_l * p.1) ∂ρ_j) = 0 ∧
        (∫ p : ℝ × ℝ, (p.2 - s_l * p.1) ^ 2 ∂ρ_j) ≤ N_l) →
    effectiveInfoENNReal K 1 id μ_do ≠ ∞ →
    gaussianChannelBound s_l V₀ N_l ≤
      perBlockEffectiveInfoBits numBlocks K 1 id μ_do := by
  intro μ_do hblocks hfin
  set ρ : Measure ((Fin numBlocks → ℝ) × (Fin numBlocks → ℝ)) := μ_do ⊗ₘ K
  have hei_eq : effectiveInfoENNReal K 1 id μ_do = mutualInfo ρ := by
    rw [effectiveInfoENNReal_def, macroJointLaw_def, pow_one, Prod.map_id,
      Measure.map_id]
  rw [hei_eq] at hfin
  have hblock_le : ∀ j : Fin numBlocks,
      ENNReal.ofReal (2⁻¹ * Real.log (1 + s_l ^ 2 * V₀ / N_l)) ≤
        mutualInfo (ρ.map (Prod.map (Function.eval j) (Function.eval j))) := by
    intro j
    have hmeas_j : Measurable (Prod.map (Function.eval j : (Fin numBlocks → ℝ) → ℝ)
        (Function.eval j : (Fin numBlocks → ℝ) → ℝ)) :=
      (measurable_pi_apply j).prodMap (measurable_pi_apply j)
    have : IsProbabilityMeasure (ρ.map (Prod.map (Function.eval j) (Function.eval j))) :=
      (Measure.isProbabilityMeasure_map_iff hmeas_j.aemeasurable).mpr inferInstance
    have hfst_j : (ρ.map (Prod.map (Function.eval j) (Function.eval j))).fst =
        gaussianReal 0 V₀.toNNReal := by
      rw [Measure.fst, Measure.map_map measurable_fst hmeas_j]
      change Measure.map (Function.eval j ∘ Prod.fst) ρ = gaussianReal 0 V₀.toNNReal
      rw [← Measure.map_map (measurable_pi_apply j) measurable_fst, ← Measure.fst,
        Measure.fst_compProd]
      exact (measurePreserving_eval (fun _ : Fin numBlocks ↦ gaussianReal 0 V₀.toNNReal) j).map_eq
    obtain ⟨hsnd_j, huncorr_j, hnoise_j⟩ := hblocks j
    exact ofReal_gaussianChannel_le_mutualInfo hV₀ hN hfst_j hsnd_j huncorr_j hnoise_j
  have hsum_le :
      (numBlocks : ℝ≥0∞) * ENNReal.ofReal (2⁻¹ * Real.log (1 + s_l ^ 2 * V₀ / N_l)) ≤
        mutualInfo ρ := by
    calc
      (numBlocks : ℝ≥0∞) * ENNReal.ofReal (2⁻¹ * Real.log (1 + s_l ^ 2 * V₀ / N_l))
        = ∑ _j : Fin numBlocks, ENNReal.ofReal (2⁻¹ * Real.log (1 + s_l ^ 2 * V₀ / N_l)) := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      _ ≤ ∑ j : Fin numBlocks,
            mutualInfo (ρ.map (Prod.map (Function.eval j) (Function.eval j))) :=
          Finset.sum_le_sum fun j _ ↦ hblock_le j
      _ ≤ mutualInfo ρ :=
          sum_mutualInfo_eval_le_of_fst_eq_pi
            (fun _ : Fin numBlocks ↦ gaussianReal 0 V₀.toNNReal) ρ
            (Measure.fst_compProd μ_do K)
  have hlog_nonneg : 0 ≤ 2⁻¹ * Real.log (1 + s_l ^ 2 * V₀ / N_l) := by
    refine mul_nonneg (by norm_num) (Real.log_nonneg ?_)
    have : 0 ≤ s_l ^ 2 * V₀ / N_l := by positivity
    linarith
  have hmul_le :
      (numBlocks : ℝ) * (2⁻¹ * Real.log (1 + s_l ^ 2 * V₀ / N_l)) ≤
        (mutualInfo ρ).toReal := by
    rw [← ENNReal.ofReal_natCast numBlocks,
      ← ENNReal.ofReal_mul (Nat.cast_nonneg numBlocks)] at hsum_le
    exact (ENNReal.ofReal_le_iff_le_toReal hfin).mp hsum_le
  have hnum_pos : (0 : ℝ) < numBlocks := Nat.cast_pos.mpr hN_pos
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  rw [perBlockEffectiveInfoBits_def, effectiveInfoBits_def, effectiveInfoNats_def, hei_eq,
    gaussianChannelBound_def, Real.logb, ← mul_div_assoc]
  rw [le_div_iff₀ hnum_pos, div_mul_eq_mul_div]
  exact div_le_div_of_nonneg_right (by linarith) hlog2_pos.le

/-- **Multi-block spatially extended Equation (4) lower bound for per-block effective
information**: under the hypotheses of
`gaussianChannelBound_le_perBlockEffectiveInfoBits_of_gaussian_input` with block-averaged noise
variance $N_\ell = \mathrm{noiseVariance}\,\sigma\,d\,\ell$ ($\sigma \ne 0$, $\ell > 0$),
`mesoscaleEILowerBound (V₀ / σ ^ 2) d s l` lower-bounds
`perBlockEffectiveInfoBits numBlocks K 1 id μ_do`. -/
theorem mesoscaleEILowerBound_le_perBlockEffectiveInfoBits_of_gaussian_input
    {numBlocks : ℕ} (hN_pos : 0 < numBlocks)
    (K : Kernel (Fin numBlocks → ℝ) (Fin numBlocks → ℝ)) [IsMarkovKernel K]
    {σ V₀ d l : ℝ} (hσ : σ ≠ 0) (hV₀ : 0 < V₀) (hl : 0 < l) (s : ℝ → ℝ) :
    let μ_do : Measure (Fin numBlocks → ℝ) :=
      Measure.pi fun _ ↦ gaussianReal 0 V₀.toNNReal
    (∀ j : Fin numBlocks,
      let ρ_j := (μ_do ⊗ₘ K).map (Prod.map (Function.eval j) (Function.eval j))
      MemLp Prod.snd 2 ρ_j ∧
        (∫ p : ℝ × ℝ, p.1 * (p.2 - s l * p.1) ∂ρ_j) = 0 ∧
        (∫ p : ℝ × ℝ, (p.2 - s l * p.1) ^ 2 ∂ρ_j) ≤ noiseVariance σ d l) →
    effectiveInfoENNReal K 1 id μ_do ≠ ∞ →
    mesoscaleEILowerBound (V₀ / σ ^ 2) d s l ≤
      perBlockEffectiveInfoBits numBlocks K 1 id μ_do := by
  intro μ_do hblocks hfin
  rw [← gaussianChannelBound_eq_mesoscaleEILowerBound hσ V₀ d s hl]
  exact gaussianChannelBound_le_perBlockEffectiveInfoBits_of_gaussian_input hN_pos K hV₀
    (noiseVariance_pos hσ d hl) hblocks hfin

end WorstCaseGaussianNoise

/-! ### Exact Linear Gaussian Effective Information Identity -/

section ExactLinearGaussianEI

/-- **Exact linear Gaussian effective information identity** (in nats): for $V_0 > 0$ and
$N_\ell > 0$, the one-step effective information of the linear Gaussian transition kernel
`linearGaussianKernel s_l N_l.toNNReal` under the centered Gaussian intervention
$\mathcal{N}(0, V_0)$ equals $\frac{1}{2}\log(1 + s_\ell^2 V_0 / N_\ell)$ nats. -/
theorem effectiveInfoENNReal_linearGaussianKernel_gaussianReal {s_l V₀ N_l : ℝ}
    (hV₀ : 0 < V₀) (hN : 0 < N_l) :
    effectiveInfoENNReal (linearGaussianKernel s_l N_l.toNNReal) 1 id
        (gaussianReal 0 V₀.toNNReal) =
      ENNReal.ofReal (2⁻¹ * Real.log (1 + s_l ^ 2 * V₀ / N_l)) := by
  rw [effectiveInfoENNReal_one_id]
  exact InformationTheory.mutualInfo_linearGaussianKernel_gaussianReal hV₀ hN

/-- **Exact linear Gaussian effective information identity** (in bits): for $V_0 > 0$ and
$N_\ell > 0$, the one-step effective information of `linearGaussianKernel s_l N_l.toNNReal`
under the centered Gaussian intervention $\mathcal{N}(0, V_0)$ equals
`gaussianChannelBound s_l V₀ N_l`. -/
theorem effectiveInfoBits_linearGaussianKernel_gaussianReal {s_l V₀ N_l : ℝ}
    (hV₀ : 0 < V₀) (hN : 0 < N_l) :
    effectiveInfoBits (linearGaussianKernel s_l N_l.toNNReal) 1 id
        (gaussianReal 0 V₀.toNNReal) =
      gaussianChannelBound s_l V₀ N_l := by
  have hlog_nonneg : 0 ≤ 2⁻¹ * Real.log (1 + s_l ^ 2 * V₀ / N_l) := by
    refine mul_nonneg (by norm_num) (Real.log_nonneg ?_)
    have : 0 ≤ s_l ^ 2 * V₀ / N_l := by positivity
    linarith
  rw [effectiveInfoBits_def, effectiveInfoNats_def,
    effectiveInfoENNReal_linearGaussianKernel_gaussianReal hV₀ hN,
    ENNReal.toReal_ofReal hlog_nonneg, gaussianChannelBound_def, Real.logb]
  ring

/-- **Noise-averaged mesoscale linear Gaussian EI identity**: substituting the block-averaged
noise variance $N_\ell = \sigma^2 \ell^{-d}$ ($\sigma \ne 0$, $\ell > 0$) into the linear
Gaussian channel under a centered Gaussian intervention $\mathcal{N}(0, V_0)$ ($V_0 > 0$) yields
`mesoscaleEILowerBound (V₀ / σ ^ 2) d s l`. -/
theorem effectiveInfoBits_linearGaussianKernel_noiseVariance {σ V₀ d : ℝ}
    (hσ : σ ≠ 0) (hV₀ : 0 < V₀) (s : ℝ → ℝ) {l : ℝ} (hl : 0 < l) :
    effectiveInfoBits (linearGaussianKernel (s l) (noiseVariance σ d l).toNNReal) 1 id
        (gaussianReal 0 V₀.toNNReal) =
      mesoscaleEILowerBound (V₀ / σ ^ 2) d s l := by
  rw [effectiveInfoBits_linearGaussianKernel_gaussianReal hV₀ (noiseVariance_pos hσ d hl),
    gaussianChannelBound_eq_mesoscaleEILowerBound hσ V₀ d s hl]

/-- **Exact linear Gaussian effective information identity for arbitrary mean** (in nats):
for any mean $m \in \mathbb{R}$, $V_0 > 0$, and $N_\ell > 0$, the one-step effective information of
`linearGaussianKernel s_l N_l.toNNReal` under the Gaussian intervention $\mathcal{N}(m, V_0)$
equals $\frac{1}{2}\log(1 + s_\ell^2 V_0 / N_\ell)$ nats. -/
theorem effectiveInfoENNReal_linearGaussianKernel_gaussianReal_of_mean
    (m : ℝ) {s_l V₀ N_l : ℝ} (hV₀ : 0 < V₀) (hN : 0 < N_l) :
    effectiveInfoENNReal (linearGaussianKernel s_l N_l.toNNReal) 1 id
        (gaussianReal m V₀.toNNReal) =
      ENNReal.ofReal (2⁻¹ * Real.log (1 + s_l ^ 2 * V₀ / N_l)) := by
  rw [effectiveInfoENNReal_one_id,
    channelMutualInfo_linearGaussianKernel_map_sub (gaussianReal m V₀.toNNReal) s_l N_l.toNNReal m,
    gaussianReal_map_sub_const, sub_self, ← effectiveInfoENNReal_one_id]
  exact effectiveInfoENNReal_linearGaussianKernel_gaussianReal hV₀ hN

/-- **Exact linear Gaussian effective information identity for arbitrary mean** (in bits):
for any mean $m \in \mathbb{R}$, $V_0 > 0$, and $N_\ell > 0$, the one-step effective information of
`linearGaussianKernel s_l N_l.toNNReal` under $\mathcal{N}(m, V_0)$ equals
`gaussianChannelBound s_l V₀ N_l`. -/
theorem effectiveInfoBits_linearGaussianKernel_gaussianReal_of_mean
    (m : ℝ) {s_l V₀ N_l : ℝ} (hV₀ : 0 < V₀) (hN : 0 < N_l) :
    effectiveInfoBits (linearGaussianKernel s_l N_l.toNNReal) 1 id
        (gaussianReal m V₀.toNNReal) =
      gaussianChannelBound s_l V₀ N_l := by
  have hlog_nonneg : 0 ≤ 2⁻¹ * Real.log (1 + s_l ^ 2 * V₀ / N_l) := by
    refine mul_nonneg (by norm_num) (Real.log_nonneg ?_)
    have : 0 ≤ s_l ^ 2 * V₀ / N_l := by positivity
    linarith
  rw [effectiveInfoBits_def, effectiveInfoNats_def,
    effectiveInfoENNReal_linearGaussianKernel_gaussianReal_of_mean m hV₀ hN,
    ENNReal.toReal_ofReal hlog_nonneg, gaussianChannelBound_def, Real.logb]
  ring

private lemma memLp_snd_compProd_linearGaussianKernel {s_l V₀ N_l : ℝ} (hN : 0 < N_l) :
    MemLp Prod.snd 2
      (gaussianReal 0 V₀.toNNReal ⊗ₘ linearGaussianKernel s_l N_l.toNNReal) := by
  set μ : Measure ℝ := gaussianReal 0 V₀.toNNReal
  set K : Kernel ℝ ℝ := linearGaussianKernel s_l N_l.toNNReal
  have : IsMarkovKernel K := instIsMarkovKernel_linearGaussianKernel s_l N_l.toNNReal
  refine (memLp_two_iff_integrable_sq measurable_snd.aestronglyMeasurable).mpr ?_
  refine ⟨(measurable_snd.pow_const 2).aestronglyMeasurable, ?_⟩
  rw [HasFiniteIntegral]
  have heq : (fun p : ℝ × ℝ ↦ ‖p.2 ^ 2‖ₑ) = fun p ↦ ENNReal.ofReal (p.2 ^ 2) := by
    funext p
    rw [Real.eNorm_eq_ofReal (sq_nonneg _)]
  have hmeas_sq : Measurable fun p : ℝ × ℝ ↦ ENNReal.ofReal (p.2 ^ 2) :=
    ENNReal.measurable_ofReal.comp (measurable_snd.pow_const 2)
  rw [heq, Measure.lintegral_compProd hmeas_sq]
  have hinner : ∀ x : ℝ,
      (∫⁻ y : ℝ, ENNReal.ofReal (y ^ 2) ∂K x) =
        ENNReal.ofReal (N_l + (s_l * x) ^ 2) := fun x ↦ by
    have hm2 : (∫ y : ℝ, y ^ 2 ∂gaussianReal (s_l * x) N_l.toNNReal) =
        N_l + (s_l * x) ^ 2 := by
      have h := integral_sub_sq_eq_variance_add_sq
        (P := gaussianReal (s_l * x) N_l.toNNReal) (memLp_id_gaussianReal 2) 0
      simp only [sub_zero, variance_id_gaussianReal, integral_id_gaussianReal,
        Real.coe_toNNReal N_l hN.le] at h
      exact h
    rw [linearGaussianKernel_apply, ← hm2]
    exact (ofReal_integral_eq_lintegral_ofReal (memLp_id_gaussianReal 2).integrable_sq
      (Filter.Eventually.of_forall fun _ ↦ sq_nonneg _)).symm
  simp_rw [hinner]
  have hint_outer : Integrable (fun x : ℝ ↦ N_l + (s_l * x) ^ 2) μ := by
    have hfun : (fun x : ℝ ↦ N_l + (s_l * x) ^ 2) = fun x ↦ N_l + s_l ^ 2 * x ^ 2 := by
      funext x; ring
    rw [hfun]
    exact (integrable_const N_l).add ((memLp_id_gaussianReal 2).integrable_sq.const_mul _)
  rw [← ofReal_integral_eq_lintegral_ofReal hint_outer
    (Filter.Eventually.of_forall fun _ ↦ by positivity)]
  exact ENNReal.ofReal_lt_top

private lemma linearGaussianKernel_gaussian_input_hyps {s_l V₀ N_l : ℝ} (hN : 0 < N_l) :
    let K := linearGaussianKernel s_l N_l.toNNReal
    let ρ := gaussianReal 0 V₀.toNNReal ⊗ₘ K
    MemLp Prod.snd 2 ρ ∧
      (∫ p : ℝ × ℝ, p.1 * (p.2 - s_l * p.1) ∂ρ) = 0 ∧
      (∫ p : ℝ × ℝ, (p.2 - s_l * p.1) ^ 2 ∂ρ) ≤ N_l := by
  set K := linearGaussianKernel s_l N_l.toNNReal
  set ρ := gaussianReal 0 V₀.toNNReal ⊗ₘ K
  have : IsMarkovKernel K := instIsMarkovKernel_linearGaussianKernel s_l N_l.toNNReal
  have hsnd : MemLp Prod.snd 2 ρ := memLp_snd_compProd_linearGaussianKernel hN
  have hfst_lp : MemLp Prod.fst 2 ρ := by
    have hid : MemLp id 2 (ρ.map Prod.fst) := by
      rw [← Measure.fst, Measure.fst_compProd]
      exact memLp_id_gaussianReal 2
    exact (memLp_map_measure_iff hid.aestronglyMeasurable measurable_fst.aemeasurable).mp hid
  have hnoise_lp : MemLp (fun p : ℝ × ℝ ↦ p.2 - s_l * p.1) 2 ρ :=
    hsnd.sub (hfst_lp.const_mul s_l)
  have hcross_int : Integrable (fun p : ℝ × ℝ ↦ p.1 * (p.2 - s_l * p.1)) ρ :=
    hfst_lp.integrable_mul hnoise_lp
  have hnoise_sq : Integrable (fun p : ℝ × ℝ ↦ (p.2 - s_l * p.1) ^ 2) ρ :=
    hnoise_lp.integrable_sq
  have huncorr : (∫ p : ℝ × ℝ, p.1 * (p.2 - s_l * p.1) ∂ρ) = 0 := by
    rw [Measure.integral_compProd hcross_int]
    have hzero : ∀ x : ℝ, (∫ y : ℝ, x * (y - s_l * x) ∂K x) = 0 := fun x ↦ by
      have hid_int : Integrable (fun y : ℝ ↦ y) (gaussianReal (s_l * x) N_l.toNNReal) :=
        (memLp_id_gaussianReal 2).integrable one_le_two
      rw [linearGaussianKernel_apply, integral_const_mul,
        integral_sub hid_int (integrable_const _),
        integral_id_gaussianReal, integral_const, probReal_univ, smul_eq_mul, one_mul,
        sub_self, mul_zero]
    simp_rw [hzero]
    exact integral_zero _ _
  have hnoise : (∫ p : ℝ × ℝ, (p.2 - s_l * p.1) ^ 2 ∂ρ) ≤ N_l := by
    rw [Measure.integral_compProd hnoise_sq]
    have hvar : ∀ x : ℝ, (∫ y : ℝ, (y - s_l * x) ^ 2 ∂K x) = N_l := fun x ↦ by
      rw [linearGaussianKernel_apply]
      have h := integral_sub_sq_eq_variance_add_sq
        (P := gaussianReal (s_l * x) N_l.toNNReal) (memLp_id_gaussianReal 2) (s_l * x)
      simp only [variance_id_gaussianReal, integral_id_gaussianReal, sub_self,
        zero_pow two_ne_zero, add_zero, Real.coe_toNNReal N_l hN.le] at h
      exact h
    simp_rw [hvar]
    rw [integral_const, probReal_univ, smul_eq_mul, one_mul]
  exact ⟨hsnd, huncorr, hnoise⟩

/-- **Single-block joint non-vacuity witness**: unconditionally exhibits concrete non-degenerate
parameters `(σ, V₀, d, l, s)` and the linear Gaussian kernel `K` satisfying all hypotheses of
`mesoscaleEILowerBound_le_effectiveInfoBits_of_gaussian_input` with strictly positive effective
information. -/
theorem exists_effectiveInfoBits_gaussian_input_witness :
    ∃ (σ V₀ d l : ℝ) (s : ℝ → ℝ) (K : Kernel ℝ ℝ),
      IsMarkovKernel K ∧
      σ ≠ 0 ∧ 0 < V₀ ∧ 0 < l ∧
      MemLp Prod.snd 2 (gaussianReal 0 V₀.toNNReal ⊗ₘ K) ∧
      (∫ p : ℝ × ℝ, p.1 * (p.2 - s l * p.1) ∂(gaussianReal 0 V₀.toNNReal ⊗ₘ K)) = 0 ∧
      (∫ p : ℝ × ℝ, (p.2 - s l * p.1) ^ 2 ∂(gaussianReal 0 V₀.toNNReal ⊗ₘ K)) ≤
        noiseVariance σ d l ∧
      effectiveInfoENNReal K 1 id (gaussianReal 0 V₀.toNNReal) ≠ ∞ ∧
      0 < mesoscaleEILowerBound (V₀ / σ ^ 2) d s l ∧
      0 < effectiveInfoBits K 1 id (gaussianReal 0 V₀.toNNReal) := by
  let s : ℝ → ℝ := fun _ ↦ 2⁻¹
  let K : Kernel ℝ ℝ := linearGaussianKernel (s 2) (noiseVariance 1 1 2).toNNReal
  have hσ : (1 : ℝ) ≠ 0 := one_ne_zero
  have hV₀ : (0 : ℝ) < 1 := zero_lt_one
  have hl : (0 : ℝ) < 2 := two_pos
  have hN : 0 < noiseVariance 1 1 2 := noiseVariance_pos hσ 1 hl
  obtain ⟨hsnd, huncorr, hnoise⟩ :=
    linearGaussianKernel_gaussian_input_hyps (s_l := s 2) (V₀ := 1) hN
  have hfin : effectiveInfoENNReal K 1 id (gaussianReal 0 (1 : ℝ).toNNReal) ≠ ∞ := by
    rw [effectiveInfoENNReal_linearGaussianKernel_gaussianReal hV₀ hN]
    exact ENNReal.ofReal_ne_top
  have hei_eq : effectiveInfoBits K 1 id (gaussianReal 0 (1 : ℝ).toNNReal) =
      mesoscaleEILowerBound (1 / 1 ^ 2) 1 s 2 :=
    effectiveInfoBits_linearGaussianKernel_noiseVariance hσ hV₀ s hl
  have hpos_lb : 0 < mesoscaleEILowerBound (1 / 1 ^ 2) 1 s 2 := by
    rw [← gaussianChannelBound_eq_mesoscaleEILowerBound hσ 1 1 s hl, gaussianChannelBound_def]
    have hgt1 : 1 < 1 + s 2 ^ 2 * 1 / noiseVariance 1 1 2 := by
      have : 0 < s 2 ^ 2 * 1 / noiseVariance 1 1 2 := by
        have hs2 : s 2 ≠ 0 := by simp [s]
        positivity
      linarith
    exact mul_pos (by norm_num) (Real.logb_pos (by norm_num) hgt1)
  exact ⟨1, 1, 1, 2, s, K, instIsMarkovKernel_linearGaussianKernel _ _,
    hσ, hV₀, hl, hsnd, huncorr, hnoise, hfin, hpos_lb, hei_eq.symm ▸ hpos_lb⟩

end ExactLinearGaussianEI

/-! ### Continuous MaxEnt Characterization of the Gaussian Intervention -/

section ContinuousMaxEnt

/-- **Continuous Gaussian maximum-entropy inequality**: among all square-integrable probability
measures $P$ on $\mathbb{R}$ with variance at most $V_0 > 0$, the centered Gaussian
$\mathcal{N}(0, V_0)$ maximizes Lebesgue differential entropy. -/
theorem diffEntropy_le_gaussianReal_of_variance_le {P : Measure ℝ} [IsProbabilityMeasure P]
    (hP2 : MemLp id 2 P) {V₀ : ℝ} (hV₀ : 0 < V₀) (hvar : Var[id; P] ≤ V₀) :
    diffEntropy P ≤ diffEntropy (gaussianReal 0 V₀.toNNReal) := by
  rw [diffEntropy_gaussianReal 0 (Real.toNNReal_pos.mpr hV₀).ne', Real.coe_toNNReal V₀ hV₀.le]
  exact diffEntropy_le_of_variance_le hP2 hV₀ hvar

/-- **Unique zero-mean continuous MaxEnt intervention**: a square-integrable probability measure
$P$ on $\mathbb{R}$ with mean $0$ and variance at most $V_0 > 0$ achieves the maximal
differential entropy $h(\mathcal{N}(0, V_0))$ if and only if $P = \mathcal{N}(0, V_0)$. -/
theorem diffEntropy_eq_gaussianReal_iff_of_mean_zero {P : Measure ℝ} [IsProbabilityMeasure P]
    (hP2 : MemLp id 2 P) {V₀ : ℝ} (hV₀ : 0 < V₀) (hmean : ∫ x : ℝ, x ∂P = 0)
    (hvar : Var[id; P] ≤ V₀) :
    diffEntropy P = diffEntropy (gaussianReal 0 V₀.toNNReal) ↔
      P = gaussianReal 0 V₀.toNNReal := by
  rw [diffEntropy_gaussianReal 0 (Real.toNNReal_pos.mpr hV₀).ne', Real.coe_toNNReal V₀ hV₀.le,
    diffEntropy_eq_iff_gaussianReal hP2 hV₀ hvar, hmean]

/-- **Unique general-mean continuous MaxEnt intervention**: a square-integrable probability
measure $P$ on $\mathbb{R}$ with mean $m \in \mathbb{R}$ and variance at most $V_0 > 0$ achieves
the maximal differential entropy $h(\mathcal{N}(m, V_0))$ if and only if
$P = \mathcal{N}(m, V_0)$. -/
theorem diffEntropy_eq_gaussianReal_iff_of_mean_eq {P : Measure ℝ} [IsProbabilityMeasure P]
    (hP2 : MemLp id 2 P) (m : ℝ) {V₀ : ℝ} (hV₀ : 0 < V₀) (hmean : ∫ x : ℝ, x ∂P = m)
    (hvar : Var[id; P] ≤ V₀) :
    diffEntropy P = diffEntropy (gaussianReal m V₀.toNNReal) ↔
      P = gaussianReal m V₀.toNNReal := by
  rw [diffEntropy_gaussianReal m (Real.toNNReal_pos.mpr hV₀).ne', Real.coe_toNNReal V₀ hV₀.le,
    diffEntropy_eq_iff_gaussianReal hP2 hV₀ hvar, hmean]

/-- Canonical i.i.d. Gaussian block MaxEnt intervention on a $d$-dimensional block of linear size
$\ell$ (`LatticeBlock d l → ℝ`) with site mean $m \in \mathbb{R}$ and site variance
$\sigma_0 \in \mathbb{R}_{\ge 0}$, defined as the product measure
$\bigotimes_{i \in \mathrm{LatticeBlock}\,d\,\ell} \mathcal{N}(m, \sigma_0)$. -/
def gaussianBlockMeasure (d l : ℕ) (m : ℝ) (σ₀ : ℝ≥0) : Measure (LatticeBlock d l → ℝ) :=
  Measure.pi fun _ : LatticeBlock d l ↦ gaussianReal m σ₀

/-- Definitional unfolding of `gaussianBlockMeasure`. -/
theorem gaussianBlockMeasure_def (d l : ℕ) (m : ℝ) (σ₀ : ℝ≥0) :
    gaussianBlockMeasure d l m σ₀ =
      Measure.pi fun _ : LatticeBlock d l ↦ gaussianReal m σ₀ := by
  rfl

/-- `gaussianBlockMeasure d l m σ₀` is a probability measure. -/
instance instIsProbabilityMeasure_gaussianBlockMeasure (d l : ℕ) (m : ℝ) (σ₀ : ℝ≥0) :
    IsProbabilityMeasure (gaussianBlockMeasure d l m σ₀) := by
  rw [gaussianBlockMeasure_def]
  infer_instance

private lemma memLp_coord_gaussianBlockMeasure (d l : ℕ) (m : ℝ) (σ₀ : ℝ≥0)
    (i : LatticeBlock d l) :
    MemLp (fun ω : LatticeBlock d l → ℝ ↦ ω i) 2 (gaussianBlockMeasure d l m σ₀) := by
  have hid : MemLp id 2 ((gaussianBlockMeasure d l m σ₀).map (Function.eval i)) := by
    rw [gaussianBlockMeasure_def,
      (measurePreserving_eval (fun _ : LatticeBlock d l ↦ gaussianReal m σ₀) i).map_eq]
    exact memLp_id_gaussianReal 2
  exact (memLp_map_measure_iff hid.aestronglyMeasurable
    (measurable_pi_apply i).aemeasurable).mp hid

private lemma integral_coord_gaussianBlockMeasure (d l : ℕ) (m : ℝ) (σ₀ : ℝ≥0)
    (i : LatticeBlock d l) :
    ∫ ω : LatticeBlock d l → ℝ, ω i ∂gaussianBlockMeasure d l m σ₀ = m := by
  have hmap : (∫ x : ℝ, x ∂((gaussianBlockMeasure d l m σ₀).map (Function.eval i))) =
      ∫ ω : LatticeBlock d l → ℝ, ω i ∂gaussianBlockMeasure d l m σ₀ :=
    integral_map (measurable_pi_apply i).aemeasurable (by fun_prop)
  rw [← hmap, gaussianBlockMeasure_def,
    (measurePreserving_eval (fun _ : LatticeBlock d l ↦ gaussianReal m σ₀) i).map_eq,
    integral_id_gaussianReal]

private lemma variance_coord_gaussianBlockMeasure (d l : ℕ) (m : ℝ) (σ₀ : ℝ≥0)
    (i : LatticeBlock d l) :
    variance (fun ω : LatticeBlock d l → ℝ ↦ ω i) (gaussianBlockMeasure d l m σ₀) =
      (σ₀ : ℝ) := by
  have h2 := memLp_coord_gaussianBlockMeasure d l m σ₀ i
  rw [variance_eq_integral h2.aemeasurable, integral_coord_gaussianBlockMeasure]
  have hmap : (∫ x : ℝ, (x - m) ^ 2 ∂((gaussianBlockMeasure d l m σ₀).map (Function.eval i))) =
      ∫ ω : LatticeBlock d l → ℝ, (ω i - m) ^ 2 ∂gaussianBlockMeasure d l m σ₀ :=
    integral_map (measurable_pi_apply i).aemeasurable (by fun_prop)
  rw [← hmap, gaussianBlockMeasure_def,
    (measurePreserving_eval (fun _ : LatticeBlock d l ↦ gaussianReal m σ₀) i).map_eq]
  have h := integral_sub_sq_eq_variance_add_sq
    (P := gaussianReal m σ₀) (memLp_id_gaussianReal 2) m
  simp only [variance_id_gaussianReal, integral_id_gaussianReal, sub_self,
    zero_pow two_ne_zero, add_zero] at h
  exact h

/-- **Mean preservation under the continuous i.i.d. Gaussian block MaxEnt measure (Assumption A1)**:
for $\ell > 0$, the block-average random variable under `gaussianBlockMeasure d l m σ₀` has
expected value equal to the target mean $m$. -/
theorem integral_blockAvgRV_gaussianBlockMeasure (d : ℕ) {l : ℕ} (hl : 0 < l)
    (m : ℝ) (σ₀ : ℝ≥0) :
    ∫ ω, blockAvgRV (fun (i : LatticeBlock d l) (ω : LatticeBlock d l → ℝ) ↦ ω i) ω
      ∂gaussianBlockMeasure d l m σ₀ = m :=
  integral_blockAvgRV_eq_target hl
    (fun i ↦ (memLp_coord_gaussianBlockMeasure d l m σ₀ i).integrable one_le_two)
    (fun i ↦ integral_coord_gaussianBlockMeasure d l m σ₀ i)

/-- **Block-average variance under the continuous i.i.d. Gaussian block MaxEnt measure
(Assumption A3)**: for $\ell > 0$, the block-average random variable under
`gaussianBlockMeasure d l m σ₀` has exact variance $\sigma_0 / \ell^d$. -/
theorem variance_blockAvgRV_gaussianBlockMeasure (d : ℕ) {l : ℕ} (hl : 0 < l)
    (m : ℝ) (σ₀ : ℝ≥0) :
    variance (blockAvgRV (fun (i : LatticeBlock d l) (ω : LatticeBlock d l → ℝ) ↦ ω i))
      (gaussianBlockMeasure d l m σ₀) = (σ₀ : ℝ) / (l : ℝ) ^ d := by
  have hindep : Pairwise fun i j : LatticeBlock d l ↦
      (fun ω : LatticeBlock d l → ℝ ↦ ω i) ⟂ᵢ[gaussianBlockMeasure d l m σ₀]
        (fun ω : LatticeBlock d l → ℝ ↦ ω j) := fun i j hij ↦ by
    rw [gaussianBlockMeasure_def]
    exact (iIndepFun_pi (μ := fun _ : LatticeBlock d l ↦ gaussianReal m σ₀)
      (X := fun _ ↦ (id : ℝ → ℝ)) fun _ ↦ measurable_id.aemeasurable).indepFun hij
  have hsq : Real.sqrt (σ₀ : ℝ) ^ 2 = (σ₀ : ℝ) := Real.sq_sqrt σ₀.coe_nonneg
  exact (variance_blockAvgRV_eq_div hl (memLp_coord_gaussianBlockMeasure d l m σ₀) hindep
    (fun i ↦ (variance_coord_gaussianBlockMeasure d l m σ₀ i).trans hsq.symm)).trans
    (by rw [hsq])

end ContinuousMaxEnt

/-! ### Multi-Block Spatially Extended Product Linear Gaussian Kernel -/

section ProductLinearGaussianKernel

/-- Spatially extended multi-block product linear Gaussian Markov kernel on
`Fin numBlocks → ℝ`, applying `x ↦ s_l • x + η` where the noise vector `η` has i.i.d. centered
Gaussian coordinates $\mathcal{N}(0, N_\ell)$. -/
def productLinearGaussianKernel (numBlocks : ℕ) (s_l : ℝ) (N_l : ℝ≥0) :
    Kernel (Fin numBlocks → ℝ) (Fin numBlocks → ℝ) :=
  (Kernel.id ×ₖ Kernel.const (Fin numBlocks → ℝ) (Measure.pi fun _ ↦ gaussianReal 0 N_l)).map
    fun p j ↦ s_l * p.1 j + p.2 j

/-- Definitional unfolding of `productLinearGaussianKernel`. -/
theorem productLinearGaussianKernel_def (numBlocks : ℕ) (s_l : ℝ) (N_l : ℝ≥0) :
    productLinearGaussianKernel numBlocks s_l N_l =
      (Kernel.id ×ₖ Kernel.const (Fin numBlocks → ℝ)
        (Measure.pi fun _ ↦ gaussianReal 0 N_l)).map
        fun p j ↦ s_l * p.1 j + p.2 j := by
  rfl

/-- `productLinearGaussianKernel numBlocks s_l N_l` is a Markov kernel. -/
instance instIsMarkovKernel_productLinearGaussianKernel (numBlocks : ℕ) (s_l : ℝ)
    (N_l : ℝ≥0) :
    IsMarkovKernel (productLinearGaussianKernel numBlocks s_l N_l) := by
  rw [productLinearGaussianKernel_def]
  refine Kernel.IsMarkovKernel.map _ ?_
  exact Measurable.of_eval fun j ↦
    (measurable_const.mul ((measurable_pi_apply j).comp measurable_fst)).add
      ((measurable_pi_apply j).comp measurable_snd)

/-- Pointwise evaluation of `productLinearGaussianKernel` as a product of shifted scalar
Gaussians $\bigotimes_{j=1}^{\mathrm{numBlocks}} \mathcal{N}(s_\ell x_j, N_\ell)$. -/
@[simp]
theorem productLinearGaussianKernel_apply (numBlocks : ℕ) (s_l : ℝ) (N_l : ℝ≥0)
    (x : Fin numBlocks → ℝ) :
    productLinearGaussianKernel numBlocks s_l N_l x =
      Measure.pi fun j : Fin numBlocks ↦ gaussianReal (s_l * x j) N_l := by
  have hmeas : Measurable
      (fun p : (Fin numBlocks → ℝ) × (Fin numBlocks → ℝ) ↦
        fun j : Fin numBlocks ↦ s_l * p.1 j + p.2 j) :=
    Measurable.of_eval fun j ↦
      (measurable_const.mul ((measurable_pi_apply j).comp measurable_fst)).add
        ((measurable_pi_apply j).comp measurable_snd)
  rw [productLinearGaussianKernel_def, Kernel.map_apply _ hmeas, Kernel.prod_apply,
    Kernel.id_apply, Kernel.const_apply, Measure.dirac_prod,
    Measure.map_map hmeas measurable_prodMk_left]
  change (Measure.pi fun _ : Fin numBlocks ↦ gaussianReal 0 N_l).map
    (fun y j ↦ s_l * x j + y j) = _
  rw [Measure.pi_map_pi (f := fun j t ↦ s_l * x j + t)
    fun j ↦ (measurable_const.add measurable_id).aemeasurable]
  congr 1
  funext j
  rw [gaussianReal_map_const_add, zero_add]

private def prodPiEquiv (n : ℕ) (α β : Type*) [MeasurableSpace α] [MeasurableSpace β] :
    ((Fin n → α) × (Fin n → β)) ≃ᵐ (Fin n → α × β) where
  toEquiv :=
    { toFun := fun p j ↦ (p.1 j, p.2 j)
      invFun := fun q ↦ (fun j ↦ (q j).1, fun j ↦ (q j).2)
      left_inv := fun _ ↦ by ext <;> rfl
      right_inv := fun _ ↦ by ext <;> rfl }
  measurable_toFun := Measurable.of_eval fun j ↦
    ((measurable_pi_apply j).comp measurable_fst).prodMk
      ((measurable_pi_apply j).comp measurable_snd)
  measurable_invFun :=
    (Measurable.of_eval fun j ↦ measurable_fst.comp (measurable_pi_apply j)).prodMk
      (Measurable.of_eval fun j ↦ measurable_snd.comp (measurable_pi_apply j))

private lemma lintegral_prod_pi_fun :
    ∀ (n : ℕ) {α : Fin n → Type*} [∀ i, MeasurableSpace (α i)]
      (μ : ∀ i : Fin n, Measure (α i)) [∀ i, IsProbabilityMeasure (μ i)]
      (f : ∀ i : Fin n, α i → ℝ≥0∞), (∀ i, Measurable (f i)) →
      (∫⁻ x : Π i : Fin n, α i, ∏ i : Fin n, f i (x i) ∂Measure.pi μ) =
        ∏ i : Fin n, ∫⁻ t : α i, f i t ∂μ i
  | 0, _, _, μ, _, f, _ => by
      simp
  | n + 1, α, _, μ, _, f, hf => by
      let e := MeasurableEquiv.piFinSuccAbove α 0
      let μ' : ∀ j : Fin n, Measure (α ((0 : Fin (n + 1)).succAbove j)) :=
        fun j ↦ μ ((0 : Fin (n + 1)).succAbove j)
      let f' : ∀ j : Fin n, α ((0 : Fin (n + 1)).succAbove j) → ℝ≥0∞ :=
        fun j ↦ f ((0 : Fin (n + 1)).succAbove j)
      have hf' : ∀ j, Measurable (f' j) := fun j ↦ hf ((0 : Fin (n + 1)).succAbove j)
      let g : α 0 → ℝ≥0∞ := f 0
      let h : (Π j : Fin n, α ((0 : Fin (n + 1)).succAbove j)) → ℝ≥0∞ :=
        fun y ↦ ∏ j : Fin n, f' j (y j)
      have hg_meas : Measurable g := hf 0
      have hh_meas : Measurable h :=
        Finset.measurable_prod Finset.univ fun j _ ↦ (hf' j).comp (measurable_pi_apply j)
      have hmap : (Measure.pi μ).map e = (μ 0).prod (Measure.pi μ') :=
        (measurePreserving_piFinSuccAbove μ 0).map_eq
      have hfactor : (fun x : Π i : Fin (n + 1), α i ↦ ∏ i : Fin (n + 1), f i (x i)) =
          fun x ↦ (fun p : α 0 × (Π j : Fin n, α ((0 : Fin (n + 1)).succAbove j)) ↦
            g p.1 * h p.2) (e x) := by
        funext x
        rw [Fin.prod_univ_succ]
        rfl
      have hgh_meas :
          Measurable (fun p : α 0 × (Π j : Fin n, α ((0 : Fin (n + 1)).succAbove j)) ↦
            g p.1 * h p.2) :=
        (hg_meas.comp measurable_fst).mul (hh_meas.comp measurable_snd)
      rw [hfactor, ← lintegral_map hgh_meas e.measurable, hmap,
        lintegral_prod_mul hg_meas.aemeasurable hh_meas.aemeasurable,
        lintegral_prod_pi_fun n μ' f' hf', Fin.prod_univ_succ]
      rfl

private lemma map_compProd_productLinearGaussianKernel (numBlocks : ℕ) (s_l : ℝ)
    (N_l : ℝ≥0) (μ₀ : Measure ℝ) [IsProbabilityMeasure μ₀] :
    ((Measure.pi fun _ : Fin numBlocks ↦ μ₀) ⊗ₘ
        productLinearGaussianKernel numBlocks s_l N_l).map
        (prodPiEquiv numBlocks ℝ ℝ) =
      Measure.pi fun _ : Fin numBlocks ↦ μ₀ ⊗ₘ linearGaussianKernel s_l N_l := by
  let Φ := prodPiEquiv numBlocks ℝ ℝ
  have : IsMarkovKernel (linearGaussianKernel s_l N_l) :=
    instIsMarkovKernel_linearGaussianKernel s_l N_l
  have : ∀ _ : Fin numBlocks, IsProbabilityMeasure (μ₀ ⊗ₘ linearGaussianKernel s_l N_l) :=
    fun _ ↦ ⟨by rw [Measure.compProd_apply MeasurableSet.univ]; simp⟩
  refine (Measure.pi_eq fun s hs ↦ ?_).symm
  rw [Measure.map_apply Φ.measurable (MeasurableSet.univ_pi hs)]
  have hmeas_pre : MeasurableSet (Φ ⁻¹' (Set.univ.pi s)) :=
    (MeasurableSet.univ_pi hs).preimage Φ.measurable
  rw [Measure.compProd_apply hmeas_pre]
  have hinner : ∀ x : Fin numBlocks → ℝ,
      productLinearGaussianKernel numBlocks s_l N_l x
          (Prod.mk x ⁻¹' (Φ ⁻¹' (Set.univ.pi s))) =
        ∏ j : Fin numBlocks, linearGaussianKernel s_l N_l (x j) (Prod.mk (x j) ⁻¹' s j) :=
    fun x ↦ by
      have hsec : Prod.mk x ⁻¹' (Φ ⁻¹' (Set.univ.pi s)) =
          Set.univ.pi (fun j ↦ Prod.mk (x j) ⁻¹' s j) := by
        ext y; simp [Φ, prodPiEquiv]
      rw [hsec, productLinearGaussianKernel_apply, Measure.pi_pi]
      refine Finset.prod_congr rfl fun j _ ↦ ?_
      rw [linearGaussianKernel_apply]
  simp_rw [hinner]
  have hf_meas : ∀ j : Fin numBlocks,
      Measurable fun t : ℝ ↦ linearGaussianKernel s_l N_l t (Prod.mk t ⁻¹' s j) := fun j ↦
    Kernel.measurable_kernel_prodMk_left (hs j)
  rw [lintegral_prod_pi_fun numBlocks (fun _ ↦ μ₀) _ hf_meas]
  refine Finset.prod_congr rfl fun j _ ↦ ?_
  exact (Measure.compProd_apply (hs j)).symm

private lemma map_prod_pi_equiv (n : ℕ) (α β : Fin n → Measure ℝ)
    [∀ j, IsProbabilityMeasure (α j)] [∀ j, IsProbabilityMeasure (β j)] :
    ((Measure.pi α).prod (Measure.pi β)).map (prodPiEquiv n ℝ ℝ) =
      Measure.pi fun j : Fin n ↦ (α j).prod (β j) := by
  let Φ := prodPiEquiv n ℝ ℝ
  refine (Measure.pi_eq fun s hs ↦ ?_).symm
  rw [Measure.map_apply Φ.measurable (MeasurableSet.univ_pi hs),
    Measure.prod_apply ((MeasurableSet.univ_pi hs).preimage Φ.measurable)]
  have hinner : ∀ x : Fin n → ℝ,
      (Measure.pi β) (Prod.mk x ⁻¹' (Φ ⁻¹' (Set.univ.pi s))) =
        ∏ j : Fin n, (β j) (Prod.mk (x j) ⁻¹' s j) := fun x ↦ by
    have hsec : Prod.mk x ⁻¹' (Φ ⁻¹' (Set.univ.pi s)) =
        Set.univ.pi (fun j ↦ Prod.mk (x j) ⁻¹' s j) := by
      ext y; simp [Φ, prodPiEquiv]
    rw [hsec, Measure.pi_pi]
  simp_rw [hinner]
  have hf_meas : ∀ j : Fin n, Measurable fun t : ℝ ↦ (β j) (Prod.mk t ⁻¹' s j) := fun j ↦
    Kernel.measurable_kernel_prodMk_left (κ := Kernel.const ℝ (β j)) (hs j)
  rw [lintegral_prod_pi_fun n α _ hf_meas]
  refine Finset.prod_congr rfl fun j _ ↦ ?_
  exact (Measure.prod_apply (hs j)).symm

private lemma map_eval_compProd_productLinearGaussianKernel (numBlocks : ℕ) (s_l : ℝ)
    (N_l : ℝ≥0) (μ₀ : Measure ℝ) [IsProbabilityMeasure μ₀] (j : Fin numBlocks) :
    ((Measure.pi fun _ : Fin numBlocks ↦ μ₀) ⊗ₘ
        productLinearGaussianKernel numBlocks s_l N_l).map
        (Prod.map (Function.eval j) (Function.eval j)) =
      μ₀ ⊗ₘ linearGaussianKernel s_l N_l := by
  let Φ := prodPiEquiv numBlocks ℝ ℝ
  have hcomp : Prod.map (Function.eval j : (Fin numBlocks → ℝ) → ℝ)
      (Function.eval j : (Fin numBlocks → ℝ) → ℝ) = Function.eval j ∘ Φ := rfl
  rw [hcomp, ← Measure.map_map (measurable_pi_apply j) Φ.measurable,
    map_compProd_productLinearGaussianKernel numBlocks s_l N_l μ₀]
  exact (measurePreserving_eval
    (fun _ : Fin numBlocks ↦ μ₀ ⊗ₘ linearGaussianKernel s_l N_l) j).map_eq

/-- **Exact multi-block product linear Gaussian effective information identity** (in nats):
for `V₀ > 0` and `N_l > 0`, the one-step effective information of
`productLinearGaussianKernel numBlocks s_l N_l.toNNReal` under the i.i.d. centered Gaussian
intervention $\bigotimes_{j=1}^{\mathrm{numBlocks}} \mathcal{N}(0, V_0)$ equals
$\mathrm{numBlocks} \cdot \frac{1}{2}\log(1 + s_\ell^2 V_0 / N_\ell)$ nats. -/
theorem effectiveInfoENNReal_productLinearGaussianKernel_gaussianReal
    {numBlocks : ℕ} {s_l V₀ N_l : ℝ} (hV₀ : 0 < V₀) (hN : 0 < N_l) :
    effectiveInfoENNReal (productLinearGaussianKernel numBlocks s_l N_l.toNNReal) 1 id
        (Measure.pi fun _ ↦ gaussianReal 0 V₀.toNNReal) =
      (numBlocks : ℝ≥0∞) * ENNReal.ofReal (2⁻¹ * Real.log (1 + s_l ^ 2 * V₀ / N_l)) := by
  let μ₀ : Measure ℝ := gaussianReal 0 V₀.toNNReal
  let μ_do : Measure (Fin numBlocks → ℝ) := Measure.pi fun _ ↦ μ₀
  let K := productLinearGaussianKernel numBlocks s_l N_l.toNNReal
  let K₁ := linearGaussianKernel s_l N_l.toNNReal
  have : IsMarkovKernel K₁ := instIsMarkovKernel_linearGaussianKernel s_l N_l.toNNReal
  let ρ := μ_do ⊗ₘ K
  let ρ₁ := μ₀ ⊗ₘ K₁
  have : ∀ _ : Fin numBlocks, IsProbabilityMeasure ρ₁ :=
    fun _ ↦ ⟨by rw [Measure.compProd_apply MeasurableSet.univ]; simp⟩
  let Φ := prodPiEquiv numBlocks ℝ ℝ
  have hρ_map : ρ.map Φ = Measure.pi fun _ : Fin numBlocks ↦ ρ₁ :=
    map_compProd_productLinearGaussianKernel numBlocks s_l N_l.toNNReal μ₀
  have hfst : ρ.fst = Measure.pi fun _ : Fin numBlocks ↦ ρ₁.fst := by
    rw [Measure.fst_compProd, Measure.fst_compProd]
  have hsnd : ρ.snd = Measure.pi fun _ : Fin numBlocks ↦ ρ₁.snd := by
    have hcomp : (Prod.snd : (Fin numBlocks → ℝ) × (Fin numBlocks → ℝ) → Fin numBlocks → ℝ) =
        (fun q j ↦ (q j).2) ∘ Φ := rfl
    have hsnd_map : Measurable (fun q : Fin numBlocks → ℝ × ℝ ↦ fun j ↦ (q j).2) :=
      Measurable.of_eval fun j ↦ measurable_snd.comp (measurable_pi_apply j)
    rw [Measure.snd, hcomp, ← Measure.map_map hsnd_map Φ.measurable, hρ_map,
      Measure.pi_map_pi (f := fun _ (q : ℝ × ℝ) ↦ q.2) fun _ ↦ measurable_snd.aemeasurable]
    rfl
  have hprod_map : (ρ.fst.prod ρ.snd).map Φ =
      Measure.pi fun _ : Fin numBlocks ↦ ρ₁.fst.prod ρ₁.snd := by
    rw [hfst, hsnd]
    exact map_prod_pi_equiv numBlocks (fun _ ↦ ρ₁.fst) (fun _ ↦ ρ₁.snd)
  have hkl_eq : klDiv ρ (ρ.fst.prod ρ.snd) =
      klDiv (ρ.map Φ) ((ρ.fst.prod ρ.snd).map Φ) := by
    refine le_antisymm ?_ (klDiv_map_le ρ (ρ.fst.prod ρ.snd) Φ.measurable)
    have h := klDiv_map_le (ρ.map Φ) ((ρ.fst.prod ρ.snd).map Φ) Φ.symm.measurable
    rwa [MeasurableEquiv.map_symm_map, MeasurableEquiv.map_symm_map] at h
  rw [effectiveInfoENNReal_def, macroJointLaw_def, pow_one, Prod.map_id, Measure.map_id]
  change mutualInfo ρ = _
  rw [mutualInfo_def, hkl_eq, hρ_map, hprod_map,
    klDiv_pi_eq_multiInfo_add_sum (Measure.pi fun _ : Fin numBlocks ↦ ρ₁)
      (fun _ : Fin numBlocks ↦ ρ₁.fst.prod ρ₁.snd),
    multiInfo_pi, zero_add]
  have heval : ∀ j : Fin numBlocks,
      klDiv ((Measure.pi fun _ : Fin numBlocks ↦ ρ₁).map (Function.eval j))
        (ρ₁.fst.prod ρ₁.snd) =
        ENNReal.ofReal (2⁻¹ * Real.log (1 + s_l ^ 2 * V₀ / N_l)) := fun j ↦ by
    rw [(measurePreserving_eval (fun _ : Fin numBlocks ↦ ρ₁) j).map_eq, ← mutualInfo_def,
      ← channelMutualInfo_def, ← effectiveInfoENNReal_one_id]
    exact effectiveInfoENNReal_linearGaussianKernel_gaussianReal hV₀ hN
  simp_rw [heval, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]

/-- **Exact multi-block per-block linear Gaussian EI identity** (in bits): for `0 < numBlocks`,
`0 < V₀`, and `0 < N_l`, the per-block effective information of `productLinearGaussianKernel`
under $\bigotimes_{j=1}^{\mathrm{numBlocks}} \mathcal{N}(0, V_0)$ equals
`gaussianChannelBound s_l V₀ N_l`. -/
theorem perBlockEffectiveInfoBits_productLinearGaussianKernel_gaussianReal
    {numBlocks : ℕ} (hnum : 0 < numBlocks) {s_l V₀ N_l : ℝ}
    (hV₀ : 0 < V₀) (hN : 0 < N_l) :
    perBlockEffectiveInfoBits numBlocks
        (productLinearGaussianKernel numBlocks s_l N_l.toNNReal) 1 id
        (Measure.pi fun _ ↦ gaussianReal 0 V₀.toNNReal) =
      gaussianChannelBound s_l V₀ N_l := by
  have hlog_nonneg : 0 ≤ 2⁻¹ * Real.log (1 + s_l ^ 2 * V₀ / N_l) := by
    refine mul_nonneg (by norm_num) (Real.log_nonneg ?_)
    have : 0 ≤ s_l ^ 2 * V₀ / N_l := by positivity
    linarith
  have hnum_ne : (numBlocks : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hnum.ne'
  have hlog2 : Real.log 2 ≠ 0 := (Real.log_pos (by norm_num)).ne'
  rw [perBlockEffectiveInfoBits_def, effectiveInfoBits_def, effectiveInfoNats_def,
    effectiveInfoENNReal_productLinearGaussianKernel_gaussianReal hV₀ hN,
    ENNReal.toReal_mul, ENNReal.toReal_natCast, ENNReal.toReal_ofReal hlog_nonneg,
    gaussianChannelBound_def, Real.logb]
  field_simp [hnum_ne, hlog2]

/-- **Noise-averaged multi-block per-block linear Gaussian EI identity**: substituting
$N_\ell = \mathrm{noiseVariance}\,\sigma\,d\,\ell$ ($\sigma \ne 0$, $\ell > 0$) into
`perBlockEffectiveInfoBits` for `productLinearGaussianKernel` yields
`mesoscaleEILowerBound (V₀ / σ ^ 2) d s l`. -/
theorem perBlockEffectiveInfoBits_productLinearGaussianKernel_noiseVariance
    {numBlocks : ℕ} (hnum : 0 < numBlocks) {σ V₀ d : ℝ} (hσ : σ ≠ 0) (hV₀ : 0 < V₀)
    (s : ℝ → ℝ) {l : ℝ} (hl : 0 < l) :
    perBlockEffectiveInfoBits numBlocks
        (productLinearGaussianKernel numBlocks (s l) (noiseVariance σ d l).toNNReal) 1 id
        (Measure.pi fun _ ↦ gaussianReal 0 V₀.toNNReal) =
      mesoscaleEILowerBound (V₀ / σ ^ 2) d s l := by
  rw [perBlockEffectiveInfoBits_productLinearGaussianKernel_gaussianReal hnum hV₀
      (noiseVariance_pos hσ d hl),
    gaussianChannelBound_eq_mesoscaleEILowerBound hσ V₀ d s hl]

/-- **Multi-block joint non-vacuity witness**: unconditionally exhibits non-degenerate parameters
with `numBlocks = 2` and `productLinearGaussianKernel` simultaneously satisfying all hypotheses of
`mesoscaleEILowerBound_le_perBlockEffectiveInfoBits_of_gaussian_input` with strictly positive
per-block effective information. -/
theorem exists_perBlockEffectiveInfoBits_gaussian_input_witness :
    ∃ (σ V₀ d l : ℝ) (s : ℝ → ℝ) (K : Kernel (Fin 2 → ℝ) (Fin 2 → ℝ)),
      IsMarkovKernel K ∧
      σ ≠ 0 ∧ 0 < V₀ ∧ 0 < l ∧
      (let μ_do : Measure (Fin 2 → ℝ) := Measure.pi fun _ ↦ gaussianReal 0 V₀.toNNReal
      (∀ j : Fin 2,
        let ρ_j := (μ_do ⊗ₘ K).map (Prod.map (Function.eval j) (Function.eval j))
        MemLp Prod.snd 2 ρ_j ∧
          (∫ p : ℝ × ℝ, p.1 * (p.2 - s l * p.1) ∂ρ_j) = 0 ∧
          (∫ p : ℝ × ℝ, (p.2 - s l * p.1) ^ 2 ∂ρ_j) ≤ noiseVariance σ d l) ∧
      effectiveInfoENNReal K 1 id μ_do ≠ ∞ ∧
      0 < mesoscaleEILowerBound (V₀ / σ ^ 2) d s l ∧
      0 < perBlockEffectiveInfoBits 2 K 1 id μ_do) := by
  let s : ℝ → ℝ := fun _ ↦ 2⁻¹
  let K : Kernel (Fin 2 → ℝ) (Fin 2 → ℝ) :=
    productLinearGaussianKernel 2 (s 2) (noiseVariance 1 1 2).toNNReal
  have hσ : (1 : ℝ) ≠ 0 := one_ne_zero
  have hV₀ : (0 : ℝ) < 1 := zero_lt_one
  have hl : (0 : ℝ) < 2 := two_pos
  have hN : 0 < noiseVariance 1 1 2 := noiseVariance_pos hσ 1 hl
  have h1 := linearGaussianKernel_gaussian_input_hyps (s_l := s 2) (V₀ := 1) hN
  have hblocks : ∀ j : Fin 2,
      let ρ_j := ((Measure.pi fun _ : Fin 2 ↦ gaussianReal 0 (1 : ℝ).toNNReal) ⊗ₘ K).map
        (Prod.map (Function.eval j) (Function.eval j))
      MemLp Prod.snd 2 ρ_j ∧
        (∫ p : ℝ × ℝ, p.1 * (p.2 - s 2 * p.1) ∂ρ_j) = 0 ∧
        (∫ p : ℝ × ℝ, (p.2 - s 2 * p.1) ^ 2 ∂ρ_j) ≤ noiseVariance 1 1 2 := fun j ↦ by
    dsimp only
    rw [map_eval_compProd_productLinearGaussianKernel]
    exact h1
  have hfin : effectiveInfoENNReal K 1 id
      (Measure.pi fun _ : Fin 2 ↦ gaussianReal 0 (1 : ℝ).toNNReal) ≠ ∞ := by
    rw [effectiveInfoENNReal_productLinearGaussianKernel_gaussianReal hV₀ hN]
    exact ENNReal.mul_ne_top (ENNReal.natCast_ne_top 2) ENNReal.ofReal_ne_top
  have hei_eq : perBlockEffectiveInfoBits 2 K 1 id
      (Measure.pi fun _ : Fin 2 ↦ gaussianReal 0 (1 : ℝ).toNNReal) =
      mesoscaleEILowerBound (1 / 1 ^ 2) 1 s 2 :=
    perBlockEffectiveInfoBits_productLinearGaussianKernel_noiseVariance (by norm_num) hσ hV₀ s hl
  have hpos_lb : 0 < mesoscaleEILowerBound (1 / 1 ^ 2) 1 s 2 := by
    rw [← gaussianChannelBound_eq_mesoscaleEILowerBound hσ 1 1 s hl, gaussianChannelBound_def]
    have hgt1 : 1 < 1 + s 2 ^ 2 * 1 / noiseVariance 1 1 2 := by
      have : 0 < s 2 ^ 2 * 1 / noiseVariance 1 1 2 := by
        have hs2 : s 2 ≠ 0 := by simp [s]
        positivity
      linarith
    exact mul_pos (by norm_num) (Real.logb_pos (by norm_num) hgt1)
  exact ⟨1, 1, 1, 2, s, K, instIsMarkovKernel_productLinearGaussianKernel _ _ _,
    hσ, hV₀, hl, hblocks, hfin, hpos_lb, hei_eq.symm ▸ hpos_lb⟩

end ProductLinearGaussianKernel

/-! ### General Microscopic Coarse-Graining Bridges and Block-Average Gaussian Law -/

section GeneralCoarseGraining

/-- **General coarse-graining Equation (3) lower bound**: for any Markov kernel `K`, step `dt`,
measurable `T : X → ℝ`, and `μ_do` with `μ_do.map T = 𝒩(0, V₀)` ($V_0 > 0$). -/
theorem gaussianChannelBound_le_effectiveInfoBits_of_macro_gaussian
    {X : Type*} [MeasurableSpace X] (K : Kernel X X) [IsMarkovKernel K] (dt : ℕ)
    {T : X → ℝ} (hT : Measurable T) (μ_do : Measure X) [IsProbabilityMeasure μ_do]
    {s_l V₀ N_l : ℝ} (hV₀ : 0 < V₀) (hN : 0 < N_l)
    (hmap : μ_do.map T = gaussianReal 0 V₀.toNNReal)
    (hsnd : MemLp Prod.snd 2 (macroJointLaw K dt T μ_do))
    (huncorr : (∫ p : ℝ × ℝ, p.1 * (p.2 - s_l * p.1) ∂macroJointLaw K dt T μ_do) = 0)
    (hnoise : (∫ p : ℝ × ℝ, (p.2 - s_l * p.1) ^ 2 ∂macroJointLaw K dt T μ_do) ≤ N_l)
    (hfin : effectiveInfoENNReal K dt T μ_do ≠ ∞) :
    gaussianChannelBound s_l V₀ N_l ≤ effectiveInfoBits K dt T μ_do := by
  let _ : IsProbabilityMeasure (macroJointLaw K dt T μ_do) :=
    isProbabilityMeasure_macroJointLaw K dt hT μ_do
  have hfst : (macroJointLaw K dt T μ_do).fst = gaussianReal 0 V₀.toNNReal :=
    (fst_macroJointLaw K dt hT μ_do).trans hmap
  rw [effectiveInfoENNReal_def] at hfin
  rw [effectiveInfoBits_def, effectiveInfoNats_def, effectiveInfoENNReal_def]
  exact gaussianChannelBound_le_toReal_mutualInfo_div_log_two hV₀ hN hfst hsnd huncorr hnoise hfin

/-- **General coarse-graining Equation (4) lower bound** ($N_\ell = \sigma^2 \ell^{-d}$). -/
theorem mesoscaleEILowerBound_le_effectiveInfoBits_of_macro_gaussian
    {X : Type*} [MeasurableSpace X] (K : Kernel X X) [IsMarkovKernel K] (dt : ℕ)
    {T : X → ℝ} (hT : Measurable T) (μ_do : Measure X) [IsProbabilityMeasure μ_do]
    {σ V₀ d l : ℝ} (hσ : σ ≠ 0) (hV₀ : 0 < V₀) (hl : 0 < l) (s : ℝ → ℝ)
    (hmap : μ_do.map T = gaussianReal 0 V₀.toNNReal)
    (hsnd : MemLp Prod.snd 2 (macroJointLaw K dt T μ_do))
    (huncorr : (∫ p : ℝ × ℝ, p.1 * (p.2 - s l * p.1) ∂macroJointLaw K dt T μ_do) = 0)
    (hnoise :
      (∫ p : ℝ × ℝ, (p.2 - s l * p.1) ^ 2 ∂macroJointLaw K dt T μ_do) ≤ noiseVariance σ d l)
    (hfin : effectiveInfoENNReal K dt T μ_do ≠ ∞) :
    mesoscaleEILowerBound (V₀ / σ ^ 2) d s l ≤ effectiveInfoBits K dt T μ_do := by
  rw [← gaussianChannelBound_eq_mesoscaleEILowerBound hσ V₀ d s hl]
  exact gaussianChannelBound_le_effectiveInfoBits_of_macro_gaussian K dt hT μ_do hV₀
    (noiseVariance_pos hσ d hl) hmap hsnd huncorr hnoise hfin

/-- **General multi-block coarse-graining Equation (3) lower bound**: for any Markov kernel `K`,
step `dt`, measurable `T : X → (Fin numBlocks → ℝ)`, and `μ_do.map T = ⨂_j 𝒩(0, V₀)`. -/
theorem gaussianChannelBound_le_perBlockEffectiveInfoBits_of_macro_gaussian
    {X : Type*} [MeasurableSpace X] {numBlocks : ℕ} (hN_pos : 0 < numBlocks)
    (K : Kernel X X) [IsMarkovKernel K] (dt : ℕ) {T : X → (Fin numBlocks → ℝ)}
    (hT : Measurable T) (μ_do : Measure X) [IsProbabilityMeasure μ_do] {s_l V₀ N_l : ℝ}
    (hV₀ : 0 < V₀) (hN : 0 < N_l)
    (hmap : μ_do.map T = Measure.pi fun _ ↦ gaussianReal 0 V₀.toNNReal)
    (hblocks : ∀ j : Fin numBlocks,
      let ρ_j := (macroJointLaw K dt T μ_do).map (Prod.map (Function.eval j) (Function.eval j))
      MemLp Prod.snd 2 ρ_j ∧ (∫ p : ℝ × ℝ, p.1 * (p.2 - s_l * p.1) ∂ρ_j) = 0 ∧
        (∫ p : ℝ × ℝ, (p.2 - s_l * p.1) ^ 2 ∂ρ_j) ≤ N_l)
    (hfin : effectiveInfoENNReal K dt T μ_do ≠ ∞) :
    gaussianChannelBound s_l V₀ N_l ≤ perBlockEffectiveInfoBits numBlocks K dt T μ_do := by
  set ρ := macroJointLaw K dt T μ_do
  let _ : IsProbabilityMeasure ρ := isProbabilityMeasure_macroJointLaw K dt hT μ_do
  have hfst : ρ.fst = Measure.pi fun _ ↦ gaussianReal 0 V₀.toNNReal :=
    (fst_macroJointLaw K dt hT μ_do).trans hmap
  rw [effectiveInfoENNReal_def] at hfin
  have hsum_le :
      (numBlocks : ℝ≥0∞) * ENNReal.ofReal (2⁻¹ * Real.log (1 + s_l ^ 2 * V₀ / N_l)) ≤
        mutualInfo ρ := by
    calc _ = ∑ _j : Fin numBlocks, ENNReal.ofReal (2⁻¹ * Real.log (1 + s_l ^ 2 * V₀ / N_l)) := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      _ ≤ ∑ j : Fin numBlocks,
            mutualInfo (ρ.map (Prod.map (Function.eval j) (Function.eval j))) :=
          Finset.sum_le_sum fun j _ ↦ by
            have hmj : Measurable (Prod.map (Function.eval j : (Fin numBlocks → ℝ) → ℝ)
                (Function.eval j : (Fin numBlocks → ℝ) → ℝ)) :=
              (measurable_pi_apply j).prodMap (measurable_pi_apply j)
            have : IsProbabilityMeasure (ρ.map (Prod.map (Function.eval j) (Function.eval j))) :=
              (Measure.isProbabilityMeasure_map_iff hmj.aemeasurable).mpr inferInstance
            refine ofReal_gaussianChannel_le_mutualInfo hV₀ hN ?_ (hblocks j).1 (hblocks j).2.1
              (hblocks j).2.2
            rw [Measure.fst, Measure.map_map measurable_fst hmj]
            change Measure.map (Function.eval j ∘ Prod.fst) ρ = gaussianReal 0 V₀.toNNReal
            rw [← Measure.map_map (measurable_pi_apply j) measurable_fst, ← Measure.fst, hfst,
              (measurePreserving_eval _ j).map_eq]
      _ ≤ mutualInfo ρ := sum_mutualInfo_eval_le_of_fst_eq_pi _ ρ hfst
  rw [← ENNReal.ofReal_natCast numBlocks, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)] at hsum_le
  have hmul_le := (ENNReal.ofReal_le_iff_le_toReal hfin).mp hsum_le
  rw [perBlockEffectiveInfoBits_def, effectiveInfoBits_def, effectiveInfoNats_def,
    effectiveInfoENNReal_def, gaussianChannelBound_def, Real.logb, ← mul_div_assoc,
    le_div_iff₀ (Nat.cast_pos.mpr hN_pos), div_mul_eq_mul_div]
  exact div_le_div_of_nonneg_right (by linarith) (Real.log_pos (by norm_num)).le

/-- **General multi-block Equation (4) lower bound** ($N_\ell = \sigma^2 \ell^{-d}$). -/
theorem mesoscaleEILowerBound_le_perBlockEffectiveInfoBits_of_macro_gaussian
    {X : Type*} [MeasurableSpace X] {numBlocks : ℕ} (hN_pos : 0 < numBlocks)
    (K : Kernel X X) [IsMarkovKernel K] (dt : ℕ) {T : X → (Fin numBlocks → ℝ)}
    (hT : Measurable T) (μ_do : Measure X) [IsProbabilityMeasure μ_do] {σ V₀ d l : ℝ}
    (hσ : σ ≠ 0) (hV₀ : 0 < V₀) (hl : 0 < l) (s : ℝ → ℝ)
    (hmap : μ_do.map T = Measure.pi fun _ ↦ gaussianReal 0 V₀.toNNReal)
    (hblocks : ∀ j : Fin numBlocks,
      let ρ_j := (macroJointLaw K dt T μ_do).map (Prod.map (Function.eval j) (Function.eval j))
      MemLp Prod.snd 2 ρ_j ∧ (∫ p : ℝ × ℝ, p.1 * (p.2 - s l * p.1) ∂ρ_j) = 0 ∧
        (∫ p : ℝ × ℝ, (p.2 - s l * p.1) ^ 2 ∂ρ_j) ≤ noiseVariance σ d l)
    (hfin : effectiveInfoENNReal K dt T μ_do ≠ ∞) :
    mesoscaleEILowerBound (V₀ / σ ^ 2) d s l ≤ perBlockEffectiveInfoBits numBlocks K dt T μ_do := by
  rw [← gaussianChannelBound_eq_mesoscaleEILowerBound hσ V₀ d s hl]
  exact gaussianChannelBound_le_perBlockEffectiveInfoBits_of_macro_gaussian hN_pos K dt hT μ_do
    hV₀ (noiseVariance_pos hσ d hl) hmap hblocks hfin

/-- Exact Gaussian pushforward law of `blockAvgRV` under `gaussianBlockMeasure` ($\ell > 0$). -/
theorem map_blockAvgRV_gaussianBlockMeasure (d : ℕ) {l : ℕ} (hl : 0 < l) (m : ℝ) (σ₀ : ℝ≥0) :
    (gaussianBlockMeasure d l m σ₀).map
        (blockAvgRV (fun (i : LatticeBlock d l) (ω : LatticeBlock d l → ℝ) ↦ ω i)) =
      gaussianReal m ((σ₀ : ℝ) / (l : ℝ) ^ d).toNNReal := by
  have hl_ne : (l : ℝ) ^ d ≠ 0 := pow_ne_zero d (Nat.cast_ne_zero.mpr hl.ne')
  have hsum := (gaussianBlockMeasure_def d l m σ₀ ▸ iIndepFun_pi (μ := fun _ : LatticeBlock d l ↦
    gaussianReal m σ₀) (X := fun _ (x : ℝ) ↦ x) fun _ ↦
    measurable_id.aemeasurable).hasLaw_sum_gaussianReal (fun i ↦
      ⟨(measurable_pi_apply i).aemeasurable, gaussianBlockMeasure_def d l m σ₀ ▸
        (measurePreserving_eval (fun _ : LatticeBlock d l ↦ gaussianReal m σ₀) i).map_eq⟩)
  have havg := gaussianReal_const_mul hsum ((l : ℝ) ^ d)⁻¹
  rw [show (fun ω : LatticeBlock d l → ℝ ↦ ((l : ℝ) ^ d)⁻¹ * ∑ i, ω i) =
    blockAvgRV (fun (i : LatticeBlock d l) (ω : LatticeBlock d l → ℝ) ↦ ω i) from
      funext fun ω ↦ by simp [blockAvgRV_apply]] at havg
  rw [havg.map_eq]
  simp only [Finset.sum_const, Finset.card_univ, card_latticeBlock, nsmul_eq_mul, Nat.cast_pow]
  congr 1
  · simp [← mul_assoc, inv_mul_cancel₀ hl_ne]
  · rw [← NNReal.coe_inj]
    simp only [NNReal.coe_mul, NNReal.coe_mk, NNReal.coe_pow, NNReal.coe_natCast,
      Real.coe_toNNReal _ (div_nonneg σ₀.coe_nonneg (pow_nonneg (Nat.cast_nonneg l) d))]
    field_simp [hl_ne]

end GeneralCoarseGraining

end Papers.arxiv_2508_12016

