module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Melanie Birke, Tim Greger, "Bias Reduction
   for nonparametric Estimators applied to functional Data Analysis", arXiv:2511.16389 (v1),
   https://arxiv.org/abs/2511.16389. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2511_16389.AsymptoticNormality
public import Papers.arxiv_2511_16389.AsymptoticNormalityHelpers
public import Papers.arxiv_2511_16389.AsymptoticNormalitySpecializations
public import Papers.arxiv_2511_16389.BiasReducedBias
public import Papers.arxiv_2511_16389.BiasReducedVariance
public import Papers.arxiv_2511_16389.BiasReducedVarianceAsymptotics
public import Papers.arxiv_2511_16389.BiasReducedVarianceHelpers
public import Papers.arxiv_2511_16389.EntropyConcentration
public import Papers.arxiv_2511_16389.ErrataAndWitnesses
public import Papers.arxiv_2511_16389.FunctionalKernelDefs
public import Papers.arxiv_2511_16389.GeneralBiasReduction
public import Papers.arxiv_2511_16389.SingleBandwidthBias
public import Papers.arxiv_2511_16389.SingleBandwidthCorollaries
public import Papers.arxiv_2511_16389.SingleBandwidthSpecializations
public import Papers.arxiv_2511_16389.SmallBallMoments
public import Papers.arxiv_2511_16389.UniformConcentration
public import Papers.arxiv_2511_16389.UniformJointRates
public import Papers.arxiv_2511_16389.UniformRates

/-!
# Bias Reduction for Nonparametric Estimators Applied to Functional Data Analysis

Root umbrella module for the Lean 4 formalization of Melanie Birke and Tim Greger, *Bias Reduction
for nonparametric Estimators applied to functional Data Analysis* (`arXiv:2511.16389`, v1),
proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

- `Papers.«arxiv-2511.16389».bias_biasReducedEstimator_isLittleO`,
  `Papers.«arxiv-2511.16389».bias_biasReducedEstimator_proportional_isLittleO`
  (Theorem 2.1, `\label{th:biasred_general}`)
- `Papers.«arxiv-2511.16389».bias_functionalKernelEst`
  (Theorem 3.1, `\label{Ferraty07T1}`)
- `Papers.«arxiv-2511.16389».bias_regKernelEst`,
  `Papers.«arxiv-2511.16389».bias_cdfKernelEst`,
  `Papers.«arxiv-2511.16389».bias_densKernelEst` (Corollary 3.2)
- `Papers.«arxiv-2511.16389».bias_biasReducedEst`,
  `Papers.«arxiv-2511.16389».bias_biasReducedFunctionalEst`,
  `Papers.«arxiv-2511.16389».oracle_radial_bias_secondOrder_isLittleO`
  (Theorem 3.3, `\label{TheoBias}`, and Lemma 3.6, `\label{lemma}`)
- `Papers.«arxiv-2511.16389».bias_biasReducedRegEst`,
  `Papers.«arxiv-2511.16389».bias_biasReducedCdfEst`,
  `Papers.«arxiv-2511.16389».bias_biasReducedDensEst`,
  `Papers.«arxiv-2511.16389».bias_biasReducedDensTwoParamEst`
  (Corollary 3.4, `\label{cor:biasred}`)
- `Papers.«arxiv-2511.16389».sum_oneParamWeight_mul_sq_eq`,
  `Papers.«arxiv-2511.16389».sum_oneParamWeight_mul_sq_neg`,
  `Papers.«arxiv-2511.16389».sum_oneParamWeight_equispacedScale_sq_eq`,
  `Papers.«arxiv-2511.16389».tendsto_sum_oneParamWeight_equispacedScale_sq`
  (Remark 3.5, `\label{rem:Bchoice}`)
- `Papers.«arxiv-2511.16389».variance_biasReducedEst`,
  `Papers.«arxiv-2511.16389».variance_biasReducedFunctionalEst`,
  `Papers.«arxiv-2511.16389».variance_biasReducedTwoParamWeightEst`,
  `Papers.«arxiv-2511.16389».variance_biasReducedRegEst`,
  `Papers.«arxiv-2511.16389».variance_biasReducedCdfEst`,
  `Papers.«arxiv-2511.16389».variance_biasReducedDensEst`
  (compiled Theorem 3.8 / Appendix Theorem 3.7, `\label{TheoVar}`)
- `Papers.«arxiv-2511.16389».tendstoInDistribution_biasReducedEst`,
  `Papers.«arxiv-2511.16389».tendstoInDistribution_biasReducedRegEst`,
  `Papers.«arxiv-2511.16389».tendstoInDistribution_biasReducedCdfEst`,
  `Papers.«arxiv-2511.16389».tendstoInDistribution_biasReducedDensEst`
  (compiled Theorem 3.9 / Appendix Theorem 3.8, `\label{TheoAsymNorm}`)
- `Papers.«arxiv-2511.16389».uniformRate_biasReducedFunctionalEst`,
  `Papers.«arxiv-2511.16389».uniformRate_biasReducedRegEst`,
  `Papers.«arxiv-2511.16389».uniformRate_biasReducedCdfEst_pointwiseY`,
  `Papers.«arxiv-2511.16389».uniformRate_biasReducedDensEst_pointwiseY`
  (compiled Theorem 3.10 / Appendix Theorem 3.9, `\label{GKT}`)
- `Papers.«arxiv-2511.16389».uniformRate_biasReducedCdfEst`
  (compiled Theorem 3.11 / Appendix Theorem 3.10, `\label{GLTVF}`)
- `Papers.«arxiv-2511.16389».uniformRate_biasReducedDensEst`
  (compiled Theorem 3.12 / Appendix Theorem 3.11, `\label{GLTD}`)
- `Papers.«arxiv-2511.16389».l2_joint_intended_domain_witness`,
  `Papers.«arxiv-2511.16389».l2_uniform_predicates_witness`, and the six counterexamples in
  `Papers.«arxiv-2511.16389».ErrataAndWitnesses`.

## Source correspondence

`biasreduct_check.2_eingereicht.tex` (`arXiv:2511.16389v1`),
Sections 1--4 and Appendix A; see `Papers/arxiv-2511.16389/README.md` and
`README.md` (`## Formalization Notes`) for detailed item-by-item correspondence and repaired
discrepancies.
-/

public section

namespace Papers.arxiv_2511_16389

end Papers.arxiv_2511_16389
