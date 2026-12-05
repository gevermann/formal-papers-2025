# Information-Theoretic Discrete Diffusion (`arXiv:2510.24088v1`)

## Formalization Notes

### 1. Instantaneous Rate `σ(t)` vs. Cumulative Noise `σ̄(t)` in Lemma 3.3 (`lemma pointwise equivalence`)

- **Source location**: `arXiv:2510.24088v1`, Section 3.2, Lemma 3.3 (`\label{lemma pointwise equivalence}`, `main.tex`, lines 562–567), compared with its proof in Appendix C.2 (`\label{proof lemma pointwise equivalence}`, `main.tex`, lines 1028–1037) and Appendix C.3 (`\label{proof theorem loss equivalence}`, `main.tex`, lines 1043–1046).
- **Note**: In the main body (`main.tex:565`), the pointwise equivalence between denoising score entropy and denoising cross-entropy is printed with the cumulative noise schedule $\overline{\sigma}(t) = \int_0^t \sigma(s)\,ds$ in the prefactor:
  $$\ell_{\mathrm{DSE}}(\mathbf{x}_0, \mathbf{x}, t, s_t) = \frac{\overline{\sigma}(t)(1 - \lambda)}{\lambda}\,\ell_{\mathrm{DCE}}(\mathbf{x}_0, \mathbf{x}, c).$$
  Because the time-dependent absorbing transition matrix is $Q_t^{\mathrm{tok}} = \sigma(t) Q^{\mathrm{tok}}$ (`main.tex:334`), the instantaneous rate $\sigma(t)$ rather than its integral $\overline{\sigma}(t)$ multiplies each summand of $\ell_{\mathrm{DSE}}$. Appendix C.2 (`main.tex:1036`) derives the identity with $\sigma(t)$:
  $$\ell_{\mathrm{DSE}}(\mathbf{x}_0, \mathbf{x}, t, s_t) = \frac{\sigma(t)(1 - \lambda)}{\lambda}\,\ell_{\mathrm{DCE}}(\mathbf{x}_0, \mathbf{x}, c),$$
  and Appendix C.3 (`main.tex:1043–1046`) uses $\frac{d\lambda}{dt} = \sigma(t)(1 - \lambda)$ to cancel $\sigma(t)(1 - \lambda)\,dt = d\lambda$ in proving Theorem 3.4 (`theorem loss equivalence`). Whenever $\sigma(t) \neq \overline{\sigma}(t)$ and $\ell_{\mathrm{DCE}}(\mathbf{x}_0, \mathbf{x}, c) > 0$, the printed $\overline{\sigma}(t)$ prefactor in `main.tex:565` disagrees with $\ell_{\mathrm{DSE}}$.
- **Counterexample in Lean**: `Papers.arxiv_2510_24088.counterexample_pointwiseEquivalence_sigmaBar` in `Papers/arxiv_2510_24088/LikelihoodRatio.lean` instantiates the non-product 2-token distribution `binaryTwoTokenPMF` on `Fin 2 → Bool`, clean sequence `x₀ = ![false, true]`, partially masked sequence `x = maskOnSet x₀ {1}`, data-optimal conditional predictor `c = optimalCondPredictor binaryTwoTokenPMF`, and positive schedule $\sigma(t) = 1 + 2t$ with $\overline{\sigma}(t) = t + t^2$ at $t = 1$ ($\sigma(1) = 3 \neq 2 = \overline{\sigma}(1)$), verifying all standing assumptions and proving that `pointwiseAbsorbingDSE` does not equal $\frac{\overline{\sigma}(1)(1 - \lambda)}{\lambda}\,\ell_{\mathrm{DCE}}(\mathbf{x}_0, \mathbf{x}, c)$.
- **Formalized statement**: `Papers.arxiv_2510_24088.pointwiseDSE_eq_pointwiseDCE` in `Papers/arxiv_2510_24088/MaskedEquivalence.lean` proves the Appendix C.2 identity with $\sigma(t)$, from which `totalDSE_eq_totalDCE` (`theorem loss equivalence`) follows unconditionally.

### 2. Clean-State Indicator `1[x_0^i = [M]]` vs. Noisy-State Indicator `1[x_λ^i = [M]]` in Appendix C.5 (Lemma C.1)

- **Source location**: `arXiv:2510.24088v1`, Appendix C.5, Lemma C.1 (`\label{proof theorem NLL conditional}`, `main.tex`, lines 1080–1085).
- **Note**: In Lemma C.1 of Appendix C.5 (`main.tex:1083`), the restricted-subsequence NLL identity is printed with subscript $0$ instead of $\lambda$ inside the mask indicator:
  $$-\log p_0(\mathbf{x}_0^I) = \int_0^1 \frac{1}{\lambda}\,\mathbb{E}_{p_{\lambda|0}(\mathbf{x}_\lambda^I \mid \mathbf{x}_0^I)}\!\left[\sum_{i \in I} \mathbf{1}[x_0^i = \mathrm{[M]}]\log\frac{1}{p_0(x_0^i \mid (\mathbf{x}_\lambda^I)^{\mathrm{UM}})}\right] d\lambda.$$
  Because $\mathbf{x}_0 \in \mathcal{X}^L$ is a clean unmasked sequence (`embedClean (restrictSubseq x₀ I)`), $\mathbf{1}[x_0^i = \mathrm{[M]}] = 0$ for every $i \in I$, making the printed integral identically $0$, whereas $-\log p_0(\mathbf{x}_0^I) > 0$ whenever $0 < p_0(\mathbf{x}_0^I) < 1$. Both Lemma C.2 of Appendix C.5 (`main.tex:1091`) and Theorem 4.2 (`main.tex:691`) write the intended noisy-sequence indicator $\mathbf{1}[x_\lambda^i = \mathrm{[M]}]$.
- **Counterexample in Lean**: `Papers.arxiv_2510_24088.counterexample_subseqLemma_cleanIndicator` in `Papers/arxiv_2510_24088/LikelihoodRatio.lean` evaluates `binaryTwoTokenPMF` at `x₀ = ![false, true]` and nonempty `I = {0}`, where $p_0(\mathbf{x}_0^I) = 2/3 \in (0, 1)$, proving $-\log p_0(\mathbf{x}_0^I) = -\log(2/3) > 0$ while the integral with clean-state mask indicator `maskedSet (embedClean (restrictSubseq x₀ I))` equals `0`.
- **Formalized statement**: `Papers.arxiv_2510_24088.nll_subseq_iMDCE` in `Papers/arxiv_2510_24088/ConditionalLikelihood.lean` proves the identity with the noisy-sequence mask indicator `maskedSet x` ($\mathbf{1}[x_\lambda^i = \mathrm{[M]}]$).

## Source & Attribution

- **Title**: *Information-Theoretic Discrete Diffusion*
- **Author(s)**: Moongyu Jeon, Sangwoo Shin, Dongjae Jeon, Albert No
- **Copyright**: Copyright © 2025 Moongyu Jeon, Sangwoo Shin, Dongjae Jeon, Albert No (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2510.24088 (`arXiv:2510.24088v1`); arXiv cs.LG (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

This directory formalizes the mathematical definitions, lemmas, theorems, corollaries, and proofs of `arXiv:2510.24088v1` in Lean 4 inside `namespace Papers.arxiv_2510_24088`, proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero custom axioms or open-conjecture hypotheses.

Probability distributions on finite state spaces and token sequences are modeled via `PMF`, continuous-time Markov chain generators via `Matrix.IsMarkovGenerator`, Kullback–Leibler divergence via `InformationTheory.klDiv` on `PMF.toMeasure`, mutual information via `InformationTheory.mutualInfo`, harmonic numbers via `harmonic`, and Euler Beta weights via `ProbabilityTheory.beta`. Section 2.3 and Appendices A and B review prior continuous-space I-MMSE and discrete diffusion literature and conceptual discussion without stating new results, and Section 5 and Appendices D.1, D.2, D.4, D.5 report empirical benchmarks; the coupled conditional log-likelihood ratio identity in Appendix D.3 (`main.tex:1198`) is formalized alongside Section 4.3.

## Section-to-Module Mapping

| Paper section / item | Lean module | Main declarations |
|:--- |:--- |:--- |
| §2.1 & §3.1 Discrete diffusion CTMCs, reverse generator, DSE loss & `argmin` optimality (`eq:DSE optimality`) | `Papers/arxiv_2510_24088/DiscreteDiffusion.lean` | `IsCTMCGenerator`, `pMarg`, `hasDerivAt_pMarg_of_forward`, `reverseRateMatrix`, `isCTMCGenerator_reverseRateMatrix`, `hasDerivAt_pMarg_reverse`, `pointwiseDSE`, `optimalScore`, `expectedDSE_optimalScore_le`, `expectedDSE_eq_marginalMDSE_iff` |
| §3.1 & App. C.1 Pointwise/marginal I-MDSE & NLL decompositions (`thm:I-MDSE`, `thm:NLL decomposition I-MDSE`) | `Papers/arxiv_2510_24088/InformationMDSE.lean` | `pointwise_iMDSE`, `marginal_iMDSE`, `intervalIntegrable_pointwiseMDSE`, `nll_decomposition_iMDSE_finite`, `integrableOn_Ioi_pointwiseMDSE`, `nll_decomposition_iMDSE_infinite_Ioi`, `nll_decomposition_iMDSE_infinite` |
| §2.2 Absorbing (masked) diffusion & time-free score reparameterization (`eq:time-free reparameterization`) | `Papers/arxiv_2510_24088/AbsorbingDiffusion.lean` | `absorbingTokenRate`, `isMarkovGenerator_transpose_absorbingTokenRate`, `absorbingForwardRate`, `isCTMCGenerator_absorbingForwardRate`, `absorbingDSERate`, `absorbingDSERate_eq_absorbingForwardRate`, `absorbingSeqKernel`, `maskedMarg`, `condTokenProb`, `timeFreeReparamScore_eq` |
| §2.2, §3.2 & App. C.2–C.3 Absorbing forward ODE and pointwise/integrated DSE–DCE equivalence (`lemma pointwise equivalence`, `theorem loss equivalence`, `eq:equivalence_asymtotic`) | `Papers/arxiv_2510_24088/MaskedEquivalence.lean` | `pointwiseDCE`, `totalDCE`, `scoreFromPredictor`, `pointwiseAbsorbingDSE`, `pointwiseAbsorbingDSE_eq_pointwiseDSE`, `hasDerivAt_absorbingSeqProb`, `pointwiseDSE_eq_pointwiseDCE`, `intervalIntegrable_totalDCE`, `totalDSE_eq_totalDCE`, `totalDSE_tendsto_totalDCE` |
| §3.2 DCE optimality, I-MDCE, and NLL decompositions (`theorem DCE optimum`, `corollary I-MDCE`, `corollary NLL DCE`) | `Papers/arxiv_2510_24088/MaskedDiffusion.lean` | `optimalCondPredictor`, `pointwiseMDCE`, `marginalMDCE`, `expectedDCE_optimalCondPredictor_le`, `expectedDCE_eq_marginalMDCE_iff`, `pointwise_iMDCE`, `marginal_iMDCE`, `intervalIntegrable_pointwiseMDCE_div`, `nll_decomposition_iMDCE_finite`, `nll_decomposition_iMDCE_full` |
| §4.1 & App. C.4 Time-free unconditional likelihood (`theorem NLL time-free`) | `Papers/arxiv_2510_24088/TimeFreeLikelihood.lean` | `beta_nat_sub_eq_harmonic_weight`, `sum_beta_proper_subsets`, `timeFreeMaskPMF`, `nll_timeFree` |
| §4.2 & App. C.5 Arbitrary conditioning and subsequence conditional likelihood (`theorem NLL conditional`, `corollary NLL conditional time-free`) | `Papers/arxiv_2510_24088/ConditionalLikelihood.lean` | `condGivenPMF`, `condTokenProbGiven`, `condTokenProb_condGivenPMF_eq`, `nll_conditioned_arbitrary`, `restrictSubseq`, `subseqMarginal`, `condSubseqProb`, `condSubseqPMF`, `nll_subseq_iMDCE`, `nll_conditioned_iMDCE`, `nll_conditional`, `nll_conditional_timeFree` |
| §4.3 & App. D.3 Coupled log-likelihood ratios, non-vacuity witnesses, and formalization notes counterexamples (`eq:ratio`) | `Papers/arxiv_2510_24088/LikelihoodRatio.lean` | `logLikelihoodRatio_timeFree`, `condLogLikelihoodRatio_timeFree`, `twoStateFlipRate`, `twoStateFlipKernel`, `witness_twoStateCTMC_iMDSE`, `binaryTwoTokenPMF`, `witness_binaryTwoToken_nonvacuous`, `binaryTwoTokenPMF_not_product`, `counterexample_pointwiseEquivalence_sigmaBar`, `counterexample_subseqLemma_cleanIndicator` |

See `## Formalization Notes` for formalization notes on statement discrepancies in `arXiv:2510.24088v1`.
