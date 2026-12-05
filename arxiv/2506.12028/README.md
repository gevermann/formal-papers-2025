# Rényi-Induced Information Geometry and Hartigan's Prior Family

Lean 4 formalization of Rebecca Maria Kuntz, Heinrich von Campe, and Björn Malte Schäfer, *Rényi-Induced Information Geometry and Hartigan's Prior Family* (`arXiv:2506.12028v1`, https://arxiv.org/abs/2506.12028).

## Formalization Notes

The notes below record three minor typographical discrepancies observed during formalization of Rebecca Maria Kuntz, Heinrich von Campe, and Björn Malte Schäfer, *Rényi-Induced Information Geometry and Hartigan's Prior Family* (`arXiv:2506.12028v1`, `renyi_volume_forms.tex`), together with their formal resolutions and compiling Lean counterexamples in `Papers/arxiv_2506_12028/VolumeFormsPriors.lean`.

### 1. Dual Star Typographical Duplication in the $\alpha \to -1$ Limit (`renyi_volume_forms.tex`, Section 2.4, lines 641–645; Section 4.3, line 949)

- **Source statement (`arXiv:2506.12028v1`)**:
  - In Section 2.4 (lines 641–645), the text prints
    $$\lim_{\alpha \to -1} {}^{(\alpha^*)}\nabla = {}^{(e)}\nabla + C = {}^{\mathrm{KL}}\nabla \quad \text{and} \quad \lim_{\alpha \to -1} {}^{(\alpha^*)}\nabla = {}^{(e)}\nabla = {}^{\mathrm{KL}^*}\nabla,$$
    duplicating the dual superscript $*$ on the first limit, whereas Section 2.6 (line 717) and Section 5 (line 1078) correctly identify $\alpha \to -1$ with the forward Kullback–Leibler geometry (${}^{(\alpha)}\nabla \to {}^{(m)}\nabla = {}^{\mathrm{KL}}\nabla$ and ${}^{(\alpha^*)}\nabla \to {}^{(e)}\nabla = {}^{\mathrm{KL}^*}\nabla$).
  - Similarly, in Section 4.3 (line 949), the prose states that in the limit $\alpha \to 1$ the $\alpha$-divergence recovers $D_{\mathrm{KL}}[\theta : \theta']$; under the convention $D_\alpha[\theta : \theta'] = \frac{4}{1-\alpha^2}\bigl(1 - \int p_\theta^{(1-\alpha)/2} p_{\theta'}^{(1+\alpha)/2}\,\mathrm{d}\mu\bigr)$ of Section 2.4, $\alpha \to -1$ recovers $D_{\mathrm{KL}}[\theta : \theta']$ while $\alpha \to 1$ recovers the reverse divergence $D_{\mathrm{KL}}[\theta' : \theta]$ (and swaps ${}^{(m)}\nabla$ with ${}^{(e)}\nabla$).
- **Counterexample (`erratum1_amari_dual_limit_counterexample` in `VolumeFormsPriors.lean`)**: On the 2-dimensional Bernoulli exponential family `bernoulliModel 2` at $\theta = (\log 2, 0)$, ${}^{(e)}\Gamma_{000}(\theta) = 0$ while $({}^{\mathrm{KL}}\Gamma)_{000}(\theta) = {}^{(m)}\Gamma_{000}(\theta) = -2/27 \neq 0$, so $\lim_{\alpha \to -1} ({}^{(\alpha^*)}\Gamma)_{000}(\theta) = 0 \neq ({}^{\mathrm{KL}}\Gamma)_{000}(\theta)$.
- **Formal resolution**: Formalized in `tendsto_amariDivergence_neg_one`, `tendsto_amariDivergence_one`, `tendsto_amariPrimalChristoffel1_neg_one`, `tendsto_amariDualChristoffel1_neg_one`, `tendsto_amariPrimalChristoffel1_one`, and `tendsto_amariDualChristoffel1_one` (`AlphaDivergence.lean`).

### 2. Coefficient of $C_{ijk}$ under Coordinate Rescaling $\theta^{i'} = \sqrt{\rho}\,\theta^i$ (`renyi_volume_forms.tex`, Section 2.6, lines 756–760)

- **Source statement (`arXiv:2506.12028v1`)**: Under the linear coordinate rescaling $\theta^{i'} = \sqrt{\rho}\,\theta^i$ ($\rho > 0$, $\rho \neq 1$), Section 2.6 writes
  $${}^{(\rho)}\Gamma_{i'j'k'} = \frac{1}{\rho^{3/2}} {}^{(\rho)}\Gamma_{ijk} = \frac{1}{\sqrt{\rho}} {}^{(e)}\Gamma_{ijk} + \frac{1 - \rho}{\sqrt{\rho}} C_{ijk}.$$
  Because ${}^{(\rho)}\Gamma_{ijk} = \rho\,{}^{(e)}\Gamma_{ijk} + \rho^2 C_{ijk}$, dividing by $\rho^{3/2}$ yields $\rho^{-1/2} {}^{(e)}\Gamma_{ijk} + \sqrt{\rho}\,C_{ijk}$; the expression with $(1 - \rho)/\sqrt{\rho}$ instead corresponds to $\rho^{-3/2} {}^{(\rho^*)}\Gamma_{ijk}$. The qualitative conclusion of Section 2.6—that the rescaled connection does not match Amari's $\alpha$-connection—remains valid in both cases.
- **Counterexample (`erratum2_coord_rescaling_counterexample` in `VolumeFormsPriors.lean`)**: On `bernoulliModel 2` at $\rho = 1/4$ and $\theta = (\log 2, 0)$ (where ${}^{(e)}\Gamma_{000}(\theta) = 0$ and $C_{000}(\theta) = -2/27$), $\rho^{-3/2} {}^{(\rho)}\Gamma_{000}(\theta) = -1/27 \neq -3/27 = \rho^{-1/2} {}^{(e)}\Gamma_{000}(\theta) + \frac{1-\rho}{\sqrt{\rho}} C_{000}(\theta)$.
- **Formal resolution**: Formalized in `coordRescale_renyi` (`RenyiGeometry.lean`).

### 3. Sign in the Summary Reparameterization $\rho(\alpha)$ (`renyi_volume_forms.tex`, Section 5, item 3, line 1080)

- **Source statement (`arXiv:2506.12028v1`)**: Section 5, item 3 (line 1080) writes $\rho(\alpha) = (1 + \alpha)/2$ for the reparameterization translating the canonical Rényi priors to Takeuchi–Amari's $\alpha$-priors, whereas Section 4.4 (lines 1028–1036, Eqs.–) derives $\rho(\alpha) = (1 - \alpha)/2$ (matching ${}^{(\rho)}\mathrm{cov}_e \sim (\det {}^{\mathrm{F}} g)^\rho = (\det {}^{\mathrm{F}} g)^{(1-\alpha)/2} = {}^{(\alpha)}\mathrm{cov}_e$ and ${}^{(\rho^*)}\mathrm{cov}_e \sim (\det {}^{\mathrm{F}} g)^{1-\rho} = (\det {}^{\mathrm{F}} g)^{(1+\alpha)/2} = {}^{(\alpha^*)}\mathrm{cov}_e$).
- **Counterexample (`erratum3_reparam_sign_counterexample` in `VolumeFormsPriors.lean`)**: On `bernoulliModel 2` at $\alpha = 1/2$ and $\theta = (\log 2, 0)$ (where $\det {}^{\mathrm{F}} g(\theta) = 1/18 \neq 1$), $\rho = (1 - \alpha)/2 = 1/4$ satisfies $\rho^{-1} {}^{(\rho)}\mathrm{cov}_e(\theta) = {}^{(\alpha)}\mathrm{cov}_e(\theta)$, whereas $\rho = (1 + \alpha)/2 = 3/4$ gives $\rho^{-1} {}^{(\rho)}\mathrm{cov}_e(\theta) = (1/18)^{3/4} \neq (1/18)^{1/4} = {}^{(\alpha)}\mathrm{cov}_e(\theta)$.
- **Formal resolution**: Formalized in `renyiCovolume_properties` (`VolumeFormsPriors.lean`).

## Source & Attribution

- **Title**: Rényi-Induced Information Geometry and Hartigan's Prior Family
- **Authors**: Rebecca Maria Kuntz, Heinrich von Campe, Björn Malte Schäfer
- **Source**: `arXiv:2506.12028v1` (https://arxiv.org/abs/2506.12028), `renyi_volume_forms.tex`
- **Copyright**: Copyright (c) 2025 Rebecca Maria Kuntz, Heinrich von Campe, Björn Malte Schäfer
- **License**: Creative Commons Attribution 4.0 International (CC BY 4.0, https://creativecommons.org/licenses/by/4.0/, legal code at https://creativecommons.org/licenses/by/4.0/legalcode), provided without warranties (CC BY 4.0 Section 5)
- **Adaptation Notice**: AI-generated Lean 4 formalization adapted from the source preprint; all mathematical definitions, derivations, and theorems were translated and proved in Lean 4. No endorsement by the original authors is implied.

## Scope

All results are proved in Lean 4 (`namespace Papers.arxiv_2506_12028`) under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with no external megatheorems and no unproven conjecture hypotheses.

The formalization covers all mathematical definitions, derivations, propositions, tables, and theorems across Sections 1–5 and Appendix A of `renyi_volume_forms.tex` on open parameter domains `Θ ⊆ EuclideanSpace ℝ (Fin n)` equipped with regular parametric statistical models `RegularStatisticalModel n Y μ`. Qualitative outlook discussions in Section 5 regarding future applications to estimator risk differences, Gaussian extremality, and Killing fields lie outside theorem scope.

## Module Structure

| Source Section | Lean Module | Key Declarations |
|:--- |:--- |:--- |
| Section 2.1 | `CoordinateCalculus.lean`, `OpenDomainGeometry.lean` | `coordPartial`, `coordPartial_log_det_eq_trace`, `openMatrixRiemannianMetric`, `openChristoffelConnection`, `areConjugateConnections_openChristoffelConnection_iff`, `openChristoffelConnection_eq_leviCivitaConnection` |
| Section 2.2 | `EguchiGeometry.lean` | `eguchiMetricMatrix`, `eguchiPrimalChristoffel1`, `eguchiDualChristoffel1`, `IsStatisticalDivergenceOn`, `eguchi_self_dual_of_symm` |
| Sections 1.1 & 2.3 | `StatisticalModels.lean`, `CanonicalFamilies.lean`, `KLDivergence.lean` | `RegularStatisticalModel`, `fisherMatrix`, `expChristoffel1`, `mixChristoffel1`, `amariChentsov1`, `ExponentialFamilyData`, `MixtureFamilyData`, `klDivergence`, `klDivergence_nonneg`, `eguchiMetricMatrix_klDivergence`, `klPrimalConnection_eq`, `klDualConnection_eq`, `kl_leviCivita_midpoint` |
| Section 2.4 | `AlphaDivergence.lean` | `powerIntegral`, `amariDivergence`, `amariDivergence_neg_param`, `amariDivergence_nonneg`, `eguchiMetricMatrix_amariDivergence`, `amariPrimalConnection_eq`, `amariDualConnection_eq_neg`, `amariPrimalConnection_zero_eq_leviCivita`, `tendsto_amariDivergence_neg_one`, `tendsto_amariDivergence_one` |
| Sections 2.5 & 2.6 | `RenyiGeometry.lean` | `renyiDivergence`, `renyiDivergence_nonneg`, `eguchiMetricMatrix_renyiDivergence`, `eguchiPrimalChristoffel1_renyiDivergence`, `eguchiDualChristoffel1_renyiDivergence`, `renyiPrimalConnection_alt_forms`, `renyiDualConnection_alt_forms`, `areConjugateConnections_renyiConnections`, `tendsto_renyiDivergence_one`, `renyiDualConnection_ne_neg_param`, `coordRescale_renyi`, `bhattacharyyaDistance`, `bhattacharyyaGeometry_eq` |
| Sections 3.1–3.3 | `LaplaceBeltrami.lean` | `connectionDiv`, `leviCivitaDiv_eq_metric_det`, `metricGrad`, `laplaceBeltrami`, `alphaDiv_eq`, `alphaLaplacian_eq`, `renyiLCDiv_eq_fisherLCDiv`, `renyiDualDivs_eq`, `renyiGrad_eq`, `renyiLaplacians_eq`, `renyiPrimalLaplacian_ne_alphaLaplacian` |
| Sections 4.1–4.4, Section 5 & Appendix A | `VolumeFormsPriors.lean` | `IsParallelCovolume`, `isParallelCovolume_riemannianCovolume`, `appendixA_exp_family_reduction`, `isParallelCovolume_alphaExp`, `isParallelCovolume_alphaMix`, `isParallelCovolume_renyiExp`, `isParallelCovolume_renyiMix`, `renyiCovolume_properties`, `hartiganPriorLogDeriv`, `IsHartiganPrior`, `renyiParallelCovolume_iff_hartiganPrior` |
