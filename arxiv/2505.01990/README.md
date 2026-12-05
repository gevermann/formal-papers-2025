# On optimal distinguishers for Planted Clique

Lean 4 (`v4.36.0`) formalization of *On optimal distinguishers for Planted Clique* by Ansh Nagda and Prasad Raghavendra (`arXiv:2505.01990v1`).

## Source & Attribution

- **Title**: *On optimal distinguishers for Planted Clique*
- **Author(s)**: Ansh Nagda, Prasad Raghavendra
- **Copyright**: Copyright © 2025 Ansh Nagda, Prasad Raghavendra (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2505.01990 (`arXiv:2505.01990v1`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Module Structure

All declarations live in `namespace Papers.arxiv_2505_01990` and are exported via the umbrella module [`Papers/arxiv_2505_01990.lean`](Papers/arxiv_2505_01990/). The formalization proves every claim in `arXiv:2505.01990` unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with the Planted Clique Hypothesis (`PlantedCliqueConjecture`, corresponding to `conj:planted`) passed explicitly as a `Prop` hypothesis wherever the paper assumes it.

| Module | Summary |
| --- | --- |
| `Defs.lean` | Finite-PMF moments, norms, variance, relative density, Markov pushforwards and noise operators, low-degree graph Fourier basis, Erdős–Rényi & Planted Clique models, vertex-resampling chains, uniform strict PPT `runDistinguisher`, and `PlantedCliqueConjecture`. |
| `Prelims.lean` | $L^p$ log-convexity (`log_convexity_L1_L2_L4`, `log_convexity_L2_L4_L8`), Paley–Zygmund anticoncentration, orthonormal characterization of `familyAdv`, reversible Markov eigenbasis decomposition, and Bonami hypercontractivity (via `Cslib.BitString.expect_pow_four_le`). |
| `Hypercontractivity.lean` | $p$-biased Fourier basis, Keevash–Lifshitz–Long–Minzer global $(2,4)$-hypercontractivity, symmetric $p$-biased hypercontractivity under $d \le m \min(p, 1-p)$, and the $p > 1/2$ counterexample. |
| `Reduction.lean` | High-degree part approximation (`claim_approx_high_degree_part`), reduction test analysis (`reductionTest_advantage_ge`), general amplification (`general_1_amplification`, `general_1_amplification_of_psd`), Boolean noise example, and negative-eigenvalue counterexample. |
| `VertexResampling.lean` | Graph Fourier basis orthonormality, exact eigenvalue action of `vertexResample` (`noiseOp_vertexResample_graphChi`), reversibility and PSDness of `permutedVertexResample`, planted-clique pushforward identity, and tractable low-degree basis. |
| `SmoothSGD.lean` | Smooth ReLU dual relaxations (`logisticSmooth`, `quadSmooth`), tilted PMFs, convex $L$-smooth gradient-norm decay, and finite-horizon SGD convergence with explicit initial-iterate radius $B \ge \|x_0 - \hat{x}\|_2$. |
| `LiftedSpace.lean` | Lifted planted-clique distribution `liftedPsi`, lifted resampling/permutation chains (`obs_equiv_planted`, `obs_equiv_noiseOp`), lifted Fourier basis, and orthogonal $W_{A,B}$ decomposition (`fact_sub_orth_orthogonal`, `fact_sub_orth_span`, `WLeq`, `WGt`). |
| `LiftedContraction.lean` | Unpermuted subspace contraction `claim_contr_noPerm`, permuted graded contraction (`claim_contr_WLeq`, `claim_contr_WGt`), and the permuted-$W_{A,B}$ counterexample. |
| `Anticoncentration.lean` | Low-degree anticoncentration (`claim_anti_low`), main planted-clique anticoncentration (`lemma_planted_clique_hyp`), and the unweighted prototype (`simplified_anticoncentration`). |
| `PPTBasics.lean` | Binary-search integer $b$-th root (`iroot`) and `PolyTimeApproximable` for $n^{\alpha-\beta}$ ($\alpha,\beta \in \mathbb{Q}$), block extraction for independent copies, Erdős–Rényi sampling, and TV-distance coupling bounds. |
| `PPTAmplify.lean` | Constant-advantage-to-high-probability amplification (`amplifyPlantedCliqueTest`, `not_plantedCliqueConjecture_of_infinitely_often_const_adv`) via independent planted-clique blocks and Chebyshev's inequality. |
| `PPTSampling.lean` | Uniform strict PPT Bernoulli vector sampling, planted-clique sampling, Fisher–Yates permutation sampling, and permuted vertex resampling (`pptPermutedVertexResample`). |
| `PPTReduction.lean` | Uniform strict PPT reduction distinguisher (`pptReductionTest`, `dist_runDistinguisher_pptReductionTest_le`) and exact edge-count distinguisher (`edgeCountTest`). |
| `PPTSGD.lean` | Quantized integer-arithmetic projected SGD (`pptRunSGD`, `isPPTOn_pptRunSGD`, `eval_pptRunSGD_eq`) implementing `claim_sgd` in uniform strict polynomial time. |
| `Hardcore.lean` | Dual minimax optimization, coercivity (`claim_optim_bound`), SGD dual optimality (`claim_sgd`), hardcore distribution existence (`general_2_hardcore`), and exact zero moment matching (`general_2_exact_zero_moment_match`). |
| `PPTHardcore.lean` | Uniform strict PPT rejection-sampling hardcore generator (`pptHardcoreSampler`, `eval_pptHardcoreSampler_props`). |
| `PPTCliqueSampler.lean` | Clique-support tracking through resampling/permutations and deterministic clique fallback (`pptHardcoreCliqueSampler`, `eval_pptHardcoreCliqueSampler_props`). |
| `Applications.lean` | Exact low-degree likelihood ratio (`claim_ldlr_exact`), exact Rademacher $L_1$ moment via Wallis' product (`claim_linear_symmetric`), extremal vertex threshold `minVerticesForEdges`, spectral inclusion (`fact_inclusion`), and Markov semigroup properties. |
| `EdgeCountOptimality.lean` | Uniform strict PPT vertex-symmetrization wrapper (`symmetrizeDistinguisher`) and the matching lower bound showing edge counting achieves optimal advantage $\frac{1}{\sqrt{\pi}} \frac{k^2}{n} (1 - o(1))$ (`remark_edge_count_optimality`). |
| `PerturbationTheorems.lean` | Full perturbation theorems (`thm_perturbation_full_of_polyTimeApproximable`, `thm_perturbation_full`, `thm_perturbation`), low-degree optimality (`cor_ldlr_value`), edge-count optimality (`thm_main_1`), and Hirahara–Nanashima (`thm_hirahara`). |
| `MomentMatching.lean` | Moment-matching planted-clique distributions: uniform strict PPT construction (`thm_intro_moment_match_ppt`) and exact zero-advantage existence (`thm_intro_moment_match`). |
| `MainTheorems.lean` | Main hard planted-clique distribution theorem (`thm_main_clique`) and unconditional non-degenerate joint-hypothesis non-vacuity witnesses for the main abstract theorems. |

## Conditional Hypotheses

- **Explicit conjecture hypotheses (Lean `Prop` binders, not kernel axioms)**: `Papers.arxiv_2505_01990.PlantedCliqueConjecture` (`conj:planted`, `intro.tex:18-21`), taken explicitly as a hypothesis in theorems assuming the Planted Clique Conjecture (`thm_perturbation_full_of_polyTimeApproximable`, `thm_perturbation_full`, `thm_perturbation`, `cor_ldlr_value`, `thm_main_1`, `thm_hirahara`, `thm_main_clique`).

## Formalization Notes

Three local statements in `arXiv:2505.01990` admit edge-case counterexamples as literally phrased; in each case, the paper's intended application lies strictly inside the repaired regime, so all downstream results remain valid without weakening. We record both a compiling counterexample `theorem` (under standard Lean axioms) and the repaired statement used downstream:

1. **Symmetric $p$-biased hypercontractivity (`lem:p-biased`, `prelims.tex:70-72`)**: The stated hypothesis $d \le mp$ omits the symmetry cap $p \le 1/2$. For $p > 1/2$, choosing $m = 1$, $d = 0$ is fine, while for $m = 2$, $d = 1$, and $p$ close to $1$, the $(2,4)$-ratio of the symmetric degree-$1$ function $\sum_i \chi_{\{i\}}$ diverges as $(1 - p)^{-1/2} \to \infty$ even though $d = 1 \le 2p$.
   - *Counterexample*: `Papers.arxiv_2505_01990.pBiased_symmetric_counterexample_gt_half` (`Hypercontractivity.lean`).
   - *Repair*: Requiring $d \le m \min(p, 1 - p)$ recovers the claimed $(2,4)$-hypercontractivity (`pBiased_symmetric_hypercontractivity`, `Hypercontractivity.lean`), which matches the paper's applications where $q = k/n \le 1/2$.
2. **Negative eigenvalues in the general amplification theorem (`thm:general-1`, `t2.tex:33-47`)**: The spectral condition is written $\lambda_{>\varepsilon}(T) \subseteq V$, which only constrains eigenvalues $\lambda > \varepsilon$ and allows negative eigenvalues $\lambda < -\varepsilon$ orthogonal to $V$. For a reversible non-PSD chain with eigenvalue $-1$ orthogonal to $V$, $T$ preserves the $L^2$-norm of the $-1$-eigenvector without lying in $V$, violating the perturbation conclusion.
   - *Counterexample*: `Papers.arxiv_2505_01990.general_1_counterexample_negative_eigenvalue` (`Reduction.lean`).
   - *Repair*: Replacing $\lambda_{>\varepsilon}(T) \subseteq V$ with the two-sided spectral condition `eigenspaceAbsGt M ε ≤ V` (all eigenvectors with $|\lambda| > \varepsilon$ lie in $V$) yields the full amplification theorem (`general_1_amplification`, `Reduction.lean`). For PSD reversible chains (including `permutedVertexResample` and `booleanNoiseChain`), `eigenspaceAbsGt` coincides with `eigenspaceGt` (`eigenspaceAbsGt_eq_eigenspaceGt_of_psd`, `Prelims.lean`; `general_1_amplification_of_psd`, `Reduction.lean`).
3. **Permuted lifted chain on individual $W_{A,B}$ subspaces (`claim:contr`, `anti.tex:60-62`)**: The proof states that the permuted lifted operator $T^*$ maps $W'_{A,B}$ into $W_{A,B}$. Because the vertex permutation in $T^*$ sends a fixed vertex subset $(A,B)$ to $(\pi(A),\pi(B))$, $T^*$ does not map an individual $W'_{A,B}$ into $W_{A,B}$ (for instance on $n = 3$ with $A = \{\{0, 1\}\}, B = \emptyset$).
   - *Counterexample*: `Papers.arxiv_2505_01990.claim_contr_counterexample_with_perm` (`LiftedContraction.lean`).
   - *Repair*: The unpermuted lifted operator $T^*_p$ maps $W'_{A,B} \to W_{A,B}$ with exact contraction $p^{|A|+|B|}$ (`claim_contr_noPerm`), and the permuted operator $T^*$ preserves the graded subspaces $W_{\le D}$ and $W_{> D}$ with contraction $p^D$ on $W_{> D}$ (`claim_contr_WLeq`, `claim_contr_WGt`, `LiftedContraction.lean`), which is all `claim_anti_low` and `lemma_planted_clique_hyp` require.

Minor presentation notes (no counterexample needed):
- In `thm:sgd` (`a1.tex:13-19`), the convergence rate depends on the initial distance $\|x_0 - \hat{x}\|_2$; `SmoothSGD.lean` exposes this bound explicitly as `B` (`sgd_convergence_finite`, `sgd_convergence_measure`), supplied by `claim_optim_bound` at $x_0 = 0$ in `Hardcore.lean`.
- In `anti.tex:101`, the normalization writes $(x_i - p)/\sqrt{p(1-p)}$ where the ambient clique density is $q$ rather than $p$; `LiftedSpace.lean` uses $q$ consistently.

## Claim-to-Declaration Mapping

| Source Label | Source Location | Lean Declaration | Module | Kind | Hypotheses / Notes | Status |
| --- | --- | --- | --- | --- | --- | --- |
| `conj:planted` | `intro.tex:18-21` | `PlantedCliqueConjecture` | `Defs.lean` | Definition | Uniform strict PPT distinguishers (`Cslib.Crypto.IsPPT`) | Formalized |
| `thm:hirahara` | `intro.tex:28-31` | `thm_hirahara` | `PerturbationTheorems.lean` | Theorem | Assumes `PlantedCliqueConjecture`; $k = n^{1/2-\alpha}$ | Formalized |
| `thm:main-1` | `intro.tex:85-88` | `thm_main_1` | `PerturbationTheorems.lean` | Theorem | Assumes `PlantedCliqueConjecture`; optimal edge-count upper bound | Formalized |
| `cor:ldlr-value` | `intro.tex:91-94`, `applications.tex:44-70` | `cor_ldlr_value` | `PerturbationTheorems.lean` | Corollary | Assumes `PlantedCliqueConjecture`; degree-$d$ LDLR optimality | Formalized |
| Optimality remark | `intro.tex:96-98` | `remark_edge_count_optimality` | `EdgeCountOptimality.lean` | Theorem | Unconditional lower bound for `edgeCountTest` | Formalized |
| `thm:perturbation` | `intro.tex:109-113` | `thm_perturbation` | `PerturbationTheorems.lean` | Theorem | Assumes `PlantedCliqueConjecture`; exponent $-\sqrt{2d}(\beta-\alpha)$ | Formalized |
| `thm:intro-moment-match` | `intro.tex:131-137`, `applications.tex:72-86` | `thm_intro_moment_match_ppt`, `thm_intro_moment_match` | `MomentMatching.lean` | Theorem | Unconditional uniform strict PPT ($\alpha \in \mathbb{Q}$) and exact zero-advantage existence ($\alpha \in \mathbb{R}$) | Formalized |
| `thm:main-clique` | `intro.tex:142-145`, `applications.tex:89-97` | `thm_main_clique` | `MainTheorems.lean` | Theorem | Assumes `PlantedCliqueConjecture`; uniform strict PPT sampler supported 100% on cliques of size $\ge \lceil n^{1/2-\alpha}\rceil$ | Formalized |
| `lemma:log-convexity` | `prelims.tex:8-11` | `log_convexity_L1_L2_L4`, `log_convexity_L2_L4_L8` | `Prelims.lean` | Lemma | $L^1$/$L^2$/$L^4$ and $L^2$/$L^4$/$L^8$ log-convexity | Formalized |
| `def:anticoncentration` | `prelims.tex:13-15` | `IsAnticoncentrated` | `Defs.lean` | Definition | $(\gamma, c)$-anticoncentration | Formalized |
| `lem:paley-zygmund` | `prelims.tex:17-19` | `paley_zygmund_anticoncentrated`, `paley_zygmund_anticoncentrated_sharp` | `Prelims.lean` | Lemma | Both paper constant $1/(4C)$ and sharp $(1-c^2)^2/C$ | Formalized |
| Pointwise product | `prelims.tex:21-23` | `pointwiseProd`, `pointwisePow` | `Defs.lean` | Definition | Submodule pointwise products and powers | Formalized |
| `claim:ldlr-expression` | `prelims.tex:36-38` | `familyAdv_eq_sqrt_sum_sq` | `Prelims.lean` | Claim | Exact $\sqrt{\sum_i (\mathbb{E}_P[e_i] - \mathbb{E}_N[e_i])^2}$ formula | Formalized |
| Reversible spectral fact | `prelims.tex:54-56` | `reversible_markov_eigenbasis` | `Prelims.lean` | Theorem | Orthonormal eigenbasis of reversible finite Markov chains | Formalized |
| `lem:bonami` | `prelims.tex:64-67` | `bonami_lemma_l4`, `bonami_lemma_l8_l4` | `Prelims.lean` | Lemma | Reuses `Cslib.BitString.expect_pow_four_le` | Formalized |
| `lem:p-biased` | `prelims.tex:70-72` | `pBiased_symmetric_hypercontractivity`, `pBiased_symmetric_counterexample_gt_half` | `Hypercontractivity.lean` | Lemma | Repaired with $d \le m \min(p, 1-p)$; see Formalization Notes | Formalized (repaired) |
| Random graph models | `prelims.tex:90-97` | `erdosRenyi`, `plantedClique`, `plantedCliqueK` | `Defs.lean` | Definition | $G(n,1/2)$ and $G(n,1/2,k)$ on `GraphBits n` | Formalized |
| `fact:eigen` | `planted_clique.tex:36-38` | `noiseOp_vertexResample_graphChi` | `VertexResampling.lean` | Fact | Eigenvalue $p^{|V(H)|}$ on graph Fourier characters | Formalized |
| `cref:simplified-anticoncentration` | `planted_clique.tex:90-92` | `simplified_anticoncentration` | `Anticoncentration.lean` | Theorem | Unweighted hypercube anticoncentration prototype | Formalized |
| `def:tractable-subspace` | `t2.tex:13-20` | `TractableBasis`, `lowDegTractableBasis` | `Defs.lean`, `PPTReduction.lean` | Definition | $q$-tractable orthonormal basis + low-degree graph instantiation | Formalized |
| `thm:general-1` | `t2.tex:33-47` | `general_1_amplification`, `general_1_amplification_of_psd`, `isPPT_pptReductionTest`, `general_1_counterexample_negative_eigenvalue` | `Reduction.lean`, `PPTReduction.lean` | Theorem | Repaired with `eigenspaceAbsGt` (equivalent for PSD chains) + uniform strict PPT realization | Formalized (repaired) |
| `claim:approx-high-degree-part` | `t2.tex:56-65`, `a2.tex` | `claim_approx_high_degree_part`, `approxHighDegree_l1_error` | `Reduction.lean` | Claim | $L^1$ approximation of $T(\Pi_{V^\perp} f)$ | Formalized |
| `thm:general-2` | `t1.tex:6-20`, `t1.tex:28` | `general_2_hardcore`, `general_2_exact_zero_moment_match`, `isPPTOn_pptHardcoreSampler`, `eval_pptHardcoreSampler_props` | `Hardcore.lean`, `PPTHardcore.lean` | Theorem | Statistical hardcore lemma, exact zero moment match, and uniform strict PPT rejection sampler | Formalized |
| `claim:sgd` | `t1.tex:59-63` | `claim_sgd`, `isPPTOn_pptRunSGD`, `eval_pptRunSGD_eq` | `Hardcore.lean`, `PPTSGD.lean` | Claim | Dual gradient norm decay + uniform strict PPT integer SGD | Formalized |
| `claim:optim-bound` | `t1.tex:67-69` | `claim_optim_bound` | `Hardcore.lean` | Claim | Dual optimizer norm bound $\|w^*\|_2 \le 4c + 1$ | Formalized |
| Permuted vertex resampling | `anti.tex:6-17` | `vertexResample`, `permuteChain`, `permutedVertexResample` | `VertexResampling.lean` | Definition | $M_p^{\mathrm{sym}}$ Markov chain | Formalized |
| `lemma:planted-clique-hyp` | `anti.tex:21-23` | `lemma_planted_clique_hyp` | `Anticoncentration.lean` | Lemma | Anticoncentration under `permutedVertexResample` | Formalized |
| `obs:equiv` | `anti.tex:44-46` | `obs_equiv_planted`, `obs_equiv_noiseOp` | `LiftedSpace.lean` | Observation | Lifted-space pushforward and noise-operator intertwining | Formalized |
| `fact:sub-orth` | `anti.tex:54-56` | `fact_sub_orth_orthogonal`, `fact_sub_orth_span` | `LiftedSpace.lean` | Fact | Orthogonal decomposition into $W_{A,B}$ subspaces | Formalized |
| `claim:contr` | `anti.tex:60-62` | `claim_contr_noPerm`, `claim_contr_WLeq`, `claim_contr_WGt`, `claim_contr_counterexample_with_perm` | `LiftedContraction.lean` | Claim | Repaired via unpermuted $T^*_p$ on $W_{A,B}$ and permuted $T^*$ on $W_{\le D}, W_{> D}$ | Formalized (repaired) |
| `claim:anti-low` | `anti.tex:64-66`, `anti.tex:127-129` | `claim_anti_low` | `Anticoncentration.lean` | Claim | Anticoncentration of $W_{\le D}$ functions via hypercontractivity | Formalized |
| `thm:perturbation-full` | `applications.tex:8-13` | `thm_perturbation_full_of_polyTimeApproximable`, `thm_perturbation_full` | `PerturbationTheorems.lean` | Theorem | Assumes `PlantedCliqueConjecture`; sharp `minVerticesForEdges d` exponent | Formalized |
| `fact:inclusion` | `applications.tex:26-28` | `fact_inclusion`, `fact_inclusion_permutedVertexResample` | `Applications.lean`, `VertexResampling.lean` | Fact | Spectral inclusion into `lowDegreeGraphs n d` | Formalized |
| `claim:ldlr-exact` | `applications.tex:46-48`, `a3.tex` | `claim_ldlr_exact`, `familyAdv_plantedClique_lowDegreeGraphs_bounds` | `Applications.lean` | Claim | Exact asymptotic LDLR $\sim k^{2d}/(\sqrt{2^d d!}\, n^d)$ | Formalized |
| `claim:linear-symmetric` | `applications.tex:54-56` | `claim_linear_symmetric`, `sqrt_var_proj_deg1_le_of_vertexSymmetric` | `Applications.lean` | Claim | Exact $\sqrt{2/\pi}$ upper bound on symmetric degree-1 projections | Formalized |
| `thm:sgd` & smoothness lemma | `a1.tex:13-19`, `a1.tex:40-42` | `smooth_convex_grad_norm_sq_le`, `sgd_convergence_finite`, `sgd_convergence_measure` | `SmoothSGD.lean` | Theorem | $L$-smooth convex gradient bound and finite-horizon SGD rate | Formalized |
| Non-vacuity witnesses | — | `nonvacuity_general_1_amplification`, `nonvacuity_general_2_hardcore`, `nonvacuity_lemma_planted_clique_hyp` | `MainTheorems.lean` | Theorem | Unconditional non-degenerate witnesses on intended finite domains | Formalized |
