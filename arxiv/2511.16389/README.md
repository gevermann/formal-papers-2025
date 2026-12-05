# Bias Reduction for Nonparametric Estimators Applied to Functional Data Analysis (`arXiv:2511.16389`)

Lean 4 formalization of *Bias Reduction for nonparametric Estimators applied to functional Data
Analysis* by Melanie Birke and Tim Greger (`arXiv:2511.16389`, v1, 20 November 2025).

## Formalization Notes

While formalizing Melanie Birke and Tim Greger, *Bias Reduction for nonparametric Estimators applied
to functional Data Analysis* (`arXiv:2511.16389`, v1; archived source
`biasreduct_check.2_eingereicht.tex`), six literal mathematical
discrepancies and three minor typographical/numbering items were identified. Each substantive
discrepancy is accompanied by a proved counterexample under standard Lean axioms in
`Papers/arxiv-2511.16389/ErrataAndWitnesses.lean` and a sharp repaired theorem in the corresponding
module.

### 1. Substantive Mathematical Discrepancies (with Proved Counterexamples)

### 1.1 Unbounded $n$-Dependent OLS Weights in Theorem 2.1 (`biasreduct_check.2_eingereicht.tex:242-264`)
- **Source statement**: Theorem 2.1 (`th:biasred_general`, lines 242--253) allows general
  sample-size-dependent bandwidth vectors $h_i = h_i(n)$ so that the OLS weight vector
  $g_{\cdot,1} = g_{\cdot,1}(n)$ depends on $n$, and concludes in line 263 that
  $\sum_{i=1}^B g_{i,1}(n) o(h_{\max}(n)) = o(h_{\max}(n))$ without assuming $g_{\cdot,1}(n) = O(1)$
  (near-collinear bandwidth choices $h_1(n), h_2(n)$ make $g_{i,1}(n)$ diverge).
- **Lean counterexample**: `Papers.arxiv_2511_16389.erratum1_unbounded_ols_weights_blowup`
  constructs $B = 2$ bandwidth sequences $h_1(n) = n^{-1}$ and
  $h_2(n) = n^{-1} + n^{-3}$ ($n \ge 1$) with $o(h_{\max}(n))$ remainders
  $\delta_1(n) = n^{-3/2}$, $\delta_2(n) = 0$, where $g_{1,1}(n) = 1 + n^2$ and the weighted
  remainder $n^{1/2} + n^{-3/2}$ diverges to $+\infty$.
- **Repaired formalization**: `Papers.arxiv_2511_16389.integral_biasReducedEstimator_sub` proves
  the exact finite-sample algebraic cancellation identity without extra hypotheses, and
  `Papers.arxiv_2511_16389.bias_biasReducedEstimator_isLittleO` adds the minimal bounded-weights
  condition `(fun n ↦ olsBiasWeight (biasDesignMatrix ℓ (h n)) i) =O[atTop] (fun _ ↦ (1 : ℝ))`
  (automatically satisfied by the constant-$C$ bandwidths $h_i(n) = C_i h_0(n)$ used throughout
  Sections 3--4, as proved in `bias_biasReducedEstimator_proportional_isLittleO` and
  `oneParamWeight_mul_const`).

### 1.2 Boundary Term and Derivative Sign in $M_{3,\chi}$ (`biasreduct_check.2_eingereicht.tex:397, 743`)
- **Source statement**: In Theorem 3.3 (`TheoBias`, line 397) and Appendix A.1 (Proof of
  Theorem 3.3 and Corollary 3.4, `biasreduct_check.2_eingereicht.tex:743`), the second-order
  small-ball kernel moment is printed
  as $M_{3,\chi} = \int_0^1 \frac{\mathrm{d}}{\mathrm{d}s}(s^2 K(s))\,\tau_0(s)\,\mathrm{d}s$. For
  kernels with $K(1) > 0$ (required by Assumption $A_3$, line 326), integration by parts on
  $s^2 K(s) = 1^2 K(1) - \int_s^1 (u^2 K'(u) + 2 u K(u))\,\mathrm{d}u$ yields a boundary term
  $K(1)$ and a minus sign:
  $$M_{3,\chi}^{\mathrm{corr}} = K(1) - \int_0^1 (s^2 K'(s) + 2 s K(s)) \tau_0(s)\,\mathrm{d}s.$$
- **Lean counterexample**: `Papers.arxiv_2511_16389.erratum2_momentThree_sign_and_boundary`
  proves that for the Assumption-$A_3$ kernel $K(t) = (2 - t)\mathbf{1}_{[0,1]}(t)$ and
  $\tau_0(s) = s$, the true limit of $\mathbb{E}[(\|X_0 - \chi\| / h)^2 K(\|X_0 - \chi\| / h)] /
  L_\chi(h)$ equals $5/12$, whereas the displayed integral equals $7/12 \ne 5/12$.
- **Repaired formalization**: `Papers.arxiv_2511_16389.kernelMomentThree` defines
  $M_{3,\chi}^{\mathrm{corr}}$, and `tendsto_integral_sq_norm_mul_kernel_div_smallBallProb` in
  `SmallBallMoments.lean` proves convergence to `kernelMomentThree K τ₀`.

### 1.3 Integration Domain and Product Rule in Cross-Moment $M_{2, i_1, i_2, \chi}$ (`biasreduct_check.2_eingereicht.tex:461, 839-849`)
- **Source statement**: In compiled Theorem 3.8 (`TheoVar`, line 461) and Appendix A.2
  (lines 839--849), the cross-bandwidth kernel moment is written as
  $K(1) K(C_{i_1} / C_{i_2}) - \int_0^1 K'(s) K(s C_{i_1} / C_{i_2}) \tau_0(s)\,\mathrm{d}s$.
  When $C_{i_1} > C_{i_2}$, $K(s C_{i_1} / C_{i_2})$ vanishes at $s = C_{i_2} / C_{i_1} < 1$, and
  differentiating $s \mapsto K(s) K(s r)$ ($r = C_{i_1} / C_{i_2}$) requires the full product rule
  $K'(s) K(s r) + r K(s) K'(s r)$ over $[0, \min(1, 1/r)]$:
  $$M_{2, i_1, i_2, \chi}^{\mathrm{corr}} = K(u) K(u r) \tau_0(u) -
    \int_0^u \bigl(K'(s) K(s r) + r K(s) K'(s r)\bigr) \tau_0(s)\,\mathrm{d}s, \quad
    u = \min(1, C_{i_2} / C_{i_1}).$$
- **Lean counterexample**: `Papers.arxiv_2511_16389.erratum3_crossMomentTwo_support_and_product_rule`
  proves that for $K(t) = (2 - t)\mathbf{1}_{[0,1]}(t)$, $C_1 = 1$, $C_2 = 2$, and $\tau_0(s) = s$,
  the true cross-moment limit is $4/3$, whereas the displayed formula evaluates to $5/24 \ne 4/3$.
- **Repaired formalization**: `Papers.arxiv_2511_16389.kernelCrossMomentTwo` and
  `tendsto_integral_kernel_mul_kernel_div_smallBallProb` (`SmallBallMoments.lean`) establish the
  exact cross-moment limit for all bandwidth pairs $(C_{i_1}, C_{i_2})$.

### 1.4 Linear vs. Quadratic $b$-Column in Design Matrix $H_2$ (`biasreduct_check.2_eingereicht.tex:375-379, 424-431`)
- **Source statement**: In Section 3.2 (lines 375--379), the two-parameter design matrix $H_2$ places
  linear secondary bandwidths $b_{i,2}$ in its third column, while Corollary 3.4 ($j = 2$, lines
  424--431) uses $g_{\cdot,2}$ to annihilate the quadratic Parzen--Rosenblatt smoothing bias
  $\frac{1}{2} b_i^2 \partial_y^2 f(\chi, y) \int t^2 K_0(t)\,\mathrm{d}t$. Annihilating $b_i^2$
  requires $b_i^2$ (i.e., $(C'_i)^2 b_0(n)^2$) in the third column of $H_2$.
- **Lean counterexample**: `Papers.arxiv_2511_16389.erratum4_H2_linear_b_fails_quadratic_annihilation`
  proves that for $B = 3$, $C = (1, 2, 3)$, and $C' = (1, 2, 4)$, the linear-$b$ OLS weights give
  $\sum_{i=1}^3 g_i^{\mathrm{lin}} (C'_i)^2 = -2 \ne 0$, whereas `twoParamWeight C C'` satisfies
  $\sum_{i=1}^3 g_{i,2} (C'_i)^2 = 0$.
- **Repaired formalization**: `Papers.arxiv_2511_16389.twoParamSqDesignMatrix` and
  `twoParamWeight` place $(C'_i)^2$ in the third column, yielding exact simultaneous cancellation of
  the $O(h_0(n))$ functional bias and the $O(b_0(n)^2)$ smoothing bias in
  `bias_biasReducedDensTwoParamEst`.

### 1.5 Sign of $\sum_{i=1}^B g_{i,1} h_i^2$ in Appendix A.1 (`biasreduct_check.2_eingereicht.tex:752`)
- **Source statement**: Line 752 asserts $\sum_{i=1}^B g_{i,1} h_i^2 > 0$. In fact, for distinct
  strictly positive bandwidths $h_i > 0$, OLS intercept/slope orthogonality forces
  $\sum_{i=1}^B g_{i,1} h_i^2 < 0$ (by Cauchy--Schwarz on $\bar{h}^2 < \overline{h^2}$).
- **Lean counterexample & general theorem**: `Papers.arxiv_2511_16389.erratum5_sum_g_mul_h_sq_negative`
  evaluates $\sum_{i=1}^2 g_{i,1} h_i^2 = -2 < 0$ for $h = (1, 2)$, and
  `Papers.arxiv_2511_16389.sum_oneParamWeight_mul_sq_neg` proves strict negativity for every
  non-constant positive vector $C \in (0, \infty)^B$.

### 1.6 Pointwise vs. Asymptotic Fourth-Moment Lyapunov Condition in Theorem 3.9 (`TheoAsymNorm`, `biasreduct_check.2_eingereicht.tex:476, 862`)
- **Source statement**: Compiled Theorem 3.9 (`TheoAsymNorm`, line 476) states only
  $\mathbb{E}[|\Phi_n(Y_1)|^4] < \infty$ for each fixed $n \in \mathbb{N}$ when invoking Lyapunov's
  CLT with $\delta = 2$ (line 862). When $\Phi_n$ depends on $n$ (specifically
  $\Phi_n(u) = b_n^{-1} K_0((y - u) / b_n)$ in conditional density estimation), finiteness for each
  $n$ does not prevent the Lyapunov ratio $\asymp (n b_n L_\chi(h_0(n)))^{-1}$ from diverging if
  $n b_n L_\chi(h_0(n)) \not\to \infty$.
- **Lean counterexample**: `Papers.arxiv_2511_16389.erratum6_global_fourth_moment_insufficient`
  constructs $b_n = (n + 1)^{-2}$ and $L_n = (n + 1)^{-1/2}$ with $n L_n \to \infty$ and
  $\Phi_n \in L^4(\mathbb{R})$ for every $n$, while $(n b_n L_n)^{-1} \to +\infty$.
- **Repaired formalization**: `tendstoInDistribution_biasReducedEst` (`AsymptoticNormality.lean`)
  uses the sharp local fourth-moment Lyapunov decay condition
  $(n L_\chi(h_0(n))^2 D_{\Phi,n}(\chi)^2)^{-1} \int_{\{\|X_0 - \chi\| \le C_{\max} h_0(n)\}}
  |\Phi_n(Y_0)|^4\,\mathrm{d}P \to 0$, which reduces automatically to $\mathbb{E}[|Y_0|^4 \dots]$
  for $n$-independent $\Phi$ (`tendstoInDistribution_biasReducedRegEst`,
  `tendstoInDistribution_biasReducedCdfEst`) and to $n b_n L_\chi(h_0(n)) \to \infty$ for
  conditional density estimation (`tendstoInDistribution_biasReducedDensEst`).

### 2. Minor Typographical and Regularity Notes

1. **Shared theorem counter shift after Lemma 3.6 (`biasreduct_check.2_eingereicht.tex:176-179, 449, 790, 857, 872`)**:
   Because `\newtheorem{rem}[theo]{Remark}` shares the `theo` counter and lines 449--452 contain an
   unlabeled `rem` (compiled Remark 3.7), compiled Theorems 3.8--3.12 correspond to hardcoded
   Appendix A headings "Theorem 3.7"--"Theorem 3.11".
2. **Scale parameter $d_{\Phi,n}$ in Section 3.4 (`biasreduct_check.2_eingereicht.tex:515, 520, 530`)**:
   Line 515 writes $d_{\Phi,n} = 1/b$ in prose, whereas substituting into
   $(n d_{\Phi,n} \ell(h_0))^{-1}$ in line 520 to obtain $(n b \ell(h_0))^{-1}$ in line 530 uses
   $d_{\Phi,n} = b$ (matching Ferraty and Vieu's Bernstein moment parameter $d_n = b_n$ in
   `condDensity_kernel_condExp_bounds`).
3. **Explicit small-ball annulus and ratio regularity in Appendix A.4 (`ProofGKR`, `biasreduct_check.2_eingereicht.tex:493-497, 886-898`)**:
   In `ProofGKR`, bounding $T_2(\chi) = O(h_0(n)^2)$ uniformly over $\chi \in S_{\mathcal{E}}$
   and controlling $\varepsilon$-net discretizations of $K(\|X_k - \chi\| / h)$ when $K(1) > 0$
   implicitly use uniform $O(h)$ convergence of the first-order small-ball moment ratio and local
   small-ball annulus Lipschitz control $L_\chi(h + \delta) - L_\chi(h - \delta) \le
   C_{\mathrm{ann}} (\delta / h) \ell(h)$. These are stated explicitly in
   `UniformSmallBallRegularity`, `UniformFunctionalBiasExpansion`, and `UniformJointBiasExpansion`,
   and witnessed on infinite-dimensional $\ell^2(\mathbb{N})$ in `l2_uniform_predicates_witness`.
4. **Additional regularity and cross-term side conditions**:
   - **Mixed bandwidth cross-term in Lemma 3.6 (`bias_biasReducedDensTwoParamEst`, `BiasReducedBias.lean`)**:
     In addition to the $O(h_0^2)$ and $O(b_0^4)$ terms, the two-parameter Taylor expansion of the
     conditional density estimator produces a mixed $h_0 b_0^2$ cross-term controlled by
     `h_hb_o : (fun n ↦ L_2 * (h_0 n * b_0 n ^ 2)) =o[atTop] (fun n ↦ h_0 n ^ 2 + b_0 n ^ 4)`
     (automatically satisfied whenever $L_2 = 0$, $b_0 = O(h_0)$, or $h_0 = O(b_0^2)$).
   - **Neighborhood domination of $R_n$ in Theorem 3.10 (`uniformRate_biasReducedFunctionalEst`, `UniformRates.lean`)**:
     To transfer the uniform first-order remainder control of $R_n$ from small balls around $\chi$
     to the global rate, `uniformRate_biasReducedFunctionalEst` explicitly states the neighborhood
     domination hypothesis `hR_dom` on $R_n$ over $S_{\mathcal{E}}$.
   - **Global Lipschitz continuity of $K_0$ in Theorem 3.12 (`uniformRate_biasReducedDensEst`, `UniformJointRates.lean`)**:
     While Theorem 3.12 (`GLTD`) in the source text states only that $K_0$ is bounded (Assumption
     $A_5$ already assumes $K_0$ is Lipschitz on $[-1, 1]$), the $y$-grid discretization over
     $S_{\mathbb{R}}$ in `ProofGKR` requires global Lipschitz continuity of $K_0$
     (`hK₀_lip : LipschitzWith L_K0 K_0`) so that $K_0((y - Y_k)/b_n)$ varies
     Lipschitz-continuously across grid points when $K_0$ has a jump at $\pm 1$.

## Source & Attribution

- **Title**: *Bias Reduction for nonparametric Estimators applied to functional Data Analysis*
- **Authors**: Melanie Birke and Tim Greger
- **Copyright**: Copyright (c) 2025 the authors (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2511.16389 (`arXiv:2511.16389`, v1, `math.ST`, 20 November 2025;
  LaTeX source archived in `biasreduct_check.2_eingereicht.tex`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0)
  (https://creativecommons.org/licenses/by/4.0/, legal code:
  https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of
  CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` (including
  `## Formalization Notes`) are an AI-generated mathematical formalization adapted from the source paper.
  Mathematical statements and proofs were translated and formalized in Lean 4, including explicit
  counterexamples and sharp repairs for six literal discrepancies documented in `README.md` (`## Formalization Notes`). No
  endorsement by or affiliation with the original authors or copyright holders is implied.

## Module Overview

1. `FunctionalKernelDefs.lean`: Banach-space Nadaraya--Watson functional estimator
   `functionalKernelEst` and its specializations `regKernelEst`, `cdfKernelEst`, and
   `densKernelEst`; conditional mean, radial difference, and conditional variance version predicates
   (`IsCondMeanVersion`, `IsCondRadialDiff`, `IsCondVarVersion`); kernel classes
   `IsOneSidedKernel` and `IsSecondOrderSymmKernel`; `BandwidthSmallBallCond`; and small-ball kernel
   moment constants `kernelMomentZero`, `kernelMomentOne`, `kernelMomentThree`, and
   `kernelCrossMomentTwo`.
2. `SmallBallMoments.lean`: Fubini small-ball integral identities and dominated convergence limits
   for $\mathbb{E}[K(\|X_0 - \chi\| / h)] / L_\chi(h) \to M_{1,\chi}$,
   $\mathbb{E}[(\|X_0 - \chi\| / h) K(\|X_0 - \chi\| / h)] / L_\chi(h) \to M_{0,\chi}$,
   $\mathbb{E}[(\|X_0 - \chi\| / h)^2 K(\|X_0 - \chi\| / h)] / L_\chi(h) \to M_{3,\chi}^{\mathrm{corr}}$,
   and cross-bandwidth product integrals converging to $M_{2, i_1, i_2, \chi}^{\mathrm{corr}}$.
3. `GeneralBiasReduction.lean`: Abstract Schucany--Sommers / Bierens OLS bias-reduction scheme in
   arbitrary dimension $B$ (Theorem 2.1, `th:biasred_general`), specialized one-parameter
   and two-parameter OLS weight vectors `oneParamWeight` and `twoParamWeight`, bandwidth-rescaling
   invariance, and $L^2$ weight-norm analysis (Remark 3.5, `rem:Bchoice`).
4. `SingleBandwidthBias.lean`: Exponential Bernstein concentration for the empirical kernel sum,
   deterministic-denominator Nadaraya--Watson bias replacement, and first-order radial small-ball
   expansion.
5. `SingleBandwidthSpecializations.lean`: Single-bandwidth asymptotic bias theorem (Theorem 3.1,
   `Ferraty07T1`) and Parzen--Rosenblatt second-order Taylor convolution expansion for
   conditional densities.
6. `SingleBandwidthCorollaries.lean`: Single-bandwidth bias expansions for functional regression,
   conditional CDF, and double-kernel conditional density estimators (Corollary 3.2).
7. `BiasReducedBias.lean`: Second-order radial small-ball Taylor expansion (Lemma 3.6,
   `lemma`), general one-parameter and two-parameter OLS bias-reduced expansions
   (Theorem 3.3, `TheoBias`), and specializations to regression, conditional CDF, and
   conditional density estimation (Corollary 3.4, `cor:biasred`).
8. `BiasReducedVariance.lean`: Effective bias-reduced sample weights `biasReducedKernelWeight`,
   weighted-sum estimator identity, and finite-sample law-of-total-variance decomposition.
9. `BiasReducedVarianceHelpers.lean`: Exponential-decay helpers, single-bandwidth $L^2$ convergence
   of empirical sample weights to deterministic-denominator oracle weights, and asymptotic
   convergence of the normalized conditional-variance term (`condVar_term_tendsto`).
10. `BiasReducedVarianceAsymptotics.lean`: Negligibility of the conditional-mean variance term,
    general asymptotic variance theorem (compiled Theorem 3.8 / Appendix Theorem 3.7,
    `TheoVar`), and specializations to regression, conditional CDF, and conditional density
    estimators.
11. `AsymptoticNormalityHelpers.lean`: Asymptotic normality constants `asymNormVarFactor` and
    `asymNormBiasCoeff`, oracle-weight variance convergence, and fourth-moment Lyapunov decay.
12. `AsymptoticNormality.lean`: Deterministic-denominator Slutsky replacement in probability and
    pointwise asymptotic normality of bias-reduced functional estimators (compiled Theorem 3.9 /
    Appendix Theorem 3.8, `TheoAsymNorm`).
13. `AsymptoticNormalitySpecializations.lean`: Instantiations of Theorem 3.9 (`TheoAsymNorm`) for
    one-parameter OLS weights and specializations to regression, conditional CDF, and conditional
    density estimators.
14. `EntropyConcentration.lean`: Ferraty--Vieu almost complete convergence
    (`TendstoAlmostCompletely`, `IsBigOAlmostCompletely`), Kolmogorov $\varepsilon$-entropy
    `kolmogorovEntropy`, `UniformSmallBallControl`, and Bernstein empirical concentration.
15. `UniformConcentration.lean`: Bias-reduced estimator wrappers (`biasReducedFunctionalEst`,
    `biasReducedRegEst`, `biasReducedCdfEst`, `biasReducedDensEst`), uniform regularity predicates
    `UniformSmallBallRegularity` and `UniformFunctionalBiasExpansion`, and Kolmogorov-entropy net
    concentration over $S_{\mathcal{E}} \times G_n$.
16. `UniformRates.lean`: Uniform $O(h_0(n)^2)$ bias cancellation (`uniform_bias_bound_T2`), general
    uniform almost complete convergence over $S_{\mathcal{E}}$ (compiled Theorem 3.10 / Appendix
    Theorem 3.9, `GKT`), and fixed-$y$ specializations to regression, conditional CDF, and
    conditional density estimators.
17. `UniformJointRates.lean`: `UniformJointBiasExpansion`, monotone $y$-grid bracketing for
    conditional CDFs (compiled Theorem 3.11 / Appendix Theorem 3.10, `GLTVF`), and
    Lipschitz $y$-grid discretization for conditional densities (compiled Theorem 3.12 / Appendix
    Theorem 3.11, `GLTD`).
18. `ErrataAndWitnesses.lean`: Six proved standard-Lean-axioms counterexamples to literal typos/gaps
    in the source manuscript together with concrete infinite-dimensional $\ell^2(\mathbb{N})$
    producer witnesses (`l2_joint_intended_domain_witness`, `l2_uniform_predicates_witness`)
    instantiating every custom regularity predicate in the package.

## Source-to-Lean Correspondence

*Note on numbering*: In `biasreduct_check.2_eingereicht.tex` (lines 176--179), `rem` shares the
`theo` counter. Because lines 449--452 contain an unlabeled `rem` environment (compiled Remark 3.7),
compiled theorem numbers after Lemma 3.6 are shifted by $+1$ relative to the hardcoded Appendix A
subsection headings (`lines 790, 857, 872`). Both numbers are listed below.

| Source Item (`biasreduct_check.2_eingereicht.tex`) | Lean Module | Main Declaration(s) |
|---|---|---|
| Section 2, OLS weights $g_{\cdot,1}$, Eq. `eq:biasred_est` (L214--241) | `GeneralBiasReduction.lean` | `biasDesignMatrix`, `olsBiasWeight`, `biasReducedEstimator`, `sum_olsBiasWeight_biasDesignMatrix_eq_one`, `sum_olsBiasWeight_biasDesignMatrix_mul_eq_zero` |
| Theorem 2.1 (`th:biasred_general`, L242--264) | `GeneralBiasReduction.lean` | `integral_biasReducedEstimator_sub`, `bias_biasReducedEstimator_isLittleO`, `bias_biasReducedEstimator_proportional_isLittleO` |
| Section 3.1, estimators & Assumptions $A_0$--$A_5$ (L266--336) | `FunctionalKernelDefs.lean` | `functionalKernelEst`, `regKernelEst`, `cdfKernelEst`, `densKernelEst`, `IsCondMeanVersion`, `IsCondRadialDiff`, `IsCondVarVersion`, `IsOneSidedKernel`, `IsSecondOrderSymmKernel`, `BandwidthSmallBallCond` |
| Theorem 3.1 (`Ferraty07T1`, L338--346) | `SingleBandwidthSpecializations.lean` | `bias_functionalKernelEst` |
| Corollary 3.2 (unlabeled `cor`, L348--362) | `SingleBandwidthCorollaries.lean` | `bias_regKernelEst`, `bias_cdfKernelEst`, `bias_densKernelEst` |
| Section 3.2, $H_1, H_2$ OLS weights (L365--388) | `GeneralBiasReduction.lean` | `oneParamWeight`, `twoParamSqDesignMatrix`, `twoParamWeight` |
| Theorem 3.3 (`TheoBias`, L392--407) | `BiasReducedBias.lean` | `bias_biasReducedEst`, `bias_biasReducedFunctionalEst` |
| Corollary 3.4 (`cor:biasred`, L409--431) | `BiasReducedBias.lean` | `bias_biasReducedRegEst`, `bias_biasReducedCdfEst`, `bias_biasReducedDensEst`, `bias_biasReducedDensTwoParamEst` |
| Remark 3.5 (`rem:Bchoice`, L433--447) | `GeneralBiasReduction.lean` | `sum_oneParamWeight_mul_sq_eq`, `sum_oneParamWeight_mul_sq_neg`, `sum_oneParamWeight_equispacedScale_sq_eq`, `tendsto_sum_oneParamWeight_equispacedScale_sq` |
| Lemma 3.6 (`lemma`, L442 / L738--752) | `BiasReducedBias.lean` | `oracle_radial_bias_secondOrder_isLittleO`, `bias_functionalKernelEst_secondOrder` |
| Compiled Theorem 3.8 / App. 3.7 (`TheoVar`, L458--471) | `BiasReducedVarianceAsymptotics.lean` | `variance_biasReducedEst`, `variance_biasReducedFunctionalEst`, `variance_biasReducedTwoParamWeightEst`, `variance_biasReducedRegEst`, `variance_biasReducedCdfEst`, `variance_biasReducedDensEst` |
| Compiled Theorem 3.9 / App. 3.8 (`TheoAsymNorm`, L475--486) | `AsymptoticNormality.lean`, `AsymptoticNormalitySpecializations.lean` | `tendstoInDistribution_biasReducedEst`, `tendstoInDistribution_biasReducedRegEst`, `tendstoInDistribution_biasReducedCdfEst`, `tendstoInDistribution_biasReducedDensEst` |
| Section 3.4, Conditions $B_0$--$B_3$, entropy $\Psi_{S_{\mathcal{E}}}$ (L488--516) | `EntropyConcentration.lean`, `UniformConcentration.lean` | `kolmogorovEntropy`, `UniformSmallBallControl`, `UniformSmallBallRegularity`, `UniformFunctionalBiasExpansion` |
| Compiled Theorem 3.10 / App. 3.9 (`GKT`, L517--531) | `UniformRates.lean` | `uniformRate_biasReducedFunctionalEst`, `uniformRate_biasReducedRegEst`, `uniformRate_biasReducedCdfEst_pointwiseY`, `uniformRate_biasReducedDensEst_pointwiseY` |
| Compiled Theorem 3.11 / App. 3.10 (`GLTVF`, L584--591) | `UniformJointRates.lean` | `uniformRate_biasReducedCdfEst` |
| Compiled Theorem 3.12 / App. 3.11 (`GLTD`, L601--610) | `UniformJointRates.lean` | `uniformRate_biasReducedDensEst` |
| Intended-domain witnesses & errata counterexamples | `ErrataAndWitnesses.lean` | `l2_joint_intended_domain_witness`, `l2_uniform_predicates_witness`, `erratum1_unbounded_ols_weights_blowup` .. `erratum6_global_fourth_moment_insufficient` |
