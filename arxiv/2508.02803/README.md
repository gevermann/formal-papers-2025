# Formalization of *Further Improvements to the Lower Bound for an Autoconvolution Inequality* (`arXiv:2508.02803v2`)

## Source & Attribution

- **Title**: *Further Improvements to the Lower Bound for an Autoconvolution Inequality*
- **Author(s)**: Aaron Jaech, Alan Joseph
- **Copyright**: Copyright © 2025 Aaron Jaech, Alan Joseph (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2508.02803v2 (`arXiv:2508.02803v2`, revised 2025-08-06); arXiv math.CA (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All formalized theorems are proved under standard Lean axioms inside `namespace Papers.arxiv_2508_02803`.

### Formalized Results

1. **Hölder upper bound and equality characterization (Section 1)**:
   - Scale-invariant ratio $\|F\|_{L^2(\mu)}^2 / (\|F\|_{L^\infty(\mu)} \|F\|_{L^1(\mu)}) \le 1$ on any $\sigma$-finite measure space (`eLpNorm_sq_le_top_mul_one`, `l2ToL1LInfRatio_le_one`), with equality if and only if $|F|$ is almost everywhere a nonzero scalar multiple of an indicator function (`l2ToL1LInfRatio_indicator_eq_one`, `l2ToL1LInfRatio_eq_one_iff`).
   - Definition of the autoconvolution constant $c = \sup_{f \ge 0,\, f \in L^1 \cap L^2} \|f * f\|_{L^2(\mathbb{R})}^2 / (\|f * f\|_{L^\infty(\mathbb{R})} \|f * f\|_{L^1(\mathbb{R})})$ and upper bound $c \le 1$ (`autoconvolutionConstant`, `autoconvolutionConstant_le_one`).
2. **Piecewise-affine autoconvolution and exact quadrature (Section 2, Equation (1), and Appendix B, Listing 1)**:
   - Exact triangular tent formula for $\mathbf{1}_{[a, a+\delta)} * \mathbf{1}_{[b, b+\delta)}$ (`convolution_indicator_Ico`) and piecewise-affine representation of $f_h * f_h$ on $[-1/2, 1/2]$ for any equally-spaced $N$-interval step function $f_h$ supported on $[-1/4, 1/4]$ (`autoconvolution_stepFunc_on_interval`, `continuous_autoconvolution_stepFunc`).
   - Exact equivalence between $\|f_h * f_h\|_{L^1(\mathbb{R})}$, $\|f_h * f_h\|_{L^2(\mathbb{R})}^2$, and $\|f_h * f_h\|_{L^\infty(\mathbb{R})}$ and the Riemann sum, Simpson-rule quadratic sum, and discrete convolution maximum defining $C(h)$ (`eLpNorm_one_autoconvolution_stepFunc`, `eLpNorm_two_sq_autoconvolution_stepFunc`, `eLpNorm_top_autoconvolution_stepFunc`, `autoconvolutionRatio_stepFunc_eq_discreteObjective`).
3. **Explicit 559-interval lower bound $c \ge 0.926529$ (Abstract, Section 1, and Appendix A)**:
   - Exact encoding of the 559 step-function heights $h_i = a_i / 10^8$ from Appendix A (`heights559Table`, `heights559`, `witnessStepFunc559`) and formal verification that $\|f_{559} * f_{559}\|_{L^2(\mathbb{R})}^2 / (\|f_{559} * f_{559}\|_{L^\infty(\mathbb{R})} \|f_{559} * f_{559}\|_{L^1(\mathbb{R})}) \ge 0.926529$ (`witnessStepFunc559_ratio_ge`), establishing $c \in [0.926529, 1]$ (`autoconvolutionConstant_ge_926529`, `autoconvolutionConstant_mem_Icc`).

### Omitted Material

- The GPU/JAX stochastic Adam optimization algorithm (Section 2, Phases 1–4, and Appendix B optimization routines) and empirical plots (Figures 1–5).
- The 50-interval ($0.90331$) and 2,399-interval ($0.94136$ / $0.9415$) step-function weight vectors, whose numerical coefficients are not listed in `main.tex` (the 2,399-interval coefficients are hosted externally on GitHub).

## Module Map

| Source Section | Lean Module | Key Declarations |
|:--- |:--- |:--- |
| Section 1 (`main.tex`, lines 85–95) | `Papers/arxiv-2508.02803/Inequality.lean` | `l2ToL1LInfRatio`, `l2ToL1LInfRatio_le_one`, `l2ToL1LInfRatio_eq_one_iff`, `autoconvolutionConstant`, `autoconvolutionConstant_le_one` |
| Section 2 (`main.tex`, lines 114–123) & Appendix B (Listing 1) | `Papers/arxiv-2508.02803/StepAutoconvolution.lean` | `stepFunc`, `tentKernel`, `convolution_indicator_Ico`, `discreteConv`, `autoconvolution_stepFunc_on_interval`, `continuous_autoconvolution_stepFunc` |
| Section 2 (Equation (1)) & Appendix B (Listing 1) | `Papers/arxiv-2508.02803/DiscreteObjective.lean` | `l1DiscreteSum`, `simpsonDiscreteSum`, `maxDiscreteConv`, `discreteObjective`, `autoconvolutionRatio_stepFunc_eq_discreteObjective` |
| Appendix A (lines 242–340) | `Papers/arxiv-2508.02803/Witness559Data.lean` | `heights559Table`, `heights559Numerator`, `heights559`, `witnessStepFunc559` |
| Appendix A (lines 242–340) | `Papers/arxiv-2508.02803/Cert559{A,B,C}.lean` | `certStats_559_c0` .. `certStats_559_c8` |
| Abstract, Section 1 (lines 102–107), & Appendix A | `Papers/arxiv-2508.02803/LowerBound559.lean` | `witnessStepFunc559_ratio_ge`, `autoconvolutionConstant_ge_926529`, `autoconvolutionConstant_mem_Icc` |
| Root export | `Papers/arxiv-2508.02803.lean` | Re-exports all modules in `Papers.arxiv_2508_02803` |
