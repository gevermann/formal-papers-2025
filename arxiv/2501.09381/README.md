# Non-linear Partition of Unity Method (`arXiv:2501.09381v1`)

## Formalization Notes

In formalizing José Manuel Ramón, Juan Ruiz-Álvarez, and Dionisio F. Yáñez, *"Non-linear Partition of Unity method"* (`arXiv:2501.09381v1`, `yanezetal.tex`), five statement discrepancies in the compiled source were identified and repaired:

1. **Origin Jet Subtraction in the Hölder Space $\mathcal{C}^{2k}_\nu(\mathbb{R}^n)$ (Section 2, line 212)**
   - **Source statement**: Line 212 defines
     $$\mathcal{C}^{2k}_\nu(\mathbb{R}^n) = \{f \in \mathcal{C}^{2k} : D^{\boldsymbol{\beta}} f(\mathbf{x}) = O(\|\mathbf{x}\|_2^\nu) \text{ as } \|\mathbf{x}\|_2 \to 0 \text{ if } |\boldsymbol{\beta}| = 2k\},$$
     omitting subtraction of the origin jet $D^{\boldsymbol{\beta}} f(\mathbf{0})$.
   - **Note**: For $\nu > 0$, requiring $D^{\boldsymbol{\beta}} \Phi(\mathbf{x}) = O(\|\mathbf{x}\|_2^\nu)$ as $\mathbf{x} \to \mathbf{0}$ forces $D^{2k}\Phi(\mathbf{0}) = 0$, which is incompatible with strict positive definiteness of the translation-invariant kernel $(\mathbf{x}, \mathbf{y}) \mapsto \Phi(\mathbf{x} - \mathbf{y})$ in any dimension $n \ge 1$.
   - **Compiling verification**: `Papers.arxiv_2501_09381.not_isStrictlyPosDefKernel_of_iteratedFDeriv_isBigO_zero` in `Papers/arxiv-2501.09381/Section2ErrataCounterexamples.lean`.
   - **Formalized statement**: Subtracting $D^{2k}\Phi(\mathbf{0})$ (`‖iteratedFDeriv ℝ (2 * k) Φ z - iteratedFDeriv ℝ (2 * k) Φ 0‖ ≤ M * ‖z‖ ^ ν`) recovers the intended Fasshauer–Cavoretto Hölder regularity condition (`Papers.arxiv_2501_09381.IsHolderC2k` and `Papers.arxiv_2501_09381.MemHolderC2k` in `Papers/arxiv-2501.09381/HolderRBFBound.lean`).

2. **Kernel-Amplitude Dependence in the Native-Space RBF Error Bound (Section 2, Theorem 2.2, lines 222–226)**
   - **Source statement**: Theorem 2.2 states that for $\Phi \in \mathcal{C}^{2k}_\nu(\mathbb{R}^n)$ strictly positive definite,
     $$|f(\mathbf{x}) - \mathcal{I}(f)(\mathbf{x})| \le C h^{k + \frac{\nu}{2}} \|f\|_{\mathcal{N}_\Phi(\Omega)},$$
     where $C$ is independent of $\mathbf{x}$, $f$, and $\Phi$ (and $\mathcal{N}_\Phi(\Omega)$ is written as the finite nodal span).
   - **Note**: Replacing $\Phi$ by $\alpha \Phi$ ($\alpha > 0$) leaves $f$ and its interpolant $\mathcal{I}(f)$ unchanged while scaling $\|f\|_{\mathcal{N}_{\alpha\Phi}(\Omega)} = \alpha^{-1/2} \|f\|_{\mathcal{N}_\Phi(\Omega)}$, giving a counterexample to $\Phi$-independence of $C$ on $\Omega = (0, 1)^2$.
   - **Compiling verification**: `Papers.arxiv_2501_09381.not_exists_kernelIndependent_rbfInterp_bound` in `Papers/arxiv-2501.09381/Section2ErrataCounterexamples.lean`.
   - **Formalized statement**: Factoring out $\sqrt{M}$ from `IsHolderC2k k ν M ρ₀ Φ` yields a constant $C > 0$ depending only on $(n, k, \nu, \theta)$ (`Papers.arxiv_2501_09381.exists_rbfInterp_error_le_holderC2k` and `Papers.arxiv_2501_09381.exists_kolmogorov_rbfInterp_error_le_holderC2k` in `Papers/arxiv-2501.09381/HolderRBFBound.lean`).

3. **Sobolev Regularity Order for Matérn Kernels (Section 2, Proposition 2.3, lines 234–240)**
   - **Source statement**: Proposition 2.3 states that for the Matérn kernels $\phi_{M_k}$ ($k \in \{0, 2, 4\}$),
     $$|f(\mathbf{x}) - \mathcal{I}_{M_k}(f)(\mathbf{x})| \le C h^{\frac{k+1}{2}} \|f\|_{W_2^{1 + k/2}(\Omega)}$$
     for $f \in W_2^{1 + k/2}(\Omega)$.
   - **Note**: On $\mathbb{R}^n$, the native space (RKHS) of the Matérn kernel with smoothness parameter $(k + 1) / 2 \in \{1/2, 3/2, 5/2\}$ is norm-equivalent to the global fractional Sobolev space $H^{(k + 1 + n)/2}(\mathbb{R}^n)$ rather than the dimension-independent space $W_2^{1 + k/2}(\Omega)$ (for $n \ge 2$, elements of $W_2^{1 + k/2}(\Omega)$ need not even be continuous when $1 + k/2 \le n/2$, e.g. $k = 0$ in $n \ge 2$, nor belong to the Matérn native space).
   - **Formalized statement**: `Papers.arxiv_2501_09381.exists_maternC0_sobolev_interp_error` (in `Papers/arxiv-2501.09381/KernelFamiliesAndErrata.lean`) and `exists_maternC2_sobolev_interp_error`, `exists_maternC4_sobolev_interp_error` (in `Papers/arxiv-2501.09381/MaternRegularity.lean`) state the $O(h^{(k+1)/2})$ error bound for functions in the true Matérn RKHS fractional Sobolev space `RealFracSobolev (EuclideanSpace ℝ (Fin n)) ((k + 1) / 2 + n / 2)` on $\mathbb{R}^n$.

4. **Local Patch Node Set Intersection in Regular Coverings (Section 3, line 259)**
   - **Source statement**: Line 259 writes the local fill-distance condition for $X_j = \Omega_j \cup X$ rather than $X_j = \Omega_j \cap X$ (cf. Section 5, line 323, which writes $\mathcal{S}_j = \Omega_j \cap X$).
   - **Note**: Because $\Omega_j \subseteq \Omega_j \cup X$, the fill distance $h_{\Omega_j \cup X, \Omega_j}$ vanishes identically on every nonempty bounded patch $\Omega_j$.
   - **Compiling verification**: `Papers.arxiv_2501_09381.fillDistance_union_eq_zero` in `Papers/arxiv-2501.09381/PartitionOfUnityRBF.lean`.
   - **Formalized statement**: `Papers.arxiv_2501_09381.RegularCovering` and `Papers.arxiv_2501_09381.exists_pumInterpolant_error_le_holderC2k` in `Papers/arxiv-2501.09381/PartitionOfUnityRBF.lean` use the local sample set `X ∩ Ω_patch j`.

5. **Additive $O(h^{2t})$ Jump-Contamination Term in the NL-PUM Error Estimate (Section 5, Theorem 5.1, lines 394–400)**
   - **Source statement**: Theorem 5.1 states that at a non-discontinuity point $\mathbf{x} \in \Omega_+$,
     $$|f(\mathbf{x}) - \mathcal{I}_{\text{NL-PUM}}(f)(\mathbf{x})| \le C h^{k + \frac{\nu}{2}} \|f\|_{\mathcal{N}_\Phi(\Omega_+)}$$
     whenever $t \ge k/2 + \nu/4$.
   - **Note**: When $f_+ \equiv 0$ on $\Omega_+$ (so $\|f_+\|_{\mathcal{N}_\Phi(\Omega_+)} = 0$) while $f_- \ne 0$ on $\Omega_-$ across a contaminated patch overlapping $\mathbf{x}$ with positive weight, the residual is $O(h^{2t}) > 0$ rather than $0$.
   - **Compiling verification**: `Papers.arxiv_2501_09381.exists_nlPUM_nonzero_error_of_zero_fpos` in `Papers/arxiv-2501.09381/NonlinearPUM.lean`.
   - **Formalized statement**: `Papers.arxiv_2501_09381.exists_nlPUMInterpolant_error_le_holderC2k` in `Papers/arxiv-2501.09381/NonlinearPUM.lean` bounds the error by $(C_1 \sqrt{M}\,\|f_+\|_{\mathcal{N}_\Phi(\Omega_+)} + C_2) h^{k + \nu/2}$ (using $h^{2t} \le h^{k + \nu/2}$ for $h \le 1$ and $t \ge k/2 + \nu/4$).

## Source & Attribution

- **Title**: *Non-linear Partition of Unity method*
- **Author(s)**: José Manuel Ramón, Juan Ruiz-Álvarez, Dionisio F. Yáñez
- **Copyright**: Copyright © 2025 José Manuel Ramón, Juan Ruiz-Álvarez, Dionisio F. Yáñez (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2501.09381 (`arXiv:2501.09381v1`); arXiv math.NA (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Scope

This formalization covers all definitions, lemmas, propositions, and theorems in Sections 1–6 of `arXiv:2501.09381v1` (`yanezetal.tex`), proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

- **Radial basis function interpolation (Section 2)**: strict positive definiteness on $\mathbb{R}^n$ (`IsStrictlyPositiveDefiniteOnRn`), compactly supported Wendland functions $\phi_{W_0}, \phi_{W_2}, \phi_{W_4}$, Matérn functions $\phi_{M_0}, \phi_{M_2}, \phi_{M_4}$, interior cone conditions for Euclidean balls (`exists_hasInteriorConeCondition_ball`, `exists_hasInteriorConeCondition_closedBall`), native-space Hölder-$C^{2k,\nu}$ error bounds (`exists_rbfInterp_error_le_holderC2k`), and fractional Sobolev Matérn error estimates for $k \in \{0, 2, 4\}$ (`exists_maternC0_sobolev_interp_error`, `exists_maternC2_sobolev_interp_error`, `exists_maternC4_sobolev_interp_error`).
- **Partition of unity method (Section 3)**: regular coverings (`RegularCovering`), $k$-stable partitions of unity (`IsPartitionOfUnityOn`, `IsKStablePartitionOfUnity`), Shepard weights (`shepardPUWeight`), global PUM interpolants (`pumInterpolant`), and $O(h^{k+\nu/2})$ error estimates (`exists_pumInterpolant_error_le_holderC2k`).
- **Point-value WENO-$2r$ as a PUM (Section 4)**: uniform interval partitions, Lagrange substencil polynomials, Neville–Aitken optimal weights (`wenoPointOptWeight`), non-linear WENO-$2r$ weights (`wenoPointNonlinearWeight`), polynomial reproduction, and $O(h^{2t})$ contaminated-substencil weight suppression (`wenoPointNonlinearWeight_le_contaminated`).
- **Non-linear PUM & oscillation-free fallback (Section 5)**: local linear least-squares smoothness indicators $I_j$ (`lsqSmoothnessIndicator`), $O(h^2)$ smooth bounds, jump non-vanishing lower bounds, contaminated patches (`IsContaminatedPatch`), discontinuity points (`IsDiscontinuityPoint`), accuracy preservation away from discontinuities (`exists_nlPUMInterpolant_error_le_holderC2k`), and the two-pass Shepard fallback algorithm (`hybridNLPUMInterpolant`, `shepardFallbackInterpolant_mem_Icc`).
- **Benchmarks & convergence metrics (Sections 1 & 6)**: Franke's test function (`frankesFunction`), circular/corner/diagonal/trigonometric piecewise-smooth benchmarks (`frankeDisc1`, `frankeDisc2`, `frankeDisc3`, `trigDiscBenchmark`), dyadic grid fill-distance bounds (`unitGrid2D`, `fillDistance_unitGrid2D_le`), and discrete `MAE`/`RMSE` empirical convergence rates (`discreteMAE`, `discreteRMSE`, `empiricalConvRate`). Floating-point numerical tables and plot figures in Section 6 are represented via their formal metrics and benchmark definitions.

Five statement discrepancies in the preprint are documented with compiling Lean counterexamples and amended theorems in `## Formalization Notes`.

## Module Map

| Source section | Lean module | Main declarations |
|:--- |:--- |:--- |
| Section 2 (RBF Interpolation) | `Papers/arxiv-2501.09381/HolderRBFBound.lean` | `IsHolderC2k`, `MemHolderC2k`, `exists_hasInteriorConeCondition_ball`, `exists_coneNormingConst`, `exists_rbfInterp_error_le_holderC2k` |
| Section 2 (Wendland & Matérn Kernels, Proposition 2.3, $k = 0$) | `Papers/arxiv-2501.09381/KernelFamiliesAndErrata.lean` | `IsStrictlyPositiveDefiniteOnRn`, `wendlandW0`, `wendlandW2`, `wendlandW4`, `maternM0`, `maternM2`, `maternM4`, `exists_maternC0_sobolev_interp_error` |
| Section 2 (Proposition 2.3, $k = 2, 4$) | `Papers/arxiv-2501.09381/MaternRegularity.lean` | `contDiff_maternM2`, `memHolderC2k_maternM2`, `contDiff_maternM4`, `memHolderC2k_maternM4`, `exists_maternC2_sobolev_interp_error`, `exists_maternC4_sobolev_interp_error` |
| Section 2 (counterexamples) | `Papers/arxiv-2501.09381/Section2ErrataCounterexamples.lean` | `not_isStrictlyPosDefKernel_of_iteratedFDeriv_isBigO_zero`, `not_exists_kernelIndependent_rbfInterp_bound` |
| Section 3 (Partition of Unity) | `Papers/arxiv-2501.09381/PartitionOfUnityRBF.lean` | `RegularCovering`, `IsPartitionOfUnityOn`, `IsKStablePartitionOfUnity`, `shepardPUWeight`, `pumInterpolant`, `exists_pumInterpolant_error_le_holderC2k` |
| Section 4 (Point-Value WENO) | `Papers/arxiv-2501.09381/WENOPointValue.lean` | `wenoPointOptWeight`, `wenoPointNonlinearWeight`, `wenoPointOperator`, `wenoPointOperator_eval_poly`, `wenoPointNonlinearWeight_le_contaminated` |
| Sections 1, 5 (Smoothness Indicators), 6 (Numerical Experiments) | `Papers/arxiv-2501.09381/SmoothnessIndicator.lean` | `lsqSmoothnessIndicator`, `lsqSmoothnessIndicator_le_smooth_scale`, `lsqSmoothnessIndicator_diagJumpStencil2D_ge_eight`, `frankesFunction`, `unitGrid2D`, `empiricalConvRate_power_law` |
| Section 5 (Non-linear PUM) | `Papers/arxiv-2501.09381/NonlinearPUM.lean` | `nlPUMWeight`, `nlPUMInterpolant`, `IsContaminatedPatch`, `IsDiscontinuityPoint`, `exists_nlPUMInterpolant_error_le_holderC2k`, `hybridNLPUMInterpolant`, `shepardFallbackInterpolant_mem_Icc` |
| Umbrella export | `Papers/arxiv-2501.09381.lean` | Re-exports all eight formalization modules |
