# BIAN: A Deep Learning Method to Solve Inverse Problems Using Only Boundary Information

Formalization in Lean 4 (`v4.36.0`) of the mathematical framework, equivalent-source
reformulation, analytical benchmark, and convergence analysis for the Boundary-Informed Alone
Neural Network (BIAN) algorithm.

## Formalization Notes

The notes below record minor mathematical and typographical discrepancies identified in the
compiled LaTeX source `article.tex` (`arXiv:2501.08006v1`)
during formalization, together with the exact adjustments made in the Lean 4 statements.

1. **Hölder remainder exponents and missing factor of $3$ in Lemma 1 (Appendix A, equations (A.1) and (A.9)) and Theorem 1 (Section 3, equation (3.4))**:
   - In Appendix A (equation (A.2)), applying the three-term Cauchy–Schwarz inequality yields
     $$L(x_b, x_i; h) \leq 3\big(\|F(x_b) - F(x'_b)\|^2 + \|F(x'_b) - A[h](x'_i)\|^2 + \|A[h](x'_i) - A[h](x_i)\|^2\big).$$
     In equations (A.3)–(A.5) and (A.9), the factor of $3$ is omitted from the
     two Hölder remainder terms, the $m(x_b) - m(x'_b)$ term in equation (A.3) is dropped,
     and the domain/boundary volumes $\mathrm{Vol}(\Gamma)$ and $\mathrm{Vol}(U)$ are replaced
     by $\epsilon_b^{d-1}$ and $\epsilon_i^d$. That replacement shifts the covering-radius
     exponents from $\varepsilon_b^{2a}$ and $\varepsilon_i^{2a}$ to $\varepsilon_b^{2a+d-1}$ and
     $\varepsilon_i^{2a+d}$ in equation (A.9), and shifts the sample-size exponents in Theorem 1
     (Section 3, equation (3.4)) from $-\frac{a}{d-1}$ and $-\frac{a}{d}$ to $-\frac{a}{d-1} - 0.5$ and
     $-\frac{a}{d} - 0.5$.
   - **Counterexample**: In dimension $d = 2$ with $a = 1$, $L_F = 1$, $L_A = 0$, and covering
     radius $\varepsilon_b = 1/8$, a piecewise-linear distance-to-sample function on $[0, 1]$
     satisfies $\mathrm{Loss}_{\boldsymbol{m}}(h) = 0$ and $\mathrm{Loss}(h) = 1/192$, whereas
     $2 L_F^2 \varepsilon_b^{2a+d-1} = 2 \cdot 1^2 \cdot (1/8)^3 = 1/256 < 1/192$
     (formalized in `erratum_unrepaired_exponent_false` in `ConvergenceTheorem.lean`).
   - **Resolution**: Lemma 1 (`lemma1_deterministic_generalization_bound`) and Theorem 1
     (`theorem1_bian_convergence_bound`) are formalized with the exact factor $3$, the full
     Hölder constants $L_F$ (including $[m]_{a;\Gamma}$) and $L_A$, and the sharp exponents
     $\varepsilon_b^{2a}, \varepsilon_i^{2a}$ and $m_b^{-a/(d-1)}, m_i^{-a/d}$, while keeping the
     exact leading factor $C_1$ and $C'_1 = 3 \frac{C_b C_i}{c_b c_i}\sqrt{m_b}\sqrt{m_i}(\sqrt{d})^{2d-1}$.

2. **Boundary constant $c_b$ written in place of interior constant $c_i$ in $C_{\max}$ (Theorem 1, equation (3.4), and Appendix A, equation (A.11))**:
   - In Theorem 1 (Section 3, equation (3.4)) and Appendix A (equation (A.11)), the
     second branch of $C_{\max}$ is printed with $c_b^{-(2a+d)/d}$ instead of $c_i^{-(2a+d)/d}$,
     even though $\epsilon_i = \sqrt{d}\,c_i^{-1/d} m_i^{-1/(2d)}$ depends on the interior constant
     $c_i$ rather than $c_b$.
   - **Resolution**: `theorem1_bian_convergence_bound` uses $c_i^{-(2a)/d}$ in the second branch of
     $C'_{\max}$ (verified on `erratum_interior_constant_mismatch` in `NonVacuity.lean`).

3. **Partition scale upper bound in Assumption 1 (referred to as Assumption 3.1 in Section 3 prose, items 2 and 4) and Lemma 2**:
   - Assumption 1(4) states $c_r \varepsilon^d \leq \mu_r(U_j^\varepsilon)$ and
     $c_b \varepsilon^{d-1} \leq \mu_b(\Gamma_j^\varepsilon)$ for all $\varepsilon > 0$. Since
     $\mu_r$ and $\mu_b$ are probability measures ($\mu_r(U) = \mu_b(\Gamma) = 1$), these lower
     bounds can only hold up to a finite scale threshold $0 < \varepsilon \leq \varepsilon_0$
     (otherwise $c_r \varepsilon^d > 1$ for $\varepsilon > c_r^{-1/d}$).
   - **Resolution**: `CubePartitionHypothesis` and `BianConvergenceAssumptions` include explicit
     scale thresholds $\varepsilon_{b,0}, \varepsilon_{i,0} > 0$, and Theorem 1 assumes the sample
     counts $m_b, m_i$ are large enough that the corresponding covering scales satisfy
     $c_b^{-1/(d-1)} m_b^{-1/(2(d-1))} \leq \varepsilon_{b,0}$ and
     $c_i^{-1/d} m_i^{-1/(2d)} \leq \varepsilon_{i,0}$. In addition, `lemma2_sample_covering_radius`
     (Appendix A, Lemma 2) explicitly assumes `n >= 1` ($n \geq 1$), `s > 0` ($s > 0$), and the
     scale threshold bound `c^(-1/s) * n^(-1/(2s)) <= ε₀` so that $1/\sqrt{n}$ and $n^{-1/(2s)}$
     are well-defined without division by zero and the partition hypothesis applies at that scale.

4. **Voronoi cell domain swap (Appendix A) and notation variants**:
   - In Appendix A (the unnumbered Voronoi cell displays between equations (A.5) and (A.6)),
     the ambient sets $U$ and $\Gamma$ in the boundary and interior Voronoi cell definitions are
     swapped; in equation (A.7), a factor $\gamma_b^i \gamma_i^j$ remains inside the sum after
     bounding by $\gamma_b^{m_b,*}\gamma_i^{m_i,*}$; and in Section 2.2, the operator is printed
     as $-\nabla \cdot (\nabla \varepsilon(x))$ instead of $-\nabla \cdot (\varepsilon(x) \nabla u(x))$.
   - **Resolution**: Voronoi partitions (`IsMeasurableVoronoiPartition`) are defined in each
     point set's matching ambient domain, the interior measure constants are standardized to
     $\mu_i, c_i, C_i$, and the divergence-form operator $-\nabla \cdot (\varepsilon \nabla u)$
     is used consistently.

## Source & Attribution

- **Title**: *BIAN: A Deep Learning Method to Solve Inverse Problems Using Only Boundary Information*
- **Author(s)**: Feng Chen, Kegan Li, Yiran Meng, Zhiyi Xiao, Pengqi Wu
- **Copyright**: Copyright © 2025 Feng Chen, Kegan Li, Yiran Meng, Zhiyi Xiao, Pengqi Wu (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2501.08006 (`arXiv:2501.08006v1`); arXiv math.NA (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Formalization Scope

All theorems in this formalization are proved unconditionally from `Mathlib` under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`).

- **`Papers/arxiv-2501.08006/Defs.lean`**:
  - Cubic-ReLU activation $\sigma(x) = \max\{x^3, 0\}$ (`cubicRelu`, `vecCubicRelu`).
  - Residual block and two-block BIAN neural network architecture (`ResidualBlockParams`, `BianNetParams`) and three-network collaborative optimization model (`BianCollaborativeModel`).
  - Hölder seminorm $[f]_{a;U}$ (`holderSeminorm`) connected to `Mathlib`'s `HolderOnWith`, and BIAN pointwise, empirical, and population loss functionals (`pointwiseLoss`, `empiricalLoss`, `expectedLoss`).
  - Axis-aligned hypercubes (`hypercube`), $\varepsilon$-nets (`IsEpsNet`), measurable Voronoi partitions (`IsMeasurableVoronoiPartition`), and Assumption 1 (referred to as Assumption 3.1 in Section 3 prose; `BianConvergenceAssumptions`).
- **`Papers/arxiv-2501.08006/PdeAndNetwork.lean`**:
  - Equivalent-source reformulation (`poisson_variable_coeff_iff_equiv_source`) transforming $-\nabla \cdot (\varepsilon \nabla u) = f$ into $-\Delta u = (f + \nabla \varepsilon \cdot \nabla u) / \varepsilon$.
  - Continuity of BIAN residual blocks and networks (`ResidualBlockParams.continuous_eval`, `BianNetParams.continuous_eval`).
  - Hölder regularity of parametric integrals (`holderOnWith_setIntegral`).
  - Exact analytical verification (`benchmarkSolution_pde`, `benchmarkSolution_bc_left_right`, `benchmarkSolution_bc_bottom_top`) of the 2D variable-coefficient Laplace benchmark in Section 4.1.
- **`Papers/arxiv-2501.08006/DeterministicBound.lean`**:
  - Explicit construction of measurable Voronoi partitions (`exists_measurableVoronoiPartition`).
  - Complete proof of Appendix A, Lemma 1 (`lemma1_deterministic_generalization_bound`, `lemma1_integral_kernel_bound`), bounding the expected loss $\mathrm{Loss}(h)$ in terms of the empirical loss $\mathrm{Loss}_{\boldsymbol{m}}(h)$ and sample covering radii $\varepsilon_b, \varepsilon_i$.
- **`Papers/arxiv-2501.08006/SampleCovering.lean`**:
  - Complete proof of Appendix A, Lemma 2 (`lemma2_sample_covering_radius`), bounding the covering radius of $n \geq 1$ i.i.d. samples from a probability measure admitting hypercube partitions with cell-mass lower bound $c \varepsilon^s$.
- **`Papers/arxiv-2501.08006/ConvergenceTheorem.lean`**:
  - Complete proof of Section 3, Theorem 1 (`theorem1_bian_convergence_bound`, `theorem1_integral_kernel_bound`) and its single-parameter boundary-sample asymptotic rate (`theorem1_interpolant_asymptotic_rate`), together with a counterexample (`erratum_unrepaired_exponent_false`) for `## Formalization Notes`.
- **`Papers/arxiv-2501.08006/NonVacuity.lean`**:
  - Concrete 2D intended-domain witness (`unitSquareSegmentAssumptions_nonempty`) constructing uniform probability measures on $U = [0, 1]^2$ and $\Gamma = [0, 1] \times \{0\}$ that jointly satisfy all hypotheses of `BianConvergenceAssumptions`.

Empirical numerical experiments and plots in Section 4 (training curves and benchmark tables comparing PINN, WAN, DRM, and BIAN) are computational benchmarks and are outside the scope of formal proof.
