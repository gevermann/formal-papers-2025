# Cheap and stable quadrature on polyhedral elements (`arXiv:2502.03446`)

Lean 4 formalization of Alvise Sommariva and Marco Vianello, *"Cheap and stable quadrature on polyhedral elements"*, `arXiv:2502.03446v1` (2025-02-05).

## Formalization Notes

1. **Definite integral of $T_\alpha$ on $[0, x]$ for odd $\alpha \ge 3$ (`main.tex`, `arXiv:2502.03446v1`, Section 3, lines 206–207)**

   - **Compiled source statement**: In Section 3, the authors write an explicit $x$-primitive of the Chebyshev basis polynomial as
     $$\Phi_j(P) = c_j \left(\int_0^x T_\alpha(x)\,dx\right) T_\beta(y) T_\gamma(z),$$
     and state on lines 206–207:
     $$\int_0^x T_\alpha(x)\,dx = \frac{T_{\alpha+1}(x)}{2(\alpha+1)} - \frac{T_{\alpha-1}(x)}{2(\alpha-1)} \qquad \text{for } \alpha \ge 2.$$
   - **Note**: By the fundamental theorem of calculus applied to the antiderivative $A_\alpha(t) = \frac{T_{\alpha+1}(t)}{2(\alpha+1)} - \frac{T_{\alpha-1}(t)}{2(\alpha-1)}$ (valid for $\alpha \ge 2$), the definite integral $\int_0^x T_\alpha(t)\,dt$ equals $A_\alpha(x) - A_\alpha(0)$. When $\alpha \ge 2$ is even, both $\alpha + 1$ and $\alpha - 1$ are odd, so $T_{\alpha+1}(0) = T_{\alpha-1}(0) = 0$ and the lower-limit term $A_\alpha(0)$ vanishes. When $\alpha \ge 3$ is odd, however, $\alpha + 1$ and $\alpha - 1$ are even, so $A_\alpha(0) \neq 0$ and omitting $-A_\alpha(0)$ gives a nonzero discrepancy at odd $\alpha \ge 3$. For example, at $\alpha = 3$ and $x = 0$, $\int_0^0 T_3(t)\,dt = 0$, whereas $\frac{T_4(0)}{8} - \frac{T_2(0)}{4} = \frac{1}{8} - \frac{-1}{4} = \frac{3}{8} \neq 0$.
   - **Impact on the paper**: The polyhedral divergence-theorem moment computation in Section 3 only requires *some* $x$-antiderivative $\Phi_j$ satisfying $\partial_x \Phi_j = \phi_j$ (since any $(y, z)$-dependent constant of integration cancels in the surface integral $\int_{\partial\Omega} \Phi_j n_1\,dS$). Consequently, using the indefinite antiderivative $A_\alpha(x)$ without subtracting $A_\alpha(0)$ leaves the partial derivative $\partial_x \Phi_j = \phi_j$ and the resulting `CheapQ` quadrature weights completely unaffected.
   - **Lean counterexample & amended statements** (`Papers/arxiv_2502_03446/ChebyshevDivergence.lean`):
     - `Papers.arxiv_2502_03446.integral_zero_to_zero_T_three_ne_paperFormula`: disproves the displayed equality at $\alpha = 3$ and $x = 0$.
     - `Papers.arxiv_2502_03446.integral_zero_to_x_eval_T`: proves the exact definite-integral identity $\int_0^x T_k(t)\,dt = A_k(x) - A_k(0)$ for all $k \in \mathbb{N}$ via `Polynomial.Chebyshev.chebyshevTAntideriv k` (and `eval_chebyshevTAntideriv_of_two_le` gives the explicit formula for $k \ge 2$).
     - `Papers.arxiv_2502_03446.integral_zero_to_x_eval_T_of_even`: proves that the paper's displayed formula holds identically whenever $\alpha \ge 2$ is even.
     - `Papers.arxiv_2502_03446.fderiv_chebyshevThreeDXPrimitive_e0`: proves unconditionally that `chebyshevThreeDXPrimitive` satisfies $\partial_x \Phi_\alpha = \phi_\alpha$ for every multi-index $\alpha \in \mathbb{N}^3$.

## Source & Attribution

- **Title**: *Cheap and stable quadrature on polyhedral elements*
- **Author(s)**: Alvise Sommariva, Marco Vianello
- **Copyright**: Copyright © 2025 Alvise Sommariva, Marco Vianello (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2502.03446 (`arXiv:2502.03446v1`, 2025-02-05); arXiv math.NA (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Scope

All formalized mathematical results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s and zero custom axioms:

- **Hyperinterpolation quadrature & stability (Section 2, Part 1)**: formalizes $L^2(\mu)$-orthonormal polynomial bases of $\mathbb{P}_n^d$ (`IsOrthonormalMvPolyBasis`), dimension $N = \binom{n+d}{n}$, positive quadrature rules exact on $\mathbb{P}_{2n}^d$ (`IsPosMvPolyQuadRule`) and minimal rules ($\nu = N$, `IsMinimalMvPolyQuadRule`), Theorem 2.1 exactness on $\mathbb{P}_n^d$, Möller's lower bound $\nu \ge N$, asymptotic stability $\lim_{n\to\infty} \sum_{i=1}^\nu |w_i| = \int_K |h|\,d\mu$ (`tendsto_sum_abs_hyperinterpWeight`, generalized to any compactly supported finite Borel measure without assuming Lebesgue absolute continuity), uniform boundedness of $\sum_i |w_i|$, and convergence of the stability ratio $\sum_i |w_i| / |\sum_i w_i| \to 1$ when $h \ge 0$ a.e. and $\int h\,d\mu > 0$.
- **Bounding-box polyhedral quadrature & error rates (Section 2, Part 2 & Remark 2.1)**: formalizes the density reduction $h = I_\Omega / \sigma$ on a Cartesian bounding box $B \supseteq \Omega$, the $L^2_\mu(B) \iff L^1(\Omega)$ equivalence for $h$ and $1/\sigma$, $\dim(\mathbb{P}_n^3) = (n+1)(n+2)(n+3)/6$, polynomial exactness on $\Omega$, weight-sum identity $\sum_i w_i = \mathrm{vol}(\Omega)$, asymptotic stability $\lim_{n\to\infty} \sum_i |w_i| = \mathrm{vol}(\Omega)$, uniform approximation error $E_n(f; B)$, the Remark 2.1 and Eq. (8) quadrature error bound with prefactor converging to $2\,\mathrm{vol}(\Omega)$, and the multivariate Jackson convergence rate $O(n^{-k})$ (strengthened to $O(n^{-(k+1)})$) for functions of class $C^{k+1}$ on an open neighborhood $U \supseteq B$.
- **Algorithmic building blocks & end-to-end `CheapQ` (Section 3)**: formalizes matrix-vector weight computation $\mathbf{w} = \mathrm{diag}(\mathbf{u}) V \mathbf{m}$ and polyhedron-independence of the reference-cube Vandermonde matrix, affine change of variables between $[-1, 1]^d$ and arbitrary Cartesian boxes $[a, b]$, the orthonormal product Chebyshev basis `orthonormalMvChebyshev` and analytical 3D $x$-primitives `chebyshevThreeDXPrimitive`, exact $(n+1)^d$ tensorial Gauss–Chebyshev and Gauss–Legendre rules, 3D divergence-theorem moment reductions over bounded open/closed convex polyhedra and finite disjoint polyhedral unions (covering nonconvex and multiply-connected decompositions), full `CheapQ` realization (`cheapQFacetWeight`, `cheapQBiUnionFacetWeight`, and general box transfer), and concrete non-degenerate 3D witnesses (`unitTetPoly` tetrahedron and nonconvex `lPrismPoly` L-prism).

### Modeling Boundaries & Out-of-Scope Material

- **Neighborhood regularity in Remark 2.1**: in `exists_jackson_bound_succ_of_contDiffOn_convex`, `exists_jackson_bound_of_contDiffOn_convex`, `exists_polyhedronQuad_error_rate_of_contDiffOn_convex`, and `cheapQ_convexPolyhedron_error_rate`, the hypothesis $f \in C^{k+1}(B)$ from Remark 2.1 is formalized as `ContDiffOn ℝ (k + 1) f U` on an open neighborhood $U \supseteq B$.
- **Numerical benchmarks & face quadrature software**: empirical Matlab R2024A CPU timings, machine-precision relative error plots, and tabular stability ratios (Section 3, Figures 1–2, Tables 1–2), as well as external 2D polygonal face-integration software routines, are not formalized; Section 3 moment computation is modeled symbolically with exact 2D Hausdorff surface integrals $\int_{\mathrm{facet}} \Phi_j n_1\,d\mathcal{H}^2$.
- **Note**: Section 3 (lines 206–207 of `main.tex`, `arXiv:2502.03446v1`) omits the lower-limit evaluation at $0$ in the definite integral $\int_0^x T_\alpha(t)\,dt$ for odd $\alpha \ge 3$; see `## Formalization Notes`.

## Section-to-Module Mapping

| Source section | Mathematical content | Lean module & key declarations |
|:--- |:--- |:--- |
| Section 2, Part 1 (Theorem 2.1 & Eqs. (1)–(3)) | Orthonormal bases of $\mathbb{P}_n^d$, Theorem 2.1 exactness & stability, Möller's bound $\nu \ge N$, stability ratio | `Papers/arxiv_2502_03446/HyperinterpolationQuadrature.lean`: `IsOrthonormalMvPolyBasis`, `IsPosMvPolyQuadRule`, `hyperinterpWeight`, `integral_mul_eval_eq_sum_hyperinterpWeight`, `choose_le_card_of_isPosMvPolyQuadRule`, `tendsto_sum_abs_hyperinterpWeight`, `tendsto_stabilityRatio_of_ae_nonneg` |
| Section 2, Part 2 (Eqs. (4)–(7)) | Bounding-box density $h = I_\Omega/\sigma$, $\dim(\mathbb{P}_n^3)$, polyhedral exactness & asymptotic stability | `Papers/arxiv_2502_03446/PolyhedralQuadrature.lean`: `weightedBoxMeasure`, `polyhedronDensityRatio`, `memLp_polyhedronDensityRatio_iff_integrableOn_inv`, `dim_restrictTotalDegree_three`, `polyhedronQuadWeight`, `integral_polyhedron_eval_eq_sum_polyhedronQuadWeight`, `tendsto_sum_abs_polyhedronQuadWeight` |
| Section 2, Remark 2.1 & Eq. (8) | Uniform quadrature error bound via $E_n(f; B)$ and $O(n^{-k})$ multivariate Jackson convergence rate | `Papers/arxiv_2502_03446/PolyhedralQuadrature.lean`: `bestUniformPolyApproxError`, `abs_integral_polyhedron_sub_quad_le`, `tendsto_errorPrefactor_polyhedronQuad`, `exists_jackson_bound_of_contDiffOn_convex`, `exists_polyhedronQuad_error_rate_of_contDiffOn_convex` |
| Section 3, Steps `(i)`–`(iii)` & Chebyshev primitives | Affine box transfer, Vandermonde $\mathrm{diag}(\mathbf{u}) V \mathbf{m}$, product Chebyshev basis, 3D $x$-primitives, tensorial Gauss rules, divergence-theorem facet moments | `Papers/arxiv_2502_03446/ChebyshevDivergence.lean`: `vandermondeEvalMatrix`, `boxFromRef`, `orthonormalMvChebyshev`, `chebyshevThreeDXPrimitive`, `fderiv_chebyshevThreeDXPrimitive_e0`, `sum_gaussChebyshevCubeWeight_mul_eval`, `sum_gaussLegendreCubeWeight_mul_eval`, `setIntegral_openPolyhedron_orthonormalMvChebyshev`, `setIntegral_biUnion_polyhedra_orthonormalMvChebyshev` |
| Section 3 (`CheapQ` end-to-end & 3D witnesses) | End-to-end Chebyshev-divergence `CheapQ` realization, Cartesian box transfer, 3D tetrahedron and nonconvex L-prism witnesses | `Papers/arxiv_2502_03446/PolyhedralQuadrature.lean`: `chebyshevCubeMeasure_eq_weightedBoxMeasure`, `cheapQFacetWeight`, `cheapQ_convexPolyhedron_exact`, `cheapQ_closedPolyhedron_exact`, `cheapQ_biUnion_polyhedra_exact`, `cheapQ_cartBox_exact`, `unitTetPoly`, `lPrismPoly` |
| Umbrella export | Re-exports all three submodules | `Papers/arxiv_2502_03446.lean` |
| Formalization notes | Section 3 lines 206–207 definite-integral lower-limit note and counterexample | `## Formalization Notes` (`integral_zero_to_zero_T_three_ne_paperFormula`) |

## Verification

```bash
lake build
lake exe runLinter --no-build
lake exe module-system Papers.arxiv_2502_03446
lake exe axioms --module Papers.arxiv_2502_03446
```
