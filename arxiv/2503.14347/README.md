# A New Proof of Sub-Gaussian Norm Concentration Inequality (`arXiv:2503.14347`)

Lean 4 formalization of Zishun Liu, Sam Power, and Yongxin Chen, *"A New Proof of Sub-Gaussian Norm Concentration Inequality"* (`arXiv:2503.14347`).

## Formalization Notes

Source paper: Zishun Liu, Sam Power, Yongxin Chen, *"A New Proof of Sub-Gaussian Norm Concentration Inequality"* (`arXiv:2503.14347`, `main.tex`). All proofs rely only on standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

- **Theorem 4 (Section 3) parameter quantification and dimension hypotheses**: In `main.tex`, the printed statement of Theorem 4 writes *"then for any $r > 0$:"* while the displayed concentration inequality uses the parameters $\delta$ and $\varepsilon$ without binding them (the auxiliary threshold $r$ is introduced inside the proof and then eliminated in terms of $\delta$ and $\varepsilon$). In `Papers.arxiv_2503_14347.amgf_matrix_norm_concentration`, this minor typographic slip is resolved to match the proof and the analogous vector bound in Theorem 2 by explicitly quantifying $\delta \in (0, 1)$ and $\varepsilon \in (0, 1)$, alongside explicit dimension positivity `[NeZero m] [NeZero n]` (matching the implicit $m, n \ge 1$ convention for the unit spheres $\mathcal{S}^{m-1}, \mathcal{S}^{n-1}$) and entrywise measurability of the random matrix $A$.

## Source & Attribution

- **Title**: *A New Proof of Sub-Gaussian Norm Concentration Inequality*
- **Author(s)**: Zishun Liu, Sam Power, Yongxin Chen
- **Copyright**: Copyright © 2025 Zishun Liu, Sam Power, Yongxin Chen (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2503.14347 (`arXiv:2503.14347`); arXiv math.PR (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Module Map

All declarations live in `namespace Papers.arxiv_2503_14347` and are re-exported by [`Papers/arxiv_2503_14347.lean`](Papers/arxiv_2503_14347/):

- [`Papers/arxiv_2503_14347/SphericalEnergy.lean`](Papers/arxiv_2503_14347/SphericalEnergy.lean): Defines the normalized uniform probability measure `sphereUniformMeasure` on the Euclidean unit sphere $\mathcal{S}^{n-1} \subset \mathbb{R}^n$, the spherical energy `sphericalEnergy` ($\Phi_n(v) = \mathbb{E}_{\ell \sim \mathcal{S}^{n-1}}[\exp(\langle \ell, v \rangle)]$), and its radial profile `sphericalEnergyRadial` ($\phi_n(z)$), proving orthogonal rotational invariance (`sphericalEnergy_eq_radial_norm`) and the $n = 1$ formula $\phi_1(z) = \cosh(z)$ (`sphericalEnergyRadial_one`).
- [`Papers/arxiv_2503_14347/SphericalBessel.lean`](Papers/arxiv_2503_14347/SphericalBessel.lean): Evaluates odd and even coordinate moment integrals on $\mathcal{S}^{n-1}$ via polar/spherical Haar disintegration and proves the modified Bessel identity $\phi_n(z) = \Gamma(n/2)(2/z)^{(n-2)/2}I_{(n-2)/2}(z)$ for $n \ge 2$ and $z > 0$ (`sphericalEnergyRadial_eq_besselI`).
- [`Papers/arxiv_2503_14347/SphericalLowerBound.lean`](Papers/arxiv_2503_14347/SphericalLowerBound.lean): Proves the strict Turán inequality $I_{\nu+1}(z)^2 > I_\nu(z)I_{\nu+2}(z)$ (`besselI_sq_sub_mul_pos`), the Amos-type Bessel ratio lower bound $I_{\nu+1}(z)/I_\nu(z) \ge \sqrt{1 + ((\nu+1)/z)^2} - (\nu+1)/z$ (`besselI_ratio_ge`), the logarithmic derivative $\frac{d}{dz}\log\phi_n(z) = I_{n/2}(z)/I_{n/2 - 1}(z)$ (`hasDerivAt_log_sphericalEnergyRadial`), and Lemma 2.1 (`sphericalEnergy_ge`).
- [`Papers/arxiv_2503_14347/VectorNormConcentration.lean`](Papers/arxiv_2503_14347/VectorNormConcentration.lean): Formalizes Definition 1.1 (`IsSphereSubgaussianVec`, proved equivalent to `ProbabilityTheory.IsSubgaussianVec` in `isSphereSubgaussianVec_iff_isSubgaussianVec`), Definition 2.1 (`vectorAMGF`), the Fubini AMGF upper bound (`vectorAMGF_le`), the exponential norm MGF bound (`mgf_norm_le`), Theorem 2 (`amgf_vector_norm_concentration`), Theorem 1 (`vector_norm_concentration_exists_const` and `vector_norm_concentration_dim_one`), the dimension-constant comparison against the $\varepsilon$-net bound (`amgf_const_lt_eps_net_const`), Theorem 3 (`variational_vector_norm_concentration`), and a non-vacuity witness on 2-dimensional Rademacher vectors (`rademacher_fin_two_concentration_witness`).
- [`Papers/arxiv_2503_14347/MatrixNormConcentration.lean`](Papers/arxiv_2503_14347/MatrixNormConcentration.lean): Formalizes sub-Gaussian random matrices (`IsSubgaussianMatrix`), matrix spherical energy (`matrixSphericalEnergy`) and matrix AMGF (`matrixAMGF`), Lemma 3.1 (`matrixSphericalEnergy_ge`), the matrix Fubini AMGF upper bound (`matrixAMGF_le`), the operator-norm exponential MGF bound (`mgf_matrix_opNorm_le`), Theorem 4 (`amgf_matrix_norm_concentration`), and a non-vacuity witness on a rank-one random matrix with dependent entries (`dependent_rankOne_matrix_concentration_witness`).

## Formalized Results

| Paper Reference | Description | Lean 4 Declaration (`Papers.arxiv_2503_14347`) |
|:--- |:--- |:--- |
| Definition 1.1 & Equation (2) | Sub-Gaussian random vector in $\mathbb{R}^n$ | `IsSphereSubgaussianVec`, `isSphereSubgaussianVec_iff_isSubgaussianVec` |
| Definition 2.1 & Equation (5) | Spherical energy $\Phi_n$ and vector AMGF $\Phi_X(\lambda)$ | `sphericalEnergy`, `vectorAMGF` |
| Equation (6) | Rotational symmetry $\Phi_n(v) = \phi_n(\|v\|)$ and Bessel representation | `sphericalEnergy_eq_radial_norm`, `sphericalEnergyRadial_one`, `sphericalEnergyRadial_eq_besselI` |
| Equations (10) and (11) | Logarithmic derivative of $\phi_n$ and Amos Bessel ratio lower bound | `besselI_sq_sub_mul_pos`, `besselI_ratio_ge`, `hasDerivAt_log_sphericalEnergyRadial` |
| Lemma 2.1 | $\Phi_n(\lambda x) \ge (1 - \varepsilon^2)^{n/2} \exp(\varepsilon \|\lambda x\|)$ | `sphericalEnergy_ge` |
| Equations (16) and (20) | Fubini AMGF bound and exponential norm MGF bound | `vectorAMGF_le`, `mgf_norm_le` |
| Theorem 2 | Parameterized AMGF vector norm concentration | `amgf_vector_norm_concentration`, `amgf_vector_norm_concentration_of_isSubgaussianVec` |
| Theorem 1 | Sub-Gaussian vector norm concentration with universal constants ($C_1, C_2$ and $n = 1$) | `vector_norm_concentration_exists_const`, `vector_norm_concentration_dim_one` |
| Section 2 Remark (Equations (23) vs. (4)) | AMGF dimension constant strictly improves $\varepsilon$-net constant | `amgf_const_lt_eps_net_const` |
| Equation (26) & Theorem 3 | Variational Cauchy–Schwarz bound and parameter-free concentration $\sigma(\sqrt{n} + \sqrt{2\log(1/\delta)})$ | `amgf_exponent_cauchy_schwarz`, `variational_vector_norm_concentration`, `variational_vector_norm_concentration_of_isSubgaussianVec` |
| Equations (28) and (29) | Sub-Gaussian random matrix $A \in \mathbb{R}^{m \times n}$ and matrix AMGF $\Phi_A(\lambda)$ | `IsSubgaussianMatrix`, `matrixSphericalEnergy`, `matrixAMGF` |
| Lemma 3.1 | $\Phi_{m,n}(\lambda A) \ge (1 - \varepsilon^2)^{(m+n)/2} \exp(\varepsilon^2 \|\lambda A\|)$ | `matrixSphericalEnergy_ge` |
| Equation (34) & Theorem 4 | Operator-norm MGF bound and matrix norm concentration | `matrixAMGF_le`, `mgf_matrix_opNorm_le`, `amgf_matrix_norm_concentration` |
