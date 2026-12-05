# Formalization of `arXiv:2504.18975v1`

## Formalization Notes

1. **Lemma 4 (`\ref{gradiente}`) (`main.tex`, lines 181–189, `arXiv:2504.18975v1`) — Missing $L^2$-norm denominator**:
   - **Compiled source statement**: For a compact $n$-dimensional Riemannian manifold $M$ ($n \ge 2$) and a nonzero gradient vector field $V \in \Xi(M) \setminus \{0\}$, Lemma 4 (`\ref{gradiente}`) states
     $$F(V) \ge \frac{1}{n - 1} \int_M \operatorname{Ric}_M(V, V)\, dM,$$
     where $F(V) := \frac{\int_M \|\nabla V\|^2\, dM}{\int_M \|V\|^2\, dM}$.
   - **Note**: Because $F(\lambda V) = F(V)$ is homogeneous of degree $0$ in $V$ while $\int_M \operatorname{Ric}_M(\lambda V, \lambda V)\, dM = \lambda^2 \int_M \operatorname{Ric}_M(V, V)\, dM$ is homogeneous of degree $2$, the inequality without dividing by $\int_M \|V\|^2\, dM$ fails whenever $\int_M \|V\|^2\, dM \ne 1$ (and in Section 3, `main.tex:369`, it is invoked before normalizing $\int_M \|V\|^2\, dM = 1$ at `main.tex:380`).
   - **Formalized counterexample**: `Papers.arxiv_2504_18975.lemma_gradiente_counterexample_unitTwoSphere` in [`Papers/arxiv-2504.18975/SourceErrata.lean`](Papers/arxiv_2504_18975/SourceErrata.lean) exhibits $M = \mathbb{S}_1^2 \subset \mathbb{R}^3$ ($n = 2$, compact, connected, orientable, boundaryless, constant sectional curvature $1$) and the smooth nonzero gradient field $V = \operatorname{grad} h$ for $h(q) = \langle e_0, q \rangle$, for which
     $$F(V) = 1 < \frac{8\pi}{3} = \frac{1}{2 - 1} \int_{\mathbb{S}_1^2} \operatorname{Ric}_{\mathbb{S}_1^2}(V, V)\, dV_{\mathbb{S}_1^2}.$$
   - **Sharp amended statement**: Dividing the right-hand side by $\int_M \|V\|^2\, dM > 0$ yields the sharp scale-invariant bound
     $$F(V) \ge \frac{1}{(n - 1) \int_M \|V\|^2\, dM} \int_M \operatorname{Ric}_M(V, V)\, dM,$$
     proved in `Riemannian.vectorFieldEnergy_mgradient_ge` ([`PaperLib/Geometry/Riemannian/VectorFieldEnergy.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Geometry/Riemannian/VectorFieldEnergy.lean)) and instantiated on the counterexample in `Papers.arxiv_2504_18975.lemma_gradiente_repaired_unitTwoSphere` ([`Papers/arxiv-2504.18975/SourceErrata.lean`](Papers/arxiv_2504_18975/SourceErrata.lean)).

2. **Theorem 1 (`\ref{main}`) (`main.tex`, lines 113–125, `arXiv:2504.18975v1`) — Split isotropy hypotheses, separating principal distance, and non-invariant converse minimizer**:
   - **Split principal/singular isotropy hypotheses**: The source statement asks every isotropy subgroup $G_p$ to be nontrivial and fix no nonzero vector in $T_p M$, which would force every $G$-invariant vector field to vanish on principal orbits as well as singular points. Following the intended proof, `main_theorem` ([`Papers/arxiv-2504.18975/MainTheorem.lean`](Papers/arxiv_2504_18975/MainTheorem.lean)) splits this into `IsIsotropyTangentiallyFixedPointFree` on the principal stratum $M^*$ (no nonzero fixed vector in $T_p G(p)$) and `IsIsotropyFixedPointFreeAt` on $M \setminus M^*$ (no nonzero fixed vector in $T_p M$), and explicitly assumes `IsCohomogeneityOnePrincipalSet`, `ConnectedSpace M`, `I.Boundaryless`, `T2Space M`, and `0 < k` (omitting orientability, which is not required).
   - **Separating principal-orbit distance**: Rather than deriving $M/G \cong [a, b]$ via Myers' theorem and cohomogeneity-1 slice theory, `main_theorem` assumes an explicit separating signed distance $d : M \to [a, b]$ (`IsSeparatingPrincipalDistance`), from which `isIsotropyTrivialOnNormal_of_principalDistance` deduces that $G_p$ acts trivially on $(T_p G(p))^\perp$. Non-vacuity of all hypotheses is witnessed on $(\mathbb{S}_1^2, \mathrm{O}(2))$ in `unitTwoSphere_cohomogeneityOne_witness` ([`Papers/arxiv-2504.18975/ExamplesAndErrata.lean`](Papers/arxiv_2504_18975/ExamplesAndErrata.lean)).
   - **Converse minimizer**: In the converse direction on $\mathbb{S}_k^{d+1}$, `main_theorem` proves $\inf_{X \in \Xi(M) \setminus \{0\}} F(X) = k^2$ and existence of a smooth nonzero minimizer $X$ (the pullback of `sphereConstProjField k hk c₀`) attaining $F(X) = k^2$, without requiring $X$ to be $G$-invariant for the given action $\varphi$.

3. **Lemma 5 (`\ref{operator}`) (`main.tex`, lines 208–256, `arXiv:2504.18975v1`) — Interval quotient and vanishing on singular orbits**:
   - As stated in `main.tex`, Lemma 5 (`\ref{operator}`) does not exclude $M/G \cong \mathbb{S}^1$ (e.g., $\mathbb{S}^1 \times \mathbb{S}^{n-1}$ with $\mathrm{O}(n)$ acting on the second factor, where the unit tangent field along $\mathbb{S}^1$ is $G$-invariant and orbit-orthogonal but not a global gradient) or non-vanishing of $V$ on singular points. The formalization repairs this in `exists_mgradient_eq_of_isInvariant_orthogonal` and `exists_mgradient_eq_of_isInvariant_isotropy` ([`Papers/arxiv-2504.18975/CohomogeneityOne.lean`](Papers/arxiv_2504_18975/CohomogeneityOne.lean)) by assuming `IsCohomogeneityOnePrincipalSet`, `IsSeparatingPrincipalDistance` ($d : M \to [a, b]$), and $V|_{M \setminus M^*} = 0$ (derived from `IsIsotropyFixedPointFreeAt` in `exists_mgradient_eq_of_isInvariant_isotropy`).

4. **Proposition 6 (`\ref{corolario}`) (`main.tex`, lines 258–308, `arXiv:2504.18975v1`) — Normal vs. tangential isotropy action**:
   - The source statement asks every isotropy subgroup $G_p$ to fix no nonzero vector in $T_p M$, whereas its proof uses that $dg_p$ acts trivially on $(T_p G(p))^\perp$. `isOrthogonalToOrbits_of_isInvariantVectorField` and `isOrthogonalToOrbits_on_of_isInvariantVectorField` ([`Papers/arxiv-2504.18975/CohomogeneityOne.lean`](Papers/arxiv_2504_18975/CohomogeneityOne.lean)) separate these into `IsIsotropyTrivialOnNormal` and `IsIsotropyTangentiallyFixedPointFree`.

5. **Section 3 (`main.tex`, lines 504–509, `arXiv:2504.18975v1`) — Laplace–Beltrami sign convention**:
   - In Section 3 (`main.tex:504–509`), the source switches from the geometric Laplacian $\Delta = \operatorname{div} \circ \operatorname{grad}$ (used in Bochner's formula and Proposition 7 (`\ref{laplaquad}`)) to the analyst's sign convention $\Delta = -\operatorname{div} \circ \operatorname{grad}$ when writing $\Delta(N(f)) = n N(f)$. The formalization uses the geometric sign $\Delta = \operatorname{div} \circ \operatorname{grad}$ (`TauCeti.Manifold.laplaceBeltrami`) uniformly throughout, so `principal_normal_ode_of_vectorFieldEnergy_mgradient_eq` and `laplaceBeltrami_laplaceBeltrami_eq_neg_mul` ([`Papers/arxiv-2504.18975/MainTheorem.lean`](Papers/arxiv_2504_18975/MainTheorem.lean)) establish $\Delta(N(f)) = -n k^2 N(f)$ and $\Delta(\Delta h) = -n k^2 \Delta h$.

## Source & Attribution

- **Title**: *A lower bound of the energy functional of a class of vector fields and a characterization of the sphere*
- **Author(s)**: Giovanni Nunes, Jaime Ripoll
- **Copyright**: Copyright © 2025 Giovanni Nunes, Jaime Ripoll (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2504.18975 (`arXiv:2504.18975v1`); arXiv math.DG (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.
- **Axioms**: All declarations are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Overview

For a compact, connected, boundaryless smooth Riemannian manifold $M$ of dimension $n = d + 1 \ge 2$ ($1 \le d$) and a smooth vector field $X \in \Xi(M) \setminus \{0\}$, Nunes and Ripoll study the normalized Dirichlet energy functional
$$F(X) := \frac{\int_M \|\nabla X\|_{\mathrm{HS}}^2 \, dV_g}{\int_M \|X\|^2 \, dV_g}.$$
When $\operatorname{Ric}_M \ge (n - 1) k^2$ ($k > 0$) and a compact Lie group $G \subset \operatorname{Iso}(M)$ acts smoothly by isometries with cohomogeneity $1$ whose isotropy subgroups act trivially on the principal normal line, fix no nonzero tangential vectors on principal orbits, and fix no nonzero tangent vectors at singular points, the formalization proves:

1. **Invariant lower bound**: $F(V) \ge k^2$ for every nonzero smooth $G$-invariant vector field $V \in \Xi(M) \setminus \{0\}$.
2. **Spherical rigidity**: If $V \in \Xi(M) \setminus \{0\}$ is $G$-invariant and achieves $F(V) = k^2$, then $M$ is globally smoothly isometric to the round sphere $\mathbb{S}_k^{d+1}$ of constant sectional curvature $k^2$, and $V$ attains the global infimum $\inf_{X \in \Xi(M) \setminus \{0\}} F(X) = k^2$.
3. **Converse & global infimum on spheres**: For every $k > 0$ and $1 \le d$, $\inf_{X \in \Xi(\mathbb{S}_k^{d+1}) \setminus \{0\}} F(X) = k^2$, attained by the tangential projection onto $T\mathbb{S}_k^{d+1}$ of any nonzero constant ambient vector field on $\mathbb{R}^{d+2}$.

## Module Map

| Source Location (`arXiv:2504.18975v1`) | Lean Module | Key Declarations |
|---|---|---|
| Section 1, Theorem 1 (`\ref{main}`) (lines 113–125) & Section 3 (lines 360–521) | [`Papers/arxiv-2504.18975/MainTheorem.lean`](Papers/arxiv_2504_18975/MainTheorem.lean) | `vectorFieldEnergy_ge_of_isInvariant_isotropy`, `roughLaplacian_eq_sq_smul_of_vectorFieldEnergy_eq`, `principal_normal_ode_of_vectorFieldEnergy_mgradient_eq`, `laplaceBeltrami_laplaceBeltrami_eq_neg_mul`, `exists_riemannianIsometry_sphere_of_vectorFieldEnergy_eq`, `main_theorem` |
| Section 2, Lemma 4 (`\ref{gradiente}`) (lines 181–189) | [`Papers/arxiv-2504.18975/SourceErrata.lean`](Papers/arxiv_2504_18975/SourceErrata.lean) & `## Formalization Notes` | `lemma_gradiente_counterexample_unitTwoSphere`, `lemma_gradiente_repaired_unitTwoSphere` |
| Section 1, Theorem 1 (`\ref{main}`) intended-domain model | [`Papers/arxiv-2504.18975/ExamplesAndErrata.lean`](Papers/arxiv_2504_18975/ExamplesAndErrata.lean) | `O2Group`, `o2SphereIsom`, `unitTwoSphere_cohomogeneityOne_witness` |
| Section 2, Lemma 5 (`\ref{operator}`) (lines 208–256) & Proposition 6 (`\ref{corolario}`) (lines 258–308) | [`Papers/arxiv-2504.18975/CohomogeneityOne.lean`](Papers/arxiv_2504_18975/CohomogeneityOne.lean) | `orbitTangentSubmodule`, `IsOrthogonalToOrbits`, `isOrthogonalToOrbits_of_isInvariantVectorField`, `IsCohomogeneityOnePrincipalSet`, `IsSeparatingPrincipalDistance`, `principalUnitNormal`, `exists_mgradient_eq_of_isInvariant_orthogonal`, `exists_mgradient_eq_of_isInvariant_isotropy` |
| Section 2, Theorem 2 (`\ref{inv}`) (lines 310–322) & Section 3 Euler–Lagrange | [`Papers/arxiv-2504.18975/EquivariantCriticality.lean`](Papers/arxiv_2504_18975/EquivariantCriticality.lean) | `compactHaarMeasure`, `haarAverageVectorField`, `isVectorFieldEnergyCritical_of_isInvariant_compact`, `isVectorFieldEnergyCritical_of_isInvariant_finite`, `vectorFieldL2Inner_roughLaplacian_eq_vectorFieldDirichletInner`, `roughLaplacian_eq_vectorFieldEnergy_smul_of_isVectorFieldEnergyCritical` |
| Section 2, Theorem 3 (`\ref{inf}`) (lines 324–357) | [`Papers/arxiv-2504.18975/SphereInfimum.lean`](Papers/arxiv_2504_18975/SphereInfimum.lean) | `unitSphereConstProjField`, `sphereConstProjField`, `sphere_vectorFieldEnergy_ge`, `sphere_vectorFieldEnergy_constProj_eq`, `sInf_sphere_vectorFieldEnergy_eq` |
| Section 2, Proposition 7 (`\ref{laplaquad}`) (lines 310–358) & Section 3, normal-frame identities (lines 393–495) | [`Papers/arxiv-2504.18975/NormalFrameIdentities.lean`](Papers/arxiv_2504_18975/NormalFrameIdentities.lean) | `derivAlong`, `principalMeanCurvature`, `principalSecondFundamentalFormNormSq`, `sq_meanCurvature_le_div`, `mgradient_eq_derivAlong_smul_principalUnitNormal`, `laplaceBeltrami_eq_of_invariant`, `hessianSqNorm_eq_of_invariant`, `roughLaplacian_mgradient_eq_of_invariant`, `laplaceBeltrami_derivAlong_normal_eq` |
| Root re-export | [`Papers/arxiv-2504.18975.lean`](Papers/arxiv_2504_18975/) | Public imports of all seven modules |

## Reusable Riemannian Geometry Modules

The paper's Riemannian primitives and background theorems are formalized on canonical `Mathlib` and `TauCeti` carriers in:

* [`PaperLib/Geometry/Riemannian/VectorFieldEnergy.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Geometry/Riemannian/VectorFieldEnergy.lean) — Dirichlet energy `vectorFieldDirichletEnergy`, $L^2$ norm `vectorFieldL2NormSq`, normalized energy `vectorFieldEnergy`, Hilbert–Schmidt pairing `tensorInner`, first-variation criticality predicates, and the Bochner gradient energy inequality `vectorFieldEnergy_mgradient_ge`.
* [`PaperLib/Geometry/Riemannian/RadialGeodesicJacobi.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Geometry/Riemannian/RadialGeodesicJacobi.lean) — radial geodesic unit speed, normal Jacobi fields, second variation of energy, and the constant-curvature radial Hessian comparison formula `hessian_radialDistSq_eq_of_curvatureTensor_eq`.
* [`PaperLib/Geometry/Riemannian/ObataRigidity.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Geometry/Riemannian/ObataRigidity.lean) — Obata's spherical rigidity theorem `exists_riemannianIsometry_sphereRoundMetricOfRadius_of_laplaceBeltrami_eq_neg_mul` via normal exponential charts and polar comparison.
