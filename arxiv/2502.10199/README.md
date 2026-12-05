# On the Unconventional Hug Integrator (`arXiv:2502.10199`)

- **Authors**: Christophe Andrieu, J. M. Sanz-Serna
- **Title**: *On the unconventional Hug integrator*
- **Journal**: *IMA Journal of Numerical Analysis* (2026)
- **DOI**: `https://doi.org/10.1093/imanum/drag027`
- **arXiv**: `arXiv:2502.10199v2` (`https://arxiv.org/abs/2502.10199v2`)
- **Source License**: Creative Commons Attribution 4.0 International (`CC BY 4.0`, `https://creativecommons.org/licenses/by/4.0/`)

## Formalization Notes

During formalization of the compiled LaTeX source (`HUG-ima-revision-Jan-2026-chus-arxiv.tex`, `arXiv:2502.10199v2`) of Christophe Andrieu and J. M. Sanz-Serna, *"On the unconventional Hug integrator"*, *IMA Journal of Numerical Analysis* (DOI `https://doi.org/10.1093/imanum/drag027`), two minor typographical discrepancies were identified. Both leave the paper's subsequent derivations and main theorems unaffected.

### 1. Sign of the Second Component of the Ellipse Unit Normal (Section 3.4)

- **Source location**: Section 3.4 ("Dynamics"), display equation immediately following the definition of $\mu$ (lines 512–515 of `HUG-ima-revision-Jan-2026-chus-arxiv.tex`, `arXiv:2502.10199v2`).
- **Note**: For the level ellipse $f(x) = -a x_{(1)}^2 - b x_{(2)}^2 = -1$ ($a, b > 0$) parameterized by $x_{(1)}(\phi) = a^{-1/2}\cos\phi$, $x_{(2)}(\phi) = b^{-1/2}\sin\phi$ with unit tangent
  $$\mathbf{t}(\phi) = \mu^{-1/2} [-b^{1/2}\sin\phi,\, a^{1/2}\cos\phi]^{\top}, \qquad \mu = a\cos^2\phi + b\sin^2\phi,$$
  the unit normal vector is printed with a minus sign on the second component:
  $$\mathbf{n}_{\mathrm{printed}}(\phi) = \mu^{-1/2}[a^{1/2}\cos\phi,\, -b^{1/2}\sin\phi]^{\top}.$$
  At $a = 1$, $b = 4$, $\phi = \pi/4$, we have $\langle \mathbf{t}(\pi/4), \mathbf{n}_{\mathrm{printed}}(\pi/4) \rangle = -4 / 5 \neq 0$, so $\mathbf{n}_{\mathrm{printed}}(\phi)$ is neither orthogonal to $\mathbf{t}(\phi)$ nor in the normal subspace $\mathcal{N}(x(\phi)) = \operatorname{span}\{\nabla f(x(\phi))\}$. Replacing the second component by $+b^{1/2}\sin\phi$ yields the outward unit normal $\mathbf{n}(\phi) = \mu^{-1/2}[a^{1/2}\cos\phi,\, b^{1/2}\sin\phi]^{\top}$, which is used in the subsequent reduced $(\phi, p)$ ODE system.
- **Formal counterexample and repair** (`Papers/arxiv_2502_10199/Errata.lean`):
  - `printedEllipseUnitNormal`, `repairedEllipseUnitNormal`
  - `erratum_unit_normal_counterexample`: proves at $a = 1, b = 4, \phi = \pi/4$ that `inner ℝ (ellipseTangentVec 1 4 (Real.pi / 4)) (printedEllipseUnitNormal 1 4 (Real.pi / 4)) ≠ 0` and `printedEllipseUnitNormal 1 4 (Real.pi / 4) ∉ normalSubspace (fun x ↦ ...) (ellipsePointVec 1 4 (Real.pi / 4))`.
  - `repaired_unit_normal_orthonormal_and_mem_normalSubspace`: proves for all $a, b > 0$ and $\phi \in \mathbb{R}$ that `‖repairedEllipseUnitNormal a b φ‖ = 1`, `inner ℝ (ellipseTangentVec a b φ) (repairedEllipseUnitNormal a b φ) = 0`, and `repairedEllipseUnitNormal a b φ ∈ normalSubspace ...`.

### 2. Exponent in the Hypersphere Marginal Tail Probability (Section 4)

- **Source location**: Section 4 ("Numerical experiments and future work"), display equation at lines 587–590 of `HUG-ima-revision-Jan-2026-chus-arxiv.tex` (`arXiv:2502.10199v2`).
- **Note**: For a random vector $v$ uniformly distributed on the unit sphere in $\mathbb{R}^n$ and a fixed unit vector $u \in \mathbb{R}^n$, the marginal tail probability $\mathbb{P}(|u^{\top} v| \ge h)$ for $h \in [0, 1]$ is printed as
  $$\frac{\int_h^1 [1 - w^2]^{(n-2)/2}\,dw}{\int_0^1 [1 - w^2]^{(n-2)/2}\,dw}.$$
  Projecting the uniform measure on the unit sphere in $\mathbb{R}^n$ onto a single coordinate yields the marginal density proportional to $(1 - w^2)^{(n-3)/2}$ on $[-1, 1]$ (equivalently $|u^{\top} v|^2 \sim \operatorname{Beta}(1/2, (n-1)/2)$). At $n = 3$ and $h = 1/2$, the printed formula evaluates to $\frac{2}{3} - \frac{\sqrt{3}}{2\pi} \neq \frac{1}{2}$, contradicting the exact property $\|v_\perp(0)\| \sim \mathcal{U}(0, 1)$ at $n = 3$ noted later in the same section (line 624). Replacing $(n - 2)/2$ by $(n - 3)/2$ gives $\mathbb{P}(|u^{\top} v| \ge h) = 1 - h$ for $n = 3$ and $h \in [0, 1]$.
- **Formal counterexample and repair** (`Papers/arxiv_2502_10199/Errata.lean`):
  - `printedSphereTailProb`, `repairedSphereTailProb`
  - `erratum_sphere_tail_prob_counterexample`: proves `printedSphereTailProb 3 (1 / 2) ≠ 1 / 2` while `repairedSphereTailProb 3 (1 / 2) = 1 / 2`.
  - `repairedSphereTailProb_three`, `repairedSphereTailProb_bounds`: proves `repairedSphereTailProb 3 h = 1 - h` and `0 ≤ repairedSphereTailProb n h ≤ 1` for all $n \ge 2$ and $h \in [0, 1]$.

## Source & Attribution

- **Title**: *On the unconventional Hug integrator*
- **Author(s)**: Christophe Andrieu, J. M. Sanz-Serna
- **Copyright**: Copyright © 2026 Christophe Andrieu, J. M. Sanz-Serna (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2502.10199 (`arXiv:2502.10199v2`); DOI: https://doi.org/10.1093/imanum/drag027; IMA Journal of Numerical Analysis
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Mathematical coverage**: All mathematical definitions, propositions, theorems, lemmas, and analytical examples in Sections 1–5 of the compiled source (`HUG-ima-revision-Jan-2026-chus-arxiv.tex`, `arXiv:2502.10199v2`) are formalized:
  - **Section 2** (§2.1–§2.3): Discrete Hug integrator $\Psi_\delta$, Metropolis–Hastings acceptance ratio, Jacobian pseudoinverse $J(x)^+$, orthogonal projectors $N(x)$ and $T(x)$, orthogonal reflections $R(x) = I - 2N(x)$, non-symplecticity in $\mathbb{R}^2 \times \mathbb{R}^2$, and all seven parts of **Proposition 1**.
  - **Section 3** (§3.1–§3.4): Differential quotient analysis, **Lemma 2** on projector derivative decomposition $N'(x)[v] = N'_\perp(x)[v] + N'_\parallel(x)[v]$, continuous-time Hug ODE system, **Theorem 3** (volume preservation, time-reversibility, kinetic energy conservation, and level-set invariance), **Proposition 4** (decomposed $(x, v_\parallel, v_\perp)$ system), **Theorem 5** ($O(\delta^2)$ local truncation error on the alternating reference grid), **Theorem 6** ($O(\delta^2)$ global supraconvergence), geodesic reduction for $v_\perp(0) = 0$, and full nonlinear reduction and phase-portrait analysis (equilibria, centers vs. saddles, explicit heteroclinic separatrix, rotation vs. libration) for bivariate anisotropic Gaussian level ellipses.
  - **Section 4** (§4): Analytical marginal tail probability $\mathbb{P}(|u^\top v| \ge h)$ for $v \sim \mathcal{U}(\mathbb{S}^n)$, closed forms for $n = 2, 3, 4$, and monotonicity in $h$. The Monte Carlo scatter and ECDF numerical simulation plots in Section 4 (Figures 4–8) are empirical experiments rather than mathematical theorems and are not formalized.
  - **Section 5** (§5.1–§5.6): Complete proofs of Proposition 1, Lemma 2, Theorem 3, Proposition 4, Theorem 5, symmetry and $O(\delta^3)$ local truncation error of the two-step map $\widehat{\Psi}_{2\delta} = \Psi_\delta \circ \Psi_\delta$, and **Theorem 6** (global $O(\delta^2)$ supraconvergence in position and velocity).

## Module Inventory

| Module | Paper Sections | Contents |
|:--- |:--- |:--- |
| `Papers/arxiv_2502_10199.lean` | All | Umbrella re-export of all ten formalization modules |
| `Papers/arxiv_2502_10199/Projectors.lean` | §2.2, §3.2, Ex. 2 | Level sets $\mathcal{M}(c)$, full-row-rank Jacobians $J(x)$, pseudoinverse $J(x)^+$, projectors $N(x)$ and $T(x)$, reflections $R(x)$, Gaussian log-density |
| `Papers/arxiv_2502_10199/ProjectorDeriv.lean` | §3.2, §5.3 | Hessian bilinear form $f''(x)$, decomposition $N'(x)[v] = N'_\perp(x)[v] + N'_\parallel(x)[v]$, trace & idempotence identities, `ContDiffOn` regularity |
| `Papers/arxiv_2502_10199/DiscreteHug.lean` | §2.1, §2.3, §5.1–§5.2 | Discrete map $\Psi_\delta$, non-symplecticity counterexample, Proposition 1 Parts 1–7 (volume preservation, time-reversibility, reflection, norm, step bounds, $O(\delta)$ constraint error, isotropic Hessian invariance) |
| `Papers/arxiv_2502_10199/HugODE.lean` | §3.1, §3.2, §3.4, §5.3–§5.4 | Continuous-time Hug ODE, Theorem 3 Parts 1–4, Proposition 4 $(x, v_\parallel, v_\perp)$ system, geodesic motion when $v_\perp(0) = 0$, circular trajectory producer |
| `Papers/arxiv_2502_10199/ConsistencyConvergence.lean` | §3.3, §5.5–§5.6 | Reference grid $(X_k, V_k)$, truncation errors $(\sigma_{k+1}, \tau_{k+1})$, Theorem 5 ($O(\delta^2)$ consistency), two-step map $\widehat{\Psi}_{2\delta}$ symmetry, discrete Gronwall inequality |
| `Papers/arxiv_2502_10199/SymmetricFlow.lean` | §5.6 | Third-order Taylor remainder, vanishing of $\partial_\delta^2 \widehat{\Psi}_{2\delta}|_{\delta=0}$ for symmetric self-adjoint flows, `ContDiffOn` regularity of $\Psi_\delta$ and $\widehat{\Psi}_{2\delta}$ |
| `Papers/arxiv_2502_10199/Supraconvergence.lean` | §3.3, §5.6 | $O(\delta^3)$ two-step local truncation error, Theorem 6 ($O(\delta^2)$ global supraconvergence in position and velocity) |
| `Papers/arxiv_2502_10199/BivariateGaussian.lean` | §3.4 (reduced $(\phi, p)$ ODE) | Angular reduction on bivariate Gaussian ellipses, first integral, center/saddle classification, heteroclinic separatrix, rotation/libration trichotomy |
| `Papers/arxiv_2502_10199/HypersphereMarginal.lean` | §4 | Analytical marginal tail probability $\mathbb{P}(|u^\top v| \ge h)$ on the unit sphere in $\mathbb{R}^n$, closed forms at $n = 2, 4$, monotonicity |
| `Papers/arxiv_2502_10199/Errata.lean` | §3.4, §4 | Counterexamples and sharp amended theorems for the two typographical sign/exponent discrepancies in the source (see [Formalization Notes](#formalization-notes)) |

## Key Declarations (`Papers.arxiv_2502_10199`)

| Paper Result | Lean Declaration(s) | Module |
|:--- |:--- |:--- |
| Orthogonal projectors & reflection (§2.2) | `normalProj`, `tangentProj`, `hugReflect`, `det_hugReflect` | `Projectors` |
| Projector derivative (§3.2) | `normalProjDerivPerp`, `normalProjDerivPar`, `hasFDerivAt_normalProj`, `trace_normalProjDeriv` | `ProjectorDeriv` |
| Discrete Hug step & non-symplecticity (§2.1, §2.3) | `hugStep`, `hugIter`, `hugStep_not_symplectic_counterexample` | `DiscreteHug` |
| Proposition 1 (Parts 1–7) | `hugStep_measurePreserving`, `hugStep_timeReversible`, `tangentProj_hugVel_succ`, `norm_hugVel`, `norm_hugMid_sub_hugPos`, `norm_sub_hugPos_le`, `hugPos_constraint_invariant_of_isotropic_hessian` | `DiscreteHug` |
| Theorem 3 (Parts 1–4) | `divergence_hugODERHS_eq_zero`, `isHugODESolutionOn_timeReversal`, `norm_hugODESolution_eq_initial`, `comp_hugODESolution_eq_initial` | `HugODE` |
| Proposition 4 (component ODEs) | `hasDerivAt_tangentProj_hugODESolution`, `hasDerivAt_normalProj_hugODESolution` | `HugODE` |
| Theorem 5 (first-order consistency) | `hugTruncationError_bound`, `hugTruncationError_isBigO` | `ConsistencyConvergence` |
| Symmetric flow second derivative (§5.6) | `norm_sub_taylor3_le`, `symmetric_flow_sndDeriv_eq`, `hasDerivAt_hugTwoStep_zero` | `SymmetricFlow` |
| Theorem 6 (second-order supraconvergence) | `hugTwoStepRefError_bound`, `hug_supraconvergence`, `hug_supraconvergence_isBigO` | `Supraconvergence` |
| Bivariate Gaussian phase portrait (§3.4) | `hug_ode_lift_of_isReducedHugSolution`, `reducedEnergy_eq_initial`, `reducedHugJacobianDet_pos_of_even`, `exists_heteroclinic_reducedHugSolution`, `rotation_of_reducedEnergy_lt`, `libration_of_reducedEnergy_gt` | `BivariateGaussian` |
| Hypersphere marginal tail (§4) | `sphereMarginalTailProb`, `sphereMarginalTailProb_two`, `sphereMarginalTailProb_four` | `HypersphereMarginal` |
| Repaired discrepancy lemmas (§3.4, §4) | `erratum_unit_normal_counterexample`, `repaired_unit_normal_orthonormal_and_mem_normalSubspace`, `erratum_sphere_tail_prob_counterexample`, `repairedSphereTailProb_three` | `Errata` |
