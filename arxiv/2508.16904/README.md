# Formalization of `arXiv:2508.16904v1`

## Source & Attribution

- **Title**: *Uniqueness of transonic shock solutions in general approximate nozzles for steady potential flow*
- **Author(s)**: Minghong Han, Bingsong Long, Hairong Yuan
- **Copyright**: Copyright © 2025 Minghong Han, Bingsong Long, Hairong Yuan (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2508.16904 (`arXiv:2508.16904v1`); arXiv math.AP (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Scope

This directory contains a Lean 4 formalization of Han–Long–Yuan (`arXiv:2508.16904v1`, compiled from `potential_flow.tex`), proving existence, non-uniqueness of background solutions, and global uniqueness (modulo shock translation and additive potential constant) of transonic shock solutions for steady irrotational isentropic perfect-gas potential flow on the unit 2-sphere $\mathbf{S}^2$ and on general two-dimensional axisymmetric Riemannian manifolds $\mathcal{M} = [a, b] \times \mathbf{S}^1$ with metric $G = (\mathrm{d}x^1)^2 + n(x^1)^2(\mathrm{d}x^2)^2$.

In particular:
- The elliptic strong maximum principle and Hopf boundary-point lemma (Gilbarg–Trudinger, cited in Section 2.2) are applied via `TauCeti.Analysis.PDE.MaximumPrinciple.HopfLemma`.
- Upstream supersonic hyperbolic uniqueness in $\Omega^-$ (invoked in Section 2.2) is proved directly via an exponential Lorentzian energy-momentum current and a 2D graph-domain Green's theorem.
- An omitted non-choking hypothesis in Lemma 1.1, Theorem 1.1, and Theorem 3.1 is documented with explicit real-carrier counterexamples and sharp repairs under **Formalization Notes** below.

## Module Map

All public declarations live in `namespace Papers.arxiv_2508_16904` and are re-exported by `Papers/arxiv_2508_16904.lean`.

| Module | Contents |
| :--- | :--- |
| `Defs.lean` | Universal-cover coordinates `E2`, gas dynamics state functions (`critSonicSpeed`, `maxSpeed`, `sonicSpeedSq`, `density`, `pressure`, `massFlux`), potential flow PDE operator `potentialFlowOp`, `NonChokingCondition`, and Definitions 1.1 & 3.1 (`IsTransonicShockSolution`, `IsSphereTransonicShockSolution`, `IsBackgroundTransonicShockSolution`). |
| `GasDynamics.lean` | Strict monotonicity of 1D mass flux `F(u) = ρ(u²) u`, smooth inverse branches `subsonicRoot` and `supersonicRoot`, 1D Rankine–Hugoniot jump `rhJump`, physical entropy condition `p₋ < p₊`, derivative identity (2.2), algebraic first-integral equivalence (1.21)–(1.22), and the oblique-shock space-like lemma `oblique_shock_normal_supersonic`. |
| `GraphGreen.lean` | Calculus lemmas on `E2`, 2D graph-domain Green's theorems (`green_graph_upstream`, `green_graph_downstream`), and the elliptic maximum-principle / Hopf-lemma bridge to `TauCeti.Analysis.PDE.MaximumPrinciple.HopfLemma` plus interior-ball constructions. |
| `Background.lean` | Symmetric background velocity and potential profiles, Lemma 1.1 (`exists_background_transonic_shock`, `exists_background_transonic_shock_sphere`), Remark 1.1 (`necessity_of_shock`), Subsection 2.1 non-uniqueness (`hasDerivAt_bgExitSpeedFromShock_eq_zero`, `background_shock_nonuniqueness`), and Remark 2.1 (`background_algebraic_system_unique`). |
| `HyperbolicUniqueness.lean` | Divergence-form PDE equivalence (`div_massFlux_eq_potentialFlowOp`), shock inflow positivity (`shockNormalDeriv_supersonic_pos`), global mass conservation (`global_mass_conservation_ineq`), choking counterexamples (`counterexample_sphere_choking`, `counterexample_manifold_choking`), and upstream hyperbolic uniqueness (`hyperbolic_uniqueness_upstream`). |
| `EllipticComparison.lean` | Linearized uniformly elliptic PDE `Lψ = 0` (`linearized_elliptic_eq`), shock comparison inequalities (2.12)–(2.13), (2.15) and Remarks 2.3–2.4 (`psi_on_shock_nonpos`, `psi_on_shock_eq_zero_iff`, `psi_on_shock_strictAnti`), zero shock gradient at critical points (`grad_psi_eq_zero_at_shock_critical`), automatic local quadratic bound on `x_s` (`shock_quad_upper_at_min`), and the Case 1 / Case 2 comparison uniqueness theorem (`elliptic_comparison_uniqueness`). |
| `Main.lean` | Headline Lemma 1.1 (`lemma_1_1_sphere`), Theorem 1.1 (`theorem_1_1_sphere`, `theorem_1_1_sphere_of_sum_le_pi`), Theorem 3.1 (`theorem_3_1_manifold`, `theorem_3_1_unit_interval`), Remark 3.1 (`theorem_3_1_divergent_nozzle`), and non-vacuity witnesses (`nonvacuity_sphere_transonic_shock`, `nonvacuity_divergent_manifold_transonic_shock`). |

## Claim Correspondence

| Paper Item (`potential_flow.tex`) | Lean Declaration (`Papers.arxiv_2508_16904.*`) |
| :--- | :--- |
| Definition 1.1 (L155–170) | `IsSphereTransonicShockSolution` |
| Remark 1.1 (L197–199) | `necessity_of_shock` |
| Lemma 1.1 (L208–210) | `lemma_1_1_sphere`, `exists_background_transonic_shock_sphere` (repaired; counterexample `counterexample_sphere_choking`) |
| Theorem 1.1 (L230–234) | `theorem_1_1_sphere`, `theorem_1_1_sphere_of_sum_le_pi` (repaired; counterexample `counterexample_sphere_choking`) |
| Subsection 2.1 (L242–292) | `hasDerivAt_bgSupersonicVel`, `hasDerivAt_rhJump`, `hasDerivAt_bgExitSpeedFromShock_eq_zero`, `background_shock_nonuniqueness` |
| Remark 2.1 (L293–301) | `background_algebraic_system_unique` |
| Subsection 2.2 & Remarks 2.3–2.4 (L306–407) | `hyperbolic_uniqueness_upstream`, `linearized_elliptic_eq`, `psi_on_shock_nonpos`, `psi_on_shock_eq_zero_iff`, `psi_on_shock_strictAnti`, `elliptic_comparison_uniqueness` |
| Definition 3.1 (L429–444) | `IsTransonicShockSolution` |
| Theorem 3.1 (L455–458) | `theorem_3_1_manifold`, `theorem_3_1_unit_interval` (repaired; counterexample `counterexample_manifold_choking`) |
| Remark 3.1 (L460–462) | `theorem_3_1_divergent_nozzle` |

## Formalization Notes

### 1. Omitted Non-Choking Condition in Lemma 1.1, Theorem 1.1, and Theorem 3.1

- **Locations (`arXiv:2508.16904v1`)**:
  - `potential_flow.tex:142, 197–199, 208–210, 230–234` (Remark 1.1, Lemma 1.1, and Theorem 1.1 on $\mathbf{S}^2$, stated for arbitrary $0 < \theta_0 < \theta_1 < \pi$ and $u_0 \in (c_*, \sqrt{2c_0^2/(\gamma - 1)})$).
  - `potential_flow.tex:411, 455–458` (Theorem 3.1 on $\mathcal{M} = [0, 1] \times \mathbf{S}^1$, stated for an arbitrary positive smooth function $n$ on $[0, 1]$).
- **Mathematical Explanation**:
  By Bernoulli's law, the one-dimensional mass flux $F(u) = \rho(u^2) u$ attains a strict global maximum $F(c_*)$ at the critical sonic speed $c_* = \sqrt{2c_0^2/(\gamma + 1)}$. By global mass conservation across $\Omega^-$ and $\Omega^+$ (and the Rankine–Hugoniot condition on $S$), any transonic shock solution satisfies
  $$F(u_0)\, n(a) \le F(c_*)\, n(b)$$
  (proved as `Papers.arxiv_2508_16904.global_mass_conservation_ineq`), and the existence of a smooth background supersonic/subsonic profile across $[a, b]$ requires
  $$F(u_0)\, n(a) < F(c_*)\, n(t) \qquad \forall t \in [a, b].$$
  When $\sin\theta_1 < \sin\theta_0$ on $\mathbf{S}^2$ (permitted by $0 < \theta_0 < \pi/2 < \theta_1 < \pi$, e.g. $\theta_0 = \pi/3$, $\theta_1 = 5\pi/6$) or when $\min_{t \in [0, 1]} n(t) < n(0)$ on $\mathcal{M}$ (e.g. $n(t) = 2 - t$), choosing $u_0 > c_*$ sufficiently close to $c_*$ violates this inequality. In that regime, the supersonic flow chokes before reaching the exit, no background transonic shock solution exists, and no transonic shock solution exists for any subsonic exit speed $c_1 \in (0, c_*)$, contradicting the unconditional existence/solvability assertions of Lemma 1.1, Theorem 1.1, and Theorem 3.1.
- **Formalized Counterexamples** (proved under standard Lean axioms in `HyperbolicUniqueness.lean`):
  - `Papers.arxiv_2508_16904.counterexample_sphere_choking`: takes $\gamma = 2$, $c_0 = \sqrt{3/2}$ (so $c_* = 1$, $u_{\max} = \sqrt{3}$), $\theta_0 = \pi/3$, $\theta_1 = 5\pi/6$, and $u_0 = 6/5 \in (c_*, u_{\max})$, proving that no `IsSphereTransonicShockSolution` exists for any $c_{\theta_1} \in (0, c_*)$.
  - `Papers.arxiv_2508_16904.counterexample_manifold_choking`: takes $\gamma = 2$, $c_0 = \sqrt{3/2}$, $n(t) = 2 - t$ on $[0, 1]$, and $u_0 = 6/5$, proving that no `IsTransonicShockSolution` exists for any $c_1 \in (0, c_*)$.
- **Sharp Repair**:
  Adding the sharp non-choking hypothesis `NonChokingCondition γ c₀ a b n u₀` (respectively `SphereNonChokingCondition γ c₀ θ₀ θ₁ u₀`) restores Lemma 1.1, Theorem 1.1, and Theorem 3.1 in full (`lemma_1_1_sphere`, `theorem_1_1_sphere`, `theorem_3_1_manifold`). Moreover, the purely geometric conditions $\theta_0 + \theta_1 \le \pi$ on $\mathbf{S}^2$ (`theorem_1_1_sphere_of_sum_le_pi`) or $n'(t) > 0$ on $[0, 1]$ as in Remark 3.1 (`theorem_3_1_divergent_nozzle`) imply the non-choking condition automatically for all $u_0 \in (c_*, u_{\max})$.

### 2. Minor Typographical Notes

The following typographical slips in `potential_flow.tex` (`arXiv:2508.16904v1`) are resolved transparently without affecting the main proof structure:
- **`potential_flow.tex:139`**: $c_* := \frac{2c_0^2}{\gamma + 1}$ omits the square root; Bernoulli's law gives $c_*^2 = \frac{2c_0^2}{\gamma + 1}$, i.e., $c_* = \sqrt{2c_0^2 / (\gamma + 1)}$ (`critSonicSpeed`).
- **`potential_flow.tex:231, 456`**: $\sqrt{2c_0^2/\gamma - 1}$ omits parentheses around $\gamma - 1$; the vacuum speed from Bernoulli's law is $\sqrt{2c_0^2/(\gamma - 1)}$ (`maxSpeed`).
- **`potential_flow.tex:328–329`**: In the linearized elliptic operator $L\psi = 0$ (Eq. (2.7), with coefficients $b^1, b^2$ in Eqs. (2.8)–(2.9)), the $\partial_\varphi\psi$ coefficient $b^2$ has reversed overall sign (reflecting $\partial_\varphi\psi = -\partial_\varphi\phi$) and the $\partial_\theta\phi\,\partial_\theta(\phi+\phi_b)$ term in the second group of $b^1$ has $+\frac{\gamma-1}{2}$ instead of $-\frac{\gamma-1}{2}$. The corrected exact coefficients are verified algebraically in `EllipticComparison.lean` (`linearized_elliptic_eq`), and the elliptic comparison proof depends only on their boundedness.
