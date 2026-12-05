# Structure of Solutions to Continuous Constraint Satisfaction Problems Through the Statistics of Wedged and Inscribed Spheres

Lean 4 formalization of Jaron Kent-Dobias, *"Structure of solutions to continuous constraint satisfaction problems through the statistics of wedged and inscribed spheres"* (`arXiv:2510.12926v1`). All definitions, theorems, and proofs are verified under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

1. **Radial gap-ball radius and constraint-violation inequality direction (`inscribed_spheres.tex`, Section 3, lines 290–297)**
   - **Source statement**: For a radial constraint `h^μ(x) = h(‖x^μ - x‖)`, the text states that an open ball in the space of gaps centered at `x` of radius `r` maps to an open ball in `Ω` centered at `x` of radius `h⁻¹(r)`, and that a constraint `μ` belongs to the gap open ball if and only if that open ball in `Ω` contains a configuration `x'` that violates the constraint, written as `h^μ(x') ≥ κ`.
   - **Note**: First, constraint satisfaction in Eq. (1) (line 181) is `h^μ(x) ≥ κ`, so violating constraint `μ` is the strict inequality `h^μ(x') < κ` rather than `h^μ(x') ≥ κ`. Second, when `h : [0, ∞) → ℝ` is strictly increasing and `x` satisfies `h^μ(x) ≥ κ`, the Euclidean distance from `x` to the forbidden region `{x' | h^μ(x') < κ}` is `‖x^μ - x‖ - h⁻¹(κ)`, so `h^μ(x) - κ < r` holds if and only if the open Euclidean ball around `x` of radius `h⁻¹(κ + r) - h⁻¹(κ)` intersects `{x' | h^μ(x') < κ}`. Using the unshifted radius `h⁻¹(r)` fails whenever `h(0) ≠ 0` or `κ ≠ 0` (such as the random Lorentz gas `h(t) = t² - R²` in Eq. 4).
   - **Formalization**: `Papers.arxiv_2510_12926.mem_gapOpenBall_iff_exists_violating_in_ball` in `Papers/arxiv_2510_12926/GeometryAndModels.lean` proves the exact equivalence with radius `h⁻¹(κ + r) - h⁻¹(κ)` and violation condition `h ‖x^μ - x'‖ < κ`. `Papers/arxiv_2510_12926/Counterexamples.lean` (`lorentz1DCounterexample_naive_radius_violated` and `not_mem_gapOpenBall_iff_naive_radius`) provides a compiling one-dimensional random Lorentz gas example (`R = 1`, `κ = 0`, `r = 3`, `x = (12 / 5) e₀`) where `0 ∉ gapOpenBall P 0 3 x` yet the open ball of radius `h⁻¹(3) = 2` contains `x' = (1 / 2) e₀` with `h⁰(x') = -3 / 4 < 0`.

2. **Auxiliary radius-row coefficient in the Euclidean inscribed-sphere Jacobian (`inscribed_spheres.tex`, Section 3.5, line 662)**
   - **Source statement**: In `D`-dimensional Euclidean configuration space, the inscribed-sphere Jacobian in Section 3.2 (lines 401–410) is a `(D + 1) × (D + 1)` matrix `M` whose bottom row has `D + 1` entries equal to `-1`. When rewriting `|det M| = √(det(M Mᵀ))` in Section 3.5 (line 662), the prefactor for the auxiliary variables `(s₀, η̄₀, η₀)` is written as `exp(-(1 / 2) D s₀² - D η̄₀ η₀)` with coefficient `D` rather than `D + 1` (whereas Section 4, line 881, writes `N s₀² = (D + 1) s₀²` for `D = N - 1`).
   - **Note**: Because the bottom row of `M` contains `D + 1` entries equal to `-1` (one for each of the `D + 1` active constraints), the `(D + 1, D + 1)` diagonal entry of `M Mᵀ` is `∑_{μ=1}^{D+1} (-1)² = D + 1`, so the quadratic form is `(D + 1) s₀² + ∑_{μ=1}^{D+1} ((s · ∇h^μ)² - 2 s₀ (s · ∇h^μ))`.
   - **Formalization**: `Papers.arxiv_2510_12926.quadForm_inscribedBordered_mul_transpose` in `Papers/arxiv_2510_12926/DeterminantAndRegularization.lean` proves the exact coefficient `D + 1`, and `Papers.arxiv_2510_12926.inscribedBordered_coeff_counterexample` in `Papers/arxiv_2510_12926/Counterexamples.lean` verifies for `D = 1`, `v = 0`, `s = 0`, `s₀ = 1` that `wᵀ (M Mᵀ) w = 2 ≠ 1 = D s₀²`.

## Source & Attribution

- **Title**: *Structure of solutions to continuous constraint satisfaction problems through the statistics of wedged and inscribed spheres*
- **Author(s)**: Jaron Kent-Dobias
- **Copyright**: Copyright © 2026 Jaron Kent-Dobias (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2510.12926 (`arXiv:2510.12926v1`); arXiv cond-mat.dis-nn (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Overview

This formalization covers the mathematical definitions, geometric equivalences, combinatorial topology bounds, algebraic/exterior-algebraic determinant identities, regularization limits, and replica/saddle-point equations of `arXiv:2510.12926v1`:

- **Continuous CSPs & Canonical Models (Section 2, Eqs. 1–7)**: Formalizes `ContinuousCSP` on `EuclideanSpace ℝ (Fin N)`, hard-sphere jamming, the random Lorentz gas, and the spherical perceptron on `‖x‖² = N`, proving the exact algebraic and geometric equivalence between the spherical perceptron and the random Lorentz gas on the sphere, the curvature regime trichotomy (`κ < 0`, `κ = 0`, `κ > 0`), and convexity / radial projection of feasible sets for `κ ≥ 0`.
- **Gap-Space Spheres & Shift Invariance (Section 3, Sections 3.1–3.2, Eqs. 10–11)**: Defines gap-space spheres and open balls, embedded gap spheres, wedged centers of fixed radius `r`, and inscribed spheres of variable radius `r > 0`, proving the exact radial configuration-ball correspondence and the shift invariance `#_r(κ) = #_0(κ + r)`.
- **Solution-Space Skeleton Graph & Topology Bounds (Section 3.3, Eqs. 12–13)**: Formalizes on `SimpleGraph` the exact leaf count `L = n(D - 1) + 2` for trees, the ratio bounds `D - 1 < L / ∑ n_i ≤ D + 1` for acyclic forests of `m` components, the loop-defect identity `L + 2c = n(D - 1) + 2`, and the cycle-existence criterion `L < n` (`2 ≤ D`).
- **Non-Euclidean Jacobians, Berezin Integrals & `ω`-Regularization (Sections 3.4–3.5, Eqs. 15–22)**: Formalizes bordered non-Euclidean Jacobians, `|det M| = √det(M Mᵀ)`, quadratic forms for wedged and inscribed Jacobians, the Berezin exterior-algebra exponential determinant identity `∫_Ber exp(-η̄ᵀ A η) = det A`, rank-deficiency vanishing (`d < D`), and the `ω → ∞` subset-selection limit.
- **Replica Actions, Instabilities & Saddle-Point Limits (Section 4 & Appendix A, Eqs. 26–60)**: Formalizes the Gaussian PDF/CDF (`γ_Σ`, `Γ_Σ` via `TauCeti.Real.erfc`) and Heaviside–Dirac convolution, finite-`N` Gaussian disorder-average quadratic forms, diagonal saddle-point uniqueness `D = G = d_d I`, the replica-symmetric overlap determinant and `n → 0` log-determinant derivative, the RS and 1RSB actions, the de Almeida–Thouless and Gardner instability equations, the inscribed-sphere `κ₀(α)` maximization equations, and the finite-`ω` annealed saddle point and its `ω → ∞` convergence.

Numerical phase-diagram plots and heuristic physics interpretations in the preprint (such as empirical curves in Figures 7–13) are outside the scope of formal proof.

## Module Map

| Module | Source Coverage | Summary |
|:--- |:--- |:--- |
| `Papers/arxiv_2510_12926.lean` | Umbrella | Public root export importing all modules in `Papers.arxiv_2510_12926`. |
| `Papers/arxiv_2510_12926/Defs.lean` | Secs. 2, 3.1–3.4, 4.1 (Eqs. 1–5, 28) | Core CSP structures, canonical models, gap balls/spheres, wedged/inscribed sets, and Gaussian PDF/CDF. |
| `Papers/arxiv_2510_12926/GeometryAndModels.lean` | Secs. 2, 3, 3.1, 4.1 (Eqs. 6–7) | Perceptron–Lorentz sphere equivalence, `κ ≥ 0` convexity, radial gap-ball correspondence, `#_r(κ) = #_0(κ + r)`, and `M ≥ N - 1`. |
| `Papers/arxiv_2510_12926/TopologyGraph.lean` | Sec. 3.3 (Eqs. 12–13) | Skeleton graph leaf counts for trees and forests, cyclomatic loop identity, and planar void benchmarks. |
| `Papers/arxiv_2510_12926/DeterminantAndRegularization.lean` | Secs. 3.4–3.5 (Eqs. 15–22) | Bordered Jacobians, Gram quadratic forms, Berezin Grassmann determinant identity, rank vanishing, and `ω → ∞` limit. |
| `Papers/arxiv_2510_12926/ReplicaAndSaddlePoint.lean` | Sec. 4 (Eqs. 26–41) | Gaussian convolution, RS/1RSB actions (`q₁ → q₀⁺` limit), dAT/Gardner instability equations, and inscribed-sphere `κ₀(α)` maximization. |
| `Papers/arxiv_2510_12926/AppendixCalculations.lean` | App. A (Eqs. 42–60) | Disorder-average overlaps, Berezin/Gaussian transfer prefactor, matrix log-det stationarity `D = G = d_d I`, `s₀` gauge invariance, Stirling annealed entropy limit, and finite-`ω` saddle point. |
| `Papers/arxiv_2510_12926/Counterexamples.lean` | Sec. 3 (lines 290–297), Sec. 3.5 (line 662) | Compiling counterexamples in `## Formalization Notes` to the unshifted `h⁻¹(r)` gap-ball radius wording and the Euclidean inscribed-sphere bordered Jacobian coefficient. |
