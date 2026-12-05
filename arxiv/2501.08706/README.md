# Optimal Control of Counter-Terrorism Tactics (`arXiv:2501.08706`)

## Formalization Notes

The notes below record four discrepancies identified in the compiled LaTeX source `20181002-terror-pfa-LUIS.tex` (strictly prior to `\end{document}`) of Bayón, Fortuny Ayuso, García-Nieto, Grau, and Ruiz, *Optimal Control of Counter-Terrorism Tactics* (`arXiv:2501.08706`), together with compiling Lean counterexamples and amended formulations.

### 1. Section 3.2, Theorem 1 (`(OCP 1)`, lines 339–393)

- **Compiled source statement**: Theorem 1 is stated for the general infinite-horizon scalar problem `(OCP 1)` (`r > 0`, `G` bounded from above, `u(t) ≥ 0`), asserting that there exists a constant `K ∈ ℝ⁺` such that `u*(t) > 0 ⟹ 𝕐_{x*}(t) = K` and `u*(t) = 0 ⟹ 𝕐_{x*}(t) ≥ K`. In the proof (lines 377 and 387), the argument sets `K = λ(0)` and specializes to the Section 2 dynamics where `f_u = -β(1 + u)^{-1} x^θ < 0` and `F_x = c e^{-rt} > 0`, assuming `λ(t) e^{∫₀^t f_x ds} → 0` implicitly.
- **Note**: Without sign hypotheses on `F_x` and `f_u` and the integrating-factor transversality limit `lim_{t → ∞} λ(t) exp(∫₀^t f_x(s) ds) = 0`, neither `K = λ(0) > 0` nor the inequality direction `𝕐_{x*}(t) ≥ K` holds for general `(OCP 1)` instances.
- **Lean counterexamples** ([`MaximumCondition.lean`](Papers/arxiv_2501_08706/MaximumCondition.lean)):
  - `Papers.arxiv_2501_08706.erratum_thm1_general_neg_costate`: with `r = 1`, smooth bounded current cost `G(x, u) = (1 - e^{-u²}) - arctan x`, dynamics `f(x, u) = -u` (`f_u = -1 < 0`), and `x₀ = 1`, the trajectory `(x* ≡ 1, u* ≡ 0)` is globally optimal with adjoint `λ(t) = -(1/2)e^{-t} → 0` and `H(t) → 0`, yet `coordFunctional 0 = 0` and `coordFunctional 1 < 0`, so no `K > 0` satisfies the stated condition.
  - `Papers.arxiv_2501_08706.erratum_thm1_general_pos_fu`: with `r = 1`, smooth bounded current cost `G(x, u) = arctan x + arctan u`, dynamics `f(x, u) = u` (`f_u = +1 > 0`), and `x₀ = 0`, `(x* ≡ 0, u* ≡ 0)` is globally optimal with `λ(t) = e^{-t}` (`λ(0) = 1 > 0`, `λ(t) → 0`, `H(t) → 0`, `F_x > 0`), yet `coordFunctional 0 = -1 < 0` and `coordFunctional t < 1` for all `t ≥ 0`.
- **Amended theorems** ([`MaximumCondition.lean`](Papers/arxiv_2501_08706/MaximumCondition.lean)): `Papers.arxiv_2501_08706.theorem1_complementarity_general` (assuming `f_u < 0`), `Papers.arxiv_2501_08706.theorem1_pos_costate_init` (assuming `0 ≤ F_x` with `0 < F_x t₀` and `λ(t) exp(∫₀^t f_x) → 0`), and the reduced counter-terrorism specializations `counterTerror_reduced_theorem1` and `counterTerror_reduced_quad_theorem1`.

### 2. Section 5.1, Equal-Control Calibration Ratio (lines 517–520)

- **Compiled source statement**: For small terrorist stock `x ≃ 1/10`, lines 517–520 write `β ln(1 + u) x^θ = γ ln(1 + v) x → γ / β = x^{1 - θ} = 1`.
- **Note**: For equal positive controls `u = v > 0` and `x > 0`, cancelling `ln(1 + u)` yields `(γ / β) x^{1 - θ} = 1`, i.e., `γ / β = x^{θ - 1}`. At Table 1 parameters (`x = 1/10`, `γ = 0.1`, `β = 0.01`, `θ = 0.1`), `γ / β = 10` whereas `(1/10)^{1 - 0.1} < 1` and `(1/10)^{0.1 - 1} < 10`, so all three printed equalities fail literally (the intended approximate calibration is `(γ / β) x^{1 - θ} ≈ 1`).
- **Lean verification** ([`Model.lean`](Papers/arxiv_2501_08706/Model.lean)): `Papers.arxiv_2501_08706.calibration_ratio_discrepancy_baseCase` proves all literal discrepancies at `baseCase`, and `Papers.arxiv_2501_08706.waterOutflow_eq_fireOutflow_iff` gives the exact equivalence `γ / β = x^{θ - 1}`.

### 3. Section 5.1, Exponential Sign in Eq. (39) (lines 549–566)

- **Compiled source statement**: Eq. (39) (lines 549–555) and its rewritten form (lines 564–565) use `e^{-rt}` inside the formula for the unconstrained optimal fire control `v*(t)` (and lines 560, 564–565 omit the `1/4` factor, while lines 553, 565, 571, 575, 579 print `ν` instead of `γ`). In Section 6.2 (lines 1187–1189), the same unconstrained formula is written with the correct `e^{rt}` exponent.
- **Note**: Because `e^{-rt} > 0` and `e^{rt} > 0` share the same sign, the non-positivity test `v*(t) ≤ 0` still yields the exact switching threshold `x^S = (ρ k / γ)^{1/(1 - α)} = 0.0625`. However, for `r > 0`, `t > 0`, `x > 0`, and `λ > 0`, replacing `e^{rt}` by `e^{-rt}` fails the stationarity equation `H_v = 0` and fails to minimize the Hamiltonian.
- **Lean counterexample** ([`SwitchingPoint.lean`](Papers/arxiv_2501_08706/SwitchingPoint.lean)): `Papers.arxiv_2501_08706.erratum_eqVopt_sign_counterexample` establishes at `baseCase`, `t = 1`, `x = 1 > x^S`, `λ = 1` that `paperVoptWrong baseCase 1 1 1 > 0`, yet `paperVoptWrong ≠ optFire`, `H_v < 0`, and `(optWater, paperVoptWrong)` fails `IsMinOn` for both `linearHamiltonian` and `quadHamiltonian` over `controlSet`.
- **Amended formulation** ([`SwitchingPoint.lean`](Papers/arxiv_2501_08706/SwitchingPoint.lean)): `Papers.arxiv_2501_08706.optFire`, `hasDerivAt_linearHamiltonian_v_eq_zero_iff`, `isMinOn_linearHamiltonian_controlSet`, and `isMinOn_quadHamiltonian_controlSet`.

### 4. Section 6.1, Infinite-Horizon Positivity-Only Transversality (lines 1086–1095)

- **Compiled source statement**: Section 6.1 (lines 1086–1095) states that if `(x*, u*, λ*)` satisfies Pontryagin's Minimum Principle and Arrow's convexity conditions hold, then `lim_{t → ∞} λ*(t) x(t) ≥ 0` for all admissible `x(t)` implies `(x*(t), u*(t))` is a global minimum.
- **Note**: Under the paper's minimization convention `H = F e^{-rt} + λ f` and `λ̇ = -H_x`, the finite-horizon Arrow estimate yields `∫₀^T (L(x, u) - L(x*, u*)) dt ≥ ⟨λ*(T), x*(T) - x(T)⟩`. Requiring only `lim_{t → ∞} λ*(t) x(t) ≥ 0` (even together with `lim_{t → ∞} λ*(t) x*(t) = 0` and `λ*(t) → 0`) does not prevent competing trajectories from having `liminf_{t → ∞} λ*(t) (x*(t) - x(t)) < 0` and strictly lower infinite-horizon cost.
- **Lean counterexample** ([`Sufficiency.lean`](Papers/arxiv_2501_08706/Sufficiency.lean)): `Papers.arxiv_2501_08706.erratum_sec61_positivity_transversality` instantiates an autonomous discounted problem (`r = 2`, `x₀ = 1`, compact convex control set `[0, 1]`, `C²` smooth `f(x, u) = x - u`, `F(x, u) = x + u²`) where `(x* ≡ 1, u* ≡ 1, λ*(t) = e^{-2t} + e^{-t})` satisfies PMP, global convexity of `H⁰`, `λ*(t) → 0`, `lim_{t → ∞} λ*(t) x*(t) = 0`, and `lim_{t → ∞} λ*(t) x(t) ≥ 0` for every admissible `(x, u)`, yet `u ≡ 1/2` achieves cost `7/8 < 1`.
- **Amended theorems** ([`Sufficiency.lean`](Papers/arxiv_2501_08706/Sufficiency.lean)): `Papers.arxiv_2501_08706.arrow_infiniteHorizon_repaired` (requiring `∀ ε > 0, ∃ᶠ T in atTop, -ε ≤ ⟪λ*(T), x*(T) - x(T)⟫`), `counterTerror_linear_local_arrow_optimality`, and `counterTerror_quad_local_arrow_optimality`.

## Source & Attribution

- **Title**: *Optimal control of counter-terrorism tactics*
- **Author(s)**: L. Bayón, P. Fortuny Ayuso, P. J. García-Nieto, J. M. Grau, and M. M. Ruiz
- **Copyright**: Copyright © 2025 L. Bayón, P. Fortuny Ayuso, P. J. García-Nieto, J. M. Grau, and M. M. Ruiz (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2501.08706 (`arXiv:2501.08706v1`); DOI: https://doi.org/10.1016/j.amc.2018.11.022; *Applied Mathematics and Computation*, Volume 347, 15 April 2019, pp. 477–491 (staged source `20181002-terror-pfa-LUIS.tex`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- All declarations compile with `0` `sorry`s inside `namespace Papers.arxiv_2501_08706` using only Lean with standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
- Formalizes the continuous-time model, switching threshold, cyclic coordinate descent convergence, reduced 1D integrating-factor complementarity, Tsur–Zemel steady-state feedbacks (including principal Lambert $W_0$), rigorous existence proofs for the base-case low-value and high-value equilibria, Table 2 admissibility and regression contour bounds, Arrow sufficiency theorems (finite- and infinite-horizon), and quadratic-cost derived Hamiltonian convexity and local optimality.
- **Out of formal scope**: the authors' discretized Mathematica numerical simulations (250-subinterval time grids, secant iteration counts, CPU timings, figures, and empirical least-squares regression fitting in Section 5.4). Instead, the continuous-time equilibria, switching thresholds, local convexity bounds, and Table 2 contour evaluations are verified rigorously over $\mathbb{R}$.
- Four statement discrepancies identified in the compiled LaTeX source are documented with compiling counterexamples and amended formulations in `## Formalization Notes`.

## Section-to-Module Map

| Paper Section | Module | Summary of Contents |
|:--- |:--- |:--- |
| Section 2, 3 (setup), 5.1 (Bernoulli & Table 1), 6.2 (quadratic cost) | [`Model.lean`](Papers/arxiv_2501_08706/Model.lean) | `CounterTerrorParams`, `Admissible` / `StrictAdmissible`, `baseCase`, `table2Params`, `flow`, `linearCost` / `quadCost`, `linearHamiltonian` / `quadHamiltonian`, exact partials, improper-integral convergence, uncontrolled Bernoulli solution (`k = μ`), and equal-control calibration discrepancy |
| Section 3.1 (switching), 5.1 (Eq. (39), $x^S$), 6.2 (minimizers) | [`SwitchingPoint.lean`](Papers/arxiv_2501_08706/SwitchingPoint.lean) | Interior optimal controls `optWater` / `optFire` and projected `optFirePos`, second derivatives and strict convexity on `[0, ∞) × [0, ∞)`, global constrained minimization, `switchingPoint` (`x^S = 1/16` at `baseCase`), and Eq. (39) sign counterexample |
| Section 3.1 (CCD) & Section 3.2 (Theorem 1) | [`MaximumCondition.lean`](Papers/arxiv_2501_08706/MaximumCondition.lean) | Two-block CCD (`ccdStep`, `ccdIter`) convergence via Zangwill's theorem, clamped coordinate minimizer convergence on `[0, M₁] × [0, M₂]`, general integrating-factor complementarity and initial-costate positivity, reduced 1D Theorem 1, and general `(OCP 1)` counterexamples |
| Section 4 ($R_1$, $R_2$, $W_i$, $L_i$) & Section 6.2 (steady states) | [`SteadyState.lean`](Papers/arxiv_2501_08706/SteadyState.lean) | Water feedback `waterFeedback` ($R_1$), fire feedback `fireFeedback` ($R_2$ via `Real.lambertW`), root/branch equivalences, derivatives and implicit ODE identities, Tsur–Zemel value/evolution functions, simultaneous two-control characterizations, and joint non-vacuity witnesses |
| Sections 5.2, 5.3, 5.4 & 6.2 (numerical equilibria & Table 2) | [`NumericalEquilibria.lean`](Papers/arxiv_2501_08706/NumericalEquilibria.lean) | Intermediate-value existence of both Section 5.3 low-value (`v = 0`) steady states in `(0, x^S)`, implicit branch `highBranchM`, existence of Section 5.2 (linear) and Section 6.2 (quadratic) high-value two-control steady states above `x^S`, and verification of all 11 Table 2 `(γ, β)` pairs |
| Sections 3.1 (trajectory switching), 6, 6.1 & 6.2 (Arrow & $H^0_{xx}$) | [`Sufficiency.lean`](Papers/arxiv_2501_08706/Sufficiency.lean) | Trajectory switching reduction `v* = 0` on `x* ≤ x^S`, convex-envelope differentiability, finite-horizon and time-varying Arrow sufficiency theorems, Section 6.1 positivity-transversality counterexample and repaired infinite-horizon sufficiency, derived Hamiltonian `H⁰_x` / `H⁰_{xx}`, and `baseCase` local convexity witness on `[1/2, 4/5]` |
| Umbrella module | [`../arxiv_2501_08706.lean`](Papers/arxiv_2501_08706/) | Re-exports all six submodules under `Papers.arxiv_2501_08706` |

## Build and Verification

From the repository root:

```bash
lake build
lake exe runLinter --no-build
lake exe axioms --module Papers.arxiv_2501_08706
```
