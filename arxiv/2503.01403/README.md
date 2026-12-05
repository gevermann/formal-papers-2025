# Inverse Nodal Problems for Dirac Differential Operators with Jump Condition (`arXiv:2503.01403v1`)

Lean 4 (`v4.36.0`, `module` system) formalization of Baki Keskin, *"Inverse nodal problems for Dirac differential operators with jump condition"*, `arXiv:2503.01403v1`. All declarations reside strictly inside `namespace Papers.arxiv_2503_01403` and are verified under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s, zero custom axioms, and zero `PaperLib` extensions.

## Source & Attribution

- **Title**: *Inverse nodal problems for Dirac differential operators with jump condition*
- **Author(s)**: Baki Keskin
- **Copyright**: Copyright © 2025 Baki Keskin (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2503.01403 (`arXiv:2503.01403v1`); arXiv math.AP (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) files are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Mathematical Notes

- **Complete coverage under standard Lean axioms**: Every compiled definition, construction, theorem, lemma, and example in `main.tex` (`arXiv:2503.01403v1`) is formalized in Lean 4 under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with `nodal_count_and_ordering` proved under the same-quadrant hypothesis `(θ, β ∈ [0, π/2)) ∨ (θ, β ∈ (π/2, π))`, the right-branch `arctan(C₁*/T₁*)` phase formula in `node_right_asymp` / `theorem2` gated by `nodalT1Star L n ≠ 0` (`nodalT1Star L 0 ≠ 0` for even indices), and Theorem 3 reconstruction/uniqueness (for `θ ∉ {0, π/2}` in the case of `m`) proved from shared dense even-indexed nodal sequences of `evenNodalSet` via `theorem2` under the right-branch non-vanishing hypotheses `nodalT1Star L 0 ≠ 0` and `nodalT1Star L' 0 ≠ 0`.
- **Discrepancy repairs & counterexamples**: Several algebraic sign/coefficient typos, missing quadrant/non-vanishing hypotheses, and asymptotic-formula discrepancies in `arXiv:2503.01403v1` were identified during formalization; exact mathematical repairs are proved in the main modules and constructive disproofs on explicit `DiscontinuousDiracProblem` instances are formalized in [ErrataCounterexamples.lean](Papers/arxiv_2503_01403/ErrataCounterexamples.lean) and [BoundaryCounterexamples.lean](Papers/arxiv_2503_01403/BoundaryCounterexamples.lean), and catalogued in [Formalization Notes](#formalization-notes).
- **Regularity & boundary remarks**: `W_2^1(0, \pi)` regularity is modeled faithfully via continuity of $V$ and an $L^2(0, \pi)$ weak derivative $V'$ satisfying $V(x) - V(0) = \int_0^x V'(t)\,dt$ (`DiscontinuousDiracProblem.hV_sobolev`), yielding pointwise recovery of $V$ everywhere on $(0, \pi) \setminus \{\pi/2\}$ (stronger than the paper's "a.e. on $(0, \pi)$") and uniqueness on all of $[0, \pi]$.

## Module Map

| Module | Source correspondence | Main formalized results |
| :--- | :--- | :--- |
| [DiracSystem.lean](Papers/arxiv_2503_01403/DiracSystem.lean) | Section 1, eqs. (1)–(4) | `DiscontinuousDiracProblem`, `diracMatrixB`, `potentialMatrix`, `sigmaPlus`, `sigmaMinus`, `rho`, `IsDiracSolution`, `isDiracSolution_matrix_iff`, `IsEigenfunction`, `IsEigenvalue` |
| [VolterraPicard.lean](Papers/arxiv_2503_01403/VolterraPicard.lean) | Section 2, Picard iteration | `gaugePicardStep`, `gaugePicardIter`, `gaugeVolterraSol`, `gaugeVolterraSol_fixedPoint`, `hasDerivWithinAt_gaugeVolterraSol` |
| [VolterraBounds.lean](Papers/arxiv_2503_01403/VolterraBounds.lean) | Section 2, Picard remainder bounds | Uniform factorial bounds for the Picard series on compact intervals |
| [FundamentalSolution.lean](Papers/arxiv_2503_01403/FundamentalSolution.lean) | Section 1, eqs. (5)–(8) | `wLeft`, `wRight`, `psi₁`, `psi₂`, `psi_jump_half_pi`, `psi_isDiracSolution`, `psi_unique`, `psi_volterra_left`, `psi_volterra_right` |
| [Entirety.lean](Papers/arxiv_2503_01403/Entirety.lean) | Section 1–2, eq. (13) | `differentiable_psi`, `characteristicFunction` ($\Delta(\mu)$), `differentiable_characteristicFunction`, `characteristicFunction_eq_zero_iff_isEigenvalue` |
| [OscillatoryAsymptotics.lean](Papers/arxiv_2503_01403/OscillatoryAsymptotics.lean) | Section 2, oscillatory integrals | `riemann_lebesgue_shifted_exp`, `ibp_shifted_exp_eq`, `ibp_shifted_exp_bound` |
| [GaugeAsymptotics.lean](Papers/arxiv_2503_01403/GaugeAsymptotics.lean) | Section 2, gauge asymptotics | Uniform $o(e^{\lvert \mathrm{Im}\,\mu \rvert (x - a)} / \mu)$ asymptotics for `gaugeVolterraSol` |
| [PrincipalAsymptotics.lean](Papers/arxiv_2503_01403/PrincipalAsymptotics.lean) | Section 2, Theorem 1 (left branch) | `psi₁LeftAsymp`, `psi₂LeftAsymp`, left-branch asymptotics |
| [RightJumpAlgebra.lean](Papers/arxiv_2503_01403/RightJumpAlgebra.lean) | Section 2, jump transfer algebra | Exact algebraic transfer identities across $x = \pi / 2$ |
| [RightJumpAsymptotics.lean](Papers/arxiv_2503_01403/RightJumpAsymptotics.lean) | Section 2, Theorem 1 (right branch) | `psi₁RightAsymp`, `psi₂RightAsymp`, right-branch asymptotics |
| [Asymptotics.lean](Papers/arxiv_2503_01403/Asymptotics.lean) | Section 2, Theorem 1, eqs. (9)–(12) | `theorem1_left`, `theorem1_right`, `theorem1` |
| [Eigenvalues.lean](Papers/arxiv_2503_01403/Eigenvalues.lean) | Section 2, eqs. (14)–(15) | `isEigenvalue_im_eq_zero`, `characteristicFunction_asymp`, `unperturbedEigenvalue`, `eigenvalue_exists_unique_and_asymp` |
| [Nodes.lean](Papers/arxiv_2503_01403/Nodes.lean) | Section 2, Lemma 1 coefficients | `psi_im_eq_zero_of_real`, `eigenvalue_second_order_asymp`, `gammaShift`, `eigenvalueShiftLimit`, `nodalT1Star`, `nodalC1Star`, `nodalT2Star`, `nodalMStar`, `nodeLeftAsymp`, `nodeRightAsymp` |
| [NodalAsymptotics.lean](Papers/arxiv_2503_01403/NodalAsymptotics.lean) | Section 2, Lemma 1 expansions | `node_left_asymp`, `node_right_asymp`, `node_right_asymp_even` ($o(1/n^2)$ uniform in $j$ and $x$) |
| [NodalBranchCounting.lean](Papers/arxiv_2503_01403/NodalBranchCounting.lean) | Section 2, Sturm–Dirac phase counting | Branch-counting bounds on $[0, \pi/2]$ and $[\pi/2, \pi]$ |
| [NodalBranchApprox.lean](Papers/arxiv_2503_01403/NodalBranchApprox.lean) | Section 2, branch approximations | Uniform sine/cosine phase approximations for $\psi_1$ and $\psi_1'$ |
| [NodalCountBounds.lean](Papers/arxiv_2503_01403/NodalCountBounds.lean) | Section 2, branch boundary estimates | Uniform boundary and midpoint separation estimates |
| [NodalCountCases.lean](Papers/arxiv_2503_01403/NodalCountCases.lean) | Section 2, Lemma 1 bridge gluing | `nodal_count_case34` (two-branch and single-bridge-zero gluing across $x = \pi/2$) |
| [NodalCount.lean](Papers/arxiv_2503_01403/NodalCount.lean) | Section 2, Lemma 1 count & ordering | `nodal_count_and_ordering` ($n$ strictly ordered simple nodes in $(0, \pi)$) |
| [NodalDensity.lean](Papers/arxiv_2503_01403/NodalDensity.lean) | Section 2, Theorem 2 sets & density | `nodalSet` ($E$), `evenNodalSet` ($E_0$), `phi1`, `phi2`, `phi`, `psi1Limit`, `psi2Limit`, `psiLimit`, `nodal_density_even`, `evenNodalSet_dense`, `nodalSet_dense` |
| [NodalLimits.lean](Papers/arxiv_2503_01403/NodalLimits.lean) | Section 2, Theorem 2, eqs. (16)–(18) | `theorem2` (existence and convergence of branch-localized sequences to $\Phi$ and $\Psi$) |
| [NodalReconstruction.lean](Papers/arxiv_2503_01403/NodalReconstruction.lean) | Section 2, Theorem 3 & Example 1 | `theorem3`, `exampleProblem`, `example1`, `nodalAllNWitness`, `nodal_count_all_n_nonvacuous` |
| [ErrataCounterexamples.lean](Papers/arxiv_2503_01403/ErrataCounterexamples.lean) | Source discrepancy disproofs | Constructive counterexamples for eqs. (12), (14), (15), Lemma 1, Theorem 3, and Example 1 |
| [BoundaryCounterexamples.lean](Papers/arxiv_2503_01403/BoundaryCounterexamples.lean) | Boundary-phase errata disproofs | Constructive counterexamples (`zeroPhaseProblem`, `zeroThetaMassProblem`) showing necessity of `nodalT1Star ≠ 0` and `θ ≠ 0` |

## Verification

- Built cleanly from the repository root with zero warnings or `sorry`s:
  - `lake build`
  - `lake exe runLinter --no-build`
  - `lake exe module-system Papers.arxiv_2503_01403`
  - `lake exe axioms --module Papers.arxiv_2503_01403`

## Formalization Notes

Formalizing Baki Keskin, *"Inverse nodal problems for Dirac differential operators with jump condition"*, `arXiv:2503.01403v1` (`main.tex`), revealed several algebraic sign/typographical discrepancies and omitted boundary/quadrant hypotheses. All discrepancies are repaired in the main Lean 4 formalization, and each mathematical discrepancy is paired with a compiling counterexample on explicit `DiscontinuousDiracProblem` instances in [ErrataCounterexamples.lean](Papers/arxiv_2503_01403/ErrataCounterexamples.lean) and [BoundaryCounterexamples.lean](Papers/arxiv_2503_01403/BoundaryCounterexamples.lean).

1. **Equation (12) — $\sigma^-$ sign and $\cos\theta/\sin\theta$ typo in $\psi_2(x, \mu)$ for $x > \pi/2$** (`main.tex`, line 248)
   - *Source statement*: Prints $+\frac{\sigma^- m \sin\theta}{\mu}\sin[\mu x - \rho(x) - \mu\pi + 2\rho(\pi/2)]$.
   - *Actual value*: Integrating equation (8) via integration by parts gives $-\frac{\sigma^- m \cos\theta}{\mu}\sin[\mu x - \rho(x) - \mu\pi + 2\rho(\pi/2)]$ (matching the $+\sigma^- \sin[\dots + \theta]$ principal term under $\theta$-differentiation/gauge transformation).
   - *Formalization & counterexample*: `psi₂RightAsymp` in [RightJumpAsymptotics.lean](Papers/arxiv_2503_01403/RightJumpAsymptotics.lean) and `theorem1_right` / `theorem1` in [Asymptotics.lean](Papers/arxiv_2503_01403/Asymptotics.lean) prove the true asymptotic; [`eq12_counterexample`](Papers/arxiv_2503_01403/ErrataCounterexamples.lean) disproves the printed formula at $x = \pi$ on `exampleProblem` ($V(x) = -\cos x$, $\theta = \beta = 1$, $\sigma = 2$, $m = 2$).

2. **Typographical symbol in defining $\Delta(\mu)$** (`main.tex`, line 444)
   - *Source statement*: Reads *"The function $\Delta(\mu)$ is entire in $\lambda$."*
   - *Formalization note*: $\lambda$ is a typo for the spectral parameter $\mu$; [`differentiable_characteristicFunction`](Papers/arxiv_2503_01403/Entirety.lean) formalizes entirety in $\mu \in \mathbb{C}$. (Also, equation (14) at line 461 writes $o(e^{\lvert \tau \rvert x}/\mu)$ for $x = \pi$, formalized as $e^{\lvert \mathrm{Im}\,\mu \rvert \pi}/\lVert \mu \rVert$ in `characteristicFunction_asymp`.)

3. **Equation (14) — incorrect $O(1/\mu)$ coefficient in $\Delta(\mu)$** (`main.tex`, lines 457–461)
   - *Source statement*: Writes $+\frac{\sigma^- m}{\mu}(\cos\beta - \cos\theta)\sin\theta \sin(2\rho(\pi/2))$, which vanishes identically whenever $\theta = \beta$.
   - *Actual value*: Substituting equations (11)–(12) into $\Delta(\mu) = \sin\beta\,\psi_1(\pi, \mu) + \cos\beta\,\psi_2(\pi, \mu)$ yields $-\frac{\sigma^- m}{\mu}\cos(\beta - \theta)\sin(2\rho(\pi/2))$.
   - *Formalization & counterexample*: `characteristicFunction_asymp` in [Eigenvalues.lean](Papers/arxiv_2503_01403/Eigenvalues.lean) proves the corrected formula; [`eq14_counterexample`](Papers/arxiv_2503_01403/ErrataCounterexamples.lean) disproves the printed error bound on `exampleProblem` (where $\theta = \beta = 1$, $\rho(\pi/2) = -1$).

4. **Eigenvalue and $\mu_n^{-1}$ asymptotics — omitted $O(1/n)$ eigenvalue shift and $\gamma_n^2 / (n^2\pi^2)$ expansion term** (`main.tex`, unnumbered `equation*` display at lines 487–492, and lines 648–674)
   - *Source statement*: The unnumbered display at lines 487–492 writes $\mu_n = n[1 - \frac{\beta - \theta}{n\pi} + \frac{(-1)^n}{n\pi}\arcsin\gamma + o(\frac{1}{n})]$ (which expands to $\mu_n = \mu_n^0 + o(1)$), and lines 648–649 then invert this as $\mu_n^{-1} = \frac{1}{n}\{1 + \frac{\beta - \theta}{n\pi} - \frac{(-1)^n}{n\pi}\arcsin\gamma + o(\frac{1}{n})\}$ (treating $\mu_n - \mu_n^0$ as $o(1/n)$ and omitting both the $O(1/n)$ eigenvalue shift and the quadratic $\gamma_n^2 / (n^2\pi^2)$ binomial term in Lemma 1 and Theorem 2).
   - *Actual value*: Expanding $\Delta(\mu_n) = 0$ via equation (14) shows $\mu_n = \mu_n^0 + \frac{E_n}{n\pi} + o(1/n)$ (`eigenvalue_second_order_asymp`), where $E_n = \mathrm{eigenvalueShiftLimit}(L, n)$ is generically nonzero even when $V = 0$ or $m = 2$. Inverting $\mu_n = n - \frac{\gamma_n}{\pi} + \frac{E_n}{n\pi} + o(1/n)$ to $o(1/n^2)$ yields $\mu_n^{-1} = \frac{1}{n} + \frac{\gamma_n}{n^2\pi} + \frac{\gamma_n^2}{n^3\pi^2} - \frac{E_n}{n^3\pi} + o(1/n^3)$, shifting both the nodal expansion `nodeLeftAsymp`/`nodeRightAsymp` (Lemma 1) by $+\frac{\gamma_n^2}{n^2\pi^2}\frac{j\pi}{n} - \frac{E_n}{n^2\pi}\frac{j\pi}{n}$ and the second-order limit `psi1Limit`/`psi2Limit` (Theorem 2) by $+\frac{\gamma_0^2}{\pi^2}x - \frac{E_0}{\pi}x$.
   - *Formalization & counterexample*: `eigenvalue_second_order_asymp` in [Nodes.lean](Papers/arxiv_2503_01403/Nodes.lean) proves the exact $O(1/n)$ expansion; [`eq15_o_inv_n_counterexample`](Papers/arxiv_2503_01403/ErrataCounterexamples.lean) disproves $n\lvert \mu_n - \mu_n^0 \rvert \to 0$ on `exampleProblem` (refuting the $o(1/n^2)$ remainder in $\mu_n^{-1}$ at lines 648–649).

5. **Lemma 1 node count — omitted quadrant condition** (`main.tex`, lines 495–501)
   - *Source statement*: Claims $\psi_1(x, \mu_n)$ has exact nodes $x_n^0 < \dots < x_n^{n-1}$ in $(0, \pi)$ for all $n \ge 1$ under $0 \le \theta, \beta < \pi$ alone.
   - *Actual condition*: Exact count $n$ holds asymptotically for sufficiently large $n$ whenever $\theta, \beta \in [0, \pi)$ lie in the same half-interval $[0, \pi/2)$ or $(\pi/2, \pi)$ (`hquad`). When $\theta$ and $\beta$ lie in opposite quadrants around $\pi/2$ (e.g., $\theta = \pi/4$, $\beta = 3\pi/4$, $V = 0$, $\sigma = 1$, $m = 0$), $\psi_1(x, \mu_n)$ has only $n - 1$ nodes in $[0, \pi]$ (and $0$ nodes at $n = 1$). (Separately, the auxiliary $\arctan(C_1^*(n)/T_1^*(n))$ phase-branch localization on $(\pi/2, \pi)$ applies whenever $T_1^*(n) \ne 0$.)
   - *Formalization & counterexample*: `nodal_count_and_ordering` in [NodalCount.lean](Papers/arxiv_2503_01403/NodalCount.lean) proves the exact $n$-node theorem under the same-quadrant condition; [`lemma1_opposite_quadrant_counterexample`](Papers/arxiv_2503_01403/ErrataCounterexamples.lean) exhibits the $(n - 1)$-node counterexample on `oppositeQuadrantProblem`.

6. **Lemma 1 left-branch asymptotic formula ($x < \pi/2$)** (`main.tex`, lines 504–512, 721–730)
   - *Source statement*: Prints $-\frac{\cot\theta}{n}$, $+\frac{m\cot\theta}{n^2}$, and $+\frac{m^2 x \csc^2\theta}{2n^2}$, and omits the $E_n$ eigenvalue-shift term.
   - *Actual value*: From equation (9), $\psi_1(x, \mu_n) = 0$ expands around $\mu_n x - \rho(x) - \theta + \pi/2 = j\pi$ (since $\cos(\alpha - \theta) = \sin(\alpha - \theta + \pi/2)$), giving leading shift $\frac{\theta - \pi/2}{n}$ (not $-\frac{\cot\theta}{n}$, which confuses $\mathrm{arccot}(\tan\theta) = \pi/2 - \theta$ with $-\cot\theta$), second-order mass terms $\frac{m \sin\theta \cos\theta}{n^2} + \frac{m^2 x}{2 n^2}$, and $-\frac{E_n}{n^2 \pi}\frac{j\pi}{n}$.
   - *Formalization & counterexample*: `nodeLeftAsymp` and `node_left_asymp` in [Nodes.lean](Papers/arxiv_2503_01403/Nodes.lean) and [NodalAsymptotics.lean](Papers/arxiv_2503_01403/NodalAsymptotics.lean); [`lemma1_left_asymp_counterexample`](Papers/arxiv_2503_01403/ErrataCounterexamples.lean) disproves all three printed coefficients on `exampleProblem`.

7. **Lemma 1 right-branch asymptotic formula ($x > \pi/2$) and missing $T_1^*(n) \ne 0$ condition** (`main.tex`, lines 514–674, 717–759)
   - *Source statement*: Writes $+\sigma^- (-1)^n \sin(\dots)$ in $T_1^*$ (sign error from $\sin(\mu_n \pi - A)$ vs $\sin(n\pi - \gamma_n - A)$ at $n\pi$), drops $\arctan(\cdot)$ in $\frac{C_1^*}{T_1^*}$ (lines 614–616), omits $E_n$, carries sign/argument errors into $T_2^*$ and $M^*$, and divides by $T_1^*(n)$ without requiring $T_1^*(n) \ne 0$.
   - *Actual value & condition*: Using $\sin(\mu_n \pi - 2\rho(\pi/2) - \theta) = -(-1)^n \sin(\beta - (-1)^n \arcsin\gamma + 2\rho(\pi/2))$ and solving $\sin\varphi \cdot T_1^* - \cos\varphi \cdot C_1^* = O(1/\mu_n)$ yields phase $\arctan(C_1^*/T_1^*)$ and exact `nodeRightAsymp` coefficients (`nodalT1Star`, `nodalC1Star`, `nodalT2Star`, `nodalMStar`), which require $T_1^*(n) \ne 0$ (and $T_1^*(0) \ne 0$ on the right branch in Theorem 2). When $T_1^*(n) = 0$ (e.g., `zeroPhaseProblem` with $\theta = \beta = 0$, $V = 0$, $\sigma = 2$, $m = 0$, satisfying `hquad`), `arctan(C₁*/T₁*) = 0`, whereas the actual right-branch nodes lie at $(m + 1/2)\pi/n$, diverging from `nodeRightAsymp` by at least $\pi/(2n^2)$ and converging in Theorem 2's right-branch limit at $3\pi/4$ to $\pi/2 \ne \Phi_2(3\pi/4) = 0$.
   - *Formalization & counterexamples*: `nodeRightAsymp`, `node_right_asymp`, `node_right_asymp_even`, and `theorem2` in [Nodes.lean](Papers/arxiv_2503_01403/Nodes.lean), [NodalAsymptotics.lean](Papers/arxiv_2503_01403/NodalAsymptotics.lean), and [NodalLimits.lean](Papers/arxiv_2503_01403/NodalLimits.lean); [`lemma1_right_asymp_counterexample`](Papers/arxiv_2503_01403/ErrataCounterexamples.lean) and [`lemma1_t1star_zero_counterexample`](Papers/arxiv_2503_01403/BoundaryCounterexamples.lean).

8. **Theorem 3 — reconstruction of $\theta$, $m$, missing $\theta \notin \{0, \pi/2\}$ hypothesis, and pointwise recovery of $V$** (`main.tex`, lines 86, 761–784)
   - *Source statement*: Claims $\theta = \mathrm{arccot}(-\Phi_1(0))$ and $m = \frac{\Phi_1(0)(\Phi_2(\pi)+\Phi_1(\pi/2)-\Phi_2(\pi/2)-\Phi_1(0)) + \pi \Psi_1(0)}{-\pi \Phi_1(0)}$ for all $L$ without excluding $\theta = 0$ or $\theta = \pi/2$, and states uniqueness of $V$ *"a.e. on $(0, \pi)$"*.
   - *Actual formulas & condition*: From `phi1` and `psi1Limit`, $\theta = \Phi_1(0) + \pi/2$ and, provided $\theta \notin \{0, \pi/2\}$ ($\sin\theta\cos\theta \ne 0$),
     $$m = \frac{\Psi_1(0) - (\gamma_0/\pi)\,\Phi_1(0)}{\sin\theta\cos\theta}.$$
     When $\theta = 0$ or $\theta = \pi/2$, $\sin\theta\cos\theta = 0$ and $\Psi_1$ is independent of $m$: `zeroThetaMassProblem 1` and `zeroThetaMassProblem (-1)` ($\theta = \beta = 0$, $\sigma = 1$, $V = 0$) have identical eigenvalues $\mu_n = \sqrt{n^2 + 1}$, identical nodal sets $E_0$ and $E$, and identical limits $\Phi$ and $\Psi$ on $(0, \pi) \setminus \{\pi/2\}$, while having distinct masses $1 \ne -1$; likewise `halfPiMassProblem 1` and `halfPiMassProblem (-1)` ($\theta = \pi/2$) agree on $\Phi_1$, $\Phi_2$, and $\Psi_1$ on $(0, \pi/2)$ with distinct masses $1 \ne -1$. Moreover, because $V \in W_2^1(0, \pi)$ is continuous, $\Phi'(x) - \gamma_0 / \pi = V(x)$ holds everywhere on $(0, \pi) \setminus \{\pi/2\}$ and $V$ is uniquely determined pointwise on all of $[0, \pi]$ (and, together with $\theta$ and $m$ when $\theta \notin \{0, \pi/2\}$, by any shared dense even-indexed nodal sequences of `evenNodalSet` via `theorem2`, gated on the right branch by `nodalT1Star L 0 ≠ 0` and `nodalT1Star L' 0 ≠ 0`).
   - *Formalization & counterexamples*: `theorem3` in [NodalReconstruction.lean](Papers/arxiv_2503_01403/NodalReconstruction.lean); [`theorem3_theta_counterexample`](Papers/arxiv_2503_01403/ErrataCounterexamples.lean), [`theorem3_m_counterexample`](Papers/arxiv_2503_01403/ErrataCounterexamples.lean), and [`theorem3_zero_theta_counterexample`](Papers/arxiv_2503_01403/BoundaryCounterexamples.lean).

9. **Example 1 — numerical evaluation using misprinted formulas** (`main.tex`, lines 786–830)
   - *Source statement*: Substitutes $V(x) = -\cos x$, $\theta = \beta = 1$, $\sigma = 2$, $m = 2$ into the misprinted Lemma 1 / Theorem 2–3 formulas, obtaining $\Phi_2(x) = -\sin x - 4\cot 1$, $\Psi_1(x) = 2\cot 1 + 2x\csc^2 1$, etc.
   - *Actual values*: On `exampleProblem`, $\rho(x) = -\sin x$, $\gamma_0 = 0$, $\Phi_1(x) = \Phi_2(x) = -\sin x + 1 - \pi/2$, $\Psi_1(0) = 2\sin 1\cos 1$, and `theorem3` reconstructs $\theta = 1$, $\gamma_0 = 0$, $V(x) = -\cos x$, and $m = 2$.
   - *Formalization & counterexample*: `exampleProblem` and `example1` in [NodalReconstruction.lean](Papers/arxiv_2503_01403/NodalReconstruction.lean); [`example1_paper_formula_counterexample`](Papers/arxiv_2503_01403/ErrataCounterexamples.lean).
