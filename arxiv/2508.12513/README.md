# Anderson Acceleration For Perturbed Newton Methods (`arXiv:2508.12513`)

Lean 4 formalization of Matt Dallas, *Anderson Acceleration For Perturbed Newton Methods*, `arXiv:2508.12513`, *Advances in Computational Science and Engineering* 6 (2025), pp. 57–75 (`https://doi.org/10.3934/acse.2025024`).

All formal definitions, convergence theorems, cited external results, counterexamples, and non-vacuity witnesses in this project are proved **under standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s and zero extra axioms.

## Source & Attribution

- **Title**: *Anderson Acceleration For Perturbed Newton Methods*
- **Author(s)**: Matt Dallas
- **Copyright**: Copyright © 2025 Matt Dallas (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2508.12513 (`arXiv:2508.12513`); DOI: https://doi.org/10.3934/acse.2025024; Advances in Computational Science and Engineering, 6 (2025), p. 57-75
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Repaired Statements

Every mathematical algorithm, definition, assumption, lemma, proposition, theorem, corollary, and Section 5 nonlinear problem formulation in Matt Dallas's paper (*Anderson Acceleration For Perturbed Newton Methods*, `arXiv:2508.12513`) is formalized under standard Lean axioms. Three statements in Section 4 require repaired hypotheses or conclusions documented with compiling counterexamples in [Formalization Notes](#formalization-notes):

1. **Section 4.1 (main linear convergence theorem)**: The null-space contraction factor $\theta_{k+1}$ is repaired to the safeguarded optimization gain $\tilde{\theta}_{k+1} = \|w_{k+1} - \lambda_{k+1} F_k \gamma_{k+1}\| / \|w_{k+1}\|$, since $\theta_{k+1}$ can vanish when safeguarding enforces $\lambda_{k+1} < 1$ (`erratum1_unsafeguarded_gain_counterexample`).
2. **Section 4.2 (adaptive safeguarding bound lemma)**: The exact equality for $|\lambda_{k+1} \gamma_{k+1}|$ is scoped to the active interior safeguarding branch $0 < \lambda_{k+1} < 1$, since adaptive $\gamma$-safeguarding sets $\lambda_{k+1} = 0$ when $\gamma_{k+1} = 0$ or $\gamma_{k+1} \ge 1$ (`erratum2_gammabound_ge_one_counterexample`, `erratum2_gammabound_depthOne_zero_counterexample`).
3. **Section 4.2 (superlinear order preservation theorem)**: Superlinear order preservation (`theorem_generalized_nonsingular_case` and `corollary_general_power_p`) explicitly includes the missing smallness condition $C\rho^{\mu - 1} < 1$ and $w_{\mathrm{prev}} \ne 0$ (`erratum3_missing_smallness_counterexample`).
4. **Section 4.2 (nonisolated solution-set remark)**: Formalized as `remark_nonisolated_solution_set` for nonempty $X^*$ with power-$p$ safeguarding $p \ge \mu + 1$ (e.g. $p = 3$ for quadratic $\mu = 2$) under explicit residual growth (`K_w`), map Lipschitz (`K_d`), and prior-step contraction (`C₀`) hypotheses.
5. **Section 5 empirical outputs**: `Benchmarks.lean` formalizes the exact continuous and discrete Chandrasekhar $H$-equations, the steady incompressible Coanda channel Navier–Stokes BVP, and the Beh1–Beh4 test functions together with their conservation, symmetry, $2$-regularity, and local error bound properties. Floating-point solver iteration counts, residual norms, and plots are empirical computer experiments outside the mathematical theorem inventory.

## Module Map

- [`Papers/arxiv_2508_12513.lean`](Papers/arxiv_2508_12513/) — Root module re-exporting all submodules below.
- [`Algorithms.lean`](Papers/arxiv_2508_12513/Algorithms.lean) — Standing notation, Newton (Algorithm 1), perturbed Newton (Algorithm 2), SVD orthogonal conjugation reduction and pNM special cases, Anderson acceleration `AA(m)` (Algorithm 3) and $\theta_{k+1}$, adaptive $\gamma$-safeguarding (Algorithm 4), $\gamma\mathrm{AApNM}(m=1,r)$ (Algorithm 5), and Levenberg–Marquardt (Algorithm 6).
- [`TwoRegularPNM.lean`](Papers/arxiv_2508_12513/TwoRegularPNM.lean) — $2$-regularity operator equivalences, starlike sector `starlikeDomain`, Izmailov–Kurennoy–Solodov (2018) Lemma 1 and Theorem 1, `PaperTwoRegularAssumptions`, pNM error expansions, and Erratum 1 counterexamples.
- [`LinearStepBounds.lean`](Papers/arxiv_2508_12513/LinearStepBounds.lean) — 1D null-space projection geometry, parameter calibration, pointwise sector bounds, initial step contraction, and depth-1 safeguarded algebraic setup.
- [`LinearConvergence.lean`](Papers/arxiv_2508_12513/LinearConvergence.lean) — Repaired main linear convergence theorem (`theorem_main_linear_convergence_within`, `theorem_main_linear_convergence`, and asymptotic $m=1$ corollary `theorem_main_asymptotic_linear_convergence`).
- [`Superlinear.lean`](Papers/arxiv_2508_12513/Superlinear.lean) — Repaired adaptive safeguarding bound (`lemma_gammabound`), Erratum 2–3 counterexamples, repaired superlinear order preservation (`theorem_generalized_nonsingular_case`), `remark_nonisolated_solution_set`, `corollary_general_power_p`, and 2D joint witness `superlinear_euclid2_witness`.
- [`LevenbergMarquardt.lean`](Papers/arxiv_2508_12513/LevenbergMarquardt.lean) — Section 4.3 nonsingular local error bound, Kanzow–Yamashita–Fukushima (2004) Theorem 2.6 quadratic convergence, Izmailov–Kurennoy–Solodov (2018) Proposition 1 failure of local error bounds at $2$-regular / isolated singular zeros, $\gamma\mathrm{AALM}$ convergence theorems in singular and nonsingular regimes, and 2D joint non-vacuity witnesses.
- [`LevenbergMarquardtErrorBound.lean`](Papers/arxiv_2508_12513/LevenbergMarquardtErrorBound.lean) — Trajectory-level superlinear ($\mu \in (1, 2)$ for $p = 2$) and quadratic ($p \ge 3$) convergence of $\gamma\mathrm{AALM}$ under `IsLocalErrorBoundOn` and a 2D non-isolated manifold witness.
- [`Benchmarks.lean`](Papers/arxiv_2508_12513/Benchmarks.lean) — Section 5 nonlinear problem models: Chandrasekhar $H$-equation, Coanda channel Navier–Stokes BVP and $\mathbb{Z}_2$ reflection symmetry, and AALM benchmarks Beh1–Beh4.
- [Formalization Notes](#formalization-notes) — Detailed statement discrepancies, counterexamples, and repairs.

### Reusable `PaperLib` Modules Developed

- `PaperLib.Analysis.Calculus.TwoRegularity.Basic`, `PerturbedNewton`, `Convergence` — $2$-regularity of $C^2$ operators, SVD orthogonal reduction, starlike sectors, Izmailov–Kurennoy–Solodov perturbed Newton lemma and local linear convergence theorem, and 2D nonlinear witnesses.
- `PaperLib.Analysis.FixedPoint.AdaptiveSafeguarding` — Bilinear-form Anderson depth-1 optimality, adaptive $\gamma$-safeguarding $\lambda_p$, gain lower bounds, superlinear order preservation (single-point and nonempty solution sets), and sharpness counterexamples.
- `PaperLib.Optimization.LevenbergMarquardt.OperatorErrorBound` — Operator Levenberg–Marquardt steps, local error bounds, nonsingular Jacobian error bound, single-step bounds, and Kanzow–Yamashita–Fukushima quadratic convergence theorem.

## Formalization Notes

Reference source: Matt Dallas, *Anderson Acceleration For Perturbed Newton Methods*, `arXiv:2508.12513` (`AApNM_final_arxiv_version.tex`, DOI `10.3934/acse.2025024`).

The following three statement discrepancies were identified while formalizing Section 4 of `arXiv:2508.12513`; each has a compiling Lean 4 counterexample satisfying all stated standing assumptions and a sharp repaired theorem proved under standard Lean axioms.

### 1. Theorem 4.1 (Section 4.1): Unsafeguarded vs. Safeguarded Optimization Gain

- **Compiled source statement** (`AApNM_final_arxiv_version.tex`, Theorem 4.1, lines 276–284): Under Assumption 4.1, Theorem 4.1 writes the null-space contraction estimate as
  $$\|P_N e_{k+1}\| \le \kappa\,\theta_{k+1}\,\|P_N e_k\|, \qquad \kappa \in (0, 1),$$
  where $\theta_{k+1} = \|w_{k+1} - F_k \gamma_{k+1}\| / \|w_{k+1}\|$ (line 192) is the *unsafeguarded* optimization gain.
- **Discrepancy**: In $\gamma\mathrm{AApNM}(m=1, r)$ (Algorithm 5, lines 220–232), the extrapolation step scales $\gamma_{k+1}$ by $\lambda_{k+1} \in [0, 1]$ from Algorithm 4 (lines 203–216). When $\theta_{k+1} = 0$ and safeguarding enforces $\lambda_{k+1} < 1$, the residual $w_{k+1} - \lambda_{k+1}\gamma_{k+1}(w_{k+1} - w_k)$ remains nonzero while $\theta_{k+1}$ vanishes, causing $P_N e_{k+1} \ne 0$ to exceed $\kappa\,\theta_{k+1}\,\|P_N e_k\| = 0$.
- **Counterexamples**: Proved in `Papers/arxiv_2508_12513/TwoRegularPNM.lean` as `erratum1_unsafeguarded_gain_counterexample` and `erratum1_unsafeguarded_gain_local_counterexample`: on $f(x) = \frac{1}{2}x^2$ over $\mathbb{R}^1$ ($x^* = 0$, $v^* = 1$, $\Omega = 0$, $\omega = 0$), which satisfies `PaperTwoRegularAssumptions`, every $r \in (0, 1)$ and $x_0 = t \in (0, \varepsilon)$ inside the starlike domain produces $w_1 = -t/2$, $w_2 = -t/4$, $\gamma_2 = -1$, and unsafeguarded gain $\theta_2 = 0$, whereas safeguarding yields $\lambda_2 = \beta_2 / (1 - \beta_2) < 1$ ($\beta_2 = \min(1/2, r)/2 \in (0, 1/4]$) and $P_N e_2 = x_2 = t(1 - 2\beta_2)/(4(1 - \beta_2)) \ne 0$, refuting $\|P_N e_2\| \le \kappa\,\theta_2\,\|P_N e_1\|$ for all $\kappa \in \mathbb{R}$. (Note also the minor typographical placement of the exponent inside `\|e_k^2\|` in line 280 for $\|e_k\|^2$.)
- **Resolution**: Proved in `Papers/arxiv_2508_12513/LinearConvergence.lean` (`theorem_main_linear_convergence_within`, `theorem_main_linear_convergence`, and `theorem_main_asymptotic_linear_convergence`) by replacing $\theta_{k+1}$ with the safeguarded optimization gain
  $$\tilde{\theta}_{k+1} := \frac{\|w_{k+1} - \lambda_{k+1} F_k \gamma_{k+1}\|}{\|w_{k+1}\|},$$
  which satisfies $\tilde{\theta}_{k+1} \ge (1 - r)/(1 + r) > 0$ and $\|P_N e_{k+2}\| \le \kappa\,\tilde{\theta}_{k+1}\,\|P_N e_{k+1}\|$.

### 2. Lemma 4.1 (Section 4.2): Equality Case Scope

- **Compiled source statement** (`AApNM_final_arxiv_version.tex`, Lemma 4.1, lines 294–312): For $\eta_{k+1} = \|w_{k+1}\|/\|w_k\| < 1$, $r \in (0, 1)$, and $\beta_{k+1} = \min\{\eta_{k+1}, r\}\eta_{k+1}$, Lemma 4.1 asserts that
  $$|\lambda_{k+1}\gamma_{k+1}| = \frac{\beta_{k+1}}{1 + \mathrm{sign}(\gamma_{k+1})\beta_{k+1}}$$
  whenever $\lambda_{k+1} < 1$.
- **Discrepancy**: Lines 209–210 of Algorithm 4 set $\lambda_{k+1} = 0$ (hence $\lambda_{k+1} < 1$) whenever $\gamma_{k+1} = 0$ or $\gamma_{k+1} \ge 1$. On those branches $|\lambda_{k+1}\gamma_{k+1}| = 0$, whereas $\beta_{k+1} / (1 + \mathrm{sign}(\gamma_{k+1})\beta_{k+1}) > 0$ whenever $0 < \eta_{k+1} < 1$ and $r > 0$.
- **Counterexamples**: Proved in `Papers/arxiv_2508_12513/Superlinear.lean` as `erratum2_gammabound_ge_one_counterexample` ($\gamma = 2 \ge 1$, $\eta = 1/2$, $\lambda = 0 < 1$) and `erratum2_gammabound_depthOne_zero_counterexample` (a 2D linear contraction $g(x_1, x_2) = \frac{1}{2}(x_1 + x_2, -x_1 + x_2)$ from $x_0 = (-2, 0)$ yielding depth-1 weight $\gamma_2 = 0$, $\eta_2 = 1/\sqrt{2} < 1$, and $\lambda_2 = 0 < 1$, where $|\lambda_2\gamma_2| = 0 \ne \beta_2 / (1 + s\beta_2)$ for all $s \in \{-1, 0, 1\}$). Note that `gammaDepthOne_lt_half_of_norm_div_lt_one` shows $\gamma_{k+1} < 1/2$ automatically when $m = 1$ and $\eta_{k+1} < 1$, so $\gamma_{k+1} = 0$ is the active depth-1 boundary case.
- **Resolution**: Proved in `Papers/arxiv_2508_12513/Superlinear.lean` as `lemma_gammabound`, establishing $|\lambda_{k+1}\gamma_{k+1}| \le \beta_{k+1}/(1 - \beta_{k+1})$ unconditionally and exact equality $|\lambda_{k+1}\gamma_{k+1}| = \beta_{k+1}/(1 + \mathrm{sign}(\gamma_{k+1})\beta_{k+1})$ on the interior safeguarding branch $0 < \lambda_{k+1} < 1$.

### 3. Theorem 4.2 (Section 4.2): Missing Smallness Condition $C\rho^{\mu - 1} < 1$

- **Compiled source statement** (`AApNM_final_arxiv_version.tex`, Theorem 4.2, lines 316–351): Theorem 4.2 assumes $\rho \in (0, 1)$, $C > 0$, $\mu \in (1, 2]$, $\|e_{k+1}^{fp}\| \le C\|x_k - x^*\|^\mu$ on $B_\rho(x^*)$ with $x_k + w_{k+1} \in B_\rho(x^*)$ and $x_k \to x^*$, and $\|w_{k+1}\|/\|w_k\| \le r$, without requiring $C\rho^{\mu - 1} < 1$ (or $w_k \ne 0$).
- **Discrepancy**: Without $C\rho^{\mu - 1} < 1$, the reverse-triangle lower bound $(1 - C\rho^{\mu - 1})\|x_k - x^*\| \le \|w_{k+1}\|$ (line 334) and the ratio constant $C_1 = (1 + C\rho^{\mu - 1})/(1 - C\rho^{\mu - 1})$ (line 340) can have nonpositive denominator ($1 - C\rho^{\mu - 1} \le 0$), and $g$ can admit nonzero fixed points ($w_1 = 0$) or violate any uniform $\hat{C}$ bound across contracting pairs in $B_\rho(x^*)$.
- **Counterexamples**: Proved in `Papers/arxiv_2508_12513/Superlinear.lean` as `erratum3_missing_smallness_counterexample`:
  1. For $g_3(x) = 3x^2$ on $\mathbb{R}^1$ ($x^* = 0$, $C = 3$, $\mu = 2$, $\rho = 1/2$, $C\rho^{\mu - 1} = 3/2 > 1$), the point $x_0 = 1/3 \in B_{1/2}(0)$ is a fixed point ($g_3(x_0) - x_0 = 0$) that neither converges to $0$ nor has nonzero residual.
  2. At the critical boundary $C\rho^{\mu - 1} = 1$ with $g_2(x) = 2x^2$ on $\mathbb{R}^1$ ($x^* = 0$, $C = 2$, $\mu = 2$, $\rho = 1/2$, $r = 1/2$), $g_2$ maps $B_{1/2}(0)$ into $B_{1/2}(0)$ and satisfies $g_2^{[k]}(x_0) \to 0$ for every $x_0 \in B_{1/2}(0)$, yet $1 - C\rho^{\mu - 1} = 0$ and for every $\hat{C} \in \mathbb{R}$ there exist $x_{\mathrm{curr}}, x_{\mathrm{prev}} \in B_{1/2}(0)$ with $w_{\mathrm{prev}} \ne 0$ and $\|w_{\mathrm{curr}}\| \le \frac{1}{2}\|w_{\mathrm{prev}}\|$ such that $\|x_{\mathrm{next}}^{\gamma AA} - 0\| > \hat{C}\|x_{\mathrm{curr}} - 0\|^2$.
- **Resolution**: Proved in `Papers/arxiv_2508_12513/Superlinear.lean` as `theorem_generalized_nonsingular_case` (and `corollary_general_power_p` for general $p \ge 2$ and $\mu \in (1, p]$) under the explicit hypotheses $C\rho^{\mu - 1} < 1$ and $w_{\mathrm{prev}} \ne 0$ (which automatically yield $g(x^*) = x^*$ and remove the $\rho < 1$ restriction).
