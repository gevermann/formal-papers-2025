# A priori bounds for certified Krawczyk homotopy tracking (`arXiv:2512.01355`)

## Source & Attribution

- **Title**: *A priori bounds for certified Krawczyk homotopy tracking*
- **Author(s)**: Kisun Lee
- **Copyright**: Copyright © 2025 Kisun Lee (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2512.01355v1 (`arXiv:2512.01355v1`); arXiv math.AG (2025-12-01)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` file are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Scope

This formalization covers all mathematical definitions, lemmas, propositions, theorems, algorithms, and exact univariate validation examples in the compiled text of Kisun Lee, *A priori bounds for certified Krawczyk homotopy tracking* (`arXiv:2512.01355v1`, `main.tex`, lines 50–851), under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

- **Formalized in full**:
  - **Section 2.1–2.2**: Complex box-norm $\|x\| = \max_i \max\{|\Re(x_i)|, |\Im(x_i)|\}$ on $\mathbb{C}^n$, induced operator norm on $\mathbb{C}^{n \times n}$, complex rectangular interval arithmetic on `NumericalAnalysis.ComplexRectInterval`, the Krawczyk operator $K(F, x, r, Y)$, and **Theorem 1** (existence, uniqueness in $x + rB$, error bound $\|x - x^\star\| \le r\rho$, and $\rho$-Lipschitz continuity of $z \mapsto z - YF(z)$).
  - **Section 3.1–3.2**: Affine linear parameter homotopies $F_{t+dt}(x) = F_t(x) + dt\, F^{(1)}(x)$, **Theorem 2** (Eq. (2): explicit *a priori* stepsize bound guaranteeing $\tau$-approximate certification over $[t_0, t_0 + dt]$), and execution traces of **Algorithm 3** (`AprioriTrack`).
  - **Section 4.1**: Weighted path length $L$, path velocity identity (Eq. (4)), **Lemma 3** (Eq. (5): lower bound $\|(JF_t(x(t))^{-1} JF_{t_0}(y)) u\| \ge \frac{1}{1+\tau}\|u\|$), and **Theorem 4** (Eqs. (6)–(7): iteration count upper bound in terms of $L$, both for exact termination $t_P = 1$ and general termination $t_{P-1} < 1 \le t_P$; see `## Formalization Notes` below for two minor hypothesis/boundary refinements in Section 4.1).
  - **Section 4.2**: Smale's $\beta(F, x)$ and $\gamma(F, x)$ invariants and **Proposition 5** (Eq. (9): certification radius lower bound $r_i \ge \frac{\beta(F_{t_i}, y_i)}{\rho + 1}$ for $\gamma(F_{t_i}, y_i) r_i \le 1 - \frac{\sqrt{2}}{2}$).
  - **Section 5.2**: Exact univariate quadratic homotopy validation $F_t(x) = x^2 - mt + t - 1$ ($m > 1$) with $r(t) = 0.05$ and $L = 20(\sqrt{m} - 1)$, plus joint intended-domain non-vacuity witnesses and counterexamples for Section 4.1.
- **Out of scope (empirical benchmarks)**: Sections 5.1 and 5.3 (Tables 1 and 3, Figure 1) report empirical Julia/`Nemo.jl` runtime and iteration tables without formal mathematical claims and are omitted.

## Section-to-Module Mapping

| Source Reference (`main.tex`) | Lean Module | Key Declarations (`Papers.arxiv_2512_01355`) |
| --- | --- | --- |
| Section 2.1 (lines 83–104) | `Papers/arxiv_2512_01355/BoxNorm.lean` | `complexBoxNorm`, `boxNorm`, `BoxSpace`, `toBoxCLM`, `matrixBoxNorm`, `IntervalVec`, `IntervalMat`, `closedBox`, `unitBox`, `scaleBox`, `krawczykOperator` (via `Krawczyk.lean`) |
| Section 2.2, Theorem 1 (lines 106–128) | `Papers/arxiv_2512_01355/Krawczyk.lean` | `HasJacobianOn`, `EnclosesJacobianOn`, `krawczykOperator`, `mem_krawczykOperator`, `IsApproxSol`, `IsApproxSolStrict`, `IsPointwiseApproxSol`, `quasiNewton`, `quasiNewton_lipschitzOn`, `thm_krawczyk_pointwise`, `thm_krawczyk` |
| Section 3.1–3.2, Theorem 2 (Eq. (2), lines 205–333) & Algorithm 3 | `Papers/arxiv_2512_01355/StepsizeBound.lean` | `IsAffineLinearHomotopy`, `exactJacobianBox`, `aPrioriStepSize`, `thm_stepsize_bound`, `thm_stepsize_bound_certifies`, `AprioriTrackTrace`, `AprioriTrackTrace.certifies_step`, `AprioriTrackTrace.certifies_interval`, `AprioriTrackTrace.certifies_endpoint_one` |
| Section 4.2, Proposition 5 (Eq. (9), lines 456–508) | `Papers/arxiv_2512_01355/AlphaRadius.lean` | `smaleBeta`, `smaleGammaTerm`, `smaleGamma`, `HasSmaleTaylorBound`, `prop_radii_bound` |
| Section 4.1, Eq. (4), Lemma 3 (Eq. (5)) & Theorem 4 (Eqs. (6)–(7), lines 348–454) | `Papers/arxiv_2512_01355/Complexity.lean` | `weightedPathIntegrand`, `weightedPathLength`, `path_velocity_eq`, `lem_inv_jacobian_mulVec_lower_bound`, `lem_inv_jacobian_lower_bound`, `thm_complexity`, `thm_complexity_overshoot` |
| Section 5.2 (lines 671–728) & Section 4.1 notes | `Papers/arxiv_2512_01355/Examples.lean` | `quadHomotopy`, `quadSolPath`, `quadHomotopy_on_solPath`, `quadSolPath_velocity`, `quadHomotopy_weightedPathLength`, `quadHomotopy_nonvacuity_witness`, `thm_complexity_nonvacuity_witness`, `errata_eq_eta_counterexample`, `errata_terminal_time_overshoot` |
| Barrel export | `Papers/arxiv_2512_01355.lean` | Re-exports all six submodules above |

## Formalization Notes

Two localized refinements in Section 4.1 of `main.tex` (`arXiv:2512.01355v1`) were identified and formalized alongside sharp repairs:

1. **Jacobian factor in Eq. (6) (Section 4.1, `main.tex:369`, `main.tex:395–398`, `main.tex:437–444`)**:
   - The compiled text states condition Eq. (6) with the spatial Jacobian $JF_t(z)$ inside the supremum, $r(t) \sup_{z \in x(t) + r(t)B} \|JF_t(x(t))^{-1} JF_t(z)\| \le \eta \|JF_t(x(t))^{-1} F^{(1)}(x(t))\|$, and at `main.tex:443` combines it with the *a priori* stepsize formula Eq. (2) (`main.tex:270`) to deduce $\Delta t_i \ge \frac{(\tau - \rho) r_i}{(1 + \eta) \|JF_{t_i}(y_i)^{-1} F^{(1)}(y_i)\|}$. Because Eq. (2) depends on $\sup_{z \in y_i + r_i B} \|Y_i JF^{(1)}(z)\|$, bounding $JF_{t_i}(z)$ alone does not control $JF^{(1)}(z)$.
   - **Formal counterexample**: `Papers.arxiv_2512_01355.errata_eq_eta_counterexample` (`Papers/arxiv_2512_01355/Examples.lean`) constructs the $1$-dimensional affine linear homotopy $F_t(x) = x - \frac{1}{100} t + 100 t x^2$ on $\mathbb{C}^1$ at $t_0 = 0$, $y_0 = 0$, $r_0 = \frac{1}{10}$, $\rho = \frac{1}{8}$, $\tau = \frac{7}{8}$, where Eq. (6) holds with $\eta = 10$ while $\Delta t_0 \le \frac{15}{402} < \frac{15}{22} = \frac{(\tau - \rho) r_0}{(1 + \eta) \|Y_0 F^{(1)}(y_0)\|}$.
   - **Repaired formulation**: Replacing $JF_{t_i}(z)$ by $JF^{(1)}(z)$ in Eq. (6), i.e. $r_i \sup_{z \in y_i + r_i B} \|Y_i JF^{(1)}(z)\| \le \eta \|Y_i F^{(1)}(y_i)\|$, yields the intended lower bound on $\Delta t_i$ and the complexity theorem (`Papers.arxiv_2512_01355.thm_complexity` and `Papers.arxiv_2512_01355.thm_complexity_overshoot` in `Papers/arxiv_2512_01355/Complexity.lean`).

2. **Terminal time $t_P = 1$ versus $t_P \ge 1$ in `AprioriTrack` (Section 4.1, `main.tex:411` vs. Algorithm 3, `main.tex:322–328`)**:
   - The proof of Theorem 4 (`main.tex:411`) writes the time grid of Algorithm 3 (`main.tex:322–328`) as $0 = t_0 < t_1 < \cdots < t_{P-1} < t_P = 1$, whereas Algorithm 3 loops while $t < 1$ and updates $t \leftarrow t + dt$ without clamping the final step to $1 - t$, so in general $t_{P-1} < 1 \le t_P$.
   - **Formal counterexample**: `Papers.arxiv_2512_01355.errata_terminal_time_overshoot` (`Papers/arxiv_2512_01355/Examples.lean`) constructs an `AprioriTrackTrace` for $F_t(x) = x - t$ on $\mathbb{C}^1$ with $\rho = \frac{1}{8}$, $\tau = \frac{7}{8}$, and $r_0 = r_1 = 1$, terminating after $P = 2$ steps at $t_2 = \frac{3}{2} > 1$.
   - **Repaired formulation**: `Papers.arxiv_2512_01355.thm_complexity` proves $P \le \frac{(1 + \tau)(1 + \eta)}{(\tau - \rho) r_{\min}} L$ under $t_P = 1$, while `Papers.arxiv_2512_01355.thm_complexity_overshoot` proves $P - 1 \le \frac{(1 + \tau)(1 + \eta)}{(\tau - \rho) r_{\min}} L$ whenever $t_{P-1} < 1 \le t_P$.
