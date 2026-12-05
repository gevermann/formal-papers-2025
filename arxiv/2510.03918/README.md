# Convex Pollution Control of Wastewater Treatment Systems (`arXiv:2510.03918`)

Lean 4 formalization of the mathematical models, convex relaxations, second-order cone
reformulations, polyhedrality theorems, and receding-horizon model-predictive control (MPC)
formulation in Joshua A. Taylor, *"Convex Pollution Control of Wastewater Treatment Systems"*
(`arXiv:2510.03918`).

## Formalization Notes

The following notes document minor typographical slips, index conventions, and boundary conditions
in Joshua A. Taylor, *"Convex Pollution Control of Wastewater Treatment Systems"*
(`arXiv:2510.03918`, submitted 2025-10-04) encountered during formalization:

1. **Initial-condition lookback length (`Section 2.3`)**:
   The preprint defines $\tau^{\mathrm{IC}} = \max(\max_{e \in \mathcal{P}} d_e, K, 3)$ and states
   that this window captures both pipe transit delays $d_e$ and earlier multistep periods $n - k$
   ($k \in \{0, \dots, K\}$). When $n = 0$, $k = K$, and pipe delay $d_e$ are combined in
   $\mathcal{D}_{V_i}(n - k)$, the delayed flow index $n - k - d_e = -K - d_e$ can fall below
   $-\tau^{\mathrm{IC}}$ (for instance, when $K = 2$ and $d_{\max} = 2$, $\tau^{\mathrm{IC}} = 3$
   while $0 - 2 - 2 = -4 < -3$; see `paperLookback_insufficient` in
   `DiscretizationActuation.lean`). Strengthening the bound to $K + d_{\max} \le \tau^{\mathrm{IC}}$
   ensures all delayed lookback indices remain inside $\{-\tau^{\mathrm{IC}}, \dots, H\}$
   (`sub_sub_pipeDelay_mem_timeWindow`).

2. **Actuator setpoint-hold index range at horizon end (`Section 2.4`; `Section 4`)**:
   For $n$ satisfying $n \bmod (\Delta / \delta) = 0$, the setpoint-hold constraint
   $Q_{ij}(n) = Q_{ij}(n + m)$ for $m = 1, \dots, \Delta/\delta - 1$ indexes $n + m$ past the
   horizon endpoint $H$ whenever $n + m > H$ (for instance, in Section 4 where $H = 160$ and
   $\Delta/\delta = 5$, $n = 160 \in \mathcal{N}_{\mathrm{T}}$ satisfies $160 \bmod 5 = 0$ while
   $160 + 1 = 161 \notin \{0, \dots, 160\}$; see `section4_hold_overflow` in
   `DiscretizationActuation.lean`). In `IsInOmegaOn`, this constraint is guarded by
   $n + m \in \mathcal{N}$.

3. **Adams–Moulton step count vs. consistency order (`Section 2.3`)**:
   The preprint refers to the trapezoidal rule ($1$-step Adams–Moulton, $K = 1$) as the
   "first-order Adams-Moulton scheme" and writes "The $K^{\textrm{th}}$ order discretization" for
   the $(K + 1)$-point sum $\delta \sum_{k=0}^K \alpha_k \mathcal{D}(n - k)$. In standard linear
   multistep terminology, the $K$-step Adams–Moulton method has consistency order $K + 1$
   (order $2$ for the trapezoidal rule `adamsMoulton1`, and order $3$ for the $2$-step method
   `adamsMoulton2` used in Section 4).

4. **Notation and index slips across Sections 2–4**:
   - **Section 2.2**: Writes $\kappa_i \in \mathbb{R}^{m \times r}$ rather
     than $\mathbb{R}^{m \times r_i}$ when plant $i$ has $r_i$ reactions.
   - **Section 2.4**: Writes $i \in \mathcal{S} \setminus \mathcal{P}$ instead
     of $i \in \mathcal{S} \setminus \mathcal{T}$ for non-plant tank volume bounds, writes
     $\mathcal{U} \in \mathcal{P}$ for $\mathcal{U} \subseteq \mathcal{P}$, and omits the time
     index $(n)$ on $Q_i^{\min} \le Q_i^{\mathrm{out}} \le Q_i^{\max}$.
   - **Section 2.5**: Attaches $(n)$ to constant operating volume
     $\bar{V}_i$ and omits subscript $i$ on $T_i(n)$ in the microbial growth metric; writes
     $i \in \mathcal{S} \notin \mathcal{T}$ for $i \in \mathcal{S} \setminus \mathcal{T}$ in the
     final volume metric; and reuses outer summation indices $i$ and $n$ inside inner sums in the
     balanced utilization and balanced outflow metrics.
   - **Section 3.1.1**: Cites equation label
     `eq:Tphi` (equality) in prose when stating the relaxed inequality $T \le \phi(\xi)$
     (`eq:TphiR`).
   - **Section 3 (`\label{sec:trajectory}`, Eq. `\label{P4}`)**: Writes
     $Q_i(l) = Q_i^{\mathrm{IC}}(l), i \in \mathcal{A}$ with a single tank index $i$ for
     actuator pipe flows $Q_{ij}(l) = Q_{ij}^{\mathrm{IC}}(l), (i, j) \in \mathcal{A}$, and
     relies implicitly on the CSO epigraph balance
     $\tilde{Q}_i^{\mathrm{in}}(l) - Q_i^{\mathrm{CSO}}(l) = Q_i^{\mathrm{out}}(l)$,
     $Q_i^{\mathrm{CSO}}(l) \ge 0$ connecting $\Omega$ to the CSO objective term.
   - **Section 4**: Introduces $\kappa_i$ "for each plant
     $i \in \mathcal{S}$" (for $i \in \mathcal{T}$) and omits an `&` column separator between
     $y_i^{X, \mathrm{NH}_4^+}$ and $0$ in the fifth row of $\kappa_i$.

## Source & Attribution

- **Title**: *Convex Pollution Control of Wastewater Treatment Systems*
- **Author(s)**: Joshua A. Taylor
- **Copyright**: Copyright © 2025 Joshua A. Taylor (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2510.03918 (`arXiv:2510.03918`, submitted 2025-10-04); arXiv math.OC (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All formalized definitions, structural properties, convex/polyhedral characterizations,
second-order cone equivalences, and non-vacuity witnesses are proved unconditionally under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

- **Formalized mathematical content (Sections 2–4)**:
  - Continuous-time sewer-network partition ($\mathcal{S} = \mathcal{T} \sqcup \mathcal{R} \sqcup \mathcal{V}$), pipe/flood support, volume conservation, piecewise-linear combined sewer overflow (CSO) nonconvexity vs. linear epigraph polyhedrality, flow-weighted plant inlet concentration bounds, and well-mixed tank biochemical mass balance (`SewerNetwork.lean`).
  - General concave growth-kinetics hypograph relaxation, secant linear underestimators on $[S_{\min}, S_{\max}]$, exact 3D Lorentz second-order cone representations and joint concavity for Contois and constant-biomass Monod kinetics, parameter-positivity and concentration-nonnegativity sharpness counterexamples, and non-concavity of unfixed two-variable Monod kinetics (`GrowthKineticsSOC.lean`).
  - First-step (order-2 trapezoidal) and second-step (order-3) Adams–Moulton linear multistep schemes, discrete time delays, lookback-window sufficiency ($K + d_{\max} \le \tau^{\mathrm{IC}}$) and boundary counterexamples, pipe/actuator feasible set $\Omega$, diversion-gate flow conservation, and finite-horizon polyhedrality (`DiscretizationActuation.lean`).
  - All nine performance metrics (flooding, CSO, exact and linearized pollutant release, regulation violation, actuation slope and curvature, microbial growth, final and total volume, balanced plant utilization, and balanced outflow), bilinear nonconvexity vs. linear exactness, convexity/continuity, linear epigraph reformulation of regulation violation, rotated and Lorentz second-order cone reformulations of all four quadratic metrics, and zero-variance characterizations (`PerformanceMetrics.lean`).
  - Bilinear linearization of plant concentration dynamics, exactness under nominal trajectories, full trajectory optimization problem `Traj(·)`, convexity and closedness for concave continuous kinetics, exact Lorentz second-order cone program (SOCP) epigraph reformulation, receding-horizon MPC observation/control maps, and polyhedrality of the conventional volume-based controller (`TrajectorySOCP.lean`).
  - Five-species ($\mathrm{BOD}, \mathrm{NH}_4^+, \mathrm{NO}_2^-, \mathrm{NO}_3^-, X$), four-reaction Contois biochemical model, $5 \times 4$ stoichiometric matrix $\kappa_i$, Table I reaction parameters for Plants 1–3, nitrogen-balance conservation across nitrification steps, and Section 4 horizon/discretization consistency (`SimulationCaseStudy.lean`).
- **Numerical case-study solver outputs (Section 4, Table II and Figures 3–7)**:
  - Empirical solver runtimes and 50-hour closed-loop simulation outputs produced externally via CVXPy/Clarabel on the Paris wastewater network testbed are numerical experiments rather than analytical theorems and are not part of the formal theorem statements.

## Module Overview

All declarations live inside `namespace Papers.arxiv_2510_03918` and are re-exported by
[`Papers/arxiv_2510_03918.lean`](Papers/arxiv_2510_03918/):

- [`Papers/arxiv_2510_03918/SewerNetwork.lean`](Papers/arxiv_2510_03918/SewerNetwork.lean) — Network topology, CSO hydraulics, inlet concentrations, and continuous-time mass balance.
- [`Papers/arxiv_2510_03918/GrowthKineticsSOC.lean`](Papers/arxiv_2510_03918/GrowthKineticsSOC.lean) — Hypograph relaxations, secant underestimators, and exact Lorentz second-order cone reformulations for Contois and Monod kinetics.
- [`Papers/arxiv_2510_03918/DiscretizationActuation.lean`](Papers/arxiv_2510_03918/DiscretizationActuation.lean) — Adams–Moulton discretization, time delays, lookback bounds, actuation constraints $\Omega$, and polyhedrality.
- [`Papers/arxiv_2510_03918/PerformanceMetrics.lean`](Papers/arxiv_2510_03918/PerformanceMetrics.lean) — Performance metrics, convexity, linear/SOC epigraph reformulations, and zero-variance characterizations.
- [`Papers/arxiv_2510_03918/TrajectorySOCP.lean`](Papers/arxiv_2510_03918/TrajectorySOCP.lean) — Bilinear linearization, full `Traj(·)` SOCP reformulation, receding-horizon MPC step, and conventional flow controller.
- [`Papers/arxiv_2510_03918/SimulationCaseStudy.lean`](Papers/arxiv_2510_03918/SimulationCaseStudy.lean) — Five-species, four-reaction Contois plant model, Table I parameters, stoichiometric matrix, and horizon setup.
