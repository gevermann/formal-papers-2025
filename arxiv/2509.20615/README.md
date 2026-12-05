# Formalization of *Latent Twins* (`arXiv:2509.20615v1`)

This directory contains a Lean 4 formalization of the mathematical framework, approximation theory,
and benchmark dynamical systems from:

> Matthias Chung, Deepanshu Verma, Max Collins, Amit N. Subrahmanya, Varuni Katti Sastry, and
> Vishwas Rao, **"Latent Twins"**, `arXiv:2509.20615v1` (2025),
> <https://arxiv.org/abs/2509.20615>.

All results are proved under **standard Lean axioms** (`propext`, `Classical.choice`,
`Quot.sound`), with zero `sorry`s and zero custom axioms.

## Scope & Summary

- **Formalized mathematical content**:
  - **General and dynamical Latent Twins (Sections 1 & 3)**: paired encoders, decoders, and latent
    mappings (`LatentTwin`), single-space time-dependent Latent Twins (`DynamicalLatentTwin`),
    exact latent flow $m^*(z_1, t_1, t_2) = e(\Phi(t_2, t_1, d(z_1)))$, two-time cocycle laws,
    recursive rollout $x_{k+1} = \Psi_\theta^{(t_k, x_k)}(t_k + h)$ with geometric step-error
    accumulation, Bayes and empirical training risk objectives (`bayesRisk`, `empiricalRisk` via
    `TauCeti.Probability.empiricalFiniteMeasure` and
    `TauCeti.Probability.empiricalMeasureOfFintype`), and non-degenerate witnesses.
  - **Koopman operator connection (Section 2)**: composition pullback $\mathscr{K}g = g \circ \Phi$
    on scalar observables, contravariant functoriality, Koopman–autoencoder intertwining, and
    identification with `MeasureTheory.koopmanL2`.
  - **Linear ODEs & POD reduction (Section 3.1.1)**: exact matrix-exponential flow
    $\Phi(t_2, t_1, x_1) = \exp((t_2 - t_1) M) x_1$, orthogonal encoder–decoder Latent Twins
    $\Psi_\theta^{(t_1, x_1)}(t_2) = U \exp((t_2 - t_1) W) U^\top x_1$, exact equivalence with
    Proper Orthogonal Decomposition (POD) Galerkin reduced flows when $W = U^\top M U$, and a
    constructive Duhamel-integral proof of Higham's matrix-exponential perturbation bound.
  - **Carathéodory ODE well-posedness & uniform approximation (Section 3.1.1, Assumption 1 &
    Theorem 1)**: constructive global two-sided Carathéodory solution flow `odeFlow` on Banach
    spaces (via `PaperLib.Analysis.ODE.Caratheodory` and `TauCeti.radialRetraction`) for vector
    fields `AEStronglyMeasurable` in $t \in [0, T]$ with $L^1([0, T])$ linear growth and uniform
    local Lipschitz bounds, Grönwall continuity on compact sets, end-to-end Latent Twin uniform
    error bounds (with the abstract flow-level error bounds holding for arbitrary flows $\Phi$
    without measurability hypotheses), the unnumbered identity-autoencoder remark following
    Theorem 1, and intended-domain witnesses.
  - **PDE well-posedness, spatial discretization & uniform approximation (Section 3.1.2,
    Assumptions 5–6 & Theorem 2)**: Carathéodory well-posedness on given compact subsets of Banach
    spaces (`pdeFlow_wellposed_on_compact`, generalizing the separability assumption), lifted
    continuous Latent Twins
    $\widetilde{\Psi}_{\theta,N}^{(t_1, u_1)}(t_2) = R_N(\Psi_{\theta,N}^{(t_1, P_N(u_1))}(t_2))$,
    separation of spatial discretization error $C \varepsilon_{\mathrm{disc}}(N)$ from discrete
    Latent Twin approximation error, the unnumbered remark on latent dimension $n_z = N$ following
    Theorem 2, asymptotic convergence as $N \to \infty$, and an infinite-dimensional witness on
    $C([0, 1], \mathbb{R})$.
  - **Benchmark ODEs (Section 4 & Appendix B)**: governing vector fields, Carathéodory
    regularity, conservation laws, invariant sets, and error bounds for the Harmonic Oscillator
    (including exact physics-aware matrix-exponential recovery), SIR epidemiological model,
    Lotka–Volterra predator–prey system, and Lorenz–63 chaotic system (including dissipative
    Lyapunov sublevel sets and state-dependent matrix-exponential Latent Twins on short-horizon
    pairs $|t_2 - t_1| \le 0.4$).
  - **Shallow Water Equations & 4D-Var (Section 4.2 & Appendix B)**: Gaussian free-surface
    initialization, conservative semi-discrete centered finite-difference schemes on both periodic
    `ZMod N × ZMod N` grids and reflective-wall `Fin N × Fin N` grids (covering both the linearized
    energy-conserving system and the partially nonlinear continuity equation), latent-space
    noisy-observation inference bounds, global minimizer existence
    `fourDVar_exists_global_minimizer` for general continuous nonlinear operators, and strict unique
    minimizer recovery for linearized 4D-Var instantiated on `linearFlow (harmonicMatrix 1)`.
- **Refined statements (`## Formalization Notes`)**: Four theoretical statements in `arXiv:2509.20615v1`
  require additional hypotheses or corrected constants for universal validity (generator conjugation
  and projection residual in the linear ODE bound; $L^1([0, T])$ growth integrability and domain
  invariance in Theorem 1; $L^1([0, T])$ growth integrability and the discrete flow Lipschitz
  exponent $L_{\Phi_N}$ in Theorem 2; and taking a given compact subset as input in Assumption 5,
  with invariance assumed separately when required). Each discrepancy is documented with a compiling
  Lean counterexample and sharp amended theorem in `## Formalization Notes`.
- **Outside formal proof scope**: Empirical neural-network training runs, optimizer hyperparameters
  (Adam, L-BFGS), wall-clock timings, and NCEP/NCAR geopotential reanalysis figures in Section 4 are
  numerical illustrations rather than formal mathematical claims.

## Module Structure

| Module | Source sections | Key declarations |
|:--- |:--- |:--- |
| [`Papers.arxiv_2509_20615.Defs`](Papers/arxiv_2509_20615/Defs.lean) | Sections 1, 2, 3, 4.1 (Definition 1, dynamical Latent Twin formulation, Bayes risk, empirical risk) | `LatentTwin`, `DynamicalLatentTwin`, `DynamicalLatentTwin.rollout`, `koopmanPullback`, `bayesRisk`, `empiricalRisk`, `cosProjectionLatentTwin` |
| [`Papers.arxiv_2509_20615.LinearODE`](Papers/arxiv_2509_20615/LinearODE.lean) | Section 3.1.1 (Linear ODE Latent Twin & perturbation bound) | `linearFlow`, `linearLatentTwin`, `podGalerkinTrajectory`, `norm_exp_smul_sub_exp_smul_le`, `norm_eval_linearLatentTwin_sub_linearFlow_le`, `linearODE_swap_counterexample` |
| [`Papers.arxiv_2509_20615.ODEWellPosedness`](Papers/arxiv_2509_20615/ODEWellPosedness.lean) | Section 3.1.1 (Assumption 1) | `odeFlow`, `odeFlow_trans`, `norm_odeFlow_sub_le_of_compact`, `odeFlow_discontinuous_time_witness`, `ass_twosided_nonintegrable_blowup_counterexample` |
| [`Papers.arxiv_2509_20615.ODEApproximation`](Papers/arxiv_2509_20615/ODEApproximation.lean) | Section 3.1.1 (Theorem 1, unnumbered identity-autoencoder remark) | `odeLatentTwin_uniform_approx`, `norm_eval_idAutoencoder_sub_flow_le`, `odeLatentTwin_nonvacuous_witness`, `thm_end_to_end_noninvariant_counterexample` |
| [`Papers.arxiv_2509_20615.PDEApproximation`](Papers/arxiv_2509_20615/PDEApproximation.lean) | Section 3.1.2 (Assumptions 5–6, Theorem 2, unnumbered latent-dimension remark) | `liftedLatentTwin`, `pdeFlow_wellposed_on_compact`, `pdeLatentTwin_uniform_approx`, `tendsto_sSup_liftedLatentTwin_sub_flow`, `pdeLatentTwin_nonvacuous_witness`, `thm_pde_lipschitz_exponent_counterexample` |
| [`Papers.arxiv_2509_20615.ODEBenchmarks`](Papers/arxiv_2509_20615/ODEBenchmarks.lean) | Section 4.1 & Appendix B | `harmonicField`, `harmonic_physicsAware_exact`, `sirField`, `sir_nonneg_and_monotone`, `lotkaVolterraField`, `lotkaVolterra_hamiltonian_conserved`, `lorenzField`, `stateDependentExpLatentTwin`, `lorenz_short_horizon_latentTwin_bound` |
| [`Papers.arxiv_2509_20615.ShallowWaterAssimilation`](Papers/arxiv_2509_20615/ShallowWaterAssimilation.lean) | Section 4.2 & Appendix B (SWE Gaussian initialization, latent 4D-Var formulation) | `sweGaussianHeight`, `sweNonlinear_mass_conserved`, `sweReflective_nonlinear_mass_conserved`, `sweDiscrete_energy_conserved`, `latent_noisy_inference_obs_bound`, `fourDVarCost`, `fourDVar_exists_global_minimizer`, `fourDVar_unique_global_minimizer` |
| [`Papers.arxiv_2509_20615`](Papers/arxiv_2509_20615/) | Root export umbrella | Re-exports all seven modules above |

## Formalization Notes

The notes below record mathematical discrepancies identified in the compiled LaTeX source of
Chung et al., *"Latent Twins"* (`arXiv:2509.20615v1`), together with compiling Lean 4
counterexamples on canonical mathematical spaces and the sharp amended statements proved in this
formalization.

---

### 1. Generator Conjugation and Subspace-Projection Residual in the Linear ODE Perturbation Bound

- **Source location**: Section 3.1.1 (*Linear ODEs*, `main.tex` lines 616–623, `arXiv:2509.20615v1`).
- **Note**: For the linear ODE $x'(t) = M x(t)$ with $M \in \mathbb{R}^{n \times n}$ and the
  orthogonal encoder–decoder Latent Twin
  $\Psi_\theta^{(t_1, x_1)}(t_1 + h) = U \exp(h W) U^\top x_1$ where
  $U \in \mathbb{R}^{n \times r}$ satisfies $U^\top U = I_r$ and $W \in \mathbb{R}^{r \times r}$,
  the text states that for $|h| \le H$,
  $$
  \sup_{\substack{|h| \le H \\ x_1 \in X}}
  \big\|\Psi_\theta^{(t_1, x_1)}(t_1 + h) - \Phi(t_1 + h, t_1, x_1)\big\|
  \;\le\;
  H\,\mathrm{e}^{H(\|M\| + \|W - M\|)}\,\|W - M\| \cdot \sup_{x_1 \in X} \|x_1\|.
  $$
  When $r < n$, $W \in \mathbb{R}^{r \times r}$ and $M \in \mathbb{R}^{n \times n}$ do not have
  matching matrix dimensions, so $W - M$ is undefined. Even when $r = n$ and $U^\top U = I_n$,
  conjugation gives $U \exp(h W) U^\top = \exp(h U W U^\top)$, so the perturbation bound compares
  $U W U^\top$ (rather than $W$) against $M$. When $r < n$, projecting onto $\mathrm{ran}(U)$
  also introduces the orthogonal complement residual $\|(I_n - U U^\top) x_1\|$ (since
  $U \exp(h W) U^\top + (I_n - U U^\top) = \exp(h U W U^\top)$).
- **Lean counterexample**: `Papers.arxiv_2509_20615.linearODE_swap_counterexample` in
  [`LinearODE.lean`](Papers/arxiv_2509_20615/LinearODE.lean) constructs $n = r = 2$, the orthogonal swap matrix
  $$
  U = \begin{pmatrix} 0 & 1 \\ 1 & 0 \end{pmatrix} \quad (U^\top U = I_2), \qquad
  W = M = \begin{pmatrix} 1 & 0 \\ 0 & 0 \end{pmatrix}, \qquad
  x_1 = \begin{pmatrix} 1 \\ 0 \end{pmatrix},
  $$
  for which $\|W - M\| = 0$ (so the stated upper bound vanishes at $h = 1$), whereas
  $\|\Psi_\theta^{(0, x_1)}(1) - \Phi(1, 0, x_1)\| = e - 1 > 0$.
- **Sharp amended statements**:
  - `Papers.arxiv_2509_20615.norm_eval_linearLatentTwin_one_sub_linearFlow_le` (full-state case
    $U = I_n$, where the bound holds with $\|W - M\|$),
  - `Papers.arxiv_2509_20615.norm_eval_linearLatentTwin_sub_linearFlow_le` (general
    $U \in \mathbb{R}^{n \times r}$ with $U^\top U = I_r$, establishing
    $\|\Psi_\theta^{(t_1, x_1)}(t_1 + h) - \Phi(t_1 + h, t_1, x_1)\| \le \|(I_n - U U^\top) x_1\| + H \exp(H(\|M\| + \|U W U^\top - M\|)) \|U W U^\top - M\| \|x_1\|$),
  - `Papers.arxiv_2509_20615.norm_eval_linearLatentTwin_sub_linearFlow_le_of_square_orth`
    (square orthogonal case $r = n$, where $I_n - U U^\top = 0$).

---

### 2. Integrability of the Linear Growth Envelope and Domain Invariance in Theorem 1

- **Source location**: Section 3.1.1, Assumption 1 (`main.tex` line 404)
  and Theorem 1 (`main.tex` lines 471–555, `arXiv:2509.20615v1`).
- **Note**:
  1. In Assumption 1 (line 404), the linear growth condition
     $\|G(x, t)\| \le a(t) + b \|x\|$ asks only that $a : [0, T] \to \mathbb{R}_+$ be Lebesgue
     measurable rather than $L^1([0, T])$-integrable. Measurability alone does not prevent
     finite-time blow-up or guarantee integrable Grönwall bounds on $[0, T]$ (e.g., $a(t) = 1/t$
     for $t \in (0, T]$ with $a(0) = 0$). Replacing measurability of $a$ with $a \in L^1([0, T])$
     suffices directly in the full Carathéodory setting (`AEStronglyMeasurable (fun t ↦ G x t)`
     on $[0, T]$).
  2. In Theorem 1 (lines 471–555), the autoencoder reconstruction bound
     $\sup_{x \in X} \|d(e(x)) - x\| \le \varepsilon_{\mathrm{AE}}$ (Assumption 4, line 460) and
     the vector-field Lipschitz bound are assumed on the compact set $X$. In the proof, step `(b.i)`
     (lines 522–526) applies the autoencoder reconstruction bound at the evolved state
     $\Phi(t_2, t_1, d(e(x_1)))$, and step `(b.ii)` (lines 528–539) applies Grönwall's inequality
     on $X$ to the pair $(d(e(x_1)), x_1)$. Without assuming that $X$ is forward/backward
     $\Phi$-invariant on $[0, T]$ with $d(e(X)) \subseteq X$ (or assuming autoencoder accuracy on
     $\Phi([0, T]^2 \times d(e(X)))$ and flow Lipschitz continuity on $X \cup d(e(X))$), the
     trajectory $\Phi(t_2, t_1, d(e(x_1)))$ can exit $X$ into a region where $d \circ e$ is
     unconstrained.
- **Lean counterexamples**:
  - `Papers.arxiv_2509_20615.ass_twosided_nonintegrable_blowup_counterexample` in
    [`ODEWellPosedness.lean`](Papers/arxiv_2509_20615/ODEWellPosedness.lean) exhibits $G(x, t) = t^{-1}$ for $t \in (0, 1]$
    ($0$ at $t = 0$), which is $0$-Lipschitz in $x$ with `AEStronglyMeasurable` nonnegative envelope
    $a(t) = G(0, t)$ satisfying $\|G(x, t)\| \le a(t) + 0 \cdot \|x\|$, yet
    $a \notin L^1([0, 1])$ and no continuous trajectory $\gamma$ on $[0, 1]$ satisfies the
    Carathéodory integral equation $\gamma(t) = \gamma(t_0) + \int_{t_0}^t G(\gamma(s), s)\,ds$ on
    $(0, 1)$ (equivalently, no continuous trajectory $\gamma$ solves $\gamma'(t) = G(\gamma(t), t)$
    on $(0, 1)$).
  - `Papers.arxiv_2509_20615.thm_end_to_end_noninvariant_counterexample` in
    [`ODEApproximation.lean`](Papers/arxiv_2509_20615/ODEApproximation.lean) constructs $E = Z = \mathbb{R}$, $T = 1$,
    $G(x, t) = 1$ (with exact flow $\Phi(t_2, t_1, x_1) = x_1 + (t_2 - t_1)$ and $L_G = 0$),
    compact $X = [0, 1]$, $e(x) = x$ ($L_e = 1$), $d(z) = \max(0, \min(1, z))$ ($L_d = 1$,
    $d(e(X)) = X$, $\varepsilon_{\mathrm{AE}} = 0$ — and hence also for strictly positive
    $\varepsilon_{\mathrm{AE}} = \frac{1}{4(1 + e)} > 0$ and $\varepsilon_{\mathrm{map}} = \frac{1}{4} > 0$),
    and $m = m^*$ ($\varepsilon_{\mathrm{map}} = 0$). All hypotheses of Assumptions 1–4 hold, yet at
    $(t_1, t_2, x_1) = (0, 1, 1)$ we have $\Phi(1, 0, 1) = 2 \notin X$ and
    $|\Psi_\theta^{(0, 1)}(1) - \Phi(1, 0, 1)| = |1 - 2| = 1 > (1 + e)\varepsilon_{\mathrm{AE}} + \varepsilon_{\mathrm{map}}$.
- **Sharp amended statements**:
  - `Papers.arxiv_2509_20615.odeFlow` in [`ODEWellPosedness.lean`](Papers/arxiv_2509_20615/ODEWellPosedness.lean)
    (constructive two-sided Carathéodory well-posedness under `AEStronglyMeasurable` in $t$ and
    `IntegrableOn a (Set.Icc 0 T)`),
  - `Papers.arxiv_2509_20615.norm_eval_sub_flow_le` in
    [`ODEApproximation.lean`](Papers/arxiv_2509_20615/ODEApproximation.lean) (pointwise bound under autoencoder accuracy on
    $\Phi(t_2, t_1, d(e(x_1)))$ and flow Lipschitz continuity between $d(e(x_1))$ and $x_1$),
  - `Papers.arxiv_2509_20615.sSup_norm_eval_sub_flow_le_of_invariant` and
    `Papers.arxiv_2509_20615.odeLatentTwin_uniform_approx` in
    [`ODEApproximation.lean`](Papers/arxiv_2509_20615/ODEApproximation.lean) (uniform `sSup` bounds on $[0, T]^2 \times X$
    under $d(e(X)) \subseteq X$ and $\Phi$-invariance of $X$).

---

### 3. Integrability of the Growth Envelope and Discrete Flow Lipschitz Exponent in Theorem 2

- **Source location**: Section 3.1.2, Assumption 5 (`main.tex` line 644)
  and Theorem 2 (`main.tex` lines 679–710, `arXiv:2509.20615v1`).
- **Note**:
  1. As in Assumption 1, Assumption 5 (line 644) requires only
     measurability rather than $L^1([0, T])$-integrability of $a : [0, T] \to \mathbb{R}_+$.
  2. In Theorem 2 (lines 679–710), the error bound is stated with the
     continuous PDE flow Lipschitz exponent $L_{\mathcal{K}}$ on $\mathcal{K}$:
     $$
     \sup_{(t_1, t_2, u_1) \in [0, T]^2 \times \mathcal{K}}
     \|\widetilde{\Psi}_{\theta,N}(t_2, t_1, u_1) - \Phi(t_2, t_1, u_1)\|_{\mathcal{X}}
     \;\le\;
     C \varepsilon_{\mathrm{disc}}(N) + C(1 + \mathrm{e}^{L_{\mathcal{K}} T}) \varepsilon_{\mathrm{AE}}^{(N)} + C L_{d,N} \varepsilon_{\mathrm{map}}^{(N)}.
     $$
     However, in the proof (line 706), Theorem 1 is applied to the **discrete** flow $\Phi_N$ on
     $\mathbb{R}^N$ (which also requires $X_N = P_N(\mathcal{K})$ invariance or autoencoder
     accuracy on $\Phi_N$-images of $d_N(e_N(X_N))$). Applying Theorem 1 to $\Phi_N$ produces
     $\exp(L_{\Phi_N} T)$ governed by the discrete flow Lipschitz exponent $L_{\Phi_N}$ on
     $X_N \cup d_N(e_N(X_N))$, not the continuous PDE flow Lipschitz exponent $L_{\mathcal{K}}$ on
     $\mathcal{K}$: Assumption 6(iii) constrains $\Phi_N$ only on $P_N(\mathcal{K})$ up to
     $C \varepsilon_{\mathrm{disc}}(N)$, leaving the Lipschitz constant of $\Phi_N$ on
     $X_N \cup d_N(e_N(X_N))$ independent of $L_{\mathcal{K}}$.
- **Lean counterexample**: `Papers.arxiv_2509_20615.thm_pde_lipschitz_exponent_counterexample` in
  [`PDEApproximation.lean`](Papers/arxiv_2509_20615/PDEApproximation.lean) constructs
  $\mathcal{X} = E_2 = Z_2 = \mathbb{R}^2$ over $T = 1$, with $\mathcal{L} = 0$ ($\Phi = \mathrm{id}$,
  $L_{\mathcal{K}} = 1$ on $\mathcal{K} = [-1, 1] \times \{0\}$), $P_2 = R_2 = \mathrm{id}$
  ($C = 1$, $\varepsilon_{\mathrm{disc}} = 0$ or $\frac{1}{4}$), discrete ODE flow
  $\Phi_2 = \mathrm{odeFlow}(G_2)$ for $G_2((x_1, x_2), t) = (0, 10 x_2)$ (i.e.,
  $\Phi_2(t_2, t_1, (x_1, x_2)) = (x_1, e^{10(t_2 - t_1)} x_2)$, which coincides with
  $\mathrm{id}$ on $X_2 = \mathcal{K}$ and leaves $X_2$ invariant), $e_2 = \mathrm{id}$,
  $d_2(z_1, z_2) = (z_1, z_2 + 1)$ ($\varepsilon_{\mathrm{AE}} = 1$, $L_{d,2} = 1$), and
  $m_2 = m_2^*$ ($\varepsilon_{\mathrm{map}} = 0$ or $\frac{1}{4}$). Every hypothesis of Theorem 2
  holds, yet the stated bound using $L_{\mathcal{K}} = 1$ is $1 \cdot 0 + 1 \cdot (1 + e^1) \cdot 1 + 1 \cdot 1 \cdot 0 = 1 + e$
  (and even $\frac{1}{4} + (1 + e) + \frac{1}{4}$ with positive $\varepsilon_{\mathrm{disc}}, \varepsilon_{\mathrm{map}}$),
  whereas at $(t_1, t_2, u_1) = (0, 1, 0)$ we have
  $\|\widetilde{\Psi}(1, 0, 0) - \Phi(1, 0, 0)\| = e^{10} + 1 > \frac{3}{2} + e > 1 + e$.
- **Sharp amended statements**:
  - `Papers.arxiv_2509_20615.pdeFlow_wellposed_on_compact` (Carathéodory well-posedness on given
    compact subsets under `AEStronglyMeasurable` in $t$ and `IntegrableOn a (Set.Icc 0 T)`),
  - `Papers.arxiv_2509_20615.norm_liftedLatentTwin_sub_flow_le`,
    `Papers.arxiv_2509_20615.sSup_norm_liftedLatentTwin_sub_flow_le_of_invariant`, and
    `Papers.arxiv_2509_20615.pdeLatentTwin_uniform_approx` (uniform PDE approximation bounds with
    the discrete flow Lipschitz exponent $L_{\Phi_N}$).

---

### 4. Existence of a Compact Two-Sided Invariant Set in Assumption 5

- **Source location**: Section 3.1.2, Assumption 5 (`main.tex`
  lines 632–651, especially lines 646–647, `arXiv:2509.20615v1`).
- **Note**: Assumption 5 states that local Lipschitz continuity in $u$ and linear growth of
  $\mathcal{L}$ on $[0, T]$ guarantee the existence of a compact invariant set
  $\mathcal{K} \subset \mathcal{X}$ such that trajectories starting in $\mathcal{K}$ remain in
  $\mathcal{K}$ under both forward and backward evolution for all $t_1, t_2 \in [0, T]$. However,
  these regularity and growth conditions alone do not ensure the existence of any nonempty compact
  two-sided invariant subset $\mathcal{K} \subset \mathcal{X}$ (Remark 3 at line 720 treats
  $\mathcal{K}$ as a fixed compact invariant manifold of interest).
- **Lean counterexample**: `Papers.arxiv_2509_20615.ass_pde_wellposed_no_compact_invariant_counterexample` in
  [`PDEApproximation.lean`](Papers/arxiv_2509_20615/PDEApproximation.lean) takes $\mathcal{X} = \mathbb{R}$, $T = 1$, and
  $\mathcal{L}(u, t) = 1$, which satisfies uniform $0$-Lipschitz continuity, constant continuity in
  $t$, and $L^1([0, 1])$ linear growth, with exact flow $\Phi(t_2, t_1, u) = u + (t_2 - t_1)$.
  For any nonempty compact $\mathcal{K} \subset \mathbb{R}$, $m := \sup \mathcal{K} \in \mathcal{K}$
  satisfies $\Phi(1, 0, m) = m + 1 \notin \mathcal{K}$, so no nonempty compact two-sided invariant
  set exists.
- **Sharp amended statement**: `Papers.arxiv_2509_20615.pdeFlow_wellposed_on_compact` in
  [`PDEApproximation.lean`](Papers/arxiv_2509_20615/PDEApproximation.lean) takes a compact subset $\mathcal{K} \subset \mathcal{X}$
  as an explicit hypothesis (generalizing away separability of $\mathcal{X}$) and proves joint
  continuity on $[0, T]^2 \times \mathcal{K}$ and the positive flow Lipschitz exponent $L_{\mathcal{K}} > 0$.

## Source & Attribution

- **Title**: *Latent Twins*
- **Authors / Creators**: Matthias Chung, Deepanshu Verma, Max Collins, Amit N. Subrahmanya,
  Varuni Katti Sastry, and Vishwas Rao
- **Copyright**: Copyright © 2025 Matthias Chung, Deepanshu Verma, Max Collins,
  Amit N. Subrahmanya, Varuni Katti Sastry, and Vishwas Rao (retained under CC BY 4.0)
- **Source URL & Version**: <https://arxiv.org/abs/2509.20615> (`arXiv:2509.20615v1`)
- **License**: Creative Commons Attribution 4.0 International (`CC BY 4.0`) —
  <https://creativecommons.org/licenses/by/4.0/> (full legal code:
  <https://creativecommons.org/licenses/by/4.0/legalcode>)
- **Disclaimer of Warranties**: The original work and this adaptation are provided as-is without
  warranties of any kind, express or implied (see Section 5 of `CC BY 4.0`,
  <https://creativecommons.org/licenses/by/4.0/legalcode>).
- **Modification / Adaptation Notice**: The Lean 4 formalization files in `Papers/arxiv_2509_20615/`
  and `Papers/arxiv_2509_20615.lean`, together with this `README.md`, are an
  AI-generated formalization adapted from `arXiv:2509.20615v1`.
- **Non-Endorsement Notice**: No endorsement of this formalization by the original authors or
  their affiliated institutions is implied.
