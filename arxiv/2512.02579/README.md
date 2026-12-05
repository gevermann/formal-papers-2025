# Reduced-Order Smith Predictor for State Feedback Control with Guaranteed Stability

Lean 4 formalization of `arXiv:2512.02579v1` (*Reduced-order Smith predictor for state feedback control with guaranteed stability* by Jesus-Pablo Toledo-Zucco, Frédéric Gouaisbaut, and Gaetan Chapput).

## Source & Attribution

- **Title**: *Reduced-order Smith predictor for state feedback control with guaranteed stability*
- **Author(s)**: Jesus-Pablo Toledo-Zucco, Frédéric Gouaisbaut, Gaetan Chapput
- **Copyright**: Dedicated to the public domain under CC0 1.0 Universal (CC0 1.0) Public Domain Dedication.
- **Source**: https://arxiv.org/abs/2512.02579 (`arXiv:2512.02579v1`); arXiv eess.SY (2025)
- **Source Paper License**: CC0 1.0 Universal (CC0 1.0) Public Domain Dedication (https://creativecommons.org/publicdomain/zero/1.0/, legal code: https://creativecommons.org/publicdomain/zero/1.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 4(b) of CC0 1.0; see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

This formalization covers all sections (Sections II–V) and Appendix A of `arXiv:2512.02579v1` under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with no external megatheorem axioms or unformalized analytical steps:

1. **Open-Loop Input-Delayed System & PDE-Backstepping Smith Predictor (Section II)**:
   - Open-loop linear system $\dot{X}(t) = A X(t) + B U(t - D)$ with constant input delay $D > 0$, 1D transport PDE $\partial_t u(\zeta, t) = \partial_\zeta u(\zeta, t)$ on $[0, D] \times [0, \infty)$ with boundary input $u(D, t) = U(t)$, and their characteristic equivalence via $u(\zeta, t) = U(t + \zeta - D)$.
   - Krstic's backstepping transformation
     $$w(\zeta, t) = u(\zeta, t) - \int_0^\zeta K e^{A(\zeta - y)} B u(y, t)\,dy - K e^{A\zeta} X(t),$$
     the infinite-dimensional Smith-predictor control law
     $$U(t) = \int_0^D K e^{A(D - \zeta)} B u(\zeta, t)\,d\zeta + K e^{A D} X(t),$$
     the target closed-loop dynamics $\dot{X}(t) = (A + B K) X(t) + B w(0, t)$ with $w(D, t) = 0$, and finite-time transport extinction $w(\zeta, t) = 0$ for $t \ge D$.

2. **Structure-Preserving FEM Spatial Discretization & Dynamic Controller (Section III)**:
   - General spatial Galerkin approximation $\hat{u}(\zeta, t) = \phi(\zeta)^\top \hat{u}_d(t)$ with matrices
     $$E_d = \int_0^D \phi(\zeta)\phi(\zeta)^\top\,d\zeta, \quad A_d = -\int_0^D \phi'(\zeta)\phi(\zeta)^\top\,d\zeta - \phi(0)\phi(0)^\top, \quad B_d = \phi(D),$$
     integration-by-parts derivation, skew-boundary dissipation $A_d + A_d^\top = -\phi(D)\phi(D)^\top - \phi(0)\phi(0)^\top$, and the Remark 1 scattering energy balance
     $$\frac{d}{dt}\left(\frac{1}{2}\hat{u}_d(t)^\top E_d \hat{u}_d(t)\right) = -\frac{1}{2}\hat{u}(0, t)^2 - \frac{1}{2}\bigl(\hat{u}(D, t) - U(t)\bigr)^2 + \frac{1}{2}U(t)^2.$$
   - Equidistant piecewise-linear hat basis functions $\phi_1, \dots, \phi_N$ on $[0, D]$ with step $h = \frac{D}{N - 1}$, closed-form tridiagonal matrices $E_d$, $A_d$, and $B_d$, symmetry, positive definiteness, and invertibility of $E_d$ for all $D > 0$ and $N \ge 2$, and finite-dimensional dynamic state-feedback controller $\Sigma_c$:
     $$\dot{\hat{u}}_d(t) = \tilde{A}_d \hat{u}_d(t) + \tilde{B}_d X(t), \quad U(t) = K_1 \hat{u}_d(t) + K_2 X(t).$$

3. **Shifted Legendre Polynomials, Projection Dynamics, and Closed-Loop LMI Stability (Section IV & Appendix A)**:
   - Shifted Legendre polynomials $L_k(\zeta) = (-1)^k \sum_{i=0}^k (-1)^i \binom{k}{i}\binom{k+i}{i} \frac{\zeta^i}{D^i}$ on $[0, D]$, endpoint vectors $L(D) = [1, \dots, 1]^\top$ and $L(0) = [1, -1, 1, -1, \dots]^\top$, lower-triangular derivative matrix $M \in \mathbb{R}^{l \times l}$, spatial derivative identity $\frac{d L_k}{d\zeta}(\zeta) = \sum_{i=0}^{k-1} \frac{2i+1}{D}(1 - (-1)^{k+i}) L_i(\zeta)$, $L^2([0, D])$ orthogonality $\int_0^D L_m(\zeta) L_n(\zeta)\,d\zeta = \delta_{mn}\frac{D}{2n+1}$, and Appendix A Bessel inequality
     $$\int_0^D u(\zeta, t)^2\,d\zeta \ge \sum_{k=0}^{l-1} \frac{2k+1}{D} \Omega_k(t)^2 = \frac{1}{D}\Omega(t)^\top Q \Omega(t).$$
   - Closed-loop ODE-PDE cascade, Legendre projection dynamics $\dot{\Omega}(t) = L(D) u(D, t) - L(0) u(0, t) - \frac{1}{D} M \Omega(t)$, augmented state $\eta(t) = [X(t)^\top, \hat{u}_d(t)^\top, \Omega(t)^\top]^\top$, block matrices $\bar{K}, \mathcal{A}, \mathcal{B}_1, \mathcal{B}_2, \mathcal{B}, \bar{Q}, \Psi, \Lambda$, Lyapunov functional
     $$V(t) = \eta(t)^\top P \eta(t) + \alpha \int_0^D (1 + \zeta) u(\zeta, t)^2\,d\zeta,$$
     and the main LMI stability theorem establishing $\dot{V}(t) \le [\eta(t)^\top, u(0, t)] \Lambda [\eta(t)^\top, u(0, t)]^\top \le 0$ and global asymptotic convergence $\lim_{t \to \infty} V(t) = 0$, $\lim_{t \to \infty} X(t) = 0$, $\lim_{t \to \infty} \hat{u}_d(t) = 0$, $\lim_{t \to \infty} \Omega(t) = 0$, and $\lim_{t \to \infty} \int_0^D u(\zeta, t)^2\,d\zeta = 0$ under $P > 0$, $\alpha > 0$, $\Lambda < 0$, together with a concrete non-degenerate intended-domain LMI witness.

4. **Reference Tracking and Benchmark Examples (Section V)**:
   - Reference-tracking dynamic controller with feedforward gain $H = -(C(A + B K)^{-1} B)^{-1}$ and steady-state unit DC gain $y_{\mathrm{eq}} = C X_{\mathrm{eq}} = r_{\mathrm{eq}}$.
   - Example 1 (unstable first-order plant $A = B = C = 1$, $D = 1$, $K = -2$, $N = 2$): open-loop instability, controllability, closed-loop Hurwitz stability, exact symbolic controller matrices $K_1 = [-2, 4 - 2e]$, $K_2 = [-2e]$, $H = 1$, $\tilde{A}_d = \begin{bmatrix} 3 & 4e - 5 \\ -9 & 13 - 8e \end{bmatrix}$, $\tilde{B}_d = \begin{bmatrix} 4e \\ -8e \end{bmatrix}$, and 4-decimal numerical verification.
   - Example 2 (unstable third-order plant from Krstic 2008 with $D = 0.5$, $N = 2$): positive determinant, Kalman controllability, and $N = 2$ dynamic controller structure.
   - Example 3 (unstable continuous stirred tank reactor from Marquez-Rubio et al. 2024 with $D = 1.65$): positive determinant, Kalman controllability, exact pole-placement state feedback gain placing the eigenvalues of $A + B K$ at $\{-0.5 \pm i, -2\}$, closed-loop Hurwitz stability, and Table I Legendre projection hierarchy orders $l$.

## Section-to-Module Mapping

| Paper Section | Lean 4 Module |
|:--- |:--- |
| Section II (Problem Formulation, equations `(1)`–`(4)`) | `Papers.arxiv_2512_02579.ProblemAndDiscretization` |
| Section III (Numerical Approximation of the Control Law, Section III-B, Remark 1, equations `(5)`–`(18)`) | `Papers.arxiv_2512_02579.ProblemAndDiscretization` |
| Section IV (Closed-Loop Stability, Legendre polynomials, equations `(22)`–`(24)`, `(30)`–`(36)`) | `Papers.arxiv_2512_02579.LegendreProjection` |
| Section IV (Closed-Loop Stability, Theorem 1, equations `(19)`–`(21)`, `(25)`–`(29)`, `(37)`–`(44)`) | `Papers.arxiv_2512_02579.ClosedLoopStability` |
| Section V (Examples 1–3, Table I) | `Papers.arxiv_2512_02579.Examples` |
| Appendix A (Orthogonality of Legendre Polynomials, equation `(49)`) | `Papers.arxiv_2512_02579.LegendreProjection` |
| Paper Umbrella | `Papers.arxiv_2512_02579` (`Papers/arxiv_2512_02579.lean`) |
