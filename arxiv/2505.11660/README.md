# Advancing Averaged Primer Vector Theory with Bang-Bang Control and Eclipsing

* **Authors**: Noah Lifset, Ryan P. Russell
* **Paper**: *Advancing Averaged Primer Vector Theory with Bang-Bang Control and Eclipsing*
* **Identifier**: `arXiv:2505.11660v1` (<https://arxiv.org/abs/2505.11660>)
* **DOI**: `10.2514/1.G009348`
* **License**: Creative Commons Attribution 4.0 International (`CC BY 4.0`)

## Overview & Scope

This repository directory provides a complete, `sorry`-free Lean 4 formalization of the
mathematical definitions, derivations, equations (Eqs. 1–50), algorithm (Algorithm 1), and
analytical propositions of Lifset and Russell (2026) under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`). Numerical trajectory plots and variable-step ODE/BVP
integration step counts reported in Section 5 (`sec:GTOtoGEO`, `sec:GTOtoGEO_long`) are
empirical simulation outputs rather than mathematical theorems; their underlying equations
(Eqs. 43–50) and orbital boundary geometries are formalized.

## Module Map

* [`Papers/arxiv-2505.11660.lean`](Papers/arxiv_2505_11660/): Root export barrel importing all
  five formalization modules below.
* [`OrbitalElements.lean`](Papers/arxiv_2505_11660/OrbitalElements.lean): Classical Keplerian to modified equinoctial
  orbital element map $(p, f, g, h, k, L)$ (Eq. 1), singularity-removal identities, orthonormal
  RTN basis, geocentric position $\mathbf{r}$, expanded 8-state vector $\mathbf{x}$ with
  normalized time $\tau = t/\alpha$ (Eqs. 2–4), conical shadow eclipsing function $E$ and
  discontinuous indicator $k_e$ (Eqs. 5–6, `fig:shadow`), Gauss variational matrices
  $\mathbf{A}, \mathbf{B}$ (Appendix), unaveraged equations of motion (Eqs. 7–9), and RTN
  $J_2$ perturbation acceleration (Eq. 47).
* [`OptimalControl.lean`](Papers/arxiv_2505_11660/OptimalControl.lean): Minimum-fuel objective $J$ and Pontryagin
  Hamiltonian $H$ (Eqs. 10–12, bridged to `Dynamics.pontryaginHamiltonian`), optimal
  primer-vector thrust direction $\hat{\mathbf{u}}^*$ (Eqs. 13–14), full and reduced switching
  functions $S', S$ and bang-bang control law $\sigma \in \{0, 1\}$ (Eqs. 15–17),
  Weierstrass–Erdmann corner invariance of the primer vector and switching function across
  eclipse transitions via $(\partial\mathbf{r}/\partial\mathbf{x})\mathbf{B} = 0$ (Eq. 18), and
  smooth $L^2$-norm Heaviside approximations (Eqs. 43–46).
* [`SwitchingPolynomial.lean`](Papers/arxiv_2505_11660/SwitchingPolynomial.lean): Half-angle tangent substitution
  $u = \tan(L/2)$, sixth-order switching polynomial $S_p(u) = \sum_{j=1}^7 \beta_j u^{7-j}$
  (Eq. 26 and Appendix Table 1), exact cleared-denominator polynomial identity and root
  equivalence $S(L) = 0 \iff S_p(\tan(L/2)) = 0$ on $(-\pi, \pi)$, upper bound of at most $6$
  switching roots and $3$ thrusting arcs per revolution (`sec:averaging_multi`), and a
  compiling counterexample documenting the sign typo in Table 1's $\beta_1$.
* [`MultiArcAveraging.lean`](Papers/arxiv_2505_11660/MultiArcAveraging.lean): Change of integration variable from time to
  true longitude $s = n/\dot{L}$ (Eq. 19), 9-state augmented vectors (Eq. 22), single-arc
  Gauss–Legendre quadrature via `Quadrature.gaussLegendreUnitRule` (Eqs. 23–25), multi-arc
  Hamiltonian splitting (Eq. 29), Leibniz integral rule with parameter-dependent limits
  (Eq. 30), multi-arc averaged costate and state derivatives (Eqs. 31–32), adaptive arc
  quadrature counts (Eq. 33), implicit root sensitivities and switch-jump cancellation
  (Eqs. 34–35), grazing-eclipse singularity analysis and $C^7$ polynomial regularization
  $k_e(\Delta L) = \frac{1}{256}(15625\Delta L^3 - 1875\Delta L^2 + 4)^4$ with $\Delta L^\star =
  0.08$ (Eqs. 36–39), and Algorithm 1 (`alg:cap`).
* [`VariationalEquations.lean`](Papers/arxiv_2505_11660/VariationalEquations.lean): 18-dimensional combined state-costate
  vector $\mathbf{y}$ and flipped vector $\mathbf{y}^F$ (Eq. 41), state transition matrix (STM)
  variational ODE $\dot{\Phi} = (d\dot{\mathbf{y}}/d\mathbf{y})\Phi$ (Eq. 40), total
  derivative derivation of the multi-arc averaged variational Jacobian (Eq. 42), BVP shooting
  objective $Z(\bm{\lambda}_0)$ (Eq. 48), trajectory/STM error metrics (Eqs. 49–50), and GEO
  target orbital geometry checks.

## Formalization Notes

The following two typographical slips in the compiled LaTeX source of Lifset and Russell (2026),
*Advancing Averaged Primer Vector Theory with Bang-Bang Control and Eclipsing* (`arXiv:2505.11660v1`,
`main_updated.tex`), were identified and repaired during formalization:

### 1. Appendix Table 1 (`tab:beta_coefficients`, line 760): Sign Typo in $\beta_1$

* **Compiled source statement**: In Appendix Table 1 (`tab:beta_coefficients`, line 760 of
  `main_updated.tex`), the leading coefficient $\beta_1$ of $u^6 = \tan^6(L/2)$ in the switching
  polynomial $S_p(u) = \sum_{j=1}^7 \beta_j u^{7-j}$ is printed as
  $$-16 c^2 p^3 \lambda_p^2 - 32 \lambda_p (\lambda_f f + \tfrac{1}{2}\lambda_g g + \lambda_f) c^2 p^2 - 16(\cdots) c^2 p + 4\mu m^2 (f + 1)^2 (\lambda_m - 1)^2,$$
  duplicating the $+$-signs on $\lambda_f$, $\frac{1}{2}\lambda_g^2 + 2\lambda_f^2$, $\lambda_f \lambda_g g$, and $(f + 1)^2$ from the constant coefficient $\beta_7$
  (line 772 of `main_updated.tex`).
* **Mathematical issue**: Under the half-angle tangent substitution $u = \tan(L/2)$, $\cos L =
  \frac{1 - u^2}{1 + u^2}$ approaches $-1$ as $u \to \pm\infty$ ($L \to \pm\pi$), whereas
  $\cos L \to +1$ as $u \to 0$ ($L \to 0$). Consequently, $w(1 + u^2) = (1 - f) u^2 + 2g u + (1 + f)$
  has leading coefficient $(1 - f)$ rather than $(1 + f)$, and the $u^6$ terms independent of
  cosine-sign flip negate $(+\lambda_f \to -\lambda_f$, $+\tfrac{1}{2}\lambda_g^2 + 2\lambda_f^2
  \to -\tfrac{1}{2}\lambda_g^2 - 2\lambda_f^2$, $+\lambda_f \lambda_g g \to -\lambda_f
  \lambda_g g$, and $(f+1)^2 \to (f-1)^2)$. With the printed $\beta_1$, $S_p(\tan(L/2)) = 0$ is
  not equivalent to $S(L) = 0$ whenever $f \neq 0$ or $g \lambda_f \lambda_g \neq 0$.
* **Counterexample**: Formalized and machine-checked in
  `Papers.arxiv_2505_11660.table1_beta1_counterexample`
  ([`SwitchingPolynomial.lean`](Papers/arxiv_2505_11660/SwitchingPolynomial.lean)): at $p = 1$, $f = 1/2$, $g = h = k = 0$,
  $L = \pi/2$ ($u = \tan(\pi/4) = 1$), $\mu = c = m = 1$, $\lambda_p = 1/2$, and all remaining
  costates zero, the true reduced switching function satisfies $S(\pi/2) = 0$ and the repaired
  polynomial satisfies $S_p^{\mathrm{corr}}(1) = 0$, whereas Table 1's verbatim expression
  (`switchingPolyBeta1Paper`) evaluates to $S_p^{\mathrm{paper}}(1) = 8 \neq 0$.
* **Formalization**: `switchingPolyBeta1` in [`SwitchingPolynomial.lean`](Papers/arxiv_2505_11660/SwitchingPolynomial.lean) replaces
  $(f + 1)^2$ by $(f - 1)^2$ and restores the exact signs $-\lambda_f$, $-\tfrac{1}{2}\lambda_g^2 -
  2\lambda_f^2$, and $-\lambda_f \lambda_g g$, yielding the exact cleared-denominator identity
  `switchingFunction_poly_identity` for all $(p, f, g, h, k, L, \bm{\lambda}, \lambda_m)$.

### 2. Section 5.2, Eq. (47) (`sec:GTOtoGEO`, lines 505–507): Missing Exponent in $\gamma_R$ and Swapped $(h, k)$ in $\gamma_N$

* **Compiled source statement**: In Section 5.2, Eq. (47) (lines 505–507 of `main_updated.tex`), the
  radial and normal components of the $J_2$ perturbing acceleration in modified equinoctial elements
  are printed as
  $$\gamma_R = -\frac{3 \mu J_2 R_{\mathrm{E}}^2}{2 r^4} \left\{1 - \frac{12[h \sin(L) - k \cos(L)]}{[h^2 + k^2 + 1]^2}\right\}, \qquad
  \gamma_N = -\frac{6 \mu J_2 R_{\mathrm{E}}^2}{r^4} \frac{[k \sin(L) - h \cos(L)][-h^2 - k^2 + 1]}{[h^2 + k^2 + 1]^2}.$$
* **Mathematical issue**: In Kéchichian's equinoctial $J_2$ formulation (cited as Ref. 33),
  $\sin\phi = 2[h\sin(L) - k\cos(L)] / (1 + h^2 + k^2)$ is the sine of the geocentric latitude and
  $\hat{n}_2 = (1 - h^2 - k^2) / (1 + h^2 + k^2)$ is the normal unit vector's $z$-component.
  Consequently:
  1. In $\gamma_R$ (line 505), $[h\sin(L) - k\cos(L)]$ is missing its exponent $2$ (from
     $\sin^2\phi$), breaking invariance under reversing the inclination vector $(h, k) \mapsto
     (-h, -k)$.
  2. In $\gamma_N$ (line 507), the first bracket swaps $h$ and $k$ as $[k\sin(L) - h\cos(L)]$
     instead of $[h\sin(L) - k\cos(L)]$, causing $\gamma_N$ to be nonzero at the equatorial
     ascending node ($L = 0$, $k = 0$, $h \neq 0$, where $\sin\phi = 0$).
* **Counterexample**: Formalized and machine-checked in
  `Papers.arxiv_2505_11660.eq47_j2_perturbation_counterexample`
  ([`OrbitalElements.lean`](Papers/arxiv_2505_11660/OrbitalElements.lean)): for $\mu = J_2 = R_{\mathrm{E}} = p = 1$,
  $f = g = 0$, and inclined orbit $h = 1/2, k = 0$, at the ascending node $L = 0$ the true
  normal acceleration satisfies $\gamma_N = 0$ whereas `j2PerturbationRTNPaper` gives
  $\gamma_N^{\mathrm{paper}} = 36/25 \neq 0$; and at $L = \pi/2$, reversing $(h, k) \mapsto (-h, -k)$
  preserves $\gamma_R = 69/50$ whereas `j2PerturbationRTNPaper` changes $\gamma_R^{\mathrm{paper}}$
  from $213/50$ to $-363/50$.
* **Formalization**: `j2PerturbationRTN` in [`OrbitalElements.lean`](Papers/arxiv_2505_11660/OrbitalElements.lean) uses the
  standard squared term $12[h\sin(L) - k\cos(L)]^2 / (1 + h^2 + k^2)^2$ in $\gamma_R$ and
  $[h\sin(L) - k\cos(L)](1 - h^2 - k^2) / (1 + h^2 + k^2)^2$ in $\gamma_N$.

## Source & Attribution

* **Original Title**: *Advancing Averaged Primer Vector Theory with Bang-Bang Control and
  Eclipsing*
* **Authors / Creators**: Noah Lifset, Ryan P. Russell
* **Copyright Notice**: Copyright © 2026 Noah Lifset (retained as stated in `arXiv:2505.11660v1`
  submission metadata).
* **Canonical Source**: <https://arxiv.org/abs/2505.11660> (`arXiv:2505.11660v1`), DOI
  <https://doi.org/10.2514/1.G009348>.
* **License**: Creative Commons Attribution 4.0 International (`CC BY 4.0`),
  <https://creativecommons.org/licenses/by/4.0/> (full legal text:
  <https://creativecommons.org/licenses/by/4.0/legalcode>).
* **Warranty Disclaimer**: As provided under Section 5 of CC BY 4.0, the original work and this
  adapted formalization are provided "as-is", without warranties or conditions of any kind.
* **Adaptation & Modification Notice**: This directory contains an AI-generated Lean 4
  formalization adapted from the LaTeX source of `arXiv:2505.11660v1`. Mathematical definitions,
  equations, and proofs have been translated into Lean 4 syntax and verified by the Lean kernel,
  with two minor typographical corrections documented in `## Formalization Notes`.
* **Non-Endorsement**: Neither the original authors nor their institutions endorse or are
  affiliated with this Lean 4 formalization.
