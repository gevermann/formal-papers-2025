# The Mean-Field Ott–Antonsen Manifold is an Unstable Manifold in the Continuum Limit

Lean 4 formalization of `arXiv:2511.03833v1` by Christian Kuehn and Giacomo Landi.

## Formalization Notes

This document records five formula discrepancies identified while formalizing
Christian Kuehn and Giacomo Landi, *"The Mean-Field Ott-Antonsen Manifold is an Unstable Manifold
in the Continuum Limit"*, `arXiv:2511.03833v1` (5 November 2025). Each item cites the compiled
LaTeX source location in `arXiv:2511.03833v1`, explains the mathematical discrepancy under the
paper's standing assumptions, points to a compiling Lean 4 counterexample on concrete parameters
within the paper's domain, and cites the corresponding amended theorem.

---

### 1. Normalization of the intermediate Fourier series for $\mathcal{M}_{OA}$

* **Compiled source location (`arXiv:2511.03833v1`)**: Section 2, `main_result.tex`, lines 150–151
  (unnumbered display following Eq. (7)).
* **Note**: Line 150 writes the Ott–Antonsen density family as
  $$\frac{1}{2\pi} + \sum_{n=0}^{\infty} \beta^n \cos\big(n(\theta + \alpha)\big)$$
  and equates it on line 151 to the normalized Poisson kernel
  $$f_{\alpha,\beta}(\theta) = \frac{1}{2\pi}\frac{1 - \beta^2}{1 - 2\beta\cos(\alpha + \theta) + \beta^2}$$
  for $\beta \in [0, 1)$ and $\alpha \in [-\pi, \pi]$. Expanding the Poisson kernel via
  $1 + 2\sum_{n=1}^\infty \beta^n \cos(n(\theta + \alpha)) = \frac{1 - \beta^2}{1 - 2\beta\cos(\alpha + \theta) + \beta^2}$
  and multiplying by $\frac{1}{2\pi}$ shows that the sum starts at $n = 1$ and carries a prefactor
  $\frac{1}{\pi}$:
  $$f_{\alpha,\beta}(\theta) = \frac{1}{2\pi} + \frac{1}{\pi}\sum_{n=1}^{\infty} \beta^n \cos\big(n(\theta + \alpha)\big).$$
  Starting at $n = 0$ adds an extra constant term $1$ (so the series integrates to $1 + 2\pi \ne 1$
  on $[0, 2\pi]$), while even starting at $n = 1$ the series without $\frac{1}{\pi}$ disagrees with
  the Poisson kernel on line 151 for every $\beta \in (0, 1)$ (and takes negative values when
  $\beta > \frac{1}{2\pi - 1}$).
* **Lean counterexample**: `Papers.arxiv_2511_03833.ottAntonsenDensity_literal_series_ne`
  (`Papers/arxiv-2511.03833/OttAntonsen.lean`) evaluates at $\alpha = 0 \in [-\pi, \pi]$,
  $\beta = \frac{1}{2} \in [0, 1)$, and $\theta = 0$, proving that neither the unnormalized
  $n \ge 0$ series ($\frac{1}{2\pi} + 2$) nor the unnormalized $n \ge 1$ series
  ($\frac{1}{2\pi} + 1$) equals $f_{0, 1/2}(0) = \frac{3}{2\pi}$.
* **Amended Lean theorems**: `Papers.arxiv_2511_03833.hasSum_ottAntonsenDensity_fourier` and
  `Papers.arxiv_2511_03833.ottAntonsenDensity_eq_fourier_tsum` (`Papers/arxiv-2511.03833/OttAntonsen.lean`).

---

### 2. Normalization of the intermediate Fourier series for $F_{\alpha,\beta}(\theta)$

* **Compiled source location (`arXiv:2511.03833v1`)**: Section 2, `main_result.tex`, lines 177–178
  (display computing $F_{\alpha,\beta}(\theta) = \int_0^\theta f_{\alpha,\beta}(\phi)\,\mathrm{d}\phi$).
* **Note**: Line 177 writes the intermediate series
  $$\frac{\theta}{2\pi} + \sum_{n=1}^{\infty} \frac{\beta^n}{n}\Big(\sin\big(n(\theta + \alpha)\big) - \sin(n\alpha)\Big)$$
  before equating it on line 178 to the closed-form circular cumulative distribution function
  $$\frac{\theta}{2\pi} + \frac{1}{\pi}\left(\arctan\left(\frac{\beta\sin(\theta + \alpha)}{1 - \beta\cos(\theta + \alpha)}\right) - \arctan\left(\frac{\beta\sin\alpha}{1 - \beta\cos\alpha}\right)\right).$$
  Termwise integration of $\frac{1}{\pi}\beta^n\cos(n(\phi + \alpha))$ over $[0, \theta]$ produces
  a prefactor $\frac{1}{\pi}$ in front of the sine series, matching the closed-form expression on
  line 178 via $\sum_{n=1}^\infty \frac{x^n}{n}\sin(n\psi) = \arctan\big(\frac{x\sin\psi}{1 - x\cos\psi}\big)$
  (line 183).
* **Lean counterexample**: `Papers.arxiv_2511_03833.ottAntonsenCdf_literal_series_ne`
  (`Papers/arxiv-2511.03833/OttAntonsen.lean`) evaluates at $\alpha = 0 \in [-\pi, \pi]$,
  $\beta = \frac{1}{2} \in [0, 1)$, and $\theta = \frac{\pi}{2} \in [0, 2\pi]$, proving that the
  series without $\frac{1}{\pi}$ disagrees with $F_{0, 1/2}(\frac{\pi}{2})$.
* **Amended Lean theorems**: `Papers.arxiv_2511_03833.hasSum_ottAntonsenCdf_fourier` and
  `Papers.arxiv_2511_03833.ottAntonsenCdf_eq_fourier_tsum` (`Papers/arxiv-2511.03833/OttAntonsen.lean`).

---

### 3. Interaction sign in Eq. (8) relative to Eq. (7) and Theorem 2.6

* **Compiled source location (`arXiv:2511.03833v1`)**: Section 2, `main_result.tex`, line 172
  (Eq. (8)) and lines 308–318 (Theorem 2.6).
* **Note**: Remark 1.1 (`introd.tex`, line 44) and the homogeneous
  mean-field Kuramoto equation Eq. (7) (`main_result.tex`, line 145) use the
  attractive Kuramoto coupling $\phi(x, y) = \sin(y - x)$ (with $K = 1$), for which the continuum
  limit (CL) (`introd.tex`, line 36) reads
  $$\partial_t x(t, \xi) = \int_0^1 \sin\big(x(t, z) - x(t, \xi)\big)\,\mathrm{d}z.$$
  Likewise, Lemma 2.5 (`main_result.tex`, line 197) computes
  $\int_0^1 \sin(F_{\alpha,\beta}^{-1}(z) - F_{\alpha,\beta}^{-1}(\xi))\,\mathrm{d}z =
  -\beta\sin(\alpha + F_{\alpha,\beta}^{-1}(\xi))$, and the proof of Theorem 2.6 (line 325)
  substitutes $-\beta\sin(\alpha + \Theta_{\alpha,\beta}(\xi))$ as the right-hand side of the
  continuum-limit PDE to obtain $\dot{\beta} = \frac{1}{2}\beta(1 - \beta^2)$, $\dot{\alpha} = 0$.
  However, display Eq. (8) (line 172) writes the opposite argument order
  $\partial_t x(t, \xi) = \int_0^1 \sin(x(t, \xi) - x(t, z))\,\mathrm{d}z$, which negates the
  vector field (reversing time to $\dot{\beta} = -\frac{1}{2}\beta(1 - \beta^2)$ and making $y_q$
  stable rather than unstable along the manifold).
* **Lean counterexample**: `Papers.arxiv_2511_03833.continuumOAManifold_not_solves_literalCLKura`
  (`Papers/arxiv-2511.03833/UnstableManifold.lean`) shows at $q = 0$, $\alpha = 0 \in [-\pi, \pi]$,
  $\beta_0 = \frac{1}{2} \in [0, 1)$, $\xi = \frac{1}{4} \in [0, 1]$, and $t = 0$ that the curve
  driven by $\dot{\beta} = \frac{1}{2}\beta(1 - \beta^2)$ does not satisfy literal Eq. (8).
* **Amended Lean theorems**: `Papers.arxiv_2511_03833.continuumOAManifoldElem_solves_attractiveKuramotoCL`,
  `Papers.arxiv_2511_03833.continuumOAManifoldElem_solves_iff_ode`, and
  `Papers.arxiv_2511_03833.unstableSet_incoherentTwistedStateMap_eq` (`Papers/arxiv-2511.03833/UnstableManifold.lean`
  and `Papers/arxiv-2511.03833/UnstableSetEq.lean`) establish the PDE, ODE equivalence, and exact
  global unstable-set equality for the attractive Kuramoto continuum limit
  $\partial_t x(t, \xi) = \int_0^1 \sin(x(t, z) - x(t, \xi))\,\mathrm{d}z$, while
  `Papers.arxiv_2511_03833.continuumOAManifoldElem_solves_literalCLKura_timeReversed` records the time-reversed
  $\dot{\beta} = -\frac{1}{2}\beta(1 - \beta^2)$ evolution for literal Eq. (8).

---

### 4. Phase-shift normalization $+ q$ versus $+ \frac{q}{2\pi}$ in Theorem 2.6

* **Compiled source location (`arXiv:2511.03833v1`)**: Section 2, `main_result.tex`, lines 309–310
  and 321 (Theorem 2.6 and the first display of its proof).
* **Note**: Theorem 2.6 defines the incoherent twisted equilibria as
  $y_q(\xi) = 2\pi\xi + q$ with $q \in \mathbb{T} = \mathbb{R}/2\pi\mathbb{Z}$, writes the manifold
  elements as $F_{\alpha,\beta}^{-1}(\xi + C(\alpha,\beta) + q)$, and states on line 321 that
  $F_{\alpha,0}^{-1}(\xi + C(\alpha,0) + q) = y_q(\xi)$. Since $F_{\alpha,\beta}:
  \mathbb{R}/2\pi\mathbb{Z} \to \mathbb{R}/\mathbb{Z}$ takes values in unit-period quantile space
  with $F_{\alpha,0}^{-1}(u) = 2\pi u$ and $C(\alpha,0) = 0$, an unscaled shift $+ q$ evaluates at
  $\beta = 0$ to $2\pi(\xi + q) = 2\pi\xi + 2\pi q$ rather than $y_q(\xi) = 2\pi\xi + q$, and fails
  to be well-defined modulo $2\pi$ in $q$. Scaling the quantile shift to $+ \frac{q}{2\pi}$, namely
  $$F_{\alpha,\beta}^{-1}\!\left(\xi + C(\alpha,\beta) + \frac{q}{2\pi}\right),$$
  yields $2\pi\xi + q = y_q(\xi)$ at $\beta = 0$, descends to $q \in \mathbb{R}/2\pi\mathbb{Z}$,
  and leaves all spatial and parameter derivatives in the proof of Theorem 2.6 unchanged.
* **Lean counterexample**: `Papers.arxiv_2511_03833.literal_unscaled_shift_ne_incoherentTwistedState`
  (`Papers/arxiv-2511.03833/UnstableManifold.lean`) evaluates at $q = \frac{\pi}{2}$,
  $\alpha = 0 \in [-\pi, \pi]$, $\beta = 0 \in [0, 1)$, and $\xi = 0 \in [0, 1]$, proving that
  $F_{0,0}^{-1}(0 + C(0,0) + \frac{\pi}{2}) = \pi^2$ differs from $y_{\pi/2}(0) = \frac{\pi}{2}$
  both in $\mathbb{R}$ and modulo $2\pi$ in `AddCircle (2 * Real.pi)`.
* **Amended Lean theorems**: `Papers.arxiv_2511_03833.continuumOAManifoldElem_zero_beta`,
  `Papers.arxiv_2511_03833.continuumOAManifoldElem_add_two_pi_addCircle`, and
  `Papers.arxiv_2511_03833.unstableSet_incoherentTwistedStateMap_eq` (`Papers/arxiv-2511.03833/UnstableManifold.lean`
  and `Papers/arxiv-2511.03833/UnstableSetEq.lean`).

---

### 5. Missing $+ q$ in coordinate $0$ of the discrete twisted state $y_q^N$

* **Compiled source location (`arXiv:2511.03833v1`)**: Section 2, `main_result.tex`, line 224
  (unnumbered display defining $y_q^N$).
* **Note**: Line 224 writes the discrete $N$-oscillator twisted state as
  $$y_q^N = \left(0, \frac{2\pi}{N} + q, \ldots, \frac{2\pi}{N}(N-1) + q\right),$$
  omitting the phase shift $+ q$ in the $0$-th entry $\frac{2\pi \cdot 0}{N} + q = q$.
  For $q \notin 2\pi\mathbb{Z}$ and $N \ge 2$, the literal tuple with $0$ in coordinate $0$ is not an
  equilibrium of the finite-$N$ Kuramoto system $\dot{\theta}_i = \frac{1}{N}\sum_{j=1}^N
  \sin(\theta_j - \theta_i)$, whereas $y_q^N(i) = \frac{2\pi i}{N} + q$ ($i \in \{0, \ldots, N-1\}$)
  is an equilibrium for every $N \ge 2$ and every $q \in \mathbb{R}$.
* **Lean counterexample**: `Papers.arxiv_2511_03833.literal_discreteTwistedState_not_equilibrium`
  (`Papers/arxiv-2511.03833/UnstableManifold.lean`) evaluates at $N = 2$ and $q = \frac{\pi}{2}$,
  proving that the literal tuple $(0, \pi + \frac{\pi}{2})$ fails $\sum_{j=0}^{1} \sin(y_j - y_0) = 0$.
* **Amended Lean definition and theorem**: `Papers.arxiv_2511_03833.discreteTwistedState` and
  `Papers.arxiv_2511_03833.sum_sin_discreteTwistedState_sub` (`Papers/arxiv-2511.03833/UnstableManifold.lean`).

## Source & Attribution

* **Title**: *The Mean-Field Ott-Antonsen Manifold is an Unstable Manifold in the Continuum Limit*
* **Authors / Creators**: Christian Kuehn, Giacomo Landi
* **Source**: [`arXiv:2511.03833v1`](https://arxiv.org/abs/2511.03833) (submitted 5 November 2025)
* **Copyright**: Copyright © 2025 Christian Kuehn, Giacomo Landi (retained under CC BY 4.0)
* **License**: Creative Commons Attribution 4.0 International (`CC BY 4.0`) —
  [https://creativecommons.org/licenses/by/4.0/](https://creativecommons.org/licenses/by/4.0/)
  (legal code:
  [https://creativecommons.org/licenses/by/4.0/legalcode](https://creativecommons.org/licenses/by/4.0/legalcode))
* **Disclaimer of Warranties**: The original work is licensed without warranties of any kind as
  set forth in Section 5 of `CC BY 4.0`.
* **Adaptation Notice**: The Lean 4 modules in `Papers/arxiv-2511.03833/`, the umbrella module
  `Papers/arxiv-2511.03833.lean`, and the accompanying `README.md` files constitute
  an AI-generated formalization adapted from `arXiv:2511.03833v1`. Formula discrepancies relative
  to the compiled preprint are documented in [Formalization Notes](#formalization-notes).
* **Non-Endorsement**: Nothing in this formalization implies endorsement by the original authors
  or licensors.

## Mathematical Overview & Scope

1. **Microscopic, mean-field, and continuum-limit transport**: exchangeable $N$-particle ODE
   trajectories (DS), finite empirical measures $\mu_t^N$, continuous empirical measures
   $\bar{\mu}_t = (x(t, \cdot))_\#(\mathcal{L}^1 \mathbin{\llcorner} [0, 1])$ (Eq. (3)),
   and joint label-state measures $\nu_t$ (Eq. (6)) are proved to solve the distributional
   continuity equation (`TauCeti.IsContinuityEquation`), together with Lipschitz uniqueness of
   bounded weak and classical solutions of (CL), one-dimensional quantile pushforward
   inversion (Eq. (4)), and explicit measure-preserving rearrangement counterexamples to
   quantile uniqueness.
2. **Unbounded-domain ($\mathbb{R}$) and periodic ($\mathbb{S}^1 = \mathbb{R}/2\pi\mathbb{Z}$)
   inverse-CDF reductions**: Section 2's Sobolev and distributional hypotheses `(A1)` and `(A2)`
   are formalized on `TauCeti.Wkp`, `TauCeti.W1p`, and `Distribution` carriers (instantiated on
   Gaussian, bimodal, and singular $b = 2$ Morse kernels), together with proofs of the cited
   one-dimensional Sobolev embedding $H^k(\mathbb{R}) \hookrightarrow C_0(\mathbb{R}) \cap
   C^{0, 1/2}(\mathbb{R})$, Lions–Magenes time-continuity $C^0([0, T]; H^{k-1}(\mathbb{R}))$, the
   topological dimension obstruction $(0, 1) \not\simeq_t \mathbb{R}^d$ ($d \ge 2$), Proposition
   2.2 on $\mathbb{R}$, and Proposition 2.4 on
   $\mathbb{R}/2\pi\mathbb{Z}$. External literature theorems cited only in motivational background
   prose — Dobrushin's mean-field stability estimate in Section 1 and Laurent's standalone
   whole-line PDE existence proof cited in Section 2 to motivate the regularity of a given solution
   $f_t$ — are not proved as separate PDE existence/stability theorems; instead, Propositions 2.2
   and 2.4 are proved directly for any mean-field density solution in the paper's regularity class
   and instantiated on concrete non-stationary density evolutions.
3. **Ott–Antonsen manifold, linearized spectrum, and global unstable-manifold equality**: the
   Ott–Antonsen Poisson-kernel manifold $\mathcal{M}_{OA}$, its normalized Fourier series, exact
   homogeneous Kuramoto PDE evolution (Eq. (7)) under $\dot{\beta} =
   \frac{1}{2}\beta(1 - \beta^2)$ and $\dot{\alpha} = 0$, self-adjoint linearized operator
   $L_{\frac{1}{2\pi}}$ on $L^2([0, 2\pi])$ (2-dimensional unstable eigenspace at $\frac{1}{2}$
   spanned by radial $\mathcal{M}_{OA}$ tangents and infinite-dimensional central kernel),
   closed-form circular CDF $F_{\alpha,\beta}$ and piecewise tangent/arctangent inverse
   $F_{\alpha,\beta}^{-1}$ (Section 4 Appendix, plus the $\alpha = \pm\pi$ boundary case), Lemma
   2.5, and Theorem 2.6 are proved in full — culminating in the exact global set
   equality
   $$\mathrm{Flow.unstableSet}\;\mathrm{kuramotoContinuumFlow}\;(y_q) = W^{\mathrm{u}}(y_q)$$
   in the Banach space $C([0, 1], \mathbb{R})$ via $\mathrm{SU}(1, 1)$ Dyson propagation of the
   Watanabe–Strogatz Möbius phase lift, together with Section 3's non-global-attractor separation
   and forward-time convergence on $\mathbb{R}/2\pi\mathbb{Z}$ to $-\alpha + 2\pi$.

## Paper-to-Lean Module Mapping

| Paper section / result (`arXiv:2511.03833v1`) | Lean module | Principal declarations |
|:--- |:--- |:--- |
| §1 (DS), $\mu_t^N$, (MFL), (CL) (`introd.tex`, lines 6–40) | `Papers/arxiv-2511.03833/EmpiricalContinuum.lean` | `Papers.arxiv_2511_03833.IsExchangeableParticleSolution`, `Papers.arxiv_2511_03833.empiricalMeasure`, `Papers.arxiv_2511_03833.isContinuityEquation_empiricalMeasure`, `Papers.arxiv_2511_03833.IsContinuumLimitSolution`, `Papers.arxiv_2511_03833.IsWeakContinuumLimitSolution`, `Papers.arxiv_2511_03833.IsClassicalContinuumLimitSolution` |
| §2 Eq. (3), Eq. (4), Lipschitz uniqueness, Eq. (6), rearrangements (`main_result.tex`, lines 7–26, 45–47, 75–86, 113, 126–135) | `Papers/arxiv-2511.03833/EmpiricalContinuum.lean` | `Papers.arxiv_2511_03833.contEmpiricalMeasure`, `Papers.arxiv_2511_03833.isContinuityEquation_contEmpiricalMeasure`, `Papers.arxiv_2511_03833.eqOn_of_isWeakContinuumLimitSolution`, `Papers.arxiv_2511_03833.isContinuityEquation_nonExchEmpiricalMeasure`, `Papers.arxiv_2511_03833.map_quantile_unitLabelMeasure`, `Papers.arxiv_2511_03833.strictMono_cdf_and_quantile_inv_of_ae_pos_density`, `Papers.arxiv_2511_03833.exists_gradient_potential_of_continuous_diff`, `Papers.arxiv_2511_03833.twoAtomExampleMeasure`, `Papers.arxiv_2511_03833.map_twoAtomAltRearrangement_unitLabelMeasure`, `Papers.arxiv_2511_03833.map_comp_unitLabelShift_unitLabelMeasure` |
| §2 Hypothesis 2.1 `(A1)`–`(A2)`, Sobolev/time embeddings, Proposition 2.2, $d \ge 2$ obstruction (`main_result.tex`, lines 17–74, 120–125) | `Papers/arxiv-2511.03833/RealContinuum.lean` | `Papers.arxiv_2511_03833.IsInitialAggregationDatum`, `Papers.arxiv_2511_03833.IsGradientAggregationKernel`, `Papers.arxiv_2511_03833.isGradientAggregationKernel_morseInteraction`, `Papers.arxiv_2511_03833.exists_zeroAtInfty_and_holderHalf_of_wkp`, `Papers.arxiv_2511_03833.exists_continuousOn_Icc_wkp_ae_eq_of_memLp_top_weakDeriv`, `Papers.arxiv_2511_03833.IsRealMeanFieldSolution`, `Papers.arxiv_2511_03833.realMeanFieldQuantile_solves_continuumLimit`, `Papers.arxiv_2511_03833.isEmpty_homeomorph_Ioo_euclideanSpace_of_two_le` |
| §2 Definition 2.3 (CCDF), Proposition 2.4, linearization $L_{\frac{1}{2\pi}}$ (`main_result.tex`, lines 89–112, 161–167) | `Papers/arxiv-2511.03833/PeriodicContinuum.lean` | `Papers.arxiv_2511_03833.circularCdfFrom`, `Papers.arxiv_2511_03833.circularCdfHomeomorph`, `Papers.arxiv_2511_03833.circularInvCdf`, `Papers.arxiv_2511_03833.periodicBoundaryDrift`, `Papers.arxiv_2511_03833.periodicShiftedInvCdf_solves_continuumLimit`, `Papers.arxiv_2511_03833.kuramotoLinearizedOp`, `Papers.arxiv_2511_03833.kuramotoLinearizedCLM`, `Papers.arxiv_2511_03833.finrank_eigenspace_kuramotoLinearizedCLM`, `Papers.arxiv_2511_03833.not_finiteDimensional_ker_kuramotoLinearizedCLM` |
| §2 Eq. (7), $\mathcal{M}_{OA}$, $F_{\alpha,\beta}$, Lemma 2.5, §4 Appendix $F_{\alpha,\beta}^{-1}$ (`main_result.tex`, lines 144–222; `appendix.tex`, lines 1–34) | `Papers/arxiv-2511.03833/OttAntonsen.lean` | `Papers.arxiv_2511_03833.ottAntonsenDensity`, `Papers.arxiv_2511_03833.ottAntonsenManifold`, `Papers.arxiv_2511_03833.hasSum_ottAntonsenDensity_fourier`, `Papers.arxiv_2511_03833.ottAntonsenDensity_solves_homKuramotoMFL`, `Papers.arxiv_2511_03833.tendstoUniformly_ottAntonsenDensity_atBot`, `Papers.arxiv_2511_03833.ottAntonsenCdf`, `Papers.arxiv_2511_03833.ottAntonsenInvCdf_closed_form`, `Papers.arxiv_2511_03833.integral_sin_ottAntonsenInvCdf_sub`, `Papers.arxiv_2511_03833.hasDerivAt_ottAntonsenInvCdf_shifted` |
| §2 Twisted states $y_{q,m}, y_q, y_q^N$, Theorem 2.6 (Eq. (9)), §3 dynamics (`main_result.tex`, lines 170–173, 223–227, 308–355) | `Papers/arxiv-2511.03833/UnstableManifold.lean` | `Papers.arxiv_2511_03833.twistedState`, `Papers.arxiv_2511_03833.incoherentTwistedState`, `Papers.arxiv_2511_03833.discreteTwistedState`, `Papers.arxiv_2511_03833.map_incoherentTwistedState_unitLabelMeasure`, `Papers.arxiv_2511_03833.tendsto_periodicBoundaryDrift_ottAntonsenDensity_atBot`, `Papers.arxiv_2511_03833.continuumOAManifoldElem_solves_attractiveKuramotoCL`, `Papers.arxiv_2511_03833.continuumOAManifoldElem_solves_iff_ode`, `Papers.arxiv_2511_03833.kuramotoContinuumFlow`, `Papers.arxiv_2511_03833.continuumOAManifoldMap_injOn`, `Papers.arxiv_2511_03833.not_globalAttractor_continuumOAManifoldSet`, `Papers.arxiv_2511_03833.tendsto_continuumOAManifoldElem_atTop_addCircle` |
| §2 Periodic uniqueness bridge, $\mathcal{M}_{OA}$ tangent span & $\alpha = \pm\pi$ inverse, global $W^{\mathrm{u}}(y_q)$ equality (`main_result.tex`, lines 98–113, 150–169, 185–191, 308–318) | `Papers/arxiv-2511.03833/UnstableSetEq.lean` | `Papers.arxiv_2511_03833.isClassicalContinuumLimitSolution_periodicContinuumTrajectory`, `Papers.arxiv_2511_03833.eqOn_periodicShiftedInvCdf_of_isWeakContinuumLimitSolution`, `Papers.arxiv_2511_03833.ottAntonsenDensity_injOn`, `Papers.arxiv_2511_03833.span_ottAntonsenTangentLp_eq_eigenspace`, `Papers.arxiv_2511_03833.ottAntonsenInvCdf_pi_closed_form`, `Papers.arxiv_2511_03833.unstableSet_incoherentTwistedStateMap_eq` |

## Verification

Build and verify the umbrella target from the repository root:

```bash
lake build
lake exe runLinter --no-build
lake exe axioms --module 'Papers.arxiv_2511_03833'
```
