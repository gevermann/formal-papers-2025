# Discovering Governing Equations in the Presence of Uncertainty (`arXiv:2507.09740v1`)

Lean 4 (`v4.36.0`, `module` system) formalization of the stochastic inverse physics-discovery
(SIP) framework, matched block bootstrap (MBB) transition kernel, rejection-sampling posterior
inference, Kolmogorov-metric and push-forward consistency theorems, and benchmark dynamical systems
from:

> Ridwan Olabiyi, Han Hu, and Ashif Iquebal, *Discovering Governing Equations in the Presence of
> Uncertainty*, `arXiv:2507.09740v1` (2025).

## Formalization Notes

The notes below record statement discrepancies and modeling clarifications identified while
formalizing Ridwan Olabiyi, Han Hu, and Ashif Iquebal, *Discovering Governing Equations in the
Presence of Uncertainty*, `arXiv:2507.09740v1` (`main.tex`). For the two headline theorems in
Section 2.4, each note includes both a compiling counterexample on genuine probability-measure
carriers satisfying the paper's standing assumptions and the repaired theorem proved in
`Papers/arxiv_2507_09740/Consistency.lean`. Notes 3–5 document modeling and presentation
adjustments in `InverseModel.lean`, `BootstrapRejection.lean`, and `CaseStudies.lean`.

---

### 1. Section 2.4, Theorem 1 ("Consistency of the MBB", `main.tex` lines 468–487)

#### Source Statement (`arXiv:2507.09740v1`, `main.tex` lines 468–487)

Theorem 1 states:

> Let $\bm{Y}'_{1}, \bm{Y}'_{2}, \ldots, \bm{Y}'_{r}$ be $r$ block-resampled replicates of the
> observed time series $\bm{Y}$, each with finite variance. Denote by $\mu_{\bm{Y}}$ the true
> distribution of $\bm{Y}$ and by $\mu_{\bm{Y}^{*}}$ the distribution of a *generic* bootstrap
> replicate $\bm{Y}^{*} \in \{\bm{Y}'_{1}, \ldots, \bm{Y}'_{r}\}$. Then the empirical bootstrap
> distribution $\widehat{\mu}_{\bm{Y}}$ is consistent in the sense that
> $$d_{K}\bigl(\mu_{\bm{Y}}, \mu_{\bm{Y}^{*}}\bigr) \xrightarrow[\;r \to \infty\;]{\text{a.s.}} 0,$$
> where $d_{K}(\mu, \nu) = \sup_{\bm{Y} \in \mathbb{R}^{p \times n}} \bigl|\mu((-\infty, \bm{Y}]) - \nu((-\infty, \bm{Y}])\bigr|$
> is the Kolmogorov metric (uniform distance) between distribution functions.

#### Discrepancy Analysis

Two related statement discrepancies arise in the displayed limit as $r \to \infty$:

1. **Target versus empirical bootstrap measure**: The prose introduces the empirical bootstrap
   distribution $\widehat{\mu}_{\bm{Y}}$ (formed from $r$ bootstrap replicates
   $\bm{Y}'_{1}, \ldots, \bm{Y}'_{r}$), whereas the displayed limit writes
   $d_{K}(\mu_{\bm{Y}}, \mu_{\bm{Y}^{*}})$, where $\mu_{\bm{Y}^{*}}$ is defined in the preceding
   sentence as the conditional distribution of a single generic bootstrap replicate $\bm{Y}^{*}$
   given the observed series $\bm{Y}$ (which does not depend on the number of resampled paths $r$).
2. **Fixed finite trajectory length $n$ versus joint $(n, r) \to \infty$ asymptotics**: In the
   paper's data-generating process (Section 2, Equation (4), `main.tex` lines 213–217), the
   observed trajectory $\bm{Y}$ is a fixed time series of finite length $n$ corrupted by additive
   Gaussian noise $\bm{\epsilon} \sim \mathcal{N}(\bm{0}, \sigma^2)$ with $\sigma > 0$ (which has
   finite variance $\sigma^2$). Conditioned on a fixed observed trajectory $\bm{Y}$ of finite
   length $n$, every block-resampled replicate $\bm{Y}'_i$ (as well as the conditional MBB law
   $\mu_{\bm{Y}^{*}}$ and the empirical bootstrap measure
   $\widehat{\mu}_{\bm{Y}, r} = \frac{1}{r}\sum_{i=1}^r \delta_{\bm{Y}'_i}$) is supported on the
   nonempty finite set $S$ of at most $(n - l + 1)^q$ possible block concatenations of $\bm{Y}$.
   Because a non-degenerate Gaussian law $\mu_{\bm{Y}}$ assigns positive mass
   $\mu_{\bm{Y}}((-\infty, \min S - 1]) > 0$ below $\min S$ while every measure $\nu_r$ supported
   on $S$ assigns zero mass to $(-\infty, \min S - 1]$, one has
   $$d_K(\mu_{\bm{Y}}, \nu_r) \ge \mu_{\bm{Y}}\bigl((-\infty, \min S - 1]\bigr) > 0$$
   for every $r \in \mathbb{N}$. Consequently, as $r \to \infty$ at fixed finite observation length
   $n$, the empirical bootstrap distribution $\widehat{\mu}_{\bm{Y}, r}$ converges almost surely in
   $d_K$ to the conditional bootstrap law $\mu_{\bm{Y}^{*}}$ (by the Glivenko–Cantelli theorem),
   whereas convergence to the true data distribution $\mu_{\bm{Y}}$ requires the joint asymptotic
   regime of Carlstein et al. (1998) in which the conditional MBB law also converges to
   $\mu_{\bm{Y}}$ as the sample length $n \to \infty$.

#### Compiling Counterexample and Amended Theorems (`Papers/arxiv_2507_09740/Consistency.lean`)

- **Counterexample at fixed finite sample support**:
  - `Papers.arxiv_2507_09740.not_tendsto_kolmogorovMetric_gaussianReal_of_supported`
  - `Papers.arxiv_2507_09740.exists_gaussian_mbb_kolmogorovMetric_not_tendsto_zero`
    (proves that for the standard Gaussian distribution
    $\mu_Y = \mathcal{N}(0, 1)$, which has finite variance $1$ and satisfies Equation (4), and any
    nonempty finite set $S \subset \mathbb{R}$ of resampled values from a fixed observed trajectory,
    every sequence of probability measures $\nu_r$ supported on $S$ satisfies
    $d_K(\mu_Y, \nu_r) \ge \mu_Y((-\infty, \min S - 1]) > 0$ for all $r$ and therefore does not
    converge to $0$ as $r \to \infty$).
- **Amended Theorem 1A (1D Glivenko–Cantelli almost-sure consistency of the empirical bootstrap
  distribution as $r \to \infty$)**:
  - `Papers.arxiv_2507_09740.tendsto_kolmogorovMetric_empiricalBootstrap_ae`
  - `Papers.arxiv_2507_09740.tendsto_kolmogorovMetric_empiricalBootstrap_infinitePi_ae`
    (proved in the **1D setting** on `Measure ℝ`, rather than for multivariate trajectories in
    $\mathbb{R}^{p \times n}$: for any 1D bootstrap replicate probability distribution $\mu_{Y^*}$
    on $\mathbb{R}$ and pairwise independent—or product-measure i.i.d.—replicates
    $Y'_0, Y'_1, \ldots \sim \mu_{Y^*}$, the empirical bootstrap distribution $\widehat{\mu}_{Y, r}$
    satisfies $d_K(\widehat{\mu}_{Y, r}, \mu_{Y^*}) \xrightarrow{\text{a.s.}} 0$ as $r \to \infty$).
- **Amended Theorem 1B (Conditional triangle-inequality composition for joint asymptotics)**:
  - `Papers.arxiv_2507_09740.tendsto_kolmogorovMetric_of_bootstrap_and_empirical`
    (proved on any nonempty preordered measurable space $E$, including $\mathbb{R}^{p \times n}$
    with the product order, as a conditional triangle-inequality composition via
    `kolmogorovMetric_triangle`: **assuming** MBB conditional-law convergence `h_boot`, i.e.
    $d_K(\mu_{\bm{Y}}, \mu_{\bm{Y}^{*}, k}) \to 0$, together with empirical bootstrap convergence
    `h_emp`, i.e. $d_K(\mu_{\bm{Y}^{*}, k}, \widehat{\mu}_{\bm{Y}, k}) \to 0$, it deduces
    $d_K(\mu_{\bm{Y}}, \widehat{\mu}_{\bm{Y}, k}) \to 0$. This lemma takes `h_boot` as an explicit
    hypothesis rather than formalizing a proof of Carlstein et al. (1998)'s $n \to \infty$ MBB
    consistency theorem).

---

### 2. Section 2.4, Theorem 2 ("Consistency of push-forward", `main.tex` lines 494–533)

#### Source Statement (`arXiv:2507.09740v1`, `main.tex` lines 494–533)

Theorem 2 states:

> The posterior probability measure over the unknown coefficients given as,
> $$\pi_{\bm{\Lambda}}(\underline{\bm{\lambda}} \mid \underline{\bm{Y}}) = \int_{\underline{\bm{Y}}} \left(\int_{A \cap Q^{-1}(q)} \pi_{\bm{\Lambda}}(\underline{\bm{\lambda}}) \, \frac{\pi_{\mathcal{Y}}\bigl(\widehat{Q(\underline{\bm{\lambda}})} \mid \underline{\bm{Y}}\bigr)}{\pi_{Q}\bigl(\widehat{Q(\underline{\bm{\lambda}})}\bigr)} \, d\tilde{\mu}_{\bm{\Lambda}, q}(\underline{\bm{\lambda}})\right) d\tilde{\mu}_{\mathcal{Y}}(q)$$
> where $q = Q(\underline{\bm{\lambda}})$, $\tilde{\mu}_{\mathcal{Y}}$ and $\tilde{\mu}_{\Lambda, q}$
> are volume measures is a consistent solution to the stochastic inverse problem in the sense that
> for some measurable set $A$ in the metric space $\mathcal{Y}$, the push-forward
> $\pi_{Q}(\widehat{Q(\underline{\bm{\lambda}})})$ for any
> $\underline{\bm{\lambda}} \in \pi_{\bm{\Lambda}}(\underline{\bm{\lambda}} \mid \underline{\bm{Y}})$
> satisfies,
> $$\mu_{\Lambda}\bigl(\widehat{Q}^{-1}(A)\bigr) = \mu_{\mathcal{Y}}^{\widehat{Q}(\mu_{\Lambda})}(A) = \mu_{\mathcal{Y}}(A)$$
> where $\widehat{Q^{-1}(A)} = \{\underline{\bm{\lambda}} \in \Lambda \mid \widehat{Q(\underline{\bm{\lambda}})} \in A\}$.

#### Discrepancy Analysis

Comparing Equations (11)–(12) with the cited data-consistent stochastic inversion theorem of
Butler, Jakeman, and Wildey (2018, *SIAM J. Sci. Comput.* 40(2), Theorem 2.1 / Eq. (2.6)) and
Butler et al. (2020):

1. **Domain of the inner fiber integral in Equation (11)**: In Equation (11), $A$ is specified in
   line 507 as a measurable subset of the observation space $\mathcal{Y}$, whereas the fiber
   $Q^{-1}(\{q\})$ is a subset of the parameter space $\Lambda$. Intersecting $A \subseteq \mathcal{Y}$
   with $Q^{-1}(q) \subseteq \Lambda$ conflates a parameter event $E \subseteq \Lambda$ (specifically
   $E = \widehat{Q}^{-1}(A) \subseteq \Lambda$) with the observation event $A \subseteq \mathcal{Y}$,
   and the left-hand side writes the pointwise posterior density
   $\pi_{\bm{\Lambda}}(\underline{\bm{\lambda}} \mid \underline{\bm{Y}})$ in place of the posterior
   measure of $\widehat{Q}^{-1}(A)$. With $E = \widehat{Q}^{-1}(A) \subseteq \Lambda$, the inner
   fiber domain is $\widehat{Q}^{-1}(A) \cap \widehat{Q}^{-1}(\{q\})$, which equals
   $\widehat{Q}^{-1}(\{q\})$ for $q \in A$ and $\emptyset$ for $q \notin A$.
2. **Omitted predictability (absolute continuity / support coverage) assumption**: For the
   push-forward identity (Equation (12))
   $$\mu_{\Lambda}^{\mathrm{post}}\bigl(\widehat{Q}^{-1}(A)\bigr) = \bigl(\mu_{\Lambda}^{\mathrm{post}}.\mathrm{map}\;\widehat{Q}\bigr)(A) = \mu_{\mathcal{Y}}(A)$$
   to hold for a measurable set $A \subseteq \mathcal{Y}$, the observed data measure
   $\mu_{\mathcal{Y}}$ must be absolutely continuous with respect to the prior push-forward measure
   $\mu_Q = \mu_{\Lambda}^{\mathrm{prior}}.\mathrm{map}\;\widehat{Q}$ (the *predictability
   assumption* of Butler, Jakeman, and Wildey 2018: $\pi_Q(q) > 0$ for $\tilde{\mu}_{\mathcal{Y}}$-a.e.
   $q$ with $\pi_{\mathcal{Y}}(q) > 0$). If the prior push-forward assigns zero mass to $A$
   (i.e. $\mu_{\Lambda}^{\mathrm{prior}}(\widehat{Q}^{-1}(A)) = 0$) while $\mu_{\mathcal{Y}}(A) > 0$,
   any posterior measure obtained by reweighting the prior by a density assigns measure $0$ to
   $\widehat{Q}^{-1}(A)$, so $\mu_{\Lambda}^{\mathrm{post}}(\widehat{Q}^{-1}(A)) = 0 \neq \mu_{\mathcal{Y}}(A)$.

#### Compiling Counterexample and Amended Theorems (`Papers/arxiv_2507_09740/Consistency.lean`)

- **Counterexample when $\mu_{\mathcal{Y}} \ll \mu_{\Lambda}^{\mathrm{prior}}.\mathrm{map}\;\widehat{Q}$ is omitted**:
  - `Papers.arxiv_2507_09740.withDensity_preimage_eq_zero_of_preimage_eq_zero`
  - `Papers.arxiv_2507_09740.exists_posterior_pushforward_ne_obs_without_ac`
    (constructs concrete standard Gaussian prior and observation probability measures
    $\mu_{\mathrm{prior}} = \mu_Y = \mathcal{N}(0, 1)$ on $\mathbb{R}$, the constant measurable
    forward map $Q = \text{fun } \_ \mapsto 0 : \mathbb{R} \to \mathbb{R}$, and the measurable set
    $A = (-\infty, -1]$ (`Set.Iic (-1)`), so that $Q^{-1}(A) = \emptyset$ and $\mu_Y(A) > 0$, while
    $(\mu_{\mathrm{prior}}.\mathrm{withDensity}\;w)(Q^{-1}(A)) = ((\mu_{\mathrm{prior}}.\mathrm{withDensity}\;w).\mathrm{map}\;Q)(A) = 0 \neq \mu_Y(A)$
    for every reweighting density $w$).
- **Amended Theorem 2A (Measure-theoretic push-forward posterior consistency under
  $\mu_{\mathcal{Y}} \ll \mu_{\Lambda}^{\mathrm{prior}}.\mathrm{map}\;Q$)**:
  - `Papers.arxiv_2507_09740.map_dataConsistentPosterior`
  - `Papers.arxiv_2507_09740.dataConsistentPosterior_preimage`
  - `Papers.arxiv_2507_09740.isProbabilityMeasure_dataConsistentPosterior`
  - `Papers.arxiv_2507_09740.klDiv_map_dataConsistentPosterior_eq_zero`
    (proves that under $\mu_{\mathcal{Y}} \ll \mu_{\Lambda}^{\mathrm{prior}}.\mathrm{map}\;Q$, the
    data-consistent posterior measure satisfies
    $\mu_{\Lambda}^{\mathrm{post}}(Q^{-1}(A)) = (\mu_{\Lambda}^{\mathrm{post}}.\mathrm{map}\;Q)(A) = \mu_{\mathcal{Y}}(A)$
    for every measurable set $A \subseteq \mathcal{Y}$, is a probability measure whenever
    $\mu_{\mathcal{Y}}$ is a probability measure, and achieves the global minimum
    $D_{\mathrm{KL}}(\mu_{\Lambda}^{\mathrm{post}}.\mathrm{map}\;Q \,\|\, \mu_{\mathcal{Y}}) = 0$
    of Equation (5)).
- **Amended Theorem 2B (Disintegrated / coarea fiber-integral consistency matching Equations (11)–(12))**:
  - `Papers.arxiv_2507_09740.disintegratedPosterior_preimage_eq`
    (proves that integrating the posterior density over the parameter fibers
    $Q^{-1}(A) \cap Q^{-1}(\{q\})$ against $\tilde{\mu}_{\Lambda, q}$ and $\tilde{\mu}_{\mathcal{Y}}$
    under the fiber-support and predictability conditions recovers
    $\int_A \pi_{\mathcal{Y}}(q)\,d\tilde{\mu}_{\mathcal{Y}}(q) = (\tilde{\mu}_{\mathcal{Y}}.\mathrm{withDensity}\;\pi_{\mathcal{Y}})(A)$).
- **Combined Bootstrap and Push-Forward Consistency Corollary (`main.tex` line 535)**:
  - `Papers.arxiv_2507_09740.tendsto_kolmogorovMetric_map_dataConsistentPosterior`
    (combines Theorem 1 and Theorem 2 to prove that the push-forward of the data-consistent
    posterior computed from consistent bootstrap measures converges in the Kolmogorov metric to the
    target data distribution).

---

### 3. Section 2 & Section 2.1, Symbolic Matrix Convention and KDE Display (`Papers/arxiv_2507_09740/InverseModel.lean`)

- **Equation (2) matrix transpose convention (`main.tex` lines 202–207)**: The prose following
  Equation (2) writes $\bm{X} = [\bm{x}(t_1), \dots, \bm{x}(t_n)]^{\mathsf{T}}$ while stating that
  its columns correspond to the time-series states $\bm{x}(t_1), \dots, \bm{x}(t_n) \in \mathbb{R}^p$
  and multiplying on the left by $\underline{\bm{\lambda}} \in \mathbb{R}^{p \times m}$ in
  $\dot{\bm{X}} = \underline{\bm{\lambda}}\,\Theta(\bm{X})$. Left-multiplication by a
  $p \times m$ coefficient matrix requires the $n$ time steps to index the columns of a $p \times n$
  state derivative matrix and an $m \times n$ library evaluation matrix. The formalization adopts
  this dimensionally consistent column-time convention in
  `Papers.arxiv_2507_09740.symbolicTimeMatrix` and
  `Papers.arxiv_2507_09740.symbolicTimeMatrix_eq_mul`.
- **Unnumbered Gaussian KDE display (`main.tex` lines 293–296)**: The displayed KDE omits the
  standard Gaussian normalizing prefactor $(2\pi h)^{-n/2}$ and writes the squared deviation as a
  scalar square $([\bm{Y}_i]_j - [\widehat{\bm{Y}}]_j)^2$. Both the verbatim scalar-deviation
  formula (`Papers.arxiv_2507_09740.gaussianTrajectoryKDE`) and the $n$-step Euclidean
  squared-norm formula (`Papers.arxiv_2507_09740.multistepGaussianKDE`) are formalized; any
  constant normalizing prefactor cancels in the likelihood-to-push-forward density ratio of
  Equation (6).

---

### 4. Section 2.2 & Section 2.3, MBB Transition Indexing and Rejection Sampling (`Papers/arxiv_2507_09740/BootstrapRejection.lean`)

- **Equation (9) MBB block-index clamping and termination branch (`main.tex` lines 348–357)**: In
  Equation (9), the notation $B_q$ is overloaded to denote both the $q$-th resampled block in the
  Markov chain and its block index $b_q \in \{1, \dots, n - l + 1\}$ in the original partition
  $B_1, \dots, B_{n - l + 1}$. In the second branch ($j = 1,\; q l < n$), $B_{(q+1)}(t'_1)$ refers
  to the first observation of the successor block $B_{b_q + 1}$ in the original partition; in
  $0$-indexed `Fin (n - l + 1)`, `Papers.arxiv_2507_09740.mbbTransitionWeight` clamps this
  successor index to `min (b_q.val + 1) (n - l)` so it stays in bounds when $b_q = n - l$.
  Likewise, the third branch ($j = 1,\; q l = n$) is generalized to `n ≤ q * l` so that
  termination is well-defined even when $l$ does not divide $n$ evenly.
- **Measure-theoretic rejection-sampling identity**: In
  `Papers.arxiv_2507_09740.cond_acceptedSubMeasure_eq_withDensity`, conditioning
  `acceptedSubMeasure` on acceptance recovers the target posterior for any $M > 0$ (since
  `acceptedSubMeasure` weights by $\mathrm{ofReal}(\varphi(Q(\lambda)) / M)$ without clamping
  above $1$), while the finite-sample Algorithm 1 envelope bound $0 \le \eta_i \le 1$ is verified
  separately in `Papers.arxiv_2507_09740.normalizedRejectionRatio_mem_Icc`.

---

### 5. Section 3, Benchmark Formulas and Table 1 / Table 2 Discrepancies (`Papers/arxiv_2507_09740/CaseStudies.lean`)

- **Section 3.1 RMS display (`main.tex`, unnumbered display after Equation (13))**: The prose
  defines the root-mean-square amplitude $\mathrm{RMS}(\bm{Y})$ via the unrooted mean-square
  expression $\frac{1}{N} \sum_{i=1}^N \bm{Y}_i^2$. Both the displayed mean-square quantity
  (`Papers.arxiv_2507_09740.paperDisplayedMeanSquare`) and its square root
  (`Papers.arxiv_2507_09740.rmsAmplitude`) are formalized; the $20\,\mathrm{dB}$ SNR identity
  $20 \log_{10}(\mathrm{RMS}(\bm{Y}) / \sigma) = 20$ holds for any positive amplitude baseline with
  $\sigma = 0.1\,\mathrm{RMS}(\bm{Y})$ (`Papers.arxiv_2507_09740.snr_dB_eq_twenty`).
- **Section 3.3, Table 2 rounding**: The benchmark Lorenz parameter $\beta = 8/3$ is rounded to
  $2.67$ in the "True Lorenz dynamics" column of Table 2 (`Papers.arxiv_2507_09740.lorenzTable2True`).
- **Sections 3.1 and 3.4, Table 1 column-label swap in prose**: When quoting percentage RMSE
  reductions from Table 1, the prose swaps the labels "SINDy" and "UQ-SINDy" in the infiltration
  discussion: in Table 1, UQ-SINDy has RMSE $888.8$ (high-viscosity infiltration) and $360.2$
  (low-viscosity infiltration, quoted as $360.19$ in prose), whereas SINDy has RMSE $367.3$ and
  $156.2$ ($156.19$ in prose).

## Source & Attribution

- **Title**: *Discovering Governing Equations in the Presence of Uncertainty*
- **Authors**: Ridwan Olabiyi (School of Computing and Augmented Intelligence, Arizona State
  University), Han Hu (Department of Mechanical Engineering, University of Arkansas), and Ashif
  Iquebal (School of Computing and Augmented Intelligence, Arizona State University)
- **Source**: [https://arxiv.org/abs/2507.09740](https://arxiv.org/abs/2507.09740) (`arXiv:2507.09740v1`,
  submitted July 13, 2025; revised July 15, 2025)
- **Copyright**: Copyright © 2025 Ridwan Olabiyi, Han Hu, and Ashif Iquebal (retained under the
  Creative Commons Attribution 4.0 International license)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) —
  canonical summary [https://creativecommons.org/licenses/by/4.0/](https://creativecommons.org/licenses/by/4.0/),
  full legal code [https://creativecommons.org/licenses/by/4.0/legalcode](https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Pursuant to Section 5 of the CC BY 4.0 license
  ([https://creativecommons.org/licenses/by/4.0/legalcode](https://creativecommons.org/licenses/by/4.0/legalcode)),
  the original work is provided "as-is" and "as-available", without representations or warranties
  of any kind.
- **Modifications / Adaptation Notice**: The Lean 4 modules (`Papers/arxiv_2507_09740.lean` and
  `Papers/arxiv_2507_09740/*.lean`) and companion documentation (`README.md`) are
  an AI-generated formalization adapted from `arXiv:2507.09740v1`, translating the mathematical
  definitions, governing differential equations, probability distributions, algorithms, and
  consistency theorems into formal Lean 4 statements and machine-checked proofs. No endorsement by
  or affiliation with the original authors or copyright holders is implied.

## Scope of the Formalization

All mathematical definitions, differential-equation and measure-theoretic constructions, theorems,
and quantitative benchmark comparisons in `arXiv:2507.09740v1` are formalized in Lean with standard
Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), zero `sorry`s, and no custom axioms:

1. **Stochastic Discovery Framework & Sparsity-Promoting Priors (Sections 2 & 2.1)**:
   - Parameterized ODE systems $\dot{\bm{x}}(t) = f(\bm{x}(t), \boldsymbol{\xi})$ (Equation (1)),
     SINDy symbolic regression vector fields and time-series matrix factorization
     $\dot{\bm{X}} = \underline{\bm{\lambda}} \Theta(\bm{X})$ (Equation (2)), active physics term
     supports, candidate library basis functions (Equation (3)), and noisy integrated trajectories
     $\bm{Y} = \int \underline{\bm{\lambda}}\Theta(\bm{X})\,dt + \bm{\epsilon}$ with Fundamental
     Theorem of Calculus trajectory recovery and Gaussian measurement noise (Equation (4)).
   - Push-forward Kullback–Leibler divergence minimization
     $\mu^*_{\bm{\Lambda}} \in \arg\min_{\mu_{\bm{\Lambda}}} D_{\mathrm{KL}}(\mu_{\widehat{\bm{Y}}} \| \mu_{\bm{Y}})$
     (Equation (5)) built on `InformationTheory.klDiv`, proving that any data-consistent measure
     satisfying $\mu_{\bm{\Lambda}}.\mathrm{map}\;\widehat{Q} = \mu_{\bm{Y}}$ achieves the global
     minimum $D_{\mathrm{KL}} = 0$.
   - Data-consistent posterior density update (Equation (6)), Scott's bandwidth rule
     $h = c r^{-1/(n+4)}$ and its $r \to \infty$ decay, and trajectory Gaussian kernel density
     estimators.
   - Spike-and-slab prior $\lambda_{jk} \mid \beta_{jk} \sim \beta_{jk} \mathcal{N}(0, c^2) + (1 - \beta_{jk}) \delta_0$
     (Equation (7)) modeled via `MeasureTheory.Measure.atomMixture`, with exact Dirac spike at
     $\beta_{jk} = 0$, Gaussian slab at $\beta_{jk} = 1$, atom mass $1 - \beta_{jk}$ at $\{0\}$,
     zero mean, and exact variance $\beta_{jk} c^2$.
   - Regularized horseshoe prior (Equation (8)) with effective shrinkage scale
     $\tilde{\beta}_{jk} = \beta_{jk} c / \sqrt{c^2 + \tau^2 \beta_{jk}^2}$, Half-Cauchy
     hyperpriors $\mathrm{C}^+(0, 1)$ and $\mathrm{C}^+(0, \tau_0)$
     (`TauCeti.Probability.halfStudentTMeasure 1 s`), and Inverse-Gamma slab hyperprior
     $\mathrm{Inv\text{-}Gamma}(\nu/2, \nu s^2/2)$ (`TauCeti.Probability.inverseGammaMeasure`),
     proving the harmonic-precision identity
     $(\tilde{\beta}_{jk}^2 \tau^2)^{-1} = c^{-2} + (\tau^2 \beta_{jk}^2)^{-1}$ and the slab
     variance ceiling $\tilde{\beta}_{jk}^2 \tau^2 \le c^2$.
2. **Matched Block Bootstrap & Rejection Sampling Inference (Sections 2.2 & 2.3)**:
   - Contiguous block extraction via `ProbabilityTheory.mbbBlockIndex`, multi-block trajectory
     concatenation, and the three-branch endpoint-matching Markov transition kernel (Equation (9)),
     proving normalization $\sum_j p(B_q, B_j) = 1$ and endpoint-matching optimality for symmetric
     kernels peaking at $0$.
   - Likelihood-to-pushforward ratio $\varphi(\widehat{Q(\underline{\bm{\lambda}})})$ (Equation (10)),
     Algorithm 1 rejection sampling envelope $M = \max_i \varphi_i$, normalized ratio bound
     $0 \le \eta_i \le 1$, and exact measure-theoretic recovery of the reweighted posterior
     measure $\mu_{\mathrm{prior}}.\mathrm{withDensity}(\varphi \circ \widehat{Q})$ upon conditioning
     on acceptance.
3. **Kolmogorov-Metric & Push-Forward Consistency (Section 2.4, Theorems 1 & 2)**:
   - Multivariate Kolmogorov uniform distance $d_K(\mu, \nu) = \sup_y |\mu((-\infty, y]) - \nu((-\infty, y])|$,
     its pseudometric axioms, and its exact 1D identification with
     `ProbabilityTheory.kolmogorovSmirnovDist`.
   - Theorem 1 (MBB consistency): 1D (`Measure ℝ`) Glivenko–Cantelli almost-sure convergence
     $d_K(\widehat{\mu}_{Y, r}, \mu_{Y^*}) \xrightarrow{\text{a.s.}} 0$ as $r \to \infty$,
     conditional triangle-inequality composition for joint $(n, r) \to \infty$ consistency
     assuming MBB convergence `h_boot`, and a compiling counterexample showing why fixed-length
     finite-support resamples cannot converge to a continuous Gaussian observation distribution as
     $r \to \infty$ without $n \to \infty$.
   - Theorem 2 (Push-forward posterior consistency): exact push-forward identity
     $\mu_{\Lambda}^{\mathrm{post}}(\widehat{Q}^{-1}(A)) = (\mu_{\Lambda}^{\mathrm{post}}.\mathrm{map}\;\widehat{Q})(A) = \mu_{\mathcal{Y}}(A)$
     both in general measure-theoretic Radon–Nikodym form (`dataConsistentPosterior`) and in
     disintegrated fiber-integral form (`disintegratedPosterior`, Equations (11)–(12)) under the
     Butler–Jakeman–Wildey predictability condition
     $\mu_{\mathcal{Y}} \ll \mu_{\Lambda}^{\mathrm{prior}}.\mathrm{map}\;\widehat{Q}$, together with
     a compiling counterexample when absolute continuity is omitted and the combined
     bootstrap-posterior consistency corollary (line 535).
4. **Benchmark Dynamical Systems & Quantitative Case Studies (Section 3, Tables 1 & 2)**:
   - Lotka–Volterra predator–prey system (Equation (13)): symbolic factorization in the 4-term
     polynomial library $\{1, u, v, u v\}$, equilibrium classification ($(0, 0)$ and
     $(\gamma/\delta, \alpha/\beta)$), exact conservation of the logarithmic Hamiltonian
     $H(u, v) = \delta u - \gamma \ln u + \beta v - \alpha \ln v$ along positive solutions, $10\%$
     input-variability Gaussian parameter laws, and the $20\,\mathrm{dB}$ signal-to-noise ratio
     calibration.
   - Chaotic Lorenz system (Section 3.3 & Table 2): symbolic factorization in the 7-term quadratic
     library $\{1, x, y, z, xy, xz, yz\}$, rotational symmetry, $z$-axis invariance, phase-space
     volume contraction $\nabla \cdot f = -(\sigma + 1 + \beta) = -41/3 < 0$ at
     $(\sigma, \rho, \beta) = (10, 28, 8/3)$, equilibria $(0, 0, 0)$ and
     $(\pm\sqrt{\beta(\rho-1)}, \pm\sqrt{\beta(\rho-1)}, \rho-1)$, and verification on the Table 2
     recovered matrices that SIP recovers the exact active term support while strictly dominating
     UQ-SINDy and SINDy in coefficient squared error.
   - Capillary infiltration in porous media (Section 3.4 & Table 1): Bosanquet differential equation
     $\rho(L \ddot{L} + \dot{L}^2 + \eta L) + k L \dot{L} = P_c$, inertial derivative identity
     $\frac{d}{dt}(L \dot{L}) = L \ddot{L} + \dot{L}^2 = \frac{1}{2}\frac{d^2}{dt^2}(L^2)$,
     equilibrium height $L_{\mathrm{eq}} = P_c / (\rho \eta)$, viscous Lucas–Washburn and inertial
     limits, and verification of the Table 1 relative RMSE reductions across all case studies.

Empirical Monte Carlo simulation trajectories and experimental pelt/capillary time-series files
plotted in Figures 1–4 are outside formalization scope.

## Section-to-Module Mapping

| Source Section (`main.tex`) | Lean 4 Module | Contents |
|:--- |:--- |:--- |
| Section 2 & Section 2.1 | `Papers/arxiv_2507_09740/InverseModel.lean` | Equations (1)–(8): symbolic ODEs, noisy integral observations, KL objective, Scott bandwidth, Gaussian KDE, spike-and-slab prior, regularized horseshoe prior |
| Section 2.2 & Section 2.3 | `Papers/arxiv_2507_09740/BootstrapRejection.lean` | Equations (9)–(10) & Algorithm 1: MBB block extraction, endpoint-matching transition kernel, rejection sampling normalization and posterior recovery |
| Section 2.4 | `Papers/arxiv_2507_09740/Consistency.lean` | Theorem 1, Theorem 2 (Equations (11)–(12)), combined consistency corollary, and sharpness counterexamples |
| Section 3 (Sections 3.1–3.4) | `Papers/arxiv_2507_09740/CaseStudies.lean` | Equation (13), Table 1, Table 2: Lotka–Volterra, Lorenz, and capillary infiltration systems |
| Paper Umbrella | `Papers/arxiv_2507_09740.lean` | Public re-export of all four modules and declaration index |
