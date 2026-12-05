# Position-Blind Ptychography (`arXiv:2509.25269v1`)

Lean 4 formalization (under standard Lean axioms) of:
*Simon Welker, Lorenz Kuger, Tim Roith, Berthy Feng, Martin Burger, Timo Gerkmann, Henry Chapman*,
**"Position-Blind Ptychography: Viability of image reconstruction via data-driven variational
inference"**, `arXiv:2509.25269v1` (2026).

All declarations live strictly inside `namespace Papers.arxiv_2509_25269`.

## Formalization Notes

All notes below refer strictly to the compiled manuscript (`main_arxiv.tex` and its `\input`ed
sections) of `arXiv:2509.25269v1` (*"Position-Blind Ptychography: Viability of image
reconstruction via data-driven variational inference"*, Simon Welker, Lorenz Kuger, Tim Roith,
Berthy Feng, Martin Burger, Timo Gerkmann, Henry Chapman, 2026). Each note includes a compiling
Lean 4 counterexample on genuine mathematical objects satisfying the paper's standing assumptions,
together with the amended definition and theorem in `Papers.arxiv_2509_25269`.

---

### 1. Smoothness ($C^\infty$) of the Intensity Forward Operator $\mathcal{A}_k$

* **Source location**: `sections/2background.tex`, L114 and L179 (`arXiv:2509.25269v1`).
* **Source phrasing**: Line 114 refers to *"the following sub-differentiable forward operator
  $\mathcal{A}_k$"*, and line 179 states that *"each operator $\mathcal{A}_k$ is
  sub-differentiable, with respect to both $x$ and $r_k$, instead of differentiable due to the
  involvement of the absolute value operation $|\cdot| : \mathbb{C} \to \mathbb{R}_{\ge 0}$"*.
* **Note**: In Eq. (2.2) (`eq:forward-model`), the forward operator is
  $\mathcal{A}_k(x) = |\mathcal{P}(r_k, x)|^2$, which applies the *squared* complex modulus
  $z \mapsto |z|^2 = (\mathrm{Re}\,z)^2 + (\mathrm{Im}\,z)^2$ rather than $z \mapsto |z|$. Unlike
  $|z|$, which fails to be differentiable at $z = 0$, the squared modulus is globally real-smooth
  ($C^\infty$ over $\mathbb{R}$), and the DFT/IDFT, Fourier phase exponential, cropping, and probe
  multiplication maps are all smooth in $(r_k, x)$ over $\mathbb{R}$. Consequently, $\mathcal{A}_k$
  is globally $C^\infty$ in both scan position $r_k \in \mathbb{R}^2$ and object image
  $x \in \mathbb{C}^{H \times W}$, even when a wavefront component $\mathcal{P}(r_k, x)_{h,w}$
  vanishes.
* **Compiling Lean witness**: `Papers.arxiv_2509_25269.differentiableAt_forwardOp_of_wavefrontProp_zero`
  in `ForwardModel.lean` exhibits an explicit non-constant even-dimensional ($4 \times 4$) probe
  and non-constant even-dimensional ($2 \times 2$) object satisfying the standing even-dimension
  assumption (`sections/2background.tex`, L155) for which `wavefrontProp probe (0, 0) x 0 0 = 0`,
  yet `forwardOp` remains real-differentiable at $(0, 0)$ in position, at $x$ in the image, and
  jointly at $((0, 0), x)$.
* **Amended formalization**: `contDiff_forwardOp_joint`, `contDiff_forwardOp_pos`, and
  `contDiff_forwardOp_img` in `ForwardModel.lean`, together with `contDiff_gaussianMeasNLL_joint`,
  `contDiff_gaussianMeasNLL_pos`, `contDiff_gaussianMeasNLL_img`,
  `contDiff_maskedGaussianMeasNLL_joint`, `contDiff_clampedPoissonMeasNLL_joint`,
  `contDiff_clampedPoissonMeasNLL_pos`, and `contDiff_clampedPoissonMeasNLL_img` in
  `PriorsAndMetrics.lean`.

---

### 2. Concavity (Not Convexity) of Gaussian Variational Entropy

* **Source location**: `sections/3_01_cvg_analysis.tex`, L70–82 (`arXiv:2509.25269v1`).
* **Source phrasing**: Lemma 3.5 states: *"For the parametrization in
  `eq:parachoice`, the functionals $\chi \mapsto \mathcal{H}(q_\chi)$ and
  $\rho \mapsto \mathcal{H}(\rho)$ are convex."* The proof writes: *"In particular
  $\mathcal{H}(\chi)$ is constant in $\mu_\chi$ and concave in $\sigma_\chi$. Thus
  $\chi \mapsto \mathcal{H}(q_\chi)$ is convex, the convexity of $\rho \mapsto \mathcal{H}(\rho)$
  follows analogously."*
* **Note**: On the positive orthant $\sigma > 0$, $\sigma_i \mapsto \log(\sigma_i^2) =
  2\log \sigma_i$ is strictly *concave*, so $\mathcal{H}(q_\chi)$ and $\mathcal{H}(q_\rho)$ are
  strictly concave (and hence non-convex) in $\sigma$, as the proof's intermediate sentence itself
  notes. What makes $\mathcal{F}_2(\chi) = \mathbb{E}_{q_\chi}[-\log \hat{p}_\theta] -
  \mathcal{H}(q_\chi)$ and $\mathcal{F}_3(\rho) = \mathbb{E}_{q_\rho}[-\log p] -
  \mathcal{H}(q_\rho)$ convex is convexity of the *negated* entropy $-\mathcal{H}$ (i.e.,
  concavity of $\mathcal{H}$). (Under the log-standard-deviation parameterization
  $u = \log \sigma$, $\mathcal{H}$ is affine.)
* **Compiling Lean witness**: `Papers.arxiv_2509_25269.posGaussEntropy_not_convex_witness` and
  `Papers.arxiv_2509_25269.imgGaussEntropy_not_convex_witness` in `VariationalBayes.lean`
  exhibit positive standard deviations $\sigma_1 \equiv 1$ and $\sigma_2 \equiv 3$ violating
  Jensen's convexity inequality and proving `¬ ConvexOn ℝ {σ | ∀ i, 0 < σ i} posGaussEntropy` and
  `¬ ConvexOn ℝ {σ | ∀ i, 0 < σ i} imgGaussEntropy`.
* **Amended formalization**: `strictConcaveOn_posGaussEntropy`, `concaveOn_posGaussEntropy`,
  `convexOn_neg_posGaussEntropy_prod`, `strictConcaveOn_imgGaussEntropy`,
  `concaveOn_imgGaussEntropy`, and `convexOn_neg_imgGaussEntropy_prod` in
  `VariationalBayes.lean`, and `gaussianEntropy_strictConcave_and_neg_convex` in
  `Convergence.lean`.

---

### 3. Prefactor of the Proper Complex Gaussian Entropy Formula

* **Source location**: `sections/3_01_cvg_analysis.tex`, L78 (`arXiv:2509.25269v1`).
* **Source phrasing**: For the proper complex Gaussian distribution
  $q_\chi(x \mid y) = \mathcal{N}_{\mathbb{C}}(x; \mu_\chi, \mathrm{diag}(\sigma_\chi^2))$ on
  $\mathbb{C}^d$ (`L63`), L78 writes
  $\mathcal{H}(\chi) = C + \frac{1}{2}\log\det(\mathrm{diag}(\sigma_\chi^2)) =
  C + \frac{1}{2}\sum_{i=1}^d \log((\sigma_\chi)_i^2)$.
* **Note**: Because $\mathbb{C}^d \cong \mathbb{R}^{2d}$ has $2d$ real degrees of freedom
  and a proper complex Gaussian $\mathcal{N}_{\mathbb{C}}(\mu, \Sigma)$ has real covariance
  determinant proportional to $(\det \Sigma)^2$ (with density
  $(\pi^d \det \Sigma)^{-1} \exp(-(x-\mu)^* \Sigma^{-1} (x-\mu))$), the differential entropy
  with respect to Lebesgue measure on $\mathbb{C}^d$ is
  $d\log(\pi e) + \log\det \mathrm{diag}(\sigma_\chi^2) =
  d\log(\pi e) + \sum_{i=1}^d \log((\sigma_\chi)_i^2)$, carrying prefactor $1$ rather than
  $\frac{1}{2}$ in front of $\sum_{i=1}^d \log((\sigma_\chi)_i^2)$. (Equivalently, if $\sigma_{\chi,i}^2$
  denotes the shared variance of each real and imaginary coordinate in `4experiments.tex` L103,
  summing $\frac{1}{2}\log(\sigma_{\chi,i}^2)$ over $2d$ real coordinates again gives prefactor $1$,
  not $\frac{1}{2}$.)
* **Compiling Lean witness**: `Papers.arxiv_2509_25269.imgGaussEntropy_complex_factor_refutation`
  in `VariationalBayes.lean` proves on `Fin 1 → ℂ` that scaling $\sigma$ from $1$ to $e$
  increases `relDiffEntropy volume (imgGaussianMeasure 0 σ)` by $2 = \log(e^2) \ne
  \frac{1}{2}\log(e^2) = 1$.
* **Amended formalization**: `relDiffEntropy_properComplexGaussian_posDef` and
  `relDiffEntropy_imgGaussianMeasure` in `VariationalBayes.lean`.

---

### 4. Inverted Indicator Domain in the 2D Position Log-Barrier

* **Source location**: `sections/4experiments.tex`, L156–159 (`arXiv:2509.25269v1`).
* **Source phrasing**: Defines
  $B(s) := -\log(1 - s) - \log(1 + s) + \iota_{\mathbb{R}^2 \setminus (-1, 1)^2}(s)$,
  where $\iota_A$ denotes the convex-analysis indicator function ($0$ on $A$ and $+\infty$ off $A$).
* **Note**: Using $A = \mathbb{R}^2 \setminus (-1, 1)^2$ sets $\iota_A(s) = +\infty$ on the
  entire open square $(-1, 1)^2$ (including $(0, 0)$) and $0$ on the complement where
  $-\log(1 \pm s)$ is undefined over $\mathbb{R}$. The intended convex-analysis barrier adds
  $\iota_{(-1, 1)^2}(s)$ (equivalently $\iota_{(-1, 1)}(s_1) + \iota_{(-1, 1)}(s_2)$ coordinatewise),
  taking finite values $-\sum_{j=1}^2 (\log(1 - s_j) + \log(1 + s_j))$ on $(-1, 1)^2$ and $+\infty$
  outside $(-1, 1)^2$.
* **Compiling Lean witness**: `Papers.arxiv_2509_25269.logBarrier_indicator_erratum_witness` in
  `PriorsAndMetrics.lean` proves `logBarrierLit (0, 0) = ⊤`.
* **Amended formalization**: `logBarrier1D`, `logBarrier2D`, `logBarrier2D_zero`,
  `logBarrier2D_isProper`, `lowerSemicontinuous_logBarrier2D`, `convex_epigraph_logBarrier2D`, and
  `isCompact_sublevel_logBarrier2D` in `PriorsAndMetrics.lean`.

---

### 5. Typographical slip $r_{\min} = H - l$ in the Position Rescaling $T(r)$

* **Source location**: `sections/4experiments.tex`, L164–167 (`arXiv:2509.25269v1`).
* **Source phrasing**: Defines $T(r) := \frac{r - m}{r_{\max} - r_{\min}}$ with
  $r_{\max} = H + l$, $r_{\min} = H - l$, $m = (r_{\max} + r_{\min})/2$, and $l = 20$.
* **Note**: With $r_{\min} = H - l$ instead of $-l$, the midpoint simplifies to $m = H$
  (rather than $H/2$) and the denominator simplifies to $r_{\max} - r_{\min} = 2l = 40$ (rather
  than $H + 2l$). For the experimental image size $H = W = 256$ and $l = 20$, the object center
  $r = (128, 128) \in \Omega = [0, 256]^2$ maps to $T(128, 128) = (-3.2, -3.2) \notin (-1, 1)^2$,
  placing the center and half of the valid scan domain outside the barrier domain $(-1, 1)^2$.
  Replacing $r_{\min} = -l$ (coordinatewise for general $H \times W$ rectangular domains) gives
  $T(r) = \bigl(\frac{r_1 - H/2}{H + 2l}, \frac{r_2 - W/2}{W + 2l}\bigr)$, which maps the padded
  scan box $[-l, H + l] \times [-l, W + l]$ into $[-1/2, 1/2]^2 \subsetneq (-1, 1)^2$.
* **Compiling Lean witness**: `Papers.arxiv_2509_25269.posTransform_typo_erratum_witness` in
  `PriorsAndMetrics.lean` proves `(128, 128) ∈ shiftDomain 256 256`,
  `posTransformLit 256 256 20 (128, 128) = (-3.2, -3.2)`, and
  `posTransformLit 256 256 20 (128, 128) ∉ Ioo (-1 : ℝ) 1 ×ˢ Ioo (-1 : ℝ) 1`.
* **Amended formalization**: `posTransform`, `posTransform_mem_half_box`, and
  `posTransform_mem_half_box_of_mem_shiftDomain` in `PriorsAndMetrics.lean`.

---

### 6. Omitted Square and Outer Square Root in the $\mathrm{cRMS}$ Formula

* **Source location**: `sections/4experiments.tex`, L195–199 (`arXiv:2509.25269v1`).
* **Source phrasing**: Defines
  $$\mathrm{cRMS}(\hat{x}, x) = \frac{\sum_{h,w} |x[h,w] - \mathrm{cRMS}_{\mathrm{corr}} \cdot
  \hat{x}[h,w]|}{\sum_{h,w} |x[h,w]|^2}, \qquad
  \mathrm{cRMS}_{\mathrm{corr}} = \frac{\sum_{h,w} x[h,w]\overline{\hat{x}[h,w]}}{\sum_{h,w}
  |\hat{x}[h,w]|^2},$$
  citing the metric $E_o$ of Maiden & Rodenburg (2009).
* **Note**: Compared with Maiden & Rodenburg's $E_o(\hat{x}, x) =
  \sqrt{\frac{\sum_{h,w} |x[h,w] - \gamma \hat{x}[h,w]|^2}{\sum_{h,w} |x[h,w]|^2}}$, L195–199 omits
  both the square on each numerator term and the outer square root. Without them, the literal
  expression mixes $\ell^1$ errors in the numerator with $\ell^2$ energy in the denominator: it
  scales as $|\alpha|^{-1}$ under common rescaling $(\hat{x}, x) \mapsto (\alpha\hat{x}, \alpha x)$
  ($\alpha > 0$) instead of being scale-invariant, and can exceed $1$ even for the optimal
  $\gamma = \mathrm{cRMS}_{\mathrm{corr}}$. With the square and square root restored, $\mathrm{cRMS}$
  is invariant under independent nonzero complex scalings of $\hat{x}$ and $x$ (including global
  phase factors) and lies in $[0, 1]$, matching the metric properties used in the experimental
  tables.
* **Compiling Lean witness**: `Papers.arxiv_2509_25269.cRMS_paper_erratum_witness` in
  `PriorsAndMetrics.lean` exhibits nonzero $2 \times 2$ complex images $\hat{x}, x$ for which
  `cRMSPaperLit ((2 : ℂ) • xHat) ((2 : ℂ) • x) ≠ cRMSPaperLit xHat x` and
  `1 < cRMSPaperLit ((1 / 4 : ℂ) • xHat) ((1 / 4 : ℂ) • x)`.
* **Amended formalization**: `cRMS`, `cRMS_nonneg`, `cRMS_le_one`, `cRMS_eq_zero_iff`, and
  `cRMS_smul` in `PriorsAndMetrics.lean`.

---

### 7. Omitted Outer Square Root in the VP-SDE Noise Standard Deviation $\sigma(t)$

* **Source location**: `sections/3recmethods.tex`, L76 (`arXiv:2509.25269v1`).
* **Source phrasing**: Line 76 states that for the diffused variational density
  $q_t = \mathcal{N}(\alpha(t)\mu, (\alpha(t)^2 \sigma^2 + \sigma(t)^2)I)$, *"the functions
  $\sigma(t), \alpha(t)$ are defined as $\sigma(t) = 1 - \exp(-\int_0^t \beta(s)\,\mathrm{d}s)$ and
  $\alpha(t) = \sqrt{1 - \sigma(t)^2}$ (for VP-SDE)"*.
* **Note**: Under the forward VP-SDE $\mathrm{d}x_t = -\frac{1}{2}\beta(t)x_t\,\mathrm{d}t +
  \sqrt{\beta(t)}\,\mathrm{d}W_t$, the quantity $1 - \exp(-\int_0^t \beta(s)\,\mathrm{d}s)$ is the
  conditional *variance* $\sigma(t)^2$, whereas the standard deviation is
  $\sigma(t) = \sqrt{1 - \exp(-\int_0^t \beta(s)\,\mathrm{d}s)}$. Omitting the square root in
  $\sigma(t)$ squares the noise variance inside $q_t$ to $(1 - e^{-\int_0^t \beta})^2$ and yields
  $\alpha(t) = \sqrt{1 - (1 - e^{-\int_0^t \beta})^2}$ instead of the Ornstein–Uhlenbeck signal
  factor $\exp(-\frac{1}{2}\int_0^t \beta(s)\,\mathrm{d}s)$.
* **Compiling Lean witness**: `Papers.arxiv_2509_25269.vpSigma_missing_sqrt_erratum_witness` in
  `AlgorithmsAndSDE.lean` proves for constant $\beta \equiv 1$ at $t = 1$ that
  `vpSigmaLit β 1 ^ 2 ≠ 1 - Real.exp (-1)` and `vpAlphaLit β 1 ≠ Real.exp (-1 / 2)`, whereas the
  repaired schedule satisfies `vpSigma β 1 ^ 2 = 1 - Real.exp (-1)` and
  `vpAlpha β 1 = Real.exp (-1 / 2)`.
* **Amended formalization**: `vpSigma`, `vpAlpha`, `vpSigma_sq_eq`,
  `vpAlpha_sq_add_vpSigma_sq`, and `vpAlpha_eq_exp` in `AlgorithmsAndSDE.lean`.

---

### 8. Improperness of Bare Compactly Supported Log-Concave Priors Under Gaussian Variational Families

* **Source location**: `sections/3_01_cvg_analysis.tex`, L86–108 (Lemma 3.6, Lemma 3.7, and
  Lemma 3.8, `arXiv:2509.25269v1`).
* **Source phrasing**: Lemma 3.6 claims $\mathcal{F}_2$ and $\mathcal{F}_3$ are convex for log-concave
  priors $\hat{p}_\theta$ and $p$; Lemma 3.7 states that the log-barrier position prior $p(\mathbf{r})
  = \exp(-\lambda_{\mathrm{pos}} B(T(\mathbf{r})))$ (supported strictly inside the bounded box
  `posBox`) is log-concave; and Lemma 3.8 concludes Beck-type stationarity under Assumption 3.4
  whenever $\hat{p}_\theta$ and $p$ are log-concave.
* **Note**: A log-concave prior density $p(\mathbf{r})$ that vanishes outside a bounded domain
  (in particular Lemma 3.7's unclipped log-barrier density `posPriorDensityVec`) assigns $-\log p(\mathbf{r})
  = +\infty$ on an open half-space of positive measure under every non-degenerate Gaussian variational
  distribution $q_\rho = \mathcal{N}(\mu_\rho, \mathrm{diag}(\sigma_\rho^2))$ ($\sigma_\rho > 0$).
  Consequently, $\mathcal{F}_3(\rho) = \mathbb{E}_{q_\rho}[-\log p] - \mathcal{H}(q_\rho) \equiv
  +\infty$ identically on $\{\sigma_\rho > 0\}$, violating properness in Assumption 3.4 and
  Gaussian integrability in Lemma 3.6 / Lemma 3.8. Assumption 3.4 holds either (i) directly on
  deterministic position estimates $\mathbf{r}$ (`ptycho_huberTV_logBarrier_beck_stationarity`) with
  log-barrier regularization or (ii) on Gaussian variational parameters $(\chi, \rho)$ when the
  log-concave priors are everywhere positive with integrable/quadratic-growth negative log-densities
  (`viGaussian_logConcave_beck_stationarity`).
* **Compiling Lean witness**: `Papers.arxiv_2509_25269.posLogBarrier_gaussian_lintegral_eq_top` in
  `VariationalRegularizers.lean` proves for all $H, W \in \mathbb{N}$, $l > 0$, $\lambda_{\mathrm{pos}}
  > 0$, $\mu \in \mathbb{R}^{1 \times 2}$, and $\sigma_0 > 0$ that the Lebesgue integral of
  $-\log p(\mathbf{r}) = \mathrm{posLogBarrierPrior}(r)$ under `posGaussianMeasure μ σ` equals
  `⊤`.
* **Amended formalization**: `imgVarErealReg`, `posVarErealReg`,
  `lowerSemicontinuous_and_convex_imgVarErealReg`, and `lowerSemicontinuous_and_convex_posVarErealReg`
  in `VariationalRegularizers.lean`, and `viGaussian_logConcave_beck_stationarity` and
  `ptycho_huberTV_logBarrier_beck_stationarity` in `Convergence.lean`.

## Source & Attribution

- **Title**: *Position-Blind Ptychography: Viability of image reconstruction via data-driven variational inference*
- **Author(s)**: Simon Welker, Lorenz Kuger, Tim Roith, Berthy Feng, Martin Burger, Timo Gerkmann, Henry Chapman
- **Copyright**: Copyright © 2026 Simon Welker, Lorenz Kuger, Tim Roith, Berthy Feng, Martin Burger, Timo Gerkmann, Henry Chapman (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2509.25269 (`arXiv:2509.25269v1`); arXiv eess.IV (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

Every formalized definition, construction, and theorem in `Papers.arxiv_2509_25269` and its
supporting shared modules compiles cleanly with zero `sorry`s strictly under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`), with zero external `megatheorem` axioms and zero
open-conjecture assumptions.

* **Formalized mathematical content (`main_arxiv.tex`: Sections 1–6 and Appendices A–B of `arXiv:2509.25269v1`)**:
  - Physical refractive-index transmission law, non-absorbing and passive attenuation bounds,
    weak-phase linearization error, compact convex scan domain, vacuum padding, cropping, 2D
    unitary DFT Fourier subpixel shift operator, 25% probe overlap on double-sized probes,
    unconditional periodicity, Parseval energy identity, global $C^\infty$ joint and slice real
    smoothness of the intensity forward operator, nearest-integer position rounding, and centered
    circular / block-phase-masked aperture probes (`sections/2background.tex`,
    `sections/4experiments.tex`).
  - General Bayesian posterior, VI–KL divergence / ELBO equivalence, mean-field product splitting,
    CAVI coordinate Gibbs optimality, real and proper complex Gaussian variational differential
    entropy formulas and strict concavity, Challis–Barber reparametrization convexity,
    Prékopa–Leindler marginal log-concavity, multivariate probability-flow ODE continuity /
    instantaneous change-of-variables identity (with 2D Gaussian witness), repaired VP-SDE schedule
    identity, unbiasedness of time-importance-sampled empirical ELBO estimators, exact 1D
    affine-score Ornstein–Uhlenbeck SDE ELBO gap identity, pointwise bound, sharpness at the true
    score, and expected ELBO inequality, blind RED-Diff objective and Gaussian-reparametrized /
    integration-by-parts detached gradient, Dirac EM and MAP reductions with joint free-energy
    descent, cosine learning-rate schedule, and blind variational Adam / RED-Diff outer and inner
    steps (`sections/3recmethods.tex`, `sections/3_01_cvg_analysis.tex`,
    `sections/4experiments.tex`, `sections/95appendix.tex`).
  - Canonical `VariationalAnalysis.huberLoss` Hilbert norm smoothing, complex isotropic Huber-TV
    prior with `(8 / α)`-Lipschitz gradient and log-concavity, repaired position log-barrier prior
    (properness, lower semicontinuity, epigraph convexity, compact sublevel sets, log-concavity,
    and box clipping), Gaussian / beamstop-masked / clamped Poisson measurement NLLs, guarded
    `aPSNR`, `aSSIM`, repaired scale/phase-invariant `cRMS`, `posCorrect`, and greedy circular
    shift registration (`sections/4experiments.tex`, `sections/5results.tex`).
  - Variational Bayes objective splitting, Tseng (2001, Thm. 4.1) stationarity under
    coordinatewise uniqueness, Beck (2015, Lem. 3.3) composite two-block alternating minimization
    stationarity for general positive quadratic-growth log-concave Gaussian variational priors as
    well as Huber-TV and log-barrier priors, a witness refuting Gaussian variational properness of
    compactly supported log-concave priors, and a joint non-degenerate $2 \times 2$ intended-domain
    witness (`sections/3_01_cvg_analysis.tex`).
- **Empirical / open aspects in the source paper**: Numerical training of the NCSN++ diffusion
  score model on synthetic AILD images, experimental evaluation tables, GPU timing benchmarks, loss
  landscape plots (`sections/4experiments.tex`–`6outlook.tex`), and open mathematical questions noted
  by the authors (high-probability injectivity in position-blind ptychography, analytic SDE ELBO
  gap bounds for general nonlinear neural score models, and global convergence for non-log-concave
  learned priors) are non-formalized experimental/open elements in the source manuscript itself;
  the SDE ELBO bound (`eq:bsdebound`) is proved completely for affine-score OU/Gaussian models.

## Module Overview

| File | Description | Source Sections |
|:--- |:--- |:--- |
| [Papers/arxiv_2509_25269.lean](Papers/arxiv_2509_25269/) | Root export module re-exporting all submodules | All |
| [ForwardModel.lean](Papers/arxiv_2509_25269/ForwardModel.lean) | Transmission law, Fourier shift operator, forward operator, joint/slice smoothness, periodicity, overlap, position rounding, aperture probes | Sec. 2 (`2background.tex`), Sec. 4.1 (`4experiments.tex`) |
| [PriorsAndMetrics.lean](Papers/arxiv_2509_25269/PriorsAndMetrics.lean) | Huber-TV prior, repaired log-barrier prior & clipping, Gaussian/beamstop/Poisson NLLs, `aPSNR`/`aSSIM`/repaired `cRMS`/`posCorrect`, greedy registration, compiled-source witnesses | Sec. 4 (`4experiments.tex`), Sec. 5 (`5results.tex`), Sec. 3.3 |
| [VariationalBayes.lean](Papers/arxiv_2509_25269/VariationalBayes.lean) | Bayesian VI, mean-field CAVI, real & proper complex Gaussian entropy (with compiled-source witnesses), Challis–Barber convexity, Prékopa–Leindler marginalization | Sec. 3 (`3recmethods.tex`), Sec. 3.3 (`3_01_cvg_analysis.tex`), Sec. 4.2 |
| [AlgorithmsAndSDE.lean](Papers/arxiv_2509_25269/AlgorithmsAndSDE.lean) | VP-SDE schedule & witness, multivariate probability-flow ODE, SDE ELBO & IS, OU ELBO bound, RED-Diff detached gradient, EM/MAP, cosine schedule, blind Adam & RED-Diff updates | Sec. 3 (`3recmethods.tex`), Sec. 4.2 (`4experiments.tex`), App. B (`95appendix.tex`) |
| [VariationalRegularizers.lean](Papers/arxiv_2509_25269/VariationalRegularizers.lean) | Hilbert carriers, proper convex LSC extended-real Huber-TV, log-barrier, and general Gaussian variational regularizers (`imgVarErealReg`, `posVarErealReg`), plus compact-support counterexample | Sec. 3.3 (`3_01_cvg_analysis.tex`), Sec. 4.2 (`4experiments.tex`) |
| [Convergence.lean](Papers/arxiv_2509_25269/Convergence.lean) | Objective splitting, Tseng (2001) & Beck (2015) cluster-point stationarity (`viGaussian_logConcave_beck_stationarity` & concrete specializations), intended-domain joint witness | Sec. 3.3 (`3_01_cvg_analysis.tex`) |

## Shared Reusable Foundations

This formalization imports canonical shared carriers and general theorems from `Mathlib`,
`TauCeti`, and `PaperLib`, including:
* `PaperLib.Optimization.AlternatingMinimization.Basic` — `Optimization.IsTwoBlockAltMinSeq`
  and Tseng (2001) cluster-point stationarity under coordinatewise uniqueness.
* `PaperLib.Optimization.AlternatingMinimization.Composite` —
  `Optimization.IsCompositeTwoBlockAltMinSeq` and Beck (2015, Lem. 3.3) cluster-point
  subdifferential stationarity.
* `PaperLib.Optimization.VariationalAnalysis.InfimalConvolution` — `VariationalAnalysis.huberLoss`.
* `PaperLib.Analysis.Fourier.CircularConvolution2D`, `PaperLib.Analysis.Optimization.Smoothness`,
  `PaperLib.Analysis.Variational.MoreauDecomposition`,
  `PaperLib.Optimization.FirstOrder.Adam`, `PaperLib.InformationTheory.Entropy.Differential`,
  `PaperLib.InformationTheory.KullbackLeibler.{Gaussian,MultivariateGaussian}`.
* `TauCeti.Analysis.Complex.Euclidean.Space`, `TauCeti.Analysis.Convex.{EffectiveDomain,LogConcave}`,
  `TauCeti.InformationTheory.KullbackLeibler.{ChainRule,Tilted}`,
  `TauCeti.MeasureTheory.Integral.PrekopaLeindler`,
  `TauCeti.Probability.Distributions.Gaussian.{Affine,Moments,ProperComplex.Basic,ProperComplex.PDF}`.
