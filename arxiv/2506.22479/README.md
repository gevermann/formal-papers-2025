# Formalization of *Hindsight-Guided Momentum (HGM) Optimizer: An Approach to Adaptive Learning Rates*

Lean 4 formalization under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) of the mathematical definitions, trajectory invariants, Adam equivalence, path squared-displacement bounds, and online convex regret bounds in Krisanu Sarkar, *"Hindsight-Guided Momentum (HGM) Optimizer: An Approach to Adaptive Learning Rates"* (`arXiv:2506.22479v1`, compiled source `main.tex`). All declarations live inside `namespace Papers.arxiv_2506_22479`.

## Formalization Notes

All references below are anchored to the compiled LaTeX source `main.tex` of Krisanu Sarkar, *"Hindsight-Guided Momentum (HGM) Optimizer: An Approach to Adaptive Learning Rates"* (`arXiv:2506.22479v1`), and to declarations in `namespace Papers.arxiv_2506_22479`.

### 1. Homogeneity Discrepancy in Lemma A.3 (`main.tex`, lines 373–449)

- **Compiled statement**: For $|g_{t,i}| \le G_\infty$, Appendix A Lemma A.3 states
  $$\sum_{t=1}^T \frac{|g_{t,i}|}{\sqrt{t}} \le 2 G_\infty \|\mathbf{g}_{1:T,i}\|_2.$$
- **Note**: The left-hand side is positively homogeneous of degree $1$ in the gradient sequence, whereas the right-hand side is homogeneous of degree $2$ in $(G_\infty, \mathbf{g}_{1:T,i})$ (in the proof, line 438 compares $g_{T,i}^2 / (2\|\mathbf{g}_{1:T,i}\|_2)$ against $|g_{T,i}| / \sqrt{T}$ without dimensional match). For $T = 1$, $d = 1$, and a smooth convex linear objective $f_1(x) = \frac{1}{4} x_0$ with $G = G_\infty = \frac{1}{4}$, the left-hand side equals $\frac{1}{4}$ while the right-hand side equals $\frac{1}{8}$.
- **Formalization**:
  - Counterexample: `exists_counterexample_lemma_weighted_abs_grad` in `MomentBounds.lean`.
  - Amended bounds: Kingma–Ba squared-gradient bound `sum_coord_sq_div_sqrt_le_two_mul_norm` ($\sum_{t=1}^T g_{t,i}^2 / \sqrt{t} \le 2 G_\infty \|\mathbf{g}_{1:T,i}\|_2$), data-dependent Cauchy–Schwarz bound `sum_coord_abs_div_sqrt_le_sqrt_one_add_log_mul_norm` ($\le \sqrt{1 + \log T}\,\|\mathbf{g}_{1:T,i}\|_2$), and worst-case bound `sum_coord_abs_div_sqrt_le_two_mul_sqrt_mul` ($\le 2\sqrt{T}\,G_\infty$).

### 2. Homogeneity Discrepancy in Lemma A.4 (`main.tex`, lines 450–562)

- **Compiled statement**: For $\gamma = \beta_1^2 / \beta_2 < 1$ and bounded gradients, Appendix A Lemma A.4 states
  $$\sum_{t=1}^T \frac{\hat{m}_{t,i}^2}{\sqrt{t \hat{v}_{t,i}}} \le \frac{2 G_\infty}{(1 - \gamma)(1 - \beta_2)^{1/2}} \|\mathbf{g}_{1:T,i}\|_2.$$
- **Note**: Because the final step on lines 540–558 invokes Lemma A.3, the right-hand side again scales quadratically with the gradient norm while the left-hand side scales linearly. At $T = 1$, $\beta_1 = \frac{1}{4}$, $\beta_2 = \frac{1}{2}$, and $f_1(x) = \frac{1}{10} x_0$ ($G = G_\infty = \frac{1}{10}$), the left-hand side equals $\frac{1}{10}$ whereas the right-hand side equals $\frac{1}{50} / (\frac{7}{8}\sqrt{1/2}) \approx 0.0323 < \frac{1}{10}$.
- **Formalization**:
  - Counterexample: `exists_counterexample_lemma_normalized_firstMoment` in `MomentBounds.lean`.
  - Amended bounds: `sum_emaFirstMomentHat_sq_div_sqrt_le_coordGradHistory`, `sum_emaFirstMomentHat_sq_div_sqrt_le_sqrt_horizon` (constant $\beta_1$), and `sum_emaDecayingFirstMomentHat_sq_div_sqrt_le_coordGradHistory`, `sum_emaDecayingFirstMomentHat_sq_div_sqrt_le_sqrt_horizon` (decaying $\beta_{1,t} = \beta_1 \lambda^{t-1}$).

### 3. Sign of $\gamma$ and Harmonic Series Remark in Theorem A.5 (`main.tex`, lines 563–670)

- **Compiled statement**: In Appendix A Theorem A.5, line 586 sets $M = \exp(|\gamma|)$ for $|s_t| \le 1$, line 648 substitutes $M^2$, and line 654 prints $\exp(2\gamma)$ in the boxed display. Line 665 remarks that for $h(t) = 1/t$, $\sum_{t=1}^T t h(t)^2 = H_T$ converges to a finite constant as $T \to \infty$.
- **Note**: When $\gamma < 0$, $\exp(\gamma s_t)$ is bounded above by $\exp(|\gamma|)$ rather than $\exp(\gamma)$. In addition, $\sum_{t=1}^T t (1/t)^2 = \sum_{t=1}^T 1/t = H_T$ is the $T$-th harmonic number, which grows as $\Theta(\log T)$ rather than converging to a finite limit.
- **Formalization**:
  - Disproofs: `exists_counterexample_path_bound_neg_gamma` (smooth convex bounded-gradient counterexample on `EuclideanSpace ℝ (Fin 2)` with `γ = -2 < 0`), `tendsto_harmonic_schedule_sum_atTop`, and `not_converges_harmonic_schedule_sum` in `PathBound.lean`.
  - Amended bounds: `sum_norm_sq_hgmScheduledRollout_init_le` and `sum_norm_sq_hgmScheduledRollout_init_le_tight` in `PathBound.lean` use `Real.exp (2 * |cfg.gamma|)` for arbitrary `cfg.gamma : ℝ`, while `sum_norm_sq_hgmScheduledRollout_init_le_of_gamma_nonneg` specializes to `Real.exp (2 * cfg.gamma)` when `0 ≤ cfg.gamma`.
  - `sum_norm_sq_hgmScheduledRollout_inv_le_harmonic` and `sum_norm_sq_hgmScheduledRollout_inv_le` establish the exact harmonic-sum bound and the `1 + Real.log T` upper bound for $h(t) = 1/t$.

### 4. Scaling, Missing $\alpha$ Factor, and Step-Size Monotonicity in Theorem 5.1 / Theorem A.6 (`main.tex`, lines 181–193 and 671–773)

- **Compiled statement**: Theorem 5.1 and Appendix A Theorem A.6 state
  $$R(T) \le M \sum_{i=1}^d \left[ \frac{D^2 \sqrt{T}}{2\alpha(1 - \beta_1)}\sqrt{v_{T,i}} + \frac{(1 + \beta_1) G_\infty}{(1 - \beta_1)\sqrt{1 - \beta_2}(1 - \gamma)^2} \|\mathbf{g}_{1:T,i}\|_2 + \frac{D_\infty^2 G_\infty}{2\alpha(1 - \beta_1)(1 - \lambda)^2\sqrt{1 - \beta_2}} \right]$$
  under $\|\boldsymbol{\theta}_m - \boldsymbol{\theta}_n\|_2 \le D$, $\|\boldsymbol{\theta}_m - \boldsymbol{\theta}_n\|_\infty \le D_\infty$ for $m, n \in \{1, \dots, T\}$.
- **Note**:
  1. The second term omits the learning-rate factor $\alpha$ (which multiplies $\frac{\alpha_t}{2} \frac{\hat{m}_{t,i}^2}{\hat{v}_{t,i}}$ on line 726) and inherits the degree-2 scaling $G_\infty \|\mathbf{g}_{1:T,i}\|_2$ from Lemmas A.3–A.4.
  2. Bounding $\|\boldsymbol{\theta}_m - \boldsymbol{\theta}_n\|$ only over $m, n \in \{1, \dots, T\}$ does not constrain $\|\boldsymbol{\theta}_t - \boldsymbol{\theta}^*\|$ when the comparator $\boldsymbol{\theta}^*$ lies outside $\{\boldsymbol{\theta}_1, \dots, \boldsymbol{\theta}_T\}$.
  3. Telescoping $\sum_{t=1}^T \frac{1}{2\eta_t} [(\theta_{t,i} - \theta^*_i)^2 - (\theta_{t+1,i} - \theta^*_i)^2]$ requires nondecreasing modulated inverse step-size weights rather than merely bounding $1/\eta_t$ pointwise.
  For $T = 1$, $d = 1$, $\alpha = 1000$, $\beta_1 = 0$, $\beta_2 = \frac{1}{2}$, $\gamma_{\mathrm{hgm}} = 0$, $\lambda = \frac{1}{2}$, $D = D_\infty = 1$, $G = G_\infty = \frac{1}{1000}$, and $f_1(x) = \frac{1}{1000} x_0$ from $\theta_0 = (1)$ against $\theta^* = (0)$ (which minimizes $f_1$ on $[0, 1]$, with $\theta_0, \theta_1 \in [0, 1]$), we have $R(1) = \frac{1}{1000}$ whereas the printed upper bound is strictly smaller than $R(1)$ under both $M = \exp(|\gamma_{\mathrm{hgm}}|)$ (Theorem A.6, line 683) and $M = \exp(|\lambda|)$ (Theorem 5.1, line 192).
- **Formalization**:
  - Counterexamples & sharpness: `exists_counterexample_regret_bound` in `RegretBound.lean` and `exists_not_mono_hgmInvStepWeight` in `RegretWitnesses.lean`.
  - Amended bounds & non-vacuity: `hgmDecaying_regret_le_of_mono` (data-dependent $\sqrt{1 + \log T}\,\|\mathbf{g}_{1:T,i}\|_2$ bound) and `hgmDecaying_regret_le_sqrt_horizon` (worst-case $O(\sqrt{T})$ regret bound), Corollary 5.2 in `hgmDecaying_avgRegret_le_div_sqrt` and `hgmDecaying_avgRegret_eventually_lt` (`RegretBound.lean`), and the unconditional non-degenerate joint-hypothesis non-vacuity witness `hgmDecaying_regret_fin2_nonvacuous` (`RegretWitnesses.lean`).

### 5. Decay-Ratio Condition Typo in Section 5 and Theorem A.6 (`main.tex`, lines 176 and 681)

- **Compiled statement**: Lines 176 and 681 define $\gamma = \frac{\sqrt{1 - \beta_1^2}}{\sqrt{1 - \beta_2}} < 1$.
- **Note**: For $\beta_1, \beta_2 \in [0, 1)$, $\sqrt{1 - \beta_1^2} / \sqrt{1 - \beta_2} < 1$ is equivalent to $\beta_2 < \beta_1^2$, i.e., $1 < \beta_1^2 / \beta_2$, which is the reverse of the moment decay-ratio hypothesis $\gamma = \beta_1^2 / \beta_2 < 1$ used in Lemma A.4 (line 452) and Theorem A.5 (line 625).
- **Formalization**:
  - Counterexample witness: `exists_counterexample_moment_ratio_cond` in `RegretBound.lean` exhibits $(\beta_1, \beta_2) = (\frac{1}{2}, \frac{1}{8})$ satisfying $\sqrt{1 - \beta_1^2}/\sqrt{1 - \beta_2} < 1$ while $1 < \beta_1^2 / \beta_2$.
  - All repaired moment, path, and regret bounds use `cfg.beta1 ^ 2 / cfg.beta2 < 1` with `0 < cfg.beta2`.

## Source & Attribution

- **Title**: *Hindsight-Guided Momentum (HGM) Optimizer: An Approach to Adaptive Learning Rates*
- **Author(s)**: Krisanu Sarkar (Indian Institute of Technology Bombay)
- **Copyright**: Copyright © 2025 Krisanu Sarkar (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2506.22479 (`arXiv:2506.22479v1`); arXiv math.OC (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope and Formalization Notes

- **Carriers and foundations**: Every definition, lemma, theorem, corollary, non-vacuity witness, and counterexample is proved under standard Lean axioms on canonical `Mathlib` (`EuclideanSpace ℝ (Fin d)`, `ConvexOn`, `HasGradientAt`), `TauCeti` (`TauCeti.Analysis.Convex.Differentiability`), and `PaperLib.Optimization.FirstOrder` (`Adam`, `AdaptiveStepsize`) carriers.
- **Documented statement discrepancies (`## Formalization Notes`)**:
  1. Appendix A, Lemma A.3 (`main.tex`, lines 373–449) prints an inhomogeneous bound `∑ |g_{t,i}| / √t ≤ 2 G_∞ ‖g_{1:T,i}‖_2` (degree 1 vs. degree 2 in `(G_∞, g)`). Both a compiling counterexample (`exists_counterexample_lemma_weighted_abs_grad`) and the homogeneous squared and linear variants (`sum_coord_sq_div_sqrt_le_two_mul_norm`, `sum_coord_abs_div_sqrt_le_sqrt_one_add_log_mul_norm`, `sum_coord_abs_div_sqrt_le_two_mul_sqrt_mul`) are formalized.
  2. Appendix A, Lemma A.4 (`main.tex`, lines 450–562) inherits the same scaling mismatch from Lemma A.3 (`exists_counterexample_lemma_normalized_firstMoment`). Amended bounds are proved for both constant and geometrically decaying first-moment schedules (`sum_emaFirstMomentHat_sq_div_sqrt_le_*`, `sum_emaDecayingFirstMomentHat_sq_div_sqrt_le_*`).
  3. Appendix A, Theorem A.5 (`main.tex`, lines 563–670) writes `exp(2 γ)` instead of `M^2 = exp(2 |γ|)` in the boxed formula (line 654) and remarks on line 665 that `∑_{t=1}^T t h(t)^2` converges to a finite constant for `h(t) = 1 / t` whereas it equals the harmonic number `H_T = ∑_{t=1}^T 1 / t ≤ 1 + log T` and diverges to `+∞`. Both compiling disproofs (`exists_counterexample_path_bound_neg_gamma`, `tendsto_harmonic_schedule_sum_atTop`, `not_converges_harmonic_schedule_sum`) and the repaired `|γ|`, `γ ≥ 0`, and harmonic/`1 + log T` bounds are formalized.
  4. Section 5, Theorem 5.1 (`main.tex`, lines 181–193) and Appendix A, Theorem A.6 (`main.tex`, lines 671–773) omit the factor `α` in the second regret term, inherit the degree-2 scaling from Lemmas A.3–A.4, state diameter bounds only among `{θ_1, ..., θ_T}` rather than relative to `θ*`, and omit monotonicity of modulated inverse step-size weights (`exists_counterexample_regret_bound`, `exists_not_mono_hgmInvStepWeight`). Repaired data-dependent (`hgmDecaying_regret_le_of_mono`) and `O(√T)` (`hgmDecaying_regret_le_sqrt_horizon`) regret bounds, Corollary 5.2 (`hgmDecaying_avgRegret_le_div_sqrt`, `hgmDecaying_avgRegret_eventually_lt`), and an unconditional non-degenerate joint-hypothesis non-vacuity witness on `EuclideanSpace ℝ (Fin 2)` (`hgmDecaying_regret_fin2_nonvacuous`) are proved.
  5. Section 5 (line 176) and Appendix A Theorem A.6 (line 681) print `γ = √(1 - β₁^2) / √(1 - β₂) < 1` (which is equivalent to `β₂ < β₁^2`) in place of `β₁^2 / β₂ < 1` (`exists_counterexample_moment_ratio_cond`).
- **Empirical plots**: Experimental training/accuracy plots on neural network and dataset benchmarks (`Section 7` Figures 1–4 and `Appendix B` Figures 5–7, whose image assets are omitted from the arXiv TeX source archive) are empirical evaluations outside theorem-proving scope; the explicit benchmark functions (`rosenbrock` and `rastrigin`), hyperparameter settings, and directional step comparisons against Adam are formalized.

## Module Map

- [`Papers/arxiv_2506_22479.lean`](Papers/arxiv_2506_22479/): Umbrella module re-exporting all formalization submodules.
- [`Papers/arxiv_2506_22479/Defs.lean`](Papers/arxiv_2506_22479/Defs.lean): HGM hyperparameters (`HgmParams`), optimizer state (`HgmState`), stabilized cosine similarity (`hgmCosineSim`), smoothed hindsight signal (`hgmSmoothSignal`), exponential learning-rate modulation (`hgmEffectiveLr`), single-step transitions (`hgmStep`), rollouts (`hgmRollout`), closed-loop feedback (`hgmFeedback`), exact reduction to Adam at `γ = 0` and step `1`, directional boost/damping witnesses against Adam, and non-convex benchmark objectives (`rosenbrock`, `rastrigin`).
- [`Papers/arxiv_2506_22479/MomentBounds.lean`](Papers/arxiv_2506_22479/MomentBounds.lean): Convex tangent-hyperplane lower bound (Appendix A Lemma A.2, `convex_tangent_hyperplane_le`), online convex regret linearization (`onlineRegret`), coordinate gradient histories (`coordGradHistory`), squared and homogeneous linear weighted gradient bounds (Appendix A Lemma A.3), scalar EMA moment recurrences and Adam rollout bridges, single-step moment-ratio inequalities, cumulative normalized first-moment bounds for constant and decaying momentum schedules (Appendix A Lemma A.4), and counterexample witnesses.
- [`Papers/arxiv_2506_22479/PathBound.lean`](Papers/arxiv_2506_22479/PathBound.lean): Scheduled HGM dynamics (`hgmScheduledStep`, `hgmScheduledRollout`), hindsight and EMA moment bridges, per-step and cumulative path squared-displacement bounds (Appendix A Theorem A.5), `1 / √t` and `1 / t` schedule specializations, compiling disproofs of the negative-`γ` boxed formula and harmonic-convergence remark, and non-vacuity / sharpness witnesses.
- [`Papers/arxiv_2506_22479/RegretBound.lean`](Papers/arxiv_2506_22479/RegretBound.lean): Decaying-momentum, `1 / √t`-scheduled HGM dynamics (`hgmDecayingStep`, `hgmDecayingRollout`), single-step coordinate regret decomposition, repaired data-dependent and `O(√T)` online convex regret bounds (Section 5 Theorem 5.1 and Appendix A Theorem A.6), `O(1 / √T)` average-regret convergence (Section 5 Corollary 5.2), and discrepancy witnesses.
- [`Papers/arxiv_2506_22479/RegretWitnesses.lean`](Papers/arxiv_2506_22479/RegretWitnesses.lean): Unconditional non-degenerate joint-hypothesis non-vacuity witness on `EuclideanSpace ℝ (Fin 2)` for all four repaired regret and average-regret theorems (`hgmDecaying_regret_fin2_nonvacuous`), together with a sharpness witness showing `hgmInvStepWeight` is not automatically monotone under HGM (`exists_not_mono_hgmInvStepWeight`).
