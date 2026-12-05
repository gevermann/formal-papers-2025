# Sharpness-Aware Minimization with Z-Score Gradient Filtering

Lean 4 formalization of the mathematical definitions, operator properties, and stochastic convergence analysis in Vincent-Daniel Yun, *Sharpness-Aware Minimization with Z-Score Gradient Filtering* (`arXiv:2505.02369v1`).

## Formalization Notes

The notes below record a mathematical statement discrepancy identified in Vincent-Daniel Yun, *Sharpness-Aware Minimization with Z-Score Gradient Filtering* (`arXiv:2505.02369v1`), together with the corresponding counterexample and amended theorems formalized in Lean 4.

### 1. Uncoupled Ascent Radius in the One-Step Descent Bound (Lemma 3, Theorem 4, and Corollary 5)

- **Source location**: `contents/4-theoretical-analysis.tex:38-81` (Lemma 3, Theorem 4, and Corollary 5) and `contents/appendix/a-convergence.tex:147-419`.
- **Note**: Lemma 3 assumes $\beta$-smoothness of $L$, step size $\eta \le \frac{1}{4\beta}$, and ascent radius $\beta^2 r^2 \le \frac{1}{4}$, and states that the ZSharp-SAM updates $w_{t+1/2} = w_t + r \nabla L_t(w_t)_\Omega$ and $w_{t+1} = w_{t+1/2} - \eta \nabla L_t(w_{t+1/2})$ satisfy
  $$\mathbb{E}[L(w_{t+1})] \le \mathbb{E}[L(w_t)] - \frac{\eta}{4}\mathbb{E}\big[\|\nabla L(w_t)\|^2\big] + \frac{2\eta\beta^2 r^2}{b}\sigma_\Omega^2 + \frac{\eta^2\beta}{b}\sigma_\Omega^2.$$
  In the proof (`contents/appendix/a-convergence.tex:170-174`), applying $\beta$-smoothness at the descent step $w_{t+1} = w_{t+1/2} - \eta \nabla L_t(w_{t+1/2})$ yields $L(w_{t+1/2})$ rather than $L(w_t)$, omitting the ascent-step loss increase
  $$L(w_{t+1/2}) - L(w_t) \le r\langle \nabla L(w_t), \nabla L_t(w_t)_\Omega \rangle + \frac{\beta r^2}{2}\|\nabla L_t(w_t)_\Omega\|^2.$$
  Without coupling $r$ to $\eta$, $\beta^2 r^2 \le \frac{1}{4}$ alone allows $r = \frac{1}{2\beta}$ while $\eta = \frac{1}{4\beta}$, in which case the ascent increase outweighs the descent decrease. This gap is inherited by Theorem 4 and also causes Corollary 5 to fail under the paper's uncoupled diminishing step-size conditions when $r_t$ decays slower than $\eta_t$: for example, choosing $\eta_t = \frac{1}{4(t+1)}$ and $r_t = \frac{1}{4\sqrt{t+1}}$ on the $1$-smooth quadratic $L(w) = \frac{1}{2}\|w\|^2$ satisfies $\eta_t \le \frac{1}{4\beta}$, $\beta^2 r_t^2 \le \frac{1}{4}$, $\sum_{t=0}^\infty \eta_t = \infty$, $\sum_{t=0}^\infty \eta_t^2 < \infty$, and $\sum_{t=0}^\infty \eta_t r_t^2 < \infty$, yet causes the iterates (and hence $\|\nabla L(w_t)\|^2$) to diverge to $\infty$.
- **Counterexample (`Papers/arxiv_2505_02369/Errata.lean`)**:
  - `errata_lemma3_counterexample` and `errata_lemma3_loss_strictly_increases` take $L(w) = \frac{1}{2}\|w\|^2$ on $\mathbb{R}^1$ ($\beta = 1$), deterministic gradients ($\sigma_\Omega = 0$, $b = 1$), $w_0 = e_0 \ne 0$, $\eta = \frac{1}{4} \le \frac{1}{4\beta}$, and $r = \frac{1}{2}$ ($\beta^2 r^2 = \frac{1}{4} \le \frac{1}{4}$).
  - Then $w_{1/2} = \frac{3}{2} w_0$, $w_1 = (1 - \eta)(1 + r) w_0 = \frac{9}{8} w_0$, and
    $$L(w_1) = \frac{81}{128} > \frac{1}{2} = L(w_0) > \frac{7}{16} = L(w_0) - \frac{\eta}{4}\|\nabla L(w_0)\|^2.$$
- **Resolution in Lean (`OneStepAnalysis.lean`, `Convergence.lean`)**:
  - `expected_loss_oneStep_exact` proves the exact uncoupled inequality retaining the ascent-step residual $+ r(1 + \frac{\beta r}{2})\mathbb{E}[\|\nabla L(w_t)\|^2] + \frac{\beta r^2}{2b}\sigma_\Omega^2$.
  - `expected_loss_oneStep_descent`, `expected_loss_oneStep_descent_simplified`, `zSharp_layered_oneStep_descent`, `ergodic_grad_norm_sq_bound` (Theorem 4), `summable_step_mul_expected_grad_norm_sq`, and `liminf_expected_grad_norm_sq_eq_zero` (Corollary 5) incorporate the standard coupled ascent-radius hypothesis $r_t \le \eta_t / 16$ (which implies $\beta^2 r_t^2 \le 1/4$ whenever $4\eta_t\beta \le 1$), absorbing the ascent-step increase into $-\frac{\eta_t}{8}\mathbb{E}[\|\nabla L(w_t)\|^2]$.

## Source & Attribution

- **Title**: *Sharpness-Aware Minimization with Z-Score Gradient Filtering*
- **Author(s)**: Vincent-Daniel Yun
- **Copyright**: Dedicated to the public domain under CC0 1.0 Universal (CC0 1.0) Public Domain Dedication.
- **Source**: https://arxiv.org/abs/2505.02369 (`arXiv:2505.02369v1`); arXiv cs.LG (2026)
- **Source Paper License**: CC0 1.0 Universal (CC0 1.0) Public Domain Dedication (https://creativecommons.org/publicdomain/zero/1.0/, legal code: https://creativecommons.org/publicdomain/zero/1.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 4(b) of CC0 1.0; see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Formalized mathematical scope**: All mathematical definitions, lemmas, theorems, and corollaries in Sections 2–3 (`contents/3-methodology.tex`, `contents/4-theoretical-analysis.tex`) and Appendix C (`contents/appendix/a-convergence.tex`) are formalized on canonical `Mathlib`, `TauCeti`, and `PaperLib` carriers under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`). Empirical CIFAR-10, CIFAR-100, and Tiny-ImageNet benchmark tables in Section 4 (`contents/5-results.tex`) and Appendix D (`contents/appendix/a-results.tex`) contain no mathematical theorems and are outside the formalization scope.
- **Formalization note on ascent-radius coupling**: The uncoupled step-size condition $\beta^2 r^2 \le 1/4$ stated in Lemma 3 (`contents/4-theoretical-analysis.tex:38-52`), Theorem 4 (`contents/4-theoretical-analysis.tex:54-68`), and Corollary 5 (`contents/4-theoretical-analysis.tex:70-81`) does not by itself bound the ascent-step loss increase $L(w_{t+1/2}) - L(w_t)$; `Errata.lean` provides an explicit $1$-smooth quadratic counterexample, and `OneStepAnalysis.lean` / `Convergence.lean` formalize both the exact uncoupled inequality and the repaired convergence bounds under the coupled ascent-radius condition $r_t \le \eta_t / 16$ (see `## Formalization Notes`).

## Module Map

- [`Papers/arxiv_2505_02369.lean`](Papers/arxiv_2505_02369/): top-level umbrella importing all four modules.
- [`Papers/arxiv_2505_02369/ZScoreFilter.lean`](Papers/arxiv_2505_02369/ZScoreFilter.lean): $L$-layer Euclidean parameter space `LayeredEuclidean L d`, layer-wise Z-score normalization `layerZScore` / `zScoreNorm`, empirical quantile threshold `absZScoreQuantile`, binary percentile mask `zScoreMask`, filtered gradient `zScoreFilter`, normalized SAM/ZSharp ascent steps `samAscentStep` / `zSharpAscentStep`, norm contraction (`norm_zScoreFilter_le`), inner-product identity (`inner_self_zScoreFilter_eq_norm_sq`), and limiting recovery of standard SAM (`zSharpAscentStep_eq_samAscentStep_of_lt_abs`).
- [`Papers/arxiv_2505_02369/OneStepAnalysis.lean`](Papers/arxiv_2505_02369/OneStepAnalysis.lean): $\beta$-smoothness gradient inner-product lower bound (`inner_grad_sub_ge_neg_mul_norm_sq`, Lemma 1), expected ascent inner-product lower bound (`expected_inner_grad_ascent_ge`, Lemma 2), exact uncoupled one-step expected objective inequality (`expected_loss_oneStep_exact`), and coupled-stepsize one-step descent bounds (`expected_loss_oneStep_descent`, `expected_loss_oneStep_descent_simplified`, `zSharp_layered_oneStep_descent`, Lemma 3).
- [`Papers/arxiv_2505_02369/Convergence.lean`](Papers/arxiv_2505_02369/Convergence.lean): ergodic stationary-point bound (`ergodic_grad_norm_sq_bound`, Theorem 4), diminishing-stepsize weighted summability (`summable_step_mul_expected_grad_norm_sq`) and $\liminf_{t \to \infty} \mathbb{E}[\|\nabla L(w_t)\|^2] = 0$ (`liminf_expected_grad_norm_sq_eq_zero`, Corollary 5), layered ZSharp specializations, and a concrete two-layer joint-satisfiability witness (`exists_nontrivial_zSharp_layered_witness`).
- [`Papers/arxiv_2505_02369/Errata.lean`](Papers/arxiv_2505_02369/Errata.lean): concrete $1$-smooth quadratic counterexample (`errata_lemma3_counterexample`, `errata_lemma3_loss_strictly_increases`) illustrating the ascent-radius coupling requirement in Lemma 3, Theorem 4, and Corollary 5.
