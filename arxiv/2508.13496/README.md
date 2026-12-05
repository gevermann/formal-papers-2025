# Revisiting Randomized Smoothing: Nonsmooth Nonconvex Optimization Beyond Global Lipschitz Continuity

Lean 4 formalization of Jingfan Xia, Zhenwei Lin, and Qi Deng, *Revisiting Randomized Smoothing:
Nonsmooth Nonconvex Optimization Beyond Global Lipschitz Continuity* (`arXiv:2508.13496`,
`2025-09-09`), built under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`)
with zero `sorry`s and zero extra axioms. All formal declarations live inside
`namespace Papers.arxiv_2508_13496`.

During formalization, several literal statements in the preprint required small repairs to close
the full proofs (such as continuity of `φ`/`γ` in Examples 3–4, the subgradient-growth parameters
of `f_δ`, the `+ 1` denominator floor in Appendix D.1 Condition 1, centering of mini-batch variance
in `lem:variance`, step-size index alignment in `lem:sum_theta_b`, equality step sizes in `RS-NGF`
and `RS-NVRGF`, updating `x_t` on checkpoint steps and placing `Δ` in branch 1 of Algorithm 3 /
Theorem 3, and replacing an inapplicable inner-loop Bernstein step in Appendix D.5 with Markov
probability amplification over `O(log(1/p))` independent restarts). For Theorem 1 (`RS-GF`), while
an intermediate proof bound in Appendix D.3 fails when `d ≥ 4`, the formalization proves the
high-probability convergence and `Õ(d^{5/2} δ⁻¹ ε⁻⁴)` sample complexity verbatim for the literal
displayed step-size schedule in all dimensions `d ≥ 1` (as well as for the deterministic-radius
variant). Every literal discrepancy has a verified counterexample and a repaired theorem in the
Lean development; see [Formalization Notes](#formalization-notes) for details.

## Source & Attribution

- **Title**: *Revisiting Randomized Smoothing: Nonsmooth Nonconvex Optimization Beyond Global Lipschitz Continuity*
- **Author(s)**: Jingfan Xia, Zhenwei Lin, Qi Deng
- **Copyright**: Copyright © 2025 Jingfan Xia, Zhenwei Lin, Qi Deng (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2508.13496 (`arXiv:2508.13496`); arXiv math.OC (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) files are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Module Overview

| Module | Scope |
| :--- | :--- |
| [`Papers/arxiv_2508_13496.lean`](Papers/arxiv_2508_13496/) | Root export umbrella importing all 14 submodules |
| [`Defs.lean`](Papers/arxiv_2508_13496/Defs.lean) | Sec. 1.3–2 & App. B: `HasSubgradGrowth`, Lemma 1, Examples 1–5 (with Ex. 3–4 discontinuity counterexamples), `nonPolyGrowthFun`, Proposition 1, `(α, r)`-continuity |
| [`Smoothing.lean`](Papers/arxiv_2508_13496/Smoothing.lean) | Sec. 3.1–3.2 & App. C.4–C.7: `TauCeti.projClosedBall` bridge, Lemma 2 (`lem:final`), Proposition 2 (`prop:smoothness`), Lemma 3 (`lem:smoothness_descent`) |
| [`TechnicalLemmas.lean`](Papers/arxiv_2508_13496/TechnicalLemmas.lean) | Sec. 4 & App. D.1, D.2: `IsLevelBounded` sufficient conditions, Freedman (`lem:bernstein_lemma`), Huber (`lem:huber`), `SphereStreamSpace` |
| [`Estimators.lean`](Papers/arxiv_2508_13496/Estimators.lean) | Sec. 3.3 & App. C.8–C.9, D.2: `batchTwoPointEstimator`, `lem:unbias`, centered & uncentered `lem:variance`, sharp spherical concentration, `lem:bounded_estimator` |
| [`StormVariance.lean`](Papers/arxiv_2508_13496/StormVariance.lean) | App. D.2: `lem:sum_theta_b` STORM variance recursion and strictly positive step-index counterexample |
| [`ConvergenceRSGF.lean`](Papers/arxiv_2508_13496/ConvergenceRSGF.lean) | Sec. 4.1: `RS-GF` schedules (`rsgfIter`, `rsgfStepFactor`, `rsgfStepFactorLiteral`, `rsgfStepSize`, `rsgfStepSizeLiteral`) and literal-radius proof-step counterexample |
| [`ConvergenceRSGFProof.lean`](Papers/arxiv_2508_13496/ConvergenceRSGFProof.lean) | App. D.3: `rsgf_high_prob_convergence` and `rsgf_high_prob_convergence_literal` (`thm:result_sgd`, all `d ≥ 1`) |
| [`ConvergenceRSGFComplexity.lean`](Papers/arxiv_2508_13496/ConvergenceRSGFComplexity.lean) | Sec. 4.1 & App. D.3: `Õ(d^{5/2} δ⁻¹ ε⁻⁴)` sample complexity and `(δ, ε)`-Goldstein stationarity for both repaired and literal schedules |
| [`ConvergenceRSNGF.lean`](Papers/arxiv_2508_13496/ConvergenceRSNGF.lean) | Sec. 4.2 & App. D.4: `RS-NGF` algorithm, step-size counterexample, and martingale Freedman bounds |
| [`ConvergenceRSNGFComplexity.lean`](Papers/arxiv_2508_13496/ConvergenceRSNGFComplexity.lean) | Sec. 4.2 & App. D.4: Theorem 2 (`thm:result_nsgd`), sublevel batch bounds, and `Õ(d^{3/2} δ⁻¹ ε⁻⁴)` sample complexity |
| [`ConvergenceRSNVRGF.lean`](Papers/arxiv_2508_13496/ConvergenceRSNVRGF.lean) | Sec. 4.3: repaired `RS-NVRGF` algorithm, `rsnvrgfStoppedRunBatches`, step-factor properties, and filtration measurability |
| [`ConvergenceRSNVRGFCounterexamples.lean`](Papers/arxiv_2508_13496/ConvergenceRSNVRGFCounterexamples.lean) | Sec. 4.3 & App. D.5: `else`-branch freeze (`q = 1, 2`), step-size inequality, non-martingale difference, and literal step-factor counterexamples |
| [`ConvergenceRSNVRGFMSE.lean`](Papers/arxiv_2508_13496/ConvergenceRSNVRGFMSE.lean) | App. D.5: periodic STORM MSE (`rsnvrgf_mse_le`), L¹ error (`rsnvrgf_l1_error_le`), and telescoping drift integral bounds |
| [`ConvergenceRSNVRGFRates.lean`](Papers/arxiv_2508_13496/ConvergenceRSNVRGFRates.lean) | Sec. 4.3 & App. D.5: Theorem 3 expectation, single-run & `R`-run boosted `Õ(d^{3/2} δ⁻¹ ε⁻³)` complexity, and joint non-vacuity witness |
| [Formalization Notes](#formalization-notes) | Verified discrepancies, standard-Lean-axiom counterexamples, and repaired statements |

## Main Theorems and Correspondence

Every definition, example, lemma, proposition, algorithm, and theorem in
`main.tex` is formalized inside
`namespace Papers.arxiv_2508_13496`:

- **Section 1.3–2 & Appendix B (`Defs.lean`)**:
  - Clarke and Goldstein subdifferential bridges: `clarkeGradSet_eq_clarkeGradSubdiff`,
    `clarkeGradSubdiff_eq_convexHull_limiting_gradients`, `goldsteinSubdiff_eq_convexHull_biUnion`.
  - Subgradient growth condition & local Lipschitz continuity (`lem:lipschitz-1`):
    `HasSubgradGrowth`, `norm_sub_le_of_hasSubgradGrowth`, `lipschitzOnWith_closedBall_of_hasSubgradGrowth`.
  - Examples 1–5 and non-polynomial witness: `hasSubgradGrowth_of_lipschitzWith`,
    `hasSubgradGrowth_of_lipschitzWith_gradient`, `hasSubgradGrowth_of_generalizedSmooth`,
    `counterexample_ex3_discontinuous_phi`, `hasSubgradGrowth_of_radial_monotone` (`ex:non_decreasing`),
    `counterexample_ex4_discontinuous_gamma`, `HasSubgradGrowth.add` (`ex:add`),
    `nonPolyGrowthFun` (`hasSubgradGrowth_nonPolyGrowthFun`, `not_bdd_by_poly_nonPolyGrowthFun`).
  - Composition chain rule (`ex:composite`, Proposition 1): `HasSubgradGrowth.comp`.
  - Appendix B `(α, r)`-continuity converse (`sec:discussion_def`): `IsAlphaRadiusContinuous`,
    `alphaRadiusBeta`, `IsAlphaRadiusContinuous.norm_clarkeGradSubdiff_le`,
    `IsAlphaRadiusContinuous.alpha_sub_le_alphaRadiusBeta`, `monotoneOn_alphaRadiusBeta`.
- **Section 3.1–3.2 (`Smoothing.lean`)**:
  - `C¹` differentiability & Goldstein inclusion (`lem:final`):
    `contDiff_ballSmoothedFun_of_hasSubgradGrowth`, `gradient_ballSmoothedFun_eq_integral_gradient`,
    `gradient_ballSmoothedFun_mem_goldsteinSubdiff`,
    `isApproxGoldsteinStationary_of_norm_gradient_ballSmoothedFun_le`.
  - Smoothness & variation (`prop:smoothness`): `abs_ballSmoothedFun_sub_le_of_hasSubgradGrowth`,
    `norm_gradient_ballSmoothedFun_le`, `abs_ballSmoothedFun_sub_ballSmoothedFun_le`,
    `norm_gradient_ballSmoothedFun_sub_le` (for all `c ≥ 1`), together with
    `counterexample_prop2_part2_subgradGrowth` and repaired `hasSubgradGrowth_ballSmoothedFun`.
  - Descent lemma (`lem:smoothness_descent`): `ballSmoothedFun_le_descent`.
- **Section 3.3 & Appendices C.8–C.9 (`Estimators.lean`)**:
  - Unbiasedness (`lem:unbias`): `integral_twoPointEstimator_eq_gradient`,
    `integral_batchTwoPointEstimator_eq_gradient`.
  - Variance & sharp spherical concentration (`lem:variance`):
    `integral_norm_twoPointEstimator_sq_le_two`, `integral_norm_twoPointEstimator_sq_le_sigmaSq`,
    repaired centered mini-batch variance `integral_norm_batchTwoPointEstimator_sub_gradient_sq_le_two`,
    `integral_norm_batchTwoPointEstimator_sub_gradient_sq_le_sigmaSq`, spherical and chi tail bounds
    `measureReal_uniformSphereMeasure_abs_sub_integral_ge_le`,
    `measureReal_twoPointEstimator_norm_ge_le_sharp`,
    `measureReal_twoPointEstimator_norm_ge_le_sqrt_dim`, and uncentered counterexample
    `counterexample_lem_variance_uncentered_minibatch`.
  - Uniform estimator norm bound (`lem:bounded_estimator`): `norm_twoPointEstimator_le`,
    `norm_twoPointEstimator_le_three_delta`, `norm_batchTwoPointEstimator_le`.
- **Section 4 & Appendices D.1–D.2 (`TechnicalLemmas.lean`, `StormVariance.lean`)**:
  - Level-boundedness (`assu:level_set`, `subsec:discuss_assum`): `IsLevelBounded`,
    `counterexample_appendix_d1_cond1`, `isLevelBounded_ballSmoothedFun_of_ratio_tendsto`,
    `isLevelBounded_ballSmoothedFun_of_error_bound`.
  - Martingale Freedman (`lem:bernstein_lemma`), Huber (`lem:huber`), and i.i.d. sphere stream space:
    `martingaleDiff_freedman_bound`, `huber_inner_normalize_ge_all`, `SphereStreamSpace`,
    `sphereStreamMeasure`.
  - STORM variance recursion (`lem:sum_theta_b`): `counterexample_lem_sum_theta_b_step_index`,
    `variance_recursion_storm`, `variance_recursion_storm_adapted`,
    `variance_recursion_storm_of_mem`.
- **Section 4.1–4.3 Algorithms, Rates, and Non-Vacuity**:
  - `RS-GF` (`alg:sgd`, `thm:result_sgd`): `rsgfIter`, `rsgfStepFactor`, `rsgfStepFactorLiteral`,
    `rsgfStepSize`, `rsgfStepSizeLiteral`, `counterexample_rsgf_literal_radius_step`,
    `rsgf_high_prob_convergence`, `rsgf_high_prob_convergence_literal` (all `d ≥ 1`),
    `rsgf_goldstein_stationary_sample_complexity`, `rsgf_literal_goldstein_stationary_sample_complexity`,
    `rsgf_exists_horizon_sample_complexity`, `rsgf_literal_exists_horizon_sample_complexity`.
  - `RS-NGF` (`alg:RS-NGF`, `thm:result_nsgd`): `rsngfBatchSize`, `rsngfStepFactor`, `rsngfStepSize`,
    `rsngfIter`, `counterexample_rsngf_stepsize_ineq`, `rsngf_high_prob_weighted_grad_le_of_le_stepSize`,
    `rsngf_high_prob_convergence`, `rsngf_goldstein_stationary_sample_complexity`,
    `exists_rsngf_complexity_horizon`, `rsngf_exists_horizon_sample_complexity`.
  - `RS-NVRGF` (`alg:storm`, `thm:result_nsvrg`): `rsnvrgfState`, `rsnvrgfCheckpointBatch`,
    `rsnvrgfMiniBatch`, `rsnvrgfStepFactor`, `rsnvrgfStepSize`, `rsnvrgfStoppedRunBatches`,
    `counterexample_alg3_else_branch_freeze`, `counterexample_thm3_stepsize_ineq`,
    `counterexample_thm3_app_d5_non_martingale_diff`, `counterexample_thm3_literal_step_factor`,
    `rsnvrgf_mse_le`, `rsnvrgf_l1_error_le`, `rsnvrgf_expectation_convergence`,
    `rsnvrgf_const_prob_convergence`, `rsnvrgf_single_run_high_prob`,
    `rsnvrgf_boosted_high_prob_sample_complexity`.
  - **Intended-domain joint non-vacuity (`ConvergenceRSNVRGFRates.lean`)**: `nonvacuityObj`
    (`x ↦ 2 cos x₀ + |x₁| + (1/2) ‖x‖^2` on `EuclideanSpace ℝ (Fin 2)`) and
    `nonvacuity_joint_witness`, proving that the same objective is simultaneously non-differentiable,
    nonconvex, non-globally-Lipschitz, satisfies `HasSubgradGrowth`, has positive modulus and
    bounded sublevel sets for `ballSmoothedFun 1 nonvacuityObj`, and achieves `(1, 1/2)`-Goldstein
    stationarity with probability at least `3/4`.

## Canonical Shared Foundations

The formalization builds directly on canonical shared definitions and results from `Mathlib`,
`TauCeti`, and `PaperLib`:

- Clarke subdifferentials, Clarke Jacobians, and Goldstein subdifferentials from
  `PaperLib.Optimization.VariationalAnalysis.ClarkeJacobian` and
  `PaperLib.Optimization.NonsmoothOptimization.WeakConvexity`.
- Closed-ball radial projections from `PaperLib.Optimization.FirstOrder.Smoothness`
  (`TauCeti.projClosedBall`).
- Vector-space randomized ball smoothing, two-point gradient estimators, and uniform ball/sphere
  measures from `PaperLib.Optimization.NonsmoothOptimization.VectorBallSmoothing`.
- Gaussian Poincaré and Lipschitz concentration inequalities, polar Gaussian integration, chi
  distributions, and uniform sphere moments from `PaperLib.Probability.LogSobolev.Gaussian` and
  `TauCeti`.
- Martingale Freedman inequality from `PaperLib.Probability.Martingale.Concentration` and
  `TauCeti.Probability.Martingale.Basic`.

## Verification

On the finalized commit:

```bash
lake build
lake exe runLinter --no-build
lake exe module-system Papers.arxiv_2508_13496
lake exe axioms --module Papers.arxiv_2508_13496
```

All declarations compile with zero `sorry`s and depend solely on standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

This document records mathematical statement discrepancies identified while formalizing
Jingfan Xia, Zhenwei Lin, and Qi Deng, *Revisiting Randomized Smoothing: Nonsmooth Nonconvex
Optimization Beyond Global Lipschitz Continuity* (`arXiv:2508.13496`, `2025-09-09`,
`main.tex`).
For each discrepancy below, the Lean 4 formalization proves a concrete counterexample to the literal
text under all standing assumptions (using only standard Lean axioms: `propext`, `Classical.choice`,
`Quot.sound`) together with a repaired statement that completes the intended proof chain.

---

### 1. Examples 3–4 — Continuity of `φ` and `γ` for `(α, β)`-Subgradient Growth

- **Source location**: Example 3 (`main.tex:296–300`) and Example 4 (`ex:non_decreasing`,
  `main.tex:301–306`).
- **Discrepancy**: The unnumbered subgradient growth definition (`HasSubgradGrowth`, Section 2)
  requires `α` to be continuous on `ℝ^d` and `β` to be jointly continuous on `ℝ^d × [0, ∞)`.
  Example 3 omits continuity of `φ(u, r)` and Example 4 omits continuity of `γ(t)`.
- **Counterexamples (`Defs.lean`)**:
  - `Papers.arxiv_2508_13496.counterexample_ex3_discontinuous_phi`: with `f(x) = (1/2) x^2` on `ℝ`
    and `φ(u, r) = if r ≤ 1 then 1 else 2`, all stated nonnegativity, monotonicity, and generalized
    smoothness hypotheses hold, yet `β(0, r) = φ(0, r) r` is discontinuous at `r = 1`.
  - `Papers.arxiv_2508_13496.counterexample_ex4_discontinuous_gamma`: with `f(x) = (1/2) x^2` on
    `ℝ` and `γ(t) = if t ≤ 1 then 1 else t + 1`, all stated local boundedness, monotonicity, and
    subgradient-norm hypotheses hold, yet `α(x) = γ(|x|)` is discontinuous at `|x| = 1`.
- **Repair (`Defs.lean`)**:
  `hasSubgradGrowth_of_generalizedSmooth` and `hasSubgradGrowth_of_radial_monotone` include the
  explicit continuity hypotheses `ContinuousOn φ.uncurry ([0, ∞) × [0, ∞))` and
  `ContinuousOn γ [0, ∞)`, closing both examples.

---

### 2. Proposition 2, Part 2 — Subgradient Growth Parameters of `f_δ`

- **Source location**: `prop:smoothness` Part 2 (`main.tex:380–383`, proof `main.tex:940–952`).
- **Discrepancy**: Part 2 states that if `f` satisfies `(α, β)`-subgradient growth, then `f_δ`
  satisfies `(α̃, β̃)`-subgradient growth with `α̃(x) = α(x) + β(x, δ)` and
  `β̃(x, r) = β(x, r + δ)`. The proof in Appendix C.6 checks the upper bound on `‖∇f_δ(y)‖` but does
  not verify the Lipschitz-variation inequality `|α̃(x) - α̃(y)| ≤ β̃(x, ‖x - y‖)`, which fails in
  general because `α̃` sums `α(x)` and `β(x, δ)`.
- **Counterexample (`Smoothing.lean`)**:
  `Papers.arxiv_2508_13496.counterexample_prop2_part2_subgradGrowth` exhibits `f(x) = (1 / 2) x^2`,
  `α(x) = |x|`, and `β(x, r) = |x| + (|x| + r)` on `ℝ` (satisfying nonnegativity, bounded sublevel
  sets of `f_1`, and `HasSubgradGrowth f α β`), where `|α̃(0) - α̃(2)| = 6 > 3 = β̃(0, 2)` at `δ = 1`.
- **Repair (`Smoothing.lean`)**:
  `Papers.arxiv_2508_13496.hasSubgradGrowth_ballSmoothedFun` proves that `f_δ` satisfies
  `(α_δ, β_δ)`-subgradient growth with `α_δ(x) = ‖∇f_δ(x)‖` and
  `β_δ(x, r) = localSmoothness 1 δ α β x r * r`, while `norm_gradient_ballSmoothedFun_le` and
  `abs_ballSmoothedFun_sub_ballSmoothedFun_le` establish `‖∇f_δ(x)‖ ≤ α(x) + β(x, δ)` and
  `|f_δ(x) - f_δ(y)| ≤ (α(x) + β(x, ‖x - y‖ + δ)) ‖x - y‖` directly.
- **Note on Proposition 2, Part 3 and Lemma 3 (`main.tex:385–389, 393–399`)**:
  Both statements display an unquantified constant `c` (`c ≥ 1` holds via spherical-cap geometry,
  with `c = 1` valid). The formalization states `norm_gradient_ballSmoothedFun_sub_le` and
  `ballSmoothedFun_le_descent` parametrically for every `1 ≤ c`.

---

### 3. Appendix D.1, Condition 1 — Denominator Floor for Level-Boundedness

- **Source location**: `eq:corecive` (`main.tex:1121–1127`, proof `main.tex:1142–1146`).
- **Discrepancy**: Condition 1 asserts that `f(x) / (α(x) + β(x, δ)) → +∞` as `‖x‖ → ∞` implies
  `f_δ` has bounded sublevel sets (`assu:level_set`). Without a positive floor in the denominator,
  a bounded objective whose moduli decay to `0` at infinity can satisfy the limit while violating
  level-boundedness.
- **Counterexample (`TechnicalLemmas.lean`)**:
  `Papers.arxiv_2508_13496.counterexample_appendix_d1_cond1` proves that
  `appendixD1Fun(x) = 2 - (1 + x^2)⁻¹` on `ℝ` satisfies `HasSubgradGrowth`, `1 ≤ f(x)`, and
  `f(x) / (α(x) + β(x, δ)) → +∞` as `|x| → ∞` for every `δ > 0`, whereas `ballSmoothedFun δ f ≤ 2`
  everywhere so its sublevel sets are unbounded (`¬ IsLevelBounded (ballSmoothedFun δ f)`).
- **Repair (`TechnicalLemmas.lean`)**:
  `Papers.arxiv_2508_13496.isLevelBounded_ballSmoothedFun_of_ratio_tendsto` proves that
  `f(x) / (α(x) + β(x, δ) + 1) → +∞` along `Bornology.cobounded E` implies `IsLevelBounded f_δ`.
  (In Condition 2 at `main.tex:1132–1135, 1151`, the text introduces `γ` while the display uses `σ`
  and line 1151 omits the exponent `p ≥ 1`; `isLevelBounded_ballSmoothedFun_of_error_bound` formalizes
  the complete condition under `0 < σ` and `1 ≤ p`.)

---

### 4. Lemma `lem:variance` — Centered vs. Uncentered Mini-Batch Second Moment

- **Source location**: `lem:variance` (`main.tex:1044–1056`, proof `main.tex:1092–1099`).
- **Discrepancy**: For a mini-batch of size `B`, the statement writes the uncentered bound
  `𝔼 ‖g(x, S_B)‖^2 ≤ σ^2(x) / B` rather than the centered variance bound
  `𝔼 ‖g(x, S_B) - ∇f_δ(x)‖^2 ≤ σ^2(x) / B`. Whenever `∇f_δ(x) ≠ 0`, Jensen's inequality gives
  `𝔼 ‖g(x, S_B)‖^2 ≥ ‖∇f_δ(x)‖^2`, which does not decay as `1 / B`.
- **Counterexample (`Estimators.lean`)**:
  `Papers.arxiv_2508_13496.counterexample_lem_variance_uncentered_minibatch` shows on `ℝ` with
  `f(x) = |x|`, `x = 2`, `δ = 1`, and `B = 50` (all standing assumptions satisfied) that
  `𝔼 ‖batchTwoPointEstimator f 1 2 S‖^2 = 1 > estimatorSigmaSq 1 1 α β 2 / 50`.
- **Repair (`Estimators.lean`)**:
  `Papers.arxiv_2508_13496.integral_norm_twoPointEstimator_sq_le_sigmaSq` proves the `B = 1`
  uncentered second-moment bound `≤ σ^2(x)`, while
  `integral_norm_batchTwoPointEstimator_sub_gradient_sq_le_two`,
  `integral_norm_batchTwoPointEstimator_sub_gradient_sq_le`, and
  `integral_norm_batchTwoPointEstimator_sub_gradient_sq_le_sigmaSq` establish the sharp centered
  mini-batch variance bounds `2 d (α(x) + β(x, δ))^2 / B ≤ 9 d (α(x) + β(x, δ))^2 / B ≤ σ^2(x) / B`.

---

### 5. Lemma 11 (`lem:sum_theta_b`) — Step-Size Index Shift in the STORM Recursion

- **Source location**: `lem:sum_theta_b` (`main.tex:1223–1231`, proof `main.tex:1266–1275`).
- **Discrepancy**: The lemma statement indexes each summand by `η_s` (`η_s^2 (α(x_{s-1}) + β(x_{s-1}, δ + η_s))^2 / b_s`, and lines 1271–1272 write `x_s` in both arguments), whereas the update `x_s - x_{s-1}` uses the step size `η_{s-1}` applied at `x_{s-1}`. When `η₀ > η₁ > 0`, the literal `η_s`-indexed RHS underestimates the `t = 1` displacement variance.
- **Counterexample (`StormVariance.lean`)**:
  `Papers.arxiv_2508_13496.counterexample_lem_sum_theta_b_step_index` constructs the coercive
  objective `stormCounterexampleFun(x) = x₀ + (1/2) ‖x‖^2` on `EuclideanSpace ℝ (Fin 2)` with
  `δ = 1`, `B₀ = 1000`, `b₁ = 1`, and strictly positive step sizes `η₀ = 10 > 0`, `η₁ = 1 > 0`,
  proving that the `t = 1` estimation MSE strictly exceeds the unrepaired `η_s`-indexed formula.
- **Repair (`StormVariance.lean`)**:
  `Papers.arxiv_2508_13496.variance_recursion_storm` (and `variance_recursion_storm_adapted`,
  `variance_recursion_storm_const_bound`, `variance_recursion_storm_of_mem`) proves the STORM MSE
  recursion with `(s - 1)`-indexed summands
  `η_{s-1}^2 / b_s * (d^2 / δ^2) * (α(x_{s-1}) + β(x_{s-1}, δ + η_{s-1}))^2`.

---

### 6. Theorem 1 (`thm:result_sgd`, `eq:sgd_stepsize`) — Intermediate Smoothness-Radius Step vs. Verbatim Theorem

- **Source location**: `thm:result_sgd` / `eq:sgd_stepsize` (`main.tex:505, 1294, 1339`).
- **Discrepancy in the Appendix D.3 proof**: The third branch of `C_t` in `RS-GF` evaluates
  `ℓ(x_t, Δ / (d (α(x_t) + β(x_t, 3δ) + 1) √T))`, placing an extra dimension factor `d` in the
  denominator of the smoothness radius. Because `‖g(x_t, w_t)‖ ≤ d (α(x_t) + β(x_t, 3δ))`
  (`lem:bounded_estimator`), the deterministic worst-case displacement `η_t ‖g(x_t, w_t)‖` can
  strictly exceed `Δ / (d (α + β + 1) √T)` when `d ≥ 4` (so line 1339 omits that `d` factor).
- **Counterexample to the intermediate deterministic bound (`ConvergenceRSGF.lean`)**:
  `Papers.arxiv_2508_13496.counterexample_rsgf_literal_radius_step` constructs `f(z) = ‖z‖` on
  `EuclideanSpace ℝ (Fin 12)` (`d = 12`) at `x₀ = 2 e₀`, `w = e₀`, `c = 1`, `δ = 1`, `Δ = 4`,
  `p = 1/2`, `T = 2`, proving `Δ / (d (α(x₀) + β(x₀, 3δ) + 1) √T) < rsgfStepSizeLiteral ... x₀ * ‖twoPointEstimator f 1 x₀ w‖`.
- **Verbatim proof & deterministic-radius variant (`ConvergenceRSGFProof.lean`, `ConvergenceRSGFComplexity.lean`)**:
  - Using sharp polar Gaussian concentration on the sphere (`measureReal_twoPointEstimator_norm_ge_le_sqrt_dim`
    in `Estimators.lean`) together with the two-regime one-step descent radius `max (2 δ) (rad z)`,
    `Papers.arxiv_2508_13496.rsgf_high_prob_convergence_literal`,
    `rsgf_literal_goldstein_stationary_sample_complexity`, and
    `rsgf_literal_exists_horizon_sample_complexity` prove that **Theorem 1 holds verbatim for the
    literal displayed step-size schedule `rsgfStepSizeLiteral` in all dimensions `d ≥ 1`**.
  - In parallel, `Papers.arxiv_2508_13496.rsgf_high_prob_convergence`,
    `rsgf_goldstein_stationary_sample_complexity`, and `rsgf_exists_horizon_sample_complexity`
    establish the same `Õ(d^{5/2} δ⁻¹ ε⁻⁴)` guarantees under the simpler deterministic-radius
    schedule `rsgfStepFactor` (matching `main.tex:1339`).

---

### 7. Section 4.2 / Theorem 2 (`RS-NGF`) — Step-Size Inequality vs. Equality

- **Source location**: `sec:nsgd` Theorem 2 (`main.tex:1599`; also `main.tex:1635, 1642, 1651, 1717`).
- **Discrepancy**: Appendix D.4 states `η_t ≤ C_t / (log(2T/p) √T)` as an upper inequality while
  concluding `∑ (η_t / ∑ η_s) ‖∇f_δ(x_t)‖ ≤ 2 Δ log(2T/p) / (C_path √T)`. While `∑ η_t ‖∇f_δ(x_t)‖ ≤ 2 Δ`
  holds for every positive `η_t` below the threshold, an arbitrarily small step size `η_t ≪ C_t / (log(2T/p) √T)`
  falsifies the `C_path`-normalized upper bound. In addition, line 1635 omits `/√B_s` and lines
  1642, 1651, 1717 write `B_s` for `√B_s`, whereas line 1624 and the convergence argument use
  `σ(x_s) / √B_s`.
- **Counterexample (`ConvergenceRSNGF.lean`)**:
  `Papers.arxiv_2508_13496.counterexample_rsngf_stepsize_ineq` uses `f(z) = (1/2) ‖z‖^2` on
  `EuclideanSpace ℝ (Fin 2)` with `x₀ = 10 e₀`, `Δ = 65`, `p = 1/2`, `T = 10^6`, showing that the
  constant schedule `η_tiny = 10⁻¹⁰` satisfies `0 < η_tiny ≤ rsngfStepSize ...` yet every
  trajectory violates the `C_path`-normalized inequality.
- **Repair (`ConvergenceRSNGF.lean`, `ConvergenceRSNGFComplexity.lean`)**:
  `Papers.arxiv_2508_13496.rsngf_high_prob_weighted_grad_le_of_le_stepSize` proves the sharp
  `2 Δ / ∑ η_k` bound for any measurable `0 < η ≤ rsngfStepSize`, while `rsngf_high_prob_convergence`,
  `rsngf_goldstein_stationary_sample_complexity`, and `rsngf_exists_horizon_sample_complexity`
  recover the `C_path` inequality and `Õ(d^{3/2} δ⁻¹ ε⁻⁴)` complexity under equality
  `η = rsngfStepSize` (matching `main.tex:576`).

---

### 8. Algorithm 3 (`alg:storm`) and Theorem 3 (`thm:result_nsvrg`, `sec:nsvrg1`)

- **Source location**: `alg:storm` (`main.tex:613–628`), `thm:result_nsvrg` (`main.tex:629–657`),
  and Appendix D.5 (`main.tex:1759–1926`).
- **Discrepancies**:
  1. **`else`-branch iterate update (`main.tex:618–625`)**: `alg:storm` places the iterate update
     `x_{t+1} = x_t - η_t m_t / ‖m_t‖` inside the `else` branch of `t mod q = 1` (1-based `t = k + 1`,
     i.e. `(k + 1) % q = 1`), leaving `x_t` stationary on every checkpoint step when `q ≥ 2` and
     freezing `(x_k, m_k) = (x₀, 0)` forever when `q = ⌈ε⁻¹⌉ = 1`. (Also `η_t` is referenced in line
     624 but omitted from line 616.)
  2. **Step-size inequality and `Δ` placement (`main.tex:638, 1768, 1771`)**: Appendix D.5 again
     writes `η_t ≤ C_t / (log(2T/p) √T)` (allowing arbitrarily small `η_t`), and `C_t` in
     `thm:result_nsvrg` places `Δ` in the third branch rather than the first branch (`δ^{1/2}/d^{1/4}`
     in branch 1 and `Δ δ^{1/2}/(d^{1/4}(...))` in branch 3; line 638 also writes
     `c_{t,δ} + Δ / (√T (c_{t,δ} + 1))` in place of `α(x_t) + β(x_t, δ + Δ / (√T (c_{t,δ} + 1)))`,
     and lines 631, 1766 write `t₀ mod q = 0` for `s₀`). For scale homogeneity in `Δ`,
     `Δ` belongs in branch 1 (`Δ δ^{1/2}/d^{1/4}`) and `1` in branch 3 (`δ^{1/2}/(d^{1/4}(...))`).
  3. **High-probability martingale gap (`main.tex:1860–1865`)**: Appendix D.5 applies Bernstein's
     inequality to `-∑ η_s (φ(m_s) - 𝔼[φ(m_s)]) ‖∇f_δ(x_s)‖`. Because the STORM estimator `m_s`
     reuses `m_{s-1}` across inner-loop steps, the centered directional errors
     `φ(m_s) - 𝔼[φ(m_s)]` and their weighted summands are not martingale differences with respect to
     the natural filtration `ℱ_s`.
- **Counterexamples (`ConvergenceRSNVRGFCounterexamples.lean`)**:
  - `Papers.arxiv_2508_13496.counterexample_alg3_else_branch_freeze`: on `(1/2) ‖z‖^2` in
    `EuclideanSpace ℝ (Fin 2)` with `x₀ = 10 e₀`, under literal `(k + 1) % q = 1`, `q = 1` (`ε = 1`)
    freezes `rsnvrgfStateLiteral` at `(x₀, 0)` for all `k` (`‖∇f_1(x_k)‖ = 10 > 1`), while `q = 2`
    (`ε = 1/2`) stalls at every checkpoint step (`x_{2m+1} = x_{2m}`, `‖∇f_1(x₁)‖ = 10 > 1/2`).
  - `Papers.arxiv_2508_13496.counterexample_thm3_stepsize_ineq`: on `(1/2) ‖z‖^2` with `x₀ = 10 e₀`,
    `Δ = 60`, `p = 1/2`, `T = 10^6`, `η_tiny = 10⁻¹⁰` satisfies the literal inequality yet the actual
    `rsnvrgfIter` trajectory fails the `C_path` conclusion for every `ω`.
  - `Papers.arxiv_2508_13496.counterexample_thm3_app_d5_non_martingale_diff`: on `(1/2) ‖z‖^2` in
    `EuclideanSpace ℝ (Fin 2)` with `x₀ = 10 e₀`, `δ = 1`, `q = 2`, `b = 1`, `B = 1`, `η = 1/1000`,
    proves `𝔼[Z] = 0` yet `¬ (μ[Z | ℱ₁] =ᵐ[μ] 0)` and `¬ (μ[Y | ℱ₁] =ᵐ[μ] 0)` for the centered
    directional error `Z = φ(m₁) - 𝔼[φ(m₁)]` and weighted Appendix D.5 summand `Y = -η₁ Z ‖∇f₁(x₁)‖`.
  - `Papers.arxiv_2508_13496.counterexample_thm3_literal_step_factor`: on `(1/2) ‖z‖^2` in
    `EuclideanSpace ℝ (Fin 2)` with `x₀ = 0`, `c = 1`, `δ = 10⁻⁸`, `Δ = 10⁻⁵`, `T = 1`, proves that
    the literal `Δ`-in-branch-3 formula `rsnvrgfStepFactorLiteral` strictly violates both the
    `Δ √δ / d^{1/4}` upper bound and the `Δ / (3 T)` error-budget bound.
- **Repair (`ConvergenceRSNVRGF.lean`, `ConvergenceRSNVRGFMSE.lean`, `ConvergenceRSNVRGFRates.lean`)**:
  The repaired recursion `rsnvrgfState` performs the normalized update at every step with
  scale-homogeneous `rsnvrgfStepFactor`, yielding the corrected MSE recursion (`rsnvrgf_mse_le`),
  expectation guarantee (`rsnvrgf_expectation_convergence`), Markov constant-probability guarantee
  `≥ 1 / 2` (`rsnvrgf_const_prob_convergence`) and polynomial single-run guarantee `1 - p`
  (`rsnvrgf_single_run_high_prob`), and a logarithmic multi-run amplifier
  (`rsnvrgf_boosted_high_prob_sample_complexity`) with an `(ε, p)`-independent constant `C_comp > 0`
  executing `R = max 1 ⌈log(1/p)/log 2⌉` independent sublevel-stopped runs (`rsnvrgfStoppedRunBatches`),
  achieving `1 - p` probability of a successful unstopped run with `Õ(d^{3/2} δ⁻¹ ε⁻³)` total
  function evaluations.
