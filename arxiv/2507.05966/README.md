# Formalization of *Simple Convergence Proof of Adam From a Sign-like Descent Perspective* (`arXiv:2507.05966v1`)

## Formalization Notes

This document records mathematical claims and proof steps in the compiled LaTeX source (`Adam_simple_proof.tex`, `arXiv:2507.05966v1`) that do not hold as written under the paper's standing assumptions. Every item below is accompanied by a compiling counterexample on a genuine `EuclideanSpace ℝ (Fin d)` objective and probability space together with a verified adjusted formulation.

---

### 1. Lemma B.4: Missing Outer Exponent $1/\alpha$ and Constant $2^{1/\alpha}$ in Threshold Tightness

- **Location in `arXiv:2507.05966v1`**: Appendix B.2, Lemma B.4 (line 807 of `Adam_simple_proof.tex`).
- **Preprint statement**:
  For $0 < \alpha < \beta$ and $a, b > 0$, the threshold $x^* = \inf\{x > 0 : a / x^\alpha + b / x^\beta \le 1\}$ is claimed to satisfy
  $$\frac{(a + b^{\alpha/\beta})^{1/\alpha}}{2} \le \max\!\left(a, b^{\alpha/\beta}\right) \le \left(a + b^{\alpha/\beta}\right)^{1/\alpha},$$
  omitting the outer exponent $1/\alpha$ on $\max(a, b^{\alpha/\beta})$ and dividing by $2$ instead of $2^{1/\alpha}$.
- **Counterexample**:
  Taking $\alpha = \frac{1}{2}$, $\beta = 1$, $a = 1$, and $b = 1$, we have $(a + b^{\alpha/\beta})^{1/\alpha} = (1 + 1)^2 = 4$ and $\max(a, b^{\alpha/\beta}) = 1$, so the preprint's lower bound asserts $\frac{4}{2} = 2 \le 1$, which is false.
- **Formalization**:
  Raising $\frac{1}{2}(a + b^{\alpha/\beta}) \le \max(a, b^{\alpha/\beta}) \le a + b^{\alpha/\beta}$ to the $1/\alpha > 0$ power gives the exact sandwich
  $$\frac{(a + b^{\alpha/\beta})^{1/\alpha}}{2^{1/\alpha}} \le \max\!\left(a, b^{\alpha/\beta}\right)^{1/\alpha} \le \left(a + b^{\alpha/\beta}\right)^{1/\alpha}.$$
- **Formalization**: Amended in `two_term_rpow_tightness`; unmodified statement refuted in `not_two_term_rpow_tightness_unrepaired` ([`DeterministicLemmas.lean`](Papers/arxiv_2507_05966/DeterministicLemmas.lean)).

---

### 2. Condition 1 and Appendix B.3 Momentum Tracking Bound: Pathwise vs. Expected Gradient-Norm Ratio Bound

- **Location in `arXiv:2507.05966v1`**: Section 2.3, Condition 1 (line 342 of `Adam_simple_proof.tex`) versus the momentum tracking derivation in Appendix B.3 (lines 943–945 and line 970 of `Adam_simple_proof.tex`).
- **Preprint statement and step**:
  Section 2.3 (line 342 of `Adam_simple_proof.tex`) states Condition 1 without expectations as $\sqrt{\frac{1}{T}\sum_{t=0}^{T-1}\|\nabla F(x_t)\|^2} \le \frac{C_0}{T}\sum_{t=0}^{T-1}\|\nabla F(x_t)\|$ (`HasPathwiseGradNormRatioBound`), whereas Appendix B.3 (lines 944–945 and the resulting momentum tracking bound at line 970 of `Adam_simple_proof.tex`) applies Condition 1 to expected squared gradients, bounding $\sqrt{\frac{1}{T}\sum_{t=0}^{T-1}\mathbb{E}[\|\nabla F(x_t)\|^2]} \le \frac{C_0}{T}\sum_{t=0}^{T-1}\mathbb{E}[\|\nabla F(x_t)\|]$ (`HasExpectedGradNormRatioBound`). Pathwise Condition 1 does not imply expected Condition 1 or the Appendix B.3 momentum tracking bound.
- **Counterexample**:
  On `EuclideanSpace ℝ (Fin 1)` with $F(y) = \frac{1}{2}\|y\|^2$, $T = 2$, $x_0 = \frac{1}{1024}$, $\gamma = 1000$, $\beta_1 = 0$, $\beta_2 = \frac{19}{100}$, $\varepsilon = \frac{1}{10}$, $L_0 = 1$, $L_1 = 10^{-6}$, $q = 1$, $p = 2$, $\sigma_0 = 10^{-3}$, and $\sigma_1 = 32$, take independent zero-mean gradient noise where step $0$ hits $g_0 = 1$ with probability $\frac{1}{1024}$ (driving $x_1 = -\frac{1023999}{1024}$) and $g_0 = 0$ with probability $\frac{1023}{1024}$ (keeping $x_1 = \frac{1}{1024}$), while step $1$ adds symmetric noise $\pm 900$. For every sample path $\omega$, Cauchy–Schwarz gives $\sqrt{(\|\nabla F(x_0)\|^2 + \|\nabla F(x_1)\|^2)/2} \le (\|\nabla F(x_0)\| + \|\nabla F(x_1)\|)$, so `HasPathwiseGradNormRatioBound 2 2` holds identically, while the LHS of the Appendix B.3 momentum tracking bound is at least $450$ and the RHS with $C_0 = 2$ is strictly less than $130$.
- **Formalization**:
  Formulate Condition 1 in expectation (`HasExpectedGradNormRatioBound`) in `momentum_error_avg_le`, `adam_convergence_general`, `adam_convergence_with_conditions_general`, and `adam_convergence_with_conditions_optimal` (while retaining `HasPathwiseGradNormRatioBound` in [`Defs.lean`](Papers/arxiv_2507_05966/Defs.lean)).
- **Formalization**: Amended in `momentum_error_avg_le` ([`MomentumTracking.lean`](Papers/arxiv_2507_05966/MomentumTracking.lean)); pathwise Condition 1 refuted both for the expected-ratio step in Appendix B.3 (lines 943–944 of `Adam_simple_proof.tex`) (`not_hasExpectedGradNormRatioBound_of_pathwise`) and for the Appendix B.3 momentum tracking bound (line 970 of `Adam_simple_proof.tex`) (`not_momentum_error_avg_le_of_pathwise_condition1`) in [`NoiseAndConditionCounterexamples.lean`](Papers/arxiv_2507_05966/NoiseAndConditionCounterexamples.lean).

---

### 3. Theorem 3.1, Corollary 3.3, and Proof Sketch: Omitted $\sigma_1$ Factor in $\hat{\sigma}$

- **Location in `arXiv:2507.05966v1`**: Section 3, Theorem 3.1 (line 441 of `Adam_simple_proof.tex`), Section 3, Corollary 3.3 (line 475), and Section 4, Proof Sketch (line 580), compared against Section 4, Eq. (17) (line 564) and the momentum tracking and Theorem 3.1 derivations in Appendix B.3 (lines 970 and 981).
- **Preprint statement**:
  Section 4, Eq. (17) (line 564 of `Adam_simple_proof.tex`) and Appendix B.3 (lines 970 and 981) define $\hat{\sigma} := \sigma_0 + \sqrt{\frac{2 - p}{2}}\,\sigma_1$ (`effectiveNoise σ₀ σ₁ p`), whereas Theorem 3.1 (line 441), Corollary 3.3 (line 475), and the Proof Sketch (line 580) omit $\sigma_1$ and write $\hat{\sigma} := \sigma_0 + \sqrt{\frac{2 - p}{2}}$ (`paperEffectiveNoise σ₀ p`).
- **Counterexample**:
  On `EuclideanSpace ℝ (Fin 1)` with $F(y) = \frac{1}{2}\|y\|^2$, $x_0 = 0$, $T = 10$, $\gamma = 100$, $\beta_1 = 0$, $\beta_2 = \frac{19}{100}$, $\varepsilon = 100$, $L_0 = 1$, $L_1 = 10^{-9}$, $q = 1$, $p = 0$, $\sigma_0 = 10^{-3}$, and $\sigma_1 = 64 \times 11900$, let each step add i.i.d. zero-mean noise equal to $-11900$ with probability $\frac{63}{64}$ and $+63 \times 11900$ with probability $\frac{1}{64}$. All hypotheses of Theorem 3.1 (including `HasExpectedGradNormRatioBound`) hold, and on the all-`false` event (probability $(63/64)^{11} \ge \frac{4}{5}$) the iterates satisfy $x_t \ge 90 t$ and $u_t \ge \frac{9}{10}$, giving $\text{LHS} \ge 291.5$, whereas the RHS evaluated at `paperEffectiveNoise (1/1000) 0 = 1001/1000` is strictly below $256$.
- **Formalization**:
  Use $\hat{\sigma} = \sigma_0 + \sqrt{\frac{2 - p}{2}}\,\sigma_1$ (`effectiveNoise σ₀ σ₁ p`) consistently across Theorem 3.1, Corollary 3.3, and the Proof Sketch.
- **Formalization**: Amended in `adam_convergence_general` and `adam_convergence_with_conditions_general` ([`Convergence.lean`](Papers/arxiv_2507_05966/Convergence.lean)); unmodified statement refuted in `not_adam_convergence_general_paperEffectiveNoise` ([`NoiseAndConditionCounterexamples.lean`](Papers/arxiv_2507_05966/NoiseAndConditionCounterexamples.lean)).

---

### 4. Corollary 3.2 and Corollary 3.3 (Case 1): Dimension Exponent $d^{1/2}$ and $\sqrt{C_3}$ Factor

- **Location in `arXiv:2507.05966v1`**: Section 3, Corollary 3.2, Eq. (11) (line 464 of `Adam_simple_proof.tex`) and Appendix B.3 (line 1031); Section 3, Corollary 3.3, Case 1, Eq. (12) (lines 484–485) and Appendix C (lines 1084–1085).
- **Preprint statement**:
  1. Substituting $\gamma = \frac{C_2}{T^{3/4} d^{1/2}}$ into $\frac{F(x_0) - F^*}{\gamma T}$ in Corollary 3.2 gives $\frac{d^{1/2}(F(x_0) - F^*)}{C_2 T^{1/4}}$, whereas Eq. (11) (line 464 of `Adam_simple_proof.tex`) places $d^{1/2}$ in the denominator ($\frac{2(F(x_0) - F^*)}{C_2 T^{1/4} d^{1/2}}$) and Appendix B.3 (line 1031) omits $d^{1/2}$. In Corollary 3.3 Case 1, dividing Theorem 3.1 by $d^{1/2}$ via Conditions 2–3 cancels $d^{1/2}$ in $\frac{F(x_0) - F^*}{\gamma T d^{1/2}} = \frac{F(x_0) - F^*}{C_2 T^{1/4}}$, whereas Eq. (12) (line 484) and Appendix C (line 1084) place $d^{1/2}$ in the denominator.
  2. Substituting $1 - \beta_1 = \frac{C_3}{T^{1/2}}$ into $2\sqrt{1 - \beta_1}\,R d^{1/2}\hat{\sigma}$ gives $\frac{2\sqrt{C_3}\,R d^{1/2}\hat{\sigma}}{T^{1/4}}$ (and $4\sqrt{C_3}$ after doubling), whereas Eq. (11) (line 464), Eq. (12) (line 485), Appendix B.3 (line 1031), and Appendix C (line 1085) write $C_3$ in place of $\sqrt{C_3}$.
- **Counterexample**:
  On `EuclideanSpace ℝ (Fin 16)` ($d = 16$, $d^{1/2} = 4$) with $F(z) = \frac{1}{2{,}320{,}000}\|z\|^2$, $L_0 = \frac{1}{1{,}160{,}000}$, $L_1 = 10^{-6}$, $q = 1$, $x_0 = (-145{,}000, \dots, -145{,}000)$, $T = 10{,}000$, $C_2 = 10{,}000$, $C_3 = 100$, $\beta_1 = 0$, $\beta_2 = \frac{1}{10{,}000}$, $\varepsilon = 10^{-6}$, and $\sigma_0 = 10^{-5}$ (with noiseless stochastic gradients $g_t = \nabla F(x_t)$), all hypotheses of Corollary 3.2 hold while the average gradient $\ell_1$-norm strictly exceeds the literal Corollary 3.2 (Eq. (11)) RHS.
- **Formalization**:
  Place $d^{1/2}$ in the numerator of the $\frac{F(x_0) - F^*}{C_2 T^{1/4}}$ term in Corollary 3.2, cancel $d^{1/2}$ in that term in Corollary 3.3 Case 1, and replace $C_3$ by $\sqrt{C_3}$ in the $\hat{\sigma} / T^{1/4}$ noise term in both corollaries.
- **Formalization**: Amended in `adam_convergence_without_conditions` and `adam_convergence_with_conditions_general` ([`Convergence.lean`](Papers/arxiv_2507_05966/Convergence.lean)); unmodified Corollary 3.2 refuted in `not_adam_convergence_without_conditions_unrepaired` ([`ConvergenceCounterexamples.lean`](Papers/arxiv_2507_05966/ConvergenceCounterexamples.lean)).

---

### 5. Corollary 3.3 and Appendix C Step `(i)`: Uncorrelatedness of $u_t^{(j)}$ and $|\nabla F(x_t^{(j)})|$

- **Location in `arXiv:2507.05966v1`**: Section 3, Corollary 3.3 (line 475 of `Adam_simple_proof.tex`) and Appendix C, step `(i)` of the Corollary 3.3 derivation (lines 1045 and 1052 of `Adam_simple_proof.tex`).
- **Preprint step**:
  In Appendix C, step `(i)` (lines 1045 and 1052 of `Adam_simple_proof.tex`), the derivation of Corollary 3.3 writes $\mathbb{E}[u_t^{(j)}|\nabla F(x_t^{(j)})|] = \mathbb{E}[u_t^{(j)}]\,\mathbb{E}[|\nabla F(x_t^{(j)})|]$ by claiming that $u_t^{(j)}$ and $|\nabla F(x_t^{(j)})|$ are mutually independent under Assumptions A, B.3, C.3 and Conditions 1–3. Along a stochastic Adam trajectory, however, both $v_t^{(j)}$ (inside $u_t^{(j)}$) and $x_t^{(j)}$ depend on the shared stochastic gradient history $(g_0, \dots, g_{t-1})$, creating negative correlation between $u_t^{(j)}$ and $|\nabla F(x_t^{(j)})|$.
- **Counterexample**:
  On `EuclideanSpace ℝ (Fin 2)` over the product space `Fin 2 → Bool` of two independent fair coins, take $F(z) = \frac{1}{2}\|z\|^2$ ($L_0 = 1, L_1 = 10^{-3}, q = 1, \sigma_0 = 2, \sigma_1 = 10^{-3}, p = 1$), $x_0 = (1, 1)$, $T = 2$, $\gamma = \frac{1}{2}$, $\beta_1 = \frac{1}{2}$, $\beta_2 = \frac{3}{4}$, and $\varepsilon = 1$, where step $0$ observes independent coordinatewise gradients $g_0^{(j)} \in \{0, 2\}$ with probability $\frac{1}{2}$ each and subsequent steps are noiseless ($g_t = \nabla F(x_t)$ for $t \ge 1$). All standing assumptions together with pathwise and expected Condition 1, non-vacuous coordinatewise mutual independence (`iIndepFun`) and identical distribution (Condition 2), and Condition 3 with $C_1 = \frac{6}{5} < \sqrt{2}$ hold, yet at $t = 1$ coordinate $j = 0$ strictly satisfies $\mathbb{E}[u_1^{(0)} |\nabla F(x_1)^{(0)}|] < \mathbb{E}[u_1^{(0)}]\,\mathbb{E}[|\nabla F(x_1)^{(0)}|]$.
- **Formalization**:
  State the required non-negative correlation inequality $\mathbb{E}[u_t^{(j)}]\,\mathbb{E}[|\nabla F(x_t^{(j)})|] \le \mathbb{E}[u_t^{(j)}|\nabla F(x_t^{(j)})|]$ explicitly as `HasUncorrelatedUpdateGrad` in `adam_convergence_with_conditions_general` and `adam_convergence_with_conditions_optimal` (and instantiate it jointly on non-degenerate trajectories in [`ConvergenceWitnesses.lean`](Papers/arxiv_2507_05966/ConvergenceWitnesses.lean)).
- **Formalization**: Repaired via `HasUncorrelatedUpdateGrad` ([`Defs.lean`](Papers/arxiv_2507_05966/Defs.lean), [`Convergence.lean`](Papers/arxiv_2507_05966/Convergence.lean)); mutual-independence step refuted in `not_hasUncorrelatedUpdateGrad_of_conditions` ([`ConvergenceCounterexamples.lean`](Papers/arxiv_2507_05966/ConvergenceCounterexamples.lean)).

---

### 6. Corollary 3.3 (Case 2): Optimal Bottleneck Constants

- **Location in `arXiv:2507.05966v1`**: Section 3, Corollary 3.3, Case 2, Eq. (13) (line 497 of `Adam_simple_proof.tex`) and Appendix C (lines 1097 and 1119).
- **Preprint statement**:
  Minimizing the three $T^{-1/4}$ bottleneck terms in Case 1 via weighted AM–GM yields
  $$A C_2^{-1} + B C_2 C_3^{-1} + D C_3^{1/2} \ge 4 \left(\frac{A B D^2}{4}\right)^{1/4}$$
  with $A = 2(F(x_0) - F^*)$, $B = 4 R^2 \hat{L}$, and $D = 4 R \hat{\sigma}$ (inside $\frac{C_1}{\bar{v} T^{1/4}}$), which equals $2 \cdot 512^{1/4} R \hat{\sigma}^{1/2} \hat{L}^{1/4} (F(x_0) - F^*)^{1/4}$. Eq. (13) (line 497 of `Adam_simple_proof.tex`) and Appendix C (lines 1097 and 1119) drop the factor $2$ in front of $512^{1/4}$ as well as the $1/4$ exponent on $F(x_0) - F^*$, and substitute $\hat{C}_3$ in the numerator instead of the denominator of the $\frac{4 R \|\nabla F(x_0)\|}{\hat{C}_3 T^{1/2}}$ term (writing $\frac{2 C_1 \hat{C}_3 R \|\nabla F(x_0)\|}{T^{3/4}}$).
- **Counterexample**:
  On `EuclideanSpace ℝ (Fin 2)` with $F(z) = 10^{-4}\|z\|^2$ ($L_0 = 2 \cdot 10^{-4}, L_1 = 10^{-9}, q = 1$) at $x_0 = (-10^{-2}, -10^{-2})$, $T = 1$, $\sigma_0 = 2 \cdot 10^{-4}\sqrt{2}$, $\sigma_1 = 10^{-9}$, $p = 2$, $\beta_1 = \frac{99}{100}$, $\beta_2 = \frac{9999}{10000}$, and $\varepsilon = 10^{-10}$, all hypotheses of Corollary 3.3 Case 2 hold under the optimal schedule, while the expected gradient norm $2\sqrt{2}\cdot 10^{-6}$ strictly exceeds the literal Corollary 3.3 Case 2 (Eq. (13)) RHS.
- **Formalization**:
  Prove the weighted AM–GM inequality (`three_term_bottleneck_ge`) and state Corollary 3.3 Case 2 with the exact leading term $2 \cdot 512^{1/4} R \hat{\sigma}^{1/2}\hat{L}^{1/4}(F(x_0) - F^*)^{1/4} / T^{1/4}$ and initial-gradient term $(4 R \|\nabla F(x_0)\|) / (\hat{C}_3 T^{1/2})$ inside $C_1 / \bar{v}$.
- **Formalization**: Amended in `three_term_bottleneck_ge` and `adam_convergence_with_conditions_optimal` ([`Convergence.lean`](Papers/arxiv_2507_05966/Convergence.lean)); unmodified statement refuted in `not_adam_convergence_with_conditions_optimal_unrepaired` ([`ConvergenceCounterexamples.lean`](Papers/arxiv_2507_05966/ConvergenceCounterexamples.lean)).

## Source & Attribution

- **Title**: *Simple Convergence Proof of Adam From a Sign-like Descent Perspective*
- **Author(s)**: Hanyang Peng, Shuang Qin, Yue Yu, Fangqing Jiang, Hui Wang, Zhouchen Lin
- **Copyright**: Copyright © 2025 Hanyang Peng, Shuang Qin, Yue Yu, Fangqing Jiang, Hui Wang, Zhouchen Lin (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2507.05966 (`arXiv:2507.05966v1`); arXiv cs.LG (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview

This directory contains a complete Lean 4 formalization of the mathematical definitions, analytical lemmas, stochastic trajectory estimates, and convergence theorems in:

> Hanyang Peng, Shuang Qin, Yue Yu, Fangqing Jiang, Hui Wang, and Zhouchen Lin, *Simple Convergence Proof of Adam From a Sign-like Descent Perspective*, `arXiv:2507.05966v1` (2025).

All mathematical declarations live inside `namespace Papers.arxiv_2507_05966` and are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s and zero custom axioms.

## Module Map

- [`Papers/arxiv_2507_05966.lean`](Papers/arxiv_2507_05966/): root module re-exporting all submodules below.
- [`Defs.lean`](Papers/arxiv_2507_05966/Defs.lean): uncorrected Adam recurrence (`adamUncorrectedStep`, `adamUncorrectedRollout`), sign-descent update ratios (`adamUpdateRatio`, `adamRatioBound`), effective smoothness and noise constants (`effectiveSmoothness`, `effectiveNoise`), Euclidean $\ell_1$-norm bounds, generalized $(L_0, L_1, q)$-smoothness (`IsGeneralizedPowerSmooth`) with forward and reverse reductions, $p$-affine variance (`HasPAffineVariance`) with forward and reverse reductions, and Conditions 1–3 (`HasPathwiseGradNormRatioBound`, `HasExpectedGradNormRatioBound`, `HasIdenticallyDistributedCoords`, `HasUncorrelatedUpdateGrad`, `HasGradL1L2Ratio`).
- [`DefWitnesses.lean`](Papers/arxiv_2507_05966/DefWitnesses.lean): non-vacuity and separation witnesses showing strict inclusion of generalized smoothness, nontrivial $p$-affine stochastic gradients, and simultaneous satisfaction of Conditions 1–3.
- [`DeterministicLemmas.lean`](Papers/arxiv_2507_05966/DeterministicLemmas.lean): deterministic inequalities (Proposition 2.1, Lemmas B.1–B.4 including `adamRatioFormula_eq_one_iff`), sharpness witnesses, and a counterexample to the unmodified Lemma B.4 tightness bound (`not_two_term_rpow_tightness_unrepaired`).
- [`StochasticTrajectories.lean`](Papers/arxiv_2507_05966/StochasticTrajectories.lean): filtered stochastic Adam sequences (`adamStateSeq`, `adamIterate`, `adamIterateRatio`), closed-form EMA expansions, uniform step bounds, measurability, and Bochner/$L^2$ integrability.
- [`MomentumTracking.lean`](Papers/arxiv_2507_05966/MomentumTracking.lean): pathwise momentum error decomposition (`adamFirstMoment_sub_gradient_eq`, Appendix B.3) and average $L^1$ tracking error bound (`momentum_error_avg_le`, Appendix B.3).
- [`ExpectedDescent.lean`](Papers/arxiv_2507_05966/ExpectedDescent.lean): one-step expected descent inequality under $(L_0, L_1, q)$-smoothness (`expected_descent_step_le`, Appendix B.3) and a stochastic trajectory witness (`exists_stochastic_descent_and_momentum_witness`).
- [`Convergence.lean`](Papers/arxiv_2507_05966/Convergence.lean): main convergence theorems — Theorem 3.1 (`adam_convergence_general`), Corollary 3.2 (`adam_convergence_without_conditions`), Corollary 3.3 Case 1 (`adam_convergence_with_conditions_general`), weighted AM–GM lower bound and equality characterization (`three_term_bottleneck_ge`, `three_term_bottleneck_eq_iff`), and Corollary 3.3 Case 2 (`adam_convergence_with_conditions_optimal`).
- [`ConvergenceWitnesses.lean`](Papers/arxiv_2507_05966/ConvergenceWitnesses.lean): joint non-vacuity witnesses instantiating all hypotheses of Corollary 3.3 Cases 1 and 2 simultaneously (`exists_main_convergence_witness` and `exists_optimal_convergence_witness`).
- [`NoiseAndConditionCounterexamples.lean`](Papers/arxiv_2507_05966/NoiseAndConditionCounterexamples.lean): compiling counterexamples on `EuclideanSpace ℝ (Fin 1)` and finite product probability spaces refuting pathwise Condition 1 in the Appendix B.3 momentum tracking bound (`not_momentum_error_avg_le_of_pathwise_condition1`) and Appendix B.3 step `(x)` (lines 943–944 of `Adam_simple_proof.tex`) (`not_hasExpectedGradNormRatioBound_of_pathwise`), as well as the omitted $\sigma_1$ factor in $\hat{\sigma}$ in Theorem 3.1 (`not_adam_convergence_general_paperEffectiveNoise`).
- [`ConvergenceCounterexamples.lean`](Papers/arxiv_2507_05966/ConvergenceCounterexamples.lean): compiling counterexamples on genuine Euclidean objectives refuting the unmodified Corollary 3.2 formula (`not_adam_convergence_without_conditions_unrepaired`), the mutual-independence claim in Appendix C step `(i)` (lines 1045 and 1052 of `Adam_simple_proof.tex`) (`not_hasUncorrelatedUpdateGrad_of_conditions`), and the unmodified Corollary 3.3 Case 2 formula (`not_adam_convergence_with_conditions_optimal_unrepaired`).
- [Formalization Notes](#formalization-notes): detailed mathematical record of the six counterexample-backed source discrepancies in `arXiv:2507.05966v1` and their verified repairs.

## Mathematical Correspondence

| Source (`arXiv:2507.05966v1`) | Lean Declaration (`Papers.arxiv_2507_05966`) | Module | Notes |
|:--- |:--- |:--- |:--- |
| Alg. 1 & Eq. (1) | `adamUncorrectedStep`, `adamUncorrectedRollout`, `adamUpdateRatio` | `Defs.lean` | Adam without bias correction written as scaled sign descent |
| Assumption A | `HasBoundedInfimum` | `Defs.lean` | Global lower bound $F(x) \ge F^*$ |
| Assumptions B.1–B.3 | `IsLSmooth`, `IsAffineSmooth`, `IsGeneralizedPowerSmooth` | `Defs.lean` | Smoothness hierarchy, forward/reverse reductions, and PaperLib bridge |
| Assumptions C.1–C.3 | `HasBoundedVariance`, `HasAffineVariance`, `HasPAffineVariance` | `Defs.lean` | Stochastic gradient noise hierarchy ($p \in [0, 2]$) and forward/reverse reductions |
| Conditions 1–3 | `HasPathwiseGradNormRatioBound`, `HasExpectedGradNormRatioBound`, `HasIdenticallyDistributedCoords`, `HasUncorrelatedUpdateGrad`, `HasGradL1L2Ratio` | `Defs.lean` | Pathwise and expected Condition 1 (`## Formalization Notes` §2) plus dimension-free conditions (`## Formalization Notes` §5) |
| Proposition 2.1 (App. B.1) | `gradNorm_sq_avg_div_avg_sq_le`, `gradNorm_sq_avg_div_avg_sq_const_le` | `DeterministicLemmas.lean` | Exact Proposition 2.1 constant $\frac{2(1-\alpha)^2}{1-2\alpha}$ via integral comparison on $[1, T]$ and $[1, T+1]$ |
| Lemma B.1 (App. B.2) | `descent_ineq_of_grad_lip_at` | `DeterministicLemmas.lean` | Local descent inequality under $(L_0, L_1, q)$-smoothness |
| Lemma B.2 (App. B.2) | `ema_abs_div_sqrt_add_eps_le`, `one_le_adamRatioFormula`, `adamRatioFormula_eq_one_iff`, `adamRatioFormula_le_sqrt_div` | `DeterministicLemmas.lean` | Uniform step-ratio bound $R = (1-\beta_1)/(\sqrt{1-\beta_2}\sqrt{1-\beta_1^2/\beta_2})$, equality iff $\beta_1 = \beta_2$ |
| Lemma B.3 (App. B.2) | `abs_mul_sign_sub_sign_le`, `mul_sign_sub_sign_le`, `integral_abs_sign_sub_sign_le` | `DeterministicLemmas.lean` | Sign-difference Lipschitz and expectation bounds for $C \ne 0$ |
| Lemma B.4 (App. B.2) | `two_term_rpow_le_one`, `two_term_rpow_tightness`, `not_two_term_rpow_tightness_unrepaired` | `DeterministicLemmas.lean` | Two-term fractional-power step-size threshold and repaired tightness (`## Formalization Notes` §1) |
| App. B.3, one-step descent | `expected_descent_step_le` | `ExpectedDescent.lean` | One-step expected descent bound |
| App. B.3, momentum decomposition | `adamFirstMoment_sub_gradient_eq` | `MomentumTracking.lean` | Exact $0$-based pathwise momentum tracking decomposition |
| App. B.3, momentum tracking | `momentum_error_avg_le`, `momentum_error_avg_le_of_boundedVariance` | `MomentumTracking.lean` | Average $L^1$ momentum tracking bound (`## Formalization Notes` §2) |
| Section 3, Theorem 3.1 (Eq. (10)) | `adam_convergence_general` | `Convergence.lean` | General convergence bound with repaired $\hat{\sigma}$ (`## Formalization Notes` §3) |
| Section 3, Corollary 3.2 (Eq. (11)) | `adam_convergence_without_conditions` | `Convergence.lean` | $\mathcal{O}(T^{-1/4})$ $\ell_1$-gradient bound without Conditions 1–3 (`## Formalization Notes` §4) |
| Section 3, Corollary 3.3, Case 1 (Eq. (12)) | `adam_convergence_with_conditions_general` | `Convergence.lean` | Dimension-free $\mathcal{O}(T^{-1/4})$ $\ell_2$-gradient bound (`## Formalization Notes` §§3–5) |
| Section 3, Corollary 3.3, Case 2 (Eq. (13)) | `three_term_bottleneck_ge`, `three_term_bottleneck_eq_iff`, `adam_convergence_with_conditions_optimal` | `Convergence.lean` | Optimal schedule, equality characterization, and weighted AM–GM bound (`## Formalization Notes` §§5–6) |

## Scope & Implementation Notes

- **Scope note on figures**: Figures 1 and 2 in `Adam_simple_proof.tex` are empirical diagnostics on ViT-B/16 (ImageNet) and GPT-2 Small (OpenWebText): Figure 1 plots empirical distributions of the coordinatewise update ratios $m_t^{(j)} / \sqrt{v_t^{(j)}}$ together with Kolmogorov–Smirnov $p$-values for Condition 2, and Figure 2 plots empirical gradient-coordinate distributions together with $C_1 = \sqrt{d}\|\nabla f(x_t)\|_2 / \|\nabla f(x_t)\|_1$ ratios for Condition 3 (`vit_b_16_grad_l2_l1_ratio.pdf`); neither figure introduces mathematical definitions, lemmas, or theorems.
- **Implementation notes**: Proposition 2.1 is proved with its exact stated constant $\frac{2(1-\alpha)^2}{1-2\alpha}$ by splitting off $t = 0$ and integrating on $[1, T]$ and $[1, T+1]$ for $T \ge 8$; Lemma B.3 states the tacit nonzero denominator condition $C \ne 0$ explicitly and uses $\mathbb{E}[|\mathrm{Sign}(Z) - \mathrm{Sign}(C)|] \le 2\,\mathbb{P}[\mathrm{Sign}(Z) \ne \mathrm{Sign}(C)]$ to accommodate `Real.sign 0 = 0`; and Appendix B.3 derivations follow Algorithm 1's $0$-based indexing ($t = 0, \dots, T - 1$) consistently throughout.
- **Discrepancies**: Six statement- and proof-level formulas in `arXiv:2507.05966v1` fail as written under the paper's standing assumptions; each discrepancy, its repaired formal statement, and compiling counterexamples on genuine Euclidean and probability carriers are documented in [Formalization Notes](#formalization-notes).
