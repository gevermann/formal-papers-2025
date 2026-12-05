# Formalization of `arXiv:2510.12568`

Lean 4 formalization of Dilek Söylemez and Mehmet Ünver, *"On Korovkin-type theorems including exponential test functions on infinite intervals through power series convergence"* (`arXiv:2510.12568`).

## Formalization Notes

The notes below record mathematical discrepancies identified between the compiled source text of Dilek Söylemez and Mehmet Ünver, *"On Korovkin-type theorems including exponential test functions on infinite intervals through power series convergence"* (`arXiv:2510.12568`, `main.tex`), and the formalized results. Each substantive discrepancy is accompanied by a compiling counterexample in [`ErrataCounterexamples.lean`](Papers/arxiv_2510_12568/ErrataCounterexamples.lean) and a amended theorem in the formalization.

### 1. Omitted Power-Series Weights in Section 3 (`\label{theorem2}` and Borel Corollary)

- **Source location**: Section 3, Theorem `\label{theorem2}`, equations `(2a)` and `(2a1)` (`main.tex`, lines 268–280), and Corollary `\label{Borel corollary copy(1)}` (`main.tex`, line 377).
- **Note**: The summability assumption $\sum_{m=0}^\infty \|\Re_m(\phi_0)\| y^m < \infty$ and the weighted averages $\frac{1}{p(y)}\left\|\sum_{m=0}^\infty (\Re_m \phi_\nu - \phi_\nu) y^m\right\|_\infty$ in `(2a)` and `(2a1)` omit the power-series coefficients $p_m$ (whereas the proof in lines 318–356 uses $p_m y^m$, matching Section 4). Similarly, the Borel corollary omits $1/m!$ in $\sum_{m=0}^\infty \|\Re_m \phi_0\| y^m < \infty$.
- **Counterexample and formalization**: In `ErrataCounterexamples.lean` (`geomHalfMethod`, `geomHalfMethod_summable_identity`, `not_summable_unweighted_identity_at_one`), taking $p_m = 2^{-m}$ ($R = 2$) and $\Re_m = \mathrm{id}$ satisfies $\sum_{m=0}^\infty \|\Re_m \phi_0\|_\infty p_m y^m < \infty$ for all $y \in (0, 2)$, whereas $\sum_{m=0}^\infty \|\Re_m \phi_0\|_\infty y^m$ diverges at $y = 1 \in (0, 2)$. In [`PowerSeriesKorovkin.lean`](Papers/arxiv_2510_12568/PowerSeriesKorovkin.lean) (`tendsto_powerSeries_korovkin`, `tendsto_borel_korovkin`), the hypotheses and conclusions include `P.coeff m` ($p_m$).

### 2. Strong vs. Ordinary Abel Convergence in Section 4

- **Source location**: Section 4, Example `\label{example2}` (`main.tex`, lines 783–789 and 826, 845, 861, 881, 897).
- **Note**: Example 2 assumes only that $\alpha = \{\alpha_m\}$ is Abel convergent to $1$ (and fails Borel convergence), yet its proof bounds $|\mathcal{F}_{B,\Re}^s \phi_0(\xi) - \phi_0(\xi)| \le (1 - y)\sum_{m=0}^\infty y^m |\alpha_m - 1|$ and asserts $(1 - y)\sum_{m=0}^\infty y^m |\alpha_m - 1| \to 0$ as $y \to 1^-$. That condition is strong Abel convergence ($|\alpha_m - 1| \to 0\,(A)$), which is strictly stronger than ordinary Abel convergence; in addition, positivity of $\Re_m = \alpha_m S_{m+1}$ and uniform boundedness `(1)` require $\alpha_m \ge 0$ and $\sup_m \alpha_m < \infty$.
- **Counterexample and formalization**: In `ErrataCounterexamples.lean` (`abelMethod_isConvergentTo_one_add_altSign`, `tendsto_abel_abs_one_add_altSign_sub_one`), the bounded nonnegative sequence $\alpha_m = 1 + (-1)^m \in \{0, 2\}$ is Abel convergent to $1$, yet $(1 - y)\sum_{m=0}^\infty y^m |\alpha_m - 1| = 1 \to 1 \neq 0$ as $y \to 1^-$. In [`IntegralSummabilityKorovkin.lean`](Papers/arxiv_2510_12568/IntegralSummabilityKorovkin.lean) (`tendsto_example2_abelBorel`), the conclusion of Example 2 is proved directly from ordinary Abel convergence using regularity of the Abel method for any bounded nonnegative Abel-to-$1$ sequence $\alpha$.

### 3. Non-Vanishing Upper Bound in Equation `(7k)` and Example 3

- **Source location**: Section 4, equation `\label{7k}` (`main.tex`, line 889) and Example `\label{exmp3}`, equation `(18)` (`main.tex`, line 1064); also lines 979, 1037, and 1039.
- **Note**: Equations `(7k)` and `(18)` bound $e^{-2\xi \theta_m} - e^{-2\xi}$ (where $\theta_m = \frac{m}{2}(1 - e^{-2/m})$) by $\frac{4 - \theta_m^2}{4e\theta_m}$. Because $\theta_m \to 1$ as $m \to \infty$, this upper bound converges to $\frac{3}{4e} > 0$ rather than $0$, so it cannot establish $\lim_{s \to \infty} \|\mathcal{F}_{B,\Re}^s \phi_2 - \phi_2\|_\infty = 0$. (In addition, intermediate displays in Example 3 write $\Re_m$ and $m$ instead of $S_{k^2+1}$ and $k^2+1$ in the subtracted square-index sums.)
- **Counterexample and formalization**: `ErrataCounterexamples.lean` (`holhosEta_paperExpr_limit_pos`) proves $\lim_{m \to \infty} \frac{4 - \theta_m^2}{4e\theta_m} = \frac{3}{4e} > 0$. Applying Holhoş's inequality `(7g)` to $2\xi$ and $\theta_m$ yields the sharp bound $e^{-2\xi \theta_m} - e^{-2\xi} \le \frac{1 - \theta_m^2}{2e\theta_m} \to 0$ ([`SzaszOperators.lean`](Papers/arxiv_2510_12568/SzaszOperators.lean), `holhosEta_exp_sub_le`), which proves Example 3 in [`SummabilityExamples.lean`](Papers/arxiv_2510_12568/SummabilityExamples.lean) (`tendsto_example3_abelBorel`).

### 4. Uniform Lower Bound $\mu(t) \ge 1/4$ and Rate Formulation in Section 5

- **Source location**: Section 5, Theorem `\label{rate1}` (`main.tex`, lines 1124–1184) and Theorem `\label{rate2}` (`main.tex`, lines 1188–1317).
- **Discrepancies**:
  1. Both theorems set $\delta = \sqrt{\|\Re_m(\mu)\|_\infty}$ with $\mu(t) = \sup_{\xi \ge 0} (e^{-t} - e^{-\xi})^2$. Since $\mu(t) = \max(e^{-2t}, (1 - e^{-t})^2) \ge 1/4$ for all $t \ge 0$, every unital positive linear operator $\Re_m$ satisfies $\|\Re_m \mu\|_\infty \ge 1/4$ and $\delta \ge 1/2$ independently of $m$, $y$, and $s$ (moreover, $m$ is unbound in `\label{rate1}` and `\label{rate2}`). Consequently, hypothesis **(ii)** ($\hat{\omega}(\phi, \delta) = o(\lambda(y))$ or $o(\pi_2(s))$) cannot hold for any non-constant $\phi$ whenever $\lambda(y) \to 0$ or $\pi_2(s) \to 0$.
  2. In `\label{rate1}`, hypothesis **(i)** omits $p_m$, the conclusion writes $\frac{1}{p(y)} \|(\Re_m \phi - \phi)\frac{y^m}{m!}\|_\infty$ (omitting $\sum_{m=0}^\infty$ and $p_m$ while inserting an extraneous $m!$), and both `\label{rate1}` and `\label{rate2}` write global suprema $\max_{y>0}\{\varsigma(y),\lambda(y)\}$ and $\max_{s\ge 0}\{\pi_1(s),\pi_2(s)\}$ rather than pointwise maxima.
- **Counterexample and formalization**: `ErrataCounterexamples.lean` (`paperMuVal_eq_ciSup`, `one_fourth_le_paperMuVal`, `one_fourth_le_norm_unital_paperMu`) proves $\mu(t) \ge 1/4$ for all $t \ge 0$ and $\sqrt{\|T \mu\|_\infty} \ge 1/2$ for every unital positive linear operator $T : C_\ast[0, \infty) \to_+ B_\ast[0, \infty)$. In [`RatesOfConvergence.lean`](Papers/arxiv_2510_12568/RatesOfConvergence.lean) (`isLittleO_powerSeries_korovkin_rate` and `isLittleO_integral_powerSeries_korovkin_rate`), both theorems are repaired using the $\xi$-dependent second exponential moment scale `expKorovkinScale` on the averaged operators `powerSeriesOpAvg` and `integralPowerSeriesOp`, together with pointwise `max`.

### 5. Minor Typographical Index/Argument Misprints

- In Section 4, equation `(3)` (`main.tex`, line 497) writes $\Re_m(\phi(y);\xi)$ instead of $(\Re_m \phi)(\xi)$, and lines 730–762 in the proof of Theorem `\label{theorem1}` write $(\mathcal{V}_{P,\Re}^y \phi_\nu)(y)$ instead of $(\mathcal{V}_{P,\Re}^y \phi_\nu)(\xi)$ along with an extraneous factor $m$ in line 730. These are resolved in [`IntegralSummabilityKorovkin.lean`](Papers/arxiv_2510_12568/IntegralSummabilityKorovkin.lean).

## Source & Attribution

- **Title**: *On Korovkin-type theorems including exponential test functions on infinite intervals through power series convergence*
- **Author(s)**: Dilek Söylemez, Mehmet Ünver
- **Copyright**: Copyright © 2025 Dilek Söylemez, Mehmet Ünver (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2510.12568 (`arXiv:2510.12568`); arXiv math.FA (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Mathematical Summary

All definitions, propositions, theorems, corollaries, and illustrative examples in `main.tex` (`arXiv:2510.12568`) are formalized under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with repairs and concrete counterexamples where source displays require correction (see `## Formalization Notes`).

### Module Map

- [`PowerSeriesMethod.lean`](Papers/arxiv_2510_12568/PowerSeriesMethod.lean): Power series summability methods $P_\rho$, Boos's regularity characterization, Abel and Borel summability methods, and an explicit nonnegative sequence that is Abel convergent to $1$ yet fails Borel convergence.
- [`FunctionSpaces.lean`](Papers/arxiv_2510_12568/FunctionSpaces.lean): The Banach lattices $B[0, \infty)$, $B_\ast[0, \infty)$, and $C_\ast[0, \infty)$, completeness of $B_\ast[0, \infty)$ (Section 2, Proposition `pro1`), exponential test functions $\varphi_\nu(t) = e^{-\nu t}$ ($\nu = 0, 1, 2$), continuous extension to $[0, 1]$ via $u = e^{-t}$, and quadratic oscillation bounds.
- [`PowerSeriesKorovkin.lean`](Papers/arxiv_2510_12568/PowerSeriesKorovkin.lean): Classical Boyanov–Veselinov exponential Korovkin theorem (`boyanov`), power series Korovkin approximation theorem (`theorem2`), and its Borel summability corollary (Section 3).
- [`SzaszOperators.lean`](Papers/arxiv_2510_12568/SzaszOperators.lean): Szász–Mirakjan positive linear operators $S_n : C_\ast[0, \infty) \to_+ C_\ast[0, \infty)$, exact exponential moment formulas, Holhoş uniform exponential error bounds, and the alternating-sign operator sequence $\mathcal{L}_m = (1 + (-1)^m) S_{m+1}$ from Example 1 (Section 3).
- [`IntegralSummabilityKorovkin.lean`](Papers/arxiv_2510_12568/IntegralSummabilityKorovkin.lean): Nonnegative regular integral summability methods $\mathcal{F}$, averaged positive linear operators $\mathcal{V}_{P,\Re}^y$ and $\mathcal{F}_{P,\Re}^s$ (Section 4, Proposition 2), exponential Korovkin approximation via integral summability of Borel-type power series methods (`theorem1`), and the general Abel–Borel convergence result for Example 2 (`example2`).
- [`SummabilityExamples.lean`](Papers/arxiv_2510_12568/SummabilityExamples.lean): A $[1, 2]$-valued sequence that is Abel convergent to $1$ yet not Borel convergent (completing Example 2) and the square-index zeroed Szász–Mirakjan operators from Example 3 (`exmp3`, Section 4).
- [`RatesOfConvergence.lean`](Papers/arxiv_2510_12568/RatesOfConvergence.lean): Compact-interval and exponential moduli of continuity $\omega(\varphi, \delta)$ and $\hat{\omega}(\varphi, \delta)$ (Section 5, `(sur-mod)`–`(5h)`) and repaired quantitative rate-of-convergence theorems (`rate1` and `rate2`).
- [`RateWitnesses.lean`](Papers/arxiv_2510_12568/RateWitnesses.lean): Quantitative $O(1/(m+1))$ Szász–Mirakjan bounds and concrete non-vacuity rate witnesses for Examples 1 and 3 satisfying all hypotheses of the repaired Section 5 rate theorems.
- [`ErrataCounterexamples.lean`](Papers/arxiv_2510_12568/ErrataCounterexamples.lean): Compiling counterexamples on genuine carriers for the source statement discrepancies documented in `## Formalization Notes`.
