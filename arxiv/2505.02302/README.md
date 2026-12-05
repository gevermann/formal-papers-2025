# Modelling with Given Reliability and Accuracy in $L_p(T)$ (`arXiv:2505.02302`)

Lean 4 formalization of Oleksandr Mokliachuk, *Modelling with given reliability and accuracy in the space $L_p(T)$ of stochastic processes from $Sub_\varphi(\Omega)$ decomposable in series with independent elements* (`arXiv:2505.02302`; *Applied Statistics. Actuarial and Financial Mathematics*, No. 2, 13–23, 2012).

## Scope & Verification

- **Axioms**: Every definition, theorem, lemma, and counterexample in this formalization is proved unconditionally under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s and zero extra axioms.
- **Coverage**: All compiled definitions (Definitions 1–7) and all compiled theorems (Theorems 1–11) of `Mokliachuk_Appl_Stat-ArXiv-2025.tex` are formalized on canonical `Mathlib`, `TauCeti`, and `PaperLib` carriers (`ProbabilityTheory.HasSubPhiMGF`, `ProbabilityTheory.subPhiENorm`, `ProbabilityTheory.subPhiLegendre`, `ProbabilityTheory.IsConvOrder`, `ProbabilityTheory.HasSubgaussianMGF`, `MeasureTheory.integral`, and `intervalIntegral`).
- **Source repairs & clarifications**: Theorems 4, 7, 9, and 10 include the Young–Fenchel branch condition $1 \le \beta \ln(2/\alpha)$ for the piecewise Orlicz generator, and Section 4 theorems (Theorems 9, 10, and 11) incorporate sharp mathematical repairs for constant, sign, and exponent discrepancies in the source formulas; genuine-carrier counterexamples, convention clarifications, and full details are documented in `## Formalization Notes` and formalized in `Papers/arxiv_2505_02302/ErrataCounterexamples.lean`.

## Module Map

All public declarations live in `namespace Papers.arxiv_2505_02302` and are re-exported by `Papers/arxiv_2505_02302.lean`:

| Module | Paper correspondence | Key declarations |
|:--- |:--- |:--- |
| `Papers/arxiv_2505_02302/Defs.lean` | Definitions 1–7 (Sec. 1, 3, 4) | `IsSubGaussianRV`, `subGaussianStd`, `IsNOrliczFunction`, `HasOrliczDensity`, `youngFenchel`, `MemSubPhi`, `tauPhi`, `ApproxInLpMeasure`, `ApproxInLp`, `seriesModel`, `IsFredholmEigenpair`, `karhunenLoeveModel`, `powerOrliczGen`, `piecewisePowerOrliczGen` |
| `Papers/arxiv_2505_02302/ExponentialTail.lean` | Theorems 1 & 2 (Sec. 1) | `theorem_1_kozachenko_kamenshchikova`, `theorem_1_kozachenko_kamenshchikova_zero`, `theorem_2_general_lp_approx`, `theorem_2_general_lp_approx_of_le_div_rpow`, `theorem_2_general_lp_approx_zero`, `theorem_2_general_lp_approx_interval` |
| `Papers/arxiv_2505_02302/SeriesModels.lean` | Theorem 6 & series bounds (Sec. 3) | `theorem_6_buldygin_kozachenko_conv_s`, `subPhiENorm_tsum_le`, `tauPhi_tsum_rpow_le`, `series_error_tauPhi_rpow_le`, `series_error_tauPhi_rpow_le_of_summable` |
| `Papers/arxiv_2505_02302/SpecificGenerators.lean` | Theorems 3, 4, 5, 7, 8 (Sec. 2–3) | `isNOrliczFunction_powerOrliczGen`, `youngFenchel_powerOrliczGen`, `isNOrliczFunction_piecewisePowerOrliczGen`, `youngFenchel_piecewisePowerOrliczGen`, `theorem_3_power_orlicz_approx`, `theorem_4_piecewise_orlicz_approx`, `theorem_5_series_general_approx`, `theorem_7_series_piecewise_approx`, `theorem_8_series_power_approx` |
| `Papers/arxiv_2505_02302/KarhunenLoeve.lean` | Theorems 9, 10, 11 (Sec. 4) | `kl_coeff_diff_sq_le`, `kl_coeff_diff_rpow_le`, `mercer_diag_term_ge`, `theorem_9_karhunen_loeve_piecewise`, `theorem_10_karhunen_loeve_mercer`, `theorem_11_karhunen_loeve_power`, `karhunenLoeve_nonvacuity_witness` |
| `Papers/arxiv_2505_02302/ErrataCounterexamples.lean` | Formalization notes counterexamples (Sec. 4) | `erratum_thm9_missing_factor_two`, `erratum_thm10_negative_eigenfunction`, `erratum_thm11_eigenvalue_exponent` |

## Formalization Notes

The notes below record mathematical discrepancies and convention clarifications identified during the formalization of Oleksandr Mokliachuk, *Modelling with given reliability and accuracy in the space $L_p(T)$ of stochastic processes from $Sub_\varphi(\Omega)$ decomposable in series with independent elements* (`arXiv:2505.02302`, `Mokliachuk_Appl_Stat-ArXiv-2025.tex`). The Section 4 repairs are accompanied by compiling counterexamples in `Papers/arxiv_2505_02302/ErrataCounterexamples.lean` and proved repairs in `Papers/arxiv_2505_02302/KarhunenLoeve.lean` under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

### 1. Missing factor of $2$ in Theorems 9 and 10 and sign assumption in Theorem 10

- **Source location**: `Mokliachuk_Appl_Stat-ArXiv-2025.tex`, Section 4, Theorem 9 (lines 373–376 and proof lines 396–400) and Theorem 10 (lines 410–414 and proof lines 434–439).
- **Note**:
  1. In the proof of Theorem 9 (lines 396–400), the $k$-th Karhunen–Loève coefficient difference is split into two parts,
     $$\frac{a_k(t)}{\sqrt{\lambda_k}} - \frac{\hat{a}_k(t)}{\sqrt{\hat{\lambda}_k}} = \frac{a_k(t) - \hat{a}_k(t)}{\sqrt{\lambda_k}} + \hat{a}_k(t)\left(\frac{1}{\sqrt{\lambda_k}} - \frac{1}{\sqrt{\hat{\lambda}_k}}\right),$$
     and the squared $\tau_\varphi$-norm bound applies $(u + v)^2 \le u^2 + v^2$ (treating two sums over the same random variables $\xi_1, \dots, \xi_N$ as independent) instead of $(u + v)^2 \le 2(u^2 + v^2)$, omitting the factor $2$ in front of the finite-sum error term in Theorems 9 and 10.
  2. In Theorem 10 (lines 410 and 434), replacing $a_k^2(t) / \lambda_k$ by $(\hat{a}_k(t) - \delta_k(t))^2 / (\hat{\lambda}_k + \eta_k)$ where $\delta_k(t) = |a_k(t) - \hat{a}_k(t)|$ requires $\delta_k(t) \le \hat{a}_k(t)$ (in particular $\hat{a}_k(t) \ge 0$); when $\hat{a}_k(t) < 0$, $(\hat{a}_k(t) - \delta_k(t))^2$ can strictly exceed $a_k^2(t)$, making $B(t, t) - \sum_{k=1}^N (\hat{a}_k(t) - \delta_k(t))^2 / (\hat{\lambda}_k + \eta_k)$ negative. Additionally, pulling $\tau^2$ out of the $(\cdot)^{p/2}$ integrand in line 427 yields $(\tau^2)^{p/2} = \tau^p$ rather than $\tau^{p/2}$ (line 410).
- **Counterexamples**:
  - `erratum_thm9_missing_factor_two` (`Papers/arxiv_2505_02302/ErrataCounterexamples.lean`): on the Rademacher probability space with $\gamma = 3$, $p = 2$, $N = 1$, $T = 1$, $\lambda_1 = 1$, $\hat{\lambda}_1 = 4$ ($\eta_1 = 3$), $a_1(t) = 2$, $\hat{a}_1(t) = 1$ ($\delta_1(t) = 1$), the true integrated squared $\tau_\varphi$-error is $\frac{9}{4}\tau^2$, whereas the unscaled formula in Theorem 9 evaluates to $\frac{5}{4}\tau^2 < \frac{9}{4}\tau^2$.
  - `erratum_thm10_negative_eigenfunction` (`Papers/arxiv_2505_02302/ErrataCounterexamples.lean`): with $a_1(t) = -9$, $\hat{a}_1(t) = -10$ ($\delta_1(t) = 1$), $\lambda_1 = \hat{\lambda}_1 = 1$ ($\eta_1 = 0$), and $B(t, t) = 81$, the bracketed integrand in Theorem 10 equals $-39 < 0$ while the true squared $\tau_\varphi$-error is $\tau^2 > 0$.
- **Formalization**: Proved in `theorem_9_karhunen_loeve_piecewise` and `theorem_10_karhunen_loeve_mercer` (`Papers/arxiv_2505_02302/KarhunenLoeve.lean`) with the factor $2$ multiplying the finite-sum error term, the condition $\delta_k(t) \le \hat{a}_k(t)$, and the prefactor $\tau^p$.

### 2. Eigenvalue exponents, absolute values, and $2^{\gamma - 1}$ factor in Theorem 11

- **Source location**: `Mokliachuk_Appl_Stat-ArXiv-2025.tex`, Section 4, Theorem 11 (lines 448–451).
- **Note**: In Theorem 11 ($1 < \gamma < 2$), the Karhunen–Loève expansion terms have coefficients $a_k(t) / \sqrt{\lambda_k}$, so applying Theorem 8 ($s = \gamma$) raises $\sqrt{\lambda_k}$ to power $\gamma$, producing half-integer exponents $(\hat{\lambda}_k - \eta_k)^{\gamma/2}$, $(\hat{\lambda}_k(\hat{\lambda}_k - \eta_k))^{\gamma/2}$, and $\lambda_k^{\gamma/2}$ (with $\hat{\lambda}_k - \eta_k$ in place of $\lambda_k - \eta_k$, which can vanish or be negative when $\hat{\lambda}_k \ge 2\lambda_k$), absolute values $|a_k(t)|^\gamma$ and $|\hat{a}_k(t)|^\gamma$, and the convexity factor $2^{\gamma - 1}$ from $(u + v)^\gamma \le 2^{\gamma - 1}(u^\gamma + v^\gamma)$. Lines 448–451 instead write $(\lambda_k - \eta_k)^\gamma$, $(\hat{\lambda}_k(\hat{\lambda}_k - \eta_k))^\gamma$, $\lambda_k^\gamma$, and $a_k^{2\gamma}(t)$ without the $2^{\gamma - 1}$ factor.
- **Counterexample**: `erratum_thm11_eigenvalue_exponent` (`Papers/arxiv_2505_02302/ErrataCounterexamples.lean`) exhibits $\gamma = 3/2$, $\lambda_1 = 1$, $\hat{\lambda}_1 = 2$ ($\eta_1 = 1$), where $\lambda_1 - \eta_1 = 0$ makes $(\lambda_1 - \eta_1)^\gamma = 0$, and $\lambda_1 = 1$, $\hat{\lambda}_1 = 4$ ($\eta_1 = 3$), where $\lambda_1 - \eta_1 = -2 < 0$.
- **Formalization**: Proved in `theorem_11_karhunen_loeve_power` (`Papers/arxiv_2505_02302/KarhunenLoeve.lean`) with the half-integer eigenvalue exponents, absolute values $|a_k(t)|^\gamma$ and $|\hat{a}_k(t)|^\gamma$, and factor $2^{\gamma - 1}$.

### 3. Young–Fenchel branch condition $1 \le \beta \ln(2/\alpha)$ in Theorems 4, 7, 9, and 10

- **Source location**: `Mokliachuk_Appl_Stat-ArXiv-2025.tex`, Section 2, Theorem 4 (and its downstream applications in Theorems 7, 9, and 10).
- **Note**: For the piecewise Orlicz generator `piecewisePowerOrliczGen` ($\gamma > 2$, with conjugate exponent $1/\beta + 1/\gamma = 1$), the Young–Fenchel transform $\varphi^*(u)$ equals $u^\beta / \beta$ only on the branch $u \ge 1$ (for $0 \le u < 1$, $\varphi^*(u)$ follows a different quadratic/linear regime). To deduce $\varphi^*((\delta / c_N)^{1/p}) \ge \ln(2/\alpha)$ from $c_N \le \delta / (\beta \ln(2/\alpha))^{p/\beta}$, the argument $(\delta / c_N)^{1/p}$ must lie in the $u \ge 1$ branch, which is guaranteed when $1 \le \beta \ln(2/\alpha)$ (automatically satisfied for all standard reliability levels $\alpha \le 2/e$, since $\beta > 1$).
- **Formalization**: `theorem_4_piecewise_orlicz_approx`, `theorem_7_series_piecewise_approx`, `theorem_9_karhunen_loeve_piecewise`, and `theorem_10_karhunen_loeve_mercer` include the explicit hypothesis `hlog : 1 ≤ β * Real.log (2 / α)` so that $(\delta / c_N)^{1/p} \ge 1$ lies in the $u^\beta / \beta$ branch of `youngFenchel (piecewisePowerOrliczGen γ)`.

### 4. Accuracy convention and explicit domain/convergence hypotheses

- **$\delta$ vs. $\delta^{1/p}$ accuracy convention (Definition 5 vs. Theorems 2–11)**: Definition 5 (and the analogous display in Section 3) defines $L_p(0, T)$ approximation with accuracy $\delta$ using the $L_p$-norm threshold $P\{(\int_0^T |X(t) - X_N(t)|^p \, dt)^{1/p} > \delta\} \le \alpha$ (formalized as `ApproxInLp` / `ApproxInLpMeasure`), whereas Theorem 1 and the proofs of Theorems 2–11 bound the $L_p^p$-integral tail $P\{\int |X(t) - X_N(t)|^p \, d\mu(t) > \delta\} \le \alpha$, which corresponds to $L_p$-norm accuracy $\delta^{1/p}$. To preserve Definition 5 verbatim while matching the exact algebraic conditions in Theorems 2–11, the formalized Theorems 2–11 conclude `ApproxInLpMeasure ... (δ ^ (1 / p))` / `ApproxInLp ... (δ ^ (1 / p))`.
- **Strict positivity $0 < c_N$ in Theorems 3–5**: `theorem_3_power_orlicz_approx`, `theorem_4_piecewise_orlicz_approx`, and `theorem_5_series_general_approx` assume $0 < c_N$ (and $0 < \alpha < 2$ where $\ln(2/\alpha) > 0$ is required) so that $(\delta / c_N)^{1/p}$ is well-defined; the degenerate case $c_N = 0$ is handled separately by `theorem_2_general_lp_approx_zero` (and folded directly into Theorems 7–11).
- **Strict eigenvalue error bound $\eta_k < \hat{\lambda}_k$ in Theorems 9–11**: `theorem_9_karhunen_loeve_piecewise`, `theorem_10_karhunen_loeve_mercer`, and `theorem_11_karhunen_loeve_power` explicitly assume $\eta_k < \hat{\lambda}_k$ for $k < N$ so that the denominators $\hat{\lambda}_k - \eta_k$ are strictly positive.
- **Externalized Karhunen–Loève and Mercer series convergence hypotheses**: In Theorems 9–11, the Karhunen–Loève series expansion $X(t) = \sum_{k} \xi_k a_k(t) / \sqrt{\lambda_k}$ (and in Theorem 10, Mercer's diagonal identity $B(t, t) = \sum_{k} a_k(t)^2 / \lambda_k$ together with its summability) are taken directly as hypotheses rather than derived internally from a separate Fredholm/Mercer spectral theorem library.

## Source & Attribution

- **Title**: *Modelling with given reliability and accuracy in the space $L_p(T)$ of stochastic processes from $Sub_\varphi(\Omega)$ decomposable in series with independent elements*
- **Author(s)**: Oleksandr Mokliachuk
- **Copyright**: Copyright © 2025 Oleksandr Mokliachuk (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2505.02302 (`arXiv:2505.02302`); *Applied Statistics. Actuarial and Financial Mathematics*. No. 2, 13–23, 2012
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.
