# Formalization of `arXiv:2502.04664v1`

Formalization in Lean 4 of Chen Fan, Mark Schmidt, and Christos Thrampoulidis,
*"Implicit Bias of Spectral Descent and Muon on Multiclass Separable Data"* (`arXiv:2502.04664v1`).

## Formalization Notes

This document records nine mathematical discrepancies identified during the Lean 4 formalization of
Chen Fan, Mark Schmidt, and Christos Thrampoulidis, *"Implicit Bias of Spectral Descent and Muon
on Multiclass Separable Data"* (`arXiv:2502.04664v1`, `main.tex`).
Every discrepancy below is minor and locally repairable without affecting the main convergence
theorems and rates, each counterexample is verified in Lean 4 under standard Lean axioms in
`Papers/arxiv_2502_04664/Witnesses.lean`, and the sharp amended statements and all downstream
theorems are formalized and proved in `Papers/arxiv_2502_04664/`.

1. **Schedule lookback indexing in `ass:learning_rate_2`** (`main.tex:286`, `arXiv:2502.04664v1`)
   - *Source statement*: Requires $\sum_{s=0}^t \beta^s (e^{c_1 \sum_{\tau=1}^s \eta_{s-\tau}} - 1) \le c_2 \eta_t$ for all $t \ge t_0$.
   - *Discrepancy*: Indexing the inner sum by $\eta_{s-\tau}$ fixes the $s = 1$ summand to the positive constant $\beta (e^{c_1 \eta_0} - 1)$, while $c_2 \eta_t \to 0$ as $t \to \infty$, so even $\eta_t = (t+2)^{-1/2}$ fails the literal condition.
   - *Counterexample theorem*: `Papers.arxiv_2502_04664.erratum_assLR2Lit_false` (`Witnesses.lean`).
   - *Repair & downstream impact*: `AssLR2` (`Objectives.lean`) replaces $\eta_{s-\tau}$ with $\eta_{t-\tau}$ (matching how the condition is applied in the EMA proofs at `main.tex:1548`, `1888`, `1947` and in Zhang et al., Lemma C.1), and `powerLR_satisfies_assLR2` (`NMD.lean`) proves `AssLR2` for every polynomial schedule $\eta_t = c / (t + 2)^a$ with $c > 0$ and $0 < a \le 1$.

2. **Missing $(k - 1)$ factor in PairLogLoss Lipschitz bound `lem:l_pll_fast_bound`** (`main.tex:1777-1783`, `arXiv:2502.04664v1`)
   - *Source statement*: Claims $|\mathcal{L}_{\mathrm{pll}}(\mathbf{W}) - \mathcal{L}_{\mathrm{pll}}(\mathbf{W}_0)| \le 2 B \|\mathbf{W} - \mathbf{W}_0\|$ for arbitrary class count $k$.
   - *Discrepancy*: Unlike cross-entropy loss, each sample in PairLogLoss sums $(k - 1)$ binary logistic terms, so the tight Lipschitz bound carries a factor $(k - 1)$.
   - *Counterexample theorem*: `Papers.arxiv_2502_04664.erratum_pll_fast_bound_false` (at $k = 4, n = 4, d = 4, B = 1$; `Witnesses.lean`).
   - *Repair & downstream impact*: `abs_pllLoss_sub_le` (`PairLogLoss.lean`) proves $|\mathrm{pllLoss}(\mathbf{W}) - \mathrm{pllLoss}(\mathbf{W}_0)| \le 2 (k - 1) B \|\mathbf{W} - \mathbf{W}_0\|$, and `pllLoss_nsd_marginGap` / `pllLoss_nsd_marginGap_rates` incorporate this bound into the convergence constants without changing the asymptotic rates.

3. **Missing step-size factor $\eta$ in `lem:G_ratio_pll` exponent** (`main.tex:1740`, `arXiv:2502.04664v1`)
   - *Source statement*: Claims $\mathcal{G}_{\mathrm{pll}}(\mathbf{W} - \psi \eta \mathbf{\Delta}) / \mathcal{G}_{\mathrm{pll}}(\mathbf{W}) \le e^{2 B \psi \|\mathbf{\Delta}\|} + 2$ for $\psi \in [0, 1]$, omitting $\eta$ in the exponent (as well as writing $\|\Delta \mathbf{W}\|$).
   - *Discrepancy*: Without $\eta$ in the exponent, the inequality fails for large step size $\eta$ at a large-margin iterate $\mathbf{W}$.
   - *Counterexample theorem*: `Papers.arxiv_2502_04664.erratum_pll_G_ratio_false` (`Witnesses.lean`).
   - *Repair & downstream impact*: `pllProxy_sub_smul_le` and `pllProxy_sub_smul_le_repaired` (`PairLogLoss.lean`) prove the sharp inequality with exponent $2 B \psi \eta \|\mathbf{\Delta}\|$, powering the PairLogLoss descent and margin-gap theorems.

4. **Primal vs. dual norm in `lem:PLL G and gradient`** (`main.tex:1677-1682`, `arXiv:2502.04664v1`)
   - *Source statement*: Writes $2 B \cdot \mathcal{G}_{\mathrm{pll}}(\mathbf{W}) \ge \|\nabla \mathcal{L}_{\mathrm{pll}}(\mathbf{W})\| \ge \gamma \cdot \mathcal{G}_{\mathrm{pll}}(\mathbf{W})$ using the primal norm $\|\cdot\|$.
   - *Discrepancy*: The gradient-norm lower bound holds for the dual norm $\|\cdot\|_*$ (as used in the steepest-descent first-order term), and fails in general for the primal norm (e.g., $\ell_\infty$ max norm vs. $\ell_1$ dual norm).
   - *Counterexample theorem*: `Papers.arxiv_2502_04664.erratum_pll_gradient_norm_false` (`Witnesses.lean`).
   - *Repair & downstream impact*: `pll_G_and_gradient_repaired` (`PairLogLoss.lean`) states both inequalities for the dual norm `nk.dual.eval (pllGrad data W)` (while `dual_pllGrad_le_two_mul_pllProxy` proves the $2 B$ upper bound via $\|\cdot\|_{1,1}$).

5. **Moment exponent $\beta_1$ vs. $\beta_2$ in step `(e)` of `lem:adam_intermediate_bound`** (`main.tex:1955, 1997`, `arXiv:2502.04664v1`)
   - *Source statement*: Bounds the bias-correction residual by $4 \sqrt{\beta_1^{t+1} / (1 - \beta_2^{t+1})} \|\nabla \mathcal{L}(\mathbf{W}_t)\|_{1,1}$, claiming via step `(e)` that $1 - \sqrt{1 - \beta_2^{t+1}} \le \beta_1^{(t+1)/2}$.
   - *Discrepancy*: Under the standing regime $0 \le \beta_1 \le \beta_2 < 1$, when $\beta_1 < \beta_2$, $\beta_2^{t+1}$ dominates $\beta_1^{(t+1)/2}$ for large $t$, so step `(e)` and its bound fail for every sufficiently large $t$.
   - *Counterexample theorem*: `Papers.arxiv_2502_04664.erratum_adam_intermediate_bound_step_false` (at $\beta_1 = 1/100, \beta_2 = 1/2$; `Witnesses.lean`).
   - *Repair & downstream impact*: `adam_intermediate_bound` (`AdamMoments.lean`) replaces $\beta_1^{t+1}$ in that factor with $\beta_2^{t+1}$ (and `adam_intermediate_bound_eq` recovers $\beta_1^{t+1}$ when $\beta_1 = \beta_2$), while `adamTA`, `adam_descent_recursion`, `adam_descent` (`AdamMoments.lean`), `adam_unnormMargin` (`AdamConvergence.lean`), and `adam_marginGap_general`, `adam_marginGap_rates`, and `adam_marginGap_rates_of_small_init` (`AdamRates.lean`) carry out the full Adam descent and four-regime rate proofs with $\beta_2$.

6. **Threshold coefficient in Adam weight-norm bound `lem:adam_weight`** (`main.tex:2068, 2077-2080`, `arXiv:2502.04664v1`)
   - *Source statement*: Assumes $\mathcal{L}(\mathbf{W}_t) \le 1 / \sqrt{4 B^2 + \alpha_V \eta_0}$ and applies $\mathbf{V}_t[c,j] \le \nabla\mathcal{L}(\mathbf{W}_t)[c,j]^2 + \alpha_V \eta_0 \mathcal{G}(\mathbf{W}_t)^2 \le (4 B^2 + \alpha_V \eta_0)\mathcal{L}(\mathbf{W}_t)^2 \le 1$ (using a linear-in-$\alpha_V$ error term for $\mathbf{V}_t$ whereas `lem:second_G` bounds $|\sqrt{\mathbf{V}_t} - \sqrt{1 - \beta_2^{t+1}}|\nabla\mathcal{L}||$ by $\alpha_V \sqrt{\eta_t}\mathcal{T}_c$, giving $\alpha_V^2 \eta_0 (2\mathcal{L})^2 = 4 \alpha_V^2 \eta_0 \mathcal{L}^2$ on $\mathbf{V}_t$).
   - *Discrepancy*: For $\alpha_V \ge 1$ ($B > 0, \eta_0 > 0$), $4 B^2 + \alpha_V \eta_0 < 4 B^2 + 4 \alpha_V^2 \eta_0$, and the smaller threshold does not enforce $\mathbf{V}_t \le 1$.
   - *Counterexample theorem*: `Papers.arxiv_2502_04664.erratum_adam_weight_coeff_false` (`Witnesses.lean`).
   - *Repair & downstream impact*: `adam_weight_entryMaxNorm_le` (`AdamConvergence.lean`) uses the sharp threshold $\mathcal{L}(\mathbf{W}_t) \le 1 / \sqrt{4 B^2 + 4 \alpha_V^2 \eta_0}$ without affecting `adam_marginGap_general` or `adam_marginGap_rates`.

7. **Missing $t \ge t_0$ guard in the NMD $\|\mathbf{\Omega}_t\|_{1,1}$ lemma** (`main.tex:461, 1551`, `arXiv:2502.04664v1`)
   - *Source statement*: States $\|\mathbf{\Omega}_t\|_{1,1} \le 2 B \beta_1^{t/2} \mathcal{G}(\mathbf{W}_t) + 2 \alpha_M d \eta_t \mathcal{G}(\mathbf{W}_t)$ for all $t \ge 0$ (and `main.tex:1551` drops the $t \ge t_0$ restriction inherited from `lem:first_G_main_app`).
   - *Discrepancy*: Because `AssLR2` only provides $(t_0, c_2)$ holding for $t \ge t_0$, the bound can fail at early steps ($t = 1 < t_0$) on valid `AssLR1` + `AssLR2` schedules.
   - *Counterexample theorem*: `Papers.arxiv_2502_04664.erratum_nmd_omega_t0_false` (`Witnesses.lean`).
   - *Repair & downstream impact*: `nmd_omega_entryL1Norm_bound` (`NMD.lean`) adds the $t \ge t_0$ condition (`0 < t₀` from `AssLR2`), which suffices for `nmd_unnormMargin`, `nmd_marginGap_general`, and `nmd_marginGap_rate`.

8. **Order of second-order Taylor remainder in `eq:loss taylor main` and `lem:hessian`** (`main.tex:298, 991`, `arXiv:2502.04664v1`)
   - *Source statement*: Writes the second-order Taylor expansion of $\mathcal{L}(\mathbf{W} + \mathbf{\Delta})$ with remainder $o(\|\mathbf{\Delta}\|^3)$.
   - *Discrepancy*: Cross-entropy loss generally has a nonzero third directional derivative, so the quadratic Taylor remainder is $O(\|\mathbf{\Delta}\|^3)$ (and $o(\|\mathbf{\Delta}\|^2)$) rather than $o(\|\mathbf{\Delta}\|^3)$.
   - *Counterexample theorem*: `Papers.arxiv_2502_04664.erratum_ceLoss_taylor_not_littleO_cube` (`Witnesses.lean`).
   - *Repair & downstream impact*: `ceLoss_taylor_cubic_bound`, `ceLoss_taylor_isBigO_cube`, and `ceLoss_taylor_isLittleO_sq` (`SoftmaxAndLoss.lean`) establish the exact cubic remainder bound `O(‖Δ‖^3)` and `o(‖Δ‖^2)`, while the descent proofs rely on the exact Lagrange second-order form `ceLoss_taylor_lagrange` (`eq:taylor_eq1`).

9. **Missing $1/2$ factor on the Hessian term in `eq:pll taylor`** (`main.tex:1651`, `arXiv:2502.04664v1`)
   - *Source statement*: Omits the factor $1/2$ in front of the second-order sum for PairLogLoss.
   - *Discrepancy*: Without $1/2$, the remainder carries half the Hessian quadratic form and fails to be $o(\|\mathbf{\Delta}\|^2)$ (and hence $o(\|\mathbf{\Delta}\|^3)$).
   - *Counterexample theorem*: `Papers.arxiv_2502_04664.erratum_pll_taylor_half_factor` (`Witnesses.lean`).
   - *Repair & downstream impact*: `pllLoss_taylor_lagrange` (`PairLogLoss.lean`) restores the $1/2$ factor in the Lagrange remainder identity used in `pllLoss_nsd_descent`.

## Source & Attribution

- **Title**: *Implicit Bias of Spectral Descent and Muon on Multiclass Separable Data*
- **Author(s)**: Chen Fan, Mark Schmidt, Christos Thrampoulidis
- **Copyright**: Copyright © 2025 Chen Fan, Mark Schmidt, Christos Thrampoulidis (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2502.04664 (`arXiv:2502.04664v1`); arXiv cs.LG (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- Every declaration lives in `namespace Papers.arxiv_2502_04664` (or reuses shared carriers in `PaperLib` and `TauCeti`) and uses only **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`).
- All compiled definitions, assumptions, lemmas, theorems, and corollaries in `main.tex` (`arXiv:2502.04664v1`) are formalized and proved. Nine minor, locally repairable mathematical discrepancies identified in intermediate source statements/equations are witnessed by standard-Lean-axioms counterexamples in `Papers/arxiv_2502_04664/Witnesses.lean` and paired with their sharp amended statements in `## Formalization Notes`.
- Sections 6 (`sec:main_exp`, empirical plots including two-layer neural network experiments) and Appendix A (`sec:add_exp`, additional experimental plots), as well as prose discussion in `sec:related work` and `sec:main_conc`, contain no mathematical theorem/lemma statements.

## Module Map

- Shared matrix $\ell_p$ / Schatten-$p$ norm duality prerequisite:
  `PaperLib/Analysis/Matrix/MatrixLPDuality.lean` (`entryLPNorm`, `schattenLPNorm`, `isDualNormPair_entryLPNorm`, `isDualNormPair_schattenLPNorm`, `entryMaxNorm_le_schattenLPNorm`, `schattenLPNorm_le_entryL1Norm`).
- Paper root export: `Papers/arxiv_2502_04664.lean`.
- `Papers/arxiv_2502_04664/Defs.lean`: `Dataset`, logits and margins (`logit`, `logitDiff`, `unnormMargin`), unified norm selector `MatrixNormKind` (entrywise `entryLP` and Schatten `schattenLP`, specialized to SignGD, NGD, and Muon/SpectralGD), `maxMargin`, and sandwich inequalities.
- `Papers/arxiv_2502_04664/Objectives.lean`: cross-entropy (`ceProb`, `ceLoss`, `ceGrad`, `ceProxy`, classwise `ceProxyClass`, `ceWrongClass`, `cePairClass`), exponential loss (`expLoss`, `expGrad`, `expProxy`), PairLogLoss (`pllLoss`, `pllGrad`, `pllProxy`), convexity, assumptions (`AssSep`, `AssDataBound`, `AssLR1`, `AssLR2`, `AssAdamInit`), steepest-descent LMO characterization (`IsSteepestStep`), and algorithm trajectories (`IsNSDTraj`, `IsNMDTraj`, `AdamTraj`, `signGDStep`, `ngdStep`, `spectralGDStep`).
- `Papers/arxiv_2502_04664/SoftmaxAndLoss.lean`: `lem:CE logit loss properties`, `lem:hessian` / `eq:taylor_eq1` (`ceLoss_taylor_lagrange`, `ceLoss_taylor_isBigO_cube`, `ceLoss_taylor_isLittleO_sq`), `lem:trivial softmax` (`sum_softmax_mul_one_sub_le`), `lem:hessian_bound` & `lem: hessian_bound_ready` (`quadratic_softmaxCov_le`, `quadratic_mulVec_softmaxCov_le`), `lem:unified_helper`, `lem:G and gradient` (`maxMargin_mul_ceProxy_le_dual_ceGrad`, `dual_ceGrad_le_two_mul_ceProxy`), `lem:l_fast_bound` (`abs_ceLoss_sub_le`), `lem:G and L`, `lem:sep`, and `lem:G_ratio`.
- `Papers/arxiv_2502_04664/NSD.lean`: polynomial schedules `powerLR` (`AssLR1` and partial-sum bounds), `lem:nsd_descent`, `lem:nsd_unnormalized_margin`, `lem:nsd_Wt`, `thm:nsd` (`nsd_marginGap_general`), `cor:nsd` (`nsd_main` and unified four-regime `nsd_marginGap_rates`).
- `Papers/arxiv_2502_04664/NMD.lean`: `powerLR_satisfies_assLR2`, `lem:first_order_muon` (`nmd_first_order_bound`), `lem:first_G_main` / `lem:first_G_main_app` (`nmd_momentum_entry_bound`), `nmd_omega_entryL1Norm_bound`, `lem:NMD_unnormalized_margin` (`nmd_unnormMargin`), and NMD margin-gap theorem (`nmd_marginGap_general`, `nmd_marginGap_rate`).
- `Papers/arxiv_2502_04664/AdamMoments.lean`: `lem:iter_bound` (`adam_iter_bound`, `adamDir_entryMaxNorm_le`), `lem:first_G_adam` (`adam_first_moment_bound`), `lem:second_G` (`adam_second_moment_sq_bound`, `adam_second_moment_bound`), `lem:adam_intermediate_bound` (`adam_intermediate_bound`, `adam_intermediate_bound_eq`), and `lem:adam_descent` (`adam_descent_recursion`, `adam_descent`).
- `Papers/arxiv_2502_04664/ExpLoss.lean`: exponential-loss analogues (`expLoss_hessian_bound`, `expProxy_sub_smul_le`, `expLoss_nsd_descent`, `expLoss_nsd_unnormMargin`, `expLoss_nsd_marginGap`, and four-regime `expLoss_nsd_marginGap_rates`).
- `Papers/arxiv_2502_04664/PairLogLoss.lean`: PairLogLoss analogues (`pll_G_and_gradient_repaired`, `pllLoss_taylor_lagrange`, `pllLoss_hessian_bound`, `pllLoss_le_two_mul_pllProxy_of_pllLoss_le`, `pllProxy_sub_smul_le_repaired`, `abs_pllLoss_sub_le`, `pllLoss_nsd_descent`, `pllLoss_nsd_unnormMargin`, `pllLoss_nsd_marginGap`, and four-regime `pllLoss_nsd_marginGap_rates`).
- `Papers/arxiv_2502_04664/AdamConvergence.lean`: `lem:adam_unnormalized_margin` (`adam_unnormMargin`) and `lem:adam_weight` (`adam_weight_entryMaxNorm_le`).
- `Papers/arxiv_2502_04664/AdamRates.lean`: `thm:adam` (`adam_marginGap_general`) and `cor:adam` (`adam_marginGap_rates`, `adam_marginGap_rates_of_small_init`).
- `Papers/arxiv_2502_04664/Witnesses.lean`: joint non-vacuity witness (`joint_witness_nonvacuous`) on non-degenerate 3-class linearly separable data and the nine standard-Lean-axioms formalization notes disproof theorems (`erratum_*`).
