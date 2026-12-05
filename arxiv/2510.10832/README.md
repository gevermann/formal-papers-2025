# Formalization of `arXiv:2510.10832`

Lean 4 formalization of **Dynamic Line Ratings in AC Optimal Power Flow: Transient Temperature, Decomposition, and Large-scale Evaluation** by Baptiste Rabecq, Thomas Lee, and Andy Sun (`arXiv:2510.10832`).

## Source & Attribution

- **Title**: *Dynamic Line Ratings in AC Optimal Power Flow: Transient Temperature, Decomposition, and Large-scale Evaluation*
- **Author(s)**: Baptiste Rabecq, Thomas Lee, Andy Sun
- **Copyright**: Copyright © 2025 Baptiste Rabecq, Thomas Lee, Andy Sun (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2510.10832 (`arXiv:2510.10832`); arXiv math.OC (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Theorem Map

All mathematical definitions, assumptions, theorems, propositions, lemmas, algorithms, and repairs for minor source discrepancies in the compiled manuscript (`IEEE_main.tex`) are formalized in Lean 4 (`v4.36.0`, `module` system) under `Papers.arxiv_2510_10832`:

- [`Papers.arxiv_2510_10832.HeatBalance`](Papers/arxiv_2510_10832/HeatBalance.lean) — Section II & Appendix A (`IEEE_temperature_dynamics.tex`, `IEEE_Appendix1Proof.tex`):
  - Physical parameters and assumptions (`ass:resistivity`, `ass:constant`, `ass:lin-conv`) via `LineThermalParams`, `MultiPeriodLineThermalParams`, and `SatisfiesHeatBalanceODE` (`eq:heat_balance`).
  - `heatBalanceODE_iff_quarticDissipativeODE`, `partialFraction_quarticPoly`, `thm1_distinct_roots`, `thm1_closedFormTimeFormula` (`eq:solT`), and `thm1_closedFormSolution` (Theorem 5, `thm:tempsol`).
  - `steadyStateTemp`, `prop2_tendsto_steadyState`, `prop2_strictAnti_of_gt`, `prop2_strictMono_of_lt` (Steady-state Definition 6 & Proposition 7, `prop:time-monotonicity`).
  - `multiStepTempEvol`, `PeriodRootSystem`, `FiniteTempReformulation`, `LiteralPaperFiniteTempReformulation`, `prop3_multiStepTempEvol_iff_finiteTempReformulation` (repaired Proposition 8), `prop3_literalPaperReformulation_counterexample`, and `not_multiStepTempEvol_iff_literalPaperReformulation`.
  - Temperature feasibility models `TransientTempFeasible` ($\mathrm{Tmp}^{\mathrm{Trans}}_{ij}$, `eq:trans_model`) and `SteadyStateTempFeasible` ($\mathrm{Tmp}^{\mathrm{SS}}_{ij}$, `eq:ss_model`), `steadyStateTempFeasible_yields_transientTempFeasible`, and non-vacuity witness `exists_nonvacuous_lineThermal_witness`.
- [`Papers.arxiv_2510_10832.ACOPFModel`](Papers/arxiv_2510_10832/ACOPFModel.lean) — Section III (`IEEE_ACOPF_with_DLR.tex`):
  - Multi-period DLR-ACOPF model `ACOPFNetworkData`, `ACOPFVariables`, `IsACFeasibleAt` (`4a`–`4k`), `RmpFeasible` (`5`), `IsDLRACOPFTransientFeasible`, and `IsDLRACOPFSteadyStateFeasible` (`3`).
  - `prop4_steadyStateFeasible_to_transientFeasible` and `prop4_transient_inf_le_steadyState_inf` (Proposition 9, `prop:ss_restriction`: $v^{\mathrm{Trans}} \le v^{\mathrm{SS}}$), plus strict headroom witnesses `exists_strict_transient_headroom_flow_witness` and `exists_strict_transient_headroom_witness`.
  - Steady-state current limits (`8`–`9`): `steadyStateMaxCurrentSharp`, `steadyStateMaxCurrentLiteral`, `steadyStateTemp_iff_current_le_sharp`, `steadyStateTempFeasible_iff_current_le_sharp`, and `literal_steadyStateMaxCurrent_counterexample`, plus `exists_nonvacuous_dlrACOPF_witness`.
- [`Papers.arxiv_2510_10832.Decomposition`](Papers/arxiv_2510_10832/Decomposition.lean) — Section IV (`IEEE_decomposition.tex`):
  - Consensus split `ConsensusSplitVars`, `IsConsensusSplitFeasible`, `dlrACOPF_iff_consensusSplit` (`10`–`11`).
  - Vectorized `WithLp 2` / `PiLp 2` Hilbert carriers (`TmpProdSpace`, `RmpProdSpace`, `TempSpace`, `HSpace`, `EyRed`, `EySpace`, `ExAuxSpace`, `ExSpace`), selection operators `selectA`, `selectB`, `selectBRed`, separable sets (`ACFeasibleSet`, `DevFeasibleSet`), and `compactSeparableProblem_iff_dlrACOPF` (`12`).
  - Slack relaxation (`13`–`14`): `IsSlackRelaxationFeasible`, `slackRelaxationObj`, `paperAugLag`, `slackRelaxation_u_zero_iff_compact`.
  - Inner and outer ADMM transitions (`IsInnerAdmmStep`, `innerAdmmStep_preserves_dualInvariant`, `innerAdmmStep_uv_descent`, `IsOuterAdmmProjectedStep`, `IsOuterAdmmUnprojectedStep`), algorithm typo counterexamples (`alg_literal_dualInit_not_uStationary`, `alg2_literal_while_guard_inverted`, `alg_literal_theta_self_eq_false`), and `exists_nonvacuous_decomposition_witness`.
- [`Papers.arxiv_2510_10832.FlowHessianBounds`](Papers/arxiv_2510_10832/FlowHessianBounds.lean) — Section V & Appendix B (`IEEE_convergence_proof.tex`, `IEEE_Appendix_convergence_proof.tex`), Part 1:
  - Multi-step flow maps `multiStepFlow`, `multiStepTempEvol_iff_eq_multiStepFlow`, and Hessian bounds `paperMDelta`, `sharpMDelta`, `paperCDelta`, `sharpCDelta`.
  - Repairs for Lemma 14 (`lem:single-period`) and Lemma 10 (`thm:Hessian`): `lem10_singlePeriod_counterexample`, `lem10_singlePeriod_sharp`, `lem5_uniformHessian_counterexample`, and `lem5_uniformHessian_sharp`.
  - Temperature block LICQ and KKT necessity: `tmpNonlinearProgram`, `tmpBlock_hasLICQ`, and `tmpBlock_exists_isKKTPoint_of_isLocalMinOn`.
- [`Papers.arxiv_2510_10832.Convergence`](Papers/arxiv_2510_10832/Convergence.lean) — Section V & Appendix B (`IEEE_convergence_proof.tex`, `IEEE_Appendix_convergence_proof.tex`), Part 2:
  - Reduced temperature-eliminated $y$-space feasibility `DevTmpRedSet`, `DevRedFeasibleSet`, normal-cone inclusion `neg_mem_devRedFeasibleSet_normalCone_of_kkt`, and `prop6_sufficient_descent` (Proposition 11, `prop:sufficient_descent`).
  - `prop7_inner_convergence` (Proposition 12, `prop:inner_convergence`, $O(1/\varepsilon^2)$ rate), `prop8_outer_convergence_projected` (Proposition 13, $O(1/\varepsilon^4)$ rate), `prop8_outer_convergence_bounded_duals` (Proposition 13, $O(1/\varepsilon^3)$ rate), and joint non-vacuity witness `exists_nonvacuous_convergence_witness`.
- [`Papers.arxiv_2510_10832`](Papers/arxiv_2510_10832/) — Umbrella module re-exporting all five paper modules.

### Reusable `PaperLib` Infrastructure

Paper-independent ODE and optimization theory authored for this formalization lives in:

- `PaperLib.Analysis.ODE.QuarticDissipative.{Roots,Flow,StepReformulation,FlowMultiStep,FlowVariational,FlowHessian}`
- `PaperLib.Optimization.AugmentedLagrangian.TwoLevelAdmm.{Basic,DualBounds,BilevelWitness,LicqDescent,InnerComplexity,OuterComplexity}`

## Formalization Notes

Every discrepancy noted below is minor and repairable; each has an explicit Lean counterexample and a repaired theorem proved in full alongside its downstream consequences:

1. **Missing $\Delta$ factor in Proposition 8 equation `(6n)` (`IEEE_temperature_dynamics.tex:126`–`136`)**: Eq. `(6n)` writes $K_{4,ij}$ on the left-hand side instead of $\Delta K_{4,ij}$, matching the closed-form time formula `(4)` only when $\Delta = 1$. Formalized counterexample (`prop3_literalPaperReformulation_counterexample`, `not_multiStepTempEvol_iff_literalPaperReformulation` for $\Delta = 2$) and repaired equivalence (`FiniteTempReformulation`, `prop3_multiStepTempEvol_iff_finiteTempReformulation`).
2. **Missing $m_{ij} c_{p,ij}$ scaling in steady-state current limit `(8)` (`IEEE_ACOPF_with_DLR.tex:96`–`98`)**: Eq. `(8)` divides by raw resistance $r_{ij}$ rather than $r'_{ij} = r_{ij} / (m_{ij} c_{p,ij})$, disagreeing with steady-state equivalence `(9)` whenever $m_{ij} c_{p,ij} \neq 1$. Formalized counterexample (`literal_steadyStateMaxCurrent_counterexample` for $m c_p = 2$) and sharp equivalence (`steadyStateMaxCurrentSharp`, `steadyStateTempFeasible_iff_current_le_sharp`).
3. **Algorithm 1 & 2 initialization sign, loop guard, and penalty-index typos (`IEEE_decomposition.tex:209, 271, 284, 291, 295`)**:
   - Lines 209, 284, and 295 write $w + \theta u = v$ instead of $w + \theta u + v = 0$ (`alg_literal_dualInit_not_uStationary`).
   - Line 291 writes the `while` condition in Algorithm 2 as $\|Ax^{(k)} + By^{(k)}\|_2 \le \varepsilon$ instead of $> \varepsilon$ (`alg2_literal_while_guard_inverted`).
   - Line 271 writes $\theta^{k+1} = \gamma \cdot \theta^{k+1}$ instead of $\gamma \cdot \theta^k$ (`alg_literal_theta_self_eq_false`).
4. **Unsharp $\underline{\kappa}$ substitution in Lemma 14 and Lemma 10 (`IEEE_convergence_proof.tex:44`–`46`, `IEEE_Appendix_convergence_proof.tex:12, 39`)**: Substituting $P'(T(u)) \ge -\underline{\kappa}$ in the variation-of-constants integral yields $(1 - e^{-\underline{\kappa}\Delta})/\underline{\kappa}$ rather than $(1 - e^{-K_1 \Delta})/K_1$, which fails to upper bound $\|H(\Delta)\|_{\mathrm{op}}$ when $K_4$ or $T^{\max}$ is large (as the $e^{\int_s^\Delta P'(T)}$ integration factor is bounded above by $e^{-K_1(\Delta-s)}$, not $e^{-\underline{\kappa}(\Delta-s)}$). Formalized counterexamples (`lem10_singlePeriod_counterexample`, `lem5_uniformHessian_counterexample` at $(K_4, K_1, K_0', r, \Delta, T_0, \iota, T^{\max}) = (1, 4, 1, 4, 1, 1, 1, 200)$) and sharp repaired bounds (`sharpMDelta`, `sharpCDelta`, `lem10_singlePeriod_sharp`, `lem5_uniformHessian_sharp`), on which Propositions 11–13 depend.
5. **Multi-step recursion index and Proposition 12 target (`IEEE_convergence_proof.tex:24, 86`)**: Line 24 writes $f_{W_t, \Delta}(\Phi^{t-1}(T_0, \iota_{<t-1}), \iota_{t-1})$ instead of $\iota_t$ (whereas Eq. `(5)` and Appendix B use $\iota_1, \dots, \iota_t$), and line 86 cites problem `(12)` instead of the fixed-$(w,\theta)$ augmented Lagrangian subproblem `(14)` (compare line 4). The formalization wires `multiStepFlow` with $\iota_t$ and proves Proposition 12 (`prop7_inner_convergence`) for `(14)`.
6. **Empirical evaluation (`IEEE_computations.tex`)**: Section VI reports computational experiments on the 2000-bus ERCOT grid using JuMP/IPOPT/MA57 and is non-theorem empirical benchmarking.
