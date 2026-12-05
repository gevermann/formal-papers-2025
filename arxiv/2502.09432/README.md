# Dual Formulation for Non-Rectangular $L_p$ Robust Markov Decision Processes (`arXiv:2502.09432`)

Lean 4 (`v4.36.0`) formalization of Navdeep Kumar, Adarsh Gupta, Maxence Mohamed Elfatihi, Giorgia Ramponi, Kfir Yehuda Levy, and Shie Mannor, *"Dual Formulation for Non-Rectangular $L_p$ Robust Markov Decision Processes"* (`arXiv:2502.09432`), verified under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s and zero additional axioms.

**Scope summary:** Every sound compiled definition, lemma, proposition, theorem, and algorithm in `main.tex` (up to `\end{document}` at line 2122) is formalized and proved under standard Lean axioms. One compiled claim — Proposition H.8 (`main.tex:1509–1517`), asserting convexity of the squared-projection sphere $B$ — is refuted in dimension $n = 3$ under all standing hypotheses (see `## Refuted Key Results`; no downstream results depend on it), and ten local typographical or quantifier discrepancies are documented with compiling counterexamples and proved repairs in `## Formalization Notes`.

## Source & Attribution

- **Title**: *Dual Formulation for Non-Rectangular Lp Robust Markov Decision Processes*
- **Author(s)**: Navdeep Kumar, Adarsh Gupta, Maxence Mohamed Elfatihi, Giorgia Ramponi, Kfir Yehuda Levy, Shie Mannor
- **Copyright**: Copyright © 2025 Navdeep Kumar, Adarsh Gupta, Maxence Mohamed Elfatihi, Giorgia Ramponi, Kfir Yehuda Levy, Shie Mannor (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2502.09432 (`arXiv:2502.09432`); arXiv:2502.09432
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Refuted Key Results

- **Proposition H.8** (Proposition 8 of Appendix H, `main.tex:1509`, `arXiv:2502.09432`): Claims that for an orthogonal eigenvector matrix $V = [v_1, \dots, v_n]$ satisfying the standing orientation $\lVert v_i^+ \rVert_2 \ge \lVert v_i^- \rVert_2$, the squared-projection sphere $B = \{ b \mid b_i = \langle v_i, x \rangle^2,\, x \ge 0,\, \lVert x \rVert_2 = 1 \}$ is convex. Refuted in dimension $n = 3$ under all standing hypotheses by `Papers.arxiv_2502_09432.sqProjSphere_not_convex_three` (`SpectralReformulation.lean`), with standing-hypothesis joint non-vacuity witness `Papers.arxiv_2502_09432.witness_oriented_spectral_and_sqProj` (`Witnesses.lean`) and positive $n = 2$ companion `Papers.arxiv_2502_09432.sqProjSphere_convex_two`. Downstream results not formalized (depend on refuted Proposition H.8): zero downstream results in the paper depend on Proposition H.8.

## Module Architecture

Root umbrella: `Papers/arxiv-2502.09432.lean` (re-exporting all 13 submodules under `namespace Papers.arxiv_2502_09432`).

| Module | Contents |
| :--- | :--- |
| `Defs.lean` | Finite discounted MDPs, `L_p` norms, generalized standard deviation (`gstd`), `sa`-/`s`-rectangular and non-rectangular `L_p` uncertainty sets, rank-1 kernels, Bellman uniqueness, Performance Difference Lemma |
| `GSTD.lean` | Hölder duality, Table 2 closed forms (`gstd_top`, `gstd_two`, `gstd_one_antitone`), balanced gradients, Property `rs:noisValCorr`, Proposition `rs:kappa` (repaired + counterexample) |
| `Projections.lean` | Centering matrix `C`, Proposition `app:rs:ortho`, Proposition `app:rs:projection2matrix` (exact for `p = 2`, repaired for general `p`, counterexamples for `p = 1, ∞`) |
| `Geometry.lean` | Compactness/convexity of all sets, continuity of returns, set decomposition (`main:rs:Set:sa2nr`), Bellman-like identity (`main:eq:rr:BU`), Appendix D.2 single-constraint 0/1 IP |
| `VolumeRatios.lean` | Simplex-tangent subspaces, minimal enclosing rectangular `L_2` sets, exact Lebesgue volumes, and exponential decay `O((6/5)^{-SA})` and `O((6/5)^{-S})` |
| `RectangularDual.lean` | Sherman–Morrison formula (from `PaperLib.LinearAlgebra.Matrix.Woodbury`), denominator positivity, `sa`-/`s`-rectangular Bellman contractions, worst rank-1 kernels (`bg:worstPm`), `rs:Lprvi`, `sa`-rectangular dual |
| `DualFormulation.lean` | Non-rectangular dual (`main:rs:RPE:dual`), Non-rectangular Worst Kernel Theorem, `s`-rectangular dual & reduced dual (`eq:kappa:srect`), Optimal Robust Return Dual Theorem (`main.tex:404–407`) |
| `PolicyEvaluation.lean` | Fractional programming optimality (`app:rs:fracProg:opt:cond`), bisection fixed-point functional (`main:rs:RPE:binSearch`, repaired + counterexamples), Algorithm 1, linear convergence (`algRPE_linear_convergence`) |
| `PolicyGradient.lean` | Exact Fréchet policy gradient, Proposition `rs:sap:RPG`, Lemma `main:rs:PGT` / Approximate Policy Gradient Theorem, uniform `L`-smoothness & weak concavity of robust returns |
| `PolicyGradientConvergence.lean` | Policy projection, Moreau envelope ascent, unconditional `O(ε⁻⁴)` outer / `O(ε⁻⁸)` inner Moreau-stationarity for arbitrary valid `U`, exact Moreau domination & global convergence for `s`-rectangular sets, non-rectangular trap & sign-typo counterexamples |
| `SpectralMethods.lean` | Non-negative matrix norm `max_{x ≥ 0, ‖x‖₂ ≤ 1} ‖Ax‖₂`, pigeonhole bound (`app:rs:projPignHole`), oriented spectral decomposition, zero-order & first-order approximations, greedy knapsack upper bound |
| `SpectralReformulation.lean` | Repaired rank-2 second-order exactness, convex orthogonal reformulation, bounded squared-projection reformulation, refutation of `main.tex:1509–1517` for `n = 3`, positive `n = 2` companion |
| `Witnesses.lean` | Concrete non-degenerate `Fin 3 × Fin 2` MDP and rank-3 spectral witnesses certifying joint non-vacuity of all headline theorems and standing hypotheses |

## Source-to-Lean Mapping

| Source item (`main.tex`) | Lean declaration(s) in `Papers.arxiv_2502_09432` | Status |
| :--- | :--- | :--- |
| Section 2 & Appendix A–B definitions (`main.tex:249–286, 667–768`) | `IsProbDist`, `IsTransitionKernel`, `IsPolicy`, `policySet`, `policyKernel`, `policyAvg`, `occupancyMatrix`, `valueFn`, `occMeasure`, `returnVal`, `qFn`, `robustReturn`, `optRobustReturn`, `lpNorm`, `gstd`, `saRectSet`, `sRectSet`, `nonRectSet`, `pertDirSet`, `radiusBallSet`, `sRadiusBallSet`, `rankOneKernel` | Faithful |
| Table 2 (`tb:kappa`, `main.tex:794–813`) | `gstd_top`, `gstd_two`, `gstd_one_antitone` | Faithful |
| Prop. `main:bg:worstPm` / `bg:worstPm` (`main.tex:288–294, 845–850`) | `saRectSet_exists_rankOne_worstKernel`, `sRectSet_exists_rankOne_worstKernel` | Faithful |
| Prop. Volume Ratios (`main.tex:344–350, 934–942`) | `nonRectSet_two_subset_saRectSet_iff`, `nonRectSet_two_subset_sRectSet_iff`, `volume_ratio_nonRect_saRect`, `volume_ratio_nonRect_sRect`, `volume_ratio_nonRect_saRect_le`, `volume_ratio_nonRect_sRect_le` | Faithful |
| Prop. `main:rs:Set:sa2nr` / `app:rs:Set:sa2nr` (`main.tex:365–368, 945–959`) | `nonRectSet_eq_iUnion_saRectSet`, `sRectSet_eq_iUnion_saRectSet` | Faithful |
| Eq. `main:eq:rr:BU` (`main.tex:370–372`) | `robustReturn_nonRectSet_eq_iInf`, `robustReturn_sRectSet_eq_iInf` | Faithful |
| Lemma `main:rs:RPE:dual` & App. E (`main.tex:390–396, 1180–1192`) | `robustReturn_nonRectSet_dual`, `dual_literal_min_counterexample` | Repaired (note 4) |
| Theorem Optimal Robust Return Dual (`main.tex:404–407`) | `occPolicyMatrix`, `occPolicyMatrixSet`, `optRobustReturn_nonRectSet_dual` | Repaired (note 4) |
| Lemma `main:rs:RPE:binSearch` / `app:rs:RPE:binSearch` (`main.tex:450–457, 1247–1268`) | `rpeFixedPointFn`, `rpeFixedPointFn_two_eq_literal`, `rpeFixedPointFn_bisection_props`, `rpeFixedPointFn_fixedPoint`, `rpeFixedPointFn_gt_iff`, `binSearch_flipped_ineq_counterexample`, `binSearch_literal_p_ne_two_counterexample` | Repaired (note 5) |
| Algorithm 1 `alg:RPE` / `app:alg:RPE` (`main.tex:459–471, 2077–2097`) | `bisectionStep`, `rpeBisectionInterval`, `rpeLambdaSeq`, `rpeReturnSeq` | Faithful |
| Theorem Linear Convergence (`main.tex:472–476`) | `rpeBisectionInterval_mem`, `rpeBisectionInterval_width`, `abs_rpeLambdaSeq_sub_le`, `algRPE_linear_convergence`, `algRPE_linear_convergence_unit` | Faithful |
| Algorithm `alg:Ax:EH` / `app:alg:Ax:EH` (`main.tex:482–494, 1444–1458`) | `zeroOrderApprox`, `firstOrderApprox`, `secondOrderSigned`, `firstOrder_bound`, `firstOrder_literal_score_counterexample` | Repaired (note 8) |
| Theorem Non-rectangular Worst Kernel (`main.tex:526–532, 717–723`) | `nonRectSet_exists_rankOne_worstKernel` | Faithful |
| Lemma `main:rs:PGT` & Approx. Policy Gradient (`main.tex:548–553, 1302–1319`) | `approxPolicyGrad`, `hasFDerivAt_returnVal_rankOneKernel`, `policyGrad_rankOneKernel_eq_approxPolicyGrad` | Faithful |
| Algorithm 3 `alg:RPG` (`main.tex:570–579, 302, 865`) | `policyProj`, `algRPGSeq`, `rpg_minus_sign_typo_counterexample` | Repaired (note 6) |
| Theorem & Prop. Convergence of `alg:RPG` (`main.tex:561–562, 870–874`) | `moreauEnv_ascent_step`, `algRPG_moreau_stationarity`, `algRPG_total_inner_complexity`, `sRect_moreau_global_domination`, `algRPG_global_convergence_of_domination`, `algRPG_global_convergence_sRect`, `nonRect_policyGrad_localMax_counterexample` | Repaired (note 6) |
| Prop. `rs:Lprvi` (`main.tex:826–832`) | `robustReturn_saRectSet_eq_gstd`, `robustReturn_sRectSet_eq_gstd` | Faithful |
| Property `rs:noisValCorr` (`main.tex:841–843`) | `balancedGrad`, `balancedGrad_sum_zero`, `balancedGrad_lpNorm_eq_one`, `balancedGrad_dot_eq_gstd`, `hasFDerivAt_gstd` | Faithful |
| Prop. `rs:sap:RPG` (`main.tex:896–904`) | `rankOneOccCorrection`, `occMeasure_rankOneKernel`, `policyGrad_rankOneKernel_eq`, `sum_rankOneOccCorrection` | Repaired (note 6) |
| Prop. `app:bg:ShermanMorrisonFormula` (`main.tex:917–921`) | `shermanMorrison_isUnit_iff`, `shermanMorrison_inv` (reusing `PaperLib.LinearAlgebra.Matrix.Woodbury`) | Faithful |
| Prop. `rs:kappa` (`main.tex:923–931`) | `gstd_eq_sSup_pertDirSet`, `gstd_literal_min_counterexample` | Repaired (note 1) |
| Prop. `app:rs:projPignHole` (`main.tex:962–973`) | `proj_pigeonhole` | Faithful |
| Prop. Denominator Positivity (`main.tex:975–982`) | `denom_pos_of_saRect`, `denom_pos_of_nonRect`, `denom_pos_of_sRect` | Faithful |
| Prop. `app:rs:fracProg:opt:cond` (`main.tex:987–1007`) | `fracProg_eval_opt_eq_zero`, `fracProg_eval_nonneg_iff`, `fracProg_eval_pos_iff`, `fracProg_eval_eq_zero_iff` | Faithful |
| Appendix D.2 Single-Constraint 0/1 IP (`main.tex:1051–1070`) | `one_constraint_zeroOne_ip_iff`, `one_constraint_zeroOne_ip_literal_counterexample` | Repaired (note 3) |
| Appendix E Rectangular Dual Lemmas (`main.tex:1127–1178, 1215–1224`) | `robustReturn_saRectSet_dual`, `robustReturn_sRectSet_dual`, `gstd_sRobustValue_dual_identity`, `robustReturn_sRectSet_dual_reduced` | Repaired (note 4) |
| Prop. H.1 `app:rs:ortho` (`main.tex:1330–1336`) | `pertDirSet_eq_projPertDirSet_two`, `ortho_literal_counterexample_one`, `ortho_literal_counterexample_top` | Repaired (note 2) |
| Prop. H.2 `app:rs:projection2matrix` (`main.tex:1347–1352`) | `bilinear_max_eq_sSup_gstd`, `projection2matrix_two`, `projection2matrix_literal_counterexample_one` | Repaired (note 2) |
| Spectral Upper Bounds (`main.tex:1379–1395`) | `nonnegMatrixNorm_le_sqrt_top_eig`, `zeroOrder_upper_literal_counterexample`, `firstOrderWeights`, `nonnegMatrixNorm_le_firstOrderUpperBound` | Repaired (note 7) |
| Lemma H.3 Zero Order Approximation (`main.tex:1400–1419`) | `zeroOrder_approx_sq`, `zeroOrder_rankOne_exact`, `OrientedSpectralDecomp.lam_eq_zero_of_rankOne` | Faithful |
| Prop. H.4 First Order (`main.tex:1421–1434`) | `firstOrder_bound`, `firstOrder_literal_score_counterexample` | Repaired (note 8) |
| Prop. H.5 Rank-2 Second-Order Exactness (`main.tex:1436–1437`) | `secondOrder_signed_rankTwo_exact`, `secondOrder_literal_counterexample` | Repaired (note 9) |
| Prop. H.6 Orthogonal Reformulation (`main.tex:1477–1487`) | `nonnegMatrixNormSq_eq_sSup_orth`, `convex_orthDomain`, `convexOn_weightedSq` | Faithful |
| Prop. H.7 Squared-Projection Reformulation (`main.tex:1495–1507`) | `nonnegMatrixNormSq_eq_sSup_sqProj`, `sqProj_unbounded_counterexample` | Repaired (note 10) |
| Prop. H.8 Convexity of Squared-Projection Sphere (`main.tex:1509–1517`) | `sqProjSphere_not_convex_three`, `sqProjSphere_convex_two` | **Refuted** (`n = 3`; true for `n = 2`) |

## Formalization Notes

The following observations record mathematical discrepancies identified in the compiled preprint (`arXiv:2502.09432`, `main.tex`) during formalization. Each discrepancy is accompanied by a compiling counterexample and, whenever repairable, a proved repaired statement under standard Lean axioms.

1. **Proposition `rs:kappa` (`main.tex:923–928`):** The printed formula writes $\sigma_q(v) = \min_{\lVert k \rVert_p \le 1,\, \mathbf{1}^\top k = 0} k^\top v$ instead of $\max$. Because $k \in \mathcal{K}_p$ is symmetric under $k \mapsto -k$, the minimum equals $-\sigma_q(v) < 0$ for any non-constant $v$, as verified by `Papers.arxiv_2502_09432.gstd_literal_min_counterexample`. The true duality identity with $\sup$ is proved in `Papers.arxiv_2502_09432.gstd_eq_sSup_pertDirSet`.
2. **Propositions H.1 `app:rs:ortho` (`main.tex:1330–1336`) and H.2 `app:rs:projection2matrix` (`main.tex:1347–1352`):** Centering $C = I - \tfrac{1}{S}\mathbf{1}\mathbf{1}^\top$ is non-expansive in $L_2$ (`pertDirSet_eq_projPertDirSet_two`, `projection2matrix_two`), so the literal equalities hold for $p = 2$. For $p = 1$ and $p = \infty$, $C$ can expand the unit ball, so the literal equalities fail (`ortho_literal_counterexample_one`, `ortho_literal_counterexample_top`, `projection2matrix_literal_counterexample_one`). For arbitrary Hölder conjugates $(p, q)$, the general bilinear identity holds with $\sigma_q(A b)$ (`bilinear_max_eq_sSup_gstd`).
3. **Appendix D.2 single-constraint 0/1 integer program (`main.tex:1051–1070`):** Two discrepancies occur in the stated feasibility solution for $\exists x \in \{0, 1\}^n,\, \mathbf{1}^\top x \le g,\, c^\top x \le \zeta$:
   - For $g = 0$ and $\zeta < 0$, the printed text states "yes", whereas the only feasible $x$ is $x = \mathbf{0}$, giving $c^\top x = 0 > \zeta$ (infeasible).
   - For $g > 0$, the printed text sums the $g$ smallest coordinates of $c$ rather than summing only the negative coordinates of $c$ up to at most $g$ terms (e.g., for $g = 1$, $c = (1, 1)$, $\zeta = 0$, $x = (0, 0)$ is feasible even though the smallest coordinate sum is $1 > 0$).
   Both counterexamples are certified in `one_constraint_zeroOne_ip_literal_counterexample`, and the exact characterization is proved in `one_constraint_zeroOne_ip_iff`.
4. **Appendix E dual lemmas (`main.tex:1127–1132, 1166–1171, 1180–1185, 1215–1220`) and Theorem (`main.tex:404–407`):** Several Appendix E displays print $\min$ instead of $\max$ on the subtracted penalty term; negating $k$ makes the infimum negative and yields a value strictly above $J^\pi$ (`dual_literal_min_counterexample`). The repaired dual identities are proved in `robustReturn_saRectSet_dual`, `robustReturn_sRectSet_dual`, `robustReturn_sRectSet_dual_reduced`, and `robustReturn_nonRectSet_dual`. In addition, line 406 prints $D^\pi = (I - P^\pi)^{-1}$ omitting the discount factor $\gamma$; `occPolicyMatrix` and `optRobustReturn_nonRectSet_dual` use the standard discounted resolvent $D^\pi = (I - \gamma P^\pi)^{-1}$.
5. **Lemma `main:rs:RPE:binSearch` / `app:rs:RPE:binSearch` (`main.tex:450–457, 1247–1268`):** Two discrepancies occur in the stated bisection lemma:
   - Condition 3 prints reversed inequalities ($F(\lambda) > \lambda \iff \lambda > \lambda^*$ instead of $\lambda < \lambda^*$), refuted by `binSearch_flipped_ineq_counterexample`.
   - The centered-projection expression $F_{\mathrm{lit}}(\lambda) = \max_{b \in \mathcal{B}_p} \lVert E^\pi_\lambda b \rVert_q$ (`rpeLiteralFn`) matches the exact dual fixed-point functional `rpeFixedPointFn` for $p = 2$ (`rpeFixedPointFn_two_eq_literal`), but differs for $p \ne 2$ (`binSearch_literal_p_ne_two_counterexample`) because centering is only the $L_2$ projection onto $\mathbf{1}^\perp$. Using the exact dual functional `rpeFixedPointFn` restores all bisection properties (`rpeFixedPointFn_bisection_props`, `rpeFixedPointFn_fixedPoint`, `rpeFixedPointFn_gt_iff`) and linear convergence of Algorithm 1 (`algRPE_linear_convergence`, `algRPE_linear_convergence_unit`) for all $p \in [1, \infty]$.
6. **Robust Policy Gradient update, Proposition `rs:sap:RPG`, and Algorithm 3 convergence (`main.tex:302, 561–562, 865, 870–874, 901`):**
   - Equations at `main.tex:302` and `main.tex:865` print a minus sign $\pi_k - \eta_k \nabla_\pi J^{\pi_k}_{P_k}$ instead of ascent $+$; on a 1-state, 2-action bandit, subtracting any positive multiple of the gradient strictly decreases the return (`rpg_minus_sign_typo_counterexample`).
   - Proposition `rs:sap:RPG` (`main.tex:901`) prints $k = v^\pi_{\mathcal{U}}$ instead of the balanced perturbation direction $k = u^\pi_{\mathcal{U}}$ with $\mathbf{1}^\top k = 0$; `policyGrad_rankOneKernel_eq` and `sum_rankOneOccCorrection` formalize the exact rank-1 formula for balanced $k$.
   - For general compact convex valid non-rectangular uncertainty sets $\mathcal{U}$ with $\mu > 0$, Algorithm 3 unconditionally achieves $O(\varepsilon^{-4})$ outer / $O(\varepsilon^{-8})$ total inner convergence to an $\varepsilon$-Moreau-stationary point (`algRPG_moreau_stationarity`, `algRPG_total_inner_complexity`), while global convergence can fail because strictly suboptimal stationary local maxima exist (`nonRect_policyGrad_localMax_counterexample`). Under $s$-rectangular $L_p$ uncertainty with $\mu > 0$ (or any Moreau-dominated set), global $O(\varepsilon^{-4})$ outer / $O(\varepsilon^{-8})$ inner convergence holds unconditionally (`sRect_moreau_global_domination`, `algRPG_global_convergence_of_domination`, `algRPG_global_convergence_sRect`).
7. **Zero-order spectral upper bound (`main.tex:1381`):** The printed upper bound on $\max_{\lVert x \rVert_2 \le 1,\, x \ge 0} \lVert A x \rVert_2$ is $\lambda_1$ (an eigenvalue of $A^\top A$) rather than $\sqrt{\lambda_1}$; for $\lambda_1 \in (0, 1)$, $\sqrt{\lambda_1} > \lambda_1$ (`zeroOrder_upper_literal_counterexample`). The sharp bound $\sqrt{\lambda_1}$ is proved in `nonnegMatrixNorm_le_sqrt_top_eig`.
8. **Proposition H.4 First Order (`main.tex:1421–1434`) and Algorithm `app:alg:Ax:EH` (`main.tex:1444–1458`):** The statement and pseudocode select $j \in \arg\max_i \lambda_i \langle v_i, u_i \rangle$ (unsquared), whereas the proof at `main.tex:1429` uses the squared score $\lambda_i \langle v_i, u_i \rangle^2$. The unsquared selection rule can fail (`firstOrder_literal_score_counterexample`), while the squared selection rule satisfies the claimed lower bound (`firstOrder_bound`).
9. **Proposition H.5 Rank-2 second-order exactness (`main.tex:1436–1437`):** Restricting to non-negative combinations $t v_i + (1 - t) v_j$ ($t \in [0, 1]$) misses maximizers whose projections onto $v_1$ and $v_2$ have opposite signs (`secondOrder_literal_counterexample`). Including signed combinations $t v_i \pm (1 - t) v_j$ (`secondOrderSigned`) recovers exactness for every rank-2 matrix (`secondOrder_signed_rankTwo_exact`).
10. **Proposition H.7 Squared-projection reformulation (`main.tex:1495–1507`):** The set $B = \{ b \mid b_i = \langle v_i, x \rangle^2,\, x \ge 0 \}$ in the printed statement omits the norm constraint $\lVert x \rVert_2 \le 1$, making the maximum unbounded whenever $A \ne 0$ (`sqProj_unbounded_counterexample`). Adding $\lVert x \rVert_2 \le 1$ (`sqProjBall`) makes the reformulation exact (`nonnegMatrixNormSq_eq_sSup_sqProj`).
11. **Proposition H.8 Convexity of the squared-projection sphere (`main.tex:1509–1517`):** Refuted in dimension $n = 3$ by `sqProjSphere_not_convex_three` (see `## Refuted Key Results` above) and proved true in dimension $n = 2$ by `sqProjSphere_convex_two`.

## Upstream Reuse

- **`PaperLib`**: `PaperLib.LinearAlgebra.Matrix.Woodbury` (`sherman_morrison_isUnit_iff`, `sherman_morrison_inv` for the rank-1 occupancy resolvent formula in `RectangularDual.lean`).
- **`TauCeti`**: `TauCeti.Analysis.MeasureTheory.Integral.PiCurry` (`measurePreserving_piCurry` for product-measure volume computation in `VolumeRatios.lean`).
- **`Mathlib`**: `Matrix.rowStochastic`, `Matrix.IsHermitian` / `LinearMap.IsSymmetric.eigenvectorBasis`, `ContractingWith`, `InnerProductSpace.volume_closedBall`, `HasFDerivAt`, `antitoneOn_of_hasDerivWithinAt_nonpos`, `PiLp`, `Real.Gamma`, `Metric.isCompact_of_isClosed_isBounded`.

## Verification

Build, lint, module-system, and axiom checks on the root target `Papers.arxiv_2502_09432`:

```bash
lake build
lake exe module-system Papers.arxiv_2502_09432
lake exe axioms --module Papers.arxiv_2502_09432
lake exe runLinter --no-build
```
