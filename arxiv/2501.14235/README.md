# Formalization of `arXiv:2501.14235v1`

Lean 4 formalization of Eleftherios N. Nikolidakis, *"On a constant related to the Bellman function
of three integral variables of the dyadic maximal operator: Part B"*, `arXiv:2501.14235v1`
(publication date `2025-01-22`).

## Source & Attribution

- **Title**: *On a constant related to the Bellman function of three integral variables of the dyadic maximal operator: Part B*
- **Author(s)**: Eleftherios N. Nikolidakis
- **Copyright**: Copyright © 2025 Eleftherios N. Nikolidakis (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2501.14235 (`arXiv:2501.14235v1`); arXiv math.CA (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` file are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

Every mathematical definition, construction, intermediate estimate, and theorem of
`arXiv:2501.14235v1` is formalized in `Papers.arxiv_2501_14235` **under standard Lean axioms**
(`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s or extra axioms, directly against
the compiled source `main.tex` (`arXiv:2501.14235v1`, `2025-01-22`).

### Formalized Contents

- **Section 1 (`sec:0`)**:
  - The global dyadic maximal operator `dyadicMaximalOp` (`eq:0p1`) and localized dyadic maximal
    operator `dyadicMaximalOpOn` (`eq:0p4`) on dyadic cubes `MeasureTheory.dyadicCube n N k`,
    together with measurability, homogeneity, subadditivity, and $L^p$ Bellman function
    `bellmanLpCube`.
  - The sharpened weak-type $(1, 1)$ inequality (`eq:0p2`: `mul_volume_lt_dyadicMaximalOp_le`,
    `volume_real_lt_dyadicMaximalOp_le`), the strong-type $(p, p)$ inequality (`eq:0p3`:
    `lintegral_rpow_dyadicMaximalOp_le`, `eLpNorm_dyadicMaximalOp_le`, `memLp_dyadicMaximalOp`,
    `eLpNorm_toReal_dyadicMaximalOp_le`, `memLp_toReal_dyadicMaximalOp`,
    `norm_toLp_toReal_dyadicMaximalOp_le`), and dyadic-cube scaling invariance of `bellmanLpCube`
    (`bellmanLpCube_dyadicCube_eq_unitIcoCube`).
  - Melas's tree-like family axioms `MeasureTheory.TreeLikeFamily` (`eq:0p5`), instantiated on
    the concrete non-atomic probability space `(↥(unitIcoCube n), unitCubeMeasure n)` via
    `dyadicUnitTreeFamily n` (`isProbabilityMeasure_unitCubeMeasure`,
    `nullSingletonClass_unitCubeMeasure` for `[NeZero n]`).
  - The tree maximal operator `MeasureTheory.eTreeMaximal`, four-variable Bellman function
    `bellmanFourVar` (`eq:0p6`), Melas's inequality `melas_treeMaximal_ineq_eq0p7` (`eq:0p7`),
    `bellmanFourVar_at_f_one_le`, and three-variable Bellman function `bellmanThreeVar` (`eq:0p8`),
    with non-vacuity witnesses (`le_bellmanLpCube_const`, `le_bellmanFourVar_const`,
    `le_bellmanThreeVar_const`, `bellmanThreeVar_interior_witness`), parameter normalizations
    `s1Param`/`s2Param`, and the exact parameter domain equivalence `threeVarDomain_iff` with
    concrete witness `threeVarDomain_witness`.
- **Section 2 (`sec:3`)**:
  - The Melas function `melasH` ($H_p$), its inverse `melasOmega` ($\omega_p$), monotonicity,
    derivatives, inverse identities, and mixed-exponent auxiliary estimates (`melasPhi`,
    `two_lt_rpow_add_melasH`, `melasH_endpoint_rpow_ineq`, `melasH_curve_domain_bound`).
  - Boundary functions `bellmanAlpha` ($\alpha$), `bellmanH` ($h$), `bellmanS1Zero` ($s_1^{(0)}$),
    the domain predicates `InHalfDomain` and `InImplicitDomain` (`eq:3p1`), the positivity auxiliary
    function `bellmanLambda` ($\lambda(t) > 0$), the ratio `bellmanTauVal` ($\tau$), and the upper
    solvability threshold `bellmanTMax` ($t_{\max}$ where $\tau = 1$).
  - Unique existence and bounds $1 < t(s_1, s_2) < \min(p / (p - 1), t_{\max}(s_1, s_2))$ for the
    implicit solution `tBellman` of `bellmanImplicitEq` (`eq:3p2`) and associated ratio
    `bellmanTau`, together with the exact boundary equivalence `bellmanImplicitLHS_bellmanTMax_gt_iff`
    characterizing $s_1 < s_1^{(0)}$.
  - Continuity of `tBellman`, `bellmanTau`, and `gammaCoeff` in $s_1$, positivity of `deltaCoeff`
    ($\delta > 0$, `eq:3p5`), and the implicit differentiation formulas `hasDerivAt_tBellman_s1`
    (`eq:3p4`, `eq:3p6`) and `hasDerivAt_bellmanTau_s1` (`eq:3p3`).
  - Along the boundary curve $s_2 = H_q(\omega_p(s_1))$: containment in `InImplicitDomain`
    (`melasCurve_mem_inImplicitDomain`), evaluations $t = \omega_p(s_1)$ and $\tau = s_2$
    (`tBellman_melasCurve`, `bellmanTau_melasCurve`), $\gamma(s_1, s_2) < 0$
    (`gammaCoeff_neg_melasCurve`), and the TikZ phase-diagram curve ordering and monotonicity
    (`strictMonoOn_melasCurve`, `rpow_lt_melasCurve`, corresponding to `main.tex` lines 279–302).
  - Asymptotic limits as $s_1 \to 0^+$ (`tendsto_tBellman_nhdsWithin_zero`,
    `tendsto_bellmanTau_nhdsWithin_zero`, `tendsto_gammaCoeff_nhdsWithin_zero`), limit function
    `gammaLimit` ($F(s_2) = \gamma_0(s_2)$), auxiliary increasing function `melasG` ($G$, `eq:3p8`),
    upper bound (`eq:3p7`: `gammaLimit_lt_upper`) and divergence $F(s_2) \to -\infty$ as
    $s_2 \to 0^+$, strict negativity `gammaLimit_neg` for all $s_2 \in (0, 1)$, and the sharp
    repair + counterexample for `main.tex` line 387 (`gammaLimit_le_of_melasH_le`,
    `line387_counterexample`).
  - Global nonpositivity `gammaCoeff_nonpos`, monotonicity of $\tau(s_1, s_2, t)$ in $s_1$
    (`bellmanTauVal_strictMonoOn_s1`), and the main theorem: $s_1 \mapsto t(s_1, s_2)$ is
    antitone (`tBellman_antitoneOn`) and strictly antitone (`tBellman_strictAntiOn`) with respect
    to $s_1$ on `InImplicitDomain` (`eq:3p10`–`eq:3p13` and the main theorem at lines 427–429).

### Context and Cited Literature

In Sections 1 and 2, the source paper surveys classical background from earlier articles by
Burkholder (`[1, 2]`), Wang (`[21]`), Melas (`[4, 5]`), and Nikolidakis (`[6, 12, 13, 14]`):

1. **Literature motivation in Section 1 (`[1, 2, 4, 5, 6, 14, 21]`)**: Sharpness remarks for
   `eq:0p2` and `eq:0p3`, prior evaluations of $B_p(f, F)$ and $B_p^{\mathcal{T}}(f, F, L, k)$ for
   $k = 1$ or $L = f$, and Melas's one-parameter integral inequality `eq:0p7` serve as motivation
   for the three-variable Bellman problem `eq:0p8` studied in Section 2.
2. **Characterization of `tBellman` and `bellmanH` (`[12, 13]`, `eq:3p1`–`eq:3p2`)**: The earlier
   papers `[12, 13]` derived $t(s_1, s_2)$ from a Hardy-type integral inequality via $F_{s_1, s_2}$
   and $\min_{\beta \in [0, 1/(p-1)]} t(\beta)$, and analyzed the $t(0)$ regime recalled at
   `main.tex` line 149. On the domain `eq:3p1` (`InImplicitDomain`), `main.tex` characterizes
   $t(s_1, s_2)$ by the implicit equation `eq:3p2`; in `ImplicitSolution`, `tBellman` is
   constructed directly from `eq:3p2`, and `bellmanH` in `ImplicitConstant` gives the explicit
   formula for $h(s_2)$ matching the exact $\tau = 1$ solvability threshold
   (`bellmanImplicitLHS_bellmanTMax_gt_iff`).

## Section-to-Module Map

| Source section / item | Lean module | Key declarations |
| :--- | :--- | :--- |
| Sec. 1 (`eq:0p1`, `eq:0p4`–`eq:0p8`, `s1`/`s2`) | `MaximalOperators.lean` | `dyadicMaximalOp`, `dyadicMaximalOpOn`, `bellmanLpCube`, `dyadicUnitTreeFamily`, `bellmanFourVar`, `melas_treeMaximal_ineq_eq0p7`, `bellmanFourVar_at_f_one_le`, `bellmanThreeVar`, `bellmanThreeVar_interior_witness`, `s1Param`, `s2Param`, `threeVarDomain_iff` |
| Sec. 1 (`eq:0p2`, `eq:0p3`, `eq:0p4` scaling) | `MaximalInequalities.lean` | `mul_volume_lt_dyadicMaximalOp_le`, `volume_real_lt_dyadicMaximalOp_le`, `lintegral_rpow_dyadicMaximalOp_le`, `eLpNorm_dyadicMaximalOp_le`, `norm_toLp_toReal_dyadicMaximalOp_le`, `bellmanLpCube_dyadicCube_eq_unitIcoCube` |
| Sec. 1–2 ($H_p$, $\omega_p$, $\varphi_q$) | `MelasFunction.lean` | `melasH`, `melasOmega`, `melasPhi`, `two_lt_rpow_add_melasH`, `melasH_endpoint_rpow_ineq`, `melasH_curve_domain_bound` |
| Sec. 2 (`eq:3p1`, $\lambda$, $\tau$, $t_{\max}$) | `ImplicitConstant.lean` | `bellmanAlpha`, `bellmanH`, `bellmanS1Zero`, `InHalfDomain`, `InImplicitDomain`, `bellmanLambda_pos`, `bellmanTauVal`, `bellmanTMax` |
| Sec. 2 (`eq:3p2`, uniqueness of $t$) | `ImplicitSolution.lean` | `bellmanImplicitLHS`, `bellmanImplicitRHS`, `bellmanImplicitEq`, `bellmanImplicitLHS_bellmanTMax_gt_iff`, `tBellman`, `bellmanTau` |
| Sec. 2 (`eq:3p3`–`eq:3p6`, `eq:3p12`) | `ImplicitCalculus.lean` | `deltaCoeff_pos`, `gammaCoeff`, `continuousAt_tBellman_s1`, `hasDerivAt_tBellman_s1`, `hasDerivAt_bellmanTau_s1` |
| Sec. 2 (`eq:3p7`–`eq:3p9`, line 387) | `LimitAnalysis.lean` | `tendsto_tBellman_nhdsWithin_zero`, `tendsto_gammaCoeff_nhdsWithin_zero`, `gammaLimit`, `melasG`, `gammaLimit_lt_upper`, `gammaLimit_neg`, `gammaLimit_le_of_melasH_le`, `line387_counterexample` |
| Sec. 2 (TikZ curves, `eq:3p10`–`eq:3p13`, Thm. 2.1) | `Monotonicity.lean` | `strictMonoOn_melasCurve`, `rpow_lt_melasCurve`, `melasCurve_mem_inImplicitDomain`, `tBellman_melasCurve`, `gammaCoeff_neg_melasCurve`, `bellmanTauVal_strictMonoOn_s1`, `gammaCoeff_nonpos`, `tBellman_antitoneOn`, `tBellman_strictAntiOn`, `tBellman_strictAntiOn_witness` |

## Formalization Notes

### Inequality estimate in Section 2 (`sec:3`, `main.tex` line 387, `arXiv:2501.14235v1`)

In Section 2 (`sec:3`), immediately after equation `(2.9)` (`eq:3p9`, lines 380–384),
the limiting value $\gamma_0(s_2) = \lim_{s_1 \to 0^+} \gamma(s_1, s_2)$ is written as

$$\gamma_0(s_2) = \left(\frac{\omega_q(s_2)^q}{s_2} - 1\right) - \frac{p - 1}{q - 1} \left(\frac{(p / (p - 1))^q}{s_2} - 1\right).$$

For the regime $H_q(p / (p - 1)) \le s_2 < 1$, line 387 states:

> "Since $s_2 \ge H_q(\frac{p}{p-1})$ we have that $\omega_q(s_2) \le \frac{p}{p-1}$, thus by
> `(2.9)` $\gamma(s_1, s_2) \lessapprox 1 - \frac{p-1}{q-1} = -\frac{p-q}{q-1} < 0$."

Substituting $\omega_q(s_2) \le p / (p - 1)$ into `(2.9)` gives

$$\gamma_0(s_2) \le \left(\frac{(p / (p - 1))^q}{s_2} - 1\right) - \frac{p - 1}{q - 1} \left(\frac{(p / (p - 1))^q}{s_2} - 1\right) = -\frac{p - q}{q - 1} \left(\frac{(p / (p - 1))^q}{s_2} - 1\right).$$

Line 387 omits the factor $\left(\frac{(p / (p - 1))^q}{s_2} - 1\right)$. Because
$0 < s_2 < 1 < (p / (p - 1))^q$, this omitted factor is strictly positive (so the desired negativity
$\gamma_0(s_2) < 0$ still holds), but whenever $\frac{(p / (p - 1))^q}{s_2} - 1 < 1$, the true
value $\gamma_0(s_2)$ can exceed $1 - \frac{p - 1}{q - 1}$.

- **Counterexample (`Papers.arxiv_2501_14235.line387_counterexample`)**: Take $p = 5$, $q = 2$, and
  $s_2 = 24 / 25$. Then $H_2(5 / 4) = 15 / 16 \le 24 / 25 < 1$ and $\omega_2(24 / 25) = 6 / 5$, so
  $$\gamma_0(24 / 25) = -\frac{193}{96} > -3 = 1 - \frac{5 - 1}{2 - 1}.$$
  By `Papers.arxiv_2501_14235.tendsto_gammaCoeff_nhdsWithin_zero`, there also exists $\delta > 0$
  such that every $s_1 \in (0, \delta)$ belongs to `InImplicitDomain` and satisfies
  $1 - \frac{p - 1}{q - 1} < \gamma(s_1, s_2)$.
- **Sharp repair (`Papers.arxiv_2501_14235.gammaLimit_le_of_melasH_le`)**: For all $1 < q < p$ and
  $H_q(p / (p - 1)) \le s_2 < 1$,
  $$\gamma_0(s_2) \le -\frac{p - q}{q - 1}\left(\frac{(p / (p - 1))^q}{s_2} - 1\right).$$
  Together with `Papers.arxiv_2501_14235.gammaLimit_lt_uniform_of_melasH_le` and
  `Papers.arxiv_2501_14235.gammaLimit_neg_of_melasH_le`, this establishes $\gamma_0(s_2) < 0$ on
  $[H_q(p / (p - 1)), 1)$ and preserves all downstream monotonicity results in Section 2.
