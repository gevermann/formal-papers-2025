# A mathematical perspective on the paradox that chemotherapy sometimes works backwards

Formalization in Lean 4 of Luis A. Fernández, Isabel Lasheras, and Cecilia Pola,
*A mathematical perspective on the paradox that chemotherapy sometimes works backwards*
(`arXiv:2503.10670v1`).

## Formalization Notes

The following statement discrepancy was identified while formalizing the compiled source
`arxiv.tex` (`arXiv:2503.10670v1`). It is accompanied by
compiling Lean counterexamples inside `Papers.arxiv_2503_10670` together with the repaired
statements.

### 1. Missing stable-separatrix branch in Theorem 2 and Section 2 when $b > \lambda_2$ (Section 1, lines 175–184; Section 2, lines 253–255)

- **Compiled source**: Under $\lambda_1 < 0$, $b, d > 0$, and $\lambda_2 \ge 0$, Theorem 2
  (`\label{T2}`, `arxiv.tex:175-184`) states that for every initial condition
  $(V_0, K_0) \in (\mathbb{R}^+)^2 \setminus \{(V_c, V_c)\}$ (when $b > \lambda_2$), the unique
  global solution satisfies either
  $\lim_{t \to +\infty} V(t) = 0$ or $\lim_{t \to +\infty} (V(t), K(t)) = (+\infty, +\infty)$.
  In Section 2 (`arxiv.tex:253-255`), the same strict two-way dichotomy is applied when $E_c > 1$
  and $(V_0, K_0) \neq (\hat{V}_c, \hat{V}_c)$ to conclude
  $\lim_{t \to +\infty} V(t) = 0$ or $\lim_{t \to +\infty} V(t) = +\infty$.
- **Discrepancy and repair**: When $b \le \lambda_2$ (respectively $b \le \lambda_2 (1 + E_a)$),
  there is no positive equilibrium and the two-way dichotomy holds unconditionally
  (`theorem2_untreated_neg_lam1_le` in [`AsymptoticsNeg.lean`](Papers/arxiv_2503_10670/AsymptoticsNeg.lean) and
  `constantTherapy_supercritical_le` in [`ConstantTherapy.lean`](Papers/arxiv_2503_10670/ConstantTherapy.lean)). When
  $b > \lambda_2$ (respectively $\lambda_2 (1 + E_a) < b$), however, the equilibrium
  $(V_c, V_c)$ (respectively $(\hat{V}_c, \hat{V}_c)$) is a hyperbolic saddle in
  $(\mathbb{R}^+)^2$ possessing a stable separatrix of off-equilibrium positive trajectories
  that converge to $(V_c, V_c)$ (respectively $(\hat{V}_c, \hat{V}_c)$) as $t \to +\infty$.
  Consequently, the sharp unconditional conclusion for $b > \lambda_2$ is a three-way trichotomy
  adding the branch $(V(t), K(t)) \to (V_c, V_c)$
  (`theorem2_untreated_neg_lam1_gt_trichotomy` in [`AsymptoticsNeg.lean`](Papers/arxiv_2503_10670/AsymptoticsNeg.lean)
  and `constantTherapy_supercritical_trichotomy` in
  [`ConstantTherapy.lean`](Papers/arxiv_2503_10670/ConstantTherapy.lean)), while the two-way dichotomy holds off the
  stable separatrix (`theorem2_untreated_neg_lam1_gt_off_separatrix` and
  `constantTherapy_supercritical_off_separatrix`).
- **Counterexamples**:
  - `exists_saddle_separatrix_point` in [`SaddleSeparatrix.lean`](Papers/arxiv_2503_10670/SaddleSeparatrix.lean): proves
    for every $\lambda_1 < 0$, $\lambda_2 \ge 0$, $b, d > 0$ with $b > \lambda_2$ the existence of
    an initial point $(V_0, K_0) \in (\mathbb{R}^+)^2 \setminus \{(V_c, V_c)\}$ (with
    $V_0 = V_c + 1$ and $K_0 > V_0$) whose unique global forward solution satisfies
    $\lim_{t \to +\infty} (V(t), K(t)) = (V_c, V_c)$ and neither $V(t) \to 0$ nor
    $(V(t), K(t)) \to (+\infty, +\infty)$.
  - `theorem2_gt_strict_dichotomy_false` and `theorem2_gt_strict_dichotomy_false_concrete` in
    [`SaddleSeparatrix.lean`](Papers/arxiv_2503_10670/SaddleSeparatrix.lean): formally refute the universally quantified
    strict two-way dichotomy of Theorem 2 and exhibit a witness at
    $(\lambda_1, \lambda_2, b, d) = (-2, 0, 1, 1)$.
  - `constantTherapy_supercritical_strict_dichotomy_false` in
    [`SaddleSeparatrix.lean`](Papers/arxiv_2503_10670/SaddleSeparatrix.lean): provides a formal counterexample to the Section 2
    supercritical constant-therapy strict two-way dichotomy at
    $(\lambda_1, \lambda_2, b, d, E_c, E_a) = (1, 0, 1, 1, 3, 0)$.

## Source & Attribution

- **Title**: *A mathematical perspective on the paradox that chemotherapy sometimes works backwards*
- **Author(s)**: Luis A. Fernández, Isabel Lasheras, Cecilia Pola
- **Copyright**: Copyright © 2025 Luis A. Fernández, Isabel Lasheras, Cecilia Pola (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2503.10670 (`arXiv:2503.10670v1`); arXiv q-bio.TO (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Formalized Scope

All declarations in `Papers.arxiv_2503_10670` are proved **under standard Lean axioms**
(`propext`, `Classical.choice`, `Quot.sound`), with no `sorry`s, no extra axioms, and no assumed
open conjectures.

The formalization covers all analytical mathematical models, global well-posedness and regularity
results (`Theorem 1`, `Theorem 2`, `Theorem 3`), `Remark 1`, constant-effect reductions and
existence of abnormal initial states in $(0, V_c)^2$ (Section 2), linear bolus pharmacokinetic
concentration and AUC derivations (`Proposition 1`) together with average drug-effect identities
(Section 4), and parameter-domain validation for Table 1 and initial points $(P_1)$, $(P_2)$ from
`arxiv.tex`. Numerical ODE integrations, discretized phase-plane
plots, and Monte Carlo timing/parameter-sensitivity tables (Figures 1–9 and Tables 2–8) are
outside the analytical scope.

**Note on Theorem 2 and Section 2 ($b > \lambda_2$)**: Theorem 2 and its Section 2
supercritical constant-therapy corollary ($E_c > 1$, $\lambda_2(1 + E_a) < b$) omit the stable
separatrix of the saddle equilibrium $(V_c, V_c)$ (resp. $(\hat{V}_c, \hat{V}_c)$). The sharp
three-way trichotomy and off-separatrix dichotomy are proved in [`AsymptoticsNeg`](Papers/arxiv_2503_10670/AsymptoticsNeg.lean)
and [`ConstantTherapy`](Papers/arxiv_2503_10670/ConstantTherapy.lean), and the formal counterexamples refuting the strict
two-way claim are proved in [`SaddleSeparatrix`](Papers/arxiv_2503_10670/SaddleSeparatrix.lean) and documented in
`## Formalization Notes`.

## Module Map

| Module | Source Coverage | Summary |
|:--- |:--- |:--- |
| [`Papers.arxiv_2503_10670`](Papers/arxiv_2503_10670/) | Root export | Re-exports all seven paper modules |
| [`Model`](Papers/arxiv_2503_10670/Model.lean) | Section 1 | Untreated, log-kill, Norton–Simon, and antiangiogenic ODE fields (`EV1`–`EK3`, `EVK`, `EVKwT`), `Emax`/linear effects (`EEC`, `EECA`), critical volume $V_c$, vascular nullcline $\gamma(V)$, smoothness |
| [`GlobalExistence`](Papers/arxiv_2503_10670/GlobalExistence.lean) | Theorems 1–2, Remark 1 | Global forward existence, uniqueness, positivity, and $C^\infty$ smoothness for `EVK` ($\lambda_1 > 0$ and $\lambda_1 < 0$), equilibrium invariance, finite-time non-vanishing |
| [`AsymptoticsPos`](Papers/arxiv_2503_10670/AsymptoticsPos.lean) | Theorem 1 (`T1`) | Global asymptotic convergence to $(V_c, V_c)$ for $b > \lambda_2$ and $(0, 0)$ for $b \le \lambda_2$ when $\lambda_1 > 0$ |
| [`AsymptoticsNeg`](Papers/arxiv_2503_10670/AsymptoticsNeg.lean) | Theorem 2 (`T2`) | Phase-plane sectors $Q_1$–$Q_4$ / $\tilde{Q}_1$–$\tilde{Q}_3$, unconditional dichotomy for $b \le \lambda_2$, sharp trichotomy and off-separatrix dichotomy for $b > \lambda_2$ |
| [`ConstantTherapy`](Papers/arxiv_2503_10670/ConstantTherapy.lean) | Section 2, Table 1 | Equivalence with rescaled untreated flow, subcritical ($E_c < 1$) and supercritical ($E_c > 1$) asymptotics, normal/abnormal states, existence of abnormal points in $(0, V_c)^2$, Table 1 and $(P_1), (P_2)$ validation |
| [`SaddleSeparatrix`](Papers/arxiv_2503_10670/SaddleSeparatrix.lean) | Theorem 2, Section 2 formalization note | Existence of an off-equilibrium positive trajectory converging to $(V_c, V_c)$ for every $b > \lambda_2$ and formal refutations of the strict two-way dichotomy |
| [`NonautonomousPK`](Papers/arxiv_2503_10670/NonautonomousPK.lean) | Theorem 3 (`T3`), Proposition 1 (`c(t),AUCnocd`) | Global $W^{1,\infty}[0,T]$ well-posedness of `EVKwT` for piecewise continuous drug effects, explicit bolus PK solution `c(t)`, distributional weak form, AUC formula, and average-effect identities (`Ea`, `E100`, `EcAp`) |

## Shared Upstream Foundations

General ODE and real-analysis infrastructure is imported from `Mathlib`, `TauCeti`, and
`PaperLib`:

- `PaperLib.Analysis.ODE.AutonomousFlow`, `PaperLib.Analysis.ODE.NonlinearComparison`,
  `PaperLib.Analysis.ODE.NonautonomousFlow`, `PaperLib.Analysis.ODE.PiecewiseGluing`
- `TauCeti.Analysis.ODE.Regularity`, `TauCeti.Analysis.ODE.Gronwall.Interior`,
  `TauCeti.Analysis.ODE.ScalarComparison`
- `Mathlib` (higher-order differentiability, mean-value bounds, Gronwall estimates, interval
  integration, connected-set topology, and special functions)
