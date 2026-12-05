# Sensitivity Analysis of the Consistency Assumption (`arXiv:2512.21379v1`)

Lean 4 formalization of Brian Knaeble, Qinyun Lin, Erich Kummerfeld, and Kenneth A. Frank, *"Sensitivity Analysis of the Consistency Assumption"* (`arXiv:2512.21379v1`), verified under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

The following discrepancies were identified when formalizing Brian Knaeble, Qinyun Lin, Erich Kummerfeld, and Kenneth A. Frank, *"Sensitivity Analysis of the Consistency Assumption"* (`arXiv:2512.21379v1`, compiled source `Short.tex`):

1. **Strict vs. non-strict inequalities in the shifted causal identification interval (`Short.tex:358`, Eq. (16))**:
   - *Compiled source*: From $L \le \psi \le U$ (Eq. (14), line 345) and $K = \frac{1}{N}\sum_{i=1}^N K_i$ (Eq. (15), line 352), line 358 displays strict inequalities $L - K < \tau < U - K$.
   - *Discrepancy*: Since $\tau = \psi - K$, equality holds on one or both sides whenever $L = \psi$ or $\psi = U$ (in particular in the randomized-trial case $f = 0$ on line 347, where the text notes $L = \psi = U$).
   - *Formalization & counterexample*: Formalized with non-strict inequalities $L - K \le \tau \le U - K$ in `PopulationStudy.causalEstimand_mem_shifted_bounds` (`Papers/arxiv_2512_21379/Sensitivity.lean`), with a compiling counterexample on a non-degenerate 4-unit population study at $f = 0$ in `not_strict_maininterval_at_f_eq_zero` (`Papers/arxiv_2512_21379/Applications.lean`).

2. **Lower bound of the background linear program on the open unit cube in the golf application (`Short.tex:433`, Section 4.1)**:
   - *Compiled source*: With Table 1 cell proportions $(0.005, 0.05, 0.495, 0.45)$ and variance bounds $(f, g) = (0.125, 0.03)$, line 433 states that solving `(13)` yields $0.05 \le \psi \le 0.43$.
   - *Discrepancy*: On a discrete grid restricted to $\pi \in [0.01, 0.99]$, the discretized program has minimum $\approx 0.0455$ (rounding to $0.05$). Over the full open unit cube $C = (0, 1)^3$ defined in line 311, however, placing mass near $\pi = 0.99$ with $r_0 = 0.99$ keeps $(1 - \pi)r_0$ small while allowing $r_1 - r_0 < 0$, yielding LP-feasible distributions with objective $-232/825 \approx -0.2812 < 0.05$ (and continuous infimum $\approx -0.296$).
   - *Formalization & counterexample*: `golfNegWitness_feasible` and `not_five_hundredths_le_lpMinBound_golf` (`Papers/arxiv_2512_21379/Applications.lean`) construct an explicit two-point LP-feasible distribution on `UnitCube3` with objective $-232/825$, paired with dual and primal certificates `-3/10 ≤ lpMinBound ≤ -232/825` and `43/100 ≤ lpMaxBound ≤ 9/20`.

3. **Arithmetic rounding in the Table 3 vaccine risk difference (`Short.tex:486, 504`, Section 4.3)**:
   - *Compiled source*: Using the Table 3 trial counts ($8 / 21{,}728$ vaccinated cases and $162 / 21{,}720$ unvaccinated cases), lines 486 and 504 state that the risk difference is $-0.64\%$.
   - *Discrepancy*: The exact risk difference from Table 3 is $8/21{,}728 - 162/21{,}720 = -4357/614495 \approx -0.0070904$ ($-0.71\%$), while subtracting the rounded percentages printed in line 486 ($0.04\% - 0.7\%$) gives $-0.66\%$.
   - *Formalization & counterexample*: `vaccineData_riskDiff_eq` and `vaccineData_riskDiff_ne_neg_sixty_four_ten_thousandths` (`Papers/arxiv_2512_21379/DrugAndVaccine.lean`) establish the exact rational value $-4357/614495$ and its inequality with $-64/10000$.

## Source & Attribution

- **Title**: *Sensitivity Analysis of the Consistency Assumption*
- **Author(s)**: Brian Knaeble, Qinyun Lin, Erich Kummerfeld, Kenneth A. Frank
- **Copyright**: Copyright © 2025 Brian Knaeble, Qinyun Lin, Erich Kummerfeld, Kenneth A. Frank (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2512.21379 (`arXiv:2512.21379v1`); arXiv stat.ME (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Module Overview

- [`Papers/arxiv_2512_21379.lean`](Papers/arxiv_2512_21379/) — root module importing and re-exporting all formalization components.
- [`Papers/arxiv_2512_21379/Model.lean`](Papers/arxiv_2512_21379/Model.lean) — Section 2 ("Notation and definitions"):
  - Three-stage filtered probability spaces `ThreeStageSpace` built on `MeasureTheory.Filtration` ($\mathcal{F}_{i,0} \subseteq \mathcal{F}_{i,1} \subseteq \mathcal{F}_{i,2}$), measure-preserving measurable equivalences `MeasureSpaceIso`, and `IndividualTrial` with outset isomorphisms at $\mathcal{F}_{i,0}$ and optional intermediate-time isomorphisms `IntermediateIso` at $\mathcal{F}_{i,1}$ (Eq. (1)).
  - Dichotomous treatment $X_i$, natural outcome $Y_i$, stochastic potential outcomes $Y_{i,x}$ (Eq. (2)), propensity $\pi_i$, interventional prognosis $r_i(x)$ (Eq. (3)), natural conditional prognosis $r_{i|x}$ (Eq. (4)), and intermediate conditional prognosis $E(Y_i \mid \mathcal{F}_{i,1})$ with tower property.
  - Stochastic consistency $(Y_i \mid X_i = x) =^d Y_{i,x}$ (Eq. (5)) via `ProbabilityTheory.IdentDistrib` and equivalence with $r_{i|x} = r_i(x)$ (Eq. (6)) under $0 < \pi_i < 1$.
  - Finite population `PopulationStudy` with uniform measure $\mathrm{Pr}$, background/version/observed/interventional unconfounding (Eqs. (7)–(10)), and estimands $\tau$ (Eq. (11)) and $\psi$ (Eq. (12)).
- [`Papers/arxiv_2512_21379/Sensitivity.lean`](Papers/arxiv_2512_21379/Sensitivity.lean) — Section 3 ("Mathematical methods"):
  - Open unit 3-cube `UnitCube3`, contingency table data `ContingencyData`, background linear program feasibility `IsBackgroundLPFeasible` (Eq. (13)), and partial-identification bounds `[lpMinBound, lpMaxBound]` (Eq. (14)).
  - Point-identification collapse $L = \mathrm{RD} = U$ in randomized experiments ($f = 0$), general dual certificates (`lpObjective_ge_of_dual`, `lpObjective_le_of_dual`, four-corner specializations), and finite discrete measure feasibility (`discreteCubeMeasure_feasible`).
  - Individual and population version-confounding bias parameters $K_i$ and $K$ (Eq. (15)), exact identity $\tau = \psi - K$, shifted causal identification interval $L - K \le \tau \le U - K$ (Eq. (16), repaired from strict `<`), Cornfield-style null conditions, and the decomposition $K_i = \delta_{i,1} + \delta_{i,2}$ (Eqs. (17a)–(19)) under Eq. (1).
- [`Papers/arxiv_2512_21379/Applications.lean`](Papers/arxiv_2512_21379/Applications.lean) — Joint non-vacuity and Section 4.1:
  - Concrete non-degenerate `FiniteStageSpace` and `mkThresholdTrial` / `mkThresholdIso` constructors with strictly nested filtrations $\mathcal{F}_0 \subsetneq \mathcal{F}_1 \subsetneq \mathcal{F}_2$, joint non-vacuity witness `heterogeneousStudy_joint_nonvacuity`, and compiling counterexample `not_strict_maininterval_at_f_eq_zero` for Eq. (16).
  - Golf putting study (Table 1, Section 4.1): exact table statistics ($RR = 10$, $\mathrm{RD} = 9/100$), certified LP brackets (`-3/10 ≤ L ≤ -232/825` and `43/100 ≤ U ≤ 9/20`), and golfer version-confounding witness `golfTrial` ($\delta_{i,1} = 0$, $K_i = \delta_{i,2} = 5/12 \ge 0.05$).
- [`Papers/arxiv_2512_21379/DrugAndVaccine.lean`](Papers/arxiv_2512_21379/DrugAndVaccine.lean) — Sections 4.2–4.3:
  - PATH marijuana and hard-drug study (Table 2, Eq. (20)): exact relative risk ($RR = 613369/53998 \approx 11.36$), dual and primal LP certificates ($0 < 7/50 \le L \le 37/250$ and $103/200 \le U \le 53/100$), and inconsistency-bias witness `drugTrial` ($\delta_{i,1} \neq 0$, $\tau_i = 0$, $K_i \ge 0.15$).
  - BNT162b2 vaccine trials (Table 3, Eq. (21)): exact Table 3 arm risks and risk difference ($\mathrm{RD} = -4357/614495 \approx -0.709\%$), randomized-trial point identification at $f = 0$, general bias-toward-the-null theorem under $r_i(0) > r_{i|0} = r_{i|1} > r_i(1)$, and open-label witness `vaccineOpenLabelTrial` ($\delta_{i,1} = 0$, $\delta_{i,2} > 0$).

## Scope & Mathematical Notes

- All theorems are proven in Lean 4 (`v4.36.0`) under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
- Narrative exposition, the photograph in Figure 1 (`Approach.jpg`), and informal finite-sample Law-of-Large-Numbers approximations connecting empirical cell counts to population expectations are outside the formal theorem scope; finite-population empirical bridges are formulated explicitly via `ContingencyData.ofPopulationStudy` and `IsBackgroundLPFeasible`.
- Three minor statement discrepancies in `arXiv:2512.21379v1` are documented with compiling counterexamples in `## Formalization Notes`.
