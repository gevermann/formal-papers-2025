module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Eléa Prat, Richard Martin Lusby, and Pierre
Pinson, "Sufficient A Priori Conditions for the Linear Relaxation of the Energy Storage Scheduling
Problem", arXiv:2508.12999 (v1), https://arxiv.org/abs/2508.12999v1. Original paper copyright
(c) 2025 Eléa Prat, Richard Martin Lusby, and Pierre Pinson, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is
implied. See README.md. -/

public import Papers.arxiv_2508_12999.Defs
public import Papers.arxiv_2508_12999.Dynamics
public import Papers.arxiv_2508_12999.Formulations
public import Papers.arxiv_2508_12999.Cancellation
public import Papers.arxiv_2508_12999.IdealCases
public import Papers.arxiv_2508_12999.InexactConditions
public import Papers.arxiv_2508_12999.SingleNegExact
public import Papers.arxiv_2508_12999.ExactConditions

/-!
# Sufficient A Priori Conditions for the Linear Relaxation of the Energy Storage Scheduling Problem

This umbrella module exports the Lean 4 formalization of Eléa Prat, Richard Martin Lusby, and
Pierre Pinson, *"Sufficient A Priori Conditions for the Linear Relaxation of the Energy Storage
Scheduling Problem"* (`arXiv:2508.12999v1`, 2025), proved unconditionally under standard Lean
axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Module overview

- `Papers.arxiv_2508_12999.Defs`: continuous-dispatch energy storage parameters (`StorageDevice`,
  `EnergyStorage`), charge and discharge speeds and durations (`chargeSpeed`, `chargeDuration`,
  `dischargeSpeed`, `dischargeDuration`), leakage-recoverability (`IsLeakageRecoverable`),
  dispatch schedules (`StorageSchedule`), dual multipliers (`DualMultipliers`), state-transition
  and box-bound feasibility (`HasStorageDynamics`, `HasStorageBounds`, `IsLPFeasible`),
  simultaneous charge/discharge predicates (`HasSimultaneousCDAt`, `HasSimultaneousCD`), and market
  price subsets (`negPriceSet`, `nonnegPriceSet`, `zeroPriceSet`, `posPriceSet`,
  `IsLossyAndNegPrice`).
- `Papers.arxiv_2508_12999.Dynamics`: finite geometric sums (`geomSum`), maximum-charging affine
  iterates (`chargeAffineStep`), multi-period state telescoping (`IsLPFeasible.stateAt_eq_of_le`,
  `IsLPFeasible.state_Icc_eq`, `IsLPFeasible.prevState_eq`), trajectory comparison bounds, and
  explicit LP-feasibility witnesses (`exists_isLPFeasible_of_isLeakageRecoverable`,
  `exists_isLPFeasible_of_sMin_eq_zero`).
- `Papers.arxiv_2508_12999.Formulations`: arbitrage profit (`profit`), complementarity, full
  MILP, LP, and refined MILP formulations (`IsCCFeasible`, `IsMILPFeasible`,
  `IsRefinedMILPFeasible`, `IsLPOptimal`, `IsCCOptimal`, `IsMILPOptimal`, `IsRefinedMILPOptimal`),
  exact relaxation (`IsExactRelaxation`), projection equivalences, and compactness attainment.
- `Papers.arxiv_2508_12999.Cancellation`: Karush-Kuhn-Tucker optimality conditions
  (`IsLPKKTPoint`, `IsLPKKTPoint.simultaneous_cd_eq`, `IsLPKKTPoint.isLPOptimal`) and the
  simultaneous charge/discharge cancellation operator (`cancelSimultaneousCD`).
- `Papers.arxiv_2508_12999.IdealCases`: exactness under strictly positive prices, lossless
  round-trip efficiency, or nonnegative prices (`prop1_part1`, `prop1_part2_of_isLPFeasible`,
  `prop1_part3_of_isLPFeasible`), localization of simultaneous charge/discharge to nonpositive
  prices (`corol1`, `corol1_zero_price_alt`, `corol1_dichotomy`), optimality equivalence of the
  refined MILP relaxation (`exists_isMILPOptimal_of_isRefinedMILPOptimal`,
  `exists_isRefinedMILPOptimal_and_isMILPOptimal`), and two-period LP-infeasibility counterexamples
  (`prop1_part2_literal_counterexample`, `prop1_part3_literal_counterexample`).
- `Papers.arxiv_2508_12999.InexactConditions`: single-period net-energy characterization of
  simultaneous charge/discharge (`lemma1`, `lemma1_iff`, `lemma1_cross_solution_counterexample`),
  single-period fast-storage inexactness (`corol2`, `corol2_of_rho_eq_one`), and multi-period
  longest negative-price run inexactness (`theorem1_of_isNegPriceInterval`, `theorem1_of_disjoint`,
  `theorem1`).
- `Papers.arxiv_2508_12999.SingleNegExact`: feasible dispatch perturbations and exactness over a
  single contiguous strictly negative-price interval (`HasSingleNegPriceInterval`,
  `theorem2_of_isLPFeasible`, `theorem2_literal_exp_of_isLPFeasible`,
  `theorem2_of_isLeakageRecoverable`, `theorem2_of_sMin_eq_zero`,
  `theorem2_of_rho_eq_one_sInit_eq_sMin`, `theorem2_literal_counterexample`).
- `Papers.arxiv_2508_12999.ExactConditions`: alternating nonnegative/negative price-regime
  decompositions (`IsPriceRegimeDecomposition`, `regimeBlocks`), upper-envelope recurrence
  (`regimeEnvelopeStep`, `regimeEnvelopeList`, `hatS`, `hatS_zero`, `hatS_succ`), general
  multi-regime exactness (`theorem3_of_decomposition`, `theorem3`), and the 72-hour fast-versus-slow
  storage benchmark (`table6_fast_exceeds_sMax`, `table6_slow_envelope_eq`,
  `table6_slow_isExactRelaxation`).

## Source correspondence

Anchored to `arXiv:2508.12999v1`: Sections 2–4 of
`sections/sections.tex`, Appendices A–G of `sections/appendix.tex`, and timeline diagrams
`figures/proof_1.tex` and `figures/proof_2.tex`.

## Formalization Notes

See `README.md#formalization-notes` for collegial formalization notes and compiling
counterexamples regarding omitted LP-feasibility hypotheses in Proposition 1(2)–(3) and Theorem 2
when `S̲ > 0` and `ρ < 1`, and per-solution versus cross-solution phrasing in Lemma 1 under tied
strictly negative prices.
-/

public section

namespace Papers.arxiv_2508_12999

end Papers.arxiv_2508_12999
