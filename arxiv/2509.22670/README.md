# Modeling Tennis In-Match Momentum Using Probability Method (`arXiv:2509.22670v1`)

This directory contains a Lean 4 formalization of the Tennis Momentum Model (TMM) introduced by Jackson Graves, Daniel X. Guo, Ridge Shepherd, and Alexander Young in *Modeling Tennis In-Match Momentum Using Probability Method* (`arXiv:2509.22670v1`).

## Source & Attribution

- **Title**: *Modeling Tennis In-Match Momentum Using Probability Method*
- **Author(s)**: Jackson Graves, Daniel X. Guo, Ridge Shepherd, Alexander Young
- **Copyright**: Copyright © 2025 Jackson Graves, Daniel X. Guo, Ridge Shepherd, Alexander Young (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2509.22670 (`arXiv:2509.22670v1`); arXiv stat.AP (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Formalization Summary

All mathematical definitions, equations, structural identities, asymptotic limits, and point-by-point match trajectory properties from Sections 2–4 and Figures 1–7 of `arXiv:2509.22670v1` (`MCMtennis.tex`) are formalized and verified under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with all paper-specific declarations placed inside `namespace Papers.arxiv_2509_22670`.

## Formalization Notes

Routine mathematical domain hypotheses are stated explicitly on the corresponding theorems:
- **Scoring probabilities (Equations (1)–(2))**: Positive serve attempts (`0 < serveAttempts`) and `pointsWon ≤ serveAttempts` are packaged in `ServeRecord.WellFormed` for probability ratios; Lean's total division sets `0 / 0 = 0` when `serveAttempts = 0`.
- **Rally-count efficiency (Equations (3)–(5))**: Decay parameter `r > 1` is required for strict monotonicity and asymptotic convergence to `(r - 2) / (r - 1)`, and `r ≥ 2` is the sharp threshold for global `[0, 1]` preservation across all rally counts.
- **Long-term probability and full TMM (Equations (6)–(8))**: Positive combined expected match points (`0 < totalExpectedPoints expectedPtsA expectedPtsB`) and match-horizon bounds (`(n : ℝ) ≤ totalExpectedPoints expectedPtsA expectedPtsB`) are required for `[0, 1]` preservation of `longTermProb` and `tennisMomentum`.
- **Wimbledon match trajectories (Section 4, Figures 1–7)**: Match-horizon bounds `(t : ℝ) ≤ totalExpectedPoints m.expectedPtsA m.expectedPtsB` and well-formedness premises `MatchPremise.WellFormed` are stated explicitly in unit-interval bounds. Because the raw point-by-point CSV dataset referenced in Section 4 (`Wimbledon_featured_matches.csv`) is not included in the arXiv LaTeX source bundle, Section 4 is formalized via general point-by-point cumulative trajectory laws together with concrete `MatchPremise` and `PointEvent` instantiations capturing the qualitative dynamics of the 2023 Wimbledon Final (Alcaraz vs. Djokovic) and 2023 Wimbledon Semifinal (Alcaraz vs. Medvedev).

## Section-to-Module Mapping

| Source Section / Figures | Lean Module | Key Declarations |
|:--- |:--- |:--- |
| Section 2.1 (Historical Scoring Probability, Eq. (1)) | `Papers/arxiv_2509_22670/ScoringProbability.lean` | `ServeRecord`, `historicalServeProb`, `historicalReturnProb`, `historicalPointProb`, `rallyBernoulliPMF` |
| Section 2.2 (Instant Scoring Probability, Eq. (2)) | `Papers/arxiv_2509_22670/ScoringProbability.lean` | `instantServeProb`, `instantReturnProb`, `instantPointProb`, `instantServeProb_winPoint_gt`, `instantServeProb_losePoint_lt` |
| Section 2.3 (Efficiency, Eqs. (3)–(5) & Figs. 1, 3, 6) | `Papers/arxiv_2509_22670/Efficiency.lean` | `efficiency`, `efficiency_zero`, `efficiency_three`, `efficiency_strictAnti`, `efficiency_eq_closedForm`, `tendsto_efficiency_atTop`, `loserEfficiency` |
| Section 3.1 (Short-Term Prediction Model) | `Papers/arxiv_2509_22670/MomentumModel.lean` | `shortTermMomentum`, `linearShortTermMomentum`, `shortTermMomentum_smul_prob`, `linearShortTermMomentum_strictAnti_rally` |
| Section 3.2 (Long-Term Probability & Full TMM, Eqs. (6)–(8)) | `Papers/arxiv_2509_22670/MomentumModel.lean` | `longTermProbRate`, `longTermProbScale`, `totalExpectedPoints`, `longTermProb`, `tennisMomentum`, `longTermProb_crossing` |
| Section 4.1–4.2 (Wimbledon Experiments & Figs. 1–7) | `Papers/arxiv_2509_22670/MatchTrajectory.lean` | `PointEvent`, `MatchPremise`, `cumulativeServeRecordA`, `cumulativeServeRecordB`, `playerALongTermProb`, `playerBLongTermProb`, `playerATrajectoryMomentum`, `playerBTrajectoryMomentum`, `wimbledonFinalPremise`, `wimbledonFinal_momentum_shift`, `wimbledonSemifinalPremise`, `wimbledonSemifinal_dominance_widens` |
| Umbrella Export | `Papers/arxiv_2509_22670.lean` | Re-exports all four modules |
