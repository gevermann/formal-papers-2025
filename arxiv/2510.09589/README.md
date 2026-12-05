# Minimizing the Weighted Makespan with Restarts on a Single Machine (`arXiv:2510.09589`)

Lean 4 (`v4.36.0`) formalization of all definitions, lemmas, propositions, properties, and theorems
in *"Minimizing the Weighted Makespan with Restarts on a Single Machine"* by Aflatoun Amouzandeh,
Klaus Jansen, Lis Pirotton, Rob van Stee, and Corinna Wambsganz (`arXiv:2510.09589`).

## Source & Attribution

- **Title**: *Minimizing the Weighted Makespan with Restarts on a Single Machine*
- **Author(s)**: Aflatoun Amouzandeh, Klaus Jansen, Lis Pirotton, Rob van Stee, Corinna Wambsganz
- **Copyright**: Copyright © 2025 Aflatoun Amouzandeh, Klaus Jansen, Lis Pirotton, Rob van Stee, Corinna Wambsganz (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2510.09589 (`arXiv:2510.09589`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Formalized Results

All declarations live in `namespace Papers.arxiv_2510_09589` and are re-exported by
`Papers/arxiv_2510_09589.lean`.

| Paper item (`main.tex`) | Lean declaration(s) | Module |
| --- | --- | --- |
| Algebraic constants $R_1, R, R_2$, threshold $(2-R)/(R-1)$, LW-phase endpoint $t' = (t+2)/R - 1$ (`main.tex:141,185–238,459`) | `R1`, `R1_eq`, `R1_unique`, `R`, `R_eq`, `R_unique`, `R_other_roots_nonreal`, `llwThreshold`, `lwPhaseEnd`, `lt_lwPhaseEnd_iff`, `R2`, `R2_eq`, `R2_unique` | `Constants.lean` |
| Problem model $1 \mid r_j, \text{online}, \text{restart} \mid W C_{\max}$, $\mathrm{OPT}$, causality, competitive ratio (`main.tex:66–137`) | `Job`, `Instance`, `Instance.IsUnit`, `Run`, `Schedule`, `Schedule.weightedMakespan`, `opt`, `ScheduleAgreesBefore`, `OnlineAlgorithm`, `OnlineUnitAlgorithm`, `IsCompetitive`, `IsUnitCompetitive`, `competitiveRatio`, `unitCompetitiveRatio` | `Defs.lean` |
| **Theorem 1** (`sec:generallb`, `main.tex:139–182`): general lower bound $R_1 \approx 1.4656$ | `general_lower_bound`, `general_lower_bound_not_competitive`, `general_lower_bound_competitiveRatio`, `onlineAlgorithm_nonempty` | `GeneralLowerBound.lean` |
| **LLW algorithm** (`main.tex:185–238`): deterministic online unit-job algorithm & causality | `pickHeaviest`, `llwRuns`, `llwSchedule`, `llw`, `onlineUnitAlgorithm_nonempty` | `LLW.lean` |
| **Lemma 1** (`main.tex:242–253`): competitive ratio of LLW is $\ge R$ | `llw_competitive_ratio_ge`, `llw_isUnitCompetitive_ge`, `ofReal_R_le_unitCompetitiveRatio_llw` | `LLWInvariants.lean` |
| **Definition 1 & Proposition 1** (`def:goodset`, `main.tex:271–283`): good set $S$ | `criticalJob`, `criticalBlock`, `IsGoodSetFor`, `IsGoodSet`, `llw_le_of_isGoodSet`, `isGoodSet_of_lightest_and_start_ge`, `isGoodSet_nonvacuous` | `LLWProperties.lean` |
| **Property 1** (`prop:1`, `main.tex:299–313`) | `property_one` | `LLWProperties.lean` |
| **Property 2** (`prop:h`, `main.tex:315–343`) | `property_h` | `LLWProperties.lean` |
| **Case 2** (`main.tex:434–455`): critical job not lightest in $S$ | `llw_le_R_opt_of_not_lightest` | `LLWProperties.lean` |
| **Property 3** (`prop:not2`, `main.tex:346–365`) | `property_not2` | `LLWAnalysis.lean` |
| **Property 4** (`prop:lighter`, `main.tex:368–379`) | `property_lighter` | `LLWAnalysis.lean` |
| **Property 5** (`prop:not1`, `main.tex:381–411`) | `property_not1` | `LLWAnalysis.lean` |
| **Theorem 2** (`main.tex:290–292`): LLW is $R$-competitive and this bound is tight | `llw_le_R_opt`, `llw_is_R_competitive`, `llw_competitive_ratio_tight`, `llw_unitCompetitiveRatio_eq`, `llw_sSup_ratio_eq_R` | `LLWAnalysis.lean` |
| **Theorem 3** (`main.tex:457–492`): unit-job lower bound $R_2 \approx 1.2344$ | `unit_lower_bound`, `unit_lower_bound_not_competitive`, `unit_lower_bound_competitiveRatio` | `UnitLowerBound.lean` |

## Module Overview

- `Papers/arxiv_2510_09589/Constants.lean`: Existence, uniqueness, rational brackets, and algebraic identities for $R_1, R, R_2$, the LLW threshold $(2-R)/(R-1)$, and iterated LW-phase endpoints.
- `Papers/arxiv_2510_09589/Defs.lean`: Scheduling model with release dates, weights, and restarts; optimal weighted makespan `opt` (proved attained by a permutation schedule); strict-past online causality (`ScheduleAgreesBefore`); and competitive-ratio predicates/suprema.
- `Papers/arxiv_2510_09589/GeneralLowerBound.lean`: Proof of Theorem 1 ($R_1$ lower bound on general instances with $p_j \ge 0$) and the concrete non-vacuity witness `ertOnlineAlgorithm`.
- `Papers/arxiv_2510_09589/UnitLowerBound.lean`: Proof of Theorem 3 ($R_2$ lower bound on unit-sized instances $p_j = 1$).
- `Papers/arxiv_2510_09589/LLW.lean`: Well-founded recursive construction of the LLW schedule, validity, and strict-past online causality (`llw : OnlineUnitAlgorithm`).
- `Papers/arxiv_2510_09589/LLWInvariants.lean`: Operational invariants of LLW (no idling, heaviest-available selection, uninterrupted/interrupted run characterizations, weight-scaling and isolated-first-job deletion invariance) and Lemma 1.
- `Papers/arxiv_2510_09589/LLWProperties.lean`: Maximal consecutive critical block $S$, Definition 1, Proposition 1, Case 2, Properties 1–2, and the interruption-chain pigeonhole theorem.
- `Papers/arxiv_2510_09589/LLWAnalysis.lean`: Properties 3–5, Case 1 contradiction, and Theorem 2 (exact $R$-competitiveness and tightness of LLW).

## Modeling Notes

- **Causality (`ScheduleAgreesBefore`)**: Two schedules agree strictly before time $T$ if their run traces truncated to $[0, T)$ coincide (`truncateRun T`). Both `llw` and the general-model witness `ertOnlineAlgorithm` satisfy this causality condition unconditionally, without assuming distinct release times or distinct weights.
- **Zero-processing-time jobs in Theorem 1**: Consistent with Section 2 of the paper, `Job.processing_nonneg` allows $p_j = 0$ in the general model (`OnlineAlgorithm`), whereas unit-job results (`OnlineUnitAlgorithm`, `llw`, Theorems 2–3) require `I.IsUnit` ($p_j = 1$ for all $j$).
- **Full generality in Theorem 2**: Properties 1–5, Case 1, and Case 2 are proved directly for arbitrary unit-job instances (allowing simultaneous arrivals and equal weights), without relying on perturbation assumptions.
