# Lean Formalization of Generalization Error Bound by Rademacher Complexity and Dudley's Entropy Integral (`arXiv:2503.19605v5`)

## Source & Attribution

- **Title**: *Lean Formalization of Generalization Error Bound by Rademacher Complexity and Dudley's Entropy Integral*
- **Author(s)**: Sho Sonoda, Kazumi Kasaura, Yuma Mizuno, Kei Tsukamoto, Naoto Onda
- **Copyright**: Copyright © 2026 Sho Sonoda, Kazumi Kasaura, Yuma Mizuno, Kei Tsukamoto, Naoto Onda (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2503.19605 (`arXiv:2503.19605v5`); arXiv cs.LG (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Scope

This directory contains a complete, `sorry`-free Lean 4 formalization of all mathematical definitions, intermediate lemmas, propositions, theorems, and corollaries in `arXiv:2503.19605v5` (`main-itp2026camera.tex`), proved entirely under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) inside `namespace Papers.arxiv_2503_19605`.

## Module Map

| Module | Paper Section | Key Declarations |
| --- | --- | --- |
| [Defs.lean](Papers/arxiv_2503_19605/Defs.lean) | Sec. 3 & 7 (`main-itp2026camera.tex`) | `Signs`, `signsEquivUnits`, `rademacherFlip`, `empiricalRademacherComplexity`, `empiricalRademacherComplexity_without_abs`, `rademacherComplexity`, `uniformDeviation`, `empiricalRademacherComplexity_le_of_bdd`, `empiricalRademacherComplexity_without_abs_le` |
| [Symmetrization.lean](Papers/arxiv_2503_19605/Symmetrization.lean) | Sec. 4 & 7 (`main-itp2026camera.tex`) | `iIndepFun_eval_comp_pi`, `indepFun_eval_comp_pi_of_ne`, `identDistrib_eval_comp_pi`, `abs_symmetrization_equation`, `expectation_le_rademacher`, `uniform_deviation_expectation_le_two_smul_rademacher_complexity` |
| [Concentration.lean](Papers/arxiv_2503_19605/Concentration.lean) | Sec. 1, 4 & 7 (`main-itp2026camera.tex`) | `uniformDeviation_bounded_difference`, `mcdiarmid_inequality`, `uniformDeviation_sub_expectation_tail_bound`, `uniform_deviation_tail_bound_countable_of_pos`, `separableSpaceSup_eq_real`, `continuous_integral_of_dominated`, `empiricalRademacherComplexity_eq_denseSeq`, `rademacherComplexity_eq_denseSeq`, `uniformDeviation_eq_denseSeq`, `uniform_deviation_tail_bound_separable_of_pos`, `uniform_deviation_pac_bound_countable`, `uniform_deviation_pac_bound_separable` |
| [LinearPredictors.lean](Papers/arxiv_2503_19605/LinearPredictors.lean) | Sec. 5 (`main-itp2026camera.tex`) | `linear_predictor_l2_bound`, `L1Ball`, `LinftyBall`, `linftyBall_eq_closedBall`, `linear_predictor_l1_bound` |
| [EmpiricalNorm.lean](Papers/arxiv_2503_19605/EmpiricalNorm.lean) | Sec. 6 (`main-itp2026camera.tex`) | `empiricalNorm`, `empiricalDist`, `empiricalEvalVec`, `norm_empiricalEvalVec`, `dist_empiricalEvalVec`, `EmpiricalFunctionSpace`, `toEmpiricalFunctionSpace`, `empiricalSpaceFunc`, `dist_eq_empiricalDist_empiricalSpaceFunc`, `abs_rademacher_avg_le_empiricalNorm` |
| [Dudley.lean](Papers/arxiv_2503_19605/Dudley.lean) | Sec. 6 & 7 (`main-itp2026camera.tex`) | `dudley_entropy_integral_bound`, `dudley_entropy_integral_bound_abs` |
| `arxiv-2503.19605.lean` | All sections | Barrel re-export of all modules in `Papers.arxiv_2503_19605` |
