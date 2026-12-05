# Activated Backstepping with Control Barrier Functions for the Safe Navigation of Automated Vehicles

Lean 4 formalization of Laszlo Gacsi, Max H. Cohen, and Tamas G. Molnar, *Activated Backstepping with Control Barrier Functions for the Safe Navigation of Automated Vehicles* (`arXiv:2508.20822v1`, DOI `10.1109/LCSYS.2025.3577096`, 2025), proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

Formalized source: `lcss_cdc_2025.tex` (`arXiv:2508.20822v1`, DOI `10.1109/LCSYS.2025.3577096`).

None.

## Source & Attribution

- **Title**: *Activated Backstepping with Control Barrier Functions for the Safe Navigation of Automated Vehicles*
- **Author(s)**: Laszlo Gacsi, Max H. Cohen, Tamas G. Molnar
- **Copyright**: Copyright © 2025 Laszlo Gacsi, Max H. Cohen, Tamas G. Molnar (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2508.20822 (`arXiv:2508.20822v1`); DOI: https://doi.org/10.1109/LCSYS.2025.3577096; arXiv math.DS (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

This formalization covers all definitions, lemmas, theorems, corollaries, remarks, and analytical case studies in `lcss_cdc_2025.tex` (`arXiv:2508.20822v1`) under standard Lean axioms:

- **Section II.A (Control Barrier Functions & Safety Filters)**: Control-affine systems $\dot{x} = f(x) + g(x)u$, Definition 1, Lemma 1 (`cbf_lemma_with`, `cbf_lemma_with_on`, `cbf_lemma`), Theorem 1 on forward invariance (`isSafeOn_of_cbf`, `isSafeOn_of_cbf_on`, `cbf_maximal_safe_trajectory`, `cbf_global_safe_trajectory_of_compact`), weighted quadratic safety-filter optimization (`qpSafetyFilter_feasible`, `qpSafetyFilter_minimizer`), and smooth safety filters (`smoothSafetyFilter`, `smoothSafetyFilter_strict`).
- **Section II.B (High-Relative-Degree CBFs & Backstepping)**: Output constraint sets $C = \{x \mid \psi(y(x)) \ge 0\}$, relative-degree-two assumption (`HasRelDegTwoAssumption`), high-order CBFs (`hocbf`), rectified CBFs (`recbf`, `isControlBarrierFunctionWith_recbf`), single-integrator virtual-controller assumption (`HasSingleIntAssumption`), and classical backstepping CBFs (`backsteppingCBF`, `isControlBarrierFunctionWith_backsteppingCBF`).
- **Section III (Activated Backstepping CBFs)**: Rectified quadratic unit (`requ`), rectified extended class-$\mathcal{K}$ functions (`rectifiedExtClassK`), switching function $s(x)$ (`switchingFun`), activated backstepping CBF (`activatedBacksteppingCBF`), Theorem 2 (`isControlBarrierFunctionWith_activatedBacksteppingCBF_on`, `isControlBarrierFunctionWithOn_activatedBacksteppingCBF_on`, `isControlBarrierFunctionWith_activatedBacksteppingCBF`), Corollary 1 (`isSafeOn_activatedBacksteppingCBF`, `isSafeOn_activatedBacksteppingCBF_on_domain`), smooth virtual controller construction (`singleIntSmoothVirtualControl_topdyn`), and Remark 1 controller bypass, safe-set enlargement, and ReCBF comparison (`qpSafetyFilter_activatedBacksteppingCBF_of_nonneg`, `smoothSafetyFilter_activatedBacksteppingCBF_of_nonneg`, `backsteppingCBF_le_activatedBacksteppingCBF_of_nonneg`, `backsteppingCBF_le_activatedBacksteppingCBF_signedSq`, `backsteppingCBF_safeSet_subset_activatedBacksteppingCBF`, `recbf_zero_not_strict_cbf_at`).
- **Section III.A (Inverted Pendulum Comparative Example)**: Dynamics and constraint verification (`pendulum_relDegTwo`, `pendulum_singleInt`), HOCBF failure (`pendulumHOCBF_not_cbf`), ReCBF validity and large-$\varepsilon$ failure (`pendulumReCBF_isCBF`, `pendulumReCBF_not_cbf_of_large_eps`), compact elliptical backstepping safe set (`pendulumBacksteppingCBF_isCBF`, `pendulumBacksteppingCBF_safeSet_compact`), unbounded ABC safe set with safe-quadrant boundary coincidence (`pendulumABC_isCBF`, `pendulumABC_safeSet_not_bounded`, `pendulumABC_eq_psi_of_safe_quadrant`), and paper parameter checks.
- **Section IV (Safe Navigation of Automated Vehicles)**: Kinematic bicycle model (`bicycleF`, `bicycleG`, `bicycleY`, `bicycleObstaclePsi`), relative-degree-two and single-integrator verification (`bicycle_relDegTwo`, `bicycle_singleInt`), obstacle-avoidance virtual controller (`bicycleVirtualControl`, `bicycleVirtualControl_topdyn`), obstacle-avoidance ABC (`bicycleABC`, `bicycleABC_isCBF`), lane-keeping QP safety filter (`bicycleLaneKeepingDesiredControl`, `bicycleSafeController`, `bicycleSafeController_eq_desired_of_nonneg`), and Table I parameter and state witnesses (`bicycleTableI_cbf_and_witnesses`).

Numerical simulation trajectory figures (`figures/mainplot.pdf`, `figures/pend_final.pdf`, `figures/bic_results.pdf`) are empirical plots and are not formalized.

## Module Map

| Source section | Lean module | Key declarations |
|:--- |:--- |:--- |
| Section II.A (Def. 1, Thm. 1, Lem. 1) | `Papers/arxiv_2508_20822/ControlBarrier.lean` | `controlAffineSystem`, `closedLoopField`, `dotH`, `IsControlBarrierFunctionWith`, `IsControlBarrierFunctionWithOn`, `IsControlBarrierFunction`, `IsSafeOn`, `cbf_lemma_with`, `cbf_lemma_with_on`, `cbf_lemma`, `isSafeOn_of_cbf`, `isSafeOn_of_cbf_on`, `cbf_maximal_safe_trajectory`, `cbf_global_safe_trajectory_of_compact` |
| Section II.A (Safety filters) | `Papers/arxiv_2508_20822/SafetyFilter.lean` | `weightedInner`, `weightedNormSq`, `cbfGradientVec`, `lambdaQP`, `qpSafetyFilter`, `IsWeightedSafetyFilterMinimizer`, `qpSafetyFilter_feasible`, `qpSafetyFilter_minimizer`, `lambdaSmooth`, `smoothSafetyFilter`, `smoothSafetyFilter_strict` |
| Section II.B (Assump. 1–2, HOCBF, ReCBF, BS) | `Papers/arxiv_2508_20822/HighRelativeDegree.lean` | `constraintSet`, `dotY`, `dotPsi`, `decouplingMap`, `decouplingMatrix`, `HasRelDegTwoAssumption`, `hocbf`, `recbf`, `isControlBarrierFunctionWith_recbf`, `HasSingleIntAssumption`, `backsteppingCBF`, `isControlBarrierFunctionWith_backsteppingCBF` |
| Section III (Thm. 2, Cor. 1, Rem. 1) | `Papers/arxiv_2508_20822/ActivatedBackstepping.lean` | `requ`, `rectifiedExtClassK`, `signedSq`, `switchingFun`, `activatedBacksteppingCBF`, `isControlBarrierFunctionWith_activatedBacksteppingCBF_on`, `isControlBarrierFunctionWithOn_activatedBacksteppingCBF_on`, `isControlBarrierFunctionWith_activatedBacksteppingCBF`, `isSafeOn_activatedBacksteppingCBF`, `isSafeOn_activatedBacksteppingCBF_on_domain`, `singleIntSmoothVirtualControl_topdyn`, `qpSafetyFilter_activatedBacksteppingCBF_of_nonneg`, `smoothSafetyFilter_activatedBacksteppingCBF_of_nonneg`, `backsteppingCBF_le_activatedBacksteppingCBF_signedSq`, `backsteppingCBF_safeSet_subset_activatedBacksteppingCBF`, `recbf_zero_not_strict_cbf_at` |
| Section III.A (Inverted pendulum) | `Papers/arxiv_2508_20822/InvertedPendulum.lean` | `pendulumF`, `pendulumG`, `pendulumY`, `pendulumPsi`, `pendulum_relDegTwo`, `pendulum_singleInt`, `pendulumHOCBF_not_cbf`, `pendulumReCBF_isCBF`, `pendulumReCBF_not_cbf_of_large_eps`, `pendulumBacksteppingCBF_isCBF`, `pendulumBacksteppingCBF_safeSet_compact`, `pendulumABC_isCBF`, `pendulumABC_safeSet_not_bounded`, `pendulumABC_eq_psi_of_safe_quadrant`, `pendulumABC_paper_params_isCBF` |
| Section IV (Kinematic bicycle, Table I) | `Papers/arxiv_2508_20822/KinematicBicycle.lean` | `bicycleF`, `bicycleG`, `bicycleY`, `bicycleObstaclePsi`, `bicycleDomain`, `bicycle_relDegTwo`, `bicycle_singleInt`, `bicycleVirtualControl`, `bicycleVirtualControl_topdyn`, `bicycleABC`, `bicycleABC_isCBF`, `bicycleLaneKeepingDesiredControl`, `bicycleSafeController`, `bicycleSafeController_eq_desired_of_nonneg`, `bicycleTableI_cbf_and_witnesses` |
| Root export | `Papers/arxiv_2508_20822.lean` | Re-exports all six modules in `namespace Papers.arxiv_2508_20822` |
