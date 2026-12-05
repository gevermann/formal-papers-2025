# Recurrent Neural Operators: Stable Long-Term PDE Prediction (`arXiv:2505.20721v1`)

Lean 4 formalization of the mathematical definitions, neural operator architectures, autoregressive error bounds, universal approximation results, and benchmark PDE formulations in Zaijun Ye, Chen-Song Zhang, and Wansheng Wang, *"Recurrent Neural Operators: Stable Long-Term PDE Prediction"* (`arXiv:2505.20721v1`).

## Formalization Notes

Source version checked: `arXiv:2505.20721v1` (`RNO.tex`).

None.

## Source & Attribution

- **Title**: *Recurrent Neural Operators: Stable Long-Term PDE Prediction*
- **Author(s)**: Zaijun Ye, Chen-Song Zhang, Wansheng Wang
- **Copyright**: Copyright © 2025 Zaijun Ye, Chen-Song Zhang, Wansheng Wang (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2505.20721 (`arXiv:2505.20721v1`); arXiv cs.LG (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Module Overview

All declarations reside in `namespace Papers.arxiv_2505_20721` and are re-exported by `Papers/arxiv_2505_20721.lean`:

- **`Papers/arxiv_2505_20721/Architecture.lean`** (Section 1 Eq. 1, Section 3.1 Eq. 2, Appendix A.1–A.2):
  - Time-dependent PDE evolution problem (`EvolutionProblem`, `IsEvolutionSolution`).
  - General deep neural operator architecture (`DeepNeuralOperator`, `DeepNeuralOperator.eval`, `affineBias`, `norm_affineBias_sub_le`).
  - Fourier Neural Operator layer (`FNOLayer`, `FNOLayer.eval`, `FNOLayer.unitaryDFT2D_mulVec_eval`, `FNOLayer.norm_sq_eval_le`) built on 2D unitary discrete Fourier transforms and circular convolutions.
  - Multigrid Neural Operator (MgNO) V-cycle hierarchy (`residualCorrectionStep`, `residualCorrection`, `mgnoRestrict`, `mgnoProlong`, `MultigridLevelData`, `MultigridHierarchy`, `MultigridHierarchy.vCycleEval`, `conv2DGridCLM`, `stridedRestrict2DCLM`, `transposedProlong2DCLM`).
- **`Papers/arxiv_2505_20721/ErrorPropagation.lean`** (Section 3.2 Eqs. 3–6, Section 3.3 Theorem 1, Appendix B, Appendix D.3):
  - Forward Euler time-stepping (`eulerStep`, `IsEulerSequence`), Teacher Forcing single-step objective (`teacherForcingLoss`, `teacherForcingLoss_eq_zero_iff`), Recurrent Neural Operator (RNO) rollout (`autoregressiveRollout`), trajectory training loss (`rnoTrajectoryLoss`, `rnoTrajectoryLoss_eq_zero_iff`), and maximum horizon error (`horizonMaxError`).
  - Teacher Forcing stability bound (`theorem_error_estimate_tf`), RNO rollout stability bound (`theorem_error_estimate_rno`), and the combined error estimate comparison (`theorem_error_estimate_comparison`, `theorem_error_estimate_comparison_timeDep`, `rno_bound_lt_tf_bound`) proving that RNO reduces the per-step error amplification factor relative to Teacher Forcing.
  - Mean relative $L^2$ evaluation metric (`meanRelativeL2Error`, `meanRelativeL2Error_nonneg`, `meanRelativeL2Error_self`, `meanRelativeL2Error_smul`).
- **`Papers/arxiv_2505_20721/MgNOBounds.lean`** (Appendix B Proposition 1 and Lemma 1):
  - Boundedness and global Lipschitz continuity of MgNO V-cycles and deep neural operators (`residualCorrection_bounded`, `multigridHierarchy_vCycle_bounded`, `deepNeuralOperator_lipschitz`, `mgno_bounded`, `mgno_vCycle_bounded`, `concreteGridVcycleHierarchy`), formalizing Proposition 1.
  - Universal approximation of continuous operators on compact subsets of $H^s_{\mathrm{per}}([0,1]^2)$ (`periodicFourierEncode`, `periodicFourierDecode`, `PeriodicSobolevNeuralOperator`, `exists_neuralOperator_approx_compact`), formalizing Lemma 1.
- **`Papers/arxiv_2505_20721/BenchmarkPDEs.lean`** (Appendix C.1–C.5, Eq. 7):
  - 2D periodic differential calculus (`IsPeriodic2D`, `Periodic2DDiffOps`, `coordDiffOps`, `trigMode2D`) and benchmark PDE formulations for transient heat conduction (`heatConductionProblem`), Allen–Cahn (`allenCahnProblem`), Cahn–Hilliard (`cahnHilliardProblem`, `cahnHilliard_zero_mean_mode`), and 2D Navier–Stokes in vorticity form (`navierStokesVorticityProblem`, `isDivergenceFree2D_perpGrad`).
  - Periodic Gaussian process covariance kernel (`periodicGPKernel`) with symmetry, unit diagonal, positivity, upper bound $1$, $\mathbb{Z}^2$-periodicity, and positive semidefiniteness (`periodicGPKernel_posSemidef`).

## Verification & Scope

- Every mathematical definition, equation, proposition, lemma, and theorem in `RNO.tex` (Sections 1, 3.1–3.3, and Appendices A–C and D.3) is formalized and verified under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
- Empirical experimental tables, runtime timings, and training curves in Section 4 and Appendix D.1–D.2 are empirical benchmark measurements outside formal proof scope.
