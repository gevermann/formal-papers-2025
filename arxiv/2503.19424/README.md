# A linear, unconditionally stable, second order decoupled method for the Ericksen–Leslie model with SAV approach (`arXiv:2503.19424`)

Lean 4 formalization under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) of the analytical formulations, semi-discrete time-stepping schemes, unconditional discrete energy stability theorems, decoupled subproblem decompositions, and benchmark analytical fields in Ruonan Cao and Nianyu Yi, *"A linear, unconditionally stable, second order decoupled method for the Ericksen-Leslie model with SAV approach"*, `arXiv:2503.19424v2` (dated 2025-10-30).

## Formalization Notes

The following two typographical discrepancies appear in the compiled LaTeX source `review1_SAVFEM4NLCF.tex` of Ruonan Cao and Nianyu Yi, *"A linear, unconditionally stable, second order decoupled method for the Ericksen-Leslie model with SAV approach"*, `arXiv:2503.19424v2` (dated 2025-10-30). Both are resolved in the repaired Lean 4 statements and accompanied by executable counterexamples to the literal printed formulas.

### 1. Undefined Symbol $M$ in the Energy Inequality of `Theorem 3.1`

- **Source location**: `review1_SAVFEM4NLCF.tex`, Section 3, `Theorem 3.1`, Eq. (3.5) (line 748).
- **Printed formula**:
  $$E^*(\mathbf{u}^{n+1}, \mathbf{d}^{n+1}, q^{n+1}, p^{n+1}, s^{n+1}) + 2\Delta t \lambda M \|\mathbf{w}^{n+1}\|^2 + \nu\Delta t \|\nabla \mathbf{u}_*^{n+1}\|^2 + \nu\Delta t \|\nabla \times \mathbf{u}_*^{n+1}\|^2 + \lambda\frac{2\Delta t}{T}|s^{n+1}|^2 \le E^*(\mathbf{u}^n, \mathbf{d}^n, q^n, p^n, s^n).$$
- **Note**: The symbol $M$ is not defined in `Theorem 3.1` or `Scheme 3.1`. By comparison with Eq. (2.13) and the corresponding `Theorem 2.1` (Eq. (2.29), line 476), the dissipation coefficient multiplying $2\Delta t \lambda \|\mathbf{w}^{n+1}\|^2$ is the relaxation parameter $\gamma > 0$ (the proof of `Theorem 3.1` cancels the enhanced convective terms identically and leaves the director equation (2.13) unchanged). If $M$ is read as an arbitrary constant larger than $\gamma$, the printed inequality fails on valid discrete steps with $\mathbf{w}^{n+1} \neq \mathbf{0}$ and vanishing BDF2 quadratic remainders.
- **Lean counterexample & amended theorem**:
  - Counterexample: `Papers.arxiv_2503_19424.pcsav_ect_printed_M_counterexample` in [`Papers/arxiv_2503_19424/PCSAVECTScheme.lean`](Papers/arxiv_2503_19424/PCSAVECTScheme.lean) (shows failure for every $M > \gamma = 1$ on $\Omega = B_1(0) \subset \mathbb{R}^3$).
  - Amended statement: `Papers.arxiv_2503_19424.pcsav_ect_energy_stability` in [`Papers/arxiv_2503_19424/PCSAVECTScheme.lean`](Papers/arxiv_2503_19424/PCSAVECTScheme.lean) (with coefficient `2 * dt * lam * gamma`).

### 2. Repeated $\mathbf{u}^n$ in the BDF2 Numerator of Eq. (3.6)

- **Source location**: `review1_SAVFEM4NLCF.tex`, Section 3, Step 2, Eq. (3.6) (line 777).
- **Printed formula**:
  $$\frac{3\hat{\mathbf{u}}_*^{n+1} - 4\mathbf{u}^n + \mathbf{u}^n}{2\Delta t} - \nu \Delta \hat{\mathbf{u}}_*^{n+1} + \nabla p^n = \mathbf{0}.$$
- **Note**: The third term in the BDF2 time-difference numerator is printed as $+\mathbf{u}^n$ instead of $+\mathbf{u}^{n-1}$ (compare Step 2, Eq. (2.48) in Section 2.3, line 535, where the numerator is $3\hat{\mathbf{u}}_*^{n+1} - 4\mathbf{u}^n + \mathbf{u}^{n-1}$). With $+\mathbf{u}^n$ in place of $+\mathbf{u}^{n-1}$, recombining $\mathbf{u}_*^{n+1} = \hat{\mathbf{u}}_*^{n+1} + K^{n+1}\breve{\mathbf{u}}_*^{n+1}$ yields $3\mathbf{u}_*^{n+1} - 4\mathbf{u}^n + \mathbf{u}^n$ in Eq. (3.3), leaving a nonzero residual $\frac{1}{2\Delta t}(\mathbf{u}^n - \mathbf{u}^{n-1})$ whenever $\mathbf{u}^n \neq \mathbf{u}^{n-1}$.
- **Lean counterexample & amended theorem**:
  - Counterexample: `Papers.arxiv_2503_19424.pcsav_ect_printed_subproblem3_counterexample` in [`Papers/arxiv_2503_19424/PCSAVECTScheme.lean`](Papers/arxiv_2503_19424/PCSAVECTScheme.lean) (constructs a solution with $\mathbf{u}^{n-1} = \mathbf{0}$, $\mathbf{u}^n = \mathbf{e}_0$, $\hat{\mathbf{u}}_*^{n+1} = \mathbf{e}_0$, $\breve{\mathbf{u}}_*^{n+1} = \mathbf{0}$, and $K^{n+1} = 1$ violating Eq. (3.3)).
  - Amended definition & equivalence theorem: `Papers.arxiv_2503_19424.IsPCSAVECTDecoupledStep` and `Papers.arxiv_2503_19424.pcsav_ect_decoupled_implies_coupled` in [`Papers/arxiv_2503_19424/PCSAVECTScheme.lean`](Papers/arxiv_2503_19424/PCSAVECTScheme.lean).

## Source & Attribution

- **Title**: *A linear, unconditionally stable, second order decoupled method for the Ericksen-Leslie model with SAV approach*
- **Author(s)**: Ruonan Cao, Nianyu Yi
- **Copyright**: Copyright © 2025 Ruonan Cao, Nianyu Yi (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2503.19424 (`arXiv:2503.19424v2`, dated 2025-10-30); arXiv math.AP (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Axioms**: Every theorem is proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s and zero custom axioms.
- **Included**:
  - **Section 1 & Section 2 (Continuous Ericksen–Leslie formulations & energy laws)**: $L^2(\Omega)$ inner products, differential operators (`gradScalar`, `gradVec`, `divVec`, `laplacianScalar`, `laplacianVec`, `divMat`, `convectVec`, `gradVecTransposeMul`, `ericksenStress`, `curlNormSq`), Gauss–Green integration-by-parts identities on `MeasureTheory.GaussGreenBundle` domains, simplified/penalized/auxiliary/SAV Ericksen–Leslie systems, their equivalence, and continuous energy dissipation laws.
  - **Section 2.1–2.2 (First-step & second-order coupled PCSAV schemes)**: Semi-implicit Euler first-step scheme and discrete energy dissipation (`Remark 2.1`), and the second-order coupled BDF2 pressure-correction SAV scheme (`Scheme 2.1`) with unconditional discrete energy stability (`Theorem 2.1`).
  - **Section 2.3 (Decoupled PCSAV subproblems & unique solvability of $K^{n+1}$)**: Linear decoupled subproblem decomposition (`Step 1`–`Step 5`), strict positivity of the denominator $A^{n+1} > 0$ and unique solvability of the scalar SAV parameter $K^{n+1} = B^{n+1}/A^{n+1}$, and equivalence between decoupled and coupled PCSAV steps.
  - **Section 3 (Enhanced convective-term PCSAV-ECT scheme)**: Continuous ECT-SAV reformulation and equivalence, coupled BDF2 PCSAV-ECT scheme (`Scheme 3.1`), unconditional discrete energy stability (`Theorem 3.1`), decoupled subproblems (`Step 1`–`Step 5`), unique solvability of $K^{n+1}$, equivalence with the coupled PCSAV-ECT step, and formal counterexamples for two typographical discrepancies in Section 3 (see `## Formalization Notes`).
  - **Section 4 (Analytical benchmark fields & domain witnesses)**: 2D rectangular Gauss–Green divergence bundle `rectGaussGreenBundle2`, exact analytical fields and unit-length/divergence-free/boundary properties for `Example 4.1`, `Example 4.2`, and `Example 4.3`, and joint non-vacuity witnesses on 2D rectangular and 3D ball domains.
- **Outside Scope**: Spatial finite-element triangulation and discrete function spaces ($\mathcal{T}_h$, $P_k$ spaces) and the numerical simulation convergence/benchmark tables (`Tables 1–6`, `Figures 1–7`) in Section 4 are not formalized.

## Module Structure

All declarations live in `namespace Papers.arxiv_2503_19424` and are re-exported by [`Papers/arxiv_2503_19424.lean`](Papers/arxiv_2503_19424/):

| Paper Section | Lean Module | Key Formalized Definitions & Theorems |
|:--- |:--- |:--- |
| §1–§2 | [`Operators.lean`](Papers/arxiv_2503_19424/Operators.lean) | `SpaceVec`, `SpaceMat`, `l2InnerScalar`, `l2InnerVec`, `l2InnerMat`, `gradScalar`, `gradVec`, `divVec`, `laplacianVec`, `divMat`, `convectVec`, `gradVecTransposeMul`, `ericksenStress`, `curlNormSq`, `divMat_ericksenStress`, `l2InnerVec_gradScalar_eq_neg_l2InnerScalar_divVec`, `l2InnerVec_neg_laplacianVec_eq_l2InnerMat_gradVec`, `l2InnerVec_convectVec_skew`, `curlNormSq_add_divVec_normSq_eq_gradVec_normSq` |
| §2–§2.1 (`Remark 2.1`) | [`ContinuousModel.lean`](Papers/arxiv_2503_19424/ContinuousModel.lean) | `glPotential`, `glPenaltyForce`, `glPenaltyForceEuler`, `savExp`, `simplifiedEnergy`, `penalizedEnergy`, `savModifiedEnergy`, `IsSimplifiedEricksenLeslie`, `IsPenalizedEricksenLeslie`, `IsAuxiliaryEricksenLeslie`, `IsSAVEricksenLeslie`, `IsECTSAVEricksenLeslie`, `penalized_iff_auxiliary`, `auxiliary_iff_sav`, `sav_iff_ect_sav`, `auxiliaryEricksenLeslie_spatial_dissipation`, `savEricksenLeslie_spatial_dissipation`, `IsFirstStepScheme`, `firstStep_penalty_identity`, `firstStep_energy_dissipation` |
| §2.1–§2.2 (`Scheme 2.1`, `Theorem 2.1`) | [`PCSAVScheme.lean`](Papers/arxiv_2503_19424/PCSAVScheme.lean) | `extrap2Vec`, `extrap2ScalarField`, `extrap2Real`, `bdf2DiffVec`, `bdf2DiffScalarField`, `bdf2DiffReal`, `IsPCSAVStep`, `gStep`, `hField`, `pcsavDiscreteEnergy`, `pcsav_director_energy_identity`, `pcsav_velocity_energy_identity`, `pcsav_sav_energy_identity`, `pcsav_energy_stability` |
| §2.3 (`Step 1`–`Step 5`) | [`PCSAVDecoupled.lean`](Papers/arxiv_2503_19424/PCSAVDecoupled.lean) | `recombineVec`, `recombineScalar`, `qFromDirector`, `pcsavCoeffA`, `pcsavCoeffB`, `IsPCSAVDecoupledStep`, `pcsav_pressure_poisson_hat`, `pcsav_pressure_poisson_breve`, `pcsav_coeffA_pos`, `pcsav_existsUnique_kNext`, `pcsav_decoupled_implies_coupled` |
| §3 (`Scheme 3.1`, `Theorem 3.1`, `Step 1`–`Step 5`) | [`PCSAVECTScheme.lean`](Papers/arxiv_2503_19424/PCSAVECTScheme.lean) | `IsPCSAVECTStep`, `pcsav_ect_velocity_energy_identity`, `pcsav_ect_energy_stability`, `pcsavECTCoeffA`, `pcsavECTCoeffB`, `IsPCSAVECTDecoupledStep`, `pcsav_ect_coeffA_pos`, `pcsav_ect_existsUnique_kNext`, `pcsav_ect_decoupled_implies_coupled`, `pcsav_ect_printed_M_counterexample`, `pcsav_ect_printed_subproblem3_counterexample` |
| §4 (`Examples 4.1–4.3` & non-vacuity) | [`Witnesses.lean`](Papers/arxiv_2503_19424/Witnesses.lean) | `rect2`, `rectGaussGreenBundle2`, `isGaussGreenBoundaryDomain_rect2`, `example41Director`, `example41Velocity`, `example41Pressure`, `example41Director_norm_eq_one`, `example41Velocity_div_eq_zero`, `example41Velocity_boundary_eq_zero`, `example42InitDirector`, `example42InitDirector_norm_eq_one`, `example43InitDirector`, `example43InitDirector_norm_lt_one`, `pcsavStep_nonvacuous_rect2`, `pcsavStep_nonvacuous_ball3`, `pcsavDecoupledStep_nonvacuous_rect2`, `pcsavECT_schemes_nonvacuous`, `continuousAndFirstStep_nonvacuous_rect2` |
