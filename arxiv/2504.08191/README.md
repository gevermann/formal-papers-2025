# Optimal Protection and Vaccination Against Epidemics with Reinfection Risk (`arXiv:2504.08191`)

Formalization in Lean 4 of the mathematical definitions, dynamical properties, Pontryagin optimal control analysis, and non-singularity theorems from *Optimal protection and vaccination against epidemics with reinfection risk* (`arXiv:2504.08191`).

## Formalization Notes

During formalization of `main.tex` (`arXiv:2504.08191`), two statement discrepancies and two display typos were identified and repaired so that every theorem holds without qualification.

### 1. Omitted Simplex Constraint in Lemma 2.1 (`main.tex:233-235`)

- **Compiled statement**: Lemma 2.1 states that the coordinate cube $S \coloneqq [0, 1]^3$ is positively invariant under any unique global solution of the controlled SIRI dynamics in Eq. (1), without including the population conservation constraint $x_{\mathtt{S}} + x_{\mathtt{I}} + x_{\mathtt{R}} = 1$ in the definition of $S$.
- **Counterexample**: Without $x_{\mathtt{S}} + x_{\mathtt{I}} + x_{\mathtt{R}} = 1$, $[0, 1]^3$ is not forward invariant. For $\beta = 1$, $\hat{\beta} = 1$, $\gamma = 1/4$, constant control $(u_{\mathtt{P}}, u_{\mathtt{V}}) = (1, 0)$, and initial state $\mathbf{x}(0) = (1, 1, 0) \in [0, 1]^3$, the infection derivative at $t = 0$ is $\dot{x}_{\mathtt{I}}(0) = 1 \cdot 1 \cdot 1 + 1 \cdot 0 \cdot 1 - \frac{1}{4} \cdot 1 = \frac{3}{4} > 0$, so $x_{\mathtt{I}}(t) > 1$ for sufficiently small $t > 0$. Formalized in `Papers.arxiv_2504_08191.not_forwardInvariant_unitCube` (`Invariance.lean`).
- **Formalization**: As used in the paper's own proof (`main.tex:292`), positive invariance is formalized on the probability simplex $\Delta^2 = \{(x_{\mathtt{S}}, x_{\mathtt{I}}, x_{\mathtt{R}}) \in [0, 1]^3 \mid x_{\mathtt{S}} + x_{\mathtt{I}} + x_{\mathtt{R}} = 1\}$ (`siriSol_mem_siriSimplex`, `siriSol_mem_siriEndemicSimplex`).

### 2. Sign Discrepancy in Assumption 4.2(i) (`main.tex:594, 630`)

- **Compiled statement**: Assumption 4.2(i) states $(\beta - \hat{\beta})(c_{\mathtt{I}} - c_{\mathtt{P}}) \neq -\beta c_{\mathtt{V}} \gamma$ as the condition ensuring that $\kappa(\mathbf{z}^*)$ in Eq. (26) (`main.tex:627`) is well-defined (`main.tex:630`).
- **Counterexample**: In Eq. (26) (`main.tex:627`), the denominator of $\kappa(\mathbf{z}^*)$ is $(\hat{\beta} - \beta)(c_{\mathtt{I}} - c_{\mathtt{P}}) + \beta c_{\mathtt{V}} \gamma$, which vanishes when $(\hat{\beta} - \beta)(c_{\mathtt{I}} - c_{\mathtt{P}}) = -\beta c_{\mathtt{V}} \gamma$, i.e., when $(\beta - \hat{\beta})(c_{\mathtt{I}} - c_{\mathtt{P}}) = +\beta c_{\mathtt{V}} \gamma$. For the valid parameter tuple $(\beta, \hat{\beta}, \gamma, u_{\mathtt{Pmin}}, u_{\mathtt{Vmax}}, c_{\mathtt{P}}, c_{\mathtt{V}}, c_{\mathtt{I}}) = (1, 3, 2, 1/2, 1/2, 6, 1, 5)$, compromised immunity $\hat{\beta} > \beta$, the printed inequality $(\beta - \hat{\beta})(c_{\mathtt{I}} - c_{\mathtt{P}}) = 2 \neq -2 = -\beta c_{\mathtt{V}} \gamma$, and Assumptions 4.2(ii)–(iii) all hold, yet $(\hat{\beta} - \beta)(c_{\mathtt{I}} - c_{\mathtt{P}}) + \beta c_{\mathtt{V}} \gamma = 0$. Formalized in `Papers.arxiv_2504_08191.assumption2_printed_cond_i_vanishing_denom` (`Singularity.lean`).
- **Formalization**: `VaccinationNonsingularityAssumptions.cond_i` (`Singularity.lean`) requires $(\hat{\beta} - \beta)(c_{\mathtt{I}} - c_{\mathtt{P}}) \neq -\beta c_{\mathtt{V}} \gamma$, matching the denominator of $\kappa(\mathbf{z}^*)$ in Eq. (26).

### 3. Intermediate Display Typos Repaired

- **Protection switching function (Eq. (12), `main.tex:435`)**: The expanded expression writes $(1 - x^*_{\mathtt{S}}(t) + x^*_{\mathtt{R}}(t))$ in place of $(1 - x^*_{\mathtt{S}}(t) - x^*_{\mathtt{R}}(t))$ from the definition of $\mathbf{g}_{\mathtt{P}}(\mathbf{z})$ following Eq. (6) in Section 3.1 (`main.tex:352-353`). Amended in `mayerSwitchingProt_eq` (`OptimalControl.lean`).
- **Contradiction bounds (Eqs. (28) and (29), `main.tex:644, 651`)**: The third lines omit the positive multiplier $\beta \hat{\beta} c_{\mathtt{V}}$ (respectively $\beta \hat{\beta} c_{\mathtt{V}} u_{\mathtt{Pmin}}$) on the right-hand side $2 x^*_{\mathtt{I}}(t)$; since $x^*_{\mathtt{I}}(t) \in [0, 1]$ and $\beta, \hat{\beta}, c_{\mathtt{V}}, u_{\mathtt{Pmin}} > 0$, the right-hand side remains nonnegative ($\in [0, 2 \beta \hat{\beta} c_{\mathtt{V}}]$ / $[0, 2 \beta \hat{\beta} c_{\mathtt{V}} u_{\mathtt{Pmin}}]$) while the left-hand side is strictly negative by Assumptions 4.2(ii)–(iii). Amended in `kappa_eq_neg_one_impossible` and `kappa_eq_neg_inv_uPMin_impossible` (`Singularity.lean`).

## Source & Attribution

- **Title**: *Optimal protection and vaccination against epidemics with reinfection risk*
- **Author(s)**: Urmee Maitra, Ashish R. Hota, Rohit Gupta, Alfred O. Hero
- **Copyright**: Copyright © 2025 Urmee Maitra, Ashish R. Hota, Rohit Gupta, Alfred O. Hero (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2504.08191 (`arXiv:2504.08191`); arXiv math.OC (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Scope

All definitions, intermediate lemmas, propositions, and theorems in Sections 2–4 of `main.tex` (`arXiv:2504.08191`), together with the parameter regimes in Section 5 Table 1, are formalized in Lean 4 inside `namespace Papers.arxiv_2504_08191` and verified under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

- **Controlled SIRI model & equilibrium stability (Section 2)**: control-affine vector field decomposition (`f`, `g_P`, `g_V`), total population conservation (`ẋ_S + ẋ_I + ẋ_R = 0`), SIR (`β̂ = 0`) and SIS (`β = β̂`) reductions, classification of disease-free (`E_DFE`) and endemic (`E_EE`) equilibria on the probability simplex `Δ²`, and local asymptotic stability (`Proposition 1`).
- **Well-posedness & simplex invariance (Lemma 2.1)**: integrating-factor identities (Eq. (2)), strict positivity preservation, forward invariance of `Δ²` and `Δ²_end`, and global existence and uniqueness of Carathéodory trajectories on `[0, T]` for Lebesgue-measurable admissible controls.
- **Bolza–Mayer optimal control problem & Pontryagin Maximum Principle (Section 3)**: equivalence between the Bolza formulation (Eq. (4)) and the 3-dimensional Mayer formulation (Eq. (6)) on `z = (x_C, x_S, x_R)`, Filippov reachable-set compactness (`Theorem 3.1`), unconditional existence of an optimal admissible control (`Theorem 3.2`), Pontryagin Hamiltonian, costate ODE with `λ_C(t) = 1`, switching functions `ϕ_P, ϕ_V`, and bang-bang optimality characterizations.
- **Non-existence of singular controls (Section 4) & Table 1 parameter regimes (Section 5)**: Lie brackets `[f, g_V]`, `[g_P, g_V]`, `[f, [g_P, g_V]]`, `[g_P, [g_P, g_V]]`, and `[g_V, [g_P, g_V]]`, non-existence of simultaneous singularities (`Proposition 2`) under compromised immunity (`β̂ > β`), non-existence of singular vaccination arcs (`Theorem 4.3`) under Assumptions 4.1 and 4.2, and exact parameter checks for Table 1 Cases 1–3. Numerical trajectory plots (`Figure 2`, Section 5) are not formalized beyond the analytical parameter conditions.

## Module Map

- [`Papers/arxiv_2504_08191.lean`](Papers/arxiv_2504_08191/): Top-level module re-exporting the entire formalization.
- [`Papers/arxiv_2504_08191/Model.lean`](Papers/arxiv_2504_08191/Model.lean): `SIRIParams`, `siriSimplex`, `siriEndemicSimplex`, `siriControlSet`, `siriField` and its control-affine components, equilibria `dfePoint` and `endemicPoint`, reduced 2D Jacobian stability, and `Proposition 1`.
- [`Papers/arxiv_2504_08191/Invariance.lean`](Papers/arxiv_2504_08191/Invariance.lean): `IsAdmissibleSIRIControl`, `IsSIRICaratheodorySol`, integrating-factor identities, `siriSol_mem_siriSimplex`, `siriSol_mem_siriEndemicSimplex`, `[0, 1]³` counterexample `not_forwardInvariant_unitCube`, and `existsUnique_siriSol_Icc` (`Lemma 2.1`).
- [`Papers/arxiv_2504_08191/OptimalControl.lean`](Papers/arxiv_2504_08191/OptimalControl.lean): `siriRunningCost`, `siriBolzaObjective`, Mayer vector fields (`mayerDrift`, `mayerProtField`, `mayerVaccField`), `bolza_mayer_equivalence`, `mayer_reachableSet_isCompact` (`Theorem 3.1`), `exists_optimal_mayer_control` (`Theorem 3.2`), `mayerHamiltonian`, `mayerCostateField`, `costate_lamC_eq_one`, `mayerSwitchingProt`, `mayerSwitchingVacc`, bang-bang laws, `IsPMPExtremal`, and `IsSingularOn`.
- [`Papers/arxiv_2504_08191/Singularity.lean`](Papers/arxiv_2504_08191/Singularity.lean): Lie bracket formulas, switching-function derivatives, `CompromisedImmunity` (`Assumption 4.1`), `no_simultaneous_singularity` (`Proposition 2`), `VaccinationNonsingularityAssumptions` (`Assumption 4.2`), `assumption2_printed_cond_i_vanishing_denom`, `vaccination_nonsingular` (`Theorem 4.3`), `vaccination_bang_bang_on_const_sign`, and `case1Params`–`case3Params` (`Table 1`).
- [`Papers/arxiv_2504_08191/Existence.lean`](Papers/arxiv_2504_08191/Existence.lean): `exists_mayerTrajectory_of_simplex`, unconditional `exists_optimal_mayer_control_of_simplex`, and joint non-vacuity witnesses `exists_pmp_extremal_dfe` and `exists_endemic_trajectory_with_assumptions`.

## Source Correspondence

| Source Reference (`main.tex`) | Lean 4 Declaration(s) (`namespace Papers.arxiv_2504_08191`) |
|:--- |:--- |
| Eq. (1) (`main.tex:157-163`) | `siriField`, `siriDrift`, `siriProtField`, `siriVaccField` |
| Remarks 2–3 (`main.tex:170, 176`) | `siriField_sum_eq_zero`, `siriField_reinfection_zero`, `siriField_equal_rates` |
| Equilibria `E_DFE`, `E_EE` (`main.tex:181-185`) | `dfePoint`, `endemicPoint`, `siriField_dfePoint_eq_zero`, `siriField_endemicPoint_eq_zero`, `eq_dfePoint_or_endemicPoint_of_mem_siriSimplex` |
| Proposition 1 (`main.tex:189-229`) | `siriReducedJacobian_dfe`, `siriReducedJacobian_ee`, `prop_eq_pts_dfe_eigenvalues`, `prop_eq_pts_dfe_asympStable`, `prop_eq_pts_ee_eigenvalues`, `prop_eq_pts_ee_asympStable` |
| Lemma 2.1 (`main.tex:232-300`) | `siriSol_xS_eq`, `siriSol_xI_eq`, `siriSol_xR_eq`, `siriSol_mem_siriSimplex`, `siriSol_mem_siriEndemicSimplex`, `existsUnique_siriSol_Icc` |
| Bolza & Mayer formulations (Eqs. (4), (6), `main.tex:309-361`) | `siriBolzaObjective`, `mayerField`, `bolza_mayer_equivalence` |
| Theorem 3.1 (Filippov's theorem) & Theorem 3.2 (`main.tex:369-388`) | `mayer_reachableSet_isCompact`, `exists_optimal_mayer_control`, `exists_optimal_mayer_control_of_simplex` |
| PMP Hamiltonian, costate & switching functions (Eqs. (8)–(14), `main.tex:398-458`) | `mayerHamiltonian`, `mayerCostateField`, `costate_lamC_eq_one`, `mayerSwitchingProt`, `mayerSwitchingVacc`, `hamiltonian_min_uP_pos`, `hamiltonian_min_uP_neg`, `hamiltonian_min_uV_neg`, `hamiltonian_min_uV_pos` |
| Assumption 4.1 & Proposition 2 (`main.tex:492-557`) | `CompromisedImmunity`, `simulSingMatrix_det`, `no_simultaneous_singularity` |
| Assumption 4.2 & Theorem 4.3 (`main.tex:591-655`) | `VaccinationNonsingularityAssumptions`, `lieBracket_mayerProt_protVacc_decomp`, `vaccination_nonsingular`, `vaccination_bang_bang_on_const_sign` |
| Table 1 (`main.tex:665-682`) | `case1Params`, `case2Params`, `case3Params`, `case1Params_valid`, `case2Params_valid`, `case3Params_violates` |

See `## Formalization Notes` for mathematical statement discrepancies and equation typos repaired during formalization.
