# Survival and Invasion Dynamics in Cell Populations (`arXiv:2511.17279v1`)

Lean 4 formalization of the analytical framework and theorems in *Survival and invasion dynamics in cell populations: an analytical framework for threshold behaviour in nonlinear age-structured models* (`arXiv:2511.17279v1`), proved completely under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

The notes below record mathematical discrepancies, hypothesis adjustments, and typographical slips identified during the Lean 4 formalization of Stéphanie M. C. Abo and Ruth E. Baker, *Survival and invasion dynamics in cell populations: an analytical framework for threshold behaviour in nonlinear age-structured models* (`arXiv:2511.17279v1`, `main.tex` and included `supplement.pdf`).

### 1. Unconditioned Case 5 Steady-State Upper Bound When `γ` Is Large

- **Location**: `main.tex`, Section 2.2, Equation (2.27) (lines 322–324) and Table 2 (line 360).
- **Source statement**: For Case 5 (`μ(a, P) = (μ - γ a e^{-α a}) P`, `β(a, P) = β a e^{-α a} (1 - P)` with `β, μ, α, γ > 0`, `2β > α²`, and `μ > γ / (α e)`), the main text states unconditionally that any steady-state population satisfies
  $$\bar{P} \le \min\bigl(P_c, \beta / (\gamma + \beta)\bigr),$$
  noting in prose that for moderate `γ` the first term `P_c` is the relevant bound (referring to Supplementary Materials Section SM3.3).
- **Note**: In Supplementary Materials Section SM3.3 (`supplement.pdf`, pages SM5–SM6, Equations (SM3.14)–(SM3.16)), the steady-state higher moments `Ī₁, Ī₂` have denominator `γ P̄ - β(1 - P̄)`. Non-negativity `Ī₁ ≥ 0, Ī₂ ≥ 0` implies `P̄ ≤ P_c` (and `P̄ < β / (γ + β)`) on the sub-critical branch `γ P̄ < β(1 - P̄)`, whereas on the super-critical branch `γ P̄ > β(1 - P̄)` (i.e. `P̄ > β / (γ + β)`) it yields the reversed lower bound `P̄ ≥ P_c` (as explicitly derived on page SM6, lines 534–536). When `γ` is large relative to `β`, an exact steady-state solution `P̄` of the renewal equation `1 = 2 ∫₀^∞ β(a, P̄) S(a, P̄) da` can lie in the super-critical branch `P̄ > β / (γ + β)`.
- **Formalization & Counterexample**:
  - `Papers.arxiv_2511_17279.case5_steady_state_dichotomy` (`SurvivalThresholds.lean`) formalizes the full two-branch dichotomy from Section SM3.3.
  - `Papers.arxiv_2511_17279.case5_steady_state_bound` (`SurvivalThresholds.lean`) proves the upper bound `P̄ ≤ min(P_c, β / (γ + β))` under the sub-critical branch hypothesis `P̄ < β / (γ + β)`.
  - `Papers.arxiv_2511_17279.case5_large_gamma_counterexample` (`SurvivalThresholds.lean`) constructs an explicit counterexample for `(β, μ, α, γ) = (5, 200, 1, 500)`—which satisfies all standing assumptions (`β, μ, α, γ > 0`, `2β = 10 > 1 = α²`, and `μ = 200 > 500 / e = γ / (α e)`)—and proves via the Intermediate Value Theorem that there exists an exact steady-state equilibrium `P̄ ∈ (5/505, 1)` solving `1 = 2 ∫₀^∞ β(a, P̄) S(a, P̄) da` with `P̄ > 5/505 = min(P_c, β / (γ + β))`.

### 2. Characteristic Survival Probability Reference-Time Argument in Equation (2.14)

- **Location**: `main.tex`, Section 2.2, Equation (2.14) (line 226).
- **Source statement**: For `a > t`, the method-of-characteristics solution is written as
  $$u(a, t) = u_0(a - t)\, S(a - t, a, t; P),$$
  where Equation (2.15) defines `S(a₀, a, t; P) = exp(-∫_{a₀}^a [μ(a', P(a' - a₀ + t)) + β(a', P(a' - a₀ + t))] da')`.
- **Note**: For a cohort present at initial time `t₀ = 0` with initial age `a₀ = a - t`, an intermediate age `a' ∈ [a - t, a]` is reached at elapsed time `a' - a₀ = a' - (a - t) = a' - a + t`, which corresponds to `S(a - t, a, 0; P)` rather than `S(a - t, a, t; P)` (the latter shifts the time argument of `P` by an extra `+t` to `a' - a + 2t`).
- **Resolution**: `Papers.arxiv_2511_17279.charSolution` (`SurvivalThresholds.lean`) uses `S(a - t, a, 0; P)` for `a > t`, and `Papers.arxiv_2511_17279.charSolution_hasDerivAt_characteristic` verifies that this expression satisfies the characteristic transport equation `(∂_t + ∂_a) u = -[μ(a, P(t)) + β(a, P(t))] u` for all `a ≠ t`.

### 3. Supercritical Renewal Hypothesis (`K(0) > 1`) for Age-Dependent Travelling Waves

- **Location**: `main.tex`, Sections 5.2–5.3, Equation (5.9) and Table 5.
- **Source statement**: Section 5.3 and Table 5 state that the moment-linearization invasion condition `c_lin > 0` (`2β > μ + α` in Case 2, `2β > (μ + α)²` in Case 3, and `2β > α²` in Cases 4–5) is the parameter regime in which travelling waves exist with positive minimal speed `0 < c_min < c_lin` solving the age-structured dispersion relation (Equation (5.9)).
- **Note**: Existence of a positive wave speed `c > 0` solving the dispersion relation `K(Λ) = 1` (with `Λ = cλ - κλ²` and `K(Λ) = 2 ∫₀^∞ β(a, 0) exp(-∫₀^a [Λ + μ(s, 0) + β(s, 0)] ds) da`) requires the supercritical renewal condition `K(0) > 1`. For age-dependent division rates (Cases 2–5), `K(0) > 1` is strictly stronger than Table 5's invasion condition `c_lin > 0`. For example, in Cases 4–5 (where `μ(a, 0) = 0`), `K(0) = 2(1 - exp(-β / α²))`, so any parameter pair in the non-empty regime `α² < 2β ≤ 2 (ln 2) α²` satisfies `c_lin > 0` while `K(0) ≤ 1`.
- **Resolution**: `Papers.arxiv_2511_17279.cmin_lt_clin_age_dependent` (`TravellingWaves.lean`) replaces Table 5's invasion condition (`c_lin > 0`) with the strictly stronger supercritical renewal condition `hR0 : 1 < K(0)` (expressed via `dispersionKernelIntegral`) to establish `0 < c_min < c_lin` for Cases 2–5.

### 4. Minor Prose and Intermediate-Formula Typographical Slips

- **Case 5 death rate in Section 2.2 prose (`main.tex`, line 321)**: The prose writes `μ(a, P) = (γ - μ a e^{-α a}) P`, whereas Table 1 (line 132), Section 5.3 (Equation (5.16), line 574), Table 2 (`μ > γ / (α e)` and `β / (γ + β)`, lines 360–361), and Supplementary Materials Sections SM1, SM3, and SM4 all define `μ(a, P) = (μ - γ a e^{-α a}) P`. The formalization (`deathRate .case5`) uses the canonical `(μ - γ a e^{-α a}) P` formula.
- **Intermediate eigenvalue radicand in Section SM4 (`supplement.pdf`, page SM7, line 716)**: The intermediate formula for the eigenvalues `λ_{3,4}` of the `6 × 6` linearized moment Jacobian `J` prints `√(c² + 4(α - 2β)κ)` instead of `√(c² + 4(α - √(2β))κ)`, whereas the immediately following inequality and minimal linear speed on lines 735 and 739 (`c_lin = 2√(κ(√(2β) - α))`, valid when `2β > α²`) use the exact `√(2β)` expression. `Papers.arxiv_2511_17279.sm4_char_poly_factorization` (`TravellingWaves.lean`) proves the exact characteristic polynomial factorization with `√(2β)`.

## Source & Attribution

- **Title**: *Survival and invasion dynamics in cell populations: an analytical framework for threshold behaviour in nonlinear age-structured models*
- **Author(s)**: Stéphanie M. C. Abo, Ruth E. Baker
- **Copyright**: Copyright © 2025 Stéphanie M. C. Abo, Ruth E. Baker (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2511.17279 (`arXiv:2511.17279v1`); arXiv q-bio.CB (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Verification

All proofs in `Papers/arxiv_2511_17279.lean` and its submodules are verified in Lean 4 under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s and zero custom axioms.

- **Included**: Every analytical definition, reduction, bound, distribution formula, dispersion relation, and wave-speed theorem in Sections 2–5 (`main.tex`) and Supplementary Materials Sections SM1–SM4 (`supplement.pdf`, included in `main.tex`).
- **Excluded**: Operator-splitting / Crank–Nicolson numerical discretisation and convergence experiments (Section SM5, Figures SM1–SM3), L-BFGS-B empirical parameter fitting to lineage-tracing datasets (Section SM6, Figure 4), and numerical simulation plots (Figures 1–3, 5–6).
- **Discrepancies**: See `## Formalization Notes` for discrepancies, hypothesis adjustments, and typographical slips identified in the source text and Supplementary Materials (including a formalized counterexample to the unconditioned Case 5 upper bound when `γ` is large and the supercritical renewal hypothesis `K(0) > 1` for age-dependent travelling waves).

## Module & Theorem Map

| Source Reference | Lean Module | Main Declarations |
|:--- |:--- |:--- |
| Section 2, Table 1, Table SM1 (model cases & moments) | [`Model.lean`](Papers/arxiv_2511_17279/Model.lean) | `ModelCase`, `CaseParams`, `deathRate`, `divisionRate`, `totalPopulation`, `momentC`, `momentD`, `higherMoment`, `renewalFluxCase`, `renewal_integral_eq_case` |
| Section 2.1, Lemma 2.1, Eqs. (2.5)–(2.6) | [`Model.lean`](Papers/arxiv_2511_17279/Model.lean) | `laplacian_totalPopulation`, `lemma1_density_closure`, `lemma1_affine_logistic` |
| Section 2.1, Eqs. (2.8)–(2.10), SM1, SM3 (moment reductions) | [`Model.lean`](Papers/arxiv_2511_17279/Model.lean) | `integral_Ioi_exp_neg_mul_deriv`, `integral_Ioi_mul_exp_neg_mul_deriv`, `case2_moment_losses`, `case5_moment_losses` |
| Supplementary Materials Proposition SM2.1 (moment bounds) | [`Model.lean`](Papers/arxiv_2511_17279/Model.lean) | `prop_sm2_1_moment_bounds`, `prop_sm2_1_higher_moment_bounds`, `prop_sm2_1_population_barrier`, `prop_sm2_1_trajectory_moment_bounds`, `prop_sm2_1_case_deathRate_nonneg` |
| Section 2.2, Eqs. (2.13)–(2.20) (characteristics & steady states) | [`SurvivalThresholds.lean`](Papers/arxiv_2511_17279/SurvivalThresholds.lean) | `survivalProb`, `charSolution`, `charSolution_zero_age`, `charSolution_hasDerivAt_characteristic`, `steadySurvival`, `steadyAgeDist`, `steadyAgeDist_hasDerivAt`, `steady_renewal_iff` |
| Section 2.2, Eqs. (2.21)–(2.27), Table 2, SM3.1–SM3.3 (`P_c` bounds) | [`SurvivalThresholds.lean`](Papers/arxiv_2511_17279/SurvivalThresholds.lean) | `upperBoundPc1`–`upperBoundPc5`, `equilibriumCase1b`, `upperBoundPc1_pos_iff`–`upperBoundPc4_pos_iff`, `case1_steady_state_eq_Pc`, `case1b_steady_state`, `case2_steady_state_bound`, `case3_steady_state_bound`, `case4_steady_state_bound`, `case5_steady_state_dichotomy`, `case5_steady_state_bound`, `case5_large_gamma_counterexample` |
| Section 3, Eq. (3.2), Table 3 (steady-state age distributions) | [`Distributions.lean`](Papers/arxiv_2511_17279/Distributions.lean) | `cumulativeHazard`, `explicitSSAD`, `meanPopulationAge`, `integral_hazard_eq_cumulativeHazard`, `ssad_eq_explicitSSAD` |
| Section 4, Eqs. (4.2)–(4.4), Table 4 (cell-cycle-time distributions) | [`Distributions.lean`](Papers/arxiv_2511_17279/Distributions.lean) | `unnormCCTD`, `normCCTD`, `meanDivisionAge`, `unnormCCTD_eq_explicit`, `integral_normCCTD_eq_one`, `normCCTD_eq_ssad_ratio`, `normCCTD_eq_two_mul_ssad_div`, `case1_equilibrium_cctd_and_means` |
| Section 5.1, Table 5, SM4 (`c_lin` & persistence–invasion duality) | [`TravellingWaves.lean`](Papers/arxiv_2511_17279/TravellingWaves.lean) | `effectiveLinearGrowth`, `cLin`, `invasionCondition`, `effectiveLinearGrowth_pos_iff_invasionCondition`, `cLin_pos_iff_invasionCondition`, `moment_char_poly_real_roots_iff`, `sm4_char_poly_factorization` |
| Sections 5.2–5.3, Eqs. (5.4)–(5.19), Table 5, SM4 (`c_min ≤ c_lin`) | [`TravellingWaves.lean`](Papers/arxiv_2511_17279/TravellingWaves.lean) | `dispersionKernelIntegral`, `satisfiesDispersion`, `minimalWaveSpeed`, `separable_wave_pde_iff`, `dispersion_case5_explicit`, `cmin_eq_clin_case1`, `cmin_eq_clin_case1b`, `cmin_lt_clin_age_dependent` |
