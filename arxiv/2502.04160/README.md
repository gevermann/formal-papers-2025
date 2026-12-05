# Lotka–Volterra-Type Kinetic Equations for Interacting Species

Lean 4 formalization of Andrea Bondesan, Marco Menale, Giuseppe Toscani, and Mattia Zanella,
*"Lotka–Volterra-type kinetic equations for interacting species"* (`arXiv:2502.04160v2`).

## Formalization Notes

The notes below record eight statement discrepancies encountered while formalizing the compiled
LaTeX source `Kinetic-Lotka-Volterra.tex` of Andrea Bondesan, Marco
Menale, Giuseppe Toscani, and Mattia Zanella, *"Lotka–Volterra-type kinetic equations for
interacting species"* (`arXiv:2502.04160v2`, 2025-06-25). For each item, the codebase includes both
a compiling counterexample on genuine probability measures or coupled Lotka–Volterra trajectories
satisfying all standing assumptions of the paper and the amended statement proved under standard
Lean axioms.

---

### 1. Missing factor `\theta` in the `p = 1` Boltzmann predator variance equation

- **Source location**: `arXiv:2502.04160v2`, Section 2.3, `\eqref{eq:variance Boltzmann p=1}`
  (`Kinetic-Lotka-Volterra.tex`, line 353).
- **Description**: In the predator variance evolution equation for `p = 1`, the quadratic
  redistribution term is written as `-2 \nu^2 (\theta + 1) m_2^2(t)` rather than
  `-2 \nu^2 \theta (\theta + 1) m_2^2(t)` (compare the prey equation on line 350, which carries
  `-2 \alpha^2 \chi (\chi + 1) m_1^2(t)`, and the `p = 1 / 2` predator equation on line 363, which
  carries `-2 \nu^2 \theta (\theta + 1) m_2^2(t)`). Under a fixed-resource Dirac environment
  `\int_{\mathbb{R}_+} z^2 h(z, t)\, dz = (\theta + 1)^2 m_2^2(t)` (line 371), the exact identity
  `\nu^2 \theta^2 - 2 \nu^2 \theta (\theta + 1) + \nu^2 (\theta + 1)^2 = \nu^2` collapses the
  quadratic mean contributions to `\nu^2 m_2^2(t)`, whereas omitting `\theta` leaves an uncancelled
  discrepancy when `\theta \neq 1`.
- **Counterexample**: `Papers.arxiv_2502_04160.boltzmann_p_one_predator_variance_discrepancy`
  (`Papers/arxiv_2502_04160/Boltzmann.lean`), evaluated on `ProbabilityTheory.gammaMeasure`
  distributions and Dirac environmental laws under the `Table 1` parameters (`\theta = 0`,
  `m_2 = 2`), where the printed right-hand side differs from the exact weak derivative by `8`.
- **Formalized statement**: `Papers.arxiv_2502_04160.boltzmann_predator_variance_rate_p_one` and
  `Papers.arxiv_2502_04160.hasDerivAt_variance_p_one_of_isWeakBoltzmannSol`
  (`Papers/arxiv_2502_04160/Boltzmann.lean`).

---

### 2. Missing noise-and-mean prefactors on the `p = 1 / 2` Boltzmann cutoff integrals

- **Source location**: `arXiv:2502.04160v2`, Section 2.3, `\eqref{eq:variance Boltzmann p=1/2}`
  (`Kinetic-Lotka-Volterra.tex`, lines 361 and 365).
- **Description**: When `p = 1 / 2`, the microscopic noise term carries the indicator
  `\chi(x \geq s_0 / 2)` (`\eqref{eq:microscopic Boltzmann}`, line 206). Testing against
  `(x - m_1)^2` and `(y - m_2)^2` produces `+\sigma_1 m_2(t) \int_{s_0 / 2}^{+\infty} x f_1(x, t)\, dx
  = \sigma_1 m_1(t) m_2(t) - \sigma_1 m_2(t) \int_0^{s_0 / 2} x f_1(x, t)\, dx` (and analogously
  `-\sigma_2 m_1(t) \int_0^{s_0 / 2} y f_2(y, t)\, dy` for predators). Lines 361 and 365 write
  `+ \int_0^{s_0 / 2} x f_1(x, t)\, dx` and `+ \int_0^{s_0 / 2} y f_2(y, t)\, dy`, omitting the
  prefactors `-\sigma_1 m_2(t)` and `-\sigma_2 m_1(t)`.
- **Counterexample**: `Papers.arxiv_2502_04160.boltzmann_p_half_cutoff_discrepancy`
  (`Papers/arxiv_2502_04160/Boltzmann.lean`), evaluated on `ProbabilityTheory.gammaMeasure 1 1`
  with `s_0 = 1 / 2` under `Table 1` parameters.
- **Formalized statement**: `Papers.arxiv_2502_04160.boltzmann_prey_variance_rate_p_half`,
  `Papers.arxiv_2502_04160.boltzmann_predator_variance_rate_p_half`, and
  `Papers.arxiv_2502_04160.hasDerivAt_variance_p_half_of_isWeakBoltzmannSol`
  (`Papers/arxiv_2502_04160/Boltzmann.lean`).

---

### 3. Omitted minus sign in the intermediate weak scaling display for prey interactions

- **Source location**: `arXiv:2502.04160v2`, Section 3.2, unnumbered display between
  `\eqref{eq:scaled FP2}` and `\eqref{eq:FP Boltzmann}` (`Kinetic-Lotka-Volterra.tex`, line 546).
- **Description**: In the `ε → 0` weak limit display on line 546, the prey drift integral is
  printed as `+\int_{\mathbb{R}_+ \times \mathbb{R}_+} \beta x y \varphi'(x) f_1(x, \tau)
  f_2(y, \tau)\, dx\, dy` without its leading minus sign, whereas both the preceding Taylor
  expansion `\eqref{eq:scaled FP1}` (line 502) and the subsequent integrated strong forms
  `\eqref{eq:FP Boltzmann}` (line 555) and `\eqref{eq:Fokker-Planck}` (line 563) carry the minus
  sign corresponding to predation loss.
- **Counterexample**: `Papers.arxiv_2502_04160.prey_scaling_drift_sign_discrepancy`
  (`Papers/arxiv_2502_04160/Scaling.lean`), showing on `ProbabilityTheory.gammaMeasure 1 1` with
  `\varphi = \mathrm{id}` and `Table 1` parameters that the rescaled prey collision operator
  converges to `-1 / 2` rather than `+1 / 2`.
- **Formalized statement**: `Papers.arxiv_2502_04160.tendsto_weakPreyCollOp_scaling`
  (`Papers/arxiv_2502_04160/Scaling.lean`).

---

### 4. Sign flip on `\sigma_2 / (2 \gamma)` in the `p = 1` Fokker–Planck predator variance ODE

- **Source location**: `arXiv:2502.04160v2`, Section 3.3, `\eqref{eq:variance FP p=1}`
  (`Kinetic-Lotka-Volterra.tex`, line 598).
- **Description**: For `p = 1`, integrating `(y - m_2)^2` against the predator Fokker–Planck
  diffusion `((\sigma_2 m_1 / 2) \partial_y^2 (y^2 f_2))` contributes `+\sigma_2 m_1(t) E_2(t)`,
  combining with the drift contribution `-2(\gamma(\mu - m_1(t)) + \nu \theta) v_2(t)` to yield the
  coefficient `-(2 \gamma (\mu - m_1(t)) - \sigma_2 m_1(t) + 2 \nu \theta) =
  -2 (\gamma (\mu - (1 + \sigma_2 / (2 \gamma)) m_1(t)) + \nu \theta)` on `v_2(t)` (matching the
  leading coefficient of `\eqref{eq:variance Boltzmann p=1}` on line 352). Line 598 writes
  `1 - \sigma_2 / (2 \gamma)` inside `\mu - (1 - \sigma_2 / (2 \gamma)) m_1(t)`, flipping the sign
  of the `+\sigma_2 m_1(t) v_2(t)` diffusion contribution to `-\sigma_2 m_1(t) v_2(t)`.
- **Counterexample**: `Papers.arxiv_2502_04160.fp_p_one_predator_variance_discrepancy`
  (`Papers/arxiv_2502_04160/FokkerPlanckMalthusian.lean`), verified on smooth Gamma probability
  densities under `Table 1` parameters.
- **Formalized statement**:
  `Papers.arxiv_2502_04160.hasDerivAt_variance_p_one_of_isWeakFPMalthusianSol`
  (`Papers/arxiv_2502_04160/FokkerPlanckMalthusian.lean`).

---

### 5. Exponent sign in the `Remark 2` integrating-factor integral for `v_2(t)`

- **Source location**: `arXiv:2502.04160v2`, Section 3.4, `Remark 2`
  (`Kinetic-Lotka-Volterra.tex`, line 700).
- **Description**: Extracting `m_2^2(t) = m_2^2(0) \exp(-2 \int_0^t (\delta - \gamma m_1(s))\, ds)`
  with `\delta = \gamma \mu - \nu` from the variation-of-constants formula `\eqref{eq:variances
  explicit}` rewrites `\exp(-2 \int_s^t (\gamma(\mu - m_1(u)) + \nu \theta)\, du)` as
  `(m_2^2(t) / m_2^2(s)) \exp(-2 \nu (\theta + 1) (t - s)) = (m_2^2(t) / m_2^2(s))
  \exp(-2 \nu (\theta + 1) t) \exp(+2 \nu (\theta + 1) s)`. While line 699 prints the positive
  integrand exponent `e^{2 \alpha (\chi + 1) s}` for `v_1(t)`, line 700 prints
  `e^{-2 \nu (\theta + 1) s}` instead of `e^{2 \nu (\theta + 1) s}` inside the integral for
  `v_2(t)`. (Note that line 707's subsequent factor `1 - e^{-2 \nu (\theta + 1) t}` comes from
  integrating the intended `e^{2 \nu (\theta + 1) s}`.)
- **Counterexample**: `Papers.arxiv_2502_04160.remark2_v2_integral_discrepancy`
  (`Papers/arxiv_2502_04160/FokkerPlanckMalthusian.lean`), evaluated along the equilibrium
  Lotka–Volterra trajectory under `Table 1` parameters at `t = 1`.
- **Formalized statement**: `Papers.arxiv_2502_04160.malthusianVariance_remark2_eq`
  (`Papers/arxiv_2502_04160/FokkerPlanckMalthusian.lean`).

---

### 6. Omitted `\overline{c}_1^2` and `\overline{c}_2^2` factors in the `Remark 2` global variance bounds

- **Source location**: `arXiv:2502.04160v2`, Section 3.4, `Remark 2`
  (`Kinetic-Lotka-Volterra.tex`, lines 706–707).
- **Description**: Bounding `m_1^2(t) \leq \overline{c}_1^2` and `m_2(s) / m_1(s) \leq
  \overline{c}_2 / \underline{c}_1` in the second term
  `\sigma_1 m_1^2(t) e^{-2 \alpha (\chi + 1) t} \int_0^t (m_2(s) / m_1(s)) e^{2 \alpha (\chi + 1) s}\, ds`
  of line 699 yields `(\sigma_1 / (2 \alpha (\chi + 1))) (\overline{c}_2 / \underline{c}_1)
  \overline{c}_1^2 (1 - e^{-2 \alpha (\chi + 1) t})`, and similarly with `\overline{c}_2^2` for
  `v_2(t)`. Lines 706–707 omit the factors `\overline{c}_1^2` and `\overline{c}_2^2` on the forced
  terms (note also that the right-hand sides depend on `t` and bound `v_i(t)` pointwise, whereas
  taking `1 - e^{-2 \alpha (\chi + 1) t} \leq 1` gives the uniform `L^\infty(\mathbb{R}_+)` control).
- **Counterexample**: `Papers.arxiv_2502_04160.remark2_variance_bound_discrepancy`
  (`Papers/arxiv_2502_04160/FokkerPlanckMalthusian.lean`), evaluated along the positive equilibrium
  Lotka–Volterra trajectory under `Table 1` parameters (`m^* = (10 / 3, 2)` with `v_1(0) = v_2(0) =
  0`), where `v_1(t)` and `v_2(t)` exceed the unscaled bound for all `t > 0`.
- **Formalized statement**: `Papers.arxiv_2502_04160.malthusianVariance_remark2_bounds`
  (`Papers/arxiv_2502_04160/FokkerPlanckMalthusian.lean`).

---

### 7. Instantaneous vs. supremum forcing residual in the Section 4 Gronwall variance estimate

- **Source location**: `arXiv:2502.04160v2`, Section 4, unnumbered display following line 1134
  (`Kinetic-Lotka-Volterra.tex`, lines 1137–1140).
- **Description**: Applying Duhamel's formula / Gronwall's inequality on `[0, t]` to the linear
  error equations for `v_i(t) - v_i^\infty` (lines 1128–1131) bounds the convolution integral in
  terms of `\sup_{s \in [0, t]} |F_i(s) - v_i^\infty|` (or via a `t / 2` split for `t \to +\infty`
  convergence), where `F_2(s) = \sigma_2 m_1(s) m_2(s) / (2 (\gamma (\mu - m_1(s)) + \nu \theta))`.
  Lines 1138 and 1140 evaluate `|F_i(t) - v_i^\infty|` instantaneously at the endpoint `t` on the
  right-hand side. Along an oscillatory approach to `(m_1^\infty, m_2^\infty)` starting from
  `v_2(0) = v_2^\infty`, `F_2(s)` can cross `v_2^\infty` at a positive time `t_1 > 0` while the
  accumulated history leaves `v_2(t_1) \neq v_2^\infty`, making the instantaneous right-hand side
  `0` while `|v_2(t_1) - v_2^\infty| > 0`. The qualitative conclusion
  `(v_1(t), v_2(t)) \to (v_1^\infty, v_2^\infty)` as `t \to +\infty` holds unchanged.
- **Counterexample**: `Papers.arxiv_2502_04160.logistic_instantaneous_gronwall_discrepancy`
  (`Papers/arxiv_2502_04160/LogisticMoments.lean`), exhibiting a global competitive Lotka–Volterra
  and variance trajectory under `Table 1` parameters (`K = 10`, `(m_1(0), m_2(0)) = (10 / 3, 1)`,
  `v_2(0) = v_2^\infty`) and a crossing time `t_1 > 0` at which the instantaneous inequality fails
  strictly.
- **Formalized statement**: `Papers.arxiv_2502_04160.logistic_variance_sup_gronwall_prey`,
  `Papers.arxiv_2502_04160.logistic_variance_sup_gronwall_predator`, and
  `Papers.arxiv_2502_04160.tendsto_logistic_variances`
  (`Papers/arxiv_2502_04160/LogisticMoments.lean`).

---

### 8. Missing square on the predator rescaling factor inside the `\tilde{v}_2^{\mathrm{eq}}(t)` integral

- **Source location**: `arXiv:2502.04160v2`, Section 3.5, unnumbered display for
  `\tilde{v}_2^{\mathrm{eq}}(t)` (`Kinetic-Lotka-Volterra.tex`, line 904).
- **Description**: Scaling the local predator quasi-equilibrium density `f_2^{\mathrm{eq}}(y, t)`
  by the predator factor `r_2(t) = (\delta - \gamma m_1(t)) / (\nu (\theta + 1)) + 1 =
  (\gamma (\mu - m_1(t)) + \nu \theta) / (\nu (\theta + 1))` multiplies the variance by
  `r_2(t)^2`, matching the subsequent equality `r_2(t)^2 v_2^{\mathrm{eq}}(t) =
  \sigma_2 m_1(t) m_2(t) / (2 \nu (\theta + 1))` (lines 904–905) and the corresponding squared
  prey factor on line 901. Line 904 prints the integrand factor
  `(\frac{\delta - \gamma m_1(t)}{\nu (\theta + 1)} + 1)` to the first power instead of squared,
  yielding `r_2(t) v_2^{\mathrm{eq}}(t)` whenever `r_2(t) \neq 1` (i.e., off `m_1(t) = \delta /
  \gamma`).
- **Counterexample**: `Papers.arxiv_2502_04160.malthusian_rescaled_predator_var_discrepancy`
  (`Papers/arxiv_2502_04160/MalthusianMoments.lean`), evaluated under `Table 1` parameters at
  `(m_1, m_2) = (4, 3)`, where `r_2 = 9 / 10` and the unsquared integral evaluates to `1 / 150`
  whereas the squared integral and `\sigma_2 m_1 m_2 / (2 \nu (\theta + 1))` both equal
  `3 / 500`.
- **Formalized statement**: `Papers.arxiv_2502_04160.moments_malthusianRescaledMeasure` and
  `Papers.arxiv_2502_04160.integral_sq_rescaled_malthusianGammaPredatorEquil`
  (`Papers/arxiv_2502_04160/MalthusianMoments.lean`).

## Source & Attribution

- **Title**: *Lotka–Volterra-type kinetic equations for interacting species*
- **Author(s)**: Andrea Bondesan, Marco Menale, Giuseppe Toscani, Mattia Zanella
- **Copyright**: Copyright © 2025 Andrea Bondesan, Marco Menale, Giuseppe Toscani, Mattia Zanella (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2502.04160 (`arXiv:2502.04160v2`, 2025-06-25); DOI: https://doi.org/10.1088/1361-6544/addfa1; *Nonlinearity*
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint `arXiv:2502.04160v2`. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

Every theorem in `Papers/arxiv_2502_04160/` and its supporting ODE modules in
`PaperLib/Analysis/ODE/LotkaVolterra/` is proved **under standard Lean axioms** (`propext`,
`Classical.choice`, `Quot.sound`), with zero custom axioms and zero open-conjecture hypotheses.

- **Formalized results**:
  - Binary microscopic predator–prey transitions with Holling-type II responses, intraspecific
    logistic competition, Rademacher stochastic fluctuations, positivity preservation, and necessity
    of the `(1 - p) s₀` indicator cutoff when `0 < p < 1` (`Remark 1`).
  - Weak Boltzmann-type kinetic operators for environmental redistribution and binary interactions,
    mass conservation, exact classical and competitive Lotka–Volterra closures for first moments,
    and full variance rate equations for `p = 1` and `p = 1 / 2` (including fixed-resource Dirac
    environments).
  - Quasi-invariant scaling limits (`ε → 0⁺`) of the redistribution and collision operators with
    explicit `O(ε)` / `O(ε^(2p) + ε + ε^2 + √ε)` Taylor and small-population cutoff remainder
    estimates, exact closed-form transport solutions for homogeneous redistribution with moving
    vacuum thresholds, and strong flux-divergence Fokker–Planck operators.
  - Coupled Malthusian Fokker–Planck weak solutions, closed Lotka–Volterra mean and forced linear
    variance ODEs (`p = 1` and `p = 1 / 2`), `p = 1` inverse-Gamma and `p = 1 / 2` Gamma local
    quasi-equilibria, Duhamel and `Remark 2` integrating-factor representations and global bounds,
    uniform positive distance gap and strict orbit separation along non-equilibrium periodic cycles,
    rescaled Gamma laws, `Remark 3` global stationary Gamma weak solutions, and the `Table 1`
    benchmark trajectory witness.
  - Coupled competitive (logistic) Fokker–Planck weak solutions (`p = 1 / 2`), widened admissibility
    of `χ`, local Gamma quasi-equilibria, coexistence variance equilibrium `v^∞`, quantitative
    relative mean convergence, repaired supremum-Gronwall variance estimates, global asymptotic
    relaxation `(m(t), v(t)) → (m^∞, v^∞)`, `Remark 5` global stationary Gamma weak solutions, and
    the `Table 1` (`K = 10`) benchmark trajectory witness.
- **PDE well-posedness boundary**: In Section 3.2 (`Kinetic-Lotka-Volterra.tex`, line 576), global
  well-posedness of the nonlinear spatial Fokker–Planck PDEs for general initial densities is cited
  externally to C. Le Bris and P.-L. Lions (*Commun. Partial Differ. Equ.* 33 (2008), 1272–1317)
  without proof in the paper. Accordingly, weak spatial Fokker–Planck solutions are formulated via
  `IsWeakFPMalthusianSol` and `IsWeakFPLogisticSol` (inhabited explicitly by the stationary Gamma
  densities of Remarks 3 and 5), while global existence and uniqueness of the coupled macroscopic
  mean and variance ODE systems are proved under standard Lean axioms from first principles.
- **Norm notation note**: On lines 729 and 1121 of `Kinetic-Lotka-Volterra.tex`, the componentwise
  `ℓ¹` sum `|u₁ - w₁| + |u₂ - w₂|` is written under the symbol `\|\cdot\|_{l^\infty}`; all
  corresponding identities and convergence bounds are proved in both standard `dist` (`ℓ^∞`) and
  `l1PairDist` (`ℓ¹`) forms.

## Module Structure

| Paper section (`arXiv:2502.04160v2`) | Lean module | Main formalized content |
|:--- |:--- |:--- |
| Section 2.1, `Remark 1`, Section 4.1, `Table 1` | `Papers/arxiv_2502_04160/Defs.lean` | Observables on `[0, ∞)` (`posMass`, `posMean`, `posSecondMoment`, `posVariance`), Gamma/inverse-Gamma bridges, Holling-II responses, microscopic updates, positivity & cutoff sharpness, Rademacher noise kernel, `fpFlux`, benchmark parameters |
| Sections 2.2–2.3 & 4.1 | `Papers/arxiv_2502_04160/Boltzmann.lean` | `weakRedistOp`, `weakPreyCollOp`, `weakPredatorCollOp`, `weakIntraPreyCollOp`, `IsWeakBoltzmannSol`, `IsWeakLogisticBoltzmannSol`, Lotka–Volterra mean closures, `p = 1` & `p = 1 / 2` Boltzmann variance rates |
| Sections 3.1–3.2 & 4.2 | `Papers/arxiv_2502_04160/Scaling.lean` | `weakRedistOp_scaling_sub_le`, `tendsto_weakRedistOp_scaling`, `fpRedistOp`, `homRedistSol`, `abs_setIntegral_cutoff_rpow_le`, `tendsto_weakPreyCollOp_scaling`, `tendsto_weakPredatorCollOp_scaling`, `tendsto_weakIntraPreyCollOp_scaling`, strong flux-divergence operators |
| Sections 3.3–3.4 & `Remark 2` | `Papers/arxiv_2502_04160/FokkerPlanckMalthusian.lean` | `IsWeakFPMalthusianSol`, Malthusian `p = 1` & `p = 1 / 2` variance ODEs, inverse-Gamma & Gamma local quasi-equilibria, Duhamel & `Remark 2` integrating-factor variance formulas and global bounds |
| Section 3.5 (mean gap, periodic orbits, rescaled laws) | `Papers/arxiv_2502_04160/MalthusianMoments.lean` | `exists_pos_gap_malthusianEquilMean`, `not_tendsto_malthusianEquilMean_dist`, `orbit_image_ne_malthusianEquilMean`, `malthusianVarEquil`, `exists_periodic_malthusianVariance_and_tendsto`, rescaled Gamma measures & moments |
| `Remark 3` & `Table 1` | `Papers/arxiv_2502_04160/MalthusianStationary.lean` | `malthusianStationaryPreyEquil`, `malthusianStationaryPredatorEquil`, `isWeakFPMalthusianSol_stationaryEquil`, zero-flux & weak-PDE uniqueness characterizations, `table1_malthusian_nonVacuity`, `table1_malthusian_periodic_witness` |
| Section 4 (`\ref{sec:logistic}`, local equilibria) | `Papers/arxiv_2502_04160/FokkerPlanckLogistic.lean` | `IsWeakFPLogisticSol`, competitive Lotka–Volterra mean & forced variance ODEs, Duhamel bounds, widened `χ` admissibility, local Gamma quasi-equilibria & weak stationarity |
| Section 4 (asymptotics, `Remark 5`, & `Table 1`) | `Papers/arxiv_2502_04160/LogisticMoments.lean` | `logisticVarEquil`, `logistic_relative_mean_estimate`, `tendsto_logisticEquilMean_dist`, `logistic_variance_sup_gronwall_prey`, `logistic_variance_sup_gronwall_predator`, `tendsto_logistic_variances`, `isWeakFPLogisticSol_globalEquil`, `section4_table1_logistic_witness` |
| Umbrella export | `Papers/arxiv_2502_04160.lean` | Re-exports all eight modules of `Papers.arxiv_2502_04160` |

### Shared ODE Prerequisites (`PaperLib`)

- `PaperLib/Analysis/ODE/LotkaVolterra/Classical.lean`: global existence, uniqueness, positivity,
  logarithmic Hamiltonian conservation, compact level sets, uniform positive bounds, and
  non-equilibrium periodic-orbit distance bounds for classical planar Lotka–Volterra systems.
- `PaperLib/Analysis/ODE/LotkaVolterra/Logistic.lean`: global existence, uniqueness, positivity,
  Volterra–Goh Lyapunov function, uniform positive bounds, Lyapunov stability, and global asymptotic
  stability for competitive (logistic) Lotka–Volterra systems.
- `PaperLib/Analysis/ODE/LotkaVolterra/DampedLinear.lean`: Duhamel variation-of-constants
  representation, uniqueness, positivity, uniform damping bounds, integrating-factor bounds,
  asymptotic convergence, and supremum-Gronwall estimates for scalar forced linear ODEs.
