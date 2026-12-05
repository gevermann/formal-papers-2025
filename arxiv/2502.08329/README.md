# Maximal Dissipation and Shallow Water Flow — The Dam-Break Problem

Lean 4 formalization of Dalal Daw, Marko Nedeljkov, and Sanja Ružičić, *"Maximal dissipation and shallow water flow -- the dam-break problem"* (`arXiv:2502.08329v1`), compiled from `shallow_variable_2.tex`.

Every declaration in `Papers/arxiv_2502_08329/` sits inside `namespace Papers.arxiv_2502_08329` and is proved **under standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`) with zero custom axioms, zero megatheorems, and zero `sorry`s. Several typographical and hypothesis discrepancies in the preprint (such as the omitted supercritical inflow condition $\sqrt{g h_l} \le u_l$ in Lemmas 4.1 and 5.1 and Theorem 5.1, the missing gravity factor `g` on `b h` in Eq. (1) / Eq. (18), boundary-minimizer nuances in the proof of Theorem 5.1, and the self-similar competitor class `IsDamRiemannSolution` used in `IsEnergyAdmissibleOn`) are documented and resolved with explicit Lean counterexamples and repaired theorems in [Formalization Notes](#formalization-notes).

## Source & Attribution

- **Title**: *Maximal dissipation and shallow water flow -- the dam-break problem*
- **Author(s)**: Dalal Daw, Marko Nedeljkov, Sanja Ružičić
- **Copyright**: Copyright © 2025 Dalal Daw, Marko Nedeljkov, Sanja Ružičić (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2502.08329 (`arXiv:2502.08329v1`); arXiv math.AP (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Module Map

| File | Contents |
| :--- | :--- |
| [`Papers/arxiv_2502_08329.lean`](Papers/arxiv_2502_08329/) | Root export importing all eight paper modules |
| [`Papers/arxiv_2502_08329/Defs.lean`](Papers/arxiv_2502_08329/Defs.lean) | Bathymetry steps, shadow waves, energy & flux functionals, elementary waves, connections, critical depths, admissibility |
| [`Papers/arxiv_2502_08329/ShadowWave.lean`](Papers/arxiv_2502_08329/ShadowWave.lean) | Sections 2–3: distributional shadow-wave limits, cubic depth criterion (Eqs. (5)–(6)), Lemma 3.1 |
| [`Papers/arxiv_2502_08329/LeftWaves.lean`](Papers/arxiv_2502_08329/LeftWaves.lean) | Sections 3.1–4: canonical shallow-water/barotropic bridges and Lemma 4.1 left-wave classification |
| [`Papers/arxiv_2502_08329/DamBreak.lean`](Papers/arxiv_2502_08329/DamBreak.lean) | Section 5: Lemma 5.1, admissible `1`-shock interval $[\tilde{h}, \underline{h}]$, existence/uniqueness of $\underline{h}$ |
| [`Papers/arxiv_2502_08329/LeftShockEnergy.lean`](Papers/arxiv_2502_08329/LeftShockEnergy.lean) | Section 5: Lemma 5.2 monotonicity & positivity of $\tilde{H}(h_0)$, monotonicity of $h_0 u_0(h_0)$ |
| [`Papers/arxiv_2502_08329/DamBreakDomains.lean`](Papers/arxiv_2502_08329/DamBreakDomains.lean) | Section 5: continuity/monotonicity of `jumpRootResid`, `criticalJumpDepth`, `branchOneDomain`, `branchTwoDomain`, regularized limits |
| [`Papers/arxiv_2502_08329/DamBreakOptimal.lean`](Papers/arxiv_2502_08329/DamBreakOptimal.lean) | Section 5: branch reduction, selector, Theorem 5.1 optimal connection, Corollary 5.1 no-overtopping, witnesses & counterexamples |
| [`Papers/arxiv_2502_08329/EnergyAdmissibility.lean`](Papers/arxiv_2502_08329/EnergyAdmissibility.lean) | Sections 1, 3, 5: smooth energy conservation & residual, shock/rarefaction rates, `damWaveProfile`, `IsEnergyAdmissibleOn` theorems |
| [Formalization Notes](#formalization-notes) | Catalog of source discrepancies, Lean counterexamples, and repaired statements |

## Upstream Canonical Carriers

The formalization builds directly on the reusable one-dimensional shallow-water and barotropic conservation-law infrastructure in `PaperLib`:

- `PaperLib.Analysis.PDE.ShallowWater` (`namespace PDE.ShallowWater`): primitive `[h, u]` and conservative `[h, h * u]` state vectors (`Fin 2 → ℝ`), `primToCons`, `consToPrim`, `swFlux`, `swTopographySource`, `waveSpeed`, `swEigenvalues`, `froudeNumber`, `swFlux_primToCons`, and `waveSpeed_sq`.
- `PaperLib.Analysis.ConservationLaw.BarotropicWave` (`namespace ConservationLaw`): `soundSpeed`, `charSpeedOne`, `charSpeedThree`, `shockJumpFactor`, `backShockSpeed`, `backShockVelocity`, `frontShockSpeed`, `frontShockVelocity`, `IsCargoLeRouxRH`, `isCargoLeRouxRH_backShock`, `strictConvexOn_comp_inv`, `backShock_laxEntropy`, and `rarefactionIntegral`.

## Formalized Results & Coverage

All definitions, equations, lemmas, theorems, and corollaries compiled in `shallow_variable_2.tex` are formalized:

1. **Sections 1–2 (Bed approximation & stationary shadow wave)**: Distributional Rankine–Hugoniot limits (`tendsto_massFlux_pairing`, `tendsto_momentumFlux_source_pairing`, `tendsto_bedSlopeReg_source_pairing`), equivalence with `IsStationaryShadowWaveRH` (`shadowWave_cubic_eq`), and exact existence range $0 \le \chi \le \overline{\chi}$ (`shadowWaveChiMax_nonneg`, `shadowWaveChi_nonneg_iff`).
2. **Section 3 (Energy admissibility & Lemma 3.1)**: Smooth physical energy conservation (`swPhysEnergy_smooth_conservation`) and literal residual (`swEnergy_smooth_balance_residual`), distributional energy-flux limit (`tendsto_energyFlux_pairing`), shock and `1`-rarefaction energy-rate formulas (`hasDerivAt_intervalTotalEnergy_shockCurve`, `rarefactionOneFan_satisfies_pde`, `hasDerivWithinAt_intervalTotalEnergy_phys_rarefactionVacuum`), and unique optimal right state minimizing `swEnergyFlux` / stationary shock production (`existsUnique_optimal_right_state`, `shockEnergyProduction_optimal_right_le`).
3. **Sections 3.1–4 (Elementary waves & Lemma 4.1)**: Canonical bridges (`oneShockVelocity_eq_backShockVelocity`, `oneRarefactionVelocity_eq_rarefactionIntegral`, `froudeSq_eq_froudeNumber_sq`) and complete classification of negative-speed left wave patterns both for general $u_l \ge 0$ (`left_waves_classification_general`) and under supercritical inflow $\sqrt{g h_l} \le u_l$ (`left_waves_classification_supercritical`, plus `counterexample_lemma2_subcritical_R1`).
4. **Section 5 (Dam-break problem: Lemmas 5.1–5.2, Theorem 5.1, Corollary 5.1)**: Left-$S_1$ classification (`dam_connection_supercritical_left_S1`, plus `counterexample_lemma_dam_subcritical_R1`), admissible depth interval $[\tilde{h}, \underline{h}]$ (`shock_admissible_interval_iff`, `existsUnique_maxDepthRoot`), strict monotonicity and positivity of $\tilde{H}$ (`strictMonoOn_leftShockEnergyProd`, `leftShockEnergyProd_pos`), branch continuity and regularized shadow-wave limits (`tendsto_dam_total_shockEnergyProduction`), global optimal dam-break connection (`dam_break_optimal_connection`), `IsEnergyAdmissibleOn` Dafermos admissibility over the self-similar dam-break competitor class `IsDamRiemannSolution` (`dam_break_optimal_phys_energy_admissible`, `dam_break_optimal_energy_admissible_of_g_eq_one`, `dam_break_optimal_energy_admissible_of_eq`), and unconditional no-overtopping for $\underline{h} < b_1 - b_0$ (`not_dam_connection_of_maxDepthRoot_lt`), together with joint non-vacuity witnesses (`nonvacuity_branchOne_and_branchTwo`, `nonvacuity_corollary_no_overtopping`, `damWaveProfile_const_outside`).

*Scope note*: Informal commentary in Section 5 remarks on numerical experiments regarding the open uniqueness question $M_1 < M_2$ vs. $M_1 = M_2$ and future extensions to arbitrary non-vacuum Riemann data or vanishing-viscosity limits; no numerical tables or unproved conjectures are asserted as theorems.

## Formalization Notes

This section logs mathematical and typographical discrepancies observed in the compiled source `shallow_variable_2.tex` (`arXiv:2502.08329v1`, Dalal Daw, Marko Nedeljkov, and Sanja Ružičić, *"Maximal dissipation and shallow water flow -- the dam-break problem"*) together with their formal counterexamples and repaired Lean 4 statements in `Papers.arxiv_2502_08329`. Every counterexample theorem below is verified **under standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`).

### 1. Gravity factor `g` in the shallow-water energy potential (Eq. (1), Section 3, and Section 5 / Eq. (18))

- **Source observation**: In Eq. (1) and subsequent energy displays in Sections 1, 3, and 5 (including Eq. (18) and Lemma 5.2), the energy density is written as $\eta(h, u) = h \frac{u^2}{2} + g \frac{h^2}{2} + b h$, omitting the gravitational factor $g$ on $b h$, whereas the energy flux $Q(h, u) = g u h (h + b) + h \frac{u^3}{2}$ includes $g b$.
- **Mathematical consequence**: For smooth solutions of mass and momentum conservation over a flat bed $b$, literal $\eta$ satisfies $\partial_t \eta + \partial_x Q = (1 - g) b \, \partial_t h$, which does not vanish when $g \neq 1$, $b \neq 0$, and $\partial_t h \neq 0$. Similarly, across a dam-break wave fan over bed step $(b_0, b_1)$, the forward time derivative of $\int_{-L}^L \eta \, dx$ equals $\tilde{H}_{b_0}(h_0) + Q_{b_1}(V_1) + (1 - g) b_1 h_1 u_1$, matching $E(h_0)$ (Eq. (18)) only when $g = 1$ or when $\eta_{\mathrm{phys}}(h, u) = h \frac{u^2}{2} + \frac{g}{2} h^2 + g b h$ is used (together with $g b_0$ in $\tilde{H}$).
- **Lean formalization**:
  - `Papers.arxiv_2502_08329.swEnergy_smooth_balance_residual`: proves the exact smooth residual $(1 - g) b \, \partial_t h$ for literal `swEnergy`.
  - `Papers.arxiv_2502_08329.swPhysEnergy` and `Papers.arxiv_2502_08329.swPhysEnergy_smooth_conservation`: repair the energy density to `swPhysEnergy g b V = swEnergy g (g * b) V` and prove exact smooth conservation $\partial_t \eta_{\mathrm{phys}} + \partial_x Q = 0$ (specialized inside `rarefactionOneFan_satisfies_pde`).
  - `Papers.arxiv_2502_08329.dam_break_optimal_phys_energy_admissible`, `dam_break_optimal_energy_admissible_of_g_eq_one`, and `dam_break_optimal_energy_admissible_of_eq`: establish Dafermos energy admissibility (`IsEnergyAdmissibleOn` over `IsDamRiemannSolution`; see Note 7 below) for physical energy for all $g > 0$, for literal `swEnergy` when $g = 1$, and for literal `swEnergy` at the static threshold $b_1 - b_0 = \underline{h}$ ($u_1 = 0$) for all $g > 0$.

### 2. Omitted kinetic jump in the shadow-wave energy-flux inequality (Section 3, Eq. (9))

- **Source observation**: In Section 3, the distributional limit of $\partial_x (g u_\varepsilon h_\varepsilon (h_\varepsilon + b_\varepsilon) + h_\varepsilon u_\varepsilon^3 / 2)$ retains only the hydrostatic jump $g (u_1 h_1 (h_1 + b_1) - u_0 h_0 (h_0 + b_0)) \le 0$ (yielding $h_1 + b_1 \le h_0 + b_0$ in Eq. (9)) while dropping the kinetic energy-flux jump $\frac{1}{2}(h_1 u_1^3 - h_0 u_0^3)$.
- **Counterexample**: [`Papers.arxiv_2502_08329.swEnergyFlux_increase_counterexample`](Papers/arxiv_2502_08329/ShadowWave.lean#L593) constructs an explicit admissible optimal Lemma 3.1 shadow wave with $g = 1$, $b_0 = 0$, $b_1 = 7/10$, $(h_0, u_0) = (1, 1/8)$, $(h_1, u_1) = (1/4, 1/2)$, and $\chi = 135/224$: the hydrostatic jump $g u_1 h_1 (h_1 + b_1) - g u_0 h_0 (h_0 + b_0) < 0$ is strictly negative and `IsJumpEntropyAdmissible` ($h_1 + b_1 \le h_0 + b_0$) holds, yet the full energy flux `swEnergyFlux` strictly increases ($Q_{b_0}(V_0) < Q_{b_1}(V_1)$) due to $\frac{1}{2} h_1 u_1^3 - \frac{1}{2} h_0 u_0^3 > 0$.
- **Lean repair**: The formalization keeps `IsJumpEntropyAdmissible` ($h_1 + b_1 \le h_0 + b_0$) as the explicit jump admissibility condition used in Section 5 (Eq. (9) and Eq. (11)), while proving the exact distributional energy-flux pairing with the full kinetic term (`tendsto_energyFlux_pairing`) and proving that Lemma 3.1 minimizes both full `swEnergyFlux` (`existsUnique_optimal_right_state`) and full stationary shock energy production (`shockEnergyProduction_optimal_right_le`).

### 3. Missing factor of `2` in scalar rarefaction curves (Section 3.1, Lemma 4.1, and Lemma 5.1)

- **Source observation**: While Section 3.1 correctly writes the conservative Riemann invariants $h u = h u_l \pm 2 h (\sqrt{g h_l} - \sqrt{g h})$, the subsequent scalar rarefaction formulas in Section 3.1, the proof of Lemma 4.1, and the proof of Lemma 5.1 omit the factor of $2$, writing $u = u_l \pm (\sqrt{g h_l} - \sqrt{g h})$ and $u_m = u_1 + \sqrt{g h_1}$.
- **Lean repair**: [`Papers.arxiv_2502_08329.oneRarefactionVelocity`](Papers/arxiv_2502_08329/Defs.lean#L345) and `twoRarefactionVelocity` incorporate the exact shallow-water factor $2$, proved consistent with `ConservationLaw.rarefactionIntegral` in `LeftWaves.lean`, and all Section 4–5 rarefaction bounds (`oneRarefactionVelocity_vacuum`, `dam_connection_supercritical_left_S1`, `rarefactionOneFan`) use the exact factor-$2$ formulas.

### 4. Omitted supercritical inflow hypothesis $\sqrt{g h_l} \le u_l$ in Lemma 4.1 and Lemma 5.1, plus Definition 3.2 / Lemma 5.1 typos

- **Source observation**: Lemma 4.1 assumes only $u_l \ge 0$ when excluding single-$R_1$ left waves, and Lemma 5.1 assumes only $h_l, u_l > 0$ and $b_1 > b_0 > 0$ when concluding that the left wave must be $S_1$. Moreover, Case 4 of the proof of Lemma 4.1 estimates $\frac{1}{4}(u_l/\sqrt{g} + \sqrt{h_l})^2 > h_l$, which holds only for $u_l > \sqrt{g h_l}$ (with non-strict single-$R_1$ exclusion requiring $\sqrt{g h_l} \le u_l$).
- **Counterexamples**:
  - [`Papers.arxiv_2502_08329.counterexample_lemma2_subcritical_R1`](Papers/arxiv_2502_08329/LeftWaves.lean#L753): with $g = 1$, $V_l = (9, 1)$ ($0 \le u_l < \sqrt{g h_l} = 3$), and $V_0 = (25/4, 2)$, the state $V_0$ connects to $V_l$ via a strictly negative-speed $1$-rarefaction $R_1$ ($\lambda_1(V_0) = -1/2 < 0$) and does not lie on $S_1$ or $S_1 + R_2$.
  - [`Papers.arxiv_2502_08329.counterexample_lemma_dam_subcritical_R1`](Papers/arxiv_2502_08329/DamBreak.lean#L220): with $g = 1$, $b_0 = 1$, $b_1 = 14$, $V_l = (1089/64, 1/4)$, $V_0 = (16, 1/2)$, and $V_1 = (3, 8/3)$, $(V_0, V_1)$ forms a full admissible `IsDamConnection` whose left wave is a negative-speed $1$-rarefaction $R_1$ ($\lambda_1(V_0) = -7/2 < 0$) rather than $S_1$.
- **Lean repair**:
  - `Papers.arxiv_2502_08329.left_waves_classification_general` gives the exact three-case classification ($S_1$, $R_1$, $S_1 + R_2$) for general $u_l \ge 0$, while `left_waves_classification_supercritical` and `dam_connection_supercritical_left_S1` prove the two-case / $S_1$-only statements under the repaired hypothesis $\sqrt{g h_l} \le u_l$. This supercritical inflow hypothesis is accordingly carried into Theorem 5.1 (see Note 7).
- **Additional notational typos**:
  - Definition 3.2 prints $U_l = (h_l, u_l)$ and $U_1 = (h_1, u_1)$ instead of $U_0 = (h_0, u_0)$ for the left-wave Riemann problem; formalized cleanly in `IsRiemannConnection` (`(Vₗ, V₀)` left and `(V₁, Vᵣ)` right).
  - Lemma 5.1 writes *"a combination of $R_1$ and $R_2$, with a vacuum state in between"*, whereas its proof and downstream Section 5 treat a $1$-rarefaction $R_1$ to vacuum $(0, u_m)$ followed by $(0, 0)$; formalized in `IsPosOneRarefactionVacuum` and `IsRightVacuumConnection`.

### 5. Proof-display algebraic typos in Lemma 3.1 and Lemma 5.2

- **Lemma 3.1 proof ($\chi(\bar{h}_1)$ display)**: Writes $1 + 2 y - 3 \sqrt[3]{y}$ instead of $1 + 2 y - 3 \sqrt[3]{y^2}$ (correctly written in Eq. (7); formalized in `shadowWaveChi_hbar_eq_shadowWaveChiMax` and `shadowWaveChiMax_nonneg`).
- **Lemma 3.1 proof (Eq. (12))**: Writes $(h_0 - h_1)(h_1^2 + h_1 h_0 - 2 y h_0^2 h_1) \ge 0$ with an extraneous $h_1$ on the final term (the immediately following root bounds use the true quadratic $h_1^2 + h_0 h_1 - 2 y h_0^2$; formalized in `shadowWaveChi_nonneg_iff`).
- **Lemma 5.2 statement**: Writes $\eta(h, u) = h \frac{u^2}{2} + g \frac{h_0^2}{2} + b_0 h$ with $h_0$ instead of $h$; repaired in `leftShockEnergyProd` and `strictMonoOn_leftShockEnergyProd`.

### 6. Boundary-minimizer and strict-inequality claims in the proof of Theorem 5.1

- **Boundary minimizer at $h_m = \underline{h}$**: The proof of Theorem 5.1 states that whenever $[b] < \underline{h}$, any minimizer $h_m \in \text{branchOneDomain}$ satisfies $h_m < \underline{h}$ by computing $\partial_{h_0} E(\underline{h}) = \partial_{h_0} \tilde{H}(\underline{h}) > 0$. This omits the nonzero derivative contribution from $\partial_{h_0} Q_{b_1}(\bar{h}_1(h_0), u_1(h_0))$ at $h_0 = \underline{h}$, which is strictly negative because $(h_0 u_0)' < 0$ while $u_1(\underline{h}) = 0$ leaves the hydrostatic term $g b_1 (h_0 u_0)'$ nonzero when $b_1 \neq 0$.
  - **Counterexample**: [`Papers.arxiv_2502_08329.counterexample_theorem5_1_boundary_minimizer`](Papers/arxiv_2502_08329/DamBreakOptimal.lean#L1002) constructs explicit supercritical data $(g, b_0, b_1, h_l, u_l) = (1, 1, 89/10, 1, 21/4)$ with $\underline{h} = 8 > 79/10 = [b]$, where $E'(8) < 0$ and $h_m = 8 = \underline{h}$ is the strict unique minimizer on `branchOneDomain`.
- **Boundary comparison at $h_n = \hat{h}$**: The proof invokes $Q(h_0 - [b], \frac{h_0 u_0}{h_0 - [b]}) > Q(\bar{h}_1(h_0), \frac{h_0 u_0}{\bar{h}_1(h_0)})$ to conclude $M_2 > E(\hat{h})|_{h_1 = \bar{h}_1(\hat{h})} \ge M_1$ when $h_n = \hat{h}$. Because $r(\hat{h}) = 0$ when $r(\tilde{h}) > 0$, we have $\hat{h} - [b] = \bar{h}_1(\hat{h})$, so equality $M_2 = E(\hat{h}, \bar{h}_1(\hat{h})) \ge M_1$ holds rather than strict inequality; this still guarantees that Branch 1 is selected under the condition $M_2 < M_1$.
  - **Lean repair**: `Papers.arxiv_2502_08329.dam_break_optimal_branchTwo_boundary_ge` proves the non-strict inequality $M_1 \le E(\hat{h}, \hat{h} - [b])$, and `dam_break_optimal_selector`, `dam_break_optimal_connection`, and `dam_break_optimal_phys_energy_admissible` establish Theorem 5.1 cleanly without assuming $h_m < \underline{h}$ or strict inequality at $h_n = \hat{h}$.

### 7. Competitor class in `IsEnergyAdmissibleOn` and supercritical inflow restriction in Theorem 5.1

- **Self-similar dam-break competitor class (`IsDamRiemannSolution`)**: Definition 3.1 in the paper states Dafermos energy admissibility against general weak solutions $\bar{U}$ of Eq. (2), while the proof of Theorem 5.1 optimizes the energy-dissipation rate over the family of self-similar dam-break Riemann wave connections parameterized by $(h_0, h_1)$. Correspondingly, in the Lean formalization (`dam_break_optimal_phys_energy_admissible`, `dam_break_optimal_energy_admissible_of_g_eq_one`, and `dam_break_optimal_energy_admissible_of_eq`), the Dafermos admissibility predicate `IsEnergyAdmissibleOn` is instantiated over the self-similar dam-break Riemann competitor class `IsDamRiemannSolution` (profiles generated by `damWaveProfile` from admissible `IsDamConnection` pairs) rather than over arbitrary weak solutions of the PDE system.
- **Supercritical inflow restriction on Theorem 5.1**: Because Theorem 5.1 relies on Lemma 5.1 to reduce the left-hand wave to a single negative-speed $1$-shock $S_1$, the formalized Theorem 5.1 statements (`dam_break_optimal_connection`, `dam_break_optimal_phys_energy_admissible`, `dam_break_optimal_energy_admissible_of_g_eq_one`, and `dam_break_optimal_energy_admissible_of_eq`) explicitly include the supercritical inflow hypothesis $\sqrt{g h_l} \le u_l$ established as necessary in Note 4 (`counterexample_lemma_dam_subcritical_R1`). By contrast, Corollary 5.1 (`not_dam_connection_of_maxDepthRoot_lt`) is proved unconditionally without requiring $\sqrt{g h_l} \le u_l$.
