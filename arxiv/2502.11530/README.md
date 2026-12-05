# Non-Equilibrium Distribution Function in Ultra-Fast Processes (`arXiv:2502.11530v1`)

Lean 4 formalization of K. S. Glavatskiy's preprint *Non-equilibrium distribution function in ultra-fast processes* (`arXiv:2502.11530v1`), verified under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

The notes below record local mathematical discrepancies identified in the compiled LaTeX source of K. S. Glavatskiy, *Non-equilibrium distribution function in ultra-fast processes* (`arXiv:2502.11530v1`, `submit-arxiv.tex`), together with their formalized counterexamples and amended statements in `namespace Papers.arxiv_2502_11530`.

### 1. Missing Transient Term $-\tau_E \dot{\langle E \rangle}$ in the Mean Energy Euler Identity (Eq. (11), `submit-arxiv.tex:202`)

- **Source statement**: After introducing the non-equilibrium Helmholtz free energy $F = -TS + \langle E \rangle + \tau_E \dot{\langle E \rangle}$ (`submit-arxiv.tex:192`) and setting $F = G + \Omega$ (Eq. (11), `submit-arxiv.tex:200`), line 202 writes
  $$E = G + \Omega + TS.$$
- **Note**: Substituting $F = G + \Omega$ into $F = -TS + \langle E \rangle + \tau_E \dot{\langle E \rangle}$ yields $\langle E \rangle + \tau_E \dot{\langle E \rangle} = G + \Omega + TS$, i.e., $\langle E \rangle = G + \Omega + TS - \tau_E \dot{\langle E \rangle}$. Whenever $\tau_E \dot{\langle E \rangle} \neq 0$, the bare mean internal energy $\langle E \rangle$ differs from $G + \Omega + TS$.
- **Formalized counterexample**: `Papers.arxiv_2502_11530.counterexample_eq12_meanEnergy_omits_transient` (`Papers/arxiv-2502.11530/Potentials.lean`) exhibits a two-state non-equilibrium grand canonical ensemble (`T = 1`, `μ = 0`, `τE = 1`, `τN = 0`, `E = 0`, `dE = ±1`) where $\langle E \rangle = 0$ while $G + \Omega + TS = \tau_E \langle \dot{E} \rangle \neq 0$.
- **Formalization**: `Papers.arxiv_2502_11530.nonEqTotalEnergy_eq_euler` and `Papers.arxiv_2502_11530.nonEqMeanEnergy_grandCanonical_eq` (`Papers/arxiv-2502.11530/Potentials.lean`) prove $\langle E \rangle + \tau_E \langle \dot{E} \rangle = G + \Omega + TS$ and $\langle E \rangle = G + \Omega + TS - \tau_E \langle \dot{E} \rangle$.

### 2. Sign Convention in Two-Body Entropy Production and the Maxwell–Cattaneo–Vernotte Equation (Eqs. (14)–(15), `submit-arxiv.tex:238-246`)

- **Source statement**: Under the energy balance in Eq. (12) (`submit-arxiv.tex:220-226`),
  $$\dot{\langle E \rangle}_1 = -J, \qquad \dot{\langle E \rangle}_2 = +J,$$
  with $T_1 > T_2$ and $J > 0$ denoting heat flux from body 1 to body 2, Eq. (14) (`submit-arxiv.tex:239`) prints
  $$\dot{S} = -(J + \tau_E \dot{J})\,(T_1 - T_2)/(T_1 T_2),$$
  and Eq. (15) (`submit-arxiv.tex:245`) prints $J + \tau_E \dot{J} = -K(T_1 - T_2)$.
- **Note**: Substituting $\dot{\langle E \rangle}_1 = -J$ and $\dot{\langle E \rangle}_2 = +J$ into Eq. (13) ($T_{1,2}\dot{S}_{1,2} = \dot{\langle E \rangle}_{1,2} + \tau_E \ddot{\langle E \rangle}_{1,2}$, `submit-arxiv.tex:233`) gives
  $$\dot{S} = \dot{S}_1 + \dot{S}_2 = \frac{-J - \tau_E \dot{J}}{T_1} + \frac{J + \tau_E \dot{J}}{T_2} = +\frac{(J + \tau_E \dot{J})(T_1 - T_2)}{T_1 T_2}.$$
  With $T_1 > T_2 > 0$, non-negative entropy production ($\dot{S} \ge 0$) therefore corresponds to $J + \tau_E \dot{J} = +K(T_1 - T_2)$ with $K \ge 0$, whereas the printed minus sign in Eq. (14) disagrees with $\dot{S}_1 + \dot{S}_2$ derived from Eqs. (12)–(13) whenever $(J + \tau_E \dot{J})(T_1 - T_2) \neq 0$.
- **Formalized counterexample**: `Papers.arxiv_2502_11530.counterexample_eq23_printed_sign` (`Papers/arxiv-2502.11530/Applications.lean`) constructs concrete positive temperatures $T_1 = 2 > T_2 = 1 > 0$ with $J = 1 > 0$, $\tau_E = 0$, $\dot{J} = 0$, $\dot{E}_1 = -1$, $\dot{E}_2 = 1$, $\ddot{E}_1 = \ddot{E}_2 = 0$, $\dot{S}_1 = -1/2$, and $\dot{S}_2 = 1$ (giving $\dot{S}_1 + \dot{S}_2 = 1/2 > 0$) satisfying Eqs. (12)–(13), disproving the printed minus sign $-(J + \tau_E \dot{J})(T_1 - T_2)/(T_1 T_2) = -1/2$ in Eq. (14).
- **Formalization**: `Papers.arxiv_2502_11530.twoBody_entropyProduction_eq`, `twoBody_entropyProduction_mcv`, `twoBody_entropyProduction_mcv_nonneg`, and `twoBody_entropyProduction_mcv_eq_zero_iff` (`Papers/arxiv-2502.11530/Applications.lean`) prove $\dot{S} = (J + \tau_E \dot{J})(T_1 - T_2)/(T_1 T_2) \ge 0$ under $J + \tau_E \dot{J} = K(T_1 - T_2)$ ($K \ge 0$) and show $\dot{S} = 0$ if and only if $T_1 = T_2$ when $K > 0$.

### 3. Inverted Compressibility Ratio and Duplicate Label (Eqs. (18)–(19), `submit-arxiv.tex:273-283`)

- **Source statement**: Using $p = \langle \pi \rangle$ and $P = \langle \pi \rangle + \tau_E \langle \partial\pi/\partial V \rangle \dot{V}$ (Eq. (9), `submit-arxiv.tex:173-179`) together with the adiabatic compressibility $\beta_S \equiv -V^{-1}(\partial p/\partial V)|_S = 1/(\rho_m c^2)$ (`submit-arxiv.tex:277`), Eq. (18) (`submit-arxiv.tex:274`) prints
  $$\frac{P - p}{\rho_m c^2} = -\tau_E\,\frac{\dot{V}}{V}.$$
  Additionally, the source reuses the LaTeX label key `eq/28` on `submit-arxiv.tex:281` for Eq. (19) (the adiabatic non-equilibrium work differential $\mathrm{d}A|_S$).
- **Note**: Substituting $\langle \partial\pi/\partial V \rangle = (\partial p/\partial V)|_S = -V \beta_S = -V / (\rho_m c^2)$ into $P - p = \tau_E \langle \partial\pi/\partial V \rangle \dot{V}$ gives
  $$P - p = -\tau_E\,\frac{V}{\rho_m c^2}\,\dot{V} \iff \frac{P - p}{V} = -\tau_E\,\frac{\dot{V}}{\rho_m c^2},$$
  so the denominators $V$ and $\rho_m c^2$ are interchanged in Eq. (18).
- **Formalized counterexample**: `Papers.arxiv_2502_11530.counterexample_eq28_compressibility_inversion` (`Papers/arxiv-2502.11530/Applications.lean`) exhibits explicit non-zero values ($V = 2$, $\rho_m = 1$, $c = 1$, $\tau_E = 1$, $\dot{V} = 1$, $\langle \partial\pi/\partial V \rangle = -2$) satisfying $-V^{-1}\langle \partial\pi/\partial V \rangle = (\rho_m c^2)^{-1}$ where $(P - p)/(\rho_m c^2) \neq -\tau_E (\dot{V}/V)$.
- **Formalization**: `Papers.arxiv_2502_11530.internalPressure_sub_meanPressure_div_volume` (`Papers/arxiv-2502.11530/Applications.lean`) proves $(P - p)/V = -\tau_E (\dot{V}/(\rho_m c^2))$ (Eq. (18)), and `Papers.arxiv_2502_11530.adiabatic_nonEq_work_of_gibbs` formalizes Eq. (19) separately.

## Source & Attribution

- **Title**: *Non-equilibrium distribution function in ultra-fast processes*
- **Author(s)**: K. S. Glavatskiy
- **Copyright**: Copyright © 2025 K. S. Glavatskiy (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2502.11530 (`arXiv:2502.11530v1`); arXiv cond-mat.stat-mech (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and accompanying `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Module Map

All declarations live in `namespace Papers.arxiv_2502_11530` and are re-exported by `Papers/arxiv-2502.11530.lean`:

- **`Papers/arxiv-2502.11530.lean`**: Root entry module importing and re-exporting all five formalization modules.
- **`Papers/arxiv-2502.11530/Basic.lean`**:
  - Equilibrium trajectory shift identity `liouville_shift_identity` and `liouville_shift_identity_of_integrals` (Eq. (1)).
  - Four-regime process hierarchy (`EquilibriumRegime`), timescale classification `classifyProcess` (`t < τ` vs. `τ ≤ t`), transient log-density `transientLogDensity`, non-equivalence to quasi-equilibrium, rescaled `t / τ` asymptotic limit, and non-factorizability when two states share the same Hamiltonian value (Eq. (2), Fig. 1).
  - Microscopic generalized force/pressure `microscopicPressure`, mechanical energy rate `energyRateFromPressure`, and parametric differential `hasFDerivAt_energyRateFromPressure` (Eq. (3)).
  - Non-equilibrium grand canonical effective Hamiltonian `nonEqEffectiveHamiltonian`, grand potential `nonEqGrandPotential`, Gibbs measure `nonEqGrandCanonicalMeasure` on `MeasureTheory.gibbsMeasure`, Shannon entropy `nonEqShannonEntropy` on `TauCeti.boltzmannEntropy`, thermodynamic grand potential identity `nonEqGrandPotential_eq_thermo`, and two-state non-vacuity witness `exists_nonEqGrandCanonical_twoState` (Eqs. (4)–(7)).
- **`Papers/arxiv-2502.11530/Differential.lean`**:
  - Phase-space averaged external pressure `meanPressure` and internal pressure `internalPressure` (Eq. (9)), plus quasi-equilibrium coincidence `internalPressure_zero_shift`.
  - Six-parameter thermodynamic state space `GrandParam`, grand potential differential `grandPotentialDifferential`, dominated parametric differentiation `hasFDerivAt_nonEqGrandPotential_of_dominated` (Eq. (8)), and the non-equilibrium Gibbs relation `nonEq_gibbs_relation` (Eq. (10)).
- **`Papers/arxiv-2502.11530/Potentials.lean`**:
  - Canonical ensemble derivation of the non-equilibrium Helmholtz free energy $F = -TS + \langle E \rangle + \tau_E \langle \dot{E} \rangle$ via `MeasureTheory.gibbsMeasure`.
  - Legendre-transformed Gibbs free energy $G$, enthalpy $H$, subsystem additivity of rates, Euler extensivity relations (Eq. (11)), non-scaling in $\dot{V}$ alone, canonical two-state witness, and counterexample/repair for the transient energy Euler identity.
- **`Papers/arxiv-2502.11530/MaxEntropy.lean`**:
  - Constrained maximum-entropy inequality (`neg_boltzmannEntropy_le_of_fixed_moments`, `nonEqShannonEntropy_le_of_fixed_moments`, `isGreatest_nonEqShannonEntropy_of_fixed_moments`) and uniqueness (`nonEqShannonEntropy_eq_iff_of_fixed_moments`) at fixed $(\langle E \rangle, \langle N \rangle, \langle \dot{E} \rangle, \langle \dot{N} \rangle)$ via `MeasureTheory.variationalFreeEnergy_eq_helmholtzFreeEnergy_add_klDiv` (Eqs. (5)–(6), `submit-arxiv.tex:209-210`).
  - Counterexample showing non-maximality when temporal derivative moments are unconstrained, plus a joint two-state witness satisfying all differential and variational hypotheses simultaneously.
- **`Papers/arxiv-2502.11530/Applications.lean`**:
  - Inertial heat conduction between two bodies (Eqs. (12)–(15)): entropy production identity `twoBody_entropyProduction_eq`, Maxwell–Cattaneo–Vernotte constitutive law `twoBody_entropyProduction_mcv`, non-negativity `twoBody_entropyProduction_mcv_nonneg`, zero-production characterization `twoBody_entropyProduction_mcv_eq_zero_iff`, and counterexample `counterexample_eq23_printed_sign` documenting the sign convention in Eqs. (14)–(15).
  - Bivariate `ContDiff ℝ 2` spacetime derivation of the telegrapher wave equation (`telegrapher_pde_of_contDiff`, `telegrapher_pde_zero_shift`, `exists_telegrapher_wave_solution`) and shift-time speed relation $\tau_E = \kappa / (c_v u^2)$ (`shiftTime_eq_conductivity_div_speed_sq`, Eq. (16)).
  - Non-equilibrium mechanical work $\mathrm{d}A = -p\,\mathrm{d}V$ (Eq. (17)), internal-external pressure compressibility relation `internalPressure_sub_meanPressure_div_volume` (Eq. (18), with counterexample `counterexample_eq28_compressibility_inversion`), and adiabatic non-equilibrium work differential `adiabatic_nonEq_work_of_gibbs` (Eq. (19)).

## Scope & Foundations

- **Axioms**: Every theorem in `Papers.arxiv_2502_11530` relies solely on standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), verified via `lake exe axioms`.
- **Canonical carriers**: Built directly on `MeasureTheory.{gibbsPartition, logPartition, helmholtzFreeEnergy, gibbsMeasure, variationalFreeEnergy, IsGibbsMinimizer}` from `PaperLib.Analysis.GibbsMeasuresAs.FreeEnergy`, `TauCeti.boltzmannEntropy`, and Mathlib's Fréchet calculus (`HasFDerivAt`, `ContDiff`) and dominated parametric differentiation (`hasFDerivAt_integral_of_dominated_of_fderiv_le`).
- **Formalization notes**: Three local algebraic/sign discrepancies in `arXiv:2502.11530v1` are documented with formal counterexamples and amended theorems in `## Formalization Notes`.
