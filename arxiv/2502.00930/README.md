# Event-Triggered Newton-Based Extremum Seeking Control (`arXiv:2502.00930v1`)

Lean 4 formalization of *Event-Triggered Newton-Based Extremum Seeking Control* by Victor Hugo
Pereira Rodrigues, Tiago Roux Oliveira, Miroslav Krstić, and Paulo Tabuada (`arXiv:2502.00930v1`).

## Source & Attribution

- **Title**: *Event-Triggered Newton-Based Extremum Seeking Control*
- **Author(s)**: Victor Hugo Pereira Rodrigues, Tiago Roux Oliveira, Miroslav Krstić, Paulo Tabuada
- **Copyright**: Copyright © 2025 Victor Hugo Pereira Rodrigues, Tiago Roux Oliveira, Miroslav Krstić, Paulo Tabuada (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2502.00930 (`arXiv:2502.00930v1`); arXiv math.OC (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All formalized definitions, lemmas, propositions, theorems, parameter witnesses, and
counterexamples are verified **under standard Lean axioms** (`propext`, `Classical.choice`,
`Quot.sound`), with **zero** external megatheorems and **zero** conditional open-conjecture or
preprint hypotheses.

- **Formalized mathematical content**: Sections 2–5 (`\label{sec:prblFrm_siso}` through
  `\label{sec:stblt_siso}`, including Definitions 1–2 and Theorem 1 `\label{thm:NETESC_1_siso}`),
  the benchmark plant, dither, and controller parameters of Section 6, and
  both Part A (Lyapunov stability and periodic averaging) and Part B (minimum dwell-time and Zeno
  exclusion) of Appendix A in `alcos2025.tex`
  (`arXiv:2502.00930v1`).
- **Simulation plots**: The numerical time-series plots in Section 6 (Figures 3a–3d) are empirical
  illustrations outside theorem scope; the concrete Section 6 parameter tuple (`Q^* = 7`,
  `\theta^* = 5`, `H^* = -0.15`, `a = 0.1`, `\omega = 3`, `\sigma = 0.9`, `K = 18`,
  `\omega_r = 1`) is instantiated on canonical structures and used for non-vacuity and
  counterexample witnesses. (In Section 6 prose at line 515, the figure commentary mentions
  `\theta^* = 7` for the plotted horizontal reference line, whereas the benchmark specification on
  line 494 sets `Q^* = 7` and `\theta^* = 5`.)
- **Statement and derivation discrepancies**: Several algebraic, sign-compatibility, and
  averaging/trigger refinements required for exact mathematical soundness in `arXiv:2502.00930v1`
  are documented in [Formalization Notes](#formalization-notes) alongside compiling counterexamples on the paper's
  intended domain.

## Shared Foundation Module

- `PaperLib/Analysis/ODE/BanachPeriodicAveraging.lean`: Banach-space Carathéodory periodic
  averaging on `NormedAddCommGroup E` (`ODE.BanachPeriodicAveraging.periodAvgVec`,
  `ODE.BanachPeriodicAveraging.averagedField`, integral Grönwall inequality
  `ODE.BanachPeriodicAveraging.le_mul_exp_of_le_add_integral`, finite-horizon
  `\mathcal{O}(\varepsilon)` trajectory bound
  `ODE.BanachPeriodicAveraging.norm_sub_averaged_le_on_Icc`, and infinite-horizon window-reset
  practical exponential stability
  `ODE.BanachPeriodicAveraging.norm_sub_equilibrium_le_of_periodicAveraging`), complementing
  upstream `PaperLib.Analysis.ODE.{ExtremumDemodulation,Riccati,LyapunovComparison}`,
  `PaperLib.Dynamics.HybridSystem.TimeDomain`, and
  `PaperLib.Dynamics.PhaseReduction.PeriodicAverage`.

## Paper Module Architecture (`namespace Papers.arxiv_2502_00930`)

| Module | Source Coverage (`alcos2025.tex`) | Key Declarations |
| :--- | :--- | :--- |
| `Papers/arxiv_2502_00930/ProblemFormulation.lean` | Section 2 (`(eq:y_event_siso)`–`(eq:Gamma)`) & Section 6 parameters | `ExtremumMap`, `DitherSignal`, `NewtonController`, `IsNewtonWellPosed`, `plantOutput_inputFromError_eq_harmonic`, `gradEstimate_eq_harmonic`, `hasDerivAt_gradEstimateLinear`, `hessianEstimate_eq_harmonic`, `IsRiccatiFilterSolOn`, `IsContinuousNewtonESSolOn`, `benchmarkExtremumMap` |
| `Papers/arxiv_2502_00930/EventTriggeredControl.lean` | Section 3 (Definition 1) & Section 4 (Definition 2) | `samplingEpoch`, `zohControl`, `samplingError`, `triggerFunction`, `practicalTriggerFunction`, `IsStaticEventTriggeredSchedule`, `IsPracticalEventTriggeredSchedule`, `IsClosedLoopSETNewtonESSol`, `IsPracticalClosedLoopSETNewtonESSol`, `hasDerivWithinAt_gradEstimateLinear_iss`, `IsAveragedSETNewtonESSchedule`, `benchmarkExpDecaySchedule_witness` |
| `Papers/arxiv_2502_00930/AveragedSystem.lean` | Section 4 (`(eq:omega_event_1_siso)`–`(eq:tildeThetaAv_event_1_siso)`) | `fastTimeState`, `fastTimeVectorField`, `averagedField_fastTimeVectorField`, `IsAveragedClosedLoopSolOn`, `IsNonlinearAveragedSolOn`, `IsLinearizedAveragedSolOn`, `riccatiAvgExact`, `abs_riccatiErrExact_le`, `eq_riccatiAvgExact_of_hasDerivWithinAt`, `riccati_finite_time_blowup` |
| `Papers/arxiv_2502_00930/AveragedStability.lean` | Appendix A, Part A (`(eq:Vav_event_siso)`–`(eq:normGammaAv_1_siso)`) | `lyapunovAvg`, `hasDerivWithinAt_lyapunovAvg_linearized`, `norm_gradAvg_le_of_linearized`, `norm_thetaTildeAvg_le_of_linearized`, `norm_gradAvg_le_of_nonlinear`, `norm_thetaTildeAvg_le_of_nonlinear`, `norm_gradAvg_le_of_nonlinear_piecewise` |
| `Papers/arxiv_2502_00930/AveragingBridge.lean` | Section 4 & Appendix A, Part A (`(eq:nomrTildeTheta_siso)`–`(eq:normTildeGamma_siso)`) | `reducedFastState`, `reducedFastVectorField`, `averagedField_reducedFastVectorField`, `reducedLipZ`, `reducedBound`, `norm_reducedFastState_sub_averaged_le_on_Icc`, `reducedAvgCurve`, `norm_reducedAvgCurve_sub_equilibrium_le` |
| `Papers/arxiv_2502_00930/ZenoAvoidance.lean` | Appendix A, Part B (`(ineq:interEvents_2_dynamic_pf4)`–`(cataflan_novalgina)`) | `peterPaul_trigger_bound`, `triggerRatio`, `hasDerivWithinAt_epochError_nonlinear`, `hasDerivWithinAt_triggerRatio_le`, `phiTildeExact`, `tauDwellExact`, `tauDwellPerturbed`, `linearized_hasDwellTime_and_not_isZenoSchedule`, `tauDwellPerturbed_sound`, `carrier_zero_zeno_of_staticTrigger`, `closedLoop_carrier_zero_zeno` |
| `Papers/arxiv_2502_00930/TheoremMain.lean` | Section 5, Theorem 1 & Appendix A | `theorem1DecayRate`, `theorem1_averaged_setNewtonES`, `theorem1_continuousNewtonES`, `theorem1_continuousNewtonES_asymptotic_order`, `practicalClosedLoop_ball_invariant_on_Icc`, `theorem1_setNewtonES_practicalClosedLoop`, `theorem1_setNewtonES_practicalClosedLoop_asymptotic_order` |
| `Papers/arxiv_2502_00930/StabilityCounterexamples.lean` | Section 5 & Appendix A counterexamples | `zero_deadband_origin_gamma_bound`, `zero_deadband_setNewtonES_impossibility`, `thm1_unit_output_prefactor_fails`, `nonzero_qStar_error_drift_witness` |
| `Papers/arxiv_2502_00930/ClosedLoopTrajectories.lean` | Constructive parameter & trajectory witnesses | `exists_omega_for_theorem1_continuousNewtonES`, `exists_sigma_nu_omega_for_theorem1_setNewtonES`, `exists_trajectory_for_theorem1_averaged_setNewtonES`, `exists_benchmark_trajectory_for_theorem1_averaged_setNewtonES`, `exists_trajectory_for_theorem1_continuousNewtonES`, `exists_benchmark_trajectory_for_theorem1_continuousNewtonES` |
| `Papers/arxiv_2502_00930/PracticalClosedLoopExistence.lean` | Global hybrid sampled-data trajectory existence | `exists_trajectory_for_theorem1_setNewtonES_practicalClosedLoop`, `exists_benchmark_trajectory_for_theorem1_setNewtonES_practicalClosedLoop` |
| `Papers/arxiv_2502_00930.lean` | Umbrella module | Re-exports all ten modules above |

## Main Formalized Results

1. **Exact Averaged System and Riccati Inverse-Hessian Filter** (`AveragedSystem.lean`):
   - `averagedField_fastTimeVectorField` and `averagedField_reducedFastVectorField` compute the
     exact `[0, 2\pi]` integral average of the stretched fast-time dynamics without dropping
     higher-order harmonic terms.
   - `eq_riccatiAvgExact_of_hasDerivWithinAt`, `abs_riccatiErrExact_le`, and
     `riccati_finite_time_blowup` establish uniqueness of the closed-form averaged Riccati solution
     `riccatiAvgExact`, exponential convergence to `1 / H^*` at user-assignable rate `\omega_r`
     whenever `H^* \Gamma(0) > 0`, and finite-time blowup whenever `H^* \Gamma(0) < 0`.
2. **Averaged Event-Triggered Stability and Minimum Dwell Time** (`AveragedStability.lean`,
   `ZenoAvoidance.lean`, `TheoremMain.lean`, `ClosedLoopTrajectories.lean`):
   - `theorem1_averaged_setNewtonES` proves both global exponential stability and uniform positive
     dwell time `tauDwellExact` (`¬ Dynamics.IsZenoSchedule ts`) for the linearized averaged
     `SET-NewtonES` closed loop, together with exact nonlinear exponential stability on
     `|H^* \Gamma(0) - 1| \le \delta < 1`, witnessed on non-equilibrium closed-loop trajectories by
     `exists_trajectory_for_theorem1_averaged_setNewtonES` and
     `exists_benchmark_trajectory_for_theorem1_averaged_setNewtonES`.
3. **Infinite-Horizon Practical Exponential Stability and Global Hybrid Trajectory Existence**
   (`AveragingBridge.lean`, `TheoremMain.lean`, `ClosedLoopTrajectories.lean`,
   `PracticalClosedLoopExistence.lean`):
   - `theorem1_continuousNewtonES` and `theorem1_continuousNewtonES_asymptotic_order` establish
     infinite-horizon practical exponential stability on `[0, \infty)` and guarded `limsup`
     asymptotic orders `\mathcal{O}(a + 1 / \omega)` for `|\theta(t) - \theta^*|`,
     `\mathcal{O}(a^2 + 1 / \omega^2)` for `|y(t) - Q^*|`, and `\mathcal{O}(1 / \omega)` for
     `|\Gamma(t) - 1 / H^*|` for continuous-time Newton-based extremum seeking (`Q^* \in \mathbb{R}`
     arbitrary), with non-equilibrium global solutions constructed in
     `exists_trajectory_for_theorem1_continuousNewtonES`.
   - `theorem1_setNewtonES_practicalClosedLoop` and
     `theorem1_setNewtonES_practicalClosedLoop_asymptotic_order` prove unconditional Zeno
     exclusion, bounded-horizon event finiteness, infinite-horizon practical exponential stability,
     and guarded `limsup` asymptotic bounds directly for `IsPracticalClosedLoopSETNewtonESSol`
     trajectories of the discontinuous zero-order hold `SET-NewtonES` system under positive
     practical deadband `0 < \nu`, with non-equilibrium global `[0, \infty)` hybrid trajectories
     constructed in `exists_trajectory_for_theorem1_setNewtonES_practicalClosedLoop` and
     `exists_benchmark_trajectory_for_theorem1_setNewtonES_practicalClosedLoop`.

## Formalization Notes

This document records mathematical statement and derivation discrepancies identified in the
compiled LaTeX source `alcos2025.tex` of Victor Hugo Pereira
Rodrigues, Tiago Roux Oliveira, Miroslav Krstić, and Paulo Tabuada, *Event-Triggered Newton-Based
Extremum Seeking Control*, `arXiv:2502.00930v1` (`https://arxiv.org/abs/2502.00930`). Every item
below is accompanied by a compiling counterexample theorem in `namespace Papers.arxiv_2502_00930`
instantiated on genuine domain objects satisfying the paper's standing assumptions (`H^* \neq 0`,
`a > 0`, `\omega > 0`, `K > 0`, `\omega_r > 0`, `\sigma \in (0, 1)`, `\beta > |H^*|`), together
with the corresponding repaired formal theorem.

---

### 1. Amplitude Exponent in the Linearized Gradient-Estimate Time Derivative

- **Compiled location**: `alcos2025.tex` (`arXiv:2502.00930v1`), Section 2, equation
  `(eq:dotHatG_event_siso)` (lines 240–243); repeated in Section 3, equation
  `(eq:dotHatGav_event_3_siso)` (lines 284–286), and Section 4, equation `(eq:hatMathcalG_siso)`
  (lines 337–339).
- **Statement discrepancy**: Differentiating the linearized gradient-estimate expansion
  `(eq:hatG_4_event_siso)` (lines 225–226),
  `\hat{G}(t) = (a^2 H^* / 2)(1 - \cos(2\omega t))\tilde{\theta}(t) + (a Q^* + 3 a^3 H^* / 8)\sin(\omega t) - (a^3 H^* / 8)\sin(3\omega t)`,
  with respect to `t` produces `(3 a^3 \omega H^* / 8)\cos(\omega t) - (3 a^3 \omega H^* / 8)\cos(3\omega t)`
  in the oscillatory carrier terms, whereas `(eq:dotHatG_event_siso)` prints `a^2` in place of
  `a^3` in both fractions. (In Section 4, lines 337–345, `(eq:hatMathcalG_siso)`–
  `(eq:mathcalGamma_v1)` also write `\omega \bar{t}` and `t` inside `\mathcal{F}_1, \mathcal{F}_2,
  \mathcal{F}_3` after substituting `\bar{t} = \omega t`, before restoring the `\omega`-rescaled
  coefficients in `(eq:dotHatGav_event_1_siso)`–`(eq:dotGammaAv_event_1_siso)`.)
- **Counterexample & formal repair**:
  - Counterexample: `Papers.arxiv_2502_00930.gradEstimateLinearDeriv_ne_paperPrinted`
    (`ProblemFormulation.lean`), evaluated at `t = \pi / (3\omega)` on `benchmarkExtremumMap` and
    `benchmarkDitherSignal`.
  - Repaired theorems: `Papers.arxiv_2502_00930.hasDerivAt_gradEstimateLinear`
    (`ProblemFormulation.lean`) and
    `Papers.arxiv_2502_00930.hasDerivWithinAt_gradEstimateLinear_iss`
    (`EventTriggeredControl.lean`).

---

### 2. Sign and Amplitude Scaling in the Hessian Demodulator Expansion

- **Compiled location**: `alcos2025.tex` (`arXiv:2502.00930v1`), Section 2.2, equation `(eqhatH)`
  (lines 249–252).
- **Statement discrepancy**: Expanding `\hat{H}(t) = -(8 / a^2)\cos(2\omega t)\,y(t)` using
  `(eq:y_1_event_siso)` and `2\cos(2\omega t)\sin(\omega t) = \sin(3\omega t) - \sin(\omega t)`
  gives
  `-(4 H^* / a)(\sin(3\omega t) - \sin(\omega t))\tilde{\theta}(t) - (4 H^* / a^2)\cos(2\omega t)\tilde{\theta}(t)^2`
  for the `\tilde{\theta}`-dependent terms, whereas `(eqhatH)` prints `+\sin(\omega t)` in the
  linear term and `4 H^* / a` (rather than `4 H^* / a^2`) in the quadratic term. Because both
  terms have zero mean over `[0, 2\pi / \omega]`, the single-period average `\hat{H}_{\mathrm{av}} = H^*`
  is unaffected.
- **Counterexample & formal repair**:
  - Counterexample: `Papers.arxiv_2502_00930.hessianEstimateHarmonic_ne_paperPrinted`
    (`ProblemFormulation.lean`), evaluated on `benchmarkExtremumMap` and `benchmarkDitherSignal`.
  - Repaired theorems: `Papers.arxiv_2502_00930.hessianEstimate_eq_harmonic`
    (`ProblemFormulation.lean`) and `Papers.arxiv_2502_00930.phaseAverage_hessianEstimate`
    (`AveragedSystem.lean`).

---

### 3. Inequality Direction in the Terminal Clause of Definition 2

- **Compiled location**: `alcos2025.tex` (`arXiv:2502.00930v1`), Section 4, Definition 2
  (`\label{def:averageStaticEvent}`, line 427).
- **Statement discrepancy**: The first bullet of Definition 2 writes the finite-event termination
  condition as `\{\bar{t} \in \mathbb{R}^+ : \bar{t} > \bar{t}_k \wedge \Xi(\hat{G}_{\mathrm{av}}, e_{\mathrm{av}}) > 0\} = \emptyset`
  with `> 0` instead of `< 0` (unlike the second bullet on line 428, the update rule
  `(eq:tk+1_event_av_siso)` on line 430, and Definition 1 `\label{def:staticEvent_siso}` on line
  306). Since `e_{\mathrm{av}}(\bar{t}_k) = 0` at every event instant, whenever
  `\hat{G}_{\mathrm{av}}(\bar{t}_k) \neq 0` we have `\Xi(\hat{G}_{\mathrm{av}}(\bar{t}_k), 0) = \sigma |\hat{G}_{\mathrm{av}}(\bar{t}_k)| > 0`,
  so by continuity the `> 0` set is nonempty and its infimum equals `\bar{t}_k`.
- **Counterexample & formal repair**:
  - Counterexample: `Papers.arxiv_2502_00930.averageTrigger_pos_set_nonempty_of_ne_zero`
    (`EventTriggeredControl.lean`).
  - Repaired definition: `Papers.arxiv_2502_00930.IsAveragedSETNewtonESSchedule`
    (`EventTriggeredControl.lean`), using `\Xi(\hat{G}_{\mathrm{av}}, e_{\mathrm{av}}) < 0` in
    both complementary branches.

---

### 4. Sign Compatibility and Transient Pre-Factors in the Nonlinear Averaged Riccati and Gradient Dynamics

- **Compiled location**: `alcos2025.tex` (`arXiv:2502.00930v1`), Section 4, equations
  `(eq:dotGammaAv_event_1_siso)` and `(eq:dotHatGav_20250115_1_siso)`–
  `(eq:dotTildeGamma_20250115_1_siso)` (lines 378, 391–396); Section 5, Theorem 1
  `(eq:normGamma_thm1_siso)` (line 475); Appendix A, Part A, equations `(eq:normHatGav_1_siso)`–
  `(eq:normGammaAv_1_siso)` (lines 767–776).
- **Statement discrepancy**:
  1. Along the exact nonlinear averaged Riccati ODE `\dot{\Gamma}_{\mathrm{av}} = \omega_r \Gamma_{\mathrm{av}} - \omega_r H^* \Gamma_{\mathrm{av}}^2`,
     if `H^* \Gamma(0) < 0` then the solution blows up in finite time `t^* = \omega_r^{-1} \ln(1 - 1 / (H^* \Gamma(0))) > 0`;
     under `H^* \Gamma(0) > 0` (automatic on `|H^* \Gamma(0) - 1| \le \delta < 1`, and satisfied
     by the Section 6 benchmark `H^* = -0.15`, `\Gamma(0) = -0.1`), the exact error
     `\tilde{\Gamma}_{\mathrm{av}}(t) = \Gamma_{\mathrm{av}}(t) - 1 / H^*` satisfies the sharp
     bound `|\tilde{\Gamma}_{\mathrm{av}}(t)| \le \max(1, (H^* \Gamma(0))^{-1}) e^{-\omega_r t} |\tilde{\Gamma}_{\mathrm{av}}(0)|`,
     whose pre-factor strictly exceeds `1` whenever `0 < H^* \Gamma(0) < 1`.
  2. Similarly, while the linearized averaged ODE `(eq:dotHatGav_20250115_2_siso)` satisfies the
     unit-pre-factor bound `(eq:normHatGav_1_siso)`, the bilinear coupling
     `-(a^2 / (2\omega)) H^* K \tilde{\Gamma}_{\mathrm{av}} \hat{G}_{\mathrm{av}}` in the true
     nonlinear averaged ODE `(eq:dotHatGav_20250115_1_siso)` either introduces the Riccati
     transient pre-factor `\exp((a^2 K / (2\omega_r)) \delta / (1 - \delta))` at decay rate
     `(1 - \sigma) a^2 K / 2` or decays with unit pre-factor at the reduced ball rate
     `(1 - \delta) a^2 K / 2`.
- **Counterexamples & formal repairs**:
  - Counterexamples: `Papers.arxiv_2502_00930.riccati_finite_time_blowup` and
    `Papers.arxiv_2502_00930.nonlinear_riccati_requires_prefactor` (`AveragedSystem.lean`), and
    `Papers.arxiv_2502_00930.nonlinear_averaged_requires_riccati_prefactor`
    (`AveragedStability.lean`).
  - Repaired theorems: `Papers.arxiv_2502_00930.abs_riccatiErrExact_le` (`AveragedSystem.lean`),
    `Papers.arxiv_2502_00930.norm_gradAvg_le_of_nonlinear` and
    `Papers.arxiv_2502_00930.norm_thetaTildeAvg_le_of_nonlinear` (`AveragedStability.lean`), and
    `Papers.arxiv_2502_00930.norm_reducedAvgCurve_sub_equilibrium_le` (`AveragingBridge.lean`).

---

### 5. Unaveraged Carrier Oscillation in Equation `(eq:hatG_6_siso)`

- **Compiled location**: `alcos2025.tex` (`arXiv:2502.00930v1`), Appendix A, Part A, equation
  `(eq:hatG_6_siso)` (lines 779–781).
- **Statement discrepancy**: Equation `(eq:hatG_6_siso)` bounds the unaveraged gradient estimate
  by `|\hat{G}(\bar{t})| \le |\hat{G}_{\mathrm{av}}(\bar{t})| + \mathcal{O}(1 / \omega)`. However,
  by `(eq:hatG_2_event_siso)`, even at parameter equilibrium `\tilde{\theta} \equiv 0` (where
  `\hat{G}_{\mathrm{av}} \equiv 0`), `\hat{G}(\bar{t} / \omega) = (a Q^* + 3 a^3 H^* / 8)\sin(\bar{t}) - (a^3 H^* / 8)\sin(3\bar{t})`
  has `\omega`-independent amplitude `\mathcal{O}(a)`, which does not vanish as `\omega \to \infty`
  (and the augmented `\hat{G}`-ODE `(eq:dotHatGav_event_3_siso)` correspondingly contains explicit
  `\omega`-proportional carrier terms).
- **Counterexample & formal repair**:
  - Counterexample: `Papers.arxiv_2502_00930.benchmark_gradEstimate_oscillation_ne_zero` (with
    identity `gradEstimate_fastTime_oscillation_eq` in `AveragedSystem.lean`), showing nonzero
    `\omega`-independent oscillation amplitude at `\tilde{\theta} = 0` on `benchmarkExtremumMap`.
  - Repaired averaging bridge: `Papers.arxiv_2502_00930.norm_reducedFastState_sub_averaged_le_on_Icc`
    (`AveragingBridge.lean`), performing Carathéodory periodic averaging directly on the 2D state
    `(\tilde{\theta}, \Gamma)` whose stretched fast-time vector field `reducedFastVectorField` is
    strictly independent of `\omega` (`reducedLipZ_indep_omega`, `reducedBound_indep_omega`).

---

### 6. Output Quadratic Pre-Factor and Nonzero-`Q^*` Sampling-Error Drift in Theorem 1

- **Compiled location**: `alcos2025.tex` (`arXiv:2502.00930v1`), Section 5, Theorem 1
  (`\label{thm:NETESC_1_siso}`, equations `(eq:normTheta_thm1_siso)`–`(eq:normGamma_thm1_siso)`,
  lines 467–479) and Appendix A, Part A, equation `(tildeY_event_4_siso)` (lines 804–809).
- **Statement discrepancies**:
  1. *Output transient pre-factor*: Substituting `(eq:theta_3_event_siso)`
     `\theta(t) - \theta^* = \tilde{\theta}(t) + a\sin(\omega t)` into
     `|y(t) - Q^*| = (|H^*| / 2)|\theta(t) - \theta^*|^2` yields the cross-term
     `|H^*| a |\tilde{\theta}(t)| |\sin(\omega t)|`, which is `\mathcal{O}(a)` at `t = \pi / (2\omega)`
     for fixed `|\tilde{\theta}(0)| > 0`. Consequently, no uniform `\mathcal{O}(a^2 + 1 / \omega^2)`
     residual bound can hold with unit transient pre-factor `1` on `e^{-r t} |y(0) - Q^*|`,
     whereas applying `(A + B)^2 \le 2 A^2 + 2 B^2` cancels `/ 2` in `|H^*| / 2` to give a valid
     `\mathcal{O}(a^2 + 1 / \omega^2)` residual bound with pre-factor `2` (or
     `|H^*| e^{-2\lambda t} E_0^2 + 2 |H^*| (a^2 + (3 C_{\mathrm{res}})^2)`).
  2. *Trigger-admissible drift when `Q^* \neq 0`*: In the unaveraged sampled-data loop,
     `\hat{G}(t) = a\sin(\omega t)\,y(t)` has `\Omega(a |Q^*|)` amplitude even at `\tilde{\theta} = 0`.
     Thus the static trigger inequality `\beta |e(t)| \le \sigma |\hat{G}(t)|` permits a one-signed
     error `e_{\mathrm{adv}}(t) = -(\sigma / \beta)|\hat{G}(t)|` whose single-period average drives
     `\dot{\tilde{\theta}}` by `\Omega(K (\sigma / \beta) a |Q^*|)`, dominating the `\mathcal{O}(a^2)`
     averaged restoring term unless `\sigma / \beta` (or the window-averaged `L^1` sampling error)
     is sufficiently small relative to `a` and `R`.
- **Counterexamples & formal repairs**:
  - Counterexamples: `Papers.arxiv_2502_00930.thm1_unit_output_prefactor_fails` and
    `Papers.arxiv_2502_00930.nonzero_qStar_error_drift_witness`
    (`StabilityCounterexamples.lean`).
  - Repaired theorems: `Papers.arxiv_2502_00930.abs_plantOutput_sub_qStar_le`,
    `Papers.arxiv_2502_00930.theorem1_continuousNewtonES`,
    `Papers.arxiv_2502_00930.theorem1_continuousNewtonES_asymptotic_order`,
    `Papers.arxiv_2502_00930.theorem1_setNewtonES_practicalClosedLoop`, and
    `Papers.arxiv_2502_00930.theorem1_setNewtonES_practicalClosedLoop_asymptotic_order`
    (`TheoremMain.lean`), together with parameter and global trajectory witnesses
    `Papers.arxiv_2502_00930.exists_omega_for_theorem1_continuousNewtonES`,
    `Papers.arxiv_2502_00930.exists_sigma_nu_omega_for_theorem1_setNewtonES`,
    `Papers.arxiv_2502_00930.exists_trajectory_for_theorem1_continuousNewtonES`
    (`ClosedLoopTrajectories.lean`), and
    `Papers.arxiv_2502_00930.exists_trajectory_for_theorem1_setNewtonES_practicalClosedLoop`
    (`PracticalClosedLoopExistence.lean`).

---

### 7. Extra `q / p` Factor in the Dwell-Time Riccati Solution and Unaveraged Carrier-Zero Zeno Behavior

- **Compiled location**: `alcos2025.tex` (`arXiv:2502.00930v1`), Section 3, Definition 1 and
  equation `(eq:tk+1_event)` (lines 306–309); Section 5, Theorem 1 (lines 467–479); Appendix A,
  Part B, equations `(eq:dotTildePhi_v2)`–`(cataflan_novalgina)` (lines 869–891).
- **Statement discrepancies**:
  1. *Riccati comparison solution and dwell-time bound*: With `q = \sigma / 2`,
     `p = \beta^2 / (2\sigma)`, and
     `c = (a^2 K / (2\omega))\max\{1 / |H^*|, 1, |H^*|\}`, the initial-value problem
     `(eq:dotTildePhi_v2)`, `d\tilde{\phi}_{\mathrm{av}} / d\bar{t} = c\sqrt{q / p}(\sqrt{p / q} + \tilde{\phi}_{\mathrm{av}})^2`,
     `\tilde{\phi}_{\mathrm{av}}(0) = 0`, has unique solution
     `\tilde{\phi}_{\mathrm{av}}(\bar{t}) = \sqrt{p / q} / (1 - c\bar{t}) - \sqrt{p / q}`, which
     reaches `1` in original time `\tau = (2 / (a^2 K \max\{1 / |H^*|, 1, |H^*|\})) / (1 + \beta / \sigma)`.
     Equation `(eq:phi-bart_v2)` (line 873) prints an extra factor `q / p = \sigma^2 / \beta^2`
     multiplying `c\bar{t}` in the denominator, which does not satisfy `(eq:dotTildePhi_v2)` and
     propagates an extra factor `\beta^2 / \sigma^2` into `\tau^*` in `(cataflan_novalgina)` (line
     889), overestimating the comparison hitting time whenever `\sigma < \beta` (such as
     `\sigma = 0.9 < 1 = \beta` in Section 6). (In addition, term 6 of `(eq:dotEav_1)` on line 842
     prints `\tilde{\Gamma}_{\mathrm{av}}(t)` for `\tilde{\Gamma}_{\mathrm{av}}(\bar{t})`.)
  2. *Unaveraged carrier zeros and zero-deadband (`\nu = 0`) Zeno accumulation*: In the unaveraged
     static trigger `\Xi(\hat{G}, e) = \sigma |\hat{G}| - \beta |e|` (`(eq:tk+1_event)`), at `t_0 = 0`
     one has `\hat{G}(0) = a\sin(0)\,y(0) = 0`, so `u_0 = 0` and `e(t) = -\Gamma(t)\hat{G}(t)`;
     whenever `|\Gamma(0)| > \sigma / \beta` and `y(0) \neq 0`, `\Xi(\hat{G}(t), e(t)) < 0` on
     `(0, \delta)` (`\inf\{t > 0 : \Xi < 0\} = 0`), forcing `|\Gamma(0)| \le \sigma / \beta` along
     any zero-deadband solution and conflicting with small sampling-error gain near `1 / H^*`.
     More generally, whenever `\hat{G}(t_k) \neq 0` and `\Gamma` stays nonzero up to the next
     dither zero `t^* = n\pi / \omega > t_k` (`\hat{G}(t^*) = 0`), continuity forces infinitely many
     strictly increasing triggers trapped strictly before `t^*` (Zeno accumulation). Adding a
     positive practical deadband `\nu > 0` (`\Xi_\nu(\hat{G}, e) = \sigma |\hat{G}| + \nu - \beta |e|`)
     eliminates Zeno behavior unconditionally while preserving practical exponential stability.
- **Counterexamples & formal repairs**:
  - Counterexamples: `Papers.arxiv_2502_00930.paperPrintedPhiTilde_not_solves_dotTildePhi`,
    `Papers.arxiv_2502_00930.tauDwellExact_lt_paperPrintedTauStar`,
    `Papers.arxiv_2502_00930.zero_dwell_time_at_origin_of_grad_zero`,
    `Papers.arxiv_2502_00930.carrier_zero_zeno_of_staticTrigger`, and
    `Papers.arxiv_2502_00930.closedLoop_carrier_zero_zeno` (`ZenoAvoidance.lean`), together with
    `Papers.arxiv_2502_00930.zero_deadband_origin_gamma_bound` and
    `Papers.arxiv_2502_00930.zero_deadband_setNewtonES_impossibility`
    (`StabilityCounterexamples.lean`).
  - Repaired definitions & theorems: `Papers.arxiv_2502_00930.hasDerivAt_phiTildeExact`,
    `Papers.arxiv_2502_00930.tauDwellExact`,
    `Papers.arxiv_2502_00930.linearized_hasDwellTime_and_not_isZenoSchedule`,
    `Papers.arxiv_2502_00930.abs_epochError_lt_of_nonlinear_dwell`, and
    `Papers.arxiv_2502_00930.tauDwellPerturbed_sound` (`ZenoAvoidance.lean`),
    `Papers.arxiv_2502_00930.IsPracticalClosedLoopSETNewtonESSol` and
    `Papers.arxiv_2502_00930.IsPracticalClosedLoopSETNewtonESSol.not_zeno_or_terminal`
    (`EventTriggeredControl.lean`), `Papers.arxiv_2502_00930.theorem1_setNewtonES_practicalClosedLoop`
    (`TheoremMain.lean`), and
    `Papers.arxiv_2502_00930.exists_trajectory_for_theorem1_setNewtonES_practicalClosedLoop`
    (`PracticalClosedLoopExistence.lean`).
