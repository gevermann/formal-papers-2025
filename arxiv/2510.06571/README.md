# Safe Stabilization of the Stefan Problem with a High-Order Moving Boundary Dynamics by PDE Backstepping (`arXiv:2510.06571v1`)

## Formalization Notes

### 1. Third-Order Setpoint Lower Bound and Gain Upper Bound (`tex/HighOrder_2.tex`, Section VI, Eqs. (63)–(65) and Proposition on line 91)

#### Source Location
- **Version:** `arXiv:2510.06571v1` (`tex/HighOrder_2.tex`, Section VI, lines 75–93, Eqs. (63)–(65) and the unlabeled Proposition on line 91).

#### Discrepancy Description
1. **Effective relaxation time in Eq. (63) (`tex/HighOrder_2.tex`, line 77):** The setpoint lower bound $\underline{s}_{\mathrm{r}}(s_0, v_0, T_0, c_1, c_2)$ is printed with $\varepsilon v_0$ (the second-order relaxation parameter from Sections II–IV) instead of $(\varepsilon_1 + \varepsilon_2) v_0$, whereas the third-order feedback control law Eq. (61) contains the velocity term $c_2(\varepsilon_1 + \varepsilon_2)\dot{s}(t)$.
2. **Omitted initial-acceleration term in Eq. (65) (`tex/HighOrder_2.tex`, line 86):** In Assumption 8 (`ass:third-gain3`, Eqs. (64)–(65)), the auxiliary upper bound $\overline{c}_3$ is printed as
   $$\overline{c}_3 := \frac{c_1\bigl(s_{\mathrm{r}} - \underline{s}_{\mathrm{r}}(s_0, v_0, T_0, c_1, c_2)\bigr)}{\varepsilon_1 \varepsilon_2 a_0 + \frac{\beta}{\alpha}\int_0^{s_0}(T_0(x) - T_{\mathrm{m}})\,dx},$$
   omitting $-c_2 \varepsilon_1 \varepsilon_2 a_0$ from the numerator (as well as a positivity guard on the denominator when $a_0 < 0$). Evaluating the control law Eq. (61) at $t = 0$ yields
   $$q_{\mathrm{c}}(0) = \frac{k}{\beta}\left[c_1(s_{\mathrm{r}} - s_0) - c_2(\varepsilon_1 + \varepsilon_2)v_0 - c_3\left(\varepsilon_1 \varepsilon_2 a_0 + \frac{\beta}{\alpha}\int_0^{s_0}(T_0(x) - T_{\mathrm{m}})\,dx\right)\right].$$
   When the denominator $D_0 := \varepsilon_1 \varepsilon_2 a_0 + \frac{\beta}{\alpha}\int_0^{s_0}(T_0(x) - T_{\mathrm{m}})\,dx > 0$, requiring $q_{\mathrm{c}}(0) > 0$ is equivalent to
   $$c_3 < c_2 + \overline{c}_3^{\,\mathrm{corr}}, \qquad \overline{c}_3^{\,\mathrm{corr}} := \frac{c_1\bigl(s_{\mathrm{r}} - \underline{s}_{\mathrm{r}}(s_0, v_0, T_0, c_1, c_2)\bigr) - c_2 \varepsilon_1 \varepsilon_2 a_0}{D_0}.$$
   When $a_0 > 0$, the literal bound $\overline{c}_3$ exceeds $\overline{c}_3^{\,\mathrm{corr}}$, so gains satisfying Eqs. (64)–(65) can produce $q_{\mathrm{c}}(0) < 0$, violating the conclusion $q_{\mathrm{c}}(t) \ge 0$ of Proposition 2 at $t = 0$.

#### Lean 4 Counterexample
In `Papers/arxiv_2510_06571/HighOrder.lean`, `thirdOrder_literal_assumptions_counterexample` constructs the genuine parameter and initial-data configuration
$$L = 10, \quad \alpha = k = \beta = \varepsilon_1 = \varepsilon_2 = 1, \quad T_{\mathrm{m}} = 0, \quad s_0 = 1, \quad v_0 = 0, \quad a_0 = 10, \quad T_0(x) \equiv 0,$$
with setpoint $s_{\mathrm{r}} = 2$ and gains $c_1 = c_2 = c_3 = 1$. These satisfy Assumptions 1, 2, 5, 6, 7, and the literal inequality Eqs. (64)–(65) ($c_3 = 1 \le 1 + \min\{0, 1/10, 1\} = 1$), yet give $q_{\mathrm{c}}(0) = -9 < 0$.

#### Amended Statement
In `Papers/arxiv_2510_06571/HighOrder.lean`, `IsSafeGainThirdOrder` replaces the literal bound with the exact initial positivity condition
$$c_3\left(\varepsilon_1 \varepsilon_2 a_0 + \frac{\beta}{\alpha}\int_0^{s_0}(T_0(x) - T_{\mathrm{m}})\,dx\right) < c_1(s_{\mathrm{r}} - s_0) - c_2(\varepsilon_1 + \varepsilon_2)v_0$$
(shown equivalent to $c_3 < c_2 + \overline{c}_3^{\,\mathrm{corr}}$ when $D_0 > 0$ in `safeGainThirdOrder_init_iff_corrected_bound`), under which `ClosedLoopThirdOrderSol.safety_and_positivity` proves $q_{\mathrm{c}}(t) > 0$, $T(x, t) \ge T_{\mathrm{m}}$, $h_2(t) = \varepsilon_1 \ddot{s}(t) + \dot{s}(t) \ge 0$, $\dot{s}(t) \ge 0$, and $s_0 \le s(t) \le s_{\mathrm{r}}$ for all $t \ge 0$.

## Source & Attribution

- **Title**: *Safe Stabilization of the Stefan Problem with a High-Order Moving Boundary Dynamics by PDE Backstepping*
- **Author(s)**: Shumon Koga, Miroslav Krstic
- **Copyright**: Copyright © 2025 Shumon Koga, Miroslav Krstic (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2510.06571 (`arXiv:2510.06571v1`); arXiv `math.OC` (October 2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview and Scope

This repository contains a Lean 4 formalization of the analytical results in Koga and Krstic (`arXiv:2510.06571v1`), verified under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry` placeholders:

- **Section II (Problem Statement & Lemma 1):** Classical formulation of the 1D one-phase Stefan problem with second-order moving-boundary dynamics (`StefanSecondOrderParams`, `StefanInitialConfig`, `ClassicalStefanSol`), admissibility and initial velocity assumptions (`IsAdmissibleStefanInitial`, `IsNonnegInitialVelocity`), an explicit non-equilibrium $C^\infty$ traveling-wave analytical solution witness (`exists_travelingWave_classicalStefanSol`), moving-domain parabolic weak minimum principle (`weak_min_principle_moving_domain`), and **Lemma 1** (`ClassicalStefanSol.lemma1`) establishing $T(x, t) \ge T_{\mathrm{m}}$ and $\dot{s}(t) \ge 0$ under nonnegative boundary heat flux.
- **Section III (Backstepping Control & Proposition 1):** Volterra backstepping transformation $w(x, t)$ (`bkstState`), target PDE and moving-boundary identities, explicit feedback heat-flux law (`feedbackHeatFlux`), setpoint and safe gain conditions (`IsValidSetpointSecondOrder`, `IsSafeGainSecondOrder`), and **Proposition 1** (`ClosedLoopStefanSol.safety_and_positivity`) proving strict control positivity $q_{\mathrm{c}}(t) > 0$, temperature non-freezing $T(x, t) \ge T_{\mathrm{m}}$, velocity nonnegativity $\dot{s}(t) \ge 0$, and monotone setpoint tracking $s_0 \le s(t) \le s_{\mathrm{r}}$ for all $t \ge 0$.
- **Section IV (Lyapunov Stability Analysis & Theorem 1):** Stability gain condition equivalences (`IsStableGainSecondOrder`), explicit positive-definite solution $P$ to the continuous-time Lyapunov equation $P(A + BK) + (A + BK)^\top P = -\mathrm{diag}(1, \kappa_2)$ (`lyapMatP_lyapunov_eq`), positive definiteness of $\Lambda(\kappa_2)$ (`exists_kappa2_lyapMatLambda_posDef`), moving-domain Poincaré and Agmon inequalities (`poincare_Icc_zero_right`, `boundary_sq_le_mul_integral_sq`), Lyapunov functional derivative bound $\dot{W}(t) \le -b W(t)$ (`ClosedLoopStefanSol.lyapFuncW_hasDerivAt_le`), and **Theorem 1** (`ClosedLoopStefanSol.exp_stable_H1`) establishing global exponential stability in the moving-domain $H^1 \times \mathbb{R}^2$ measure $\Phi(t)$.
- **Section VI (Third-Order Moving Boundary Dynamics & Proposition 2):** Exponential control barrier function chain (`thirdOrderCbfH1`, `thirdOrderCbfH2`), equivalence with the third-order moving-boundary ODE (`thirdOrderCbfChain_iff_ode3`) and reductions to first- and second-order Stefan conditions, $3 \times 3$ state-space representation (`plantMat3`, `inputVec3`, `gainVec3`), repaired safety gain condition (`IsSafeGainThirdOrder`), **Proposition 2** (`ClosedLoopThirdOrderSol.safety_and_positivity`), and $3 \times 3$ coupling matrix factorization $S = A^\top K K^\top A$ (`thirdOrderLyapMatS_eq_mul`).

### Scope Notes

1. **Classical Solution Existence:** As in the paper, well-posedness and classical regularity of closed-loop solutions are packaged in the solution structures `ClassicalStefanSol`, `ClosedLoopStefanSol`, and `ClosedLoopThirdOrderSol` rather than proved via PDE existence theory; non-vacuity of the classical PDE/ODE formulation is witnessed explicitly by `exists_travelingWave_classicalStefanSol`.
2. **Proposition 2 Gain Bound Repair:** Proposition 2 in Section VI is formalized under the corrected initial positivity condition `IsSafeGainThirdOrder`; a compiling counterexample to the literal bound printed in Eq. (65) is provided in `thirdOrder_literal_assumptions_counterexample` and documented in `## Formalization Notes`.
3. **Numerical Simulations:** Section V consists solely of numerical simulations and is not formalized.

## Module Map

| File | Paper Section | Key Declarations |
| --- | --- | --- |
| `Papers/arxiv_2510_06571.lean` | Root export | Barrel module re-exporting all submodules below |
| `Papers/arxiv_2510_06571/Defs.lean` | Sections II, III, VI | `StefanSecondOrderParams`, `ClassicalStefanSol`, `ClosedLoopStefanSol`, `ThirdOrderStefanParams`, `ClosedLoopThirdOrderSol`, `feedbackHeatFlux`, `thirdOrderFeedbackHeatFlux`, `exists_travelingWave_classicalStefanSol` |
| `Papers/arxiv_2510_06571/MovingDomainCalculus.lean` | Sections II, III, IV | `hasDerivAt_integral_upper_moving`, `derivWithin_nonpos_of_min_right`, `weak_min_principle_moving_domain` |
| `Papers/arxiv_2510_06571/Lemma1.lean` | Section II (`lem1`) | `ClassicalStefanSol.temp_ge_meltingTemp`, `ClassicalStefanSol.interfaceVel_nonneg`, `ClassicalStefanSol.lemma1` |
| `Papers/arxiv_2510_06571/Control.lean` | Section III (`prop:safety`) | `bkstState`, `IsValidSetpointSecondOrder`, `IsSafeGainSecondOrder`, `ClosedLoopStefanSol.safety_and_positivity` |
| `Papers/arxiv_2510_06571/LyapunovAlgebra.lean` | Section IV | `IsStableGainSecondOrder`, `lyapMatP`, `lyapMatP_lyapunov_eq`, `lyapMatP_quadratic_bounds`, `exists_kappa2_lyapMatLambda_posDef` |
| `Papers/arxiv_2510_06571/MovingDomainInequalities.lean` | Section IV | `poincare_Icc_zero_right`, `boundary_sq_le_mul_integral_sq`, `lyapNormPhi`, `lyapFuncV`, `lyapFuncW`, `continuousOn_moving_upper_integral` |
| `Papers/arxiv_2510_06571/Stability.lean` | Section IV (`thm:stability`) | `ClosedLoopStefanSol.lyapFuncW_hasDerivAt_le`, `ClosedLoopStefanSol.exp_stable_H1` |
| `Papers/arxiv_2510_06571/HighOrder.lean` | Section VI (Proposition 2) | `thirdOrderCbfH1`, `thirdOrderCbfH2`, `thirdOrderCbfChain_iff_ode3`, `thirdOrder_literal_assumptions_counterexample`, `IsSafeGainThirdOrder`, `ClosedLoopThirdOrderSol.safety_and_positivity`, `thirdOrderLyapMatS_eq_mul` |
