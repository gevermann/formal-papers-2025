# Quasi-integrability from $\mathcal{PT}$-symmetry (`arXiv:2510.05065v1`)

Lean 4 (`v4.36.0`) formalization of the mathematical definitions, intermediate lemmas, charge-variation identities, asymptotic conservation theorems, loop-algebra Abelianization properties, and soliton $\mathcal{PT}$-symmetry results in Kumar Abhinav, Partha Guha, and Indranil Mukherjee, *"Quasi-integrability from $\mathcal{PT}$-symmetry"* (`arXiv:2510.05065v1`), proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

### Statement Discrepancies & Repairs

All five items below refer to compiled equations in `MS_arxiv_Final.tex` (`arXiv:2510.05065v1`). Each discrepancy is amended in Lean 4 and witnessed by a compiling counterexample under all standing hypotheses of the paper.

1. **Relative temporal sign between the KdV Lax pair (`Eq6a`, line 147) and the KdV equation (`E25`, line 139)**:
   - **Source statement**: `E25` writes $u_t = u u_x + u_{xxx}$, while `Eq6a` defines $A = \sigma_+ - \frac{u}{6}\sigma_-$ and $B = \frac{1}{6}\big(u_x \sigma_3 - 2u \sigma_+ + (u_{xx} + \frac{u^2}{3})\sigma_-\big)$.
   - **Note**: Direct evaluation of $F_{tx} = A_t - B_x + [A, B]$ yields $-\frac{1}{6}(u_t + u u_x + u_{xxx})\sigma_-$, which gives $u_t + u u_x + u_{xxx} = 0$ rather than $u_t = u u_x + u_{xxx}$.
   - **Formalization & counterexample**: In [`IntegrablePT.lean`](Papers/arxiv_2510_05065/IntegrablePT.lean), `zeroCurvature_kdvLax` and `zeroCurvature_kdvLax_eq_zero_iff` formalize the exact identity for `(kdvLaxA u, kdvLaxB u)`, `zeroCurvature_kdvLax_negB` establishes that reversing $B \mapsto -B$ matches `E25`, and `eq6a_e25_sign_counterexample` exhibits the global $\mathcal{PT}$-even 1-soliton $u(x, t) = 12\,\mathrm{sech}^2(x - 4t)$ satisfying $F_{tx}(A, B) = 0$ everywhere while violating `E25` at $(1, 0)$.

2. **Third Miura–Gardner density expansion (`E53A`, line 187)**:
   - **Source statement**: Starting from $v_0 = u$ in the recursion $v_n = -i v_{n-1,x} - \frac{1}{6}\sum_{m=0}^{n-2} v_{n-2-m} v_m$ (`E45`, line 172) and $\rho^{n+1} = 3(-1)^n v_{2n}$ (`E51`, line 170), `E53A` writes $\rho^3 = \frac{1}{6}u^3 + 4 u_x^2 + u u_{xx} + \mathrm{T.D.}$ (where $\mathrm{T.D.}$ denotes a total spatial derivative).
   - **Note**: Expanding $3 v_4$ from `E45` yields $\frac{1}{6}u^3 + \frac{5}{2}u_x^2 + 3 u u_{xx} + 3 u_{xxxx}$, which differs from $\frac{1}{6}u^3 + 4 u_x^2 + u u_{xx}$ by $-\frac{3}{2}u_x^2 + 2 u u_{xx} + 3 u_{xxxx} = -\frac{7}{2}u_x^2 + \partial_x(2 u u_x + 3 u_{xxx})$ and therefore cannot agree modulo a periodic total derivative.
   - **Formalization & counterexample**: In [`KdVHierarchy.lean`](Papers/arxiv_2510_05065/KdVHierarchy.lean), `kdvRecDensity_two` proves the exact expansion of `kdvRecDensity u 2`, and `e53a_third_density_counterexample` shows that on the smooth $\mathcal{PT}$-even $2\pi$-periodic profile $u(x, t) = \cos x$, the integrals over $[-\pi, \pi]$ evaluate to $-\pi / 2 \neq 3\pi$.

3. **Half-interval Wilson loop identity for $\mathcal{PT}$-odd Lax pairs (`E80`, lines 216–218)**:
   - **Source statement**: For the rectangular loop $\Gamma = \{(-L, -\tau), (L, -\tau), (L, \tau), (-L, \tau)\}$, `E80` rewrites $\oint_\Gamma L_\mu\,dx^\mu$ as
     $$\int_0^L \big[\{A(x, -\tau) + A^{\mathcal{PT}}(x, -\tau)\} - \{A(x, \tau) + A^{\mathcal{PT}}(x, \tau)\}\big]\,dx + \int_0^\tau \big[\{B(L, t) + B^{\mathcal{PT}}(L, t)\} - \{B(-L, t) + B^{\mathcal{PT}}(-L, t)\}\big]\,dt$$
     and concludes that all four braces vanish whenever $(A, B)$ is $\mathcal{PT}$-odd.
   - **Note**: Folding $[-L, L]$ onto $[0, L]$ pairs $A(x, \mp\tau)$ with $A(-x, \mp\tau)$ rather than $A^{\mathcal{PT}}(x, \mp\tau) = \sigma_3 A^*(-x, \pm\tau)\sigma_3$ (and similarly pairs $B(\pm L, t)$ with $B(\pm L, -t)$ rather than $B^{\mathcal{PT}}(\pm L, t)$).
   - **Formalization & counterexample**: In [`QuasiCurvature.lean`](Papers/arxiv_2510_05065/QuasiCurvature.lean), `squareLoopIntegral_eq_half_intervals` proves the exact half-interval decomposition, `squareLoopIntegral_eq_zero_of_even_reflection` proves vanishing under joint space-time reflection evenness, and `exists_ptOdd_squareLoopIntegral_ne_zero` and `exists_kdvLax_ptOdd_squareLoopIntegral_ne_zero` exhibit explicit $\mathcal{PT}$-odd Lax pairs (including the genuine KdV Lax pair on the smooth $\mathcal{PT}$-even Gaussian $u(x, t) = e^{-x^2}$) with nonzero square loop integral.

4. **Third quasi-KdV charge variation (`Eq9` line 3, line 234)**:
   - **Source statement**: For the third charge $Q_d^3 = \int dx\,\big(\frac{u_d^3}{3} - \frac{u_{d,x}^2}{2}\big)$ (`Eq7`, line 162) under $u_{d,t} = u_d u_{d,x} + u_{d,xxx} + \mathcal{Y}$ (`E33`, line 224), `Eq9` line 3 writes $\frac{d}{dt}Q_d^3 = \int dx\,\big(\frac{u_d^2}{2} + u_{d,xx}\big)\mathcal{Y}$.
   - **Note**: Under $u_{d,t} = u_d u_{d,x} + u_{d,xxx} + \mathcal{Y}$, the density $\frac{u_d^3}{3} - \frac{u_{d,x}^2}{2}$ has anomalous multiplier $(u_d^2 + u_{d,xx})\mathcal{Y}$, whereas the true KdV-conserved density $\frac{u_d^3}{3} - u_{d,x}^2$ yields $(u_d^2 + 2 u_{d,xx})\mathcal{Y}$ (and $\frac{u_d^3}{6} - \frac{u_{d,x}^2}{2}$ yields $(\frac{1}{2}u_d^2 + u_{d,xx})\mathcal{Y}$).
   - **Formalization & counterexample**: In [`QuasiKdV.lean`](Papers/arxiv_2510_05065/QuasiKdV.lean), `deriv_t_kdvCharge3_density` and `deriv_t_kdvCharge3_half_density` prove both exact flux-divergence laws, and `eq9_third_charge_half_coeff_counterexample` exhibits a smooth $\mathcal{PT}$-even polynomial field $u(x, t) = t^2(1 - x^2)^2$ with vanishing boundary fluxes at $x = \pm 1$ whose true variational integral $-41984/5005$ differs from $-20992/5005$.

5. **Real/imaginary part and third-charge coefficients in quasi-nonlocal NLS (`E74` line 3 & `E75` lines 2–3, lines 295–302)**:
   - **Source statement**: `E74` line 3 defines $Q_d^3 = \int dx\,\big(q_{d,x}(x,t)q_{d,x}^*(-x,t) - \sigma q_d^2(x,t)q_d^{*2}(-x,t)\big)$, while `E75` lines 2–3 write $\frac{dQ_d^2}{dt} = 4\int dx\,\mathrm{Re}\big(q_{d,x}^*(x,t)\mathcal{Y}(-x,t)\big)$ and $\frac{dQ_d^3}{dt} = 2\int dx\,\mathrm{Re}\big(q_{d,t}^*(-x,t)\mathcal{Y}^*(x,t)\big)$.
   - **Note**: Under `E73` ($i q_{d,t} = q_{d,xx} + \sigma q_d(x,t)q_d^*(-x,t)q_d(x,t) + \mathcal{Y}$), the second charge variation has $\mathrm{Im}\big(q_{d,x}^*(x,t)\mathcal{Y}(-x,t)\big)$ rather than $\mathrm{Re}$, and canceling the cubic-derivative terms in the third charge requires $+\frac{\sigma}{2}q_d^2(x,t)q_d^{*2}(-x,t)$ and prefactor $-2$ in $\frac{dQ_d^3}{dt}$.
   - **Formalization & counterexample**: In [`QuasiNonlocalNLS.lean`](Papers/arxiv_2510_05065/QuasiNonlocalNLS.lean), `integral_Icc_nonlocalNLSAnomaly2` and `deriv_t_nonlocalNLSCharge3_true_density` prove the corrected identities, and `e74_e75_nonlocalNLS_errata_counterexample` witnesses both discrepancies simultaneously on $q(x, t) = e^{x - t}$ ($\sigma = 1$).

## Source & Attribution

- **Title**: *Quasi-integrability from PT-symmetry*
- **Author(s)**: Kumar Abhinav, Partha Guha, Indranil Mukherjee
- **Copyright**: Copyright © 2026 Kumar Abhinav, Partha Guha, Indranil Mukherjee (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2510.05065 (`arXiv:2510.05065v1`); arXiv nlin.SI (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope & Structure

All declarations reside inside `namespace Papers.arxiv_2510_05065` and are built directly on canonical `TauCeti.pauli` (`TauCeti.LinearAlgebra.Matrix.Pauli`), `IsMatrixPseudoHermitianWith` / `kreinSesqForm` ([`IntroConservation.lean`](Papers/arxiv_2510_05065/IntroConservation.lean)), `Matrix (Fin 2) (Fin 2) ℂ`, `NormedSpace.exp`, `deriv`, `iteratedDeriv`, and `intervalIntegral` carriers.

1. **[`Defs.lean`](Papers/arxiv_2510_05065/Defs.lean)** — Core operators and profiles (`Eq3`–`E65`, `NEq1`–`NEq6`):
   - Pauli and ladder matrices (`sigmaX`, `sigmaY`, `sigmaZ`, `sigmaPlus`, `sigmaMinus`), internal and space-time $\mathcal{PT}$ operators (`ptMat`, `ptScalar`, `ptReal`, `ptField`), and $\mathcal{PT}$-parity predicates (`IsPTEvenScalar`, `IsPTOddScalar`, `IsPTEvenReal`, `IsPTOddReal`, `IsPTEvenField`, `IsPTOddField`).
   - Direct and $\mathcal{PT}$-transformed zero-curvature tensors (`zeroCurvature`, `ptZeroCurvature`), KdV Lax pair (`kdvLaxA`, `kdvLaxB`), Miura–Gardner recursion (`kdvRecV`, `kdvRecDensity`), quasi-KdV/NLS/nonlocal-NLS residuals (`quasiKdVResidual`, `quasiNLSResidual`, `quasiNonlocalNLSResidual`), Gutkin recursion (`nlsRecDensity`), soliton profiles (`quasiKdVOneSoliton`, `quasiKdVTwoSoliton`, `nonlocalNLSOneSoliton`, `nonlocalABKdVMultiSoliton`), $\mathfrak{sl}(2)$ loop generators (`loopF`, `loopFPlus`, `loopFMinus`), Abelianization gauge rotation (`abelianizationGen`, `abelianizationGauge`, `gaugeTransformLax`), and rectangular Wilson loop integral (`squareLoopIntegral`).

2. **[`IntroConservation.lean`](Papers/arxiv_2510_05065/IntroConservation.lean)** — Section 1 (`NEq7`, `NEq9`, `NEq10`, `Eq1`, `Eq2`, `NEq11`, `NEq12`):
   - Exact charge conservation from local continuity (`exact_conservation_of_continuity`, `NEq7`).
   - Anomalous charge time-derivative (`hasDerivAt_integral_density_of_anomalous_continuity`, `NEq9`, `Eq2`), space-time integral cancellation for $\mathcal{PT}$-odd integrands (`integral_Icc_ptOdd_eq_zero`, `integral_Icc_ptOddScalar_eq_zero`, `NEq10`), and asymptotic conservation $Q_d(T) = Q_d(-T)$ (`asymptotic_conservation_of_anomalous_continuity`).
   - Potential-anomaly $\mathcal{PT}$-duality $\mathcal{Y} = \partial_x \mathcal{X}$ (`isPTOddScalar_deriv_x_of_ptEven`, `exists_ptEven_potential_of_ptOdd`, `Eq1`).
   - Eigenvalue reality for self-adjoint (`hermitian_eigenvalue_inner_identity`, `IsSelfAdjoint.eigenvalue_im_eq_zero`, `NEq11`) and $\eta$-pseudo-Hermitian (`pseudoHermitian_eigenvalue_inner_identity`, `matrix_pseudoHermitian_eigenvalue_krein_identity`, `NEq12`) operators.

3. **[`IntegrablePT.lean`](Papers/arxiv_2510_05065/IntegrablePT.lean)** — Section 1 (`Eq3`–`Eq6a`, `E25`, `E55`, `E56`):
   - Algebraic properties of `ptMat`, Pauli $\mathcal{PT}$-parities (`E55`, `E56`), space-time derivative commutation, $\mathcal{PT}$-covariance of zero curvature (`Eq3`, `Eq4`), KdV $\mathcal{PT}$-invariance and unbroken-sector selection (`E25`, `Eq5`), and $\mathcal{PT}$-oddness of the KdV Lax pair (`Eq6a`, `Eq6`), together with the sign-convention verification and counterexample `eq6a_e25_sign_counterexample`.

4. **[`KdVHierarchy.lean`](Papers/arxiv_2510_05065/KdVHierarchy.lean)** — Section 1 (`Eq7`, `E45`, `E51`–`E53A`):
   - All-orders smoothness and $\mathcal{PT}$-evenness of the Miura–Gardner iterates $v_n$ and conserved KdV densities $\rho^{n+1} = 3(-1)^n v_{2n}$ (`contDiff_kdvRecV`, `isPTEvenScalar_kdvRecV`, `isPTEvenScalar_kdvRecDensity`, `E45`, `E51`, `E53`).
   - $k$-fold periodic integration by parts (`integral_iteratedDeriv_mul_eq_of_periodic`, `E52`), Euler–Lagrange $\mathcal{PT}$-evenness (`isPTEvenScalar_eulerLagrangeTerm`, `isPTEvenScalar_eulerLagrangeSum`, `E53`), explicit low-order densities (`kdvRecDensity_zero`, `kdvRecDensity_one`, `kdvRecDensity_two`), and periodic integral counterexample `e53a_third_density_counterexample` to `E53A`.

5. **[`QuasiCurvature.lean`](Papers/arxiv_2510_05065/QuasiCurvature.lean)** — Section 2 (`E32`, `Eq8`, `E27A`, `E27B`, `E77`, `E80`, `E33`, `E35`):
   - $\mathcal{PT}$-invariance of the curvature anomaly $\mathcal{Y}^{\mathcal{PT}} M^{\mathcal{PT}} = \mathcal{Y} M$ (`ptField_anomaly_of_ptOdd`, `E32`, `Eq8`).
   - Abelian rectangular Stokes / Green's theorem (`squareLoopIntegral_eq_neg_double_integral_zeroCurvature_of_comm`, `E27A`, `E27B`), exact half-interval square Wilson loop decomposition (`squareLoopIntegral_eq_half_intervals`, `E77`), vanishing under space-time reflection (`squareLoopIntegral_eq_zero_of_even_reflection`), and counterexamples to `E80` (`exists_ptOdd_squareLoopIntegral_ne_zero` and `exists_kdvLax_ptOdd_squareLoopIntegral_ne_zero` for the genuine KdV Lax pair on $u(x, t) = e^{-x^2}$).
   - Quasi-KdV $\mathcal{PT}$-covariance and $\mathcal{PT}$-oddness of $\mathcal{Y}$ and $M$ (`ptScalar_quasiKdVResidual`, `isPTOddScalar_anomaly_of_quasiKdV_ptEven`, `isPTOddField_M_of_anomaly_ptOdd`, `E33`, `E35`).

6. **[`QuasiKdV.lean`](Papers/arxiv_2510_05065/QuasiKdV.lean)** — Subsection 2.1 (`Eq9`, `NEq10`):
   - Exact flux-divergence time variations of the first four quasi-KdV charges (`deriv_t_kdvCharge1_density`, `deriv_t_kdvCharge2_density`, `deriv_t_kdvCharge3_density`, `deriv_t_kdvCharge3_half_density`, `deriv_t_kdvCharge4_density`, `Eq9`), smooth counterexample `eq9_third_charge_half_coeff_counterexample`, $\mathcal{PT}$-oddness of the anomalous integrands (`isPTOddScalar_kdvAnomaly1`–`isPTOddScalar_kdvAnomaly4`), and end-to-end asymptotic charge conservation (`asymptotic_conservation_kdvCharge1`–`asymptotic_conservation_kdvCharge4`, `NEq10`).

7. **[`QuasiKdVSolitons.lean`](Papers/arxiv_2510_05065/QuasiKdVSolitons.lean)** — Subsection 2.1 (`NEq1`, `NEq2`):
   - $\mathcal{PT}$-evenness of the quasi-KdV 1-soliton at $\delta = 0$ and phase-shift obstruction (`isPTEvenReal_quasiKdVOneSoliton`, `not_isPTEvenReal_quasiKdVOneSoliton_of_delta_ne_zero`, `NEq1`).
   - Strict positivity $0 < \tau(x, t)$ guarding $\log \tau$, $\mathcal{PT}$-evenness at $\delta_1 = \delta_2 = \Delta / 2$, and uncentered phase counterexample for the quasi-KdV 2-soliton (`quasiKdVTwoSolitonTau_pos`, `isPTEvenReal_quasiKdVTwoSoliton`, `not_isPTEvenReal_quasiKdVTwoSoliton_of_uncentered`, `exists_not_isPTEvenReal_quasiKdVTwoSoliton`, `NEq2`).

8. **[`QuasiNLS.lean`](Papers/arxiv_2510_05065/QuasiNLS.lean)** — Subsection 2.2 (`E66`, `E68`, `E70`, `NEq10`):
   - $\mathcal{PT}$-covariance of the quasi-NLS equation in both symmetric and antisymmetric phases (`ptScalar_quasiNLSResidual`, `isPTEvenScalar_anomaly_of_quasiNLS_ptEven`, `isPTOddScalar_anomaly_of_quasiNLS_ptOdd`, `E66`).
   - Flux-divergence identities (`deriv_t_nlsCharge1_density`, `deriv_t_nlsCharge2_density`, `deriv_t_nlsCharge3_density`, `E70`), $\mathcal{PT}$-oddness of the anomalous integrands (`isPTOddReal_nlsAnomaly1`–`isPTOddReal_nlsAnomaly3`), and end-to-end asymptotic conservation (`asymptotic_conservation_nlsCharge1`–`asymptotic_conservation_nlsCharge3`, `NEq10`).

9. **[`QuasiNLSHierarchy.lean`](Papers/arxiv_2510_05065/QuasiNLSHierarchy.lean)** — Subsection 2.2 (`E68`, `E029`, `NEq3`):
   - Explicit Gutkin recursion densities at $n = 0, 1, 2$ (`nlsRecDensity_zero_eq`, `nlsRecDensity_one_eq`, `nlsRecDensity_two_eq`, `E68`), all-orders $\mathcal{PT}$-evenness of $i^n \rho_d^n$ and $\mathcal{PT}$-oddness of the Euler–Lagrange variational integrands (`isPTEvenScalar_I_pow_nlsRecDensity`, `isPTOddScalar_nlsVarAnomaly_of_ptEven`, `isPTOddScalar_nlsVarAnomalySum_of_ptEven`, `E029`), and positivity guard and $\mathcal{PT}$-evenness of the quasi-NLS 1-soliton amplitude (`quasiNLSOneSolitonModulus_pos`, `isPTEvenReal_quasiNLSOneSolitonModulus`, `NEq3`).

10. **[`QuasiNonlocalNLS.lean`](Papers/arxiv_2510_05065/QuasiNonlocalNLS.lean)** — Subsection 2.2 (`E73`–`E75`, `NEq4`, `NEq5`):
    - $\mathcal{PT}$-covariance of the quasi-nonlocal NLS equation (`ptScalar_quasiNonlocalNLSResidual`, `isPTEvenScalar_anomaly_of_quasiNonlocalNLS_ptEven`, `E73`), exact time variations of the first three quasi-nonlocal NLS charges (`deriv_t_nonlocalNLSCharge1_density`, `integral_Icc_nonlocalNLSAnomaly1`, `integral_Icc_nonlocalNLSAnomaly2`, `deriv_t_nonlocalNLSCharge3_true_density`, `E74`, `E75`), and counterexample `e74_e75_nonlocalNLS_errata_counterexample`.
    - Lack of definite $\mathcal{PT}$-evenness or $\mathcal{PT}$-oddness for the nonlocal NLS 1-soliton (`nonlocalNLSOneSoliton_not_ptEven`, `nonlocalNLSOneSoliton_not_ptOdd`, `NEq4`) and $\mathcal{PT}$-evenness of the nonlocal AB-KdV multi-soliton (`isPTEvenReal_nonlocalABKdVMultiSoliton`, `NEq5`).

11. **[`Abelianization.lean`](Papers/arxiv_2510_05065/Abelianization.lean)** — Subsection 2.3 (`E57`, `E58`, `63`, `NEq6`, `E60`, `E65`):
    - $\mathfrak{sl}(2)$ loop-algebra commutators (`lieBracket_loopF_loopFPlus`, `lieBracket_loopF_loopFMinus`, `lieBracket_loopFMinus_loopFPlus`, `E57`) and $\mathcal{PT}$-parities (`ptMat_loopF`, `ptMat_loopFPlus`, `ptMat_loopFMinus`, `E58`).
    - $\mathcal{PT}$-evenness of the Abelianization generator $G$ (`isPTEvenField_abelianizationGen`, `NEq6`) and gauge group element $g = \exp(G)$ (`ptMat_exp`, `isPTEvenField_abelianizationGauge`, `isUnit_abelianizationGauge`, `E60`), $\mathcal{PT}$-oddness preservation for gauge-rotated Lax connections (`isPTOddField_gaugeTransformLax`, `isPTOddField_gaugeTransformLax_exp`, `63`), $\mathcal{PT}$-evenness of gauge-conjugated curvature (`isPTEvenField_gaugeConjCurvature`, `E65`), and $\mathcal{PT}$-oddness of the Abelianized charge integrand $f_n^+ \mathcal{X}$ (`isPTOddScalar_abelianizationAnomaly`, `E65`).

12. **[`../arxiv-2510.05065.lean`](Papers/arxiv_2510_05065/)** — root re-export module `Papers.arxiv_2510_05065`.

### Modeling Notes & Formalization Notes

- The non-Abelian area-ordered Stokes relation (`E27B`) is formalized in the commuting (Abelian) rectangular setting via Fubini's theorem and the Fundamental Theorem of Calculus (`squareLoopIntegral_eq_neg_double_integral_zeroCurvature_of_comm`), and the formal infinite negative-grade sum $G = \sum_{n=-1}^{-\infty}(\alpha_n F_-^n + \beta_n F^n)$ in (`63`) is formalized for arbitrary finite truncations `∑ n ∈ Finset.Icc 1 N`.
- Five minor algebraic, sign, and coefficient discrepancies in `MS_arxiv_Final.tex` (`arXiv:2510.05065v1`) are documented with exact repairs and compiling counterexamples in `## Formalization Notes`.
