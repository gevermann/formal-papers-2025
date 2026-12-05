# Holographic Metasurface-Based Beamforming for Multi-Altitude LEO Satellite Networks (`arXiv:2501.04164v1`)

Lean 4 formalization of the mathematical model, stochastic-geometry distance distributions, and
hybrid holographic/digital minimum mean square error (MMSE) beamforming analysis from
`arXiv:2501.04164v1`, proved completely under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).

## Formalization Notes

The notes below record mathematical discrepancies identified in the compiled LaTeX source
`TAMS.tex` (`arXiv:2501.04164v1`) during formalization, together with
the amended formulations and compiling Lean 4 counterexample theorems in `Papers/arxiv_2501_04164/`.

1. **Spherical-Cap and Shell Volume Formulas (`System_Model_8_1`–`8_3`, `Eq_Corollary_2`)**
   - **Location**: `TAMS.tex` Section II.C, equations,,, and proof of `Corollary_2`,
     equation.
   - **Note**: Equations and print
     $V_i' = \frac{\pi}{3} H_i (2R_{\mathrm{e}} + H_i)(3R_{\mathrm{e}} + 2H_i)$ with a factor
     $(2R_{\mathrm{e}} + H_i)$ in place of $H_i$, and writes
     $V' = V_1' - V_2'$ before expanding $V_2' - V_1'$ with the same factor. Similarly, prints the dimensionless probability ratio $P'$ in place of the
     total shell volume $V$.
   - **Repair & Verification**: The spherical cap of radius $R_{\mathrm{e}} + H_i$ above the plane
     $z = R_{\mathrm{e}}$ has height $H_i$ and volume
     $V_i' = \frac{\pi}{3} H_i^2 (3R_{\mathrm{e}} + 2H_i)$, giving
     $V' = V_2' - V_1' = \frac{\pi}{3}(H_2^2(3R_{\mathrm{e}}+2H_2) - H_1^2(3R_{\mathrm{e}}+2H_1))$
     and $V = \frac{4\pi}{3}((R_{\mathrm{e}}+H_2)^3 - (R_{\mathrm{e}}+H_1)^3)$, matching the
     expressions used in,, and. Formalized in `NetworkGeometry.sphericalCapVolume`,
     `NetworkGeometry.visibleShellVolume`, and `NetworkGeometry.totalShellVolume`, with disproof
     `Papers.arxiv_2501_04164.NetworkGeometry.source_capVolume_typo_ne` in
     [`SystemModel.lean`](Papers/arxiv_2501_04164/SystemModel.lean).

2. **Overlapping-Regime Distance CDF and PDF (`Theorem_1` `System_Model_10`, `Corollary_1` `System_Model_12`)**
   - **Location**: `TAMS.tex` Section II.C, `Theorem_1` equation and
     `Corollary_1` equation for the regime
     $\sqrt{H_1(2R_{\mathrm{e}}+H_1)} > H_2$.
   - **Note**: On the middle interval $d \in [H_2, \tilde{H}_1)$, equation omits $-\tilde{H}_1^2$ in the quadratic term, writing
     $\frac{\pi \tilde{H}_2^2}{2R_{\mathrm{e}} V'} d^2$ instead of
     $\frac{\pi (\tilde{H}_2^2 - \tilde{H}_1^2)}{2R_{\mathrm{e}} V'} d^2$, which introduces a
     jump discontinuity at $d = H_2$ and $d = \tilde{H}_1$ and propagates into the derivative as $\frac{\pi \tilde{H}_2^2}{R_{\mathrm{e}} V'} d$. (Notably,
     `Theorem_3` equations,,, and restore the factor
     $(\tilde{H}_2^2 - \tilde{H}_1^2)$.)
   - **Repair & Verification**: Subtracting the outer-cap excess volume
     $\operatorname{Vol}(B(\mathbf{u}, d) \cap \{r \ge R_{\mathrm{e}}+H_2, z \ge R_{\mathrm{e}}\})$
     from the inner-cap excess volume on $[H_2, \tilde{H}_1)$ yields the continuous CDF
     `NetworkGeometry.distanceCdf_overlapping` and derivative
     `NetworkGeometry.distanceCdf_hasDerivAt_overlapping`, with disproof
     `Papers.arxiv_2501_04164.NetworkGeometry.source_overlapping_cdf_discontinuous` in
     [`ConstellationDistribution.lean`](Papers/arxiv_2501_04164/ConstellationDistribution.lean).

3. **Lower Support Bound of Conditional Interfering Distance PDF (`Theorem_2`, `System_Model_15`–`16`)**
   - **Location**: `TAMS.tex` Section II.C, `Theorem_2` equations and.
   - **Note**: Both piecewise displays state nonzero density on $d \in [H_1, \tilde{H}_2)$
     rather than $d \in [d_0, \tilde{H}_2)$. Because the serving satellite is the nearest satellite
     at distance $D_0 = d_0$, any interfering satellite in $\Omega'$ satisfies $d \ge d_0$; integrating
     over $[H_1, \tilde{H}_2)$ when $d_0 > H_1$ yields $(1 - F_{D'}(d_0))^{-1} > 1$ instead of $1$.
   - **Repair & Verification**: Restricting the support of `NetworkGeometry.condInterferingDistancePdf`
     to $[d_0, \tilde{H}_2)$ gives unit total integral `integral_condInterferingDistancePdf_eq_one`,
     with disproof `Papers.arxiv_2501_04164.NetworkGeometry.source_unshifted_condPdf_not_normalized`
     in [`ConstellationDistribution.lean`](Papers/arxiv_2501_04164/ConstellationDistribution.lean).

4. **Channel-Gain Norm Expansion and Per-Chain Phase Factor (`Beamforming_Design_10`, `Beamforming_Design_13`)**
   - **Location**: `TAMS.tex` Section III.A, equations and.
   - **Note**: The second line of prints
     $\sum_{m=1}^M \sum_{n=1}^N |q_n^{(m)} \beta_n^{(m)} f'^{(0,m)}_n|^2$ (sum of elementwise
     squared moduli) instead of $\sum_{m=1}^M |\sum_{n=1}^N q_n^{(m)} \beta_n^{(m)} f'^{(0,m)}_n|^2$
     (which is immediately used in `\label{Beamforming_Design_11}`). In addition, omits the per-RF-chain unit-modulus phase factor
     $\mathrm{i}\,\mathrm{e}^{\mathrm{i}\angle(\sum_{n=1}^N q_n^{(m)} f'^{(0,m)}_n)}$ from the
     components of $\mathbf{h}^{(0)}$, which leaves $|h_m^{(0)}|$ and $\|\mathbf{h}^{(0)}\|^2$
     unchanged.
   - **Repair & Verification**: Formalized in `basebandChannel_normSq_eq`,
     `basebandChannel_optimal_apply`, and `norm_basebandChannel_optimal_eq_aligned`, with disproofs
     `Papers.arxiv_2501_04164.source_beamforming10_typo_ne` and
     `Papers.arxiv_2501_04164.source_beamforming13_phase_ne` in
     [`HolographicBeamforming.lean`](Papers/arxiv_2501_04164/HolographicBeamforming.lean).

5. **Normalization and Boundary Terms of Path-Loss Expectation $\mathcal{L}(d_0)$ (`Theorem_3`, `Beamforming_Design_20`–`27`)**
   - **Location**: `TAMS.tex` Section III.B.2, `Theorem_3` equations
     through.
   - **Note**: Equations–
     list only the unnormalized indefinite antiderivatives of $d^{-\alpha}(V' f_{D'}(d))$ evaluated at
     $d_0$, omitting the minus sign from the lower limit of integration, the upper-limit and
     subinterval-breakpoint terms across $[d_0, \tilde{H}_2)$, and the normalization factor
     $1 / (V'(1 - F_{D'}(d_0)))$ (and omits $d_0^2$ in
     $-\frac{\pi}{2R_{\mathrm{e}}} d_0^2$). Evaluating only the lower-limit primitive without the
     minus sign can produce strictly negative values (for example $-2\pi / d_0 < 0$ for $\alpha = 4$
     on $[\tilde{H}_1, H_2)$), whereas $\mathcal{L}(d_0) = \mathbb{E}[D_{\mathrm{I}}'^{-\alpha} \mid D_0 = d_0] > 0$.
   - **Repair & Verification**: Each antiderivative identity is verified via `HasDerivAt`
     (`pathLossAntideriv₁_hasDerivAt`–`pathLossAntideriv₄_hasDerivAt`), and the definite conditional
     expectation $\mathcal{L}(d_0) = \int_{d_0}^{\tilde{H}_2} d^{-\alpha} f_{D_{\mathrm{I}}' \mid D_0}(d \mid d_0)\,\mathrm{d}d$
     is evaluated via the Fundamental Theorem of Calculus in `condInterferingPathLoss_eq_closedForm`
     and proved strictly positive in `condInterferingPathLoss_pos`, with disproof
     `Papers.arxiv_2501_04164.NetworkGeometry.source_unnormalized_lowerLimit_neg` in
     [`InterferenceCovariance.lean`](Papers/arxiv_2501_04164/InterferenceCovariance.lean).

## Source & Attribution

- **Title**: *Holographic Metasurface-Based Beamforming for Multi-Altitude LEO Satellite Networks*
- **Author(s)**: Qingchao Li, Mohammed El-Hajjar, Kaijun Cao, Chao Xu, Harald Haas, Lajos Hanzo
- **Copyright**: Copyright © 2025 Qingchao Li, Mohammed El-Hajjar, Kaijun Cao, Chao Xu, Harald Haas, Lajos Hanzo (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2501.04164 (`arXiv:2501.04164v1`); arXiv cs.IT (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Mathematical Coverage

All analytical results in `TAMS.tex` (`arXiv:2501.04164v1`) are
formalized in Lean 4 under standard Lean axioms:

- **Section II (`System_Model`, equations `System_Model_1`–`8_3`)**: Multi-altitude spherical shell
  $\Omega$ and visible shell $\Omega'$ above the terrestrial user's horizon plane, spherical-cap and
  shell volumes, distance bounds $[H_1, \tilde{H}_2]$, Lorentzian-constrained holographic element
  weights $\beta_n^{(m)}(\phi) = (\mathrm{i} + \mathrm{e}^{\mathrm{i}\phi})/2$, waveguide phase
  responses $q_n^{(m)}$, large-scale path attenuation $\varrho_l$, Shadowed-Rician channel
  power-gain CDF series, and Z-parameter mutual impedance and coupling matrices $\mathbf{Z}, \mathbf{C}$.
- **Section II.C & Appendices A–B (`Theorem_1`, `Corollary_1`–`3`, `Theorem_2`)**:
  - `Theorem_1` (`System_Model_9`–`10`, `Appendix_A`): Exact piecewise cumulative distribution
    function $F_{D'}(d) = V_{B \cap \Omega'}(d) / V'$ derived via 1D cross-sectional area
    integration in both the non-overlapping ($\tilde{H}_1 \le H_2$) and overlapping ($H_2 < \tilde{H}_1$)
    altitude regimes, together with continuity, monotonicity, and endpoint values $0$ and $1$.
  - `Corollary_1` (`System_Model_11`–`12`): Piecewise probability density function $f_{D'}(d)$ as
    the exact derivative of $F_{D'}(d)$ on each open subinterval and normalization
    $\int_{H_1}^{\tilde{H}_2} f_{D'}(d)\,\mathrm{d}d = 1$.
  - `Corollary_2` (`System_Model_13`–`13_1`): Single-satellite visibility probability $P' = V'/V$
    and serving-satellite visibility probability $P_{\mathrm{S}} = 1 - (1 - P')^{|\mathcal{A}|}$.
  - `Corollary_3` (`System_Model_14`): Interfering-satellite visibility probability $P_{\mathrm{I}}$
    conditioned on the serving satellite distance $D_0 = d_0$.
  - `Theorem_2` (`System_Model_15`–`16`, `Appendix_B`): Conditional interfering distance PDF
    $f_{D_{\mathrm{I}}' \mid D_0}(d \mid d_0) = f_{D'}(d) / (1 - F_{D'}(d_0))$ on $[d_0, \tilde{H}_2)$
    and total integral $1$.
- **Section III.A (`Beamforming_Design_1`–`14`, `19_1`)**: Block-diagonal waveguide and analog
  beamforming matrices $\mathbf{Q}, \mathbf{A} = \mathbf{Q}\mathbf{B}$, baseband channel
  $\mathbf{h}^{(l)} = \mathbf{A}\mathbf{F}'^{(l)}$, received signal decomposition, SINR $\gamma_0$,
  throughput $R$, triangle-inequality upper bound for $\mathcal{P}2$/$\mathcal{P}3$, and closed-form
  optimal phase assignment $\phi_n^{(m)*}$ (`Beamforming_Design_12`).
- **Section III.B–C (`Beamforming_Design_15`–`18`, `28`, `Table_calculation_complexity`)**:
  Full-CSI and statistical-CSI MMSE combining vectors $\mathbf{v}_{\mathrm{f}}, \mathbf{v}_{\mathrm{s}}$,
  Sherman–Morrison rank-one inversion, exact SINR and throughput identities, Cauchy–Schwarz SINR
  optimality of $\mathbf{v}_{\mathrm{f}}$, and multiplication/division complexity counts.
- **Section III.B.2 & Appendix C (`Theorem_3`, `Beamforming_Design_19`–`27`)**: Uniform-phase
  second-moment identity $\mathbb{E}[\mathbf{B}\mathbf{M}\mathbf{B}^{\mathsf{H}}] = \frac{1}{4}(\mathbf{M} + \mathbf{M} \odot \mathbf{I}_{MN})$,
  closed-form antiderivative calculus and normalized conditional path-loss expectation
  $\mathcal{L}(d_0)$ across all four exponent regimes ($\alpha = 2, 3, 4$, and $\alpha \notin \{2,3,4\}$)
  and both altitude regimes, Hermitian positive semi-definiteness of $\mathbf{R}_{\mathrm{I}}'$, and
  joint parameter non-vacuity verification on Table I.
- **Scope boundary & statement repairs**: Numerical Monte Carlo simulation plots in Section IV
  (`Simu_figure_1`–`12`) are empirical evaluations and are not formalized. Several typographical and
  normalization discrepancies in the compiled source formulas are amended in the main theorem
  statements and documented with compiling counterexamples in `## Formalization Notes`.

## Module Map

- [`Papers/arxiv_2501_04164.lean`](Papers/arxiv_2501_04164/): Umbrella import module for all paper files.
- [`Papers/arxiv_2501_04164/SystemModel.lean`](Papers/arxiv_2501_04164/SystemModel.lean): Geometric shell parameters, volumes,
  Lorentzian weights, waveguide responses, Shadowed-Rician CDF, and Z-parameter mutual coupling.
- [`Papers/arxiv_2501_04164/ConstellationDistribution.lean`](Papers/arxiv_2501_04164/ConstellationDistribution.lean):
  Cross-sectional volume integration, `Theorem_1`, `Corollary_1`–`3`, and `Theorem_2`.
- [`Papers/arxiv_2501_04164/HolographicBeamforming.lean`](Papers/arxiv_2501_04164/HolographicBeamforming.lean):
  Block-diagonal analog matrices, baseband channel model, and closed-form optimal holographic phases.
- [`Papers/arxiv_2501_04164/DigitalBeamforming.lean`](Papers/arxiv_2501_04164/DigitalBeamforming.lean):
  Sherman–Morrison inversion, full-CSI and statistical-CSI MMSE combiners, SINR optimality, and
  complexity counts.
- [`Papers/arxiv_2501_04164/InterferenceCovariance.lean`](Papers/arxiv_2501_04164/InterferenceCovariance.lean):
  Uniform-phase expectation, path-loss antiderivative calculus, and `Theorem_3`.
- `## Formalization Notes`: Detailed record of source statement discrepancies
  and compiling Lean counterexamples.
