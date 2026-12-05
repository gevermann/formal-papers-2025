# On the Performance of Uplink Pinching Antenna Systems (PASS) (`arXiv:2502.12365v1`)

## Formalization Notes

Reference source: `Perform_PA_LoS.tex` (`arXiv:2502.12365v1`).
All locations and equation numbers below refer to this compiled source.

1. **SPMU High-SNR Approximation (Corollary 4, Equation `(34)`, Appendix D, Equations `(D.2)`–`(D.11)`)**:
   - **Printed claim**: Equation `(34)` states under $h > D$:
     $$\hat{R}_{i,\mathrm{A1}} \approx \frac{1}{I}\log_2\!\left(1 + \frac{\gamma P_i}{2D^2+h^2}\right) - \frac{\sqrt{4 I D^2 + h^2}}{D \ln 2} \arctan \frac{D}{\sqrt{4 D^2 + h^2}}.$$
   - **Note**: In deriving Equation `(34)` from `(D.1)`–`(D.11)`, the second term omits the time-division factor $\frac{1}{I}$, inserts an unmotivated factor $I$ under the square root $\sqrt{4 I D^2 + h^2}$, and applies an inaccurate evaluation of the inner $x_{ui}$-integral in `(D.2)` (cf. `ergodicRateSPMU_innerIntegral_x`, which evaluates $\int_0^D \log_2((D/2 - x_u)^2 + a)\,dx_u$ exactly). For $I = 2$, $D = 1$, $h = 10$, $\gamma = 1$, $P = 1$ (which satisfies $h > D$), the printed formula is strictly negative, whereas the true SPMU ergodic rate is strictly positive.
   - **Lean verification and repair**: `ergodicRateSPMUPrintedApprox_neg_counterexample` proves `ergodicRateSPMUPrintedApprox 2 1 1 1 10 < 0 ∧ 0 < ergodicRateSPMU 2 1 1 1 10`, and `corollary_ergodicRateSPMU_highSNR_exact` proves the exact high-SNR limit `ergodicRateSPMU I gamma P D h - ergodicRateSPMUHighSNRExact I gamma P D h → 0` as `P → ∞`. (Note also that Equation `(33)` in Theorem 3 writes outer integration limits $\int_{-D/2}^{D/2}$ around $(D/2 - x_{ui})^2$ whereas floor coordinates satisfy $x_{ui} \in [0, D]$; `integral_centered_sq_eq_floor` establishes equality between the centered and floor integrals.)

2. **Two-User Equal-$y$ Optimal PA Position (Corollary 5, Equation `(37)`)**:
   - **Printed claim**: Equation `(37)` states without side condition that when $y_{u1} = y_{u2}$, the optimal PA position is the midpoint $x = \frac{x_{u1} + x_{u2}}{2}$.
   - **Note**: Substituting $x = \frac{x_{u1} + x_{u2}}{2}$ into the first-order condition `(36)` (Theorem 4) makes the derivative of the high-SNR sum-rate objective `twoUserHighSNRSumRate` vanish (`corollary_twoUserOptPosition_equalY_crit`), but for $y^2 + h^2 < \left(\frac{x_{u2} - x_{u1}}{2}\right)^2$ the midpoint is a strict local minimum and placing the PA at $m + \sqrt{\left(\frac{x_{u2} - x_{u1}}{2}\right)^2 - y^2 - h^2}$ achieves a strictly larger sum rate (double-well Cassini-oval regime).
   - **Lean verification and repair**: `corollary_twoUserOptPosition_equalY_iff` proves for every `h > 0` that the midpoint globally maximizes `twoUserHighSNRSumRate` if and only if `((x2 - x1) / 2) ^ 2 ≤ y ^ 2 + h ^ 2` (equivalently $|x_{u2} - x_{u1}| \le 2\sqrt{y^2 + h^2}$), and constructs the strictly better position `m + Real.sqrt (d ^ 2 - (y ^ 2 + h ^ 2))` when this condition fails.

3. **Typographical Label Swap in Proposition 7 (Section III-C, SPSU vs. SPMU Comparison)**:
   - **Printed text**: Proposition 7 states that the ergodic sum rate of the "SPSU scenario is strictly greater than that of the SPSU scenario", while the preceding sentence, Remark 6, and Appendix E make clear the intended comparison is SPSU vs. SPMU.
   - **Lean formalization**: `proposition_spsu_gt_spmu_rate` and `proposition_spsu_gt_spmu_sumRate` prove the intended strict dominance of SPSU over SPMU unconditionally for all `I ≥ 1` and `γ, P, D, h > 0`.

## Source & Attribution

- **Title**: *On the Performance of Uplink Pinching Antenna Systems (PASS)*
- **Author(s)**: Tianwei Hou, Yuanwei Liu, Arumugam Nallanathan
- **Copyright**: Copyright © 2025 Tianwei Hou, Yuanwei Liu, Arumugam Nallanathan (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2502.12365 (`arXiv:2502.12365v1`); arXiv cs.IT (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

This repository formalizes the analytical definitions, lemmas, propositions, theorems, and corollaries of Sections II and III (with Appendices A–F) of Tianwei Hou, Yuanwei Liu, and Arumugam Nallanathan, *"On the Performance of Uplink Pinching Antenna Systems (PASS)"* (`arXiv:2502.12365v1`), entirely under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`).

- Monte Carlo numerical plots and bandwidth-noise figure parameters from Section IV (`Numerical Results`) are simulation illustrations and are outside the formalized theorem scope.
- Compiled source discrepancies in `arXiv:2502.12365v1`—specifically the negative printed SPMU approximation in Corollary 4 (`eq. (34)`) and the missing side condition `((x_{u2} - x_{u1})/2)^2 ≤ y^2 + h^2` for global optimality of the midpoint in Corollary 5 (`eq. (37)`)—are proved with counterexamples and exact adjusted formulations in `## Formalization Notes` and [`SPMU.lean`](Papers/arxiv_2502_12365/SPMU.lean).

## Module Map

| Module | Source Coverage | Main Declarations |
|:--- |:--- |:--- |
| [`SystemModel.lean`](Papers/arxiv_2502_12365/SystemModel.lean) | Section II, eqs. (1)–(5), (16) | `apPoint`, `userPoint`, `paPoint`, `dist_userPoint_paPoint`, `losChannelGain`, `smallScalePhase`, `passChannel`, `channelGainConst`, `floorCoordMeasure`, `floorAreaMeasure` |
| [`MPSU.lean`](Papers/arxiv_2502_12365/MPSU.lean) | Section III-A, Appendices A–B (Lemma 1, Props. 1–4, Lemma 2, Theorem 1, Corollary 1) | `isCoPhased`, `optimizedPALocation`, `lemma_optimizedPALocation`, `prop_nonUniformDistribution_deriv_strictAnti`, `prop_nonUniformDistribution_spacing_strictAnti`, `prop_asymmetricDistribution`, `prop_farFieldLocation_tendsto`, `lemma_fzEffectiveChannelGain`, `integral_logb_two_sq_add`, `theorem_ergodicRateMPSU`, `corollary_ergodicRateMPSU_highSNR`, `proposition_highSNRSlope_MPSU` |
| [`SPSU.lean`](Papers/arxiv_2502_12365/SPSU.lean) | Section III-B, Appendix C (Theorem 2, Corollaries 2–3, Props. 5–6) | `instRateSPSU`, `ergodicRateSPSU`, `theorem_ergodicRateSPSU`, `corollary_ergodicRateSPSU_series`, `corollary_ergodicRateSPSU_highSNR`, `strictMono_sqrt_mul_arctan_div`, `proposition_mpsu_gt_spsu_sumRate`, `proposition_mpsu_gt_spsu_multiUserSumRate`, `proposition_highSNRSlope_SPSU` |
| [`SPMU.lean`](Papers/arxiv_2502_12365/SPMU.lean) | Section III-C, Appendices D–F (Theorem 3, Corollary 4, Props. 7–8, Theorem 4, Corollary 5) | `instRateSPMU`, `ergodicRateSPMU`, `theorem_ergodicRateSPMU`, `ergodicRateSPMU_innerIntegral_x`, `corollary_ergodicRateSPMU_highSNR_exact`, `ergodicRateSPMUPrintedApprox_neg_counterexample`, `proposition_spsu_gt_spmu_rate`, `proposition_highSNRSlope_SPMU`, `theorem_twoUserOptPosition`, `corollary_twoUserOptPosition_equalY_crit`, `corollary_twoUserOptPosition_equalY_iff` |
| [`../arxiv_2502_12365.lean`](Papers/arxiv_2502_12365/) | Root export | Imports `SystemModel`, `MPSU`, `SPSU`, `SPMU` |
