module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Alexander Hammerl, Ravi Seshadri,
Thomas Kjær Rasmussen, Otto Anker Nielsen, "Improving Travel Time Reliability with Variable
Speed Limits", arXiv:2505.08059 (2025-09-15), https://arxiv.org/abs/2505.08059. Original paper
copyright (c) 2025 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is
implied. See README.md. -/

public import Papers.arxiv_2505_08059.TriangularDelay.Geometry
public import Papers.arxiv_2505_08059.TriangularDelay.Regularity
public import Papers.arxiv_2505_08059.TriangularDelay.Pushforward

/-!
# Triangular Demand Queuing Geometry, Change-of-Variable Density, and Critical Risk Weight

Umbrella module re-exporting the Section 3.5 triangular demand queuing geometry on
$[0, 2] \cup [2, 5]$, exact virtual-queue dissipation and integrated delay identities, monotonicity
and $C^1$ regularity of $T_{\mathrm{avg}}(q_p)$, the pushforward change-of-variable density
theorem, and its connection to the Section 3.2 critical risk weight $\alpha_{\mathrm{crit}}$
(Hammerl, Seshadri, Rasmussen, and Nielsen, `arXiv:2505.08059`), proved under standard Lean axioms.

- `Papers.arxiv_2505_08059.TriangularDelay.Geometry`: queuing geometry definitions, I-880N
  benchmark parameters, arrivals, virtual queue, peak queue location, dissipation slack, and
  integrated delay identities.
- `Papers.arxiv_2505_08059.TriangularDelay.Regularity`: strict monotonicity, global continuity,
  $C^1$ differentiability, and strictly positive derivative of `triAvgTravelTime` on $(C, \infty)$.
- `Papers.arxiv_2505_08059.TriangularDelay.Pushforward`: change-of-variable pushforward density
  theorem and end-to-end connection to `criticalAlpha` threshold optimality.

## Source correspondence

- `elsarticle-template-harv.tex` (`arXiv:2505.08059`, Section 3.5):
  - Line 578 (`q(0,t)`, `A(t)`, `t_0`, `t_1`, `L_2`, `q_p \le 10152`):
    `triQueueAlpha`, `triQueueBeta`, `triQueuePeakExcess`, `triQueueOnset`,
    `triArrivalRate`, `triCumArrivals`, `triMaxQueueLen`, `triQueueAtTwo`,
    `triVirtualQueue`, `triDissipationSlackTrue`, `triDissipationSlackPrinted`,
    `triDissipationSlackTrue_le_three_iff`, `not_triQueue_dissipated_by_five_of_le_10152`.
  - Lines 580–591 (`\mathcal{T}_{\mathrm{queue}}`):
    `triQueueDelayTrue`, `triQueueDelayPrinted`, `triAvgTravelTime`,
    `integral_triVirtualQueue_eq_triQueueDelayTrue`, `triCumArrivals_four_eq`,
    `triCumArrivals_five_eq`, `not_triCumArrivals_four_eq_printed`.
  - Lines 592–600 (`p_{\mathcal{T}_{\mathrm{avg}}}`):
    `pushforwardDensity`, `map_densityProbMeasure_eq_densityProbMeasure`,
    `pushforward_lt_criticalAlpha_optimal`, `pushforward_criticalAlpha_le_optimal`,
    `triAvgTravelTime_pushforward_density_and_criticalAlpha`.

## Formalization Notes

1. **Dissipation slack $s_1 = t_1 - 2$ (line 578 of `arXiv:2505.08059`)**: The printed formula
   $2\sqrt{L_2 / (q_p - b)}$ is strictly smaller than $H/\beta + \sqrt{2 L_2 / \beta}$ for every
   $a < C < q_p$ and $b < q_p$ (`triDissipationSlackPrinted_lt_true`), so the virtual queue remains
   strictly positive at $2 + s_1^{\mathrm{printed}}$ (`triVirtualQueue_dissipationPrinted_pos`)
   instead of vanishing; also $L_2$ is attained at $t_{\mathrm{peak}} = 2 + H/\beta$
   (`triVirtualQueue_peak_eq_triMaxQueueLen`) rather than at $t = 2$
   (`triQueueAtTwo_lt_triMaxQueueLen`).
2. **Dissipation cutoff $q_p \le 10152$ by $t = 5$ (line 578 of `arXiv:2505.08059`)**: On the
   $[0, 2] \cup [2, 5]$ profile with $a = 5571.84$, $b = 4606.96$, $C = 6240$, dissipation by
   $t = 5$ fails for $q_p \ge 7389$, including $q_p = 8000 \le 10152$
   (`triDissipationSlackTrue_le_three_iff`, `not_triQueue_dissipated_by_five_of_le_10152`).
3. **Total queuing delay $\mathcal{T}_{\mathrm{queue}}$ (lines 580–585 of `arXiv:2505.08059`)**:
   Integrating $Q(t)$ over $[t_0, 2 + s_1]$ gives linear coefficient $Q(2) = H^2/(2\alpha)$
   (`integral_triVirtualQueue_eq_triQueueDelayTrue`) rather than $L_2$, so the printed polynomial
   strictly overestimates the integral for every $s_1 > 0$
   (`triQueueDelayTrue_lt_triQueueDelayPrinted`).
4. **Denominator $A(0, 4) = 2 q_p + a + b$ (line 590, `\eqref{eq:avg_tt_s1}` of
   `arXiv:2505.08059`)**: On the $[0, 2] \cup [2, 5]$ profile, $\int_0^4 q(0, t)\,dt =
   \frac{7}{3} q_p + a + \frac{2}{3} b$ (`triCumArrivals_four_eq`) and $\int_0^5 q(0, t)\,dt =
   a + \frac{5}{2} q_p + \frac{3}{2} b$ (`triCumArrivals_five_eq`), whereas $2 q_p + a + b$ is the
   4-hour integral of a $[0, 2] \cup [2, 4]$ triangular profile
   (`integral_triArrivalRateFourHour_four_eq`) and differs from `triCumArrivals ... 4` at
   $a = 5571.84$, $b = 4606.96$, $q_p = 6620$ (`not_triCumArrivals_four_eq_printed`).
-/
