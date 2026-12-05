module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chongjun Ouyang, Zhaolin Wang, Yuanwei Liu,
   and Zhiguo Ding, "Capacity Characterization of Pinching-Antenna Systems", arXiv:2506.14298 (v1),
   https://arxiv.org/abs/2506.14298v1. Original paper copyright (c) 2025 the authors, licensed under
   CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md. -/

public import Papers.arxiv_2506_14298.Defs
public import Papers.arxiv_2506_14298.UplinkRateProfile
public import Papers.arxiv_2506_14298.SinglePinchUplink
public import Papers.arxiv_2506_14298.ArrayGainAsymptotics
public import Papers.arxiv_2506_14298.MultiPinchBounds
public import Papers.arxiv_2506_14298.MultiPinchUplink
public import Papers.arxiv_2506_14298.Downlink
public import Papers.arxiv_2506_14298.OptimalAntennaCount

/-!
# Capacity Characterization of Pinching-Antenna Systems (`arXiv:2506.14298v1`)

Umbrella module re-exporting the formalization of Chongjun Ouyang, Zhaolin Wang, Yuanwei Liu, and
Zhiguo Ding, *"Capacity Characterization of Pinching-Antenna Systems"* (`arXiv:2506.14298v1`).
All definitions, lemmas, and theorems reside in `namespace Papers.arxiv_2506_14298` and
are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Scope

This formalization covers the analytical system model, uplink multiple-access channel (MAC)
characterization, asymptotic array-gain scaling, downlink broadcast channel (BC) duality
characterization, and finite optimal antenna-count properties in Sections II–IV and Appendices A–D
of `arXiv:2506.14298v1`:

1. `Papers.arxiv_2506_14298.Defs`: 3D waveguide and user geometry, free-space LoS and
   in-waveguide phase-shifted effective channels, feasible pinching beamformer sets $\mathcal{P}$
   and $\mathcal{P}_{\mathrm{spacing}}$, SIC decoding orders, fixed-antenna vs. PASS uplink
   capacity regions, and rate-profile feasibility predicates.
2. `Papers.arxiv_2506_14298.UplinkRateProfile` (re-exporting
   `Papers.arxiv_2506_14298.OMAPrimitives`): Pareto optimality and maximum-power sufficiency,
   rate-profile optimization and capacity-region equivalence, counterexamples showing Lemma 1 does
   not preserve per-$(\bm{\pi}, \alpha)$ optimality in Problem (15) to Problem (16), and FDMA/TDMA
   primitives.
3. `Papers.arxiv_2506_14298.SinglePinchUplink` (re-exporting
   `Papers.arxiv_2506_14298.SinglePinchCapacity`): single-pinch deployment interval reduction to
   $[x_1, x_2]$ for both capacity and FDMA regions, closed-form optimal pinching antenna placement
   for the capacity region and FDMA (with 3-branch characterization and interior crossing
   uniqueness), closed-form TDMA rate region, Appendix C Eq. (64) endpoint hull inclusion, and the
   nesting chain $\mathcal{R}_{\mathrm{S},\mathrm{T}}^{\mathrm{U}} \subseteq
   \mathcal{R}_{\mathrm{S},\mathrm{F}}^{\mathrm{U}} \subseteq
   \mathcal{C}_{\mathrm{S}}^{\mathrm{U}}$.
4. `Papers.arxiv_2506_14298.ArrayGainAsymptotics`: coherent-combining array-gain upper bound
   $A_k^{\triangleleft}$ (with compactness attainment and Eq. (49a) LoS-phase counterexample),
   $\mathcal{O}((\ln N)^2 / N)$ asymptotic scaling law, optimal antenna count for
   $A_k^{\triangleleft}$, and collapse of the uplink capacity region to $\{(0, 0)\}$ as
   $N \to \infty$.
5. `Papers.arxiv_2506_14298.MultiPinchBounds` (re-exporting
   `Papers.arxiv_2506_14298.MultiPinchInnerBound`): element-wise alternating optimization and
   uniform 1D grid-search sweeps (`algo1Sweep`, `algo1GridSweep`) with monotone convergence and
   finite-step stabilization for $\mathcal{C}_{\mathrm{M},\mathrm{IB}}^{\mathrm{U}}$ (Algorithm 1),
   Cauchy–Schwarz relaxation outer bound $\mathcal{C}_{\mathrm{M},\mathrm{OB}}^{\mathrm{U}}$ via
   the quintic stationary polynomial, and the bundled capacity sandwich.
6. `Papers.arxiv_2506_14298.MultiPinchUplink`: multiple-pinch TDMA/FDMA rate regions, agreement
   with single-pinch regions at $N = 1$, multiple-pinch FDMA rate-profile Problem (47) and exact
   characterization, inclusion chain
   $\mathcal{R}_{\mathrm{M},\mathrm{T}}^{\mathrm{U}} \subseteq
   \mathcal{R}_{\mathrm{M},\mathrm{F}}^{\mathrm{U}} \subseteq
   \mathcal{C}_{\mathrm{M}}^{\mathrm{U}} \subseteq
   \mathcal{C}_{\mathrm{M},\mathrm{OB}}^{\mathrm{U}}$, Table I FDMA sandwich, and $N \to \infty$
   collapse of OMA rate regions.
7. `Papers.arxiv_2506_14298.Downlink`: uplink–downlink duality
   $\mathcal{C}^{\mathrm{D}} = \mathrm{Conv}(\bigcup_{P_1 + P_2 = P} \mathcal{C}^{\mathrm{U}})$,
   single- and multiple-pinch downlink capacity bounds, TDMA/FDMA regions, inclusion chains, and
   $N \to \infty$ collapse.
8. `Papers.arxiv_2506_14298.OptimalAntennaCount`: non-monotonicity of uplink and downlink
   capacity/FDMA/TDMA rate regions in $N \ge 1$ and existence of an optimal finite antenna count
   $N^\star \ge 1$ maximizing system sum-rate and per-user rates (Remark 6).

Numerical simulation experiments and plots in Section V are outside the scope of this analytical
formalization (the benchmark waveguide parameters are instantiated in `benchConfig` and
`asymBenchConfig`).

## Main declarations

- System model & capacity regions (`Defs`): `WaveguideConfig`, `effectiveChannel`,
  `fixedChannel`, `IsFeasibleBeamformer`, `IsSpacingFeasible`, `DecodingOrder`,
  `fixedCapacityRegion`, `uplinkSpecificCapacityRegion`, `uplinkCapacityRegion`,
  `uplinkSpecificCapacityRegion_eq_convexHull_cornerBox`,
  `fixedCapacityRegion_subset_uplinkCapacityRegion_single`.
- Rate-profile, power optimality & OMA primitives (`UplinkRateProfile`, `OMAPrimitives`):
  `IsParetoOptimal`, `iUnion_power_uplinkCapacityRegion_eq`,
  `isParetoOptimal_uplinkCapacityRegion_of_mem_power_union`, `IsRateProfileOptimal`,
  `IsSimplifiedRateProfileOptimal`, `exists_isSimplifiedRateProfileOptimal`,
  `uplinkCapacityRegion_eq_convexHull_rateProfile`, `rateProfile_eq15_to_eq16_counterexample`,
  `rateProfile_eq15_to_eq16_counterexample_interior`, `specificFDMARegion`,
  `convex_specificFDMARegion`, `specificFDMARegion_subset_uplinkSpecificCapacityRegion`,
  `tdmaRegionOfEndpointRates`, `tdmaRegionOfEndpointRates_subset_convexHull_fdma`.
- Single-pinch uplink (`SinglePinchUplink`, `SinglePinchCapacity`): `singlePinchBeamformer`,
  `uplinkCapacityRegion_single_eq_convexHull_userIcc`, `singlePinchOptPos`,
  `isSinglePinchRateProfileOptimal_singlePinchOptPos`,
  `uplinkCapacityRegion_single_eq_convexHull_closedForm`, `singlePinchTDMARegion`,
  `singlePinchFDMARegion`, `singlePinchFDMARegion_eq_convexHull_Icc`, `singlePinchFDMAOptPos`,
  `isSinglePinchFDMARateProfileOptimal_singlePinchFDMAOptPos`,
  `singlePinchTDMARegion_subset_convexHull_fdma_endpoints`,
  `singlePinchTDMARegion_subset_singlePinchFDMARegion`, `singlePinch_region_inclusion_chain`.
- Asymptotic scaling (`ArrayGainAsymptotics`): `arrayGainObjective`, `arrayGainUpperBound`,
  `spacingArrayGainUpperBound`, `eq49a_missing_los_phase_counterexample`,
  `exists_isFeasibleBeamformer_arrayGainObjective_eq_arrayGainUpperBound`,
  `isBigO_spacingArrayGainUpperBound_log_sq_div`, `isBigO_arrayGainUpperBound_log_sq_div`,
  `tendsto_arrayGainUpperBound_zero`, `tendsto_normSq_effectiveChannel_zero`,
  `tendsto_perUserRate_zero`, `tendsto_sumRateBound_zero`, `IsExpandingWaveguideSeq`,
  `expandingWaveguideSeq`, `exists_feasibleBeamformer_normSq_effectiveChannel_pos`,
  `spacingUplinkCapacityRegion`, `tendsto_zero_of_mem_spacingUplinkCapacityRegion`,
  `tendsto_zero_of_mem_uplinkCapacityRegion`,
  `exists_optimal_antenna_count_spacingArrayGainUpperBound`,
  `exists_optimal_antenna_count_arrayGainUpperBound`.
- Multiple-pinch bounds (`MultiPinchBounds`, `MultiPinchInnerBound`): `elemSubproblemOptPos`,
  `elemGridSearchPos`, `algo1Sweep`, `algo1GridSweep`,
  `exists_tendsto_rateProfileMaxMinObj_algo1_iterate`, `exists_stabilize_algo1Grid_iterate`,
  `uplinkInnerBoundOfBeamformers`, `uplinkInnerBoundOfBeamformers_subset_uplinkCapacityRegion`,
  `uplinkInnerBound_single_eq_uplinkCapacityRegion`, `maxGainBeamformer`, `quinticStationaryPoly`,
  `deriv_sumRateRelaxObj_eq_zero_iff`, `quintic_eq43_misprint_counterexample`,
  `outerBoundSumRate`, `uplinkOuterBound`, `uplinkCapacityRegion_subset_uplinkOuterBound`,
  `uplinkInnerBound_subset_capacity_subset_outerBound`.
- Multiple-pinch OMA & inclusion chain (`MultiPinchUplink`): `multiPinchTDMARegion`,
  `singlePinchTDMARegion_eq_multiPinchTDMARegion`, `tdma_line524_misprint_counterexample`,
  `multiPinchFDMARegion`, `singlePinchFDMARegion_eq_multiPinchFDMARegion`,
  `IsMultiPinchFDMARateProfileFeasible`, `IsMultiPinchFDMARateProfileOptimal`,
  `exists_isMultiPinchFDMARateProfileOptimal`, `multiPinchFDMARegion_eq_innerBound_of_optimal`,
  `spacingMultiPinchFDMARegion`, `multiPinch_region_inclusion_chain`,
  `multiPinchFDMAInnerBound_subset_fdma_subset_outerBound`,
  `tendsto_zero_of_mem_spacingMultiPinchFDMARegion`, `tendsto_zero_of_mem_multiPinchFDMARegion`,
  `tendsto_zero_of_mem_multiPinchTDMARegion`.
- Downlink duality & characterization (`Downlink`): `downlinkPowerUnion`,
  `fixedDownlinkCapacityRegion`, `downlinkSpecificCapacityRegion`, `downlinkCapacityRegion`,
  `downlinkCapacityRegion_eq_convexHull_powerUnion`, `singlePinchDownlinkCapacityRegion`,
  `singlePinchDownlinkCapacityRegion_eq_closedForm`, `singlePinchDownlinkTDMARegion`,
  `singlePinchDownlinkFDMARegion`, `singlePinchDownlinkFDMARegion_eq_closedForm`,
  `singlePinchDownlink_region_inclusion_chain`,
  `singlePinchDownlinkTDMARegion_eq_multiPinchDownlinkTDMARegion`,
  `singlePinchDownlinkFDMARegion_eq_multiPinchDownlinkFDMARegion`,
  `multiPinchDownlinkCapacityRegion`, `multiPinchDownlinkInnerBoundOfBeamformers`,
  `multiPinchDownlinkOuterBound`, `multiPinchDownlinkTDMARegion`,
  `multiPinchDownlinkFDMARegion`, `multiPinchDownlink_region_inclusion_chain`,
  `spacingDownlinkCapacityRegion`, `spacingMultiPinchDownlinkFDMARegion`,
  `tendsto_zero_of_mem_spacingDownlinkCapacityRegion`,
  `tendsto_zero_of_mem_spacingMultiPinchDownlinkFDMARegion`,
  `tendsto_zero_of_mem_downlinkCapacityRegion`,
  `tendsto_zero_of_mem_multiPinchDownlinkFDMARegion`,
  `tendsto_zero_of_mem_multiPinchDownlinkTDMARegion`,
  `asymptotic_benchConfig_nonvacuous`.
- Optimal antenna count (`OptimalAntennaCount`): `maxAchievableSumRate`, `maxAchievableUserRate`,
  `not_monotoneOn_uplinkCapacityRegion`, `not_monotoneOn_downlinkCapacityRegion`,
  `exists_optimal_antenna_count_uplink_sumRate`, `exists_optimal_antenna_count_downlink_sumRate`,
  `exists_optimal_antenna_count_uplink_userRate`, `exists_optimal_antenna_count_downlink_userRate`,
  `remark6_benchConfig_nonvacuous`.

## Source correspondence

In `Manuscript.tex` (`arXiv:2506.14298v1`):
- Section II: `Defs`.
- Section III-A: `Defs`.
- Section III-B: `Defs`, `UplinkRateProfile`.
- Section III-C & Appendices A–C:
  `SinglePinchCapacity`, `SinglePinchUplink`, `OMAPrimitives`.
- Section III-D-1:
  `MultiPinchInnerBound`, `MultiPinchBounds`.
- Section III-D-2–4: `MultiPinchUplink`, `OMAPrimitives`.
- Section III-D-4 & Appendix D: `ArrayGainAsymptotics`,
  `MultiPinchUplink`.
- Section IV & Remark 6: `Downlink`, `OptimalAntennaCount`.

## Formalization notes

Four minor discrepancies in compiled `Manuscript.tex` (`arXiv:2506.14298v1`) are documented in
`Papers/arxiv_2506_14298/README.md` under `## Formalization Notes` with compiling counterexamples
and repaired/verified statements:
- Section III-B (`Manuscript.tex:246–250`, Lemma 1 → Eq. (16)): fixing $p_k = P_k$ in Problem (15)
  at a fixed $(\bm{\pi}, \alpha)$ can strictly decrease the optimal sum rate
  (`rateProfile_eq15_to_eq16_counterexample`, `rateProfile_eq15_to_eq16_counterexample_interior`),
  though the convex hull over all $(\bm{\pi}, \alpha)$ still recovers $\mathcal{C}^{\mathrm{U}}$
  (`uplinkCapacityRegion_eq_convexHull_rateProfile`).
- Section III-D-1 (`Manuscript.tex:478–483`, Eq. (43)): repeated second-user denominator
  $(d_2^2 + (x - x_2)^2)^2$ in the cleared-denominator stationary equation for
  $\mathrm{d}f_\diamond(x)/\mathrm{d}x = 0$ (`quintic_eq43_misprint_counterexample`,
  `deriv_sumRateRelaxObj_eq_zero_iff` in `MultiPinchBounds`).
- Section III-D-2 (`Manuscript.tex:524`, following Eq. (46)): omitted `1 + ` inside
  $\log_2(\cdot)$ in the parenthetical recall of $r_k^{\mathrm{U}}(\mathbf{q}_k^\diamond)$ from
  Eq. (12a) (`tdma_line524_misprint_counterexample`, `multiPinchTDMARegion` in `MultiPinchUplink`).
- Section III-D-4 (`Manuscript.tex:546–550`, Eq. (49a)): omitted free-space LoS propagation phase
  $\mathrm{e}^{-\mathrm{j} k_0 \lVert \mathbf{u}_k - \bm{\psi}_n \rVert}$ inside the sum
  (`eq49a_missing_los_phase_counterexample`, `normSq_effectiveChannel_le_arrayGainObjective` in
  `ArrayGainAsymptotics`).
-/

@[expose] public section

namespace Papers.arxiv_2506_14298

end Papers.arxiv_2506_14298
