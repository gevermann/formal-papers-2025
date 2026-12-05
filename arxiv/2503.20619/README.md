# Formalization of `arXiv:2503.20619v1` (*Dynamic Power Feed-In Limitations of Photovoltaic Systems in Distribution Grids*)

Lean 4 (`v4.36.0`, `module` system) formalization of Alexander Konrad, Robert Gaugl, Christoph
Maier, and Sonja Wogrin, *Implementing Dynamic Power Feed-In Limitations of Photovoltaic Systems in
Distribution Grids for Generation Expansion Planning* (`arXiv:2503.20619v1`), proved in Lean with
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) and zero `sorry`s or custom
axioms.

## Formalization Notes

The notes below record two mathematical formulation discrepancies identified during the Lean 4
formalization of Alexander Konrad, Robert Gaugl, Christoph Maier, and Sonja Wogrin, *Implementing
Dynamic Power Feed-In Limitations of Photovoltaic Systems in Distribution Grids for Generation
Expansion Planning* (`arXiv:2503.20619v1`, compiled source
`_Implementing_Dynamic_Power_Feed-In_Limitations-um.tex`), together
with compiling Lean 4 counterexamples satisfying all physical standing assumptions of the paper and
sharp repaired characterizations in `Papers/arxiv_2503_20619/MipFormulation.lean`.

---

### 1. Omitted Nodal Generator Summation on the Right-Hand Side of Equation (4)

- **Compiled source location (`arXiv:2503.20619v1`)**: Section 2.2 (Optimization model and
  mathematical formulation), Equation (4), compared with Equations (5)–(6).
- **Note**: Equation (4) is quantified over all time periods and buses
  ($\forall h, i$) and sums available photovoltaic generation over all PV units connected to bus $i$
  ($gi(pv, i)$) on the left-hand side,
  $$\sum_{gi(pv,i)} \Big(\overline{P}_{pv} \cdot CF_{h,i,pv} \cdot scal\Big) - D_{h,i}^P
    \;\le\; FL \cdot \overline{P}_{pv} \cdot scal - eps + (M + eps) \cdot \alpha_{h,i}
    \quad \forall h, i,$$
  whereas the right-hand side writes $FL \cdot \overline{P}_{pv} \cdot scal$ without the nodal
  summation $\sum_{gi(pv,i)}$ (leaving the generator index $pv$ unbound, unlike Equations (5) and
  (6) which sum $p_{h,pv} - FL \cdot \overline{P}_{pv} \cdot scal$ over $gi(pv, i)$). Whenever two
  or more PV units with positive capacity are connected to the same bus $i$ (for example, an
  existing PV installation and a newly added PV installation at the same node under Case (b)),
  evaluating the right-hand side at any single connected unit $pv_0$ understates the nodal feed-in
  allowance relative to Equation (6). If total available nodal PV generation minus demand exceeds
  the single-unit cap $FL \cdot \overline{P}_{pv_0} \cdot scal$ while remaining strictly below the
  nodal cap $\sum_{gi(pv,i)} FL \cdot \overline{P}_{pv} \cdot scal$, Equation (4) forces
  $\alpha_{h,i} = 1$, whereas Equation (2) ($\sum_{gi(pv,i)} p_{h,pv} \le P_{\mathrm{avail}}$) and
  Equation (6) at $\alpha_{h,i} = 1$ ($\sum_{gi(pv,i)} p_{h,pv} \ge \sum_{gi(pv,i)} FL \cdot
  \overline{P}_{pv} \cdot scal + D_{h,i}^P$) force $\alpha_{h,i} = 0$, rendering the literal system
  (2)–(7) infeasible for every binary $\alpha_{h,i} \in \{0, 1\}$ and every $M \in \mathbb{R}$.
- **Lean 4 counterexample**:
  `Papers.arxiv_2503_20619.erratum1_literal_detBin_multiUnit_infeasible`
  (`Papers/arxiv_2503_20619/MipFormulation.lean`) instantiates a single bus (`V = Fin 1`) and single
  time step (`H = Fin 1`) with two connected PV units (`PV = Fin 2`) of positive capacity
  $\overline{P}_{pv} = 4 > 0$, feed-in limit $FL = 7/10 \in (0, 1)$, demand $D = 1 > 0$, scaling
  $scal = 1 > 0$, and capacity factor $CF = 3/4 \in (0, 1)$, proving that all physical standing
  assumptions hold and `¬ IsDynamicFeedInMIPLiteral ...` for every reference unit `pvRef`, every
  `0 ≤ eps`, every `bigM : ℝ`, and every `(p, sp, α)`.
- **Formalized statement**: Summing the feed-in allowance over $gi(pv, i)$ on the right-hand side of
  Equation (4) (`nodalFeedInCap`, used in `IsDetBinEps` and `IsDetBinRepaired`) aligns Equation (4)
  with Equations (5)–(6) for arbitrary multi-unit bus fibers.

---

### 2. Infeasible $\varepsilon$-Strip Under Strictly Positive Tolerance `eps > 0` in Equation (4)

- **Compiled source location (`arXiv:2503.20619v1`)**: Section 2.2 (Optimization model and
  mathematical formulation), prose accompanying Equations (4)–(7) and Equation (4).
- **Note**: The prose accompanying Equations (4)–(7) states that
  Equation (4) sets $\alpha_{h,i} = 1$ once available PV generation minus consumption $D_{h,i}^P$
  exceeds the permitted feed-in power, while when no curtailment is necessary, Equation (7) sets
  $sp_{h,pv} = 0$ so all available energy is generated. However, Equation (4) subtracts a positive
  tolerance `eps` on its right-hand side:
  $$P_{\mathrm{avail}}(h, i) - D_{h,i}^P
    \;\le\; P_{\mathrm{cap}}^{\mathrm{FL}}(i) - eps + (M + eps) \cdot \alpha_{h,i}.$$
  Even when only a single PV unit is connected to bus $i$, whenever `eps > 0` and available PV
  generation falls in the nonempty open strip
  $$P_{\mathrm{cap}}^{\mathrm{FL}}(i) + D_{h,i}^P - eps
    \;<\; P_{\mathrm{avail}}(h, i)
    \;<\; P_{\mathrm{cap}}^{\mathrm{FL}}(i) + D_{h,i}^P,$$
  setting $\alpha_{h,i} = 0$ violates Equation (4), while setting $\alpha_{h,i} = 1$ requires
  $p_{h,pv} \ge P_{\mathrm{cap}}^{\mathrm{FL}}(i) + D_{h,i}^P$ by Equation (6), contradicting the
  physical upper bound $p_{h,pv} \le P_{\mathrm{avail}}(h, i)$ in Equation (2). Thus no binary
  $\alpha_{h,i} \in \{0, 1\}$ is feasible in that sub-threshold strip for any $M \in \mathbb{R}$.
  Because the combination of Equation (2) and Equation (6) already prohibits $\alpha_{h,i} = 1$
  whenever $P_{\mathrm{avail}}(h, i) < P_{\mathrm{cap}}^{\mathrm{FL}}(i) + D_{h,i}^P$, no positive
  separation tolerance `eps > 0` is needed: setting `eps = 0` eliminates the infeasible strip
  altogether while uniquely pinning nodal generation and curtailment everywhere (including at the
  exact threshold $P_{\mathrm{avail}}(h, i) = P_{\mathrm{cap}}^{\mathrm{FL}}(i) + D_{h,i}^P$, where
  both $\alpha_{h,i} = 0$ and $\alpha_{h,i} = 1$ yield $sp_{h,pv} = 0$ and
  $p_{h,pv} = P_{\mathrm{avail}}(h, i)$).
- **Lean 4 counterexample**:
  `Papers.arxiv_2503_20619.erratum2_positive_eps_strip_infeasible`
  (`Papers/arxiv_2503_20619/MipFormulation.lean`) uses the single-unit benchmark parameters from
  Section 2.1 ($\overline{P} = 7$, $FL = 7/10$, $D = 7/5$, $scal = 1$) and proves that for every
  `0 < eps` and every `bigM : ℝ`, there exists a valid solar capacity factor
  $cf_0 \in (0, 1)$ such that `¬ IsDynamicFeedInMIPEps ...` for all `(p, sp, α)`.
- **Sharp repaired characterization**:
  - For arbitrary `eps : ℝ` with nodal-summed feed-in allowance (`IsDynamicFeedInMIPEps`),
    `Papers.arxiv_2503_20619.exists_isDynamicFeedInMIPEps_iff` proves that under nonnegative
    physical parameters and valid Big-$M$ bound
    $|P_{\mathrm{avail}}(h, i) - (P_{\mathrm{cap}}^{\mathrm{FL}}(i) + D_{h,i}^P)| \le M$, a binary
    feasible solution `(p, sp, α)` exists if and only if no `(h, i)` lies in the open strip
    $(P_{\mathrm{cap}}^{\mathrm{FL}}(i) + D_{h,i}^P - eps,\;
      P_{\mathrm{cap}}^{\mathrm{FL}}(i) + D_{h,i}^P)$.
  - Setting `eps = 0` (`IsDynamicFeedInMIPRepaired`),
    `Papers.arxiv_2503_20619.exists_isDynamicFeedInMIPRepaired` establishes unconditional
    multi-unit feasibility for all nonnegative physical inputs, and
    `Papers.arxiv_2503_20619.nodalPVGen_eq_dynamicGeneration` together with
    `Papers.arxiv_2503_20619.nodalPVCurt_eq_dynamicCurtailment` prove that every binary feasible
    solution satisfies
    $$\sum_{gi(pv,i)} p_{h,pv} = \min\!\Big(P_{\mathrm{avail}}(h, i),\;
      \sum_{gi(pv,i)} FL \cdot \overline{P}_{pv} \cdot scal + D_{h,i}^P\Big)$$
    and
    $$\sum_{gi(pv,i)} sp_{h,pv} = \max\!\Big(0,\; P_{\mathrm{avail}}(h, i) - D_{h,i}^P -
      \sum_{gi(pv,i)} FL \cdot \overline{P}_{pv} \cdot scal\Big).$$

---

### Minor Typographical Notes

- **Section 2.2 prose (accompanying Equations (4)–(7))**: writes `PF_{h,i,pv}` once in inline prose
  where Equation (4) and the Nomenclature table use `CF_{h,i,pv}` for the renewable capacity factor.
- **Equation (4) notation**: writes `eps` for the scalar indicator tolerance in Equation (4),
  distinct from the nodal excess active power variable $eps_{h,i}$ in Equation (1).
- **Equation (1)**: writes $\cdot h$ inside $\sum_h$ to indicate weighting by time-step duration
  (typically $1\text{ h}$); `MipFormulation.lean` provides both the general duration-weighted
  objective `systemCostObjective` (`dt : H → ℝ`) and the literal index-weighted specialization
  `systemCostObjectiveIndex` (proving coincidence for single-step worst-case runs in
  `systemCostObjectiveIndex_eq_unit_of_support_one`).

## Source & Attribution

- **Title**: *Implementing Dynamic Power Feed-In Limitations of Photovoltaic Systems in Distribution Grids for Generation Expansion Planning*
- **Authors**: Alexander Konrad, Robert Gaugl, Christoph Maier, and Sonja Wogrin
- **Copyright**: Copyright © 2025 Alexander Konrad, Robert Gaugl, Christoph Maier, and Sonja Wogrin (retained under the source license)
- **Source**: https://arxiv.org/abs/2503.20619v1 (`arXiv:2503.20619v1`, submitted 2025-03-26, category `math.OC`; staged LaTeX source in `_Implementing_Dynamic_Power_Feed-In_Limitations-um.tex`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (`CC BY 4.0`, canonical URL https://creativecommons.org/licenses/by/4.0/, legal code https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: The original work is licensed "as-is" and provided without warranties or conditions of any kind, as set forth in Section 5 (Disclaimer of Warranties and Limitation of Liability) of CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation & Non-Endorsement Notice**: The Lean 4 modules (`Papers/arxiv_2503_20619.lean` and `Papers/arxiv_2503_20619/*.lean`) together with `README.md` constitute an AI-generated formalization adapted from the source preprint. Mathematical definitions, mixed-integer optimization constraints, and power-network expansion properties have been translated and proved in Lean 4; no endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope & Foundations

This formalization models the paper's optimization formulations, Big-$M$ indicator mechanics,
regulatory curtailment regimes, and distribution-grid power-flow constraints in Lean with standard
Lean axioms atop `Mathlib` and reusable optimization and network libraries:

- **Reusable Branch-Flow & Optimization Infrastructure**:
  - `PaperLib.Optimization.BranchFlow`: Baran–Wu `DistFlow` branch-flow equations, Farivar–Low
    rotated second-order cone (`SOCP`) current-power relaxation (`IsBranchSOCPRelaxed`,
    `IsSOCPDistFlowFeasible`), exact AC specialization (`IsBranchACExact`), lossless `LinDistFlow`
    specialization (`IsLinDistFlowFeasible`), closed-form radial feeder flows and voltages on
    `Fin (n + 1)` (`isLinDistFlowFeasible_radial_iff`), and downstream voltage monotonicity.
  - `PaperLib.Optimization.Conic.SecondOrderCone`: Lorentz and rotated second-order cones
    (`ProperCone.secondOrderCone`, `ProperCone.rotatedSecondOrderCone`).
  - `PaperLib.Optimization.BigM.IntervalIndicator` &
    `PaperLib.Optimization.PiecewiseLinear.BoxMinCost`: binary indicator algebra
    (`Optimization.IsBinary`) and multi-unit nodal capacity allocation
    (`Optimization.IsBoxSumFeasible`, `Optimization.exists_isBoxSumFeasible_iff`).
  - `PaperLib.Combinatorics.ElectricalNetwork.SusceptancePTDF`: directed vertex–edge incidence
    matrices (`ElectricalNetwork.directedIncidenceMatrix`) and global flow conservation.
- **Scope Boundary for Proprietary Case-Study Datasets (Sections 3–4)**:
  - Sections 3 and 4 report numerical simulations solved externally in the GAMS/LEGO software on
    anonymized, proprietary distribution-grid datasets from Netz Niederösterreich GmbH (three
    medium-voltage grids with 158, 110, and 267 nodes and one low-voltage grid with 180 nodes and
    8760 hourly smart-meter measurements) whose line impedances, bus loads, and hourly solar
    profiles are not published in the preprint.
  - Instead of hardcoding empirical bar-chart numbers as lookup tables, this formalization proves
    the exact general theorems governing all qualitative and quantitative mechanisms reported in
    Sections 3–5 (Case (a) vs. Case (b) expansion dominance, zero-expansion voltage-cap rigidity in
    pre-saturated grids under Case (a) vs. strictly positive headroom under Case (b), inverse-$\mathrm{FL}$
    thermal-bottleneck capacity growth, diminishing relative demand-scaling sensitivity as $\mathrm{FL}$
    tightens, and annual energy generation gain vs. `< 2%` curtailment loss) and instantiates them
    on concrete multi-bus radial `LinDistFlow` and AC-exact `SOCP` distribution feeders.

## Module Inventory

| Module | Lines | Mathematical Scope |
|:--- | ---: |:--- |
| [`Papers/arxiv_2503_20619.lean`](Papers/arxiv_2503_20619/) | 150 | Root paper umbrella re-exporting all four submodules |
| [`FeedInLimitation.lean`](Papers/arxiv_2503_20619/FeedInLimitation.lean) | 969 | Pointwise static vs. dynamic PV feed-in limitation, self-consumption savings, concavity/convexity, Section 2.1 `7 kWp` benchmark, multi-period horizon energy, `≤ 1 - FL` curtailment loss bound, capacity-expansion energy gain, `8760`-hour LV witness |
| [`MipFormulation.lean`](Papers/arxiv_2503_20619/MipFormulation.lean) | 992 | System-cost objective `(1)`, Table 1 penalty dominance, reduction to PV generation maximization, Big-$M$ constraints `(2)`–`(7)` (literal, $\varepsilon$-tolerance, and repaired), standing-assumption-compliant counterexamples, multi-unit completeness, exact equivalence to `dynamicGeneration` and `dynamicCurtailment` |
| [`NetworkExpansion.lean`](Papers/arxiv_2503_20619/NetworkExpansion.lean) | 997 | MV (`[0.95², 1.03²]`) and LV (`[0.90², 1.10²]`) voltage bands, Case (a) new-only vs. Case (b) all-PV curtailment regimes, radial `LinDistFlow` sandwich and Case (a) $\subseteq$ Case (b) dominance, pre-saturated voltage rigidity vs. Case (b) expansion, thermal-bottleneck capacity formulas, demand-sensitivity attenuation, 3-bus MV/LV witnesses |
| [`IntegratedPlanning.lean`](Papers/arxiv_2503_20619/IntegratedPlanning.lean) | 705 | End-to-end coupled MIP `(1)`–`(7)` + multi-period `SOCP` / `LinDistFlow` generation expansion planning, global active conservation with resistive losses, closed-form OPF reduction equivalence, cost monotonicity in `scal`, 3-bus 2-hour AC-exact `SOCP` + MIP master witness |

## Source-to-Lean Correspondence

| Compiled Source (`arXiv:2503.20619v1`) | Mathematical Content | Lean Module & Key Declarations (`Papers.arxiv_2503_20619.*`) |
|:--- |:--- |:--- |
| Nomenclature & Section 2.1, Figure 1 | Static vs. dynamic active-power feed-in limitation, concurrent self-consumption savings, `7 kWp` / `70%` / `1.4 kW` benchmark | `FeedInLimitation.lean`: `staticGeneration`, `staticCurtailment`, `dynamicGeneration`, `dynamicCurtailment`, `dynamicGeneration_sub_staticGeneration`, `netGridFeedIn_dynamicGeneration_le`, `section2_1_benchmark` |
| Section 2.2, Equation (1) & Table 1 | Import/export trade cost + last-resort `PNS`/`EPS` slack penalties, reduction of cost minimization to PV generation maximization | `MipFormulation.lean`: `systemCostObjective`, `systemCostObjectiveIndex`, `table1_penalty_ratios`, `systemCostObjective_table1_lt_of_slack`, `systemCostObjective_lt_iff_pvGen_gt` |
| Section 2.2, Equations (2)–(7) | Mixed-integer Big-$M$ formulation of uniform-scaling (`scal`) dynamic PV feed-in limitation, literal discrepancies & sharp repaired equivalence | `MipFormulation.lean`: `IsDynamicFeedInMIPLiteral`, `IsDynamicFeedInMIPEps`, `IsDynamicFeedInMIPRepaired`, `nodalPVGen_eq_dynamicGeneration`, `nodalPVCurt_eq_dynamicCurtailment`, `exists_isDynamicFeedInMIPEps_iff`, `exists_isDynamicFeedInMIPRepaired` |
| Section 2.2 & Section 3.1 | Coupled multi-period `SOCP` `DistFlow` / `LinDistFlow` power-flow dispatch with Big-$M$ PV feed-in limitation and transformer slack exchange | `IntegratedPlanning.lean`: `IsCoupledSOCPFeedInDispatch`, `IsCoupledLinDistFlowFeedInDispatch`, `exists_slackFree_coupledSOCP_iff`, `systemCostObjective_coupledLinDistFlow_strictAnti_scal`, `coupled_socp_mip_threeBus_twoHour_witness` |
| Sections 3.1–3.2 & Sections 4.1–4.2 | MV/LV voltage bands, Case (a) new-only vs. Case (b) all-PV curtailment, voltage-cap saturation rigidity vs. Case (b) headroom, thermal bottlenecks, demand-increase (`+10%`, `+20%`) sensitivity attenuation | `NetworkExpansion.lean`: `IsCaseARadialFeasible`, `IsCaseBRadialFeasible`, `IsCaseARadialFeasible.to_caseB`, `not_isCaseARadialFeasible_pos_of_voltage_saturated`, `exists_pos_isCaseBRadialFeasible_of_curtailed_existing`, `thermalMaxNewCap`, `relativeDemandGain_lt_of_fl_lt`, `mv_voltage_saturated_threeBus_witness`, `lv_thermal_bottleneck_threeBus_witness` |
| Sections 4.2.2–4.2.3 & Section 5 | Annual generated vs. curtailed PV energy, universal `≤ 1 - FL` curtailment loss ratio bound, capacity-expansion annual energy gain | `FeedInLimitation.lean`: `horizonGeneratedEnergy`, `horizonCurtailedEnergy`, `curtailmentLossRatio_le_one_sub_fl`, `horizonGeneratedEnergy_expansion_lt`, `lv_annual_regime_witness` |

## Formalization Context

Two compiled-source formulation discrepancies in Equation (4) of `arXiv:2503.20619v1` are
documented in `## Formalization Notes` with compiling Lean 4 counterexamples satisfying all
physical standing assumptions of the paper and sharp repaired theorems:

1. **Omitted nodal summation $\sum_{gi(pv,i)}$ on the right-hand side of Equation (4)**: causes
   infeasibility when multiple positive-capacity PV units connect to the same bus
   (`Papers.arxiv_2503_20619.erratum1_literal_detBin_multiUnit_infeasible`), repaired via
   `nodalFeedInCap` in `IsDetBinEps` and `IsDetBinRepaired`.
2. **Infeasible sub-threshold $\varepsilon$-strip when `eps > 0` in Equation (4)**: excludes binary
   feasibility on $(P_{\mathrm{lim}} - \mathrm{eps}, P_{\mathrm{lim}})$ even on the single-unit
   Section 2.1 benchmark (`Papers.arxiv_2503_20619.erratum2_positive_eps_strip_infeasible`),
   sharply characterized in `Papers.arxiv_2503_20619.exists_isDynamicFeedInMIPEps_iff` and
   eliminated at `eps = 0` in `Papers.arxiv_2503_20619.exists_isDynamicFeedInMIPRepaired`.

## Verification

```bash
lake build --no-ansi -q PaperLib.Optimization.BranchFlow Papers.arxiv_2503_20619
lake exe runLinter --no-build PaperLib.Optimization.BranchFlow Papers.arxiv_2503_20619
lake exe axioms --module PaperLib.Optimization.BranchFlow
lake exe axioms --module Papers.arxiv_2503_20619
```
