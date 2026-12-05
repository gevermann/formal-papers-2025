# Formalization of `arXiv:2504.06932v1` (*High-Frequency Intraday Trading for Battery Storages*)

Lean 4 formalization of the mathematical model, dynamic programming reformulations, exact grid
reachability analysis, and parametric spread-penalty extension from:

> David Schaurecker, David Wozabal, Nils Löhndorf, and Thorsten Staake,
> *High-frequency intraday trading for battery storages* (LaTeX title: *Maximizing Battery Storage
> Profits via High-Frequency Intraday Trading*), `arXiv:2504.06932v1` (2025/2026),
> *Applied Energy* (2026) 128550, DOI `10.1016/j.apenergy.2026.128550`.

All formalizable mathematical definitions, equations, propositions, algorithms, and source
discrepancy counterexamples in `main.tex` (and `Drawings/LOB.tex`)
are proved in Lean 4 inside `namespace Papers.arxiv_2504_06932` with zero `sorry`s.

## Source & Attribution

- **Title**: *High-frequency intraday trading for battery storages*
- **Author(s)**: David Schaurecker, David Wozabal, Nils Löhndorf, Thorsten Staake
- **Copyright**: Copyright © 2026 David Schaurecker, David Wozabal, Nils Löhndorf, Thorsten Staake (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2504.06932 (`arXiv:2504.06932v1`); DOI: https://doi.org/10.1016/j.apenergy.2026.128550; Appl. Energy (2026) 128550
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Formalization Notes

Three minor typographical discrepancies in `main.tex`
(`arXiv:2504.06932v1`) are formalized with concrete counterexamples and sharp repairs in
[`Errata.lean`](Papers/arxiv_2504_06932/Errata.lean) under standard Lean axioms, and all downstream results are proved
using the repaired formulations:

1. **Withdrawal power upper bound in `eq:intrinsic_dp_long` (`main.tex:367`, `arXiv:2504.06932v1`)**:
   The stagewise DP prints $w_t \in [0, -(1 - \alpha_t)\bar{f}]$ instead of
   $w_t \in [0, -(1 - \alpha_t)\underline{f}]$ (which is printed correctly in the monolithic MILP
   `eq:intrinsic_vanilla` at `main.tex:320`). Because $\bar{f} > 0$, taking $\alpha_t = 0$
   makes $[0, -\bar{f}]$ empty and forces $w_t = 0$ for every feasible action, blocking all
   discharging (`literalDPLong_false_infeasible`, `literalDPLong_forces_zero_withdr`). On a
   10 MWh / 10 MW battery facing a $50\text{ \texteuro/MWh}$ bid (`unitTenBattery`, `unitTenBook`),
   discharging earns $+500\text{ \texteuro}$ under `MILPWithdrBound` whereas every feasible action
   under `LiteralDPLongWithdrBound` earns $\le 0$ (`errata_dp_long_counterexample`). The stagewise
   DP `IsStageLongFeasible` (`BellmanDP.lean`) uses the physical bound $-(1 - \alpha_t)\underline{f}$.
2. **Grid normalization factor in linear interpolation (`main.tex:401`, eq. 5, `arXiv:2504.06932v1`)**:
   For an $m$-point equidistant grid $G \subset [0, \bar{s}]$ with $m - 1$ subintervals of length
   $\bar{s}/(m - 1)$, the printed formula uses the factor $m/\bar{s}$ instead of $(m - 1)/\bar{s}$,
   scaling constant functions by $m/(m - 1)$. On $m = 11$ points over $[0, 10]$ with $V \equiv 1$,
   `paperLiteralInterp 11 10 0 1 1 1 0 = 11 / 10 ≠ 1` (`errata_interp_counterexample`). Replacing
   $m$ by $m - 1$ recovers the exact barycentric convex combination
   `IntervalSubdivision.piecewiseLinear` (`repairedUniformInterp_eq_piecewiseLinear`), used in
   `approxDPValue` (`ExactGrid.lean`).
3. **Forward-pass state update in Algorithm 2 (`main.tex:428`, `alg:DP_RI_algo`, `arXiv:2504.06932v1`)**:
   The forward pass prints $s_t \gets s_{t-1} + \hat{f}_t$, omitting the charging and discharging
   efficiencies $\eta^+, \eta^- \in (0, 1]$ from $S(s_{t-1}, f_t)$ (`main.tex:377`). On
   `stdBatteryParams` ($\bar{s} = 10$, $\eta^+ = \eta^- = 0.95$), starting at $s = 10$ with
   $\hat{f} = -10$ yields $10 + (-10) = 0 \in [0, 10]$ under `algTwoLiteralNextState`, whereas
   `stateTransition stdBatteryParams 10 (-10) = -10/19 < 0 ∉ [0, 10]`, and charging from $s = 0$
   with $\hat{f} = 10$ yields $10 \neq 19/2$ (`errata_algTwo_nextState_counterexample`). The
   forward rollout `IsValidDPForwardTrajectory` (`ExactGrid.lean`) updates via
   $s_t = S(s_{t-1}, \hat{f}_t)$.

## Module Structure

- [`Papers/arxiv_2504_06932.lean`](Papers/arxiv_2504_06932/): root umbrella importing all modules below.
- [`Defs.lean`](Papers/arxiv_2504_06932/Defs.lean): `BatteryParams`, `stdBatteryParams`, `LimitOrder`, `OrderBook`,
  `OrderBook.IsUncrossed`, `OrderBook.bidAskSpread`, `figOneOrderBook`, `stateTransition`, and the
  simple intrinsic LP (`eq:simple_intrinsic`) bridged to `Optimization.lpRelaxSet`.
- [`OrderBook.lean`](Papers/arxiv_2504_06932/OrderBook.lean): negative-price simultaneous charge/discharge arbitrage
  characterization, `BinarySplitFeasible`, greedy merit-order order-book clearing `greedyExecValue`
  and `OrderBook.clearingReward` (`\pi_t`), Figure 1 (`Drawings/LOB.tex`) verification (including
  `figOneOrderBook_isUnitGranular`, `figOneOrderBook_totalAskQty`, `figOneOrderBook_totalBidQty`),
  and the reduced 1D dynamic program `reducedDPValue` (`eq:intrinsic_dp`).
- [`IntrinsicDP.lean`](Papers/arxiv_2504_06932/IntrinsicDP.lean): modified intrinsic MILP (`eq:intrinsic_vanilla`) bridged
  to `Optimization.milpFeasibleSet`, baseline null-trade feasibility, and the rolling intrinsic
  policy (`alg:RI`) step existence (`exists_isValidRIStep`), non-loss-making, and feasibility
  preservation theorem (`isValidRIStep_preserves_feasibility`).
- [`BellmanDP.lean`](Papers/arxiv_2504_06932/BellmanDP.lean): exact stagewise dynamic program `longDPValue`
  (`eq:intrinsic_dp_long`) and exact value-function equivalences with both `eq:intrinsic_vanilla`
  and `reducedDPValue` at $\kappa = 1$.
- [`ExactGrid.lean`](Papers/arxiv_2504_06932/ExactGrid.lean): grid-interpolated approximate DP `approxDPValue` via
  `IntervalSubdivision.piecewiseLinear`, repaired forward pass `IsValidDPForwardTrajectory`
  (`alg:DP_RI_algo`), Proposition 1 (`reachableStateSet`, `approxDPValue_eq_reducedDPValue_of_grid_covers`,
  `exists_exact_grid_approxDPValue_eq_reducedDPValue`, `explicitKPlusBound`, `explicitKMinusBound`,
  `explicitReachableGrid`, `reachableStateSet_zero_subset_explicitReachableGrid`), the parametric
  bid-ask spread penalty `penalizedClearingReward` (`\hat{\pi}_t`, Section 4.4), and the full
  2-period intended-domain joint non-vacuity witness `stdBatteryParams_figOne_full_pipeline_witness`.
- [`Errata.lean`](Papers/arxiv_2504_06932/Errata.lean): concrete counterexamples and repaired formulations for the three
  source discrepancies documented under `## Formalization Notes`, plus intended-domain
  non-vacuity witnesses (`stdBatteryParams_figOne_joint_assumptions`,
  `exists_intended_domain_witness`).

## Formalization Fidelity Table

| Source Item | Location | Informal Statement | Lean Declaration | Module | Status | Notes |
| :--- | :--- | :--- | :--- | :--- | :--- | :--- |
| Figure 1 (`fig:id_price`) | `main.tex:235–240`, `Drawings/LOB.tex` | LOB snapshot at $T=1$ and greedy merit-order clearing of a $30\text{ MWh}$ buy order ($22 \times 37 + 8 \times 45 = 1174\text{ \texteuro}$, leaving $4\text{ MWh}$ at $45\text{ \texteuro/MWh}$) | `figOneOrderBook`, `figOneOrderBook_bidAskSpread`, `figOneOrderBook_buy30_clearingReward`, `figOneOrderBook_isUnitGranular`, `figOneOrderBookUpdated` | `Defs.lean`, `OrderBook.lean` | Proved | Exact order-by-order clearing, sorting, depth, and unit granularity verified |
| Simple intrinsic LP (`eq:simple_intrinsic`) | `main.tex:285–293` | Maximize $\sum_{t=1}^T P_t(-q_t)$ subject to $f_t = f_t^0 + q_t \in [\underline{f}, \bar{f}]$ and $s_t = s_{t-1} + f_t \in [0, \bar{s}]$ | `IsSimpleIntrinsicFeasible`, `simpleIntrinsicObj`, `isSimpleIntrinsicFeasible_iff_mem_lpRelaxSet` | `Defs.lean` | Proved | Bridged to `Optimization.lpRelaxSet` |
| Battery & LOB setup | `main.tex:300–303` | Order book $\mathcal{O}_t^+ \cup \mathcal{O}_t^-$, efficiencies $\eta^+, \eta^- \in (0, 1]$, trading unit $u > 0$, combined cost $\nu = \nu_{\text{trade}} + \nu_{\text{deg}}$ | `BatteryParams`, `BatteryParams.nu`, `LimitOrder`, `OrderBook`, `OrderBook.IsUncrossed` | `Defs.lean` | Proved | Includes benchmark `stdBatteryParams` (`main.tex:468–474`) |
| Negative-price simultaneous arbitrage | `main.tex:304–306` | $-q P_i + \eta^- \eta^+ q P_j > 0 \iff \eta^- \eta^+ P_j > P_i$; for $P_i > P_j$ this requires $P_i < 0$ and $P_j < 0$ | `roundTripNegPriceProfit`, `roundTripNegPriceProfit_pos_iff`, `negPriceArbitrage_implies_both_neg`, `no_negPriceArbitrage_of_nonneg_ask` | `OrderBook.lean` | Proved | Motivates binary charge/discharge exclusion |
| Modified intrinsic MILP (`eq:intrinsic_vanilla`) | `main.tex:310–324` | Maximize $\sum_{t \in \mathcal{T}} (\sum_{i \in \mathcal{O}_t^-} (P_i - \nu) q_i - \sum_{i \in \mathcal{O}_t^+} (P_i + \nu) q_i)$ with lot sizes $q_i = k_i u$, binary split $\alpha_t \in \{0, 1\}$, and efficiency-adjusted SoC | `IntrinsicMILPSol`, `IsIntrinsicMILPFeasible`, `intrinsicMILPObj`, `zero_isIntrinsicMILPFeasible`, `isIntrinsicMILPFeasible_iff_mem_milpFeasibleSet` | `IntrinsicDP.lean` | Proved | Bridged to `Optimization.milpFeasibleSet` |
| Rolling intrinsic algorithm (`alg:RI`) | `main.tex:331–348` | Repeatedly re-solve `eq:intrinsic_vanilla` from current positions $f_t$ and update positions and cumulative profit | `RollingIntrinsicState`, `IsValidRIStep`, `exists_isValidRIStep`, `isValidRIStep_preserves_feasibility` | `IntrinsicDP.lean` | Proved | Proves step existence (MILP attainment), non-loss-making profit monotonicity, and feasibility preservation |
| Exact stagewise DP (`eq:intrinsic_dp_long`) | `main.tex:357–373` | Backward Bellman recursion $V_t(s_{t-1})$ over stages $t = 1, \dots, T$ with $V_{T+1} \equiv 0$ | `stageCashflow`, `IsStageLongFeasible`, `longDPValue`, `longDPValue_zero_eq_sSup_intrinsicMILP` | `BellmanDP.lean` | Proved | Uses repaired withdrawal bound $w_t \le -(1-\alpha_t)\underline{f}$ (`## Formalization Notes` #1) |
| State transition & LOB clearing reward | `main.tex:376–377` | $S(s_{t-1}, f_t) = s_{t-1} + \eta^+ f_t$ if $f_t > 0$ else $s_{t-1} + f_t / \eta^-$; merit-order clearing reward $\pi_t(f_t^0 - f_t)$ | `stateTransition`, `stateTransition_mem_Icc_iff`, `greedyExecValue`, `OrderBook.clearingReward`, `OrderBook.piFun`, `orderBook_cashflow_le_clearingReward`, `exists_lot_fills_eq_clearingReward` | `Defs.lean`, `OrderBook.lean` | Proved | Proves merit-order optimality and unit-granular attainment |
| Reduced 1D DP (`eq:intrinsic_dp`) | `main.tex:381–393` | $V_t(s_{t-1}) = \max_{k_t \in \mathcal{X}_t \cap \kappa \mathbb{Z}} \{ \pi_t(f_t^0 - f_t) + V_{t+1}(S(s_{t-1}, f_t)) \}$ and equivalence with `eq:intrinsic_dp_long` and MILP at $\kappa = 1$ | `feasibleLotActions`, `feasibleLotFinset`, `reducedDPValue`, `reducedDPValue_one_eq_longDPValue`, `reducedDPValue_one_zero_eq_sSup_intrinsicMILP` | `OrderBook.lean`, `BellmanDP.lean` | Proved | Exact equivalence under uncrossed, sorted, unit-granular, sufficiently deep books |
| Grid linear interpolation & DP algorithm (`alg:DP_RI_algo`) | `main.tex:397–431` | Backward induction on finite grid $G \subset [0, \bar{s}]$ with piecewise-linear interpolation $\tilde{V}_{t+1}$ and forward trajectory rollout | `approxDPValue`, `approxDPValue_uniform_continuation_eq`, `IsValidDPForwardTrajectory`, `isValidDPForwardTrajectory_feasible`, `exists_isValidDPForwardTrajectory` | `ExactGrid.lean` | Proved | Uses $(m-1)$ grid normalization and $S(s_{t-1}, \hat{f}_t)$ forward update (`## Formalization Notes` #2–3) |
| Proposition 1 (`prop`) | `main.tex:434–450` | Existence of finite reachable grid $G_t$ eliminating interpolation error, plus explicit recurrence $G_t, \mathcal{K}_t^\pm$ for $\kappa = 1, f^0 \equiv 0$ | `reachableStateSet`, `reachableStateSet_subset_Icc`, `approxDPValue_eq_reducedDPValue_of_grid_covers`, `exists_exact_grid_approxDPValue_eq_reducedDPValue`, `explicitKPlusBound`, `explicitKMinusBound`, `explicitReachableGrid`, `reachableStateSet_zero_subset_explicitReachableGrid` | `ExactGrid.lean` | Proved | Covers existential finite grid construction, general $(f^0, \kappa)$ exactness, and explicit $\kappa = 1, f^0 = 0$ bounds |
| Parametric spread penalty (`\hat{\pi}_t`) | `main.tex:648` | $\hat{\pi}_t(f_t^0 - f_t) = \pi_t(f_t^0 - f_t) - (\phi \cdot \delta_{t^*, t}) |f_t^0 - f_t|$ | `penalizedClearingReward`, `penalizedClearingReward_zero_phi`, `penalizedClearingReward_le_of_nonneg`, `penalizedClearingReward_anti_spread`, `penalizedClearingReward_anti_phi` | `ExactGrid.lean` | Proved | Proves reduction to $\pi_t$ at $\phi = 0$ and monotone penalization in $\phi$ and $\delta$ |

*Note on empirical sections*: Sections 2 and 4 (`main.tex:215–272`, `463–654`, Figures 2, 4, 5, 6,
and Tables 1–3) otherwise present German EPEX Spot market background and numerical backtest
experiments on 2021 order book data (outside the analytical model formalized above).
