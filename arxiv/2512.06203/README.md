# Formal State-Machine Models for Uniswap v3 Concentrated-Liquidity AMMs (`arXiv:2512.06203`)

Lean 4 (`v4.36.0`) formalization of all definitions, lemmas, theorems, propositions, state-machine
constructions, and calibrated bounds in Tranquilli and Gupta (`arXiv:2512.06203`), proved
unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Source & Attribution

- **Title**: *Formal State-Machine Models for Uniswap v3 Concentrated-Liquidity AMMs: Priced Timed Automata, Finite-State Transducers, and Provable Rounding Bounds*
- **Author(s)**: Julius Tranquilli, Naman Gupta
- **Copyright**: Copyright © 2025 Julius Tranquilli, Naman Gupta (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2512.06203 (`arXiv:2512.06203`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Module Overview

All declarations live inside `namespace Papers.arxiv_2512_06203` and are re-exported by
`Papers/arxiv_2512_06203.lean`. The formalization directly reuses upstream `Cslib` transition-system,
transducer, and infinite-sequence infrastructure (`Cslib.LTS`, `Cslib.LTS.Execution`,
`Cslib.LTS.OmegaExecution`, `Cslib.Automata.Transducer`, and `Cslib.ωSequence`) together with
`Mathlib`.

| Module | Sections | Contents |
| :--- | :--- | :--- |
| `Papers/arxiv_2512_06203/PoolState.lean` | §2.1, §3 | Tick ranges, geometric prices $P_i = \lambda^i$, LP positions, Pool Configuration (Def. 1), derived active liquidity & exact tick-crossing/mint/burn laws, `Cslib.LTS` pool transition relation, Tick-wise Invariant (Def. 2), Cross-Tick $k$-Invariance (Def. 3). |
| `Papers/arxiv_2512_06203/RoundingCore.lean` | §4 | Discretized swaps `swapX`/`swapY`, real-floor equivalence, Lemma 1 (`lem:single-swap-bound`), Remark 1 (multiple swaps), Definition 4 (`def:rounding-core`), Theorem 1 (`thm:rounding-core-epsilon`), bidirectional generalization, Q64.96 virtual-reserve instantiation (§4.4). |
| `Papers/arxiv_2512_06203/PricedTimedAutomata.lean` | §5 | PTA syntax and extended data-PTA operational `Cslib.LTS` semantics (delays with cost rates, edges with guards/resets/edge costs), parallel network composition, TCTL safety `A[]`, concrete `poolPTA`, and TCTL invariant `A[] (|K - K_0| ≤ n B_X)`. |
| `Papers/arxiv_2512_06203/Transducer.lean` | §6 | CLAMM Transducer (Def. 5) instantiating `Cslib.Automata.Transducer`, finite-state `BoundedCLAMMState` (`Finite` instance), intra-tick product bound, and cross-tick $k$-invariance. |
| `Papers/arxiv_2512_06203/TLAModels.lean` | §7 | Lamport TLA+ stuttering semantics on `Cslib.ωSequence`, universal and instantiated proofs of Propositions 1–4 (`ToyCLAMM`, `ToyCLAMM2Dir`, `ToyCLAMM2DirArb`, `ToyCLAMM3Tick`), Uniswap v2 instantiation (§7.5), and calibrated relative drift bounds (§7.7). |

## Source-to-Lean Correspondence

| Paper item (`main.tex`) | Lean declaration (`Papers.arxiv_2512_06203.*`) |
| :--- | :--- |
| §2.1, §3.1: Tick range and price map $P_i = \lambda^i$ (`main.tex:94-96, 127-128`) | `TickRange`, `tickPrice`, `tickPrice_pos`, `tickPrice_strictMono`, `tickPrice_add_one` |
| Definition 1: Pool Configuration (`main.tex:132-150`) | `LPPosition`, `PoolConfig`, `derivedActiveLiquidity`, `netLiquidityDelta` |
| §3.2: Swap, tick-crossing, and mint/burn transitions (`main.tex:154-188`) | `PoolAction`, `PoolStep`, `poolLTS`, `derivedActiveLiquidity_crossUp`, `derivedActiveLiquidity_crossDown`, `derivedActiveLiquidity_update`, `poolStep_preserves_liquidityConsistent` |
| Definition 2: Tick-wise Invariant (`main.tex:195-201`) | `tickInvariant`, `PoolConfig.invariantK` |
| Definition 3: Cross-Tick $k$-Invariance (`main.tex:205-211`) | `SatisfiesCrossTickKInvariance` |
| Lemma 1: Single-Swap Constant-Product Bound (`lem:single-swap-bound`, `main.tex:241-256`) | `single_swap_bound`, `single_swap_strict_lower`, `single_swap_bound_real`, `single_swap_y_bound`, `single_swap_bound_sharp_witness` |
| Remark 1: Multiple Swaps (`main.tex:287-297`) | `multi_swap_product_lower_bound`, `multi_swap_bounded_deviation` |
| Definition 4: Discretized Constant-Product Core (`def:rounding-core`, `main.tex:299-306`) | `DiscretizedConstantProductCore`, `BidirectionalRoundingCore` |
| Theorem 1: Epsilon-Slack Constant-Product Core (`thm:rounding-core-epsilon`, `main.tex:308-315`) | `DiscretizedConstantProductCore.rounding_core_epsilon_slack`, `BidirectionalRoundingCore.epsilon_slack` |
| §4.4: Virtual Reserves & Q64.96 Fixed-Point Instantiation (`main.tex:370-385`) | `contVirtualReserveX`, `contVirtualReserveY`, `contVirtualReserve_mul`, `q64x96Scale`, `discVirtualReserveX`, `discVirtualReserveY`, `discVirtualReserveX_le`, `discVirtualReserveY_le`, `discVirtualReserve_epsilon_slack` |
| §5.1–§5.4: Priced Timed Automata, Pool Automaton, Network, and TCTL Safety (`main.tex:394-495`) | `PricedTimedAutomaton`, `DataPTA`, `DataPTA.toLTS`, `ptaNetworkLTS`, `tctlAlways`, `poolPTA`, `poolPTA_tctl_always_k_bound`, `ptaNetwork_lift_tctlAlways_left` |
| Definition 5: CLAMM Transducer & Intra-Tick/Cross-Tick Bounds (`main.tex:515-549`) | `CLAMMTransducer`, `CLAMMTransducer.instCslibTransducer`, `BoundedCLAMMState`, `BoundedCLAMMState.instFinite`, `boundedCLAMMFST`, `boundedCLAMMFST_run_k_bound`, `boundedCLAMMFST_intra_tick_k_bound`, `boundedCLAMMFST_cross_tick_k_invariant` |
| §7.1–§7.3: TLA+ Specification Semantics (`main.tex:556-599`) | `TLASpec`, `TLASpec.Satisfies`, `TLASpec.Always`, `TLASpec.always_of_inductive`, `TLASpec.satisfies_iff_omegaExecution` |
| Proposition 1: Instantiated Single-Tick Invariant (`prop:toy-invariant`, `main.tex:640-642`) | `toyCLAMM_always_invAll`, `prop_toy_invariant` |
| Proposition 2: Bidirectional Single-Tick Invariant (`prop:2dir-invariant`, `main.tex:652-654`) | `toyCLAMM2Dir_always_invMax`, `toyCLAMM2Dir_always_invAll`, `prop_2dir_invariant` |
| Proposition 3: No Short Rounding-Only Arbitrage (`prop:no-rounding-arb`, `main.tex:666-668`) | `toyCLAMM2DirArb_always_token_conservation`, `toyCLAMM2DirArb_always_not_badArb`, `prop_no_rounding_arb`, `prop_no_rounding_arb_four_swaps`, `toyCLAMM2DirArb_nonreturning_profit_witness` |
| Proposition 4: Three-Tick Cross-Tick Invariant (`prop:3tick-invariant`, `main.tex:675-677`) | `toyCLAMM3Tick_always_invMax`, `toyCLAMM3Tick_always_invAll3`, `prop_3tick_invariant` |
| §7.5: Non-Uniswap Constant-Product Example (`main.tex:681-689`) | `uniswapV2_epsilon_slack` |
| §7.4 & §7.7: Calibrated Relative Drift Bounds (`main.tex:679, 711-724`) | `calibrated_relative_drift_six_swaps`, `calibrated_relative_drift_hundred_swaps` |

## Formalization Notes

- **Universal proofs beyond bounded TLC instances**: While Section 7.4 of `arXiv:2512.06203`
  verifies Propositions 1–4 via finite-state TLC exploration on concrete parameter regimes, we
  prove the underlying safety invariants inductively for arbitrary parameter choices
  (`toyCLAMM_always_invAll`, `toyCLAMM2Dir_always_invMax`, `toyCLAMM2DirArb_always_not_badArb`,
  `toyCLAMM3Tick_always_invMax`) and derive Propositions 1–4 as direct instantiations.
- **Exact token conservation and non-returning profit sharpness in `ToyCLAMM2DirArb`**: In the
  closed pool+trader model of Section 7.4 (`main.tex:658-670`), every swap transfers tokens
  directly between trader and pool without creating or destroying units, so
  `X + TraderX = X₀ + T0x` and `Y + TraderY = Y₀ + T0y` hold invariantly for arbitrary swap
  budgets `NMax` (`toyCLAMM2DirArb_always_token_conservation`). This covers both the `NMax = 6`
  budget of Proposition 3 (`main.tex:667`, Table 1 `main.tex:705`) and the `NMax = 4` variant
  mentioned in prose (`main.tex:663, 670`). The witness
  `toyCLAMM2DirArb_nonreturning_profit_witness` demonstrates that the pool-return condition
  `X = X₀ ∧ Y = Y₀` in `BadArb` is essential: starting from `(4, 4)` with trader balances
  `(10, 0)`, a two-swap sequence reaches `(3, 4)` with trader value `11 > 10`.
- **Non-vacuity witnesses**: Each modeling layer includes a compiling witness theorem
  (`poolConfig_nonvacuity_witness`, `single_swap_bound_sharp_witness`,
  `rounding_core_nonvacuity_witness`, `poolPTA_nonvacuity_witness`,
  `boundedCLAMMFST_nonvacuity_witness`, `toyCLAMM_and_2Dir_nonvacuity_witness`,
  `toyCLAMM2DirArb_nonreturning_profit_witness`, and `toyCLAMM3Tick_nonvacuity_witness`)
  demonstrating concrete non-degenerate executions.
