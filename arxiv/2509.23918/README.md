# Zero-Waiting Load Balancing with Heterogeneous Servers in Heavy Traffic

Formalization in Lean 4 of Xin Liu and Lei Ying, *Zero-Waiting Load Balancing with Heterogeneous
Servers in Heavy Traffic* (`arXiv:2509.23918v1`, 2026-02-26).

## Source & Attribution

- **Title**: *Zero-Waiting Load Balancing with Heterogeneous Servers in Heavy Traffic*
- **Author(s)**: Xin Liu, Lei Ying
- **Copyright**: Copyright © 2026 Xin Liu, Lei Ying (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2509.23918 (`arXiv:2509.23918`); arXiv math.PR
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope and Verification Status

* **Axiom footprint**: Every declaration across `Papers/arxiv-2509.23918` and its upstream
  `PaperLib` support is verified **under standard Lean axioms only** (`propext`,
  `Classical.choice`, `Quot.sound`), with zero `sorry`s, zero custom axioms, zero megatheorems, and
  zero open-conjecture assumptions.
* **Statement discrepancies & repairs**: Three local source assumptions or intermediate claims in
  `arXiv:2509.23918v1` do not hold literally as written (`jfsqUniformProb` in Lemma 1 (`lem:most n1`)
  and Lemma 2 (`lem:most n2`); omitted scale/drift bounds in Assumption 1; and
  $\mathbb{E}[T_Q] \ge \mathbb{E}[S]$ for heterogeneous servers in Theorem 1). All three are
  refuted by explicit standard-Lean-axioms counterexamples
  and sharply repaired (`jfsqPriorityProb` / strict rate gaps, `SubHWAssumptionsRepaired`, and both
  unconditional $\mu_1$-weighted and conditional $\mu_1$-free waiting-probability bounds); see
  [Formalization Notes](#formalization-notes) below.
* **Upstream shared foundations**:
  * `PaperLib.Probability.MarkovProcess.LyapunovTailBound`: existence, strict positivity,
    equivariance, and uniqueness of stationary probability measures for finite irreducible CTMC jump
    generators, together with the Lyapunov drift tail bound on real-valued observables (Bertsimas–Gamarnik–Tsitsiklis 2001; Wang–Maguluri–Srikant 2021).
  * `PaperLib.Probability.ProbabilityMassFunction.Basic`: discrete probability mass function
    conversion (`ProbabilityTheory.IsProbDist`).

## Module Map

| Module | Contents |
| :--- | :--- |
| `Papers/arxiv-2509.23918.lean` | Root entry point re-exporting all 11 formalization submodules |
| `Papers/arxiv-2509.23918/Model.lean` | `QueueState N b`, JFSQ routing (`jfsqUniformProb`, `jfsqPriorityProb`, `IsJFSQRouting`), `jfsqRateKernel`, irreducibility, `jfsqStationary` |
| `Papers/arxiv-2509.23918/Metrics.lean` | Stationary performance metrics, exact Little's law identities, `1 / μ₁ ≤ 𝔼[T_Q]`, `SubHWAssumptions`, `SubHWAssumptionsRepaired`, `SuperHWAssumptions` |
| `Papers/arxiv-2509.23918/FastestServers.lean` | Fastest-prefix idle bounds (`lem_most_n1`, `lem_most_n2`, `lem_most_n1_ceil`, `lem_most_n2_ceil`) and `mostBusyEvent` |
| `Papers/arxiv-2509.23918/StateSpaceCollapse.lean` | Heavy-traffic state-space collapse (`lem_ssc_sub`, `lem_ssc_sub_of_repaired`, `lem_ssc_super`, `lem_ssc_super_three`) |
| `Papers/arxiv-2509.23918/SteinMethod.lean` | Stein equation `steinSol`, derivative bounds `lemma_g_deriv_bound` and `lemma_g_second_deriv_bound`, generator error, iterative moment bounds |
| `Papers/arxiv-2509.23918/MainTheorems.lean` | Theorem 2 (`thm:main`) higher-moment bounds (`thm_main_sub`, `thm_main_super`) and `r = 1` corollaries |
| `Papers/arxiv-2509.23918/ZeroDelaySub.lean` | Theorem 1 (1) (`thm:zerodelay`): Sub-Halfin–Whitt `p_B`, `𝔼[W]`, `p_W` (`μ₁`-weighted & conditional), `IsBigO`, `Tendsto` |
| `Papers/arxiv-2509.23918/ZeroDelaySuper.lean` | Theorem 1 (2) (`thm:zerodelay`): Super-Halfin–Whitt `p_B`, `𝔼[W]`, `p_W` (`μ₁`-weighted & conditional), `IsBigO`, `Tendsto` |
| `Papers/arxiv-2509.23918/RegimeWitnesses.lean` | Strictly heterogeneous joint non-vacuity witnesses (`witness_subHW_*`, `witness_superHW_*`) for priority and strict-gap uniform routing |
| `Papers/arxiv-2509.23918/ErrataSubHW.lean` | Standard-Lean-axioms counterexamples for uniform tie-breaking (Note 1) and missing `Assumption 1` bounds (Note 2) |
| `Papers/arxiv-2509.23918/ErrataCondWaitTime.lean` | Standard-Lean-axioms counterexample for `𝔼[T_Q] < 𝔼[S]` on `N = 2, b = 5, μ = (3/2, 1/2), λ = 1/10` (Note 3) |

## Source-to-Lean Fidelity Table

| Source label (file:line) | Lean declaration(s) | Hypotheses: source vs Lean | Conclusion: source vs Lean | Definitions used | Fidelity rules checked | Verdict |
| :--- | :--- | :--- | :--- | :--- | :--- | :--- |
| Model & JFSQ CTMC (`lb_heter_arxiv226.tex:96-117`) | `QueueState`, `jfsqUniformProb`, `jfsqPriorityProb`, `IsJFSQRouting`, `jfsqRateKernel`, `isIrreducibleGenerator_jfsqRateKernel`, `jfsqStationary`, `eq_jfsqStationary` | Source assumes `N ≥ 1`, `b ≥ 1`, `λ > 0`, `μ_n > 0`; Lean takes `0 < N`, `0 < b` (irreducibility), `0 < lam`, `∀ n, 0 < μ n`, plus `IsJFSQRouting μ prob` for general routing. | Exact CTMC generator on `{0,…,b}^N`, irreducibility, unique strictly positive stationary measure, and permutation invariance under uniform tie-breaking (`jfsqStationary_uniform_perm_eq`). | `QueueState := Fin N → Fin (b + 1)` on canonical `ProbabilityTheory.jumpGenerator`, `IsJumpInvariant`, and `existsUnique_isJumpInvariant_of_irreducible`. | Verified joint satisfiability on arbitrary finite `N, b`; uniform vs lowest-index tie-breaking faithfully separated. | FAITHFUL |
| Performance metrics & Little's law (`lb_heter_arxiv226.tex:140-147, 537-566`) | `blockingProb`, `nonBlockedWaitProb`, `waitingProb`, `expectedWaitingTime`, `expectedServiceTime`, `expectedQueueingTime`, `expectedCondWaitTime`, `arrival_eq_expected_serviceRate`, `waitingJobs_flow_balance`, `lam_mul_nonBlockedWaitProb_le_mu_zero_mul_waitingJobs`, `inv_mu_zero_le_expectedCondWaitTime` | Same model parameters (`0 < N`, `1 ≤ b`, `0 < lam`, `∀ n, 0 < μ n`, `Antitone μ`, `IsJFSQRouting μ prob`); totalized divisions guarded by `blockingProb_lt_one` and `nonBlockedWaitProb_pos`. | Proves exact steady-state flow identity `λ N (1 - p_B) = ∑ μ_n ℙ(Q_n ≥ 1)` and `1 / μ_1 ≤ 𝔼[T_Q]` via `IsJumpInvariant` test functions, replacing the false `𝔼[T_Q] ≥ 𝔼[S]` claim of line 565 (disproved in `erratum_heterogeneous_condWaitTime_lt_serviceTime`). | `Measure.real` expectations over `jfsqStationary` and `jfsqRateKernel` generator identities. | Guarded division denominators; no toy surrogates; all constants match paper Section 2 & Section 3.4. | SOURCE_ERRATA_REPAIRED (see Formalization Notes) |
| Assumption 1 (`assumption: sub`, `lb_heter_arxiv226.tex:119-131`) | `SubHWAssumptions`, `SubHWAssumptionsRepaired`, `witness_subHW_assumptions` | `SubHWAssumptions` encodes lines 119–131 verbatim; `SubHWAssumptionsRepaired` adds `2 / N^α ≤ δ`, `2(r+1) / log N ≤ δ`, `2 / N^α ≤ ε`, and the residual-drift domination `hdrift_rep` shown necessary in `ErrataSubHW.lean`. | `erratum_subHW_missing_lower_bounds` and `erratum_subHW_missing_drift_bound` refute sufficiency of `SubHWAssumptions` alone; `SubHWAssumptionsRepaired` is jointly inhabited on strictly heterogeneous `subHWWitnessRates` (`witness_subHW_assumptions`). | 1-indexed descending rates `Antitone μ`, `∑ μ = N`, `∑_{< N₁} μ = (1 - δ) N`, `∑_{< N₂} μ = λ N`, `kSub`. | Jointly inhabited on `N = 2^160, α = 1/4, μ_0 = 2, μ_N = 1/2`; `SubHWAssumptions.hN_ssc_of_eps_lower` derives line 284 automatically. | SOURCE_ERRATA_REPAIRED (see Formalization Notes) |
| Assumption 2 (`assumption: super`, `lb_heter_arxiv226.tex:133-138`) | `SuperHWAssumptions`, `witness_superHW_assumptions` | Exact match to source Assumption 2: `1 < N`, `5 ≤ b`, `1 ≤ r`, `1/2 ≤ α < 1`, `0 < ε`, `Antitone μ`, `∑ μ = N`, `λ = 1 - N^{-α}`, `∑_{< N₂} μ = λ N`, and `μ₁ / ε ≤ N^{1-α} / (24 r b log² N)`. | No extra assumptions needed; `SuperHWAssumptions.hb_pow` and `SuperHWAssumptions.hlog_ge_two` derive all auxiliary scale bounds internally, and `witness_superHW_assumptions` proves joint non-vacuity. | Canonical `Real.rpow` and `Real.log` on `SuperHWAssumptions`. | Jointly inhabited on heterogeneous `superHWWitnessRates` (`N = 2^40, α = 1/2, μ_0 = 2, μ_N = 1/2`). | FAITHFUL |
| Lemma 5 (`TailBound`) & Remark 1 (`remark:lya`, `lb_heter_arxiv226.tex:668-698`) | `ProbabilityTheory.IsJumpInvariant.measureReal_ge_add_two_mul_le_of_drift`, `ProbabilityTheory.lyapunovDriftTailBound`, `lyapunovDriftTailBound_univ`, `lyapunovDriftTailBound_real` | Source assumes irreducible finite CTMC (`S`), nonnegative (or lower-bounded in Remark 1, `remark:lya`) `V`, `B > 0`, `γ > 0`, `δ ≥ 0`, `ν_max`, `q_max`; Lean proves it for any finite jump-invariant measure on real-valued `V` and arbitrary `B ∈ ℝ` without shifting. | Proves `μ({V ≥ B + 2 ν_max r}) ≤ (q_max ν_max / (q_max ν_max + γ))^{\lfloor r \rfloor} μ(S) + (δ / γ + 1) μ(Eᶜ)` cleanly in `PaperLib` under standard Lean axioms. | `ProbabilityTheory.jumpGenerator`, `IsJumpInvariant`, `MeasureTheory.Measure.real` on `[Fintype S] [MeasurableSingletonClass S]`. | Universe-polymorphic (`Type*`), paper-independent, accompanied by `Fin 4` nonempty-tail positive witness (`witness_birthDeathFinFour`) and `Fin 3` sharpness witness (`witness_drift_failure_fin_three`). | GENERALIZES |
| Lemma 1 (`lem:most n1`, `lb_heter_arxiv226.tex:229-234, 703-719`) | `idlePrefixCount`, `lem_most_n1_ceil`, `lem_most_n1` | Source states arbitrary JFSQ with `2 / N^α ≤ δ ≤ 1/2`, which fails under `jfsqUniformProb` (`erratum_uniform_violates_lem_most_n1_and_n2`). Repaired Lean lemmas require explicit prefix routing `hroute` (satisfied by `jfsqPriorityProb` or strict rate gap). | `lem_most_n1_ceil` proves exact threshold `1 + 2 ⌈4 log² N⌉`; `lem_most_n1` proves exact literal `1 - exp(-δ log² N) ≤ ℙ(idlePrefixCount N₁ Q ≤ 1 + 8 log² N)`. | `idlePrefixCount`, `jfsqPriorityProb_prefix_idle_eq_one`, `IsJFSQRouting.prefix_idle_eq_one_of_strict_gap`, `lyapunovDriftTailBound_real`. | Exact `1 + 8 log² N` threshold and exact `exp(-δ log² N)` tail proved cleanly across all `N ≥ 2`. | SOURCE_ERRATA_REPAIRED (see Formalization Notes) |
| Lemma 2 (`lem:most n2`, `lb_heter_arxiv226.tex:236-242, 721-743`) | `lem_most_n2_ceil`, `lem_most_n2`, `mostBusyEvent`, `prob_mostBusyEvent_compl_le_of_subHW` | Source states `μ_{N₂} ≤ √N / log N` under uniform JFSQ, which fails for `jfsqUniformProb` (`erratum_uniform_violates_lem_most_n1_and_n2`). Repaired Lean lemmas add prefix routing `hroute` (satisfied by `jfsqPriorityProb` or strict rate gap), combining both into `prob_mostBusyEvent_compl_le_of_subHW` for general `IsJFSQRouting`. | `lem_most_n2_ceil` proves tail `≤ exp(-ε log² N)`; `lem_most_n2` proves exact literal `1 - exp(-ε log² N) ≤ ℙ(idlePrefixCount N₂ Q ≤ 5 √N log N)`; `prob_mostBusyEvent_compl_le_of_subHW` bounds `ℙ(ℰ₀ᶜ) ≤ exp(-δ log² N) + exp(-ε log² N)`. | `idlePrefixCount`, `mostBusyEvent`, `lyapunovDriftTailBound_univ`, `lyapunovDriftTailBound_real`. | Exact `5 √N log N` threshold and literal `exp(-ε log² N)` tail proved cleanly for all `N ≥ 2`; no missing hypotheses on `SubHWAssumptionsRepaired`. | SOURCE_ERRATA_REPAIRED (see Formalization Notes) |
| Lemma 3 (`lem:SSC-sup`, `lb_heter_arxiv226.tex:279-288, 747-850`) | `subHWLyapunov`, `lem_ssc_sub`, `lem_ssc_sub_of_repaired` | Exact hypotheses of line 284 + `SubHWAssumptions` (`lem_ssc_sub`) for **any** `IsJFSQRouting μ prob` (uniform or priority); `lem_ssc_sub_of_repaired` derives line 284 from `SubHWAssumptionsRepaired`. | Proves `ℙ(subHWLyapunov ≥ (1 - 3 / (8 ν)) N^{1 - α}) ≤ exp(-2 r log N)` directly via `lyapunovDriftTailBound_real` with `ℰ = Set.univ` (avoiding the unstated `2(r+1) / log N ≤ δ` dependence of line 846). | `subHWLyapunov` on `totalWaitingJobs`, `totalBusyServers`, and `kSub`. | Jointly instantiated; arbitrary valid JFSQ tie-breaking preserved; no positive-shift artifact. | FAITHFUL |
| Lemma 4 (`lem:SSC-super`, `lb_heter_arxiv226.tex:295-305, 853-933`) | `superHWLyapunov`, `lem_ssc_super`, `lem_ssc_super_three` | Exact `SuperHWAssumptions` (`hsup`) and arbitrary `IsJFSQRouting μ prob` (note `hsup.hμ₁_bound` implies `12 r μ₁ log N ≤ N^{1 - α}`). | Proves the literal statement `ℙ(superHWLyapunov ≥ 3 c₁ N^{1 - α}) ≤ exp(-2 r log N)` (`lem_ssc_super_three`) via the sharper `(11/5) c₁` bound `lem_ssc_super` with `γ = 23 r μ₁ N^α log N`, repairing the appendix typos at lines 921–932. | `superHWLyapunov` on `totalWaitingJobs`, `totalBusyServers`, and `kSuper`. | Literal exponent `-2 r log N` and literal threshold `3 c₁ N^{1 - α}` both verified on `superHWWitnessRates`. | FAITHFUL |
| Stein's method & gradient bounds (Lemmas 6–7, `lemma:g'`, `lemma:g''`, `lb_heter_arxiv226.tex:314-368, 935-1055`) | `steinTestFun`, `steinSol`, `steinSolDeriv`, `steinSolSecondDeriv`, `lemma_g_deriv_bound`, `lemma_g_second_deriv_bound`, `jumpGenerator_steinSol_eq`, `stein_pointwise_generator_bound`, `stein_stationary_moment_step`, `iterative_moment_bound_sub`, `iterative_moment_bound_super` | `0 < N`, `r ≥ 1`, `α, η ∈ ℝ`; `lemma_g_deriv_bound` generalizes `[\eta - 2/N, \eta + 2/N]` to `x ≤ \eta + 2/N`, and `lemma_g_second_deriv_bound` uses `\eta < x`. | Rigorous `HasDerivAt` MVT and Taylor expansions, exact `jumpGenerator` formula, stationary coupling step, and closed-form geometric moment-recursion solvers for both regimes. | `HasDerivAt`, `Convex.mul_sub_le_image_sub_of_le_deriv`, piecewise MVT/Taylor bounds on `steinSol`. | All boundary points (`η`, `η + 1/N`) checked cleanly; no missing regularity assumptions. | GENERALIZES |
| Theorem 2 (1) & `r = 1` corollary (`thm:main`, `lb_heter_arxiv226.tex:167-176, 184-192, 371-473`) | `thm_main_sub`, `thm_main_sub_first_moment`, `thm_main_sub_priority`, `thm_main_sub_of_strict_gap` | Repaired Sub-Halfin–Whitt hypotheses `SubHWAssumptionsRepaired` under arbitrary prefix-prioritizing `IsJFSQRouting μ prob` (with `jfsqPriorityProb` and strict-gap `IsJFSQRouting` corollaries; line 169's "Assumptions 1 and 2" read per-regime). | Proves `𝔼[steinTestFun η r Q̄] ≤ 17 (2 k_{sub} r / N^{1 - α})^r` and `𝔼[Q̄] ≤ N₂ / N + (1 - 4/(k_{sub} ε)) N^{-α} + 34 k_{sub} / N^{1 - α}`. | `SubHWAssumptionsRepaired`, `IsJFSQRouting`, `lem_ssc_sub_of_repaired`, `prob_mostBusyEvent_compl_le_of_subHW`, `iterative_moment_bound_sub`. | Jointly instantiated on strictly heterogeneous `subHWWitnessRates` for both priority and uniform JFSQ (`witness_subHW_zero_delay_bounds*`). | SOURCE_ERRATA_REPAIRED (see Formalization Notes) |
| Theorem 2 (2) & `r = 1` corollary (`thm:main`, `lb_heter_arxiv226.tex:167-169, 178-183, 194-201, 474-514`) | `thm_main_super`, `thm_main_super_first_moment` | Exact `SuperHWAssumptions` (`hsup`) and arbitrary valid JFSQ routing `IsJFSQRouting μ prob` (uniform or priority). | Proves `𝔼[steinTestFun η r Q̄] ≤ 10 (2 r / N^{1 - α})^r` and `𝔼[Q̄] ≤ 1 + k_{super} log N / N^{1 - α} + 20 / N^{1 - α}`, fixing intermediate proof typos (`N^α`/`N^{1 - α}`, `32`/`64`). | `SuperHWAssumptions`, `lem_ssc_super_three`, `iterative_moment_bound_super`. | Literal constants `10` and `20` match paper statement (Theorem 2 (2)); jointly inhabited on `superHWWitnessRates`. | FAITHFUL |
| Theorem 1 (1): Sub-HW zero delay (`thm:zerodelay`, `lb_heter_arxiv226.tex:148-156, 519-581`) | `thm_zerodelay_sub_blockingProb`, `thm_zerodelay_sub_waitingJobs`, `thm_zerodelay_sub_expectedWaitingTime`, `thm_zerodelay_sub_waitingProb`, `thm_zerodelay_sub_waitingProb_of_condWaitTime_ge`, `thm_zerodelay_sub_isBigO`, `thm_zerodelay_sub_tendsto` | `SubHWAssumptionsRepaired` under arbitrary prefix-prioritizing `IsJFSQRouting μ prob` (covering `jfsqPriorityProb` and strict-gap `jfsqUniformProb`); `thm_zerodelay_sub_waitingProb` is unconditional (with explicit `μ₁` factor), while `thm_zerodelay_sub_waitingProb_of_condWaitTime_ge` takes `0 < c` and `c * 𝔼[S] ≤ 𝔼[T_Q]`. | Proves explicit non-asymptotic bounds on `p_B`, `𝔼[Q_W]`, `𝔼[W]`, and `p_W`, together with `IsBigO` at `1 / N^α + k_{sub} / N^{1 - α}` and `Tendsto ... (nhds 0)`. | `blockingProb`, `expectedWaitingTime`, `waitingProb`, `expectedServiceTime`, `expectedCondWaitTime`, `Asymptotics.IsBigO`, `Filter.Tendsto`. | Repaired for Notes 1–3; jointly instantiated for priority and uniform JFSQ (`witness_subHW_zero_delay_bounds*`); exact Little's law identities used throughout. | SOURCE_ERRATA_REPAIRED (see Formalization Notes) |
| Theorem 1 (2): Super-HW zero delay (`thm:zerodelay`, `lb_heter_arxiv226.tex:148-150, 158-165, 584-657`) | `thm_zerodelay_super_blockingProb`, `thm_zerodelay_super_waitingJobs`, `thm_zerodelay_super_expectedWaitingTime`, `thm_zerodelay_super_waitingProb`, `thm_zerodelay_super_waitingProb_of_condWaitTime_ge`, `thm_zerodelay_super_isBigO`, `thm_zerodelay_super_tendsto` | `SuperHWAssumptions` and arbitrary `IsJFSQRouting μ prob` for `p_B`, `𝔼[Q_W]`, `𝔼[W]`, and unconditional `μ₁`-weighted `p_W`; `thm_zerodelay_super_waitingProb_of_condWaitTime_ge` adds `c * 𝔼[S] ≤ 𝔼[T_Q]`, `2 / N^α ≤ ε`, `1 / log N ≤ ε`, and `N₂`-prefix routing. | Proves explicit bounds on `p_B`, `𝔼[Q_W]`, `𝔼[W]`, and `p_W`, plus `IsBigO` and `Tendsto ... (nhds 0)` for `α(m) ∈ [1/2, 1)` as `N(m) → ∞`. | Same canonical performance metrics plus `lem_ssc_super_three` and `lem_most_n2` (conditional form). | Jointly instantiated on strictly heterogeneous `superHWWitnessRates` (`witness_superHW_zero_delay_bounds`); literal constants reconciled. | SOURCE_ERRATA_REPAIRED (see Formalization Notes) |
| Non-vacuity & counterexample witnesses | `witness_subHW_assumptions`, `witness_subHW_heterogeneous`, `witness_subHW_zero_delay_bounds`, `witness_subHW_zero_delay_bounds_priority`, `witness_subHW_zero_delay_bounds_uniform`, `witness_superHW_assumptions`, `witness_superHW_heterogeneous`, `witness_superHW_zero_delay_bounds`, `erratum_uniform_routing_refutation`, `erratum_uniform_violates_lem_most_n1_and_n2`, `erratum_subHW_missing_lower_bounds`, `erratum_subHW_missing_drift_bound`, `erratum_heterogeneous_condWaitTime_lt_serviceTime` | Concrete finite systems (`N = 2`, `N = 2^40`, `N = 2^80`, `N = 2^160`) verified purely under standard Lean axioms. | Certifies non-vacuity of all assumption structures on strictly heterogeneous rates (`μ_0 = 2`, `μ_N = 1/2`), covers both priority and uniform JFSQ on strict-gap rates, and certifies all three source counterexamples. | `threeStepRate`, `jfsqPriorityProb`, `jfsqUniformProb`, `IsJFSQRouting`. | No toy `N = 1` or degenerate assumptions; all arithmetic inequalities verified in Lean without axioms. | FAITHFUL |

## Formalization Notes

This section records the statement discrepancies encountered while formalizing Xin Liu and Lei
Ying, *Zero-Waiting Load Balancing with Heterogeneous Servers in Heavy Traffic*
(`arXiv:2509.23918v1`, `lb_heter_arxiv226.tex`). Every
counterexample theorem below is verified under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`) on genuine `QueueState` CTMC carriers satisfying the paper's standing Section 2 model
(and, where applicable, regime) assumptions, and every downstream result is proved under the
corresponding repaired hypotheses.

### 1. Uniform Tie-Breaking Falsifies Prefix Routing and Lemmas 1 & 2 (`lem:most n1` & `lem:most n2`)

* **Source location**: `lb_heter_arxiv226.tex:107, 229–242, 705, 723` (Lemma 1 `lem:most n1`
  and Lemma 2 `lem:most n2`, `arXiv:2509.23918v1`).
* **Source claim**: Line 107 specifies that when multiple shortest-queue servers have tied highest
  service rates, JFSQ chooses one uniformly at random (`jfsqUniformProb`). The proofs at lines 705
  and 723 then claim that whenever at least one of the first $N_1$ (resp. $N_2$) servers is idle,
  an arrival necessarily joins one of those first $N_1$ (resp. $N_2$) servers.
* **Why the literal claim fails**: If identical service rates occur across the boundary at $N_1$ or
  $N_2$ (e.g., $\mu \equiv 1$), uniform tie-breaking splits arrivals evenly across all idle servers,
  giving total prefix routing probability strictly less than $1$ and allowing a linear fraction of
  idle servers in the fastest $N_1$ and $N_2$ groups in steady state.
* **Formalized counterexamples (`Papers/arxiv-2509.23918/ErrataSubHW.lean`)**:
  * `Papers.arxiv_2509_23918.erratum_uniform_subHW_assumptions` verifies that $N = 2^{160}$,
    $b = 5$, $r = 1$, $\alpha = 1/4$, $\varepsilon = \delta = 1/2$, $N_1 = 2^{159}$,
    $N_2 = 2^{160} - 2^{120}$, $\lambda = 1 - 2^{-40}$, and $\mu \equiv 1$ jointly satisfy every
    condition of `SubHWAssumptionsRepaired`.
  * `Papers.arxiv_2509_23918.erratum_uniform_routing_refutation` proves that at the empty state on
    this system, `jfsqUniformProb` assigns probability $1/2 < 1$ to the first $N_1$ idle servers
    and $1 - 2^{-40} < 1$ to the first $N_2$ idle servers.
  * `Papers.arxiv_2509_23918.erratum_uniform_violates_lem_most_n1_and_n2` proves that the
    stationary tail probabilities in both Lemma 1 (`lem:most n1`) and Lemma 2 (`lem:most n2`)
    fail under `jfsqUniformProb` (even with $\exp(\delta / 4)$ or $\exp(1 / 2)$ relaxation factors).
* **Formalized repair (`Model.lean`, `FastestServers.lean`)**:
  * Prefix routing and Lemmas `lem_most_n1`, `lem_most_n2` hold either under deterministic
    lowest-index tie-breaking `jfsqPriorityProb` (`isJFSQRouting_jfsqPriorityProb`,
    `jfsqPriorityProb_prefix_idle_eq_one`), or for any valid JFSQ rule satisfying a strict rate gap
    $\mu_{K-1} > \mu_K$ across the prefix cutoff (`IsJFSQRouting.prefix_idle_eq_one_of_strict_gap`).
  * By contrast, the Super-Halfin–Whitt state-space collapse (`lem_ssc_super`,
    `lem_ssc_super_three`), moment bounds (`thm_main_super`), and blocking/waiting-time bounds
    (`thm_zerodelay_super_blockingProb`, `thm_zerodelay_super_waitingJobs`,
    `thm_zerodelay_super_expectedWaitingTime`, `thm_zerodelay_super_waitingProb`) hold for
    **every** valid JFSQ policy `IsJFSQRouting μ prob`, including `jfsqUniformProb`.

### 2. Unstated Scale and Drift Side Conditions in Assumption 1 (`assumption: sub`)

* **Source location**: `lb_heter_arxiv226.tex:119–131, 230, 284, 409–412, 576, 846–849` (`arXiv:2509.23918v1`).
* **Source claim**: Assumption 1 (`assumption: sub`, `SubHWAssumptions`) assumes
  $\alpha \in (0, 1/2)$, $b \ge 5$, $r \ge 1$, $\max\{2(r+1)/\log N,\, 27(r+1)b\log N /
  N^{0.25-0.5\alpha}\} \le \varepsilon \le 0.5$, and
  $\mu_1 / \varepsilon^2 \le N^{1-\alpha} / (64 b (2\log^2 N + 3))$. Subsequent Sub-Halfin–Whitt
  proofs invoke three additional conditions not implied by Assumption 1:
  1. $2 / N^\alpha \le \varepsilon$ (`:576, 849`) and $\exists \delta \in [2 / N^\alpha, 1/2]$
     (`:230, 710`);
  2. $2(r + 1) / \log N \le \delta$ (`:846`, required to dominate $\exp(-\delta \log^2 N)$ by
     $\exp(-2(r+1)\log N)$); and
  3. the residual-drift domination inequality at `:412`:
     $N^{1-\alpha} \ge \frac{16\nu}{\varepsilon}\bigl(\mu_{N_2} + \mu_1(2\log^2 N + 1) +
     3\mu_{N_1}\sqrt{N}\log N\bigr)$ (or its $1 + 8\log^2 N$ / $5\sqrt{N}\log N$ counterpart
     `hdrift_rep` matching the constants of `lem:most n1` and `lem:most n2`).
* **Formalized counterexamples (`Papers/arxiv-2509.23918/ErrataSubHW.lean`)**:
  * `Papers.arxiv_2509_23918.erratum_subHW_missing_lower_bounds` exhibits a concrete system
    ($N = 2^{80}$, $b = 5$, $r = 1$, $\alpha = 1/80$, $\varepsilon = 1/2$, $\mu \equiv 1$)
    satisfying all hypotheses of `SubHWAssumptions` where $2 / N^\alpha = 1 > 1/2 = \varepsilon$
    and no $\delta \in [2 / N^\alpha, 1/2]$ exists.
  * `Papers.arxiv_2509_23918.erratum_subHW_missing_drift_bound` exhibits a three-tier
    heterogeneous system `erratumDriftRates` ($N = 2^{160}$, $b = 5$, $r = 1$, $\alpha = 1/4$,
    $\varepsilon = 1/4$, $\delta = 1/2$, $N_1 = 2^{66}$, $N_2 = 2^{160} - 2^{122}$, $\mu_n = 2^{93}$
    for $n \le N_1$, $\mu_n = 1/4$ for $n > N_2$) satisfying `SubHWAssumptions` together with
    $2 / N^\alpha \le \varepsilon$, $2 / N^\alpha \le \delta$, and $2(r+1)/\log N \le \delta$, yet
    strictly violating both the drift domination bound at `:412` and its repaired counterpart
    `hdrift_rep`.
  * Note also that Lemma 3 (`lem:SSC-sup`, `:284`) adds
    $N^{1-2\alpha} \ge \frac{128(r+1)(b-1)^2\mu_{N_2}\log N}{\varepsilon^2}$ outside
    Assumption 1 (`assumption: sub`); `SubHWAssumptions.hN_ssc_of_eps_lower` (`Metrics.lean`)
    proves that this inequality *is* derivable automatically once $2 / N^\alpha \le \varepsilon$ is
    supplied.
* **Formalized repair (`Metrics.lean`, `RegimeWitnesses.lean`)**: `SubHWAssumptionsRepaired` extends
  `SubHWAssumptions` with `hδ_lower`, `hδ_log_rep`, `hε_lower`, and `hdrift_rep`. It is jointly
  inhabited on the strictly heterogeneous system `witness_subHW_assumptions` ($N = 2^{160}$,
  $\mu_1 = 2$, $\mu_N = 1/2$), which satisfies the full `thm_main_sub` and `thm_zerodelay_sub_*`
  pipeline under both priority and uniform JFSQ routing (`witness_subHW_zero_delay_bounds`).

### 3. $\mathbb{E}[T_Q] \ge \mathbb{E}[S]$ Does Not Hold Under Heterogeneous Service Rates

* **Source location**: `lb_heter_arxiv226.tex:565, 642` (and `:643–649`, `arXiv:2509.23918v1`), in
  the proofs of the waiting probability $p_{\mathcal{W}}$ bounds of Theorem 1 (`thm:zerodelay`).
* **Source claim**: Line 565 asserts $\mathbb{E}[T_Q] \ge \mathbb{E}[S]$, where $T_Q$ is the
  queueing time before entering service for non-blocked waiting jobs
  ($\lambda N p_{\overline{\mathcal{W}}} \mathbb{E}[T_Q] = \mathbb{E}[Q_{\mathcal{W}}]$) and $S$
  is the service time of admitted jobs
  ($\lambda N (1 - p_{\mathcal{B}}) \mathbb{E}[S] = \mathbb{E}[\sum_{n=1}^N \mathbb{I}(Q_n \ge 1)]$),
  and line 642 applies the same inequality to deduce
  $p_{\overline{\mathcal{W}}} \le (1 - p_{\mathcal{B}}) \mathbb{E}[Q_{\mathcal{W}}] / \mathbb{E}[\sum_{n=1}^N \mathbb{I}(Q_n \ge 1)]$.
* **Why the literal claim fails**: Under heterogeneous service rates, fast servers process a much
  larger share of all arrivals while arrivals routed to busy queues wait behind jobs whose
  remaining service-rate distribution differs from the unconditional arrival-weighted service rate;
  in fact, $\mathbb{E}[T_Q] < \mathbb{E}[S]$ can hold strictly.
* **Formalized counterexample (`Papers/arxiv-2509.23918/ErrataCondWaitTime.lean`)**:
  * `Papers.arxiv_2509_23918.erratum_heterogeneous_condWaitTime_lt_serviceTime` proves that for
    $N = 2$, $b = 5$, $\mu = (3/2, 1/2)$, $\lambda = 1/10$, and **every** valid JFSQ routing
    policy `IsJFSQRouting μ prob`, exact stationary global balance gives
    $\mathbb{E}[T_Q] < \mathbb{E}[S]$ ($\approx 0.79076 < 0.80808$).
  * Additionally, the Super-Halfin–Whitt bound for $p_{\mathcal{W}}$ at `:643–649` invokes Lemma 2
    (`lem:most n2`) and hence relies on prefix routing to idle servers in $\{1, \dots, N_2\}$
    together with $\varepsilon \ge 2/N^\alpha$ and $\varepsilon \ge 1/\log N$.
* **Formalized repairs (`Metrics.lean`, `ZeroDelaySub.lean`, `ZeroDelaySuper.lean`)**:
  1. **Unconditional repair (explicit $\mu_1$ factor)**: Every job in a waiting buffer waits behind
     at least the job currently in service at that server, whose rate is at most $\mu_1$. Thus
     `inv_mu_zero_le_expectedCondWaitTime` proves $1 / \mu_1 \le \mathbb{E}[T_Q]$ and
     `lam_mul_nonBlockedWaitProb_le_mu_zero_mul_waitingJobs` proves
     $\lambda N p_{\overline{\mathcal{W}}} \le \mu_1 \mathbb{E}[Q_{\mathcal{W}}]$, yielding the
     unconditional waiting-probability bounds `thm_zerodelay_sub_waitingProb` and
     `thm_zerodelay_super_waitingProb` (and the same asymptotic $O(\cdot)$ rates in
     `thm_zerodelay_sub_isBigO` / `thm_zerodelay_super_isBigO` whenever $\mu_1$ stays uniformly
     bounded).
  2. **Conditional $\mu_1$-free repair**: Assuming $c\,\mathbb{E}[S] \le \mathbb{E}[T_Q]$ for a
     constant $c > 0$ (and in Super-HW, prefix routing to $N_2$ plus $2/N^\alpha \le \varepsilon$,
     $1/\log N \le \varepsilon$), `thm_zerodelay_sub_waitingProb_of_condWaitTime_ge` and
     `thm_zerodelay_super_waitingProb_of_condWaitTime_ge` recover the $\mu_1$-free $p_{\mathcal{W}}$
     bounds.

### 4. Proof-Display and Constant Notes (Statements Preserved)

The following typographical or proof-presentation discrepancies in `lb_heter_arxiv226.tex`
(`arXiv:2509.23918v1`) do not falsify the main theorem statements (each corresponding target
statement is proved in full):

1. **Per-regime interpretation of `Assumption 1` and `Assumption 2` (`:149, 169`)**:
   Theorem 1 (`thm:zerodelay`) and Theorem 2 (`thm:main`) say *"satisfy Assumptions 1 and 2"*, meaning
   Assumption 1 ($\alpha \in (0, 1/2)$) in part (1) and Assumption 2 ($\alpha \in [1/2, 1)$) in
   part (2). The formalization states both regimes separately (`thm_main_sub` / `thm_main_super`,
   `thm_zerodelay_sub_*` / `thm_zerodelay_super_*`).
2. **Appendix proof display of Lemma 4 (`lem:SSC-super`, `:295–305, 921–932`)**:
   The lemma statement $\mathbb{P}(V(Q) \ge 3 c_1 N^{1-\alpha}) \le \exp(-2r\log N)$ at
   `:302–303` holds as stated (`lem_ssc_super` with $(11/5) c_1$ and `lem_ssc_super_three` with
   literal $3 c_1$). Only the appendix derivation (`:925–931`) contains sign/factor typos
   (a negative exponent at `:925`, missing factor $2$ at `:931`, and $\gamma$ using $24$ rather than
   $23$), which the formalization resolves directly using $\gamma = 23 r \mu_1 N^\alpha \log N$ and
   step $r_{\text{step}} = \frac{3}{5} c_1 N^{1-\alpha}$.
3. **Minor constant and exponent typos in intermediate proof lines**:
   * `:415` writes $\frac{\epsilon}{16 N^\alpha}$ omitting $\nu$, corrected to $\frac{\epsilon}{16\nu}$
     on `:416`;
   * `:480, 488` and `:598–655` swap $N^{1-\alpha}$ and $N^\alpha$ in several intermediate displays
     of the Super-HW SSC event / $\eta$ formula (whereas Theorem 2 (2) (`thm:main`) at `:181` has
     the correct $\eta = 1 + k_{\mathrm{super}}\log N / N^{1-\alpha}$);
   * `:589, 606` write $32 / 64$ instead of $10 / 20$ from Theorem 2 (2) (`thm:main`, `:181, 197`);
   * `:978–1032` treat boundary smoothness and the factor $2^{r+2}$ vs $2^{r+1}$ across `:352` and
     `:1032`, proved explicitly via piecewise MVT/Taylor estimates in `SteinMethod.lean`.
