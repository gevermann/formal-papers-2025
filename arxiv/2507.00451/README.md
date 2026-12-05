# Best Agent Identification for General Game Playing (`arXiv:2507.00451v1`)

Formalization in Lean 4 of Matthew Stephenson, Alex Newcombe, Éric Piette, and Dennis J.N.J.
Soemers, *Best Agent Identification for General Game Playing*, `arXiv:2507.00451v1`
(`access.tex`, IEEE Access, DOI `10.1109/ACCESS.2026.3685576`),
under namespace `Papers.arxiv_2507_00451`.

## Formalization Notes

All notes below refer to the compiled source of Matthew Stephenson, Alex Newcombe, Éric Piette,
and Dennis J.N.J. Soemers, *Best Agent Identification for General Game Playing*, `arXiv:2507.00451v1`
(`access.tex`).

1. **Conditional Hoeffding Step Under Adaptive Sampling (`Appendix D`, `access.tex:824–830`, Proof of `Lemma 1`)**
   - *Source statement*: To establish $\Pr(\mathcal{E}) \ge 1 - \delta$, the proof conditions on the
     data-dependent pull count $T_{m,k}(t) = n$ and applies Hoeffding's inequality to the
     conditional probability:
     $$\Pr\!\left(|\hat{\mu}_{m,k}(t) - \mu_{m,k}| > \sqrt{\frac{\log(2/\delta_{m,k,t})}{2n}} \,\middle|\, T_{m,k}(t) = n\right) \le \delta_{m,k,t}.$$
   - *Discrepancy*: Under an adaptive sampling policy $I$, the event $\{T_{m,k}(t) = n\}$ can depend
     on previously observed samples from $(m, k)$, so conditioning on $\{T_{m,k}(t) = n\}$ need not
     preserve i.i.d. sampling or satisfy the conditional Hoeffding bound.
   - *Counterexample (`Papers.arxiv_2507_00451.exists_adaptive_condProb_hoeffding_gt_pacAlphaAdapt` in `Counterexamples.lean`)*:
     On a unit-bounded i.i.d. fair-coin Bernoulli environment ($M = 1$, $K = 2$,
     $\mu_{0,0} = \mu_{0,1} = 1/2$, $\delta = 1/2$) with $n = 20$ and $t = 40$, consider the causal
     policy that pulls arm $(0, 0)$ for the first $20$ rounds and switches exclusively to $(0, 1)$
     from round $21$ onward if and only if $\hat{\mu}_{0,0}(20) = 1$. Then
     $\Pr(T_{0,0}(40) = 20) = 2^{-20} > 0$, $\beta_{0,0}(40) < 1/2$, and on $\{T_{0,0}(40) = 20\}$
     we identically have $|\hat{\mu}_{0,0}(40) - \mu_{0,0}| = 1/2 > \beta_{0,0}(40)$, giving
     conditional exceedance probability $1 > \delta_{0,0,40}$.
   - *Repair (`Papers.arxiv_2507_00451.prob_uniformCoverageEvent_ge` in `PACGuarantee.lean`)*:
     The stated conclusion $\Pr(\mathcal{E}) \ge 1 - \delta$ of Lemma 1 holds unconditionally for
     every (even arbitrary adaptive) selection trajectory by instead taking a union bound over
     deterministic sample counts $1 \le n \le t$ of the underlying i.i.d. sample stream and using the
     monotonicity $\beta_{m,k,n}(n) \le \beta_{m,k,t}(n)$ for $n \le t$.

2. **Zero-Pull Boundary of the Literal PAC Formula (`Section 3.3.6`, `access.tex:275–281`, `Equation (5)` & `Appendix D`, `access.tex:795–796`, `Equation (11)`, `Lemma 1`)**
   - *Source statement*: For $T_{m,k}(t) = 0$, the literal PAC formula defines
     $\beta_{m,k}(t) = \sqrt{\log(2 / \delta_{m,k,t}) / 2}$ with $[L_{m,k}(t), U_{m,k}(t)] =
     [\max(0, \hat{\mu}_{m,k}(t) - \beta_{m,k}(t)), \min(1, \hat{\mu}_{m,k}(t) + \beta_{m,k}(t))]$
     (at $\hat{\mu}_{m,k}(t) = 0$), and Lemma 1 asserts $\Pr(\mathcal{E}) \ge 1 - \delta$ over all
     $t \ge 1$, $m$, $k$.
   - *Discrepancy*: An unpulled arm at round $t = 1$ ($\hat{\mu}_{m,k}(1) = 0$, $T_{m,k}(1) = 0$)
     has $U_{m,k}(1) = \min(1, \beta_{m,k}(1)) < 1$ whenever $\beta_{m,k}(1) < 1$, i.e., whenever
     $\delta > \pi^2 M K / (3 e^2) \approx 0.445 M K$. When $M K \le 2$ and
     $\delta \in (\pi^2 M K / (3 e^2), 1)$, an unpulled arm with $\mu_{m,k} = 1$ violates
     $\mu_{m,k} \in [L_{m,k}(1), U_{m,k}(1)]$ deterministically ($\Pr(\mathcal{E}) = 0 < 1 - \delta$).
   - *Counterexample (`Papers.arxiv_2507_00451.exists_prob_uniformCoverageEventRaw_lt_one_sub_delta` in `PACGuarantee.lean`)*:
     For $M = 1$, $K = 2$, $\delta = 19 / 20$, and deterministic unit reward on arm $(0, 1)$, pulling
     arm $(0, 0)$ at round $1$ gives $T_{0,1}(1) = 0$, $\beta_{0,1}(1) < 1$, and
     $U_{0,1}(1) < 1 = \mu_{0,1}$, so $\Pr(\mathcal{E}_{\mathrm{raw}}) = 0 < 1 - 19/20$.
   - *Repair (`PACGuarantee.lean`)*: Lemma 1 holds for all $\delta > 0$ under Section 4's `(0, 1)`
     zero-pull convention (`prob_uniformCoverageEvent_ge`), under 1-pull initialization
     (`prob_uniformCoverageEventRaw_ge_of_pos_pulls`), or under the literal formula whenever
     $\delta \le \pi^2 K_{\mathrm{total}} / (3 e^2)$ (`prob_uniformCoverageEventRaw_ge_of_delta_le`,
     which automatically covers all $\delta \in (0, 1]$ whenever $K_{\mathrm{total}} \ge 3$).

3. **Unpulled-Arm Selection Priority Under Section 4's `(0, 1)` Convention (`Section 4`, `access.tex:339`, `Algorithm 1`)**
   - *Source statement*: Section 4 (`access.tex:339`) states: *"it is assumed that the chosen
     confidence interval always returns the maximal range $(0,1)$ when $n$ is zero, meaning that any
     arm that has not yet been pulled at least once (i.e., $T_{mk} = 0$) is always the preferred
     selection choice."*
   - *Discrepancy*: In Algorithm 1, when a pulled arm in bandit $m$ achieves empirical
     mean $\hat{\mu}_m^\star = 1$ (e.g., after a single win $X_{m,0}(0) = 1$), any unpulled arm
     $k$ in the same bandit has $\hat{\mu}_{m,k} = 0 < 1 = \hat{\mu}_m^\star$ and confidence
     bounds $(0, 1)$, giving regret change potential
     $\Delta_{m,k} = b^+_{m,k} - \hat{\mu}_m^\star = 1 - 1 = 0$, whereas the pulled best arm
     $(m, 0)$ has $\Delta_{m,0} = \hat{\mu}_m^\star - b^-_{m,0} = 1 - b^-_{m,0} > 0$ (for Wilson
     score with $\alpha \in (0, 1)$, $b^-_{m,0} = 1 / (1 + z_{\alpha/2}^2) < 1$). Even more
     generally across $M \ge 2$ bandits, once arm $(0, 0)$ produces strictly positive rewards
     $X_{0,0}(s) > 0$, bandit $1$ has $\hat{\mu}_1^\star = 0$ and every unpulled arm in bandit $1$
     has bounds $(0, 1)$ and $\hat{\mu}_{1,k} = 0 = \hat{\mu}_1^\star$, hitting the best-arm
     branch $\Delta_{1,k} = \hat{\mu}_1^\star - 0 = 0$, while bandit $0$'s empirical winner
     satisfies $0 < \hat{\mu}_0^\star \le 1$ and $b^-_{0,k^\star} < \hat{\mu}_0^\star$, so
     $\Delta_{0,k^\star} > 0$ and bandit $1$ receives zero pulls forever. (Section 5.3 avoids this by
     initializing every game-agent pair with one trial before running Algorithm 1, formalized in
     `RCPPACInit.lean` and verified to halt almost surely in `SeparatedWitness.lean`.)
   - *Counterexamples (`Counterexamples.lean`)*:
     - `Papers.arxiv_2507_00451.wilson_rcp_repulls_pulled_winner_over_unpulled`: for $M = 1$,
       $K = 2$, any $\alpha \in (0, 1)$, and any $[0, 1]$-valued reward stream with $X_{0,0}(0) = 1$,
       after round $1$ arm $(0, 1)$ remains unpulled ($T_{0,1}(1) = 0$, bounds $(0, 1)$) with
       $\Delta_{0,1} = 0$, while pulled arm $(0, 0)$ has $\Delta_{0,0} > 0$, so Algorithm 1 selects
       $(0, 0)$ again at round $2$.
     - `Papers.arxiv_2507_00451.wilson_rcp_never_pulls_second_bandit`: for $M = 2$, any
       arm-count profile $K : \mathrm{Fin}\,2 \to \mathbb{N}$ with $K(0), K(1) \ge 1$, any
       $\alpha \in (0, 1)$, and any $[0, 1]$-valued reward stream with $X_{0,0}(s) > 0$ for all $s$,
       zero-initialized Wilson `RCP` selects bandit $0$ at every round $t \ge 0$, so every arm in
       bandit $1$ receives $0$ pulls for all $t$.

*(Note: Equation (3) in Section 3.3.3 omits the standard indicator boundary handling at
$\hat{x} = 0$ and $\hat{x} = n$ where a Beta shape parameter vanishes; `clopperPearsonInterval`
incorporates the standard endpoint values $0$ and $1$ there, matching `clopperPearsonInterval_of_interior`
on $0 < \hat{x} < n$.)*

## Source & Attribution

- **Title**: *Best Agent Identification for General Game Playing*
- **Author(s)**: Matthew Stephenson, Alex Newcombe, Éric Piette, Dennis J.N.J. Soemers
- **Copyright**: Copyright © 2026 Matthew Stephenson, Alex Newcombe, Éric Piette, Dennis J.N.J. Soemers (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2507.00451 (`arXiv:2507.00451v1`); arXiv cs.LG (2026); DOI `10.1109/ACCESS.2026.3685576`
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

All mathematical definitions, inequalities, algorithm specifications, and fixed-confidence PAC
results in `arXiv:2507.00451v1` are verified under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`), with zero custom axioms, external pillar axioms, or
open-conjecture assumptions:

- **Problem Setup (Section 2 & Section 3.3)**: Multi-bandit environments `MultiBanditEnv` with
  bandit-specific arm counts `K m`, `[0, 1]` reward normalization, pull counts `pullCount`,
  sample/empirical means, incremental mean update identity, simple regret `simpleRegret`,
  multi-optimal-arm average probability of error `avgProbError`, comparison with unique-arm error
  `avgProbErrorUnique`, expected simple regret bound, and the Bhatia–Davis variance inequality
  `Var[X; P] ≤ P[X] * (1 - P[X])`.
- **Confidence Intervals (Section 3.3.1–3.3.6)**: Normal critical value `normalCrit` (`gaussianReal`
  quantile), Wilson score, Jeffreys Beta-quantile interval, boundary-guarded Clopper–Pearson
  interval, Agresti–Coull interval, Bernoulli KL-UCB interval (`InformationTheory.binaryKL` with
  Binary Pinsker comparison to Hoeffding bounds), and adaptive Hoeffding-style PAC interval.
- **Regret Change Potential Algorithm (Section 4 & Section 5.1)**: Algorithm 1 (`regretChangePotential`,
  `rcpPullSeq`), unique-best-arm equivalence with index-based branching, monotonicity under interval
  widening, incremental-to-batch equivalence, stop-anytime prefix invariance and resumption, dynamic
  bandit/arm insertion, round-independent `O(1)` update invariance, and the Uniform Bandit
  Selection variant (`uniformBanditRCPSeq`).
- **Fixed-Confidence PAC Guarantee (`PACGuarantee`, `RCPPAC`, `RCPPACInit`)**: Two-sided `[0, 1]`
  Hoeffding inequality, Basel budget sum, adaptive anytime uniform coverage (`≥ 1 - δ`),
  confidence-separation stopping rule `IsSeparatedAt` and first-hitting stopping time
  `pacStoppingTime`, familywise error bound (`≤ δ`), average probability of error bound (`≤ δ`),
  zero-regret probability (`≥ 1 - δ`), and expected simple regret bound (`≤ bound * δ`), wired
  into both zero-initialized `RCP + PAC` (`rcpPAC_*`) and Section 5.3's 1-pull-initialized
  `RCP + PAC` (`rcpPACInit_*`).
- **Non-Vacuity Witnesses & Boundary Counterexamples (`Witnesses`, `SeparatedWitness`,
  `Counterexamples`)**: Infinite-product multi-bandit non-vacuity witness
  `ggpDemo_rcpPAC_nonvacuous`, almost-sure finite-time halting and joint non-vacuity witness
  `ggpSeparatedDemo_rcpPACInit_nonvacuous` (verified for every `δ ∈ (0, 1)` on unequal-arm
  scaled-Bernoulli environment `ggpSepEnv`), and genuine-carrier counterexamples documented in
  `## Formalization Notes`.

Empirical experiments, GVGAI and Ludii benchmark evaluations, Table 1 hyperparameter sweeps, and
Figures 1–30 in Sections 5–6 and Appendices A–C are empirical simulations outside the formal
theorem scope.

## Module Map

| Module | Contents |
|:--- |:--- |
| [Papers/arxiv-2507.00451.lean](Papers/arxiv_2507_00451/) | Top-level umbrella module exporting all paper modules |
| [ProblemSetup.lean](Papers/arxiv_2507_00451/ProblemSetup.lean) | Multi-bandit setup, `K m`, multiple optimal arms, `simpleRegret`, `avgProbError`, Bhatia–Davis inequality |
| [ConfidenceIntervals.lean](Papers/arxiv_2507_00451/ConfidenceIntervals.lean) | `normalCrit`, Wilson, Jeffreys, Clopper–Pearson, Agresti–Coull, and KL-UCB intervals |
| [RCP.lean](Papers/arxiv_2507_00451/RCP.lean) | Regret Change Potential (`Algorithm 1`), incremental/stop-anytime/dynamic properties, Uniform Bandit variant |
| [PACGuarantee.lean](Papers/arxiv_2507_00451/PACGuarantee.lean) | Adaptive PAC interval, Hoeffding + Basel union bound, Lemma 1 (`uniformCoverageEvent`), separation stopping guarantee |
| [RCPIntegration.lean](Papers/arxiv_2507_00451/RCPIntegration.lean) | Six CI estimators wired into `RCP`, round-independent invariance, `α`-monotonicity, Wilson `RCP` execution |
| [RCPPAC.lean](Papers/arxiv_2507_00451/RCPPAC.lean) | Measurability and end-to-end fixed-confidence PAC guarantees for zero-initialized `RCP + PAC` |
| [RCPPACInit.lean](Papers/arxiv_2507_00451/RCPPACInit.lean) | Section 5.3 1-pull initialization trajectory (`rcpPACInitPullSeq`), positivity, batch equivalence, and `rcpPACInit_*` guarantees |
| [Witnesses.lean](Papers/arxiv_2507_00451/Witnesses.lean) | `Measure.infinitePi` Bernoulli/scaled-Bernoulli streams, `n^{-1/4}` rate bound, `ggpDemo_rcpPAC_nonvacuous`, `ggpSepEnv` |
| [SeparatedWitness.lean](Papers/arxiv_2507_00451/SeparatedWitness.lean) | Almost-sure finite-time separation halting and joint witness `ggpSeparatedDemo_rcpPACInit_nonvacuous` |
| [Counterexamples.lean](Papers/arxiv_2507_00451/Counterexamples.lean) | Adaptive conditional Hoeffding counterexample and Wilson `RCP` zero-pull starvation counterexamples |
