# Formalization of `arXiv:2510.09084`

Lean 4 formalization of *Approximately Bisubmodular Regret Minimization in Billboard and Social
Media Advertising* (`arXiv:2510.09084`) by Dildar Ali, Suman Banerjee, and Yamuna Prasad,
verified under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`).

All sound definitions, influence-model theorems, NP-hardness and constant-factor
inapproximability results, Lovász extension and Projected Subgradient Method (PGM) guarantees,
and complexity bounds are formally proved in `namespace Papers.arxiv_2510_09084`. Two key
claims in the source preprint—Proposition `Prop:3` (`main.tex:334-336`) and the unnamed
Section 3.2 ABLS approximation guarantee (`main.tex:595-599`)—do not hold as stated under the
paper's standing hypotheses and are formally refuted under standard Lean axioms (see
[Refuted Key Results](#refuted-key-results) and [Formalization Notes](#formalization-notes)).

## Source & Attribution

- **Title**: *Approximately Bisubmodular Regret Minimization in Billboard and Social Media Advertising*
- **Author(s)**: Dildar Ali, Suman Banerjee, Yamuna Prasad
- **Copyright**: Copyright © 2024–2025 the author(s)
- **Source**: https://arxiv.org/abs/2510.09084v1 (`arXiv:2510.09084v1`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and this `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Refuted Key Results

- **Proposition `Prop:3` (`main.tex:334-336`, `arXiv:2510.09084`)** — Claims that individual
  advertiser regret $\mathcal{R}(\mathcal{S}, \mathcal{P})$ is non-negative, monotonically
  non-increasing, and $\mathcal{O}(\varepsilon)$-approximately bisubmodular; refuted under
  standard Lean axioms by `Papers.arxiv_2510_09084.prop3_refuted_unbounded_violation_at_eps_zero`
  (unbounded violation even at $\rho = 0$, $\varepsilon = 0$, $\delta = 0$),
  `Papers.arxiv_2510_09084.prop3_refuted_no_linear_bound` (no universal $O(\varepsilon)$
  constant), and `Papers.arxiv_2510_09084.advertiserRegret_not_antitone_of_delta_pos`
  (antitonicity fails for every $\delta \in (0, 1]$), with standing-hypothesis non-vacuity
  witnessed by `Papers.arxiv_2510_09084.combined_model_nonvacuous` and valid components proved
  in `Papers.arxiv_2510_09084.advertiserRegret_nonneg`,
  `Papers.arxiv_2510_09084.advertiserRegret_antitone_of_delta_zero`,
  `Papers.arxiv_2510_09084.log_card_isApproxBisubmodular_zero`,
  `Papers.arxiv_2510_09084.min_const_isApproxBisubmodular`, and
  `Papers.arxiv_2510_09084.neg_advertiserRegret_isApproxBisubmodular_of_delta_zero`.
  Downstream results not formalized (depend on refuted `Prop:3`): None (Section 2.7 hardness uses
  `Def:Combine_Regret_Model` directly, and Section 3 theorems hypothesize approximate
  bisubmodularity abstractly on $\mathcal{R}$).

- **Unnamed Section 3.2 ABLS Approximation Guarantee (`main.tex:595-599`, `arXiv:2510.09084`)** —
  Claims that for any non-negative, monotonically non-increasing, $\varepsilon$-approximately
  bisubmodular $\mathcal{R}$ and advertisers with budgets $\mathcal{K}_i$, Algorithm `Algo:ABLS`
  returns an allocation satisfying
  $\sum_{i=1}^n \mathcal{R}(\mathcal{S}_i, \mathcal{P}_i) \le \mathrm{OPT} + \varepsilon \cdot n \cdot \mathcal{K}_{\max}$;
  refuted under standard Lean axioms by
  `Papers.arxiv_2510_09084.theorem_abls_guarantee_refuted_budget` ($n = 1$, $\varepsilon = 0$,
  exact modular $\mathcal{R}$, budget knapsack obstruction refuting both `ablsInfluence` at
  `main.tex:555-562` and `ablsCost` at `main.tex:604` with $9 > 9/2 + 0$) and
  `Papers.arxiv_2510_09084.theorem_abls_guarantee_refuted_multi_advertiser` ($n = 2$,
  $\varepsilon = 0$, exact `0`-approximately bisubmodular $\mathcal{R}(S, P) = 10 - (|S|+|P|)^2$,
  non-binding unit costs with $K_i = 10 > 3$, yielding $18 > 11 + 0$), with standing-hypothesis
  non-vacuity witnessed by `Papers.arxiv_2510_09084.abls_standing_hypotheses_nonvacuous`.
  Downstream results not formalized (depend on refuted Section 3.2 ABLS approximation theorem):
  None (it is the final theoretical claim of `arXiv:2510.09084`).

## Formalization Notes

All discrepancies below pertain to compiled statements in `main.tex`
(`arXiv:2510.09084`), verified under standard Lean axioms:

1. **Proposition `Prop:ApproxPsi` (`main.tex:263-309`):**
   The statement writes $\varepsilon = \rho \cdot \max_{u \in \mathcal{U}} \mathrm{Pr}(u, b) \cdot \sum_{v \in \mathcal{H}} \mathrm{Pr}'(u, v)$, which omits summing over $u \in \mathcal{U}$
   (unlike the proof's $|\mathcal{U}|$ factor at `main.tex:305`) and retains a free variable $b$
   that vanishes if $\mathrm{Pr}(u, b) = 0$ when adding a seed node. Both literal formulas are
   refuted by `Papers.arxiv_2510_09084.prop_approxPsi_literal_eps_false` and
   `Papers.arxiv_2510_09084.prop_approxPsi_literal_eps_seed_false`. The sharp repaired
   uniform bound $\varepsilon = \rho \sum_{u \in \mathcal{U}} \sum_{v \in \mathcal{H}} \mathrm{Pr}'(u, v)$
   (and the sharper $(\alpha, \beta)$ slot-marginal bound matching `main.tex:305`) are proved in
   `Papers.arxiv_2510_09084.interaction_marginal_slot_ge`,
   `Papers.arxiv_2510_09084.interaction_marginal_seed_ge`,
   `Papers.arxiv_2510_09084.interaction_isApproxBisubmodular`, and
   `Papers.arxiv_2510_09084.interaction_marginal_slot_ge_alpha_beta`, from which Theorem
   `Th:Non-bisubmodular_Proof` (`Papers.arxiv_2510_09084.theorem_combined_influence_properties`)
   follows directly.

2. **Proposition `Prop:3` (`main.tex:334-343`):**
   In the proof at `main.tex:342`, subtracting an approximately bisubmodular function
   $f_1(S, P) = \min(\Phi(S, P), \sigma)/\sigma$ in $K \cdot (1 - \gamma f_1(S, P))$ reverses the
   inequality direction: negation maps approximate bisubmodularity to approximate
   *bisupermodularity* rather than preserving approximate bisubmodularity
   (`Papers.arxiv_2510_09084.neg_advertiserRegret_isApproxBisubmodular_of_delta_zero`).
   Furthermore, for $\delta > 0$, the cardinality term $\delta \log(1 + |S| + |P|)$ strictly
   increases when adding a zero-marginal element
   (`Papers.arxiv_2510_09084.advertiserRegret_not_antitone_of_delta_pos`). Public disproofs on
   standard Lean axioms are given by
   `Papers.arxiv_2510_09084.prop3_refuted_unbounded_violation_at_eps_zero` and
   `Papers.arxiv_2510_09084.prop3_refuted_no_linear_bound`, with standing-hypothesis non-vacuity
   witnessed by `Papers.arxiv_2510_09084.combined_model_nonvacuous` and valid components proved
   in `Papers.arxiv_2510_09084.advertiserRegret_nonneg`,
   `Papers.arxiv_2510_09084.advertiserRegret_antitone_of_delta_zero`,
   `Papers.arxiv_2510_09084.log_card_isApproxBisubmodular_zero`, and
   `Papers.arxiv_2510_09084.min_const_isApproxBisubmodular`.

3. **PGM Lovász Convexity & Approximation Guarantee (`main.tex:527-538`) and Theorem `Th:TC1` (`main.tex:523-525`):**
   The proof at `main.tex:536` states that the Lovász extension $h_L$ is convex when $\mathcal{R}$
   is $\varepsilon$-approximately bisubmodular; for $\varepsilon > 0$, this is false, as witnessed
   by `Papers.arxiv_2510_09084.lovasz_not_convex_of_approx_bisubmodular`. When $\varepsilon = 0$,
   $h_L$ is convex (`Papers.arxiv_2510_09084.lovasz_convex_of_submodular`) and PGM yields
   `Papers.arxiv_2510_09084.theorem_pgm_exact_bisubmodular` with bound
   $\sqrt{m+r}\,L/\sqrt{T}$ without monotonicity. For general $\varepsilon \ge 0$, the greedy
   vector satisfies a $(m+r)\varepsilon$-approximate subgradient inequality
   (`Papers.arxiv_2510_09084.lovasz_approx_subgradient_ineq`), yielding the repaired bound
   $\mathrm{OPT} + \sqrt{m+r}\,L/\sqrt{T} + (m+r)\varepsilon$ in
   `Papers.arxiv_2510_09084.theorem_pgm_approx_bisubmodular`. Under the theorem's own antitone
   hypothesis, prefix rounding also includes the full prefix $(\mathbb{BS}, \mathcal{H})$, so the
   literal inequality without an $\varepsilon$ term holds directly
   (`Papers.arxiv_2510_09084.theorem_pgm_antitone_literal`). For Theorem `Th:TC1`, the
   operation-count model `pgmTimeOps` follows the paper's `main.tex:519-525` accounting assuming
   at most $m$ while-loop iterations per advertiser (requiring each iteration of Algorithm
   `Algo:PGM` to make progress on the ground sets).

4. **Theorem `Th:TC2` (`main.tex:589-593`):**
   The complexity bound $\mathcal{O}(m r^2 t + m^2 r t)$ stated in Theorem `Th:TC2` accounts for
   a *single* while-loop iteration (`Papers.arxiv_2510_09084.theorem_abls_single_iter_time_bound`)
   but omits advertiser sorting $\mathcal{O}(n \log n)$ and the up to $m + r + n$ while-loop
   passes. Both omissions are witnessed by
   `Papers.arxiv_2510_09084.theorem_abls_claimed_time_fails_in_n` and
   `Papers.arxiv_2510_09084.theorem_abls_claimed_time_fails_in_m`; the repaired total time
   bound $\mathcal{O}(n \log n + (m + r + n)(m r^2 t + m^2 r t))$ and space bounds
   ($\mathcal{O}(m + r)$ auxiliary, $\mathcal{O}(n + m + r)$ total) are proved in
   `Papers.arxiv_2510_09084.theorem_abls_repaired_time_bound`,
   `Papers.arxiv_2510_09084.theorem_abls_aux_space_bound`, and
   `Papers.arxiv_2510_09084.theorem_abls_total_space_bound`.

5. **Algorithm `Algo:ABLS` (`main.tex:543-585`) & Section 3.2 Guarantee (`main.tex:595-615`):**
   In the literal pseudocode at `main.tex:565-568`, if $e^* = b^*$ fails the threshold or budget
   guard, no `else break` is written (which would loop forever on the same element). The
   executable formalization `ablsSingleAdv` terminates cleanly when the chosen candidate fails the
   guard, and satisfies feasibility (`Papers.arxiv_2510_09084.abls_feasible`) and budget respect
   (`Papers.arxiv_2510_09084.abls_budget_respecting`). The Section 3.2 approximation claim is
   refuted even at $\varepsilon = 0$ for both per-influence scoring (`main.tex:555-562`) and
   per-cost scoring (`main.tex:604`) by
   `Papers.arxiv_2510_09084.theorem_abls_guarantee_refuted_budget` and
   `Papers.arxiv_2510_09084.theorem_abls_guarantee_refuted_multi_advertiser`, with
   standing-hypothesis non-vacuity witnessed by
   `Papers.arxiv_2510_09084.abls_standing_hypotheses_nonvacuous`.

## Module Layout & Source-to-Lean Inventory

| Source Item (`main.tex`) | Module | Lean Declaration(s) in `Papers.arxiv_2510_09084` | Status |
| :--- | :--- | :--- | :--- |
| Def `Def:epsilon-approximate-bisubmodular` (L181–191) | `Defs` | `IsApproxSubmodular`, `IsApproxBisubmodular`, `isApproxBisubmodular_iff_uncurrySum` | Faithful |
| Def Lovász Extension (L195–198) | `Defs`, `PGM` | `lovaszExtension`, `shiftedLovaszExtension`, `lovaszSubgradient`, `shiftedLovaszExtension_indicator` | Faithful |
| Def `Def:1`, Eq `Eq:1` (L204–211) | `Defs` | `BillboardModel`, `BillboardModel.ofPanelSize`, `BillboardModel.userInfluence`, `BillboardModel.influence` | Faithful |
| Thm `Th:I` (L213–215) | `InfluenceModel` | `theorem_billboard_influence_properties` | Faithful |
| Def `Def:2` (L220–222) | `Defs` | `UndirectedICModel`, `UndirectedICModel.influence` | Faithful (reuses `CslibFrontier`) |
| Thm `Th:I^G` (L226–228) | `InfluenceModel` | `theorem_social_influence_properties` | Faithful (reuses `CslibFrontier`) |
| Def `Def:CIM`, `Def:Interaction_Effect` (L233–251) | `Defs` | `CombinedInfluenceModel`, `CombinedInfluenceModel.interaction`, `CombinedInfluenceModel.influence` | Faithful |
| Prop `Prop:OrthantWiseBisubmodular` (L253–261) | `InfluenceModel` | `prop_orthantWiseBisubmodular`, `prop_sum_isApproxBisubmodular_zero` | Faithful / Generalizes |
| Prop `Prop:ApproxPsi` (L263–309) | `InfluenceModel` | `prop_approxPsi_literal_eps_false`, `prop_approxPsi_literal_eps_seed_false`, `interaction_isApproxBisubmodular`, `interaction_marginal_slot_ge_alpha_beta` | Repaired (see Formalization Notes) |
| Thm `Th:Non-bisubmodular_Proof` (L311–316) | `InfluenceModel` | `theorem_combined_influence_properties` | Faithful (via repaired `Prop:ApproxPsi`) |
| Def `Def:Combine_Regret_Model` (L322–332) | `Defs` | `Advertiser`, `RegretParams`, `advertiserRegret` | Faithful |
| Prop `Prop:3` (L334–343) | `InfluenceModel` | `advertiserRegret_nonneg`, `advertiserRegret_antitone_of_delta_zero`, `prop3_refuted_unbounded_violation_at_eps_zero`, `prop3_refuted_no_linear_bound`, `advertiserRegret_not_antitone_of_delta_pos` | Refuted (see Refuted Key Results) |
| Def `Def:FA`, `Def:Total_Regret`, `Def:Problem_Definition` (L355–375) | `Defs` | `Allocation`, `Allocation.IsFeasible`, `totalRegret`, `IsOptimalAllocation` | Faithful |
| Thm `Th:RMP` (L388–390) | `Hardness` | `minRegretMinimization`, `RegretMinDecision`, `theorem_regretMinimization_npHard`, `theorem_regretMinimization_inapprox`, `theorem_regretMinimization_const_inapprox` | Faithful (via `Cslib.Complexity.SubsetSum`) |
| Algo `Algo:PGM` (L463–517) | `PGM` | `clipUnitCube`, `isPythagoreanProjection_clipUnitCube`, `lovaszRound`, `pgmIterates`, `pgmBestIterate`, `pgmRounded`, `pgmBisetRounded` | Faithful (via `CslibFrontier` `OCO.ogd`) |
| Thm `Th:TC1` (L523–525) | `PGM` | `pgmTimeOps`, `pgmSpaceCells`, `theorem_pgm_time_complexity`, `theorem_pgm_space_complexity` | Faithful (see Formalization Notes) |
| Unnamed Thm §3.1 PGM Guarantee (L527–538) | `PGM` | `lovasz_not_convex_of_approx_bisubmodular`, `lovasz_convex_of_submodular`, `theorem_pgm_exact_bisubmodular`, `theorem_pgm_approx_bisubmodular`, `theorem_pgm_antitone_literal` | Repaired (see Formalization Notes) |
| Algo `Algo:ABLS` (L543–585) | `ABLS` | `advOrder`, `ablsSingleAdv`, `abls`, `ablsInfluence`, `ablsCost`, `abls_feasible`, `abls_budget_respecting` | Faithful (terminating variant) |
| Thm `Th:TC2` (L589–593) | `ABLS` | `theorem_abls_single_iter_time_bound`, `theorem_abls_claimed_time_fails_in_n`, `theorem_abls_claimed_time_fails_in_m`, `theorem_abls_repaired_time_bound`, `theorem_abls_aux_space_bound`, `theorem_abls_total_space_bound` | Repaired (see Formalization Notes) |
| Unnamed Thm §3.2 ABLS Guarantee (L595–615) | `ABLS` | `abls_standing_hypotheses_nonvacuous`, `theorem_abls_guarantee_refuted_budget`, `theorem_abls_guarantee_refuted_multi_advertiser` | Refuted (see Refuted Key Results) |

## Upstream Libraries Reused

- `TauCeti.Order.Lattice.Submodular`: `TauCeti.IsSubmodular` (equivalence established in `cslib_isSubmodular_iff_tauCeti`).
- `CslibFrontier.Algorithms.Lean.Submodular.Basic`: `Cslib.Algorithms.Lean.Submodular.IsSubmodular`.
- `CslibFrontier.GameTheory.Network.InfluenceModels` & `InfluenceMaximization`: `IndependentCascadeModel`, `influence`, `influence_empty`, `monotone_influence`, `isSubmodular_influence`.
- `CslibFrontier.Computability.Complexity.Problems.SubsetSum`: `SubsetSumInstance`, `SubsetSum`, `SubsetSum_npHard`, `encSubsetSum`.
- `CslibFrontier.Computability.PCP.Approximation.SetCover.ApproxReduction`: `MinOptProblem`, `MinOptProblem.IsApprox`.
- `CslibFrontier.MachineLearning.OnlineLearning.OnlineGradientDescent`: `IsPythagoreanProjection`, `ogd`, `ogd_mem`, `ogd_sum_inner_le_of_const`.
