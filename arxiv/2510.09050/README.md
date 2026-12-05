# Multi-product Influence Maximization in Billboard Advertisement (`arXiv:2510.09050`)

## Source & Attribution

- **Title**: *Multi-product Influence Maximization in Billboard Advertisement*
- **Author(s)**: Dildar Ali, Rajibul Islam, Suman Banerjee
- **Copyright**: Copyright © 2024–2025 Dildar Ali, Rajibul Islam, Suman Banerjee
- **Source**: https://arxiv.org/abs/2510.09050 (`arXiv:2510.09050v1`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Scope

This package formalizes the mathematical definitions, algorithms, and theoretical results of
Dildar Ali, Rajibul Islam, and Suman Banerjee, *Multi-product Influence Maximization in Billboard
Advertisement* (`arXiv:2510.09050v1`), in Lean 4 (`v4.36.0`) under `namespace Papers.arxiv_2510_09050`.

All proofs are verified **under standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`)
with zero `sorry`s and zero megatheorem axioms. Specifically:

- Every well-posed definition, proposition, algorithm, and valid compiled theorem in Sections 2 and 3
  of the source paper (`main.tex`: Definitions `Def:Slot`, `Def:Inf_Prob`, `Def:Influence`,
  `Def:Product_Influence`, the Common/Disjoint/Multi-Submodular Cover formulations, the multilinear
  extension, Algorithm 1 / Theorem `Th:CG`, Hoeffding's inequality, Proposition `Prop:1`,
  Algorithm 3, and Theorem `TH:Algo_1_resource`) is formalized and proved unconditionally under
  standard Lean axioms.
- The bi-criteria approximation theorems for `r`-sparse Multi-Submodular Cover (Theorem `Th:1`,
  `main.tex:211-213`, and Theorem 3 at `main.tex:292-294`, citing Chekuri–Quanrud–Torres 2022)
  are proved unconditionally under standard Lean axioms in their standard repaired form (with
  cost-effective greedy repair and truncated normalization), alongside compiling counterexample
  theorems for the literal reversed inequality in `Th:1` and the unweighted repair step in
  `Algo:2` Line 11 (see `## Formalization Notes`).
- **Theorem `Th:Sample`** (`main.tex:320-322`) and its intermediate inequality **Equation
  `InEq:Hoeefding`** (`main.tex:325-327`) are **irreparably false** as stated and are formally
  refuted on concrete, non-degenerate billboard advertisement instances under standard Lean axioms
  (see `## Refuted Key Results`). No downstream compiled theorem depends on `Th:Sample`.

## Refuted Key Results

- **Theorem 5 (`Th:Sample`, `main.tex:320-322`, `arXiv:2510.09050`) and Equation `InEq:Hoeefding` (`main.tex:325-327`, `arXiv:2510.09050`)** — disproved under standard Lean axioms by `Papers.arxiv_2510_09050.refute_theorem_sample_algo3` (Algorithm 3 permutation sampling on the non-degenerate 3-slot, 2-product, 2-user, 2-location instance `algo3CounterexampleBA`, where $W^* = 2$, $w(\mathcal{BS}) = 12$, Algorithm 3 returns cost $W^{\mathcal{A}} = 11$ on every permutation $(p, q)$, and at $\varepsilon = \delta = 1/2$ with $m = 150$ exceeding both the $W^{\mathcal{A}}$- and $W^*$-thresholds, $\Pr[|W^* - W^{\mathcal{A}}| < \varepsilon W^*] = 0 < 1 - \delta$ while $2\exp(-2\varepsilon^2 (W^{\mathcal{A}})^2 m / w(\mathcal{BS})^2) < 1 = \Pr[|W^* - W^{\mathcal{A}}| \ge \varepsilon W^*]$) and `Papers.arxiv_2510_09050.refute_theorem_sample_uniform_feasible` (ideal uniform i.i.d. sampling over the entire set $\mathcal{M}$ of all feasible disjoint solutions on the non-degenerate 12-slot, 2-product, 2-user, 3-location unit-cost instance `uniformCounterexampleBA`, where $W^* = 2$, $w(\mathcal{BS}) = 12$, $|\mathcal{M}| \ge 3^{10} = 59049$, and at $\varepsilon = 1/4$, $\delta = 1/2$, $m = 600$ exceeding the threshold pointwise for every sample outcome $\omega$, $\Pr[|W^* - W^{\mathcal{A}}| < \varepsilon W^*] \le 600 / 59049 < 1/2 = 1 - \delta$ while $2\exp(-2\varepsilon^2 (W^*)^2 m / w(\mathcal{BS})^2) < \Pr[|W^* - W^{\mathcal{A}}| \ge \varepsilon W^*]$). Standing-hypothesis non-vacuity is witnessed by `nonvacuity_headline_theorems`. Downstream results not formalized (depend on refuted `Th:Sample`): None — no downstream compiled theorem depends on `Th:Sample` (Theorem `TH:Algo_1_resource` at `main.tex:384-386` is parameterized by an arbitrary sample size $|\mathcal{X}|$ and is formalized unconditionally as `algo3_resource_bounds`).

## Formalization Notes

1. **Sample complexity for minimum-cost sampling (`Th:Sample`, `main.tex:320-322`, and `InEq:Hoeefding`, `main.tex:325-327`, `arXiv:2510.09050`)**:
   The proof of Theorem `Th:Sample` applies Hoeffding's inequality — which controls deviations of an
   empirical **sample mean** around the **population mean** — to the **sample minimum** $W^{\mathcal{A}}$
   around the **global minimum** $W^*$, and places the random quantity $W^{\mathcal{A}}$ inside the
   deterministic sample-size lower bound. Because taking the minimum over $m$ draws does not concentrate
   around $W^*$ at a Hoeffding rate independent of the probability mass $p_*$ of near-optimal solutions
   (and Algorithm 3's greedy inner loop need not even reach $W^*$ on any permutation), both
   `InEq:Hoeefding` and `Th:Sample` fail under every standing and local hypothesis. This is formally
   established under standard Lean axioms by `Papers.arxiv_2510_09050.refute_theorem_sample_algo3`
   and `Papers.arxiv_2510_09050.refute_theorem_sample_uniform_feasible`, with joint standing-hypothesis
   non-vacuity witnessed by `Papers.arxiv_2510_09050.nonvacuity_headline_theorems`. For completeness,
   `Papers.arxiv_2510_09050.DisjointSampling` also proves the two valid sample-complexity bounds
   that do hold from the paper's tools: Hoeffding concentration of the empirical mean cost
   (`sample_complexity_mean_cost`) and geometric hitting-time concentration for minimum sampling
   parameterized by the probability mass $p_*$ of $\varepsilon$-optimal solutions
   (`sample_complexity_min_hitting`).

2. **Theorem `Th:1` clause (ii) (`main.tex:211-213`, `arXiv:2510.09050`)**:
   The literal statement of clause (ii) in `Th:1` writes $\mathbb{E}[w(\mathcal{S})] \ge \mathcal{O}(\frac{1}{\varepsilon} \ln r)$,
   which reverses the inequality direction and omits the factor $\mathrm{OPT}$ (contrast the later
   restatement at `main.tex:293`, which correctly writes $\mathbb{E}[w(S)] = O(\frac{1}{\varepsilon} \log r) \cdot \mathrm{OPT}$).
   The literal lower-bound form is refuted for every constant $C > 0$ by
   `Papers.arxiv_2510_09050.counterexample_theorem1_literal_ge` (on a feasible instance with
   arbitrarily small positive slot cost, where any optimal/algorithmic expected cost is strictly
   below $C$). The repaired upper bound $\mathbb{E}[w(S)] \le (\frac{2}{\varepsilon}\ln r + 3)\,\mathrm{OPT}$
   is proved unconditionally in `Papers.arxiv_2510_09050.biCriteriaMultiCover_approx`,
   `Papers.arxiv_2510_09050.exists_biCriteriaMultiCover_approx`, and
   `Papers.arxiv_2510_09050.commonSlotSelection_bicriteria_approx`.

3. **Algorithm 2 (`Algo:2`, `main.tex:265-294`, `arXiv:2510.09050`) normalization and repair step**:
   - In `Algo:2` Line 1 (`main.tex:271`), scaling each influence function so that $\mathcal{I}_j(\mathcal{BS}) = 1$
     and setting $k_j \gets 1$ alters the problem when $k_j < \mathcal{I}_j(\mathcal{BS})$. Following
     Chekuri–Quanrud–Torres (2022), the formalization uses the standard truncated normalization
     $g_j(S) = \min(\mathcal{I}_j(S)/k_j, 1)$ (`truncNorm`), which preserves monotonicity,
     submodularity, and $r$-sparsity while making $g_j(S) = 1 \iff \mathcal{I}_j(S) \ge k_j$.
   - In `Algo:2` Line 11 (`main.tex:283`), the repair loop selects $u^* \in \arg\max_{u \in \mathcal{BS} \setminus M_j} [\mathcal{I}_j(M_j \cup \{u\}) - \mathcal{I}_j(M_j)]$
     ignoring slot costs $w(u)$. As witnessed by
     `Papers.arxiv_2510_09050.counterexample_algo2_unweighted_repair`, unweighted marginal-gain
     selection can incur cost exceeding $C \cdot \mathrm{OPT}$ for every $C > 0$ on a 2-slot,
     1-product billboard instance. Replacing Line 11 with Wolsey's cost-effective marginal-gain-per-cost
     greedy step (`costEffectiveGreedyRepair`) restores the provable $(1 - e^{-1})$ coverage with cost
     at most $2\,\mathrm{OPT}_j$ (`costEffectiveGreedyRepair_spec`), completing the unconditional
     proof of the bi-criteria approximation guarantee (`biCriteriaMultiCover_approx`,
     `commonSlotSelection_bicriteria_approx`).

4. **Continuous Greedy additive error (`Th:CG`, `main.tex:233-235`, `arXiv:2510.09050`)**:
   The statement of Theorem `Th:CG` writes $[1 - e^{-T} - \mathcal{O}(1)] \cdot f(\mathrm{OPT})$
   where Feldman–Naor–Schwartz (2011) has $o(1)$. Our formalization
   `Papers.arxiv_2510_09050.continuousGreedy_approx` proves the sharper explicit bound
   $(1 - e^{-T} - \frac{T}{2 n^3})\,f(\mathrm{OPT})$ for every $n \ge 1$ and $T > 0$ (where
   $T / (2 n^3) \to 0$ as $n \to \infty$).

5. **Minor typographical conventions resolved faithfully in the definitions**:
   - In `Def:Product_Influence` (`main.tex:155`), the summation index writes $\mathcal{U}_k$ while
     the left-hand side is indexed by product $j$; we uniformly index relevant users by the same
     product $j$ (`ba.relevantUsers j`).
   - In the Disjoint Multi-Product Slot Selection box (`main.tex:185, 189`), the cardinality bounds
     are introduced as $p_1,\dots,p_\ell$ and referred to as $k_j$, while Section 3.2 and `Algo:3`
     use per-product cost budgets $v_j$ (and the Generalized Multi-Submodular Cover box at
     `main.tex:221-224` writes $\mathcal{S}_1 \cap \mathcal{S}_2 = \emptyset$ and $f_i(\mathcal{S}_i) \ge k_i$
     in place of $\mathcal{S}_i \cap \mathcal{S}_j = \emptyset$ and $f_i(\mathcal{S}_i) \ge \sigma_i$).
     We formalize both the cardinality-bounded variant (`IsDisjointFeasible`) and the budget-bounded
     variant (`IsDisjointBudgetFeasible`, `IsGenMultiSubmodularCoverFeasible`) with distinct budget
     and demand parameters.
   - In Section 3.2 (`main.tex:301, 305, 319, 383`), the prose refers to Algorithm 1 (`Algo:1`)
     and Theorem 2 where the surrounding algorithm and theorem are Algorithm 3 (`Algo:3`) and
     Theorem 4 (Hoeffding's inequality, `main.tex:306-311`).

## Formalized Results

| Source item (`main.tex`) | Lean declaration (`Papers.arxiv_2510_09050.*`) | Status |
| :--- | :--- | :--- |
| `Def:Slot` (L128–131) & $\|\mathcal{BS}\| = m \cdot (T/\Delta)$ | `BillboardSlot`, `TrajectoryEntry`, `allSlots`, `card_allSlots` | Faithful |
| `Def:Inf_Prob` (L132–141) | `BillboardAdvertisement`, `maxSlotSize`, `influenceProb`, `influenceProb_mem_Icc` | Faithful |
| `Def:Influence` / `Eq:Equation` (L143–150) | `userInfluence`, `slotInfluence`, `monotone_slotInfluence`, `isSubmodular_slotInfluence` | Faithful |
| `Def:Product_Influence` / `Eq:product_influence` (L152–158) | `productInfluence`, `monotone_productInfluence`, `isSubmodular_productInfluence` | Faithful |
| §2.3 Multilinear extension & Bernoulli sampling (L160–167) | `unitCube`, `indicatorVec`, `multilinearExt`, `marginalVec`, `bernoulliSubsetPMF`, `sum_bernoulliSubsetPMF_mul_eq_multilinearExt`, `bernoulliSubsetPMF_prob_mem` | Faithful |
| §2.4 Problem formulations & $r$-sparsity (L171–226) | `IsCommonFeasible`, `IsDisjointFeasible`, `IsDisjointBudgetFeasible`, `disjointSolutionCost`, `IsMultiSubmodularCoverFeasible`, `Affects`, `IsRSparse`, `IsGenMultiSubmodularCoverFeasible`, `isCommonFeasible_iff_multiSubmodularCover`, `isDisjointBudgetFeasible_iff_genMultiSubmodularCover` | Faithful |
| `Th:CG` & `Algo:1` (L233–260) | `continuousGreedyStep`, `continuousGreedyLoop`, `IsContinuousGreedyTrace`, `exists_continuousGreedyTrace`, `continuousGreedy_approx`, `continuousGreedy_mem_of_convex_downClosed` | Faithful (explicit $T/(2n^3)$ error) |
| `Th:1` (L211–213) & `Algo:2` / Theorem 3 (L265–294) | `truncNorm`, `unionRoundingPMF`, `costEffectiveGreedyRepair`, `biCriteriaMultiCoverPMF`, `biCriteriaMultiCover_approx`, `exists_biCriteriaMultiCover_approx`, `commonSlotSelection_bicriteria_approx`, `counterexample_theorem1_literal_ge`, `counterexample_algo2_unweighted_repair` | Repaired (with counterexamples) |
| Factorial bound $\ell! \cdot n! \le \ell^\ell \cdot n^n$ (L302) | `factorial_le_pow`, `factorial_mul_factorial_le_pow` | Faithful |
| Theorem 4 (Hoeffding's Inequality, L306–311) | `hoeffding_inequality` | Faithful |
| `Prop:1` (L314–318) | `prop1_solution_cost_bounds`, `prop1_cost_eq_zero_iff`, `prop1_cost_pos_of_pos_demand`, `prop1_cost_eq_total_iff` | Faithful |
| `Th:Sample` (L320–322) & `InEq:Hoeefding` (L325–327) | `refute_theorem_sample_algo3`, `refute_theorem_sample_uniform_feasible` | **Refuted** |
| `Algo:3` (L340–381) | `algo3PickBest`, `algo3ProductLoop`, `algo3RunPermutation`, `algo3RunPermutation_feasible` | Faithful |
| `TH:Algo_1_resource` (L384–386) | `algo3TimeCost`, `algo3SpaceCost`, `algo3_resource_bounds` | Faithful |
| Joint non-vacuity witness | `nonvacuity_headline_theorems` | Verified |

## Module Structure

- [`Papers/arxiv_2510_09050.lean`](Papers/arxiv_2510_09050/): Root umbrella exporting all five submodules.
- [`Papers/arxiv_2510_09050/Defs.lean`](Papers/arxiv_2510_09050/Defs.lean): Billboard advertisement model, influence functions, submodularity, and problem formulations.
- [`Papers/arxiv_2510_09050/ContinuousGreedy.lean`](Papers/arxiv_2510_09050/ContinuousGreedy.lean): Multilinear extension, independent Bernoulli rounding, Algorithm 1, and Theorem `Th:CG`.
- [`Papers/arxiv_2510_09050/MultiSubmodularCover.lean`](Papers/arxiv_2510_09050/MultiSubmodularCover.lean): Bi-criteria approximation for $r$-sparse Multi-Submodular Cover and Common Multi-Product Slot Selection, plus counterexamples to the literal source formulations.
- [`Papers/arxiv_2510_09050/DisjointSampling.lean`](Papers/arxiv_2510_09050/DisjointSampling.lean): Hoeffding's inequality, Proposition 1, Algorithm 3, resource bounds (`TH:Algo_1_resource`), and valid sample-complexity bounds.
- [`Papers/arxiv_2510_09050/SampleComplexityRefutation.lean`](Papers/arxiv_2510_09050/SampleComplexityRefutation.lean): Formal refutations of `Th:Sample` and `InEq:Hoeefding` plus joint non-vacuity witness.

## Upstream Libraries Used

- **Mathlib**: `MeasureTheory`, `Probability.Moments.SubGaussian` (for Hoeffding's inequality), `Analysis.SpecialFunctions.Log`, `Finset`, `Fintype`, `PMF`.
- **Cslib / CslibFrontier**: `Cslib.Algorithms.Lean.Submodular` (`IsSubmodular`, `marginalGain`, `modularSum`), `Cslib.Probability.PMF` (`uniformOfFintype`, `pi`, `toOuterMeasure_apply_toReal`, `toOuterMeasure_toReal_add_compl`, `sum_map_mul`, `sum_pi_mul_sum`, `sum_pi_mul_eval`).
