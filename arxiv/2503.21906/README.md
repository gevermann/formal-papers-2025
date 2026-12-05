# Monitoring Spatially Distributed Cyber-Physical Systems with Alternating Finite Automata

Lean 4 (`v4.36.0`) formalization of:

Anand Balakrishnan, Sheryl Paul, Simone Silvetti, Laura Nenzi, and Jyotirmoy V. Deshmukh,
*"Monitoring Spatially Distributed Cyber-Physical Systems with Alternating Finite Automata"*
(`arXiv:2503.21906`, DOI `10.1145/3716863.3718033`, HSCC 2025).

## Source & Attribution

- **Title**: *Monitoring Spatially Distributed Cyber-Physical Systems with Alternating Finite Automata*
- **Author(s)**: Anand Balakrishnan, Sheryl Paul, Simone Silvetti, Laura Nenzi, Jyotirmoy V. Deshmukh
- **Copyright**: Copyright © 2025 the author(s)
- **Source**: https://arxiv.org/abs/2503.21906 (`arXiv:2503.21906`); DOI: https://doi.org/10.1145/3716863.3718033
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Conditional Hypotheses

- **Conjecture / Conditional axioms**: None. Every theorem and counterexample in `Papers.arxiv_2503_21906` is proved unconditionally under standard Lean axioms with zero `sorry`s, zero `admit`s, and zero custom axioms.

## Module Structure

All declarations live under `namespace Papers.arxiv_2503_21906` and are exported through the root umbrella `Papers/arxiv_2503_21906.lean`. The formalization directly reuses upstream `Mathlib` (`MvPolynomial`, `Tuple.sortDesc`, `ENat`, `ENNReal`, `EReal`), `Cslib.Computability.Automata.Acceptors.Acceptor` (`Cslib.Automata.Acceptor`, `Acceptor.language`), and `CslibFrontier.Foundations.Analysis.Asymptotics.CostBound` (`Cslib.CostIsBigO`).

| Module | Contents |
|---|---|
| `Algebra.lean` | Constraint semirings (`CSemiring`), bounded distributive lattice correspondence (`LatticeSemiring`), De Morgan algebras (`DeMorganAlgebra`, with `Bool` and `EReal` instances), distance domains (`DistanceDomain`, with `ENat` and `ENNReal` instances). |
| `SpatialModel.lean` | Spatial models, directed walks, edge-simple routes, shortest-path distance, depth-limited simple-path DFS, repaired Proposition `lemma:depth-lim-reach` (`O(b^k)`), and complete `b`-ary tree counterexample. |
| `STREL.lean` | Discrete-time STREL and SpLTL syntax and quantitative semantics over arbitrary De Morgan algebras, Lemma `lemma:strel-spltl` (equivalence and sharp subformula-closure bound), and counterexamples to the `G_{[0, t₁]}` identity and width-only size bound. |
| `Polynomials.lean` | Multilinear polynomials (`MultilinearPoly`), Lemma `lemma:demorgan-poly` (`≤ 2 ^ |X|` terms + `MvPolynomial` bridge), `PolyDAG` evaluation (Lemma `lemma:delta-poly` Part 2), DNF/ROBDD blowup counterexamples to Lemma `lemma:delta-poly` Part 1, and repaired `MonotoneTable` sorted-prefix composition. |
| `AutomataDefs.lean` | Positive Boolean formulas `B[Q]` (`PosBoolForm`), alternating finite automata (`AlternatingAutomaton` with `Cslib.Automata.Acceptor`), alternating weighted automata (`AlternatingWeightedAutomaton`), and finite-trace Negation Normal Form (`NNFSpLTL`). |
| `Automata.lean` | Linear-sized SpLTL-to-AWA (`spLTLToAWA`) and SpLTL-to-AFA (`spLTLToAFA`) constructions (Theorem "Linear-sized SpLTL automata", `|Q| ≤ 4 · |L| · |φ|`), plus the finite-trace counterexample to the literal infinite-word `F` construction. |
| `Monitoring.lean` | Online monotone-table monitor (`onlineMonitor`, `onlineMonitorSTREL`), offline backward monitor (`offlineMonitor`), Section 4 complexity Corollary (`corollary_online_monitoring_complexity`, `corollary_online_monitoring_isBigO`), and Section 5 drone-swarm case study (`establishCommunication`, `reachAvoid`) with joint `Bool` and `EReal` non-vacuity witnesses. |

## Paper-to-Lean Result Map

| Source Item (`main.tex`) | Lean Declaration (`Papers.arxiv_2503_21906.*`) | Notes |
|---|---|---|
| Constraint semiring & De Morgan algebra (§2.1, `L575-621`) | `CSemiring`, `CSemiring.toDistribLattice`, `LatticeSemiring`, `DeMorganAlgebra`, `instDeMorganAlgebraBool`, `instDeMorganAlgebraEReal` | Faithful |
| Distance domains (§2.1, `L623-639`) | `DistanceDomain`, `instDistanceDomainENat`, `instDistanceDomainENNReal` | Faithful |
| Spatial models, routes & distances (§2.2, `L642-709`) | `SpatialModel`, `Route`, `Route.distance`, `Route.prefixDistance`, `SpatialModel.shortestDistance` | Faithful |
| STREL syntax, derived ops & semantics (§2.2, `L712-830`) | `STRELFormula`, `STRELFormula.eval`, `STRELFormula.Satisfies` | Faithful (with strong `○` and `t ≤ t'' < t'` in `Until`) |
| Positive Boolean formulas & AFA Def. `def:afa` (§2.3, `L834-879`) | `PosBoolForm`, `AlternatingAutomaton`, `AlternatingAutomaton.AcceptingRun`, `AlternatingAutomaton.instAcceptor` | Faithful (`Cslib.Automata.Acceptor`) |
| SpLTL & Lemma `lemma:strel-spltl` (§3.1, `L895-965`) | `SpLTLFormula`, `STRELFormula.toSpLTL`, `strel_toSpLTL_eval_eq`, `strel_toSpLTL_satisfies_iff`, `strel_toSpLTL_subformulas_card_le` | Repaired (see Formalization Notes) |
| Theorem "Linear-sized SpLTL automata" (§3.2, `L968-1094`) | `SpLTLState`, `spLTLState_card_le`, `spLTLToAFA`, `spLTLToAFA_linear_and_sound` | Repaired construction (see Formalization Notes) |
| Alternating weighted automata & SpLTL-to-AWA (§3.3, `L1098-1244`) | `AlternatingWeightedAutomaton`, `spLTLToAWA`, `spLTLToAWA_weight_eq_eval` | Faithful over arbitrary `DeMorganAlgebra K` |
| Proposition `lemma:depth-lim-reach` (§4, `L1301-1311`) | `dfsSimplePaths`, `dfsVisits`, `prop_depth_lim_reach_repaired` | Repaired `O(b^k)` bound (see Formalization Notes) |
| Lemma `lemma:delta-poly` (§4, `L1381-1388`) | `PolyDAG`, `PolyDAG.polyDAG_eval_cost_le`, `MonotoneTable.composeTable_eq_ofPoly_compose`, `MonotoneTable.composeTableSemiringOps_eq` | Part 2 faithful; Part 1 repaired (see Formalization Notes) |
| Lemma `lemma:demorgan-poly` (§4, `L1390-1405`) | `MultilinearPoly.demorgan_poly_support_card_le`, `MultilinearPoly.demorgan_poly_support_card_sharp`, `MultilinearPoly.eval_reduceMvPoly_eq_mvEval`, `MultilinearPoly.exists_multilinear_equiv_mvPoly` | Faithful + sharp + `MvPolynomial` bridge |
| Monitoring complexity Corollary (§4, `L1418-1423`) | `onlineMonitorSTREL_sound_and_linear`, `corollary_online_monitoring_complexity`, `corollary_online_monitoring_isBigO`, `offline_monitoring_complexity` | Faithful `O(|σ| · |Q| · 2^{|Q|} · b^k)` online & `O(|σ| · |Q| · b^k)` offline |
| Drone-swarm case study `φ₁`, `φ₂` (§5, `L1565-1621`) | `SwarmAtom`, `hopsDist`, `establishCommunication`, `reachAvoid`, `case_study_joint_witness` | Verified on 3-node (`b = 2`), 2-step `Bool` & `EReal` witnesses |

## Formalization Notes

During formalization of `arXiv:2503.21906`, four intermediate statements in `main.tex` required small mathematical refinements so that the full monitoring pipeline compiles faithfully under standard Lean axioms. For each item below, we provide a verified counterexample theorem on standard Lean axioms together with the sharp repaired theorem used downstream.

1. **Lemma `lemma:strel-spltl` (`main.tex:913-944`, `arXiv:2503.21906`)**:
   - The proof-step rewrite `φ U_{[t₁, ∞)} ψ ≡ G_{[0, t₁]} (φ U ψ)` (`main.tex:927-928`) does not hold for `t₁ ≥ 1`: on a 2-step trace where `φ` is `false` and `ψ` is `true` at both steps, `G_{[0, 1]} (φ U_{[0, ∞)} ψ)` evaluates to `true` whereas `φ U_{[1, ∞)} ψ` evaluates to `false` because `φ` must hold at `t = 0`. This is formally verified in `Papers.arxiv_2503_21906.untilInf_eq_globally_until_counterexample`. We repair the translation via the recursive expansion `expandUntilInf` (`φ ∧ ○(φ U_{[t₁-1, ∞)} ψ)`), proving exact equivalence over every De Morgan algebra in `eval_expandUntilInf` and `strel_toSpLTL_eval_eq`.
   - The size bound `|φ'| = O(T)` with `T = ∑ (t₂ - t₁)` (`main.tex:918-920`) depends only on interval widths and cannot bound `⊤ U_{[m, m+1]} μ` (which has width `1`, yet every equivalent SpLTL formula requires `next`-depth at least `m - 1` and syntactic size at least `m`); this lower bound is proved by stutter invariance in `Papers.arxiv_2503_21906.strel_toSpLTL_width_bound_counterexample`. Moreover, syntactic tree size can grow multiplicatively under nested temporal intervals. Replacing tree size by the distinct subformula-closure cardinality and summing upper interval endpoints (`STRELFormula.intervalUpperSum`) yields the sharp linear bound `|sub(φ.toSpLTL)| ≤ |φ| + 3 · STRELFormula.intervalUpperSum(φ)` (`strel_toSpLTL_subformulas_card_le`), which directly gives the linear automaton state count in `onlineMonitorSTREL_sound_and_linear`.

2. **Finite-Trace SpLTL-to-AFA Construction (`main.tex:989-1036`, `arXiv:2503.21906`)**:
   - The Vardi-style construction in Section 3.2 defines the accepting state set as `F = { q_{¬(α U γ)} }` and transitions `Δ(q_{○ ψ}, S) = q_ψ` with state dualization `dual(q_ψ) = q_{¬ψ}`. On any 1-step finite trace `[S₀]`, both `¬(○ μ)` and `○(¬μ)` transition to the identical state `q_{¬μ}` (so no choice of accepting set `F` can distinguish them), and under `F = { q_{¬(α U γ)} }` the automaton rejects both `○ μ` and `¬(○ μ)` even though `¬(○ μ)` holds on `[S₀]`. This is formally verified in `Papers.arxiv_2503_21906.literal_afa_next_neg_counterexample`.
   - We repair the construction using finite-trace Negation Normal Form (`NNFSpLTL`, separating strong next `○` from weak next `○̃` and `Until` from `Release`) together with a 1-bit end-of-trace acceptance flag (`SpLTLState`), preserving the linear state-space bound `|Q| ≤ 4 · |L| · |sub(φ)| ≤ 4 · |L| · |φ|` and proving exact soundness on all nonempty finite traces in `spLTLToAFA_linear_and_sound` (Boolean) and `spLTLToAWA_weight_eq_eval` (every De Morgan algebra `K`).

3. **Proposition `lemma:depth-lim-reach` (`main.tex:1301-1311`, `arXiv:2503.21906`)**:
   - The statement at `main.tex:1310` writes the worst-case complexity of enumerating simple paths of distance at most `d₂` as `O(b^{d_min})`, which does not depend on `d₂` or `k` (whereas the Section 4 Corollary at `main.tex:1421` uses `b^k`). On complete `b`-ary trees with unit edge weights (`d_min = 1`, `b ≥ 2`), the number of simple paths of length `m = d₂` from the root is `b^m`, exceeding `C · b^{d_min}` for every constant `C`; this is verified in `Papers.arxiv_2503_21906.prop_depth_lim_reach_literal_counterexample`.
   - We formalize the depth-limited simple-path DFS (`dfsSimplePaths`, `dfsVisits`) and prove exact completeness and the sharp `≤ 2 · b^k` path-count and DFS-visit bounds (`O(b^k)`) in `prop_depth_lim_reach_repaired`.

4. **Lemma `lemma:delta-poly` Part 1 (`main.tex:1381-1388`, `arXiv:2503.21906`)**:
   - Part 2 of Lemma `lemma:delta-poly` (evaluating a polynomial `θ` at a valuation `β` in `O(|θ|)` operations) holds directly on polynomial DAGs (`PolyDAG`, proved in `PolyDAG.polyDAG_eval_cost_le`).
   - Part 1 claims that computing the next polynomial `θ(Δ(q₁, S), …, Δ(q_{|Q|}, S))` takes `O(|Q| · |θ|)` operations. For explicit multilinear DNF polynomials, substituting 2-term polynomials `δ(2i) = X_{2i} ∨ X_{2i+1}` into the single-monomial polynomial `θ = ∏_{i < m} X_{2i}` (`|θ| = 1`) forces every equivalent polynomial `θ'` to have at least `2^m` nonzero terms (`Papers.arxiv_2503_21906.delta_poly_dnf_explosion_counterexample`). Similarly, for ROBDDs under even-before-odd variable order, substituting `X_{2i} ∨ X_{2i+1}` into `∏ X_{2i}` produces `2^m` distinct cofactors (`Papers.arxiv_2503_21906.delta_poly_robdd_cofactor_counterexample`).
   - We repair online state updates via upward-closed monotone tables (`MonotoneTable K Q`, size `2^{|Q|}`) with sorted-prefix evaluation (`MonotoneTable.evalTableSorted_eq_eval`, `MonotoneTable.composeTable_eq_ofPoly_compose`), achieving `2 · |Q| · 2^{|Q|}` semiring operations per step (`MonotoneTable.composeTableSemiringOps_eq`) over any totally ordered De Morgan algebra (including `Bool` and `EReal`) and recovering the full Section 4 Corollary `O(|σ| · |Q| · 2^{|Q|} · b^k)` (`corollary_online_monitoring_complexity`, `corollary_online_monitoring_isBigO`).
