# Deciding Sparseness of Regular Languages of Finite Trees and Infinite Words

Lean 4 (`v4.36.0`) formalization of Kord Eickmeyer and Georg Schindling, *"Deciding Sparseness of
Regular Languages of Finite Trees and Infinite Words"* (`arXiv:2507.03465v1`), proved unconditionally
under standard Lean axioms.

## Source & Attribution

- **Title**: *Deciding Sparseness of Regular Languages of Finite Trees and Infinite Words*
- **Author(s)**: Kord Eickmeyer, Georg Schindling
- **Copyright**: Copyright © 2025 Kord Eickmeyer, Georg Schindling (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2507.03465v1 (`arXiv:2507.03465v1`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Module Structure

All declarations live inside `namespace Papers.arxiv_2507_03465` and are re-exported from
`Papers/arxiv_2507_03465.lean`:

- **`Papers/arxiv_2507_03465/TreeDefs.lean`**: Rooted ordered binary trees (`BinaryTree`),
  subtrees (`IsSubtree`), tree multiplication and quotients (`rightMul`, `leftMul`, `rightQuot`,
  `leftQuot`, `iterQuot`), uniform Catalan tree distribution (`labelledTreesOfSize`, `probTree`,
  `probLimSup`, `HasAsymptoticDensity`, `IsSparseTreeLang`), Lemma 2.2 (`lem_trees_uniform`), and
  bottom-up finite tree automata (`TreeAutomaton`, `DetTreeAutomaton`, determinization, reduction,
  and complementation).
- **`Papers/arxiv_2507_03465/TreeMonkey.lean`**: Infinite monkey theorem for uniform random binary
  trees (Theorem 3.1, `thm_monkey_trees`) via generating functions and Catalan-sum asymptotics.
- **`Papers/arxiv_2507_03465/TreeSparseness.lean`**: Quotient probability bounds (Lemma 3.2,
  repaired with counterexamples), reachability and pumping bounds (Lemmas 3.3–3.4), forbidden
  subtree characterization (Theorem 3.5, `thm_koga_trees`), sink characterization (Theorem 3.7,
  `thm_tree_condition`, repaired with counterexamples), and density-1 duality (Remark 3.8).
- **`Papers/arxiv_2507_03465/TreeDecidable.lean`**: Computable SCC-based decision procedures for
  sparseness and density 1 of deterministic finite tree automata (Corollary 3.9,
  `cor_trees_decidable_sparse`, `cor_trees_decidable_dense`) built on
  `Cslib.Algorithms.Lean.DFS.sccs`, together with counterexamples for omitted `⊥` / unreduced
  automata and an `Ω(n²)` adversary query lower bound.
- **`Papers/arxiv_2507_03465/TreeApplications.lean`**: Ordered unranked trees via Knuth's
  first-child next-sibling encoding (Theorem 3.10), non-regularity criterion and symmetric binary
  trees (Corollary 3.11, Example 3.12), and random binary search trees (Lemma 3.13, Example 3.14).
- **`Papers/arxiv_2507_03465/OmegaPrelims.lean`**: Staiger's characterization of regular
  ω-languages (Theorem 2.1, recalling `Cslib.ωLanguage.IsRegular.eq_fin_iSup_hmul_omegaPow`),
  uniform Bernoulli ω-word measure (`bernoulliWordMeasure` via `Measure.infinitePi` and
  `Cslib.Probability.PMF.uniformOfFintype`), almost-sure richness, Borel measurability of regular
  ω-languages via Suslin's theorem (with counterexample to the prose `U V^ω` formula), and finite
  Markov-chain recurrence (Theorem 2.3, Corollary 2.4) built on
  `TauCeti.Probability.MarkovChain`.
- **`Papers/arxiv_2507_03465/InfixComplete.lean`**: Infix languages and infix completeness
  (Definition 4.1), closed reachability class characterization (Lemma 4.2), computable DFA
  decidability (Corollary 4.3), rich ω-words in `V^ω`, and computable NFA determinization /
  Kleene-star constructions (`nfaToFinsetDFA`, `dfaKStar`, `ltsReachFinset`).
- **`Papers/arxiv_2507_03465/InfiniteWords.lean`**: DFA-induced Markov chains (`dfaMarkovKernel`),
  extended automaton `𝒜'`, positive-measure counterexample cylinder
  (`exists_cylinder_ae_subset_hmul_omegaPow`), rich-word and counterexample-cylinder
  characterizations (`thm_infwords`, `thm_infwords_counterexample_cylinder`), and computable
  decidability of `ℙ(L) > 0` for finite Büchi automata and Staiger unions (Theorem 4.4).
- **`Papers/arxiv_2507_03465/Witnesses.lean`**: Concrete non-degenerate intended-domain witnesses
  over `Fin 2` and nontrivial state spaces (`Bool`, `Fin 3`) demonstrating joint non-vacuity of
  the main theorems and structures.

## Coverage of Source Results

Every compiled definition, lemma, theorem, corollary, remark, and example in `main.tex`
(`arXiv:2507.03465v1`) is formalized under `namespace Papers.arxiv_2507_03465`:

| Source item (`main.tex`) | Lean declaration(s) | Notes |
| :--- | :--- | :--- |
| Theorem 2.1 (`thm:omegareg`, L305–311) | `thm_omegareg` | Recalls `Cslib.ωLanguage.IsRegular.eq_fin_iSup_hmul_omegaPow` |
| Lemma 2.2 (`lem:trees:uniform`, L425–434) | `lem_trees_uniform` | Properties of `probLimSup` (`ℙ̄_lim`) |
| Measurability of regular ω-languages (L445–447) | `measurableSet_omegaLangEvent_of_isRegular`, `counterexample_omegaPow_lim_formula` | See Formalization Notes §1 |
| Theorem 2.3 (`thm:recurrent`, L488–491) | `thm_recurrent` | Built on `TauCeti.Probability.MarkovChain` |
| Corollary 2.4 (`cor:markovrecurr`, L492–497) | `cor_markovrecurr_ae`, `cor_markovrecurr` | Built on `TauCeti.Probability.MarkovChain` |
| Theorem 3.1 (`thm:monkey:trees`, L522–526) | `thm_monkey_trees` | Generating-function proof |
| Lemma 3.2 (`lem:embed:prob`, L635–643) | `lem_embed_prob_one`, `lem_embed_prob_one_left`, `lem_embed_prob_two_right`, `lem_embed_prob_two_left`, `lem_embed_prob_three` | Repaired parts (2)–(3); see Formalization Notes §2 |
| Lemma 3.3 (`lem:reachable`, L679–684) | `lem_reachable` | Smallest witness tree bound `|T| < 2^|Q|` |
| Lemma 3.4 (`lem:bound`, L723–730) | `lem_bound` | Uniform context-embedding bound `n = 2^|Q|` |
| Theorem 3.5 (`thm:koga:trees`, L757–764) | `thm_koga_trees` | Sparse regular tree language omits a subtree |
| Definition 3.6 (Sinks, L799–806) | `TreeAutomaton.IsSink`, `DetTreeAutomaton.IsSink` | Nonemptiness noted in Formalization Notes §3 |
| Theorem 3.7 (`thm:tree:condition`, L810–823) | `thm_tree_condition` | Repaired for reduced complete DFAs & nonempty sinks; see Formalization Notes §3 |
| Remark 3.8 (Duality for density 1, L851–858) | `remark_tree_density_one` | Equivalent conditions for `ℙ_lim(L) = 1` |
| Corollary 3.9 (`cor:trees:decidable`, L868–874) | `cor_trees_decidable_sparse`, `cor_trees_decidable_dense`, `decideSparseOnList_eq_true_iff`, `decideDenseOnList_eq_true_iff` | Reuses `Cslib.Algorithms.Lean.DFS.sccs`; see Formalization Notes §4 |
| Theorem 3.10 (Unranked trees, L918–922) | `thm_unranked_trees` | Via Knuth encoding (`UnrankedTree.toBinary`) |
| Corollary 3.11 (`cor:non-regular`, L949–954) | `cor_non_regular` | Non-regularity of sparse subtree-universal tree languages |
| Example 3.12 (Symmetric trees, L956–971) | `symmetricTrees`, `isSparseTreeLang_symmetricTrees`, `not_isRegularTreeLang_symmetricTrees` | Non-regular sparse binary tree language |
| Lemma 3.13 (`lem:bst`, L1000–1004) | `lem_bst`, `lem_bst_left` | Random BST asymptotic probability `0` |
| Example 3.14 (`ex:bst`, L1019–1034) | `emptyLeftTrees`, `emptyLeftAutomaton`, `example_bst` | Contrast between uniform and random-BST models |
| Definition 4.1 (`def:infixlang`, L1045–1056) | `infixLang`, `IsInfixComplete` | Infix language and infix completeness |
| Lemma 4.2 (`lem:infixautomaton`, L1067–1075) | `lem_infixautomaton` | Closed reachability class criterion & uniform `(x, k)` |
| Corollary 4.3 (Deciding infix completeness, L1116–1118) | `cor_infix_complete_decidable` | Computable decision procedure for finite DFAs |
| Theorem 4.4 (`thm:infwords`, L1126–1131) | `thm_infwords`, `thm_infwords_counterexample_cylinder`, `cor_infwords_decidable_buchi`, `cor_infwords_decidable_union` | Rich-word & cylinder characterizations + computable decidability |

## Formalization Notes

During formalization of `arXiv:2507.03465v1`, four minor technical discrepancies were encountered in
the compiled preprint (`main.tex`). Each is witnessed by a compiling counterexample under standard
Lean axioms and repaired cleanly without affecting the paper's main conclusions:

1. **Measurability formula for $U V^\omega$ (`main.tex:445-447`, `arXiv:2507.03465v1`)**:
   The prose asserts $U V^\omega = \bigcap_{k \ge 1} \bigcup_{\ell \ge k} \{ w_1 w_2 \dots \mid w_1 \dots w_\ell \in U V^* \}$
   to justify measurability of regular $\omega$-languages. The theorem
   `Papers.arxiv_2507_03465.counterexample_omegaPow_lim_formula` shows that this set identity fails
   for $U = \{\varepsilon\}$ and $V = \{1 \cdot 0^m \mid m \in \mathbb{N}\}$ over $\Sigma = \mathrm{Fin}\, 2$:
   the word $1 0^\omega$ has infinitely many prefixes in $U V^*$ (every nonempty prefix lies in $V$),
   yet cannot be factored into infinitely many nonempty words of $V$. Every regular $\omega$-language
   is nevertheless Borel measurable: `Papers.arxiv_2507_03465.measurableSet_omegaLangEvent_of_isRegular`
   proves this unconditionally via Suslin's theorem (`MeasureTheory.AnalyticSet.measurableSet_of_compl`)
   and closure of regular $\omega$-languages under complement (`Cslib.ωLanguage.IsRegular.compl`).

2. **Root-label factor in Lemma 3.2(2)–(3) (`lem:embed:prob`, `main.tex:635-643`, proof `main.tex:663`, `arXiv:2507.03465v1`)**:
   The proof at `main.tex:663` writes $(L T^{-1}) T \subseteq L$, overlooking that $L T^{-1}$
   existentially quantifies over the root label $a \in \Sigma$ whereas right multiplication $(\cdot) T$
   attaches every label $a \in \Sigma$. Consequently, the literal bounds in parts (2) and (3) omit a
   factor of $|\Sigma|$ per quotient. Both literal inequalities are refuted by
   `Papers.arxiv_2507_03465.counterexample_lem_embed_prob_two` (on $\Sigma = \mathrm{Fin}\, 2$,
   $T = \mathrm{nil}$, $L = \{\mathrm{conc}(0, S, \mathrm{nil})\}$) and
   `Papers.arxiv_2507_03465.counterexample_lem_embed_prob_three` (on $\Sigma = \mathrm{Fin}\, 3$,
   $k = 1$, $T_1 = \mathrm{nil}$). Restoring the factor $|\Sigma|$ per quotient gives the sharp bounds
   `Papers.arxiv_2507_03465.lem_embed_prob_two_right`,
   `Papers.arxiv_2507_03465.lem_embed_prob_two_left`, and
   `Papers.arxiv_2507_03465.lem_embed_prob_three`, from which Theorem 3.5 (`thm_koga_trees`) and
   Theorem 3.7 (`thm_tree_condition`) follow unchanged.

3. **Hypotheses in Theorem 3.7 and Definition 3.6 (`thm:tree:condition`, `main.tex:799-823`, `arXiv:2507.03465v1`)**:
   Theorem 3.7 is stated for an arbitrary reduced tree automaton $\mathcal{A}$ and omits the
   condition $V \neq \emptyset$ from condition (3) (the sink definition at `main.tex:799-806` allows
   $V = \emptyset$). Three counterexamples establish that nonemptiness of $V$, determinism, and
   completeness are each required for the stated equivalence:
   - `Papers.arxiv_2507_03465.counterexample_tree_condition_empty_sink`: $V = \emptyset$ is always
     a sink disjoint from $A$, breaking $(3) \Rightarrow (1)$ for the universal language.
   - `Papers.arxiv_2507_03465.counterexample_tree_condition_nondet`: a 2-state reduced complete
     nondeterministic automaton recognizing all nonempty trees has a nonempty rejecting sink,
     breaking $(3) \Rightarrow (1)$.
   - `Papers.arxiv_2507_03465.counterexample_tree_condition_incomplete`: a 1-state reduced
     incomplete deterministic automaton recognizing a sparse language has no rejecting sink,
     breaking $(1) \Rightarrow (3)$.
   `Papers.arxiv_2507_03465.thm_tree_condition` proves the full equivalence for every reduced
   complete deterministic finite tree automaton and nonempty sinks `V.Nonempty` (which still covers
   every regular tree language by `Papers.arxiv_2507_03465.isRegularTreeLang_iff_exists_reduced_det`).

4. **State graph, reduction precondition, and running-time bound in Corollary 3.9 (`cor:trees:decidable`, `main.tex:868-896`, `arXiv:2507.03465v1`)**:
   Three refinements are needed in the algorithm and complexity analysis of Corollary 3.9:
   - The edge set of $G_{\mathcal{A}}$ at `main.tex:877` quantifies over $s \in Q$ rather than
     $s \in Q \cup \{\bot\}$, omitting transitions whose sibling is the empty tree $\bot$:
     `Papers.arxiv_2507_03465.counterexample_cor_trees_decidable_missing_bot` exhibits a 2-state
     reduced complete deterministic automaton with density 1 that has a spurious rejecting sink in
     the $\bot$-omitted graph.
   - If the input deterministic automaton is not reduced first, an unreachable rejecting sink can
     cause a false positive: `Papers.arxiv_2507_03465.counterexample_cor_trees_decidable_unreduced`
     witnesses this, and `Papers.arxiv_2507_03465.DetTreeAutomaton.reachableFinset` repairs it by
     restricting to reachable states before running SCC condensation.
   - The running time is stated as $O(n)$ (`main.tex:871`, analyzing $|E(G_{\mathcal{A}})| \le n|\Sigma|$
     at `main.tex:893`), whereas a binary tree automaton with $n$ states has a transition table of
     size $(n+1)^2 |\Sigma|$ and `G_𝒜` has $2n(n+1)|\Sigma|$ edges
     (`Papers.arxiv_2507_03465.DetTreeAutomaton.outDegreeSum_stateGraphAdj`).
     `Papers.arxiv_2507_03465.cor_trees_decidable_query_lower_bound` proves an $\Omega(n^2)$
     adversary query lower bound (any decision algorithm must inspect at least $m^2$ transition
     entries on $2m$-state automata), confirming that the SCC algorithm is optimal at
     $O(|Q| + |E(G_{\mathcal{A}})|) = O(n^2 |\Sigma|) = O(|\Delta|)$.
   Computable decision procedures are provided by
   `Papers.arxiv_2507_03465.cor_trees_decidable_sparse` and
   `Papers.arxiv_2507_03465.cor_trees_decidable_dense`.

## Verification

Build and check under the repository's mechanical verification suite:

```bash
lake build
lake exe module-system Papers.arxiv_2507_03465
lake exe axioms --module Papers.arxiv_2507_03465
lake exe runLinter --no-build
```
