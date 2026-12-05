# Universally Wheeler Languages (`arXiv:2504.19537`)

Lean 4 (`v4.36.0`) formalization of *Universally Wheeler Languages* by Ruben Becker, Giuseppa Castiglione, Giovanna D'Agostino, Alberto Policriti, Nicola Prezza, Antonio Restivo, and Brian Riccardi (`arXiv:2504.19537v1`), proved entirely under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`, `admit`, `native_decide`, or custom axioms.

## Source & Attribution

- **Title**: *Universally Wheeler Languages*
- **Author(s)**: Ruben Becker, Giuseppa Castiglione, Giovanna D'Agostino, Alberto Policriti, Nicola Prezza, Antonio Restivo, Brian Riccardi
- **Copyright**: Copyright © 2025 Ruben Becker, Giuseppa Castiglione, Giovanna D'Agostino, Alberto Policriti, Nicola Prezza, Antonio Restivo, Brian Riccardi (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2504.19537v1 (`arXiv:2504.19537v1`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Conditional Hypotheses

- **Explicit conjecture/preprint hypotheses (not kernel axioms):** Conditional quadratic lower-bound theorems in `LowerBound.lean` take `Cslib.Complexity.OVH` (Orthogonal Vectors Hypothesis) or `Cslib.Complexity.SETH` (Strong Exponential Time Hypothesis) as explicit `Prop` parameters, alongside the unconditional fine-grained transfer theorem `Papers.arxiv_2504_19537.decidableInTimeO_OV_of_uwMinDFA`.

## Formalization Notes

### 1. Incoming-Label Cap in Lemma 8 and Algorithm 1 (`main.tex:468-488, 505-549, 878-891`)

In `arXiv:2504.19537`, Section 4.1 (`main.tex:468-488`) and Appendix C (`main.tex:878-891`) define `λ'(p)` by retaining at most `2` incoming labels for each state `p`, and state in Lemma 8 (`lemma:P-table-geq2`) that `|P[p, q]| ≥ 2 ↔ |P_{λ'}[p, q]| ≥ 2`, which is then used in Algorithm 1 (`algo:T-table-new`, `main.tex:505-549`).

When `|Σ| ≥ 3`, retaining at most `2` incoming labels per state does not in general preserve `|P[p, q]| ≥ 2`. Suppose `(a, b)` and `(b, c)` lie in `P[p, q]` because `p'` has incoming labels `{a, b}` and `q'` has `{b, c}` (or `{a, b, c}`), and `λ'(p')` drops a third label needed to form a second distinct pair with `λ'(q')`. Concretely, in `WitnessTable.lean`, we construct a 6-state minimal trimmed partial DFA `cap2CounterDFA` over `Cap2CounterAlpha = {a, b, c}` recognizing `{a, c}(ab)* ∪ {bb}(ab)*a`, together with a cap-2 incoming-label map `cap2CounterLam` keeping the two smallest incoming labels of every state, and prove under standard Lean axioms:

- `Papers.arxiv_2504_19537.cap2CounterDFA_isMinimalTrimmed` and `Papers.arxiv_2504_19537.cap2CounterLam_isMaximalCap2` (standing and local hypotheses satisfied);
- `Papers.arxiv_2504_19537.lemma_P_table_geq2_cap2_counterexample`: for distinct states `p₀ ≠ q₀` of `cap2CounterDFA`, `2 ≤ |P[p₀, q₀]|` whereas `|P_{λ'}[p₀, q₀]| = 1`;
- `Papers.arxiv_2504_19537.algo1_cap2_counterexample`: the cap-2 witness graph is acyclic even though `cap2CounterDFA.accepts` is not universally Wheeler.

Replacing the per-state cap `2` by `3` (`PDFA.IsMaximalIncomingCap M 3 lam`, retaining up to `3` distinct incoming labels per state) yields the sharp repair with the exact same `O(n² + nm)` asymptotic complexity independent of `|Σ|`:

- `Papers.arxiv_2504_19537.PDFA.two_le_ncard_pTable_iff_two_le_ncard_pTableApprox_cap3`: for every finite alphabet, every trimmed DFA `M`, every maximal cap-3 incoming-label map `lam`, and all `p ≠ q`, `2 ≤ |P[p, q]| ↔ 2 ≤ |P_{lam}[p, q]|`;
- `Papers.arxiv_2504_19537.uwTester_eq_true_iff`, `Papers.arxiv_2504_19537.uwTesterWork_le`, and `Papers.arxiv_2504_19537.uwTester_cap2CounterDFA`: the full 4-phase repaired Algorithm 1 decides `IsUniversallyWheeler M.accepts` in at most `24 n² + 6 n m + m` steps and outputs `false` on `cap2CounterDFA`.

### 2. Orthogonal Vectors Reduction and Conditional Lower Bound (`main.tex:563-598`)

For Lemma 9 (`lemma: reduction`, `main.tex:577-598`), `OVReduction.lean`, `OVChains.lean`, `OVMinimality.lean`, and `OVLemma9.lean` construct an explicit 3-letter (`OVAlpha = {#, 0, 1}`) 5-separator arithmetic-trie partial DFA `ovCoreDFA` (extended to all instances as `ovDFA`), proved trimmed, Myhill–Nerode minimal, of transition count `(n₁ + n₂)(d + 2 k + 11) ≤ m ≤ 2 ((n₁ + n₂)(d + 5 k + 18) + 5)` (i.e., `Θ(N(d + log N))`), and satisfying `p ∈ OV ↔ ¬ IsUniversallyWheeler (ovDFA p).accepts`.

For Theorem 2 (`thm:lower bound`, `main.tex:572-575`), `OVEncoding.lean`, `OVEncodingCorrect.lean`, `OVEncodingTime.lean`, and `LowerBound.lean` build on the multi-tape Turing machine complexity library in `CslibFrontier` (`Cslib.Complexity.OV`, `Cslib.Complexity.OVH`, `Cslib.Complexity.SETH`, `Cslib.Complexity.OVH_of_SETH`). Because `Cslib.Complexity.OVH` is unresolved in `CslibFrontier` while `Cslib.Complexity.SETH` is refuted in a separate `CslibFrontier` counting-endpoint module (not imported here), `LowerBound.lean` states and proves:

1. the **unconditional** fine-grained transfer `decidableInTimeO_OV_of_uwMinDFA` (any strongly subquadratic `O(L^{2 - ε})` decider distinguishing universally Wheeler from non-universally-Wheeler minimal trimmed DFAs yields a strongly subquadratic decider for `OV`),
2. the conditional quadratic lower bounds under `OVH` in encoding length `L`, total size `(n + m)^{2 - ε} + L`, and transition count `m^{2 - ε} + L`, and
3. the corresponding `SETH` corollaries via `Cslib.Complexity.OVH_of_SETH`.

## Module Architecture

All declarations live in `namespace Papers.arxiv_2504_19537` and are exported via `Papers/arxiv_2504_19537.lean`:

| Module | Contents |
| :--- | :--- |
| `Defs.lean` | `PDFA`, canonical Myhill–Nerode `minCompleteDFA` and `minTrimmedDFA`, `colexLt`/`colexLe`, `IsWheelerDFA`, `IsWheelerLanguage`, `IsExistentiallyWheeler`, `IsUniversallyWheeler`, `IntertwinedAt`/`Intertwined`, `IsDefinite`, `IsReverseDefinite`, `IsStrictlyLocallyTestable`, `pTable`, `pTableApprox`, `uwGraphVerts`/`uwGraphEdge`/`uwGraphAcyclic`. |
| `WheelerAutomata.lean` | Input-consistency, reaching-set convexity, uniqueness of Wheeler orders, convex Myhill–Nerode quotient construction, word-power co-lexicographical lemmas, and Figure 1 (`fig1WDFA`). |
| `Wheeler.lean` | Theorem 3 (`th:Wheeler`), Lemma 1 (`lem:wcycle`), and Lemma 2 (`lem:3cycles`). |
| `StrictlyLocallyTestable.lean` | Caron's theorem (Lemma 3), `SLT ⊆ UW` and `DEF ∪ RDEF ⊆ UW` (Lemma 4), Remark 1 (`rem:careful`), and Remark 2 (`rem:complement`). |
| `Definite.lean` | Lemma 5 (`lem:Sigma^*`), unary-alphabet equivalences, Lemma 6 (`lemma:esiste`), Corollary 1 (`cor:nonSigma^*`), Theorem 1 (`th:antonio`), Example 1 (`ap:ex`), and Example 2 (`ex`). |
| `WitnessTable.lean` | Corollary 2 (`cor:strategy`), Corollary 3 (`cor:testingUW`), Equation (1), Lemma 7 (`lem:Pgeq2`), cap-2 counterexamples for Lemma 8 and Algorithm 1, and sharp cap-3 repair of Lemma 8. |
| `WitnessPropagation.lean` | Product transition bound `|E(D²)| ≤ n m`, `AdjRep`, and Phases 1–3 (`computeLam3`, `uwBaseQueue`, `uwPropRun`) of repaired Algorithm 1. |
| `Algorithm.lean` | Phase 4 Kahn topological peeling (`kahnIsAcyclic`) and full `O(n² + nm)` repaired Algorithm 1 (`uwTester`, `uwTesterWork`) with concrete witnesses. |
| `OVReduction.lean` | `OVAlpha = {#, 0, 1}`, 5-separator arithmetic-trie DFA `ovCoreDFA`, canonical injective integer coding `OVState.toNat`, and intertwining Property (2). |
| `OVChains.lean` | Path and chain evaluation lemmas for `vecA`, `vecB`, `tailA`, `midB`, `sepB4`, `sepB5`, and arithmetic tries. |
| `OVMinimality.lean` | Trimmedness (`ovCoreDFA_isTrimmed`) and Myhill–Nerode minimality (`ovCoreDFA_isMinimalTrimmed`). |
| `OVLemma9.lean` | Cycle synchronization (`ovCoreDFA_common_cycle_iff`), edge bounds `Θ(N(d + log N))`, unified `ovDFA`, Lemma 9 (`ov_iff_exists_intertwined_cycle`, `ov_iff_not_isUniversallyWheeler`), and YES/NO witnesses. |
| `OVEncoding.lean` | `EncDFA`, `encDFA`, `UWMinDFA`, Pass 1 scanner `ovScanParams`, and Pass 2 streaming emitter `ovToEncDFA`. |
| `OVEncodingCorrect.lean` | Validity, isomorphism `ovToEncDFA_iso`, minimality, `ovToEncDFA_mem_uwMinDFA_iff`, and YES/NO witnesses. |
| `OVEncodingTime.lean` | Multi-tape TM running-time bound `exists_computableInO_ovToEncDFA` (`O((L + 1)(d + log L + 1)^D)`). |
| `LowerBound.lean` | Theorem 2 (`thm:lower bound`): unconditional OV transfer, `OVH` lower bounds, and `SETH` corollaries. |

## Paper-to-Lean Theorem Mapping

| Source Item (`main.tex`) | Lean Declaration(s) | Module |
| :--- | :--- | :--- |
| Def. 1 (`def:wheeler automaton`, L176–185) | `PDFA.IsWheelerOrder`, `PDFA.IsWheelerDFA` | `Defs.lean` |
| Fig. 1 (`fig:example WDFA`, L192–218) | `fig1WDFA`, `fig1WDFA_isWheelerOrder`, `fig1WDFA_wheelerOrder_unique` | `WheelerAutomata.lean` |
| Def. 2 (`def:WL`, L229–231) | `IsWheelerLanguage` | `Defs.lean` |
| Def. 3 (`def: intr`, L238–244) | `PDFA.IntertwinedAt`, `PDFA.Intertwined` | `Defs.lean` |
| Lemma 1 (`lem:wcycle`, L248–253, 622–648) | `not_isWheelerLanguage_iff_prod_cycle`, `not_isWheelerLanguage_iff_prod_cycle_of_minimal` | `Wheeler.lean` |
| Def. 4 (EW / UW, L266–273) | `IsExistentiallyWheeler`, `IsUniversallyWheeler` | `Defs.lean` |
| Lemma 2 (`lem:3cycles`, L278–280, 651–658) | `not_isExistentiallyWheeler_of_three_cycles` | `Wheeler.lean` |
| Def. 5 (DEF / RDEF / SLT, L291–296) | `IsDefinite`, `IsReverseDefinite`, `IsStrictlyLocallyTestable` | `Defs.lean` |
| Lemma 3 (`lem:caron`, L303–304) | `not_isStrictlyLocallyTestable_iff_two_cycles` | `StrictlyLocallyTestable.lean` |
| Lemma 4 (`lem:slt_are_uw`, L309–310) | `IsStrictlyLocallyTestable.isUniversallyWheeler`, `IsDefinite.isUniversallyWheeler`, `IsReverseDefinite.isUniversallyWheeler` | `StrictlyLocallyTestable.lean` |
| Remark 1 (`rem:careful`, L317–332) | `minCompleteQ₁`, `minCompleteQ₂`, `minCompleteQ₃`, `remark_careful_Q₁`, `remark_careful_Q₂` | `StrictlyLocallyTestable.lean` |
| Remark 2 (`rem:complement`, L338–343) | `isWheelerLanguage_compl_of_prefixes_eq_univ`, `isUniversallyWheeler_compl_of_prefixes_eq_univ` | `StrictlyLocallyTestable.lean` |
| Lemma 5 (`lem:Sigma^*`, L346–348, 660–697) | `isDefinite_iff_finite_or_uw_prefixes_univ` | `Definite.lean` |
| Unary alphabet (`\|Σ\| = 1`, L351–352) | `isUniversallyWheeler_iff_finite_or_cofinite_of_card_eq_one`, `isDefinite_iff_finite_or_cofinite_of_card_eq_one`, `isReverseDefinite_iff_finite_or_cofinite_of_card_eq_one`, `isUniversallyWheeler_iff_isExistentiallyWheeler_of_card_eq_one` | `Definite.lean` |
| Lemma 6 (`lemma:esiste`, L355–359, 700–733) | `exists_not_isWheelerLanguage_compl_iff_inter_prefixes_infinite` | `Definite.lean` |
| Corollary 1 (`cor:nonSigma^*`, L363–388) | `isUniversallyWheeler_and_compl_iff_isReverseDefinite` | `Definite.lean` |
| Theorem 1 (`th:antonio`, L393–402) | `isUniversallyWheeler_and_compl_iff_definite_or_reverseDefinite` | `Definite.lean` |
| Corollary 2 (`cor:strategy`, L417–421) | `not_isUniversallyWheeler_iff_prod_cycle`, `not_isUniversallyWheeler_iff_prod_cycle_of_minimal` | `WitnessTable.lean` |
| Def. 6 (`def:graph V E`, L423–425) | `PDFA.uwGraphVerts`, `PDFA.uwGraphEdge`, `PDFA.uwGraphAcyclic` | `Defs.lean` |
| Corollary 3 (`cor:testingUW`, L427–429) | `isUniversallyWheeler_iff_uwGraphAcyclic`, `isUniversallyWheeler_iff_uwGraphAcyclic_of_minimal` | `WitnessTable.lean` |
| Def. 7 (`P[p, q]`, L438–447) | `WitnessPair`, `PDFA.StateSuffix`, `PDFA.pTable` | `Defs.lean` |
| Equation (1) (`formula: equiv P`, L450–457) | `PDFA.mem_pTable_letters_iff_incoming` | `WitnessTable.lean` |
| Lemma 7 (`lem:Pgeq2`, L459–461, 855–875) | `PDFA.intertwined_iff_two_le_ncard_pTable` | `WitnessTable.lean` |
| Lemma 8 (`lemma:P-table-geq2`, L486–488, 878–891) | Cap-2 counterexample `lemma_P_table_geq2_cap2_counterexample`; sharp cap-3 repair `PDFA.two_le_ncard_pTable_iff_two_le_ncard_pTableApprox_cap3` | `WitnessTable.lean` |
| Algorithm 1 (`algo:T-table-new`, L505–561) | Cap-2 counterexample `algo1_cap2_counterexample`; repaired `uwTester`, `uwTesterWork`, `uwTester_eq_true_iff`, `uwTesterWork_le` (`≤ 24 n² + 6 n m + m`) | `WitnessTable.lean`, `WitnessPropagation.lean`, `Algorithm.lean` |
| Def. 8 (`def:OV`, L565–567) | `Cslib.Complexity.OV` (upstream `CslibFrontier`) | `OVReduction.lean` |
| Theorem 2 (`thm:lower bound`, L572–575) | `decidableInTimeO_OV_of_uwMinDFA`, `not_decidableInTimeO_uwMinDFA_{of_OVH,size_of_OVH,edges_of_OVH}`, `not_decidableInTimeO_UWMinDFA_{of_OVH,size_of_OVH,edges_of_OVH}` (and `*_of_SETH` corollaries) | `LowerBound.lean` |
| Lemma 9 (`lemma: reduction`, L577–598) | `ovDFA`, `ovDFA_isMinimalTrimmed`, `ovCoreDFA_numEdges_le`, `ovCoreDFA_numEdges_ge`, `ov_iff_exists_intertwined_cycle`, `ov_iff_not_isUniversallyWheeler`, `ovToEncDFA`, `ovToEncDFA_iso`, `ovToEncDFA_mem_uwMinDFA_iff`, `exists_computableInO_ovToEncDFA` | `OVReduction.lean`–`OVEncodingTime.lean` |
| Theorem 3 (`th:Wheeler`, L614–620) | `not_isWheelerLanguage_iff_alanko_cycles` | `Wheeler.lean` |
| Example 1 (`ap:ex`, L738–812) | `Ex1Alpha`, `ex1CompleteDFA`, `ex1CompleteDFA_has_both_absorbing` | `Definite.lean` |
| Example 2 (`ex`, L814–849) | `Ex2Alpha`, `ex2DFA`, `ex2ComplDFA`, `not_closed_under_compl_isUniversallyWheeler` | `Definite.lean` |

## Upstream Dependencies Reused

- **`Mathlib`**: `DFA`, `Language`, `Language.IsRegular`, `Language.leftQuotient`, Myhill–Nerode equivalence (`Mathlib.Computability.MyhillNerode`), `List.Lex`, `Finset`/`Set.ncard`, `Real.rpow`.
- **`CslibFrontier`**: `Cslib.Complexity.OV`, `Cslib.Complexity.OVH`, `Cslib.Complexity.SETH`, `Cslib.Complexity.OVH_of_SETH`, `Cslib.Complexity.DecidableInTimeO`, `Cslib.Complexity.ComputableInO`, `Turing.MultiTapeTM.ComputableInPolyTime`, `Turing.MultiTapeTM.ComputableTidilyInTimeAndSpace.streamFold`, `Turing.MultiTapeTM.ComputableInTimeAndSpace.foldl_bits_stream`, `Nat.exists_size_add_one_pow_le_mul_rpow`.
