# Formalization of `arXiv:2507.15316`: A Myhill–Nerode Type Characterization of 2detLIN Languages

This directory contains a complete, `sorry`-free Lean 4 (`v4.36.0`) formalization of Benedek Nagy's paper *A Myhill-Nerode Type Characterization of 2detLIN Languages* (EPTCS 422 / NCMA 2025), verified under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Source & Attribution

- **Title**: *A Myhill-Nerode Type Characterization of 2detLIN Languages*
- **Author(s)**: Benedek Nagy
- **Copyright**: Copyright © 2025 Benedek Nagy (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2507.15316 (`arXiv:2507.15316`); DOI: https://doi.org/10.4204/EPTCS.422.6
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Upstream Declarations Reused

The formalization builds directly on canonical formal-language carriers from `Mathlib` and `Cslib`:

- `Mathlib.Computability.Language`: `Language`, `Language.leftQuotient`
- `Mathlib.Computability.DFA`: `DFA`, `DFA.eval`, `DFA.evalFrom`, `DFA.accepts`, `Language.IsRegular`
- `Mathlib.Computability.MyhillNerode`: `Language.isRegular_iff_finite_range_leftQuotient`
- `Mathlib.Computability.ContextFreeGrammar`: `ContextFreeGrammar`, `ContextFreeRule`, `Symbol`, `ContextFreeGrammar.language`
- `Cslib.Computability.Languages.MyhillNerode`: `Language.NerodeQuotient`, `Language.IsRegular.iff_finite_nerodeQuotient`

## Module Organization

| File | Contents |
| --- | --- |
| `Papers/arxiv_2507_15316.lean` | Public umbrella re-exporting all submodules under `Papers.arxiv_2507_15316` |
| `Papers/arxiv_2507_15316/Defs.lean` | Core definitions: `LinearAutomaton`, determinism, completeness, `Is2detLIN`, `Presu`, `twoSidedQuotient`, `PresuEquiv`, `IsPseudoBC`, `IsBC`, `IsCompleteBC`, `HasCrossingPair`, `bcIndex`, and `IsRatedLinearGrammar` / `IsKRatedLinear` / `IsFixRatedLinear` |
| `Papers/arxiv_2507_15316/LinearAutomata.lean` | Proposition 1 (`linDET1head`), Lemma 1 (`lemIMPORTANT`), Proposition 2 (`Compl-linDET`), Lemma 3 (`DETclaim`), sink completion, reachable restriction, and complement closure of `2detLIN` |
| `Papers/arxiv_2507_15316/BorderClassification.lean` | Lemma 2 (`lem:pseudoBC`), Algorithm 1 (`algo1PseudoBC`), Claims 1–4, Theorem 1 (`thm:1`), Theorem 2 (`thm:MN2`, `thm_MN2_of_headConsistent_bc`, `thm_MN2_arbitrary_BC_counterexample`), and Proposition 3 (`prop:complem`) |
| `Papers/arxiv_2507_15316/KRatedGrammar.lean` | Inductive linear derivations (`LinDerives`) and finite normalized `(m, n)`-rated transition systems (`NormRatedSystem`, `exists_normRatedSystem_of_ratedLinear`) |
| `Papers/arxiv_2507_15316/KRatedLinear.lean` | Alternating `(n left, m right)` head schedules (`HasAlternatingHeadSchedule`), Theorem 3 (`k-ratedTHM`), sharpness witness for `(pseudo)`, Corollary 1 (`corr`), canonical bijections with `Set.range L.leftQuotient` and `Cslib`'s `L.NerodeQuotient`, and infinite left-only BC index for non-regular languages |
| `Papers/arxiv_2507_15316/Examples.lean` | Examples 1, 2, and 5 (`a* b*`, palindromes over `Fin 3`, `{a^n b^n c^n} ∉ 2detLIN`), non-regularity of palindromes, and joint non-vacuity witness for `thm_MN2_of_headConsistent_bc` |
| `Papers/arxiv_2507_15316/ExamplesRated.lean` | Examples 3 and 4 (`{1^n 0^{3n}}` with literal-BC disproof and repaired index-6 BC; 10-state even-length palindrome automaton matching all eight languages `L₁..L₈`) |

## Paper-to-Lean Correspondence

All theorem names below live in namespace `Papers.arxiv_2507_15316`.

| Paper item (`main.tex`) | Lean declaration |
| --- | --- |
| Defs. of regular, linear, `k`-rated, fix-rated linear grammars (`main.tex:161-165`) | `IsRegularGrammar`, `IsLinearGrammar`, `IsRatedLinearGrammar`, `IsKRatedLinear`, `IsFixRatedLinear` |
| Defs. of linear automata, configurations, `2detLIN` (`main.tex:172-205`) | `LinearAutomaton`, `LinearAutomaton.Step`, `LinearAutomaton.Steps`, `LinearAutomaton.TraceSteps`, `LinearAutomaton.language`, `LinearAutomaton.IsStepDeterministic`, `LinearAutomaton.IsOneHeadDeterministic`, `Is2detLIN` |
| Proposition 1 (`linDET1head`, `main.tex:207-218`) | `LinearAutomaton.isStepDeterministic_iff_isOneHeadDeterministic` (`[Nontrivial T]`), `LinearAutomaton.linDET1head_unary_counterexample`, `LinearAutomaton.is2detLIN_iff_stepDeterministic` |
| Defs. of complete automaton & reachable states (`main.tex:199,224-226`) | `LinearAutomaton.IsComplete`, `LinearAutomaton.AllStatesReachable`, `LinearAutomaton.IsCompleteOneHead` |
| Proposition 2 (`Compl-linDET`, `main.tex:228-239`) | `LinearAutomaton.isComplete_iff_isCompleteOneHead`, `LinearAutomaton.isComplete_iff_isCompleteOneHead_of_stepDeterministic` |
| Sink-state completion & complement closure (`main.tex:241-244,755-762`) | `LinearAutomaton.completeWithSink`, `LinearAutomaton.is2detLIN_iff_completeOneHead`, `LinearAutomaton.is2detLIN_compl` |
| Lemma 1 (`lemIMPORTANT`, `main.tex:252-259`) | `LinearAutomaton.lemIMPORTANT`, `LinearAutomaton.IsStepDeterministic.twoSidedQuotient_eq_acceptsFrom` |
| Defs. of presu, `≡_L`, BC, pseudo BC, completeness, crossing pair, index (`main.tex:287-320`) | `Presu`, `twoSidedQuotient`, `PresuEquiv`, `IsPseudoBC`, `IsBC`, `IsCompleteBC`, `HasCrossingPair`, `bcIndex` |
| Example 1 (`main.tex:311-316`) | `aStarBStar`, `example1Omega1`, `example1_omega1_spec`, `example1Omega2`, `example1_omega2_spec` |
| Lemma 2 (`lem:pseudoBC`, `main.tex:323-328`) | `mergePseudoBC`, `lem_pseudoBC` |
| Lemma 3 (`DETclaim`, `main.tex:332-337`) | `LinearAutomaton.IsCompleteOneHead.existsUnique_traceFrom`, `LinearAutomaton.IsCompleteOneHead.existsUnique_presu` |
| Theorem 1 (`thm:1`, `main.tex:344-533`) | `automatonOfBC`, `language_automatonOfBC`, `thm_1`, `exists_bc_index_le_states` |
| Algorithm 1 (`main.tex:360-394`) | `algo1Level`, `algo1Class`, `algo1PseudoBC` |
| Claim 1 (`main.tex:415-419`) | `claim1_algo1` |
| Claim 2 (`main.tex:427-430`) | `claim2_algo1_no_crossing` |
| Claim 3 (`main.tex:462-464`) | `claim3_step_presu` |
| Claim 4 (`main.tex:471-474`) | `claim4_uniform_head` |
| Example 2 (`main.tex:541-571`) | `palindromeLang`, `palindromeAutomaton`, `palClass`, `palindromeAutomaton_spec`, `palindromeLang_is1Rated_is2detLIN_not_regular` |
| Example 3 (`main.tex:574-610`) | `threeRatedLang`, `threeRatedAutomaton`, `threeRatedAutomaton_spec`, `example3_literalBC_not_complete_and_has_crossing`, `example3RepairedBC`, `example3_repairedBC_spec` |
| Example 4 (`main.tex:615-639`) | `evenPalindromeLang`, `evenPalindromeAutomaton`, `evenPalStateLang`, `evenPalindromeAutomaton_spec` |
| Example 5 (`main.tex:644-665`) | `anbncnLang`, `anbncn_not_presuEquiv`, `anbncn_not_is2detLIN` |
| Theorem 2 (`thm:MN2`, `main.tex:677-690`) | `thm_MN2`, `IsHeadConsistentBC`, `thm_MN2_of_headConsistent_bc`, `thm_MN2_arbitrary_BC_counterexample`, `thm_MN2_of_headConsistent_bc_nonvacuous` |
| Theorem 3 (`k-ratedTHM`, `main.tex:696-712`) | `HasAlternatingHeadSchedule`, `thm_kRated`, `isKRatedLinear_is2detLIN`, `isFixRatedLinear_is2detLIN`, `kRated_true_bc_counterexample` |
| Corollary 1 (`corr`, `main.tex:723-725`) | `leftOnlyLinearToDFA`, `isRegular_of_isZeroRatedLinear`, `isZeroRatedLinear_of_isRegular`, `isZeroRatedLinear_iff_isRegular`, `isRegular_is2detLIN`, `leftOnlyBC`, `leftOnlyBCEquivLeftQuotient`, `leftOnlyBCEquivNerodeQuotient`, `corr_myhill_nerode`, `isRegular_iff_finite_leftOnlyBC_cslib` |
| Remark on infinite left-only BC index (`main.tex:740-742`) | `leftOnlyBC_infinite_of_not_isRegular` |
| Proposition 3 (`prop:complem`, `main.tex:755-762`) | `presuEquiv_compl_iff`, `isPseudoBC_compl_iff`, `isBC_compl_iff`, `algo1PseudoBC_compl`, `prop_complem` |

## Formalization Notes

During formalization of `arXiv:2507.15316`, four subtle mathematical edge cases in the source text were identified, analyzed with explicit witnesses on standard Lean axioms, and handled cleanly:

1. **Proposition 1 (`linDET1head`, `main.tex:207-218`) on unary alphabets (`|T| = 1`)**: Under the literal configuration-step definition (`main.tex:201-203`), a single-state automaton over `Unit` that transitions on `()` with both the left head and the right head to itself is configuration-step deterministic (since for every unary word `a^k`, removing the first letter and removing the last letter yield the identical configuration), yet does not satisfy the structural one-head-per-state condition. This is recorded in `LinearAutomaton.linDET1head_unary_counterexample`. Over any alphabet with at least two symbols (`[Nontrivial T]`), the equivalence holds unconditionally (`LinearAutomaton.isStepDeterministic_iff_isOneHeadDeterministic`), and the resulting language class `Is2detLIN` coincides under both determinism definitions over *every* alphabet (`LinearAutomaton.is2detLIN_iff_stepDeterministic`).
2. **Automaton construction in Theorem 1 (`main.tex:496-518`) and Theorem 2 (`thm:MN2`, `main.tex:677-690`)**: The proof of the "if" direction of Theorem 1 assigns two states `q_i, p_i` to each class `C_i` of a given complete crossing-free finite BC `Ω` and defines a single next state per `(q_i, a)` or `(p_i, a)`. For an arbitrary `Ω`, distinct presus in the same class `C_i` that both step with the same head can transition to presus that subsequently step with opposite heads: for `L = ⊤` over `Bool`, the 1-class BC generated by a 4-state automaton has both `(a, λ)` and `(b, λ)` stepping left in `C_1`, while `(aa, λ)` steps left and `(ba, λ)` steps right, so no 2-state (one left, one right) automaton can trace `Ω` (`thm_MN2_arbitrary_BC_counterexample`). Both headline statements remain completely true: Theorem 1 is proved in full generality by selecting a single representative presu per class (`automatonOfBC`, `thm_1`, yielding at most `bcIndex Ω` states), Theorem 2's existential formulation holds unconditionally (`thm_MN2`), and the sharp head-consistency condition `IsHeadConsistentBC Ω` validates the exact 2-state-per-class matching construction (`thm_MN2_of_headConsistent_bc`, witnessed non-vacuously on `palindromeLang` by `thm_MN2_of_headConsistent_bc_nonvacuous`).
3. **Example 3 (`L = {1^n 0^{3n}}`, `main.tex:574-610`)**: The 7-state reachable complete deterministic linear automaton given by the table on `main.tex:597-600` is completely sound and accepts `{1^n 0^{3n}}` (`threeRatedAutomaton_spec`). However, in the printed list of classes on `main.tex:579-590`, `C₂ = {(1^{n+1}, 0^{3n}) | n ∈ ℕ}` omits the restriction `n = 0` and `C₅ = {(1^n, 0^{3n+1}) | n ∈ ℕ}` omits `n > 0`. Literally as printed, the word `0` has both `(λ, 0) ∈ C₅` and `(0, λ) ∈ C₆`, which simultaneously breaks completeness and creates a crossing pair (`example3_literalBC_not_complete_and_has_crossing`). Restricting `C₂` to `{(1, λ)}` and `C₅` to `n > 0` matches the six union clauses of `C₆` and equals `mergePseudoBC threeRatedLang (algo1PseudoBC threeRatedAutomaton)`, giving a complete, crossing-free BC of index `6` (`example3_repairedBC_spec`). (On `main.tex:608`, the prose also writes `q_0` where the table's initial state is `q_1`.)
4. **Theorem 3 (`k-ratedTHM`, `main.tex:696-712`) and Corollary 1 (`corr`, `main.tex:723-725`)**: The parenthetical `(pseudo)` in Theorem 3 (`main.tex:698`) is strictly necessary whenever `m ≥ 1`: on `L = ⊤` over `Bool` with `k = 1/1`, any true BC has a single equivalence class, so no true BC can simultaneously contain the `(1 left, 1 right)` schedule presus and step uniformly within each class (`kRated_true_bc_counterexample`). In Corollary 1, the direction `L.IsRegular → IsKRatedLinear 0 1 L` (`isZeroRatedLinear_of_isRegular`) includes `[Finite T]`, reflecting the paper's standing finite-alphabet assumption (`main.tex:161`), since `Mathlib`'s `ContextFreeGrammar.rules` is a `Finset`.
