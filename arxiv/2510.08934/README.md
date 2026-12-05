# Formalization of "On the Golden Ratio and Stable Self-Application" (`arXiv:2510.08934v1`)

## Formalization Notes

This document records statement-level clarifications identified while formalizing Milan Rosko, *On the Golden Ratio and Stable Self-Application* (`arXiv:2510.08934v1`, `content.tex`).

### 1. Trailing Zeros in Nonadjacent Fibonacci Binary Words

- **Location**: `content.tex` (`\label{subsec:fibonacci-normal-forms}`, lines 166–175).
- **Source statement**:
  The paper defines finite binary words $\epsilon = (\epsilon_1, \dots, \epsilon_k)$ with evaluation $\langle \epsilon \rangle_F = \sum_{i=1}^k \epsilon_i F_i$ (empty word representing $0$), defines nonadjacency by $\epsilon_i \epsilon_{i+1} = 0$ for all $i < k$, and states: *"By Zeckendorf representation, every $n \in \mathbb{N}$ has a unique nonadjacent Fibonacci word representing it."*
- **Note**:
  Without an additional canonicality restriction forbidding trailing zero digits ($\epsilon_k = 0$ when $k > 0$), nonadjacent binary words representing a given $n \in \mathbb{N}$ are not unique: appending trailing `0` bits preserves nonadjacency and leaves $\langle \epsilon \rangle_F$ unchanged.
- **Verified counterexamples and disproof**:
  In [`Papers/arxiv_2510_08934/FibonacciNormalForm.lean`](Papers/arxiv_2510_08934/FibonacciNormalForm.lean), the theorem `Papers.arxiv_2510_08934.nonadjacent_trailing_zero_nonunique_witness` verifies:
  1. `[false] ≠ []`, both `IsNonadjacentFibWord [false]` and `IsNonadjacentFibWord []` hold, and `fibWordVal [false] = 0 = fibWordVal []`;
  2. `[true, false] ≠ [true]`, both `IsNonadjacentFibWord [true, false]` and `IsNonadjacentFibWord [true]` hold, and `fibWordVal [true, false] = 1 = fibWordVal [true]`.
  From this, `Papers.arxiv_2510_08934.not_unique_nonadjacentFibWord` proves `¬ ∀ n : ℕ, ∃! w : List Bool, IsNonadjacentFibWord w ∧ fibWordVal w = n` under standard Lean axioms.
- **Resolution in formalization**:
  We define `IsCanonicalFibWord w` (`w = [] ∨ w.getLast? = some true`) and `IsZeckendorfWord w` (`IsNonadjacentFibWord w ∧ IsCanonicalFibWord w`), matching Zeckendorf's canonical representation (Zeckendorf 1972) with no trailing zero digits. Under `IsZeckendorfWord`, `zeckendorfWordEquiv` establishes the exact bijection `ℕ ≃ {w : List Bool // IsZeckendorfWord w}`, and both the canonical relation (`primrecRel_isZeckendorfRepOf`) and the unnormalized nonadjacent relation (`primrecRel_isNonadjacentRepOf`) are proved primitive recursive.

## Source & Attribution

- **Title**: *On the Golden Ratio and Stable Self-Application*
- **Author(s)**: Milan Rosko
- **Copyright**: Copyright © 2026 Milan Rosko (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2510.08934 (`arXiv:2510.08934v1`); arXiv math.LO (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Verification Scope

- **Formalized version**: `arXiv:2510.08934v1` (`content.tex`).
- **Axioms**: Every result in `Papers/arxiv_2510_08934/` and the companion reusable primitive-recursiveness library `PaperLib/Computability/Primrec/Zeckendorf.lean` is proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s and zero extra axioms.
- **Namespace isolation**: All paper-specific declarations live inside `namespace Papers.arxiv_2510_08934`.
- **Formalization notes**: Section 2.4 (`content.tex`, lines 166–175) states uniqueness of nonadjacent Fibonacci binary words without excluding trailing zero digits; `## Formalization Notes` documents the disproof (`not_unique_nonadjacentFibWord`), concrete counterexamples (`nonadjacent_trailing_zero_nonunique_witness`), and the canonical no-trailing-zero condition (`IsCanonicalFibWord`) restoring uniqueness.

## Module Architecture

| Module | Mathematical Content |
|:--- |:--- |
| [`Papers/arxiv_2510_08934.lean`](Papers/arxiv_2510_08934/) | Root export module for the formalization |
| [`Resonance.lean`](Papers/arxiv_2510_08934/Resonance.lean) | Proportional scaling, golden resonance uniqueness, reciprocal update `R(x) = 1 + 1/x`, all-ones continued fraction `[1; 1, 1, ...]`, Hurwitz extremality, and Figures 1–2 Fibonacci alignments |
| [`CarrylessPairing.lean`](Papers/arxiv_2510_08934/CarrylessPairing.lean) | Carryless bit-interleaving pairing `π_CL`, even/odd projections, `ℕ × ℕ ≃ ℕ` bijection, syntactic `Pair(c, a, b)` predicate, and `Primrec` proofs |
| [`FibonacciNormalForm.lean`](Papers/arxiv_2510_08934/FibonacciNormalForm.lean) | Shifted Fibonacci words, evaluation `⟨ε⟩_F`, nonadjacency, canonical Zeckendorf word bijection, `Primrec` normalization (`Arithmetical suitability`), and trailing-zero disproof & counterexamples |
| [`ProofChecker.lean`](Papers/arxiv_2510_08934/ProofChecker.lean) | Carryless Gödel coding over `PropForm ℕ`, line codes, `{K, S}` axiom-head checks, Modus Ponens alignment, bounded witness `W(φ, D)`, and `Primrec`/`PrimrecPred`/`PrimrecRel` proofs |
| [`VerificationScope.lean`](Papers/arxiv_2510_08934/VerificationScope.lean) | Local soundness (`line_local_soundness`, `local_soundness`, `code_local_soundness`), `HilbertDeriv` / Boolean tautology soundness, `SKK` identity witness, 3-valued Heyting separation (Peirce's law & DNE), and the Gödel/Löb arithmetic reflection boundary |

Upstream primitive-recursiveness lemmas for Fibonacci, Lucas, and Zeckendorf operations are provided in [`PaperLib/Computability/Primrec/Zeckendorf.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Computability/Primrec/Zeckendorf.lean).

## Source Correspondence

| Source Location (`content.tex`) | Mathematical Statement / Concept | Lean Declaration(s) |
|:--- |:--- |:--- |
| `\label{fig:wheel}`, `\label{fig:iterant}` | Fibonacci partition & alignment checks | `fibonacci_alignment_add`, `fibonacci_alignment_sub`, `fibonacci_alignment_concrete_witnesses` |
| `\label{subsec:self-similarity}` Def. | Proportional scaling, step `→_ρ`, resonance | `scalingMap`, `ProportionalStep`, `proportionalStep_iff_div_eq`, `proportionalStep_detachment`, `IsProportionalResonance` |
| `\label{subsec:self-similarity}` Prop. | Golden resonance (`ρ = Φ = (1 + √5)/2`) | `golden_resonance`, `golden_resonance_of_pos_magnitudes`, `isProportionalResonance_goldenRatio`, `exists_golden_resonance_witness` |
| `\label{subsec:self-similarity}` Rem. | Reciprocal update `R(x) = 1 + 1/x` & Fibonacci limit | `reciprocalUpdate`, `reciprocalUpdate_eq_self_iff`, `reciprocalUpdate_iterate_fib`, `tendsto_reciprocalUpdate_iterate` |
| `\label{subsec:mathematical-limit}` Rem. | Pure periodic `[1; 1, 1, ...]` & Hurwitz extremality | `goldenRatio_continuedFraction_purely_periodic`, `goldenRatio_cfPartQuot_eq_one`, `hurwitz_irrational_approx`, `goldenRatio_markovConstant`, `markovConstant_le_goldenRatio`, `goldenRatio_hurwitz_extremal` |
| `\label{subsec:carryless-pairing}` Def. & Rem. | Carryless pairing `π_CL`, injectivity, projections | `carrylessPair`, `evenBits`, `oddBits`, `carrylessPair_eq_sum_of_lt_two_pow`, `carrylessPair_injective`, `carrylessEquiv`, `primrec₂_carrylessPair`, `primrec_evenBits`, `primrec_oddBits` |
| `\label{subsec:fibonacci-normal-forms}` Def. | Shifted Fibonacci, word value `⟨ε⟩_F`, nonadjacency | `shiftedFib`, `fibWordVal`, `IsNonadjacentFibWord`, `IsCanonicalFibWord`, `IsZeckendorfWord`, `zeckendorfWordEquiv`, `nonadjacent_trailing_zero_nonunique_witness`, `not_unique_nonadjacentFibWord` |
| `\label{subsec:fibonacci-normal-forms}` Prop. | Arithmetical suitability (`Primrec` normalization) | `fibNormalize`, `fibWordNormalize`, `primrec_fibNormalize`, `primrec_fibWordNormalize`, `primrecRel_isZeckendorfRepOf`, `primrecRel_isNonadjacentRepOf` |
| `\label{subsec:pair-predicate}` Def. & Rem. | Syntactic predicate `Pair(c, a, b)` & `Primrec` | `CarrylessPairPred`, `carrylessPairPred_iff_eq`, `primrec_carrylessPairPred` |
| `\label{subsec:line-codes}` Def. | Proof line code `ℓ = π_CL(t, φ)` | `axiomTag`, `mpTag`, `encodeLineCode`, `lineTag`, `lineFormula` |
| `\label{subsec:axiom-heads}` Def. | Implicational `{K, S}` axiom-head recognition | `IsImplicational`, `encodePropForm`, `decodePropForm?`, `kSchema`, `sSchema`, `substSchema`, `isKHeadCode`, `isSHeadCode`, `isAxiomHeadCode` |
| `\label{subsec:mp-alignment}` Def. | Modus Ponens alignment | `IsMPAligned`, `IsAcceptedLine` |
| `\label{subsec:bounded-witness}` Def. | Bounded witness `W(φ, D)` | `IsBoundedWitness` |
| `\label{subsec:primitive-recursion}` Prop. | Primitive recursiveness of syntactic checkers | `primrecPred_isImplFormCode`, `primrec_parseImpCode`, `primrecPred_isKHeadCode`, `primrecPred_isSHeadCode`, `primrecPred_isAxiomHeadCode`, `primrecRel_isMPAligned`, `primrecRel_isAcceptedLine`, `primrecRel_isBoundedWitness` |
| `\label{subsec:local-soundness}` Prop. | Local soundness & Hilbert/Boolean instantiation | `line_local_soundness`, `local_soundness_all_lines`, `local_soundness`, `code_local_soundness`, `hilbertDeriv_of_isBoundedWitness`, `isTautology_of_isBoundedWitness`, `isBoundedWitness_identityDerivCode` |
| `\label{subsec:axiom-heads}`, `\label{subsec:no-reflection}` | Implicational incompleteness & no internal reflection | `heytingImp`, `heytingEval`, `not_isBoundedWitness_peirce_and_dne`, `arithmetic_reflection_boundary`, `not_models_peano_reflection_bot` |
