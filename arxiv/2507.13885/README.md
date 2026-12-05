# Quantum Pattern Matching with Wildcards (`arXiv:2507.13885`)

Lean 4 (`v4.36.0`) formalization of *Quantum Pattern Matching with Wildcards* by Masoud Seddighin
and Saeed Seddighin (`arXiv:2507.13885`), proving every mathematical observation, combinatorial
lemma, subroutine, and headline quantum query-complexity theorem unconditionally under standard
Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Source & Attribution

- **Title**: *Quantum Pattern Matching with Wildcards*
- **Author(s)**: Masoud Seddighin, Saeed Seddighin
- **Copyright**: Copyright © 2025 Masoud Seddighin, Saeed Seddighin (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2507.13885 (`arXiv:2507.13885`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Computational Model

- **Strings with wildcards**: represented canonically as `Fin n → Option Alph` where `none`
  represents the wildcard `?` and `some a` represents a regular alphabet symbol `a : Alph`.
- **Quantum query model**: formalized directly in `Cslib.Quantum.run` (Boolean phase oracle,
  for Observation 3.1) and `Cslib.Quantum.runValue` / `Cslib.Quantum.valueOracle` (self-inverse
  XOR bitstring oracle encoding `Option Alph ↪ BitString (alphBits Alph)`, for the full
  pattern-matching algorithm) from `CslibFrontier.Computability.QueryComplexity.Quantum`.
- **Complexity measure**: proves exact coherent quantum query complexity `Õ(√(n k))` (explicitly
  `C · √(n k) · (c + 2)^4 · (log n + 2)^4` queries with two-sided error at most `n^(-c)` for any
  `c > 0`, both for known upper bound `k ≥ √n` and via two-stage adaptive estimation for unknown
  wildcard count `totalWildcards A B ≥ √n`, plus the general-wildcard corollary for arbitrary
  `totalWildcards A B`). Gate-level QRAM circuit synthesis is outside the query-complexity model
  provided by `CslibFrontier`.
- **No external quantum black boxes**: Observation 3.1 (threshold counting), bounded-error quantum
  search (nested amplitude amplification with sub-event error transfer), BBHT element listing,
  binary-search prefix element listing, and factor-2 wildcard count estimation are all constructed
  and proved from first principles on top of `CslibFrontier`'s `randomGrover`, `check`, and
  `runValue`.

## Main Results

| Source Item (`arXiv:2507.13885`, `main.tex`) | Lean Declaration (`namespace Papers.arxiv_2507_13885`) | Module |
| --- | --- | --- |
| Observation 3.1 (`main.tex:214-216`) | `observation_sampling`, `observation_sampling_three_halves` | `ThresholdCounting.lean` |
| Lemma 3.1 (`main.tex:225-237`) | `lemma_one`, `lemma_one_case1`, `at_most_one_low_mismatch` | `Combinatorics.lean` |
| Lemma 3.2 (`main.tex:246-257`) | `lemma_two` | `Combinatorics.lean` |
| Lemma 3.3 (`main.tex:259-269`) | `lemma_three`, `matchesAt_iff_of_supersets` | `Combinatorics.lean` |
| Case 2 interval reduction (`main.tex:272`, repaired) | `caseTwo_match_bounds`, `caseTwo_shift_card_le` | `Combinatorics.lean` |
| Section 3.3 wildcard estimation (`main.tex:275`) | `estimateWildcards_spec`, `queries_estimateWildcards` | `ElementListing.lean` |
| Section 3.3 block reduction (`main.tex:277-283`, repaired) | `block_length_bounds`, `totalWildcards_blockSubword_le`, `hasWildcardMatch_iff_exists_block` | `Combinatorics.lean` |
| Introduction Footnote 1 (`main.tex:190`) | `hasWildcardMatch_padWithDelimiter_iff` | `Combinatorics.lean` |
| Section 3.1–3.2 subroutines (`main.tex:218-272`) | `detectCaseAlg_spec`, `caseOneAlg_spec`, `caseTwoAlg_spec` | `Subroutines.lean`, `CaseTwo.lean` |
| Theorem 3.4 — known wildcard bound (`main.tex:285-287`) | `quantum_pattern_matching_known_bound` | `Algorithm.lean` |
| Theorem 3.4 — unknown wildcard count (`main.tex:285-287`) | `quantum_pattern_matching` | `Algorithm.lean` |
| Introduction general-wildcard bound (`main.tex:190`) | `quantum_pattern_matching_general_wildcards` | `Algorithm.lean` |
| Non-vacuity witnesses | `nonvacuity_quantum_pattern_matching`, `nonvacuity_observation_sampling` | `Algorithm.lean` |

## Module Structure

- `Papers/arxiv_2507_13885.lean` — root umbrella exporting all submodules.
- `Papers/arxiv_2507_13885/Defs.lean` — wildcard strings, matching relations, mismatch/wildcard
  counts, and shifted matching arrays (`shiftBit`, `shiftSum`, `windowShiftSum`).
- `Papers/arxiv_2507_13885/Combinatorics.lean` — Lemmas 3.1–3.3, repaired Case 2 interval and
  Section 3.3 block reductions, Footnote 1 delimiter padding, and counterexample witnesses for
  the boundary adjustments documented below.
- `Papers/arxiv_2507_13885/BernoulliTail.lean` — elementary moment-generating-function and
  Bernoulli-Hoeffding exponential tail bounds (`bernoulliTail_upper_le`, `bernoulliTail_lower_le`).
- `Papers/arxiv_2507_13885/ThresholdCounting.lean` — trigonometric gap bounds for `randomGrover`,
  independent repetition inside `Cslib.Quantum.run`, and Observation 3.1.
- `Papers/arxiv_2507_13885/QuantumPrimitives.lean` — self-inverse XOR value oracle (`xorStep`),
  finite-dimensional unitarity, Householder state preparation, and `ValueAlg` monadic combinators.
- `Papers/arxiv_2507_13885/BooleanLifting.lean` — 1-lookup and 2-lookup coherent lifts of Boolean
  query algorithms to `ValueAlg` (`thresholdTestVal1`, `thresholdTestVal2`, `groverHitVal1`,
  `groverHitVal2`).
- `Papers/arxiv_2507_13885/AmplitudeAmplification.lean` — exact 2D amplitude amplification,
  sub-event error bound (`prob_ampIterateAlg_sub_le`), randomized amplitude amplification, and
  `searchSubroutine`.
- `Papers/arxiv_2507_13885/ElementListing.lean` — backward-counting BBHT listing
  (`listAllMarked2`), binary-search prefix listing (`listFirstMarked2`), and factor-2 wildcard
  count estimation (`estimateWildcards`).
- `Papers/arxiv_2507_13885/Subroutines.lean` — alphabet bitstring encoding (`alphEnc`), oracle
  reindexing (`ValueAlg.reindexOracle`), `verifyMatchAtAlg`, `directSearchAlg`, `detectCaseAlg`,
  and `caseOneAlg`.
- `Papers/arxiv_2507_13885/CaseTwo.lean` — `takeSmallest`, Lemma 3.3 check-set verification
  (`verifyCheckSetAlg`), and `caseTwoAlg`.
- `Papers/arxiv_2507_13885/QueryBounds.lean` — explicit real-valued query bounds for all
  Section 3 subroutines.
- `Papers/arxiv_2507_13885/Algorithm.lean` — `largePatternAlg`, `patternMatchingKnownBoundAlg`,
  `wildcardEstimateAlg`, Theorem 3.4 (`quantum_pattern_matching_known_bound`,
  `quantum_pattern_matching`), `quantum_pattern_matching_general_wildcards`, and non-vacuity
  witnesses.

## Formalization Notes

During formalization of `arXiv:2507.13885`, two minor indexing boundary edge cases in the prose
reductions of Section 3 were identified, verified by compiling counterexamples under all standing
hypotheses, and cleanly repaired so that Theorem 3.4 holds unconditionally without loss of
asymptotic complexity:

1. **Case 2 interval pivot and upper search endpoint (`main.tex:272`, `arXiv:2507.13885`)**:
   - **(a) Left pivot for `α`**: The prose defines `α` from the `8k + 1` largest indices
     `i ≤ m - 1` with `S(A, d)_i = 1`. Because Lemma 3.2 only bounds `S(A, d)` on `[i, i + m - d - 1]`
     (up to `m - d - 1` when `i = 0`), a `1` at `t ∈ [m - d, m - 1]` can push the `(8k + 1)`-th
     largest index above `0` and exclude a valid match at `i = 0`. A concrete counterexample
     satisfying all standing hypotheses (`n = 100`, `m = 90`, `k = 10 = √n`, `d = 1`,
     `totalWildcards A B = 10`, `shiftSum B 1 = 60`, `matchesAt A B 0`) is proved in
     `Papers.arxiv_2507_13885.counterexample_paper_caseTwoAlpha`.
     *Repair*: define `α` using the `8k + 1` largest indices `t ≤ m - d - 1` (`leftShiftSet`,
     `caseTwoAlpha`), and include the at most `d - 1 < k` indices in `[m - d, m - 2]` in the
     Case 2 check set, preserving `O(k)` total shifted-matching indices (`caseTwo_shift_card_le`).
   - **(b) Upper search endpoint**: `main.tex:272` writes the search range for starting indices as
     `α ≤ i ≤ β - m` and `α ≤ i < β - m + 1`, which misses the valid endpoint `i = β - m + 1`
     (for example `i = n - m` whenever `β = n - 1`). A concrete counterexample (`n = m = 16`,
     `k = 4 = √n`, `d = 1`) is proved in
     `Papers.arxiv_2507_13885.counterexample_paper_caseTwo_upper_bound`.
     *Repair*: search `α ≤ i ≤ β - m + 1` (equivalently `i + m - 1 ≤ β`), proved sound and complete
     in `Papers.arxiv_2507_13885.caseTwo_match_bounds`.

2. **Section 3.3 block reduction upper index (`main.tex:280`, `arXiv:2507.13885`)**:
   The prose partitions `A` into `⌈n / m⌉` blocks `A^i = A[(i - 1)m, (i - 1)m + 2m - 2]` for
   `1 ≤ i < ⌈n / m⌉` and `A^{⌈n/m⌉} = A[n - 2m + 1, n - 1]`. Whenever `1 ≤ n mod m ≤ m - 2`
   (which requires `m ≥ 3`), the penultimate block `i = ⌈n / m⌉ - 1` has right endpoint
   `(⌈n / m⌉ - 2)m + 2m - 2 = n - 1 + (m - 1 - (n mod m)) > n - 1` and therefore overflows
   index `n - 1` (for instance `n = 9`, `m = 4`, `⌈9 / 4⌉ = 3`, `i = 2` yields right endpoint
   `10 > 8 = n - 1`, whereas `n = 11`, `m = 4` has `n mod m = 3 = m - 1` and right endpoint
   `10 = n - 1`), verified in `Papers.arxiv_2507_13885.counterexample_paper_block_out_of_bounds`.
   *Repair*: use `blockCount n m = n / m` blocks (`r * m` for `r + 1 < n / m` and `n - (2m - 1)`
   for the final block `r + 1 = n / m`), which keeps every block strictly within `[0, n - 1]` and
   covers every length-`m` substring of `A` (`blockStart_add_le`,
   `hasWildcardMatch_iff_exists_block`).
