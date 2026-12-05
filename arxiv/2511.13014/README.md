# Maximal Palindromes in MPC: Simple and Optimal

Lean 4 (`v4.36.0`) formalization of Solon P. Pissis, *Maximal Palindromes in MPC: Simple and Optimal* (`arXiv:2511.13014`).

## Source & Attribution

- **Title**: *Maximal Palindromes in MPC: Simple and Optimal*
- **Author(s)**: Solon P. Pissis
- **Copyright**: Copyright © 2025 Solon P. Pissis (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2511.13014 (`arXiv:2511.13014`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Formalized Results

All declarations live in `namespace Papers.arxiv_2511_13014` and are exported by `Papers/arxiv_2511_13014.lean`.

| Paper Statement | Source Location | Lean 4 Declaration(s) |
|---|---|---|
| Fact 2.1 (`fct:per-pal`) | `main.tex:81-86` | `fact_per_pal`, `fact_per_pal_stringPeriod`, `fact_per_pal_minPeriod` |
| Section 2 LCP reduction on `S · S^R` | `main.tex:88` | `doubled`, `lcpAt`, `radius_odd_eq_min_lcpAt`, `radius_even_eq_min_lcpAt` |
| Fact 2.2 (`fct:KR`) | `main.tex:93-96` | `fact_KR_fixedLen`, `fact_KR_dyadic_zmod`, `fact_KR_dyadic_units`, `fact_KR_allEqualLen_units` |
| Fact 2.3 (`fct:fastKR`) | `main.tex:98-101` | `KRFingerprint`, `fact_fastKR_concat`, `fact_fastKR_prefix`, `fact_fastKR_suffix` |
| Lemma 3.1 (`lem:structural`) | `main.tex:111-115` | `prefixPalLengths`, `maxPalCenters`, `card_maxPalCenters_eq`, `lemma_structural` |
| Lemma 3.2 (`lem:LCPs`) | `main.tex:144-147, 170-199` | `phase1LcpQueries`, `phase2LcpQueries`, `lemma_LCPs_query_count`, `lemma_LCPs_time_space`, `lemma_LCPs_correct`, `computeBlockRadii_correct` |
| Fact 3.3 (`fct:ext`) | `main.tex:151-153` | `fact_ext` |
| Fact 3.4 (`fct:max`) | `main.tex:159-161` | `fact_max`, `fact_max_symm` |
| Theorem 3.6 (`the:main`) | `main.tex:206-252` | `mpcMaximalPalindromes`, `mpcPalindromesForKey_spec`, `theorem_main_mpc` |
| Corollary 3.7 (`coro:main`) | `main.tex:256-265` | `ampcMaximalPalindromes`, `ampcPalindromesForKey_correct`, `corollary_main_ampc` |
| Longest Palindromic Substring (LPS) | `main.tex:49-55, 79` | `longestPalindrome_length_eq_max_radii` |

## Module Structure

- `Papers/arxiv_2511_13014/Palindromes.lean`: palindromic periodicity (Fact 2.1), `S · S^R` LCP reduction, Lemma 3.1 (`lem:structural`), Fact 3.3 (`fct:ext`), and Fact 3.4 (`fct:max`).
- `Papers/arxiv_2511_13014/KarpRabin.lean`: polynomial Karp–Rabin fingerprints over `ZMod p`, `O(1)` concat/prefix/suffix operations (Fact 2.3), collision-freeness probability bounds (Fact 2.2), and prime selection via Bertrand's postulate.
- `Papers/arxiv_2511_13014/LcpReduction.lean`: explicit 2-phase `≤ 3` LCP-query block algorithm, local Manacher step/space accounting, and correctness proof of Lemma 3.2 (`lem:LCPs`).
- `Papers/arxiv_2511_13014/ParallelModels.lean`: self-contained operational MPC and AMPC protocol models with explicit round counts, local memory, total/shared memory, work/time, and `PMF`-based success probability.
- `Papers/arxiv_2511_13014/DataReplication.lean`: concrete 3-round constant-round MPC data-replication protocol (`mpcDataReplication`, `mpcDataReplication_correct`, `mpcDataReplication_resources`).
- `Papers/arxiv_2511_13014/PrefixSum.lean`: concrete `2h`-round `s`-ary tree AMPC prefix-product protocol (`ampcPrefixProduct`, `ampcPrefixProduct_correct`, `ampcPrefixProduct_resources`).
- `Papers/arxiv_2511_13014/BlockDecomp.lean`: integer block-decomposition geometry (`ampc_geometry`, `mpc_geometry`), superblock covering of all `2n + 1` centers (`superblock_covers_all_centers`), left/right boundary soundness, and modular-decomposition two-stage LCP answering (`modLcpFromData_eq_lcpAt`).
- `Papers/arxiv_2511_13014/MPCLcpSlot.lean`: `PalMPCState`, `PalMPCMsg`, lifted 3-round data replication, Round 1 rolling modular decomposition (`mpcBuildModDecompRound`), and the 17-round batched LCP query slot (`mpcLcpSlotRounds`).
- `Papers/arxiv_2511_13014/MPCAlgorithm.lean`: final local assembly round, 53-round concrete `mpcMaximalPalindromes` protocol, `theorem_main_mpc` (Theorem 3.6), and `longestPalindrome_length_eq_max_radii`.
- `Papers/arxiv_2511_13014/AMPCAlgorithm.lean`: `KRFingerprint` monoid prefix-product construction, adaptive binary-search LCP procedure (`adaptiveLcp`), concrete `ampcMaximalPalindromes` protocol, and `corollary_main_ampc` (Corollary 3.7).

## Upstream Reuse

The formalization builds directly on canonical upstream carriers and theorems from `Mathlib`, `Cslib`, and `CslibFrontier`:

- `Mathlib.Data.List.Palindrome` (`List.Palindrome`), `Mathlib.Data.List.PeriodicityLemma` (`List.HasPeriod`), `Mathlib.NumberTheory.Bertrand` (`Nat.exists_prime_lt_and_le_two_mul`), and `Mathlib.Probability.ProbabilityMassFunction.Basic` (`PMF`).
- `Cslib.Probability.PMF` (`Cslib.Probability.PMF.uniformOfFintype`, `Cslib.Probability.PMF.uniformOfFintype_apply`).
- `CslibFrontier.Foundations.Data.List.Palindrome` (`List.Palindrome.iff_getElem?`, `List.palindrome_extract_iff`, `List.Palindrome.extract_reflect`).
- `CslibFrontier.Foundations.Data.List.CommonPrefix` (`List.lcpLen`, `List.le_lcpLen_iff`, `List.lcpLen_eq_add_lcpLen_drop`).
- `CslibFrontier.Algorithms.Lean.Palindrome.Basic` (`Cslib.Algorithms.Lean.Palindrome.IsPalRadius`, `radius`, `maxPalindrome`, `longestPalindrome`, `isPalRadius_iff_le_radius`, `palindrome_take_iff`).
- `CslibFrontier.Algorithms.Lean.Palindrome.Manacher` (`Cslib.Algorithms.Lean.Palindrome.manacher`, `extend`, `manacher_eq`, `getD_manacher`).
- `CslibFrontier.Algorithms.Lean.KMP.Basic` (`Cslib.Algorithms.Lean.KMP.IsPeriod`, `IsProperBorderLen`, `minPeriod`, `maxBorderLen`, `minPeriod_add_maxBorderLen`).
- `CslibFrontier.Probability.HashFamily.Polynomial` (`Cslib.Probability.polynomialHash`, `polynomialHash_eq_eval`).

## Conventions

Following `Cslib.Algorithms.Lean.Palindrome`, half-open fragments `S.extract a b` have integer center `c = a + b ∈ [0, 2n]` (odd `c = 2k + 1` at position `k`, even `c = 2k` between `k - 1` and `k`), and maximal palindrome length `2 * radius S c + c % 2`.

## Formalization Notes

All main claims in `arXiv:2511.13014` hold as stated. Three minor proof-level details in the source preprint are sharpened explicitly in the formalization (each accompanied by a compiling witness under standard Lean axioms):

1. **Boundary clamping on `S' = S · S^R` (`main.tex:88, 176, 185`)**: The source forms `S' = S · S^R` without a separating sentinel symbol between `S` and `S^R`. Without clamping the returned LCP length to stay within the `S`-half of `S'`, an `LCP_{S'}` query starting inside `S` can spill past index `n` into `S^R`; for example, on `S = [0, 0]` (`n = 2`) at center `c = 1`, `lcpAt (doubled S) 1 2 = 2`, whereas `radius S 1 + 1 = 1` (proved in `Papers.arxiv_2511_13014.lcp_doubled_spills_without_clamp_witness`). Clamping the LCP answer to `n - c / 2` (in `radiusFromLcp`, `radius_odd_eq_min_lcpAt`, `radius_even_eq_min_lcpAt`) and `n - i - p` (for right periodic extensions in `le_min_lcpAt_doubled_right_period`) restores exactness without changing the string `S'` or query complexity.
2. **Right periodic-extension offset in the proof of Lemma 3.2 (`main.tex:185-186`)**: In the proof of Lemma 3.2, the right extension length `b` of the maximal `p`-periodic run `S[i - a .. i + b - 1]` is written as `b := LCP_{S'}(i, i + p)`. Literally taking `b = lcpAt (doubled S) i (i + p)` omits the initial period length `p`: on `S = [0, 0, 0, 0, 1]` with `i = 0, ℓ' = 1, p = 1`, we have `a = 0`, `lcpAt (doubled S) 0 1 = 3`, and `2 * 3 - 4 = 2 < 4 = |M_1|` (proved in `Papers.arxiv_2511_13014.right_extension_without_add_p_witness`). Setting `b := p + min (n - i - p) (lcpAt (doubled S) i (i + p))` yields the exact maximal `p`-periodic run `S[i - a .. i + b - 1]`, and Lemma 3.2 (`lemma_LCPs_correct`) holds unconditionally with at most `3` LCP queries.
3. **Karp–Rabin length maintenance and union-bound exponent (`main.tex:90-96`)**:
   - Raw scalar polynomial evaluation `krHash p x U = ∑ U[i] x^i mod p` collides for every `x` on unequal-length zero strings such as `[0]` and `[0, 0]` (proved in `Papers.arxiv_2511_13014.krHash_unequal_len_collision_witness`); maintaining fragment lengths (as `KRFingerprint.len`, consistent with `main.tex:91`) ensures only equal-length fragments are compared.
   - Under the exact source prime threshold `p ≥ max(σ, n^{3+c})`, the polynomial-root union bound yields collision-freeness with probability at least `1 - n^{-c}` across all fragments of any fixed length `L` (`fact_KR_fixedLen`, used in Theorem 3.6 with `L = M`) and across all power-of-two (dyadic) lengths (`fact_KR_dyadic_zmod`, and `p ≥ max(σ, 2 n^{3+c})` over `(ZMod p)ˣ` in `fact_KR_dyadic_units`, used in Corollary 3.7). For simultaneous collision-freeness over *all* pairs of equal-length fragments of `S`, the exact degree-sum is `∑_{m=1}^n C(n - m + 1, 2)(m - 1) = C(n + 1, 4) ≤ n^4 / 24`, giving probability at least `1 - n^{-c}` for `p ≥ max(σ, n^{4+c})` (`fact_KR_allEqualLen_units`).
