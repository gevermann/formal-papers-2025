# Cartesian Forest Matching (`arXiv:2506.02704`)

Lean 4 (`v4.36.0`) formalization of Bastien Auvray, Julien David, Richard Groult, and Thierry
Lecroq, *Cartesian Forest Matching* (`arXiv:2506.02704`), covering all mathematical definitions,
algorithms, propositions, lemmas, bijections, generating functions, asymptotic enumeration,
approximate-matching bounds, and bit-signature / `τ`-filter properties compiled in
`main.tex` (Section 7 consists exclusively of empirical runtime
benchmarks).

## Source & Attribution

- **Title**: *Cartesian Forest Matching*
- **Author(s)**: Bastien Auvray, Julien David, Richard Groult, Thierry Lecroq
- **Copyright**: Copyright © 2025 Bastien Auvray, Julien David, Richard Groult, Thierry Lecroq (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2506.02704 (`arXiv:2506.02704`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Upstream Library Reuse

- `Mathlib.Data.Tree.Basic` (`BinaryTree`): carrier for Cartesian Trees (`def:ct`).
- `TauCeti.Combinatorics.Tree.ReducedPlanar` (`TauCeti.ReducedPlanarTree`, `Arity`, `numLeaves`,
  `numInternal`, `numInternal_add_one_le_numLeaves`): exact canonical carrier for Schröder Trees
  (`def:st`), reused directly via `abbrev SchroderTree := TauCeti.ReducedPlanarTree`.
- `Mathlib.Combinatorics.Enumerative.Schroder` (`Nat.smallSchroder`, `Nat.largeSchroder`,
  `Nat.two_mul_smallSchroder_succ`) and `Mathlib.RingTheory.PowerSeries.Schroder`
  (`PowerSeries.largeSchroderSeries`): direct identification of the Cartesian Forest generating
  function and enumeration sequence `f_n = Nat.smallSchroder (n + 1)` (OEIS A001003).
- `Cslib.Algorithms.Lean.TimeM` (`TimeM`): explicit cost-monad complexity bounds for Algorithm 1
  (`O(m * n)` worst-case time) and Algorithms 2–3 (`Θ(n)` time).

## Modules and Statement Correspondence

All declarations live in `namespace Papers.arxiv_2506_02704` and are re-exported by
[`Papers/arxiv_2506_02704.lean`](Papers/arxiv_2506_02704/Umbrella.lean).

| Source Locator (`main.tex`) | Mathematical Item | Lean Declaration(s) | Module |
|---|---|---|---|
| `def:ct` (L247–256) | Cartesian Tree `C(x)` | `cartesianTree`, `cartesianTreeShape` | `Defs.lean` |
| `def:purecf` (L261–263, §5.1) | Abstract Cartesian Forest | `CartesianForest`, `CartesianSibling` | `Defs.lean` |
| `def:cf` (L269–279) | Cartesian Forest `F(x)` of a string | `cartesianForest`, `CartesianForestEquiv`, `cartesianForest_canonicalSeq` | `Defs.lean` |
| `def:pd` (L313–326) | Parent-Distance `PD(x)` & `PD_RL(x)` | `parentDistance`, `parentDistanceRL`, `parentDistance_eq_iff`, `parentDistanceRL_eq_iff` | `Defs.lean`, `ParentDistance.lean` |
| `def:skippednodes` (L341–348) | Referent table `ref_x` | `referentTable`, `referentAt` | `Defs.lean` |
| `def:SN` (L354–364) | Skipped-Number `SN(x)` | `skippedNumber`, `pdOfSn_skippedNumber`, `snOfPd_parentDistance`, `skippedNumber_eq_iff`, `sum_abs_skippedNumber_le` | `Defs.lean`, `SkippedNumber.lean` |
| `def:cfm` (L389–394) | Cartesian Forest Matching (`CFM`) | `cfmOccurrences`, `cfmCount` | `Defs.lean` |
| Example (L396–399) | Worked example `p` in `t` (`2` matches at `1, 5`) | `example_cfm_matches` | `ExactMatching.lean` |
| `algo:meta` & Prop. (L408–440) | Online meta-algorithm & `O(m n)` / `O(m)` complexity | `metaAlgorithm`, `proposition_metaAlgorithm_pd`, `proposition_metaAlgorithm_sn`, `metaAlgorithmPDTimeM_spec` | `ExactMatching.lean` |
| §4 Swaps (L455–465) | Adjacent swap changes `≤ 3` entries of `SN` / `\|SN\|` | `card_skippedNumber_swapAdj_ne_le_three`, `card_skippedNumber_abs_swapAdj_ne_le_three`, `exists_swapAdj_three_mismatches` | `ApproximateMatching.lean` |
| §4 1-Edit (L467–478) | `PD` prefix & `PD_RL` suffix invariance under 1 substitution / deletion | `parentDistance_prefix_of_single_subst`, `parentDistanceRL_suffix_of_single_subst`, `parentDistance_and_RL_of_delete` | `ApproximateMatching.lean` |
| §5.1–5.2 (L486–518) | Functional equations `F(z)`, `S(z)` & `f_n = s_{n+1}` | `cfGenFun_eq`, `siblingGenFun_eq`, `cfGenFunZ_system`, `cfGenFunQ_elimination`, `two_mul_cfGenFun_eq`, `cfCount_eq_smallSchroder` | `Combinatorics.lean` |
| §5.2 (L517) | Analytic generating function `F(z)` | `summable_cfGenFun`, `hasSum_cfGenFun`, `cfGenFun_plus_sign_counterexample` | `Asymptotics.lean` |
| §5.2 (L519) | Narayana closed-form sum | `cfCount_three_term_rec`, `mul_cfCount_eq_narayana_sum`, `cfCount_eq_narayana_sum_rat` | `Combinatorics.lean` |
| §5.2 (L522) | Bouvel–Pergola–Pinzani asymptotics | `cfCount_integral_repr`, `cfCount_asymptotic`, `smallSchroder_asymptotic`, `cfCount_asymptotic_unshifted_false` | `Asymptotics.lean` |
| `def:st`, `algo:CF_to_ST` (L531–564) | Schröder Trees & bijection `CF ↔ ST` | `SchroderTree`, `cfToST`, `stToCF`, `cfEquivST`, `cfEquivSTNodes`, `card_schroderTree_arity` | `Bijections.lean`, `Combinatorics.lean` |
| `def:parentheses`, `algo:CF_to_W` (L566–605) | Parentheses Words & bijection `CF ↔ W` | `ParenSym`, `IsParenthesesWord`, `cfToW`, `cfEquivParenthesesWord`, `cfEquivParenthesesWordNodes` | `Bijections.lean` |
| `lm:CF_to_ST` (L607–617) | `Θ(n)` time & space for Algorithms 2–3 | `cfToSTTimeM`, `cfToWTimeM`, `lemma_CF_to_ST_complexity` | `Bijections.lean` |
| §6 (L622–657) | `≤ 3m`-bit signature & `τ`-filter | `cfSignatureBits`, `cfSignatureNat`, `cfSignatureBits_injective`, `cfSignatureBits_length_le`, `tauFilter`, `metaAlgorithmFiltered_solves_cfm` | `SignatureFilter.lean` |

## Formalization Notes

Three minor discrepancies in `main.tex` (`arXiv:2506.02704`) were
identified and resolved cleanly during formalization, with both concrete witnesses and repaired
statements proved under standard Lean axioms:

1. **Boundary branch in Definition `def:SN` (`main.tex:358-362`, `arXiv:2506.02704`)**:
   The displayed piecewise definition of the Skipped-Number table `SN(x)[h]` distinguishes only
   `small_x(h) > equal_x(h)` (positive) and `small_x(h) < equal_x(h)` (negative), omitting the
   equality case `small_x(h) = equal_x(h)` (which occurs precisely when both are `0`, i.e., at
   strict running minima). Setting the omitted branch to `0` (`skippedNumberLiteralZero`) fails to
   distinguish distinct Cartesian Forests: for `x = [1, 2]` and `y = [2, 1]`, both yield `[0, 0]`
   (`skippedNumberLiteralZero_not_injective`), because at `h = 2` in `[2, 1]` the first element is
   skipped with `ref[1] = 2`. Including `small_x(h) = equal_x(h)` in the non-negative branch
   (`small_x(h) ≥ equal_x(h)`) matches the paper's narrative intent ("positive when the referent
   does not have the same value") and makes `SN(x)` a faithful linear representation equivalent to
   `PD(x)` and `F(x)` (`skippedNumber_eq_iff`, `pdOfSn_skippedNumber`, `snOfPd_parentDistance`).

2. **Sign in the closed-form generating function (`main.tex:517`, `arXiv:2506.02704`)**:
   The text displays `F(z) = (1 + z + √(1 - 6z + z²)) / (4z)` with a `+` sign before the square
   root. That algebraic branch has a pole at `z = 0` and disagrees with `∑ f_n z^n` (proved at
   `z = 1 / 10` in `cfGenFun_plus_sign_counterexample`). The unique analytic root with `F(0) = 1`
   takes the `-` sign, `F(z) = (1 + z - √(1 - 6z + z²)) / (4z)`, proved convergent to `∑ f_n z^n`
   on the entire closed disk `0 < |z| ≤ 3 - 2√2` in `hasSum_cfGenFun`.

3. **Index shift in the asymptotic constant (`main.tex:522`, `arXiv:2506.02704`)**:
   The quoted Bouvel–Pergola–Pinzani asymptotic
   `√(3√2 - 4) / (4√(n³ π)) * (3 + 2√2)^n` applies to the small Schröder number
   `s_n = Nat.smallSchroder n` counting `n`-leaf Schröder trees (`smallSchroder_asymptotic`).
   Because an `n`-node Cartesian Forest corresponds to an `(n + 1)`-leaf Schröder tree
   (`cfEquivSTNodes`), `f_n = Nat.smallSchroder (n + 1) = s_{n+1}` (`cfCount_eq_smallSchroder`),
   which multiplies the leading constant by `3 + 2√2`, yielding
   `√(3√2 + 4) / (4√(n³ π)) * (3 + 2√2)^n` (`cfCount_asymptotic`). Consequently, the unshifted
   ratio for `f_n` converges to `3 + 2√2 ≠ 1` (`cfCount_asymptotic_unshifted_false`).

Additionally, Algorithm 1 (`main.tex:411`) prints `C(p)` and `C(x)` in the header while its
proof (`main.tex:429`) clarifies that the matching relation is Cartesian Forest equivalence
`F(p) = F(x)`, and Section 4's adjacent-swap bound (`main.tex:461-463`) holds not only for the
absolute-value table `|SN|` (`card_skippedNumber_abs_swapAdj_ne_le_three`) but also for the signed
table `SN` (`card_skippedNumber_swapAdj_ne_le_three`).
