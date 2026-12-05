# Černý Type Automata and Rank Conjecture (`arXiv:2501.19166v1`)

Lean 4 (`v4.36.0`) formalization of Igor Rystsov, *"Černý type automata and rank conjecture"*
(`arXiv:2501.19166v1`), built directly on `Mathlib` under **standard Lean axioms** (`propext`,
`Classical.choice`, `Quot.sound`) with zero `sorry`s.

All definitions, lemmas, propositions, theorems, corollaries, and conjectures from Sections 2–4 of
`arXiv:2501.19166v1` are formalized inside `namespace Papers.arxiv_2501_19166`,
with two source equations refuted by compiling Lean counterexamples under all standing and local
hypotheses:

- **Eq. (29)** (Section 4, inside the proof of Theorem 4.11) is refuted by
  `Papers.arxiv_2501_19166.disproof_eq29`. Replacing Eq. (29) with the ambient Cayley-graph
  length bound yields unconditional proofs of Theorem 4.11 Part 1 (`rk(M) = |G : H|`), the repaired
  unconditional threshold bound `rt(M) ≤ r((q - 2)n + 1) + C_r^2 ≤ (n - r)^2`, and **Corollary 4.12**
  (the Rank Conjecture for all Černý type monoids). Because the paper's proof of the sharper bound
  `rt(M) ≤ (n - r)^2 / r + C_r^2` in Theorem 4.11 (and the corresponding upper bound on `C_r(n)` in
  Section 4) relies on Eq. (29), that sharper bound is proved unconditionally for `r = 1`
  (Theorem 4.9), unconditionally for `q = 2` (`cernyType_monoidRankThreshold_le_of_order_two`), and
  whenever the repaired local-merge hypothesis holds (`cernyType_rankThresholdOf_le_of_local_merge`),
  while the general `q ≥ 3, r ≥ 2` sharper upper bound is not claimed unconditionally.
- **Eq. (38)** (Section 4, claiming exact `rt(A) = r(q - 1)^2 + r - 1` for the product
  automaton) is refuted for all `q ≥ 3, r = 2` by
  `Papers.arxiv_2501_19166.disproof_eq38_family` and concretely at `(q, r) = (3, 2)` by
  `Papers.arxiv_2501_19166.disproof_eq38`. The upper bound Eq. (35) holds unconditionally
  (`productAutomaton_resetThreshold_le`), and the downstream lower bound
  `(n - r)^2 / r + (r - 1) ≤ C_r(n)` (Section 4) is proved unconditionally via a repaired
  cyclic rank-`r` Černý automaton (`cyclicRankAutomaton`, `cernyFunction_lower_bound`).

## Source & Attribution

- **Title**: *Černý type automata and rank conjecture*
- **Author(s)**: Igor Rystsov
- **Copyright**: Copyright © 2025 Igor Rystsov (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2501.19166 (`arXiv:2501.19166v1`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Module Structure

| Module | Contents |
| :--- | :--- |
| `Papers/arxiv_2501_19166.lean` | Root re-export module for `Papers.arxiv_2501_19166` |
| `Papers/arxiv_2501_19166/Preliminaries.lean` | Section 2: transformation monoids, rank/co-rank, simple idempotents, t-invariant congruences, minimal ideals, restriction/quotient homomorphisms |
| `Papers/arxiv_2501_19166/Automata.lean` | Section 3: finite automata, word length, reset/rank thresholds, Černý and Rank conjectures |
| `Papers/arxiv_2501_19166/CernyType.lean` | Section 4 (Part 1): regular groups, Černý type monoids, canonical congruence, co-image lemmas, Theorems 4.4–4.5 |
| `Papers/arxiv_2501_19166/SynchronizingThreshold.lean` | Section 4 (Part 2): `(f y f)^k` periodicity (Lemma 4.6), Theorem 4.7, generator normal form (Lemma 4.8), Theorem 4.9 |
| `Papers/arxiv_2501_19166/CyclicLowerBound.lean` | Section 4 (Part 3): cyclic rank-`r` Černý automata, Černý lower bound `(n - 1)^2`, Corollary 4.10 (`C₁(n) = (n - 1)^2`), and `C_r(n)` lower bound |
| `Papers/arxiv_2501_19166/RankThreshold.lean` | Section 4 (Part 4): uniform coset partition, Theorem 4.11 Part 1 and repaired bound, Corollary 4.12 (Rank Conjecture), `q = 2` and local-merge exact bounds, difference identity |
| `Papers/arxiv_2501_19166/ProductAndCounterexamples.lean` | Section 4 (Part 5): product automaton and Eq. (35), disproofs of Eqs. (29) and (38), and non-vacuity witnesses |

## Source-to-Lean Mapping

All declarations below reside in `namespace Papers.arxiv_2501_19166`.

| Paper item (`arXiv:2501.19166v1`) | Lean declaration(s) | Status |
| :--- | :--- | :--- |
| Sections 2 & 4: `End(S)`, `Sym(S)`, `im`, `cim`, `rk`, `crk`, singular, simple singular, constant, idempotent, simple idempotent, `e_f`, `d_f` | `permToEndHom`, `permGroupToSubmonoid`, `mapImage`, `mapCoimage`, `mapRank`, `mapCorank`, `IsSingular`, `IsSimpleSingular`, `IsConstantMap`, `IsIdempotent`, `IsSimpleIdempotent`, `excludedState`, `duplicateState` | Proved |
| Section 2: Invariant relation, complement, `rank(ε)`, transversal, t-invariant, congruence | `IsRelInvariant`, `relCompl`, `setoidRel`, `equivRank`, `IsTransversal`, `IsTInvariant`, `IsCongruence` | Proved |
| Lemma 2.1 (Section 2) | `isTInvariant_iff_compl_invariant` | Proved |
| Corollary 2.2 (Section 2) | `isTInvariant_of_permGroup_congruence` | Proved |
| Section 2: `rk(M)`, `I(M)`, synchronizing monoid | `monoidRank`, `minimalIdeal`, `IsSynchronizing` | Proved |
| Lemma 2.3 (Section 2) | `equivRank_le_monoidRank` | Proved |
| Section 2: Restriction & quotient homomorphisms, Eqs. (3)–(5) | `IsSubsetInvariant`, `restrictHom`, `restrictSubmonoid`, `quotientHom`, `quotientSubmonoid` | Proved |
| Definition 3.1 & transition monoid/rank/synchronizing (Section 3) | `Automaton`, `Automaton.transitionMonoid`, `Automaton.rank`, `Automaton.IsSynchronizing` | Proved |
| Eq. (6): subadditivity of `l_X` (Section 3) | `genLength`, `genLength_mul_le` | Proved |
| Conjecture 3.1 (Černý conjecture, Section 3) | `CernyConjecture` | Stated (`Prop`) |
| Eq. (7): `rt_X(M)`, `rt(A)`, `rt(M)` (Section 3) | `rankThresholdOf`, `Automaton.resetThreshold`, `monoidRankThreshold` | Proved |
| Conjecture 3.2 (Rank conjecture, Section 3) | `RankConjecture` | Stated (`Prop`) |
| Section 4: Transitive, semiregular, regular permutation groups, Eqs. (8)–(9) | `IsTransitiveMonoid`, `IsTransitivePermGroup`, `IsSemiregularPermGroup`, `IsRegularPermGroup`, `IsRegularPermGroup.eq_of_apply_eq`, `genLength_perm_le_card_sub_one` | Proved |
| Definition 4.1 (Section 4) | `cernyTypeMonoid`, `IsCernyType` | Proved |
| Eqs. (10)–(11): `y ∈ G`, `H = ⟨y⟩`, `r = \|G : H\|`, partition `S/ε` (Section 4) | `cernyGen`, `cernySubgroup`, `cernyIndex`, `cernyEquiv`, `cernyClass`, `cernyBaseClass` | Proved |
| Lemma 4.1 (Section 4) | `cernyEquiv_isCongruence`, `cernyEquiv_isTInvariant` | Proved |
| Corollary 4.2 (Section 4) | `cernyIndex_le_monoidRank` | Proved |
| Eq. (13) & Lemma 4.3 (Section 4) | `mapImage_mul`, `mapCoimage_perm_mul`, `mapCoimage_simpleIdempotent_mul` | Proved |
| Theorem 4.4 (Section 4) | `cernyType_cyclic_sync_and_rt_le` | Proved |
| Theorem 4.5 (Section 4) | `isSynchronizing_cernyTypeMonoid_iff` | Proved |
| Lemma 4.6 & Eq. (18) (Section 4) | `fyf_pow_apply_orbit`, `fyf_pow_mul_pred`, `fyf_pow_mul_pred_add` | Proved |
| Theorem 4.7 (Section 4) | `cernyType_fyf_pow_sync_and_rt_le` | Proved |
| Lemma 4.8 (Section 4) | `exists_simpleSingular_gen_of_cernyType` | Proved |
| Theorem 4.9 (Section 4) | `cernyType_sync_monoidRankThreshold_le` | Proved |
| Eq. (25) & Corollary 4.10 (Section 4) | `cernyFunctionOne`, `cernyAutomaton_sync_and_resetThreshold`, `cernyFunctionOne_eq` | Proved |
| Eqs. (26)–(28), (31)–(32) (Section 4) | `cernyOrder_mul_cernyIndex`, `quotientHom_cernyEquiv_bijective`, `cernyCoset_ball_ncard_ge`, `cernyType_rankThresholdOf_le_of_coset_collapse` | Proved |
| Eq. (29) (Section 4, proof of Theorem 4.11) | `disproof_eq29` | Refuted |
| Theorem 4.11 (Section 4) | `cernyType_monoidRank_eq_index` (Part 1, exact), `cernyType_monoidRankThreshold_le_repaired` (repaired unconditional bound), `cernyType_monoidRankThreshold_le_of_order_two` (`q = 2` exact), `cernyType_rankThresholdOf_le_of_local_merge` (exact under local-merge hyp) | Part 1 & repaired bound proved; general `q ≥ 3, r ≥ 2` sharper bound depends on refuted Eq. (29) |
| Corollary 4.12 (Section 4) | `cernyType_satisfies_rankConjecture` | Proved (unconditional) |
| Product automaton & Eq. (35) (Section 4) | `productAutomaton`, `productAutomaton_isCernyType`, `productAutomaton_rank_eq`, `productAutomaton_resetThreshold_le` | Proved |
| Eq. (38) (Section 4) | `disproof_eq38_family`, `disproof_eq38` | Refuted |
| `C_r(n)` lower bound (Section 4) | `cernyFunction`, `cyclicRankAutomaton_rank_and_resetThreshold`, `cernyFunction_lower_bound` | Proved (via repaired cyclic automaton) |
| `C_r(n)` upper bound (Section 4) | `cernyFunction_le_rankConjecture` (`C_r(n) ≤ (n - r)^2`) | Repaired bound proved; sharper `(n - r)^2 / r + C_r^2` depends on Theorem 4.11 / Eq. (29) |
| Bound-difference identity (Section 4) | `cernyBounds_diff_eq` | Proved |

## Formalization Notes

1. **Eq. (29) in the proof of Theorem 4.11 (Section 4, `arXiv:2501.19166v1`):** In the proof of
   Theorem 4.11, Theorem 4.9 is applied to the restricted synchronizing monoid
   `M₁|_T = ⟨{f|_T, y|_T}⟩` on the `q`-element class `T = S₁` to conclude the existence of
   `w ∈ M₁` with `|(S₁) w| = 1` and ambient generator length `l_X(w) ≤ (q - 1)^2`. However,
   Theorem 4.9 bounds word length with respect to a generating set of `M₁|_T` (whose permutations
   lie in `H = ⟨y⟩`, giving step length `≤ q - 1`), whereas `l_X(w)` measures length in an
   arbitrary ambient generating set `X` of `M = ⟨{f} ∪ G⟩`, where `l_Y(y⁻¹)` can reach `n - r`.
   `Papers.arxiv_2501_19166.disproof_eq29` proves that for `n = 6, q = 3, r = 2`, `G = ⟨+1⟩`,
   `f(0) = 2`, and `X = {f, +1}`, every `w ∈ M` collapsing `S₁ = {0, 2, 4}` to a singleton has
   `l_X(w) ≥ 6 > 4 = (q - 1)^2`. Replacing the `l_Y ≤ q - 1` estimate by the true ambient
   Cayley-graph bound `l_Y(g) ≤ n - 1` (Eq. 9) yields a single-coset collapsing word of length
   `≤ (q - 2)n + 1` (`Papers.arxiv_2501_19166.exists_coset_collapse_word_le`), proving Theorem 4.11
   Part 1 (`rk(M) = |G : H|`, `Papers.arxiv_2501_19166.cernyType_monoidRank_eq_index`), the
   repaired unconditional bound `rt(M) ≤ r((q - 2)n + 1) + C_r^2`
   (`Papers.arxiv_2501_19166.cernyType_monoidRankThreshold_le_repaired`, satisfying
   `r((q - 2)n + 1) + C_r^2 + C_r^2 = (n - r)^2`), and **Corollary 4.12** (the Rank Conjecture
   `rt(M) ≤ (n - r)^2`, `Papers.arxiv_2501_19166.cernyType_satisfies_rankConjecture`)
   unconditionally. The sharper upper bound `(n - r)^2 / r + C_r^2` of Theorem 4.11 (Section 4)
   and the corresponding upper bound `C_r(n) ≤ (n - r)^2 / r + C_r^2` (Section 4) depend on
   Eq. (29) in the paper's proof and are therefore not claimed unconditionally for general
   `q ≥ 3, r ≥ 2`; we prove `(n - r)^2 / r + C_r^2` unconditionally for `r = 1` (Theorem 4.9),
   unconditionally for `q = 2` (`Papers.arxiv_2501_19166.cernyType_monoidRankThreshold_le_of_order_two`),
   and for any generating set `X` admitting a coset-collapsing word of length `≤ (q - 1)^2`
   (`Papers.arxiv_2501_19166.cernyType_rankThresholdOf_le_of_local_merge`), alongside the
   unconditional upper bound `C_r(n) ≤ (n - r)^2` (`Papers.arxiv_2501_19166.cernyFunction_le_rankConjecture`).
2. **Eq. (38) for the product automaton (Section 4, `arXiv:2501.19166v1`):** The lower-bound
   argument in Section 4 for `A = (Fin q × Fin r, {f, y, z})` partitions the `{f, y}`-blocks of a
   minimal rank-`r` word into `r` disjoint collections `W₀, …, W_{r-1}` and assumes each collection
   must independently supply a synchronizing word of length `≥ (q - 1)^2` on the `q`-state Černý
   sub-automaton. Because the generator `y` rotates the first coordinate on **all** rows
   `Fin q × {j}` simultaneously, a single block `y^(q - 1)` advances multiple rows in parallel.
   `Papers.arxiv_2501_19166.disproof_eq38_family` constructs an explicit rank-`2` word
   `w_q = ((f z f) y^(q - 1))^(q - 2) (f z f)` of length `q^2 - 1 < 2(q - 1)^2 + 1` for every
   `q ≥ 3` (`r = 2`), and `Papers.arxiv_2501_19166.disproof_eq38` instantiates the concrete
   `n = 6` (`q = 3, r = 2`) counterexample with `rt(A) ≤ 8 < 9`. Eq. (35) holds unconditionally
   (`Papers.arxiv_2501_19166.productAutomaton_resetThreshold_le`). To establish the paper's lower
   bound `(n - r)^2 / r + (r - 1) ≤ C_r(n)` (Section 4) unconditionally,
   `CyclicLowerBound.lean` constructs the cyclic rank-`r` automaton
   `Papers.arxiv_2501_19166.cyclicRankAutomaton` (`G = ⟨+1⟩` on `Fin n`, `f(0) = r`) and proves
   via a backward-preimage coset-arc potential that its exact rank is `r` and its exact reset
   threshold is `r(n / r - 1)^2 + (r - 1)`
   (`Papers.arxiv_2501_19166.cyclicRankAutomaton_rank_and_resetThreshold`,
   `Papers.arxiv_2501_19166.cernyFunction_lower_bound`).
3. **Composition order:** The paper writes maps on the right of their arguments
   (`(s)(f · g) = ((s) f) g`), whereas `Mathlib`'s `Function.End S` uses left composition
   (`(f * g) s = f (g s)`). Reversing word order gives an exact isomorphism between left- and
   right-composed transition monoids preserving images, ranks, generator word lengths, reset
   thresholds, and monoid rank thresholds.
4. **Joint non-vacuity witnesses:** `nonvacuity_witness_sync_fin3`, `nonvacuity_witness_rank2_fin4`,
   and `nonvacuity_witness_rank2_fin6` in `ProductAndCounterexamples.lean` provide concrete,
   non-degenerate instantiations (`n = 3, 4, 6`) of the main definitions and theorems.
