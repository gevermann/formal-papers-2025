# Lean 4 Formalization of `arXiv:2510.12802`

Formalization in Lean 4 (`v4.36.0`) of Alexander Towell's *"The Beautiful Deception: How 256 Bits Pretend to be Infinity"* (`arXiv:2510.12802`, compiled source `main.tex`). All declarations reside in `namespace Papers.arxiv_2510_12802` and are exported through `Papers/arxiv_2510_12802.lean`.

## Source & Attribution

- **Title**: *The Beautiful Deception: How 256 Bits Pretend to be Infinity*
- **Author(s)**: Alexander Towell
- **Copyright**: Copyright © 2025 Alexander Towell (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2510.12802 (`arXiv:2510.12802`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Axioms

- **Proof completeness:** Zero `sorry`, `admit`, `native_decide`, or custom axioms across all modules.

## Module Structure

| Module | Contents |
|---|---|
| `Papers/arxiv_2510_12802.lean` | Root re-export module for `Papers.arxiv_2510_12802` |
| `Papers/arxiv_2510_12802/Defs.lean` | Cryptographic primitives, random-oracle measure, `RandomRelativeTo`, Section 8 `DigestStream` algebra, and basic/extended `LazyDigest` constructions |
| `Papers/arxiv_2510_12802/Kolmogorov.lean` | Kolmogorov complexity bounds, computable reals and Chaitin's `Ω`, Martin-Löf randomness of random oracles, and the constructivist computability dichotomy |
| `Papers/arxiv_2510_12802/Cycles.lean` | Deterministic cycle bounds, finite random-mapping combinatorics, Ramanujan `Q`-function expectations, Gaussian-integral asymptotics, counterexamples, and sharp pigeonhole bounds |
| `Papers/arxiv_2510_12802/Security.lean` | Hash resistance reduction, `OracleDigest` cache/disagreement analysis, `LazyDigest` PRG indistinguishability, XOR security amplification, rekeying, hierarchical, and Keccak sponge pillars |
| `Papers/arxiv_2510_12802/Complexity.lean` | `P = NP` distinguisher and `P ≠ NP` bet, Laplace's demon / computational relativity, computational arrow of time, generation-specification asymmetry, and unconditional witnesses |

## Statement Mapping (`main.tex`)

| Paper Item (`main.tex`) | Lean 4 Declaration(s) (`Papers.arxiv_2510_12802.*`) |
|---|---|
| Def. (PPT, `main.tex:72-74`) | `IsPPT`, `IsOraclePPT` |
| Def. (Cryptographic Hash Function, `main.tex:76-89`) | `PreimageResistant`, `KeyedSecondPreimageResistant`, `CryptographicHashFunction`, `collisionResistant_implies_keyedSecondPreimageResistant` |
| Def. (PRF, `main.tex:91-93`) | `PseudorandomFunctionOver`, `PseudorandomFunction` |
| Def. (Random Oracle, `main.tex:95-102`) | `randomOracleMeasure`, `randomOracleMeasure_map_eval`, `randomOracle_consistent`, `randomOracleMeasure_iIndepFun`, `randomOracleMeasure_map_eval_prod` |
| Thm. (Information Content of Pseudorandom Sequences, `main.tex:110-114`) | `information_content_pseudorandom_sequence`, `information_content_pseudorandom_sequence_log`, `information_content_lazyDigest` |
| Lemma (Cycle Length Bounds, `main.tex:122-129`) | `one_le_rhoCycleLength`, `rhoCycleLength_le_card`, `rhoLength_le_card`, `rhoCycleLength_const_eq_one`, `exists_full_cycle_bitString`, `expectedRhoLength_eq_sum`, `expectedCycleLength_eq_half_add_one`, `tendsto_expectedRhoLength_div_sqrt`, `tendsto_expectedCycleLength_div_sqrt`, `expectedCycleLength_two_lt_sqrt_pi` |
| Sec. 3 (`OracleDigest`, `main.tex:135-169`) | `oracleDigest_cache_card_le_length`, `oracleDigest_cache_length_le_queries`, `oracleDigest_independent_agreement_prob`, `deterministic_prefix_agreement_prob` |
| Thm. (Computational Indistinguishability, `main.tex:207-211`) | `lazyDigestBlockPrefix_indistinguishable`, `lazyDigestBlockPrefix_prg`, `lazyDigestBytePrefix_indistinguishable`, `lazyDigestBytePrefix_prg` |
| Observation (Cycle after `2^256` queries, `main.tex:219-221`) | `not_eventuallyPeriodic_counterMode_lazyDigest`, `exists_no_repeat_two_pow_queries`, `exists_repeat_two_pow_succ_queries`, `exists_byte_repeat_257` |
| Sec. 5 & 7.3–7.5 (Extended Constructions, `main.tex:231-297`, `424-490`) | `hierarchicalLazyDigest`, `hierarchical_index_reconstruct`, `hierarchical_domain_separation`, `rekeyingLazyDigest`, `rekeying_index_reconstruct`, `rekeying_forward_security`, `spongeLazyDigest`, `sponge_xof_prefix_consistent`, `shake256_rate_and_capacity`, `sponge_collision_requires_capacity_or_inner_event`, `ultraSecureLazyDigest`, `ultraSecure_indistinguishable_of_any` |
| Thm. (Random Oracles as Uncomputable Objects, `main.tex:345-352`) | `IsComputableReal`, `countable_setOf_isComputableReal`, `volume_setOf_isComputableReal`, `not_isComputableReal_chaitinOmega`, `ae_randomOracle_isMartinLofRandom`, `ae_randomOracle_uncomputable_and_incompressible` |
| Thm. (XOR Security Amplification, `main.tex:412-414`) | `xor_uniform_of_exists_uniform`, `prf_advantage_xorFinitePRF_eq`, `xorMultiHash_indistinguishable_prf`, `stream_xor_indistinguishable_left`, `stream_xor_indistinguishable_right` |
| Sec. 8 (Algebra of Operations, `main.tex:506-550`) | `DigestStream`, `streamXor`, `streamSlice`, `streamTransform`, `streamTruncate`, `streamSample`, `streamFold` and algebraic laws |
| Thm. (The Constructivist Equivalence, `main.tex:626-634`) | `constructivist_computability_dichotomy` |
| Thm. (If `P = NP`, `LazyDigest` is distinguishable, `main.tex:664-670`) | `generatorImage_mem_NP`, `exists_polyTime_distinguisher_of_SAT_mem_P`, `lazyDigestBlockPrefix_distinguishable_of_SAT_mem_P`, `lazyDigestBytePrefix_distinguishable_of_SAT_mem_P`, `not_SAT_mem_P_of_lazyDigestBytePrefix_indistinguishable`, `exists_polyTime_hash_inverter_of_SAT_mem_P` |
| Thm. (The Computational Arrow of Time, `main.tex:707-748`) | `computational_arrow_of_time`, `trapdoor_temporal_asymmetry` |
| Def. (Computational Relativity of Randomness, `main.tex:753-755`) | `RandomRelativeTo`, `RandomRelativeTo.mono`, `randomRelativeTo_ppt_iff`, `not_randomRelativeTo_unbounded_of_expanding`, `two_theories_separation` |
| Thm. (The Generation-Specification Asymmetry, `main.tex:781-788`) | `generation_query_count`, `specification_query_lower_bound`, `specification_queries_exponential_lower_bound`, `localization_hard_of_prf` |

## Formalization Notes

1. **Expected cycle length vs. expected rho length in Lemma (Cycle Length Bounds) (`main.tex:122-129`, `arXiv:2510.12802`)**:
   Line 126 of `main.tex` states that for a random $b$-bit state transition function on $N = 2^b$ states, the expected cycle length is $\sqrt{\pi \cdot 2^b / 2}$. In classical random-mapping theory (Flajolet–Odlyzko / Ramanujan's $Q$-function), $\sqrt{\pi \cdot 2^b / 2}$ is the asymptotic expected **rho length** $\mathbb{E}[\mu + \lambda]$ (total steps until the first repeated state), whereas the exact expected **cycle length** satisfies $\mathbb{E}[\lambda] = (\mathbb{E}[\mu + \lambda] + 1) / 2$ and is asymptotically $\sqrt{\pi \cdot 2^b / 8}$ (half as large). Both exact formulas (`expectedRhoLength_eq_sum`, `expectedCycleLength_eq_half_add_one`) and both asymptotic limits (`tendsto_expectedRhoLength_div_sqrt` $\to \sqrt{\pi/2}$ and `tendsto_expectedCycleLength_div_sqrt` $\to \sqrt{\pi/8}$) are proved in `Cycles.lean`, along with the concrete finite witness at $b = 1$ ($N = 2$) showing $\mathbb{E}[\mu + \lambda] = 3/2$ and $\mathbb{E}[\lambda] = 5/4 < \sqrt{\pi}$ (`expectedCycleLength_two_lt_sqrt_pi`).

2. **Unbounded counter-mode `LazyDigest` vs. iterated state-chaining in Observation (`main.tex:219-221`, `arXiv:2510.12802`)**:
   Lines 219–221 of `main.tex` state that after at most $2^{256}$ queries, `LazyDigest` must produce a repeated value and enter a cycle. Two subtle points arise for the counter-mode definition `LazyDigest[i] = h(seed || i)[0]` over unbounded $i \in \mathbb{N}$ (`main.tex:176-189`):
   - By the pigeonhole principle, $2^b$ distinct queries can still yield $2^b$ distinct $b$-bit digests with zero repeats (`exists_no_repeat_two_pow_queries`); a guaranteed repeat requires $2^b + 1$ queries for $b$-bit digests (`exists_repeat_two_pow_succ_queries`), or $257$ queries for single-byte outputs (`exists_byte_repeat_257`).
   - More fundamentally, a repeated output byte or repeated $b$-bit digest in unbounded counter mode does not force the stream to enter a periodic cycle, because the index $i \in \mathbb{N}$ continues to advance. `not_eventuallyPeriodic_counterMode_lazyDigest` constructs an explicit computable hash function `h` whose counter-mode `LazyDigest` stream is never eventually periodic. Eventual cycling holds for iterated state-chaining $x_{t+1} = h(x_t)$ (proved in `one_le_rhoCycleLength`, `rhoCycleLength_le_card`, `iterate_add_rhoCycleLength`) or modular fixed-width counters.

3. **Formalization scope of Section 10 philosophical statements (`main.tex:626-634`, `707-715`, `781-788`)**:
   Section 10 states several informal philosophical theses (constructivist mathematical ontology, thermodynamic analogies, and cosmological metaphors). Our formalization captures their exact mathematical, computability-theoretic, complexity-theoretic, and cryptographic content: `constructivist_computability_dichotomy`, `computational_arrow_of_time`, `trapdoor_temporal_asymmetry`, `two_theories_separation`, `generation_query_count`, `specification_query_lower_bound`, `specification_queries_exponential_lower_bound`, and `localization_hard_of_prf`. Because cryptographic hypotheses such as `PseudorandomFunctionOver` and `OneWay` imply `P ≠ NP` (`not_SAT_mem_P_of_lazyDigestBytePrefix_indistinguishable`), unconditional non-degenerate witnesses are provided for the concrete stream algebra, extended constructions, random-oracle product measure, and information-theoretic XOR amplification (`witness_digestStream_algebra`, `witness_lazyDigest_constructions`, `witness_randomOracleMeasure_nontrivial`, `witness_xor_uniform_nontrivial`).

## Upstream Libraries Reused

This formalization directly builds on canonical carriers and theorems from:
- **`Cslib` & `CslibFrontier`**: `Cslib.Crypto.{PseudorandomFunctionOver, PseudorandomFunction, PseudorandomGenerator, ComputationallyIndistinguishable, OneWay, CollisionResistant, HashFamily, TrapdoorFunction, prgFromPRF, indistinguishable_prgFromPRF, PseudorandomFunctionOver.toPRG, PseudorandomGenerator.oneWay, preimagePrefix_mem_NP, exists_inverse_of_preimagePrefix_mem_P, PRG.Generator.one_sub_card_div_le_advantage_rangeAdversary, PRF.isQueryBounded_queryPoints, Keccak.byteXof, Keccak.shake256Layout, Sponge.badEvent_of_hash_eq}`, `Cslib.Complexity.{P, NP, SAT, CookLevin.SAT_npComplete}`, `Cslib.Kolmogorov.{DescriptionMethod.universal, IsMartinLofRandom, ae_isMartinLofRandom, chaitinOmega, not_exists_computable_approx_chaitinOmega}`, `Cslib.RandomOracle.{answer, memoize, card_filter_lookup_isSome_le, memoize_cache_bounds, run_interpret_answer_complete_prob}`, and `Cslib.BitString.{coinFlips, uniformList, listXor, listRows, replaceRow}`.
- **`Mathlib`**: infinite product measures (`Measure.infinitePi`, `iIndepFun_infinitePi`), Lebesgue measure and Gaussian integrals (`integral_gaussian_Ioi`), computability (`Nat.Partrec`, `Computable`), periodic points (`Function.minimalPeriod`), and finite combinatorics.
