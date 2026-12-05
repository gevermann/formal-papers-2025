# Formalization of `lipics-stacs-2025-58`

Lean 4 formalization of **"Violating Constant Degree Hypothesis Requires Breaking Symmetry"** by Piotr Kawałek and Armin Weiß (LIPIcs STACS 2025, Article 58).

## Source & Attribution

- **Title**: *Violating Constant Degree Hypothesis Requires Breaking Symmetry*
- **Author(s)**: Piotr Kawałek and Armin Weiß
- **Copyright**: Copyright © Piotr Kawałek and Armin Weiß (retained under CC BY 4.0).
- **Source**: `lipics-stacs-2025-58`; DOI: https://doi.org/10.4230/LIPIcs.STACS.2025.58; LIPIcs STACS 2025
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Module Map

The paper proves that symmetric depth-3 `MOD_q ∘ MOD_p ∘ AND_d` circuits over prime moduli `p, q` cannot violate the Constant Degree Hypothesis (`CDH`) for `AND_n` and in fact satisfy tight periodicity and exponential lower-bound characterizations.

| Module | Contents |
| :--- | :--- |
| [GroupIndexBounds.lean](Papers/lipics_stacs_2025_58/GroupIndexBounds.lean) | Permutation-group index bounds for primitive and imprimitive groups (Chebyshev-style primorial product bounds, `2^t ≤ |S_n : G|` or large alternating quotient) |
| [Hypergraph.lean](Papers/lipics_stacs_2025_58/Hypergraph.lean) | `MOD_p`-labeled hypergraphs `LabeledHypergraph p V`, permutation action, full symmetry `IsFullySymmetric`, pseudo-cliques `IsPseudoClique`, evaluation `eval` |
| [PrimitiveIndex.lean](Papers/lipics_stacs_2025_58/PrimitiveIndex.lean) | **Lemma 10**: index/orbit dichotomy yielding a large fully symmetric vertex subset `C` from small automorphism index (`exists_isFullySymmetric_or_lt_index`, `lemma_10`) |
| [Circuits.lean](Papers/lipics_stacs_2025_58/Circuits.lean) | Symmetric `MOD_q ∘ MOD_p ∘ AND_d` circuits (`ModModAndCircuit`), formal hypergraph expressions `Expr`, **Fact 7** orbit-sum decomposition (`fact_7`) |
| [DegreeDecreasing.lean](Papers/lipics_stacs_2025_58/DegreeDecreasing.lean) | Symmetric degree-decreasing linear combinations over `𝔽_p` / `𝔽_q` (**Lemma 11** `lemma_11`, **Lemma 12** `lemma_12`) |
| [SymmetryPurificationPsp.lean](Papers/lipics_stacs_2025_58/SymmetryPurificationPsp.lean) | Partially symmetry-purified normal form `IsPartiallySP` and reduction **Lemma 14 (psp stage)** (`lemma_14_psp`) |
| [SymmetryPurification.lean](Papers/lipics_stacs_2025_58/SymmetryPurification.lean) | Symmetry-purified normal form `IsSymmetryPurified` and full **Lemma 14** reduction (`lemma_14_sp_of_psp`, `lemma_14`), plus equal-primes pseudo-clique collapse (`sumOut_eq_eval_pseudoClique_of_prime`) |
| [Periodicity.lean](Papers/lipics_stacs_2025_58/Periodicity.lean) | Finite-interval periodicity `HasPeriodOn`, Lucas periodicity of multinomial coefficients (**Lemma 15** `lemma_15`), automorphism structure (**Fact 17** `fact_17`), **Theorem 16** (`theorem_16`), and pseudo-clique periodicity (`pseudoClique_hasPeriodOn`) |
| [BinomialInversion.lean](Papers/lipics_stacs_2025_58/BinomialInversion.lean) | Alternating binomial inversion (`binomial_inversion_sdiff`, `choose_mul_choose_sdiff_zmod`), orthogonal prime-field weights (`exists_zeroSum_coeff_ne_zero`), Lucas digit characterization (`mod_pow_eq_iff_choose_pow`), Fourier residue indicator (`fourier_modP_indicator`) |
| [CircuitConstruction.lean](Papers/lipics_stacs_2025_58/CircuitConstruction.lean) | Constructive symmetric `MOD_q ∘ MOD_p ∘ AND_d` circuit from period `p^{k_p} q^{k_q}` (**Proposition 19** `proposition_19`) and `k_p = 0` sharpness witness |
| [MainTheorems.lean](Papers/lipics_stacs_2025_58/MainTheorems.lean) | **Theorem 1** (`theorem_1`), **Theorem 21** (`theorem_21_of_lt_sqrt`, `theorem_21_of_exists_large_and`, `theorem_21_unconditional`), **Theorem 3** (`theorem_3`), **Corollary 4** (`corollary_4`) |
| [QuasipolyCharacterization.lean](Papers/lipics_stacs_2025_58/QuasipolyCharacterization.lean) | **Corollary 20 / Corollary 2** (`corollary_20_part1_forward`, `corollary_20_part1_backward`, `corollary_20_part2`, `corollary_2`), compatibility counterexample, and non-vacuity witnesses |
| [../lipics_stacs_2025_58.lean](Papers/lipics_stacs_2025_58/) | Umbrella module re-exporting all submodules |

## Key Formalized Results

| Source Label | Lean Declaration(s) | Statement Summary |
| :--- | :--- | :--- |
| Theorem 1 | `Papers.lipics_stacs_2025_58.theorem_1` | Symmetric `MOD_q ∘ MOD_p ∘ AND_d` circuit of size `s < 2^{n/9}` (`13 ≤ n`, `1 ≤ d ≤ n`) has Hamming-weight period `p^{k_p} q^{k_q}` for `d < p^{k_p}` and `log₂ s + 1 < q^{k_q}` |
| Corollary 2 / Corollary 20 (⇒) | `Papers.lipics_stacs_2025_58.corollary_20_part1_forward` | Quasipolynomial-size symmetric circuit family (`2 · d(n) ≤ n`) yields polylogarithmically bounded period `p^{k_p(n)} q^{k_q(n)}` |
| Corollary 2 / Corollary 20 (⇐) | `Papers.lipics_stacs_2025_58.corollary_2`, `Papers.lipics_stacs_2025_58.corollary_20_part1_backward` | Symmetric function with polylogarithmic period `p^{k_p(n)} q^{k_q(n)}` compatible with `d(n)` (`1 ≤ k_p(n)` and `p^{k_p(n)} - 1 ≤ d(n)`) has quasipolynomial symmetric circuits |
| Corollary 20 (Part 2) | `Papers.lipics_stacs_2025_58.corollary_20_part2` | Full iff characterization for fixed prime-power degree `d = p^{k_p} - 1` (`k_p ≥ 1`) |
| Theorem 3 | `Papers.lipics_stacs_2025_58.theorem_3` | Lower bound `2^{n/(2 d p q)} ≤ C.size` for any primes `p, q`, `n ≥ max 13 (4 p^2 q^2)`, `d ≤ √n`, on symmetric circuits computing `AND_n` |
| Corollary 4 | `Papers.lipics_stacs_2025_58.corollary_4` | Exponential lower bound `2^{c · n} ≤ C.size` (`c > 0`) for constant `d` on `AND_n` (Constant Degree Hypothesis for symmetric circuits with prime `p`) |
| Fact 7 | `Papers.lipics_stacs_2025_58.Expr.fact_7` | Symmetric hypergraph expression decomposes as a `Finset` linear combination of symmetric closures `Expr.symClosure G r` |
| Lemma 10 | `Papers.lipics_stacs_2025_58.LabeledHypergraph.lemma_10` | Small automorphism index gives a large fully symmetric vertex subset `C` of `LabeledHypergraph p V` |
| Lemma 11 | `Papers.lipics_stacs_2025_58.lemma_11` | Degree-decreasing polynomial identities modulo `p` and `q` over bounded subsets |
| Lemma 12 | `Papers.lipics_stacs_2025_58.lemma_12` | Local vertex/edge degree reduction on labeled hypergraphs modulo `p` |
| Lemma 14 | `Papers.lipics_stacs_2025_58.lemma_14` | Full symmetry-purification decomposition into `IsSymmetryPurified` components |
| Lemma 15 | `Papers.lipics_stacs_2025_58.lemma_15` | Periodicity modulo `p` (`p^k`) of `(m choose ∑ s_i) * multinomial univ s` when `∑ s_i < p^k` |
| Theorem 16 | `Papers.lipics_stacs_2025_58.theorem_16` | Period `p^{k_p} q^{k_q}` for symmetric closures of `IsSymmetryPurified` hypergraphs when `p ≠ q` |
| Fact 17 | `Papers.lipics_stacs_2025_58.fact_17` | Every `Finset`-preserving permutation fixing the distinguished vertex partition lies in `G.autGroup` |
| Proposition 19 | `Papers.lipics_stacs_2025_58.proposition_19` | Explicit symmetric `MOD_q ∘ MOD_p ∘ AND_d` circuit construction (`d = p^{k_p} - 1`, `l = q^{k_q} - 1`) of size `≤ (4p+2)(d · C(n,d) + d · l² · C(n,l))` |
| Theorem 21 | `Papers.lipics_stacs_2025_58.theorem_21_of_lt_sqrt`, `Papers.lipics_stacs_2025_58.theorem_21_of_exists_large_and`, `Papers.lipics_stacs_2025_58.theorem_21_unconditional` | `2^{n/(2 d p q)}` bound for `d < √n`, `2^{max(n/(2dpq), √n)}` with a gate in `[√n, n - √n]`, and `2^{√n/(2pq)}` unconditionally for `√n ≤ d ≤ n - √n` |

## Formalization Notes

1. **Lower bound `k_p ≥ 1` in Proposition 19 (`proposition_19_counterexample_kp_zero`)**:
   The constructive circuit bound of Proposition 19 (`proposition_19`) explicitly assumes `1 ≤ k_p`, making `d = p^{k_p} - 1 ≥ 1`. Allowing `k_p = 0` (`d = 0`) leaves all bottom `AND_0` gates constant, so only constant functions can be represented. `proposition_19_counterexample_kp_zero` in [CircuitConstruction.lean](Papers/lipics_stacs_2025_58/CircuitConstruction.lean) gives an explicit symmetric `Fin 5 → Bool` function `decide (wt(x) % 3 = 0)` of period `2^0 · 3^1 = 3` satisfying `2 d < 5` and `2 l < 5` that no `MOD_3 ∘ MOD_2 ∘ AND_0` circuit computes.

2. **Degree compatibility in Corollary 20 Part 1 / Corollary 2 (`corollary_20_part1_counterexample`)**:
   In the general backward implication (`corollary_20_part1_backward` / `corollary_2`), having a polylogarithmic period `p^{k_p(n)} q^{k_q(n)}` does not by itself guarantee symmetric `MOD_q ∘ MOD_p ∘ AND_{d(n)}` circuits of quasipolynomial size unless `k_p(n)` is compatible with the circuit degree bound (`1 ≤ k_p(n)` and `p^{k_p(n)} - 1 ≤ d(n)` for all large `n`). `corollary_20_part1_counterexample` exhibits `f_n(x) = decide (wt(x) % 4 = 0)` with constant period `4 = 2^2 · 3^0` yet every symmetric `MOD_3 ∘ MOD_2 ∘ AND_1` circuit for `f_n` (`n ≥ 18`) has size at least `2^{n/9}`. In the fixed prime-power degree statement `corollary_20_part2` (`d = p^{k_p} - 1`, `k_p ≥ 1`), Theorem 1 directly matches `d < p^{k_p}` so no separate compatibility assumption is required.

3. **Fan-in regimes in Theorem 21 (`theorem_21_of_lt_sqrt`, `theorem_21_of_exists_large_and`, `theorem_21_unconditional`)**:
   When `√n ≤ d ≤ n - √n`, splitting on whether some `AND` gate has support size at least `√n` separates two arguments: if such a gate exists, symmetry forces at least `C(n, k) ≥ 2^{√n}` `AND` gates (`theorem_21_of_exists_large_and`, giving `2^{max(n/(2dpq), √n)}`); if all `AND` supports have size `< √n`, tightening wires to `0/1` reduces effective degree to `d' ≤ ⌈√n⌉ - 1 < √n`, reducing to `theorem_21_of_lt_sqrt` (`theorem_21_unconditional` gives `2^{√n/(2pq)}` across both branches).

4. **Equal primes `p = q` in Theorem 3 (`theorem_3`)**:
   When `p = q` and `n ≥ max 13 (4 p^4)`, every symmetric `MOD_p ∘ MOD_p ∘ AND_d` expression collapses mod `p` to a `((p - 1) d)`-bounded pseudo-clique (`sumOut_eq_eval_pseudoClique_of_prime`), whose output has period `p^K < n` whenever `p^K > (p - 1) d` and `d ≤ √n` (`pseudoClique_hasPeriodOn`). Thus no symmetric `MOD_p ∘ MOD_p ∘ AND_d` circuit computes `AND_n` in this parameter range, establishing `theorem_3` vacuously (by contradiction on `AND_n` non-periodicity `and_n_no_period`) without needing special casing on `p = q = 2, d = 1`.

5. **Non-vacuity witnesses**:
   Joint satisfiability of hypotheses is witnessed explicitly in [QuasipolyCharacterization.lean](Papers/lipics_stacs_2025_58/QuasipolyCharacterization.lean) by `theorem_1_witness` (a 54-bit `MOD_3 ∘ MOD_2 ∘ AND_1` `PARITY` circuit of size `56 < 64`), `proposition_19_witness` (`decide (wt(x) % 6 = 0)` on `Fin 6`), `symmetric_and_circuit_exists` (explicit symmetric `MOD_q ∘ MOD_2 ∘ AND_1` realization of `AND_n` for all odd primes `q` and `n ≥ 1`), and `theorem_3_witness` (instantiation at `p = 2, q = 3, d = 1, n = 145`).
