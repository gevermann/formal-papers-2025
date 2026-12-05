# Outsourced Privacy-Preserving Feature Selection Based on Fully Homomorphic Encryption

Lean 4 formalization of the mathematical definitions, consistency-based feature selection algorithms (Algorithms 1–3), bitwise FHE arithmetic primitives, and complexity/correctness theorems (Theorems 1–2) from Koki Wakiyama, Tomohiro I, and Hiroshi Sakamoto (`arXiv:2505.12869`). All results are proved under standard Lean axioms. Section 5 of the paper reports empirical C++/TFHE timing measurements (Figures 4–5), which are experimental benchmarks rather than formal claims and are outside the scope of formalization.

## Source & Attribution

- **Title**: *Outsourced Privacy-Preserving Feature Selection Based on Fully Homomorphic Encryption*
- **Author(s)**: Koki Wakiyama, Tomohiro I, Hiroshi Sakamoto
- **Copyright**: Copyright © 2025 Koki Wakiyama, Tomohiro I, Hiroshi Sakamoto (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2505.12869 (`arXiv:2505.12869`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Module Structure

| Module | Contents |
| :--- | :--- |
| `Papers/arxiv_2505_12869.lean` | Root export module re-exporting all submodules. |
| `Papers/arxiv_2505_12869/Defs.lean` | Binary datasets (`Dataset`, `Row`), consistency and minimal consistency (`IsConsistent`, `IsMinimalConsistent`), consistency measures (`IsConsistencyMeasure`, `binaryConsistency`), Algorithm 1 (`cwcAscending`, `cwcDescending`), power-of-two padding (`padDepth`, `padDataset`), bitwise FHE full-adder and comparison (`fullAdderSum`, `fullAdderCarry`, `rippleAdder`, `carryOutGt_iff`, `twosComplementGt_iff`), Table 2 (`Shin2017`) verification, and source-note counterexamples. |
| `Papers/arxiv_2505_12869/SortingPrimitives.lean` | MSB-first `BitVec` order isomorphism (`msbBits`, `toLex_msbBits_lt_iff`), stability and bijection-inversion lemmas for `Cslib.BitonicSort.sort`, overflow-free `BitVec d` prefix-label arrays (`prefixLabels`), and `Cslib.Circuits.Synthesis` building blocks over `Cslib.Circuits.Boolean.bitonicSortCircuit`. |
| `Papers/arxiv_2505_12869/NaivePCwc.lean` | Algorithm 2 (`naivePCwc`) and Theorem 1 (`naivePCwc_eq_cwcDescending`, `exists_naivePCwc_circuit_of_size`, `naivePCwcWordSpace_le`, `theorem1_naivePCwc_fhe`). |
| `Papers/arxiv_2505_12869/ImprovedPCwc.lean` | Algorithm 3 (`improvedPCwc`) definitions, Phase 1–3 record layouts, and simulation correctness (`improvedPCwc_eq_cwcDescending`, `improvedPCwc_eq_naivePCwc`, `improvedPCwc_padded_eq_cwcDescending`, `improvedPCwc_isMinimalConsistent`). |
| `Papers/arxiv_2505_12869/ImprovedPCwcCircuit.lean` | Theorem 2 circuit synthesis (`exists_improvedPCwc_circuit_of_size`), space bounds (`improvedPCwcWordSpace_le`, `improvedPCwcBitSpace_le`), single-round FHE theorem (`theorem2_improvedPCwc_fhe`), and the GSW FHE joint non-vacuity witness (`theorems_joint_nonvacuity`). |

## Main Formalized Results

All declarations live in `namespace Papers.arxiv_2505_12869`.

- **Consistency Measure & Algorithm 1 (`main.tex:126-196`)**:
  - `binaryConsistency_isConsistencyMeasure`: binary consistency `μ_bin` satisfies determinacy and monotonicity.
  - `isConsistent_iff_adjacent_of_monotone`: global consistency is equivalent to adjacent-row consistency after sorting.
  - `cwcAscending_isMinimalConsistent`, `cwcDescending_isMinimalConsistent`: on any consistent dataset, Algorithm 1 returns a minimal consistent subset of features.
  - `isConsistent_padDataset_iff`, `cwcDescending_padDataset`: power-of-two padding preserves consistency and CWC output.
  - `table2_not_consistent_f1_f2`, `table2_label_eq_xor`, `table2_isMinimalConsistent_f4_f5`: verification of the 8-sample, 5-feature Table 2 example (`Shin2017`).
- **Bitwise FHE Arithmetic (`main.tex:206-218`)**:
  - `rippleAdder_eq_add`: the one-AND-gate carry formula `c_{i+1} = (x_i ⊕ c_i) · (y_i ⊕ c_i) ⊕ c_i` and sum formula `s_i = x_i ⊕ y_i ⊕ c_i` compute exact `BitVec` addition.
  - `carryOutGt_iff`, `twosComplementGt_iff`: exact unsigned greater-than comparison via bitwise complement and full-adder addition.
- **Algorithm 2 & Theorem 1 (`\label{naive-pcwc}`, `main.tex:321-358`)**:
  - `naivePCwc_padded_eq_cwcDescending`, `naivePCwc_isMinimalConsistent`: Algorithm 2 simulates plaintext CWC (in descending elimination order) and outputs a minimal consistent subset on every consistent dataset.
  - `exists_naivePCwc_circuit_of_size`: constructs a De Morgan Boolean circuit (`Cslib.Circuits.Circuit`) computing Algorithm 2 with at most `576 * k ^ 2 * n * (Nat.log 2 n + 1) ^ 3` gates (`O(k² n log³ n)`).
  - `naivePCwcWordSpace_le`, `naivePCwcBitSpace_le`: bounds working memory by `7 * k * n` words (`O(kn)`) and `9 * k * n * (Nat.log 2 n + 1)` bits (`O(kn log n)`).
  - `theorem1_naivePCwc_fhe`: executes the Algorithm 2 circuit in a single round over any correct, fixed-width, bootstrappable FHE scheme (`Cslib.Crypto.Homomorphic.FixedKey.evaluateCircuit`), proving the output ciphertexts decrypt to `subsetToBits (cwcDescending D)`.
- **Algorithm 3 & Theorem 2 (`\label{improved-pcwc}`, `main.tex:381-509`)**:
  - `improvedPCwc_eq_naivePCwc`, `improvedPCwc_padded_eq_cwcDescending`, `improvedPCwc_isMinimalConsistent`: Algorithm 3 simulates Algorithm 2 and plaintext CWC (in descending elimination order) via prefix labels `L[j][i]`, suffix labels `PostL`, and permutation tracking `MapL` / `MapL⁻¹`.
  - `exists_improvedPCwc_circuit_of_size`: constructs a De Morgan Boolean circuit computing Algorithm 3 with at most `1312 * k * n * (Nat.log 2 n + 1) ^ 3` gates (`O(kn log³ n)`).
  - `improvedPCwcWordSpace_le`, `improvedPCwcBitSpace_le`: bounds working memory by `15 * k * n` words (`O(kn)`) and `15 * k * n * (Nat.log 2 n + 1)` bits (`O(kn log n)`).
  - `theorem2_improvedPCwc_fhe`: executes the Algorithm 3 circuit in a single round over any correct, fixed-width, bootstrappable FHE scheme (`Cslib.Crypto.Homomorphic.FixedKey.evaluateCircuit`), recovering `subsetToBits (cwcDescending D)` upon decryption.
  - `theorems_joint_nonvacuity`: instantiates Theorems 1 and 2 jointly with the lattice-based GSW FHE scheme (`Cslib.Crypto.Homomorphic.GSW.DepthParameters`) on `table2Dataset`.

## Formalization Notes

1. **Feature elimination order (`main.tex:189` vs. `main.tex:327, 390`, `arXiv:2505.12869`)**: Algorithm 1 iterates `i = 1, ..., k` in ascending order, whereas Algorithms 2 and 3 iterate `t = k, ..., 1` in descending order. As noted in Section 3.1 (`main.tex:181`), the output of CWC depends on the elimination order; `Papers.arxiv_2505_12869.cwc_order_mismatch_counterexample` exhibits a consistent 2-sample, 2-feature dataset on which `cwcAscending` returns `{f_2}` while `cwcDescending` returns `{f_1}`. In our formalization, Algorithms 2 and 3 are proved to simulate `cwcDescending` exactly—equivalently Algorithm 1 on the reversed feature ordering (`Papers.arxiv_2505_12869.cwcDescending_eq_map_rev_cwcAscending`)—and to return a minimal consistent subset on every consistent dataset.
2. **Sign of the selection bit `b_t` (`main.tex:310-312`, `arXiv:2505.12869`)**: The displayed formula `b_t = ⋀_{i=2}^n ((D_{i-1} ≠ D_i) ∨ (D_{i-1}(C) = D_i(C)))` at `main.tex:310` evaluates to `1` when `F \ {f_t}` is consistent and `0` when it is inconsistent, which has the opposite polarity to the surrounding specification (`b_t = 1` iff `f_t` is selected and `D_i(f_t) ← D_i(f_t) · b_t` in `main.tex:312, 331, 333, 395, 397`). `Papers.arxiv_2505_12869.literal_bt_formula_counterexample` verifies that applying the unnegated formula on a sorted 2-sample, 1-feature dataset discards the sole necessary feature and yields an inconsistent subset. Algorithms 2 and 3 are formalized using the binary consistency measure `μ_bin(F \ {f_t}) = ¬⋀_{i=2}^n (⋯)` (`main.tex:175`), matching the rest of the paper.
3. **Bit-complement comparison (`main.tex:215-218`, `arXiv:2505.12869`)**: Section 3.2 writes `cmp(>, x, y)` as the MSB of `y + (-x)` while describing `(-x)` as the bitwise complement `x_i ⊕ 1` (ones' complement) rather than two's complement `~~~x + 1`. `Papers.arxiv_2505_12869.onesComplement_msb_counterexample` shows that `y + ~~~x` has MSB `true` at `x = y = 0`. Using two's complement (`y + ~~~x + 1` in `(w + 1)`-bit zero-extended arithmetic, `twosComplementGt_iff`) or the carry-out of `w`-bit `x + ~~~y` (`carryOutGt_iff`) computes exact unsigned `x > y`.
4. **Sorting network family and space accounting (`main.tex:250-252, 339, 463, 506-508`)**:
   - The circuit constructions reuse `Cslib.Circuits.Boolean.bitonicSortCircuit` (Batcher's bitonic sorting network), which achieves the same `O(n log² n)` comparator count and `O((w + r) n log² n)` gate complexity as Batcher's odd-even mergesort (`[Batcher1968]`).
   - Following `main.tex:506-508`, the `O(kn)` space bounds (`naivePCwcWordSpace_le`, `improvedPCwcWordSpace_le`) count working-memory array entries (encrypted words/integers such as `L[j][i]`, `PostL[i]`, `MapL[i]`, `MapL⁻¹[i]`). When each `⌈log₂ n⌉`-bit integer label is counted bit-by-bit, the corresponding encrypted-bit bounds are `O(kn log n)` (`naivePCwcBitSpace_le`, `improvedPCwcBitSpace_le`).
