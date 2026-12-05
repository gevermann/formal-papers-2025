# Noisy-Syndrome Decoding of Hypergraph Product Codes (`arXiv:2510.07602v1`)

Lean 4 formalization of Venkata Gandikota, Elena Grigorescu, Vatsal Jha, and S. Venkitesh,
*Noisy-Syndrome Decoding of Hypergraph Product Codes* (`arXiv:2510.07602v1`, 2025), proved under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s and no
megatheorem axioms.

Every compiled definition, claim, theorem, and corollary in `main.tex`
is addressed in `namespace Papers.arxiv_2510_07602` on canonical `Mathlib`, `TauCeti`,
`CslibFrontier`, and `PaperLib` carriers. Three literal statements in the source preprint admit
explicit counterexamples (exact noisy-syndrome recovery for `H' = [[I, P], [Pᵀ, I]]` in
Theorem 3.1, the physical length `4n²` and linear-in-`|V|` bound in Corollary 3.4, and the
even-distance decoding radius / singular `sd`-column Toeplitz system in Theorem 4.4 and Section 5);
each is documented with public `0`-sorry counterexample theorems and sharp repairs in
[## Formalization Notes](#formalization-notes).

## Source & Attribution

- **Title**: *Noisy-Syndrome Decoding of Hypergraph Product Codes*
- **Author(s)**: Venkata Gandikota, Elena Grigorescu, Vatsal Jha, S. Venkitesh
- **Year**: 2025
- **Copyright**: Copyright © 2025 Venkata Gandikota, Elena Grigorescu, Vatsal Jha, S. Venkitesh (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2510.07602 (`arXiv:2510.07602v1`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Modules

- `Papers/arxiv_2510_07602.lean` — Thin umbrella re-exporting all seven submodules.
- `Papers/arxiv_2510_07602/HGP.lean` — Hypergraph product CSS codes `hgpCSS H₁ H₂` on canonical
  `TauCeti.LinearCode` and `PaperLib` `CSSCode` carriers, Kronecker/matrix-view equivalences,
  exact Tillich–Zémor logical dimension (`hgpCSS_logicalDim`, `hgpCSS_logicalDim_self_symm`) and
  minimum distance (`hgpCSS_minDistance_self_symm`), and decoder specifications.
- `Papers/arxiv_2510_07602/NonNoisySetting.lean` — Section 4.1 (`H' = [[0, P], [Pᵀ, 0]]`,
  Claim 4.1, Theorem 4.2 parameters and exact two-pass `X`- and `Z`-noisy-syndrome decoders,
  sharpness at `k = n / 2`, and `[7, 4, 3]₂` Hamming witness).
- `Papers/arxiv_2510_07602/NoisySetting.lean` — Section 3.1 (duplicated self-orthogonal code
  `C^{(2)}`, Claims 3.2–3.3, Theorem 3.1 exact parameters `[[8n², 2k², 2d]]` and noiseless
  quantum syndrome decoding modulo stabilizers, public disproofs of exact noisy-syndrome recovery
  for `H' = [[I, P], [Pᵀ, I]]` and `HGP(H', H')` at weight `t ≥ 3`, and `[7, 4, 3]₂` witness).
- `Papers/arxiv_2510_07602/ExpanderInstantiation.lean` — Section 3.2 (Sipser–Spielman expander
  code distance and noisy-syndrome flip decoding over arbitrary fields via `Cslib.Bipartite`,
  repaired Corollary 3.4, public disproofs of the literal `4n²` length and linear-in-`|Qubits|`
  error bound, and Fano-plane witness).
- `Papers/arxiv_2510_07602/RSDFTDecoder.lean` — Primitive roots in characteristic `2`,
  ideal-theoretic DFT interpolation (`idftPoly`), and exact DFT + Berlekamp–Massey + Chien +
  Forney syndrome decoders for Reed–Solomon codes and their Euclidean duals (`dftSyndromeDecode`,
  `rsMatrixSyndromeDecode`, `rsDualMatrixSyndromeDecode`).
- `Papers/arxiv_2510_07602/FRSSyndromeDecoding.lean` — Section 5 & Theorem 4.4 (FRS folding,
  block key equation, circular convolution in Equation (1), Toeplitz syndrome system in
  Equation (2), repaired FRS syndrome decoder `thm_frs_syndrome_repaired`, and public
  counterexamples to the literal even-distance bound and Toeplitz-system uniqueness).
- `Papers/arxiv_2510_07602/PolynomialInstantiation.lean` — Section 4.2 (unpermuted systematic
  parity-check existence for Reed–Solomon codes, Corollaries 4.3 and 4.5, constant-rate
  asymptotic corollary, and concrete `GaloisField 2 3` / `GaloisField 2 4` witnesses).

## Main Results

| Source item (`main.tex`) | Lean declaration(s) (`Papers.arxiv_2510_07602.*`) | Status |
| :--- | :--- | :--- |
| Theorem 1.1 (`thm:main-informal-noisy`, Section 1.1) | `thm_main_formal_noisy_params`, `thm_main_formal_noisy_noiseless_decodeX`, `not_exact_noisySyndromeDecode_noisyHPrime`, `not_exact_noisySyndromeDecode_hgpNoisy` | Informal intro statement of Theorem 3.1; parameters & noiseless decoding proved, exact noisy recovery refuted (see notes) |
| Theorem 1.2 (`thm:main-informal-nonnoisy`, Section 1.1) | `thm_main_formal_nonnoisy_params`, `thm_main_formal_nonnoisy_decodeX`, `thm_main_formal_nonnoisy_decodeZ` | Informal intro statement of Theorem 4.2; faithful with `\|n - 2k\| = Θ(n)` rate condition and explicit oracle-call reduction (see notes) |
| Section 2.1–2.2 (HGP / Tillich–Zémor) | `hgpCSS`, `hgpCSS_logicalDim`, `hgpCSS_minDistance_self_symm` | Faithful |
| Theorem 3.1 (`thm:main-formal-noisy`, L472) | `thm_main_formal_noisy_params`, `thm_main_formal_noisy_noiseless_decodeX`, `not_exact_noisySyndromeDecode_noisyHPrime`, `not_exact_noisySyndromeDecode_hgpNoisy` | Parameters & noiseless decoding proved; exact noisy recovery refuted (see notes) |
| Claim 3.2 (`parity check-matrix-conversion`, L508) | `claim_3_2_parityCheckMatrix_conversion` | Faithful |
| Claim 3.3 (`Claim: syndrome_decoding`, L524) | `claim_3_3_syndrome_conversion`, `claim_3_3_isUnit_pivotSubmatrix` | Faithful |
| Corollary 3.4 (`cor:expander`, L566) | `expander_code_hammingNorm_gt`, `expanderNoisyFlipDecode_correct`, `cor_expander_repaired`, `cor_expander_length_ne_four_mul_sq`, `cor_expander_linear_qubit_error_impossible` | Repaired with counterexamples (see notes) |
| Claim 4.1 (`clm:distance-lem`, L580) | `claim_4_1_distance_lem`, `sharpness_nonNoisyHPrime_half_rate_logicalDim_zero` | Faithful |
| Theorem 4.2 (`thm:main-formal-nonnoisy`, L586) | `thm_main_formal_nonnoisy_params`, `thm_main_formal_nonnoisy_decodeX`, `thm_main_formal_nonnoisy_decodeZ` | Faithful |
| Corollary 4.3 (`cor:RS`, L688) | `exists_sysParityCheck_reedSolomonCode`, `cor_RS`, `cor_RS_asymptotic`, `witness_cor_RS_GF8` | Faithful |
| Theorem 4.4 (`thm:frs-syndrome`, L701) & Section 5 (L719) | `prod_X_sub_pow_eq_X_pow_sub_one`, `frsBlock_eq_zero_iff_dvd_idftPoly`, `X_pow_sub_one_dvd_frsBlockLocatorPoly_mul_idftPoly`, `cyclic_conv_eq_zero_of_dvd_X_pow_sub_one`, `frsBlockLocatorPoly_satisfies_toeplitz`, `dftSyndromeDecode_correct`, `thm_frs_syndrome_repaired`, `frs_even_distance_not_uniquely_decodable`, `frs_toeplitz_system_not_unique` | Repaired with counterexamples (see notes) |
| Corollary 4.5 (`cor:FRS`, L709) | `cor_FRS`, `witness_cor_FRS_GF16` | Faithful |

## Formalization Notes

1. **Theorem 3.1 (`thm:main-formal-noisy`, `main.tex:472–555`, `arXiv:2510.07602v1`)**:
   - The parameter claim `[[8n², 2k², 2d]]` (`Papers.arxiv_2510_07602.thm_main_formal_noisy_params`)
     and noiseless quantum syndrome decoding of `HGP(H', H')` modulo `zStabilizer` for
     `wt(x) + wt(y) ≤ t` (`Papers.arxiv_2510_07602.thm_main_formal_noisy_noiseless_decodeX`)
     hold unconditionally.
   - However, exact noisy-syndrome recovery from `s_obs = hgpHX H' H' *ᵥ (x, y) + ê` (described
     in `main.tex:550–554` as recovering `Y, E` in the first pass and `X, Ê` in the second pass)
     cannot hold for any nontrivial characteristic-`2` code `C ≠ ⊥` and any systematic parity-check
     matrix `[I | P]` of the duplicated code `C^{(2)}` at any error budget `t ≥ 3`. Because each
     information coordinate of `C^{(2)}` shares its value with a twin coordinate in the parity
     block, the corresponding row `i₀` of `P` has weight `1`, yielding a weight-`1` non-codeword
     vector `v₀` with `wt(H' v₀) = 2` (`Papers.arxiv_2510_07602.exists_weight_one_image_weight_two_noisyHPrime`).
     This refutes both 1D exact noisy-syndrome recovery
     (`Papers.arxiv_2510_07602.not_exact_noisySyndromeDecode_noisyHPrime`) and 2D quantum
     noisy-syndrome recovery even modulo `zStabilizer`
     (`Papers.arxiv_2510_07602.not_exact_noisySyndromeDecode_hgpNoisy`), with a concrete
     `[7, 4, 3]₂` Hamming witness in `Papers.arxiv_2510_07602.witness_noisyHGP_hamming743`.

2. **Corollary 3.4 (`cor:expander`, `main.tex:566–572`, `arXiv:2510.07602v1`)**:
   - The printed physical block length `[4n², 2k², 2d]` omits the factor of `2` from the two qubit
     blocks of `HGP(H', H')` for the `2n × 2n` matrix `H'`; the exact physical length is `8n²`
     for every `n ≥ 1` (`Papers.arxiv_2510_07602.cor_expander_length_ne_four_mul_sq`).
   - Reading `|E| ≤ γ(1 - 2δ)|V|` with `V` as the `8n²`-qubit vertex set exceeds the quantum
     minimum distance `2d` whenever `2d ≤ γ(1 - 2δ)·8n²`, in which case a zero-syndrome nontrivial
     logical operator lies inside the error ball
     (`Papers.arxiv_2510_07602.cor_expander_linear_qubit_error_impossible`).
   - Interpreting `V` as the `n`-vertex left set `L` of the expander graph `G`, we prove the full
     Sipser–Spielman noisy-syndrome flip decoder over an arbitrary field `F`
     (`Papers.arxiv_2510_07602.expanderNoisyFlipDecode_correct`, residual bound
     `wt(x - x̂) ≤ (2 / ((1 - 4δ) d_ℓ)) wt(e)`) and the repaired HGP instantiation
     `Papers.arxiv_2510_07602.cor_expander_repaired` (exact parameters `[[8n², 2k², 2d]]` with
     `K < d` and noiseless quantum decoding modulo stabilizers for `wt(x) + wt(y) ≤ t < (1 - 2δ) K`),
     witnessed concretely on the Fano plane (`Papers.arxiv_2510_07602.witness_fano_expander_decode`).

3. **Theorem 4.4 (`thm:frs-syndrome`, `main.tex:701–705`) and Section 5 (`main.tex:784–810`, `arXiv:2510.07602v1`)**:
   - The literal radius `d ≤ ⌊(n - ⌊(k - 1)/s⌋) / 2⌋` is off by one whenever the folded minimum
     distance `D = n - ⌊(k - 1)/s⌋` is even: over `GaloisField 2 4` with `s = 3, n = 5, k = 4`
     (`D = 4`, `⌊D / 2⌋ = 2`), two distinct weight-`2` block errors have identical syndromes
     (`Papers.arxiv_2510_07602.frs_even_distance_not_uniquely_decodable`).
   - Moreover, for `s ≥ 2`, even strictly below the unique decoding radius (`s = 3, n = 5, k = 1`,
     `d = 1 < 2`), an error block with fewer than `s` nonzero field entries has unfolded weight
     `w < s d`, making the `s d`-column Toeplitz system (Equation (2)) rank-deficient
     with multiple distinct solutions (`Papers.arxiv_2510_07602.frs_toeplitz_system_not_unique`).
   - Replacing the bound by the sharp unique decoding radius `d ≤ ⌊(n - ⌊(k - 1)/s⌋ - 1) / 2⌋`
     (which ensures `2 s d ≤ s n - k`) and recovering the minimal-degree error-locator polynomial
     via Berlekamp–Massey on the scaled DFT syndromes followed by Chien search and Forney's formula
     yields the unconditional repaired syndrome decoder `Papers.arxiv_2510_07602.thm_frs_syndrome_repaired`,
     and suffices for all downstream HGP instantiations in Corollary 4.5 (`Papers.arxiv_2510_07602.cor_FRS`).

4. **Asymptotic RAM Runtime Bounds (`Θ(N)`, `N^{1+o(1)}`, linear-time)**:
   - Asymptotic RAM runtime bounds stated in Theorems 1.1, 1.2, 3.1, 4.2, and 4.4 are not
     formalized in a computational cost model; instead, they are reflected structurally via explicit
     oracle-call reductions (for instance, `2n` calls each to the classical decoders `D_C` and
     `D_{C^⊥}` in Theorem 4.2) and explicit constructive decoding algorithms.
