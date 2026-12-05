# Pseudorandom Bits for Non-Commutative Programs (`arXiv:2506.01832`)

Lean 4 formalization of *Pseudorandom bits for non-commutative programs* by Chin Ho Lee and
Emanuele Viola (`arXiv:2506.01832`), proved unconditionally under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s and zero megatheorem axioms.

## Source & Attribution

- **Title**: *Pseudorandom bits for non-commutative programs*
- **Author(s)**: Chin Ho Lee, Emanuele Viola
- **Copyright**: Copyright © 2025 Chin Ho Lee, Emanuele Viola (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2506.01832 (`arXiv:2506.01832`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Module Map

All declarations live in `namespace Papers.arxiv_2506_01832` and are exported via the umbrella
module `Papers/arxiv_2506_01832.lean`.

| Paper Label (`group-programs.tex`) | Lean Declaration(s) | Module |
| :--- | :--- | :--- |
| `def:PRG`, `def:block-prod-with-spill` (lines 86, 148) | `GroupProgram`, `BlockProduct`, `FoolsFn`, `FoolsBlockProducts`, `IsMixing`, `IsDedekindGroup`, `IsHamiltonianGroup` | `Defs.lean` |
| `def:mixing`, `lem:dedekind-mixing` (lines 243, 258, 1193) | `isMixing_iff_isDedekindGroup`, `isDedekindGroup_hamiltonian_product`, `isMixing_dedekind_two_group` | `DedekindMixing.lean` |
| `fact:operator-norm-bounds-frobenius`, `eq:sum-d-square`, `claim:closeness`, `claim:avg-norm`, `claim:irreps-mixing` (lines 486–562) | `frobeniusNormSq_le_card_mul_opNorm_sq`, `sum_irrep_dim_sq_eq_card`, `parseval_group`, `claim_closeness`, `opNorm_one_add_unitary_div_two_le_repaired`, `claim_irreps_mixing` | `RepTheory.lean` |
| `claim:almost-indept-w-marginals`, `lem:k-wise-tail`, `claim:bias-conditioning` (lines 838, 930, 1106) | `claim_almost_indept_w_marginals`, `lem_k_wise_tail`, `claim_bias_conditioning` | `SmallBiasTools.lean` |
| `lem:FK`, `lem:sbpnfp` (lines 445, 744) | `lpv_fourier_l1_bound`, `lem_FK`, `lem_sbpnfp`, `lem_sbpnfp_with_spill`, `lem_sbpnfp_small_p` | `FourierGrowthFK.lean`, `ForbesKelleyCore.lean`, `ForbesKelley.lean`, `WidthReductionSbpnfp.lean` |
| `lem:viola-d`, `cor:N_p-fool-polynomial` (lines 411, 429) | `lem_viola_d`, `cor_Np_fool_polynomial` | `SmallBiasModP.lean`, `ViolaPoly.lean` |
| `lem:p-group-word-polynomial` (line 344) | `lem_p_group_word_polynomial_general`, `lem_p_group_word_polynomial` | `PGroupsPoly.lean` |
| `thm:fooling-mixing-groups` (line 306) | `thm_fooling_mixing_groups` | `MixingGroupsCore.lean`, `MixingGroups.lean` |
| `thm:fooling-p-groups`, `cor:prg-p-groups` (lines 230, 1132) | `thm_fooling_p_groups`, `cor_prg_p_groups` | `PGroupsHash.lean`, `PGroupsSpill.lean`, `PGroups.lean` |
| `claim:gkm-prg`, `lem:gkm-prg` (lines 1147, 1153) | `gkm_parseval_reduction_int`, `gkm_prg_of_linear_form_prg`, `claim_gkm_prg` | `GKMPrg.lean` |
| `claim:long-prod-small-bias`, `claim:restrict`, `claim:bounded-bias` (lines 871, 911, 998) | `claim_restrict`, `claim_bounded_bias`, `claim_long_prod_small_bias`, `claim_long_prod_small_bias_eps` | `WidthReductionCore.lean` |
| `lem:reduce-short-prod`, `claim:reduce-input-length`, `claim:reduce-junta-size` (lines 775, 1052, 1056) | `claim_reduce_junta_size`, `claim_reduce_input_length`, `lem_reduce_short_prod`, `lem_reduce_short_prod_spillDep` | `WidthReductionShort.lean` |
| `lem:1bit-product`, `thm:width-reduction` (lines 887, 785) | `lem_1bit_product`, `thm_width_reduction` | `WidthReductionLongHelpers.lean`, `WidthReductionSpill.lean`, `WidthReductionLong.lean` |
| `thm:one-iter` (line 671) | `thm_one_iter_rep`, `thm_one_iter` | `WidthReductionIter.lean` |
| `thm:reduction` (line 264) | `BlockProduct.exists_groupBlocksClean`, `iter_grow_width_rep`, `thm_reduction`, `thm_reduction_no_spill` | `WidthReductionGroup.lean`, `WidthReduction.lean` |
| `cor:intro` (line 283) | `cor_intro_dedekind_2group`, `cor_intro_comm_unconditional`, `cor_intro_comm_of_gkm` | `WidthReductionCorollaries.lean` |

### Intended-Domain Non-Vacuity Witnesses

- `witness_cor_intro_dedekind_Q8` (`WidthReductionCorollaries.lean`): instantiates
  `cor_intro_dedekind_2group` on the non-commutative Hamiltonian 2-group
  `QuaternionGroup 2 × (Fin 0 → Multiplicative (ZMod 2)) ≅ Q₈`.
- `witness_cor_intro_comm_Z6` (`WidthReductionCorollaries.lean`): instantiates
  `cor_intro_comm_unconditional` on the non-prime-power commutative group
  `Multiplicative (ZMod 6)`.
- `isPGroup_quaternionGroup_two`, `not_comm_quaternionGroup_two`,
  `isPGroup_dihedralGroup_two_pow`, `not_comm_dihedralGroup_four`, `isPGroup_unitriangular3`,
  `not_comm_unitriangular3` (`Defs.lean`), and `not_isDedekindGroup_dihedralGroup_three`
  (`DedekindMixing.lean`): verify non-commutative intended-domain instances (`Q₈`, `D₈`,
  Heisenberg groups `UT₃(𝔽_p)`) and sharpness against non-Dedekind groups (`D₃ ≅ S₃`).

## Upstream Libraries Reused

- **Mathlib**: finite groups, `IsPGroup`, `QuaternionGroup`, `DihedralGroup`, `ZMod`, `PMF`,
  unitary matrices, multivariate polynomials (`MvPolynomial`), and real/complex analysis.
- **TauCeti**: `TauCeti.RepresentationTheory.Compact.{PeterWeyl,DegreeSum,Finite}`,
  `TauCeti.RepresentationTheory.Continuous.OrthogonalDecomposition`, and
  `TauCeti.Analysis.Matrix.{L2OpNorm,Frobenius}`.
- **Cslib**: `Cslib.Foundations.Data.BitString`, `Cslib.Probability.PMF`, and
  `Cslib.Probability.StatisticalDistance`.
- **CslibFrontier**: `CslibFrontier.Computability.BranchingProgram.MonoidProgram`,
  `CslibFrontier.Probability.SmallBias`, `CslibFrontier.Probability.SmallBias.{Powering,AlmostIndependent}`,
  `CslibFrontier.Probability.KWiseIndependent`,
  `CslibFrontier.Foundations.FieldTheory.Finite.Subfield`, and
  `CslibFrontier.Crypto.Primitives.PRG.Nisan.Bits`.

## Formalization Notes

During formalization of `arXiv:2506.01832` (`group-programs.tex`), several minor literal
formulations in the source preprint required slight refinements to hold at full generality. In
each case, we include a compiling witness theorem under standard Lean axioms showing why the
literal wording fails and prove the repaired statement used throughout the downstream proofs:

1. **Eigenvalue condition in `def:mixing` (`group-programs.tex:243`)**: The literal wording
   requires that for every nontrivial irreducible representation `ρ` and every non-identity
   `g ≠ 1`, the matrix `ρ(g)` has no eigenvalue `1`. On the commutative Dedekind group
   `G = ℤ₂ × ℤ₂`, the nontrivial 1-dimensional unitary irrep `ρ(a, b) = (-1)^a` satisfies
   `ρ(0, 1) = 1` for the non-identity element `(0, 1) ≠ 1`, as witnessed by
   `Papers.arxiv_2506_01832.counterexample_literal_mixing_def` (`DedekindMixing.lean`).
   Restricting to elements with `ρ(g) ≠ I` (i.e., `g ∉ ker ρ`, matching the intended spectral
   mixing condition) recovers the full characterization `lem:dedekind-mixing`
   (`isMixing_iff_isDedekindGroup`).
2. **Dedekind vs. Hamiltonian classification (`group-programs.tex:254`)**: The informal prose in
   Section 1.1 characterizes Dedekind groups as having the form `Q₈ × ℤ₂^t × D` (the
   non-abelian Hamiltonian groups), omitting abelian Dedekind groups. Our compiling witness
   `Papers.arxiv_2506_01832.counterexample_literal_dedekind_def` (`DedekindMixing.lean`)
   notes that `Multiplicative (ZMod 2)` is Dedekind and mixing yet cannot be isomorphic to
   `Q₈ × ℤ₂^t × D` because `|Q₈| = 8` divides every such product. We formalize `IsDedekindGroup`
   as `∀ H : Subgroup G, H.Normal` and `IsHamiltonianGroup` as non-abelian Dedekind.
3. **Frobenius norm vs. sum of eigenvalues (`fact:operator-norm-bounds-frobenius`,
   `group-programs.tex:486`)**: The proof remark relates `‖A‖_F²` to the sum of eigenvalues of
   `A` rather than `A^* A` (squared singular values). For non-Hermitian matrices such as
   `[[0, 1], [0, 0]]`, all eigenvalues are `0` while `‖A‖_F² = 1`, as witnessed by
   `Papers.arxiv_2506_01832.counterexample_frobenius_ne_sum_eigenvalues` (`RepTheory.lean`).
   The inequality `‖A‖_F² ≤ d · ‖A‖₂²` itself holds unconditionally and is proved via
   `TauCeti.Analysis.Matrix.L2OpNorm` in `frobeniusNormSq_le_card_mul_opNorm_sq`.
4. **Exponent in `claim:avg-norm` (`group-programs.tex:552`)**: For a unitary matrix `M` with
   `‖M - I‖ ≥ θ`, the literal bound `‖(I + M)/2‖ ≤ 1 - θ/4` fails for every `θ ∈ (0, π]` on the
   `1 × 1` rotation `M = [[e^{iθ}]]`, since `|(1 + e^{iθ})/2| = cos(θ/2) = 1 - Θ(θ²) > 1 - θ/4`
   for small `θ` (witnessed by `Papers.arxiv_2506_01832.counterexample_claim_avg_norm`,
   `RepTheory.lean`). We prove the sharp quadratic bound `‖(I + M)/2‖ ≤ 1 - θ² / 16`
   (`opNorm_one_add_unitary_div_two_le_repaired`) and propagate it through
   `claim_irreps_mixing` and `thm_fooling_mixing_groups` with no loss in asymptotic seed length.
5. **Exponent in `lem:k-wise-tail` (`group-programs.tex:930`)**: The literal bound
   `Pr[|X - μ| ≥ μ/2] ≤ (O(t/μ))^t + (O(ℓ/μ))^t γ` has exponent `t` rather than `t/2` on the
   first term, which fails even for exact pairwise independence (`t = 2`, `γ = 0`): for every
   constant `C`, non-zero parities over `𝔽₂^m` have tail `≥ 1 / (2μ + 1) > (2C/μ)²` for large
   `m`, as witnessed by `Papers.arxiv_2506_01832.counterexample_literal_k_wise_tail`
   (`SmallBiasTools.lean`). We prove the true `t/2`-exponent moment tail bound in
   `lem_k_wise_tail` and use it throughout `WidthReductionLong`.
6. **`θ²` vs. `θ⁻²` in `claim:long-prod-small-bias` (`group-programs.tex:871`)**: The printed
   length threshold `ℓ ≥ 2^(2w + 2) θ² log(1/ε)` has `θ²` in place of `θ⁻²`; for `θ = 1/64`,
   `w = 1`, `ε = 1/4`, and `ℓ = 1`, the literal inequality `1 ≥ 16 (1/64)² log 4` holds while
   `x ↦ if x 0 then exp(2πi/64) else 1` has operator norm `> 1/4` (witnessed by
   `Papers.arxiv_2506_01832.counterexample_literal_long_prod_small_bias`,
   `WidthReductionCore.lean`). Replacing `θ²` with the intended `θ⁻²` yields
   `claim_long_prod_small_bias` and `claim_long_prod_small_bias_eps` with full downstream
   compatibility.
7. **Seed-length dependence on `n` in `claim:gkm-prg` (`group-programs.tex:1147`)**: Any PRG
   `P : {0, 1}^s → {0, 1}^n` that `ε`-fools width-`1` group products with `ε < 1/2` must have
   `2^(2^s) ≥ n` (otherwise two coordinates collide identically on the entire range of `P`, so
   their `ZMod 2` XOR is constant `0` and has statistical distance `1/2 > ε` from uniform), as
   witnessed by `Papers.arxiv_2506_01832.counterexample_literal_gkm_prg` (`GKMPrg.lean`).
   Thus the seed length requires the standard `O(log log n)` term from the `k`-wise independent
   hashing step (`lem:gkm-prg` / Gopalan–Kane–Meka), which is included explicitly in
   `claim_gkm_prg` and `cor_intro_comm_unconditional` (while `cor_intro_comm_of_gkm` and
   `gkm_prg_of_linear_form_prg` also provide the exact conditional lift from any linear-form PRG).
8. **Interleaved spill dependencies in block grouping (`WidthReductionGroup.lean`)**: When
   grouping consecutive blocks in `thm:reduction` (`group-programs.tex:264`) for a general
   non-commutative mixing group `G` with nonzero spill, `spillAfter` factors interleaved between
   blocks do not commute past intermediate `blockFn` factors unless tracked explicitly. We track
   the number of blocks with nontrivial spill dependence via `BlockProduct.spillDepCount` and
   construct clean merged groups in `BlockProduct.exists_groupBlocksClean`, proving both the
   general `thm_reduction` (with arbitrary spill `q` and spill-dependency budget) and the
   zero-spill `thm_reduction_no_spill` used in `cor_intro_dedekind_2group`,
   `cor_intro_comm_unconditional`, and `cor_intro_comm_of_gkm`.
