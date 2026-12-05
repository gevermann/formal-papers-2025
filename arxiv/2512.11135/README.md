# Network and Compiler Optimizations for Efficient Linear Algebra Kernels in Private Transformer Inference

Lean 4 (`v4.36.0`) formalization of the mathematical definitions, homomorphic linear-algebra
algorithms, algebraic identities, operation/level complexity bounds, and roofline model from
`arXiv:2512.11135`. All formalized theorems are proved unconditionally under standard Lean
axioms (`propext`, `Classical.choice`, `Quot.sound`) in `namespace Papers.arxiv_2512_11135`.

Empirical system benchmarks in the paper (wall-clock latencies under Orion/OpenFHE, CodeParrot
language-model training perplexities in Table 2 and Figure 3, and Intel PIN / hardware CAS
counter measurements in Figure 6) are experimental observations and are not claimed as formal
theorems; the formalization covers the underlying CKKS ring/RNS algebra, homomorphic kernel
algorithms, exact operation/depth counts, FFN merging/FLOP identities, and analytical roofline
characterization.

## Source & Attribution

- **Title**: *Network and Compiler Optimizations for Efficient Linear Algebra Kernels in Private Transformer Inference*
- **Author(s)**: Karthik Garimella, Negar Neda, Austin Ebel, Nandan Kumar Jha, Brandon Reagen
- **Copyright**: Copyright © 2025 Karthik Garimella, Negar Neda, Austin Ebel, Nandan Kumar Jha, Brandon Reagen (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2512.11135 (`arXiv:2512.11135`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Module Structure & Formalized Results

All modules are re-exported by `Papers/arxiv_2512_11135.lean` (`Papers.arxiv_2512_11135`).

| Module | Source section (`main.tex`) | Key formalized declarations |
| :--- | :--- | :--- |
| `CKKS.lean` | §2.1, Table 1 (`L158-204`) | `CKKSPlaintextRing` (`Cslib.Negacyclic`), `ckksRingEquivAdjoinRoot` (`Cslib.Crypto.negacyclicEquiv`), `rnsRingEquiv` (`ZMod.prodEquivPi`), `rnsLimbDropEquiv`, `slotEvalHom`, `canonicalComplexRoots_pow_two_mul`, `scaleDecode_scaleEncode_abs_sub_le`, `ckksDecrypt_encrypt`, `cyclicRot`, `SimdProg`, `ckks_nonvacuity_witness` |
| `MatVecRow.lean` | §3.1, Fig. 1 (`L284-289, 313-321`) | `rotSum_full_eq_sum`, `rowMethodMulVec_eq_mulVec`, `packedRow_block_head_eq_mulVec`, `evalProg_rowMethodProg`, `rotCount_rowMethodProg` (`n log₂ n`), `rotKeys_rowMethodProg_card` (`log₂ n` power-of-two keys), `ptMulCount_rowMethodProg` (`2n`), `multDepth_rowMethodProg` (`2`) |
| `MatVecDiag.lean` | §3.2–3.3, Fig. 1 (`L284-289, 323-333`) | `haleviShoupMulVec_eq_mulVec`, `haleviShoup_example_four`, `evalProg_haleviShoupProg`, `rotCount_haleviShoupProg` (`n - 1`), `multDepth_haleviShoupProg` (`1`), `bsgsMulVec_eq_mulVec`, `bsgs_example_four`, `evalProg_bsgsProg`, `rotCount_bsgsProg` (`n₁ + n₂ - 2`), `rotKeys_bsgsProg_card`, `multDepth_bsgsProg` (`1`), `bsgs_amgm_lower_bound`, `bsgs_rotCount_lt_haleviShoup`, `bsgs_rotCount_lt_row`, `bsgs_multDepth_lt_row` |
| `FFNPruning.lean` | §2.2.3, §3.4, Listing 1 (`L222-224, 271-281, 335-376`) | `ffn_merge_exact`, `ffn_batch_merge_exact`, `ffn_merge_zero_loss_drift`, `selective_merge_network_exact`, `unmergedFFNFlops_eq_two_mul_alpha_merged`, `gpt2_ffn_merge_eightfold_flop_reduction` (`8×`), `ffn_dominates_selfAttn_iff` (`T < 2d`), `gpt2_ffn_share_at_ctx_256`, `ffn_pruning_depth_reduction` (`9 → 2 → 1`), `ffn_pruning_depth_strict_chain` |
| `MatMul.lean` | §4, Fig. 4 (`L378-413`) | `mul_eq_sum_outerProduct` (`Matrix.vecMulVec`), `outerProduct_sum_p_counterexample`, `alignedCol_apply`, `alignedRow_apply`, `repDouble_col_apply`, `repDouble_row_apply`, `ctMatMulVec_eq_rowMajorEncode`, `literal_flat_sum_col_counterexample`, `literal_flat_sum_row_counterexample`, `extra_iteration_doubling_counterexample`, `evalProg_ctMatMulProg`, `ptMulCount_ctMatMulProg` (`2d`), `ctMulCount_ctMatMulProg` (`d`), `rotCount_ctMatMulProg` (`2d(1 + log₂ d) - 2`), `multDepth_ctMatMulProg` (`2`), `ctMatMul_paper_parameters_witness` |
| `Roofline.lean` | §5, Fig. 6 (`L416-450`) | `RooflineHardware`, `peakComputeGOPS`, `ridgePoint`, `attainablePerf`, `attainablePerf_of_memoryBound`, `attainablePerf_of_computeBound`, `attainablePerf_at_ridgePoint`, `memoryBound_invariant_under_compute_scaling`, `computeBound_benefits_from_compute`, `measuredPerf_le_attainablePerf`, `latency_ge_roofline_bound`, `rnsAdd_arithmeticIntensity`, `openfhe_setup_memory_bound`, `roofline_nonvacuity_witness` |

## Upstream Carriers Reused

- `CslibFrontier.Foundations.Algebra.Negacyclic`: `Cslib.Negacyclic` (`R[X]/(X^N + 1)`), `Cslib.map_negacyclicMul`.
- `CslibFrontier.Crypto.Computational.SIS.Polynomial`: `Cslib.Crypto.negacyclicEquiv` (`Negacyclic R N ≃ₐ[R] AdjoinRoot (X^N + 1)`).
- `Mathlib.Data.ZMod.QuotientRing`, `Mathlib.Data.ZMod.Basic`: `ZMod.prodEquivPi`, `ZMod.chineseRemainder`.
- `Mathlib.Data.Matrix.Mul`: `Matrix.mulVec`, `Matrix.vecMul`, `Matrix.vecMulVec`.
- `Mathlib.Algebra.Order.Round`: `round`, `abs_sub_round`.

## Formalization Notes

Two local statement discrepancies in `arXiv:2512.11135` (`main.tex`)
were identified during formalization, each accompanied by a compiling counterexample and its
repaired statement under standard Lean axioms:

1. **Outer-product summation upper limit (`main.tex:389`, `arXiv:2512.11135`)**: For rectangular
   matrices $A \in \mathbb{R}^{n \times m}$ and $B \in \mathbb{R}^{m \times p}$, the text writes
   $\sum_{i=0}^{p-1} A_i \otimes B_i$, using the output column count $p$ instead of the shared
   inner dimension $m$. When $p < m$, truncating the sum at $p - 1$ misses terms:
   `Papers.arxiv_2512_11135.outerProduct_sum_p_counterexample` exhibits a concrete $1 \times 2$
   and $2 \times 1$ witness where the truncated sum evaluates to $[1] \ne [2] = AB$. Replacing
   the upper bound by $m - 1$ yields the standard identity
   `Papers.arxiv_2512_11135.mul_eq_sum_outerProduct`. The subsequent CKKS algorithm specializes
   to square $d \times d$ matrices ($n = m = p = d$) and is unaffected.
2. **Column/row replication equations in CT-CT matrix multiplication (`main.tex:394, 398-399`,
   `arXiv:2512.11135`)**: The displayed equations write
   $\mathbf{A}_{\text{col}} + \sum_{i=0}^{\log_2 d} \mathbf{A}_{\text{col}}.\text{roll}(2^i)$ and
   $\mathbf{B}_{\text{row}} + \sum_{i=0}^{\log_2 d} \mathbf{B}_{\text{row}}.\text{roll}(d \times 2^i)$
   as non-iterative sums with upper limit $\log_2 d$ (alongside minor typesetting typos "$\log 2d$"
   for $\log_2 d$ at `main.tex:394` and "$0 < jd$" for $0 < j < d$ at `main.tex:404`, and
   "one PT-CT multiplication" per operand vs. "$2 \times d$" overall at `main.tex:405`).
   Evaluated literally at $d = 4$, $n = 16$, the non-iterative flat sum omits offset $3$ (row/col
   index $3$) and overflows into the next block (`Papers.arxiv_2512_11135.literal_flat_sum_col_counterexample`
   and `Papers.arxiv_2512_11135.literal_flat_sum_row_counterexample`), while running iterative
   recursive doubling for $\log_2 d + 1$ steps instead of $\log_2 d$ steps doubles every entry
   (`Papers.arxiv_2512_11135.extra_iteration_doubling_counterexample`). Using iterative
   recursive doubling $v_{t+1} = v_t + v_t.\text{roll}(\text{stride} \cdot 2^t)$ for
   $t = 0, \dots, \log_2 d - 1$ (`Papers.arxiv_2512_11135.repDouble`) yields exact row-major
   matrix multiplication (`Papers.arxiv_2512_11135.ctMatMulVec_eq_rowMajorEncode`,
   `Papers.arxiv_2512_11135.evalProg_ctMatMulProg`) and matches the paper's exact total
   operation counts (`2d` PT-CT multiplications, `d` CT-CT multiplications,
   `2d(1 + log₂ d) - 2` rotations, and multiplicative depth `2` at `main.tex:405-406`).
