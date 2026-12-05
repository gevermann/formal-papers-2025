# EinHops: Einsum Notation for Expressive Homomorphic Operations on RNS-CKKS Tensors

## Source & Attribution

- **Title**: *EinHops: Einsum Notation for Expressive Homomorphic Operations on RNS-CKKS Tensors*
- **Author(s)**: Karthik Garimella, Austin Ebel, Brandon Reagen
- **Copyright**: Copyright © 2025 Karthik Garimella, Austin Ebel, Brandon Reagen (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2507.07972 (`arXiv:2507.07972v1`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview

This package formalizes the algebraic, combinatorial, and algorithmic results of *EinHops: Einsum Notation for Expressive Homomorphic Operations on RNS-CKKS Tensors* (`arXiv:2507.07972v1`) in Lean 4 (`v4.36.0`). All definitions and theorems are proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) inside `namespace Papers.arxiv_2507_07972`.

The formalization establishes end-to-end correctness and exact resource bounds for lowering arbitrary `k`-operand einsum expressions to RNS-CKKS SIMD slot arithmetic (addition, multiplication, and cyclic slot rotations):

1. **RNS-CKKS ring algebra (§2.1)**: negacyclic quotient rings $\mathcal{R}_Q = \mathbb{Z}_Q[X]/(X^N + 1)$, RLWE encryption/decryption cancellation $b + a s = m + e$, homomorphic addition and raw multiplication, canonical complex slot decoding as a surjective SIMD ring homomorphism, and the CRT limb isomorphism $\mathcal{R}_{Q_L} \simeq \prod_{i=0}^L \mathcal{R}_{q_i}$ with level-dropping modulus projection.
2. **Slot-level FHE primitives (§4, §6.1)**: cyclic rotations `rotUp` / `rotDown`, power-of-two rotation key decomposition, Halevi–Shoup diagonal matrix-vector multiplication, Baby-Step Giant-Step (BSGS) equivalence with $O(\sqrt{S})$ homomorphic rotations, slot-alignment/permutation matrices, and logarithmic rotate-and-sum algorithms (`rotSumDown` and `rotSumUp`).
3. **Einsum semantics & 3-step decomposition (§2.2, §3, §4.2)**: explicit `k`-operand einsum specifications, canonical outer-contraction broadcast layout `contractAxes ++ outAxes`, conceptual 3-step equivalence (broadcast → Hadamard product → reduction), contraction-order invariance, zero-padding invariance, and balanced binary tree-based SIMD multiplication with depth $\lceil \log_2 k \rceil$.
4. **Row-major packing & end-to-end EinHops correctness (§4.1–4.4, §6.1)**: constructive row-major flattening/unflattening, outer-dimension expansion as a `nop` versus BSGS alignment for inner-dimension expansion, multi-axis logarithmic rotate-and-sum broadcasting with zero slot leakage, outer-contraction reduction with contiguous prefix placement contrasted against strided inner reductions, final binary masking, end-to-end `einHopsEval` correctness, and exact multiplicative level and rotation count bounds.
5. **Paper benchmarks & non-vacuity witnesses (Listings 1–5, Figures 4–6, Table 1, §6.2.3)**: instantiations for transpose, matrix/row/column sums, matrix-vector product, matrix-matrix multiplication (including Section 4.4's `(4,5) × (5,2)` example), batched matrix multiplication, multi-head self-attention scores (`16384 = 2^14` slots), 3-way Hadamard (depth `2`), chained matrix multiplication (depth `4`), bilinear transform (depth `4`), 5-D tensor contraction (`4096` slots), and inner-expansion sharpness.

## Modules

- `Papers/arxiv_2507_07972.lean` — Top-level umbrella re-exporting all submodules.
- `Papers/arxiv_2507_07972/RnsCkks.lean` — RNS-CKKS negacyclic ring, RLWE encryption/decryption, canonical slot decoding, CRT limb decomposition, and level dropping.
- `Papers/arxiv_2507_07972/SlotOps.lean` — Cyclic rotations, power-of-two rotation keys, Halevi–Shoup, BSGS equivalence and $O(\sqrt{S})$ bounds, slot-alignment matrices, and logarithmic rotate-and-sum.
- `Papers/arxiv_2507_07972/Einsum.lean` — `k`-ary einsum specs, direct semantics, 3-step decomposition, zero-padding invariance, and balanced tree multiplication.
- `Papers/arxiv_2507_07972/Packing.lean` — Row-major packing/unpacking, outer-expansion NOP, BSGS alignment, multi-axis broadcasting, outer reduction, inner-vs-outer contiguity, final masking, end-to-end `einHopsEval` correctness, and depth/rotation bounds.
- `Papers/arxiv_2507_07972/Examples.lean` — Benchmark einsum instantiations, Section 4.4 running example, Table 1 & multi-head attention configurations, and sharpness witnesses.

## Formalized Results

| Source reference (`main.tex`) | Lean declaration(s) in `Papers.arxiv_2507_07972` | Summary |
| :--- | :--- | :--- |
| §2.1 (`main.tex:216, 231–240`) | `CkksRing`, `ckksDecrypt_encrypt`, `ckksDecrypt_add_encrypt`, `ckksDecrypt_ptMul`, `ckksQuadDecrypt_mulRaw_encrypt` | RLWE decryption cancellation `m' = m + e` and homomorphic add/ptMul/mul identities in $\mathcal{R}_Q$ |
| §2.1 (`main.tex:227–228, 240`) | `slotDecodeHom`, `slotDecodeHom_add`, `slotDecodeHom_mul`, `ckksComplexRoots_pow_add_one`, `ckksComplexRoots_injective`, `ckksComplexDecode_surjective` | Canonical complex slot decoding ring homomorphism and surjectivity on `N / 2` slots |
| §2.1 (`main.tex:242–245`) | `rnsZModEquiv`, `rnsPolyRingEquiv`, `rnsDropLevel`, `rnsDropLevel_commutes_rnsPolyRingEquiv`, `rns_ckks_nonvacuity` | CRT limb isomorphism $\mathcal{R}_{Q_L} \simeq \prod_{i=0}^L \mathcal{R}_{q_i}$ and level-dropping compatibility |
| §2.2, §3 (`main.tex:251–405`) | `EinsumSpec`, `broadcastAxes`, `evalEinsum`, `einsum_eq_three_step_decomp`, `evalEinsum_eq_of_broadcast_perm`, `evalEinsum_zeroPad` | General `k`-ary einsum semantics, 3-step conceptual decomposition, contraction-order and zero-padding invariance |
| §4, §6.1 (`main.tex:409, 432, 515–516, 592`) | `rotUpPow2_eq_rotUp`, `rotUpPow2Count_le`, `haleviShoup_eq_mulVec`, `bsgsMatVec_eq_mulVec`, `bsgs_pow2_rotation_bound`, `bsgs_general_rotation_bound`, `bsgsMatVec_slotAlignMatrix`, `bsgsMatVec_permMatrix`, `slotOps_nonvacuity` | Power-of-two rotation keys, Halevi–Shoup & BSGS exactness, $O(\sqrt{S})$ rotation counts, and slot-alignment matrices |
| §4.1 (`main.tex:428–451`) | `outerExpand_eq_nop`, `bsgs_expand_eq_pack_expandPlace`, `alignOperandSlots_eq_pack_expandPlace`, `rotSumDown_eq_sum`, `rotSumDown_broadcast_block`, `broadcastSlots_expandPlace_eq_pack_broadcastTensor`, `broadcastRotCount_eq_log2` | Outer expansion as NOP, BSGS inner alignment, and exact multi-axis logarithmic broadcasting with zero leakage |
| §4.2 (`main.tex:452–454`) | `treeMul_eq_list_prod`, `treeMul_ofFn`, `treeMulDepth_eq_clog` | Balanced tree SIMD multiplication with exact multiplicative depth $\lceil \log_2 k \rceil$ |
| §4.3 (`main.tex:456–470, 495`) | `rotSumUp_eq_sum`, `rotSumUp_reduce_block`, `reduceSlotsAxes_eq_rotSumUp`, `mask_reduceSlots_eq_pack_reduceTensor`, `reduceRotCount_eq_log2`, `outerReduction2D_contiguous`, `innerReduction2D_strided` | Logarithmic outer reduction into contiguous prefix slots, 2-D outer-vs-inner contiguity contrast, and final binary masking |
| §4.4, §6.1 (`main.tex:476, 481–496, 590`) | `einHopsEval`, `einHopsEval_correct`, `einHopsEval_unpack_logical`, `einHopsMultDepth_le`, `einHopsMultDepth_binary`, `einHopsMultDepth_ternary`, `einHopsMultDepth_of_aligned_no_contract` | End-to-end EinHops slot-space correctness and multiplicative level budget (depth `≤ 3` binary, `≤ 4` ternary) |
| Listings 1–5, Fig. 4, Table 1, §6.2.3 (`main.tex:174, 283–349, 399–496, 541–604`) | `evalEinsum_transpose`, `colSum_vs_rowSum_layout`, `evalEinsum_matVec`, `evalEinsum_matMul`, `section4_4_running_example`, `table1_and_mha_configurations`, `inner_expand_requires_permutation` | Concrete operation equivalences, Section 4.4 `(4,5) × (5,2)` example, Table 1 / MHA slot & depth verification, and inner-expansion sharpness |

## Formalization Notes

- **Scope relative to empirical sections**: Section 5 (Python / `Liberate.FHE` / `desilo-fhe` software engineering) and Section 6 (hardware CPU/GPU wall-clock timings, working memory usage, and floating-point $\ell_2$ rounding error measurements of $\approx 10^{-5}$ under CKKS approximate rescaling) report empirical measurements rather than mathematical theorems. All algebraic, ring-theoretic, algorithmic correctness, contiguity, slot-capacity, rotation-count, and multiplicative-level claims from Sections 2–4 and 6.1–6.2 are formalized in full under standard Lean axioms.
- **Distinct per-operand axis labels**: Following every compiled einsum expression in Listings 1–5 and Table 1 of `arXiv:2507.07972`, `EinsumSpec` assumes distinct axis labels within each individual operand (`opAxes_nodup`) and within the output (`outAxes_nodup`), matching the paper's dimension-labeling semantics where each axis label identifies a distinct tensor dimension.
- **Zero-padding and final masking**: For non-empty contraction sets (`contractAxes ≠ []`), `einHopsEval` multiplies by the prefix binary mask `outputMask (shapeProd padDim outAxes)` (`main.tex:476, 495`), which zeros all slots outside the contiguous output block while every padded coordinate inside the output block is already zero by `evalEinsum_zeroPad`. When no dimensions are contracted (`contractAxes = []`, e.g., 3-way Hadamard), `packTensor` already vanishes outside the active output slots, so no final masking multiplication is needed.
