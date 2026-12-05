# Finding the Smallest Possible Exact Aggregation of a Markov Chain

Formalization in Lean 4 of Patrick Sonnentag, *"Finding the Smallest Possible Exact Aggregation
of a Markov Chain"* (`arXiv:2507.11157v1`).

## Formalization Notes

The notes below record mathematical discrepancies identified in the compiled LaTeX source
(`main.tex`, Patrick Sonnentag, *"Finding the Smallest Possible
Exact Aggregation of a Markov Chain"*, `arXiv:2507.11157v1`), together with compiling Lean 4
counterexamples and amended theorems.

### 1. Thin QR Unitarity Condition (Definition 4.1.6, Proposition 4.1.7)

- **Source location**: `main.tex`, Section 4.1.3, Definition 4.1.6
  (lines 1177–1180) and Proposition 4.1.7 (lines 1181–1183, proof line 1232).
- **Note**: For a rectangular matrix $\mathbf{M} \in \mathbb{C}^{n \times m}$ with
  $n \geq m$ and full column rank, the paper requires $\mathbf{Q} \in \mathbb{C}^{n \times m}$
  to satisfy $\mathbf{Q}\mathbf{Q}^{\mathsf{H}} = \mathbf{I}_n$ (and asserts in the proof of
  Proposition 4.1.7 that Gram–Schmidt yields $\mathbf{Q}\mathbf{Q}^{\mathsf{H}} = \mathbf{I}_n$).
  Whenever $n > m$, the matrix $\mathbf{Q}\mathbf{Q}^{\mathsf{H}} \in \mathbb{C}^{n \times n}$ has
  rank at most $m < n$, so $\mathbf{Q}\mathbf{Q}^{\mathsf{H}} = \mathbf{I}_n$ cannot hold for any
  $\mathbf{Q} \in \mathbb{C}^{n \times m}$. The orthonormal-columns condition for thin QR
  factorization is $\mathbf{Q}^{\mathsf{H}}\mathbf{Q} = \mathbf{I}_m$ (reducing to two-sided
  unitarity only in the square case $n = m$).
- **Compiling Lean counterexample**:
  `Papers.arxiv_2507_11157.erratum_qr_row_unitary_impossible` (`QRDecompSchur.lean`) proves
  that `Q * Qᴴ ≠ 1` for every `Q : Matrix (Fin 2) (Fin 1) ℂ` and exhibits the full-column-rank
  matrix `M = ![![1], ![0]]` (`M.rank = 1`), showing no `(Q, R)` satisfies `Q * Qᴴ = 1`,
  `R.IsUpperTriangular`, and `M = Q * R`.
- **Amended formalization**: `IsThinQRDecomp`, `IsPosThinQRDecomp`,
  `exists_unique_thin_qr_of_full_col_rank`, and `IsThinQRDecomp.r_eq_conjTranspose_mul`
  (`QRDecompSchur.lean`) formalize thin QR decomposition with `Q.IsUnitaryCols` (`Qᴴ * Q = 1`).

### 2. Schur Conjugation Orientation vs. QR Algorithm Limit (Definition 4.1.8, Algorithm 4.1)

- **Source location**: `main.tex`, Section 4.1.3, Definition 4.1.8
  (lines 1235–1243, specifically line 1240), Algorithm 4.1 (lines 1247–1263),
  Theorem 4.1.9 (lines 1264–1266), and the eigenvector recovery equations on
  lines 1278–1286.
- **Note**: Definition 4.1.8 defines a Schur decomposition of $\mathbf{M}$ by the
  equation $\mathbf{T} = \mathbf{U}\mathbf{M}\mathbf{U}^{\mathsf{H}}$ (with $\mathbf{T}$ upper
  triangular and $\mathbf{U}$ unitary, so $\mathbf{T} v = \lambda v$ maps to
  $\mathbf{M}(\mathbf{U}^{\mathsf{H}} v) = \lambda(\mathbf{U}^{\mathsf{H}} v)$). However,
  Algorithm 4.1 updates $\mathbf{M}_{k-1} = \mathbf{Q}_k \mathbf{R}_k$,
  $\mathbf{M}_k = \mathbf{R}_k \mathbf{Q}_k = \mathbf{Q}_k^{\mathsf{H}} \mathbf{M}_{k-1}
  \mathbf{Q}_k$, and $\mathbf{U}_k = \mathbf{U}_{k-1} \mathbf{Q}_k$, yielding the invariant
  $\mathbf{M}_k = \mathbf{U}_k^{\mathsf{H}} \mathbf{M} \mathbf{U}_k$. Thus the algorithm's limit
  satisfies $\mathbf{T} = \mathbf{U}^{\mathsf{H}} \mathbf{M} \mathbf{U}$, which is the reverse
  conjugation orientation relative to Definition 4.1.8 (under this convention, eigenvectors of
  $\mathbf{T}$ lift via $v \mapsto \mathbf{U} v$ rather than $\mathbf{U}^{\mathsf{H}} v$).
- **Compiling Lean counterexamples**:
  - `Papers.arxiv_2507_11157.erratum_schur_conjugation_order` (`QRDecompSchur.lean`) exhibits
    $\mathbf{M} = \begin{pmatrix} 4 & 0 \\ 3 & 1 \end{pmatrix}$ and unitary
    $\mathbf{U} = \frac{1}{\sqrt{2}} \begin{pmatrix} 1 & -1 \\ 1 & 1 \end{pmatrix}$ where
    `Uᴴ * M * U` is upper triangular while `¬ (U * M * Uᴴ).IsUpperTriangular`.
  - `Papers.arxiv_2507_11157.erratum_qr_alg_schur_orientation` (`QRAlgorithmConvergence.lean`)
    proves on the same matrix $\mathbf{M}$ (with distinct positive eigenvalues $\{4, 1\}$) that
    every canonical positive-diagonal QR sequence converges to `(T, U)` satisfying
    `IsSchurDecomp M U T` (`T = Uᴴ * M * U`) while `¬ IsSchurDecompPaper M U T`
    (`T ≠ U * M * Uᴴ`).
- **Amended formalization**: `QRDecompSchur.lean` provides both orientations (`IsSchurDecomp`,
  `eigvec_of_schur` aligned with Algorithm 4.1, and `IsSchurDecompPaper`, `eigvec_of_schur_paper`
  aligned with Definition 4.1.8).

### 3. Hypotheses for Unshifted QR Algorithm Convergence (Theorem 4.1.9, Algorithm 4.1)

- **Source location**: `main.tex`, Section 4.1.3, Theorem 4.1.9 (lines 1264–1266,
  referring to Algorithm 4.1).
- **Note**: Theorem 4.1.9 states that if $\mathbf{M} \in \mathbb{C}^{n \times n}$ has $n$
  distinct eigenvalues, then the outputs $\mathbf{T} = \mathbf{M}_\infty$ and
  $\mathbf{U} = \mathbf{U}_\infty$ of Algorithm 4.1 form a Schur decomposition of
  $\mathbf{M}$. Distinct eigenvalues alone do not imply convergence:
  1. Distinct eigenvalues may have equal absolute values, causing off-diagonal entries not to decay.
  2. Even when eigenvalues are nonzero with strictly distinct moduli and the eigenvector matrix
     inverse admits a pivot-free LU factorization, negative or complex eigenvalues cause diagonal
     phase oscillations in $\mathbf{U}_k$ and the strictly upper-triangular entries of $\mathbf{M}_k$
     unless diagonal phases are normalized or eigenvalues are positive real (and without a canonical
     QR factor choice such as positive diagonal $\mathbf{R}_k(i, i) > 0$, arbitrary unitary phases
     prevent convergence even when eigenvalues are positive).
- **Compiling Lean counterexamples**:
  - `Papers.arxiv_2507_11157.erratum_qr_equal_modulus_no_convergence`
    (`QRAlgorithmConvergence.lean`): for $\mathbf{M} = \begin{pmatrix} 0 & 1 \\ 1 & 0 \end{pmatrix}$
    (`M.charpoly.roots = {1, -1}`, two distinct eigenvalues of equal modulus `1`), every QR
    algorithm sequence satisfies `‖Mseq k 1 0‖ = 1` for all `k`, so `Mseq` cannot converge to any
    upper-triangular matrix.
  - `Papers.arxiv_2507_11157.erratum_qr_distinct_moduli_oscillates`
    (`QRAlgorithmConvergence.lean`): for $\mathbf{M} = \begin{pmatrix} -2 & 1 \\ 0 & 1 \end{pmatrix}$
    (`M.charpoly.roots = {-2, 1}`, strictly separated nonzero moduli `2 > 1 > 0` and
    upper-triangular $\mathbf{X}^{-1}$), every canonical positive-diagonal QR sequence has
    `Mseq k 0 1 = (-1)^k` and `Useq k 0 0 = (-1)^k`, so neither `Mseq` nor `Useq` converges.
- **Amended formalization**: `Papers.arxiv_2507_11157.qr_algorithm_convergence_repaired`
  (`QRAlgorithmConvergence.lean`) assumes diagonalizability $\mathbf{M} = \mathbf{X}\,\mathrm{diag}(\lambda)\,\mathbf{X}^{-1}$,
  strict eigenvalue modulus ordering $\lvert\lambda_0\rvert > \cdots > \lvert\lambda_{n-1}\rvert > 0$,
  pivot-free LU factorization $\mathbf{X}^{-1} = \mathbf{L}\mathbf{U}_L$, and canonical
  positive-diagonal QR iterates (`IsPosQRAlgSequence`). Under these hypotheses, strictly
  lower-triangular entries converge to `0`, diagonal entries converge to `λ`, explicit unitary
  diagonal phase matrices `D k` yield global convergence `D k * Mseq k * (D k)ᴴ → T_X` and
  `Useq k * (D k)ᴴ → Q_X` with `IsSchurDecomp M Q_X T_X`, and positive real eigenvalues (`∀ i, 0 < λ i`)
  imply direct convergence of `(Mseq k, Useq k)` to `(D₀ᴴ * T_X * D₀, Q_X * D₀)`.

## Source & Attribution

- **Title**: *Finding the Smallest Possible Exact Aggregation of a Markov Chain*
- **Author(s)**: Patrick Sonnentag
- **Copyright**: Copyright © 2025 Patrick Sonnentag (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2507.11157v1 (`arXiv:2507.11157v1`); arXiv math.PR (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and `README.md` form an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

- **Compiled source coverage**: All definitions, algorithms, lemmas, propositions, theorems, corollaries, and conjectures in the compiled manuscript `main.tex` (lines 1–2038, covering Chapters 1–4, Sections 2.1–2.3, 3.1–3.2, 4.1.1–4.1.4, and 4.2, including Figure 2.1 and Table 4.1) are formalized in Lean 4 inside `namespace Papers.arxiv_2507_11157`.
- **Previously open normalization conjectures proved**: In Section 4.1.1, Conjectures 4.1.3, 4.1.4, and 4.1.5 are proved unconditionally in `Normalization.lean`.
- **Empirical benchmark plots**: Numerical experiment plots in Sections 4.2–4.3 comparing timing and error curves on large CTMC models (RSVP, cluster, Lotka–Volterra, and gene expression benchmarks in Figures 4.1–4.9 and Table 4.2) are empirical measurements; the mathematical CTMC uniformization reduction in Section 4.2 is formalized in `MarkovAggregation.lean`.
- **Statement discrepancies**: Three statement discrepancies in Section 4.1.3 (concerning thin QR unitarity in Definition 4.1.6 / Proposition 4.1.7, Schur conjugation orientation in Definition 4.1.8 / Algorithm 4.1, and distinct-eigenvalue hypotheses for QR convergence in Theorem 4.1.9) are documented with compiling Lean counterexamples and amended theorems in `## Formalization Notes`.

## Module Overview

| Lean Module | Source Sections & Content | Main Declarations |
|:--- |:--- |:--- |
| [Papers/arxiv-2507.11157.lean](Papers/arxiv_2507_11157/) | Paper entry umbrella | Re-exports all six formalized submodules |
| [MarkovAggregation.lean](Papers/arxiv_2507_11157/MarkovAggregation.lean) | §2.1 DTMCs, aggregations, exactness; §2.2 norms & transient error bounds; §4.2 CTMC uniformization; Figure 2.1 | `prop_ksteptransdistr_of_isMarkovChain`, `MarkovAggregation`, `IsDynExact`, `IsExact`, `exact_aggr_implies_k_exact`, `k_exact_aggr_almost_implies_exact`, `prop_inf_norm_is_norm`, `prop_one_norm_inequ`, `prop_bounds_support`, `prop_specific_error_bound`, `prop_general_error_bound`, `uniformized_ctmc_isStochasticMatrix`, `exampleChainFour` |
| [GramSchmidtArnoldi.lean](Papers/arxiv_2507_11157/GramSchmidtArnoldi.lean) | §2.3 CGS, MGS, Krylov subspaces, row Arnoldi; §4.1.2 floating-point error analysis; §4.1.4 Table 4.1 complexity | `prop_closed_form_cgs`, `prop_cgs_orthonorm_basis`, `prop_cgs_equiv_mgs`, `cor_mgs_orthonorm_basis`, `rowKrylovSubspace`, `prop_arnoldi_output_orthonorm_krylov`, `cor_arnoldi_iter_line11_span`, `prop_arnoldi_iter_l9_invariant`, `prop_arnoldi_k_n1_terminate_9`, `lem_arnoldi_relation`, `cor_arnoldi_iteration_zero_case`, `cgs_inner_error_eq`, `mgs_error_isolated`, `mgs_error_isolated_witness`, `arnoldiQRFlops_le` |
| [ArnoldiAggregation.lean](Papers/arxiv_2507_11157/ArnoldiAggregation.lean) | §3.1 `k`-exact & Arnoldi aggregations, minimality; §3.2 NCD chains & bound tightness | `IsKExact`, `arnoldiAggregation`, `prop_arnoldi_aggr_pik_form`, `prop_formula_arnoldi_aggr_error_basic`, `lem_arnoldi_aggr_k0_exact`, `lem_arnoldi_aggr_k0_geq_n_exact`, `lem_k0_arnoldi_aggr_is_minimal`, `lem_k0_geq_n_arnoldi_aggr_is_minimal`, `thrm_arnoldi_aggr_is_smallest_k_1_exact`, `thrm_arnoldi_aggr_is_smallest_exact`, `IsNCDMatrix`, `prop_ncd_bound_counterex`, `exampleChainFour_smallest_exact_witness` |
| [Normalization.lean](Papers/arxiv_2507_11157/Normalization.lean) | §4.1.1 $L^1$ normalization Propositions 4.1.1–4.1.2 & Conjectures 4.1.3–4.1.5 | `NormHelps`, `normalization_helps_of_l1Norm_ge_two`, `normalization_helps_of_nonpos_of_l1Norm_ge_one`, `normalization_helps_of_neg_l1Sum_ge_one`, `normalization_helps_of_exists_le_neg_one`, `normalization_helps_of_exists_ge_nine_eighths`, `normalization_helps_of_card_sub_one_sum_le_neg_one`, `normalization_one_third_witness`, `normalization_nine_eighths_sharpness` |
| [QRDecompSchur.lean](Papers/arxiv_2507_11157/QRDecompSchur.lean) | §4.1.3 thin QR, Schur decomposition, eigenvector recovery, unshifted QR invariants | `IsThinQRDecomp`, `IsPosThinQRDecomp`, `exists_unique_thin_qr_of_full_col_rank`, `IsSchurDecomp`, `exists_schur_decomp`, `eigvec_of_schur`, `IsQRAlgSequence`, `IsPosQRAlgSequence`, `exists_posQRAlgSequence`, `IsPosQRAlgSequence.unique`, `erratum_qr_row_unitary_impossible`, `erratum_schur_conjugation_order` |
| [QRAlgorithmConvergence.lean](Papers/arxiv_2507_11157/QRAlgorithmConvergence.lean) | §4.1.3 unshifted QR convergence Theorem 4.1.9, counterexamples, and repaired convergence | `erratum_qr_equal_modulus_no_convergence`, `erratum_qr_distinct_moduli_oscillates`, `qr_algorithm_convergence_repaired`, `erratum_qr_alg_schur_orientation` |
