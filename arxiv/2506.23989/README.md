# Factorization Norms and an Inverse Theorem for MaxCut (`arXiv:2506.23989`)

Lean 4 formalization of *Factorization norms and an inverse theorem for MaxCut* by Igor Balla,
Lianna Hambardzumyan, and István Tomon (`arXiv:2506.23989`, *Mathematische Annalen*,
DOI: `10.1007/s00208-026-03355-2`).

## Source & Attribution

- **Title**: *Factorization norms and an inverse theorem for MaxCut*
- **Author(s)**: Igor Balla, Lianna Hambardzumyan, István Tomon
- **Copyright**: Copyright © 2026 Igor Balla, Lianna Hambardzumyan, István Tomon (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2506.23989 (`arXiv:2506.23989v2`); DOI: https://doi.org/10.1007/s00208-026-03355-2
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Conditional Hypotheses

- **Explicit conjecture/preprint hypotheses (not kernel axioms):**
  - `Papers.arxiv_2506_23989.HMSTDenseC4Hypothesis` — Lemma 7.4 (`maxnorm.tex:615-617`) cites an
    unpublished preprint of Hunter, Milojević, Sudakov, and Tomon (`[HMST0]`), passed as an explicit
    `Prop` hypothesis to `Papers.arxiv_2506_23989.lemma_dense_C4` (Lemma 7.4),
    `Papers.arxiv_2506_23989.thm_zarankiewicz` (Theorem 1.6), and
    `Papers.arxiv_2506_23989.thm_smallest_eigenval` (Theorem 2.4). All other results in the paper
    (Theorems 1.1, 1.4, 1.5, 1.7, 2.2, 2.5, 3.1, 5.2, and 9.1, Corollaries 1.2 and 1.3, and all
    supporting lemmas) are proved outright under standard Lean axioms (`propext`, `Classical.choice`,
    `Quot.sound`) with no external hypotheses.
  - `Papers.arxiv_2506_23989.RandomizedMonoRectangleConjecture` (Conjecture 2.1, via
    `Cslib.Communication.PublicCoin.ecomplexityFun`) and
    `Papers.arxiv_2506_23989.BlockyDecompositionConjecture` (Conjecture 2.3, via
    `PaperLib.Matrix.IsBlocky`) are recorded as standalone `Prop` definitions and are not assumed by
    any theorem.

## Module Structure

All paper declarations live in `namespace Papers.arxiv_2506_23989` and are re-exported by
`Papers/arxiv_2506_23989.lean`:

| Module | Contents |
| --- | --- |
| `Papers/arxiv_2506_23989/Defs.lean` | Core Boolean-matrix, density, rectangular discrepancy, bipartite-graph, `C₄`-freeness, matrix-degeneracy, approximate `γ₂`-norm, combinatorial/hereditary discrepancy, and CHHS matrix definitions; Theorem 3.1 (`thm_turan`, `caro_wei_clique`), Lemma 3.2 (`lemma_cauchy`), Conjectures 2.1 & 2.3, and `HMSTDenseC4Hypothesis` |
| `Papers/arxiv_2506_23989/Sparsifying.lean` | Section 4 sparsification via Grothendieck's inequality: Lemma 4.1 (`lemma_disc`), Lemma 4.2 (`lemma_half_sized`), Lemma 4.3 (`lemma_disc_decrement`), and Lemma 4.4 (`lemma_sparsifying`) |
| `Papers/arxiv_2506_23989/MonoRectangle.lean` | Section 5 monochromatic submatrices: Lemma 5.1 (`lemma_trace_to_gamma`), Definition 1 (`IsBrilliantRow`, `IsBrilliantCol`), Lemma 5.4 (`lemma_brilliant`), Lemma 5.3 (`lemma_main`, `lemma_main_rect`), Theorem 5.2 (`thm_all_zero`, `thm_all_zero_rect`), and Theorem 1.1 (`thm_mono_rectangle`) |
| `Papers/arxiv_2506_23989/Corollaries.lean` | Corollaries and geometric application of Theorem 1.1: Corollary 1.2 (`cor_trace`, `cor_trace_of_one_le`), Corollary 1.3 (`cor_integer`, `cor_integer_all`), and Theorem 2.5 (`thm_equiangular_lines`) |
| `Papers/arxiv_2506_23989/Construction.lean` | Section 6 tight probabilistic hypergraph construction: Theorem 1.4 (`prop_construction`) |
| `Papers/arxiv_2506_23989/FourCycle.lean` | Section 7.1 `C₄`-free matrices and CHHS point-line matrices: Lemma 7.1 (`lemma_regularize`), Claim 7.3 (`claim_bin_eigenvalues`), Lemma 7.2 (`lemma_c4_free`), Theorem 1.5 (`thm_four_cycle`), and Theorem 2.2 (`thm_chhs_mod`, `thm_chhs_int`) |
| `Papers/arxiv_2506_23989/Zarankiewicz.lean` | Composite-modulus CHHS counterexamples (`not_isFourCycleFree_chhsModMatrix_six`, `not_exists_const_le_gamma2_chhsModMatrix_unrestricted`), Sections 7.2–8 Zarankiewicz problem and smallest eigenvalue: Lemma 7.4 (`lemma_dense_C4`, `not_hmst_dense_c4_avg_degree_one`), Theorem 1.6 (`thm_zarankiewicz`), Lemma 8.1 (`lemma_forbidden_subgraph`), Lemma 8.2 (`lemma_smallest_eigenvalue`), Claim 8.3 (`claim_no_disjoint_empty_sets`), and Theorem 2.4 (`thm_smallest_eigenval`) |
| `Papers/arxiv_2506_23989/MaxCut.lean` | Section 9 inverse theorem for MaxCut: Lemma 9.2 (`lemma_surplus_sum`), Lemma 9.3 (`lemma_surp_n`), Lemma 9.4 (`lemma_surplus_energy`), Theorem 9.1 (`thm_main_maxcut`), Theorem 1.7 (`thm_main_MaxCut`), and unconditional non-vacuity witnesses |

### Shared `PaperLib` and Upstream Foundations

- `PaperLib/LinearAlgebra/Matrix/FactorizationNorm.lean`: matrix factorization norm
  `PaperLib.Matrix.gamma2`, trace norm `PaperLib.Matrix.traceNorm`, singular value decomposition,
  semidefinite block characterization, exact factorization attainment, Schur's PSD diagonal theorem,
  and Hadamard trace-norm bounds.
- `PaperLib/LinearAlgebra/Matrix/FactorizationNormDuality.lean`: exact trace-norm duality for
  `gamma2`, Kronecker multiplicativity, Hadamard submultiplicativity, blocky characterization of
  Boolean matrices with `gamma2 M = 1`, John-ellipsoid `√rank` bound (reusing
  `TauCeti.exists_isMaxVolumeEllipsoid`), submatrix extraction from bounded trace norm, and dual
  norm `PaperLib.Matrix.gamma2Dual`.
- `PaperLib/LinearAlgebra/Matrix/GrothendieckInequality.lean`: cut norm `PaperLib.Matrix.cutNorm`,
  sign-bilinear norm, Krivine's constant `π / (2 log (1 + √2))`, and Grothendieck's inequality via
  Krivine hyperplane rounding (reusing `Cslib.Algorithms.Lean.MaxCut.hyperplaneSide` and its sphere
  integrals from `CslibFrontier.Algorithms.Lean.MaxCut.GoemansWilliamson`).
- `PaperLib/Combinatorics/SimpleGraph/MaxCutSurplus.lean`: graph cuts, `maxCut`, `cutSurplus`,
  `graphEnergy`, Erdős–Gyárfás–Kohayakawa `|V| / 6 ≤ cutSurplus G`, and the Goemans–Williamson
  bound `graphEnergy G / 40 ≤ cutSurplus G`.
- Also reuses `SimpleGraph.degeneracy` (`PaperLib.Combinatorics.SimpleGraph.Degeneracy`),
  `Matrix.IsHermitian.eigenvalues₀_submatrix_le` (`TauCeti.Analysis.Matrix.Eigenvalues.Interlacing`),
  and `Cslib.Communication.PublicCoin.ecomplexityFun`
  (`CslibFrontier.Computability.Communication.Randomized`).

## Formalization Notes

1. **Theorem 2.2 on CHHS matrices (numbered Theorem 2.2 in the compiled PDF, though unlabeled in `maxnorm.tex:231-237`, `arXiv:2506.23989`)**: The modular
   point-line matrix $P_p = P_p(q, p)$ on $[q] \times \{0, \dots, p - 1\}$ is introduced for
   integers $1 \le q \le p - 1$ without explicitly stating that the modulus $p$ is prime (following
   the prime-field notation of Cheung, Hatami, Hosseini, and Shirley). For composite $p$, the ring
   $\mathbb{Z}/p\mathbb{Z}$ has zero divisors, so $P_p(q, p)$ is in general neither four-cycle-free
   (witnessed at $p = 6, q = 5$ by `Papers.arxiv_2506_23989.not_isFourCycleFree_chhsModMatrix_six`)
   nor bounded below by $\Omega(\sqrt{q})$: combining discrete Fourier factorization of $P_\ell(\ell, \ell)$
   ($\gamma_2 \le (\ell - 1)/\sqrt{\ell} + 1/\ell \le \sqrt{\ell} e^{-1/(4\ell)}$) with
   Chinese-remainder Kronecker multiplicativity across squarefree primorial moduli $p = \prod_{\ell \in S} \ell$
   and $q = p - 1$ gives $\gamma_2(P_p(q, p)) / \sqrt{q} \to 0$ via Euler's divergence of
   $\sum_{\ell\text{ prime}} 1/\ell$, verified under standard Lean axioms (`propext`,
   `Classical.choice`, `Quot.sound`) in
   `Papers.arxiv_2506_23989.not_exists_const_le_gamma2_chhsModMatrix_unrestricted`. Adding the
   intended hypothesis `p.Prime` restores both four-cycle-freeness and the full bound
   $\gamma_2(P_p(q, p)) = \Theta(\sqrt{q})$ (`Papers.arxiv_2506_23989.thm_chhs_mod`), while the
   companion integer-matrix bound $\gamma_2(P(q, p)) = \Theta(\min\{\sqrt{q}, p^{1/4}\})$ holds for
   all integers $1 \le q \le p - 1$ without primality (`Papers.arxiv_2506_23989.thm_chhs_int`).
2. **Lemma 7.4 small-degree boundary (`maxnorm.tex:615-617`, `arXiv:2506.23989`)**: For bipartite
   average degree $d < 2$ (for instance $G = K_{1, 1}$ with $d = 1$ and threshold $k = 2$), every
   subgraph on at most $d$ vertices has at most one vertex and hence zero edges, so cannot have at
   least $c d^2 > 0$ edges (verified under standard Lean axioms in
   `Papers.arxiv_2506_23989.not_hmst_dense_c4_avg_degree_one`). Including the lower bound
   `2 ≤ d` in `HMSTDenseC4Hypothesis` and `lemma_dense_C4` captures the non-degenerate regime and
   suffices without modification for Theorem 1.6 (`thm_zarankiewicz`) and Theorem 2.4
   (`thm_smallest_eigenval`).
