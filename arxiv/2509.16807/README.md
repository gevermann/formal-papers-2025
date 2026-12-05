# Isometric Copies of $\ell_\infty^n$ in $\ell_\infty^N$ (`arXiv:2509.16807`)

## Formalization Notes

The notes below record two minor statement discrepancies observed when formalizing Beata Deręgowska, Simon Foucart, and Barbara Lewandowska, *"When is a subspace of $\ell_\infty^N$ isometrically isomorphic to $\ell_\infty^n$?"* (`arXiv:2509.16807`, compiled source `Codim_v3.tex`).

### 1. Missing nondegeneracy condition $\Delta^k_\ell \ne 0$ in the $m = 2$ criterion (`Codim_v3.tex`, lines 345--353)

- **Source statement**: In the *Prelude* (`Codim_v3.tex`, lines 345--353), given linearly independent $f, g \in V^\perp$ and $\Delta^k = f_k g - g_k f$ for $k = 1, \dots, N$, the text states that $V \cong \ell_\infty^{N-2}$ if and only if there exist indices $k \ne \ell$ such that
  $$\max\{\|\Delta^k\|_1, \|\Delta^\ell\|_1\} \le 2|\Delta^k_\ell|.$$
- **Note**: Without requiring $\Delta^k_\ell \ne 0$ (equivalently $\det(F_{\{k, \ell\}}) \ne 0$, which ensures $\{k, \ell\}$ cuts out an invertible $2 \times 2$ row submatrix for $h(\{k, \ell\})^k = \Delta^\ell / \Delta^\ell_k$), the backward implication does not hold: if $f_k = g_k = f_\ell = g_\ell = 0$, then $\Delta^k = \Delta^\ell = 0$, so $\max\{\|\Delta^k\|_1, \|\Delta^\ell\|_1\} = 0 \le 2|\Delta^k_\ell|$ holds trivially regardless of whether $V \cong \ell_\infty^{N-2}$.
- **Counterexample**: [`counterexample_deltaVec_missing_nondegeneracy`](Papers/arxiv_2509_16807/Witnesses.lean) constructs the $4$-dimensional subspace $V = \{f, g\}^\perp \subseteq \ell_\infty^6$ cut out by the linearly independent vectors $f = (0, 0, 1, 1, 1, 1)$ (`errataDeltaVec₁`) and $g = (0, 0, 0, 1, 3, 7)$ (`errataDeltaVec₂`). The pair $(k, \ell) = (0, 1)$ satisfies $k \ne \ell$ and $\max\{\|\Delta^0\|_1, \|\Delta^1\|_1\} \le 2|\Delta^0_1|$ (with both sides equal to $0$), yet every pair $(k, \ell)$ having $\Delta^k_\ell \ne 0$ fails the inequality, so $V \not\cong \ell_\infty^4$, $d(V, \ell_\infty^4) > 1$, and $\lambda(V) > 1$.
- **Amended formalization**: [`twoColMatrix_isometricallyIsomorphic_linfty_iff`](Papers/arxiv_2509_16807/LowCodimension.lean), [`isometricallyIsomorphic_linfty_fin_two_iff`](Papers/arxiv_2509_16807/LowCodimension.lean), and [`deltaVec_condition_basis_independent`](Papers/arxiv_2509_16807/LowCodimension.lean) include the explicit hypothesis `deltaVec f g k l ≠ 0`.

### 2. Ambient vs. relative row index in the Laplace expansion sign (`Codim_v3.tex`, line 455)

- **Source statement**: In *The main result* (`Codim_v3.tex`, line 455), for $S \subseteq \{1, \dots, N\}$ of cardinality $m$ with $\det(F_S) \ne 0$ and $k \in S$, the Laplace expansion of $h(S)^k_i$ along the row indexed by $k$ is written as
  $$h(S)^k_i = \frac{1}{\det(F_S)} \sum_{j=1}^m (-1)^{k+j} f^j_i \det(F_{S \setminus \{k\}}^{[1:m] \setminus \{j\}}).$$
  (The same expression appears inside $|\cdot|$ on line 536 in the proof of `\label{Lem1}`, where the overall sign does not affect the absolute value.)
- **Note**: In the $m \times m$ row-submatrix $F_S$, Laplace expansion along the row corresponding to $k \in S$ uses $(-1)^{r(k)+j}$, where $r(k) \in \{1, \dots, m\}$ is the sorted position of $k$ within $S$, rather than the ambient row index $k \in \{1, \dots, N\}$. Whenever $k$ and $r(k)$ have opposite parity, $(-1)^{k+j}$ produces the negative of $h(S)^k_i$.
- **Counterexample**: [`counterexample_laplace_ambient_index_sign`](Papers/arxiv_2509_16807/Witnesses.lean) takes $N = 3$, $m = 2$, $F = [e_0, e_2]$ (`errataLaplaceMatrix`), and $S = \{0, 2\}$ (`errataLaplaceSet`), where $F_S = I_2$ has $\det(F_S) = 1 \ne 0$ and $h(S)^2_2 = 1$, while the ambient-index Laplace formula evaluates to $-1 \ne 1$ in both $0$-based indexing (`(-1)^(2 + j)`) and $1$-based indexing (`(-1)^((2 + 1) + (j + 1))`).
- **Amended formalization**: [`intrinsicBasisVec_eq_laplace_sum`](Papers/arxiv_2509_16807/IntrinsicBasis.lean) replaces the ambient index $k$ in the sign exponent with `rowIndexPos S hS k hk`.

## Source & Attribution

- **Title**: *When is a subspace of $\ell_\infty^N$ isometrically isomorphic to $\ell_\infty^n$?*
- **Author(s)**: Beata Deregowska, Simon Foucart, Barbara Lewandowska
- **Copyright**: Copyright © 2025 Beata Deregowska, Simon Foucart, Barbara Lewandowska (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2509.16807 (`arXiv:2509.16807`); arXiv math.FA (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Formalization Scope

This directory formalizes the compiled LaTeX preprint `Codim_v3.tex` (`arXiv:2509.16807`; no `arxiv_metadata.json` is included in the source bundle, and `SOURCE_LICENSE.txt` records the preprint metadata above) in Lean 4 (`v4.36.0`, `module` system) inside `namespace Papers.arxiv_2509_16807`.

- **Axioms and completeness**: Every definition, lemma, and theorem from the compiled preprint is formalized without `sorry` and proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero custom axioms or external axiomatic pillars.
- **Discrepancies noted**: Two minor statement discrepancies in `Codim_v3.tex` are recorded in `## Formalization Notes`, illustrated by compiling Lean counterexamples in `Papers.arxiv_2509_16807.Witnesses`, and formalized in amended form in the main modules.

## Module & Section Map

- [`Papers/arxiv_2509_16807.lean`](Papers/arxiv_2509_16807/): public umbrella module `Papers.arxiv_2509_16807` re-exporting all paper modules.
- [`IntrinsicBasis.lean`](Papers/arxiv_2509_16807/IntrinsicBasis.lean) (*Prelude* / *Notation* / intrinsic basis setup):
  - Ambient space $\ell_\infty^N$ (`PiLp ∞ (fun _ : Fin N ↦ ℝ)`), finite $\ell_1/\ell_\infty$ norms (`l1Norm`, `linfNorm`), orthogonal complements (`orthoComplement`), matrix zero-set subspaces (`subspaceOfCols`), and codimension duality (`finrank_orthoComplement_add_finrank`, `finrank_subspaceOfCols_add_eq`, `exists_basisMatrix_of_finrank_add_eq`).
  - Row and complementary-row submatrices (`rowSubmatrix`, `complRowSubmatrix`, `principalSubmatrix`), positional index map (`rowIndexPos`), and intrinsic basis `(h(S)^k, k ∈ S)` (`intrinsicBasisVec`, `intrinsicBasisMatrix`), together with `H(S) = F F_S⁻¹` (`intrinsicBasisMatrix_eq_mul_inv`), `F = H(S) F_S` (`eq_intrinsicBasisMatrix_mul_rowSubmatrix`), basis independence (`intrinsicBasisVec_basis_independent`), position-indexed Laplace expansion (`intrinsicBasisVec_eq_laplace_sum`), Kronecker-delta identities (`intrinsicBasisVec_apply_mem_eq_ite`), linear independence (`linearIndependent_intrinsicBasisVec`), expansion `f = ∑ k ∈ S, f_k h(S)^k` (`eq_sum_intrinsicBasisVec`), and `maxIntrinsicL1Norm_sub_one_eq_maxRowL1Norm`.
- [`MainResults.lean`](Papers/arxiv_2509_16807/MainResults.lean) (*Banach–Mazur distances and projection constants*, *The main result*):
  - Operator-matrix norm correspondence (`projMatrix`, `piLpCLM_projMatrix`, `norm_projMatrix_eq`) and the Hahn–Banach bound $\lambda(V) \le d(V, \ell_\infty^n)$ (`projectionConstant_le_banachMazurDist`).
  - `\label{Lem1}` (`banachMazurDist_le_max_intrinsicL1Norm`): $d(V, \ell_\infty^n) \le \max\{1, \max_{k \in S} \|h(S)^k\|_1 - 1\}$ whenever $\det(F_S) \ne 0$.
  - `\label{Lem2}` (`proj_factorization_exists_det_ne_zero`, `maxIntrinsicL1Norm_sub_one_le_of_proj`, `maxIntrinsicL1Norm_sub_one_le_of_minimal_proj`): Cauchy–Binet selection of $S$ with $\det(F_S) \ne 0$ and $\det(I - P_S^S) \ne 0$, yielding $\max_{k \in S} \|h(S)^k\|_1 - 1 \le 1 + (\lambda(V) - 1)\|(I - P_S^S)^{-1}\|$.
  - `\label{Thm??}` (`isometricallyIsomorphic_linfty_iff_of_cols`, `isometricallyIsomorphic_linfty_tfae_of_cols`, `isometricallyIsomorphic_linfty_tfae`, `projectionConstant_eq_one_iff_banachMazurDist_eq_one`): four-way equivalence of $\|h(S)^k\|_1 \le 2$ for all $k \in S$, $V \cong \ell_\infty^n$, $d(V, \ell_\infty^n) = 1$, and $\lambda(V) = 1$.
- [`LowCodimension.lean`](Papers/arxiv_2509_16807/LowCodimension.lean) (*Prelude* specializations $m = 1, 2$ and line 458):
  - $m = 1$ Blatter–Cheney hyperplane characterization (`subspaceOfCols_colMatrix_isometricallyIsomorphic_linfty_iff`, `hyperplane_isometricallyIsomorphic_linfty_iff`).
  - $m = 2$ intrinsic vectors `deltaVec`, basis-change scaling (`deltaVec_linear_comb_eq_det_mul`), $h(S)^k = \Delta^\ell / \Delta^\ell_k$ (`intrinsicBasisVec_twoColMatrix_eq_deltaVec_div`), repaired $\Delta^k_\ell$ criterion with $\Delta^k_\ell \ne 0$ (`twoColMatrix_isometricallyIsomorphic_linfty_iff`, `isometricallyIsomorphic_linfty_fin_two_iff`, `deltaVec_condition_basis_independent`), and direct proof of the unconditional Baronti–Papini characterization (`isometricallyIsomorphic_linfty_fin_two_baronti_papini`).
- [`Witnesses.lean`](Papers/arxiv_2509_16807/Witnesses.lean):
  - Concrete nontrivial intended-domain witnesses (`witness_hyperplane_pos`, `witness_hyperplane_neg`, `witness_codimTwo_pos`) and compiling counterexamples (`counterexample_deltaVec_missing_nondegeneracy`, `counterexample_laplace_ambient_index_sign`).
