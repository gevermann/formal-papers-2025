# A Novel Exact Approach to Polynomial Optimization (`arXiv:2507.02120`)

Lean 4 (`v4.36.0`) formalization of Dimitris Bertsimas, Dick den Hertog, and Thodoris Koukouvinos, *"A novel exact approach to polynomial optimization"*, `arXiv:2507.02120` (`RPT_paper1.tex`), proved entirely under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

The following discrepancies in Dimitris Bertsimas, Dick den Hertog, and Thodoris Koukouvinos, *"A novel exact approach to polynomial optimization"*, `arXiv:2507.02120` (`RPT_paper1.tex`), were identified during formalization and verified with counterexamples in [`ErrataCounterexamples.lean`](Papers/arxiv_2507_02120/ErrataCounterexamples.lean).

### 1. Proof of Theorem 3.1 (Section 3.1, lines 397 and 406)

- **Compiled claim / proof step**:
  1. On line 406, the displayed verification identity writes $\sum_{i=1}^n p_2^i(\boldsymbol{x})$ without the multiplier $x_i$ appearing in the theorem statement on line 388 ($\sum_{i=1}^n x_i p_2^i(\boldsymbol{x})$).
  2. On line 397, $q_2^{ij}(\boldsymbol{x}) = \alpha \|\boldsymbol{x}\|^2$ is specified only for $i \ne j$, omitting the diagonal entries $i = j$ appearing in the unrestricted double sum $\sum_{i,j=1}^n x_i (1 - x_j) q_2^{ij}(\boldsymbol{x})$ on line 387.
- **Counterexamples**:
  - `Papers.arxiv_2507_02120.erratum_degree4_missing_factor_x_i` (`ErrataCounterexamples.lean`): for $n = 1$, $p_4(\boldsymbol{x}) = -x_0^2$ ($\alpha = 1$), evaluating the line-406 expression at $\boldsymbol{x} = (1/2) \in [0, 1]^1$ yields $-7/8 \ne -1/4 = p_4(1/2)$.
  - `Papers.arxiv_2507_02120.erratum_degree4_missing_diagonal_two` (`ErrataCounterexamples.lean`): even after restoring $x_i$ in $\sum_{i=1}^n x_i p_2^i(\boldsymbol{x})$, setting $q_2^{ij}(\boldsymbol{x}) = \alpha \|\boldsymbol{x}\|^2$ for all $i, j \in [n]$ leaves an uncancelled $-\alpha \|\boldsymbol{x}\|^2 \sum_{i=1}^n x_i(1 - x_i)$ term and yields $-5/16 \ne -1/4 = p_4(1/2)$ at $\boldsymbol{x} = (1/2) \in [0, 1]^1$.
- **Formalization**: Set $q_2^{ii}(\boldsymbol{x}) = 2\alpha \|\boldsymbol{x}\|^2$ on the diagonal $i = j$ and $q_2^{ij}(\boldsymbol{x}) = \alpha \|\boldsymbol{x}\|^2$ for $i \ne j$, and retain the multiplier $x_i$ in $\sum_{i=1}^n x_i p_2^i(\boldsymbol{x})$ (`Papers.arxiv_2507_02120.exists_slc_decomp_degree4` in [`DegreeFour.lean`](Papers/arxiv_2507_02120/DegreeFour.lean)).

### 2. Equation (10) & Theorem 4.1 (Section 4.1, lines 534–545)

- **Compiled claim**: Equation (10) defines $f_{\mathcal{I},\mathcal{J}}(\boldsymbol{x}) = \prod_{i \in \mathcal{I}} x_i \prod_{j \in \mathcal{J}} (1 - x_j)$ where $\mathcal{I}, \mathcal{J}$ are disjoint **subsets** of $\{1, \dots, n\}$ with $|\mathcal{I} \cup \mathcal{J}| \le d - 2$, and Theorem 4.1 states that every polynomial $p_d(\boldsymbol{x})$ of degree $d$ equals $\sum f_{\mathcal{I},\mathcal{J}}(\boldsymbol{x}) q_{\mathcal{I},\mathcal{J}}(\boldsymbol{x})$ for convex quadratics $q_{\mathcal{I},\mathcal{J}}$.
- **Counterexample**: `Papers.arxiv_2507_02120.erratum_arbitrary_degree_subset_basis_fails` (`ErrataCounterexamples.lean`). Because a subset $\mathcal{I} \subseteq [n]$ contains each index at most once, every coordinate $x_k$ has degree at most $1$ in $f_{\mathcal{I},\mathcal{J}}(\boldsymbol{x})$ and at most $2$ in $q_{\mathcal{I},\mathcal{J}}(\boldsymbol{x})$, so every term $f_{\mathcal{I},\mathcal{J}}(\boldsymbol{x}) q_{\mathcal{I},\mathcal{J}}(\boldsymbol{x})$ has degree at most $3$ in each coordinate. For $n \ge 1$ and $d = 4$, no choice of quadratics $q_{\mathcal{I},\mathcal{J}}$ represents $p_4(\boldsymbol{x}) = x_0^4$ on $[0, 1]^n$.
- **Formalization**: Index $f_{\mathcal{I},\mathcal{J}}(\boldsymbol{x})$ over multisets $\mathcal{I}, \mathcal{J} \in \mathrm{Multiset}(\mathrm{Fin}\, n)$ with $|\mathcal{I}| + |\mathcal{J}| \le d - 2$ (allowing repeated variable indices in $\prod_{i \in \mathcal{I}} x_i \prod_{j \in \mathcal{J}} (1 - x_j)$), under which the decomposition holds for every polynomial of degree $d \ge 3$ (`3 ≤ d`, needed because `d = 2` gives `d - 2 = 0` and cannot represent `-x_0^2`; `Papers.arxiv_2507_02120.exists_slc_decomp_arbitrary_degree` in [`ArbitraryDegree.lean`](Papers/arxiv_2507_02120/ArbitraryDegree.lean)).

### 3. Theorem B.1 (Appendix B, lines 780–786)

- **Compiled claim**: Theorem B.1 states that every polynomial $p_d(\boldsymbol{x})$ of degree $d$ can be written as $\sum_{i=1}^n x_i p_{d-1}^i(\boldsymbol{x}) + \sum_{i=1}^n (1 - x_i) q_{d-1}^i(\boldsymbol{x})$ where $p_{d-1}^i(\boldsymbol{x}), q_{d-1}^i(\boldsymbol{x})$ are convex polynomials of degree $d - 1$, omitting the domain restriction $\boldsymbol{x} \in [0, 1]^n$ used in the proof on line 793.
- **Counterexample**: `Papers.arxiv_2507_02120.erratum_first_type_global_convexity_fails` (`ErrataCounterexamples.lean`). Any univariate cubic polynomial convex on all of $\mathbb{R}$ must have vanishing cubic coefficient, so $x_0 p_1(x_0) + (1 - x_0) q_1(x_0)$ has degree at most $3$ on $\mathbb{R}$ and cannot represent $p_4(\boldsymbol{x}) = x_0^4$ globally on $\mathbb{R}^1$.
- **Formalization**: Require $p_{d-1}^i, q_{d-1}^i$ to be convex on $[0, 1]^n$ (matching the proof on line 793) and add explicit preconditions `1 ≤ n` and `3 ≤ d`, under which the decomposition holds for every polynomial of degree $d \ge 3$ in $n \ge 1$ variables (`Papers.arxiv_2507_02120.exists_first_type_slc_decomp_arbitrary_degree` in [`ArbitraryDegree.lean`](Papers/arxiv_2507_02120/ArbitraryDegree.lean)).

## Source & Attribution

- **Title**: *A novel exact approach to polynomial optimization*
- **Author(s)**: Dimitris Bertsimas, Dick den Hertog, Thodoris Koukouvinos
- **Copyright**: Copyright © 2025 Dimitris Bertsimas, Dick den Hertog, Thodoris Koukouvinos (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2507.02120v2 (`arXiv:2507.02120v2`); arXiv math.OC (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview

The paper introduces Sum-of-Linear-Times-Convex (SLC) decompositions for multivariate polynomials of arbitrary degree on $[0, 1]^n$ and combines them with the Reformulation-Perspectification Technique (RPT) to obtain exact semidefinite programming (SDP) reformulations for polynomial optimization problems over conic-representable feasible sets:

1. **Degree-3 polynomials (Section 2)**: Every degree-3 polynomial decomposes as $\sum_{i=1}^n x_i p_2^i(\boldsymbol{x}) + \sum_{i=1}^n (1 - x_i) q_2^i(\boldsymbol{x}) + \beta_2(\boldsymbol{x})$ with convex quadratics $p_2^i, q_2^i, \beta_2$ (and without $\beta_2$ when $n \ge 1$). Optimizing over valid SLC decompositions via RPT perspectives and strong conic duality reformulates the minimax bound as a single SDP, and adding extra valid linear inequalities $d - \boldsymbol{c}^T \boldsymbol{x} \ge 0$ does not strengthen the bound.
2. **Degree-4 polynomials (Section 3)**: Every degree-4 polynomial decomposes using quadratic linear multipliers $x_i x_j$, $x_i(1 - x_j)$, $(1 - x_i)(1 - x_j)$, $x_i$, $(1 - x_i)$, and $1$ times convex quadratics, yielding an exact SDP reformulation via second-order RPT lifted variables $(\boldsymbol{x}, \boldsymbol{U}, \boldsymbol{V})$.
3. **Arbitrary degree $d$ (Section 4 & Appendix B)**: Every degree-$d$ polynomial admits both a second-type SLC decomposition with multiset products $f_{\mathcal{I},\mathcal{J}}(\boldsymbol{x}) = \prod_{i \in \mathcal{I}} x_i \prod_{j \in \mathcal{J}} (1 - x_j)$ ($|\mathcal{I}| + |\mathcal{J}| \le d - 2$) times convex quadratics and a first-type SLC decomposition $\sum_{i=1}^n x_i p_{d-1}^i(\boldsymbol{x}) + \sum_{i=1}^n (1 - x_i) q_{d-1}^i(\boldsymbol{x})$ with polynomials $p_{d-1}^i, q_{d-1}^i$ of degree $\le d - 1$ convex on $[0, 1]^n$.
4. **Gershgorin diagonal-dominance SDP reformulation (Appendix A)**: Restricting convexity in the degree-3 decomposition to diagonal dominance yields a linear-programming / second-order-cone-representable RPT reformulation.

## Module Map (`namespace Papers.arxiv_2507_02120`)

- [`Papers/arxiv-2507.02120.lean`](Papers/arxiv_2507_02120/): Umbrella module re-exporting all formalization leaves.
- [`Papers/arxiv-2507.02120/Defs.lean`](Papers/arxiv_2507_02120/Defs.lean): Quadratic forms (`quadEval`, `quadNormSq`), Gershgorin diagonal-dominance shifts (`rowDiagMargin`, `gershgorinShift`, `posSemidef_add_smul_one_of_gershgorinShift_le`), $2 \times 2$ arrow-block Schur complement equivalences (`arrowBlock`, `posSemidef_arrowBlock_iff`, `arrowBlock_posSemidef_iff_forall_trace_nonneg`), and conic minimax duality helpers (`conic_max_sSup_eq_dual_sInf`).
- [`Papers/arxiv-2507.02120/DegreeThree.lean`](Papers/arxiv_2507_02120/DegreeThree.lean): Generic degree-3 polynomial evaluation (`poly3Eval`, `poly3Eval_mvPoly_eq_eval`), Theorem 2.1 (`exists_slc_decomp_degree3`, `exists_slc_decomp_mvPoly_degree3`), Remark 1 (`exists_slc_decomp_degree3_without_beta`), Example 1 (`example_bivariate_degree3`), Theorem 2.2 (`inner_max_eq_sdp_dual_degree3`, `reformulation_degree3`), and Theorem 2.3 (`extra_linear_ineq_class_equiv_degree3`).
- [`Papers/arxiv-2507.02120/DegreeFour.lean`](Papers/arxiv_2507_02120/DegreeFour.lean): Generic degree-4 polynomial evaluation (`poly4Eval`, `poly4Eval_of_mvPolynomial`), Theorem 3.1 (`exists_slc_decomp_degree4`, `exists_slc_decomp_mvPolynomial_degree4`), and Remark 2 (`exists_slc_decomp_degree4_quadratic_only`).
- [`Papers/arxiv-2507.02120/DegreeFourSDP.lean`](Papers/arxiv_2507_02120/DegreeFourSDP.lean): Degree-4 SLC parameter space (`SlcParams4`, `SlcSpec4`), RPT objective (`rptObj4`), dual SDP feasibility (`IsDualFeasible4`), inner conic strong duality (`inner_max_eq_sdp_dual_degree4`), and Theorem 3.2 (`reformulation_degree4`).
- [`Papers/arxiv-2507.02120/ArbitraryDegree.lean`](Papers/arxiv_2507_02120/ArbitraryDegree.lean): Multiset basis factors (`multisetBasisFactor`, `multisetsCardLE`, `multisetIndexPairsLE`), Theorem 4.1 (`exists_slc_decomp_arbitrary_degree`), and Theorem B.1 (`exists_first_type_slc_decomp_arbitrary_degree`).
- [`Papers/arxiv-2507.02120/GershgorinDegreeThree.lean`](Papers/arxiv_2507_02120/GershgorinDegreeThree.lean): Gershgorin diagonal-dominance constraints (`GershgorinEqData`, `GershgorinCutData`, `GershgorinDualFeasible`) and Theorem A.1 (`gershgorin_reformulation_degree3`).
- [`Papers/arxiv-2507.02120/ErrataCounterexamples.lean`](Papers/arxiv_2507_02120/ErrataCounterexamples.lean): Compiling counterexamples for the three source statement/proof discrepancies (`erratum_degree4_missing_factor_x_i`, `erratum_degree4_missing_diagonal_two`, `erratum_arbitrary_degree_subset_basis_fails`, `erratum_first_type_global_convexity_fails`) and a non-degenerate bivariate ($n = 2$) witness (`nonvacuity_degree3_sdp_n2`).

## Scope & Notes

- **Axioms**: Every theorem and lemma is proved without `sorry` under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`).
- **Source discrepancies & repairs**: Three minor statement/proof discrepancies in `arXiv:2507.02120` (the missing $x_i$ factor and diagonal factor $2$ in the proof of Theorem 3.1, subset vs. multiset indexing in Equation (10) / Theorem 4.1, and $[0, 1]^n$ vs. global convexity in Theorem B.1) are documented with counterexamples and adjusted formulations in `## Formalization Notes`.
- **Numerical benchmarks**: Section 5 (Tables 1–4) reports computational solver timings and empirical bound comparisons (MOSEK/Gurobi) and is outside the mathematical theorem scope.
