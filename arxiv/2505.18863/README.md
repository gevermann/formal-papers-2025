# Stratified Algebra (`arXiv:2505.18863v1`)

Lean 4 formalization under standard Lean axioms of Stanislav Semenov, *Stratified Algebra* (`arXiv:2505.18863v1`).

## Formalization Notes

The notes below record four localized statement discrepancies identified while formalizing Stanislav Semenov, *Stratified Algebra* (`arXiv:2505.18863v1`), together with compiling Lean 4 counterexamples in `Papers/arxiv_2505_18863/` and the corresponding sharp conditions.

### 1. Section 2.3 (and Section 2.7): $v_0$-Axis Overlap, Off-Axis Non-Closure, and Codimension-1 Re-Entry

- **Source location**: `arXiv:2505.18863v1`, Section 2.3 (`main.tex`, lines 434–469) and Section 2.7 (`main.tex`, lines 632–648).
- **Note**:
  1. The strata $V_\alpha \subseteq K^3 \setminus \{(0, 0, 0)\}$ are defined by $v_1 = \alpha v_2$ ($\alpha \in K$) and $v_2 = 0$ ($\alpha = \infty$). Every nonzero vector $(v_0, 0, 0)$ on the $v_0$-axis satisfies both $0 = \alpha \cdot 0$ and $0 = 0$, so $(1, 0, 0) \in V_\alpha$ for every $\alpha \in \mathbb{P}^1(K)$ and the sets $V_\alpha$ are not pairwise disjoint.
  2. Restricting to the off-axis locus $(v_1, v_2) \ne (0, 0)$ yields a genuine partition (`propStratum3OffAxis`), but strata are then no longer closed under multiplication: for $a = (1, 1, 0)$ and $b = (-1, 1, 0)$ in $V_\infty^{\mathrm{off}}$, the product $a * b = (0, 0, 0)$ lands on the $v_0$-axis (and outside $K^3 \setminus \{0\}$).
  3. Even off the $v_0$-axis and for distinct strata $\alpha \ne \beta$, Proposition 2.6 (`main.tex`, lines 446–452) asserts $a * b \notin V_\alpha \cup V_\beta$. However, on the codimension-1 locus where the product coordinates $(a * b)_1, (a * b)_2$ satisfy the proportionality relation of one operand stratum, re-entry occurs: for $a = (-1, 0, 1) \in V_0$ and $b = (2, 1, 0) \in V_\infty$, we obtain $a * b = (-1, 0, 1) \in V_0$.
- **Counterexample and formalization**:
  - `propStratum3_axis_overlap`, `propStratum3_offAxis_not_closed`, and `propStratum3_sa2_counterexample` in `Papers/arxiv_2505_18863/Proportionality3D.lean`.
  - Cross-stratum non-commutativity $a * b \ne b * a$ holds unconditionally for off-axis vectors in distinct strata over fields of characteristic $\ne 2$ (`simpleMul_cross_noncomm`), and $a * b \notin V_\alpha \cup V_\beta$ holds away from the codimension-1 re-entry hyperplanes (`param3_case2_witness`).

### 2. Section 3.1: Hyperplane $v_2 = 0$ Overlap and Uncovered $(0, 1, 0, 1)$ in Dimension 4

- **Source location**: `arXiv:2505.18863v1`, Section 3.1 (`main.tex`, lines 735–750).
- **Note**: Strata in $K^4 \setminus \{0\}$ are defined by the two equations $v_1 = \alpha' v_2$ and $v_2 = \alpha'' v_3$ for $(\alpha', \alpha'') \in \mathbb{P}^1(K) \times \mathbb{P}^1(K)$. When $v_2 = 0$ (corresponding to $\alpha'' = 0$), the first equation $v_1 = \alpha' \cdot 0 = 0$ holds for every $\alpha' \in K$, so $(1, 0, 0, 0)$ and $(0, 0, 0, 1)$ lie in $V_{\alpha', 0}$ for all $\alpha' \in K$; meanwhile, $(0, 1, 0, 1)$ has $v_2 = 0$ and $v_1 = 1 \ne 0$, so it does not satisfy $v_1 = \alpha' v_2$ for any finite $(\alpha', \alpha'') \in K^2$.
- **Counterexample and formalization**:
  - `param4_axis_and_v2_zero_erratum` in `Papers/arxiv_2505_18863/Parametric4D.lean`.
  - Restricting to the open chart $v_2 \ne 0 \land v_3 \ne 0$ yields a genuine partition `propStratum4OpenChart` indexed by $K \times K^\times$.

### 3. Section 3.3.1: Cross-Layer Stratum Re-Entry in Dimension 4

- **Source location**: `arXiv:2505.18863v1`, Section 3.3.1 (`main.tex`, lines 861–866).
- **Note**: Section 3.3.1 states that for $a \in V_{\alpha', \alpha''}$ and $b \in V_{\beta', \beta''}$ with $(\alpha', \alpha'') \ne (\beta', \beta'')$, the product $a * b$ lies outside both operand strata. On the codimension-1 locus where $a * b$ satisfies the proportionality relations of one input stratum, re-entry occurs: for $(A, B, C, D, E, F) = (3, 2, 5, 6, 11, 1)$, $a = (-4, 0, 0, 1) \in V_{0, 0}$, and $b = (0, 2, 3, 1) \in V_{2/3, 3}$ (with $b_2 \ne 0, b_3 \ne 0$), we obtain $a * b = (-6, 0, 0, 3) \in V_{0, 0}$.
- **Counterexample and formalization**:
  - `param4_sa2_counterexample` in `Papers/arxiv_2505_18863/Parametric4D.lean`.
  - Generic cross-layer non-commutativity and stratum exit hold away from the codimension-1 re-entry locus (`param4Mul_commutator`, `param4_bracketing_witness`).

### 4. Section 5.2: Non-Closure of the Listed Base Subset `clust[0]` over $\mathbb{F}_p$

- **Source location**: `arXiv:2505.18863v1`, Section 5.2 (`main.tex`, lines 1031–1048).
- **Note**: Over $\mathbb{F}_p$, the base stratum `clust[0]` is specified as $\{[0, 0, z], [1, 0, z] \mid z \ne 0\} \cup \{[x, 0, z] \mid x \ge 2\}$ of cardinality $p^2 - 2$, excluding both $[0, 0, 0]$ and $[1, 0, 0]$ (whereas the affine shift $v \mapsto v + (1, 0, 0)$ of the $(0, 0, 0)$-punctured linear stratification excludes only $(-1, 0, 0) = (p - 1, 0, 0)$ and has $(p^2 - 1) + p \cdot p(p - 1) = p^3 - 1$ elements). Because $[1, 0, 0]$ is omitted, `clust[0]` is not closed under multiplication: at $p = 5$ with parameters $(16, 8, 5, 3, 7, 11) \equiv (1, 3, 0, 3, 2, 1) \pmod 5$, both $[0, 0, 1]$ and $[3, 0, 1]$ belong to `clust[0]`, yet $[0, 0, 1] \star [3, 0, 1] = [1, 0, 0] \notin \text{clust}[0]$.
- **Counterexample and formalization**:
  - `textualBaseStratumFp_five_not_closed` (alongside `card_textualBaseStratumFp` and `card_nonlinFiniteStratumFp`) in `Papers/arxiv_2505_18863/NonlinearAndFiniteField.lean`.
  - Including $[1, 0, 0]$ in the base plane $v_1 = 0$ (excluding only the multiplicative absorbing element $(-1, 0, 0)$) restores closure and yields the exact partition of $\mathbb{F}_p^3 \setminus \{(-1, 0, 0)\}$ of size $p^3 - 1$.

## Source & Attribution

- **Title**: *Stratified Algebra*
- **Author(s)**: Stanislav Semenov
- **Copyright**: Copyright © 2025 Stanislav Semenov (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2505.18863 (`arXiv:2505.18863v1`); arXiv math.GM (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Overview

This formalization covers all mathematical definitions, algebraic identities, associativity criteria, proportionality-class stratifications, permutation-invariance theorems, non-associativity witnesses, finite-field strata enumerations, and multi-multiplier key-exchange agreement results in `arXiv:2505.18863v1`, proved completely under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

- **General Axiom System & Hierarchies (`Papers/arxiv_2505_18863/Axioms.lean`)**: Formalizes set-partition stratifications (`Stratification`), left-associated iterated products (`leftAssoc`), the Layered Permutation Symmetry operator (`lps`), axioms `(SA1)`–`(SA4)`, the equivalence `(SA3) ↔ LPS = 0` under `(SA2)` (`sa3_iff_lps_eq_zero`), the hierarchy of weak, symmetric, and fully stratified algebras, stratum-stable vs. stratum-breaking operations, and subalgebra consistency witnesses.
- **Matrix-Generated & Tensor Multiplication (`Papers/arxiv_2505_18863/MatrixTensor.lean`)**: Formalizes matrix-generated multiplication (`matrixMul`), structure-tensor multiplication (`tensorMul`), their equivalence (`matrixMul_eq_tensorMul`, `exists_matrixMul_eq_tensorMul`), the cubic associativity criterion (`TensorAssocCond`, `tensorMul_assoc_iff`, `matrixMul_assoc_iff`), and the 3-dimensional associative non-commutative model (`simpleMul`, `simpleMul_assoc`, `simpleMul_noncomm`).
- **3D Proportionality Stratification (`Papers/arxiv_2505_18863/Proportionality3D.lean`)**: Bridges the projective line $\mathbb{P}^1(K) = K \cup \{\infty\}$ (`OnePoint K`) to `Projectivization K (Fin 2 → K)`, defines proportionality classes (`propStratum3`, `propStratum3OffAxis`), proves `(SA1)` and universal $S_m$ permutation invariance `(SA3)` for `simpleMul` (`simpleMul_sa1`, `simpleMul_leftAssoc_perm`), establishes cross-stratum non-commutativity (`simpleMul_cross_noncomm`), and proves failure of `(SA4)` (`simpleMul_not_sa4`).
- **6-Parameter 3D Model (`Papers/arxiv_2505_18863/Parametric3D.lean`)**: Formalizes the 6-parameter matrix family (`Param3`, `param3Matrix`, `param3Mul`), verifies the 16 associativity mismatches for `(16, 8, 5, 3, 7, 11)` (`param3Example_mismatch_card`), proves exact commutator, associator, and LPS formulas (`param3Mul_commutator`, `param3Assoc_zero`, `param3LPS_zero`), and proves all five cross-stratum interaction cases (`param3_case1` through `param3_case5_bracketing_witness`).
- **6-Parameter 4D Model (`Papers/arxiv_2505_18863/Parametric4D.lean`)**: Formalizes the 4-dimensional 6-parameter matrix family (`Param4`, `param4Matrix`, `param4Mul`), open-chart stratification (`propStratum4`, `propStratum4OpenChart`), commutator and intra-stratum associativity (`param4Mul_commutator`, `param4Mul_assoc_on_propStratum4`), vanishing of all four LPS components (`param4LPS_eq_zero`), universal $S_m$ permutation invariance (`param4_leftAssoc_perm`), and bracketing sensitivity (`param4_bracketing_witness`).
- **3D Nonlinear Model & Finite-Field Dynamics (`Papers/arxiv_2505_18863/NonlinearAndFiniteField.lean`)**: Formalizes the mixed bilinear-plus-linear operation (`nonlinMul`), its tensor-plus-linear decomposition (`nonlinMul_eq_tensor_plus_linear`), non-representability as a matrix-generated product (`nonlinMul_not_matrixMul`), the affine-shift magma isomorphism $v \mapsto v + (1, 0, 0)$ to the 3D linear parametric model with $F \mapsto -F$ (`affineShift_nonlinMul`), finite-field strata cardinalities over `ZMod p` (`card_nonlinFiniteStratumFp`, `card_textualBaseStratumFp`, `nonlinFiniteStratumFp_five_three_iff`), and key-exchange agreement $S_{12} = S_{21}$ (`stratified_keyExchange_agreement`, `nonlin_keyExchange_agreement`).

## Source-to-Module Mapping

| Paper Section (`arXiv:2505.18863v1`) | Lean Module | Key Declarations |
|:--- |:--- |:--- |
| Root umbrella | `Papers/arxiv_2505_18863.lean` | Public re-export of all six modules |
| Section 1 (Axioms `(SA1)`–`(SA4)`, hierarchies) | `Papers/arxiv_2505_18863/Axioms.lean` | `Stratification`, `SatisfiesSA1`–`SatisfiesSA4`, `lps`, `sa3_iff_lps_eq_zero` |
| Sections 2.1–2.2 & Appendix A | `Papers/arxiv_2505_18863/MatrixTensor.lean` | `matrixMul`, `tensorMul`, `tensorMul_assoc_iff`, `simpleMul_assoc` |
| Section 2.3 (Proportionality classes) | `Papers/arxiv_2505_18863/Proportionality3D.lean` | `propStratum3`, `simpleMul_sa1`, `simpleMul_leftAssoc_perm`, `simpleMul_not_sa4` |
| Sections 2.4–2.7 & Appendix B | `Papers/arxiv_2505_18863/Parametric3D.lean` | `Param3`, `param3Mul`, `param3Example_mismatch_card`, `param3_case1`–`param3_case5_bracketing_witness` |
| Section 3 (Higher-dimensional 4D case) | `Papers/arxiv_2505_18863/Parametric4D.lean` | `Param4`, `param4Mul`, `param4Mul_assoc_on_propStratum4`, `param4LPS_eq_zero`, `param4_bracketing_witness` |
| Sections 4–5 (Nonlinear & finite fields $\mathbb{F}_p$) | `Papers/arxiv_2505_18863/NonlinearAndFiniteField.lean` | `nonlinMul`, `affineShift_nonlinMul`, `card_nonlinFiniteStratumFp`, `stratified_keyExchange_agreement` |
