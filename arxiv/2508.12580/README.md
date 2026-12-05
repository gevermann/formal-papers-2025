# Spherical 2-Designs from Finite Group Orbits (`arXiv:2508.12580`)

## Formalization Notes

### 1. Off-Diagonal Blocks in Theorem 2.1 (Section 2.2)

- **Source location:** `main.tex` (`arXiv:2508.12580`), Section 2.2, Theorem 2.1 (lines 144–153).
- **Statement in source:** The source states that in the real basis $\mathcal{B} = \{e_j^{(X)} := e_j \cdot X \mid 1 \le j \le n,\, X \in \mathcal{I}_D\}$, the matrix of the right-multiplication operator $R_\lambda(v) = v \cdot \lambda$ ($\lambda \in D$) consists of $d$ identical diagonal blocks of size $n \times n$, each equal to $\operatorname{Re}(\lambda) \cdot I_n$, and concludes $\operatorname{tr}_{\mathbb{R}}(R_\lambda) = n \cdot \operatorname{Tr}_D(\lambda)$ where $\operatorname{Tr}_D(\lambda) := d \cdot \operatorname{Re}(\lambda)$.
- **Discrepancy:** While the $d$ diagonal $n \times n$ blocks (indexed by $X = Y \in \mathcal{I}_D$) do each equal $\operatorname{Re}(\lambda) \cdot I_n$, the off-diagonal $n \times n$ blocks (indexed by $Y \ne X$) are equal to $\operatorname{Re}(\overline{Y} X \lambda) \cdot I_n$ and need not vanish when $\lambda \notin \mathbb{R}$. Specifically, for $D = \mathbb{C}$, $n = 1$, and $\lambda = \mathbf{i}$, the $(1, 0)$ block of $R_{\mathbf{i}}$ in $\mathcal{B} = \{e_1^{(1)}, e_1^{(\mathbf{i})}\}$ is $\operatorname{Re}(\overline{\mathbf{i}} \cdot 1 \cdot \mathbf{i}) I_1 = I_1 \ne 0$. (Conversely, if $\mathcal{B}$ is grouped by the $n$ $D$-fibers rather than by the $d$ basis elements of $\mathcal{I}_D$, $R_\lambda$ is block-diagonal with $n$ identical $d \times d$ blocks.) In all cases, the trace conclusion $\operatorname{tr}_{\mathbb{R}}(R_\lambda) = n \cdot \operatorname{Tr}_D(\lambda)$ holds without modification.
- **Lean formalization:**
  - Exact $(b, a)$ block formula: `Papers.arxiv_2508_12580.toMatrix_realFiberBasis_rightMulLinear` (`Papers/arxiv_2508_12580/DivisionAlgebra.lean`).
  - Diagonal $n \times n$ blocks equal $\operatorname{Re}(\lambda) I_n$: `Papers.arxiv_2508_12580.toMatrix_realFiberBasis_rightMulLinear_diag` (`Papers/arxiv_2508_12580/DivisionAlgebra.lean`).
  - Compiling counterexample for $D = \mathbb{C}, n = 1, \lambda = \mathbf{i}$: `Papers.arxiv_2508_12580.exists_offDiag_block_rightMulLinear_ne_zero` (`Papers/arxiv_2508_12580/DivisionAlgebra.lean`) and `Papers.arxiv_2508_12580.erratum1_offDiag_block_counterexample` (`Papers/arxiv_2508_12580/Examples.lean`).
  - Fiber-grouped $d \times d$ block-diagonality and trace formula: `Papers.arxiv_2508_12580.toMatrix_fiberGroupedBasis_rightMulLinear_offDiag`, `Papers.arxiv_2508_12580.toMatrix_fiberGroupedBasis_rightMulLinear_diag`, and `Papers.arxiv_2508_12580.trace_rightMulLinear` (`Papers/arxiv_2508_12580/DivisionAlgebra.lean`).

## Source & Attribution

- **Title**: *Spherical 2-Designs from Finite Group Orbits*
- **Author(s)**: Kuan-Cheng Chien, Ming-Hsuan Kang
- **Copyright**: Copyright © 2025 Kuan-Cheng Chien, Ming-Hsuan Kang (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2508.12580 (`arXiv:2508.12580`); arXiv math.CO (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview

This formalization establishes the complete classification of spherical 2-designs arising as finite group orbits in real inner product spaces without trivial components ($V \subset \mathbb{R}[G]_0$). Every theorem, proposition, lemma, and definition in the active compiled text of `main.tex` (`arXiv:2508.12580`, lines 1–714 up to `\end{document}`) is formalized faithfully in Lean 4 within `namespace Papers.arxiv_2508_12580`, proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), and connected directly to canonical types from `Mathlib`, `TauCeti`, and `PaperLib` (including `Quadrature.IsSphericalDesign`, `Representation`, `IsSimpleModule`, `Quaternion ℝ`, and `Submodule.orthogonalProjectionOnto`).

## Section-to-Module Correspondence

| Paper Section / Result | Lean Module | Key Declarations |
|:--- |:--- |:--- |
| Section 2.1, Frobenius classification | [`DivisionAlgebra.lean`](Papers/arxiv_2508_12580/DivisionAlgebra.lean) | `FrobeniusSchurType`, `exists_frobeniusSchurType_algEquiv`, `dInner`, `realFiberBasis` |
| Section 2.2, Theorem 2.1 (Trace Formula for $D$-Linear Operators) | [`DivisionAlgebra.lean`](Papers/arxiv_2508_12580/DivisionAlgebra.lean) | `rightMulLinear`, `toMatrix_realFiberBasis_rightMulLinear`, `toMatrix_fiberGroupedBasis_rightMulLinear_diag`, `trace_rightMulLinear` |
| Section 2.3, Theorem 2.2 (Real Schur Orthogonality) | [`SchurOrthogonality.lean`](Papers/arxiv_2508_12580/SchurOrthogonality.lean) | `leftMulRep`, `IsDUnitary`, `exists_rightMulLinear_of_isSimpleModule`, `real_schur_orthogonality`, `dValued_schur_orthogonality`, `weylInner`, `weylDInner` |
| Section 2.4, Lemma 2.3 (Key Identity for $\tau_X$-Conjugation) | [`DivisionAlgebra.lean`](Papers/arxiv_2508_12580/DivisionAlgebra.lean) | `FrobeniusSchurType.partialConj`, `partialConjSign`, `sum_stdBasis_mul_star_partialConj`, `realCoord_eq_sum_partialConj` |
| Section 2.4, Theorem 2.4 (Equivalence of Real and $D$-Valued Orthogonality) | [`DivisionAlgebra.lean`](Papers/arxiv_2508_12580/DivisionAlgebra.lean) | `groupDInner`, `groupRealInner`, `dOrthogonal_iff_realCoord_orthonormal` |
| Section 3.1, Definition 3.1 & spherical design bridge | [`SphericalDesignMoments.lean`](Papers/arxiv_2508_12580/SphericalDesignMoments.lean) | `IsOrthogonalRep`, `IsOrbitOneDesign`, `secondMomentOp`, `IsOrbitTwoDesign`, `isOrbitOneDesign_iff_isSphericalDesign_orbit`, `isOrbitTwoDesign_iff_isSphericalDesign_orbit` |
| Section 3.1, Proposition 3.2 (1-Design Characterization) | [`SphericalDesignMoments.lean`](Papers/arxiv_2508_12580/SphericalDesignMoments.lean) | `forall_unit_isOrbitOneDesign_iff_no_trivial` |
| Section 3.2, Proposition 3.3, Proposition 3.5, Theorem 3.6 (Bijection via Orthogonal Decomposition) | [`SphericalDesignMoments.lean`](Papers/arxiv_2508_12580/SphericalDesignMoments.lean) | `DisjointSubreps`, `average_inner_mul_inner_eq_zero_of_disjointSubreps`, `isOrbitTwoDesign_dimensionWeighted_add`, `norm_sq_orthogonalProjection_of_isOrbitTwoDesign`, `isOrbitTwoDesign_orthogonalProjection`, `orthogonalDecompositionTwoDesignEquiv` |
| Section 3.3, Theorem 3.7 (2-Designs in Isotypic Components) | [`IsotypicClassification.lean`](Papers/arxiv_2508_12580/IsotypicClassification.lean) | `DMatrix`, `leftMatrixMulRep`, `projFirstCols`, `exists_isDUnitary_of_conjTranspose_mul_eq_one`, `isotypic_isOrbitTwoDesign_iff`, `isotypic_isOrbitTwoDesign_square_iff`, `isotypic_twoDesign_eq_proj_unitary` |
| Section 1 & 3.4, Theorem 1.1 (Classification of Spherical 2-Design Orbits) | [`IsotypicClassification.lean`](Papers/arxiv_2508_12580/IsotypicClassification.lean) | `IsotypicComponentModel`, `main_classification_twoDesign`, `main_classification_twoDesign_unitary_proj` |
| Counterexample & Concrete Witnesses | [`Examples.lean`](Papers/arxiv_2508_12580/Examples.lean) | `erratum1_offDiag_block_counterexample`, `q8MixedModel`, `q8Mixed_twoDesign_witness`, `q8Mixed_unscaled_not_twoDesign` |
