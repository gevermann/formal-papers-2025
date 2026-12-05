# Global Attractivity Criteria for a Discrete-Time Hopfield Neural Network Model with Unbounded Delays via Singular M-Matrices

Lean 4 formalization of José J. Oliveira and Ana Sofia Teixeira, *"Global attractivity criteria for a discrete-time Hopfield neural network model with unbounded delays via singular M-matrices"* (`arXiv:2502.11016v1`).

## Formalization Notes

The following two parameter discrepancies occur in the numerical specification of Example 4.1 in Section 4 of `document-principal2.tex` (`arXiv:2502.11016v1`). Sections 2, 3, and Example 4.2 require no modifications.

### 1. Initial-Step Leakage Coefficient `a₂(0) = 1` in Example 4.1

- **Source location**: `arXiv:2502.11016v1`, Section 4, Example 4.1, line 726 (`a_2(m) = \frac{1}{m+1}` for $m \in \mathbb{N}_0$).
- **Note**: Evaluating at $m = 0$ yields $a_2(0) = \frac{1}{0 + 1} = 1$, which falls outside the standing parameter domain $a_i : \mathbb{N}_0 \to (-1, 1)$ (Section 2, line 210) and gives $a_2^+ = \sup_{m \in \mathbb{N}_0} |a_2(m)| = 1$, violating hypothesis `(H1)` ($a_2^+ < 1$, Section 3, line 227). For all $m \ge 1$, $|a_2(m)| \le \frac{1}{2} < 1$ and $\hat{a}_2 = \limsup_{m \to \infty} |a_2(m)| = 0$, matching the matrix $\hat{\mathcal{D}} = \operatorname{diag}(5/6, 1, 1/2)$ on line 772.
- **Formalization**:
  - Disproof of $|a_2(0)| < 1$: `Papers.arxiv_2502_11016.ex41LiteralA_one_zero` (`Papers/arxiv_2502_11016/Example41.lean`).
  - Repair: shifting the index by one step (`a₂(m) = 1 / (m + 2)` in `ex41System`) restores $|a_2(m)| \le 1/2 < 1$ for all $m \in \mathbb{N}_0$ while preserving $\hat{a}_2 = 0$ and global convergence (`ex41System_tendsto_solution_zero`).

### 2. Global Amplitude Bound `G₁₁ = 1/4` for `g₁₁(u) = 1 / (1 + e^{-u}) - 1/2` in Example 4.1

- **Source location**: `arXiv:2502.11016v1`, Section 4, Example 4.1, lines 759 and 770 ($g_{11}(u) = g_{23}(u) = g_{33}(u) = \frac{1}{1 + e^{-u}} - \frac{1}{2}$ and $G_{ij} = \frac{1}{4}$ for $i, j = 1, 2, 3$).
- **Note**: While $|g_{ij}(u)| < \frac{1}{4}|u|$ holds for all $u \neq 0$ (`isH6StarActivation_actLogisticCentered_quarter`), hypothesis `(H6)` (Section 3, line 248) also requires $|g_{ij}(u)| \le G_{ij}$ for $|u| > 1$. Because $\sup_{u \in \mathbb{R}} |g_{ij}(u)| = \frac{1}{2}$, this bound fails for $G_{ij} = \frac{1}{4}$ (for instance, at $u = 2$, $g_{11}(2) = \frac{1}{1 + e^{-2}} - \frac{1}{2} > \frac{1}{4}$). Setting $G_{ij} = \frac{1}{2}$ globally without shifting $a_2$ produces negative diagonal entries in $\hat{\mathcal{M}}$, whereas setting $G_{11} = \frac{1}{2}$ and $G_{ij} = \frac{1}{4}$ otherwise (or replacing $g_{23}, g_{33}$ by activations bounded by $1/4$) satisfies `(H6)` and preserves the singular $M$-matrix structure of $\hat{\mathcal{M}}$.
- **Formalization**:
  - Disproof of `(H6)` with $G_{11} = 1/4$: `Papers.arxiv_2502_11016.not_isH6Activation_actLogisticCentered_quarter` (`Papers/arxiv_2502_11016/Example41.lean`).
  - Proof of `(H6)` with $L = 1/2$: `Papers.arxiv_2502_11016.isH6Activation_actLogisticCentered_half`.
  - Disproof of the $M$-matrix condition when $G = 1/2$ globally on unshifted $a_2$: `Papers.arxiv_2502_11016.not_isMMatrix_unshifted_half`.
  - Repaired singular $M$-matrix and convergence proof: `Papers.arxiv_2502_11016.ex41System_mHat_isSingularMMatrix` and `Papers.arxiv_2502_11016.ex41System_tendsto_solution_zero`.

## Source & Attribution

- **Title**: *Global attractivity criteria for a discrete-time Hopfield neural network model with unbounded delays via singular M-matrices*
- **Author(s)**: José J. Oliveira, Ana Sofia Teixeira
- **Copyright**: Copyright © 2025 José J. Oliveira, Ana Sofia Teixeira (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2502.11016 (`arXiv:2502.11016v1`); arXiv math.DS (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All definitions, lemmas, propositions, theorems, corollaries, and numerical examples in `arXiv:2502.11016v1` (Sections 2–4) are formalized and proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

- General matrix-theoretic results on $P_0$-matrices, Fiedler–Pták weak sign reversal, and singular block-irreducible $M$-matrices are proved in `PaperLib.LinearAlgebra.Matrix.PZeroMatrix`.
- All paper-specific models, hypotheses, stability proofs, and numerical examples are isolated inside `namespace Papers.arxiv_2502_11016` and re-exported by `Papers/arxiv_2502_11016.lean`.
- Two minor parameter discrepancies in Section 4, Example 4.1 (`a₂(0) = 1` and `|g₁₁(2)| > 1/4`) are documented in `## Formalization Notes` together with formal disproofs and the repaired convergence proof in `Papers/arxiv_2502_11016/Example41.lean`.

## Module Map

| Source Section / Item | Lean Module | Key Declarations |
|:--- |:--- |:--- |
| Section 2 (`$P_0$`-matrices & Berman–Plemmons Theorems 4.4.6, 6.4.16) | `PaperLib/LinearAlgebra/Matrix/PZeroMatrix.lean` | `Matrix.IsP0Matrix`, `Matrix.IsZMatrix.isMMatrix_iff_forall_exists_ne_zero_and_mul_mulVec_nonneg`, `Matrix.IsSingularMMatrix.exists_pos_mulVec_eq_zero_of_isBlockIrreducible` |
| Section 2 (Defs 2.1, 2.3; Thms 2.2, 2.4) | `Papers/arxiv_2502_11016/PermIrreducible.lean` | `isMMatrix_fin_iff_row_mul_transpose`, `IsPermReducible`, `IsPermIrreducible`, `exists_pos_mulVec_eq_zero_of_isPermIrreducible` |
| Section 2 Eq. (1) & Section 3 `(H6)`, `(H6*)`, Rem. 3.1, `(H6†)` | `Papers/arxiv_2502_11016/Activation.lean` | `activationEnvelope`, `IsH6Activation`, `IsH6StarActivation`, `IsH6DaggerActivation` |
| Section 2 Eq. (2)–(3) (`𝓑ⁿ`, model, unique solution) | `Papers/arxiv_2502_11016/Defs.lean` | `PastHistory`, `historySlice`, `DiscreteHopfieldSystem`, `DiscreteHopfieldSystem.solution`, `DiscreteHopfieldSystem.existsUnique_isClassicalSolution` |
| Section 3 `(H1)`–`(H6*)`, Eq. (4)–(7), joint witness | `Papers/arxiv_2502_11016/Hypotheses.lean` | `SatisfiesH1`–`SatisfiesH6Star`, `SatisfiesH6Dagger`, `mPlus`, `mHat`, `mPlus_le_mHat`, `exists_discreteHopfieldSystem_two_satisfying_all` |
| Section 3, Lemma 3.2 (uniform boundedness) | `Papers/arxiv_2502_11016/Boundedness.lean` | `SatisfiesH6Star.satisfiesH1_of_isSingularMMatrix_mPlus`, `isBounded_range_solution_of_h6`, `isBounded_range_solution_of_h6Star_singular_irreducible` |
| Section 3, Lemma 3.3 (envelope fixed-point bounds) | `Papers/arxiv_2502_11016/EnvelopeFixedPoint.lean` | `exists_limsup_le_fixedPt_of_h6`, `exists_limsup_le_fixedPt_of_h6Star_singular_irreducible` |
| Section 3, Theorem 3.4 (main global attractivity) | `Papers/arxiv_2502_11016/GlobalAttractivity.lean` | `eq_zero_of_envelope_fixedPt_of_isMMatrix`, `tendsto_solution_zero_of_h6`, `tendsto_solution_zero_of_h6Star_singular_irreducible` |
| Section 3, Models (19), (21), (23), Cors. 3.5 & 3.8, Rems. 3.6–3.7 | `Papers/arxiv_2502_11016/Autonomous.lean` | `AutonomousHopfieldSystem`, `tendsto_solution_zero_of_h6`, `tendsto_solution_zero_of_finiteDelay_h6`, `tendsto_solution_zero_of_jj2022_singular_irreducible`, `tendsto_solution_equilibrium_of_h6Dagger` |
| Section 4, Example 4.1 (discrepancies & repaired convergence) | `Papers/arxiv_2502_11016/Example41.lean` | `ex41LiteralA_one_zero`, `not_isH6Activation_actLogisticCentered_quarter`, `ex41System`, `ex41System_mHat_isSingularMMatrix`, `ex41System_tendsto_solution_zero` |
| Section 4, Example 4.2 (unbounded delays & activations) | `Papers/arxiv_2502_11016/Example42.lean` | `actMaxTanhLinear`, `ex42System`, `ex42System_mPlus_isSingularMMatrix`, `ex42System_mPlus_isPermIrreducible`, `ex42System_tendsto_solution_zero` |
