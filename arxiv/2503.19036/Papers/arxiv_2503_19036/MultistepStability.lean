module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jonah A. Reeger, "Observations on Recurrent
   Loss in the Neural Network Model of a Partial Differential Equation: the Advection-Diffusion
   Equation", arXiv:2503.19036, https://arxiv.org/abs/2503.19036. Original paper copyright (c)
   2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2503_19036.MultistepStability.AB23Stability
public import Papers.arxiv_2503_19036.MultistepStability.AdamsBashforth
public import Papers.arxiv_2503_19036.MultistepStability.LinearStability

/-!
# Adams--Bashforth Time Integration, Linear Stability, and Semidiscrete Decoupling

Umbrella module re-exporting the multistep time-integration and linear-stability formalization from
Sections 4, 5, 8, and 9 of *Observations on Recurrent Loss in the Neural Network Model of a Partial
Differential Equation: the Advection-Diffusion Equation* (`arXiv:2503.19036`) in Lean with
standard axioms across three submodules:

- `Papers.arxiv_2503_19036.MultistepStability.AdamsBashforth`: Adams--Bashforth weights,
  Lagrange exactness, consistency of order $s$, zero-stability, and $O(h_t^{s+1})$ local /
  $O(h_t^s)$ global convergence.
- `Papers.arxiv_2503_19036.MultistepStability.LinearStability`: scalar/vector multistep
  recurrences, companion amplification matrix $M(\xi)$, eigenvectors, Jordan normal form, Dahlquist
  root-condition equivalence, root-locus curve, and unitary modal decoupling.
- `Papers.arxiv_2503_19036.MultistepStability.AB23Stability`: Schur--Cohn criteria, AB-2 and
  AB-3 stability regions, and strictly positive critical step sizes $h_{t,N,\nu,2}$ and
  $h_{t,N,\nu,3}$.

## Source correspondence

- Section 4: `AdamsBashforth`.
- Section 5: `LinearStability`.
- Sections 8--9: `AB23Stability`.

## Formalization Notes

- **Section 4, Eq. (12) (`arXiv:2503.19036`, line 200)**: `paperLiteralABWeight_two_fails_const`
  (`AdamsBashforth`).
- **Section 5 (`arXiv:2503.19036`, lines 240, 245)**:
  `charpoly_multistepAmpMatrix_natDegree_and_card_roots`,
  `exists_jordan_decomposition_diagonalizable_witness`, and
  `forall_jordan_decomposition_ab2_zero_eq_zero` (`LinearStability`).
- **Section 5 (`arXiv:2503.19036`, line 251)**: `paperLiteralBoundaryCurve_ab2_counterexample`
  (`AB23Stability`).
-/

@[expose] public section
