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

public import Papers.arxiv_2503_19036.SpatialCollocation.CenteredDifference
public import Papers.arxiv_2503_19036.SpatialCollocation.PeriodicCollocation

/-!
# Periodic Spatial Collocation, Circulant DFT Spectrum, and Centered Differences

Umbrella module re-exporting the spatial discretization, periodic differentiation matrix, discrete
Fourier spectral decomposition, sampled aliased modal expansion, and second-order centered
difference spectral analysis from Sections 3 and 8 of *Observations on Recurrent Loss in the Neural
Network Model of a Partial Differential Equation: the Advection-Diffusion Equation*
(`arXiv:2503.19036`) under standard Lean axioms across two submodules:

- `Papers.arxiv_2503_19036.SpatialCollocation.PeriodicCollocation`: uniform periodic grid,
  odd-width centered stencils, local Lagrange collocation weights, circulant differentiation matrix,
  unitary DFT diagonalization, and sampled aliased modal expansion.
- `Papers.arxiv_2503_19036.SpatialCollocation.CenteredDifference`: second-order centered
  operator $D'$ (`n = 3`), antisymmetry/symmetry, open left-half-plane spectrum, and literal
  `+2` stencil typo counterexample.

## Source correspondence

- Section 3: `PeriodicCollocation`.
- Section 8 (`\label{sec:numexp}`, operator $D'$): `CenteredDifference`.

## Formalization Notes

- **Section 3 (`arXiv:2503.19036`, lines 168, 172)**: `sampledInitial_missing_sqrt_witness` and
  `sampledInitial_odd_N_omission_witness` (`PeriodicCollocation`).
- **Section 8 (`arXiv:2503.19036`, lines 460, 480)**:
  `centeredSecondDerivWeightSourceTypo_one_ne`, `centeredDiffMatrixSourceTypo_mulVec_ones`,
  `centeredDiffEigenvalueSourceTypo_zero_pos`, and `centeredDiffEigenvalue_zero_mod`
  (`CenteredDifference`).
-/

@[expose] public section
