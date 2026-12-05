# Rationally-Extended Radial Harmonic Oscillator in a Position-Dependent Mass Background

Lean 4 formalization of Christiane Quesne, *"Rationally-extended radial harmonic oscillator in a position-dependent mass background"*, [`arXiv:2512.16510v1`](https://arxiv.org/abs/2512.16510) (2025).

## Source & Attribution

- **Title**: *Rationally-extended radial harmonic oscillator in a position-dependent mass background*
- **Author(s)**: Christiane Quesne
- **Copyright**: Copyright © 2025 Christiane Quesne (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2512.16510 (`arXiv:2512.16510v1`); arXiv math-ph (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- Every theorem and lemma is proved in Lean 4 under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with zero custom axioms.
- All declarations are isolated inside `namespace Papers.arxiv_2512_16510` and built on canonical `PaperLib` Jacobi, generalized Laguerre, and Crum–Darboux operators together with `Mathlib` real analysis and orthogonal polynomial libraries.
- Scope notes: the formalization covers the exact differential operators, point canonical transformations, deformed supersymmetric factorizations and shape-invariance hierarchies, Darboux–Crum rational extensions of Types I, II, and III, `X_m`-Jacobi exceptional orthogonal polynomials, constant-mass `α → 0^+` limits, and explicit `m = 1` formulas and eigenvalues (Sections 1–3.4). Functional-analytic `L^2` inner-product orthogonality/completeness proofs on `(0, ∞)` and `(-1, 1)` are not separately formalized; instead, domain regularity and nonvanishing denominator conditions are stated explicitly as hypotheses on the pointwise differential-operator theorems.

## Module Map

| Paper Section | Lean Module | Key Declarations |
| --- | --- | --- |
| Section 2 (Definitions & Spectra) | `Papers/arxiv_2512_16510/Defs.lean` | `deformingFn`, `pdmMass`, `vonRoosOp`, `mmOp`, `deformedOscillatorOp`, `pctCoord`, `poschlTellerIPotential`, `ptEigenvalue`, `ptWavefunction`, `pdmEigenvalue`, `pdmWavefunction`, `constMassEigenvalue`, `constMassWavefunction` |
| Section 2.1 (PCT Equivalence & `α → 0^+` Limits) | `Papers/arxiv_2512_16510/PdmOscillator.lean` | `vonRoosOp_eq_mmOp`, `mmOp_pdmMass_eq_deformedOscillatorOp`, `pct_deformedOscillator_iff_schrodingerOp`, `scarfIPotential_eq_poschlTellerIPotential`, `deformedOscillatorOp_pdmWavefunction`, `tendsto_pdmEigenvalue_zero`, `tendsto_pdmWavefunction_div_norm_zero` |
| Section 2.2 (Deformed SUSY & Shape Invariance) | `Papers/arxiv_2512_16510/DeformedSusy.lean` | `pdmSuperpotential`, `deformedLadderGenPlus`, `deformedLadderGenMinus`, `deformedLadderPlus`, `deformedLadderMinus`, `pdmSuperpotential_riccati_minus`, `deformedShapeInvariance_hierarchy`, `pdmEigenvalue_eq_sum_stepEnergies` |
| Section 3.1 (Darboux–Crum Extensions of PT I) | `Papers/arxiv_2512_16510/PtExtensions.lean` | `ExtensionType`, `ptSeedWave`, `ptDenomPoly`, `ptExtPotential`, `ptExtEigenvalue`, `xmJacobiPoly`, `ptExtWave`, `ptExtGroundIII`, `darbouxPotential_ptSeedWave_eq`, `wronskian_ptSeed_ptWave_eq`, `schrodingerOp_ptExtWave`, `schrodingerOp_ptExtGroundIII` |
| Section 3.2 (Rational Extensions of PDM Oscillator) | `Papers/arxiv_2512_16510/PdmExtensions.lean` | `pdmSeedWave`, `pdmSeedEnergy`, `pdmSeedEnergy_lt_groundEnergy`, `pdmDenomPoly`, `pdmExtPotential`, `pdmExtEigenvalue`, `pdmXmJacobiPoly`, `pdmExtWave`, `pdmExtGroundIII`, `deformedOscillatorOp_pdmExtWave`, `deformedOscillatorOp_pdmExtGroundIII` |
| Section 3.2 (`α → 0^+` Extension Limits) | `Papers/arxiv_2512_16510/ExtensionLimits.lean` | `constMassSeedWave`, `constMassSeedEnergy`, `constMassRationalPotential`, `constMassDenomPoly`, `constMassXmLaguerrePoly`, `tendsto_pdmSeedWave_zero`, `tendsto_pdmSeedEnergy_zero`, `tendsto_pdmExtEigenvalue_zero`, `tendsto_pdmRationalPotential_zero`, `tendsto_pdmDenomPoly_zero`, `tendsto_pdmXmJacobiPoly_zero` |
| Section 3.3 (Deformed SUSY & Shape Invariance of Extensions) | `Papers/arxiv_2512_16510/ExtendedSusy.lean` | `pdmExtSeedSuperpotential`, `pdmExtSeed_riccati_minus`, `pdmExtSeed_riccati_plus`, `jacobiPoly_contiguous_typeI`, `jacobiPoly_contiguous_typeII`, `pdmXmJacobiPoly_zero_typeI`, `pdmXmJacobiPoly_zero_typeII`, `pdmExtSuperpotential`, `pdmExtPotential_deformedShapeInvariance` |
| Section 3.4 (Explicit `m = 1` Example & Benchmarks) | `Papers/arxiv_2512_16510/ExplicitExamples.lean` | `pdmDenomPoly_one_typeI_eval`, `pdmExtPotential_one_typeI_eq`, `x1JacobiPoly`, `pdmExtNormConstOne`, `pdmExtWaveOne`, `pdmExtWave_typeI_one_eq_pdmExtWaveOne`, `deformedOscillatorOp_pdmExtWaveOne`, `x1JacobiPoly_one_eval`, `x1JacobiPoly_two_eval`, `x1JacobiPoly_three_eval`, `pdmExtEigenvalue_benchmark_zero`, `pdmExtEigenvalue_benchmark_one`, `pdmExtEigenvalue_benchmark_two` |
| Umbrella Export | `Papers/arxiv_2512_16510.lean` | Publicly re-exports all eight submodules |

## Formalization Notes

During formalization, we made the following minor adjustments relative to the printed expressions in `arXiv:2512.16510v1` to obtain exact algebraic identities:

- **Scarf I to Pöschl–Teller I potential mapping (`scarfIPotential_eq_poschlTellerIPotential`, Section 2.1, Footnote 1)**: Footnote 1 lists the parameter map $\bar{A} = (A + B) / 2$, $\bar{B} = (-A + B) / 2$ with $\bar{u} = 2u - \pi / 2$. With $\bar{u} = 2u - \pi / 2$, the choice $\bar{B} = (-A + B) / 2$ reverses the sign of the $\cos(2u) / \sin^2(2u)$ term. The formalized theorem uses the corrected parameter $\bar{B} = (A - B) / 2$ together with the explicit rescaling factor `4` arising from the coordinate change $\bar{u} = 2u - \pi / 2$.
- **Partner oscillator frequency in seed superpotentials (`pdmPartnerOmega` / `pdmExtSeedSuperpotential`, Section 3.3, Eq. (3.30))**: Eq. (3.30) writes $\sqrt{\omega^2 + \alpha^2 \pm 4\alpha\Delta}$ in the frequency argument of $W_\alpha^{(m)}$, whereas Section 3.2 (Eq. (3.17)) defines $\omega' = \sqrt{\omega^2 + 4\alpha^2 \pm 4\alpha\Delta}$. The formalization consistently uses `pdmPartnerOmega` with `4 * α ^ 2` inside the square root across Sections 3.2 and 3.3.
- **Scaling factors in the $\alpha \to 0^+$ limit of $X_m$-Jacobi polynomials (`tendsto_pdmXmJacobiPoly_zero`, Section 3.2, Eq. (3.28))**: Since wavefunctions are determined up to normalization, Eq. (3.28) omits the type-dependent prefactors relating $Q_n^{(m)}(t; L, \omega)$ to the limiting $X_m$-Laguerre polynomials as $\alpha \to 0^+$. In `tendsto_pdmXmJacobiPoly_zero`, these scaling factors are stated explicitly: `2 * α / ω` for Type I, `-1` for Type II, and `-1 / 2` for Type III.
