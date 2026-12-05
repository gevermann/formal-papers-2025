# Tropical Proof Systems: Between R(CP) and Resolution (`lipics-stacs-2025-8`)

## Source & Attribution

- **Title**: *Tropical Proof Systems: Between R(CP) and Resolution*
- **Author(s)**: Yaroslav Alekseev, Dima Grigoriev, Edward A. Hirsch
- **Copyright**: Copyright © Yaroslav Alekseev, Dima Grigoriev, and Edward A. Hirsch (retained under CC BY 4.0).
- **Source**: `lipics-stacs-2025-8`; DOI: https://doi.org/10.4230/LIPIcs.STACS.2025.8; LIPIcs STACS 2025
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview

This directory contains a complete Lean 4 formalization of the tropical propositional proof systems
introduced in *Tropical Proof Systems: Between R(CP) and Resolution* (STACS 2025): the static
systems `MP-NS` and `MP-NSR`, the dynamic systems `MP-PC` and `MP-PCR` (with and without the
tropical resolution rule `(⊙RES)`), their soundness and completeness via the Min-Plus
Nullstellensatz, their polynomial simulations of treelike `MP-PC`, daglike Resolution, and the
pigeonhole principle `PHP^m_n`, their polynomial equivalences with `Res(LP)` and `Res(∞)`, and
unconditional size and non-derivability lower bounds for `MP-NSR`.

## Module & Theorem Map

| Paper Result | Formalized Declaration(s) | Module |
|---|---|---|
| Definitions 1–13 (Tropical semiring, `MP-NS`, `MP-NSR`, `MP-PC`, `MP-PCR`, encodings `(I)`/`(D)`, `{0,1}`/`{0,∞}`) | `TropVal`, `TropPoly`, `TropTerm`, `AlgCombination`, `IsMPNSRefutation`, `IsMPPCProof`, `TreeMPPC`, `bool01Axioms`, `bool0InftyAxioms`, `clauseToD`, `clauseToI` | `Defs.lean`, `MPPC.lean` |
| **Theorem 5** (Min-Plus Nullstellensatz over `ℚ_∞`, symmetric equations) | `theorem5_nullstellensatz` | `Nullstellensatz.lean` |
| **Theorem 6** (Min-Plus Nullstellensatz for inequalities over `ℚ` and `ℚ_∞`) | `theorem6_finite`, `theorem6_trop` | `Nullstellensatz.lean` |
| **Proposition 9** (Polynomial-time reconstruction of algebraic combination from `MP-NS` witness) | `reconstructComb`, `reconstructComb_eq`, `reconstructComb_bounds` | `Reconstruct.lean` |
| **Lemma 18** (Iterated tropical product bounds) | `lemma18_prefixProd`, `lemma18_step_bounds`, `lemma18_listProd_bounds`, `lemma18_treeProd_bounds`, `lemma18_derivedListProd_bounds` | `TropicalBounds.lean`, `PHPGadgets.lean` |
| **Lemma 19** (Tropical power and binomial inequalities) | `lemma19_eq2_bounds`, `lemma19_eq3_bounds`, `lemma19_eq4_base_bounds`, `lemma19_eq4_bounds` | `TropicalPowers.lean` |
| **Theorem 20** (`MP-NS` p-simulates treelike `MP-PC`) | `theorem20_mpns_simulates_treeMPPC` | `StaticSimulations.lean` |
| **Theorem 21** (`MP-NSR` p-simulates daglike Resolution) | `theorem21_mpnsr_simulates_resWeak`, `theorem21_mpnsr_simulates_resolution` | `ResSimulation.lean` |
| **Theorem 22** (Polynomial-size `MP-NSR` refutations of `PHP^m_n`) | `theorem22_php_mpnsr_refutation` | `PHPGadgets.lean`, `PHP.lean` |
| **Theorem 23** (`MP-PCR` with `(⊙RES)` over `{0, 1}` is p-equivalent to `Res(LP)`) | `theorem23_resLP_to_mpPCR`, `theorem23_mpPCR_to_resLP`, `theorem23_mpPCR_res_equiv_resLP` | `ResLP.lean`, `ResLPForward.lean`, `ResLPForwardSim.lean`, `ResLPBackward.lean`, `ResLPBackwardSim.lean`, `ResLPEquiv.lean` |
| **Theorem 24** (`MP-PCR` over `{0, ∞}` is p-equivalent to `Res(∞)`) | `theorem24_resInfty_to_mpPCR`, `theorem24_mpPCR_to_resInfty`, `theorem24_mpPCR_0Infty_equiv_resInfty` | `ResInfty.lean`, `ResInftyEquiv.lean` |
| **Theorem 25** (Size lower bound `> k` for `MP-NSR` refuting `x^k = c`) | `theorem25_mpnsAxioms_size_lower_bound`, `theorem25_bvp_size_lower_bound` | `LowerBounds.lean` |
| **Theorem 26** (Non-derivability of `x = c` from `x^2 ⊕ 1 = x` in `MP-NSR`) | `theorem26_eq01_mpnsAxioms`, `theorem26_eq01_non_derivable` | `LowerBounds.lean` |
| **Theorem 27** (Non-derivability of `x^2 = x` from `{0, 1}` dual-variable axioms in `MP-NSR`) | `theorem27_square_mpnsAxioms`, `theorem27_square_non_derivable` | `LowerBounds.lean` |
| Joint non-vacuity witnesses | `witness_theorem5_theorem6`, `witness_theorem20`, `witness_theorem21`, `witness_theorem22`, `witness_theorem23`, `witness_theorem24`, `witness_theorem25`, `witness_theorem26_theorem27` | `Papers/lipics_stacs_2025_8.lean` |

## Formalization Notes

- **Upstream reuse**: Propositional formulas, literals, clauses, CNF evaluation, Resolution
  proofs (`Cslib.Logic.PL.CNF.IsProof`), and the pigeonhole principle (`Cslib.Logic.PL.CNF.pigeonhole`)
  are imported directly from `Cslib.Logic.PL.*`. The tropical semiring `MinTropical (WithTop ℚ)`
  and multivariate polynomials `MvPolynomial` are imported directly from `Mathlib`.
- **Pigeonhole parameter orientation in Theorem 22 (`theorem22_swapped_param_unsound`)**:
  In Section 6.1 of the source paper, Theorem 22 states the pigeonhole principle `PHP^m_n`
  with `m` pigeons and `n` holes (unsatisfiable when `n < m`), while the theorem statement
  writes `n > m` (swapped parameter order). We formalize the intended unsatisfiable orientation
  `n < m` in `theorem22_php_mpnsr_refutation`, and we additionally formalize the compiling witness
  `theorem22_swapped_param_unsound` in `PHP.lean` showing that whenever `m ≤ n` (in particular
  whenever `n > m`), `CNF.pigeonhole m n` is satisfiable and therefore admits no `MP-NSR`
  refutation.
- **Polynomial bit-size & width bounds**: Every simulation theorem (Theorems 20, 21, 22, 23, 24)
  proves explicit polynomial bounds on proof length, tropical degree, clause/term width, and
  rational coefficient bit-size (`ratBitSize`), matching the polynomial simulation statements of
  the paper without omitting size parameters.
