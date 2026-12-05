# Algebraic Extensions of Valuations and the Fundamental Inequality (`arXiv:2511.07177`)

Lean 4 formalization of Cédric Aïd's preprint *"A Choice-free look at algebraic extensions of valuations"* (`arXiv:2511.07177`, staged source `valuation_extensions.tex`, dated `2025-11-10`).

## Source & Attribution

- **Title**: *A Choice-free look at algebraic extensions of valuations*
- **Author(s)**: Cédric Aïd
- **Copyright**: Copyright © 2025 Cédric Aïd (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2511.07177 (`arXiv:2511.07177`, staged source dated `2025-11-10`); arXiv math.AC (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All formalizable definitions, lemmas, propositions, theorems, and corollaries in Sections 2–5 of `valuation_extensions.tex` (stopping at `\end{document}`) are formalized under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s and no additional axioms.

Note on constructive vs. classical foundations: the paper presents algebraic proofs that avoid Zorn's lemma in classical mathematics; in Lean 4, the formalization builds on Mathlib's standard algebraic and valuation infrastructure and therefore depends on Lean's standard axioms (`propext`, `Classical.choice`, `Quot.sound`).

In addition to all paper statements, `Papers/arxiv_2511_07177/FundamentalInequality.lean` includes an explicit intended-domain witness (`fundamental_inequality_witness`) instantiating `K = ℚ` with the `5`-adic valuation `Rat.padicValuation 5` and `L = QuadraticAlgebra ℚ (-1) 0` ($\mathbb{Q}(i)$, `[L : K] = 2`), constructing two inequivalent extensions $w_0, w_1$ swapped by complex conjugation with $e(w_i \mid v) = 1$, $f(w_i \mid v) = 1$, and $\sum_{i=1}^2 e(w_i \mid v) f(w_i \mid v) = 2 = [L : K]$.

## Section-to-Module Mapping

| Source section | Lean module | Main formalized declarations |
|:--- |:--- |:--- |
| Umbrella export | `Papers/arxiv_2511_07177.lean` | Re-exports all five paper modules |
| Section 2 (`Ideals`) | `Papers/arxiv_2511_07177/Ideals.lean` | `isReduced_iff_no_nonzero_nilpotent`, `mem_jacobson_iff_forall_isUnit`, `jacobson_eq_setOf_isUnit`, `jacobson_le_of_isMaximal`, `isRadical_jacobson`, `jacobson_comap_valuationSubring`, `isMaximal_of_isPrime_of_comap_eq`, `comap_eq_maximalIdeal_of_isMaximal` |
| Section 3 (`The Bijection`) | `Papers/arxiv_2511_07177/Bijection.lean` | `isIntegrallyClosed_valuationSubring`, `integralClosure_valuationSubring_eq_bot`, `isIntegral_leading_mul`, `valuationSubringOfPrime`, `isMaximal_maximalIdealComap`, `ideal_map_localization_comap`, `valuationSubringOfPrime_maximalIdealComap`, `maximalSpectrumEquivValuationSubring`, `maximalIdealEquivValuationSubring` |
| Section 4 (`Finite extensions`) | `Papers/arxiv_2511_07177/FiniteExtensions.lean` | `finite_quotient_jacobson`, `finrank_quotient_jacobson_le`, `algEquiv_pi_fields_of_isReduced`, `isMaximal_maximalIdealOfEquivPi`, `eq_maximalIdealOfEquivPi_of_isMaximal`, `finite_valuationSubring_comap`, `nonempty_valuationSubring_comap`, `exists_valuation_hasExtension`, `quotientJacobsonAlgEquivPiResidueField`, `exists_isIntegral_residue_eq_valuation`, `sum_residueDegree_le_finrank` |
| Section 5 (`The fundamental inequality`, part 1) | `Papers/arxiv_2511_07177/ValueGroup.lean` | `ValueGroup`, `ramificationIndex`, `residueDegree`, `valuation_sum_mul_eq`, `linearIndependent_mul_of_residue_and_coset`, `finiteIndex_valueGroupRange`, `ramificationIndex_pos`, `residueDegree_pos`, `ramificationIndex_mul_residueDegree_le_finrank`, `isTorsion_valueGroup_quotient`, `toDivisibleHull`, `addValDivisibleHull` |
| Section 5 (`The fundamental inequality`, part 2) | `Papers/arxiv_2511_07177/FundamentalInequality.lean` | `exists_valuation_eq_and_gt_of_distinct`, `inf_valuation_triple_sum_eq`, `linearIndependent_triple_mul`, `fundamental_inequality`, `fundamental_inequality_witness` |

## Building

From the repository root:

```bash
lake build
```
