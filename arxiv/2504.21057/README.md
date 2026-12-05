# Integral Kannappan–Sine Subtraction and Addition Law on Semigroups

Lean 4 formalization of Ajebbar Omar, Elqorachi Elhoucien, and Jafar Ahmed, *Integral Kannappan-Sine subtraction and addition law on semigroups* (`arXiv:2504.21057v1`), proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) strictly inside `namespace Papers.arxiv_2504_21057`.

## Source & Attribution

- **Title**: *Integral Kannappan-Sine subtraction and addition law on semigroups*
- **Author(s)**: Ajebbar Omar, Elqorachi Elhoucien, Jafar Ahmed
- **Copyright**: Copyright © 2025 Ajebbar Omar, Elqorachi Elhoucien, Jafar Ahmed (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2504.21057 (`arXiv:2504.21057v1`); arXiv math.GM (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- Every compiled definition, notation, lemma, proposition, remark, and theorem in Sections 2–4 of `arXiv:2504.21057v1` (`integral_kannappan-sine.tex`), together with the cited semigroup classifications of Ebanks (2023) and Aserrar–Elqorachi (2023), is formalized and proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Module Map

| Module | Source Coverage | Key Declarations |
|:--- |:--- |:--- |
| `Papers/arxiv_2504_21057.lean` | Root re-export module | Re-exports all submodules under `Papers.arxiv_2504_21057` |
| `Papers/arxiv_2504_21057/Defs.lean` | Section 2 (Notations 2.1–2.2; Eqs. 1.1, 1.2, 1.7, 1.8, 1.12, 2.1) | `discreteIntegral`, `IsMultiplicative`, `IsExponential`, `IsSpecialSineAdd`, `IsSineSub`, `IsSineAdd`, `IsIntegralKannappanSineSub`, `IsIntegralKannappanSineAdd`, `IsSpecialIntegralKannappanSineAdd`, `linearIndependent_exponentials`, `continuous_exponentials_of_linearComb`, `linearIndependent_exp_specialSineAdd`, `continuous_exp_of_specialSineAdd` |
| `Papers/arxiv_2504_21057/KannappanMultiplicative.lean` | Section 3, Proposition 3.1 (Eq. 3.1) | `IsIntegralKannappanMul`, `proposition_3_1_a`, `proposition_3_1_b`, `proposition_3_1_b_ne_zero`, `proposition_3_1_converse`, `proposition_3_1` |
| `Papers/arxiv_2504_21057/SineAdditionLaw.lean` | Cited semigroup sine addition law (Aserrar–Elqorachi 2023, Lemma 4.1 & Theorem 4.3) | `isSineAdd_involutive_invariant`, `isSineAdd_classification` |
| `Papers/arxiv_2504_21057/SineSubtractionLaw.lean` | Cited semigroup sine subtraction law (Ebanks 2023, Theorem 4.2) | `isSineSub_classification` |
| `Papers/arxiv_2504_21057/IntegralKannappanSineSubLemmas.lean` | Section 3, Lemma 3.2, Remark 3.3, Lemma 3.4, Lemma 3.5 | `lemma_3_3`, `remark_3_2`, `lemma_3_4`, `lemma_3_5` |
| `Papers/arxiv_2504_21057/IntegralKannappanSineSub.lean` | Section 3, Theorem 3.6 | `IsIntegralKannappanSineSubClassification`, `theorem_3_6`, `theorem_3_6_continuous` |
| `Papers/arxiv_2504_21057/IntegralKannappanSineAddLemmas.lean` | Section 4, Lemma 4.1, Lemma 4.2, Lemma 4.3 | `lemma_4_1_i`, `lemma_4_1_ii`, `lemma_4_1`, `lemma_4_2`, `lemma_4_3` |
| `Papers/arxiv_2504_21057/IntegralKannappanSineAdd.lean` | Section 4, Theorem 4.4 | `IsIntegralKannappanSineAddClassification`, `theorem_4_4`, `theorem_4_4_continuous` |

## Formalization Notes

- **Finite-support convention for discrete measures**: The paper writes a discrete measure on $S$ as $\mu = \sum_{i \in I} \alpha_i \delta_{z_i}$ and integrates arbitrary complex-valued functions $f : S \to \mathbb{C}$ against $\mu$, freely interchanging iterated integrals (Fubini) and preserving continuity on topological semigroups. In Lean, $\mu$ is modeled as a finitely supported complex measure `μ : S →₀ ℂ` (`discreteIntegral μ h = μ.sum fun t c ↦ c * h t`), making this implicit finite-support convention explicit so that unconditional integration, Fubini interchange, and continuity hold for all $f : S \to \mathbb{C}$.
- **Minor typographical clarifications**:
  - In Lemma 4.3(i), the first integral in the source LaTeX omits a second integral sign before $f(ts)\,d\mu(s)\,d\mu(t)$; `lemma_4_3_i` formalizes the intended double integral $\int_S \int_S f(ts)\,d\mu(s)\,d\mu(t)$.
  - In the continuity statement of Theorem 4.4, the source text prints $\chi_1, \chi_1$ in place of $\chi_1, \chi_2$ and omits $\phi_\chi$; `theorem_4_4_continuous` proves continuity for all functions occurring in the classification families, including $\chi_1, \chi_2$, and $\phi_\chi$. Moreover, both `theorem_3_6_continuous` and `theorem_4_4_continuous` require only `[ContinuousMul S]` and do not need `Continuous σ`.
  - `proposition_3_1_a` and `lemma_4_2_i` do not require `Function.Involutive σ`, slightly generalizing the stated hypotheses.
- **Declaration naming for Lemma 3.2 and Remark 3.3**: In `Papers/arxiv_2504_21057/IntegralKannappanSineSubLemmas.lean`, the declaration `lemma_3_3` formalizes compiled Lemma 3.2 and `remark_3_2` formalizes compiled Remark 3.3.
