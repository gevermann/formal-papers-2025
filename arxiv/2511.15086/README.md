# On Relationship Among Three Types of Birkhoff–James Orthogonality (`arXiv:2511.15086`)

Complete Lean 4 formalization of Soumitra Daptari, Koki Igarashi, Jumpei Nakamura, and Ryotaro
Tanaka, *"On relationship among three types of Birkhoff-James orthogonality"*
(`arXiv:2511.15086`, submitted 2025-11-19), proved under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`) with zero `sorry`s and zero custom axioms.

## Formalization Notes

- **`[Nontrivial A]` assumption in Theorems 3.1, 3.5, and Corollary 3.6**: Theorem 3.1 (`bjEquivStrongQuasiStrong_iff_isMulCommutative`), Theorem 3.5 (`isPrimeRing_of_bjEquivQuasiStrong`), and Corollary 3.6 (`bjEquivStrong_iff_nonempty_nonUnitalStarAlgEquiv_complex`, `bjEquivStrong_iff_nonempty_starAlgEquiv_complex`) assume `[Nontrivial A]`. This reflects the standard implicit convention for $C^*$-algebras with states, excluding the degenerate zero algebra $A = \{0\}$ (whose state space is empty, so `BJEquivStrongQuasiStrong {0} M` fails even though `IsMulCommutative {0}` holds).
- **Clarification of Theorem 3.5's hypothesis (`BJEquivQuasiStrong A M` vs `on \A` in `main.tex`)**: In `main.tex`, Theorem 3.5 states "If $\perp_{BJ}^q$ and $\perp_{BJ}$ are equivalent on $\A$, then $\A$ is prime" while assuming a full Hilbert $\A$-module $\M$ and using equivalence on $\M$ in the proof. The Lean theorem `isPrimeRing_of_bjEquivQuasiStrong` directly assumes `BJEquivQuasiStrong A M` (which is also implied by `BJEquivQuasiStrong A A` via Proposition 3.2 `bjEquivQuasiStrong_of_algebra`, so the literal `main.tex` statement follows as well).

## Source & Attribution

- **Title**: *On relationship among three types of Birkhoff-James orthogonality*
- **Author(s)**: Soumitra Daptari, Koki Igarashi, Jumpei Nakamura, Ryotaro Tanaka
- **Copyright**: Copyright © 2025 Soumitra Daptari, Koki Igarashi, Jumpei Nakamura, Ryotaro Tanaka (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2511.15086 (`arXiv:2511.15086v1`); arXiv math.FA (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Verification Status

All compiled definitions, lemmas, propositions, theorems, corollaries, structural implications,
and open-problem statements from `main.tex` (`arXiv:2511.15086v1`)
are formalized inside `namespace Papers.arxiv_2511_15086` on canonical `Mathlib`, `TauCeti`,
and `PaperLib` carriers (`CStarModule Aᵐᵒᵖ M`, `TauCeti.stateSpace A`,
`extremePoints ℝ (TauCeti.stateSpace A)`, `ContinuousLinearMap.compactTwoSidedIdeal ℂ H`,
`Unitization ℂ`, `TwoSidedIdeal A`, and `IsPrimeRing A`) under standard Lean axioms.

## Theorem & Definition Inventory

| Source (`main.tex`) | Lean Declaration (`Papers.arxiv_2511_15086.*`) | Module |
|:--- |:--- |:--- |
| Definition 1.1 | `BirkhoffJamesOrthogonal` | `Defs.lean` |
| Definition 1.2 (Strong BJ orthogonality) | `StrongBirkhoffJamesOrthogonal` | `Defs.lean` |
| Definition 1.3 (Quasi-strong BJ orthogonality) | `QuasiStrongBirkhoffJamesOrthogonal` | `Defs.lean` |
| Section 1 implication chain $\perp_{BJ}^s \Rightarrow \perp_{BJ}^q \Rightarrow \perp_{BJ}$ | `strongBirkhoffJamesOrthogonal_imp_quasiStrong`, `quasiStrongBirkhoffJamesOrthogonal_imp_birkhoffJames`, `strongBirkhoffJamesOrthogonal_imp_birkhoffJames` | `Defs.lean` |
| Section 2 fullness & inner product | `cstarInner`, `IsFullCStarModule`, `isFullCStarModule_self` | `Defs.lean` |
| Section 3 inner-product reductions | `birkhoffJamesOrthogonal_iff_cstarInner`, `quasiStrongBirkhoffJamesOrthogonal_iff_cstarInner` | `Defs.lean` |
| Theorem 3.1 | `bjEquivStrongQuasiStrong_iff_isMulCommutative` | `Commutative.lean` |
| Proposition 3.2 | `bjEquivQuasiStrong_of_algebra`, `bjEquivQuasiStrong_compactOperators` | `PureStateDichotomy.lean` |
| Lemma 3.3 | `mem_extremePoints_stateSpace_restrict_of_norm_eq_one` | `Prime.lean` |
| Lemma 3.4 | `pullbackFunctional_eq_zero_or_eq_zero_of_inf_eq_bot` | `Prime.lean` |
| Theorem 3.5 | `isPrimeRing_of_bjEquivQuasiStrong` | `Prime.lean` |
| Corollary 3.6 (Arambašić–Rajić, 2015) | `bjEquivStrong_iff_nonempty_nonUnitalStarAlgEquiv_complex`, `bjEquivStrong_iff_nonempty_starAlgEquiv_complex` | `Prime.lean` |
| Section 4 pure-state dichotomy (i)–(iii) | `exists_vector_state_of_ultraweak_continuous`, `vanish_compactTwoSidedIdeal_of_singular`, `pure_state_dichotomy_compactOperators_le` | `PureStateDichotomy.lean` |
| Theorem 4.1 | `bjEquivQuasiStrong_iff_eq_compactOperators` | `CompactAndDichotomy.lean` |
| Theorem 4.2 (carrier form) | `bjEquivQuasiStrong_unitization_compactIdealCarrier_of_not_separable` | `UnitizedCompactsThm.lean` |
| Theorem 4.2 | `bjEquivQuasiStrong_unitization_compactOperators_of_not_separable` | `UnitizedCompactsCor.lean` |
| Corollary 4.3 | `bjEquivQuasiStrong_unitization_compactOperators_iff_not_separable` | `UnitizedCompactsCor.lean` |
| Section 4 $C^*$-algebra hierarchy & examples | `isElementaryCStarAlgebra_imp_isSimpleCStarAlgebra`, `isSimpleCStarAlgebra_imp_isPrimitiveCStarAlgebra`, `isPrimitiveCStarAlgebra_imp_isPrimeRing`, `not_isSimpleCStarAlgebra_unitization_compactOperators`, `isPrimitiveCStarAlgebra_unitization_compactOperators` | `UnitizedCompactsCor.lean` |
| Open Problems 4.4 & 4.5 | `SimpleImpliesBJEquivQuasiStrongProblem`, `BJEquivQuasiStrongImpliesPrimitiveProblem` | `UnitizedCompactsCor.lean` |
