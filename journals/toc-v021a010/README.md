# On Independent Sets, 2-to-2 Games and Grassmann Graphs (`toc-v021a010`)

Lean 4 (`v4.36.0`) formalization of Subhash Khot, Dor Minzer, and Muli Safra, *On Independent
Sets, 2-to-2 Games and Grassmann Graphs* (Theory of Computing 21(10), 2025,
`doi:10.4086/toc.2025.v021a010`), proved entirely under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`) with zero `sorry`s and zero custom or megatheorem axioms.

## Source & Attribution

- **Title**: *On Independent Sets, 2-to-2 Games and Grassmann Graphs*
- **Author(s)**: Subhash Khot, Dor Minzer, Muli Safra
- **Copyright**: Copyright © Subhash Khot, Dor Minzer, Muli Safra (retained under CC BY 3.0).
- **Source**: `toc-v021a010`; DOI: https://doi.org/10.4086/toc.2025.v021a010; Theory of Computing
- **Source Paper License**: Creative Commons Attribution 3.0 Unported (CC BY 3.0) (https://creativecommons.org/licenses/by/3.0/, legal code: https://creativecommons.org/licenses/by/3.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Sections 5–6 of CC BY 3.0; see https://creativecommons.org/licenses/by/3.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Conditional Hypotheses

- **Explicit conjecture/preprint hypotheses (not kernel axioms):**
  - `Papers.toc_v021a010.MainHypothesis` (Hypothesis 2.5, Grassmann graph hypothesis): passed as an explicit `Prop` hypothesis to Theorem 1.8 (`main_theorem_1_8`), Corollary 1.9 (`corollary_1_9_*`), and Claim C.1 (`mainHypothesis_implies_sideConditionHypothesis`).
  - `Papers.toc_v021a010.ConnectedComponentConjecture` (Hypothesis 2.7, large connected component hypothesis): passed as an explicit `Prop` hypothesis to the Section 6 implication (`connectedComponentHypothesis_implies_mainHypothesis_one`).
  - `Papers.toc_v021a010.TransitiveTwoToTwoConjecture` (Conjecture 1.6, Transitive 2-to-2 Games Conjecture): passed as an explicit `Prop` hypothesis to Theorem 1.7 (`transitiveTwoToTwoConjecture_implies_gapIS_npHard`) and the Vertex Cover hardness theorem (`transitiveTwoToTwoConjecture_implies_gapVertexCover_npHard`), and proved as a consequence of `MainHypothesis` in `corollary_1_9_conjecture_1_6`.

## Overview & Module Structure

All declarations live inside `namespace Papers.toc_v021a010` and are exported through the
umbrella module `Papers/toc-v021a010.lean`. Upstream complexity, PCP, parallel repetition, and
probabilistic machinery are reused directly from `Mathlib`, `Cslib`, and `CslibFrontier` (including
`Cslib.Complexity.GapExactThreeLin_npHard`, `Cslib.Complexity.GapVertexCover`,
`Cslib.PCP.TwoProverGame`, and `Cslib.PCP.ParallelRepetition`).

| Module | Contents |
| :--- | :--- |
| `Defs.lean` | Core definitions (§1–§2): `GapIS`, `IsDToDRel`, `DToDConjecture`, `UniqueGamesConjecturePaper`, `IsTransitiveTwoToTwo`, `HasJDColoring`, `GapTransitiveTwoToTwo`, `TransitiveTwoToTwoConjecture`, `IsRegularThreeLin`, `GapRegularThreeLin`, `grassmannGraph`, `MainHypothesis`, `ConnectedComponentConjecture`, `SmallSetExpanderConjecture`, `SideCondition`, `sideGrassmannGraph`, `SideConditionConjecture`. |
| `BiasedFriedgut.lean` | Appendix A (§A.2): `p`-biased Fourier analysis, `p`-biased Bonami–Beckner hypercontractivity (Theorem A.6), and `p`-biased Friedgut Junta Theorem (Theorem A.9). |
| `ProjectionParallelRep.lean` | Rao's answer-size-independent parallel repetition theorem for projection games (`proj_value_pow_le_of_value_le`), extending `CslibFrontier.Computability.PCP.ParallelRepetition`. |
| `GrassmannCounting.lean` | Gaussian integers/binomials (`qNum`, `qBinom`), Fact 2.1(1)–(2) (vertex count and degree), Fact 2.2 (`zoomEquiv`), and Facts C.4–C.6. |
| `GrassmannSpectrum.lean` | Fact 2.1(3): exact Grassmann graph eigenvalues and multiplicities. |
| `GrassmannSubspaceExample.lean` | §2.2.1–2.2.2 subspace counterexample (`j ≥ 3`), Theorem 2.6, and §C.2 Blinovsky list-decoding bound (`card_zoomAgreement_ge_le`). |
| `GrassmannSideCondition.lean` | Claim C.1 and §C.1: `mainHypothesis_implies_sideConditionHypothesis` (Hypothesis 2.5 implies Hypothesis 2.12). |
| `LinearityTestCore.lean`, `LinearityTest.lean`, `LinearityTestSection6.lean` | Appendix B (`subspaceLinearityTest_soundness`, Theorem B.1), Lemma B.3, Claim C.2, Lemma C.3, and Section 6 (`connectedComponentHypothesis_implies_mainHypothesis_one`). |
| `KneserJunta.lean`, `TwoToTwoToISCore.lean`, `TwoToTwoToIS.lean`, `VertexCoverHardness.lean` | Appendix A Kneser graph junta analysis (Lemmas A.3, A.4, A.13; Claims A.7, A.10, A.11), Theorem 1.7 (`transitiveTwoToTwoConjecture_implies_gapIS_npHard`), and Vertex Cover / fractional Vertex Cover reductions. |
| `RegularThreeLinStage1.lean`, `RegularThreeLinSoundness.lean`, `RegularThreeLin.lean` | Section 3.2 & Theorem 3.1 (`regularThreeLin_npHard`): polynomial-time expander regularization and 5-regular padding of exact 3-Lin instances. |
| `OuterPCP.lean` | Sections 3.1, 3.3, 3.4 & Remark 3.2: Equation-vs-Variable game, smooth advice game `G_{β, q}`, and exponential parallel repetition soundness (`smoothAdviceGame_pow_value_le`). |
| `CoveringCore.lean`, `CoveringProperty.lean` | Section 4.4: covering distributions `𝒬`, `𝒬'`, `ℒ_Q`, `ℒ'_Q`, Lemma 4.6 (`dist_coveringDist_le`), and Lemma 4.7 (`expect_dist_coveringDistCond_le`). |
| `MainReductionAlgebra.lean`, `MainReductionConstraints.lean`, `MainReductionConstruction.lean` | Sections 4.2, 4.3, and 7: disjoint blow-up `disjointCSP`, legitimate tuples, Lemmas 4.3 & 4.4, Lemmas 7.1 & 7.2, polynomial-time construction `mainReductionGraph`, transitivity (`isTransitiveTwoToTwo_mainReductionGraph`), and completeness (`mainReductionGraph_completeness`). |
| `MainReductionSoundnessCore.lean`, `MainReductionSoundnessAux.lean`, `MainReductionSoundness.lean` | Section 5: Claim 5.2 (`smallProverTable_wellDefined`), posterior distribution identities, and Lemma 5.1 (`mainReduction_soundness_value_ge`). |
| `MainReduction.lean` | Section 4.1 parameter selection, Theorem 1.8 (`main_theorem_1_8`), Corollary 1.9 (`corollary_1_9_*`), and unconditional non-degenerate non-vacuity witnesses. |

## Formalized Results Index

| Paper Reference | Lean Declaration (in `Papers.toc_v021a010`) | Module |
| :--- | :--- | :--- |
| Conjecture 1.2 (UGC) | `UniqueGamesConjecturePaper` (re-export of `Cslib.Complexity.UniqueGamesConjecture`) | `Defs.lean` |
| Def 1.1, Conj 1.3 (`d`-to-`d`) | `IsDToDRel`, `IsDToDGame`, `GapDToDGame`, `DToDConjecture` | `Defs.lean` |
| Def 1.4, Def 1.5, Conj 1.6 | `IsTransitiveTwoToTwo`, `HasJDColoring`, `GapTransitiveTwoToTwo`, `TransitiveTwoToTwoConjecture` | `Defs.lean` |
| Theorem 1.7 | `transitiveTwoToTwoConjecture_implies_gapIS_npHard` | `TwoToTwoToIS.lean` |
| Theorem 1.7 (Vertex Cover) | `transitiveTwoToTwoConjecture_implies_gapVertexCover_npHard`, `polyTimeReducible_gapIS_gapVertexCoverFraction` | `VertexCoverHardness.lean` |
| Theorem 1.8 | `main_theorem_1_8` | `MainReduction.lean` |
| Corollary 1.9 | `corollary_1_9_conjecture_1_6`, `corollary_1_9_gapIS`, `corollary_1_9_vertexCover`, `corollary_1_9_vertexCoverFraction` | `MainReduction.lean` |
| Fact 2.1(1)–(2), Fact 2.2 | `card_grassmannVertex`, `degree_grassmannGraph`, `zoomEquiv`, `card_zoomSet` | `GrassmannCounting.lean` |
| Fact 2.1(3) | `grassmannGraph_eigenvalues` | `GrassmannSpectrum.lean` |
| Hypothesis 2.5, 2.7, 2.10, 2.12 | `MainHypothesis`, `ConnectedComponentConjecture`, `SmallSetExpanderConjecture`, `SideConditionConjecture` | `Defs.lean` |
| §2.2.1–2.2.2, Theorem 2.6 | `subspaceExample_isGrassmannJDAssignment`, `card_zoomAgreement_ge_le` | `GrassmannSubspaceExample.lean` |
| Theorem 3.1 | `regularThreeLin_npHard` | `RegularThreeLin.lean` |
| Remark 3.2, §3.3–3.4 | `smoothAdviceGame`, `smoothAdviceGame_pow_block_value_le`, `smoothAdviceGame_pow_value_le` | `OuterPCP.lean` |
| Lemmas 4.3, 4.4 | `lemma_4_3_dim_sum`, `lemma_4_4_unique_extension` | `MainReductionAlgebra.lean` |
| §4.2–4.3 (Completeness) | `mainReductionGraph`, `computableInPolyTime_mainReductionGraph`, `mainReductionGraph_completeness` | `MainReductionConstruction.lean` |
| Lemmas 4.6, 4.7 | `dist_coveringDist_le`, `expect_dist_coveringDistCond_le`, `covering_cond_good_fraction` | `CoveringProperty.lean` |
| Lemma 5.1, Claim 5.2 | `smallProverTable_wellDefined`, `mainReduction_soundness_value_ge` | `MainReductionSoundnessCore.lean`, `MainReductionSoundness.lean` |
| Section 6 | `connectedComponentHypothesis_implies_mainHypothesis_one` | `LinearityTestSection6.lean` |
| Section 7 (Lemmas 7.1, 7.2) | `lemma_7_1_transitivity_type`, `lemma_7_2_transitivity_comp`, `isTransitiveTwoToTwo_mainReductionGraph` | `MainReductionConstraints.lean`, `MainReductionConstruction.lean` |
| Appendix A (Thm A.6, Thm A.9) | `bernoulliAverage_biasedNoiseOp_pow_four_le`, `biasedFriedgut_junta` | `BiasedFriedgut.lean` |
| Appendix A (Lemmas A.3–A.13) | `KneserJunta` lemmas & claims | `KneserJunta.lean` |
| Appendix B (Thm B.1, Lemma B.3) | `subspaceLinearityTest_soundness` | `LinearityTest.lean` |
| Appendix C (Claim C.1–Fact C.6) | `mainHypothesis_implies_sideConditionHypothesis`, `prob_linearIndependent_ge`, `prob_disjoint_span_ge`, `eq_of_sup_eq_of_disjoint` | `GrassmannSideCondition.lean`, `GrassmannCounting.lean`, `LinearityTestCore.lean` |

## Verification Notes

- All external prerequisites cited by the paper—including `p`-biased Friedgut's junta theorem
  (Appendix A), Rao's answer-size-independent parallel repetition theorem for projection games
  (§3.4), the expander-based 5-regular 3-Lin reduction (§3.2), and the subspace linearity test
  (Appendix B)—are proved completely in Lean 4 under standard Lean axioms.
- Non-vacuity of custom predicates and structures (`IsRegularThreeLin 5`, `IsTransitiveTwoToTwo`,
  `HasJDColoring`, `IsGrassmannJDAssignment`, and `IsGrassmannJDAssignmentWithSide`) is verified
  unconditionally on non-degenerate finite witnesses in `MainReduction.lean`.
