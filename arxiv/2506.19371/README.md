# `SL(2, ℤ)`, Three-Strand Braids, the Modular Torus, and `Aut⁺(F₂)`

Formalization in Lean 4 (`v4.36.0`) of Alexis Marin (after Emil Artin and Jacob Nielsen),
*"$SL(2, \mathbb{Z})$, les tresses à trois brins, le tore modulaire et $Aut^{+}(F_{2})$"*
(`arXiv:2506.19371v1`, French original, submitted 2025-11-02).

## Source & Attribution

- **Title**: *"$SL(2, \mathbb{Z})$, les tresses à trois brins, le tore modulaire et $Aut^{+}(F_{2})$"*
- **Original Language**: French (formalized with idiomatic English Lean identifiers, docstrings, and documentation while preserving exact 1:1 correspondence with the original French section and theorem labels).
- **Author(s)**: Alexis Marin
- **Copyright**: Copyright © 2025 Alexis Marin (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2506.19371 (`arXiv:2506.19371v1`); arXiv math.GR (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` (`## Formalization Notes`) are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

- **Root namespace**: `Papers.arxiv_2506_19371` (entrypoint module `Papers.arxiv_2506_19371`).

## Formalization Notes

Two localized wording and completeness discrepancies appear in Appendix D *coCorollaire (ii)* (`Artin-Cerf-Nielsen_pour_92_de_Po-latex.tex:3029-3040`, `arXiv:2506.19371v1`), where the source states that every equal-order lift into `Aut⁺(F₂)` of an element of order `2`, `3`, or `4` in `GL(2, ℤ)` is conjugate respectively to `σ`, `δ`, `ιδ`, `ζ`, or `ι` (listing five representatives):

1. **Subgroup wording (`Aut⁺(F₂)` vs `Aut(F₂)`) (`Artin-Cerf-Nielsen_pour_92_de_Po-latex.tex:3029-3031`)**: Elements of `Aut⁺(F₂)` project via `autAbelianHom` to matrices of determinant `+1` (`SL(2, ℤ)`). Consequently, the order-`2` reflections `matD = [[0, 1], [1, 0]]` and `matSD = [[-1, 0], [0, 1]]` in `GL(2, ℤ)` have determinant `-1` and admit no lift into `AutPlusF2`. Disproved unconditionally under standard Lean axioms in `Papers.arxiv_2506_19371.appendixD_cocorollary_part_ii_autPlusF2_lift_false` ([AutFullTorsion.lean](Papers/arxiv_2506_19371/AutFullTorsion.lean)).
2. **Omitted sixth torsion conjugacy class in `Aut(F₂)` (`Artin-Cerf-Nielsen_pour_92_de_Po-latex.tex:3032-3040`)**: Even after reading `Aut⁺(F₂)` as the intended group `Aut(F₂)`, the five-element list `{sigmaAut, deltaAut, iotaAut * deltaAut, zetaAut, iotaAut}` misses a sixth nontrivial torsion conjugacy class: `sdConjAut = MulAut.conj genU * (iotaAut * deltaAut)`, mapping `(u, v) ↦ (u⁻¹, u v u⁻¹)`. It has order `2` in `Aut(F₂)`, projects to `matSD` (order `2` in `GL(2, ℤ)`), and is not conjugate in `Aut(F₂)` to `iotaAut * deltaAut` (nor to any of the other four representatives): any conjugator between `sdConjAut` and `iotaAut * deltaAut` would project to a diagonal matrix `(±1, ±1)`, yielding `w⁻¹ τ(w) = ε(u)` whose first abelianization coordinate is even on the left (`0` or `±2a`) and odd (`±1`) on the right. Disproved unconditionally in `Papers.arxiv_2506_19371.appendixD_cocorollary_part_ii_five_reps_incomplete` and `Papers.arxiv_2506_19371.sdConjAut_not_isConj_iotaAut_mul_deltaAut`, with pairwise non-conjugacy in `Papers.arxiv_2506_19371.autF2_six_torsion_reps_pairwise_not_isConj` and sharp repaired classifications in `Papers.arxiv_2506_19371.appendixD_cocorollary_autF2_isConj`, `Papers.arxiv_2506_19371.appendixD_cocorollary_autF2_orderOf_mem`, `Papers.arxiv_2506_19371.appendixD_cocorollary_autF2_no_order_six`, and `Papers.arxiv_2506_19371.appendixD_cocorollary_autF2_lift_by_order`.

## Refuted Key Results

- **Appendix D Corollary ii (Artin-Cerf-Nielsen_pour_92_de_Po-latex.tex:3029)**: `arXiv:2506.19371v1`, *coCorollaire (ii)* literal `Aut⁺(F₂)` lift claim — refuted by `Papers.arxiv_2506_19371.appendixD_cocorollary_part_ii_autPlusF2_lift_false` (determinant-`-1` order-`2` reflections `matD, matSD ∈ GL(2, ℤ)` admit no lift into `AutPlusF2`).
- **Appendix D Corollary ii (Artin-Cerf-Nielsen_pour_92_de_Po-latex.tex:3032)**: `arXiv:2506.19371v1`, *coCorollaire (ii)* five-representative torsion list `{σ, δ, ιδ, ζ, ι}` in `Aut(F₂)` — refuted by `Papers.arxiv_2506_19371.sdConjAut_not_isConj_iotaAut_mul_deltaAut` and `Papers.arxiv_2506_19371.appendixD_cocorollary_part_ii_five_reps_incomplete` (`sdConjAut = MulAut.conj genU * (iotaAut * deltaAut)` has order `2`, lifts `matSD`, and is not conjugate in `Aut(F₂)` to `iotaAut * deltaAut` or any of the other four representatives; sharply repaired with six nontrivial torsion conjugacy classes in `Papers.arxiv_2506_19371.appendixD_cocorollary_autF2_isConj` and `Papers.arxiv_2506_19371.appendixD_cocorollary_autF2_lift_by_order`; line `3042` holds as `Papers.arxiv_2506_19371.appendixD_cocorollary_autF2_no_order_six`).

**Downstream results not formalized (depend on refuted Appendix D *coCorollaire (ii)* wording)**: None (no later claim in the paper relies on the un-repaired wording).

## Module Map

| Module | Paper Section | Key Formalized Results |
| :--- | :--- | :--- |
| [AmalgamatedSemidirect.lean](Papers/arxiv_2506_19371/AmalgamatedSemidirect.lean) | Appendix E (`L3106–3280`) | `AmalgamatedSemidirectProduct`, homomorphism criterion, universal property, subgroup realization (`amalgamatedSemidirectMulEquivSup`), `QuaternionGroup` witness |
| [BraidArtinPresentation.lean](Papers/arxiv_2506_19371/BraidArtinPresentation.lean) | Intro Footnote 1 & §1 (`L219–240, 284–285, 360, 483–542`) | Generators `matA`, `matB`, `matS`; `braid3ToSL2Z` with kernel `⟨s⁴⟩`; `B₃ / ⟨s⁴⟩ ≃* SL(2, ℤ)`; `B₃ / ⟨s²⟩ ≃* PSL(2, ℤ)`; `Z(PSL(2, ℤ)) = ⊥` and `Z(B₃) = ⟨s²⟩`; `sl2zToBraid3ModCenter : SL(2, ℤ) →* B₃ / Z(B₃)` and `psl2zEquivBraid3ModCenter`; 2-generator presentations; cyclic abelianizations of orders `12` and `6` |
| [PillowOrbifold.lean](Papers/arxiv_2506_19371/PillowOrbifold.lean) | §1 & Appendix A Part 1 (`L362–448, 685–691, 730–789`) | Gaussian lattice `GaussianLattice`, torus `IntegerTorus = ℂ / 𝔊`, pillow orbifold `PillowSphere = 𝕋 / {±1}`, 2-torsion `{∞, p, n, m}`, `SL(2, ℤ)`/`PSL(2, ℤ)` actions, circle permutations under `matA` and `matB` |
| [PillowWeierstrass.lean](Papers/arxiv_2506_19371/PillowWeierstrass.lean) | Appendix A Part 2 (`L677–790`) | Gaussian Weierstrass `℘` symmetries, zero locus `℘⁻¹(0) = m + 𝔊`, full bijection `pillowWeierstrassPEquiv : PillowSphere ≃ OnePoint ℂ`, exact half-axis images, transported modular action |
| [DerivedModularTorus.lean](Papers/arxiv_2506_19371/DerivedModularTorus.lean) | §2 (`L546–673`) | Commutator subgroup `SL(2, ℤ)'`, `derivedSeq` (`fₙ`), modular torus fundamental domain `⋃_{n=0}^5 ℬ_n` and side pairings (`matA_neg_six_smul_left_side`, `derivedSeq_smul_arc`), `[PSL(2, ℤ) : PSL(2, ℤ)'] = 6`, `-I ∉ SL(2, ℤ)'`, `FreeGroup (Fin 2) ≃* commutator SL(2, ℤ)` |
| [BraidFreeGroupRep.lean](Papers/arxiv_2506_19371/BraidFreeGroupRep.lean) | Appendix B Part 1 (`L250–258, 801–935, 1099–1113, 1202–1266`) | `braid3ToAutF2 : B₃ →* Aut(F₂)` injectivity, `AutPlusF2`, `nielsenSubgroupH = Int(F₂) ⊔ Ψ(B₃) ≃* Int(F₂) ⋊_{Y} B₃`, Remark (2) rank-3 failure, Remark (3) `PreservesCommConj`/`FixesComm` |
| [NielsenMainLemma.lean](Papers/arxiv_2506_19371/NielsenMainLemma.lean) | Appendix B Part 2 (`L949–1097, 1280, 1300–2013`) | `wordLen`, `IsCyclicallyReducedWord`, `endSize`, `IsMinimalInDoubleCoset`, `SubstDecomp`, Affirmations 1–2, Complement 1, and `appendixB_main_lemma` |
| [NielsenTheorem.lean](Papers/arxiv_2506_19371/NielsenTheorem.lean) | Appendix B Part 3 & Intro (`L262–276, 1125–1200, 1268–1296, 1422–1644`) | `surjective_end_freeGroup2_bijective`, Hopfian remark `surjective_end_freeGroup_bijective`, `autPlusF2_eq_nielsenSubgroupH`, `amalgamatedSemidirectEquivAutPlusF2`, `ker_autAbelianHom_fin2_eq_innerAut`, `mem_autPlusF2_range_iff_preservesCommConj`, `mem_braid3Range_iff_fixesComm`, `introduction_nielsen_theorem` |
| [BraidNormalForm.lean](Papers/arxiv_2506_19371/BraidNormalForm.lean) | Appendix C Part 1 (`L2051–2324, 2456–2473, 2502–2504`) | Positive normal form in `B₃`, uniqueness off `⟨s⟩`, `appendixC_corollary`, `appendixC_complement_case_one`..`four`, 7 torsion classes and classification in `SL(2, ℤ)` |
| [AutPlusTorsion.lean](Papers/arxiv_2506_19371/AutPlusTorsion.lean) | Appendix C Part 2 (`L2326–2455, 2474–2881`) | Semidirect formulas (i)–(iii), torsion automorphisms `σ, ι, ζ`, symmetric presentation `F₂ = ⟨ℤ/3ℤ \mid (i-1)i(i+1)⟩`, Affirmation, and 5 torsion conjugacy classes in `Aut⁺(F₂)` (no order `6`) |
| [DihedralBraidFullAut.lean](Papers/arxiv_2506_19371/DihedralBraidFullAut.lean) | Appendix D Part 1 (`L2887–3001`) | Dihedral braid group `DihedralBraid3 = B₃ ⋊ Δ`, presentation, faithful `dihedralBraid3ToAutF2 : DB₃ →* Aut(F₂)`, and Nielsen's Theorem' (i)–(iv) (`mem_autF2_iff_preservesCommSignedConj`, `mem_dihedralBraid3Range_iff_preservesCommSigned`) for `Aut(F₂)` |
| [AutFullTorsion.lean](Papers/arxiv_2506_19371/AutFullTorsion.lean) | Appendix D Part 2 (`L3010–3047`) | Six torsion conjugacy classes in `GL(2, ℤ)` and `Aut(F₂)`, nonexistence of order `6` in `Aut(F₂)`, source statement disproofs, and sharp equal-order lift classification |

## 1:1 Correspondence with Original French Labels

| Source Section & French Label (`Artin-Cerf-Nielsen_pour_92_de_Po-latex.tex`) | Lean Declarations |
| :--- | :--- |
| Intro Footnote 1 (`L219–240`: `PSL(2, ℤ) = B₃ / ⟨s²⟩`, `Z(B₃) = ⟨s²⟩`) | `quotientFullTwistEquivPSL2Z_marin`, `center_psl2z_eq_bot`, `center_braidGroup3_eq_zpowers_fullTwist` |
| Intro *Théorème* (`L262–276`) & Presentation `(𝔄)` (`L284–285`) | `introduction_nielsen_theorem`, `quotientFullTwistSqEquivSL2Z` |
| §1 (`L360–542`: `SL(2, ℤ) → B₃ / Z`, orbifold `𝕊 = 𝕋 / {±1}`, `σ : B₃ → SL(2, ℤ)`, abelianizations) | `sl2zToBraid3ModCenter`, `ker_sl2zToBraid3ModCenter`, `psl2zEquivBraid3ModCenter`, `PillowSphere`, `sl2ActPillow`, `braid3ToSL2Z`, `ker_braid3ToSL2Z_eq_zpowers_fullTwist_sq`, `presentedSL2ZEquiv`, `presentedPSL2ZEquiv`, `abelianizationSL2ZEquiv`, `abelianizationPSL2ZEquiv` |
| §2 (`L546–673`: `SL(2, ℤ)'`, `fₙ`, hexagon `⋃_{n=0}^5 ℬ_n` & side pairings, free of rank `2`) | `derivedSeq`, `modularTorusHexagon`, `matA_neg_six_smul_left_side`, `derivedSeq_smul_arc`, `exists_smul_mem_modularTorusHexagon`, `index_commutator_psl2z`, `neg_one_notMem_commutator_sl2z`, `freeGroup2EquivCommutatorSL2Z` |
| App. A (`L677–790`: *Description de `𝕋 / {±I}`*, Weierstrass `℘`) | `gaussianWeierstrassP`, `pillowWeierstrassPEquiv`, `image_pillowWeierstrassP_pillowCircleT`..`DiagMinus`, `sl2ActOnePoint_matA_halfAxisRight`..`matB_halfAxisUp` |
| App. B *Proposition* (`L827–848`) & *Définition* (`L1099–1113`) | `braid3ToAutF2`, `braid3ToAutF2_injective`, `endAbelianMat`, `autAbelianHom`, `IsDirectEnd`, `AutPlusF2` |
| App. B *Théorème (de Nielsen, 1917)* (i)–(iv) (`L1124–1171`) | `surjective_end_freeGroup2_bijective`, `autPlusF2_eq_nielsenSubgroupH`, `amalgamatedSemidirectEquivAutPlusF2`, `ker_autAbelianHom_fin2_eq_innerAut`, `mem_autPlusF2_range_iff_preservesCommConj`, `mem_braid3Range_iff_fixesComm` |
| App. B *Remarques* (1)–(4) (`L1174–1296`) | `surjective_end_freeGroup_bijective`, `remarkTwoAut3_notMem_innerAut`, `fixesComm_of_mem_braid3Range`, `preservesCommConj_of_mem_nielsenSubgroupH`, `commute_commUV_iff_mem_zpowers` |
| App. B *Définitions* (`L1308–1396`), *Lemme* (`L1398`), *Affirmation 1* (`L1668`), *Complément 1* (`L1719`), *Affirmation 2* (`L1794`) | `endSize`, `IsAdmissibleEnd`, `IsMinimalInDoubleCoset`, `SubstDecomp`, `appendixB_main_lemma`, `affirmation_one`, `complement_one_caseI`, `complement_one_caseII`, `affirmation_two` |
| App. C *Proposition* (`L2051`), *Définition* (`L2174`), *Corollaire* (`L2182`), *Complément* (i)–(iv) (`L2211`) | `exists_braid3NormalEval`, `braid3NormalEval_unique_of_notMem_zpowers`, `IsMinimalBraid3NormalForm`, `appendixC_corollary`, `appendixC_complement_case_one`..`four` |
| App. C *Formules* (i)–(iii) (`L2326`), *Remarque* (`L2373`), *Affirmation* (`L2714`), *coCorollaire* (i)–(ii) (`L2456–2504`) | `mulAut_mul_conj_eq`, `mulAut_conj_mul_semidirect`, `mulAut_conj_semidirect_conj`, `sigmaAut`, `iotaAut`, `zetaAut`, `appendixC_affirmation`, `appendixC_cocorollary_sl2z_isConj`, `appendixC_cocorollary_autPlusF2_isConj`, `appendixC_cocorollary_autPlusF2_lift_by_order` |
| App. D *Définition* (`L2902`), *Proposition* (`L2919`), *Théorème' (de Nielsen, 1917)* (i)–(iv) (`L2957`) | `DihedralBraid3`, `presentedDB3Equiv`, `dihedralBraid3ToAutF2`, `dihedralBraid3ToAutF2_injective`, `nielsen_prime_part_i`, `nielsen_prime_part_ii_sup`, `amalgamatedSemidirectEquivAutF2`, `nielsen_prime_part_iii`, `mem_autF2_iff_preservesCommSignedConj`, `mem_dihedralBraid3Range_iff_preservesCommSigned` |
| App. D *coCorollaire* (i)–(ii) (`L3010–3047`) | `appendixD_cocorollary_gl2z_isConj`, `appendixD_cocorollary_autF2_isConj`, `appendixD_cocorollary_autF2_lift_by_order` (plus disproofs of source wording in `## Formalization Notes` and `## Refuted Key Results`) |
| App. E *Proposition* (`L3106`), *Lemme* (`L3191`), *Définition* (`L3197`), *Corollaire* (`L3224`) | `semidirectMulEquivSup`, `amalgAntiDiagHom_range_normal`, `AmalgamatedSemidirectProduct`, `amalgamatedSemidirectMulEquivSup`, `quaternionGroupEquivAmalg` |
