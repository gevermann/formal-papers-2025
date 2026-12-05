# Generative Logic: A Deterministic Reasoning Engine (`arXiv:2508.00017`)

Lean 4 formalization of the mathematical and logical core of Nikolai Sergeev, *"Generative Logic: A Deterministic Reasoning Engine"* (TeX title: *"Generative Logic: A New Computer Architecture for Deterministic Reasoning and Knowledge Generation"*), `arXiv:2508.00017`.

## Source & Attribution

- **Title**: *Generative Logic: A Deterministic Reasoning Engine*
- **Author(s)**: Nikolai Sergeev
- **Copyright**: Copyright © 2025 Nikolai Sergeev (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2508.00017 (`arXiv:2508.00017`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Overview

The source preprint (`main.tex`, 807 compiled lines) is a system-architecture description and Peano-arithmetic case study containing no formal `\begin{theorem}` environments. This formalization faithfully models and proves, strictly under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), every mathematical definition, MPL code listing, and logical/algorithmic claim stated in the compiled text (Abstract, Sections 2–4, and Conclusion), reusing canonical upstream carriers from `Mathlib`, `Cslib`, and `CslibFrontier`. Empirical timing measurements (Table 1), conceptual ASIC/SRAM/AXI4 hardware sketches (§3.6.4), HTML visualization (§3.7), and future-work discussion (§6–§7) are non-theorem engineering material and are outside the formalization scope.

## Modules and Source Correspondence

| Module | Source section (`main.tex`) | Key Lean declarations (`Papers.arxiv_2508_00017.*`) |
| :--- | :--- | :--- |
| `MPL.lean` | §3.2.1, §3.2.3 (L228–232, L246–248) | `DefSetType`, `unify_ne_of_strictOccursIn`, `no_unify_self_pow_prod`, `no_surjection_to_pow_prod`, `mpl_type_nonvacuity_witness` |
| `MPL.lean` | §3.2.2 (L233–245) | `mplBoolOps`, `mplBoolOps_functionallyComplete`, `LogicalEntity`, `LogicalEntity.realize_imp`, `LogicalEntity.realize_existsLE`, `LogicalEntity.realize_boundedExists`, `LogicalEntity.realize_ofBoundedFormula`, `LogicalEntity.realize_toBoundedFormula` |
| `PeanoMPL.lean` | §3.2.4 Listing 1 (L250–282) | `IsMPLFunction`, `IsMPLBinOp`, `isMPLFunction_iff_exists_unique_fn`, `isMPLBinOp_iff_exists_unique_fn` |
| `PeanoMPL.lean` | §3.2.4 Listing 2, Abstract, §3.5.1, §8 (L142, L285–380, L422, L681–684) | `IsMPLNaturalNumbers`, `SatisfiesInduction`, `nat_satisfies_isMPLNaturalNumbers`, `nat_satisfies_induction`, `exists_unique_iso_nat_of_mplNat`, `add_assoc_of_mplNat`, `add_comm_of_mplNat`, `zero_add_eq_add_zero_of_mplNat`, `mul_assoc_of_mplNat`, `mul_comm_of_mplNat`, `left_distrib_of_mplNat`, `right_distrib_of_mplNat` |
| `PeanoMPL.lean` | §3.2.4 Listing 2 independence note (L287–380) | `nsSucc`, `nsAdd`, `nsMul`, `nonstandard_satisfies_listing2`, `listing2_independent_of_arithmetic_laws` |
| `ConjecturePipeline.lean` | §2 item 2, §3.3 (L170, L382–398) | `regularizedImp`, `evalProp`, `nd_sound`, `nd_imp_swap`, `nd_regularizedImp_perm`, `normalizePremises`, `normalizePremises_eq_of_perm`, `normalizePremises_idem`, `normalizePremises_lex_min`, `evalProp_normalizeConjecture_iff`, `nd_normalizeConjecture_equiv` |
| `ConjecturePipeline.lean` | §3.3 item 3 (L394) | `IsAcyclic`, `IsTopologicalRank`, `isAcyclic_iff_exists_topologicalRank` |
| `ConjecturePipeline.lean` | §2 item 3, §3.4 (L172, L399–415) | `ceFilter_sound_nd`, `ceFilter_preserves_valid`, `conjecturePipeline_nonvacuity_witness` |
| `LogicBlockEngine.lean` | §3.1, §3.6.2 (L191–212, L450–457) | `HashRule`, `stepOp`, `iterStep`, `deductiveClosure`, `deductiveClosure_sound`, `deductiveClosure_eq_iUnion_iterStep`, `peekAndPruneEmit_eq_exhaustiveEmit` |
| `LogicBlockEngine.lean` | §3.5, §3.6.1 (L421–449) | `chainExecute`, `chainExecute_eq_deductiveClosure_union`, `chainExecute_sound`, `prefixTree_sharing_equiv` |
| `LogicBlockEngine.lean` | §3.6.2 (L459) | `FiresAtBlock`, `existsUnique_firesAtBlock_of_nonempty`, `not_firesAtBlock_nil` |
| `LogicBlockEngine.lean` | §3.6.3 (L461–464) | `contradiction_block_sound_semantic`, `contradiction_block_sound_nd` |
| `LogicBlockEngine.lean` | §2 item 6, §3.7, §5.1 (L181, L480–507, L611) | `ProofNode`, `ValidProofGraph`, `validProofGraph_replay_sound`, `iterStep_exists_validProofGraph`, `section3_transitivity_witness` |

## Upstream Libraries Reused

- **`Mathlib`**: `FirstOrder.Language` / `BoundedFormula` / `Realize` (`Mathlib.ModelTheory.Semantics`), `OrderHom.lfp` (`Mathlib.Order.FixedPoints`), `Relation.TransGen` (`Mathlib.Logic.Relation`), `Function.cantor_surjective` (`Mathlib.Logic.Function.Basic`), `Equiv`, `List.mergeSort`, `List.Perm`, `Finset`.
- **`Cslib`**: `Cslib.Logic.PL.Proposition`, `Cslib.Logic.PL.CPL`, `Cslib.Logic.PL.NaturalDeduction.Derivation`, `Equiv`, `byContra`, and `Cslib.Logic.InferenceSystem.DerivableIn` (`Cslib.Logics.Propositional.NaturalDeduction.Lemmas`).
- **`CslibFrontier`**: `Cslib.Logic.BooleanClone.FunctionallyComplete`, `PostCriterion`, `notOp`, `andOp`, and `functionallyComplete_iff` (`CslibFrontier.Logics.BooleanClone.Post`).

## Formalization Notes

1. **Absence of formal theorem environments in source (`main.tex:1-807`, `arXiv:2508.00017`)**: The preprint presents its architecture and case study in prose and two MPL code listings rather than formal theorem/proof environments. Each Lean module formalizes the mathematical and logical properties underlying the prose descriptions and listings while omitting non-mathematical hardware/HTML/benchmark material.
2. **Peano induction omitted in Listing 2 (`main.tex:287-380`, `arXiv:2508.00017`)**: Listing 2 (`NaturalNumbers[N,i0,i1,s,+,*]`) lists the zero, one, successor, injectivity, and recursive addition/multiplication axioms in MPL, but does not include an induction axiom; the text later notes that GL supports proof by induction / recursion as a reasoning strategy (`main.tex:463, 504`). We transcribe all 11 conjuncts of Listing 2 verbatim as `IsMPLNaturalNumbers` and prove:
   - Once Peano induction (`SatisfiesInduction`) is added, every model of Listing 2 is uniquely isomorphic to `ℕ` (`exists_unique_iso_nat_of_mplNat`) and satisfies all six foundational arithmetic laws cited in the Abstract and Conclusion (`add_assoc_of_mplNat`, `add_comm_of_mplNat`, `mul_assoc_of_mplNat`, `mul_comm_of_mplNat`, `left_distrib_of_mplNat`, `right_distrib_of_mplNat`, as well as `0 + n = n + 0` from `main.tex:422`).
   - Without induction, Listing 2 alone does not entail these laws: `nonstandard_satisfies_listing2` and `listing2_independent_of_arithmetic_laws` construct a concrete model on `ℕ ⊕ ℤ` satisfying all 11 conjuncts of `IsMPLNaturalNumbers` verbatim in which commutativity of `+`, commutativity of `*`, associativity of `*`, and right distributivity all fail.
3. **Binary-operation macro `fXYZ` (`main.tex:317, 348`, `arXiv:2508.00017`)**: Listing 2 references `fXYZ[+,N,N,N]` and `fXYZ[*,N,N,N]` without printing a separate listing for `fXYZ`. We formalize `IsMPLBinOp` directly by analogy with Listing 1 `fXY` (`IsMPLFunction`) and verify its exact characterization as the graph of a unique binary operation (`isMPLBinOp_iff_exists_unique_fn`).
4. **Nonempty-key side condition in local-LE partitioning (`main.tex:459`, `arXiv:2508.00017`)**: Section 3.6.2 states that requiring every hash key to contain at least one locally generated LE guarantees that any inference is computed in a unique Logic Block. This holds for every nonempty premise key (`existsUnique_firesAtBlock_of_nonempty`), whereas a 0-premise rule (`key = []`) contains no element and hence satisfies `¬ FiresAtBlock F i []` at every block (`not_firesAtBlock_nil`).
