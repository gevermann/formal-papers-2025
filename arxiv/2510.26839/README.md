# Internalizing Extensions in Lattices of Type Theories (`arXiv:2510.26839`)

Lean 4 formalization of the mathematical principles, worked examples, type-theoretic
inconsistencies, core Dependent Calculus of Indistinguishability (DCOI) metatheory, Figure 1
compatibility meet-semilattice, Section 4 propagation and leakage properties, and Section 6.1
Two-Level Type Theory comparisons from Jonathan Chan, *"Internalizing Extensions in Lattices of
Type Theories"* (`arXiv:2510.26839`), proved entirely under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`).

## Source & Attribution

- **Title**: *Internalizing Extensions in Lattices of Type Theories*
- **Author(s)**: Jonathan Chan
- **Copyright**: Copyright © 2025 Jonathan Chan (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2510.26839 (`arXiv:2510.26839`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

The source manuscript (`arXiv:2510.26839`, subtitled *Research Qualifier*) is an expository and
design report containing prose mathematical arguments, worked typing derivations, a compatibility
graph (Figure 1), and six inference rules of DCOI, with no formal numbered theorem environments
(Sections 4.1, 5, 6.2, and 7 discuss future research objectives, prior publications, and proof
assistants in prose). This formalization captures every formalizable mathematical principle,
worked example, inconsistency argument, DCOI admissibility/consistency property, lattice-level
propagation/leakage claim, and 2LTT comparison appearing in Sections 2, 3, 4, and 6.1 under
standard Lean axioms.

## Modules

- `Papers/arxiv_2510_26839.lean`: Root re-export module for `Papers.arxiv_2510_26839`.
- `Papers/arxiv_2510_26839/Extensions.lean`: Section 2 built-in features, extensionality,
  classical equivalences, groupoid models of UIP/Axiom K/univalence, and all four Section 2.3
  inconsistencies.
- `Papers/arxiv_2510_26839/DCOI.lean`: Section 3 deep-embedded core DCOI calculus over arbitrary
  partial orders / meet-semilattices, admissible subsumption and downgrading, level-erasure
  soundness, semantic consistency, and Section 3 worked examples.
- `Papers/arxiv_2510_26839/Lattice.lean`: Figure 1 compatibility meet-semilattice, Section 4
  cross-theory `K`-reduction, global inconsistency propagation and same-level/value-restricted
  mitigations, strictness downward leakage, inverted-order analysis, and Section 6.1 2LTT
  comparisons.

## Main Results

| Source location (`main.tex`) | Lean declaration (`Papers.arxiv_2510_26839.*`) | Summary |
| :--- | :--- | :--- |
| §2.1 (`L174–197`) | `doubleNeg`, `doubleNeg_self`, `predicativeDoubleNeg`, `isSurjNat` | Impredicative self-application vs. predicative universe lift and large existential `surj`. |
| §2.1 (`L215–256`) | `BoundedNat`, `bNat`, `getNat`, `eqBoundedNat` | Bounded natural numbers and equality via proof irrelevance. |
| §2.1 (`L258–285`) | `GroupoidUIP`, `GroupoidAxiomK`, `groupoidAxiomK_iff_uip`, `hedberg_groupoid` | Equivalence of Axiom K and UIP and Hedberg's theorem in a `CategoryTheory.Groupoid` model. |
| §2.1 (`L302–317`) | `liftBool`, `true_ne_false_of_strongElim` | Discriminating booleans via strong elimination into `Prop`. |
| §2.2 (`L347–386`) | `propIrrel_of_propext`, `core_propext_of_subsingleton`, `logicalRelation_functional` | Propositional extensionality implies proof irrelevance; univalence + irrelevance implies `propext`; logical relation functionality via `propext` + `funext`. |
| §2.2 (`L397–405`) | `classical_principles_tfae`, `classical_principles_witnesses`, `nd_classical_systems_equiv` | Equivalence of EM, DNE, and Peirce's law in any `HeytingAlgebra` (with `Bool`/`Fin 3` witnesses) and in `Cslib.Logic.PL.NaturalDeduction`. |
| §2.3 (`L432–437`) | `coquand_strong_pair_inconsistent`, `coquand_tree_inconsistent` | Coquand's impredicative strong-pair and large-tree paradoxes (`Type u`, no built-in proof irrelevance). |
| §2.3 (`L438–443`) | `proofIrrel_bool_strongElim_inconsistent` | Inconsistency of strong elimination on a proof-irrelevant boolean type. |
| §2.3 (`L444–449`) | `ImpredicativePropUniverse`, `classicalPropUniverse`, `berardi_proof_irrelevance`, `berardi_strongElim_inconsistent` | Berardi's retract construction deriving proof irrelevance from impredicativity + EM, contradicting strong elimination. |
| §2.3 (`L450–459`) | `coreType_univalence`, `univalence_incompatible_with_uip`, `coreType_not_uip` | Incompatibility of univalence and UIP/Axiom K via `Bool ≃ Bool` in `CategoryTheory.Core Type`. |
| Fig. 1 (`L462–485`) | `ExtensionFeature`, `TheoryNode`, `theoryNode_features_inf`, `fig1_order_relations`, `fig1_uip_ua_incompatible`, `fig1_eqSProp_uaSProp_incompatible`, `fig1_joins_and_meets` | Verified 9-node compatibility meet-semilattice realized by subset inclusion of enabled extension features. |
| §3 (`L568–752`) | `DcoiTerm`, `Indist`, `HasType`, `hasType_subsumption`, `indist_downgrade`, `refl_propEq_downgrade`, `indist_sound_erase`, `hasType_sound_at_level`, `base_dcoi_consistent` | Deep-embedded core DCOI calculus, admissibility of subsumption and downgrading, erasure soundness, and logical consistency. |
| §3 (`L578–677, 1060–1061`) | `constFn_hasType`, `high_var_not_low`, `constFn_indist_low`, `constFn_refl_low`, `relativeRelevance_indist`, `relativeRelevance_hasType`, `indist_downgrade_not_converse` | Section 3 worked typing/indistinguishability examples and failure of the converse of downgrading. |
| §4 (`L799–809`) | `kExtEnv`, `cross_theory_k_refl_at_ua` | Cross-theory derivability of `refl :^{ua} K d₀^{uip} ≡^{uip} d₀` despite `¬ Compatible uip ua`. |
| §4 (`L811–832`) | `inconsistency_propagates_to_bot`, `inconsistency_propagates_globally`, `sameLevel_absurd_contains_inconsistency`, `sameLevel_fig1_ua_consistent`, `valueRestricted_absurd_contains_divergence` | Global propagation of inconsistency under unrestricted `absurd` and formal containment proofs for both same-level and value-restricted `absurd`. |
| §4 (`L834–857`) | `strictness_leaks_downward`, `inverted_order_strictness_contained`, `inverted_order_compatibility_obstruction`, `inverted_order_join_obstruction`, `infinite_semilattice_join_not_downward_closed` | Downward leakage of definitional strictness, containment under inverted `L < H`, and order-theoretic analysis of the inverted-lattice remark. |
| §6.1 (`L1033–1061`) | `TwoLTTInner`, `twoLTT_strict_implies_inner`, `twoLTT_inner_not_implies_strict`, `twoLTT_no_faithful_uip_conversion` | 2LTT comparison: outer strict equality implies inner equality, converse fails, and no faithful functor maps `Core Type` into a UIP groupoid. |

## Formalization Notes

1. **Order-theoretic analysis of the inverted-order remark (`main.tex:850–857`, `arXiv:2510.26839`)**:
   In Section 4 (`main.tex:850–857`), placing non-strict `Prop` above strict `SProp` and below
   `UIP` (`SProp ≤ Prop ≤ UIP`) is remarked to yield a lattice in which *"the univalent level
   would be joinable with the non-strict `Prop` level, but not with the UIP or strict `Prop`
   levels above and below it."* Our formalization clarifies two order-theoretic constraints on
   this remark:
   - In **any** partial order (`inverted_order_compatibility_obstruction`), compatibility
     (existence of a common upper bound / encompassing consistent theory) is downward-closed:
     `sprop ≤ prop` and `Compatible ua prop` necessarily imply `Compatible ua sprop`. Thus no
     consistent theory can extend both `ua` and `prop` without also extending `sprop`.
   - In **any finite** meet-semilattice (`compatible_iff_hasJoin_of_finite`,
     `inverted_order_join_obstruction`), compatibility coincides with existence of a least upper
     bound (`HasJoin`), so `sprop ≤ prop` and `HasJoin ua prop` necessarily imply
     `HasJoin ua sprop`.
   - Conversely, dropping finiteness does allow least upper bounds to fail downward closure:
     `infinite_semilattice_join_not_downward_closed` exhibits an explicit infinite non-complete
     meet-semilattice `InfInvertedSemilattice` with `sprop < prop < uip`, `HasJoin ua prop`,
     `¬ Compatible ua uip`, and `¬ HasJoin ua sprop` (though `Compatible ua sprop` still holds
     via an infinite descending chain of upper bounds).

2. **Semantic carriers for non-UIP, non-classical, and non-proof-irrelevant properties**:
   - Because Lean 4's native `Prop`-valued `Eq` enforces UIP and definitional proof irrelevance,
     Section 2.1–2.3 and Section 6.1 claims concerning UIP, Axiom K, Hedberg's theorem,
     univalence, and 2LTT are formalized over `CategoryTheory.Groupoid` and the Hofmann–Streicher
     groupoid model `CategoryTheory.Core Type` rather than Lean's `Eq`.
   - Similarly, the equivalence of EM, DNE, and Peirce's law (`main.tex:401–405`) is formalized
     both algebraically over arbitrary `HeytingAlgebra`s (witnessed constructively by `Bool` and
     non-classical `Fin 3`) and proof-theoretically in `Cslib.Logic.PL.NaturalDeduction`.
   - Coquand's paradoxes and Berardi's paradox (`main.tex:432–449`) are formalized in
     universe-polymorphic `Type u` / `ImpredicativePropUniverse` without using Lean's built-in
     `Prop` proof irrelevance.
   - In `DCOI.lean`, the indistinguishability rules `I-app-indist` and `I-app-dist` follow
     `main.tex:647–661` verbatim (`ℓ₀ < ℓ₁` vs. `¬ (ℓ₀ < ℓ₁)`), which agrees with
     `¬ (ℓ₁ ≤ ℓ₀)` vs. `ℓ₁ ≤ ℓ₀` on linear dependency chains (`TwoLevel`, `ThreeLevel`) and
     satisfies `indist_downgrade` on arbitrary partial orders.
