# Problems and Consequences of Bilateral Notions of (Meta-)Derivability

Lean 4 formalization of Sara Ayhan, *Problems and Consequences of Bilateral Notions of
(Meta-)Derivability* (`arXiv:2510.14619`, DOI `10.1007/s10670-025-01004-9`), verified under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s and zero
megatheorem axioms.

## Source & Attribution

- **Title**: *Problems and Consequences of Bilateral Notions of (Meta-)Derivability*
- **Author(s)**: Sara Ayhan
- **Copyright**: Copyright © 2025 Sara Ayhan (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2510.14619 (`arXiv:2510.14619`); DOI: https://doi.org/10.1007/s10670-025-01004-9
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

The source paper is a conceptual proof-theoretic analysis without numbered `Theorem` or `Lemma`
environments. This formalization captures every formal system, rule family, semantic
interpretation, structural asymmetry, and symmetry-restoration mechanism presented in Sections
2–4 (including Footnotes 8, 10, 11, 13, 16, 20, 21, and 22) over the `{atom, ⊥, ∧, ∨, →}`
propositional fragment (`Cslib.Logic.PL.Proposition`, with `⊤ := ⊥ → ⊥`), matching Footnote 8's
observation that co-implication plays no further role in the paper. All proofs are verified under
standard Lean axioms.

## Module Structure

| Module | Contents |
| :--- | :--- |
| `Papers.arxiv_2510_14619.Defs` | `Polarity`, `MetaLine`, `BilateralCtx`, `BilateralSequent`, `MetaSequent` with bilateral dualization `MetaSequent.dual`, `ConjunctionRule` (all 12 rules), `CoordRule` (`S₁ₐ`, `S₁ᵦ`, `S₂ₐ`, `S₂ᵦ`), and `RuleConfig`. |
| `Papers.arxiv_2510_14619.BHK` | `BilateralInterp`, `BHKProof` (clauses `i)–iv)`), `BHKRefut` (López-Escobar clauses `i)^d–iv)^d`), `ConnexiveRefut` (Footnote 21), `CtxProof` (Footnote 22), consistency lifting, gaps vs. gluts, and Kleene three-valued (`Cslib.Logic.Kleene.Value`) homomorphism. |
| `Papers.arxiv_2510_14619.Bilateral2Int` | `N2IntDerivation`, cut-free `SC2IntDerivation`, `Cslib.Logic.InferenceSystem` instances, translations with `Cslib.Logic.PL.NaturalDeduction.Derivation (IPL Atom)`, `KripkeModel2Int`, disjunction & dual conjunction properties, empty-context consistency, and paraconsistent open-context inconsistency. |
| `Papers.arxiv_2510_14619.MetaCalculus` | Parameterized `MetaDerivation`, reductions of cross-polarity conjunction rules to `S₁`/`S₂`, Section 3 double-to-single barrier and asymmetry theorems, and bilateral symmetry restoration under Option 1 (`unifiedS12`/`unifiedFull`) and Option 2 (`independent`). |
| `Papers.arxiv_2510_14619.MetaSemantics` | Soundness, refutations, and characterizations for all three meta-semantic regimes (`SC2IntNonConstructiveSat` / `BHKNonConstructiveSat`, `UnifiedMetaVal` / `ConnexiveMetaVal`, and `IndependentMetaModel`) plus unconditional non-vacuity witnesses on `Fin 2`. |
| `Papers.arxiv_2510_14619` | Root re-export umbrella. |

## Source Correspondence

| Source section (`paper.md`) | Key Lean declarations (`Papers.arxiv_2510_14619.*`) |
| :--- | :--- |
| §2 BHK & dual BHK clauses (`paper.md:46–60`) | `BHKProof`, `BHKRefut`, `bhkProof_bot_isEmpty`, `bhkRefut_top_isEmpty`, `bhk_disjunction_property`, `bhk_dual_conjunction_property` |
| §2 `N2Int` & `SC2Int` (`paper.md:36–90`, fn. 11) | `N2IntDerivation`, `SC2IntDerivation`, `ndIPL_to_n2Int`, `sc2Int_emptyNeg_to_ndIPL`, `sc2Int_to_n2Int`, `sc2Int_disjunction_property`, `sc2Int_dual_conjunction_property` |
| §3 12 conjunction rules & asymmetry (`paper.md:87,96–150`) | `ConjunctionRule`, `ConjunctionRule.conjunctionRule_card`, `ConjunctionRule.isProblematic_iff_double_to_single`, `ConjunctionRule.accepted_transition_counts`, `double_premises_only_double_conclusions`, `asymmetric_single_premises_reach_all_four`, `asymmetric_not_dual_closed` |
| §4.1 `S₁`/`S₂` & Background Assumptions (`paper.md:158–175`, fn. 13) | `CoordRule`, `derivable_asymmetricFull_iff_asymmetricS1`, `asymmetricS1_not_dual_closed`, `bhk_consistent_of_atomic`, `exists_consistent_gap`, `sc2Int_empty_consistent`, `sc2Int_inconsistent_ctx_both_derivable`, `bhk_nonConstructive_s2_iff_bivalent` |
| §4.3 Non-constructive meta-refutation (`paper.md:189,192`, fn. 16) | `SC2IntNonConstructiveSat`, `asymmetricFull_sc2Int_nonConstructive_sound`, `sc2Int_nonConstructive_refutes_s2_and_zap`, `BHKNonConstructiveSat`, `asymmetricFull_bhk_nonConstructive_sound` |
| §4.3.1 Unified constructions (`paper.md:201–248`, fn. 20–22) | `UnifiedMetaVal`, `ConnexiveMetaVal`, `derivable_dual_iff_of_isSymmetric`, `derivable_unifiedFull_iff_unifiedS12`, `unifiedS12_dual_self_iff`, `unifiedFull_bhk_sound`, `unifiedFull_connexive_sound`, `unifiedMetaVal_consistent`, `unifiedMetaVal_preserves_gaps`, `unifiedMetaVal_empty_pos_equiv`, `unifiedMetaVal_empty_neg_equiv` |
| §4.3.2 Independent constructions (`paper.md:249–272`) | `RuleConfig.independent`, `independent_preserves_line`, `independent_preserves_sign`, `independent_rejects_all_coord_rules`, `IndependentMetaModel`, `independent_sound`, `independent_countermodels_all_coord_and_cross_rules`, `independent_glut_and_gap_nontrivial`, `exists_glut_nontrivial`, `n2Int_inconsistent_ctx_nontrivial`, `sc2Int_inconsistent_ctx_nontrivial` |

## Upstream Dependencies Used

- `Cslib.Logics.Propositional.Defs`: `Cslib.Logic.PL.Proposition`, `Cslib.Logic.PL.IPL`.
- `Cslib.Logics.Propositional.NaturalDeduction.Basic`: `Cslib.Logic.PL.NaturalDeduction.Ctx`,
  `Cslib.Logic.PL.NaturalDeduction.Derivation`.
- `Cslib.Foundations.Logic.InferenceSystem.Defs`: `Cslib.Logic.InferenceSystem`,
  `Cslib.Logic.InferenceSystem.DerivableIn`.
- `Cslib.Logics.Kleene.Basic`: `Cslib.Logic.Kleene.Value` (`⊓`, `⊔`, `.true`, `.false`,
  `.unknown`).

## Formalization Notes

- **Fragment and `⊤` encoding**: Following Footnote 8 (`paper.md:44`), which notes that
  co-implication plays no further role in the paper's argument, we work over
  `Cslib.Logic.PL.Proposition`, where `⊤` is defined as `⊥ → ⊥`. Under the BHK and dual-BHK
  clauses (`BHKProof` and `BHKRefut`), `⊤` automatically satisfies both `Nonempty (BHKProof I ⊤)`
  and clause `iv)^d`, `IsEmpty (BHKRefut I ⊤)`, and in Wansing's `2Int` Kripke models every state
  supports `forcesPos w ⊤` and rejects `forcesNeg w ⊤`.
- **Empty vs. open contexts for Background Assumption 1**: As Ayhan notes in Footnote 13
  (`paper.md:161`) and Section 4.3.2 (`paper.md:258`), mutual exclusivity of `(Γ; Δ) ⊢⁺ A` and
  `(Γ; Δ) ⊢⁻ A` holds in `2Int` for empty contexts `(∅; ∅)` (`sc2Int_empty_consistent`,
  `n2Int_empty_consistent`) but fails for inconsistent open contexts containing a formula in both
  `Γ` and `Δ` (`sc2Int_inconsistent_ctx_both_derivable`). Accordingly, soundness of
  `asymmetricFull` under `SC2IntNonConstructiveSat` (`asymmetricFull_sc2Int_nonConstructive_sound`)
  is stated for empty-context sequents `(∅; ∅) ⊢^* A`, while `UnifiedMetaVal` in Section 4.3.1
  (`unifiedMetaVal_consistent`) preserves meta-level mutual exclusivity for arbitrary contexts
  `(Γ; Δ)` because the López-Escobar pair `CtxProof I (Γ; Δ) × BHKRefut I A` requires an explicit
  witness of the context.
- **Display-equation typography in `paper.md`**: In the Markdown extraction of the source paper,
  several rule displays omit a bar or substitute characters for the lightning symbol `⚡` (e.g.,
  `∧R₃ᵦ⁺` at `paper.md:115`, `∧R_⚡⁺` at `paper.md:122`, `∧R_⚡⁻` at `paper.md:145`, and
  `S₁ₐ`/`S₂ᵦ` at `paper.md:165,172,244`). Each rule schema in `Defs.lean` and `MetaCalculus.lean`
  matches the explicit verbal specification accompanying those displays (`paper.md:112–148,
  163–175, 242–248, 266–271`).
