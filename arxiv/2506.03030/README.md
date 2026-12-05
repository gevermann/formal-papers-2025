# The Vampire Diary (`arXiv:2506.03030`)

Lean 4 (`v4.36.0`) formalization of the mathematical statements, inference rules, clausal
refutation proof, and semantic principles presented in *The Vampire Diary* (`arXiv:2506.03030`),
proved strictly under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Source & Attribution

- **Title**: *The Vampire Diary*
- **Author(s)**: Filip Bártek, Ahmed Bhayat, Robin Coutelier, Márton Hajdu, Matthias Hetzenberger, Petra Hozzová, Laura Kovács, Jakob Rath, Michael Rawson, Giles Reger, Martin Suda, Johannes Schoisswohl, Andrei Voronkov
- **Copyright**: Copyright © 2025 Filip Bártek, Ahmed Bhayat, Robin Coutelier, Márton Hajdu, Matthias Hetzenberger, Petra Hozzová, Laura Kovács, Jakob Rath, Michael Rawson, Giles Reger, Martin Suda, Johannes Schoisswohl, Andrei Voronkov (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2506.03030 (`arXiv:2506.03030`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Overview

*The Vampire Diary* is a tool demonstration paper describing the Vampire automated theorem prover
without numbered theorem/lemma environments; full metatheory of the underlying calculi (superposition,
ALASCA, VIRAS, AVATAR, FOOL, HOL, and synthesis) is deferred by the paper to external citations.
This package faithfully formalizes every mathematical statement, clausal proof step, and
inference-rule soundness property appearing in `main.tex` on
canonical `Mathlib` (`Mathlib.ModelTheory`, `Mathlib.Basic.Real.Basic`, `List`) and
`CslibFrontier` (`CslibFrontier.Logics.Propositional.{CNF,Resolution,CNF.Simplification}`)
carriers inside `namespace Papers.arxiv_2506_03030`:

- [`Papers/arxiv_2506_03030/Demonstration.lean`](Papers/arxiv_2506_03030/Demonstration.lean): Section 3 motivating
  problem (Figure 2, `main.tex:378-391`), complete 19-step Vampire refutation proof (Figure 3,
  `main.tex:392-466`), Section 4.2 list structural induction axiom, CNF Skolemization, binary
  resolution (`main.tex:509-521`), and propositional resolution derivations on
  `Cslib.Logic.PL.CNF.Derives`.
- [`Papers/arxiv_2506_03030/Capabilities.lean`](Papers/arxiv_2506_03030/Capabilities.lean): Section 4.1 ALASCA linear
  arithmetic rewriting (`main.tex:480`), arithmetic subterm generalization (`main.tex:492`), and
  SMT theory instantiation (`main.tex:495-496`); Section 4.4 FOOL Boolean sort two-element domain
  rule (`main.tex:536-538`); Section 4.5 relational specification / program synthesis equivalence
  (`main.tex:548-550`).
- [`Papers/arxiv_2506_03030/Semantics.lean`](Papers/arxiv_2506_03030/Semantics.lean): Section 2 SZS status semantics and
  refutation completeness (`main.tex:303-337`), Section 5.2 AVATAR clause splitting on closed
  components (`main.tex:566`), Section 5.3 well-founded first-order semantic redundancy
  elimination (`main.tex:571, 574`), and Section 5.1/5.3 propositional CNF simplification,
  subsumption, and Blocked Clause Elimination (BCE, `main.tex:560, 573, 575`).
- [`Papers/arxiv_2506_03030.lean`](Papers/arxiv_2506_03030/): Root umbrella re-exporting all three
  modules.

## Source Correspondence

| Source location (`main.tex`) | Lean declaration (`Papers.arxiv_2506_03030`) | Summary |
| :--- | :--- | :--- |
| §2 (`L303, 330-337, 568`) | `szsSatisfiable`, `szsUnsatisfiable`, `szsCounterSatisfiable`, `szsTheorem`, `szsTheorem_iff_models`, `szsCounterSatisfiable_iff_not_models`, `szsTheorem_of_unsatisfiable`, `szsTheorem_or_counterSatisfiable`, `not_szsTheorem_and_counterSatisfiable`, `szs_model_satisfiable`, `szs_countermodel_not_models` | SZS ontology semantics, refutation completeness (`FirstOrder.Language.Theory.models_iff_not_satisfiable`), and model/counter-model soundness |
| §3 Fig. 2 (`L371, 378-391`) | `concat_eq_append`, `sum_eq_list_sum`, `motivating_conjecture`, `motivating_conjecture_standard`, `fig2_axioms_nonvacuity` | Polymorphic list `sum` and `++` axiomatization, coincidence with `List.sum`/`List.append`, and `sum(xs) + sum(ys) = sum(xs ++ ys)` |
| §3 Fig. 3 (`L392-466`) | `fig3Clause1`–`fig3Clause18`, `fig3_cnf_assumption1`–`fig3_cnf_negated_conjecture`, `fig3_step6_7_induction`–`fig3_step19_alasca_norm`, `fig3_refutation`, `motivating_conjecture_via_fig3_refutation`, `fig3_clauses1_to_4_nonvacuity` | Complete 19-step Vampire refutation derivation (CNF, structural induction, forward demodulation, ALASCA normalization, subsumption resolution, ALASCA superposition) |
| §4.1 (`L480`) | `alasca_rewrite_equiv`, `alasca_superposition_step` | Zero-normalized linear arithmetic rewrite orientation and superposition step |
| §4.1 (`L492`) | `arith_subterm_generalization`, `arith_linear_generalization`, `not_arith_linear_generalization_zero` | Equivalence `(∀ x y : ℝ, P (3 * x + y)) ↔ ∀ x : ℝ, P x`, nonzero-coefficient generalization, and zero-coefficient sharpness |
| §4.1 (`L495-496`) | `theory_instantiation_example_model`, `theory_instantiation_sound`, `theory_instantiation_unique_model_iff`, `theory_instantiation_example`, `theory_instantiation_example_iff`, `arithmetic_rules_nonvacuity` | Unique integer model `x = 0` of `¬(0 > 3 * x ∨ x ≥ 1)` and soundness/equivalence of theory instantiation |
| §4.2 (`L509-521`) | `list_structural_induction_axiom`, `list_induction_cnf_skolem`, `not_list_induction_cnf_skolem_of_isEmpty`, `list_induction_binary_resolution`, `fig3_prop_resolution_clauses6_7`, `fig3_prop_resolution_clauses13_14` | Structural induction axiom for lists, CNF Skolemization, sharpness of `[Nonempty α]`, binary resolution, and `Cslib.Logic.PL.CNF.Derives` propositional skeletons |
| §4.4 (`L536-538`) | `fool_boolean_domain_axiom`, `fool_boolean_case_split_iff`, `fool_boolean_refutation_rule` | FOOL two-element Boolean sort axiom and case-splitting / refutation rules |
| §4.5 (`L548-550`) | `synthesis_skolem_equiv`, `synthesis_witness_int_gt` | Equivalence between `∀ x, ∃ y, R x y` and existence of a realizing function `f : α → β` |
| §5.1 / §5.3 (`L560, 573, 575`) | `propositional_dedup_satisfiable_iff`, `propositional_reduce_satisfiable_iff`, `propositional_subsumption_sound`, `IsTautology`, `eval_eq_true_of_isTautology`, `IsBlockedOn`, `blocked_clause_elim_satisfiable_iff`, `blocked_clause_elim_nonvacuity` | Upstream `CslibFrontier` CNF duplicate-clause/reduction/subsumption recalls and Blocked Clause Elimination soundness/completeness |
| §5.2 (`L566`) | `avatar_split_satisfiable_iff`, `avatar_split_unsatisfiable_iff` | AVATAR clause splitting soundness and completeness on closed components |
| §5.3 (`L571, 574`) | `IsRedundant`, `isSatisfiable_diff_singleton_of_isRedundant`, `model_of_model_diff_of_wellFounded_redundant`, `isSatisfiable_diff_of_wellFounded_redundant`, `models_diff_of_wellFounded_redundant`, `not_isSatisfiable_diff_without_wellFounded`, `semantics_nonvacuity_fin2` | First-order semantic redundancy elimination under well-founded clause orderings and well-foundedness sharpness |

## Formalization Notes

- **Non-empty sort assumption for induction CNF Skolemization (`main.tex:517`, `arXiv:2506.03030`)**:
  In classical many-sorted first-order logic, sorts are assumed nonempty, so Skolemizing the
  structural induction axiom into `∃ σ₃ : α, ∃ σ₄ : List α, ∀ z, (¬ L [] ∨ L σ₄ ∨ L z) ∧ (¬ L [] ∨ ¬ L (σ₃ :: σ₄) ∨ L z)`
  is formalized with an explicit `[Nonempty α]` typeclass assumption (`list_induction_cnf_skolem`).
  The companion theorem `not_list_induction_cnf_skolem_of_isEmpty` records that this non-emptiness
  condition is necessary when `α` is empty.
- **Clause ordering between Figure 3 (`main.tex:409-420`) and Section 4.2 (`main.tex:520`)**:
  Figure 3 lists Clause 6 as `¬ L[σ₃ # σ₄] ∨ ¬ L[ε]` and Clause 7 as `L[σ₄] ∨ ¬ L[ε]`, whereas the
  prose summary at `main.tex:520` lists the same two clauses in the order `¬ L[ε] ∨ L[σ₄]` and
  `¬ L[ε] ∨ ¬ L[σ₃ # σ₄]`. Both `fig3Clause6`/`fig3Clause7` and `list_induction_binary_resolution`
  faithfully preserve the exact disjunctions in their respective sections.
- **Well-foundedness of the ordering in semantic redundancy elimination (`main.tex:571, 574`)**:
  The prose at `main.tex:571` defines redundancy relative to "smaller clauses from the search space"
  and notes simplification orderings at `main.tex:574`. Formalizing simultaneous elimination of an
  arbitrary redundant subset `R ⊆ T` requires `WellFounded lt`
  (`isSatisfiable_diff_of_wellFounded_redundant`, `models_diff_of_wellFounded_redundant`), whose
  necessity is witnessed by `not_isSatisfiable_diff_without_wellFounded`.
