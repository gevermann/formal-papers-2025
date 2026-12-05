# Formalization of *{log}: From a Constraint Logic Programming Language to a Formal Verification Tool* (`arXiv:2505.17350`)

This package formalizes the mathematical definitions, specifications, execution semantics,
verification condition generator (VCG) properties, restricted-quantifier decidability criteria,
standard partition theorem, and Birthday Book verification and test-generation results from
Maximiliano Cristiá, Alfredo Capozucca, and Gianfranco Rossi,
*"{log}: From a Constraint Logic Programming Language to a Formal Verification Tool"*
(`arXiv:2505.17350`), proved unconditionally under standard Lean axioms.

## Source & Attribution

- **Title**: *{log}: From a Constraint Logic Programming Language to a Formal Verification Tool*
- **Author(s)**: Maximiliano Cristiá, Alfredo Capozucca, Gianfranco Rossi
- **Copyright**: Copyright © 2025 Maximiliano Cristiá, Alfredo Capozucca, Gianfranco Rossi (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2505.17350 (`arXiv:2505.17350`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Upstream Libraries Reused

- `Mathlib.Basic.Rel` (`SetRel`, `SetRel.dom`, `SetRel.cod`, `SetRel.comp`, `SetRel.inv`,
  `SetRel.id`): canonical set-of-pairs representation of binary relations.
- `Mathlib.Data.PFun` (`PFun`, `PFun.graph'`): canonical bridge between `{log}` partial-function
  relations (`IsPfun`) and Mathlib partial functions.
- `Mathlib.Order.Bounds.Defs` (`IsLeast`) and `Mathlib.Order.Interval.Set.Basic` (`Set.Icc`):
  set minimum and integer interval semantics.
- `Cslib.Foundations.RelationAlgebra.Representation` (`RelationAlgebra (SetRel α α)`):
  set relation algebra operations (`comp`, `id`, `inv`).
- `Cslib.Foundations.Semantics.LTS.Basic` (`Cslib.LTS`, `Cslib.LTS.MTr`, `Cslib.LTS.TrInv`,
  `Cslib.LTS.MTrInv`, `Cslib.LTS.mtrInv_of_trInv`, `Cslib.LTS.CanReach`,
  `Cslib.LTS.Deterministic`): labelled transition system semantics and inductive invariance for
  `{log}` state machines and `Next` execution traces.

## Module Structure

All public declarations live inside `namespace Papers.arxiv_2505_17350` and are re-exported by
`Papers/arxiv_2505_17350.lean`.

| Module | Paper Sections (`main.tex`) | Summary |
| :--- | :--- | :--- |
| `Papers.arxiv_2505_17350.SetLog` | Section 2 (`main.tex:205-466`) | Set minimum (`smin`, `smin1`, `smin2`), monotonicity Eq. (3), relational operators (`dres`, `rres`, `override`, `SetRel` relation algebra), `IsPfun` / `PFun` bridge, `applyPred` vs `applyTo` and undefinedness, intervals and RIS, `Let` / one-point rule, negation Eqs. (4)–(9), and restricted-quantifier dualities. |
| `Papers.arxiv_2505_17350.StateMachine` | Sections 3, 4.1, 5 (`main.tex:468-885`) | General `{log}` state machine (`SetlogMachine`) with `Cslib.LTS` semantics, `Next` determinism and trace invariant checking (`TraceSatisfies`), VCG verification condition classes, inductive invariance soundness, `findh` counterexample elimination and specification-error criterion, execution-option equivalences (`subset_unify`, `un_fe`, `strategy(ordered)`), Figure 1 theory stack, and Section 5.3 `RQ` decidability conditions (1)–(4) with `evalRQ` semantics. |
| `Papers.arxiv_2505_17350.BirthdayBook` | Sections 3–5, Appendix A (`main.tex:480-809`, `1056-1070`) | Complete Birthday Book state machine (`domBirthday`, `birthdayFun`, `bbInit`, `addBirthday`, `remind`, `findBirthday`), `Next` execution trace and underspecified non-uniqueness, symbolic executions of `remind`, all Birthday Book VCs, exact `vcgce` counterexample refuting weak invariance of `birthdayFun`, `findh` diagnosis via `domBirthday`, strengthened invariance proof, and end-to-end reachability invariance. |
| `Papers.arxiv_2505_17350.TestingTree` | Section 6, Appendix B (`main.tex:887-1030`, `1073-1120`) | Abstract Test Template Framework (`TestingTactic`, `TestingTree`, `IsPartitionTree`, `refineLeaf`, `pruneLeaves`, `IsTestSuite`), pruning and coverage-preservation theorems, exact 8-cell Standard Partition theorem (Figure 2) with 3-element sharpness, Section 6.2 Birthday Book DNF + SP pruning (exact 3 surviving leaves and 3 test cases), and Appendix B extended SP pruning (exact 9 surviving leaves and all 9 ground test cases). |

## Source Correspondence

| Source Item (`main.tex`) | Lean Declaration (`Papers.arxiv_2505_17350.*`) |
| :--- | :--- |
| Eq. (1)–(3): `smin`, `smin1`, monotonicity (`main.tex:239-293`) | `smin`, `smin1`, `smin1_iff_smin`, `smin_anti_of_subset`, `smin_example_ground`, `smin_example_symbolic`, `smin_ten_iff` |
| §2.1 & §2.6: relations, `pfun`, `apply`, `applyTo`, undefinedness (`main.tex:306-330`, `449-465`) | `dres_eq_id_inter_prod_comp`, `rres_eq_comp_id_inter_prod`, `setRel_relationAlgebra_ops`, `isPfun_iff_exists_pfun`, `applyTo_iff`, `applyTo_iff_mem_of_isPfun`, `exists_not_isPfun_applyTo`, `not_apply_of_not_mem_dom` |
| §2.2–§2.4, Eqs. (4)–(9): `smin2`, RIS, `Let`, one-point rule, RQ negation (`main.tex:333-440`) | `smin2_iff_smin_of_finite`, `smin_nonneg_and_not_smin2`, `not_smin2_iff_forall`, `not_smin_iff`, `not_smin2_iff_of_finite`, `ris_subset_and_nested`, `ris_linear_example`, `letPred_iff`, `letPredN_iff`, `not_letPred_iff`, `not_domSubsetProp_iff`, `ruq_prod_iff_nested`, `not_exists_pos_iff` |
| §3–§4.1: state machines, `Next`, trace checking (`main.tex:468-646`) | `SetlogMachine`, `SetlogMachine.toLTS`, `SetlogMachine.toLTS_deterministic_of_nextDeterministic`, `SetlogMachine.TraceSatisfies`, `SetlogMachine.next_batch_append_iff` |
| §4.1–§4.2 & Appendix A: Birthday Book execution (`main.tex:480-703`, `1056-1070`) | `birthdayBookMachine`, `birthdayBookCoreMachine_nextDeterministic`, `remind_iff`, `addBirthday_deterministic`, `remind_deterministic`, `findBirthdayOk_deterministic`, `bb_next_trace_example`, `bb_next_underspecified_nonunique`, `remind_symbolic_two_same_date`, `remind_symbolic_const_range_eq`, `remind_symbolic_const_range_ne` |
| §5–§5.2: VCG soundness, `findh`, execution options (`main.tex:705-815`) | `SetlogMachine.vcInitSat_iff_vcInitValid_of_existsUnique`, `SetlogMachine.mtrInv_fullInv_of_vcSubsetInv`, `SetlogMachine.reachable_fullInv_of_vcg`, `SetlogMachine.traceSatisfies_of_vcg`, `SetlogMachine.findh_eliminates_counterexample`, `SetlogMachine.not_vcFullInv_of_fullInv_counterexample`, `subset_unify_iff`, `un_fe_iff`, `strategy_ordered_neg_imp_iff`, `strategy_ordered_disj_iff` |
| §5 Birthday Book VCs & `vcgce` (`main.tex:718-803`) | `bbInit_vcInit_domBirthday`, `bbInit_vcInit_birthdayFun`, `addBirthday_vcOpChanges`, `query_ops_vcOpSat`, `addBirthday_pi_domBirthday_weak`, `addBirthdayBirthdayFunVcgce`, `not_addBirthday_pi_birthdayFun_weak`, `domBirthday_contradicts_vcgce`, `addBirthday_pi_birthdayFun_of_domBirthday`, `birthdayBook_reachable_invariants` |
| §5.3 & Figure 1: theory stack & `RQ` decidability (`main.tex:817-885`) | `SetlogTheory`, `fii_inherits_card_set_lia`, `card_unsafe_combinations`, `card_fails_empty_subst`, `fii_fails_empty_subst`, `evalRQ`, `evalRQ_negate`, `rqCond1`–`rqCond4`, `rqDecidable_iff_rqCond4`, `eq_rq_is_rqDecidable`, `rq_smin_eval_and_decidable`, `shared_domVar_not_rqDecidable` |
| §6.1 & Figure 2: TTF & Standard Partition (`main.tex:892-950`) | `TestingTactic`, `TestingTree`, `isPartitionTree_refineLeaf`, `TestingTree.IsPartitionTree.leaves_partition`, `TestingTree.IsPartitionTree.pruned_and_testSuite`, `pruneLeaves_sat`, `pruneLeaves_coverage_iff`, `pruneLeaves_partition`, `exists_testSuite_of_pruneLeaves`, `not_exists_testSuite_of_unsat_leaf`, `standardPartition_isPartition`, `standardPartition_all_inhabited`, `exists_three_distinct_of_sp8` |
| §6.2 & Appendix B: Birthday Book TTF (`main.tex:952-1025`, `1073-1120`) | `addBirthdayDnfTactic`, `addBirthday_dnf_iff_branches`, `addBirthdaySp1_unsat_cases`, `addBirthdaySp1_surviving_iff`, `addBirthdaySp1_pruned_partition`, `addBirthday_section6_test_cases_valid`, `addBirthdaySp1Ext_unsat_cases`, `addBirthdaySp1Ext_surviving_sat`, `addBirthdaySp1Ext_pruned_nine_partition`, `appendixB_nine_test_cases_valid` |

## Formalization Notes

- **Scope of the source paper (`main.tex:233-235`, Remark 1)**: As noted by the authors in Remark 1,
  `arXiv:2505.17350` presents the `{log}` formal verification extensions (`Next`, VCG, TTF) in a
  user-oriented manner and refers to earlier publications for the solver's internal soundness,
  completeness, and termination proofs. This formalization captures all set-theoretic identities,
  state-machine semantics, `Next` and symbolic execution claims, VCG soundness and `findh`
  properties, Figure 1 / Section 5.3 decidability conditions, Figure 2 Standard Partition theorem,
  and Birthday Book VCG and TTF derivations contained in `arXiv:2505.17350`.
- **Finite-set domain of `smin2` (`main.tex:349-359`)**: Because `{log}` operates over hereditarily
  finite sets, `smin2(S, m)` is equivalent to `smin(S, m)` for every finite set of integers
  (`smin2_iff_smin_of_finite`). On infinite sets of integers such as `{z : ℤ | 0 ≤ z}`, `smin`
  holds at `0` while `smin2` does not (`smin_nonneg_and_not_smin2`).
- **Symbolic execution distinctness remark (`main.tex:658`)**: In the symbolic execution of
  `pfun({[X,Y],[Z,Y]/B}) & remind({[X,Y],[Z,Y]/B}, Y, Names)`, the constraint `X neq Z` arises in
  the solver branch where the two entries `(X, Y)` and `(Z, Y)` are distinct (matching the prose
  assumption at `main.tex:650` of at least two equal dates in the range). By itself,
  `IsPfun ({(x, y), (z, y)} ∪ B)` allows `x = z` because `{(x, y), (x, y)} = {(x, y)}` is already
  single-valued (`Papers.arxiv_2505_17350.isPfun_two_same_date_clarification`). Accordingly,
  `remind_symbolic_two_same_date` and `remind_symbolic_const_range_eq` /
  `remind_symbolic_const_range_ne` are proved unconditionally for arbitrary `x` and `z`.
