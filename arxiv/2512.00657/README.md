# Computational Paths Form a Weak ω-Groupoid (`arXiv:2512.00657`)

Lean 4 formalization of *Computational Paths Form a Weak ω-Groupoid* (`arXiv:2512.00657`),
constructing the full infinite tower of computational-path cells, proving termination and
confluence of the groupoid rewrite system, establishing all globular identities, coherence
laws (associativity, units, inverses, double symmetry, pentagon, triangle, interchange),
derived contractibility at all dimensions ≥ 3, the main weak ω-groupoid theorem, and the
comparison with the identity-type weak ω-groupoid unconditionally under standard Lean axioms.

## Source & Attribution

- **Title**: *Computational Paths Form a Weak ω-Groupoid*
- **Author(s)**: Arthur F. Ramos, Tiago M. L. de Veras, Ruy J. G. B. de Queiroz, Anjolina G. de Oliveira
- **Copyright**: Copyright © 2025 Arthur F. Ramos, Tiago M. L. de Veras, Ruy J. G. B. de Queiroz, Anjolina G. de Oliveira (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2512.00657 (`arXiv:2512.00657`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Module Structure

| Module | Paper Section(s) | Main Contents |
| :--- | :--- | :--- |
| `Papers/arxiv_2512_00657/Defs.lean` | §2 | `Path`, `Path.rewr`, `Path.congrArg`, `BasicStep`, `Step`, `Rw`, `RwEq`, `PathQuot`, `GlobularSet`, `WeakOmegaCategory`, `WeakOmegaGroupoid` |
| `Papers/arxiv_2512_00657/Rewriting.lean` | §2.5–2.6, §3.5 | Equivalence/congruence of `RwEq`, `Path.eval`, `Path.nf`, `RwChain`, `normalizingChain`, termination, confluence, Church–Rosser, convergence, unique normal forms, `pathQuotLoopEquivFreeGroup` |
| `Papers/arxiv_2512_00657/Cells.lean` | §3, §6.1 | `Cell0`, `Cell1`, `Cell2`, `MetaStep3`, `Cell3`, `Deriv`, `HigherMetaStep`, `Cell4`, `HigherLevel`, `Cell`, `rwEq_iff_nonempty_cell2`, `nf_eq_of_cell2`, `normalizingDeriv`, `canonicalDeriv`, `canonicalCell3`, `loopContract` |
| `Papers/arxiv_2512_00657/Operations.lean` | §3.6, §4, §5 | `cellSrc`, `cellTgt`, `cellId`, `cellComp`, `cellInv`, `cellWhiskerLeft`, `cellWhiskerRight`, `cellHcomp`, `globular_src_src`, `globular_tgt_src`, `contractibility_ge_three` |
| `Papers/arxiv_2512_00657/Coherence.lean` | §6, §7 | `assocCoherence`, `leftUnitCoherence`, `rightUnitCoherence`, `leftInvCoherence`, `rightInvCoherence`, `doubleSymmCoherence`, `pentagonCoherence`, `triangleCoherence`, `interchangeCoherence`, `computationalPathOmegaGroupoid`, `comparison_with_identity_omega_groupoid`, `nonvacuity_computational_path_omega_groupoid` |
| `Papers/arxiv_2512_00657.lean` | Umbrella | Re-exports all modules of the formalization |

## Upstream Libraries Reused

- `Mathlib.Logic.Relation`: `Relation.ReflTransGen`, `Relation.EqvGen`, `Relation.EqvGen.setoid`.
- `Mathlib.GroupTheory.FreeGroup.Reduce`: `FreeGroup`, `FreeGroup.reduce`, `FreeGroup.toWord`, `FreeGroup.IsReduced`.
- `Cslib.Foundations.Relation.Confluence` (and `Defs`, `Termination`): `Relation.Normal`, `Relation.Terminating`, `Relation.Confluent`, `Relation.ChurchRosser`, `Relation.Convergent`, `Relation.Convergent.unique_normal`.

## Statement Correspondence

All declarations live inside `namespace Papers.arxiv_2512_00657`.

| Source Item (`main.tex`) | Lean Declaration(s) |
| :--- | :--- |
| Definition: Computational Path (`main.tex:145-147`) & Example (`main.tex:149-162`) | `Path`, `Path.toEq`, `Path.ofEq`, `Path.rewr`, `Path.congrArg`, `Path.exampleBetaEtaPath` |
| Definitions: Rewrite Step, Step Type, Rewrite Closure, Rewrite Equivalence (`main.tex:264-286`) | `BasicStep`, `Step`, `step_subsingleton`, `Rw`, `RwEq`, `rwEq_iff_eqvGen_rw`, `rwEq_iff_eqvGen_basicStep` |
| Theorem: Properties of `~` (`main.tex:288-296`) | `rwEq_refl`, `rwEq_symm`, `rwEq_trans`, `rwEq_equivalence`, `rwEq_symm_congr`, `rwEq_trans_congr`, `rwEq_congrArg`, `rwEq_app` |
| Definitions: Globular Set, Weak ω-Category, Weak ω-Groupoid (`main.tex:314-348`) | `GlobularSet`, `WeakOmegaPreCategory`, `WeakOmegaCategory`, `WeakOmegaGroupoid` |
| Definitions: 0-cells, 1-cells, 2-cells, 3-cells, `MetaStep_3`, `MetaStep_n`, 4-cells, `n`-cells (`main.tex:367-532`) | `Cell0`, `Cell1`, `Cell2`, `MetaStep3`, `Cell3`, `Deriv`, `HigherMetaStep`, `MetaStep4`, `Cell4`, `HigherLevel`, `Cell` |
| Lemma `lem:rweq-cell2`: Equivalence of `~` and `Cell_2` Inhabitedness (`main.tex:418-425`) | `rwEq_iff_nonempty_cell2` |
| Definition `def:normal-form` & Lemma `lem:nf-equiv`: Normal Forms and Rewrite Equivalence (`main.tex:538-546`) | `Path.nf`, `nf_eq_of_rwEq`, `nf_eq_of_cell2`, `rwEq_iff_nf_eq`, `step_terminating`, `step_confluent`, `step_convergent`, `unique_normal_form` |
| Definitions `def:normalizing-deriv`, `def:canonical`, `def:canonicity` (`main.tex:561-605`) | `RwChain`, `normalizingChain`, `normalizingDeriv`, `normalizingDeriv_eq_refl_of_normal`, `canonicalDeriv`, `MetaStep3.can`, `HigherMetaStep.can` |
| Theorem `thm:contractibility`: Contractibility at dimension ≥ 3 (`main.tex:635-657`) | `canonicalCell3`, `loopContract`, `contractibility_ge_three` |
| Definitions & Lemmas: Identity, Composition, Inverse & source/target (`main.tex:686-795`) | `cellSrc`, `cellTgt`, `cellId`, `src_cellId`, `tgt_cellId`, `cellComp`, `src_cellComp`, `tgt_cellComp`, `cellInv`, `src_cellInv`, `tgt_cellInv` |
| Theorem `thm:globular`: Globular Identities (`main.tex:804-837`) | `globular_src_src`, `globular_tgt_src`, `computationalPathGlobularSet` |
| Theorems `thm:assoc`, `thm:left-unit`, `thm:right-unit`, `thm:left-inv`, `thm:right-inv`, Double Symmetry (`main.tex:848-993`) | `assocCoherence`, `leftUnitCoherence`, `rightUnitCoherence`, `leftInvCoherence`, `rightInvCoherence`, `doubleSymmCoherence` |
| Definitions `def:hcomp`, `def:whiskering` & Remark (`main.tex:1006-1042`) | `Cell2.whiskerLeft`, `Cell2.whiskerRight`, `Cell2.hcomp`, `cellWhiskerLeft`, `cellWhiskerRight`, `cellHcomp`, `whiskerRight_hcomp_coherence`, `whiskerLeft_hcomp_coherence` |
| Theorems `thm:pentagon`, `thm:triangle`, `thm:interchange` (`main.tex:1048-1109`) | `pentagonCoherenceFibre`, `pentagonCoherence`, `triangleCoherenceFibre`, `triangleCoherence`, `interchangeCoherenceFibre`, `interchangeHcompCoherenceFibre`, `interchangeCoherence` |
| Theorem `thm:main`: Computational Paths Form a Weak ω-Groupoid (`main.tex:1134-1172`) | `computationalPathOmegaGroupoid`, `computational_paths_form_weak_omega_groupoid` |
| Theorem `thm:comparison`: Comparison with Identity Type ω-Groupoid (`main.tex:1177-1194`) | `identityTypeOmegaGroupoid`, `dim1_propositional_equiv`, `dim2_bijection`, `dim2_equiv_summary`, `comparison_with_identity_omega_groupoid` |

## Formalization Notes

1. **Non-indiscrete 2-cells and draft-remark reconciliation (`main.tex:445-449` vs. `main.tex:554-559`)**:
   The remark *Clarification on Normal Forms* (`main.tex:445-449`) cites an undefined label `assum:parallel-nf` and suggests that all parallel paths share a normal form and have an inhabited `Cell_2(p, q)`. In contrast, Remark `rem:not-all-parallel` (*What This Lemma Does Not Claim*, `main.tex:554-559`), Definition `def:canonical` (`main.tex:574-590`), Remark `rem:grounded-axiom` (`main.tex:615`), and Conclusion item 1 (`main.tex:1214`) explicitly clarify that 2-cells witness rewrite equivalence `p ~ q` rather than mere parallelism, so parallel paths can lie in distinct `RwEq`-equivalence classes. Our formalization faithfully implements the non-indiscrete semantics: `pathQuotLoopEquivFreeGroup` identifies loops modulo `RwEq` with `FreeGroup String`, and `exists_not_rwEq_parallel` / `exists_parallel_isEmpty_cell2` provide compiling witnesses of parallel paths with empty `Cell2`.

2. **Convergent rewrite system via Knuth–Bendix completion (`main.tex:210-237, 260, 561-572`)**:
   The 8 explicit groupoid rules in `main.tex:210-237` (`BasicStep`) have a standard free-group critical pair at `τ(τ(r, σ(r)), s)`. Including the two standard Knuth–Bendix right-associated inverse-cancellation rules (`Step.trans_symm_cancel` and `Step.symm_trans_cancel`, part of the full LND_EQ-TRS referenced at `main.tex:260`) leaves rewrite equivalence strictly unchanged (`rwEq_iff_eqvGen_basicStep`), while making `Step` strictly terminating (`step_terminating`), confluent (`step_confluent`), and convergent (`step_convergent`) so every path admits a purely forward normalizing rewrite chain `normalizingChain p : RwChain p p.nf` (`def:normalizing-deriv`).

3. **Inductive canonicity constructor under standard Lean axioms (`main.tex:486-489, 592-605`)**:
   Following Definition `def:metastep3` (`main.tex:488`) and Definition `def:canonicity` (`main.tex:598-601`), canonicity is formalized as an inductive constructor `MetaStep3.can` (and `HigherMetaStep.can` for dimensions `≥ 4`) rather than a Lean `axiom`. Together with the constructive normalization algorithm `normalizingDeriv`, this derives contractibility at all dimensions `≥ 3` (`contractibility_ge_three`) strictly under standard Lean axioms.

4. **Dimension-2 comparison with propositional equality (`main.tex:1177-1194`, Theorem `thm:comparison`, item 2)**:
   Syntactic rewrite equivalence is strictly coarser than syntactic equality on `Path` (`rwEq_strictly_coarser_than_path_eq`: `τ(ρ_a, ρ_a) ~ ρ_a` while `τ(ρ_a, ρ_a) ≠ ρ_a`), and 2-cells `Cell2 p q` are genuine data with multiple inhabitants (`cell2_nontrivial`). Accordingly, Theorem `thm:comparison` item 2 is formalized both as the exact bijection `dim2_bijection : Cell2Quot p q ≃ PLift ((⟦p⟧ : PathQuot a b) = ⟦q⟧)` between 3-cell equivalence classes of 2-cells and equality in the path quotient, and as the propositional equivalence `dim2_equiv_summary : Nonempty (Cell2 p q) ↔ RwEq p q ↔ ⟦p⟧ = ⟦q⟧ ↔ p.nf = q.nf`.

5. **Whiskering vs. horizontal composition with identity 2-cells (`main.tex:1035-1042`)**:
   Because `Cell2` is data (`Type u`), `Cell2.hcomp α (.refl g)` is `(α.whiskerRight g).comp (.refl _)` rather than syntactically equal to `α.whiskerRight g`. The correspondence is witnessed by explicit 3-cells (`whiskerRight_hcomp_coherence`, `whiskerLeft_hcomp_coherence`), and `interchangeHcompCoherenceFibre` establishes the interchange 3-cell directly in the horizontal-composition form `(α ⋆_h id_g) ∘ (id_{f'} ⋆_h β) → (id_f ⋆_h β) ∘ (α ⋆_h id_{g'})` of `main.tex:1102`.
