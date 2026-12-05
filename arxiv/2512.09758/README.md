# Formalization of *Towards Language Model Guided TLA+ Proof Automation* (`arXiv:2512.09758`)

Lean 4 (`v4.36.0`) formalization of the hierarchical TLA+ proof-tree semantics, proof-generation
algorithms, retrieval-augmented similarity framework, and illustrative benchmark theorems from
Yuhao Zhou and Stavros Tripakis, *Towards Language Model Guided TLA+ Proof Automation*
(`arXiv:2512.09758`), verified under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).

## Source & Attribution

- **Title**: *Towards Language Model Guided TLA+ Proof Automation*
- **Author(s)**: Yuhao Zhou, Stavros Tripakis
- **Copyright**: Copyright © 2025 Yuhao Zhou, Stavros Tripakis (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2512.09758 (`arXiv:2512.09758`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

The source paper (`arXiv:2512.09758`) presents an LLM-guided TLA+ proof automation system
(LMGPA) together with an empirical evaluation across 119 benchmark theorems. This formalization
proves all formal mathematical definitions, logical equivalences, algorithmic correctness/resource
bounds, retrieval optimality results, and concrete TLA+ example theorems appearing in
`main.tex`:

- **Section 2 (`sec:prelim_problem_statement`, `main.tex:429-479`)**: `ASSUME-PROVE` claims,
  proof obligations, auto-proof directives (`OBVIOUS`, `BY ... DEF ...`), recursive hierarchical
  proof trees, `IsProved` / `IsCompleteProof` with computable decision procedures, the sub-claim
  decomposition equivalence `(A ∧ B) → (F → G) ≡ ((A ∧ B) ∧ F) → G` (and its `n`-ary
  generalization), classical Boolean soundness, and syntactic/semantic soundness of complete proof
  trees.
- **Section 3 (`sec:proof_generation`, `main.tex:500-633`) & Section 4.4 (`main.tex:725-749`)**:
  Algorithm 1 (`DirectLLM-ProveObligation`), Algorithm 2 (`ProveObligation` / LMGPA) in both
  depth-bounded (`proveObligation`) and fuel-free well-founded (`proveObligationWF`) forms,
  completeness and soundness into `Cslib.Logic.PL.NaturalDeduction`, zero-query SAPG shortcut,
  exact depth and geometric-sum LLM query bounds, and the combined-baseline dominance relations
  (`SAPG ⊆ LMGPA`, `Total Combined = DLPG ∪ LMGPA`).
- **Appendix A (`main.tex:865-978, 1119-1124`)**: Soundness of proof context pruning (Appendix
  A.1), cosine similarity and top-`k` reference retrieval optimality on real inner product spaces
  (Appendix A.2), and soundness of falsification rejection contrasted with vacuous decompositions
  (Appendix A.6).
- **Concrete TLA+ Examples (Figures 1–5, Appendices A.2, A.4, and C)**: All concrete mathematical
  theorems and sub-claim decompositions printed in the paper (`sums_even`, `amc12a_2015_p10`,
  `exercise_18_4`, `FS_SameCardinalityBij`, `exercise_1_27`, `mathd_numbertheory_559`,
  `mathd_numbertheory_234`, `amc12a_2002_p6`, `exercise_1_1_4`, `amc12_2000_p12`) plus
  non-degenerate intended-domain instantiations of the formal framework.

Empirical LLM benchmark tables (Tables 1–3), prompt engineering templates (Appendix B), and the
Python / Tree-sitter / LangChain / TLAPS software implementation (Section 4.1) are empirical and
systems artifacts outside the formal theorem scope.

## Modules

| Module | Source correspondence | Main contents |
| :--- | :--- | :--- |
| `Papers.arxiv_2512_09758.Defs` | §2 (`main.tex:429-479`) | `AssumeProveClaim`, `ProofObligation`, `ProofDirective`, `ProofTree`, `IsProved`, `checkProved`, `IsCompleteProof`, `checkCompleteProof`, `evalProp`, `ModelsCtx`, `ValidInCtx` |
| `Papers.arxiv_2512_09758.ProofTreeSoundness` | §2 (`main.tex:448-472`), App. A.1 & A.6 | `subclaim_decomp_equiv_two`, `subclaim_decomp_equiv_list`, `derivableIn_finiteAnd_imp_iff`, `derivableIn_cpl_sound`, `IsProved.derivableIn`, `IsCompleteProof.derivableIn_of_prunedContext`, `not_isProved_bySubclaims_of_refutable_subclaim`, `derivableIn_vacuous_decomp_of_refutable` |
| `Papers.arxiv_2512_09758.Algorithms` | §3 (`main.tex:500-578`), §4.4 (`main.tex:725-749`) | `directLLMProveObligation` (Alg. 1), `findValidDecomposition`, `proveObligation` & `proveObligationWF` (Alg. 2), soundness, depth/query bounds, `sapgProved_subset_lmgpaProved`, `totalCombinedProved_eq_dlpg_union_lmgpa` |
| `Papers.arxiv_2512_09758.Retrieval` | App. A.2 (`main.tex:884-978`) | `cosineSimilarity`, `cosineSimilarity_eq_cos_angle`, `abs_cosineSimilarity_le_one`, `topKByScore`, `topKSimilar`, `topKSimilar_ge_unselected` |
| `Papers.arxiv_2512_09758.Examples` | Figs. 1–5, App. A.2, A.4, C | Concrete benchmark proofs, Figure 4 `exercise_18_4` counterexample & `ℕ` proof, and non-degenerate intended-domain witnesses |
| `Papers.arxiv_2512_09758` | Umbrella | Public re-export of all five submodules |

## Upstream Carriers Reused

- `Cslib.Logics.Propositional.Defs` (`Cslib.Logic.PL.Proposition`, `CPL`)
- `Cslib.Logics.Propositional.NaturalDeduction.Basic` (`Ctx`, `Sequent`, `Derivation`, `ND`,
  `Equiv`, `derivableIn_weaken_ctx`, `derivableIn_cut`)
- `Cslib.Foundations.Logic.Operators` (`finiteAnd`, `HasAnd`, `HasOr`, `HasImp`, `HasNot`)
- `Cslib.Foundations.Logic.InferenceSystem.Defs` (`DerivableIn`)
- `Mathlib.Analysis.InnerProductSpace.Basic`, `Mathlib.Analysis.InnerProductSpace.PiL2`, and
  `Mathlib.Geometry.Euclidean.Angle.Unoriented.Basic` (`InnerProductSpace`, `EuclideanSpace`,
  `InnerProductGeometry.angle`, `InnerProductGeometry.cos_angle`)

## Formalization Notes

- **Integer quantification in the illustrative Figure 4 listing (`main.tex:790-800`,
  `arXiv:2512.09758`)**: Figure 4 displays a TLA+ decomposition for `exercise_18_4` (the
  Hardy–Ramanujan taxicab number `1729`) where `L1`, `L2`, and `exercise_18_4` quantify
  `x, y, z, w ∈ Int` rather than `Nat`. The paper's point about the decomposition step itself
  holds faithfully (`exercise_18_4_decomp_valid`: `L1 ∧ L2 → exercise_18_4` over any domain, and
  `exercise_18_4_L1` holds over `ℤ`). However, with signed integers `x, y, z, w ∈ ℤ`, the
  literal lower bound `∀ n ∈ Nat, HasTwoCubeSumsInt n → 1729 ≤ n` does not hold, as shown by
  `exercise_18_4_int_counterexample` (`n = 0 = 1^3 + (-1)^3 = 2^3 + (-2)^3`) and the positive
  example `exercise_18_4_int_pos_counterexample` (`n = 91 = 6^3 + (-5)^3 = 4^3 + 3^3`). Under
  the intended nonnegative-integer quantification `x, y, z, w ∈ ℕ`, both `L2` and
  `exercise_18_4` hold unconditionally (`exercise_18_4_L2_nat`, `exercise_18_4_nat`).
- **Termination and failure propagation in Algorithm 2 (`main.tex:554-578`, `arXiv:2512.09758`)**:
  In the pseudocode of Algorithm 2, recursive calls `ProveObligation(context, claim)` on
  sub-claims do not explicitly specify a depth cap or decreasing measure, nor an explicit
  early-abort check when a recursive subcall returns `failure`. As formalized in
  `self_decomposition_derivable`, the trivial self-decomposition `[goal]` always satisfies
  `Γ ⊢ (⋀[goal] → goal)`, and `bySubclaims_not_complete_of_unproved_child` shows that retaining
  an unproved child yields an incomplete proof tree. Both a depth-bounded implementation
  (`proveObligation`) and a fuel-free well-founded version under any strictly decreasing rank
  measure (`proveObligationWF`) are formalized with explicit failure propagation, guaranteeing
  that every successful return is a complete proof (`proveObligation_isCompleteProof`,
  `proveObligationWF_isCompleteProof`).
