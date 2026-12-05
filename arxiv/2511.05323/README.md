# Fast Ramsey Quantifier Elimination in LIRA (with applications to liveness checking)

Lean 4 formalization of *Fast Ramsey Quantifier Elimination in LIRA (with applications to liveness checking)* by Kilian Lichtner, Pascal Bergsträßer, Moses Ganardi, Anthony W. Lin, and Georg Zetzsche (`arXiv:2511.05323`).

## Source & Attribution

- **Title**: *Fast Ramsey Quantifier Elimination in LIRA (with applications to liveness checking)*
- **Author(s)**: Kilian Lichtner, Pascal Bergsträßer, Moses Ganardi, Anthony W. Lin, Georg Zetzsche
- **Copyright**: Copyright © 2025 Kilian Lichtner, Pascal Bergsträßer, Moses Ganardi, Anthony W. Lin, Georg Zetzsche (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2511.05323 (`arXiv:2511.05323`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview

The paper introduces **REAL** (Ramsey quantifier elimination in Linear Integer and Real Arithmetic) and **Alchemist** (an Armoise-to-SMT-LIB transpiler) and applies them to automated liveness and termination checking via FASTer. Every mathematical definition, theorem, reduction, worked example, and benchmark characterization in `main.tex` is formalized in `namespace Papers.arxiv_2511_05323`:

1. **Ramsey quantifier semantics and termination characterization (`Defs.lean`)**: Exact infinite-clique semantics `RamseyExists` (Equation 1), infinite Ramsey monochromatic thinning via `Cslib.infinite_graph_ramsey`, soundness of existential-to-Ramsey lifting, and exact equivalence between termination (`TerminatesFrom` / `Relation.Terminating` from `Cslib`) and absence of reachable infinite cliques and cycles in the transitive closure `Relation.TransGen T`.
2. **Extended SMT-LIB syntax and linear-size mixed LIRA elimination (`LiraSyntax.lean`, `LiraPrelims.lean`, `LiraElimination.lean`)**: Mixed-sort and homogeneous shorthand SMT-LIB Ramsey quantifier productions (`ramseyShorthand_eval_iff_mixed`), linear-size NNF conversion (`size_toNNF_le`), in-place linear-size Ramsey elimination `elimRamseyLIRA` directly handling equalities and non-strict real inequalities (`size_elimRamseyLIRA_le`), rational subspace projection/section and discrete-lattice limit decomposition (`lira_limit_decomp`), soundness and completeness for full quantifier-free mixed LIRA (`ramseyExists_lira_iff_elim`), pure LIA (`ramseyExists_lia_iff_elim`), pure LRA (`ramseyExists_lra_iff_elim`), and the Section 2.2 worked LIA example.
3. **Linear-size existential LRA elimination (`ExLraSyntax.lean`, `ExLraFourierMotzkin.lean`, `ExLraElimination.lean`)**: In-place linear-size Ramsey elimination `elimRamseyExLRA` (`size_elimRamseyExLRA_le`) for arbitrary existential LRA formulas `∃ e ∈ ℝ^m, φ(x, y, e, z)` without DNF or Fourier–Motzkin formula blowup, proved complete via uniform mixed `≤`/`<` Fourier–Motzkin projection (`fm_exists_projection_mixed`, built on `CslibFrontier`'s `Matrix.FourierMotzkin.combination`) instantiated over both `ℝ` and the lexicographically ordered space `Lex5`.
4. **Alchemist transpiler, McCarthy 91, and benchmark families (`AlchemistAndBenchmarks.lean`)**: Soundness of Armoise affine linear transformation compilation (`alchemistCompile_sound`), Appendix F concrete Armoise/SMT-LIB equivalence (`appendixF_armoise_iff_smtLib`, `appendixF_alchemist_iff_smtLib`), McCarthy 91 specification, uniqueness, termination (`mccarthy91_terminating`), and non-existence of infinite cliques (`mccarthy91_no_infinite_clique`), plus exact SAT/UNSAT characterizations of all six benchmark families over `ℤ` and `ℝ` from Appendices A, C, and D.
5. **Non-vacuity witnesses (`NonVacuity.lean`)**: Unconditional non-degenerate witnesses instantiating all headline theorems across satisfiable, unsatisfiable, terminating, acyclic non-terminating, and cyclic non-terminating regimes.

## Module Structure

| Module | Contents |
| :--- | :--- |
| `Papers/arxiv_2511_05323.lean` | Umbrella module re-exporting all submodules |
| `Papers/arxiv_2511_05323/Defs.lean` | Ramsey quantifier semantics, infinite Ramsey thinning, existential lifting, termination equivalence |
| `Papers/arxiv_2511_05323/LiraSyntax.lean` | Extended SMT-LIB grammar, LIRA syntax, NNF conversion, linear-size `elimRamseyLIRA` |
| `Papers/arxiv_2511_05323/LiraPrelims.lean` | Subsequence thinning, residue stabilization, rational projection/section, discrete-lattice limit decomposition, backward cube construction |
| `Papers/arxiv_2511_05323/LiraElimination.lean` | Soundness & completeness for mixed LIRA, pure LIA, pure LRA, and Section 2.2 worked example |
| `Papers/arxiv_2511_05323/ExLraSyntax.lean` | Existential LRA syntax, NNF conversion, linear-size `elimRamseyExLRA` |
| `Papers/arxiv_2511_05323/ExLraFourierMotzkin.lean` | Lexicographic vector space `Lex5` and uniform mixed `≤`/`<` Fourier–Motzkin projection |
| `Papers/arxiv_2511_05323/ExLraElimination.lean` | Real-coefficient limit decomposition and soundness & completeness for existential LRA |
| `Papers/arxiv_2511_05323/AlchemistAndBenchmarks.lean` | Alchemist compilation soundness, Appendix F example, McCarthy 91, and Appendices A, C, D benchmarks |
| `Papers/arxiv_2511_05323/NonVacuity.lean` | Unconditional non-degenerate witnesses for all main results |

## Theorem Mapping to `main.tex`

| Paper Reference (`main.tex`) | Formalized Declaration (`Papers.arxiv_2511_05323.*`) |
| :--- | :--- |
| Eq. (1), Ramsey quantifier semantics (`main.tex:119-127`) | `RamseyExists`, `RamseyQuantifier`, `ramseyExists_iff`, `ramseyExists_or_iff` |
| Termination via Ramsey quantifier + cycles (`main.tex:128-137`) | `TerminatesFrom`, `terminatesFrom_iff_no_inf_run`, `terminatesFrom_iff_not_ramsey_and_not_cycle`, `terminatesFrom_real_iff`, `terminating_iff_not_ramsey_and_not_cycle` |
| Alchemist Armoise-to-SMT-LIB compilation (`main.tex:208-221`) | `affineImage`, `ArmoiseExpr`, `alchemistCompile`, `alchemistCompile_sound` |
| Lifting existential variables to Ramsey variables (`main.tex:228`) | `ramseyExists_exists_of_split` |
| Section 2.2 worked LIA example (`main.tex:231-238`) | `section22Example`, `section2_2_example_iff_arithProg`, `section2_2_example_iff_existsLia` |
| Linear-size mixed LIRA / LIA / LRA Ramsey QE (`main.tex:141-144, 223-249`) | `elimRamseyLIRA`, `size_elimRamseyLIRA_le`, `lira_limit_decomp`, `lira_cube_backward`, `ramseyExists_lira_iff_elim`, `ramseyExists_lia_iff_elim`, `ramseyExists_lra_iff_elim` |
| Linear-size existential LRA Ramsey QE (`main.tex:141-144, 224-249`) | `elimRamseyExLRA`, `size_elimRamseyExLRA_le`, `fm_exists_projection_mixed`, `ramseyExists_exLra_iff_elim` |
| Extended SMT-LIB grammar & shorthand equivalence (`main.tex:277-297`) | `SmtSort`, `SmtSortedVec`, `RamseySmtForm`, `homogeneousVecEquiv`, `ramseyShorthand_eval_iff_mixed` |
| Section 3.1 McCarthy 91 specification & termination (`main.tex:316-323`) | `mccarthy91`, `mccarthy91_rec`, `mccarthy91_unique`, `McCarthy91Step`, `mccarthy91Rank`, `mccarthy91_terminating`, `mccarthy91_no_infinite_clique` |
| Appendices A & D: Sorted Chain (`main.tex:463-465`) | `sortedChainInt_iff`, `sortedChainReal_iff` |
| Appendices A & D: Average (`main.tex:466-467`) | `averageInt_iff`, `averageReal_iff` |
| Appendices A & D: Cyclic Dependency (`main.tex:468-469`) | `cyclicDependencyInt_iff`, `cyclicDependencyReal_iff` |
| Appendices A & D: Bounding Box (`main.tex:470-471`) | `not_boundingBox`, `not_boundingBoxInt`, `not_boundingBoxReal` |
| Appendix C: Comparison real (`≥`, Table 1 `average_eq_real = Sat`, `main.tex:596-597`) | `comparisonRealGe_iff`, `comparisonRealGe_100` |
| Appendix C: Comparison int (`=`, Table 1 `linear_average_eq_int = Unsat`, `main.tex:599-605`) | `not_comparisonIntEq`, `not_comparisonIntEq_100` |
| Appendix F: Armoise / SMT-LIB equivalence (`main.tex:633-695`) | `appendixFArmoiseExpr`, `appendixF_base_eq_natVec`, `appendixFSmtLibR`, `appendixF_armoise_iff_smtLib`, `appendixF_alchemist_iff_smtLib` |

## Upstream Libraries Reused

- **`Cslib`**:
  - `Cslib.infinite_graph_ramsey` (`Cslib.Foundations.Combinatorics.InfiniteGraphRamsey`) for monochromatic clique thinning (`exists_monochromatic_strictMono`).
  - `Cslib.infinite_pigeonhole_principle` (`Cslib.Foundations.Combinatorics.InfiniteGraphRamsey`) for modular residue stabilization (`exists_strictMono_const_mod`).
  - `Relation.SN`, `Relation.Terminating`, `Relation.SN.transGen`, `Relation.SN.iff_isEmpty_chain`, and `Relation.Terminating.iff_forall_sn` (`Cslib.Foundations.Relation.Defs`, `Cslib.Foundations.Relation.Termination`) for liveness/termination definitions and theorems.
- **`CslibFrontier`**:
  - `Matrix.FourierMotzkin.Row`, `Matrix.FourierMotzkin.combination`, `Matrix.FourierMotzkin.combination_inl`, and `Matrix.FourierMotzkin.combination_inr` (`CslibFrontier.Foundations.LinearAlgebra.Matrix.FourierMotzkin`) for uniform mixed `≤`/`<` Fourier–Motzkin projection over `ℝ` and `Lex5`.
- **`Mathlib`**: linear algebra projections (`Submodule.projectionOnto`, `Matrix.toLin'`), real topology and sequences (`isCompact_Icc.tendsto_subseq`, `Filter.Tendsto`), `ZMod`, and finite sums.
