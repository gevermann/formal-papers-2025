# Joint equidistributions of mesh patterns `123` and `321` with symmetric and minus-antipodal shadings (`arXiv:2501.00357`)

Lean 4 formalization under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) of all compiled definitions, examples, bijections, recurrences, Stirling/harmonic identities, inversion-sequence correspondences, and theorems from Shuzhen Lv and Philip B. Zhang, *"Joint equidistributions of mesh patterns 123 and 321 with symmetric and minus-antipodal shadings"* (`arXiv:2501.00357`).

## Formalization Notes

Two compiled statement and proof discrepancies were found when formalizing Shuzhen Lv and Philip B. Zhang, *"Joint equidistributions of mesh patterns 123 and 321 with symmetric and minus-antipodal shadings"* (`arXiv:2501.00357`, `mesh_pattern_123_321-r2.tex`). Both main mathematical claims remain true under the intended constructions and are proved in Lean 4 alongside explicit counterexamples to the literal formulations.

### 1. Non-injectivity of the auxiliary lexicographic swap map in Section 2.4

- **Compiled location**: `mesh_pattern_123_321-r2.tex`, lines 978–1095.
- **Note**: To prove that `S21 = (q_1, q_2)` is Wilf-equivalent, the proof defines a map `f : S_n(q_1) → S_n(q_2)` by repeatedly swapping the first and third entries of the lexicographically first occurrence of `q_2`, and then constructs an inverse `f⁻¹` via the lexicographically first occurrence of `q_1`. However, swapping in `S_n(q_2)` can introduce a new occurrence of `q_1` strictly earlier than the swapped triple, causing `f` to fail injectivity already at `n = 4`.
- **Formalized counterexample**: In [`SymmetricRecurrences.lean`](Papers/arxiv_2501_00357/SymmetricRecurrences.lean), `Papers.arxiv_2501_00357.s21LexFirstSwapStep_not_injective_fin4` proves that the distinct permutations `perm3241` (`3241`) and `perm4213` (`4213`) both avoid `pairS21.1` (`q_1`), yet a single step of the lexicographically-first `pairS21.2` swap (`s21LexFirstSwapStep`) maps both to `perm1243` (`1243`), which already avoids `pairS21.2` (`q_2`) and is therefore fixed on termination.
- **Amended proof**: The Wilf-equivalence statement `\label{thm-pairs-21-22}` is true unconditionally and is proved in `Papers.arxiv_2501_00357.thm_pairs_S21_S22_wilf` via right-endpoint threshold slot-insertion recurrences (`avoidFrom`, `s21AvoidDesc1_eq_s21AvoidAsc2_and_s21AvoidAsc1_eq_s21AvoidDesc2`, `isWilfEquivalent_pairS21`).

### 2. Literal `\underline{00}` vs. positive adjacent equalities in Section 3.2

- **Compiled location**: `mesh_pattern_123_321-r2.tex`, lines 1518–1539.
- **Note**: Line 1518 defines `\mathcal{I}(n, k)` as the set of inversion sequences `(e_1, …, e_n)` of length `n` containing `k` occurrences of the vincular pattern `\underline{00}` (any consecutive equal entries `e_j = e_{j+1}`), and line 1525 writes `I_{n,0} = |I_n(0\underline{11})|`. Under the literal `\underline{00}` definition (`Combinatorics.InversionSequence.countAdjEqual`), zero-valued adjacent equalities `(0, 0)` are counted:
  - `countAdjEqual` satisfies the two-term recurrence `countAdjEqual (n + 2) (k + 1) = (n + 1) * countAdjEqual (n + 1) (k + 1) + countAdjEqual (n + 1) k` (`InversionVincular.countAdjEqual_add_two_succ`) and `countAdjEqual (n + 1) 0 = n!` (`countAdjEqual_succ_zero`), rather than the four-term recurrence `\eqref{I_n,k=T_n,k}`.
  - At `n = 2`, `(0, 0)` avoids `0\underline{11}` while satisfying `e_1 = e_2 = 0`, so `countAdjEqual 2 0 = 1 ≠ 2 = countAvoidsVincular011 2` (`Papers.arxiv_2501_00357.countAdjEqual_two_zero_ne_countAvoidsVincular011_two`), contradicting `I_{n,0} = |I_n(0\underline{11})|`.
  - For every pattern `p` among `A25`–`A36`, `countAdjEqual 2 0 = 1 ≠ 2 = T_{2,0}` (`countAdjEqual_two_zero_ne_meshCountDist_antiPair_24_to_35`) and `countAdjEqual 3 1 = 3 ≠ 1 = T_{3,1}` (`countAdjEqual_three_one_ne_meshCountDist_antiPair_24_to_35`).
- **Amended statement and proof**: Counting **positive** adjacent equalities `0 < e_j = e_{j+1}` (`Combinatorics.InversionSequence.posAdjEqualCount` and `countPosAdjEqual`, which omits `e_n = e_{n-1} = 0` and agrees with the three-case recurrence derivation on lines 1526–1536) gives `countAvoidsVincular011 n = countPosAdjEqual n 0` for all `n : ℕ` (`countAvoidsVincular011_eq_countPosAdjEqual_zero`) and matches `T_{n,k}` unconditionally for all `n, k : ℕ` and all 24 patterns `p` of `A25`–`A36`: `countPosAdjEqual_eq_meshCountDist_antiPair_24_to_35` and `countAvoidsVincular011_eq_meshCountDist_zero_antiPair_24_to_35` in [`MinusAntipodalInversion.lean`](Papers/arxiv_2501_00357/MinusAntipodalInversion.lean).

## Source & Attribution

- **Title**: *Joint equidistributions of mesh patterns 123 and 321 with symmetric and minus-antipodal shadings*
- **Author(s)**: Shuzhen Lv, Philip B. Zhang
- **Copyright**: Copyright © 2026 Shuzhen Lv, Philip B. Zhang (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2501.00357 (`arXiv:2501.00357`); arXiv math.CO (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Conditional Hypotheses

- **Explicit conjecture/preprint hypotheses (not kernel axioms):** `Combinatorics.MeshPattern.BoxedCornerJointConjecture` (`PaperLib.Combinatorics.PermutationPattern.MeshPattern.Symmetry`), representing Conjecture 2 for `S21` and `S22` as a `Prop` definition rather than a kernel axiom.

## Scope

- **Paper coverage**:
  - **Introduction & Tables 1–2**: Symmetric shadings (`S1`–`S22`), minus-antipodal shadings (`A1`–`A36`), introductory examples (`23154`, `14325`, dihedral transforms), joint occurrence sets, and truncated generating polynomials `T_n(x, y)` and `T_n(x)`.
  - **Section 2 (Symmetric shadings)**:
    - Subsection 2.1 (`S1`–`S8`): Joint equidistribution via host-permutation complement and reverse involutions.
    - Subsection 2.2 (`S9`–`S18`): Dihedral reductions, mutual exclusivity, and explicit two-element swap involutions (`S9`, `S11`, `S13`, `S15`, `S17`).
    - Subsection 2.3 (`S19`–`S20`): Largest-element slot-insertion recurrences on `S_n` partitioned by `π_1 > π_2` vs. `π_1 < π_2`, establishing joint equidistribution (unified across all 20 proved symmetric pairs `S1`–`S20` in `isJointEquidistributed_symPair_of_lt_20`).
    - Subsection 2.4 (`S21`–`S22`): Open joint-equidistribution conjecture (`Combinatorics.MeshPattern.BoxedCornerJointConjecture`) proved equivalent to `pairS21`/`pairS22` joint equidistribution (and checked for `n ≤ 4`), and unconditional proof of Wilf-equivalence via right-endpoint threshold slot-insertion recurrences.
  - **Section 3 (Minus-antipodal shadings)**:
    - Subsection 3.1 (`A1`–`A16`): Dihedral joint equidistributions across all 16 pairs and each row of Table 2.
    - Subsection 3.2 (`A17`–`A24`): Length-2 Stirling reduction (`c(n, k + 1)`), binomial convolution over `A = {π_j > π_1}` and `B = {π_j < π_1}`, Chu–Vandermonde closed forms, bivariate generating polynomial, and `n`-harmonic avoidance count `2 (n - 2)! (1 + H_{n - 2})` (OEIS `A000774`).
    - Subsection 3.2 (`A25`–`A32`): Three-way maximum-position partition, slot-insertion recurrences, joint equidistribution, OEIS `A054091` simultaneous-avoidance counts, and marginal univariate recurrences.
    - Subsection 3.2 (`A33`–`A36`): Dihedral orbit, three-class recurrences, auxiliary `H` elimination, five-term joint recurrence, bivariate generating-polynomial recurrence, and marginal univariate recurrences (unified across all 36 minus-antipodal pairs `A1`–`A36` in `isJointEquidistributed_antiPair` and `isJointEquidistributed_table2AntiPair`).
    - Subsection 3.2 (Unification & Inversion Sequences): Mutual equidistribution across all 24 component patterns of `A25`–`A36`, common four-term coefficient and generating-polynomial recurrences, OEIS `A102038` avoidance counts, and exact equidistribution with positive adjacent equalities (`0\underline{11}`-type vincular occurrences) on `Combinatorics.InversionSequence`.
- **Source discrepancies**: Two compiled proof/statement discrepancies (non-injectivity at `n = 4` of the auxiliary swap map in Section 2.4, and literal `\underline{00}` vs. positive adjacent equalities `0 < e_j = e_{j+1}` in Section 3.2) are formalized with counterexamples and repaired proofs in `## Formalization Notes`.

## Module Map

### Paper Formalization (`Papers.arxiv_2501_00357`)

- [`Papers/arxiv_2501_00357.lean`](Papers/arxiv_2501_00357/) — Umbrella module re-exporting all paper modules.
- [`Patterns.lean`](Papers/arxiv_2501_00357/Patterns.lean) — Definitions and shading checks for `pairS1`–`pairS22` and `pairA1`–`pairA36`, `table2AntiPair`, short auxiliary patterns, generating-polynomial bridges, `BoxedCornerJointConjecture` equivalence, and small-`n` witnesses.
- [`Insertion.lean`](Papers/arxiv_2501_00357/Insertion.lean) — Canonical largest-element insertion `insertMaxEquiv` and universal `meshBox`/`MeshEmbedding` lift and restriction theorems.
- [`SymmetricBijections.lean`](Papers/arxiv_2501_00357/SymmetricBijections.lean) — Bijective joint equidistributions for `S1`–`S18`.
- [`SymmetricRecurrences.lean`](Papers/arxiv_2501_00357/SymmetricRecurrences.lean) — Joint equidistribution for `S19`–`S20`, Wilf-equivalence for `S21`–`S22`, and the `S_4` counterexample for the paper's auxiliary lexicographic swap step.
- [`MinusAntipodalStirling.lean`](Papers/arxiv_2501_00357/MinusAntipodalStirling.lean) — Dihedral equidistributions for `A1`–`A16` and Stirling/Chu–Vandermonde/harmonic formulas for `A17`–`A24`.
- [`MaxClassPartition.lean`](Papers/arxiv_2501_00357/MaxClassPartition.lean) — Three-way maximum-position partition and `insertMax` fiber reductions on `S_n`.
- [`MinusAntipodalA25.lean`](Papers/arxiv_2501_00357/MinusAntipodalA25.lean) — Dihedral orbit and exact `insertMax` transitions for `A25`–`A32`.
- [`MinusAntipodalA25Joint.lean`](Papers/arxiv_2501_00357/MinusAntipodalA25Joint.lean) — Three-class recurrences, joint equidistribution, and OEIS `A054091` counts for `A25`–`A32`.
- [`MinusAntipodalA25Univar.lean`](Papers/arxiv_2501_00357/MinusAntipodalA25Univar.lean) — Marginal univariate recurrences and generating polynomials for `A25`–`A32`.
- [`MinusAntipodalA33.lean`](Papers/arxiv_2501_00357/MinusAntipodalA33.lean) — Five-term joint recurrences, `H` elimination, and generating-polynomial recurrences for `A33`–`A36`.
- [`MinusAntipodalInversion.lean`](Papers/arxiv_2501_00357/MinusAntipodalInversion.lean) — Mutual equidistribution of all 24 patterns of `A25`–`A36`, OEIS `A102038`, literal `\underline{00}` counterexamples, `countPosAdjEqual` equidistribution, and unified summary theorems for `S1`–`S20` and `A1`–`A36`.

### Supporting Paper-Independent `PaperLib` Modules

- `PaperLib.Combinatorics.PermutationPattern.MeshPattern.Defs` — `Combinatorics.MeshPattern`, shading predicates, grid box coordinates, and `Equiv.Perm.MeshEmbedding`/`meshCount`.
- `PaperLib.Combinatorics.PermutationPattern.MeshPattern.Distribution` — `meshCountDist`, `jointMeshCount`, equidistribution hierarchy, and generating polynomials `jointGenPoly`/`univarGenPoly`.
- `PaperLib.Combinatorics.PermutationPattern.MeshPattern.Symmetry` — Dihedral group `D_4` actions on mesh patterns and `Combinatorics.MeshPattern.BoxedCornerJointConjecture`.
- `PaperLib.Combinatorics.PermutationPattern.InversionVincular` — Tail decomposition `snocEquiv`, left-inversion bijection `permEquiv`, `adjEqualCount`, `posAdjEqualCount`, `AvoidsVincular011`, and exact recurrences on `Combinatorics.InversionSequence`.
- `PaperLib.Combinatorics.Enumerative.StirlingHarmonic` — Unsigned Stirling first-kind Chu–Vandermonde convolution and harmonic-number identities.

## Verification

```bash
lake build
lake exe runLinter --no-build
lake exe module-system 'Papers.arxiv_2501_00357'
lake exe axioms --module 'Papers.arxiv_2501_00357'
```
