# Formalization of `arXiv:2507.00580v1`

## Formalization Notes

All items below refer to the compiled LaTeX source `Paper2rsl.tex` (`arXiv:2507.00580v1`). Every entry is verified with a compiling counterexample on canonical carriers under the paper's standing assumptions alongside the formalized mathematical repair under standard Lean axioms.

### 1. Theorem 4.12 — Lacunary Cauchy Identity LHS vs. Printed RHS (`Paper2rsl.tex`, lines 784–820)

- **Source statement**: Theorem 4.12 (`Paper2rsl.tex`, lines 784–789) writes a single-partition diagonal sum on the left-hand side, $\sum_{\lambda \in \Lambda} \mathcal{S}_\lambda(x)\mathcal{S}_\lambda(y)$, while equating it to
  $$(p - 1)^2 \sum_{i, j \ge 1} g(x_i^{p - 1} y_j^{p - 1}) + \sum_{s \ge 1} \sum_{\alpha, \beta \in \mathbb{Q}_{\lambda, 2s}} K_{\lambda(2s), \alpha} K_{\lambda(2s), \beta} \, g(x^\alpha y^\beta) + p^2 \sum_{s \ge 1} \sum_{\gamma, \delta \in \mathbb{Q}_{\lambda, 2s + 1}} K_{\lambda(2s + 1), \gamma} K_{\lambda(2s + 1), \delta} \, g(x^\gamma y^\delta),$$
  with $g(z) = \sum_{n \ge 0} p^{2n} z^{p^n}$.
- **Note**: In the proof (`Paper2rsl.tex`, lines 794–818), each level-$r$ stratum is summed over pairs $(\lambda_1, \lambda_2)$ independently within $V^r_0 \times V^r_0$, $V^r_s \times V^r_s$, and $W^r_s \times W^r_s$ (which produces $|V^r_0|^2 = (p - 1)^2 p^{2(r - 1)}$, $|V^r_s|^2 = p^{2(r - s)}$, and $|W^r_s|^2 = p^2 p^{2(r - s - 1)}$, yielding $g$ with coefficients $p^{2n}$). By contrast, summing diagonally over single partitions $\lambda \in \Lambda_1(r) \cup \Lambda_2(r)$ yields the unsquared stratum counts $(p - 1) p^{r - 1}$, $p^{r - s}$, and $p \cdot p^{r - s - 1}$, giving prefactors $(p - 1)$, $1$, $p$ and $\tilde{g}(z) = \sum_{n \ge 0} p^n z^{p^n}$ (even if $W^r_0 = V^r_0$ is counted with multiplicity $2$, its level-$r$ multiplicity is $2(p - 1)p^{r - 1}$ rather than $(p - 1)^2 p^{2(r - 1)}$). In addition, lines 816–817 write $\mathbb{Q}^{(s, s)}_{2s + 1}$ instead of the $r = s + 1$ base-level set $\mathbb{Q}^{(s + 1, s)}_{2s + 1}$ (where $p^{r - s - 1} = 1$), and line 786 writes $g(x^\alpha, y^\beta)$ for $g(x^\alpha y^\beta)$.
- **Lean counterexamples** (`Papers/arxiv_2507_00580/LacunaryCauchy.lean`):
  - `lacunary_cauchy_diagonal_ne_printed_rhs`: for every $p \ge 3$, the converged diagonal `MvPowerSeries (ℕ ⊕ ℕ) ℤ` sum differs from `pairedCauchyRHS ℤ p`.
  - `lacunary_cauchy_diagonal_doubleV0_ne_printed_rhs`: for every odd $p \ge 3$, counting $W^r_0$ separately alongside $V^r_0$ still differs from `pairedCauchyRHS ℤ p`.
  - `lacunary_cauchy_real_eval_ne_at_three_half`: at $p = 3$ and $x = y = (1/2, 0, 0, \dots)$, both series converge in `ℝ` with diagonal sum $< 1/4 \le$ printed RHS.
- **Formalized repairs** (`Papers/arxiv_2507_00580/LacunaryCauchy.lean`):
  - `lacunary_cauchy_paired_strata`: proves the exact printed RHS (`pairedCauchyRHS R p`) equals the paired-stratum sum across $V^r_0 \times V^r_0$, $V^r_s \times V^r_s$, and $W^r_s \times W^r_s$.
  - `lacunary_cauchy_diagonal`: proves the exact single-partition diagonal identity `diagCauchyRHS R p` with prefactors $(p - 1), 1, p$ and lacunary series $\tilde{g}(z) = \sum_{n \ge 0} p^n z^{p^n}$.

### 2. All-Level Union Domains $\Lambda_1, \Lambda_2$ in Theorems 3.5 & 3.7 (`Paper2rsl.tex`, lines 410, 435–437, 560–562)

- **Source statement**: Notation (`Paper2rsl.tex`, line 410) defines $\Lambda_1 = \{V^r_0 \cup V^r_s \mid r \ge 1,\; 1 \le s \le r\}$ and $\Lambda_2 = \{W^r_0 \cup W^r_s \mid r \ge 1,\; 1 \le s \le r - 1\}$, and Theorems 3.5 and 3.7 (`lines 435–437, 560–562`) state bijections from $\bigcup_{\lambda \in \Lambda_1} \mathrm{SYT}_p(\lambda)^2 \to G_r$ and $\bigcup_{\lambda \in \Lambda_2} \mathrm{SYT}_p(\lambda)^2 \to SG_r$.
- **Note**: Taking the all-$r$ unions $\Lambda_1, \Lambda_2$ produces infinitely many same-shape tableau pairs (and introduces cross-level hook overlaps such as $\lambda(15, 7) \in W^3_1 \cap V^4_4$ at $p = 3$), which cannot be in bijection with the finite groups $G_r$ and $SG_r$. Fixed-level domains $\Lambda_1(r) = V^r_0 \cup \bigcup_{s = 1}^r V^r_s$ and $\Lambda_2(r) = W^r_0 \cup \bigcup_{s = 1}^{r - 1} W^r_s$ are required.
- **Lean counterexamples** (`Papers/arxiv_2507_00580/RobinsonSchensted.lean`, `HookStrata.lean`):
  - `infinite_sytpAllLevelsPairGr_and_no_equiv`: for $p \ge 3$, `SYTpAllLevelsPairGr p` is infinite and admits no bijection onto `GroupGr p r`.
  - `infinite_sytpAllLevelsPairSGr_and_no_equiv`: for $p \ge 3$, `SYTpAllLevelsPairSGr p` is infinite and admits no bijection onto `GroupSGr p r`.
  - `crossLevel_overlap_hookDiagram_15_7`: witnesses `hookDiagram 15 7 ∈ stratumWs 3 3 1 ∧ hookDiagram 15 7 ∈ stratumVs 3 4 4`.
- **Formalized repairs** (`Papers/arxiv_2507_00580/RobinsonSchensted.lean`):
  - `rsEquivGr : SYTpPairGr p r ≃ GroupGr p r` and `rsEquivSGr : SYTpPairSGr p r ≃ GroupSGr p r` over the fixed-level sets `sytpShapesGr p r` and `sytpShapesSGr p r`.

### 3. Definition of $h'$ — Stratum Range and Scaling Factor (`Paper2rsl.tex`, lines 548–559 vs. lines 96, 564)

- **Source statement**: Lines 548–559 write "For any $1 \le s \le r - 2$" and $k = (2s + 1)p - 2(s + 1)$ in the Type 1–3 definitions of $h'$.
- **Note**: This omits the top non-abelian stratum $s = r - 1$ (so at $r = 2$, $1 \le s \le r - 2$ is empty, leaving only $|W^2_0| = 6 < 18 = |SG_2|$) and omits the factor $p^{r - s - 1}$ in $k = p^{r - s - 1}[(2s + 1)p - 2(s + 1)]$ (e.g., $(2\cdot 1 + 1)\cdot 3 - 2(1 + 1) = 5 \ne 15 = \mathrm{sizeWs}\;3\;3\;1$), whereas line 96 ($W^r_s$) and the proof of Theorem 3.7 at line 564 use $1 \le s \le r - 1$ and $k = p^{r - s - 1}[(2s + 1)p - 2(s + 1)]$.
- **Lean counterexample** (`Papers/arxiv_2507_00580/RobinsonSchensted.lean`): `example_hprime_range_and_scale_erratum`.
- **Formalized repair** (`Papers/arxiv_2507_00580/RobinsonSchensted.lean`): `rsMapSGr` and `rsEquivSGr` covering $W^r_0$ and $W^r_s$ for all $1 \le s \le r - 1$ with `sizeWs p r s`.

### 4. Lemma 4.11.2 & Lemma 4.5 — Stratum Exponent and Range for $W^r_s$ (`Paper2rsl.tex`, lines 773, 722, 699)

- **Source statement**: Lemma 4.11.2 (`Paper2rsl.tex`, line 773) writes the $W^r_s$ leg range as $p^{r - s}[sp - (s + 1)] \le k, k' < (s + 1)p^{r - s}(p - 1)$, and Lemma 4.5 (`line 722`) states $1 \le s \le r$ (Remark 4 item 2 at line 699 likewise writes $SG_s$ and $p^{r - s}[(2s + 1)p - 2(s + 1)]$).
- **Note**: For $W^r_s$, the scaling exponent is $p^{r - s - 1}$ on $1 \le s \le r - 1$ with base group $SG_{s + 1}$ at $r = s + 1$; at $p = 3, r = 3, s = 1$, the printed bound $(s + 1)p^{r - s}(p - 1) = 36$ exceeds the box count $\mathrm{sizeWs}\;3\;3\;1 = 15$ (so leg indices in $[15, 36)$ are invalid).
- **Lean counterexample** (`Papers/arxiv_2507_00580/Semistandard.lean`): `lemma_4_10_printed_leg_bound_exceeds_sizeWs`.
- **Formalized repairs**: `pSchurWs_eq_of_leg` (`LacunaryCauchy.lean`) using `legMinWs` / `legMaxWs`, and `pTableauMonomial_scale_ws` / `pKostkaWs_scale` (`Semistandard.lean`) on $1 \le s$, $s + 1 \le r$ with base $W^{s + 1}_s$.

### 5. Concrete Numerical and Label Typos in Examples 2.2, 3.6, and 3.8

- **Example 2.2 (`Paper2rsl.tex`, line 137)**: prints $\lambda(2, 1)$ for the $3$-box hook diagram `[2, 1]` in $V^1_1$ ($p = 3$), whereas $\lambda(2, 1)$ has $2$ boxes and $B_{2 - t, t}$ additions yield $4$ boxes instead of $\lambda(5, 1 + t) \in W^2_1$. Counterexample: `example_2_2_printed_hookDiagram_two_one_ne`; repair: `example_addHookBlock_three_one` (`Defs.lean`).
- **Example 3.6 (`Paper2rsl.tex`, line 541)**: prints $i_3 = 3$ for $P_{16}, P_{17}, P_{18}$, whereas the displayed row-$0$ entries `[1, 2]` correspond to $t_0 = 1$, $i_3 = 2$, and $j \in \{16, 17, 18\}$ (`i_3 = 3` gives $27 > 18$). Counterexample: `example_3_5_printed_i3_eq_three_ne`; repair: `example_3_5_tableau_numbers_and_rows` (`Tableaux.lean`).
- **Example 3.8 (`Paper2rsl.tex`, line 594)**: for $k = 3, l = 7$ in $W^3_1$ ($p = 3, r = 3, s = 1$), prints $g^{18}\tau^6$ in the $(2, 1)$ matrix entry, whereas Theorem 2.6 yields $g^{18}\tau^4 \ne g^{18}\tau^6$ (consistent with the surrounding entries $g^9\tau^5, g^9\tau^6, g^{18}\tau^5$). Counterexample and repair: `example_3_7_k3_l7_matrix` (`RobinsonSchensted.lean`).

## Source & Attribution

- **Title**: *Study of $p$-Young tableaux, Robinson-Schensted correspondence and the lacunary Cauchy identity of group algebras $KG_{r}$ and $KSG_{r}$*
- **Author(s)**: M. Parvathi, A. Tamilselvi, D. Hepsi
- **Copyright**: Dedicated to the public domain under CC0 1.0 Universal (CC0 1.0) Public Domain Dedication.
- **Source**: https://arxiv.org/abs/2507.00580 (`arXiv:2507.00580v1`); arXiv math.RT (2025)
- **Source Paper License**: CC0 1.0 Universal (CC0 1.0) Public Domain Dedication (https://creativecommons.org/publicdomain/zero/1.0/, legal code: https://creativecommons.org/publicdomain/zero/1.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 4(b) of CC0 1.0; see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

This project formalizes all mathematical definitions, constructions, lemmas, theorems, remarks, and concrete examples in Sections 2–4 of `Paper2rsl.tex` (`arXiv:2507.00580v1`), strictly **under standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s and zero external postulates or open-conjecture hypotheses.

- **Non-theorem prose boundaries**: Introductory historical remarks (Section 1) and future-work outlook prose (Section 5) contain no theorem statements and are omitted.
- **Statement discrepancies**: Where the compiled preprint has domain, range, exponent, matrix-entry, or summation-index mismatches under its standing assumptions (most notably the paired-stratum vs. single-partition diagonal formulation of the lacunary Cauchy identity in Theorem 4.12 and fixed-level vs. all-$r$ domains in Theorems 3.5 & 3.7), both the repaired/complete theorems and compiling genuine-carrier counterexamples are proved in Lean and catalogued in `## Formalization Notes`.

## Canonical Upstream Carriers Reused

All objects and results are built on canonical `TauCeti` and `Mathlib` types:

- `TauCeti.AffineGroup (ZMod (p ^ r))` (`TauCeti.GroupTheory.SpecificGroups.Affine.Basic`) for $G_r = \mathbb{Z}_{p^r} \rtimes \mathbb{Z}_{p^r}^*$, subgroup $SG_r \le G_r$, and `SemidirectProduct`.
- `MonoidAlgebra K G` (`Mathlib.Algebra.MonoidAlgebra.Basic`) for the group algebras $KG_r$ and $KSG_r$.
- `TauCeti.IsPrimitiveIdempotent` (`TauCeti.RingTheory.Idempotents.Primitive.{Basic,Decomposition}`) and `IsPrimitiveRoot` (`Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots`).
- `YoungDiagram` (`Mathlib.Combinatorics.Young.YoungDiagram`) for hook diagrams $\lambda(k, i)$ and Bratteli block chains.
- `Composition` (`Mathlib.Combinatorics.Enumerative.Composition`) for adjacent hook-block merging.
- `Finsupp`, `MvPowerSeries` (`Mathlib.RingTheory.MvPowerSeries.{Basic,PiTopology}`), `PowerSeries`, and `ℝ` (`Mathlib.Basic.Real.Basic`) for $p$-contents, $p$-Schur functions, lacunary series, and real convergence.

## Module Architecture

| Module | Paper Section | Key Declarations & Results |
|:--- |:--- |:--- |
| `Papers/arxiv_2507_00580.lean` | Umbrella | Re-exports all eight modules under `Papers.arxiv_2507_00580`. |
| `Papers/arxiv_2507_00580/Defs.lean` | §2 (Preliminaries) | `GroupGr`, `subgroupSGr`, `GroupSGr`, `groupSGrMulEquivSemidirect`, `hookDiagram`, `HookBlock`, `addHookBlock`, `removeHookBlock`, `example_addHookBlock_three_one`, `example_2_2_printed_hookDiagram_two_one_ne`. |
| `Papers/arxiv_2507_00580/HookStrata.lean` | §2, Remark 2, §3 | `stratumV0`, `stratumVs`, `stratumW0`, `stratumWs`, `lambda1Level`, `lambda2Level`, `sum_sq_irrepDimGr`, `sum_sq_irrepDimSGr`, `legOffsetToIdempotentEquiv`, `example_3_7_idempotentIndices`, `crossLevel_overlap_hookDiagram_15_7`. |
| `Papers/arxiv_2507_00580/Idempotents.lean` | §2, Remark 2 | `idempotentE`, `idempotentESG`, `idempotentT`, `idempotentTSG`, `idempotentT0`, `idempotentT0SG`, multiplication/orthogonality laws, `stratumVsBlockEquiv`, `stratumWsBlockEquiv`, `stratumV0IndexEquiv`. |
| `Papers/arxiv_2507_00580/GroupAlgebra.lean` | §2 (Theorems 2.3–2.6) | `matrixUnitGr`, `matrixUnitSGr`, matrix-unit multiplication laws, `theorem_primitiveIdempotentsGr`, `theorem_primitiveIdempotentsSGr`, `nonvacuity_complex_p3_r2`. |
| `Papers/arxiv_2507_00580/Tableaux.lean` | §3, §3.1 | `SYTpGr`, `SYTpSGr`, `blockTypeNumber`, `blockTypeNumberEquiv`, `tableauIndexGr`, `tableauNumberGr`, `tableauIndexSGr`, `tableauNumberSGr`, `card_sytpGr`, `card_sytpSGr`, `example_3_2_stratumV0_unique`, `example_3_3_stratumWs_entries`, `example_3_5_tableau_numbers_and_rows`, `example_3_5_printed_i3_eq_three_ne`. |
| `Papers/arxiv_2507_00580/RobinsonSchensted.lean` | §3.1–3.2 (Theorems 3.5, 3.7, 3.9, 3.12–3.13) | `rsMapGr`, `rsEquivGr`, `rsMapSGr`, `rsEquivSGr`, `example_3_5_group_images`, `example_3_7_central_matrix`, `example_3_7_k3_l7_matrix`, `example_hprime_range_and_scale_erratum`, `infinite_sytpAllLevelsPairGr_and_no_equiv`, `infinite_sytpAllLevelsPairSGr_and_no_equiv`, `rsMapGr_swap_of_mem_stratumVs`, `rsMapSGr_swap_of_mem_stratumWs`, `pKnuthEquivGr_iff_firstTableau_eq`, `pDualKnuthEquivGr_iff_secondTableau_eq` (and `SGr` counterparts). |
| `Papers/arxiv_2507_00580/Semistandard.lean` | §4 (Lemmas 4.1, 4.4–4.7, 4.9) | `baseBlockSizes`, `mergedBlockSizes`, `card_mergedBlockDiagrams`, `card_mergedBlockDiagrams_vs`, `card_mergedBlockDiagrams_ws`, `SSYTp`, `SSYTp.pContent`, `pTableauMonomial_scale_vs`, `pTableauMonomial_scale_ws`, `pKostka`, `pKostkaVs_scale`, `pKostkaWs_scale`, `lemma_4_10_printed_leg_bound_exceeds_sizeWs`. |
| `Papers/arxiv_2507_00580/LacunaryCauchy.lean` | §4 (Lemma 4.11, Theorem 4.12, Remark 5) | `pSchurShape`, `pSchurV0`, `pSchurVs`, `pSchurWs`, `pSchur*_eq_of_leg`, `lacunarySeriesSq`, `lacunarySeriesLin`, `summable_norm_lacunarySeriesSq_real`, `summable_norm_lacunarySeriesLin_real`, `lacunary_cauchy_paired_strata`, `lacunary_cauchy_diagonal`, `lacunary_cauchy_diagonal_ne_printed_rhs`, `lacunary_cauchy_diagonal_doubleV0_ne_printed_rhs`, `lacunary_cauchy_real_eval_ne_at_three_half`. |

## Verification

```bash
lake build
lake exe runLinter --no-build
lake exe module-system Papers.arxiv_2507_00580
lake exe axioms --module Papers.arxiv_2507_00580
```
