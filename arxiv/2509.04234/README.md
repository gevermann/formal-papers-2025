# Formalization of `arXiv:2509.04234v1`

Lean 4 formalization of Sanjaye Ramgoolam and Michał Studziński, *"Simple harmonic oscillators from non-semisimple walled Brauer algebras"*, `arXiv:2509.04234v1`.

## Source & Attribution

- **Title**: *Simple harmonic oscillators from non-semisimple walled Brauer algebras*
- **Author(s)**: Sanjaye Ramgoolam, Michał Studziński
- **Copyright**: Copyright © 2026 Sanjaye Ramgoolam, Michał Studziński (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2509.04234 (`arXiv:2509.04234v1`); arXiv hep-th (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All theorems in `Papers/arxiv_2509_04234/` and its supporting `PaperLib/` modules are proved under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s, zero `megatheorem`s, and zero conjecture axioms.

Every compiled mathematical definition, identity, theorem, proposition, observation, remark, explicit modified-dimension formula (`l = 1, 2, 3, 4`), oscillator counting theorem, green-node bijection, and Appendix B mixed tensor verification in `arxiv-resubV4.tex` (`arXiv:2509.04234v1`) is formalized in `namespace Papers.arxiv_2509_04234`. Four literal statement/formula discrepancies found in the preprint (Section 4 kernel equality, Section 5.3.3 boxed polynomial, Section 7 deep red-node summation formula, and Section 8 depth-`d` middle equality) are disproved verbatim under standard Lean axioms and replaced by their sharp repaired theorems (see [Formalization Notes](#formalization-notes)). Section 9 (*Discussions and Outlook*) consists of informal future-research directions, and Appendix A documents the ancillary Mathematica notebook (`anc/Restricted-Brattelli-Diagrams-Revised.nb`) whose restricted Bratteli diagram (`RBD`) specification is formalized directly via `InRBDAtLevel` and `InRBD`.

## Module Map

### Supporting `PaperLib/` Modules

- [`PaperLib/Algebra/BrauerAlgebra/Walled.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Algebra/Algebra/BrauerAlgebra/Walled.lean): Walled Brauer diagrams (`WalledBrauer.IsWalled`), subalgebra `WalledBrauer.walledSubalgebra R δ m n` of rank `(m + n)!`, and partial transposition `WalledBrauer.partialTransposeDiagram` / `WalledBrauer.partialTransposeGroupAlg`.
- [`PaperLib/RepresentationTheory/ClassicalGroups/MixedTensor.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/RepresentationTheory/ClassicalGroups/MixedTensor.lean): Mixed tensor space `MixedTensor.MixedTensorSpace`, representations `mixedTensorRep` (`GL_N`) and `mixedTensorUnitaryRep` (`U(N)`), walled Brauer action `walledBrauerAction`, partial-transpose intertwining, and mixed Schur–Weyl duality.
- [`PaperLib/RepresentationTheory/ClassicalGroups/MixedTensorDimension.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/RepresentationTheory/ClassicalGroups/MixedTensorDimension.lean): Characteristic-zero image and kernel dimensions (`MixedTensor.finrank_range_walledBrauerAction`, `MixedTensor.ker_walledBrauerAction_ne_bot_of_lt`).

### `Papers/arxiv_2509_04234/` Modules

- [`../arxiv_2509_04234.lean`](Papers/arxiv_2509_04234/): Root module re-exporting all nine paper leaves below.
- [`Defs.lean`](Papers/arxiv_2509_04234/Defs.lean): Brauer triples `BrauerTriple m n`, heights `ht`, admissibility `IsAdmissible`, exclusion `IsExcluded`, excess `excess`, mixed highest weights `mixedWeight`, Weyl dimension `weylDim`, stable dimension `stableDim`, Bratteli paths `BratteliPath`, admissible path counts `admissiblePathCount`, modifications `deltaMod`, `IsUnmod`/`IsMod`, deficit `deficitDelta`, RBD predicates `InRBDAtLevel`/`InRBD`, red-node counters, and `univOscSeries` (`OEIS A000714`).
- [`BratteliSchurWeyl.lean`](Papers/arxiv_2509_04234/BratteliSchurWeyl.lean): Bratteli path counting (`pathCount_eq_stableDim`), Pieri branching for `mixedTensorUnitaryRep` (`trace_pow_mul_trace_inv_pow_eq_sum_brauerTriple`, `char_mixedTensorUnitaryRep_eq_sum`), power identities (`NstablePowerIds`, `NunstablePowerIds`), and dimension-square deficit identities (`finrank_range_walledBrauerAction_eq_sum_sq_admissiblePathCount`, `deficitDelta_eq_sub`, `deficitDelta_eq_sub_standardCount`).
- [`KernelExamples.lean`](Papers/arxiv_2509_04234/KernelExamples.lean): Trace and partial-transpose identities (`vanMultTr_iff`, `partTranspTraceEq`), disproof of the literal Section 4 kernel equality (`ker_permAction_ne_ker_walledAction_literal`) and sharp partial-transpose repair (`ker_walledBrauerAction_eq_image_partialTransposeGroupAlg`, `kerWalledBrauerEquivKerPermAction`), plus explicit `l = 1, 2` deficit and kernel dimension formulas (`deficitDelta_sub_one`, `deficitDelta_sub_two`, `kernel_dim_balance_sub_two`).
- [`RedStructure.lean`](Papers/arxiv_2509_04234/RedStructure.lean): Fundamental invariant `simpEq` and `simpImp`, deepest excluded node (`deepestRedTriple`, Proposition 6), layer bounds (`depth_le_sub_one_of_inRBD`, `exists_inRBD_of_le`), excess bounds (`excess_le_min_of_inRBD`, Proposition 8), `(m, n)`-stability (`stableRBDEquiv`, Proposition 9), and exact red-node counts (`card_redNodes_inRBD_eq_redNodeCount`, `redNodeCount_eq_sum_k`).
- [`ModifiedDims.lean`](Papers/arxiv_2509_04234/ModifiedDims.lean): Hook/two-column Young diagram families, level-by-level inadmissible path recursion (`inadmDim_succ_eq`), and exact modified dimensions and deficit polynomials for `l = 2` (`isMod_l2_iff`, `deficitDelta_l2_eq`, `deficitDelta_l2_seq`) and `l = 3` (`isMod_l3_2n_iff`, `deficitDelta_l3_2n_eq`, `isMod_l3_iff`, `deficitDelta_l3_eq`, `deficitDelta_l3_3n_eq`, plus check sequences).
- [`ModifiedDimsL4.lean`](Papers/arxiv_2509_04234/ModifiedDimsL4.lean): General `l = 4` inadmissible path recursion and modified triples `l4ModTriple1`..`l4ModTriple9`, Case 5.3.1 (`isMod_l4_2n_iff`, `deficitDelta_l4_2n_eq`, `deficitDelta_l4_2n_seq`), Case 5.3.2 (`isMod_l4_3n_iff`, `deficitDelta_l4_3n_eq`, `deficitDelta_l4_3n_seq`), Case 5.3.3 (`isMod_l4_iff`, sharp symmetric repair `deficitDelta_l4_eq`, `deficitDelta_l4_m5_seq`), and disproofs of the printed Section 5.3.3 boxed polynomial (`diagFormula_paper_pos_ne_at_5_5`, `diagFormula_paper_neg_ne_at_5_6`).
- [`HarmonicOscillator.lean`](Papers/arxiv_2509_04234/HarmonicOscillator.lean): Restricted partition identity `deepRedCount_eq_sum_partitions`, Euler-product identity `deepRedSeries_eq_univOscSeries`, piecewise shallow/deep red-node theorem `redNodeCount_piecewise_univOsc`, `Δ = 1` higher-depth counts (`redNodeCountAbove_one`, `redNodeCountAbove_zero_one`), `s = 1..12` and `l = 18, 19, 20` tables, and counterexamples to the literal Section 7 deep red-node summation formula (`literal_Rdeps1_unconstrained_ne_at_two`, `literal_Rdeps1_upper_bound_ne_at_three`).
- [`GreenBijection.lean`](Papers/arxiv_2509_04234/GreenBijection.lean): Step classification (`StepDownKind`, `StepUpKind`), `C^+` ancestor chain, minimal-depth red ancestor `firstRedAncestor` and injectivity (`firstRedAncestor_injective`), surjectivity (`exists_green_of_red_delta_one`), depth-`0` equivalence `greenAtZeroEquivRedDeltaOne` (`greenNodeCount_zero_eq_deepRedCount`), sharp depth-`d` theorem `greenNodeCount_depth`, and disproof of the literal Section 8 depth-`d` middle equality (`greensUniv1_paper_false`).
- [`SmallCases.lean`](Papers/arxiv_2509_04234/SmallCases.lean): Disjoint partition `brauerTriple_partition_three_way`, Remark 1 (`two_mul_k_lt_sub_one_of_isExcluded`), symbolic Weyl dimensions (`weylDim_cast_rat_eq_block_prod`), and explicit Appendix B checks for `(2, 1)`, `(2, 2)`, and `(3, 3)` (`case21_*`, `case22_*`, `case33_*`).

## Formalization Notes

Below are detailed citations (`arxiv-resubV4.tex` line numbers), Lean disproof theorems, sharp repairs, and minor typographical corrections in `arXiv:2509.04234v1`.

Source file: `arxiv-resubV4.tex` (`arXiv:2509.04234v1`, Sanjaye Ramgoolam and Michał Studziński, *"Simple harmonic oscillators from non-semisimple walled Brauer algebras"*).

All discrepancies below are disproved or repaired strictly inside `namespace Papers.arxiv_2509_04234` under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

### 1. Substantive Formula & Statement Discrepancies (Disproved & Repaired)

1. **Section 4 (`arxiv-resubV4.tex:766–771`) — Literal kernel equality $\ker(\rho_{N,m+n}) = \ker(\rho_{N,m,n})$**
   - **Preprint statement**: Lemma 1 at `arxiv-resubV4.tex:766–771` states $\ker(\rho_{N,m+n}) = \ker(\rho_{N,m,n})$ directly as subspaces (identifying elements of $\mathbb{C}[S_{m+n}]$ and $B_N(m,n)$ without partial transposition).
   - **Discrepancy & Lean disproof**: Embedding $\ker(\rho_{N,m+n}) \subseteq \mathbb{C}[S_{m+n}]$ and $\ker(\rho_{N,m,n}) \subseteq B_N(m,n)$ into the ambient Brauer algebra $B_N(m+n)$ yields distinct subspaces even at $(N, m, n) = (1, 1, 1)$: $1 - (1\;2) \in \ker(\rho_{1,2})$ maps outside the walled subalgebra, while $1 - e_{1,2} = P^t_{1,1}(1 - (1\;2)) \in \ker(\rho_{1,1,1})$ lies outside $\mathbb{C}[S_2]$. Formalized in `Papers.arxiv_2509_04234.ker_permAction_ne_ker_walledAction_literal` (with witnesses `swapDiff_mem_ker_permAction_not_mem_walledSubalgebra` and `capCupDiff_mem_ker_walledAction_not_mem_range_ofPerm` in [`KernelExamples.lean`](Papers/arxiv_2509_04234/KernelExamples.lean)).
   - **Sharp repair**: Partial transposition $P^t_{m,n}$ provides the exact isomorphism $\ker(\rho_{N,m,n}) = P^t_{m,n}(\ker(\rho_{N,m+n}))$, formalized in `ker_walledBrauerAction_eq_image_partialTransposeGroupAlg`, `ker_permTensorActionAlgHom_eq_image_partialTransposeGroupAlg_symm`, `kerWalledBrauerEquivKerPermAction`, and `finrank_ker_walledBrauerAction`.

2. **Section 5.3.3 (`arxiv-resubV4.tex:1570–1575`) — Boxed polynomial for `6 * Δ(m, n; m + n - 4)`**
   - **Preprint statement**: Lines `1571–1574` print
     $$\frac{1}{6}\Big(6 m^5 n + m^4 (-3 - 54 n + 6 n^2) + 2 m^3 (9 + 92 n - 39 n^2 + 10 n^3) - \backslash\backslash + 3 (12 - 14 n + 15 n^2 - 6 n^3 + n^4) + 3 m^2 (-15 - 84 n + 80 n^2 - 33 n^3 + 3 n^4) + m (42 + 140 n - 252 n^2 + 148 n^3 - 33 n^4 + 3 n^5)\Big).$$
   - **Discrepancies & Lean disproofs**: In addition to the ambiguous `- \cr +3(...)` sign at the line break, the $3m^2(\dots)$ and $m(\dots)$ factors misprint $(68n^2 - 26n^3 + 2n^4)$ as $(80n^2 - 33n^3 + 3n^4)$ and $(184n^3 - 54n^4 + 6n^5)$ as $(148n^3 - 33n^4 + 3n^5)$ (which happen to cancel along the diagonal $m = n$):
     - Under the `+3(...)` reading (`diagFormulaPaperNumPos`), `diagFormula_paper_pos_ne_at_5_5` in [`ModifiedDimsL4.lean`](Papers/arxiv_2509_04234/ModifiedDimsL4.lean) disproves the formula at $(m, n) = (5, 5)$: $6 \Delta(5, 5; 6) = 159384 \neq 160536$ ($\Delta = 26564 \neq 26756$).
     - Under the `-3(...)` reading (`diagFormulaPaperNumNeg`), the polynomial agrees accidentally at $(5, 5)$ and $(6, 6)$ but fails off the diagonal: `diagFormula_paper_neg_ne_at_5_6` disproves it at $(m, n) = (5, 6)$: $6 \Delta(5, 6; 7) = 329976 \neq 326736$ ($\Delta = 54996 \neq 54456$).
   - **Sharp repair**: `deficitDelta_l4_eq` in [`ModifiedDimsL4.lean`](Papers/arxiv_2509_04234/ModifiedDimsL4.lean) proves the symmetric polynomial
     $$6\Delta(m, n; m+n-4) = 6m^5n + m^4(6n^2 - 54n - 3) + 2m^3(10n^3 - 39n^2 + 92n + 9) + 3m^2(2n^4 - 26n^3 + 68n^2 - 84n - 15) + m(6n^5 - 54n^4 + 184n^3 - 252n^2 + 140n + 42) - 3(n^4 - 6n^3 + 15n^2 - 14n + 12)$$
     for all $m, n \ge 5$, matching all numerical checks (`deficitDelta_l4_m5_seq`).

3. **Section 7 (`arxiv-resubV4.tex:1923`, `1938`) — Deep red-node summation limits and missing constraint**
   - **Preprint statement**: The deep red-node summation formula (`arxiv-resubV4.tex:1923`) writes $\sum_{l_2=0}^{s-l_2}$ (repeated in line `1938`) and omits the constraint $\delta(s, l_1 + l_2 + 2k + \Delta)$ from the sum at line `1923`.
   - **Discrepancies & Lean disproofs**:
     - Without the $\delta(s, l_1 + l_2 + 2k + \Delta)$ constraint, the nested sum evaluates to $4 \neq 3 = \mathcal{R}_{\mathrm{deep}}(2)$ at $s = 2$: `literal_Rdeps1_unconstrained_ne_at_two` in [`HarmonicOscillator.lean`](Papers/arxiv_2509_04234/HarmonicOscillator.lean).
     - Even with $\delta(s, l_1 + l_2 + 2k + \Delta)$ restored, keeping the printed upper limit $l_2 \le s - l_2$ (instead of $s - l_1$) drops $l_2 = 2$ at $s = 3$, giving $7 \neq 9 = \mathcal{R}_{\mathrm{deep}}(3)$: `literal_Rdeps1_upper_bound_ne_at_three`.
   - **Sharp repair**: `deepRedCount_eq_sum_partitions` proves the exact constrained identity with $l_2 \le s - l_1$ and $\delta(s, l_1 + l_2 + 2k + \Delta)$.

4. **Section 8 (`arxiv-resubV4.tex:2157`) — Printed `0^+` instead of `d^+` at general depth `d`**
   - **Preprint statement**: Line `2157` prints $\mathcal{G}(l, d) = \mathcal{R}(l, 0^+, \Delta = 1) = \mathcal{Z}_{\mathrm{univ}}(l - d - 1)$.
   - **Discrepancy & Lean disproof**: The middle term $\mathcal{R}(l, 0^+, \Delta = 1) = \mathcal{Z}_{\mathrm{univ}}(l - 1)$ holds only at $d = 0$, not for $d \ge 1$. At $(l, d) = (3, 1)$, `greensUniv1_paper_false` in [`GreenBijection.lean`](Papers/arxiv_2509_04234/GreenBijection.lean) proves `redNodeCountAbove 3 0 1 ≠ deepRedCount (3 - 1 - 1)` ($3 \neq 1$).
   - **Sharp repair**: `greenNodeCount_depth` proves $\mathcal{G}(l, d) = \mathcal{R}(l, d^+, \Delta = 1) = \mathcal{Z}_{\mathrm{univ}}(l - 1 - d)$ for $l \ge 2$, $\min(m, n) \ge 2l - 3$, and $d \le l - 1$.

### 2. Minor Index, Table, and Notational Typos Repaired

- **Section 1 (`arxiv-resubV4.tex:201`)**: Summary mentions red nodes at depths $1 \le d \le l$; Section 6 (`depth_le_sub_one_of_inRBD`) proves $0 \le d \le l - 1$ (red nodes at $1 \le d \le l - 1$).
- **Section 5.1 (`arxiv-resubV4.tex:1038`)**: Prints $d_{m,n}(\gamma')$ with $\gamma' = (0, [1^{n-1}], [1^{m-1}])$ for the $B_N(m, n - 1)$ triple $(0, [1^m], [1^{n-1}])$ (the $n-1$ vs. $m$ indices are swapped in the text before the factorial formula on line `1040`, where `0!(n-1)!(m-1)!` matches $d_{m,n-1}$). Formalized directly via `inadmDim_l2_depth0`.
- **Section 5.2 (`arxiv-resubV4.tex:1220`, `1253`)**: Line `1220` prints $\gamma_1' = (0, [2, 1], [1^{n-1}])$ omitting $1^{m-2}$ from $[2, 1^{m-2}]$ (line `1222` uses the correct $(m-2)!$); line `1253` cites the $l = 2$ modified-dimension equation instead of the $l = 3$ boxed formula (`deficitDelta_l3_eq`, `deficitDelta_l3_m4_seq`).
- **Section 5.3.1 (`arxiv-resubV4.tex:1265`, `1318`, `1320`)**: Line `1265` prints $\gamma_2 = (1, [1], [2^2, 1^{n-3}])$ instead of $[2^2, 1^{n-5}]$ (matching line `1280` and repaired in `l4_2nModTriple2`); line `1318` misprints $(n-1)!$ as `( n-10!`; line `1320` writes $\gamma_5' = (0, [2], [1^{n-5}])$ in $B_N(2, n - 1)$ alongside $d_{2,n-1}(\gamma_5') = 2!(n-2)!/(0!2!(n-2)!) = 1$ (the $B_N(2, n - 2)$ triple $(0, [2], [1^{n-2}])$; bypassed by the exact recursion `inadmDim_l4_depth0_eq`).
- **Section 5.3.2 (`arxiv-resubV4.tex:1457`)**: Prints "from $n = 5$ to $n = 10$" for the 5-term sequence $\{4073, 10769, 24829, 51425, 97805\}$, which covers $5 \le n \le 9$ (`deficitDelta_l4_3n_seq`).
- **Section 5.3.3 (`arxiv-resubV4.tex:1585`)**: Prints "$5 \le n < 14$" for the 10-term check sequence matching line `1577`, which covers $5 \le n \le 14$ (`deficitDelta_l4_m5_seq`).
- **Section 7 (`arxiv-resubV4.tex:2099`)**: Prints summand $\mathcal{R}(l, d, \Delta = 1)$ instead of $\mathcal{R}(l, d', \Delta = 1)$ (corrected in line `2100` and `redNodeCountAbove`).
- **Appendix B, `(2, 1)` (`arxiv-resubV4.tex:2558`, `2576`)**: Table row 3 and line `2576` print $(0, [], [])$ instead of $(1, [1], [])$ (`triple21_3`).
- **Appendix B, `(2, 2)` at $N = 1$ (`arxiv-resubV4.tex:2637–2638`)**: Prints $\gamma_7$ and $1^3 = 1$ instead of $\gamma_6 = (2, [], [])$ and $1^4 = 1$ (`case22_N1`).
- **Appendix B, `(3, 3)` Table (`arxiv-resubV4.tex:2656`, `2671`)**: Line `2656` duplicates row 2's weight $(3, 0^{N-3}, -1, -2)$ for $\gamma_3 = (0, [3], [1,1,1])$ instead of $[3, 0^{N-4}, -1, -1, -1]$ (`mixedWeight_triple33_3`), and line `2671` prints $(2, [], [])$ instead of $(3, [], [])$ (`triple33_15`).
- **Appendix B, `(3, 3)` at $N = 4$ (`arxiv-resubV4.tex:2692`, `2703`, `2705`)**: Lines `2692` and `2703` omit $\gamma_5 = (0, [2,1], [2,1])$ from $\mathrm{Unmod}(3,3,4)$ and $\widehat{\mathrm{BRT}}(3,3)$ (although its Weyl dimension $175$ and multiplicity $4$ appear in lines `2705` and `2710`), and line `2705` prints $45$ only once instead of twice for $\gamma_{11}$ and $\gamma_{12}$ (`case33_N4`).
- **Appendix B, `(3, 3)` at $N = 3$ (`arxiv-resubV4.tex:2717`, `2719`)**: Line `2717` omits $\gamma_{13} = (1, [1^2], [1^2])$ (height $4 > 3$) from $\mathrm{Excl}(3,3,3)$, and line `2719` misprints excluded $\gamma_3$ for $\gamma_4 = (0, [2,1], [3])$ (`case33_N3`).
