module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Vladimir Manuilov (V. Manuilov), "Inverse semigroup of metrics on a double is fundamental",
arXiv:2512.14918v1 (2025), https://arxiv.org/abs/2512.14918v1. Original paper copyright (c) 2025
Vladimir Manuilov, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original author is implied. See README.md. -/

public import Papers.arxiv_2512_14918.DoubleMetric
public import Papers.arxiv_2512_14918.Fundamental
public import Papers.arxiv_2512_14918.HalfLineHomeomorph
public import Papers.arxiv_2512_14918.OrderCriterion

/-!
# Inverse Semigroup of Metrics on a Double is Fundamental (`arXiv:2512.14918v1`)

`sorry`-free Lean 4 formalization of Vladimir Manuilov's paper
*Inverse semigroup of metrics on a double is fundamental*
(`Semigroup_fundamental.tex`, `arXiv:2512.14918v1`), built in
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) on `Mathlib`,
`PaperLib.Algebra.Group.InverseSemigroup`,
`PaperLib.GroupTheory.Semigroup.GreenRelations`,
`PaperLib.GroupTheory.Semigroup.MunnSemilattice`, and
`PaperLib.GroupTheory.Semigroup.Fundamental`. All declarations reside inside
`namespace Papers.arxiv_2512_14918`.

## Main declarations (`Papers.arxiv_2512_14918.*`)

- **Nonnegative half-line homeomorphisms (`HalfLineHomeomorph`)**:
  - `HalfLineHomeomorph.strictMono_of_iciZero`, `HalfLineHomeomorph.apply_zero_of_iciZero`,
    `HalfLineHomeomorph.monotone_coe_of_iciZero`, `HalfLineHomeomorph.strictMono_coe_of_iciZero`,
    `HalfLineHomeomorph.scaleIciZero`, `HalfLineHomeomorph.addIciZero`,
    `HalfLineHomeomorph.piecewiseLinearIciZero`, `HalfLineHomeomorph.exists_iciZero_nat_succ_lt`.
- **Inverse semigroup of metrics on a double (`DoubleMetric`)**:
  - `DoubleMetric`, `DoubleMetric.cross`, `DoubleMetric.ofCross`, `DoubleMetric.star`,
    `DoubleMetric.comp`, `DoubleMetric.one`, `DoubleMetric.zeroAt`.
  - `DoubleMetric.CoarseEquiv`, `DoubleMetricQuotient`, `DoubleMetricQuotient.mk`,
    `DoubleMetricQuotient.instInverseSemigroup`, `DoubleMetricQuotient.instMonoidWithZero`,
    `DoubleMetricQuotient.naturalLE_iff`.
  - `DoubleMetricQuotient.reflectionReal`, `DoubleMetricQuotient.zero_ne_one_real`,
    `DoubleMetricQuotient.not_isIdempotentElem_reflectionReal`.
- **Order criterion and unbounded sequence extraction (`OrderCriterion`)**:
  - `OrderCriterion.FunctionLE`, `OrderCriterion.exists_tendsto_atTop_and_bdd_of_not_functionLE`
    (repaired Lemma 1), `OrderCriterion.not_functionLE_counterexample_zero_one`,
    `OrderCriterion.not_functionLE_counterexample_pos`.
  - `DoubleMetric.crossContinuousMap`, `DoubleMetric.naturalLE_iff_functionLE`,
    `DoubleMetric.exists_unbounded_sequences_of_not_naturalLE` (Corollary 2),
    `DoubleMetric.not_naturalLE_one_zeroAt_real`.
- **Sequence metrics, repaired Lemma 3, and Theorem 4 (`Fundamental`)**:
  - `DoubleMetric.seqMetric`, `DoubleMetric.diagSeqMetric`,
    `DoubleMetric.exists_separated_subseq_of_unbounded`.
  - `DoubleMetric.not_naturalLE_seqMetric_real_aca_aba`,
    `DoubleMetric.not_naturalLE_seqMetric_real_aba_aca`.
  - `DoubleMetricQuotient.exists_strictNaturalLE_mul_pair_of_not_naturalLE` (repaired Lemma 3),
    `DoubleMetricQuotient.isFundamental` (Theorem 4),
    `DoubleMetricQuotient.isFundamental_real_witness`.

## Source correspondence

All references are to `Semigroup_fundamental.tex`
(`arXiv:2512.14918v1`; note lines 72–75 share the `[thm]` counter across `lem`, `cor`, and `thm`, so
the compiled environments are Lemma 1, Corollary 2, Lemma 3, and Theorem 4):
- Lines 122–123 & 274: `PaperLib.GroupTheory.Semigroup.Fundamental` (fundamental inverse
  semigroups, Munn representation injectivity, and $x \prec y \implies x x^* \prec y y^*$).
- Lines 124–151, Eq. `\label{composition}`: `DoubleMetric`.
- Line 152 & Lemma 1 (`\label{lem1}`, lines 154–162), Corollary 2 (`\label{C}`, lines 164–178):
  `OrderCriterion`.
- Equation (2) (`\label{a}`, lines 180–183), Lemma 3 (`\label{main}`, lines 185–265), and
  Theorem 4 (lines 267–277): `Fundamental`.

## Formalization notes

Three preparatory statement discrepancies in `arXiv:2512.14918v1` (with Lean counterexamples on
$\mathbb{R}$ and sharp repairs) are documented in `Papers/arxiv_2512_14918/README.md`
(`## Formalization Notes`):
1. Lemma 1 (`\label{lem1}`, lines 154–162) requires a uniform positive lower bound on $f$.
2. Corollary 2 (`\label{C}`, line 165) reverses `[b] ⪯ [c]` vs `[c] ⪯ [b]`.
3. Lemma 3 (`\label{main}`, lines 180–265) has conflicting single-metric inequalities across
   lines 186 and 231, neither holding in general; replacing the single off-diagonal metric $a$ by
   two diagonal sequence metrics $a_1, a_2$ gives $a_1 [c] a_2^* \prec a_1 [b] a_2^*$ and proves
   Theorem 4 unconditionally.
-/

@[expose] public section

namespace Papers.arxiv_2512_14918

end Papers.arxiv_2512_14918
