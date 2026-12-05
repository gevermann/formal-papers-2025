# Formalization of `arXiv:2506.11205v1`

This directory contains a complete Lean 4 formalization of Hassan Khandani, *Interpolative Metrics Are Not New: A Study of Generalized Contractions in $b$-Suprametric Spaces* (`arXiv:2506.11205v1`, June 2025).

## Scope

- Every compiled definition, lemma, example, theorem, corollary, and intermediate proof step in `manuscript.tex` (`arXiv:2506.11205v1`) is formalized in Lean 4 with zero `sorry` placeholders.
- A source discrepancy in Example 1 is documented with explicit counterexamples and the repaired separating witness in `## Formalization Notes`.

## Module Map

### Paper Modules (`Papers.arxiv_2506_11205`)

- [`Papers/arxiv_2506_11205.lean`](Papers/arxiv_2506_11205/) — top-level export module importing all paper components.
- [`Papers/arxiv_2506_11205/Preliminaries.lean`](Papers/arxiv_2506_11205/Preliminaries.lean) — Section 1.1: generalized metric hierarchy (Definition 1), Picard sequences and bounded orbits (Definition 2), separate and joint sequential continuity (Definition 3), comparison-function classes $\Theta_1$ and $\Theta_2$ including the exact positive-domain characterization `isCComparisonFunction_iff_pos` (Definition 4), and Berzig's Matkowski fixed-point theorem on complete $b$-suprametric spaces (Theorem 1).
- [`Papers/arxiv_2506_11205/Examples.lean`](Papers/arxiv_2506_11205/Examples.lean) — Section 2: proof that every $(\alpha, c)$-interpolative metric ($0 < \alpha < 1$, $c \ge 0$) is a $b$-metric with index $s = \max(1 + c\alpha, 1 + c(1 - \alpha))$ (Lemma 1), counterexamples for the literal asymmetric exponential distance formula in Example 1, and the repaired complete Jleli–Samet exponential suprametric on $\mathbb{R}$ separating $b$-suprametrics from $b$-metrics.
- [`Papers/arxiv_2506_11205/MainTheorem.lean`](Papers/arxiv_2506_11205/MainTheorem.lean) — Section 2: Ćirić–Matkowski fixed-point theorem on complete $b$-suprametric spaces (Theorem 3) together with all intermediate steps of its proof (adjacent step decay, fixed-lag convergence, five-term $b$-suprametric decomposition, Cauchyness of bounded Picard orbits, fixed-point identification under separate continuity of $\Delta$ or continuity of $T$, and uniqueness).
- [`Papers/arxiv_2506_11205/Corollaries.lean`](Papers/arxiv_2506_11205/Corollaries.lean) — Section 1.1 & Section 2: specializations to strong $b$-suprametric and suprametric spaces (Corollary 1), Berzig's Theorems 3.2 and 2.1 (Corollary 2), $b$-metric spaces (Corollary 3), $(\alpha, c)$-interpolative metric spaces (Corollary 4), unconditional proof of Karapinar et al.'s Theorem 2.2 without a bounded-orbit hypothesis (`theorem2_karapinar`, via automatic Cauchyness of Picard iterates `isCauchySeq_iterate_of_isNonnegInterpolativeMetric`), unconditional Czerwik and Kajántó–Lukács $b$-metric Matkowski theorem (`corollary_czerwik_kajanto_bmetric`), and non-degenerate separating non-vacuity witnesses (`corollary1_nonvacuous_on_jleliSametSuprametric`, `theorem3_nonvacuous_on_expSuprametric`, `theorem2_nonvacuous_on_sqDist`).

### Supporting Reusable Modules (`PaperLib`)

- `PaperLib.Topology.BMetricSpace.Basic` — $b$-metrics, convergence, Cauchy sequences, completeness, bounded sets, and induced topology.
- `PaperLib.Topology.SuprametricSpace.Basic` — semimetrics, strong $b$-metrics, suprametrics, $b$-suprametrics, strong $b$-suprametrics, $(\alpha, c)$-interpolative metrics, embeddings, and the exponential suprametric witness.
- `PaperLib.Topology.SuprametricSpace.Topology` — sequential separate and joint continuity, uniqueness of sequential limits, short-step chain bounds, and automatic sequential continuity for strong $b$-suprametrics, suprametrics, and interpolative metrics.
- `PaperLib.Topology.SuprametricSpace.Contraction` — Picard orbits, bounded-orbit predicates, Berzig's Matkowski fixed-point theorem, and Ćirić–Matkowski fixed-point theorems on $b$-suprametric spaces.
- `PaperLib.Topology.FixedPoint.ComparisonFunction` — Matkowski–Rus comparison functions ($\Theta_1$) and $c$-comparison functions ($\Theta_2$).

## Formalization Notes

This document records mathematical discrepancies identified during the Lean 4 formalization of Hassan Khandani, *Interpolative Metrics Are Not New: A Study of Generalized Contractions in $b$-Suprametric Spaces* (`arXiv:2506.11205v1`, `manuscript.tex`).

## Source & Attribution

- **Title**: *Interpolative Metrics Are Not New: A Study of Generalized Contractions in $b$-Suprametric Spaces*
- **Author(s)**: Hassan Khandani
- **Copyright**: Copyright © 2025 Hassan Khandani (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2506.11205 (`arXiv:2506.11205v1`); arXiv math.MG (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## 1. Missing Absolute Value and Diagonal Inequality in Example 1

- **Location**: `manuscript.tex`, Section 2, Example 1 (`\label{supexm}`, lines 290–304, `arXiv:2506.11205v1`).
- **Compiled statement**:
  The displayed definition sets $X = \mathbb{R}$ and
  $$S(x, y) = \begin{cases} \exp(x - y) & x \ne y, \\ 0 & \text{otherwise}, \end{cases}$$
  and asserts for all $x \ne y$ and $z \in \mathbb{R}$ that
  $$S(x, y) = \exp(x - y) = \exp(x - z)\exp(z - y) \le \exp(x - z) + \exp(z - y) + \exp(x - z)\exp(z - y) \le S(x, z) + S(z, y) + S(x, z)S(z, y),$$
  concluding that $S$ is a suprametric with $s = c = 1$.
- **Note**:
  1. *Omitted absolute value*: Unlike the cited source (Jleli and Samet, 2018, Example 2.4), the exponent writes $x - y$ instead of $|x - y|$. Without the absolute value, $S(1, 0) = e \ne e^{-1} = S(0, 1)$, so $S$ is asymmetric and fails to be a semimetric, suprametric, $b$-metric, or $b$-suprametric for any choice of parameters.
  2. *Diagonal evaluation in the intermediate inequality*: Even for $x \ne y$, the inequality $\exp(x - z) + \exp(z - y) + \exp(x - z)\exp(z - y) \le S(x, z) + S(z, y) + S(x, z)S(z, y)$ fails whenever $z = x$ or $z = y$, since $S(x, x) = 0$ whereas $\exp(0) = 1 > 0$ (e.g., at $x = 1$, $y = 0$, $z = 1$, the left-hand side is $1 + 2e$ while the right-hand side is $e$).
- **Formalized counterexamples and repair** (in [`Papers/arxiv_2506_11205/Examples.lean`](Papers/arxiv_2506_11205/Examples.lean)):
  - Counterexamples for the literal printed formula:
    - `Papers.arxiv_2506_11205.literalExpDistance_asymmetric` ($S(1, 0) \ne S(0, 1)$),
    - `Papers.arxiv_2506_11205.not_isSemiMetric_literalExpDistance`,
    - `Papers.arxiv_2506_11205.not_isSuprametric_literalExpDistance`,
    - `Papers.arxiv_2506_11205.not_isBSuprametric_literalExpDistance`,
    - `Papers.arxiv_2506_11205.not_forall_exp_sum_le_literalExpDistance` (refuting the universal intermediate inequality at $x = 1, y = 0, z = 1$).
  - Repaired separating witness:
    - Restoring $|x - y|$ in `Papers.arxiv_2506_11205.jleliSametSuprametric` ($S(x, y) = \exp(|x - y|)$ for $x \ne y$ and $S(x, x) = 0$) and handling the diagonal cases $z = x$ and $z = y$ separately yields a complete $1$-suprametric (and $(1, 1)$-$b$-suprametric) on $\mathbb{R}$ that is not an $s$-$b$-metric for any constant $s \in \mathbb{R}$ (`isSuprametric_one_jleliSametSuprametric`, `isBSuprametric_one_one_jleliSametSuprametric`, `not_isBMetric_jleliSametSuprametric`, `isComplete_jleliSametSuprametric`, and `exists_complete_suprametric_not_isBMetric`).
