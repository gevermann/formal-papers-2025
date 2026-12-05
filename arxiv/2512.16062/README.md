# Formalization of `arXiv:2512.16062v2`: A Note on the Maximum Ratio Between Chromatic Number and Clique Number

Lean 4 formalization of Igor Araujo, Rafael Filipe, and Rafael Miyazaki, *A note on the maximum ratio between chromatic number and clique number* (`arXiv:2512.16062v2`).

## Formalization Notes

Source: Igor Araujo, Rafael Filipe, and Rafael Miyazaki, *A note on the maximum ratio between chromatic number and clique number*, `arXiv:2512.16062v2`, `Max_ratio_v2.tex`.

1. **Section 1.1 — direction of the arithmetic majorization justifying Conjecture 1.5 $\Rightarrow$ Conjecture 1.4.**
   - **Compiled text (`Max_ratio_v2.tex`, Section 1.1)**: Following Conjecture 1.5, the text states: *"It is easy to see that if $s_1 \le s_2 \le t_2 \le t_1$ and $s_1 t_1 \le s_2 t_2$, then $s_1 + t_1 \le s_2 + t_2$ and therefore Conjecture 1.5 implies Conjecture 1.4."*
   - **Counterexample to the literal arithmetic implication**: For positive integers $(s_1, s_2, t_2, t_1) = (3, 5, 6, 9)$ (and likewise $(3, 5, 5, 8)$), one has $3 \le s_1 < s_2 < t_2 < t_1$ and $s_1 t_1 = 27 \le 30 = s_2 t_2$, whereas $s_1 + t_1 = 12 > 11 = s_2 + t_2$. This counterexample is formalized under standard Lean axioms in `Papers.arxiv_2512_16062.exists_strict_pos_mul_le_and_add_gt` and `Papers.arxiv_2512_16062.not_forall_pos_add_le_of_mul_le` (in `Papers/arxiv_2512_16062/LowerAndLimit.lean`), as well as `SimpleGraph.exists_three_le_mul_le_and_add_gt` and `SimpleGraph.not_forall_add_le_of_mul_le`.
   - **Amended justification**: The implication stated in the text — that the multiplicative form of the Diagonal Conjecture (Conjecture 1.5) implies the additive Diagonal Conjecture (Conjecture 1.4) — holds as stated, via the converse arithmetic majorization: whenever $s_1 \le s_2 \le t_2 \le t_1$ and $s_1 + t_1 \le s_2 + t_2$, one has $s_1 t_1 \le s_2 t_2$ (`Papers.arxiv_2512_16062.mul_le_of_ordered_add_le` and `Papers.arxiv_2512_16062.multRamseyDiagonalConjecture_imp_ramseyDiagonalConjecture`).

## Source & Attribution

- **Title**: *A note on the maximum ratio between chromatic number and clique number*
- **Author(s)**: Igor Araujo, Rafael Filipe, Rafael Miyazaki
- **Copyright**: Copyright © 2026 Igor Araujo, Rafael Filipe, Rafael Miyazaki (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2512.16062v2 (`arXiv:2512.16062v2`); arXiv math.CO (2026; v1 submitted Dec 2025, v2 updated Feb 2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Conditional Hypotheses

- **Explicit conjecture/preprint hypotheses (not kernel axioms):**
  - `SimpleGraph.WeakMultRamseyDiagonalConjecture` (`Papers.arxiv_2512_16062.WeakMultRamseyDiagonalConjecture`, Conjecture 1.1 of `arXiv:2512.16062v2`) — passed as an explicit `Prop` hypothesis binder to `Papers.arxiv_2512_16062.diagRamseyLimSup_eq_offDiagRamseyLimSup`, `Papers.arxiv_2512_16062.tendsto_normalizedMaxRatio_of_tendsto`, `Papers.arxiv_2512_16062.tendsto_maxChiOmegaRatio_div_of_tendsto`, `Papers.arxiv_2512_16062.maxChiOmegaRatio_sub_isLittleO_of_tendsto`, `Papers.arxiv_2512_16062.limsup_normalizedMaxRatio_le_logb_sq_of_gnnw_of_weakMultRDC`, `Papers.arxiv_2512_16062.limsup_normalizedMaxRatio_lt_of_gnnw_of_weakMultRDC`, `Papers.arxiv_2512_16062.eventually_maxChiOmegaRatio_lt_of_gnnw_of_weakMultRDC`, `Papers.arxiv_2512_16062.exists_isLittleO_maxChiOmegaRatio_le_of_gnnw_of_weakMultRDC`, and the second branch of `Papers.arxiv_2512_16062.maxChiOmegaRatio_upper_bounds_of_gnnw`.
  - `SimpleGraph.GnnwOffDiagonalBoundHypothesis` (`Papers.arxiv_2512_16062.GnnwOffDiagonalBoundHypothesis`, Eq. (11) of `arXiv:2512.16062v2`, citing Gupta–Ndiaye–Norin–Wei, `arXiv:2407.19026`) — passed as an explicit `Prop` hypothesis binder to `Papers.arxiv_2512_16062.offDiagRamseyLimSup_le_sSup_ramseyEntropyObj`, `Papers.arxiv_2512_16062.offDiagRamseyLimSup_sq_lt_of_gnnw`, `Papers.arxiv_2512_16062.limsup_normalizedMaxRatio_lt_of_gnnw`, `Papers.arxiv_2512_16062.eventually_maxChiOmegaRatio_lt_of_gnnw`, `Papers.arxiv_2512_16062.exists_isLittleO_maxChiOmegaRatio_le_of_gnnw`, `Papers.arxiv_2512_16062.exists_lt_three_point_seven_two_isLittleO_maxChiOmegaRatio_le_of_gnnw`, `Papers.arxiv_2512_16062.limsup_normalizedMaxRatio_le_logb_sq_of_gnnw_of_weakMultRDC`, `Papers.arxiv_2512_16062.limsup_normalizedMaxRatio_lt_of_gnnw_of_weakMultRDC`, `Papers.arxiv_2512_16062.eventually_maxChiOmegaRatio_lt_of_gnnw_of_weakMultRDC`, `Papers.arxiv_2512_16062.exists_isLittleO_maxChiOmegaRatio_le_of_gnnw_of_weakMultRDC`, and `Papers.arxiv_2512_16062.maxChiOmegaRatio_upper_bounds_of_gnnw`.

## Scope & Foundations

All theorems in `Papers.arxiv_2512_16062` are proved under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`) on canonical `SimpleGraph` carriers (`SimpleGraph.chromaticNumber`, `SimpleGraph.cliqueNum`, `SimpleGraph.indepNum`, and two-color clique Ramsey numbers `SimpleGraph.cliqueRamsey`).

- **Unconditional results (proved under standard Lean axioms with no external hypotheses)**:
  - **Theorem 2.1 & Theorem 2.2**: For $f(n) := \max_{|V(G)| = n} \chi(G) / \omega(G)$ and $g(n) := \frac{(\log_2 n)^2}{n} f(n)$, Theorem 2.1 establishes $\limsup_{n \to \infty} g(n) = M^2$ and Theorem 2.2 establishes $\liminf_{n \to \infty} g(n) \ge L^2$, where $L := \liminf_{k \to \infty} \frac{\log_2 R(k, k)}{k}$ and $M := \limsup_{t \to \infty} \max_{1 \le s \le t} \frac{\log_2 R(s, t)}{\sqrt{s t}}$.
  - **Lemma 2.3**: Erdős's greedy independent-set coloring bound $\chi(G) \le \frac{|V|}{r} + m_0$, proved for both induced subgraphs and arbitrary `SimpleGraph.Subgraph`s.
  - **Erdős's 1967 asymptotic bounds**: Combining $L \ge 1/2$ and the sharp binary-entropy inequality $H_2(x) \le 2 \sqrt{x(1 - x)}$ ($M \le 2$) yields $(\frac{1}{4} + o(1)) \frac{n}{(\log_2 n)^2} \le f(n) \le (4 + o(1)) \frac{n}{(\log_2 n)^2}$.
  - **Section 1.1 (Conjectures 1.4–1.5)**: Formal definitions and logical implications among the additive, multiplicative, and weak multiplicative Ramsey Diagonal Conjectures (`SimpleGraph.RamseyDiagonalConjecture`, `SimpleGraph.MultRamseyDiagonalConjecture`, `SimpleGraph.WeakMultRamseyDiagonalConjecture`), unconditional proofs in the small-parameter regime $\min(s, t) \le 2$, and the note in `## Formalization Notes` regarding `Max_ratio_v2.tex` Section 1.1.
- **Explicit conditional hypotheses (`Prop` binders)**:
  - **Open conjecture (`SimpleGraph.WeakMultRamseyDiagonalConjecture`, Conjecture 1.1)**: Passed explicitly in the $D = M$ reduction in the proof of Theorem 1.2, Theorem 1.2 ($f(n) = (\ell^2 + o(1)) \frac{n}{(\log_2 n)^2}$ when $\lim_{k \to \infty} \frac{\log_2 R(k, k)}{k} = \ell$), and the second bound of Theorem 1.3.
  - **External preprint bound (`SimpleGraph.GnnwOffDiagonalBoundHypothesis`, `arXiv:2407.19026`)**: Section 3 derives the numerical constants $3.71943$ and $3.70831$ in Theorem 1.3 from the off-diagonal Ramsey bound $R(s, t) \le e^{-0.14 e^{-1} s + o(t)} \binom{s + t}{s}$ (Eq. (11)) of Gupta, Ndiaye, Norin, and Wei (`arXiv:2407.19026`), improving Campos, Griffiths, Morris, and Sahasrabudhe. Because `arXiv:2407.19026` is cited as an `arXiv` preprint, it is represented as the named proposition `SimpleGraph.GnnwOffDiagonalBoundHypothesis` and passed as an explicit hypothesis binder in Theorem 1.3 (`MainTheorems.lean`) and the Section 3 bound on $M^2$ (`EntropyBounds.lean`).

## Module Map

- [`Papers/arxiv_2512_16062.lean`](Papers/arxiv_2512_16062/) — Umbrella module re-exporting all formalization modules for `arXiv:2512.16062v2`.
- [`Papers/arxiv_2512_16062/Defs.lean`](Papers/arxiv_2512_16062/Defs.lean) — 1-to-1 recalls of the Ramsey Diagonal Conjectures and GNNW hypothesis, extremal ratio `maxChiOmegaRatio` ($f(n)$), normalized ratio `normalizedMaxRatio` ($g(n)$), Ramsey growth constants `diagRamseyLimInf` ($L$), `diagRamseyLimSup` ($D$), `offDiagRamseyMaxRatio`, and `offDiagRamseyLimSup` ($M$), isomorphism invariance, attainment, inequality $D \le M$, and concrete $C_5$ lower bound.
- [`Papers/arxiv_2512_16062/RatioBounds.lean`](Papers/arxiv_2512_16062/RatioBounds.lean) — The $D = M$ reduction under `WeakMultRamseyDiagonalConjecture` (from the proof of Theorem 1.2), Erdős's greedy coloring lemma (Lemma 2.3), and the upper bound half of Theorem 2.1 ($\limsup_{n \to \infty} g(n) \le M^2$).
- [`Papers/arxiv_2512_16062/LowerAndLimit.lean`](Papers/arxiv_2512_16062/LowerAndLimit.lean) — Theorem 2.2 ($\liminf_{n \to \infty} g(n) \ge L^2$), the lower bound half of Theorem 2.1 ($\limsup_{n \to \infty} g(n) \ge M^2$, yielding $\limsup_{n \to \infty} g(n) = M^2$), Theorem 1.2 ($f(n) = (\ell^2 + o(1)) \frac{n}{(\log_2 n)^2}$), and Section 1.1 (Conjectures 1.4–1.5) relations and counterexample.
- [`Papers/arxiv_2512_16062/EntropyBounds.lean`](Papers/arxiv_2512_16062/EntropyBounds.lean) — Section 3 binary-entropy optimization $\varphi(x)$, critical-point uniqueness and maximization on $(0, 1/2]$, verified numerical bounds $(2 - \frac{0.14}{e \ln 2})^2 < 3.70831$ and $\max_{x \in (0, 1/2]} \varphi(x)^2 < 3.71943$, unconditional $M \le 2$, and conditional GNNW bound $M^2 < 3.71943$.
- [`Papers/arxiv_2512_16062/MainTheorems.lean`](Papers/arxiv_2512_16062/MainTheorems.lean) — Theorem 1.3 (`3.71943` and `3.70831` upper bounds on $f(n)$ and $g(n)$, plus abstract `c < 3.72` existential form), Erdős's unconditional $(1/4 + o(1)) \le g(n) \le 4 + o(1)$ asymptotic bounds, and concrete intended-domain non-vacuity witnesses.
- `## Formalization Notes` — Formalization note and counterexample for Section 1.1 (`Max_ratio_v2.tex`, Conjectures 1.4–1.5).
- Supporting reusable Ramsey modules:
  - `PaperLib.Combinatorics.Ramsey.DiagonalConjecture` — `SimpleGraph.RamseyDiagonalConjecture`, `SimpleGraph.MultRamseyDiagonalConjecture`, `SimpleGraph.WeakMultRamseyDiagonalConjecture`, Chvátal's multipartite lower bound, and small-parameter regimes.
  - `PaperLib.Combinatorics.Ramsey.OffDiagonalUpper` — `SimpleGraph.GnnwOffDiagonalBoundHypothesis`, unconditional binomial/sublinear/diagonal bounds, logarithmic and diagonal corollaries, and sharpness counterexamples.
