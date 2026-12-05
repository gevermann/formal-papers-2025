module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marta Pérez-Casany, Ariel Duarte-López, and
   Jordi Valero, "Exploring the Zipf Distribution Through the Lens of Mixtures", arXiv:2511.11530
   (v1), https://arxiv.org/abs/2511.11530v1. Original paper copyright (c) 2025 the authors,
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4 (licensed under
   Apache-2.0); no endorsement by the original authors is implied. See
   Papers/arxiv_2511_11530/README.md.
-/

public import Papers.arxiv_2511_11530.ZipfMoments
public import Papers.arxiv_2511_11530.ZipfMLE
public import Papers.arxiv_2511_11530.ZipfEntropy
public import Papers.arxiv_2511_11530.ZipfGeneratingFunction

/-!
# Section 2: Analytic Properties, Moments, Entropy, and PGF of the Zipf Distribution

Umbrella module re-exporting the four Section 2 leaf formalizations of
`\label{section_zipf}` in Marta Pérez-Casany, Ariel Duarte-López, and Jordi Valero, *Exploring the
Zipf Distribution Through the Lens of Mixtures* (`arXiv:2511.11530v1`), using
`TauCeti.Probability.zipfMeasure` as the canonical carrier on `ℕ`.

## Re-exported modules

- `Papers.arxiv_2511_11530.ZipfMoments` (Sections 2.1–2.2): PMF characterization, parameter domain
  `(1, ∞)`, log-log affine identity, low-value/tail concentration, sharp `k`-th moment existence,
  mean, and variance.
- `Papers.arxiv_2511_11530.ZipfMLE` (Section 2.3): log-moment integrability, positivity,
  zeta-derivative formula, strict antitonicity, MLE score equivalence, strict concavity, and
  unique global MLE existence (`existsUnique_zipf_mle`).
- `Papers.arxiv_2511_11530.ZipfEntropy` (Section 2.4): `InformationTheory.shannonEntropy` on `ℕ`,
  closed form for `zipfMeasure α` (`shannonEntropy_zipfMeasure`), and unique maximum-entropy
  characterization (`Visser 2013`, `existsUnique_zipfMeasure_max_entropy_of_log_mean`).
- `Papers.arxiv_2511_11530.ZipfGeneratingFunction` (Section 2.5): Zipf PGF via polylogarithms,
  Bose–Einstein integral representation, slit-plane analytic continuation, and Section 2 moment /
  PGF benchmarks.

## Source correspondence

- `template.tex` (`arXiv:2511.11530v1`, Section 2
  `\label{section_zipf}`, lines 143–209): see the four re-exported leaf modules for the full
  declaration-level correspondence.

## Formalization notes

- **Log-log intercept sign (`arXiv:2511.11530v1`, line 155)**: Because
  `P(X = x) = x ^ (-α) / ζ(α)`, taking logarithms gives `log P(X = x) = -α * log x - log(ζ(α))`,
  so the intercept at `log x = 0` (`x = 1`) is `-log(ζ(α)) < 0` rather than `+log(ζ(α)) > 0`.
  See `Papers.arxiv_2511_11530.zipf_log_pmf_eq`,
  `Papers.arxiv_2511_11530.zipf_log_pmf_one_ne_log_riemannZeta`, and
  `Papers.arxiv_2511_11530.zipf_two_log_intercept_counterexample` in `ZipfMoments.lean`.
-/
