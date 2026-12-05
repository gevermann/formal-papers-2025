# Ramsey Regularity Implies No MAD Families Without Uniformization

Formalization in Lean 4 of the paper by **Jialiang He, Jintao Luo, and Shuguo Zhang**, *Ramsey regularity implies no MAD families without uniformization* (`arXiv:2510.17399`, compiled LaTeX source `mybibtex.tex`).

## Source & Attribution

- **Title**: *Ramsey regularity implies no MAD families without uniformization*
- **Author(s)**: Jialiang He, Jintao Luo, Shuguo Zhang
- **Copyright**: Copyright © 2025 Jialiang He, Jintao Luo, Shuguo Zhang (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2510.17399 (`arXiv:2510.17399`); arXiv math.LO (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All definitions, intermediate claims, theorems, and corollaries in `mybibtex.tex` are formalized **under standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s and no additional axioms. All declarations live inside `namespace Papers.arxiv_2510_17399`, built directly on canonical shared carriers (`Descriptive.InfSubNat`, `Descriptive.IsCompletelyRamsey`, `Descriptive.IsVitaliSet`, `Set.IsIndependentFamily`, `Topology.IsMaximalAlmostDisjointFamily`, `Set.IsFreeIdeal`, `Set.IsMaximalIdealAD`, and `MeasureTheory.AnalyticSet`).

## Module Map

| File | Mathematical content |
|:--- |:--- |
| [Papers/arxiv_2510_17399.lean](Papers/arxiv_2510_17399/) | Top-level umbrella module exporting the entire formalization |
| [Defs.lean](Papers/arxiv_2510_17399/Defs.lean) | Ramsey property, boldface/good pointclasses, MAD families, Hamel bases, maximal independent families, `SetIdeal`, `finSetIdeal`, `edIdeal` ($\mathcal{ED}$), and `edFinIdeal` ($\mathcal{ED}_{\mathrm{fin}}$) |
| [MathiasConjecture.lean](Papers/arxiv_2510_17399/MathiasConjecture.lean) | Sequence disjointification, coding map `tildeMap`, Claims 1 & 2, Theorems 1 & 2, Silver's theorem on analytic sets, and Mathias' analytic MAD theorem |
| [VitaliAndEdMad.lean](Papers/arxiv_2510_17399/VitaliAndEdMad.lean) | Ideal-MAD bridge, Theorem 3(1) (Vitali sets and Hamel bases), Theorem 3(3) ($\mathcal{ED}$-MAD and $\mathcal{ED}_{\mathrm{fin}}$-MAD families), and analytic corollaries |
| [IndependentFamily.lean](Papers/arxiv_2510_17399/IndependentFamily.lean) | Alternating-interval coding and Theorem 3(2) (no maximal independent family in $\Gamma$) |
| [FubiniIdeal.lean](Papers/arxiv_2510_17399/FubiniIdeal.lean) | Fubini sums/products, `FubiniTree`, countable ranks `< ω₁`, iterated Fubini ideals `finAlphaIdeal α` ($\mathbf{Fin}^\alpha$), and existence of $\mathcal{I}$-MAD families |
| [FinAlphaEval.lean](Papers/arxiv_2510_17399/FinAlphaEval.lean) | Continuous tree-indexed coding map `evalSet`, ideal-positivity, and branch-splitting lemmas |
| [FinAlphaMad.lean](Papers/arxiv_2510_17399/FinAlphaMad.lean) | Tree-indexed Claims 1 & 2, Theorem 3(4) (no Dedekind-infinite $\mathbf{Fin}^\alpha$-MAD family for $\alpha < \omega_1$), analytic corollary, and combined Theorem 3 |

## Main Formalized Results

| Source result (`mybibtex.tex`) | Lean declaration (`Papers.arxiv_2510_17399.*`) |
|:--- |:--- |
| Silver's theorem (Section 1, line 52) | `analyticSet_isCompletelyRamsey`, `analyticSet_hasRamseyProperty`, `pointclassHasRamseyProperty_analyticSet` |
| Theorem 1 (Section 1, lines 63–65) | `no_madFamily_of_ramsey` |
| Mathias' analytic MAD theorem (Section 1, line 67) | `no_analytic_madFamily` |
| Theorem 2 (Section 2, lines 78–81) | `no_dedekindInfinite_madFamily_of_ramsey` |
| Disjointification & coding map (Section 2, lines 85–91) | `disjointifySeq`, `tildeMap`, `continuous_tildeMap` |
| Claim 1 & Claim 2 (Section 2, lines 97–135) | `claim_one`, `claim_two` |
| Set $P \in \Gamma$ (Section 2, lines 137–139) | `pSet`, `pSet_mem_pointclass` |
| Theorem 3(1): Vitali sets & Hamel bases (Section 3, line 168) | `no_vitaliSet_of_ramsey`, `hamelBasis_vitaliSet_mem_pointclass`, `no_hamelBasis_of_ramsey` |
| Theorem 3(2): Maximal independent families (Section 3, line 169) | `no_maximalIndependentCantorFamily_of_ramsey`, `no_maximalIndependentFamily_of_ramsey` |
| Theorem 3(3): $\mathcal{ED}$-MAD & $\mathcal{ED}_{\mathrm{fin}}$-MAD (Section 3, line 170) | `no_dedekindInfinite_edMadFamily_of_ramsey`, `no_dedekindInfinite_edFinMadFamily_of_ramsey` |
| Analytic $\mathcal{ED}$-MAD & $\mathcal{ED}_{\mathrm{fin}}$-MAD corollary (lines 178–179) | `no_analytic_edMadFamily`, `no_analytic_edFinMadFamily` |
| Iterated Fubini ideals $\mathbf{Fin}^\alpha$ (Section 3, lines 171, 175–176) | `FubiniTree`, `finAlphaTree`, `FinAlphaSpace`, `finAlphaIdeal` |
| Theorem 3(4): $\mathbf{Fin}^\alpha$-MAD for $\alpha < \omega_1$ (Section 3, line 171) | `no_dedekindInfinite_fubiniTreeMad_of_ramsey`, `no_dedekindInfinite_finAlphaMad_of_ramsey`, `no_analytic_finAlphaMadFamily` |
| Theorem 3 combined statement (Section 3, lines 163–173) | `further_results` |
| Joint non-vacuity checks | `analyticSet_satisfies_goodPointclass_and_ramsey`, `exists_madFamily_not_analytic`, `exists_finAlphaMadFamily_not_analytic` |
