module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shalmali Bandyopadhyay, Kimser Lor,
   "Existence Result for Difference Equations on Non-Uniform Grids via Upper and Lower Solution
   Method", arXiv:2508.04706 (v1), https://arxiv.org/abs/2508.04706. Original paper copyright
   (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2508_04706.AuxiliaryNonlinearity
public import Papers.arxiv_2508_04706.SolutionOperator

/-!
# Auxiliary Modified Nonlinearity and Solution Operator

Umbrella module re-exporting the clamped nonlinearity and auxiliary boundary value problem
(`Papers.arxiv_2508_04706.AuxiliaryNonlinearity`) together with the discrete solution operator,
summation representations, and counterexamples (`Papers.arxiv_2508_04706.SolutionOperator`)
for `arXiv:2508.04706v1` (`FirstDraft.tex`, Section 3.1–3.3).
-/
