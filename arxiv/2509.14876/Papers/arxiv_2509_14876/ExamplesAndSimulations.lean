module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zihan Wang, Vladimir Shikhman, "Ramsey
   model of optimal growth with Allee effect", arXiv:2509.14876v1,
   https://arxiv.org/abs/2509.14876v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2509_14876.CesSimulations
public import Papers.arxiv_2509_14876.ExamplesCore
public import Papers.arxiv_2509_14876.LogCaraExamples

/-!
# Production Examples, Consumption-to-Capital Regimes, and CES Blow-Up Analysis

Thin re-export module for Sections 3.3 and 4 of Wang and Shikhman (`arXiv:2509.14876v1`), combining:

- `Papers.arxiv_2509_14876.ExamplesCore`: `avgMinusMarg` and `ramseySteadyConsumption` APIs and
  Cobb–Douglas production (`D_x < 0`).
- `Papers.arxiv_2509_14876.LogCaraExamples`: Logarithmic and CARA production examples, unique
  interior critical points, steady-state existence, and `D_x` sign reversals.
- `Papers.arxiv_2509_14876.CesSimulations`: CES production (`-∞ < τ < 1`, `τ ≠ 0`), Section 4
  Case II convergence and ratio ordering, and capital blow-up when `r > δ` below `N`.
-/
