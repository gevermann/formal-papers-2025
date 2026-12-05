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

public import Papers.arxiv_2509_14876.CapitalBounds
public import Papers.arxiv_2509_14876.ConsumptionBounds
public import Papers.arxiv_2509_14876.SolowExistence

/-!
# Comparison Theorem, Capital Bounds, and Consumption Bounds for the Ramsey–Allee Model

Thin re-export module for Sections 3.1 and 3.2 of Wang and Shikhman (`arXiv:2509.14876v1`),
combining:

- `Papers.arxiv_2509_14876.CapitalBounds`: half-line scalar ODE comparison, `k¹ ≤ k ≤ k²`,
  Solow–Allee stability equivalence (`δ > r`), regime bounds, and `k¹ → 0`.
- `Papers.arxiv_2509_14876.SolowExistence`: explicit trajectories and non-vacuity witnesses for
  `IsLowerCapSolOn`, `IsConstSolowSolOn`, and `IsSolowAlleeSolOn`.
- `Papers.arxiv_2509_14876.ConsumptionBounds`: output-allocation upper bounds, repaired
  exponential consumption representation (`L₀^σ`), Lemma 3.2, and regime lower bounds.
-/
