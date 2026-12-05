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

public import Papers.arxiv_2509_14876.EquilibriumDichotomy
public import Papers.arxiv_2509_14876.RatioODE

/-!
# Ramsey Optimal Growth with Allee Effect: Steady-State Analysis and Ratio ODE

Thin re-export module for Section 3.3 of Wang and Shikhman (`arXiv:2509.14876v1`), combining:

- `Papers.arxiv_2509_14876.EquilibriumDichotomy`: long-run capital positivity, Case I vs.
  Case II equilibrium dichotomy, and Case II selection under transversality.
- `Papers.arxiv_2509_14876.RatioODE`: Case I/II comparative statics, transformed `(z, x)`
  ratio ODE, `x_∞ > ρ`, and ratio-difference decomposition `D_x = h(k_{∞, -r}) - h(k_{∞, 0})`.
-/
