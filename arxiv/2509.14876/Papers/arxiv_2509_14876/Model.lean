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

public import Papers.arxiv_2509_14876.Defs
public import Papers.arxiv_2509_14876.PontryaginAndMangasarian
public import Papers.arxiv_2509_14876.ProductionAndSteadyStates

/-!
# Ramsey Optimal Growth with Allee Effect: Model, Steady States, and Pontryagin Optimality

Thin re-export module for Section 2 of Wang and Shikhman (`arXiv:2509.14876v1`), combining:

- `Papers.arxiv_2509_14876.Defs`: core types, parameters, steady-state selectors, and ODE
  solution predicates.
- `Papers.arxiv_2509_14876.ProductionAndSteadyStates`: neoclassical production concavity API,
  joint homogeneity-concavity, Inada conditions, and unique Solow and Ramsey steady states.
- `Papers.arxiv_2509_14876.PontryaginAndMangasarian`: CRRA utility, Hamiltonian partial
  derivatives, Pontryagin FOCs, ODE reduction, and discounted Mangasarian sufficiency.
-/
