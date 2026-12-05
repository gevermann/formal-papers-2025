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

public import Papers.arxiv_2509_14876.StatementCounterexamples
public import Papers.arxiv_2509_14876.TrajectoryWitnesses
public import Papers.arxiv_2509_14876.WitnessCalculusHelpers

/-!
# Ramsey Optimal Growth with Allee Effect: Non-Vacuity Witnesses and Counterexamples

Thin re-export module combining:

- `Papers.arxiv_2509_14876.WitnessCalculusHelpers`: shared ODE/calculus helpers, concrete
  technologies (`sqrtProd`, `logProdW`, `caraProdW`), and closed-form Allee trajectories.
- `Papers.arxiv_2509_14876.TrajectoryWitnesses`: non-constant Case I, Case II, sandwich, and
  blow-up Ramsey–Allee trajectory witnesses.
- `Papers.arxiv_2509_14876.StatementCounterexamples`: compiling standard-Lean-axiom
  counterexamples for the statement clarifications documented in
  `Papers/arxiv_2509_14876/README.md` (`## Formalization Notes`).
-/
