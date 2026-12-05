module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yushen Huang, Yifan Sun, "Proximal Flow
   Inspired Multi-Step Methods", arXiv:2501.08146v1, https://arxiv.org/abs/2501.08146v1. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2501_08146.GeneralConvergence.Exact
public import Papers.arxiv_2501_08146.GeneralConvergence.Inexact

/-!
# Convergence Over General Strongly Convex and Weakly Convex Functions

Re-export module for Section 5 ("Convergence over general functions") of Yushen Huang and Yifan
Sun, *Proximal Flow Inspired Multi-Step Methods* (`arXiv:2501.08146v1`), on `EuclideanSpace ℝ
(Fin n)` under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Submodules

* `Papers.arxiv_2501_08146.GeneralConvergence.Exact`: Sections 5.1–5.3 (`theoretical.tex` lines
  1–404) covering sublinear chain contraction (`Lemma 5.1`, `Remark 5.2`), strongly convex exact
  convergence (`Theorems 5.3–5.4`), proximal Lipschitz continuity (`Lemma 5.5`), weakly convex
  stationarity (`Theorem 5.6`), and counterexamples to preprint misstatements.
* `Papers.arxiv_2501_08146.GeneralConvergence.Inexact`: Section 5.4 (`theoretical.tex` lines
  409–628) covering repaired `γ`-contractive inexact strongly convex rates (`Theorem 5.7`),
  repaired `L`-smooth weakly convex stationarity (`Theorem 5.8`), counterexamples, and joint
  intended-domain BDF2 witnesses on `EuclideanSpace ℝ (Fin 2)`.
-/
