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

public import Papers.arxiv_2501_08146.AlternatingProjections.Spectral
public import Papers.arxiv_2501_08146.AlternatingProjections.Multistep
public import Papers.arxiv_2501_08146.AlternatingProjections.HeavyBall

/-!
# Acceleration of Alternating Projections via Multi-Step Mixing

Re-export module for Section 7 ("Acceleration of alternating projections") of Yushen Huang and
Yifan Sun, *Proximal Flow Inspired Multi-Step Methods* (`arXiv:2501.08146v1`), on `EuclideanSpace ℝ
(Fin n)` under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Submodules

* `Papers.arxiv_2501_08146.AlternatingProjections.Spectral`: orthogonal projections, symmetric
  restriction `(Π₁ Π₂)|_{C₁}`, conditioning gap `ρ`, vanilla convergence, and projection eigenvalue
  counterexample.
* `Papers.arxiv_2501_08146.AlternatingProjections.Multistep`: multi-step recurrence `altProjSeq`,
  lifted block companion matrix, Schur-complement determinant factorizations, and `Lemma 7.1`.
* `Papers.arxiv_2501_08146.AlternatingProjections.HeavyBall`: two-step Chebyshev / heavy-ball
  acceleration (`Theorem 7.2`), 2D/4D subspace witnesses, and errata counterexamples.
-/
