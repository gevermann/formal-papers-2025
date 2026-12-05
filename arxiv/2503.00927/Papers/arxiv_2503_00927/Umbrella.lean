module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nguyen Van Tuyen, "On second-order
   Karush--Kuhn--Tucker optimality conditions for $C^{1,1}$ vector optimization problems",
   arXiv:2503.00927, https://arxiv.org/abs/2503.00927. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2503_00927.Preliminaries
public import Papers.arxiv_2503_00927.AbadieSecondOrderCQ
public import Papers.arxiv_2503_00927.SecondOrderNecessary
public import Papers.arxiv_2503_00927.SecondOrderSufficient
public import Papers.arxiv_2503_00927.OptimalityWitnesses

/-!
# Second-Order KKT Optimality Conditions for $C^{1,1}$ Vector Optimization (`arXiv:2503.00927v1`)

Complete Lean 4 formalization of Nguyen Van Tuyen, *"On second-order Karush--Kuhn--Tucker
optimality conditions for $C^{1,1}$ vector optimization problems"* (`arXiv:2503.00927v1`, posted
2025-03-02, https://arxiv.org/abs/2503.00927), verified under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`).

## Module Structure

- `Papers.«arxiv-2503.00927».Preliminaries`: Section 2 variational-analysis preliminaries on
  finite-dimensional Euclidean spaces (vector orders, Painlevé–Kuratowski outer limits, Bouligand
  and contingent second-order tangent sets, Fréchet and Mordukhovich limiting normal cones and
  subdifferentials, Clarke subdifferential, $C^{1,1}$ regularity, Mordukhovich limiting
  second-order subdifferential $\partial^2 \varphi(\bar{x})(u)$, and the Feng–Li $C^{1,1}$
  second-order Taylor inequality).
- `Papers.«arxiv-2503.00927».AbadieSecondOrderCQ`: Section 3.1 constrained $C^{1,1}$ vector
  optimization problem, lexicographic second-order directional pairs, compact extremal inner
  product selectors, upper estimate $T^2(X; \bar{x}, u) \subseteq L^{2-}(X; \bar{x}, u)$
  (Proposition 3.1), Abadie second-order constraint qualification `(ASCQ)` (Definition 3.2),
  specialization to `(ACQ)` at $u = 0$ (Remark 3.3), and the strict second-order interiority
  criterion for `(ASCQ)` (Theorem 3.4).
- `Papers.«arxiv-2503.00927».SecondOrderNecessary`: Section 3.2 efficiency concepts
  (Definition 3.5), first-order necessary optimality conditions (Theorem 3.6), weak and strong
  second-order KKT multipliers, and second-order KKT necessary optimality conditions for local
  weak efficient solutions under `(ASCQ)` (Theorem 3.7).
- `Papers.«arxiv-2503.00927».SecondOrderSufficient`: Section 3.2 strong second-order KKT
  sufficient optimality condition for local efficient solutions (Theorem 3.9, incorporating the
  explicit first-order no-descent hypothesis documented in `README.md#formalization-notes`).
- `Papers.«arxiv-2503.00927».OptimalityWitnesses`: non-$C^2$ $C^{1,1}$ multiobjective witness
  establishing joint non-vacuity of the hypotheses of Theorems 3.4 and 3.9, a compiling
  counterexample showing the necessity of the first-order condition in Theorem 3.9, and a
  sharpness witness for Theorem 3.7 vs. first-order KKT.
-/

namespace Papers.arxiv_2503_00927

end Papers.arxiv_2503_00927
