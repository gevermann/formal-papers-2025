module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Víctor Blanco, Diego Laborda, Miguel
   Martínez-Antón, "On the Strength of Linear Relaxations in Ordered Optimization",
   arXiv:2510.09166 (v1), https://arxiv.org/abs/2510.09166. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2510_09166.OrderedMedian
public import Papers.arxiv_2510_09166.Formulations
public import Papers.arxiv_2510_09166.PrimalDual
public import Papers.arxiv_2510_09166.Sortability
public import Papers.arxiv_2510_09166.SingleCenter
public import Papers.arxiv_2510_09166.SpecialCases

/-!
# On the Strength of Linear Relaxations in Ordered Optimization

Formalization under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) of all
formalizable mathematical results in Sections 3–5 of Víctor Blanco, Diego Laborda, and Miguel
Martínez-Antón, *On the Strength of Linear Relaxations in Ordered Optimization*,
`arXiv:2510.09166v1` (`math.OC`, 2025-10-10; `ExactLPRecovery_arxiv.tex` and `contents.tex`).

## Scope

- **Covered**: All definitions, MILP/LP formulations, primal–dual certificates, sortability and
  equidistance results, conic-weight closure, single-center decomposition and characterization, and
  special-case recovery/non-recovery theorems across Sections 3–5 (`OrderedMedian`, `Formulations`,
  `PrimalDual`, `Sortability`, `SingleCenter`, `SpecialCases`), together with Euclidean
  counterexamples and sharp repairs for statement discrepancies (documented in
  `README.md#formalization-notes`).
- **Outside scope**: Sections 1–2, 6, and 7 contain introductory literature context, empirical
  Gurobi and R `clusterabilityR` computational benchmarks on ORLIB `pmed1`–`pmed20`, and
  concluding remarks with no formal theorems.

## Module correspondence (`contents.tex`)

- `Papers.arxiv_2510_09166.OrderedMedian`: Ordered median operator (Definition 1), `p`-DOMP,
  partial largest-sum Abel decomposition, convexity equivalence (Lemma 1, `Antitone lam`),
  variational permutation formula, Birkhoff extremality, basis `lambdaBasis` conic and convex
  hulls, and `medianWeights`, `centerWeights`, `kSumWeights`, `centdianWeights` (Table 1).
- `Papers.arxiv_2510_09166.Formulations`: Natural 3-index MILP, BEP MILP and LP relaxation
  (Lemma 2), Espejo et al. closest-assignment inequalities (Remark 1), Ogryczak–Tamir (`k`-sum)
  MILP with `0 ≤ q i s`, BEP–OT LP/MILP equivalence (Lemma 3), and
  `unbounded_ot_without_q_nonneg`.
- `Papers.arxiv_2510_09166.PrimalDual`: Integrality recovery (`IsLpRecovered`, Definition 2),
  dual LP, strong LP duality, ordered contribution function (Definition 3),
  forward/converse/strict-uniqueness primal–dual characterization (Theorem 4), and single-center
  reduction (Remark 2).
- `Papers.arxiv_2510_09166.Sortability`: `IsStronglySortable` (Definition 4),
  `IsFreeOfEquidistance` (Definition 5), repaired permutation invariance (Lemma 5) and `p = 1` /
  constant-bottom free-of-equidistance sufficiency (Proposition 6), scaling and sum closure
  (Proposition 7), and Euclidean counterexamples.
- `Papers.arxiv_2510_09166.SingleCenter`: Cluster restriction (`subDistMatrix`, `subWeights`),
  repaired cluster decomposition (Proposition 8), single-center characterization (Theorem 9), and
  Euclidean counterexample to universal sorting-permutation decomposition.
- `Papers.arxiv_2510_09166.SpecialCases`: General non-recovery criteria and special-family
  results (Theorem 10 parts `(1)`–`(6)` for all `1 ≤ p < m`), `m = 2` sharpness witness, and
  joint 4-point Euclidean plane witness.
-/

@[expose] public section

namespace Papers.arxiv_2510_09166

/-- Equivalence between the point-configuration predicate `IsPointFreeOfEquidistance P` and the
matrix predicate `IsFreeOfEquidistance (pointDistMatrix P)`. -/
theorem isPointFreeOfEquidistance_iff_isFreeOfEquidistance_pointDistMatrix
    {X : Type*} [PseudoMetricSpace X] {m : ℕ} (P : Fin m → X) :
    IsPointFreeOfEquidistance P ↔ IsFreeOfEquidistance (pointDistMatrix P) := by
  simp only [isPointFreeOfEquidistance_iff, isFreeOfEquidistance_iff, pointDistMatrix_apply]

end Papers.arxiv_2510_09166
