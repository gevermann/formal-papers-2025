module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Natsuki Akaishi, Koki Yamada, Kohei Yatabe,
   "Sparse Regularization by Smooth Non-separable Non-convex Penalty Function Based on
   Ultra-discretization Formula", arXiv:2509.19886, https://arxiv.org/abs/2509.19886v1. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from:
Natsuki Akaishi, Koki Yamada, and Kohei Yatabe,
"Sparse Regularization by Smooth Non-separable Non-convex Penalty Function
Based on Ultra-discretization Formula",
arXiv:2509.19886 (v1), https://arxiv.org/abs/2509.19886v1.
Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized
in Lean 4; no endorsement by the original authors is implied.
See Papers/arxiv_2509_19886/README.md.
-/

public import PaperLib.Optimization.FirstOrder.GroupPartition.Basic
public import PaperLib.Optimization.FirstOrder.GroupSparse
public import Mathlib.Data.Fin.Tuple.Sort

/-!
# Preliminaries on Sparse Regularization, Group $\ell_{2,1}$ Norms, and OWL Penalties

This module formalizes Section I and Section II of Natsuki Akaishi, Koki Yamada, and Kohei Yatabe,
*Sparse Regularization by Smooth Non-separable Non-convex Penalty Function Based on
Ultra-discretization Formula* (`arXiv:2509.19886v1`,
`main_arXiv.tex`, lines 79–315) on canonical finite-dimensional
Euclidean spaces `EuclideanSpace ℝ (Fin N)`, reusing the shared optimization foundations from
`PaperLib.Optimization.FirstOrder.GroupPartition.Basic`,
`PaperLib.Optimization.SparseSphere.Basic`,
`PaperLib.Optimization.FirstOrder.OrderedWeightedNorm`, and
`PaperLib.Optimization.FirstOrder.GroupSparse`.

It introduces coordinate extrema and the minimum absolute value functional, the regularized linear
inverse problem objective and smooth least-squares data fidelity with its closed-form Euclidean
gradient, the coordinate $\ell_1$ norm and element-wise signum map, disjoint group partitions with
block restrictions, chain-rule gradients, and the $\ell_{2,1}$ structured sparsity norm (together
with the paper's concrete contiguous block partitions `blockPartition100` and `blockPartition4`),
and the ordered weighted $\ell_1$ (OWL) penalty including its two-dimensional specialization to
the minimum absolute value function.

## Main declarations

- `Papers.arxiv_2509_19886.maxVec`, `Papers.arxiv_2509_19886.minVec`,
  `Papers.arxiv_2509_19886.minAbs`, `Papers.arxiv_2509_19886.minVec_eq_neg_maxVec_neg`,
  `Papers.arxiv_2509_19886.minAbs_eq_zero_iff`, `Papers.arxiv_2509_19886.minAbs_fin_two`:
  coordinate maximum, minimum, and minimum absolute value on `EuclideanSpace ℝ (Fin N)`.
- `Papers.arxiv_2509_19886.regularizedCost`, `Papers.arxiv_2509_19886.leastSquaresFidelity`,
  `Papers.arxiv_2509_19886.contDiff_leastSquaresFidelity`,
  `Papers.arxiv_2509_19886.hasGradientAt_leastSquaresFidelity`,
  `Papers.arxiv_2509_19886.gradient_leastSquaresFidelity`,
  `Papers.arxiv_2509_19886.gradient_regularizedCost`: regularized cost functional and smooth
  least-squares data fidelity with Euclidean gradients.
- `Papers.arxiv_2509_19886.l1Norm`, `Papers.arxiv_2509_19886.l1Norm_eq_weightedL1`,
  `Papers.arxiv_2509_19886.convexOn_l1Norm`, `Papers.arxiv_2509_19886.signVec`,
  `Papers.arxiv_2509_19886.hasDerivAt_abs_sign`,
  `Papers.arxiv_2509_19886.inner_signVec_eq_l1Norm`,
  `Papers.arxiv_2509_19886.gradient_l1Norm_eq_signVec`: coordinate $\ell_1$ norm and element-wise
  signum vector.
- `Papers.arxiv_2509_19886.GroupPartition`, `Papers.arxiv_2509_19886.GroupPartition.groupOf`,
  `Papers.arxiv_2509_19886.restrictGroup`, `Papers.arxiv_2509_19886.restrictGroupCLM`,
  `Papers.arxiv_2509_19886.hasGradientAt_comp_restrictGroup`,
  `Papers.arxiv_2509_19886.groupL21Norm`,
  `Papers.arxiv_2509_19886.norm_sq_eq_sum_restrictGroup_sq`,
  `Papers.arxiv_2509_19886.blockPartition`,
  `Papers.arxiv_2509_19886.card_blockPartition_groups`,
  `Papers.arxiv_2509_19886.blockPartition100`, `Papers.arxiv_2509_19886.blockPartition4`:
  disjoint index-set partitions, group restrictions, the $\ell_{2,1}$ norm, and contiguous block
  partitions.
- `Papers.arxiv_2509_19886.sortedAbs`, `Papers.arxiv_2509_19886.owlPenalty`,
  `Papers.arxiv_2509_19886.owlPenalty_const_one_eq_l1Norm`,
  `Papers.arxiv_2509_19886.owlPenalty_fin_two_zero_one`,
  `Papers.arxiv_2509_19886.owlPenalty_fin_two_eq_minAbs`: descending-magnitude tuple sorting and
  the ordered weighted $\ell_1$ (OWL) penalty.

## Source correspondence

Read against `main_arXiv.tex` (`arXiv:2509.19886v1`):

- Section I, `\label{eq:cost}` (lines 87–92) and Section II-A (lines 183–190):
  `Papers.arxiv_2509_19886.regularizedCost`, `Papers.arxiv_2509_19886.leastSquaresFidelity`,
  `Papers.arxiv_2509_19886.contDiff_leastSquaresFidelity`,
  `Papers.arxiv_2509_19886.hasGradientAt_leastSquaresFidelity`,
  `Papers.arxiv_2509_19886.gradient_leastSquaresFidelity`,
  `Papers.arxiv_2509_19886.hasGradientAt_regularizedCost`,
  `Papers.arxiv_2509_19886.gradient_regularizedCost`.
- Section II-B (lines 213–221): `Papers.arxiv_2509_19886.l1Norm`,
  `Papers.arxiv_2509_19886.l1Norm_eq_weightedL1`, `Papers.arxiv_2509_19886.convexOn_l1Norm`,
  `Papers.arxiv_2509_19886.signVec`, `Papers.arxiv_2509_19886.hasDerivAt_abs_sign`,
  `Papers.arxiv_2509_19886.inner_signVec_eq_l1Norm`,
  `Papers.arxiv_2509_19886.hasGradientAt_l1Norm_signVec`,
  `Papers.arxiv_2509_19886.gradient_l1Norm_eq_signVec`.
- Section II-B, `\label{eq:L21}` (lines 224–231) and Section V-B (line 1230):
  `Papers.arxiv_2509_19886.GroupPartition`, `Papers.arxiv_2509_19886.GroupPartition.groupOf`,
  `Papers.arxiv_2509_19886.restrictGroup`, `Papers.arxiv_2509_19886.restrictGroupCLM`,
  `Papers.arxiv_2509_19886.hasGradientAt_comp_restrictGroup`,
  `Papers.arxiv_2509_19886.groupL21Norm`,
  `Papers.arxiv_2509_19886.norm_sq_eq_sum_restrictGroup_sq`,
  `Papers.arxiv_2509_19886.blockPartition`,
  `Papers.arxiv_2509_19886.card_blockPartition_groups`,
  `Papers.arxiv_2509_19886.blockPartition100`,
  `Papers.arxiv_2509_19886.blockPartition4`.
- Section II-C, `\label{eq:WL1}` (lines 271–279): `Papers.arxiv_2509_19886.sortedAbs`,
  `Papers.arxiv_2509_19886.owlPenalty`,
  `Papers.arxiv_2509_19886.owlPenalty_const_one_eq_l1Norm`,
  `Papers.arxiv_2509_19886.owlPenalty_fin_two_zero_one`,
  `Papers.arxiv_2509_19886.owlPenalty_fin_two_eq_minAbs`.
- Section III preamble, `\label{eq:propId}` (lines 305–310):
  `Papers.arxiv_2509_19886.maxVec`, `Papers.arxiv_2509_19886.minVec`,
  `Papers.arxiv_2509_19886.minAbs`,
  `Papers.arxiv_2509_19886.minVec_eq_neg_maxVec_neg`,
  `Papers.arxiv_2509_19886.minAbs_eq_zero_iff`,
  `Papers.arxiv_2509_19886.minAbs_fin_two`.

## Formalization Notes

None.
-/

@[expose] public section

open Matrix InnerProductSpace
open scoped Gradient RealInnerProductSpace Topology

namespace Papers.arxiv_2509_19886

/-! ### 1. Coordinate Extrema and Minimum Absolute Value -/

section CoordinateExtrema

variable {N : ℕ} [NeZero N]

/-- Maximum coordinate $\max(\mathbf{x}) = \max_{1 \le n \le N} x_n$ of a vector in
`EuclideanSpace ℝ (Fin N)` for `N ≠ 0`. -/
noncomputable abbrev maxVec (x : EuclideanSpace ℝ (Fin N)) : ℝ :=
  Optimization.maxVec x

/-- Minimum coordinate $\min(\mathbf{x}) = \min_{1 \le n \le N} x_n$ of a vector in
`EuclideanSpace ℝ (Fin N)` for `N ≠ 0`. -/
noncomputable abbrev minVec (x : EuclideanSpace ℝ (Fin N)) : ℝ :=
  Optimization.minVec x

/-- Minimum coordinate magnitude $\min(|\mathbf{x}|) = \min_{1 \le n \le N} |x_n|$ of a vector in
`EuclideanSpace ℝ (Fin N)` for `N ≠ 0`. -/
noncomputable abbrev minAbs (x : EuclideanSpace ℝ (Fin N)) : ℝ :=
  Optimization.minAbs x

/-- Definitional formula for `maxVec`. -/
lemma maxVec_def (x : EuclideanSpace ℝ (Fin N)) :
    maxVec x = Finset.univ.sup' Finset.univ_nonempty fun n ↦ x n :=
  Optimization.maxVec_def x

/-- Definitional formula for `minVec`. -/
lemma minVec_def (x : EuclideanSpace ℝ (Fin N)) :
    minVec x = Finset.univ.inf' Finset.univ_nonempty fun n ↦ x n :=
  Optimization.minVec_def x

/-- Definitional formula for `minAbs`. -/
lemma minAbs_def (x : EuclideanSpace ℝ (Fin N)) :
    minAbs x = Finset.univ.inf' Finset.univ_nonempty fun n ↦ |x n| :=
  Optimization.minAbs_def x

/-- Every coordinate of `x` is bounded above by `maxVec x`. -/
lemma le_maxVec (x : EuclideanSpace ℝ (Fin N)) (n : Fin N) : x n ≤ maxVec x :=
  Optimization.le_maxVec x n

/-- `maxVec x` is bounded above by `c` if and only if every coordinate of `x` is at most `c`. -/
lemma maxVec_le_iff {x : EuclideanSpace ℝ (Fin N)} {c : ℝ} :
    maxVec x ≤ c ↔ ∀ n : Fin N, x n ≤ c :=
  Optimization.maxVec_le_iff

/-- Some coordinate of `x` attains `maxVec x`. -/
lemma exists_eq_maxVec (x : EuclideanSpace ℝ (Fin N)) : ∃ n : Fin N, x n = maxVec x :=
  Optimization.exists_eq_maxVec x

/-- Every coordinate of `x` is bounded below by `minVec x`. -/
lemma minVec_le (x : EuclideanSpace ℝ (Fin N)) (n : Fin N) : minVec x ≤ x n :=
  Optimization.minVec_le x n

/-- `c` is at most `minVec x` if and only if `c` is at most every coordinate of `x`. -/
lemma le_minVec_iff {x : EuclideanSpace ℝ (Fin N)} {c : ℝ} :
    c ≤ minVec x ↔ ∀ n : Fin N, c ≤ x n :=
  Optimization.le_minVec_iff

/-- Some coordinate of `x` attains `minVec x`. -/
lemma exists_eq_minVec (x : EuclideanSpace ℝ (Fin N)) : ∃ n : Fin N, x n = minVec x :=
  Optimization.exists_eq_minVec x

/-- Coordinatewise minimum is the negated maximum of the negated vector:
$\min(\mathbf{x}) = -\max(-\mathbf{x})$. -/
theorem minVec_eq_neg_maxVec_neg (x : EuclideanSpace ℝ (Fin N)) :
    minVec x = -maxVec (-x) :=
  Optimization.minVec_eq_neg_maxVec_neg x

/-- `minAbs x` is bounded above by the absolute value of each coordinate. -/
lemma minAbs_le_abs (x : EuclideanSpace ℝ (Fin N)) (n : Fin N) : minAbs x ≤ |x n| :=
  Optimization.minAbs_le_abs x n

/-- `c` is at most `minAbs x` if and only if `c ≤ |x n|` for all `n`. -/
lemma le_minAbs_iff {x : EuclideanSpace ℝ (Fin N)} {c : ℝ} :
    c ≤ minAbs x ↔ ∀ n : Fin N, c ≤ |x n| :=
  Optimization.le_minAbs_iff

/-- `minAbs x` is nonnegative. -/
lemma minAbs_nonneg (x : EuclideanSpace ℝ (Fin N)) : 0 ≤ minAbs x :=
  Optimization.minAbs_nonneg x

/-- Some coordinate magnitude `|x n|` attains `minAbs x`. -/
lemma exists_eq_minAbs (x : EuclideanSpace ℝ (Fin N)) : ∃ n : Fin N, |x n| = minAbs x :=
  Optimization.exists_eq_minAbs x

/-- Evaluating `minAbs` at the zero vector gives `0`. -/
lemma minAbs_zero : minAbs (0 : EuclideanSpace ℝ (Fin N)) = 0 :=
  Optimization.minAbs_zero

/-- `minAbs` is even under negation. -/
lemma minAbs_neg (x : EuclideanSpace ℝ (Fin N)) : minAbs (-x) = minAbs x :=
  Optimization.minAbs_neg x

/-- `minAbs x` vanishes if and only if at least one coordinate of `x` vanishes. -/
theorem minAbs_eq_zero_iff {x : EuclideanSpace ℝ (Fin N)} :
    minAbs x = 0 ↔ ∃ n : Fin N, x n = 0 :=
  Optimization.minAbs_eq_zero_iff

end CoordinateExtrema

/-- On `EuclideanSpace ℝ (Fin 2)`, `minAbs x` equals `min |x 0| |x 1|`. -/
theorem minAbs_fin_two (x : EuclideanSpace ℝ (Fin 2)) :
    minAbs x = min |x 0| |x 1| :=
  Optimization.minAbs_fin_two x

/-! ### 2. Regularized Cost and Least-Squares Data Fidelity -/

section RegularizedCost

/-- Regularized optimization cost
$f(\mathbf{x}) = g_{\mathbf{s}}(\mathbf{x}) + \gamma\,r(\mathbf{x})$ combining a data fidelity term
`gs` and a penalty `r` weighted by `gamma`. -/
noncomputable abbrev regularizedCost {N : ℕ} (gs r : EuclideanSpace ℝ (Fin N) → ℝ) (gamma : ℝ)
    (x : EuclideanSpace ℝ (Fin N)) : ℝ :=
  Optimization.regularizedCost gs r gamma x

/-- Definitional function-level formula for `regularizedCost`. -/
lemma regularizedCost_def {N : ℕ} (gs r : EuclideanSpace ℝ (Fin N) → ℝ) (gamma : ℝ) :
    regularizedCost gs r gamma = fun x ↦ gs x + gamma * r x :=
  Optimization.regularizedCost_def gs r gamma

/-- Pointwise evaluation formula for `regularizedCost`. -/
lemma regularizedCost_apply {N : ℕ} (gs r : EuclideanSpace ℝ (Fin N) → ℝ) (gamma : ℝ)
    (x : EuclideanSpace ℝ (Fin N)) :
    regularizedCost gs r gamma x = gs x + gamma * r x :=
  Optimization.regularizedCost_apply gs r gamma x

/-- Least-squares linear observation fidelity
$g_{\mathbf{s}}(\mathbf{x}) = \frac{1}{2}\|\mathbf{A}\mathbf{x} - \mathbf{s}\|_2^2$ on
`EuclideanSpace ℝ (Fin N)`. -/
noncomputable abbrev leastSquaresFidelity {M N : ℕ} (A : Matrix (Fin M) (Fin N) ℝ)
    (s : EuclideanSpace ℝ (Fin M)) (x : EuclideanSpace ℝ (Fin N)) : ℝ :=
  Optimization.leastSquaresFidelity A s x

/-- Definitional formula for `leastSquaresFidelity`. -/
lemma leastSquaresFidelity_def {M N : ℕ} (A : Matrix (Fin M) (Fin N) ℝ)
    (s : EuclideanSpace ℝ (Fin M)) (x : EuclideanSpace ℝ (Fin N)) :
    leastSquaresFidelity A s x = (1 / 2 : ℝ) * ‖A.toEuclideanLin x - s‖ ^ 2 :=
  Optimization.leastSquaresFidelity_def A s x

/-- The least-squares data fidelity is everywhere nonnegative. -/
lemma leastSquaresFidelity_nonneg {M N : ℕ} (A : Matrix (Fin M) (Fin N) ℝ)
    (s : EuclideanSpace ℝ (Fin M)) (x : EuclideanSpace ℝ (Fin N)) :
    0 ≤ leastSquaresFidelity A s x :=
  Optimization.leastSquaresFidelity_nonneg A s x

/-- The least-squares data fidelity $g_{\mathbf{s}}(\mathbf{x}) =
\frac{1}{2}\|\mathbf{A}\mathbf{x} - \mathbf{s}\|_2^2$ is infinitely differentiable ($C^\infty$). -/
theorem contDiff_leastSquaresFidelity {M N : ℕ} (A : Matrix (Fin M) (Fin N) ℝ)
    (s : EuclideanSpace ℝ (Fin M)) :
    ContDiff ℝ ⊤ (leastSquaresFidelity A s) :=
  Optimization.contDiff_leastSquaresFidelity A s

/-- At every `x`, the least-squares data fidelity has gradient
$\mathbf{A}^{\mathsf{T}}(\mathbf{A}\mathbf{x} - \mathbf{s})$. -/
theorem hasGradientAt_leastSquaresFidelity {M N : ℕ} (A : Matrix (Fin M) (Fin N) ℝ)
    (s : EuclideanSpace ℝ (Fin M)) (x : EuclideanSpace ℝ (Fin N)) :
    HasGradientAt (leastSquaresFidelity A s)
      (Aᵀ.toEuclideanLin (A.toEuclideanLin x - s)) x :=
  Optimization.hasGradientAt_leastSquaresFidelity A s x

/-- Closed-form Euclidean gradient of the least-squares data fidelity:
$\nabla g_{\mathbf{s}}(\mathbf{x}) = \mathbf{A}^{\mathsf{T}}(\mathbf{A}\mathbf{x} - \mathbf{s})$. -/
theorem gradient_leastSquaresFidelity {M N : ℕ} (A : Matrix (Fin M) (Fin N) ℝ)
    (s : EuclideanSpace ℝ (Fin M)) (x : EuclideanSpace ℝ (Fin N)) :
    ∇ (leastSquaresFidelity A s) x = Aᵀ.toEuclideanLin (A.toEuclideanLin x - s) :=
  Optimization.gradient_leastSquaresFidelity A s x

/-- If `gs` has gradient `ggs` at `x` and `r` has gradient `gr` at `x`, then
`regularizedCost gs r gamma` has gradient `ggs + gamma • gr` at `x`. -/
theorem hasGradientAt_regularizedCost {N : ℕ} {gs r : EuclideanSpace ℝ (Fin N) → ℝ}
    {ggs gr x : EuclideanSpace ℝ (Fin N)} {gamma : ℝ}
    (hgs : HasGradientAt gs ggs x) (hr : HasGradientAt r gr x) :
    HasGradientAt (regularizedCost gs r gamma) (ggs + gamma • gr) x :=
  Optimization.hasGradientAt_regularizedCost hgs hr

/-- Additivity and homogeneity of the gradient on `regularizedCost`: wherever `gs` and `r` are
differentiable at `x`, $\nabla(g_{\mathbf{s}} + \gamma r)(\mathbf{x}) =
\nabla g_{\mathbf{s}}(\mathbf{x}) + \gamma \nabla r(\mathbf{x})$. -/
theorem gradient_regularizedCost {N : ℕ} {gs r : EuclideanSpace ℝ (Fin N) → ℝ}
    {gamma : ℝ} {x : EuclideanSpace ℝ (Fin N)}
    (hgs : DifferentiableAt ℝ gs x) (hr : DifferentiableAt ℝ r x) :
    ∇ (regularizedCost gs r gamma) x = ∇ gs x + gamma • ∇ r x :=
  Optimization.gradient_regularizedCost hgs hr

end RegularizedCost

/-! ### 3. Coordinate $\ell_1$ Norm and Element-wise Signum -/

section L1NormAndSign

/-- Coordinate $\ell_1$ norm $\|\mathbf{x}\|_1 = \sum_{n=1}^N |x_n|$ on
`EuclideanSpace ℝ (Fin N)`. -/
noncomputable abbrev l1Norm {N : ℕ} (x : EuclideanSpace ℝ (Fin N)) : ℝ :=
  EuclideanSpace.l1Norm x

/-- Element-wise signum vector $\mathrm{sign}(\mathbf{x}) \in \mathbb{R}^N$ on
`EuclideanSpace ℝ (Fin N)`, mapping $0 \mapsto 0$, positive coordinates to $1$, and negative
coordinates to $-1$. -/
noncomputable abbrev signVec {N : ℕ} (x : EuclideanSpace ℝ (Fin N)) : EuclideanSpace ℝ (Fin N) :=
  Optimization.signVec x

/-- Definitional formula for `l1Norm`. -/
lemma l1Norm_def {N : ℕ} (x : EuclideanSpace ℝ (Fin N)) :
    l1Norm x = ∑ n : Fin N, |x n| :=
  EuclideanSpace.l1Norm_def x

/-- `l1Norm` agrees with `Optimization.weightedL1` of unit weight `1`. -/
theorem l1Norm_eq_weightedL1 {N : ℕ} (x : EuclideanSpace ℝ (Fin N)) :
    l1Norm x = Optimization.weightedL1 1 x := by
  rw [l1Norm_def, Optimization.weightedL1_def, one_mul]

/-- Evaluating `l1Norm` at `0` gives `0`. -/
lemma l1Norm_zero {N : ℕ} : l1Norm (0 : EuclideanSpace ℝ (Fin N)) = 0 :=
  EuclideanSpace.l1Norm_zero

/-- `l1Norm` is even under negation. -/
lemma l1Norm_neg {N : ℕ} (x : EuclideanSpace ℝ (Fin N)) : l1Norm (-x) = l1Norm x :=
  EuclideanSpace.l1Norm_neg x

/-- `l1Norm x` is nonnegative for every `x`. -/
lemma l1Norm_nonneg {N : ℕ} (x : EuclideanSpace ℝ (Fin N)) : 0 ≤ l1Norm x :=
  EuclideanSpace.l1Norm_nonneg x

/-- `l1Norm x = 0` if and only if `x = 0`. -/
lemma l1Norm_eq_zero_iff {N : ℕ} {x : EuclideanSpace ℝ (Fin N)} :
    l1Norm x = 0 ↔ x = 0 :=
  EuclideanSpace.l1Norm_eq_zero_iff x

/-- The coordinate $\ell_1$ norm is convex on `EuclideanSpace ℝ (Fin N)`. -/
theorem convexOn_l1Norm {N : ℕ} :
    ConvexOn ℝ (Set.univ : Set (EuclideanSpace ℝ (Fin N))) l1Norm :=
  Optimization.convexOn_l1Norm

/-- Definitional formula for `signVec`. -/
lemma signVec_def {N : ℕ} (x : EuclideanSpace ℝ (Fin N)) :
    signVec x = (WithLp.equiv 2 (Fin N → ℝ)).symm fun n ↦ Real.sign (x n) :=
  Optimization.signVec_def x

/-- Coordinate evaluation of `signVec`. -/
lemma signVec_apply {N : ℕ} (x : EuclideanSpace ℝ (Fin N)) (n : Fin N) :
    signVec x n = Real.sign (x n) :=
  Optimization.signVec_apply x n

/-- Evaluating `signVec` at `0` gives `0`. -/
lemma signVec_zero {N : ℕ} : signVec (0 : EuclideanSpace ℝ (Fin N)) = 0 :=
  Optimization.signVec_zero

/-- Away from the origin, the real absolute value function has derivative `Real.sign t` at `t`. -/
theorem hasDerivAt_abs_sign {t : ℝ} (ht : t ≠ 0) : HasDerivAt abs (Real.sign t) t :=
  Optimization.hasDerivAt_abs_sign ht

/-- Inner-product duality identity $\langle \mathrm{sign}(\mathbf{x}), \mathbf{x} \rangle =
\|\mathbf{x}\|_1$, valid for all $\mathbf{x} \in \mathbb{R}^N$ including vectors with zero
entries. -/
theorem inner_signVec_eq_l1Norm {N : ℕ} (x : EuclideanSpace ℝ (Fin N)) :
    ⟪signVec x, x⟫_ℝ = l1Norm x :=
  Optimization.inner_signVec_eq_l1Norm x

/-- At any vector `x` whose coordinates are all nonzero, `l1Norm` has Euclidean gradient
`signVec x`. -/
theorem hasGradientAt_l1Norm_signVec {N : ℕ} {x : EuclideanSpace ℝ (Fin N)}
    (hx : ∀ n : Fin N, x n ≠ 0) :
    HasGradientAt l1Norm (signVec x) x :=
  Optimization.hasGradientAt_l1Norm_signVec hx

/-- At any vector `x` whose coordinates are all nonzero, $\nabla \|\mathbf{x}\|_1 =
\mathrm{sign}(\mathbf{x})$. -/
theorem gradient_l1Norm_eq_signVec {N : ℕ} {x : EuclideanSpace ℝ (Fin N)}
    (hx : ∀ n : Fin N, x n ≠ 0) :
    ∇ l1Norm x = signVec x :=
  Optimization.gradient_l1Norm_eq_signVec hx

end L1NormAndSign

/-! ### 4. Group Partitions and the $\ell_{2,1}$ Norm -/

section GroupL21

/-- A partition $\mathcal{G} = \{\mathcal{G}_1, \dots, \mathcal{G}_M\}$ of `Fin N` into `M`
pairwise disjoint index subsets covering all coordinates. -/
abbrev GroupPartition (N M : ℕ) :=
  Optimization.GroupPartition (Fin N) (Fin M)

/-- Every coordinate `n : Fin N` belongs to at least one group of `𝒢`. -/
lemma GroupPartition.exists_mem_groups {N M : ℕ} (𝒢 : GroupPartition N M) (n : Fin N) :
    ∃ m : Fin M, n ∈ 𝒢.groups m :=
  Optimization.GroupPartition.exists_mem_groups 𝒢 n

/-- The unique group index $m(n) \in \mathrm{Fin}\,M$ such that $n \in \mathcal{G}_{m(n)}$. -/
noncomputable abbrev GroupPartition.groupOf {N M : ℕ} (𝒢 : GroupPartition N M) (n : Fin N) :
    Fin M :=
  Optimization.GroupPartition.groupOf 𝒢 n

/-- Every coordinate `n` belongs to its assigned group `𝒢.groups (𝒢.groupOf n)`. -/
lemma mem_groups_groupOf {N M : ℕ} (𝒢 : GroupPartition N M) (n : Fin N) :
    n ∈ 𝒢.groups (𝒢.groupOf n) :=
  Optimization.GroupPartition.mem_groups_groupOf 𝒢 n

/-- If `n ∈ 𝒢.groups m`, then `m` equals `𝒢.groupOf n`. -/
lemma eq_groupOf_of_mem {N M : ℕ} {𝒢 : GroupPartition N M} {n : Fin N} {m : Fin M}
    (hm : n ∈ 𝒢.groups m) :
    m = 𝒢.groupOf n :=
  Optimization.GroupPartition.eq_groupOf_of_mem hm

/-- `𝒢.groupOf n = m` if and only if `n ∈ 𝒢.groups m`. -/
lemma groupOf_eq_iff {N M : ℕ} {𝒢 : GroupPartition N M} {n : Fin N} {m : Fin M} :
    𝒢.groupOf n = m ↔ n ∈ 𝒢.groups m :=
  Optimization.GroupPartition.groupOf_eq_iff

/-- Subvector restriction $\mathbf{x}_S \in \mathbb{R}^{|S|}$ of `x : EuclideanSpace ℝ (Fin N)` to
an index subset `S : Finset (Fin N)`. -/
noncomputable abbrev restrictGroup {N : ℕ} (x : EuclideanSpace ℝ (Fin N)) (S : Finset (Fin N)) :
    EuclideanSpace ℝ ↥S :=
  Optimization.restrictGroup x S

/-- Definitional formula for `restrictGroup`. -/
lemma restrictGroup_def {N : ℕ} (x : EuclideanSpace ℝ (Fin N)) (S : Finset (Fin N)) :
    restrictGroup x S = (WithLp.equiv 2 (↥S → ℝ)).symm fun i ↦ x i.1 :=
  Optimization.restrictGroup_def x S

/-- Coordinate evaluation of `restrictGroup`. -/
lemma restrictGroup_apply {N : ℕ} (x : EuclideanSpace ℝ (Fin N)) (S : Finset (Fin N)) (i : ↥S) :
    restrictGroup x S i = x i.1 :=
  Optimization.restrictGroup_apply x S i

/-- Restricting the zero vector to any subset `S` yields `0`. -/
lemma restrictGroup_zero {N : ℕ} (S : Finset (Fin N)) :
    restrictGroup (0 : EuclideanSpace ℝ (Fin N)) S = 0 :=
  Optimization.restrictGroup_zero S

/-- Restricting `-x` to `S` negates `restrictGroup x S`. -/
lemma restrictGroup_neg {N : ℕ} (x : EuclideanSpace ℝ (Fin N)) (S : Finset (Fin N)) :
    restrictGroup (-x) S = -restrictGroup x S :=
  Optimization.restrictGroup_neg x S

/-- Continuous linear map bundling coordinate restriction `x ↦ restrictGroup x S` onto
`EuclideanSpace ℝ ↥S`. -/
noncomputable abbrev restrictGroupCLM {N : ℕ} (S : Finset (Fin N)) :
    EuclideanSpace ℝ (Fin N) →L[ℝ] EuclideanSpace ℝ ↥S :=
  Optimization.restrictGroupCLM S

/-- Evaluating `restrictGroupCLM S` at `x` gives `restrictGroup x S`. -/
lemma restrictGroupCLM_apply {N : ℕ} (S : Finset (Fin N)) (x : EuclideanSpace ℝ (Fin N)) :
    restrictGroupCLM S x = restrictGroup x S :=
  Optimization.restrictGroupCLM_apply S x

/-- The squared $\ell_2$ norm of `restrictGroup x S` equals $\sum_{i \in S} x_i^2$. -/
theorem norm_restrictGroup_sq {N : ℕ} (x : EuclideanSpace ℝ (Fin N)) (S : Finset (Fin N)) :
    ‖restrictGroup x S‖ ^ 2 = ∑ i ∈ S, (x i) ^ 2 :=
  Optimization.norm_restrictGroup_sq x S

/-- Chain rule for the gradient of a function composed with coordinate restriction `restrictGroup`:
if `f` has gradient `g` at `restrictGroup x S`, then `y ↦ f (restrictGroup y S)` has gradient
supported on `S` agreeing with `g` on `S` and vanishing off `S`. -/
theorem hasGradientAt_comp_restrictGroup {N : ℕ} {S : Finset (Fin N)}
    {f : EuclideanSpace ℝ ↥S → ℝ} {g : EuclideanSpace ℝ ↥S}
    {x : EuclideanSpace ℝ (Fin N)}
    (hf : HasGradientAt f g (restrictGroup x S)) :
    HasGradientAt (fun y ↦ f (restrictGroup y S))
      ((WithLp.equiv 2 (Fin N → ℝ)).symm fun n : Fin N ↦
        if hn : n ∈ S then g ⟨n, hn⟩ else 0) x :=
  Optimization.hasGradientAt_comp_restrictGroup hf

/-- Structured-sparsity $\ell_{2,1}$ norm
$\|\mathbf{x}\|_{2,1}^{\mathcal{G}} =
\|[\|\mathbf{x}_{\mathcal{G}_1}\|_2, \dots, \|\mathbf{x}_{\mathcal{G}_M}\|_2]^{\mathsf{T}}\|_1$
associated with a group partition `𝒢`. -/
noncomputable abbrev groupL21Norm {N M : ℕ} (𝒢 : GroupPartition N M)
    (x : EuclideanSpace ℝ (Fin N)) : ℝ :=
  Optimization.groupL21Norm 𝒢 x

/-- Definitional formula for `groupL21Norm`. -/
lemma groupL21Norm_def {N M : ℕ} (𝒢 : GroupPartition N M) (x : EuclideanSpace ℝ (Fin N)) :
    groupL21Norm 𝒢 x =
      l1Norm ((WithLp.equiv 2 (Fin M → ℝ)).symm fun m ↦ ‖restrictGroup x (𝒢.groups m)‖) :=
  Optimization.groupL21Norm_def 𝒢 x

/-- `groupL21Norm 𝒢 x` equals the sum of the Euclidean group norms
$\sum_{m=1}^M \|\mathbf{x}_{\mathcal{G}_m}\|_2$. -/
theorem groupL21Norm_eq_sum {N M : ℕ} (𝒢 : GroupPartition N M) (x : EuclideanSpace ℝ (Fin N)) :
    groupL21Norm 𝒢 x = ∑ m : Fin M, ‖restrictGroup x (𝒢.groups m)‖ :=
  Optimization.groupL21Norm_eq_sum 𝒢 x

/-- Evaluating `groupL21Norm 𝒢` at `0` gives `0`. -/
lemma groupL21Norm_zero {N M : ℕ} (𝒢 : GroupPartition N M) :
    groupL21Norm 𝒢 (0 : EuclideanSpace ℝ (Fin N)) = 0 :=
  Optimization.groupL21Norm_zero 𝒢

/-- `groupL21Norm 𝒢` is even under negation. -/
lemma groupL21Norm_neg {N M : ℕ} (𝒢 : GroupPartition N M) (x : EuclideanSpace ℝ (Fin N)) :
    groupL21Norm 𝒢 (-x) = groupL21Norm 𝒢 x :=
  Optimization.groupL21Norm_neg 𝒢 x

/-- `groupL21Norm 𝒢 x` is nonnegative. -/
lemma groupL21Norm_nonneg {N M : ℕ} (𝒢 : GroupPartition N M) (x : EuclideanSpace ℝ (Fin N)) :
    0 ≤ groupL21Norm 𝒢 x :=
  Optimization.groupL21Norm_nonneg 𝒢 x

/-- Squared Euclidean norm decomposition across a group partition:
$\|\mathbf{x}\|_2^2 = \sum_{m=1}^M \|\mathbf{x}_{\mathcal{G}_m}\|_2^2$. -/
theorem norm_sq_eq_sum_restrictGroup_sq {N M : ℕ} (𝒢 : GroupPartition N M)
    (x : EuclideanSpace ℝ (Fin N)) :
    ‖x‖ ^ 2 = ∑ m : Fin M, ‖restrictGroup x (𝒢.groups m)‖ ^ 2 :=
  Optimization.norm_sq_eq_sum_restrictGroup_sq 𝒢 x

/-- `groupL21Norm 𝒢 x = 0` if and only if `x = 0`. -/
lemma groupL21Norm_eq_zero_iff {N M : ℕ} (𝒢 : GroupPartition N M)
    {x : EuclideanSpace ℝ (Fin N)} :
    groupL21Norm 𝒢 x = 0 ↔ x = 0 :=
  Optimization.groupL21Norm_eq_zero_iff 𝒢

/-- Contiguous equal-sized block partition of `Fin (M * k)` into `M` blocks of size `k`, where
block `m` consists of all indices `n` with `n / k = m`. -/
noncomputable abbrev blockPartition (M k : ℕ) : GroupPartition (M * k) M :=
  Optimization.blockPartition M k

/-- Membership characterization for `(blockPartition M k).groups m`. -/
lemma mem_blockPartition_groups {M k : ℕ} {m : Fin M} {n : Fin (M * k)} :
    n ∈ (blockPartition M k).groups m ↔ n.1 / k = m.1 :=
  Optimization.mem_blockPartition_groups

/-- Each contiguous block in `blockPartition M k` has cardinality `k`. -/
theorem card_blockPartition_groups (M k : ℕ) [NeZero k] (m : Fin M) :
    ((blockPartition M k).groups m).card = k :=
  Optimization.card_blockPartition_groups M k m

/-- Concrete 10-block partition of $\mathbb{R}^{100}$ into contiguous blocks of size $10$
($\mathcal{G}_m = \{10(m - 1) + 1, \dots, 10m\}$ in $1$-based indexing). -/
noncomputable def blockPartition100 : GroupPartition 100 10 :=
  blockPartition 10 10

/-- Every block of `blockPartition100` has size `10`. -/
theorem card_blockPartition100_groups (m : Fin 10) :
    (blockPartition100.groups m).card = 10 :=
  card_blockPartition_groups 10 10 m

/-- Concrete 2-block partition of $\mathbb{R}^4$ into `{0, 1}` and `{2, 3}`. -/
noncomputable def blockPartition4 : GroupPartition 4 2 :=
  blockPartition 2 2

/-- Every block of `blockPartition4` has size `2`. -/
theorem card_blockPartition4_groups (m : Fin 2) :
    (blockPartition4.groups m).card = 2 :=
  card_blockPartition_groups 2 2 m

end GroupL21

/-! ### 5. Ordered Weighted $\ell_1$ (OWL) Penalty -/

section OWLPenalty

/-- Descendingly sorted coordinate magnitudes $|x|_{[1]} \ge \dots \ge |x|_{[N]}$ of
`x : EuclideanSpace ℝ (Fin N)`, defined via `Tuple.sortDesc`. -/
noncomputable def sortedAbs {N : ℕ} (x : EuclideanSpace ℝ (Fin N)) : Fin N → ℝ :=
  (fun n : Fin N ↦ |x n|) ∘ Tuple.sortDesc (fun n : Fin N ↦ |x n|)

/-- Ordered weighted $\ell_1$ (OWL) penalty
$s_{\mathbf{w}}(\mathbf{x}) = \sum_{n=1}^N w_n |x|_{[n]}$ with weight tuple `w : Fin N → ℝ`. -/
noncomputable def owlPenalty {N : ℕ} (w : Fin N → ℝ) (x : EuclideanSpace ℝ (Fin N)) : ℝ :=
  ∑ n : Fin N, w n * sortedAbs x n

/-- Definitional formula for `sortedAbs`. -/
lemma sortedAbs_def {N : ℕ} (x : EuclideanSpace ℝ (Fin N)) :
    sortedAbs x = (fun n : Fin N ↦ |x n|) ∘ Tuple.sortDesc (fun n : Fin N ↦ |x n|) := rfl

private lemma sortedAbs_eq_optimization_sortedAbs {N : ℕ} (x : EuclideanSpace ℝ (Fin N))
    (n : Fin N) :
    sortedAbs x n = Optimization.sortedAbs x (Fin.cast (Fintype.card_fin N).symm n) := by
  rw [Optimization.sortedAbs_fin_apply, Fin.cast_cast, Fin.cast_eq_self]
  have hanti : Antitone (sortedAbs x) := Tuple.antitone_sortDesc (fun k : Fin N ↦ |x k|)
  have hdec := TauCeti.decSort_comp_perm (fun k : Fin N ↦ |x k|)
    (Tuple.sortDesc fun k : Fin N ↦ |x k|)
  rw [← sortedAbs_def, TauCeti.decSort_eq_self_of_antitone hanti] at hdec
  exact congrFun hdec n

/-- Every entry of `sortedAbs x` is nonnegative. -/
lemma sortedAbs_nonneg {N : ℕ} (x : EuclideanSpace ℝ (Fin N)) (n : Fin N) :
    0 ≤ sortedAbs x n := by
  rw [sortedAbs_eq_optimization_sortedAbs]
  exact Optimization.sortedAbs_nonneg x _

/-- `sortedAbs x` is antitone (nonincreasing): $i \le j \implies |x|_{[j]} \le |x|_{[i]}$. -/
theorem sortedAbs_antitone {N : ℕ} (x : EuclideanSpace ℝ (Fin N)) :
    Antitone (sortedAbs x) :=
  Tuple.antitone_sortDesc (fun n : Fin N ↦ |x n|)

/-- Evaluating `sortedAbs` at the zero vector gives `0` in every slot. -/
@[simp, grind =]
lemma sortedAbs_zero {N : ℕ} (n : Fin N) :
    sortedAbs (0 : EuclideanSpace ℝ (Fin N)) n = 0 := by
  simp [sortedAbs_def]

/-- `sortedAbs` is invariant under negation of `x`. -/
@[simp, grind =]
lemma sortedAbs_neg {N : ℕ} (x : EuclideanSpace ℝ (Fin N)) :
    sortedAbs (-x) = sortedAbs x := by
  simp [sortedAbs_def]

/-- Summing all sorted coordinate magnitudes recovers `l1Norm x`. -/
theorem sum_sortedAbs_eq_l1Norm {N : ℕ} (x : EuclideanSpace ℝ (Fin N)) :
    ∑ n : Fin N, sortedAbs x n = l1Norm x := by
  simp_rw [sortedAbs_eq_optimization_sortedAbs]
  have hsum : ∑ n : Fin N, Optimization.sortedAbs x (Fin.cast (Fintype.card_fin N).symm n) =
      ∑ m : Fin (Fintype.card (Fin N)), Optimization.sortedAbs x m :=
    Equiv.sum_comp (Fin.castOrderIso (Fintype.card_fin N).symm).toEquiv
      (fun m ↦ Optimization.sortedAbs x m)
  rw [hsum]
  exact Optimization.sum_sortedAbs_eq_l1Norm x

/-- The last entry of `sortedAbs x` on `Fin (N + 1)` equals `minAbs x`. -/
theorem sortedAbs_last_eq_minAbs {N : ℕ} (x : EuclideanSpace ℝ (Fin (N + 1))) :
    sortedAbs x (Fin.last N) = minAbs x := by
  rw [sortedAbs_eq_optimization_sortedAbs]
  have hidx : Fin.cast (Fintype.card_fin (N + 1)).symm (Fin.last N) =
      ⟨Fintype.card (Fin (N + 1)) - 1, Nat.sub_lt Fintype.card_pos one_pos⟩ :=
    Fin.ext (by simp)
  rw [hidx]
  exact Optimization.sortedAbs_last_eq_minAbs x

/-- Definitional formula for `owlPenalty`. -/
lemma owlPenalty_def {N : ℕ} (w : Fin N → ℝ) (x : EuclideanSpace ℝ (Fin N)) :
    owlPenalty w x = ∑ n : Fin N, w n * sortedAbs x n := rfl

private lemma owlPenalty_eq_optimization_owlPenalty {N : ℕ} (w : Fin N → ℝ)
    (x : EuclideanSpace ℝ (Fin N)) :
    owlPenalty w x = Optimization.owlPenalty (w ∘ Fin.cast (Fintype.card_fin N)) x := by
  rw [owlPenalty_def, Optimization.owlPenalty_def]
  simp_rw [sortedAbs_eq_optimization_sortedAbs]
  have hcongr :
      ∑ n : Fin N, w n * Optimization.sortedAbs x (Fin.cast (Fintype.card_fin N).symm n) =
        ∑ n : Fin N,
          (w ∘ Fin.cast (Fintype.card_fin N))
            ((Fin.castOrderIso (Fintype.card_fin N).symm).toEquiv n) *
          Optimization.sortedAbs x ((Fin.castOrderIso (Fintype.card_fin N).symm).toEquiv n) := by
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    simp
  rw [hcongr]
  exact Equiv.sum_comp (Fin.castOrderIso (Fintype.card_fin N).symm).toEquiv
    (fun m ↦ (w ∘ Fin.cast (Fintype.card_fin N)) m * Optimization.sortedAbs x m)

/-- Evaluating `owlPenalty w` at `0` gives `0`. -/
@[simp, grind =]
lemma owlPenalty_zero {N : ℕ} (w : Fin N → ℝ) :
    owlPenalty w (0 : EuclideanSpace ℝ (Fin N)) = 0 := by
  rw [owlPenalty_eq_optimization_owlPenalty]
  exact Optimization.owlPenalty_zero _

/-- `owlPenalty w` is even under negation. -/
@[simp, grind =]
lemma owlPenalty_neg {N : ℕ} (w : Fin N → ℝ) (x : EuclideanSpace ℝ (Fin N)) :
    owlPenalty w (-x) = owlPenalty w x := by
  rw [owlPenalty_eq_optimization_owlPenalty, owlPenalty_eq_optimization_owlPenalty]
  exact Optimization.owlPenalty_neg _ x

/-- For nonnegative weights `w n ≥ 0`, `owlPenalty w x` is nonnegative. -/
lemma owlPenalty_nonneg {N : ℕ} {w : Fin N → ℝ} (hw : ∀ n : Fin N, 0 ≤ w n)
    (x : EuclideanSpace ℝ (Fin N)) :
    0 ≤ owlPenalty w x := by
  rw [owlPenalty_eq_optimization_owlPenalty]
  exact Optimization.owlPenalty_nonneg (fun n ↦ hw _) x

/-- With constant unit weights `w = 1`, `owlPenalty` coincides with `l1Norm`. -/
theorem owlPenalty_const_one_eq_l1Norm {N : ℕ} (x : EuclideanSpace ℝ (Fin N)) :
    owlPenalty (fun _ ↦ 1) x = l1Norm x := by
  rw [owlPenalty_eq_optimization_owlPenalty]
  exact Optimization.owlPenalty_const_one_eq_l1Norm x

/-- On `EuclideanSpace ℝ (Fin 2)` with weights `![0, 1]`, the OWL penalty equals `minAbs x`. -/
theorem owlPenalty_fin_two_eq_minAbs (x : EuclideanSpace ℝ (Fin 2)) :
    owlPenalty ![0, 1] x = minAbs x := by
  rw [owlPenalty_eq_optimization_owlPenalty]
  exact Optimization.owlPenalty_fin_two_eq_minAbs x

/-- On `EuclideanSpace ℝ (Fin 2)` with weights `![0, 1]`, the OWL penalty equals
`min |x 0| |x 1|`. -/
theorem owlPenalty_fin_two_zero_one (x : EuclideanSpace ℝ (Fin 2)) :
    owlPenalty ![0, 1] x = min |x 0| |x 1| := by
  rw [owlPenalty_eq_optimization_owlPenalty]
  exact Optimization.owlPenalty_fin_two_zero_one x

end OWLPenalty

end Papers.arxiv_2509_19886
