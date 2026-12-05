module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shuliang Bai, Rui Li, Shuang Liu, Xin Lai,
   "Ricci Flow on Weighted Digraphs with Balancing Factor", arXiv:2509.19989v1,
   https://arxiv.org/abs/2509.19989v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2509_19989.BalancingKernel

import Mathlib.Order.LiminfLimsup
import Mathlib.Topology.Algebra.Order.LiminfLimsup

/-!
# Ricci Curvature on Weighted Directed Graphs and Unified Edge-Curvature API

This module formalizes Section 3.2 of Bai, Li, Liu, and Lai (*Ricci Flow on Weighted Digraphs with
Balancing Factor*, `arXiv:2509.19989v1`) together with the shared directed-edge curvature, volume,
average-curvature, and weight-Lipschitz API used by both the continuous Ricci flow (Section 4) and
the discrete Ricci flow (Section 5):

1. **Directed gradient and compact basepoint-normalized unit-gradient spaces** (`directedGradient`,
   `gradOneLip`, `gradOneLipBaseAt`, `gradOneLipBase`, `gradOneLipBaseRight`).
2. **Directed $\alpha$-Ricci and Lin–Lu–Yau Ricci curvature** (`alphaRicciCurvature`,
   `llyCurvature`), concavity, monotonicity, upper bound, left-limit convergence, limit-free
   gradient representation, scaling invariance, and global Lipschitz continuity on
   $[\delta, \infty)^E$.
3. **Unified edge-weight, volume, edge-curvature, average-curvature, and curvature-bound API**
   (`DigraphEdge`, `digraphEdgeEquivArcSet`, `edgeWeightMatrix`, `matrixEdgeWeight`, `graphVolume`,
   `edgeCurvature`, `avgCurvature`, `sigmaAvgCurvature`, `curvatureLipBound`).

## Main declarations

- `Papers.arxiv_2509_19989.directedGradient`, `Papers.arxiv_2509_19989.gradOneLip`,
  `Papers.arxiv_2509_19989.gradOneLipBaseAt`, `Papers.arxiv_2509_19989.gradOneLipBase`,
  `Papers.arxiv_2509_19989.isCompact_gradOneLipBase`,
  `Papers.arxiv_2509_19989.isCompact_gradOneLipBase_right`
- `Papers.arxiv_2509_19989.alphaRicciCurvature`, `Papers.arxiv_2509_19989.llyCurvature`,
  `Papers.arxiv_2509_19989.alphaRicciCurvature_concave`,
  `Papers.arxiv_2509_19989.alphaRicciCurvature_div_mono`,
  `Papers.arxiv_2509_19989.tendsto_alphaRicciCurvature_div`,
  `Papers.arxiv_2509_19989.llyCurvature_eq_sInf`,
  `Papers.arxiv_2509_19989.llyCurvature_eq_sInf_negLaplace`,
  `Papers.arxiv_2509_19989.abs_llyCurvature_sub_le`
- `Papers.arxiv_2509_19989.DigraphEdge`, `Papers.arxiv_2509_19989.digraphEdgeEquivArcSet`,
  `Papers.arxiv_2509_19989.edgeWeightMatrix`, `Papers.arxiv_2509_19989.matrixEdgeWeight`,
  `Papers.arxiv_2509_19989.graphVolume`, `Papers.arxiv_2509_19989.edgeCurvature`,
  `Papers.arxiv_2509_19989.avgCurvature`, `Papers.arxiv_2509_19989.sigmaAvgCurvature`,
  `Papers.arxiv_2509_19989.curvatureLipBound`

## Source correspondence

- Section 3.2 (`\label{sec:directed_curvature}`, Definition 3.8, Lemmas 3.9, 3.10, 3.12,
  Theorem 3.11) and Sections 4–5 (Definitions 4.1, 5.2, Theorem 4.2 Lipschitz step, Remarks 5.3,
  5.4) of `arXiv:2509.19989v1`.

## Formalization Notes

In the concluding display of the limit-free curvature representation (Section 3.2), the source
writes $\nabla_{yx} \Delta f$ instead of $-\nabla_{xy} \Delta f$; when $d(y, x) \ne d(x, y)$,
$\nabla_{yx} \Delta f = (d(x, y) / d(y, x)) (-\nabla_{xy} \Delta f)$
(`directedGradient_negLaplaceOp_swap`), and the exact identity is
$\kappa(x, y) = \inf_{f \in \mathcal{F}_{xy}} (-\nabla_{xy} \Delta f)$
(`llyCurvature_eq_sInf_negLaplace`).
-/

public section

open Digraph Filter Finset Function Relation Set TauCeti
open scoped BigOperators ENNReal Topology

namespace Papers.arxiv_2509_19989

/-! ### 1. Directed Gradient and Compact Basepoint-Normalized Unit-Gradient Spaces -/

section DirectedGradSpaces

variable {V : Type*} (d : V → V → ℝ)

/-- Directed discrete gradient `∇_{xy} f = (f y - f x) / d x y`. -/
noncomputable def directedGradient (f : V → ℝ) (x y : V) : ℝ :=
  (f y - f x) / d x y

/-- Definitional unfolding of `directedGradient`. -/
theorem directedGradient_def (f : V → ℝ) (x y : V) :
    directedGradient d f x y = (f y - f x) / d x y := by rfl

/-- Explicit difference-quotient formula `directedGradient d f x y = (f y - f x) / d x y`. -/
theorem directedGradient_eq (f : V → ℝ) (x y : V) :
    directedGradient d f x y = (f y - f x) / d x y := by rfl

/-- Adding a constant to `f` leaves `directedGradient` unchanged. -/
theorem directedGradient_add_const (f : V → ℝ) (c : ℝ) (x y : V) :
    directedGradient d (fun z ↦ f z + c) x y = directedGradient d f x y := by
  simp [directedGradient_def]

/-- Subtracting a constant from `f` leaves `directedGradient` unchanged. -/
theorem directedGradient_sub_const (f : V → ℝ) (c : ℝ) (x y : V) :
    directedGradient d (fun z ↦ f z - c) x y = directedGradient d f x y := by
  simp [directedGradient_def]

/-- The $1$-Lipschitz unit-gradient class `ℱ_{xy} = { f ∈ Lip₁(𝒱) | ∇_{xy} f = 1 }`. -/
@[expose] def gradOneLip (x y : V) : Set (V → ℝ) :=
  { f ∈ LipOne d | directedGradient d f x y = 1 }

/-- Definitional unfolding of `gradOneLip`. -/
theorem gradOneLip_def (x y : V) :
    gradOneLip d x y = { f ∈ LipOne d | directedGradient d f x y = 1 } := by rfl

/-- Membership characterization for `gradOneLip`. -/
@[simp]
theorem mem_gradOneLip_iff (x y : V) (f : V → ℝ) :
    f ∈ gradOneLip d x y ↔ f ∈ LipOne d ∧ directedGradient d f x y = 1 := by rfl

/-- Basepoint-normalized unit-gradient class `{ f ∈ ℱ_{xy} | f z₀ = 0 }` at an arbitrary vertex
`z₀ : V`. -/
@[expose] def gradOneLipBaseAt (x y z₀ : V) : Set (V → ℝ) :=
  { f ∈ gradOneLip d x y | f z₀ = 0 }

/-- Definitional unfolding of `gradOneLipBaseAt`. -/
theorem gradOneLipBaseAt_def (x y z₀ : V) :
    gradOneLipBaseAt d x y z₀ = { f ∈ gradOneLip d x y | f z₀ = 0 } := by rfl

/-- Membership characterization for `gradOneLipBaseAt`. -/
@[simp]
theorem mem_gradOneLipBaseAt_iff (x y z₀ : V) (f : V → ℝ) :
    f ∈ gradOneLipBaseAt d x y z₀ ↔ f ∈ gradOneLip d x y ∧ f z₀ = 0 := by rfl

/-- For distinct vertices `x ≠ y` and any basepoint `z₀ : V`, `gradOneLipBaseAt d x y z₀` is
nonempty (witnessed by `z ↦ d x z - d x z₀`). -/
theorem nonempty_gradOneLipBaseAt [IsDirectedMetric d] {x y : V} (hxy : x ≠ y) (z₀ : V) :
    (gradOneLipBaseAt d x y z₀).Nonempty := by
  have hd : 0 < d x y := IsDirectedMetric.pos_of_ne hxy
  refine ⟨fun z ↦ d x z - d x z₀, ⟨?_, ?_⟩, sub_self (d x z₀)⟩
  · rw [mem_lipOne_iff]
    exact directedLipschitz_add_const (directedLipschitz_of_isDirectedMetric_apply d x) (-d x z₀)
  · rw [directedGradient_sub_const, directedGradient_eq,
      IsDirectedMetric.self_eq_zero (d := d) x, sub_zero, div_self hd.ne']

private lemma gradOneLipBaseAt_eq_inter (x y z₀ : V) :
    gradOneLipBaseAt d x y z₀ = LipOneBase d z₀ ∩ { f : V → ℝ | directedGradient d f x y = 1 } := by
  ext f; simp [and_comm, and_left_comm]

private lemma isClosed_directedGradient_eq_one (x y : V) :
    IsClosed { f : V → ℝ | directedGradient d f x y = 1 } := by
  have hcont : Continuous fun f : V → ℝ ↦ (f y - f x) / d x y :=
    ((continuous_apply y : Continuous fun f : V → ℝ ↦ f y).sub
      (continuous_apply x)).div_const (d x y)
  simp_rw [directedGradient_eq]
  exact isClosed_eq hcont continuous_const

/-- Closedness of `gradOneLipBaseAt d x y z₀` in `V → ℝ`. -/
theorem isClosed_gradOneLipBaseAt (x y z₀ : V) : IsClosed (gradOneLipBaseAt d x y z₀) := by
  rw [gradOneLipBaseAt_eq_inter]
  exact (isClosed_lipOneBase d z₀).inter (isClosed_directedGradient_eq_one d x y)

/-- **Compactness** of `gradOneLipBaseAt d x y z₀` in `V → ℝ` for any basepoint `z₀ : V`. -/
theorem isCompact_gradOneLipBaseAt [Finite V] [IsDirectedMetric d] (x y z₀ : V) :
    IsCompact (gradOneLipBaseAt d x y z₀) := by
  rw [gradOneLipBaseAt_eq_inter]
  exact (isCompact_lipOneBase d z₀).inter_right (isClosed_directedGradient_eq_one d x y)

/-- The `x`-basepoint-normalized unit-gradient class `ℱ_{xy}^* = { f ∈ ℱ_{xy} | f x = 0 }`. -/
abbrev gradOneLipBase (x y : V) : Set (V → ℝ) := gradOneLipBaseAt d x y x

/-- Definitional unfolding of `gradOneLipBase`. -/
theorem gradOneLipBase_def (x y : V) :
    gradOneLipBase d x y = { f ∈ gradOneLip d x y | f x = 0 } := by rfl

/-- Membership characterization for `gradOneLipBase`. -/
theorem mem_gradOneLipBase_iff (x y : V) (f : V → ℝ) :
    f ∈ gradOneLipBase d x y ↔ f ∈ gradOneLip d x y ∧ f x = 0 := by rfl

/-- For distinct vertices `x ≠ y`, `gradOneLipBase d x y` is nonempty. -/
theorem nonempty_gradOneLipBase [IsDirectedMetric d] {x y : V} (hxy : x ≠ y) :
    (gradOneLipBase d x y).Nonempty :=
  nonempty_gradOneLipBaseAt d hxy x

/-- Closedness of `gradOneLipBase d x y` in `V → ℝ`. -/
theorem isClosed_gradOneLipBase (x y : V) : IsClosed (gradOneLipBase d x y) :=
  isClosed_gradOneLipBaseAt d x y x

/-- **Compactness** of `gradOneLipBase d x y` (`{ f ∈ ℱ_{xy} | f x = 0 }`) in `V → ℝ`. -/
theorem isCompact_gradOneLipBase [Finite V] [IsDirectedMetric d] (x y : V) :
    IsCompact (gradOneLipBase d x y) :=
  isCompact_gradOneLipBaseAt d x y x

/-- The `y`-basepoint-normalized unit-gradient class `{ f ∈ ℱ_{xy} | f y = 0 }` highlighted after
Theorem 3.11 in the source text. -/
abbrev gradOneLipBaseRight (x y : V) : Set (V → ℝ) := gradOneLipBaseAt d x y y

/-- **Compactness** of `{ f ∈ ℱ_{xy} | f y = 0 }` in `V → ℝ`. -/
theorem isCompact_gradOneLipBase_right [Finite V] [IsDirectedMetric d] (x y : V) :
    IsCompact (gradOneLipBaseRight d x y) :=
  isCompact_gradOneLipBaseAt d x y y

end DirectedGradSpaces

section GradLaplacianBound

variable {V : Type*} [Fintype V] (D : Digraph V) [DecidableRel D.Adj] (w : V → V → ℝ) (β : V → ℝ)

private lemma shift_directedGradient_laplaceOp (d : V → V → ℝ)
    (hP_sum : ∀ z, ∑ u : V, balancingProbKernel D w β z u = 1) (f : V → ℝ) (c : ℝ) (x y : V) :
    directedGradient d (laplaceOp D w β (fun z ↦ f z - c)) x y =
      directedGradient d (laplaceOp D w β f) x y := by
  rw [directedGradient_def, directedGradient_def]
  simp_rw [laplaceOp_sub_const D w β hP_sum f c]

/-- Uniform bound `|∇_{xy} ℒ f| ≤ 2 * directedDiam d / d x y` for any `1`-Lipschitz function
`f`. -/
theorem abs_directedGradient_laplaceOp_le
    (hP_nonneg : ∀ z u, 0 ≤ balancingProbKernel D w β z u)
    (hP_sum : ∀ z, ∑ u : V, balancingProbKernel D w β z u = 1)
    {d : V → V → ℝ} [IsDirectedMetric d] {f : V → ℝ}
    (hf : DirectedLipschitz d 1 f) {x y : V} (hxy : x ≠ y) :
    |directedGradient d (laplaceOp D w β f) x y| ≤ 2 * directedDiam d / d x y := by
  have hd_pos : 0 < d x y := IsDirectedMetric.pos_of_ne hxy
  have hL : ∀ z : V, |laplaceOp D w β f z| ≤ directedDiam d := fun z ↦ by
    have hdiff :
        laplaceOp D w β f z = ∑ u : V, balancingProbKernel D w β z u * (f z - f u) := by
      rw [laplaceOp_def]
      simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hP_sum z, one_mul]
    rw [hdiff]
    calc |∑ u : V, balancingProbKernel D w β z u * (f z - f u)|
        ≤ ∑ u : V, |balancingProbKernel D w β z u * (f z - f u)| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ u : V, balancingProbKernel D w β z u * directedDiam d := by
          refine Finset.sum_le_sum fun u _ ↦ ?_
          rw [abs_mul, abs_of_nonneg (hP_nonneg z u)]
          exact mul_le_mul_of_nonneg_left
            (abs_sub_le_directedDiam_of_directedLipschitz hf z u) (hP_nonneg z u)
      _ = directedDiam d := by rw [← Finset.sum_mul, hP_sum z, one_mul]
  rw [directedGradient_def, abs_div, abs_of_pos hd_pos]
  refine div_le_div_of_nonneg_right ?_ hd_pos.le
  calc |laplaceOp D w β f y - laplaceOp D w β f x|
      ≤ |laplaceOp D w β f y| + |laplaceOp D w β f x| := abs_sub _ _
    _ ≤ directedDiam d + directedDiam d := add_le_add (hL y) (hL x)
    _ = 2 * directedDiam d := by ring

/-- Relation between `∇_{yx} Δ f` and `-∇_{xy} Δ f` on an asymmetric directed metric. -/
theorem directedGradient_negLaplaceOp_swap (d : V → V → ℝ) [IsDirectedMetric d]
    {x y : V} (hxy : x ≠ y) (f : V → ℝ) :
    directedGradient d (negLaplaceOp D w β f) y x =
      (d x y / d y x) * (-directedGradient d (negLaplaceOp D w β f) x y) := by
  have hdxy : d x y ≠ 0 := (IsDirectedMetric.pos_of_ne hxy).ne'
  have hdyx : d y x ≠ 0 := (IsDirectedMetric.pos_of_ne hxy.symm).ne'
  rw [directedGradient_eq, directedGradient_eq]; field_simp; ring

end GradLaplacianBound

/-! ### 2. Directed $\alpha$-Ricci Curvature, Lin–Lu–Yau Curvature, Limit-Free Formula,
and Weight Lipschitz Continuity -/

section DirectedCurvature

variable {V : Type*} [Fintype V] [DecidableEq V] (D : Digraph V) [DecidableRel D.Adj]
  (w : V → V → ℝ) (β : V → ℝ) (d : V → V → ℝ)

/-- Directed `α`-Ricci curvature `κ_α(x, y) = 1 - W₁(μ_x^α, μ_y^α) / d(x, y)`. -/
noncomputable def alphaRicciCurvature (x y : V) (α : ℝ) : ℝ :=
  1 - wassersteinDist d (lazyProbPMF D w β x α) (lazyProbPMF D w β y α) / d x y

/-- Definitional unfolding of `alphaRicciCurvature`. -/
theorem alphaRicciCurvature_def (x y : V) (α : ℝ) :
    alphaRicciCurvature D w β d x y α =
      1 - wassersteinDist d (lazyProbPMF D w β x α) (lazyProbPMF D w β y α) / d x y := by rfl

/-- Formula `κ_α(x, y) = 1 - wassersteinDist d (μ_x^α) (μ_y^α) / d(x, y)`. -/
theorem alphaRicciCurvature_eq (x y : V) (α : ℝ) :
    alphaRicciCurvature D w β d x y α =
      1 - wassersteinDist d (lazyProbPMF D w β x α) (lazyProbPMF D w β y α) / d x y := by rfl

/-- Formula `κ_α(x, y) = 1 - probWassersteinDist d (lazyProbDist x α) (lazyProbDist y α) / d(x, y)`.
-/
theorem alphaRicciCurvature_eq_prob (x y : V)
    (hPx_nonneg : ∀ z, 0 ≤ balancingProbKernel D w β x z)
    (hPx_sum : ∑ z : V, balancingProbKernel D w β x z = 1)
    (hPy_nonneg : ∀ z, 0 ≤ balancingProbKernel D w β y z)
    (hPy_sum : ∑ z : V, balancingProbKernel D w β y z = 1)
    {α : ℝ} (hα : α ∈ Set.Icc (0 : ℝ) 1) :
    alphaRicciCurvature D w β d x y α =
      1 - probWassersteinDist d (lazyProbDist D w β x α) (lazyProbDist D w β y α) / d x y := by
  rw [alphaRicciCurvature_eq,
    probWassersteinDist_eq_wassersteinDist d
      (isProbDist_lazyProbDist D w β hPx_nonneg hPx_sum hα)
      (isProbDist_lazyProbDist D w β hPy_nonneg hPy_sum hα),
    toPMF_lazyProbDist D w β hPx_nonneg hPx_sum hα,
    toPMF_lazyProbDist D w β hPy_nonneg hPy_sum hα]

/-- At `α = 1`, `alphaRicciCurvature` vanishes between distinct vertices (`κ_1(x, y) = 0`). -/
theorem alphaRicciCurvature_one [IsDirectedMetric d] {x y : V} (hxy : x ≠ y)
    (hPx_nonneg : ∀ z, 0 ≤ balancingProbKernel D w β x z)
    (hPx_sum : ∑ z : V, balancingProbKernel D w β x z = 1)
    (hPy_nonneg : ∀ z, 0 ≤ balancingProbKernel D w β y z)
    (hPy_sum : ∑ z : V, balancingProbKernel D w β y z = 1) :
    alphaRicciCurvature D w β d x y 1 = 0 := by
  have hd : d x y ≠ 0 := (IsDirectedMetric.pos_of_ne hxy).ne'
  rw [alphaRicciCurvature_def, lazyProbPMF_one D w β hPx_nonneg hPx_sum,
    lazyProbPMF_one D w β hPy_nonneg hPy_sum, wassersteinDist_pure, div_self hd, sub_self]

/-- **Concavity** of `α ↦ κ_α(x, y)` on `[0, 1]`. -/
theorem alphaRicciCurvature_concave [IsDirectedMetric d] {x y : V} (hxy : x ≠ y)
    (hPx_nonneg : ∀ z, 0 ≤ balancingProbKernel D w β x z)
    (hPx_sum : ∑ z : V, balancingProbKernel D w β x z = 1)
    (hPy_nonneg : ∀ z, 0 ≤ balancingProbKernel D w β y z)
    (hPy_sum : ∑ z : V, balancingProbKernel D w β y z = 1)
    {α₁ α₂ t : ℝ} (hα₁ : α₁ ∈ Set.Icc (0 : ℝ) 1) (hα₂ : α₂ ∈ Set.Icc (0 : ℝ) 1)
    (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    (1 - t) * alphaRicciCurvature D w β d x y α₁ + t * alphaRicciCurvature D w β d x y α₂ ≤
      alphaRicciCurvature D w β d x y ((1 - t) * α₁ + t * α₂) := by
  have hd : 0 < d x y := IsDirectedMetric.pos_of_ne hxy
  rw [alphaRicciCurvature_def, alphaRicciCurvature_def, alphaRicciCurvature_def,
    lazyProbPMF_convexComb D w β hPx_nonneg hPx_sum hα₁ hα₂ ht,
    lazyProbPMF_convexComb D w β hPy_nonneg hPy_sum hα₁ hα₂ ht]
  have hw := wassersteinDist_convex d
    (lazyProbPMF D w β x α₁) (lazyProbPMF D w β y α₁)
    (lazyProbPMF D w β x α₂) (lazyProbPMF D w β y α₂) ht
  have hw_div := div_le_div_of_nonneg_right hw hd.le
  have hsplit :
      ((1 - t) * wassersteinDist d (lazyProbPMF D w β x α₁) (lazyProbPMF D w β y α₁) +
        t * wassersteinDist d (lazyProbPMF D w β x α₂) (lazyProbPMF D w β y α₂)) / d x y =
        (1 - t) * (wassersteinDist d (lazyProbPMF D w β x α₁) (lazyProbPMF D w β y α₁) / d x y) +
          t * (wassersteinDist d (lazyProbPMF D w β x α₂) (lazyProbPMF D w β y α₂) / d x y) := by
    ring
  linarith

/-- **Monotonicity** of `α ↦ κ_α(x, y) / (1 - α)` on `[0, 1)`. -/
theorem alphaRicciCurvature_div_mono [IsDirectedMetric d] {x y : V} (hxy : x ≠ y)
    (hPx_nonneg : ∀ z, 0 ≤ balancingProbKernel D w β x z)
    (hPx_sum : ∑ z : V, balancingProbKernel D w β x z = 1)
    (hPy_nonneg : ∀ z, 0 ≤ balancingProbKernel D w β y z)
    (hPy_sum : ∑ z : V, balancingProbKernel D w β y z = 1)
    {α₁ α₂ : ℝ} (hα₁ : α₁ ∈ Set.Ico (0 : ℝ) 1) (hα₂ : α₂ ∈ Set.Ico (0 : ℝ) 1)
    (h12 : α₁ ≤ α₂) :
    alphaRicciCurvature D w β d x y α₁ / (1 - α₁) ≤
      alphaRicciCurvature D w β d x y α₂ / (1 - α₂) := by
  have h1 : 0 < 1 - α₁ := sub_pos.2 hα₁.2
  have h2 : 0 < 1 - α₂ := sub_pos.2 hα₂.2
  let t : ℝ := (α₂ - α₁) / (1 - α₁)
  have ht : t ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨div_nonneg (sub_nonneg.2 h12) h1.le, (div_le_one h1).2 (by linarith)⟩
  have hconv : (1 - t) * α₁ + t * 1 = α₂ := by dsimp [t]; field_simp; ring
  have hconc := alphaRicciCurvature_concave D w β d hxy hPx_nonneg hPx_sum hPy_nonneg hPy_sum
    (Ico_subset_Icc_self hα₁) ⟨zero_le_one, le_rfl⟩ ht
  rw [hconv, alphaRicciCurvature_one D w β d hxy hPx_nonneg hPx_sum hPy_nonneg hPy_sum, mul_zero,
    add_zero] at hconc
  have h1t : 1 - t = (1 - α₂) / (1 - α₁) := by dsimp [t]; field_simp; ring
  rw [h1t] at hconc
  rw [div_le_div_iff₀ h1 h2]
  have hmul :
      (1 - α₂) * (alphaRicciCurvature D w β d x y α₁ / (1 - α₁)) ≤
        alphaRicciCurvature D w β d x y α₂ := by
    simpa [div_eq_mul_inv, mul_comm, mul_left_comm, mul_assoc] using hconc
  calc alphaRicciCurvature D w β d x y α₁ * (1 - α₂)
      = ((1 - α₂) * (alphaRicciCurvature D w β d x y α₁ / (1 - α₁))) * (1 - α₁) := by field_simp
    _ ≤ alphaRicciCurvature D w β d x y α₂ * (1 - α₁) := mul_le_mul_of_nonneg_right hmul h1.le

private lemma wassersteinDist_pure_lazyProbPMF_le [IsDirectedMetric d] (x : V)
    (hP_nonneg : ∀ z, 0 ≤ balancingProbKernel D w β x z)
    (hP_sum : ∑ z : V, balancingProbKernel D w β x z = 1)
    {α : ℝ} (hα : α ∈ Set.Icc (0 : ℝ) 1) :
    wassersteinDist d (PMF.pure x) (lazyProbPMF D w β x α) ≤ (1 - α) * directedDiam d := by
  rw [wassersteinDist_def, directedWasserstein_eq_sSup_directedLipschitz]
  refine csSup_le ⟨_, ⟨fun _ ↦ 0, fun a b ↦ by simp [IsDirectedMetric.nonneg], rfl⟩⟩ ?_
  rintro r ⟨f, hf, rfl⟩
  have hdiff_sum :
      ∑ z : V, ((lazyProbPMF D w β x α z).toReal - (PMF.pure x z).toReal) = 0 := by
    simp only [Finset.sum_sub_distrib, PMF.sum_toReal_eq_one, sub_self]
  have hshift :
      ∑ z : V, f z * ((lazyProbPMF D w β x α z).toReal - (PMF.pure x z).toReal) =
        ∑ z : V, (f z - f x) * ((lazyProbPMF D w β x α z).toReal - (PMF.pure x z).toReal) := by
    simp_rw [sub_mul, Finset.sum_sub_distrib, ← Finset.mul_sum, hdiff_sum, mul_zero, sub_zero]
  rw [hshift]
  have h1a : 0 ≤ 1 - α := sub_nonneg.2 hα.2
  have hdiam : 0 ≤ directedDiam d := directedDiam_nonneg d
  calc ∑ z : V, (f z - f x) * ((lazyProbPMF D w β x α z).toReal - (PMF.pure x z).toReal)
      ≤ ∑ z : V, (1 - α) * directedDiam d * balancingProbKernel D w β x z := by
        refine Finset.sum_le_sum fun z _ ↦ ?_
        rw [lazyProbPMF_toReal_eq_lazyProbDist D w β hP_nonneg hP_sum hα z,
          lazyProbDist_def, PMF.pure_apply]
        by_cases hzx : z = x
        · subst hzx
          simp only [↓reduceIte, ENNReal.toReal_one]
          have hfx : f z - f z = 0 := sub_self _
          rw [hfx, zero_mul]
          exact mul_nonneg (mul_nonneg h1a hdiam) (hP_nonneg z)
        · simp only [hzx, ↓reduceIte, ENNReal.toReal_zero, sub_zero]
          have hlip : f z - f x ≤ directedDiam d := by
            have h1 := hf x z; rw [one_mul] at h1; exact h1.trans (le_directedDiam d x z)
          have hw0 : 0 ≤ (1 - α) * balancingProbKernel D w β x z :=
            mul_nonneg h1a (hP_nonneg z)
          calc (f z - f x) * ((1 - α) * balancingProbKernel D w β x z)
              ≤ directedDiam d * ((1 - α) * balancingProbKernel D w β x z) :=
                mul_le_mul_of_nonneg_right hlip hw0
            _ = (1 - α) * directedDiam d * balancingProbKernel D w β x z := by ring
    _ = (1 - α) * directedDiam d := by rw [← Finset.mul_sum, hP_sum, mul_one]

private lemma wassersteinDist_lazyProbPMF_pure_le [IsDirectedMetric d] (y : V)
    (hP_nonneg : ∀ z, 0 ≤ balancingProbKernel D w β y z)
    (hP_sum : ∑ z : V, balancingProbKernel D w β y z = 1)
    {α : ℝ} (hα : α ∈ Set.Icc (0 : ℝ) 1) :
    wassersteinDist d (lazyProbPMF D w β y α) (PMF.pure y) ≤ (1 - α) * directedDiam d := by
  rw [wassersteinDist_def, directedWasserstein_eq_sSup_directedLipschitz]
  refine csSup_le ⟨_, ⟨fun _ ↦ 0, fun a b ↦ by simp [IsDirectedMetric.nonneg], rfl⟩⟩ ?_
  rintro r ⟨f, hf, rfl⟩
  have hdiff_sum :
      ∑ z : V, ((PMF.pure y z).toReal - (lazyProbPMF D w β y α z).toReal) = 0 := by
    simp only [Finset.sum_sub_distrib, PMF.sum_toReal_eq_one, sub_self]
  have hshift :
      ∑ z : V, f z * ((PMF.pure y z).toReal - (lazyProbPMF D w β y α z).toReal) =
        ∑ z : V, (f z - f y) * ((PMF.pure y z).toReal - (lazyProbPMF D w β y α z).toReal) := by
    simp_rw [sub_mul, Finset.sum_sub_distrib, ← Finset.mul_sum, hdiff_sum, mul_zero, sub_zero]
  rw [hshift]
  have h1a : 0 ≤ 1 - α := sub_nonneg.2 hα.2
  have hdiam : 0 ≤ directedDiam d := directedDiam_nonneg d
  calc ∑ z : V, (f z - f y) * ((PMF.pure y z).toReal - (lazyProbPMF D w β y α z).toReal)
      ≤ ∑ z : V, (1 - α) * directedDiam d * balancingProbKernel D w β y z := by
        refine Finset.sum_le_sum fun z _ ↦ ?_
        rw [lazyProbPMF_toReal_eq_lazyProbDist D w β hP_nonneg hP_sum hα z,
          lazyProbDist_def, PMF.pure_apply]
        by_cases hzy : z = y
        · subst hzy
          have hfy : f z - f z = 0 := sub_self _
          rw [hfy, zero_mul]
          exact mul_nonneg (mul_nonneg h1a hdiam) (hP_nonneg z)
        · simp only [hzy, ↓reduceIte, ENNReal.toReal_zero, zero_sub]
          have hneg :
              (f z - f y) * -((1 - α) * balancingProbKernel D w β y z) =
                (f y - f z) * ((1 - α) * balancingProbKernel D w β y z) := by ring
          rw [hneg]
          have hlip : f y - f z ≤ directedDiam d := by
            have h1 := hf z y; rw [one_mul] at h1; exact h1.trans (le_directedDiam d z y)
          have hw0 : 0 ≤ (1 - α) * balancingProbKernel D w β y z :=
            mul_nonneg h1a (hP_nonneg z)
          calc (f y - f z) * ((1 - α) * balancingProbKernel D w β y z)
              ≤ directedDiam d * ((1 - α) * balancingProbKernel D w β y z) :=
                mul_le_mul_of_nonneg_right hlip hw0
            _ = (1 - α) * directedDiam d * balancingProbKernel D w β y z := by ring
    _ = (1 - α) * directedDiam d := by rw [← Finset.mul_sum, hP_sum, mul_one]

/-- **Uniform upper bound** `κ_α(x, y) / (1 - α) ≤ 2 * directedDiam d / d x y` on `[0, 1)`. -/
theorem alphaRicciCurvature_div_le [IsDirectedMetric d] {x y : V} (hxy : x ≠ y)
    (hPx_nonneg : ∀ z, 0 ≤ balancingProbKernel D w β x z)
    (hPx_sum : ∑ z : V, balancingProbKernel D w β x z = 1)
    (hPy_nonneg : ∀ z, 0 ≤ balancingProbKernel D w β y z)
    (hPy_sum : ∑ z : V, balancingProbKernel D w β y z = 1)
    {α : ℝ} (hα : α ∈ Set.Ico (0 : ℝ) 1) :
    alphaRicciCurvature D w β d x y α / (1 - α) ≤ 2 * directedDiam d / d x y := by
  have hd : 0 < d x y := IsDirectedMetric.pos_of_ne hxy
  have h1a : 0 < 1 - α := sub_pos.2 hα.2
  have htri1 := wassersteinDist_triangle d (PMF.pure x) (lazyProbPMF D w β x α) (PMF.pure y)
  have htri2 := wassersteinDist_triangle d (lazyProbPMF D w β x α) (lazyProbPMF D w β y α)
    (PMF.pure y)
  rw [wassersteinDist_pure] at htri1
  have hx := wassersteinDist_pure_lazyProbPMF_le D w β d x hPx_nonneg hPx_sum
    (Ico_subset_Icc_self hα)
  have hy := wassersteinDist_lazyProbPMF_pure_le D w β d y hPy_nonneg hPy_sum
    (Ico_subset_Icc_self hα)
  have hw_lower :
      d x y - 2 * (1 - α) * directedDiam d ≤
        wassersteinDist d (lazyProbPMF D w β x α) (lazyProbPMF D w β y α) := by linarith
  rw [alphaRicciCurvature_def]
  have hnum :
      1 - wassersteinDist d (lazyProbPMF D w β x α) (lazyProbPMF D w β y α) / d x y ≤
        (1 - α) * (2 * directedDiam d / d x y) := by
    rw [sub_le_iff_le_add, ← sub_le_iff_le_add']
    have hdiv := div_le_div_of_nonneg_right hw_lower hd.le
    have hid :
        1 - (1 - α) * (2 * directedDiam d / d x y) =
          (d x y - 2 * (1 - α) * directedDiam d) / d x y := by field_simp
    linarith
  exact (div_le_iff₀ h1a).2 (by simpa [mul_comm] using hnum)

/-- Directed **Lin–Lu–Yau Ricci curvature** `κ(x, y) = lim_{α → 1⁻} κ_α(x, y) / (1 - α)`. -/
noncomputable def llyCurvature (x y : V) : ℝ :=
  Filter.limUnder (𝓝[<] (1 : ℝ)) fun α : ℝ ↦ alphaRicciCurvature D w β d x y α / (1 - α)

/-- Definitional unfolding of `llyCurvature`. -/
theorem llyCurvature_def (x y : V) :
    llyCurvature D w β d x y =
      Filter.limUnder (𝓝[<] (1 : ℝ)) fun α : ℝ ↦
        alphaRicciCurvature D w β d x y α / (1 - α) := by rfl

/-- Convergence of the difference quotient `κ_α(x, y) / (1 - α) → κ(x, y)` as `α → 1⁻`. -/
theorem tendsto_alphaRicciCurvature_div [IsDirectedMetric d] {x y : V} (hxy : x ≠ y)
    (hPx_nonneg : ∀ z, 0 ≤ balancingProbKernel D w β x z)
    (hPx_sum : ∑ z : V, balancingProbKernel D w β x z = 1)
    (hPy_nonneg : ∀ z, 0 ≤ balancingProbKernel D w β y z)
    (hPy_sum : ∑ z : V, balancingProbKernel D w β y z = 1) :
    Tendsto (fun α : ℝ ↦ alphaRicciCurvature D w β d x y α / (1 - α))
      (𝓝[<] (1 : ℝ)) (𝓝 (llyCurvature D w β d x y)) := by
  let g : ℝ → ℝ := fun α ↦ alphaRicciCurvature D w β d x y α / (1 - α)
  let S : Set ℝ := g '' Set.Ico (0 : ℝ) 1
  have hne : S.Nonempty := ⟨g 0, 0, ⟨le_rfl, zero_lt_one⟩, rfl⟩
  have hbdd : BddAbove S := by
    refine ⟨2 * directedDiam d / d x y, ?_⟩
    rintro r ⟨α, hα, rfl⟩
    exact alphaRicciCurvature_div_le D w β d hxy hPx_nonneg hPx_sum hPy_nonneg hPy_sum hα
  let L : ℝ := sSup S
  have hlim : Tendsto g (𝓝[<] (1 : ℝ)) (𝓝 L) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    obtain ⟨y₀, ⟨α₀, hα₀, rfl⟩, hy₀⟩ := (lt_csSup_iff hbdd hne).1 (sub_lt_self L hε)
    rw [eventually_nhdsWithin_iff]
    have hmem : Set.Ioo α₀ 2 ∈ 𝓝 (1 : ℝ) := Ioo_mem_nhds hα₀.2 one_lt_two
    filter_upwards [hmem] with α hα hlt1
    have hα_ico : α ∈ Set.Ico (0 : ℝ) 1 := ⟨hα₀.1.trans hα.1.le, hlt1⟩
    have hmono : g α₀ ≤ g α :=
      alphaRicciCurvature_div_mono D w β d hxy hPx_nonneg hPx_sum hPy_nonneg hPy_sum hα₀ hα_ico
        hα.1.le
    have hleL : g α ≤ L := le_csSup hbdd ⟨α, hα_ico, rfl⟩
    rw [Real.dist_eq, abs_lt]
    exact ⟨by linarith, by linarith⟩
  simpa only [llyCurvature_def] using tendsto_nhds_limUnder ⟨L, hlim⟩

/-- Upper bound `κ_α(x, y) / (1 - α) ≤ κ(x, y)` for every `α ∈ [0, 1)`. -/
theorem alphaRicciCurvature_div_le_llyCurvature [IsDirectedMetric d] {x y : V} (hxy : x ≠ y)
    (hPx_nonneg : ∀ z, 0 ≤ balancingProbKernel D w β x z)
    (hPx_sum : ∑ z : V, balancingProbKernel D w β x z = 1)
    (hPy_nonneg : ∀ z, 0 ≤ balancingProbKernel D w β y z)
    (hPy_sum : ∑ z : V, balancingProbKernel D w β y z = 1)
    {α : ℝ} (hα : α ∈ Set.Ico (0 : ℝ) 1) :
    alphaRicciCurvature D w β d x y α / (1 - α) ≤ llyCurvature D w β d x y := by
  have hlim := tendsto_alphaRicciCurvature_div D w β d hxy hPx_nonneg hPx_sum hPy_nonneg hPy_sum
  have hev : ∀ᶠ α' in 𝓝[<] (1 : ℝ),
      alphaRicciCurvature D w β d x y α / (1 - α) ≤
        alphaRicciCurvature D w β d x y α' / (1 - α') := by
    rw [eventually_nhdsWithin_iff]
    have hmem : Set.Ioo α 2 ∈ 𝓝 (1 : ℝ) := Ioo_mem_nhds hα.2 one_lt_two
    filter_upwards [hmem] with α' hα' hlt1
    exact alphaRicciCurvature_div_mono D w β d hxy hPx_nonneg hPx_sum hPy_nonneg hPy_sum hα
      ⟨hα.1.trans hα'.1.le, hlt1⟩ hα'.1.le
  exact ge_of_tendsto hlim hev

private lemma alphaRicci_div_identity {x y : V}
    (hPx_nonneg : ∀ z, 0 ≤ balancingProbKernel D w β x z)
    (hPx_sum : ∑ z : V, balancingProbKernel D w β x z = 1)
    (hPy_nonneg : ∀ z, 0 ≤ balancingProbKernel D w β y z)
    (hPy_sum : ∑ z : V, balancingProbKernel D w β y z = 1)
    {α : ℝ} (hα : α ∈ Set.Ico (0 : ℝ) 1) (hd : d x y ≠ 0) (f : V → ℝ) :
    1 - (∑ z : V, f z * ((lazyProbPMF D w β y α z).toReal -
        (lazyProbPMF D w β x α z).toReal)) / d x y =
      (1 - α) * ((1 - directedGradient d f x y) / (1 - α) +
        directedGradient d (laplaceOp D w β f) x y) := by
  have h1a : 1 - α ≠ 0 := (sub_pos.2 hα.2).ne'
  have hy := sum_mul_lazyProbPMF_eq D w β hPy_nonneg hPy_sum (Ico_subset_Icc_self hα) f
  have hx := sum_mul_lazyProbPMF_eq D w β hPx_nonneg hPx_sum (Ico_subset_Icc_self hα) f
  have hsum :
      ∑ z : V, f z * ((lazyProbPMF D w β y α z).toReal - (lazyProbPMF D w β x α z).toReal) =
        (f y - f x) - (1 - α) * (laplaceOp D w β f y - laplaceOp D w β f x) := by
    simp_rw [mul_sub, Finset.sum_sub_distrib, hy, hx]; ring
  rw [hsum, directedGradient_def, directedGradient_def]
  field_simp; ring

/-- Variational characterization of `κ_α(x, y) / (1 - α)` over `LipOne d` (Lemma 3.12). -/
theorem alphaRicciCurvature_div_eq_sInf [IsDirectedMetric d] {x y : V} (hxy : x ≠ y)
    (hPx_nonneg : ∀ z, 0 ≤ balancingProbKernel D w β x z)
    (hPx_sum : ∑ z : V, balancingProbKernel D w β x z = 1)
    (hPy_nonneg : ∀ z, 0 ≤ balancingProbKernel D w β y z)
    (hPy_sum : ∑ z : V, balancingProbKernel D w β y z = 1)
    {α : ℝ} (hα : α ∈ Set.Ico (0 : ℝ) 1) :
    alphaRicciCurvature D w β d x y α / (1 - α) =
      sInf ((fun f : V → ℝ ↦
        (1 - directedGradient d f x y) / (1 - α) +
          directedGradient d (laplaceOp D w β f) x y) '' LipOne d) := by
  have hd : 0 < d x y := IsDirectedMetric.pos_of_ne hxy
  have h1a : 0 < 1 - α := sub_pos.2 hα.2
  let Φ : (V → ℝ) → ℝ := fun f ↦
    (1 - directedGradient d f x y) / (1 - α) + directedGradient d (laplaceOp D w β f) x y
  let Ψ : (V → ℝ) → ℝ := fun f ↦
    ∑ z : V, f z * ((lazyProbPMF D w β y α z).toReal - (lazyProbPMF D w β x α z).toReal)
  have hne_lip : (LipOne d).Nonempty :=
    ⟨fun _ ↦ 0, fun a b ↦ by simp [IsDirectedMetric.nonneg]⟩
  have hbdd_Φ : BddBelow (Φ '' LipOne d) := by
    refine ⟨alphaRicciCurvature D w β d x y α / (1 - α), ?_⟩
    rintro r ⟨f, hf, rfl⟩
    have hid := alphaRicci_div_identity D w β d hPx_nonneg hPx_sum hPy_nonneg hPy_sum hα hd.ne' f
    have hle : Ψ f ≤ wassersteinDist d (lazyProbPMF D w β x α) (lazyProbPMF D w β y α) := by
      rw [wassersteinDist_def]
      exact sum_mul_sub_le_directedWasserstein d _ _ hf
    have hdiv := div_le_div_of_nonneg_right hle hd.le
    have hmul : Φ f * (1 - α) = 1 - Ψ f / d x y := by dsimp [Φ]; rw [hid]; ring
    rw [alphaRicciCurvature_def]
    exact (div_le_iff₀ h1a).2 (by linarith)
  refine le_antisymm ?_ ?_
  · refine le_csInf (hne_lip.image Φ) ?_
    rintro r ⟨f, hf, rfl⟩
    have hid := alphaRicci_div_identity D w β d hPx_nonneg hPx_sum hPy_nonneg hPy_sum hα hd.ne' f
    have hle : Ψ f ≤ wassersteinDist d (lazyProbPMF D w β x α) (lazyProbPMF D w β y α) := by
      rw [wassersteinDist_def]
      exact sum_mul_sub_le_directedWasserstein d _ _ hf
    have hdiv := div_le_div_of_nonneg_right hle hd.le
    have hmul : Φ f * (1 - α) = 1 - Ψ f / d x y := by dsimp [Φ]; rw [hid]; ring
    rw [alphaRicciCurvature_def]
    exact (div_le_iff₀ h1a).2 (by linarith)
  · obtain ⟨f₀, hf₀, hf₀_eq⟩ := exists_directedLipschitz_sum_mul_sub_eq_directedWasserstein d
      (lazyProbPMF D w β x α) (lazyProbPMF D w β y α)
    have hid := alphaRicci_div_identity D w β d hPx_nonneg hPx_sum hPy_nonneg hPy_sum hα hd.ne' f₀
    have heq : alphaRicciCurvature D w β d x y α / (1 - α) = Φ f₀ := by
      rw [alphaRicciCurvature_def, wassersteinDist_def, ← hf₀_eq, hid]
      dsimp [Φ]; field_simp
    rw [heq]
    exact csInf_le hbdd_Φ ⟨f₀, hf₀, rfl⟩

/-- Basepoint-normalized variational characterization of `κ_α(x, y) / (1 - α)` over
`LipOneBase d x`. -/
theorem alphaRicciCurvature_div_eq_sInf_base [IsDirectedMetric d] {x y : V} (hxy : x ≠ y)
    (hP_nonneg : ∀ z u, 0 ≤ balancingProbKernel D w β z u)
    (hP_sum : ∀ z, ∑ u : V, balancingProbKernel D w β z u = 1)
    {α : ℝ} (hα : α ∈ Set.Ico (0 : ℝ) 1) :
    alphaRicciCurvature D w β d x y α / (1 - α) =
      sInf ((fun f : V → ℝ ↦
        (1 - directedGradient d f x y) / (1 - α) +
          directedGradient d (laplaceOp D w β f) x y) '' LipOneBase d x) := by
  rw [alphaRicciCurvature_div_eq_sInf D w β d hxy (hP_nonneg x) (hP_sum x)
    (hP_nonneg y) (hP_sum y) hα]
  congr 1; ext r; constructor
  · rintro ⟨f, hf, rfl⟩
    refine ⟨fun z ↦ f z - f x, ⟨?_, sub_self (f x)⟩, ?_⟩
    · rw [mem_lipOne_iff] at hf ⊢; exact directedLipschitz_add_const hf (-f x)
    · have hL : laplaceOp D w β (fun z ↦ f z - f x) = laplaceOp D w β f :=
        funext fun z ↦ laplaceOp_sub_const D w β hP_sum f (f x) z
      dsimp only; rw [directedGradient_sub_const, hL]
  · rintro ⟨f, hf, rfl⟩; exact ⟨f, hf.1, rfl⟩

/-- **Attainment** of directed Lin–Lu–Yau curvature on `gradOneLipBase d x y`. -/
theorem exists_mem_gradOneLipBase_directedGradient_laplaceOp_eq_llyCurvature
    [IsDirectedMetric d] {x y : V} (hxy : x ≠ y)
    (hP_nonneg : ∀ z u, 0 ≤ balancingProbKernel D w β z u)
    (hP_sum : ∀ z, ∑ u : V, balancingProbKernel D w β z u = 1) :
    ∃ f ∈ gradOneLipBase d x y,
      directedGradient d (laplaceOp D w β f) x y = llyCurvature D w β d x y := by
  have hd : 0 < d x y := IsDirectedMetric.pos_of_ne hxy
  let S₀ : Set (V → ℝ) := LipOneBase d x
  have hS₀_compact : IsCompact S₀ := isCompact_lipOneBase d x
  have hS₀_ne : S₀.Nonempty := ⟨fun _ ↦ 0, fun a b ↦ by simp [IsDirectedMetric.nonneg], rfl⟩
  let Φ : ℝ → (V → ℝ) → ℝ := fun α f ↦
    (1 - directedGradient d f x y) / (1 - α) + directedGradient d (laplaceOp D w β f) x y
  have hcont_grad : Continuous fun f : V → ℝ ↦ directedGradient d f x y := by
    simp only [directedGradient_def]
    exact ((continuous_apply y).sub (continuous_apply x)).div_const _
  have hcont_lap : Continuous fun f : V → ℝ ↦ directedGradient d (laplaceOp D w β f) x y := by
    simp only [directedGradient_def]
    exact ((continuous_laplaceOp D w β y).sub (continuous_laplaceOp D w β x)).div_const _
  have hcont_Φ : ∀ α : ℝ, Continuous (Φ α) := fun α ↦
    ((continuous_const.sub hcont_grad).div_const _).add hcont_lap
  let αn : ℕ → ℝ := fun n ↦ 1 - 1 / ((n : ℝ) + 2)
  have hαn_ico : ∀ n : ℕ, αn n ∈ Set.Ico (0 : ℝ) 1 := fun n ↦ by
    have hn : (0 : ℝ) < (n : ℝ) + 2 := by positivity
    refine ⟨sub_nonneg.2 ((div_le_one hn).2 (by linarith)), sub_lt_self _ (div_pos one_pos hn)⟩
  have hmin : ∀ n : ℕ, ∃ f ∈ S₀, IsMinOn (Φ (αn n)) S₀ f := fun n ↦
    hS₀_compact.exists_isMinOn hS₀_ne (hcont_Φ (αn n)).continuousOn
  choose fn hfn_mem hfn_min using hmin
  have hfn_le : ∀ n : ℕ, Φ (αn n) (fn n) ≤ llyCurvature D w β d x y := by
    intro n
    have hinf := alphaRicciCurvature_div_eq_sInf D w β d hxy
      (hP_nonneg x) (hP_sum x) (hP_nonneg y) (hP_sum y) (hαn_ico n)
    have hle_k := alphaRicciCurvature_div_le_llyCurvature D w β d hxy
      (hP_nonneg x) (hP_sum x) (hP_nonneg y) (hP_sum y) (hαn_ico n)
    have hle_all : ∀ g ∈ LipOne d, Φ (αn n) (fn n) ≤ Φ (αn n) g := by
      intro g hg
      let g₀ : V → ℝ := fun z ↦ g z - g x
      have hg₀_mem : g₀ ∈ S₀ := ⟨directedLipschitz_add_const hg (-g x), sub_self (g x)⟩
      have hΦ_eq : Φ (αn n) g₀ = Φ (αn n) g := by
        dsimp [Φ, g₀]
        rw [directedGradient_sub_const, shift_directedGradient_laplaceOp D w β d hP_sum g (g x)]
      exact hΦ_eq ▸ hfn_min n hg₀_mem
    have hle_inf : Φ (αn n) (fn n) ≤ sInf ((Φ (αn n)) '' LipOne d) := by
      refine le_csInf ⟨Φ (αn n) (fn n), fn n, (hfn_mem n).1, rfl⟩ ?_
      rintro r ⟨g, hg, rfl⟩
      exact hle_all g hg
    linarith
  obtain ⟨fstar, hfstar_mem, φ, hφ_mono, hfstar_lim⟩ :=
    hS₀_compact.tendsto_subseq hfn_mem
  have hgrad_lim : Tendsto (fun k ↦ directedGradient d (fn (φ k)) x y) atTop
      (𝓝 (directedGradient d fstar x y)) :=
    (hcont_grad.tendsto fstar).comp hfstar_lim
  have hlap_lim : Tendsto (fun k ↦ directedGradient d (laplaceOp D w β (fn (φ k))) x y) atTop
      (𝓝 (directedGradient d (laplaceOp D w β fstar) x y)) :=
    (hcont_lap.tendsto fstar).comp hfstar_lim
  have hgrad_eq : directedGradient d fstar x y = 1 := by
    have hle1 : directedGradient d fstar x y ≤ 1 := by
      rw [directedGradient_def, div_le_one hd]; simpa using hfstar_mem.1 x y
    have hge1 : 1 ≤ directedGradient d fstar x y := by
      by_contra hlt
      have hlt' : directedGradient d fstar x y < 1 := not_le.1 hlt
      let C : ℝ := 2 * directedDiam d / d x y
      have hbound : ∀ k : ℕ, ((φ k : ℝ) + 2) * (1 - directedGradient d (fn (φ k)) x y) ≤
          llyCurvature D w β d x y + C := fun k ↦ by
        have hk := hfn_le (φ k)
        have h1a : 1 - αn (φ k) = 1 / ((φ k : ℝ) + 2) := by dsimp [αn]; ring
        have hdiv_eq : (1 - directedGradient d (fn (φ k)) x y) / (1 - αn (φ k)) =
            ((φ k : ℝ) + 2) * (1 - directedGradient d (fn (φ k)) x y) := by
          rw [h1a, one_div, div_inv_eq_mul, mul_comm]
        have hL_ge : -C ≤ directedGradient d (laplaceOp D w β (fn (φ k))) x y :=
          (abs_le.1
            (abs_directedGradient_laplaceOp_le D w β hP_nonneg hP_sum (hfn_mem (φ k)).1 hxy)).1
        dsimp [Φ] at hk; linarith
      have hdiff_lim : Tendsto (fun k ↦ 1 - directedGradient d (fn (φ k)) x y) atTop
          (𝓝 (1 - directedGradient d fstar x y)) :=
        tendsto_const_nhds.sub hgrad_lim
      have hpos : 0 < 1 - directedGradient d fstar x y := sub_pos.2 hlt'
      have hnat_lim : Tendsto (fun k ↦ ((φ k : ℝ) + 2)) atTop atTop :=
        tendsto_atTop_add_const_right atTop 2
          (tendsto_natCast_atTop_atTop.comp hφ_mono.tendsto_atTop)
      have hprod_lim :
          Tendsto (fun k ↦ ((φ k : ℝ) + 2) * (1 - directedGradient d (fn (φ k)) x y))
            atTop atTop :=
        Tendsto.atTop_mul_pos hpos hnat_lim hdiff_lim
      obtain ⟨k, hk1, hk2⟩ :=
        ((hprod_lim.eventually_gt_atTop (llyCurvature D w β d x y + C)).and
          (Eventually.of_forall hbound)).exists
      linarith
    exact le_antisymm hle1 hge1
  have hlap_le :
      directedGradient d (laplaceOp D w β fstar) x y ≤ llyCurvature D w β d x y := by
    have hle_k : ∀ k : ℕ,
        directedGradient d (laplaceOp D w β (fn (φ k))) x y ≤ llyCurvature D w β d x y :=
      fun k ↦ by
        have h1a : 0 < 1 - αn (φ k) := sub_pos.2 (hαn_ico (φ k)).2
        have hg1 : directedGradient d (fn (φ k)) x y ≤ 1 := by
          rw [directedGradient_def, div_le_one hd]; simpa using (hfn_mem (φ k)).1 x y
        have hterm1 : 0 ≤ (1 - directedGradient d (fn (φ k)) x y) / (1 - αn (φ k)) :=
          div_nonneg (sub_nonneg.2 hg1) h1a.le
        have hk := hfn_le (φ k); dsimp [Φ] at hk; linarith
    exact le_of_tendsto hlap_lim (Eventually.of_forall hle_k)
  have hlap_ge :
      llyCurvature D w β d x y ≤ directedGradient d (laplaceOp D w β fstar) x y := by
    have hlim := tendsto_alphaRicciCurvature_div D w β d hxy
      (hP_nonneg x) (hP_sum x) (hP_nonneg y) (hP_sum y)
    have hev : ∀ᶠ α in 𝓝[<] (1 : ℝ),
        alphaRicciCurvature D w β d x y α / (1 - α) ≤
          directedGradient d (laplaceOp D w β fstar) x y := by
      rw [eventually_nhdsWithin_iff]
      have hmem : Set.Ioo (0 : ℝ) 2 ∈ 𝓝 (1 : ℝ) := Ioo_mem_nhds zero_lt_one one_lt_two
      filter_upwards [hmem] with α hα hlt1
      have hinf := alphaRicciCurvature_div_eq_sInf D w β d hxy (hP_nonneg x) (hP_sum x)
        (hP_nonneg y) (hP_sum y) ⟨hα.1.le, hlt1⟩
      have hbdd : BddBelow ((Φ α) '' LipOne d) := by
        refine ⟨-(2 * directedDiam d / d x y), ?_⟩
        rintro r ⟨g, hg, rfl⟩
        have h1a : 0 < 1 - α := sub_pos.2 hlt1
        have hg1 : directedGradient d g x y ≤ 1 := by
          rw [directedGradient_def, div_le_one hd]; simpa using hg x y
        have hterm1 : 0 ≤ (1 - directedGradient d g x y) / (1 - α) :=
          div_nonneg (sub_nonneg.2 hg1) h1a.le
        have hterm2 :=
          (abs_le.1 (abs_directedGradient_laplaceOp_le D w β hP_nonneg hP_sum hg hxy)).1
        linarith
      have hle_Φ := csInf_le hbdd ⟨fstar, hfstar_mem.1, rfl⟩
      have hΦ_eq : Φ α fstar = directedGradient d (laplaceOp D w β fstar) x y := by
        dsimp [Φ]; rw [hgrad_eq, sub_self, zero_div, zero_add]
      linarith
    exact le_of_tendsto hlim hev
  exact ⟨fstar, ⟨⟨hfstar_mem.1, hgrad_eq⟩, hfstar_mem.2⟩, le_antisymm hlap_le hlap_ge⟩

/-- **Limit-free gradient representation** `κ(x, y) = inf_{f ∈ ℱ_{xy}} ∇_{xy} ℒ f`
(Theorem 3.11). -/
theorem llyCurvature_eq_sInf [IsDirectedMetric d] {x y : V} (hxy : x ≠ y)
    (hP_nonneg : ∀ z u, 0 ≤ balancingProbKernel D w β z u)
    (hP_sum : ∀ z, ∑ u : V, balancingProbKernel D w β z u = 1) :
    llyCurvature D w β d x y =
      sInf ((fun f : V → ℝ ↦ directedGradient d (laplaceOp D w β f) x y) '' gradOneLip d x y) := by
  obtain ⟨fstar, ⟨⟨hfstar_lip, hfstar_grad⟩, _⟩, hfstar_eq⟩ :=
    exists_mem_gradOneLipBase_directedGradient_laplaceOp_eq_llyCurvature D w β d hxy
      hP_nonneg hP_sum
  have hbdd :
      BddBelow ((fun f : V → ℝ ↦ directedGradient d (laplaceOp D w β f) x y) ''
        gradOneLip d x y) := by
    refine ⟨-(2 * directedDiam d / d x y), ?_⟩
    rintro r ⟨f, hf, rfl⟩
    exact (abs_le.1 (abs_directedGradient_laplaceOp_le D w β hP_nonneg hP_sum hf.1 hxy)).1
  refine le_antisymm ?_ ?_
  · refine le_csInf ⟨_, ⟨fstar, ⟨hfstar_lip, hfstar_grad⟩, rfl⟩⟩ ?_
    rintro r ⟨f, hf, rfl⟩
    have hlim := tendsto_alphaRicciCurvature_div D w β d hxy (hP_nonneg x) (hP_sum x)
      (hP_nonneg y) (hP_sum y)
    have hev : ∀ᶠ α in 𝓝[<] (1 : ℝ),
        alphaRicciCurvature D w β d x y α / (1 - α) ≤
          directedGradient d (laplaceOp D w β f) x y := by
      rw [eventually_nhdsWithin_iff]
      have hmem : Set.Ioo (0 : ℝ) 2 ∈ 𝓝 (1 : ℝ) := Ioo_mem_nhds zero_lt_one one_lt_two
      filter_upwards [hmem] with α hα hlt1
      have hinf := alphaRicciCurvature_div_eq_sInf D w β d hxy (hP_nonneg x) (hP_sum x)
        (hP_nonneg y) (hP_sum y) ⟨hα.1.le, hlt1⟩
      have hbdd_α : BddBelow ((fun g : V → ℝ ↦
          (1 - directedGradient d g x y) / (1 - α) +
            directedGradient d (laplaceOp D w β g) x y) '' LipOne d) := by
        refine ⟨-(2 * directedDiam d / d x y), ?_⟩
        rintro s ⟨g, hg, rfl⟩
        have h1a : 0 < 1 - α := sub_pos.2 hlt1
        have hg1 : directedGradient d g x y ≤ 1 := by
          rw [directedGradient_def, div_le_one (IsDirectedMetric.pos_of_ne hxy)]
          simpa using hg x y
        have hterm1 : 0 ≤ (1 - directedGradient d g x y) / (1 - α) :=
          div_nonneg (sub_nonneg.2 hg1) h1a.le
        have hterm2 :=
          (abs_le.1 (abs_directedGradient_laplaceOp_le D w β hP_nonneg hP_sum hg hxy)).1
        linarith
      have hle := csInf_le hbdd_α ⟨f, hf.1, rfl⟩
      dsimp only at hle
      rw [hf.2, sub_self, zero_div, zero_add] at hle
      linarith
    exact le_of_tendsto hlim hev
  · rw [← hfstar_eq]
    exact csInf_le hbdd ⟨fstar, ⟨hfstar_lip, hfstar_grad⟩, rfl⟩

/-- Basepoint-normalized **limit-free gradient representation**
`κ(x, y) = inf_{f ∈ ℱ_{xy}^*} ∇_{xy} ℒ f`. -/
theorem llyCurvature_eq_sInf_base [IsDirectedMetric d] {x y : V} (hxy : x ≠ y)
    (hP_nonneg : ∀ z u, 0 ≤ balancingProbKernel D w β z u)
    (hP_sum : ∀ z, ∑ u : V, balancingProbKernel D w β z u = 1) :
    llyCurvature D w β d x y =
      sInf ((fun f : V → ℝ ↦ directedGradient d (laplaceOp D w β f) x y) ''
        gradOneLipBase d x y) := by
  rw [llyCurvature_eq_sInf D w β d hxy hP_nonneg hP_sum]
  congr 1; ext r; constructor
  · rintro ⟨f, hf, rfl⟩
    refine ⟨fun z ↦ f z - f x, ⟨⟨?_, ?_⟩, sub_self (f x)⟩, ?_⟩
    · rw [mem_lipOne_iff]; exact directedLipschitz_add_const hf.1 (-f x)
    · rw [directedGradient_sub_const]; exact hf.2
    · have hL : laplaceOp D w β (fun z ↦ f z - f x) = laplaceOp D w β f :=
        funext fun z ↦ laplaceOp_sub_const D w β hP_sum f (f x) z
      dsimp only; rw [hL]
  · rintro ⟨f, hf, rfl⟩; exact ⟨f, hf.1, rfl⟩

/-- Sign-reversed Laplacian formulation of the limit-free curvature representation:
`κ(x, y) = inf_{f ∈ ℱ_{xy}} (-∇_{xy} Δ f)`. -/
theorem llyCurvature_eq_sInf_negLaplace [IsDirectedMetric d] {x y : V} (hxy : x ≠ y)
    (hP_nonneg : ∀ z u, 0 ≤ balancingProbKernel D w β z u)
    (hP_sum : ∀ z, ∑ u : V, balancingProbKernel D w β z u = 1) :
    llyCurvature D w β d x y =
      sInf ((fun f : V → ℝ ↦ -directedGradient d (negLaplaceOp D w β f) x y) ''
        gradOneLip d x y) := by
  have hcongr :
      (fun f : V → ℝ ↦ -directedGradient d (negLaplaceOp D w β f) x y) =
        fun f : V → ℝ ↦ directedGradient d (laplaceOp D w β f) x y := by
    ext f
    simp [directedGradient_def, negLaplaceOp_def]; ring
  rw [hcongr]
  exact llyCurvature_eq_sInf D w β d hxy hP_nonneg hP_sum

/-- **Two-sided uniform bound** `|κ(x, y)| ≤ 2 * directedDiam d / d x y` for distinct `x ≠ y`. -/
theorem abs_llyCurvature_le [IsDirectedMetric d] {x y : V} (hxy : x ≠ y)
    (hP_nonneg : ∀ z u, 0 ≤ balancingProbKernel D w β z u)
    (hP_sum : ∀ z, ∑ u : V, balancingProbKernel D w β z u = 1) :
    |llyCurvature D w β d x y| ≤ 2 * directedDiam d / d x y := by
  obtain ⟨fstar, ⟨⟨hfstar_lip, _⟩, _⟩, hfstar_eq⟩ :=
    exists_mem_gradOneLipBase_directedGradient_laplaceOp_eq_llyCurvature D w β d hxy
      hP_nonneg hP_sum
  rw [← hfstar_eq]
  exact abs_directedGradient_laplaceOp_le D w β hP_nonneg hP_sum hfstar_lip hxy

/-- **Scaling invariance** of directed Lin–Lu–Yau curvature under `w ↦ c * w` (`c ≠ 0`). -/
theorem llyCurvature_smul {c : ℝ} (hc : c ≠ 0) (x y : V) :
    llyCurvature D (fun u v ↦ c * w u v) β d x y = llyCurvature D w β d x y := by
  simp only [llyCurvature_def, alphaRicciCurvature_def, lazyProbPMF_smul D w β hc]

/-- Two weight functions agreeing on all directed edges induce identical `llyCurvature`. -/
theorem llyCurvature_eq_of_eq_on_adj {w₁ w₂ : V → V → ℝ}
    (hw : ∀ u v, D.Adj u v → w₁ u v = w₂ u v) [IsDirectedMetric d]
    (hP₁_nonneg : ∀ z u, 0 ≤ balancingProbKernel D w₁ β z u)
    (hP₁_sum : ∀ z, ∑ u : V, balancingProbKernel D w₁ β z u = 1) {x y : V} (hxy : x ≠ y) :
    llyCurvature D w₁ β d x y = llyCurvature D w₂ β d x y := by
  have hker : ∀ z u, balancingProbKernel D w₁ β z u = balancingProbKernel D w₂ β z u :=
    balancingProbKernel_eq_of_eq_on_adj D hw β
  have hP₂_nonneg : ∀ z u, 0 ≤ balancingProbKernel D w₂ β z u :=
    fun z u ↦ hker z u ▸ hP₁_nonneg z u
  have hP₂_sum : ∀ z, ∑ u : V, balancingProbKernel D w₂ β z u = 1 :=
    fun z ↦ by simp_rw [← hker z]; exact hP₁_sum z
  rw [llyCurvature_eq_sInf D w₁ β d hxy hP₁_nonneg hP₁_sum,
    llyCurvature_eq_sInf D w₂ β d hxy hP₂_nonneg hP₂_sum]
  congr 1; ext r; constructor <;>
  · rintro ⟨f, hf, rfl⟩
    refine ⟨f, hf, ?_⟩
    have hL : ∀ z, laplaceOp D w₁ β f z = laplaceOp D w₂ β f z := fun z ↦ by
      rw [laplaceOp_def, laplaceOp_def]
      exact congr_arg (f z - ·) (Finset.sum_congr rfl fun u _ ↦ by rw [hker z u])
    dsimp only; rw [directedGradient_eq, directedGradient_eq, hL y, hL x]

private lemma llyCurvature_sub_le [Nontrivial V] (hD : D.IsStronglyConnected)
    [IsDirectedMetric d] {w w' : V → V → ℝ} {δ : ℝ} (hδ : 0 < δ)
    (hw : ∀ u v, D.Adj u v → δ ≤ w u v) (hw' : ∀ u v, D.Adj u v → δ ≤ w' u v)
    (hβ : ∀ z, β z ∈ Set.Icc (0 : ℝ) 1) {M : ℝ} (hM : ∀ u v, D.Adj u v → |w u v - w' u v| ≤ M)
    {x y : V} (hxy : x ≠ y) :
    llyCurvature D w' β d x y - llyCurvature D w β d x y ≤
      (4 * directedDiam d / (δ * d x y)) * M := by
  have hd : 0 < d x y := IsDirectedMetric.pos_of_ne hxy
  have hwpos : ∀ a b, D.Adj a b → 0 < w a b := fun a b hab ↦ hδ.trans_le (hw a b hab)
  have hw'pos : ∀ a b, D.Adj a b → 0 < w' a b := fun a b hab ↦ hδ.trans_le (hw' a b hab)
  have hPw_nonneg : ∀ z u, 0 ≤ balancingProbKernel D w β z u :=
    fun z u ↦ balancingProbKernel_nonneg D (fun a b hab ↦ (hwpos a b hab).le) (hβ z) u
  have hPw_sum : ∀ z, ∑ u : V, balancingProbKernel D w β z u = 1 :=
    fun z ↦ sum_balancingProbKernel_eq_one D hD hwpos β z
  have hPw'_nonneg : ∀ z u, 0 ≤ balancingProbKernel D w' β z u :=
    fun z u ↦ balancingProbKernel_nonneg D (fun a b hab ↦ (hw'pos a b hab).le) (hβ z) u
  have hPw'_sum : ∀ z, ∑ u : V, balancingProbKernel D w' β z u = 1 :=
    fun z ↦ sum_balancingProbKernel_eq_one D hD hw'pos β z
  obtain ⟨f, ⟨⟨hf_lip, hf_grad⟩, hfx⟩, hf_eq⟩ :=
    exists_mem_gradOneLipBase_directedGradient_laplaceOp_eq_llyCurvature D w β d hxy
      hPw_nonneg hPw_sum
  have hbdd' :
      BddBelow ((fun g : V → ℝ ↦ directedGradient d (laplaceOp D w' β g) x y) ''
        gradOneLip d x y) := by
    refine ⟨-(2 * directedDiam d / d x y), ?_⟩
    rintro r ⟨g, hg, rfl⟩
    exact (abs_le.1 (abs_directedGradient_laplaceOp_le D w' β hPw'_nonneg hPw'_sum hg.1 hxy)).1
  have hk'_le :
      llyCurvature D w' β d x y ≤ directedGradient d (laplaceOp D w' β f) x y := by
    rw [llyCurvature_eq_sInf D w' β d hxy hPw'_nonneg hPw'_sum]
    exact csInf_le hbdd' ⟨f, ⟨hf_lip, hf_grad⟩, rfl⟩
  have hL_diff : ∀ z : V,
      |laplaceOp D w' β f z - laplaceOp D w β f z| ≤ directedDiam d * ((2 / δ) * M) := fun z ↦ by
    have hsub :
        laplaceOp D w' β f z - laplaceOp D w β f z =
          ∑ u : V, (balancingProbKernel D w β z u - balancingProbKernel D w' β z u) * f u := by
      simp only [laplaceOp_def, sub_mul, Finset.sum_sub_distrib]; ring
    rw [hsub]
    calc |∑ u : V, (balancingProbKernel D w β z u - balancingProbKernel D w' β z u) * f u|
        ≤ ∑ u : V, |(balancingProbKernel D w β z u - balancingProbKernel D w' β z u) * f u| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ u : V, |balancingProbKernel D w β z u - balancingProbKernel D w' β z u| *
            directedDiam d := by
          refine Finset.sum_le_sum fun u _ ↦ ?_
          rw [abs_mul]
          exact mul_le_mul_of_nonneg_left
            (abs_le_directedDiam_of_directedLipschitz_zero hf_lip hfx u) (abs_nonneg _)
      _ = directedDiam d *
            ∑ u : V, |balancingProbKernel D w β z u - balancingProbKernel D w' β z u| := by
          rw [← Finset.sum_mul, mul_comm]
      _ ≤ directedDiam d * ((2 / δ) * M) :=
          mul_le_mul_of_nonneg_left
            (sum_abs_balancingProbKernel_sub_le D hD hδ hw hw' (hβ z) hM)
            (directedDiam_nonneg d)
  have hgrad_diff :
      directedGradient d (laplaceOp D w' β f) x y - directedGradient d (laplaceOp D w β f) x y ≤
        (4 * directedDiam d / (δ * d x y)) * M := by
    have hsplit :
        directedGradient d (laplaceOp D w' β f) x y -
            directedGradient d (laplaceOp D w β f) x y =
          ((laplaceOp D w' β f y - laplaceOp D w β f y) -
            (laplaceOp D w' β f x - laplaceOp D w β f x)) / d x y := by
      simp only [directedGradient_def]; ring
    rw [hsplit]
    calc ((laplaceOp D w' β f y - laplaceOp D w β f y) -
          (laplaceOp D w' β f x - laplaceOp D w β f x)) / d x y
        ≤ |(laplaceOp D w' β f y - laplaceOp D w β f y) -
            (laplaceOp D w' β f x - laplaceOp D w β f x)| / d x y :=
          div_le_div_of_nonneg_right (le_abs_self _) hd.le
      _ ≤ (|laplaceOp D w' β f y - laplaceOp D w β f y| +
            |laplaceOp D w' β f x - laplaceOp D w β f x|) / d x y :=
          div_le_div_of_nonneg_right (abs_sub _ _) hd.le
      _ ≤ (directedDiam d * ((2 / δ) * M) + directedDiam d * ((2 / δ) * M)) / d x y :=
          div_le_div_of_nonneg_right (add_le_add (hL_diff y) (hL_diff x)) hd.le
      _ = (4 * directedDiam d / (δ * d x y)) * M := by ring
  linarith

/-- **Global Lipschitz continuity** of `w ↦ κ(x, y; w)` on `[δ, ∞)^E` (`δ > 0`). -/
theorem abs_llyCurvature_sub_le [Nontrivial V] (hD : D.IsStronglyConnected)
    [IsDirectedMetric d] {w w' : V → V → ℝ} {δ : ℝ} (hδ : 0 < δ)
    (hw : ∀ u v, D.Adj u v → δ ≤ w u v) (hw' : ∀ u v, D.Adj u v → δ ≤ w' u v)
    (hβ : ∀ z, β z ∈ Set.Icc (0 : ℝ) 1) {M : ℝ} (hM : ∀ u v, D.Adj u v → |w u v - w' u v| ≤ M)
    {x y : V} (hxy : x ≠ y) :
    |llyCurvature D w β d x y - llyCurvature D w' β d x y| ≤
      (4 * directedDiam d / (δ * d x y)) * M := by
  have h1 := llyCurvature_sub_le D β d hD hδ hw hw' hβ hM hxy
  have hM' : ∀ u v, D.Adj u v → |w' u v - w u v| ≤ M := fun u v hab ↦ by
    simpa only [abs_sub_comm] using hM u v hab
  have h2 := llyCurvature_sub_le D β d hD hδ hw' hw hβ hM' hxy
  rw [abs_sub_le_iff]
  exact ⟨h2, h1⟩

end DirectedCurvature

/-! ### 3. Unified Edge-Weight, Volume, Edge-Curvature, Average-Curvature, and LipBound API -/

section EdgeWeightsAndCurvature

/-- Directed edge of a digraph `D`, represented as an adjacent ordered vertex pair `(u, v)`
(canonically equivalent to `↥D.arcSet` via `digraphEdgeEquivArcSet`). -/
@[expose] def DigraphEdge {V : Type*} (D : Digraph V) : Type _ :=
  { p : V × V // D.Adj p.1 p.2 }

/-- Extensionality for `DigraphEdge D`. -/
@[ext]
theorem DigraphEdge.ext {V : Type*} {D : Digraph V} {e₁ e₂ : DigraphEdge D}
    (h₁ : e₁.1.1 = e₂.1.1) (h₂ : e₁.1.2 = e₂.1.2) : e₁ = e₂ := Subtype.ext (Prod.ext h₁ h₂)

instance instFintypeDigraphEdge {V : Type*} [Fintype V] (D : Digraph V) [DecidableRel D.Adj] :
    Fintype (DigraphEdge D) := inferInstanceAs (Fintype { p : V × V // D.Adj p.1 p.2 })

instance instDecidableEqDigraphEdge {V : Type*} [DecidableEq V] (D : Digraph V) :
    DecidableEq (DigraphEdge D) :=
  inferInstanceAs (DecidableEq { p : V × V // D.Adj p.1 p.2 })

/-- Canonical equivalence between `DigraphEdge D` and `↥D.arcSet`. -/
def digraphEdgeEquivArcSet {V : Type*} (D : Digraph V) : DigraphEdge D ≃ ↥D.arcSet where
  toFun e := ⟨e.1, e.2⟩
  invFun e := ⟨e.1, e.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- Cardinality of `DigraphEdge D` agrees with canonical `D.arcCount`. -/
@[simp]
theorem card_digraphEdge_eq_arcCount {V : Type*} [Fintype V] (D : Digraph V)
    [DecidableRel D.Adj] :
    Fintype.card (DigraphEdge D) = D.arcCount := by
  rw [D.arcCount_eq_card_filter]
  exact Fintype.card_subtype (fun p : V × V ↦ D.Adj p.1 p.2)

/-- On a loopless digraph, the endpoints of every directed edge are distinct. -/
theorem DigraphEdge.ne_of_isLoopless {V : Type*} {D : Digraph V} (hloop : D.IsLoopless)
    (e : DigraphEdge D) : e.1.1 ≠ e.1.2 := fun h ↦ hloop e.1.1 (h ▸ e.2)

/-- Every nontrivial strongly connected digraph has at least one directed edge. -/
theorem nonempty_digraphEdge_of_isStronglyConnected {V : Type*} [Nontrivial V]
    (D : Digraph V) (hD : D.IsStronglyConnected) : Nonempty (DigraphEdge D) := by
  obtain ⟨x⟩ := (inferInstance : Nonempty V)
  obtain ⟨y, hyx⟩ := exists_ne x
  obtain ⟨z, hxz, _⟩ := (Relation.ReflTransGen.cases_head (hD x y)).resolve_left hyx.symm
  exact ⟨⟨(x, z), hxz⟩⟩

/-- On a finite nontrivial strongly connected digraph, `Finset.univ : Finset (DigraphEdge D)` is
nonempty. -/
theorem univ_digraphEdge_nonempty {V : Type*} [Fintype V] [Nontrivial V]
    (D : Digraph V) [DecidableRel D.Adj] (hD : D.IsStronglyConnected) :
    (Finset.univ : Finset (DigraphEdge D)).Nonempty := by
  obtain ⟨e⟩ := nonempty_digraphEdge_of_isStronglyConnected D hD
  exact ⟨e, Finset.mem_univ e⟩

/-- Extend an edge-weight vector `w : DigraphEdge D → ℝ` to a vertex-pair weight matrix by
assigning `0` to non-adjacent pairs. -/
def edgeWeightMatrix {V : Type*} (D : Digraph V) [DecidableRel D.Adj]
    (w : DigraphEdge D → ℝ) (u v : V) : ℝ :=
  if h : D.Adj u v then w (⟨(u, v), h⟩ : DigraphEdge D) else 0

/-- Definitional unfolding of `edgeWeightMatrix`. -/
theorem edgeWeightMatrix_def {V : Type*} (D : Digraph V) [DecidableRel D.Adj]
    (w : DigraphEdge D → ℝ) (u v : V) :
    edgeWeightMatrix D w u v =
      if h : D.Adj u v then w (⟨(u, v), h⟩ : DigraphEdge D) else 0 := by rfl

/-- Evaluation of `edgeWeightMatrix` on an adjacent vertex pair. -/
@[simp]
theorem edgeWeightMatrix_adj {V : Type*} (D : Digraph V) [DecidableRel D.Adj]
    (w : DigraphEdge D → ℝ) {u v : V} (h : D.Adj u v) :
    edgeWeightMatrix D w u v = w (⟨(u, v), h⟩ : DigraphEdge D) := by
  rw [edgeWeightMatrix_def]; exact dite_eq_left h

/-- Evaluation of `edgeWeightMatrix` on a non-adjacent vertex pair. -/
@[simp]
theorem edgeWeightMatrix_not_adj {V : Type*} (D : Digraph V) [DecidableRel D.Adj]
    (w : DigraphEdge D → ℝ) {u v : V} (h : ¬ D.Adj u v) :
    edgeWeightMatrix D w u v = 0 := by
  rw [edgeWeightMatrix_def]; exact dite_eq_right h

/-- Scalar multiplication commutes with `edgeWeightMatrix`. -/
theorem edgeWeightMatrix_smul {V : Type*} (D : Digraph V) [DecidableRel D.Adj]
    (w : DigraphEdge D → ℝ) (c : ℝ) (u v : V) :
    edgeWeightMatrix D (fun e ↦ c * w e) u v = c * edgeWeightMatrix D w u v := by
  by_cases h : D.Adj u v <;> simp [h]

/-- Restrict a vertex-pair weight matrix `w : V → V → ℝ` to the directed edges of `D`. -/
def matrixEdgeWeight {V : Type*} (D : Digraph V) (w : V → V → ℝ) (e : DigraphEdge D) : ℝ :=
  w e.1.1 e.1.2

/-- Definitional unfolding of `matrixEdgeWeight`. -/
theorem matrixEdgeWeight_def {V : Type*} (D : Digraph V) (w : V → V → ℝ) (e : DigraphEdge D) :
    matrixEdgeWeight D w e = w e.1.1 e.1.2 := by rfl

/-- Evaluation of `matrixEdgeWeight` on a directed edge. -/
@[simp]
theorem matrixEdgeWeight_apply {V : Type*} (D : Digraph V) (w : V → V → ℝ) (e : DigraphEdge D) :
    matrixEdgeWeight D w e = w e.1.1 e.1.2 := by rfl

/-- Round-trip identity `matrixEdgeWeight D (edgeWeightMatrix D w) = w`. -/
@[simp]
theorem matrixEdgeWeight_edgeWeightMatrix {V : Type*} (D : Digraph V) [DecidableRel D.Adj]
    (w : DigraphEdge D → ℝ) :
    matrixEdgeWeight D (edgeWeightMatrix D w) = w := by
  ext e
  rw [matrixEdgeWeight_apply, edgeWeightMatrix_adj D w e.2]
  congr 1

/-- Agreement of `edgeWeightMatrix D (matrixEdgeWeight D w)` with `w` on adjacent pairs. -/
theorem edgeWeightMatrix_matrixEdgeWeight_of_adj {V : Type*} (D : Digraph V) [DecidableRel D.Adj]
    (w : V → V → ℝ) {u v : V} (h : D.Adj u v) :
    edgeWeightMatrix D (matrixEdgeWeight D w) u v = w u v := by
  rw [edgeWeightMatrix_adj D (matrixEdgeWeight D w) h]
  rfl

section VolumeAndBoundDefs

variable {V : Type*} [Fintype V] (D : Digraph V) [DecidableRel D.Adj]

/-- Total graph volume `vol(w) = ∑_{e ∈ E} w_e`. -/
def graphVolume (w : DigraphEdge D → ℝ) : ℝ := ∑ e : DigraphEdge D, w e

/-- Definitional unfolding of `graphVolume`. -/
theorem graphVolume_def (w : DigraphEdge D → ℝ) :
    graphVolume D w = ∑ e : DigraphEdge D, w e := by rfl

/-- Scaling homogeneity of `graphVolume` under `w ↦ c * w`. -/
theorem graphVolume_smul (c : ℝ) (w : DigraphEdge D → ℝ) :
    graphVolume D (fun e ↦ c * w e) = c * graphVolume D w := by
  rw [graphVolume_def, graphVolume_def, ← Finset.mul_sum]

/-- Positivity of `graphVolume` on a nontrivial strongly connected digraph with positive weights.
-/
theorem graphVolume_pos [Nontrivial V] (hD : D.IsStronglyConnected)
    {w : DigraphEdge D → ℝ} (hw : ∀ e, 0 < w e) : 0 < graphVolume D w := by
  rw [graphVolume_def]
  exact Finset.sum_pos (fun e _ ↦ hw e) (univ_digraphEdge_nonempty D hD)

/-- Uniform curvature bound `K = 2 * directedDiam d / min_{e ∈ E} d(e)` (taking `0` if `D` has no
edges). -/
noncomputable def curvatureLipBound (d : V → V → ℝ) : ℝ :=
  if h : (Finset.univ : Finset (DigraphEdge D)).Nonempty then
    2 * directedDiam d / Finset.univ.inf' h (fun e ↦ d e.1.1 e.1.2)
  else 0

/-- Definitional unfolding of `curvatureLipBound`. -/
theorem curvatureLipBound_def (d : V → V → ℝ) : curvatureLipBound D d =
    if h : (Finset.univ : Finset (DigraphEdge D)).Nonempty then
      2 * directedDiam d / Finset.univ.inf' h (fun e ↦ d e.1.1 e.1.2)
    else 0 := by rfl

/-- Unfolding of `curvatureLipBound` when the edge set is nonempty. -/
theorem curvatureLipBound_eq_of_nonempty (d : V → V → ℝ)
    (hne : (Finset.univ : Finset (DigraphEdge D)).Nonempty) : curvatureLipBound D d =
      2 * directedDiam d / Finset.univ.inf' hne (fun e ↦ d e.1.1 e.1.2) := by
  rw [curvatureLipBound_def]; exact dite_eq_left hne

/-- Nonnegativity of `curvatureLipBound` for any directed metric `d`. -/
theorem curvatureLipBound_nonneg (d : V → V → ℝ) [IsDirectedMetric d] :
    0 ≤ curvatureLipBound D d := by
  rw [curvatureLipBound_def]
  split_ifs with hne
  · refine div_nonneg (mul_nonneg zero_le_two (directedDiam_nonneg d)) ?_
    obtain ⟨e, _, hmin⟩ := Finset.exists_mem_eq_inf' hne (fun e : DigraphEdge D ↦ d e.1.1 e.1.2)
    rw [hmin]; exact IsDirectedMetric.nonneg d e.1.1 e.1.2
  · exact le_rfl

/-- Strict positivity of `curvatureLipBound` on a nontrivial strongly connected loopless digraph.
-/
theorem curvatureLipBound_pos [Nontrivial V] (hD : D.IsStronglyConnected) (hloop : D.IsLoopless)
    (d : V → V → ℝ) [IsDirectedMetric d] : 0 < curvatureLipBound D d := by
  have hne := univ_digraphEdge_nonempty D hD
  rw [curvatureLipBound_eq_of_nonempty D d hne]
  have hinf_pos : 0 < Finset.univ.inf' hne (fun e : DigraphEdge D ↦ d e.1.1 e.1.2) :=
    (Finset.lt_inf'_iff hne).2 fun e _ ↦
      IsDirectedMetric.pos_of_ne (DigraphEdge.ne_of_isLoopless hloop e)
  obtain ⟨e₀, _⟩ := hne
  have hdiam_pos : 0 < directedDiam d :=
    (IsDirectedMetric.pos_of_ne (DigraphEdge.ne_of_isLoopless hloop e₀)).trans_le
      (le_directedDiam d e₀.1.1 e₀.1.2)
  exact div_pos (mul_pos zero_lt_two hdiam_pos) hinf_pos

end VolumeAndBoundDefs

variable {V : Type*} [Fintype V] [DecidableEq V] (D : Digraph V) [DecidableRel D.Adj]

/-- Directed Lin–Lu–Yau curvature `κ_e(w)` on a directed edge `e` with edge weights `w`. -/
noncomputable def edgeCurvature (β : V → ℝ) (d : V → V → ℝ)
    (w : DigraphEdge D → ℝ) (e : DigraphEdge D) : ℝ :=
  llyCurvature D (edgeWeightMatrix D w) β d e.1.1 e.1.2

/-- Definitional unfolding of `edgeCurvature`. -/
theorem edgeCurvature_def (β : V → ℝ) (d : V → V → ℝ)
    (w : DigraphEdge D → ℝ) (e : DigraphEdge D) :
    edgeCurvature D β d w e = llyCurvature D (edgeWeightMatrix D w) β d e.1.1 e.1.2 := by rfl

/-- Compatibility between `edgeCurvature D β d (matrixEdgeWeight D w)` and `llyCurvature D w`. -/
theorem edgeCurvature_matrixEdgeWeight [Nontrivial V] (hD : D.IsStronglyConnected)
    (hloop : D.IsLoopless) {w : V → V → ℝ} (hw : ∀ u v, D.Adj u v → 0 < w u v)
    {β : V → ℝ} (hβ : ∀ z, β z ∈ Set.Icc (0 : ℝ) 1) (d : V → V → ℝ) [IsDirectedMetric d]
    (e : DigraphEdge D) :
    edgeCurvature D β d (matrixEdgeWeight D w) e = llyCurvature D w β d e.1.1 e.1.2 := by
  have hne : e.1.1 ≠ e.1.2 := DigraphEdge.ne_of_isLoopless hloop e
  have hw' : ∀ u v, D.Adj u v → 0 < edgeWeightMatrix D (matrixEdgeWeight D w) u v :=
    fun u v h ↦ by rw [edgeWeightMatrix_matrixEdgeWeight_of_adj D w h]; exact hw u v h
  rw [edgeCurvature_def]
  exact llyCurvature_eq_of_eq_on_adj D β d
    (fun u v h ↦ edgeWeightMatrix_matrixEdgeWeight_of_adj D w h)
    (fun z ↦ balancingProbKernel_nonneg D (fun u v h ↦ (hw' u v h).le) (hβ z))
    (fun z ↦ sum_balancingProbKernel_eq_one D hD hw' β z) hne

/-- Weighted average curvature `∑_{h ∈ E} κ_h(w) w_h`. -/
noncomputable def avgCurvature (β : V → ℝ) (d : V → V → ℝ) (w : DigraphEdge D → ℝ) : ℝ :=
  ∑ h : DigraphEdge D, edgeCurvature D β d w h * w h

/-- Definitional unfolding of `avgCurvature`. -/
theorem avgCurvature_def (β : V → ℝ) (d : V → V → ℝ) (w : DigraphEdge D → ℝ) :
    avgCurvature D β d w = ∑ h : DigraphEdge D, edgeCurvature D β d w h * w h := by rfl

/-- Volume-normalized average curvature `κ̄_σ(w) = (1 / σ) ∑_{h ∈ E} κ_h(w) w_h`. -/
noncomputable def sigmaAvgCurvature (β : V → ℝ) (d : V → V → ℝ) (σ : ℝ)
    (w : DigraphEdge D → ℝ) : ℝ := (1 / σ) * avgCurvature D β d w

/-- Definitional unfolding of `sigmaAvgCurvature`. -/
theorem sigmaAvgCurvature_def (β : V → ℝ) (d : V → V → ℝ) (σ : ℝ) (w : DigraphEdge D → ℝ) :
    sigmaAvgCurvature D β d σ w = (1 / σ) * avgCurvature D β d w := by rfl

/-- At `σ = 1`, `sigmaAvgCurvature` coincides with `avgCurvature`. -/
@[simp]
theorem sigmaAvgCurvature_one (β : V → ℝ) (d : V → V → ℝ) (w : DigraphEdge D → ℝ) :
    sigmaAvgCurvature D β d 1 w = avgCurvature D β d w := by
  rw [sigmaAvgCurvature_def, div_one, one_mul]

/-- Nonzero scaling invariance of `edgeCurvature` under `w ↦ c * w` (`c ≠ 0`). -/
theorem edgeCurvature_smul (β : V → ℝ) (d : V → V → ℝ) (w : DigraphEdge D → ℝ)
    {c : ℝ} (hc : c ≠ 0) (e : DigraphEdge D) :
    edgeCurvature D β d (fun h ↦ c * w h) e = edgeCurvature D β d w e := by
  rw [edgeCurvature_def, edgeCurvature_def,
    show edgeWeightMatrix D (fun h ↦ c * w h) = fun u v ↦ c * edgeWeightMatrix D w u v from
      funext fun u ↦ funext fun v ↦ edgeWeightMatrix_smul D w c u v,
    llyCurvature_smul D (edgeWeightMatrix D w) β d hc e.1.1 e.1.2]

/-- Scaling homogeneity of `avgCurvature` under `w ↦ c * w` (`c ≠ 0`). -/
theorem avgCurvature_smul (β : V → ℝ) (d : V → V → ℝ) (w : DigraphEdge D → ℝ)
    {c : ℝ} (hc : c ≠ 0) :
    avgCurvature D β d (fun h ↦ c * w h) = c * avgCurvature D β d w := by
  rw [avgCurvature_def, avgCurvature_def, Finset.mul_sum]
  exact Finset.sum_congr rfl fun h _ ↦ by rw [edgeCurvature_smul D β d w hc h]; ring

/-- Uniform bound `|edgeCurvature D β d w e| ≤ 2 * directedDiam d / d e.1.1 e.1.2` for positive
edge weights on a strongly connected loopless digraph. -/
theorem abs_edgeCurvature_le (hD : D.IsStronglyConnected) (hloop : D.IsLoopless)
    (β : V → ℝ) (hβ : ∀ z, β z ∈ Set.Icc (0 : ℝ) 1) (d : V → V → ℝ) [IsDirectedMetric d]
    {w : DigraphEdge D → ℝ} (hw : ∀ h, 0 < w h) (e : DigraphEdge D) :
    |edgeCurvature D β d w e| ≤ 2 * directedDiam d / d e.1.1 e.1.2 := by
  have hne : e.1.1 ≠ e.1.2 := DigraphEdge.ne_of_isLoopless hloop e
  have hnt : Nontrivial V := ⟨⟨e.1.1, e.1.2, hne⟩⟩
  have hw_mat : ∀ u v, D.Adj u v → 0 < edgeWeightMatrix D w u v := fun u v huv ↦ by
    rw [edgeWeightMatrix_adj D w huv]; exact hw ⟨(u, v), huv⟩
  rw [edgeCurvature_def]
  exact abs_llyCurvature_le D (edgeWeightMatrix D w) β d hne
    (fun z u ↦ balancingProbKernel_nonneg D (fun a b hab ↦ (hw_mat a b hab).le) (hβ z) u)
    (fun z ↦ sum_balancingProbKernel_eq_one D hD hw_mat β z)

/-- Uniform bound `|edgeCurvature D β d w e| ≤ curvatureLipBound D d` across all directed edges. -/
theorem abs_edgeCurvature_le_curvatureLipBound (hD : D.IsStronglyConnected)
    (hloop : D.IsLoopless) (β : V → ℝ) (hβ : ∀ z, β z ∈ Set.Icc (0 : ℝ) 1)
    (d : V → V → ℝ) [IsDirectedMetric d]
    {w : DigraphEdge D → ℝ} (hw : ∀ h, 0 < w h) (e : DigraphEdge D) :
    |edgeCurvature D β d w e| ≤ curvatureLipBound D d := by
  have hne : e.1.1 ≠ e.1.2 := DigraphEdge.ne_of_isLoopless hloop e
  have hnt : Nontrivial V := ⟨⟨e.1.1, e.1.2, hne⟩⟩
  have huniv := univ_digraphEdge_nonempty D hD
  have hinf_pos : 0 < Finset.univ.inf' huniv (fun a : DigraphEdge D ↦ d a.1.1 a.1.2) :=
    (Finset.lt_inf'_iff huniv).2 fun a _ ↦
      IsDirectedMetric.pos_of_ne (DigraphEdge.ne_of_isLoopless hloop a)
  have hmin_le : Finset.univ.inf' huniv (fun a : DigraphEdge D ↦ d a.1.1 a.1.2) ≤ d e.1.1 e.1.2 :=
    Finset.inf'_le (fun a : DigraphEdge D ↦ d a.1.1 a.1.2) (Finset.mem_univ e)
  refine (abs_edgeCurvature_le D hD hloop β hβ d hw e).trans ?_
  rw [curvatureLipBound_eq_of_nonempty D d huniv]
  exact div_le_div_of_nonneg_left (mul_nonneg zero_le_two (directedDiam_nonneg d)) hinf_pos hmin_le

/-- Global Lipschitz continuity of `w ↦ edgeCurvature D β d w e` on `[δ, ∞)^E` (`δ > 0`) with
respect to an entrywise difference bound `|w h - w' h| ≤ M`. -/
theorem abs_edgeCurvature_sub_le (hD : D.IsStronglyConnected) (hloop : D.IsLoopless)
    (β : V → ℝ) (hβ : ∀ z, β z ∈ Set.Icc (0 : ℝ) 1) (d : V → V → ℝ) [IsDirectedMetric d]
    {w w' : DigraphEdge D → ℝ} {δ : ℝ} (hδ : 0 < δ)
    (hw : ∀ h, δ ≤ w h) (hw' : ∀ h, δ ≤ w' h)
    {M : ℝ} (hM : ∀ h, |w h - w' h| ≤ M) (e : DigraphEdge D) :
    |edgeCurvature D β d w e - edgeCurvature D β d w' e| ≤
      (4 * directedDiam d / (δ * d e.1.1 e.1.2)) * M := by
  have hne : e.1.1 ≠ e.1.2 := DigraphEdge.ne_of_isLoopless hloop e
  have hnt : Nontrivial V := ⟨⟨e.1.1, e.1.2, hne⟩⟩
  rw [edgeCurvature_def, edgeCurvature_def]
  refine abs_llyCurvature_sub_le D β d hD hδ
    (fun u v huv ↦ by rw [edgeWeightMatrix_adj D w huv]; exact hw ⟨(u, v), huv⟩)
    (fun u v huv ↦ by rw [edgeWeightMatrix_adj D w' huv]; exact hw' ⟨(u, v), huv⟩) hβ
    (fun u v huv ↦ by
      rw [edgeWeightMatrix_adj D w huv, edgeWeightMatrix_adj D w' huv]; exact hM ⟨(u, v), huv⟩)
    hne

/-- Supremum-norm version of `abs_edgeCurvature_sub_le` on `[δ, ∞)^E` (`δ > 0`). -/
theorem abs_edgeCurvature_sub_le_norm (hD : D.IsStronglyConnected) (hloop : D.IsLoopless)
    (β : V → ℝ) (hβ : ∀ z, β z ∈ Set.Icc (0 : ℝ) 1) (d : V → V → ℝ) [IsDirectedMetric d]
    {w w' : DigraphEdge D → ℝ} {δ : ℝ} (hδ : 0 < δ)
    (hw : ∀ h, δ ≤ w h) (hw' : ∀ h, δ ≤ w' h) (e : DigraphEdge D) :
    |edgeCurvature D β d w e - edgeCurvature D β d w' e| ≤
      (4 * directedDiam d / (δ * d e.1.1 e.1.2)) * ‖w - w'‖ :=
  abs_edgeCurvature_sub_le D hD hloop β hβ d hδ hw hw'
    (fun h ↦ Real.norm_eq_abs (w h - w' h) ▸ norm_le_pi_norm (w - w') h) e

end EdgeWeightsAndCurvature

end Papers.arxiv_2509_19989
