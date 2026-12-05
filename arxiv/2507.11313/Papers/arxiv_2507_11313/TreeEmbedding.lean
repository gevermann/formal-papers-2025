module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Elodie Maignant, Tim Conrad, Christoph von
   Tycowicz, "Tree inference with varifold distances", arXiv:2507.11313 (v1),
   https://arxiv.org/abs/2507.11313. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2507_11313.OrientedVarifold
public import Papers.arxiv_2507_11313.RootedTreeMetric
import Mathlib.Topology.Order.Basic

/-!
# Embedded Rooted Trees, Assumptions 1–3, and the Joint Scale Regime

This module formalizes embedded rooted trees in Euclidean space $\mathbb{R}^n$ as described in
Section 2 of Maignant, Conrad, and von Tycowicz (*Tree inference with varifold distances*,
arXiv:2507.11313v1), together with Assumptions 1, 2, and 3 and the joint small-scale filter
$\sigma_x, \sigma_t \to 0$ with
$k_1 \sigma_x \le \sigma_t \le k_2 \sigma_x$ from Section 4.

## Main declarations

* `Papers.arxiv_2507_11313.EmbeddedRootedTree`: A rooted tree $T = (V, E, r)$ embedded into
  $\mathbb{R}^n$ via an injective node position map $i \mapsto x_i$ and compatible smooth regular
  root-to-node curves $i \mapsto [x_r, x_i]$ whose edge traces intersect according to the tree
  topology.
* `Papers.arxiv_2507_11313.EmbeddedRootedTree.edgeCurve`: The smooth regular curve segment
  $[x_i, x_j]$ obtained by restricting $[x_r, x_j]$ to $[\min(b_i, b_j), b_j]$.
* `Papers.arxiv_2507_11313.EmbeddedRootedTree.twoEdgeCurve`: The smooth regular curve segment
  $[x_i, x_k]$ for a sequential triple $i < j < k$.
* `Papers.arxiv_2507_11313.EmbeddedRootedTree.SatisfiesAssumption1`,
  `Papers.arxiv_2507_11313.EmbeddedRootedTree.SatisfiesAssumption2`,
  `Papers.arxiv_2507_11313.EmbeddedRootedTree.SatisfiesAssumption3`: Assumptions 1, 2, and 3.
* `Papers.arxiv_2507_11313.varifoldScaleSet`, `Papers.arxiv_2507_11313.varifoldScaleFilter`:
  The joint scale regime $\sigma_x > 0$, $k_1 \sigma_x \le \sigma_t \le k_2 \sigma_x$ as
  $(\sigma_x, \sigma_t) \to (0, 0)$.

## Source correspondence

* Section 2 (`GSI25-136.tex`, lines 73–137): embedded rooted tree,
  topological intersection condition, and Assumptions 1–3.
* Section 4 (`GSI25-136.tex`, lines 177–185): joint scale regime
  $\sigma_x \asymp \sigma_t$.
-/

open Set Filter MeasureTheory intervalIntegral SimpleGraph
open scoped Topology

public section

namespace Papers.arxiv_2507_11313

/-! ### 1. Embedded Rooted Trees in Euclidean Space -/

/-- A rooted tree $T = (V, E, r)$ embedded into $\mathbb{R}^n$ via an injective node position map
$i \mapsto x_i$ and smooth regular root-to-node curves $i \mapsto [x_r, x_i]$ parameterized on
$[0, b_i]$, such that whenever $i < j$ ($i$ is the parent of $j$), $[x_r, x_j]$ extends $[x_r, x_i]$
with $b_i < b_j$ and the traces of any two distinct edges intersect only at the image of their
common vertices. -/
structure EmbeddedRootedTree (V : Type*) (n : ℕ) where
  /-- Underlying simple graph $T$. -/
  T : SimpleGraph V
  /-- The graph $T$ is a tree. -/
  isTree : T.IsTree
  /-- Distinguished root vertex $r \in V$. -/
  r : V
  /-- Euclidean position $x_i \in \mathbb{R}^n$ of each node $i \in V$. -/
  nodePos : V → EuclideanSpace ℝ (Fin n)
  /-- The node embedding $i \mapsto x_i$ is injective. -/
  nodePos_injective : Function.Injective nodePos
  /-- Smooth regular oriented curve $[x_r, x_i]$ representing the path from $r$ to $i$. -/
  rootCurve : V → SmoothRegularCurve n
  /-- Every root-to-node curve is parameterized starting at $a_i = 0$. -/
  rootCurve_a : ∀ i, (rootCurve i).a = 0
  /-- The root curve $[x_r, x_r]$ has upper parameter $b_r = 0$. -/
  rootCurve_root_b : (rootCurve r).b = 0
  /-- Every root-to-node curve starts at $x_r$. -/
  rootCurve_startPt : ∀ i, (rootCurve i).startPt = nodePos r
  /-- The root-to-node curve for node $i$ ends at $x_i$. -/
  rootCurve_endPt : ∀ i, (rootCurve i).endPt = nodePos i
  /-- Along a parent-child edge $i < j$, the parameter interval strictly grows ($b_i < b_j$). -/
  rootCurve_b_lt_of_isParent :
    ∀ ⦃i j : V⦄, IsParent isTree r i j → (rootCurve i).b < (rootCurve j).b
  /-- Along a parent-child edge $i < j$, $[x_r, x_j]$ agrees with $[x_r, x_i]$ on $[0, b_i]$. -/
  rootCurve_toFun_eq_of_isParent :
    ∀ ⦃i j : V⦄, IsParent isTree r i j →
      ∀ s ∈ Set.Icc 0 (rootCurve i).b, (rootCurve j).toFun s = (rootCurve i).toFun s
  /-- Along a parent-child edge $i < j$, the derivative of $[x_r, x_j]$ agrees with that of
  $[x_r, x_i]$ on $[0, b_i]$. -/
  rootCurve_deriv_eq_of_isParent :
    ∀ ⦃i j : V⦄, IsParent isTree r i j →
      ∀ s ∈ Set.Icc 0 (rootCurve i).b,
        deriv (rootCurve j).toFun s = deriv (rootCurve i).toFun s
  /-- Topological intersection condition: the traces of any two distinct parent-child edges
  intersect exactly at the image under `nodePos` of their shared endpoints. -/
  edgeTrace_inter_eq :
    ∀ ⦃a₁ b₁ a₂ b₂ : V⦄, IsParent isTree r a₁ b₁ → IsParent isTree r a₂ b₂ →
      (a₁, b₁) ≠ (a₂, b₂) →
      ((rootCurve b₁).toFun '' Set.Icc (rootCurve a₁).b (rootCurve b₁).b) ∩
        ((rootCurve b₂).toFun '' Set.Icc (rootCurve a₂).b (rootCurve b₂).b) =
      nodePos '' ({a₁, b₁} ∩ {a₂, b₂})

namespace EmbeddedRootedTree

variable {V : Type*} {n : ℕ} (E : EmbeddedRootedTree V n)

theorem rootCurve_b_nonneg (i : V) : 0 ≤ (E.rootCurve i).b := by
  have h := (E.rootCurve i).hab; rwa [E.rootCurve_a i] at h

theorem rootCurve_b_mem_Icc_self (i : V) : (E.rootCurve i).b ∈ Set.Icc 0 (E.rootCurve i).b :=
  ⟨E.rootCurve_b_nonneg i, le_rfl⟩

theorem rootCurve_toFun_b (i : V) : (E.rootCurve i).toFun (E.rootCurve i).b = E.nodePos i := by
  rw [← SmoothRegularCurve.endPt_def, E.rootCurve_endPt i]

theorem rootCurve_toFun_parent_b {i j : V} (h : IsParent E.isTree E.r i j) :
    (E.rootCurve j).toFun (E.rootCurve i).b = E.nodePos i := by
  rw [E.rootCurve_toFun_eq_of_isParent h _ (E.rootCurve_b_mem_Icc_self i), E.rootCurve_toFun_b i]

/-- The smooth regular curve $[x_i, x_j]$ representing a directed segment from $i$ to $j$, obtained
by restricting `E.rootCurve j` to $[\min(b_i, b_j), b_j]$. -/
def edgeCurve (i j : V) : SmoothRegularCurve n :=
  (E.rootCurve j).restrict (min (E.rootCurve i).b (E.rootCurve j).b) (E.rootCurve j).b
    (by rw [E.rootCurve_a j]; exact le_min (E.rootCurve_b_nonneg i) (E.rootCurve_b_nonneg j))
    (min_le_right _ _) le_rfl

/-- The smooth regular curve $[x_i, x_k]$ representing a two-edge sequential path $i < j < k$,
obtained by restricting `E.rootCurve k` to $[\min(b_i, b_k), b_k]$. -/
def twoEdgeCurve (i _j k : V) : SmoothRegularCurve n := E.edgeCurve i k

@[simp]
theorem edgeCurve_toFun (i j : V) : (E.edgeCurve i j).toFun = (E.rootCurve j).toFun := by
  simp [edgeCurve]

@[simp]
theorem edgeCurve_b (i j : V) : (E.edgeCurve i j).b = (E.rootCurve j).b := by
  simp [edgeCurve]

@[simp]
theorem edgeCurve_speed (i j : V) : (E.edgeCurve i j).speed = (E.rootCurve j).speed := by
  simp [edgeCurve]

@[simp]
theorem edgeCurve_unitTangentAtParam (i j : V) :
    (E.edgeCurve i j).unitTangentAtParam = (E.rootCurve j).unitTangentAtParam := by
  simp [edgeCurve]

@[simp]
theorem edgeCurve_endPt (i j : V) : (E.edgeCurve i j).endPt = E.nodePos j := by
  rw [edgeCurve, SmoothRegularCurve.restrict_endPt, E.rootCurve_toFun_b]

theorem edgeCurve_a_of_le {i j : V} (h : (E.rootCurve i).b ≤ (E.rootCurve j).b) :
    (E.edgeCurve i j).a = (E.rootCurve i).b := by
  rw [edgeCurve, SmoothRegularCurve.restrict_a, min_eq_left h]

theorem edgeCurve_a {i j : V} (h : IsParent E.isTree E.r i j) :
    (E.edgeCurve i j).a = (E.rootCurve i).b :=
  E.edgeCurve_a_of_le (E.rootCurve_b_lt_of_isParent h).le

theorem edgeCurve_a_lt_b {i j : V} (h : IsParent E.isTree E.r i j) :
    (E.edgeCurve i j).a < (E.edgeCurve i j).b := by
  rw [E.edgeCurve_a h, E.edgeCurve_b]; exact E.rootCurve_b_lt_of_isParent h

theorem edgeCurve_arcLength_pos {i j : V} (h : IsParent E.isTree E.r i j) :
    0 < (E.edgeCurve i j).arcLength :=
  (E.edgeCurve i j).arcLength_pos (E.edgeCurve_a_lt_b h)

theorem edgeCurve_startPt {i j : V} (h : IsParent E.isTree E.r i j) :
    (E.edgeCurve i j).startPt = E.nodePos i := by
  rw [SmoothRegularCurve.startPt_def, E.edgeCurve_a h, E.edgeCurve_toFun,
    E.rootCurve_toFun_parent_b h]

theorem edgeCurve_imageSet {i j : V} (h : IsParent E.isTree E.r i j) :
    (E.edgeCurve i j).imageSet =
      (E.rootCurve j).toFun '' Set.Icc (E.rootCurve i).b (E.rootCurve j).b := by
  rw [SmoothRegularCurve.imageSet_def, E.edgeCurve_a h, E.edgeCurve_b, E.edgeCurve_toFun]

theorem nodePos_left_mem_edgeCurve_imageSet {i j : V} (h : IsParent E.isTree E.r i j) :
    E.nodePos i ∈ (E.edgeCurve i j).imageSet := by
  rw [← E.edgeCurve_startPt h]; exact (E.edgeCurve i j).startPt_mem_imageSet

theorem nodePos_right_mem_edgeCurve_imageSet (i j : V) :
    E.nodePos j ∈ (E.edgeCurve i j).imageSet := by
  rw [← E.edgeCurve_endPt i j]; exact (E.edgeCurve i j).endPt_mem_imageSet

theorem edgeCurve_imageSet_inter_eq {a₁ b₁ a₂ b₂ : V}
    (h₁ : IsParent E.isTree E.r a₁ b₁) (h₂ : IsParent E.isTree E.r a₂ b₂)
    (hne : (a₁, b₁) ≠ (a₂, b₂)) :
    (E.edgeCurve a₁ b₁).imageSet ∩ (E.edgeCurve a₂ b₂).imageSet =
      E.nodePos '' ({a₁, b₁} ∩ {a₂, b₂}) := by
  rw [E.edgeCurve_imageSet h₁, E.edgeCurve_imageSet h₂]; exact E.edgeTrace_inter_eq h₁ h₂ hne

/-- At the parent node $x_i$, the initial unit oriented tangent vector of the edge curve
$[x_i, x_j]$ coincides with the terminal unit oriented tangent vector of $[x_r, x_i]$. -/
theorem edgeCurve_unitTangent_startPt {i j : V} (h : IsParent E.isTree E.r i j) :
    (E.edgeCurve i j).unitTangent (E.nodePos i) = (E.rootCurve i).unitTangent (E.nodePos i) := by
  have h1 : (E.edgeCurve i j).unitTangent (E.nodePos i) =
      (E.rootCurve j).unitTangentAtParam (E.rootCurve i).b := by
    rw [← E.edgeCurve_startPt h, SmoothRegularCurve.unitTangent_def,
      SmoothRegularCurve.paramOfPt_startPt, E.edgeCurve_a h, E.edgeCurve_unitTangentAtParam]
  have h2 : (E.rootCurve i).unitTangent (E.nodePos i) =
      (E.rootCurve i).unitTangentAtParam (E.rootCurve i).b := by
    rw [← E.rootCurve_endPt i, SmoothRegularCurve.unitTangent_def,
      SmoothRegularCurve.paramOfPt_endPt]
  rw [h1, h2]
  exact SmoothRegularCurve.unitTangentAtParam_congr
    (E.rootCurve_deriv_eq_of_isParent h _ (E.rootCurve_b_mem_Icc_self i))

/-- For a branching triple $i < j$, $i < k$, the two branching edge curves $[x_i, x_j]$ and
$[x_i, x_k]$ share the same initial unit tangent vector $\vec{t}(x_i)$ at $x_i$. -/
theorem edgeCurve_unitTangent_branching_eq {i j k : V} (h : IsBranchingTriple E.isTree E.r i j k) :
    (E.edgeCurve i j).unitTangent (E.nodePos i) = (E.edgeCurve i k).unitTangent (E.nodePos i) := by
  obtain ⟨hij, hik, _⟩ := (isBranchingTriple_iff E.isTree E.r i j k).mp h
  rw [E.edgeCurve_unitTangent_startPt hij, E.edgeCurve_unitTangent_startPt hik]

theorem twoEdgeCurve_a {i j k : V} (h : IsSequentialTriple E.isTree E.r i j k) :
    (E.twoEdgeCurve i j k).a = (E.rootCurve i).b := by
  obtain ⟨hij, hjk⟩ := (isSequentialTriple_iff E.isTree E.r i j k).mp h
  exact E.edgeCurve_a_of_le
    ((E.rootCurve_b_lt_of_isParent hij).trans (E.rootCurve_b_lt_of_isParent hjk)).le

@[simp]
theorem twoEdgeCurve_b (i j k : V) : (E.twoEdgeCurve i j k).b = (E.rootCurve k).b := by
  simp [twoEdgeCurve]

@[simp]
theorem twoEdgeCurve_toFun (i j k : V) :
    (E.twoEdgeCurve i j k).toFun = (E.rootCurve k).toFun := by
  simp [twoEdgeCurve]

@[simp]
theorem twoEdgeCurve_speed (i j k : V) :
    (E.twoEdgeCurve i j k).speed = (E.rootCurve k).speed := by
  simp [twoEdgeCurve]

/-- Along a sequential two-edge path $i < j < k$, for any $x \in [x_i, x_j]$ and
$y \in [x_j, x_k]$, the sub-arc length $\ell([x, y])$ on $[x_i, x_k]$ decomposes additively as
$\ell([x, x_j]) + \ell([x_j, y])$. -/
theorem twoEdgeCurve_subArcLength_eq_add {i j k : V} (h : IsSequentialTriple E.isTree E.r i j k)
    {x y : EuclideanSpace ℝ (Fin n)}
    (hx : x ∈ (E.edgeCurve i j).imageSet) (hy : y ∈ (E.edgeCurve j k).imageSet) :
    (E.twoEdgeCurve i j k).subArcLength x y =
      (E.edgeCurve i j).subArcLength x (E.nodePos j) +
        (E.edgeCurve j k).subArcLength (E.nodePos j) y := by
  obtain ⟨hij, hjk⟩ := (isSequentialTriple_iff E.isTree E.r i j k).mp h
  have hij_lt : (E.rootCurve i).b < (E.rootCurve j).b := E.rootCurve_b_lt_of_isParent hij
  have hjk_lt : (E.rootCurve j).b < (E.rootCurve k).b := E.rootCurve_b_lt_of_isParent hjk
  rw [E.edgeCurve_imageSet hij] at hx; rw [E.edgeCurve_imageSet hjk] at hy
  rcases hx with ⟨s₁, hs₁, rfl⟩; rcases hy with ⟨s₃, hs₃, rfl⟩
  let s₂ := (E.rootCurve j).b
  have hs₁_0j : s₁ ∈ Set.Icc 0 (E.rootCurve j).b :=
    ⟨(E.rootCurve_b_nonneg i).trans hs₁.1, hs₁.2⟩
  have hs₁_ik : s₁ ∈ Set.Icc (E.twoEdgeCurve i j k).a (E.twoEdgeCurve i j k).b := by
    rw [E.twoEdgeCurve_a h, E.twoEdgeCurve_b]; exact ⟨hs₁.1, hs₁.2.trans hjk_lt.le⟩
  have hs₂_ik : s₂ ∈ Set.Icc (E.twoEdgeCurve i j k).a (E.twoEdgeCurve i j k).b := by
    rw [E.twoEdgeCurve_a h, E.twoEdgeCurve_b]; exact ⟨hij_lt.le, hjk_lt.le⟩
  have hs₃_ik : s₃ ∈ Set.Icc (E.twoEdgeCurve i j k).a (E.twoEdgeCurve i j k).b := by
    rw [E.twoEdgeCurve_a h, E.twoEdgeCurve_b]; exact ⟨hij_lt.le.trans hs₃.1, hs₃.2⟩
  have hs₁_ij : s₁ ∈ Set.Icc (E.edgeCurve i j).a (E.edgeCurve i j).b := by
    rwa [E.edgeCurve_a hij, E.edgeCurve_b]
  have hs₂_ij : s₂ ∈ Set.Icc (E.edgeCurve i j).a (E.edgeCurve i j).b := by
    rw [E.edgeCurve_a hij, E.edgeCurve_b]; exact ⟨hij_lt.le, le_rfl⟩
  have hs₂_jk : s₂ ∈ Set.Icc (E.edgeCurve j k).a (E.edgeCurve j k).b := by
    rw [E.edgeCurve_a hjk, E.edgeCurve_b]; exact ⟨le_rfl, hjk_lt.le⟩
  have hs₃_jk : s₃ ∈ Set.Icc (E.edgeCurve j k).a (E.edgeCurve j k).b := by
    rwa [E.edgeCurve_a hjk, E.edgeCurve_b]
  have hfun_s₁ : (E.rootCurve j).toFun s₁ = (E.twoEdgeCurve i j k).toFun s₁ := by
    rw [E.twoEdgeCurve_toFun, E.rootCurve_toFun_eq_of_isParent hjk s₁ hs₁_0j]
  have hfun_s₃ : (E.rootCurve k).toFun s₃ = (E.twoEdgeCurve i j k).toFun s₃ := by
    rw [E.twoEdgeCurve_toFun]
  have hfun_s₁_ij : (E.rootCurve j).toFun s₁ = (E.edgeCurve i j).toFun s₁ := by
    rw [E.edgeCurve_toFun]
  have hfun_s₃_jk : (E.rootCurve k).toFun s₃ = (E.edgeCurve j k).toFun s₃ := by
    rw [E.edgeCurve_toFun]
  have hfun_s₂_ij : E.nodePos j = (E.edgeCurve i j).toFun s₂ := by
    rw [E.edgeCurve_toFun, E.rootCurve_toFun_b]
  have hfun_s₂_jk : E.nodePos j = (E.edgeCurve j k).toFun s₂ := by
    rw [E.edgeCurve_toFun, E.rootCurve_toFun_parent_b hjk]
  have hfun_s₂_ik : E.nodePos j = (E.twoEdgeCurve i j k).toFun s₂ := by
    rw [E.twoEdgeCurve_toFun, E.rootCurve_toFun_parent_b hjk]
  have h_add :=
    (E.twoEdgeCurve i j k).subArcLength_add_adjacent hs₁_ik hs₂_ik hs₃_ik hs₁.2 hs₃.1
  rw [← hfun_s₁, ← hfun_s₃, ← hfun_s₂_ik] at h_add; rw [h_add]
  congr 1
  · have h_lhs : (E.twoEdgeCurve i j k).subArcLength ((E.rootCurve j).toFun s₁) (E.nodePos j) =
        ∫ u in s₁..s₂, (E.twoEdgeCurve i j k).speed u := by
      rw [hfun_s₁, hfun_s₂_ik, (E.twoEdgeCurve i j k).subArcLength_toFun_of_le hs₁_ik hs₂_ik hs₁.2]
    have h_rhs : (E.edgeCurve i j).subArcLength ((E.rootCurve j).toFun s₁) (E.nodePos j) =
        ∫ u in s₁..s₂, (E.edgeCurve i j).speed u := by
      rw [hfun_s₁_ij, hfun_s₂_ij, (E.edgeCurve i j).subArcLength_toFun_of_le hs₁_ij hs₂_ij hs₁.2]
    rw [h_lhs, h_rhs]
    refine intervalIntegral.integral_congr fun u hu ↦ ?_
    rw [Set.uIcc_of_le hs₁.2] at hu; rw [E.twoEdgeCurve_speed, E.edgeCurve_speed]
    exact SmoothRegularCurve.speed_congr
      (E.rootCurve_deriv_eq_of_isParent hjk u
        ⟨(E.rootCurve_b_nonneg i).trans (hs₁.1.trans hu.1), hu.2⟩)
  · have h_lhs : (E.twoEdgeCurve i j k).subArcLength (E.nodePos j) ((E.rootCurve k).toFun s₃) =
        ∫ u in s₂..s₃, (E.twoEdgeCurve i j k).speed u := by
      rw [hfun_s₂_ik, hfun_s₃, (E.twoEdgeCurve i j k).subArcLength_toFun_of_le hs₂_ik hs₃_ik hs₃.1]
    have h_rhs : (E.edgeCurve j k).subArcLength (E.nodePos j) ((E.rootCurve k).toFun s₃) =
        ∫ u in s₂..s₃, (E.edgeCurve j k).speed u := by
      rw [hfun_s₂_jk, hfun_s₃_jk, (E.edgeCurve j k).subArcLength_toFun_of_le hs₂_jk hs₃_jk hs₃.1]
    rw [h_lhs, h_rhs, E.twoEdgeCurve_speed, E.edgeCurve_speed]

/-! ### 2. Geometric and Tangent-Deviation Assumptions (Assumptions 1, 2, and 3) -/

/-- **Assumption 1**: For any sequential triple $i < j < k$ and points
$x, x' \in [x_i, x_j]$, $y, y' \in [x_j, x_k]$,
$\ell([x, y]) \le \ell([x', y']) \implies \|x - y\| \le \|x' - y'\|$. -/
def SatisfiesAssumption1 : Prop :=
  ∀ ⦃i j k : V⦄, IsSequentialTriple E.isTree E.r i j k →
    ∀ ⦃x x' : EuclideanSpace ℝ (Fin n)⦄,
      x ∈ (E.edgeCurve i j).imageSet → x' ∈ (E.edgeCurve i j).imageSet →
    ∀ ⦃y y' : EuclideanSpace ℝ (Fin n)⦄,
      y ∈ (E.edgeCurve j k).imageSet → y' ∈ (E.edgeCurve j k).imageSet →
    (E.twoEdgeCurve i j k).subArcLength x y ≤ (E.twoEdgeCurve i j k).subArcLength x' y' →
      ‖x - y‖ ≤ ‖x' - y'‖

theorem satisfiesAssumption1_def :
    E.SatisfiesAssumption1 =
      (∀ ⦃i j k : V⦄, IsSequentialTriple E.isTree E.r i j k →
        ∀ ⦃x x' : EuclideanSpace ℝ (Fin n)⦄,
          x ∈ (E.edgeCurve i j).imageSet → x' ∈ (E.edgeCurve i j).imageSet →
        ∀ ⦃y y' : EuclideanSpace ℝ (Fin n)⦄,
          y ∈ (E.edgeCurve j k).imageSet → y' ∈ (E.edgeCurve j k).imageSet →
        (E.twoEdgeCurve i j k).subArcLength x y ≤ (E.twoEdgeCurve i j k).subArcLength x' y' →
          ‖x - y‖ ≤ ‖x' - y'‖) := by rfl

@[simp, grind =]
theorem satisfiesAssumption1_iff :
    E.SatisfiesAssumption1 ↔
      ∀ ⦃i j k : V⦄, IsSequentialTriple E.isTree E.r i j k →
        ∀ ⦃x x' : EuclideanSpace ℝ (Fin n)⦄,
          x ∈ (E.edgeCurve i j).imageSet → x' ∈ (E.edgeCurve i j).imageSet →
        ∀ ⦃y y' : EuclideanSpace ℝ (Fin n)⦄,
          y ∈ (E.edgeCurve j k).imageSet → y' ∈ (E.edgeCurve j k).imageSet →
        (E.twoEdgeCurve i j k).subArcLength x y ≤ (E.twoEdgeCurve i j k).subArcLength x' y' →
          ‖x - y‖ ≤ ‖x' - y'‖ := by rfl

/-- **Assumption 2**: For any branching triple $i < j$, $i < k$ ($j \neq k$) and
points $x, x' \in [x_i, x_j]$, $y, y' \in [x_i, x_k]$,
$\ell([x_i, x]) + \ell([x_i, y]) \le \ell([x_i, x']) + \ell([x_i, y']) \implies
\|\vec{t}(x) - \vec{t}(y)\| \le \|\vec{t}(x') - \vec{t}(y')\|$. -/
def SatisfiesAssumption2 : Prop :=
  ∀ ⦃i j k : V⦄, IsBranchingTriple E.isTree E.r i j k →
    ∀ ⦃x x' : EuclideanSpace ℝ (Fin n)⦄,
      x ∈ (E.edgeCurve i j).imageSet → x' ∈ (E.edgeCurve i j).imageSet →
    ∀ ⦃y y' : EuclideanSpace ℝ (Fin n)⦄,
      y ∈ (E.edgeCurve i k).imageSet → y' ∈ (E.edgeCurve i k).imageSet →
    (E.edgeCurve i j).subArcLength (E.nodePos i) x +
        (E.edgeCurve i k).subArcLength (E.nodePos i) y ≤
      (E.edgeCurve i j).subArcLength (E.nodePos i) x' +
        (E.edgeCurve i k).subArcLength (E.nodePos i) y' →
      ‖(E.edgeCurve i j).unitTangent x - (E.edgeCurve i k).unitTangent y‖ ≤
        ‖(E.edgeCurve i j).unitTangent x' - (E.edgeCurve i k).unitTangent y'‖

theorem satisfiesAssumption2_def :
    E.SatisfiesAssumption2 =
      (∀ ⦃i j k : V⦄, IsBranchingTriple E.isTree E.r i j k →
        ∀ ⦃x x' : EuclideanSpace ℝ (Fin n)⦄,
          x ∈ (E.edgeCurve i j).imageSet → x' ∈ (E.edgeCurve i j).imageSet →
        ∀ ⦃y y' : EuclideanSpace ℝ (Fin n)⦄,
          y ∈ (E.edgeCurve i k).imageSet → y' ∈ (E.edgeCurve i k).imageSet →
        (E.edgeCurve i j).subArcLength (E.nodePos i) x +
            (E.edgeCurve i k).subArcLength (E.nodePos i) y ≤
          (E.edgeCurve i j).subArcLength (E.nodePos i) x' +
            (E.edgeCurve i k).subArcLength (E.nodePos i) y' →
          ‖(E.edgeCurve i j).unitTangent x - (E.edgeCurve i k).unitTangent y‖ ≤
            ‖(E.edgeCurve i j).unitTangent x' - (E.edgeCurve i k).unitTangent y'‖) := by rfl

@[simp, grind =]
theorem satisfiesAssumption2_iff :
    E.SatisfiesAssumption2 ↔
      ∀ ⦃i j k : V⦄, IsBranchingTriple E.isTree E.r i j k →
        ∀ ⦃x x' : EuclideanSpace ℝ (Fin n)⦄,
          x ∈ (E.edgeCurve i j).imageSet → x' ∈ (E.edgeCurve i j).imageSet →
        ∀ ⦃y y' : EuclideanSpace ℝ (Fin n)⦄,
          y ∈ (E.edgeCurve i k).imageSet → y' ∈ (E.edgeCurve i k).imageSet →
        (E.edgeCurve i j).subArcLength (E.nodePos i) x +
            (E.edgeCurve i k).subArcLength (E.nodePos i) y ≤
          (E.edgeCurve i j).subArcLength (E.nodePos i) x' +
            (E.edgeCurve i k).subArcLength (E.nodePos i) y' →
          ‖(E.edgeCurve i j).unitTangent x - (E.edgeCurve i k).unitTangent y‖ ≤
            ‖(E.edgeCurve i j).unitTangent x' - (E.edgeCurve i k).unitTangent y'‖ := by rfl

/-- **Assumption 3**: For any branching triple $i < j$, $i < k$ ($j \neq k$), there
exist a neighborhood $U_i$ of $x_i$ and an exponent $0 < a < 2$ such that
$\|\vec{t}(x) - \vec{t}(x_i)\| \ge \ell([x_i, x])^a$ for all $x \in U_i \cap [x_i, x_j]$ and all
$x \in U_i \cap [x_i, x_k]$. -/
def SatisfiesAssumption3 : Prop :=
  ∀ ⦃i j k : V⦄, IsBranchingTriple E.isTree E.r i j k →
    ∃ U ∈ 𝓝 (E.nodePos i), ∃ a : ℝ, 0 < a ∧ a < 2 ∧
      (∀ x ∈ U ∩ (E.edgeCurve i j).imageSet,
        ((E.edgeCurve i j).subArcLength (E.nodePos i) x) ^ a ≤
          ‖(E.edgeCurve i j).unitTangent x - (E.edgeCurve i j).unitTangent (E.nodePos i)‖) ∧
      (∀ x ∈ U ∩ (E.edgeCurve i k).imageSet,
        ((E.edgeCurve i k).subArcLength (E.nodePos i) x) ^ a ≤
          ‖(E.edgeCurve i k).unitTangent x - (E.edgeCurve i k).unitTangent (E.nodePos i)‖)

theorem satisfiesAssumption3_def :
    E.SatisfiesAssumption3 =
      (∀ ⦃i j k : V⦄, IsBranchingTriple E.isTree E.r i j k →
        ∃ U ∈ 𝓝 (E.nodePos i), ∃ a : ℝ, 0 < a ∧ a < 2 ∧
          (∀ x ∈ U ∩ (E.edgeCurve i j).imageSet,
            ((E.edgeCurve i j).subArcLength (E.nodePos i) x) ^ a ≤
              ‖(E.edgeCurve i j).unitTangent x - (E.edgeCurve i j).unitTangent (E.nodePos i)‖) ∧
          (∀ x ∈ U ∩ (E.edgeCurve i k).imageSet,
            ((E.edgeCurve i k).subArcLength (E.nodePos i) x) ^ a ≤
              ‖(E.edgeCurve i k).unitTangent x - (E.edgeCurve i k).unitTangent (E.nodePos i)‖)) :=
  by rfl

@[simp, grind =]
theorem satisfiesAssumption3_iff :
    E.SatisfiesAssumption3 ↔
      ∀ ⦃i j k : V⦄, IsBranchingTriple E.isTree E.r i j k →
        ∃ U ∈ 𝓝 (E.nodePos i), ∃ a : ℝ, 0 < a ∧ a < 2 ∧
          (∀ x ∈ U ∩ (E.edgeCurve i j).imageSet,
            ((E.edgeCurve i j).subArcLength (E.nodePos i) x) ^ a ≤
              ‖(E.edgeCurve i j).unitTangent x - (E.edgeCurve i j).unitTangent (E.nodePos i)‖) ∧
          (∀ x ∈ U ∩ (E.edgeCurve i k).imageSet,
            ((E.edgeCurve i k).subArcLength (E.nodePos i) x) ^ a ≤
              ‖(E.edgeCurve i k).unitTangent x - (E.edgeCurve i k).unitTangent (E.nodePos i)‖) :=
  by rfl

end EmbeddedRootedTree

/-! ### 3. Joint Small-Scale Regime $\sigma_x, \sigma_t \to 0$ with $\sigma_x \asymp \sigma_t$ -/

/-- The scale cone $\{(\sigma_x, \sigma_t) \in \mathbb{R}^2 \mid \sigma_x > 0,\;
k_1 \sigma_x \le \sigma_t \le k_2 \sigma_x\}$. -/
def varifoldScaleSet (k₁ k₂ : ℝ) : Set (ℝ × ℝ) :=
  {p : ℝ × ℝ | 0 < p.1 ∧ k₁ * p.1 ≤ p.2 ∧ p.2 ≤ k₂ * p.1}

theorem varifoldScaleSet_def (k₁ k₂ : ℝ) :
    varifoldScaleSet k₁ k₂ = {p : ℝ × ℝ | 0 < p.1 ∧ k₁ * p.1 ≤ p.2 ∧ p.2 ≤ k₂ * p.1} := by rfl

@[simp, grind =]
theorem mem_varifoldScaleSet_iff (k₁ k₂ : ℝ) (p : ℝ × ℝ) :
    p ∈ varifoldScaleSet k₁ k₂ ↔ 0 < p.1 ∧ k₁ * p.1 ≤ p.2 ∧ p.2 ≤ k₂ * p.1 := by rfl

/-- The joint small-scale filter $\mathcal{N}_{\mathrm{scale}}(0, 0)$ for $(\sigma_x, \sigma_t) \to
(0, 0)$ within `varifoldScaleSet k₁ k₂`. -/
def varifoldScaleFilter (k₁ k₂ : ℝ) : Filter (ℝ × ℝ) := 𝓝[varifoldScaleSet k₁ k₂] (0, 0)

theorem varifoldScaleFilter_def (k₁ k₂ : ℝ) :
    varifoldScaleFilter k₁ k₂ = 𝓝[varifoldScaleSet k₁ k₂] (0, 0) := by rfl

/-- Whenever $k_1 \le k_2$, the joint scale filter `varifoldScaleFilter k₁ k₂` is `NeBot`. -/
theorem varifoldScaleFilter_neBot {k₁ k₂ : ℝ} (hk₁₂ : k₁ ≤ k₂) :
    (varifoldScaleFilter k₁ k₂).NeBot := by
  have : (𝓝[>] (0 : ℝ)).NeBot := nhdsWithin_Ioi_neBot le_rfl
  have h_tendsto : Tendsto (fun t : ℝ ↦ (t, k₁ * t)) (𝓝[>] 0) (varifoldScaleFilter k₁ k₂) := by
    rw [varifoldScaleFilter_def, tendsto_nhdsWithin_iff]
    refine ⟨?_, ?_⟩
    · have hcont : Continuous (fun t : ℝ ↦ (t, k₁ * t)) :=
        continuous_id.prodMk (continuous_const.mul continuous_id)
      simpa using hcont.tendsto 0 |>.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
      exact ⟨ht, le_rfl, mul_le_mul_of_nonneg_right hk₁₂ ht.le⟩
  exact h_tendsto.neBot

/-- The first projection $\sigma_x$ tends to $0^+$ along `varifoldScaleFilter k₁ k₂`. -/
theorem tendsto_fst_varifoldScaleFilter (k₁ k₂ : ℝ) :
    Tendsto Prod.fst (varifoldScaleFilter k₁ k₂) (𝓝[>] 0) := by
  rw [varifoldScaleFilter_def, tendsto_nhdsWithin_iff]
  refine ⟨continuous_fst.tendsto (0, 0) |>.mono_left nhdsWithin_le_nhds, ?_⟩
  filter_upwards [self_mem_nhdsWithin] with p hp; exact hp.1

/-- Eventually along `varifoldScaleFilter k₁ k₂`, points lie in `varifoldScaleSet k₁ k₂` with
$\sigma_x \le \sigma_0$. -/
theorem eventually_varifoldScaleSet_and_fst_le (k₁ k₂ : ℝ) {σ₀ : ℝ} (hσ₀ : 0 < σ₀) :
    ∀ᶠ p in varifoldScaleFilter k₁ k₂, p ∈ varifoldScaleSet k₁ k₂ ∧ p.1 ≤ σ₀ := by
  have h_lt : ∀ᶠ p in varifoldScaleFilter k₁ k₂, p.1 < σ₀ :=
    (tendsto_fst_varifoldScaleFilter k₁ k₂).eventually (nhdsWithin_le_nhds (gt_mem_nhds hσ₀))
  filter_upwards [self_mem_nhdsWithin, h_lt] with p hp hlt; exact ⟨hp, hlt.le⟩

end Papers.arxiv_2507_11313
