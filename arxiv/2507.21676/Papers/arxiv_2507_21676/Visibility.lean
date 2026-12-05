module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohsen Abedi, Alexis A. Dowhuszko, Mehdi
   Sookhak, Risto Wichman, "Guaranteeing Line-of-Sight Wireless Connectivity in Stochastic
   Environments with Random Obstacles", arXiv:2507.21676, https://arxiv.org/abs/2507.21676.
   Public domain dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/),
   provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2507_21676/README.md.
-/

public import Mathlib.Analysis.Convex.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Data.Finset.Basic

/-!
# Line-of-Sight Visibility Areas and Hyper-Triangulations

This module formalizes the geometric primitives of Section III of Abedi et al.,
*Guaranteeing Line-of-Sight Wireless Connectivity in Stochastic Environments with Random
Obstacles* (`arXiv:2507.21676`), on the Euclidean plane `EuclideanSpace ℝ (Fin 2)`.

## Main declarations

* `Point2D`: the Euclidean plane `EuclideanSpace ℝ (Fin 2)`.
* `Triangle2D`: a planar triangle determined by three vertices `v₀ v₁ v₂ : Point2D`, together
  with its convex hull carrier `Triangle2D.toSet`, maximum side length `Triangle2D.maxSideLength`,
  and longest-edge bisection `Triangle2D.longestEdgeBisect`.
* `pointVisibility`: the visibility area $\mathcal{V}_r(P)$ of a point $P$ at range $r$ inside
  a layout $L$ (Definition 1).
* `polygonVisibility`, `triangleVisibility`, `clusterVisibility`: the visibility areas
  $\mathcal{V}_r(p)$ of a finite vertex set, a triangle, and a collection of triangles
  (Definition 2).
* `HyperTriangulation`: a finite triangulation of a layout $L$ whose triangles all have maximum
  side length at most $R$ (Definition 3), together with iterative longest-edge bisection
  refinement `HyperTriangulation.refineStep`.

## Source correspondence

* `pointVisibility`: Definition 1 (`\label{point_visibility.def}`, `main.tex:372-375`).
* `polygonVisibility`, `triangleVisibility`, `clusterVisibility`: Definition 2
  (`\label{polygon_visibility.def}`, `main.tex:380-386`).
* `HyperTriangulation`, `Triangle2D.longestEdgeBisect`: Definition 3
  (`\label{hyper-triangulation.def}`, `main.tex:425-426`).

## Formalization Notes

* In Definition 1 (`main.tex:374`), the distance condition is printed with a typographical slip
  `\|PX\| \leq r` instead of `\|PY\| \leq r` (immediately clarified in `main.tex:375` as
  "$P$ lies within the distance $r$ from any point in $\mathcal{V}_r(P)$"); `pointVisibility`
  uses `dist P Y ≤ r`.
-/

public section

namespace Papers.arxiv_2507_21676

noncomputable section

/-- The two-dimensional Euclidean plane $\mathbb{R}^2$. -/
abbrev Point2D := EuclideanSpace ℝ (Fin 2)

/-- A planar triangle specified by its three vertices in `Point2D`. -/
@[ext]
structure Triangle2D where
  /-- First vertex of the triangle. -/
  v₀ : Point2D
  /-- Second vertex of the triangle. -/
  v₁ : Point2D
  /-- Third vertex of the triangle. -/
  v₂ : Point2D

namespace Triangle2D

/-- The vertex set `{p.v₀, p.v₁, p.v₂}` of a planar triangle. -/
def vertices (p : Triangle2D) : Finset Point2D :=
  {p.v₀, p.v₁, p.v₂}

/-- The closed triangular region spanned by the three vertices of `p`. -/
def toSet (p : Triangle2D) : Set Point2D :=
  convexHull ℝ ({p.v₀, p.v₁, p.v₂} : Set Point2D)

lemma toSet_def (p : Triangle2D) :
    p.toSet = convexHull ℝ ({p.v₀, p.v₁, p.v₂} : Set Point2D) := by
  unfold toSet
  rfl

lemma convex_toSet (p : Triangle2D) : Convex ℝ p.toSet := by
  rw [toSet_def]
  exact convex_convexHull ℝ _

lemma v₀_mem_toSet (p : Triangle2D) : p.v₀ ∈ p.toSet := by
  rw [toSet_def]
  exact subset_convexHull ℝ _ (by simp)

lemma v₁_mem_toSet (p : Triangle2D) : p.v₁ ∈ p.toSet := by
  rw [toSet_def]
  exact subset_convexHull ℝ _ (by simp)

lemma v₂_mem_toSet (p : Triangle2D) : p.v₂ ∈ p.toSet := by
  rw [toSet_def]
  exact subset_convexHull ℝ _ (by simp)

lemma segment_v₀_v₁_subset (p : Triangle2D) : segment ℝ p.v₀ p.v₁ ⊆ p.toSet :=
  p.convex_toSet.segment_subset p.v₀_mem_toSet p.v₁_mem_toSet

lemma segment_v₁_v₂_subset (p : Triangle2D) : segment ℝ p.v₁ p.v₂ ⊆ p.toSet :=
  p.convex_toSet.segment_subset p.v₁_mem_toSet p.v₂_mem_toSet

lemma segment_v₂_v₀_subset (p : Triangle2D) : segment ℝ p.v₂ p.v₀ ⊆ p.toSet :=
  p.convex_toSet.segment_subset p.v₂_mem_toSet p.v₀_mem_toSet

/-- Characterization of membership in `p.toSet` via nonnegative barycentric weights. -/
lemma mem_toSet_iff (p : Triangle2D) (x : Point2D) :
    x ∈ p.toSet ↔ ∃ w₀ w₁ w₂ : ℝ,
      0 ≤ w₀ ∧ 0 ≤ w₁ ∧ 0 ≤ w₂ ∧ w₀ + w₁ + w₂ = 1 ∧
      w₀ • p.v₀ + w₁ • p.v₁ + w₂ • p.v₂ = x := by
  rw [toSet_def]
  constructor
  · intro hx
    have hconv : Convex ℝ {y : Point2D | ∃ w₀ w₁ w₂ : ℝ,
        0 ≤ w₀ ∧ 0 ≤ w₁ ∧ 0 ≤ w₂ ∧ w₀ + w₁ + w₂ = 1 ∧
        w₀ • p.v₀ + w₁ • p.v₁ + w₂ • p.v₂ = y} := by
      rintro y₁ ⟨a₀, a₁, a₂, ha₀, ha₁, ha₂, hasum, rfl⟩
        y₂ ⟨b₀, b₁, b₂, hb₀, hb₁, hb₂, hbsum, rfl⟩ u v hu hv huv
      refine ⟨u * a₀ + v * b₀, u * a₁ + v * b₁, u * a₂ + v * b₂,
        by positivity, by positivity, by positivity, ?_, ?_⟩
      · linear_combination u * hasum + v * hbsum + huv
      · module
    have hsub : ({p.v₀, p.v₁, p.v₂} : Set Point2D) ⊆ {y | ∃ w₀ w₁ w₂ : ℝ,
        0 ≤ w₀ ∧ 0 ≤ w₁ ∧ 0 ≤ w₂ ∧ w₀ + w₁ + w₂ = 1 ∧
        w₀ • p.v₀ + w₁ • p.v₁ + w₂ • p.v₂ = y} := by
      rintro y (rfl | rfl | rfl)
      · exact ⟨1, 0, 0, zero_le_one, le_rfl, le_rfl, by norm_num, by simp⟩
      · exact ⟨0, 1, 0, le_rfl, zero_le_one, le_rfl, by norm_num, by simp⟩
      · exact ⟨0, 0, 1, le_rfl, le_rfl, zero_le_one, by norm_num, by simp⟩
    exact convexHull_min hsub hconv hx
  · rintro ⟨w₀, w₁, w₂, hw₀, hw₁, hw₂, hsum, rfl⟩
    rw [← toSet_def]
    have h1 : w₀ • p.v₀ + w₁ • p.v₁ + w₂ • p.v₂ =
        w₀ • p.v₀ + (w₁ • p.v₁ + w₂ • p.v₂) := by module
    rw [h1]
    by_cases h12 : w₁ + w₂ = 0
    · have hw₁0 : w₁ = 0 := by linarith
      have hw₂0 : w₂ = 0 := by linarith
      have hw₀1 : w₀ = 1 := by linarith
      simp [hw₀1, hw₁0, hw₂0, p.v₀_mem_toSet]
    · have hpos : 0 < w₁ + w₂ := lt_of_le_of_ne (by positivity) (Ne.symm h12)
      let u := w₁ + w₂
      have hu_ne : u ≠ 0 := h12
      have hmid : (w₁ / u) • p.v₁ + (w₂ / u) • p.v₂ ∈ p.toSet :=
        p.convex_toSet p.v₁_mem_toSet p.v₂_mem_toSet
          (div_nonneg hw₁ hpos.le) (div_nonneg hw₂ hpos.le)
          (by field_simp; ring)
      have hrew : w₀ • p.v₀ + (w₁ • p.v₁ + w₂ • p.v₂) =
          w₀ • p.v₀ + u • ((w₁ / u) • p.v₁ + (w₂ / u) • p.v₂) := by
        rw [smul_add, smul_smul, smul_smul, mul_div_cancel₀ _ hu_ne, mul_div_cancel₀ _ hu_ne]
      rw [hrew]
      exact p.convex_toSet p.v₀_mem_toSet hmid hw₀ hpos.le (by dsimp [u]; linarith)

/-- Maximum side length $\max(\|v_0 - v_1\|, \|v_1 - v_2\|, \|v_2 - v_0\|)$ of a triangle. -/
def maxSideLength (p : Triangle2D) : ℝ :=
  max (dist p.v₀ p.v₁) (max (dist p.v₁ p.v₂) (dist p.v₂ p.v₀))

lemma maxSideLength_def (p : Triangle2D) :
    p.maxSideLength = max (dist p.v₀ p.v₁) (max (dist p.v₁ p.v₂) (dist p.v₂ p.v₀)) := by
  unfold maxSideLength
  rfl

lemma dist_v₀_v₁_le_maxSideLength (p : Triangle2D) : dist p.v₀ p.v₁ ≤ p.maxSideLength := by
  rw [maxSideLength_def]
  exact le_max_left _ _

lemma dist_v₁_v₂_le_maxSideLength (p : Triangle2D) : dist p.v₁ p.v₂ ≤ p.maxSideLength := by
  rw [maxSideLength_def]
  exact le_trans (le_max_left _ _) (le_max_right _ _)

lemma dist_v₂_v₀_le_maxSideLength (p : Triangle2D) : dist p.v₂ p.v₀ ≤ p.maxSideLength := by
  rw [maxSideLength_def]
  exact le_trans (le_max_right _ _) (le_max_right _ _)

lemma maxSideLength_nonneg (p : Triangle2D) : 0 ≤ p.maxSideLength :=
  le_trans dist_nonneg p.dist_v₀_v₁_le_maxSideLength

/-- Longest-edge bisection of a triangle: connects the midpoint of a longest side to the
opposite vertex, producing two sub-triangles (Definition 3). -/
def longestEdgeBisect (p : Triangle2D) : Triangle2D × Triangle2D :=
  if dist p.v₁ p.v₂ ≤ dist p.v₀ p.v₁ ∧ dist p.v₂ p.v₀ ≤ dist p.v₀ p.v₁ then
    let m := midpoint ℝ p.v₀ p.v₁
    (⟨p.v₀, m, p.v₂⟩, ⟨m, p.v₁, p.v₂⟩)
  else if dist p.v₂ p.v₀ ≤ dist p.v₁ p.v₂ then
    let m := midpoint ℝ p.v₁ p.v₂
    (⟨p.v₁, m, p.v₀⟩, ⟨m, p.v₂, p.v₀⟩)
  else
    let m := midpoint ℝ p.v₂ p.v₀
    (⟨p.v₂, m, p.v₁⟩, ⟨m, p.v₀, p.v₁⟩)

private lemma midpoint_eq_half_smul_add (a b : Point2D) :
    midpoint ℝ a b = (1 / 2 : ℝ) • a + (1 / 2 : ℝ) • b := by
  rw [midpoint_eq_smul_add, invOf_eq_inv, smul_add]
  norm_num

private lemma bisect_edge_fst_subset (a b c : Point2D) :
    (⟨a, midpoint ℝ a b, c⟩ : Triangle2D).toSet ⊆ (⟨a, b, c⟩ : Triangle2D).toSet := by
  rw [toSet_def]
  refine convexHull_min ?_ (⟨a, b, c⟩ : Triangle2D).convex_toSet
  rintro x (hx | hx | hx)
  · rw [hx]; exact (⟨a, b, c⟩ : Triangle2D).v₀_mem_toSet
  · rw [hx]; exact (⟨a, b, c⟩ : Triangle2D).segment_v₀_v₁_subset (midpoint_mem_segment a b)
  · rw [hx]; exact (⟨a, b, c⟩ : Triangle2D).v₂_mem_toSet

private lemma bisect_edge_snd_subset (a b c : Point2D) :
    (⟨midpoint ℝ a b, b, c⟩ : Triangle2D).toSet ⊆ (⟨a, b, c⟩ : Triangle2D).toSet := by
  rw [toSet_def]
  refine convexHull_min ?_ (⟨a, b, c⟩ : Triangle2D).convex_toSet
  rintro x (hx | hx | hx)
  · rw [hx]; exact (⟨a, b, c⟩ : Triangle2D).segment_v₀_v₁_subset (midpoint_mem_segment a b)
  · rw [hx]; exact (⟨a, b, c⟩ : Triangle2D).v₁_mem_toSet
  · rw [hx]; exact (⟨a, b, c⟩ : Triangle2D).v₂_mem_toSet

private lemma bisect_edge_union (a b c : Point2D) :
    (⟨a, midpoint ℝ a b, c⟩ : Triangle2D).toSet ∪
      (⟨midpoint ℝ a b, b, c⟩ : Triangle2D).toSet =
      (⟨a, b, c⟩ : Triangle2D).toSet := by
  apply Set.Subset.antisymm
  · exact Set.union_subset (bisect_edge_fst_subset a b c) (bisect_edge_snd_subset a b c)
  · intro x hx
    rcases ((⟨a, b, c⟩ : Triangle2D).mem_toSet_iff x).mp hx with
      ⟨w₀, w₁, w₂, hw₀, hw₁, hw₂, hsum, rfl⟩
    by_cases hle : w₁ ≤ w₀
    · left
      rw [mem_toSet_iff]
      refine ⟨w₀ - w₁, 2 * w₁, w₂, by linarith, by positivity, hw₂, by linarith, ?_⟩
      rw [midpoint_eq_half_smul_add]
      module
    · right
      rw [mem_toSet_iff]
      refine ⟨2 * w₀, w₁ - w₀, w₂, by positivity, by linarith, hw₂, by linarith, ?_⟩
      rw [midpoint_eq_half_smul_add]
      module

private lemma toSet_perm_bca (a b c : Point2D) :
    (⟨b, c, a⟩ : Triangle2D).toSet = (⟨a, b, c⟩ : Triangle2D).toSet := by
  rw [toSet_def, toSet_def]
  congr 1
  ext x
  simp [or_left_comm, or_comm]

private lemma toSet_perm_cab (a b c : Point2D) :
    (⟨c, a, b⟩ : Triangle2D).toSet = (⟨a, b, c⟩ : Triangle2D).toSet := by
  rw [toSet_def, toSet_def]
  congr 1
  ext x
  simp [or_left_comm, or_comm]

/-- Longest-edge bisection partitions a triangle into two sub-triangles covering the exact
same planar set (Definition 3). -/
theorem longestEdgeBisect_union (p : Triangle2D) :
    p.longestEdgeBisect.1.toSet ∪ p.longestEdgeBisect.2.toSet = p.toSet := by
  simp only [longestEdgeBisect]
  split_ifs with h1 h2
  · exact bisect_edge_union p.v₀ p.v₁ p.v₂
  · rw [bisect_edge_union p.v₁ p.v₂ p.v₀, toSet_perm_bca]
  · rw [bisect_edge_union p.v₂ p.v₀ p.v₁, toSet_perm_cab]

private lemma dist_left_midpoint (a b : Point2D) :
    dist a (midpoint ℝ a b) = (1 / 2 : ℝ) * dist a b := by
  rw [dist_eq_norm, midpoint_eq_half_smul_add]
  have h1 : a - ((1 / 2 : ℝ) • a + (1 / 2 : ℝ) • b) = (1 / 2 : ℝ) • (a - b) := by module
  rw [h1, norm_smul, Real.norm_of_nonneg (by norm_num), dist_eq_norm]

private lemma dist_midpoint_right_eq (a b : Point2D) :
    dist (midpoint ℝ a b) b = (1 / 2 : ℝ) * dist a b := by
  rw [dist_eq_norm, midpoint_eq_half_smul_add]
  have h1 : ((1 / 2 : ℝ) • a + (1 / 2 : ℝ) • b) - b = (1 / 2 : ℝ) • (a - b) := by module
  rw [h1, norm_smul, Real.norm_of_nonneg (by norm_num), dist_eq_norm]

private lemma dist_vertex_midpoint_le (a b c : Point2D) :
    dist c (midpoint ℝ a b) ≤ max (dist c a) (dist c b) := by
  rw [dist_eq_norm, midpoint_eq_half_smul_add]
  have h1 : c - ((1 / 2 : ℝ) • a + (1 / 2 : ℝ) • b) =
      (1 / 2 : ℝ) • (c - a) + (1 / 2 : ℝ) • (c - b) := by module
  rw [h1]
  calc
    ‖(1 / 2 : ℝ) • (c - a) + (1 / 2 : ℝ) • (c - b)‖
      ≤ ‖(1 / 2 : ℝ) • (c - a)‖ + ‖(1 / 2 : ℝ) • (c - b)‖ := norm_add_le _ _
    _ = (1 / 2 : ℝ) * dist c a + (1 / 2 : ℝ) * dist c b := by
      simp [norm_smul, dist_eq_norm]
    _ ≤ max (dist c a) (dist c b) := by
      have ha := le_max_left (dist c a) (dist c b)
      have hb := le_max_right (dist c a) (dist c b)
      linarith

private lemma bisect_edge_fst_maxSideLength_le (a b c : Point2D) :
    (⟨a, midpoint ℝ a b, c⟩ : Triangle2D).maxSideLength ≤
      (⟨a, b, c⟩ : Triangle2D).maxSideLength := by
  rw [maxSideLength_def, maxSideLength_def]
  have hab : 0 ≤ dist a b := dist_nonneg
  have h1 : dist a (midpoint ℝ a b) ≤ dist a b := by
    rw [dist_left_midpoint]; linarith
  have h2 : dist (midpoint ℝ a b) c ≤ max (dist b c) (dist c a) := by
    rw [dist_comm (midpoint ℝ a b) c, max_comm, dist_comm b c]
    exact dist_vertex_midpoint_le a b c
  exact max_le (le_trans h1 (le_max_left _ _))
    (max_le (le_trans h2 (le_max_right _ _)) (le_trans (le_max_right _ _) (le_max_right _ _)))

private lemma bisect_edge_snd_maxSideLength_le (a b c : Point2D) :
    (⟨midpoint ℝ a b, b, c⟩ : Triangle2D).maxSideLength ≤
      (⟨a, b, c⟩ : Triangle2D).maxSideLength := by
  rw [maxSideLength_def, maxSideLength_def]
  have hab : 0 ≤ dist a b := dist_nonneg
  have h1 : dist (midpoint ℝ a b) b ≤ dist a b := by
    rw [dist_midpoint_right_eq]; linarith
  have h2 : dist c (midpoint ℝ a b) ≤ max (dist b c) (dist c a) := by
    rw [max_comm, dist_comm b c]
    exact dist_vertex_midpoint_le a b c
  exact max_le (le_trans h1 (le_max_left _ _))
    (max_le (le_trans (le_max_left _ _) (le_max_right _ _)) (le_trans h2 (le_max_right _ _)))

private lemma maxSideLength_perm_bca (a b c : Point2D) :
    (⟨b, c, a⟩ : Triangle2D).maxSideLength = (⟨a, b, c⟩ : Triangle2D).maxSideLength := by
  rw [maxSideLength_def, maxSideLength_def]
  rw [← max_assoc, max_comm (dist a b), max_assoc]

private lemma maxSideLength_perm_cab (a b c : Point2D) :
    (⟨c, a, b⟩ : Triangle2D).maxSideLength = (⟨a, b, c⟩ : Triangle2D).maxSideLength := by
  rw [maxSideLength_def, maxSideLength_def]
  rw [max_comm (dist c a), ← max_assoc, max_comm (dist a b)]

/-- Longest-edge bisection always splits one of the three sides at its midpoint. -/
theorem longestEdgeBisect_cases (p : Triangle2D) :
    p.longestEdgeBisect =
        (⟨p.v₀, midpoint ℝ p.v₀ p.v₁, p.v₂⟩, ⟨midpoint ℝ p.v₀ p.v₁, p.v₁, p.v₂⟩) ∨
      p.longestEdgeBisect =
        (⟨p.v₁, midpoint ℝ p.v₁ p.v₂, p.v₀⟩, ⟨midpoint ℝ p.v₁ p.v₂, p.v₂, p.v₀⟩) ∨
      p.longestEdgeBisect =
        (⟨p.v₂, midpoint ℝ p.v₂ p.v₀, p.v₁⟩, ⟨midpoint ℝ p.v₂ p.v₀, p.v₀, p.v₁⟩) := by
  unfold longestEdgeBisect
  by_cases h1 : dist p.v₁ p.v₂ ≤ dist p.v₀ p.v₁ ∧ dist p.v₂ p.v₀ ≤ dist p.v₀ p.v₁
  · exact Or.inl (ite_eq_left_iff.mpr fun hn ↦ absurd h1 hn)
  · rw [ite_eq_right_iff.mpr fun hp ↦ absurd hp h1]
    by_cases h2 : dist p.v₂ p.v₀ ≤ dist p.v₁ p.v₂
    · exact Or.inr (Or.inl (ite_eq_left_iff.mpr fun hn ↦ absurd h2 hn))
    · exact Or.inr (Or.inr (ite_eq_right_iff.mpr fun hp ↦ absurd hp h2))

/-- Longest-edge bisection does not increase the maximum side length of the first
sub-triangle. -/
theorem longestEdgeBisect_fst_maxSideLength_le (p : Triangle2D) :
    p.longestEdgeBisect.1.maxSideLength ≤ p.maxSideLength := by
  cases p with
  | mk v₀ v₁ v₂ =>
    rcases (⟨v₀, v₁, v₂⟩ : Triangle2D).longestEdgeBisect_cases with h | h | h
    · rw [h]; dsimp only; exact bisect_edge_fst_maxSideLength_le v₀ v₁ v₂
    · rw [h]; dsimp only
      exact (bisect_edge_fst_maxSideLength_le v₁ v₂ v₀).trans_eq (maxSideLength_perm_bca v₀ v₁ v₂)
    · rw [h]; dsimp only
      exact (bisect_edge_fst_maxSideLength_le v₂ v₀ v₁).trans_eq (maxSideLength_perm_cab v₀ v₁ v₂)

/-- Longest-edge bisection does not increase the maximum side length of the second
sub-triangle. -/
theorem longestEdgeBisect_snd_maxSideLength_le (p : Triangle2D) :
    p.longestEdgeBisect.2.maxSideLength ≤ p.maxSideLength := by
  cases p with
  | mk v₀ v₁ v₂ =>
    rcases (⟨v₀, v₁, v₂⟩ : Triangle2D).longestEdgeBisect_cases with h | h | h
    · rw [h]; dsimp only; exact bisect_edge_snd_maxSideLength_le v₀ v₁ v₂
    · rw [h]; dsimp only
      exact (bisect_edge_snd_maxSideLength_le v₁ v₂ v₀).trans_eq (maxSideLength_perm_bca v₀ v₁ v₂)
    · rw [h]; dsimp only
      exact (bisect_edge_snd_maxSideLength_le v₂ v₀ v₁).trans_eq (maxSideLength_perm_cab v₀ v₁ v₂)

end Triangle2D

/-- Definition 1: the visibility area $\mathcal{V}_r(P)$ of a
point $P$ at range $r$ inside layout $L$ consists of all points $Y \in L$ such that the closed
line segment $PY$ lies entirely inside $L$ and $\mathrm{dist}(P, Y) \le r$. -/
def pointVisibility (L : Set Point2D) (r : ℝ) (P : Point2D) : Set Point2D :=
  {Y ∈ L | segment ℝ P Y ⊆ L ∧ dist P Y ≤ r}

lemma pointVisibility_def (L : Set Point2D) (r : ℝ) (P : Point2D) :
    pointVisibility L r P = {Y ∈ L | segment ℝ P Y ⊆ L ∧ dist P Y ≤ r} := by
  unfold pointVisibility
  rfl

@[simp]
lemma mem_pointVisibility_iff {L : Set Point2D} {r : ℝ} {P Y : Point2D} :
    Y ∈ pointVisibility L r P ↔ Y ∈ L ∧ segment ℝ P Y ⊆ L ∧ dist P Y ≤ r := by
  rw [pointVisibility_def]
  rfl

/-- Point visibility is symmetric: $Y \in \mathcal{V}_r(P)$ iff $P \in \mathcal{V}_r(Y)$. -/
theorem mem_pointVisibility_comm {L : Set Point2D} {r : ℝ} {P Y : Point2D} :
    Y ∈ pointVisibility L r P ↔ P ∈ pointVisibility L r Y := by
  simp only [mem_pointVisibility_iff, segment_symm, dist_comm]
  constructor
  · rintro ⟨_, hseg, hdist⟩
    exact ⟨hseg (left_mem_segment ℝ P Y), hseg, hdist⟩
  · rintro ⟨_, hseg, hdist⟩
    exact ⟨hseg (right_mem_segment ℝ P Y), hseg, hdist⟩

/-- Every point $P \in L$ is visible from itself whenever $0 \le r$. -/
theorem self_mem_pointVisibility {L : Set Point2D} {r : ℝ} {P : Point2D}
    (hP : P ∈ L) (hr : 0 ≤ r) : P ∈ pointVisibility L r P := by
  simp [hP, segment_same, hr]

/-- Point visibility is monotone in the communication range $r$. -/
theorem pointVisibility_mono_radius {L : Set Point2D} {r₁ r₂ : ℝ} (hr : r₁ ≤ r₂)
    (P : Point2D) : pointVisibility L r₁ P ⊆ pointVisibility L r₂ P := by
  intro Y hY
  simp only [mem_pointVisibility_iff] at hY ⊢
  exact ⟨hY.1, hY.2.1, hY.2.2.trans hr⟩

/-- Definition 2: the visibility area $\mathcal{V}_r(p)$ of a
polygon with vertex set `verts` is the intersection $\bigcap_{P \in \mathrm{verts}}
\mathcal{V}_r(P)$ of the visibility areas of its vertices. -/
def polygonVisibility (L : Set Point2D) (r : ℝ) (verts : Finset Point2D) : Set Point2D :=
  ⋂ P ∈ verts, pointVisibility L r P

lemma polygonVisibility_def (L : Set Point2D) (r : ℝ) (verts : Finset Point2D) :
    polygonVisibility L r verts = ⋂ P ∈ verts, pointVisibility L r P := by
  unfold polygonVisibility
  rfl

@[simp]
lemma mem_polygonVisibility_iff {L : Set Point2D} {r : ℝ} {verts : Finset Point2D}
    {X : Point2D} :
    X ∈ polygonVisibility L r verts ↔ ∀ P ∈ verts, X ∈ pointVisibility L r P := by
  rw [polygonVisibility_def]
  simp

/-- The visibility area $\mathcal{V}_r(p)$ of a triangle $p = \triangle v_0 v_1 v_2$
(Definition 2 specialized to triangles). -/
def triangleVisibility (L : Set Point2D) (r : ℝ) (p : Triangle2D) : Set Point2D :=
  polygonVisibility L r p.vertices

lemma triangleVisibility_def (L : Set Point2D) (r : ℝ) (p : Triangle2D) :
    triangleVisibility L r p = polygonVisibility L r p.vertices := by
  unfold triangleVisibility
  rfl

@[simp]
lemma mem_triangleVisibility_iff {L : Set Point2D} {r : ℝ} {p : Triangle2D} {X : Point2D} :
    X ∈ triangleVisibility L r p ↔
      X ∈ pointVisibility L r p.v₀ ∧
      X ∈ pointVisibility L r p.v₁ ∧
      X ∈ pointVisibility L r p.v₂ := by
  rw [triangleVisibility_def]
  simp [Triangle2D.vertices, and_assoc]

/-- The visibility area $\mathcal{V}_r(c) = \bigcap_{p \in c} \mathcal{V}_r(p)$ of a finite
collection of triangles $c$ (Section III, `main.tex:386`). -/
def clusterVisibility {ι : Type*} (L : Set Point2D) (r : ℝ)
    (tri : ι → Triangle2D) (c : Finset ι) : Set Point2D :=
  ⋂ u ∈ c, triangleVisibility L r (tri u)

lemma clusterVisibility_def {ι : Type*} (L : Set Point2D) (r : ℝ)
    (tri : ι → Triangle2D) (c : Finset ι) :
    clusterVisibility L r tri c = ⋂ u ∈ c, triangleVisibility L r (tri u) := by
  unfold clusterVisibility
  rfl

@[simp]
lemma mem_clusterVisibility_iff {ι : Type*} {L : Set Point2D} {r : ℝ}
    {tri : ι → Triangle2D} {c : Finset ι} {X : Point2D} :
    X ∈ clusterVisibility L r tri c ↔ ∀ u ∈ c, X ∈ triangleVisibility L r (tri u) := by
  rw [clusterVisibility_def]
  simp

/-- Definition 3: a hyper-triangulation $\mathcal{HT}(R, L)$
is a finite decomposition of a layout $L$ into triangles, each contained in $L$ and having all
side lengths at most $R$. -/
structure HyperTriangulation (L : Set Point2D) (R : ℝ) where
  /-- Number of triangles in the partition. -/
  M : ℕ
  /-- Indexed family of triangles partitioning `L`. -/
  tri : Fin M → Triangle2D
  /-- Every triangle lies entirely within the obstacle-free layout `L`. -/
  subset_layout : ∀ i : Fin M, (tri i).toSet ⊆ L
  /-- The union of the triangles covers the layout `L`. -/
  cover_layout : L ⊆ ⋃ i : Fin M, (tri i).toSet
  /-- Every triangle has maximum side length at most `R`. -/
  side_le : ∀ i : Fin M, (tri i).maxSideLength ≤ R

/-- Monotonicity of $\mathcal{HT}(R, L)$ in the side-length bound $R$. -/
def HyperTriangulation.monoRadius {L : Set Point2D} {R₁ R₂ : ℝ} (hR : R₁ ≤ R₂)
    (ht : HyperTriangulation L R₁) : HyperTriangulation L R₂ where
  M := ht.M
  tri := ht.tri
  subset_layout := ht.subset_layout
  cover_layout := ht.cover_layout
  side_le i := (ht.side_le i).trans hR

/-- One step of longest-edge bisection refinement on a triangulation, doubling the triangle
count while preserving the exact layout coverage (Definition 3). -/
def HyperTriangulation.refineStep {L : Set Point2D} {R : ℝ}
    (ht : HyperTriangulation L R) : HyperTriangulation L R where
  M := ht.M + ht.M
  tri idx :=
    if h : idx.1 < ht.M then
      (ht.tri ⟨idx.1, h⟩).longestEdgeBisect.1
    else
      (ht.tri ⟨idx.1 - ht.M, by omega⟩).longestEdgeBisect.2
  subset_layout idx := by
    split_ifs with h
    · have hun := (ht.tri ⟨idx.1, h⟩).longestEdgeBisect_union
      exact (Set.subset_union_left.trans hun.subset).trans (ht.subset_layout ⟨idx.1, h⟩)
    · have hun := (ht.tri ⟨idx.1 - ht.M, by omega⟩).longestEdgeBisect_union
      exact (Set.subset_union_right.trans hun.subset).trans
        (ht.subset_layout ⟨idx.1 - ht.M, by omega⟩)
  cover_layout x hx := by
    rcases Set.mem_iUnion.mp (ht.cover_layout hx) with ⟨i, hi⟩
    rw [← (ht.tri i).longestEdgeBisect_union] at hi
    rw [Set.mem_iUnion]
    rcases hi with h1 | h2
    · refine ⟨⟨i.1, by omega⟩, ?_⟩
      simp [i.2, h1]
    · refine ⟨⟨i.1 + ht.M, by omega⟩, ?_⟩
      have hnot : ¬ (i.1 + ht.M < ht.M) := by omega
      simp [hnot, h2]
  side_le idx := by
    split_ifs with h
    · exact ((ht.tri ⟨idx.1, h⟩).longestEdgeBisect_fst_maxSideLength_le).trans
        (ht.side_le ⟨idx.1, h⟩)
    · exact ((ht.tri ⟨idx.1 - ht.M, by omega⟩).longestEdgeBisect_snd_maxSideLength_le).trans
        (ht.side_le ⟨idx.1 - ht.M, by omega⟩)

end

end Papers.arxiv_2507_21676
