module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chaipattana Juntarapomdach, Teeradej
   Kittipassorn, "Transparent Rectangle Visibility Graphs", arXiv:2506.14522,
   https://arxiv.org/abs/2506.14522v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Basic.Real.Basic
public import Mathlib.Combinatorics.SimpleGraph.Clique
public import Mathlib.Combinatorics.SimpleGraph.Maps
public import Mathlib.Combinatorics.SimpleGraph.Subgraph

import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Data.Set.Card
import Mathlib.Order.Interval.Set.Infinite
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

/-!
# Core Plane Definitions for Transparent Rectangle Visibility Graphs

Foundational geometric and graph-theoretic definitions for transparent rectangle visibility graphs
(TRVGs), classical opaque rectangle visibility graphs (RVGs), and bounding boxes in the Euclidean
plane $\mathbb{R}^2$, following `TRVGs.tex` (`arXiv:2506.14522`).

## Main declarations

- **Plane rectangles and visibility**: `PlaneRect`, `PlaneRect.NonOverlapping`,
  `PlaneRect.SeeHoriz`, `PlaneRect.SeeVert`, `PlaneRect.See`, `PlaneRect.Covers`,
  `PlaneRect.affine`, `PlaneRect.rot90`.
- **Plane TRVGs, RVGs, and bounding boxes**: `trvgGraph`, `IsTRVG`, `IsBoundingBox`,
  `rvgGraph`, `IsRVG`, `fig1Rect`, `trvgGraph_fig1Rect`,
  `rvgGraph_fig1Rect_adj_zero_one_and_not_zero_two`, `IsTRVG.isRVG_of_cliqueFree_three`,
  `IsTRVG.of_iso`, `IsTRVG.of_embedding`, `IsTRVG.induce`,
  `exists_isBoundingBox_univ_of_finite`, `isTRVG_bot_of_finite`, `isTRVG_top_of_finite`.

## Source correspondence

Corresponds to Section 1 (`\section{Introduction}`) and the Section 5
opening remark on triangle-free TRVGs (`\section{Bipartite Graph}`) of
`TRVGs.tex` (`arXiv:2506.14522`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2506_14522

open SimpleGraph

/-! ### Axis-parallel rectangles and transparent visibility in the plane -/

/-- A non-degenerate closed axis-parallel rectangle `[xMin, xMax] × [yMin, yMax]` in `ℝ²`. -/
@[ext]
structure PlaneRect where
  /-- Left x-coordinate. -/
  xMin : ℝ
  /-- Right x-coordinate. -/
  xMax : ℝ
  /-- Bottom y-coordinate. -/
  yMin : ℝ
  /-- Top y-coordinate. -/
  yMax : ℝ
  /-- Positive horizontal width. -/
  hx : xMin < xMax
  /-- Positive vertical height. -/
  hy : yMin < yMax

namespace PlaneRect

/-- The open interior `(xMin, xMax) × (yMin, yMax)` of a plane rectangle. -/
def interior (R : PlaneRect) : Set (ℝ × ℝ) :=
  Set.Ioo R.xMin R.xMax ×ˢ Set.Ioo R.yMin R.yMax

/-- Definitional unfolding of `PlaneRect.interior`. -/
lemma interior_def (R : PlaneRect) :
    R.interior = Set.Ioo R.xMin R.xMax ×ˢ Set.Ioo R.yMin R.yMax := by rfl

@[simp]
lemma mem_interior {R : PlaneRect} {p : ℝ × ℝ} :
    p ∈ R.interior ↔ (R.xMin < p.1 ∧ p.1 < R.xMax) ∧ (R.yMin < p.2 ∧ p.2 < R.yMax) := by rfl

/-- The closed box `[xMin, xMax] × [yMin, yMax]` of a plane rectangle. -/
def closedBox (R : PlaneRect) : Set (ℝ × ℝ) :=
  Set.Icc R.xMin R.xMax ×ˢ Set.Icc R.yMin R.yMax

/-- Definitional unfolding of `PlaneRect.closedBox`. -/
lemma closedBox_def (R : PlaneRect) :
    R.closedBox = Set.Icc R.xMin R.xMax ×ˢ Set.Icc R.yMin R.yMax := by rfl

@[simp]
lemma mem_closedBox {R : PlaneRect} {p : ℝ × ℝ} :
    p ∈ R.closedBox ↔ (R.xMin ≤ p.1 ∧ p.1 ≤ R.xMax) ∧ (R.yMin ≤ p.2 ∧ p.2 ≤ R.yMax) := by rfl

/-- Every plane rectangle's open interior is contained in its closed box. -/
theorem interior_subset_closedBox (R : PlaneRect) : R.interior ⊆ R.closedBox :=
  fun _ hp ↦ ⟨⟨hp.1.1.le, hp.1.2.le⟩, ⟨hp.2.1.le, hp.2.2.le⟩⟩

/-- Two plane rectangles are non-overlapping if their open interiors are disjoint. -/
def NonOverlapping (R S : PlaneRect) : Prop :=
  Disjoint R.interior S.interior

/-- Definitional unfolding of `PlaneRect.NonOverlapping`. -/
lemma nonOverlapping_def (R S : PlaneRect) :
    R.NonOverlapping S = Disjoint R.interior S.interior := by rfl

/-- Two plane rectangles see each other horizontally if some horizontal line intersects both
open interiors. -/
def SeeHoriz (R S : PlaneRect) : Prop :=
  ∃ y : ℝ, y ∈ Set.Ioo R.yMin R.yMax ∧ y ∈ Set.Ioo S.yMin S.yMax

/-- Definitional unfolding of `PlaneRect.SeeHoriz`. -/
lemma seeHoriz_def (R S : PlaneRect) :
    R.SeeHoriz S = ∃ y : ℝ, y ∈ Set.Ioo R.yMin R.yMax ∧ y ∈ Set.Ioo S.yMin S.yMax := by rfl

/-- Two plane rectangles see each other vertically if some vertical line intersects both
open interiors. -/
def SeeVert (R S : PlaneRect) : Prop :=
  ∃ x : ℝ, x ∈ Set.Ioo R.xMin R.xMax ∧ x ∈ Set.Ioo S.xMin S.xMax

/-- Definitional unfolding of `PlaneRect.SeeVert`. -/
lemma seeVert_def (R S : PlaneRect) :
    R.SeeVert S = ∃ x : ℝ, x ∈ Set.Ioo R.xMin R.xMax ∧ x ∈ Set.Ioo S.xMin S.xMax := by rfl

/-- Two plane rectangles see each other if they see each other horizontally or vertically. -/
def See (R S : PlaneRect) : Prop :=
  R.SeeHoriz S ∨ R.SeeVert S

/-- Definitional unfolding of `PlaneRect.See`. -/
lemma see_def (R S : PlaneRect) :
    R.See S = (R.SeeHoriz S ∨ R.SeeVert S) := by rfl

/-- A rectangle `B` covers `R` if `R`'s closed box is contained in `B`'s closed box. -/
def Covers (B R : PlaneRect) : Prop :=
  R.closedBox ⊆ B.closedBox

/-- Definitional unfolding of `PlaneRect.Covers`. -/
lemma covers_def (B R : PlaneRect) :
    B.Covers R = (R.closedBox ⊆ B.closedBox) := by rfl

/-- Characterization of non-overlapping plane rectangles in terms of axis-aligned separation. -/
theorem nonOverlapping_iff (R S : PlaneRect) :
    R.NonOverlapping S ↔
      R.xMax ≤ S.xMin ∨ S.xMax ≤ R.xMin ∨ R.yMax ≤ S.yMin ∨ S.yMax ≤ R.yMin := by
  rw [nonOverlapping_def]
  constructor
  · intro hdisj
    by_contra! h
    rcases h with ⟨h1, h2, h3, h4⟩
    have hx : max R.xMin S.xMin < min R.xMax S.xMax :=
      lt_min (max_lt R.hx h1) (max_lt h2 S.hx)
    have hy : max R.yMin S.yMin < min R.yMax S.yMax :=
      lt_min (max_lt R.hy h3) (max_lt h4 S.hy)
    obtain ⟨x, hx1, hx2⟩ := exists_between hx
    obtain ⟨y, hy1, hy2⟩ := exists_between hy
    exact Set.disjoint_left.mp hdisj
      (show (x, y) ∈ R.interior from
        ⟨⟨(le_max_left _ _).trans_lt hx1, hx2.trans_le (min_le_left _ _)⟩,
         ⟨(le_max_left _ _).trans_lt hy1, hy2.trans_le (min_le_left _ _)⟩⟩)
      (show (x, y) ∈ S.interior from
        ⟨⟨(le_max_right _ _).trans_lt hx1, hx2.trans_le (min_le_right _ _)⟩,
         ⟨(le_max_right _ _).trans_lt hy1, hy2.trans_le (min_le_right _ _)⟩⟩)
  · intro hsep
    refine Set.disjoint_left.mpr fun p hpR hpS ↦ ?_
    rcases hpR with ⟨⟨hxR1, hxR2⟩, ⟨hyR1, hyR2⟩⟩
    rcases hpS with ⟨⟨hxS1, hxS2⟩, ⟨hyS1, hyS2⟩⟩
    rcases hsep with h | h | h | h <;> linarith

/-- Two plane rectangles see each other horizontally iff their open `y`-intervals intersect. -/
theorem seeHoriz_iff (R S : PlaneRect) :
    R.SeeHoriz S ↔ R.yMin < S.yMax ∧ S.yMin < R.yMax := by
  rw [seeHoriz_def]
  constructor
  · rintro ⟨y, ⟨h1, h2⟩, ⟨h3, h4⟩⟩
    exact ⟨h1.trans h4, h3.trans h2⟩
  · rintro ⟨h1, h2⟩
    have hlt : max R.yMin S.yMin < min R.yMax S.yMax :=
      lt_min (max_lt R.hy h2) (max_lt h1 S.hy)
    obtain ⟨y, hy1, hy2⟩ := exists_between hlt
    exact ⟨y, ⟨(le_max_left _ _).trans_lt hy1, hy2.trans_le (min_le_left _ _)⟩,
      ⟨(le_max_right _ _).trans_lt hy1, hy2.trans_le (min_le_right _ _)⟩⟩

/-- Two plane rectangles see each other vertically iff their open `x`-intervals intersect. -/
theorem seeVert_iff (R S : PlaneRect) :
    R.SeeVert S ↔ R.xMin < S.xMax ∧ S.xMin < R.xMax := by
  rw [seeVert_def]
  constructor
  · rintro ⟨x, ⟨h1, h2⟩, ⟨h3, h4⟩⟩
    exact ⟨h1.trans h4, h3.trans h2⟩
  · rintro ⟨h1, h2⟩
    have hlt : max R.xMin S.xMin < min R.xMax S.xMax :=
      lt_min (max_lt R.hx h2) (max_lt h1 S.hx)
    obtain ⟨x, hx1, hx2⟩ := exists_between hlt
    exact ⟨x, ⟨(le_max_left _ _).trans_lt hx1, hx2.trans_le (min_le_left _ _)⟩,
      ⟨(le_max_right _ _).trans_lt hx1, hx2.trans_le (min_le_right _ _)⟩⟩

/-- Coordinate characterization of horizontal or vertical visibility between plane rectangles. -/
theorem see_iff (R S : PlaneRect) :
    R.See S ↔ (R.yMin < S.yMax ∧ S.yMin < R.yMax) ∨ (R.xMin < S.xMax ∧ S.xMin < R.xMax) := by
  rw [see_def, seeHoriz_iff, seeVert_iff]

/-- Coordinate characterization of `B.Covers R`. -/
theorem covers_iff (B R : PlaneRect) :
    B.Covers R ↔ B.xMin ≤ R.xMin ∧ R.xMax ≤ B.xMax ∧ B.yMin ≤ R.yMin ∧ R.yMax ≤ B.yMax := by
  rw [covers_def]
  constructor
  · intro hcov
    have hlo : (R.xMin, R.yMin) ∈ B.closedBox :=
      hcov ⟨⟨le_rfl, R.hx.le⟩, ⟨le_rfl, R.hy.le⟩⟩
    have hhi : (R.xMax, R.yMax) ∈ B.closedBox :=
      hcov ⟨⟨R.hx.le, le_rfl⟩, ⟨R.hy.le, le_rfl⟩⟩
    exact ⟨hlo.1.1, hhi.1.2, hlo.2.1, hhi.2.2⟩
  · rintro ⟨hx1, hx2, hy1, hy2⟩ ⟨x, y⟩ ⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩
    exact ⟨⟨hx1.trans h1, h2.trans hx2⟩, ⟨hy1.trans h3, h4.trans hy2⟩⟩

/-- If `B` covers `R` and `B` is non-overlapping with `S`, then `R` is non-overlapping with `S`. -/
theorem NonOverlapping.of_covers_left {B R S : PlaneRect} (hcov : B.Covers R)
    (hno : B.NonOverlapping S) : R.NonOverlapping S := by
  rw [covers_iff] at hcov
  rw [nonOverlapping_iff] at hno ⊢
  rcases hno with h | h | h | h
  · left; linarith
  · right; left; linarith
  · right; right; left; linarith
  · right; right; right; linarith

/-- Symmetry of `PlaneRect.NonOverlapping`. -/
@[symm]
theorem NonOverlapping.symm {R S : PlaneRect} (h : R.NonOverlapping S) : S.NonOverlapping R :=
  Disjoint.symm h

/-- Symmetry of `PlaneRect.SeeHoriz`. -/
@[symm]
theorem SeeHoriz.symm {R S : PlaneRect} (h : R.SeeHoriz S) : S.SeeHoriz R := by
  rw [seeHoriz_iff] at h ⊢
  exact ⟨h.2, h.1⟩

/-- Symmetry of `PlaneRect.SeeVert`. -/
@[symm]
theorem SeeVert.symm {R S : PlaneRect} (h : R.SeeVert S) : S.SeeVert R := by
  rw [seeVert_iff] at h ⊢
  exact ⟨h.2, h.1⟩

/-- Symmetry of `PlaneRect.See`. -/
@[symm]
theorem See.symm {R S : PlaneRect} (h : R.See S) : S.See R :=
  h.elim (fun h1 ↦ Or.inl h1.symm) (fun h2 ↦ Or.inr h2.symm)

/-- Two non-overlapping plane rectangles cannot see each other both horizontally and vertically. -/
theorem not_seeVert_of_nonOverlapping_of_seeHoriz {R S : PlaneRect}
    (hno : R.NonOverlapping S) (hh : R.SeeHoriz S) : ¬ R.SeeVert S := by
  rw [nonOverlapping_iff] at hno
  rw [seeHoriz_iff] at hh
  rw [seeVert_iff]
  rintro ⟨h1, h2⟩
  rcases hno with h | h | h | h <;> linarith

/-- Orientation-preserving axis-aligned affine rescaling and translation
`(x, y) ↦ (ax·x + bx, ay·y + by)` for `ax, ay > 0`. -/
def affine (ax bx ay by_ : ℝ) (hax : 0 < ax) (hay : 0 < ay) (R : PlaneRect) : PlaneRect where
  xMin := ax * R.xMin + bx
  xMax := ax * R.xMax + bx
  yMin := ay * R.yMin + by_
  yMax := ay * R.yMax + by_
  hx := by linarith [mul_lt_mul_of_pos_left R.hx hax]
  hy := by linarith [mul_lt_mul_of_pos_left R.hy hay]

@[simp]
lemma affine_xMin (ax bx ay by_ : ℝ) (hax : 0 < ax) (hay : 0 < ay) (R : PlaneRect) :
    (R.affine ax bx ay by_ hax hay).xMin = ax * R.xMin + bx := by rfl

@[simp]
lemma affine_xMax (ax bx ay by_ : ℝ) (hax : 0 < ax) (hay : 0 < ay) (R : PlaneRect) :
    (R.affine ax bx ay by_ hax hay).xMax = ax * R.xMax + bx := by rfl

@[simp]
lemma affine_yMin (ax bx ay by_ : ℝ) (hax : 0 < ax) (hay : 0 < ay) (R : PlaneRect) :
    (R.affine ax bx ay by_ hax hay).yMin = ay * R.yMin + by_ := by rfl

@[simp]
lemma affine_yMax (ax bx ay by_ : ℝ) (hax : 0 < ax) (hay : 0 < ay) (R : PlaneRect) :
    (R.affine ax bx ay by_ hax hay).yMax = ay * R.yMax + by_ := by rfl

/-- Positive axis-aligned affine transformations preserve `NonOverlapping`. -/
theorem nonOverlapping_affine_iff {ax bx ay by_ : ℝ} (hax : 0 < ax) (hay : 0 < ay)
    (R S : PlaneRect) :
    (R.affine ax bx ay by_ hax hay).NonOverlapping (S.affine ax bx ay by_ hax hay) ↔
      R.NonOverlapping S := by
  simp only [nonOverlapping_iff, affine_xMin, affine_xMax, affine_yMin, affine_yMax]
  constructor <;> rintro (h | h | h | h)
  · left; nlinarith
  · right; left; nlinarith
  · right; right; left; nlinarith
  · right; right; right; nlinarith
  · left; nlinarith
  · right; left; nlinarith
  · right; right; left; nlinarith
  · right; right; right; nlinarith

/-- Positive axis-aligned affine transformations preserve `SeeHoriz`. -/
theorem seeHoriz_affine_iff {ax bx ay by_ : ℝ} (hax : 0 < ax) (hay : 0 < ay)
    (R S : PlaneRect) :
    (R.affine ax bx ay by_ hax hay).SeeHoriz (S.affine ax bx ay by_ hax hay) ↔
      R.SeeHoriz S := by
  simp only [seeHoriz_iff, affine_yMin, affine_yMax]
  exact ⟨fun ⟨h1, h2⟩ ↦ ⟨by nlinarith, by nlinarith⟩,
    fun ⟨h1, h2⟩ ↦ ⟨by nlinarith, by nlinarith⟩⟩

/-- Positive axis-aligned affine transformations preserve `SeeVert`. -/
theorem seeVert_affine_iff {ax bx ay by_ : ℝ} (hax : 0 < ax) (hay : 0 < ay)
    (R S : PlaneRect) :
    (R.affine ax bx ay by_ hax hay).SeeVert (S.affine ax bx ay by_ hax hay) ↔
      R.SeeVert S := by
  simp only [seeVert_iff, affine_xMin, affine_xMax]
  exact ⟨fun ⟨h1, h2⟩ ↦ ⟨by nlinarith, by nlinarith⟩,
    fun ⟨h1, h2⟩ ↦ ⟨by nlinarith, by nlinarith⟩⟩

/-- Positive axis-aligned affine transformations preserve `See`. -/
theorem see_affine_iff {ax bx ay by_ : ℝ} (hax : 0 < ax) (hay : 0 < ay)
    (R S : PlaneRect) :
    (R.affine ax bx ay by_ hax hay).See (S.affine ax bx ay by_ hax hay) ↔ R.See S := by
  rw [see_def, see_def, seeHoriz_affine_iff, seeVert_affine_iff]

/-- Quarter-turn rotation `(x, y) ↦ (-y, x)` swapping horizontal and vertical visibility. -/
def rot90 (R : PlaneRect) : PlaneRect where
  xMin := -R.yMax
  xMax := -R.yMin
  yMin := R.xMin
  yMax := R.xMax
  hx := neg_lt_neg R.hy
  hy := R.hx

@[simp] lemma rot90_xMin (R : PlaneRect) : R.rot90.xMin = -R.yMax := by rfl
@[simp] lemma rot90_xMax (R : PlaneRect) : R.rot90.xMax = -R.yMin := by rfl
@[simp] lemma rot90_yMin (R : PlaneRect) : R.rot90.yMin = R.xMin := by rfl
@[simp] lemma rot90_yMax (R : PlaneRect) : R.rot90.yMax = R.xMax := by rfl

/-- Quarter-turn rotation preserves `NonOverlapping`. -/
theorem nonOverlapping_rot90_iff (R S : PlaneRect) :
    R.rot90.NonOverlapping S.rot90 ↔ R.NonOverlapping S := by
  simp only [nonOverlapping_iff, rot90_xMin, rot90_xMax, rot90_yMin, rot90_yMax]
  constructor <;> rintro (h | h | h | h)
  · right; right; right; linarith
  · right; right; left; linarith
  · left; linarith
  · right; left; linarith
  · right; right; left; linarith
  · right; right; right; linarith
  · right; left; linarith
  · left; linarith

/-- Quarter-turn rotation converts `SeeHoriz` into `SeeVert`. -/
theorem seeHoriz_rot90_iff (R S : PlaneRect) :
    R.rot90.SeeHoriz S.rot90 ↔ R.SeeVert S := by
  simp only [seeHoriz_iff, seeVert_iff, rot90_yMin, rot90_yMax]

/-- Quarter-turn rotation converts `SeeVert` into `SeeHoriz`. -/
theorem seeVert_rot90_iff (R S : PlaneRect) :
    R.rot90.SeeVert S.rot90 ↔ R.SeeHoriz S := by
  simp only [seeVert_iff, seeHoriz_iff, rot90_xMin, rot90_xMax]
  exact ⟨fun ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩,
    fun ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩⟩

/-- Quarter-turn rotation preserves `See`. -/
theorem see_rot90_iff (R S : PlaneRect) :
    R.rot90.See S.rot90 ↔ R.See S := by
  rw [see_def, see_def, seeHoriz_rot90_iff, seeVert_rot90_iff, or_comm]

end PlaneRect

/-! ### Plane TRVGs, opaque RVGs, and bounding boxes -/

/-- The transparent rectangle visibility graph induced by a family of plane rectangles. -/
def trvgGraph {V : Type*} (rect : V → PlaneRect) : SimpleGraph V where
  Adj u v := u ≠ v ∧ (rect u).See (rect v)
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

/-- Definitional unfolding of adjacency in `trvgGraph`. -/
@[simp]
theorem trvgGraph_adj {V : Type*} {rect : V → PlaneRect} {u v : V} :
    (trvgGraph rect).Adj u v ↔ u ≠ v ∧ (rect u).See (rect v) := by rfl

/-- A simple graph `G` is a *transparent rectangle visibility graph (TRVG)* if its vertices can be
represented by pairwise non-overlapping axis-parallel rectangles in `ℝ²` such that distinct
vertices are adjacent iff their rectangles see each other horizontally or vertically. -/
def IsTRVG {V : Type*} (G : SimpleGraph V) : Prop :=
  ∃ rect : V → PlaneRect, Pairwise (fun u v ↦ (rect u).NonOverlapping (rect v)) ∧ G = trvgGraph rect

/-- Definitional unfolding of `IsTRVG`. -/
lemma isTRVG_def {V : Type*} (G : SimpleGraph V) :
    IsTRVG G = ∃ rect : V → PlaneRect,
      Pairwise (fun u v ↦ (rect u).NonOverlapping (rect v)) ∧ G = trvgGraph rect := by rfl

/-- Unobstructed horizontal visibility for classical opaque rectangle visibility graphs (RVGs):
there exists a horizontal segment between interior points of `rect u` and `rect v` disjoint from
the closed box of every other rectangle `rect w`. -/
def RvgSeeHoriz {V : Type*} (rect : V → PlaneRect) (u v : V) : Prop :=
  ∃ (x₁ x₂ y : ℝ), (x₁, y) ∈ (rect u).interior ∧ (x₂, y) ∈ (rect v).interior ∧
    ∀ w : V, w ≠ u → w ≠ v →
      Disjoint (Set.Icc (min x₁ x₂) (max x₁ x₂) ×ˢ ({y} : Set ℝ)) (rect w).closedBox

/-- Unobstructed vertical visibility for classical opaque rectangle visibility graphs (RVGs):
there exists a vertical segment between interior points of `rect u` and `rect v` disjoint from
the closed box of every other rectangle `rect w`. -/
def RvgSeeVert {V : Type*} (rect : V → PlaneRect) (u v : V) : Prop :=
  ∃ (x y₁ y₂ : ℝ), (x, y₁) ∈ (rect u).interior ∧ (x, y₂) ∈ (rect v).interior ∧
    ∀ w : V, w ≠ u → w ≠ v →
      Disjoint (({x} : Set ℝ) ×ˢ Set.Icc (min y₁ y₂) (max y₁ y₂)) (rect w).closedBox

private lemma rvgSeeHoriz_symm {V : Type*} {rect : V → PlaneRect} {u v : V}
    (h : RvgSeeHoriz rect u v) : RvgSeeHoriz rect v u := by
  rcases h with ⟨x₁, x₂, y, hu, hv, hdisj⟩
  refine ⟨x₂, x₁, y, hv, hu, fun w hwu hwv ↦ ?_⟩
  rw [min_comm, max_comm]
  exact hdisj w hwv hwu

private lemma rvgSeeVert_symm {V : Type*} {rect : V → PlaneRect} {u v : V}
    (h : RvgSeeVert rect u v) : RvgSeeVert rect v u := by
  rcases h with ⟨x, y₁, y₂, hu, hv, hdisj⟩
  refine ⟨x, y₂, y₁, hv, hu, fun w hwu hwv ↦ ?_⟩
  rw [min_comm, max_comm]
  exact hdisj w hwv hwu

/-- The classical opaque *rectangle visibility graph (RVG)* induced by a family of plane
rectangles (`TRVGs.tex:86–88`). -/
def rvgGraph {V : Type*} (rect : V → PlaneRect) : SimpleGraph V where
  Adj u v := u ≠ v ∧ (RvgSeeHoriz rect u v ∨ RvgSeeVert rect u v)
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm, h.2.elim (Or.inl ∘ rvgSeeHoriz_symm) (Or.inr ∘ rvgSeeVert_symm)⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

/-- Definitional unfolding of adjacency in `rvgGraph`. -/
@[simp]
theorem rvgGraph_adj {V : Type*} {rect : V → PlaneRect} {u v : V} :
    (rvgGraph rect).Adj u v ↔ u ≠ v ∧ (RvgSeeHoriz rect u v ∨ RvgSeeVert rect u v) := by rfl

/-- A simple graph `G` is a classical opaque *rectangle visibility graph (RVG)* if its vertices
can be represented by pairwise non-overlapping axis-parallel rectangles in `ℝ²` with unobstructed
horizontal or vertical visibility. -/
def IsRVG {V : Type*} (G : SimpleGraph V) : Prop :=
  ∃ rect : V → PlaneRect, Pairwise (fun u v ↦ (rect u).NonOverlapping (rect v)) ∧ G = rvgGraph rect

/-- Definitional unfolding of `IsRVG`. -/
lemma isRVG_def {V : Type*} (G : SimpleGraph V) :
    IsRVG G = ∃ rect : V → PlaneRect,
      Pairwise (fun u v ↦ (rect u).NonOverlapping (rect v)) ∧ G = rvgGraph rect := by rfl

/-- A rectangle `B` is a *bounding box* of `U ⊆ V` for a plane rectangle representation `rect` if
`B` covers `rect u` for all `u ∈ U` and is non-overlapping with `rect v` for all `v ∉ U`
(`TRVGs.tex:185`). -/
def IsBoundingBox {V : Type*} (rect : V → PlaneRect) (U : Set V) (B : PlaneRect) : Prop :=
  (∀ u ∈ U, B.Covers (rect u)) ∧ (∀ v ∉ U, B.NonOverlapping (rect v))

/-- Definitional unfolding of `IsBoundingBox`. -/
lemma isBoundingBox_def {V : Type*} (rect : V → PlaneRect) (U : Set V) (B : PlaneRect) :
    IsBoundingBox rect U B =
      ((∀ u ∈ U, B.Covers (rect u)) ∧ (∀ v ∉ U, B.NonOverlapping (rect v))) := by rfl

/-- Every nonempty finite plane rectangle configuration admits a bounding box covering
`Set.univ`. -/
theorem exists_isBoundingBox_univ_of_finite {V : Type*} [Finite V] [Nonempty V]
    (rect : V → PlaneRect) : ∃ B : PlaneRect, IsBoundingBox rect Set.univ B := by
  cases nonempty_fintype V
  obtain ⟨v₀⟩ := ‹Nonempty V›
  let xmin := Finset.univ.inf' Finset.univ_nonempty (fun v ↦ (rect v).xMin)
  let xmax := Finset.univ.sup' Finset.univ_nonempty (fun v ↦ (rect v).xMax)
  let ymin := Finset.univ.inf' Finset.univ_nonempty (fun v ↦ (rect v).yMin)
  let ymax := Finset.univ.sup' Finset.univ_nonempty (fun v ↦ (rect v).yMax)
  have hx : xmin < xmax :=
    (Finset.inf'_le (fun v ↦ (rect v).xMin) (Finset.mem_univ v₀)).trans_lt
      ((rect v₀).hx.trans_le (Finset.le_sup' (fun v ↦ (rect v).xMax) (Finset.mem_univ v₀)))
  have hy : ymin < ymax :=
    (Finset.inf'_le (fun v ↦ (rect v).yMin) (Finset.mem_univ v₀)).trans_lt
      ((rect v₀).hy.trans_le (Finset.le_sup' (fun v ↦ (rect v).yMax) (Finset.mem_univ v₀)))
  refine ⟨⟨xmin, xmax, ymin, ymax, hx, hy⟩, fun u _ ↦ ?_, fun v hv ↦ absurd (Set.mem_univ v) hv⟩
  rw [PlaneRect.covers_iff]
  exact ⟨Finset.inf'_le (fun w ↦ (rect w).xMin) (Finset.mem_univ u),
    Finset.le_sup' (fun w ↦ (rect w).xMax) (Finset.mem_univ u),
    Finset.inf'_le (fun w ↦ (rect w).yMin) (Finset.mem_univ u),
    Finset.le_sup' (fun w ↦ (rect w).yMax) (Finset.mem_univ u)⟩

/-- `IsTRVG` is preserved backwards along graph isomorphisms. -/
theorem IsTRVG.of_iso {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) (hH : IsTRVG H) : IsTRVG G := by
  rcases hH with ⟨rect, hno, rfl⟩
  refine ⟨rect ∘ e, fun u v huv ↦ hno (e.injective.ne huv), ?_⟩
  ext u v
  rw [← e.map_adj_iff, trvgGraph_adj, trvgGraph_adj]
  simp [e.injective.ne_iff]

/-- Graph isomorphisms preserve `IsTRVG`. -/
theorem Iso.isTRVG_iff {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) :
    IsTRVG G ↔ IsTRVG H :=
  ⟨fun h ↦ h.of_iso e.symm, fun h ↦ h.of_iso e⟩

/-- Every induced subgraph (embedded via `G ↪g H`) of a TRVG is a TRVG. -/
theorem IsTRVG.of_embedding {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (f : G ↪g H) (hH : IsTRVG H) : IsTRVG G := by
  rcases hH with ⟨rect, hno, rfl⟩
  refine ⟨rect ∘ f, fun u v huv ↦ hno (f.injective.ne huv), ?_⟩
  ext u v
  rw [← f.map_adj_iff, trvgGraph_adj, trvgGraph_adj]
  simp [f.injective.ne_iff]

/-- Every induced subgraph `G.induce U` of a TRVG is a TRVG (`TRVGs.tex:128`). -/
theorem IsTRVG.induce {V : Type*} {G : SimpleGraph V} (hG : IsTRVG G) (U : Set V) :
    IsTRVG (G.induce U) :=
  hG.of_embedding (Embedding.induce U)

/-- Equivalent formulation of `IsTRVG` up to graph isomorphism. -/
theorem isTRVG_iff_exists_iso.{u} {V : Type u} (G : SimpleGraph V) :
    IsTRVG G ↔ ∃ (W : Type u) (rect : W → PlaneRect),
      Pairwise (fun u v ↦ (rect u).NonOverlapping (rect v)) ∧ Nonempty (G ≃g trvgGraph rect) := by
  constructor
  · rintro ⟨rect, hno, rfl⟩
    exact ⟨V, rect, hno, ⟨Iso.refl⟩⟩
  · rintro ⟨W, rect, hno, ⟨e⟩⟩
    exact IsTRVG.of_iso e ⟨rect, hno, rfl⟩

/-- Concrete Figure 1 configuration (`\label{fig:trvgandrvg}`, `TRVGs.tex:102–126`): three
collinear unit squares `[0,1]×[0,1]`, `[1,2]×[0,1]`, `[2,3]×[0,1]` illustrating the difference
between a TRVG (`K₃`) and an RVG (`P₃`). -/
def fig1Rect : Fin 3 → PlaneRect
  | ⟨0, _⟩ => ⟨0, 1, 0, 1, zero_lt_one, zero_lt_one⟩
  | ⟨1, _⟩ => ⟨1, 2, 0, 1, by norm_num, zero_lt_one⟩
  | ⟨2, _⟩ => ⟨2, 3, 0, 1, by norm_num, zero_lt_one⟩

/-- Pairwise non-overlapping property of `fig1Rect`. -/
theorem pairwise_nonOverlapping_fig1Rect :
    Pairwise (fun i j ↦ (fig1Rect i).NonOverlapping (fig1Rect j)) := by
  intro i j hij
  fin_cases i <;> fin_cases j <;> simp_all [fig1Rect, PlaneRect.nonOverlapping_iff]

/-- In Figure 1, the induced TRVG is the complete graph `K₃`. -/
theorem trvgGraph_fig1Rect : trvgGraph fig1Rect = ⊤ := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [trvgGraph_adj, fig1Rect, PlaneRect.see_iff]

/-- In Figure 1, adjacent squares `0` and `1` see each other in the opaque RVG, whereas the middle
square `1` blocks `0` from seeing `2`. -/
theorem rvgGraph_fig1Rect_adj_zero_one_and_not_zero_two :
    (rvgGraph fig1Rect).Adj 0 1 ∧ (rvgGraph fig1Rect).Adj 1 2 ∧
      ¬ (rvgGraph fig1Rect).Adj 0 2 := by
  refine ⟨⟨by decide, Or.inl ?_⟩, ⟨by decide, Or.inl ?_⟩, ?_⟩
  · refine ⟨1 / 2, 3 / 2, 1 / 2, ?_, ?_, fun w hw0 hw1 ↦ ?_⟩
    · simp [fig1Rect]; norm_num
    · simp [fig1Rect]; norm_num
    · fin_cases w
      · exact absurd rfl hw0
      · exact absurd rfl hw1
      · refine Set.disjoint_left.mpr fun p hp1 hp2 ↦ ?_
        simp only [Set.mem_prod, Set.mem_Icc, Set.mem_singleton_iff, fig1Rect,
          PlaneRect.mem_closedBox] at hp1 hp2
        have : max (1 / 2 : ℝ) (3 / 2) = 3 / 2 := by norm_num
        linarith
  · refine ⟨3 / 2, 5 / 2, 1 / 2, ?_, ?_, fun w hw1 hw2 ↦ ?_⟩
    · simp [fig1Rect]; norm_num
    · simp [fig1Rect]; norm_num
    · fin_cases w
      · refine Set.disjoint_left.mpr fun p hp1 hp2 ↦ ?_
        simp only [Set.mem_prod, Set.mem_Icc, Set.mem_singleton_iff, fig1Rect,
          PlaneRect.mem_closedBox] at hp1 hp2
        have : min (3 / 2 : ℝ) (5 / 2) = 3 / 2 := by norm_num
        linarith
      · exact absurd rfl hw1
      · exact absurd rfl hw2
  · rintro ⟨_, hh | hv⟩
    · rcases hh with ⟨x₁, x₂, y, hx1, hx2, hdisj⟩
      simp only [fig1Rect, PlaneRect.mem_interior] at hx1 hx2
      have hmid : ((3 / 2 : ℝ), y) ∈ Set.Icc (min x₁ x₂) (max x₁ x₂) ×ˢ ({y} : Set ℝ) := by
        refine ⟨⟨?_, ?_⟩, rfl⟩
        · exact (min_le_left _ _).trans (by linarith)
        · exact (by linarith : (3 / 2 : ℝ) ≤ x₂).trans (le_max_right _ _)
      have hbox : ((3 / 2 : ℝ), y) ∈ (fig1Rect 1).closedBox := by
        simp only [fig1Rect, PlaneRect.mem_closedBox]
        exact ⟨⟨by norm_num, by norm_num⟩, ⟨hx1.2.1.le, hx1.2.2.le⟩⟩
      exact Set.disjoint_left.mp (hdisj 1 (by decide) (by decide)) hmid hbox
    · rcases hv with ⟨x, y₁, y₂, hx1, hx2, _⟩
      simp only [fig1Rect, PlaneRect.mem_interior] at hx1 hx2
      linarith

private lemma exists_mem_Ioo_notMem_finite {a b : ℝ} (hab : a < b) {S : Set ℝ} (hS : S.Finite) :
    ∃ t ∈ Set.Ioo a b, t ∉ S := by
  by_contra! hsub
  exact Set.Infinite.not_finite (Set.Ioo_infinite hab) (hS.subset hsub)

/-- Section 5 opening observation (`TRVGs.tex:763`): every finite triangle-free TRVG is also a
classical opaque RVG (indeed realized by the very same rectangle representation). -/
theorem IsTRVG.isRVG_of_cliqueFree_three {V : Type*} [Finite V] {G : SimpleGraph V}
    (hcf : G.CliqueFree 3) (hG : IsTRVG G) : IsRVG G := by
  rcases hG with ⟨rect, hno, rfl⟩
  refine ⟨rect, hno, ?_⟩
  ext u v
  rw [trvgGraph_adj, rvgGraph_adj]
  refine ⟨fun ⟨huv, hsee⟩ ↦ ⟨huv, ?_⟩, fun ⟨huv, hrvg⟩ ↦ ⟨huv, ?_⟩⟩
  · rcases hsee with hh | hv
    · left
      rw [PlaneRect.seeHoriz_iff] at hh
      have hlt : max (rect u).yMin (rect v).yMin < min (rect u).yMax (rect v).yMax :=
        lt_min (max_lt (rect u).hy hh.2) (max_lt hh.1 (rect v).hy)
      let S : Set ℝ := (fun w : V ↦ (rect w).yMin) '' Set.univ ∪
        (fun w : V ↦ (rect w).yMax) '' Set.univ
      have hS : S.Finite := (Set.finite_univ.image _).union (Set.finite_univ.image _)
      obtain ⟨y, ⟨hy1, hy2⟩, hyS⟩ := exists_mem_Ioo_notMem_finite hlt hS
      have hyu : y ∈ Set.Ioo (rect u).yMin (rect u).yMax :=
        ⟨(le_max_left _ _).trans_lt hy1, hy2.trans_le (min_le_left _ _)⟩
      have hyv : y ∈ Set.Ioo (rect v).yMin (rect v).yMax :=
        ⟨(le_max_right _ _).trans_lt hy1, hy2.trans_le (min_le_right _ _)⟩
      refine ⟨((rect u).xMin + (rect u).xMax) / 2, ((rect v).xMin + (rect v).xMax) / 2, y,
        ⟨⟨by linarith [(rect u).hx], by linarith [(rect u).hx]⟩, hyu⟩,
        ⟨⟨by linarith [(rect v).hx], by linarith [(rect v).hx]⟩, hyv⟩,
        fun w hwu hwv ↦ Set.disjoint_left.mpr fun p hp1 hp2 ↦ ?_⟩
      have hpy : p.2 = y := hp1.2
      have hyw_closed : y ∈ Set.Icc (rect w).yMin (rect w).yMax := hpy ▸ hp2.2
      have hyw_ne_min : y ≠ (rect w).yMin := fun h ↦
        hyS (Or.inl ⟨w, Set.mem_univ w, h.symm⟩)
      have hyw_ne_max : y ≠ (rect w).yMax := fun h ↦
        hyS (Or.inr ⟨w, Set.mem_univ w, h.symm⟩)
      have hyw : y ∈ Set.Ioo (rect w).yMin (rect w).yMax :=
        ⟨lt_of_le_of_ne hyw_closed.1 hyw_ne_min.symm,
         lt_of_le_of_ne hyw_closed.2 hyw_ne_max⟩
      classical
      have hclq : (trvgGraph rect).IsNClique 3 ({u, v, w} : Finset V) := by
        rw [isNClique_iff]
        refine ⟨?_, ?_⟩
        · intro a ha b hb hab
          rw [trvgGraph_adj]
          refine ⟨hab, Or.inl ?_⟩
          simp only [Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at ha hb
          rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl
          all_goals first | exact absurd rfl hab | exact ⟨y, by assumption, by assumption⟩
        · rw [Finset.card_insert_of_notMem (by simp [huv, hwu.symm]),
            Finset.card_insert_of_notMem (by simp [hwv.symm]), Finset.card_singleton]
      exact hcf _ hclq
    · right
      rw [PlaneRect.seeVert_iff] at hv
      have hlt : max (rect u).xMin (rect v).xMin < min (rect u).xMax (rect v).xMax :=
        lt_min (max_lt (rect u).hx hv.2) (max_lt hv.1 (rect v).hx)
      let S : Set ℝ := (fun w : V ↦ (rect w).xMin) '' Set.univ ∪
        (fun w : V ↦ (rect w).xMax) '' Set.univ
      have hS : S.Finite := (Set.finite_univ.image _).union (Set.finite_univ.image _)
      obtain ⟨x, ⟨hx1, hx2⟩, hxS⟩ := exists_mem_Ioo_notMem_finite hlt hS
      have hxu : x ∈ Set.Ioo (rect u).xMin (rect u).xMax :=
        ⟨(le_max_left _ _).trans_lt hx1, hx2.trans_le (min_le_left _ _)⟩
      have hxv : x ∈ Set.Ioo (rect v).xMin (rect v).xMax :=
        ⟨(le_max_right _ _).trans_lt hx1, hx2.trans_le (min_le_right _ _)⟩
      refine ⟨x, ((rect u).yMin + (rect u).yMax) / 2, ((rect v).yMin + (rect v).yMax) / 2,
        ⟨hxu, ⟨by linarith [(rect u).hy], by linarith [(rect u).hy]⟩⟩,
        ⟨hxv, ⟨by linarith [(rect v).hy], by linarith [(rect v).hy]⟩⟩,
        fun w hwu hwv ↦ Set.disjoint_left.mpr fun p hp1 hp2 ↦ ?_⟩
      have hpx : p.1 = x := hp1.1
      have hxw_closed : x ∈ Set.Icc (rect w).xMin (rect w).xMax := hpx ▸ hp2.1
      have hxw_ne_min : x ≠ (rect w).xMin := fun h ↦
        hxS (Or.inl ⟨w, Set.mem_univ w, h.symm⟩)
      have hxw_ne_max : x ≠ (rect w).xMax := fun h ↦
        hxS (Or.inr ⟨w, Set.mem_univ w, h.symm⟩)
      have hxw : x ∈ Set.Ioo (rect w).xMin (rect w).xMax :=
        ⟨lt_of_le_of_ne hxw_closed.1 hxw_ne_min.symm,
         lt_of_le_of_ne hxw_closed.2 hxw_ne_max⟩
      classical
      have hclq : (trvgGraph rect).IsNClique 3 ({u, v, w} : Finset V) := by
        rw [isNClique_iff]
        refine ⟨?_, ?_⟩
        · intro a ha b hb hab
          rw [trvgGraph_adj]
          refine ⟨hab, Or.inr ?_⟩
          simp only [Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at ha hb
          rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl
          all_goals first | exact absurd rfl hab | exact ⟨x, by assumption, by assumption⟩
        · rw [Finset.card_insert_of_notMem (by simp [huv, hwu.symm]),
            Finset.card_insert_of_notMem (by simp [hwv.symm]), Finset.card_singleton]
      exact hcf _ hclq
  · rcases hrvg with ⟨_, _, y, hu, hv, _⟩ | ⟨x, _, _, hu, hv, _⟩
    · exact Or.inl ⟨y, hu.2, hv.2⟩
    · exact Or.inr ⟨x, hu.1, hv.1⟩

/-- Every finite empty graph `⊥` is a TRVG (placing vertices strictly diagonally). -/
theorem isTRVG_bot_of_finite {V : Type*} [Finite V] : IsTRVG (⊥ : SimpleGraph V) := by
  cases nonempty_fintype V
  let e := Fintype.equivFin V
  let rect : Fin (Fintype.card V) → PlaneRect := fun k ↦
    ⟨k.1, (k.1 : ℝ) + 1, k.1, (k.1 : ℝ) + 1, by linarith, by linarith⟩
  refine ⟨rect ∘ e, fun u v huv ↦ ?_, ?_⟩
  · have hne : (e u).1 ≠ (e v).1 := Fin.val_ne_of_ne (e.injective.ne huv)
    simp only [Function.comp_apply, PlaneRect.nonOverlapping_iff, rect]
    rcases lt_or_gt_of_ne hne with h | h
    · left; exact_mod_cast Nat.succ_le_of_lt h
    · right; left; exact_mod_cast Nat.succ_le_of_lt h
  · ext u v
    simp only [bot_adj, trvgGraph_adj, Function.comp_apply, PlaneRect.see_iff, rect, false_iff,
      not_and]
    intro huv
    have hne : (e u).1 ≠ (e v).1 := Fin.val_ne_of_ne (e.injective.ne huv)
    rcases lt_or_gt_of_ne hne with h | h
    · have hle : ((e u).1 : ℝ) + 1 ≤ (e v).1 := by exact_mod_cast Nat.succ_le_of_lt h
      push Not; exact ⟨fun _ ↦ by linarith, fun _ ↦ by linarith⟩
    · have hle : ((e v).1 : ℝ) + 1 ≤ (e u).1 := by exact_mod_cast Nat.succ_le_of_lt h
      push Not; exact ⟨fun h' ↦ by linarith, fun h' ↦ by linarith⟩

/-- Every finite complete graph `⊤` is a TRVG (stacking horizontal strips `[0,1]×[k, k+1]`). -/
theorem isTRVG_top_of_finite {V : Type*} [Finite V] : IsTRVG (⊤ : SimpleGraph V) := by
  cases nonempty_fintype V
  let e := Fintype.equivFin V
  let rect : Fin (Fintype.card V) → PlaneRect := fun k ↦
    ⟨0, 1, k.1, (k.1 : ℝ) + 1, zero_lt_one, by linarith⟩
  refine ⟨rect ∘ e, fun u v huv ↦ ?_, ?_⟩
  · have hne : (e u).1 ≠ (e v).1 := Fin.val_ne_of_ne (e.injective.ne huv)
    simp only [Function.comp_apply, PlaneRect.nonOverlapping_iff, rect]
    rcases lt_or_gt_of_ne hne with h | h
    · right; right; left; exact_mod_cast Nat.succ_le_of_lt h
    · right; right; right; exact_mod_cast Nat.succ_le_of_lt h
  · ext u v
    simp only [top_adj, trvgGraph_adj, Function.comp_apply, PlaneRect.see_iff, rect]
    exact ⟨fun huv ↦ ⟨huv, Or.inr ⟨zero_lt_one, zero_lt_one⟩⟩, fun h ↦ h.1⟩


end Papers.arxiv_2506_14522
