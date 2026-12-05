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

public import PaperLib.Probability.Independence.DependencyGraph
public import Mathlib.Combinatorics.SimpleGraph.CycleGraph
public import Mathlib.Topology.Instances.AddCircle.Defs
public import Papers.arxiv_2506_14522.Defs

import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Tactic.Linarith

/-!
# Torus TRVG Definitions and Power-of-Cycle Distance API

Axis-parallel rectangles and transparent rectangle visibility graphs on the flat torus
$\mathbb{T}^2 = (\mathbb{R}/\mathbb{Z})^2$, rescaling of finite plane TRVGs into torus TRVGs, and
exact shortest-path / cyclic-distance characterizations of powers of cycles `cyclePower` and their
complements `cyclePowerCompl`, following `TRVGs.tex`
(`arXiv:2506.14522`).

## Main declarations

- **Torus rectangles and torus TRVGs**: `torusArc`, `TorusRect`, `TorusRect.NonOverlapping`,
  `TorusRect.SeeHoriz`, `TorusRect.SeeVert`, `TorusRect.See`, `TorusRect.swap`, `torusTrvgGraph`,
  `IsTorusTRVG`, `IsTorusTRVG.of_iso`, `IsTorusTRVG.of_embedding`, `IsTorusTRVG.induce`,
  `IsTRVG.isTorusTRVG`.
- **Powers of cycles and complements**: `cyclicDist`, `edist_cycleGraph`, `cyclePower`,
  `cyclePowerCompl`, `cyclePower_adj`, `cyclePowerCompl_adj`, `cyclePower_eq_top_of_le`,
  `cyclePowerCompl_eq_bot_of_le`.

## Source correspondence

Corresponds to Section 1 (`\section{Introduction}`), Section 5 torus preliminaries
(`\section{Bipartite Graph}`), and Section 6 definitions (`\section{Power of Cycle}`) of
`TRVGs.tex` (`arXiv:2506.14522`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2506_14522

open SimpleGraph


/-- The open arc `{[t] ∈ ℝ/ℤ | a < t < a + w}` on `AddCircle (1 : ℝ)`. -/
def torusArc (a w : ℝ) : Set (AddCircle (1 : ℝ)) :=
  QuotientAddGroup.mk '' Set.Ioo a (a + w)

/-- Definitional unfolding of `torusArc`. -/
lemma torusArc_def (a w : ℝ) :
    torusArc a w = QuotientAddGroup.mk '' Set.Ioo a (a + w) := by rfl

/-- A proper axis-parallel rectangle on the flat torus `(ℝ/ℤ)²` of width `w ∈ (0, 1)` and
height `h ∈ (0, 1)`. -/
@[ext]
structure TorusRect where
  /-- Left coordinate representative in `ℝ`. -/
  x0 : ℝ
  /-- Horizontal width in `(0, 1)`. -/
  w : ℝ
  /-- Bottom coordinate representative in `ℝ`. -/
  y0 : ℝ
  /-- Vertical height in `(0, 1)`. -/
  h : ℝ
  /-- Positive width. -/
  hw_pos : 0 < w
  /-- Width strictly less than the torus period `1`. -/
  hw_lt : w < 1
  /-- Positive height. -/
  hh_pos : 0 < h
  /-- Height strictly less than the torus period `1`. -/
  hh_lt : h < 1

namespace TorusRect

/-- The open interior `torusArc x0 w ×ˢ torusArc y0 h` of a torus rectangle on `(ℝ/ℤ)²`. -/
def interior (R : TorusRect) : Set (AddCircle (1 : ℝ) × AddCircle (1 : ℝ)) :=
  torusArc R.x0 R.w ×ˢ torusArc R.y0 R.h

/-- Definitional unfolding of `TorusRect.interior`. -/
lemma interior_def (R : TorusRect) :
    R.interior = torusArc R.x0 R.w ×ˢ torusArc R.y0 R.h := by rfl

/-- Two torus rectangles are non-overlapping if their open interiors are disjoint. -/
def NonOverlapping (R S : TorusRect) : Prop :=
  Disjoint R.interior S.interior

/-- Definitional unfolding of `TorusRect.NonOverlapping`. -/
lemma nonOverlapping_def (R S : TorusRect) :
    R.NonOverlapping S = Disjoint R.interior S.interior := by rfl

/-- Two torus rectangles see each other horizontally if some horizontal closed geodesic
`y = y*` intersects both open interiors. -/
def SeeHoriz (R S : TorusRect) : Prop :=
  ¬ Disjoint (torusArc R.y0 R.h) (torusArc S.y0 S.h)

/-- Definitional unfolding of `TorusRect.SeeHoriz`. -/
lemma seeHoriz_def (R S : TorusRect) :
    R.SeeHoriz S = ¬ Disjoint (torusArc R.y0 R.h) (torusArc S.y0 S.h) := by rfl

/-- Two torus rectangles see each other vertically if some vertical closed geodesic
`x = x*` intersects both open interiors. -/
def SeeVert (R S : TorusRect) : Prop :=
  ¬ Disjoint (torusArc R.x0 R.w) (torusArc S.x0 S.w)

/-- Definitional unfolding of `TorusRect.SeeVert`. -/
lemma seeVert_def (R S : TorusRect) :
    R.SeeVert S = ¬ Disjoint (torusArc R.x0 R.w) (torusArc S.x0 S.w) := by rfl

/-- Two torus rectangles see each other if they see each other horizontally or vertically. -/
def See (R S : TorusRect) : Prop :=
  R.SeeHoriz S ∨ R.SeeVert S

/-- Definitional unfolding of `TorusRect.See`. -/
lemma see_def (R S : TorusRect) :
    R.See S = (R.SeeHoriz S ∨ R.SeeVert S) := by rfl

/-- Symmetry of `TorusRect.NonOverlapping`. -/
@[symm]
theorem NonOverlapping.symm {R S : TorusRect} (h : R.NonOverlapping S) : S.NonOverlapping R :=
  Disjoint.symm h

/-- Symmetry of `TorusRect.SeeHoriz`. -/
@[symm]
theorem SeeHoriz.symm {R S : TorusRect} (h : R.SeeHoriz S) : S.SeeHoriz R :=
  Disjoint.symm.mt h

/-- Symmetry of `TorusRect.SeeVert`. -/
@[symm]
theorem SeeVert.symm {R S : TorusRect} (h : R.SeeVert S) : S.SeeVert R :=
  Disjoint.symm.mt h

/-- Symmetry of `TorusRect.See`. -/
@[symm]
theorem See.symm {R S : TorusRect} (h : R.See S) : S.See R :=
  h.elim (fun h1 ↦ Or.inl h1.symm) (fun h2 ↦ Or.inr h2.symm)

/-- Two torus rectangles are non-overlapping iff they do not simultaneously see each other
horizontally and vertically. -/
theorem nonOverlapping_iff_not_seeHoriz_or_not_seeVert (R S : TorusRect) :
    R.NonOverlapping S ↔ ¬ (R.SeeHoriz S ∧ R.SeeVert S) := by
  rw [nonOverlapping_def, interior_def, interior_def, seeHoriz_def, seeVert_def]
  constructor
  · rintro hno ⟨hh, hv⟩
    rw [Set.not_disjoint_iff] at hh hv
    rcases hh with ⟨y, hyR, hyS⟩
    rcases hv with ⟨x, hxR, hxS⟩
    exact Set.disjoint_left.mp hno
      (show (x, y) ∈ torusArc R.x0 R.w ×ˢ torusArc R.y0 R.h from ⟨hxR, hyR⟩)
      (show (x, y) ∈ torusArc S.x0 S.w ×ˢ torusArc S.y0 S.h from ⟨hxS, hyS⟩)
  · intro hnot
    refine Set.disjoint_left.mpr fun p hpR hpS ↦ hnot ⟨?_, ?_⟩
    · exact Set.not_disjoint_iff.mpr ⟨p.2, hpR.2, hpS.2⟩
    · exact Set.not_disjoint_iff.mpr ⟨p.1, hpR.1, hpS.1⟩

/-- Two non-overlapping torus rectangles cannot see each other both horizontally and vertically. -/
theorem not_seeVert_of_nonOverlapping_of_seeHoriz {R S : TorusRect}
    (hno : R.NonOverlapping S) (hh : R.SeeHoriz S) : ¬ R.SeeVert S :=
  fun hv ↦ (nonOverlapping_iff_not_seeHoriz_or_not_seeVert R S).mp hno ⟨hh, hv⟩

/-- Quarter-turn swap `(x, y) ↦ (y, x)` on `(ℝ/ℤ)²` exchanging horizontal and vertical torus
visibility. -/
def swap (R : TorusRect) : TorusRect where
  x0 := R.y0
  w := R.h
  y0 := R.x0
  h := R.w
  hw_pos := R.hh_pos
  hw_lt := R.hh_lt
  hh_pos := R.hw_pos
  hh_lt := R.hw_lt

@[simp] lemma swap_x0 (R : TorusRect) : R.swap.x0 = R.y0 := by rfl
@[simp] lemma swap_w (R : TorusRect) : R.swap.w = R.h := by rfl
@[simp] lemma swap_y0 (R : TorusRect) : R.swap.y0 = R.x0 := by rfl
@[simp] lemma swap_h (R : TorusRect) : R.swap.h = R.w := by rfl

theorem nonOverlapping_swap_iff (R S : TorusRect) :
    R.swap.NonOverlapping S.swap ↔ R.NonOverlapping S := by
  simp only [nonOverlapping_iff_not_seeHoriz_or_not_seeVert, seeHoriz_def, seeVert_def, swap]
  rw [and_comm]

theorem seeHoriz_swap_iff (R S : TorusRect) :
    R.swap.SeeHoriz S.swap ↔ R.SeeVert S := by rfl

theorem seeVert_swap_iff (R S : TorusRect) :
    R.swap.SeeVert S.swap ↔ R.SeeHoriz S := by rfl

theorem see_swap_iff (R S : TorusRect) :
    R.swap.See S.swap ↔ R.See S := by
  rw [see_def, see_def, seeHoriz_swap_iff, seeVert_swap_iff, or_comm]

end TorusRect

/-- The torus transparent rectangle visibility graph induced by a family of torus rectangles. -/
def torusTrvgGraph {V : Type*} (rect : V → TorusRect) : SimpleGraph V where
  Adj u v := u ≠ v ∧ (rect u).See (rect v)
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

/-- Definitional unfolding of adjacency in `torusTrvgGraph`. -/
@[simp]
theorem torusTrvgGraph_adj {V : Type*} {rect : V → TorusRect} {u v : V} :
    (torusTrvgGraph rect).Adj u v ↔ u ≠ v ∧ (rect u).See (rect v) := by rfl

/-- A simple graph `G` is a *TRVG with respect to the torus* if its vertices can be represented
by pairwise non-overlapping axis-parallel rectangles on `(ℝ/ℤ)²` such that distinct vertices
are adjacent iff their rectangles see each other horizontally or vertically. -/
def IsTorusTRVG {V : Type*} (G : SimpleGraph V) : Prop :=
  ∃ rect : V → TorusRect, Pairwise (fun u v ↦ (rect u).NonOverlapping (rect v)) ∧
    G = torusTrvgGraph rect

/-- Definitional unfolding of `IsTorusTRVG`. -/
lemma isTorusTRVG_def {V : Type*} (G : SimpleGraph V) :
    IsTorusTRVG G = ∃ rect : V → TorusRect,
      Pairwise (fun u v ↦ (rect u).NonOverlapping (rect v)) ∧ G = torusTrvgGraph rect := by rfl

/-- `IsTorusTRVG` is preserved backwards along graph isomorphisms. -/
theorem IsTorusTRVG.of_iso {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) (hH : IsTorusTRVG H) : IsTorusTRVG G := by
  rcases hH with ⟨rect, hno, rfl⟩
  refine ⟨rect ∘ e, fun u v huv ↦ hno (e.injective.ne huv), ?_⟩
  ext u v
  rw [← e.map_adj_iff, torusTrvgGraph_adj, torusTrvgGraph_adj]
  simp [e.injective.ne_iff]

/-- Graph isomorphisms preserve `IsTorusTRVG`. -/
theorem Iso.isTorusTRVG_iff {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) :
    IsTorusTRVG G ↔ IsTorusTRVG H :=
  ⟨fun h ↦ h.of_iso e.symm, fun h ↦ h.of_iso e⟩

/-- Every induced subgraph (embedded via `G ↪g H`) of a torus TRVG is a torus TRVG. -/
theorem IsTorusTRVG.of_embedding {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (f : G ↪g H) (hH : IsTorusTRVG H) : IsTorusTRVG G := by
  rcases hH with ⟨rect, hno, rfl⟩
  refine ⟨rect ∘ f, fun u v huv ↦ hno (f.injective.ne huv), ?_⟩
  ext u v
  rw [← f.map_adj_iff, torusTrvgGraph_adj, torusTrvgGraph_adj]
  simp [f.injective.ne_iff]

/-- Every induced subgraph `G.induce U` of a torus TRVG is a torus TRVG. -/
theorem IsTorusTRVG.induce {V : Type*} {G : SimpleGraph V} (hG : IsTorusTRVG G) (U : Set V) :
    IsTorusTRVG (G.induce U) :=
  hG.of_embedding (Embedding.induce U)

/-- Bridge lemma: for positive arc lengths `0 < w` and `0 < w'`, `torusArc a w` and
`torusArc b w'` intersect on `AddCircle (1 : ℝ)` iff there exists an integer shift `k : ℤ` such
that `(a, a + w)` intersects `(b + k, b + k + w')`. -/
theorem not_disjoint_torusArc_iff {a w b w' : ℝ} (hw : 0 < w) (hw' : 0 < w') :
    ¬ Disjoint (torusArc a w) (torusArc b w') ↔
      ∃ k : ℤ, a < b + k + w' ∧ b + k < a + w := by
  rw [torusArc_def, torusArc_def, Set.not_disjoint_iff]
  simp only [Set.mem_image, Set.mem_Ioo]
  constructor
  · rintro ⟨_, ⟨s, hs, rfl⟩, ⟨t, ht, hts⟩⟩
    have hsub : t - s ∈ AddSubgroup.zmultiples (1 : ℝ) :=
      (QuotientAddGroup.eq_iff_sub_mem).mp hts
    rcases AddSubgroup.mem_zmultiples_iff.mp hsub with ⟨k, hk⟩
    have hk' : (k : ℝ) = t - s := by simpa using hk
    refine ⟨-k, ?_, ?_⟩
    · push_cast; linarith [hs.1, ht.2]
    · push_cast; linarith [hs.2, ht.1]
  · rintro ⟨k, h1, h2⟩
    have hlt : max a (b + k) < min (a + w) (b + k + w') :=
      lt_min (max_lt (by linarith) h2) (max_lt h1 (by linarith))
    obtain ⟨s, hs1, hs2⟩ := exists_between hlt
    refine ⟨QuotientAddGroup.mk s,
      ⟨s, ⟨(le_max_left _ _).trans_lt hs1, hs2.trans_le (min_le_left _ _)⟩, rfl⟩,
      ⟨s - k, ⟨by linarith [le_max_right a (b + k)],
        by linarith [min_le_right (a + w) (b + k + w')]⟩, ?_⟩⟩
    rw [QuotientAddGroup.eq_iff_sub_mem]
    refine AddSubgroup.mem_zmultiples_iff.mpr ⟨-k, ?_⟩
    simp

/-- Coordinate characterization of `TorusRect.SeeHoriz`. -/
theorem TorusRect.seeHoriz_iff (R S : TorusRect) :
    R.SeeHoriz S ↔ ∃ k : ℤ, R.y0 < S.y0 + k + S.h ∧ S.y0 + k < R.y0 + R.h :=
  not_disjoint_torusArc_iff R.hh_pos S.hh_pos

/-- Coordinate characterization of `TorusRect.SeeVert`. -/
theorem TorusRect.seeVert_iff (R S : TorusRect) :
    R.SeeVert S ↔ ∃ k : ℤ, R.x0 < S.x0 + k + S.w ∧ S.x0 + k < R.x0 + R.w :=
  not_disjoint_torusArc_iff R.hw_pos S.hw_pos

/-- When two nonempty open intervals `(a, a + w)` and `(b, b + w')` both lie inside `(0, 1)`,
their torus arcs intersect iff the intervals themselves intersect in `ℝ`. -/
theorem not_disjoint_torusArc_iff_of_Ioo_unit {a w b w' : ℝ}
    (hw : 0 < w) (hw' : 0 < w')
    (ha0 : 0 ≤ a) (haw : a + w ≤ 1) (hb0 : 0 ≤ b) (hbw : b + w' ≤ 1) :
    ¬ Disjoint (torusArc a w) (torusArc b w') ↔ a < b + w' ∧ b < a + w := by
  rw [not_disjoint_torusArc_iff hw hw']
  constructor
  · rintro ⟨k, h1, h2⟩
    have hk_ge : (0 : ℤ) ≤ k := by
      by_contra! hlt
      have hk1 : (k : ℝ) ≤ -1 := by exact_mod_cast Int.le_sub_one_of_lt hlt
      linarith
    have hk_le : k ≤ 0 := by
      by_contra! hgt
      have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hgt
      linarith
    have hk0 : k = 0 := le_antisymm hk_le hk_ge
    subst hk0
    simp only [Int.cast_zero, add_zero] at h1 h2
    exact ⟨h1, h2⟩
  · rintro ⟨h1, h2⟩
    exact ⟨0, by simpa using h1, by simpa using h2⟩

/-- Every finite plane TRVG is a TRVG with respect to the torus (rescaling all rectangles into
`(0, 1)²`, `TRVGs.tex:1013`). -/
theorem IsTRVG.isTorusTRVG {V : Type*} [Finite V] {G : SimpleGraph V} (hG : IsTRVG G) :
    IsTorusTRVG G := by
  rw [isTorusTRVG_def]
  cases isEmpty_or_nonempty V
  · refine ⟨fun v ↦ isEmptyElim v, fun u ↦ isEmptyElim u, ?_⟩
    ext u
    exact isEmptyElim u
  · cases nonempty_fintype V
    rw [isTRVG_def] at hG
    rcases hG with ⟨rect, hno, rfl⟩
    obtain ⟨B, hB⟩ := exists_isBoundingBox_univ_of_finite rect
    rw [isBoundingBox_def] at hB
    rcases hB with ⟨hBcov, _⟩
    let M : ℝ := max (B.xMax - B.xMin) (B.yMax - B.yMin) + 1
    have hM : 0 < M := by
      have : 0 ≤ max (B.xMax - B.xMin) (B.yMax - B.yMin) :=
        le_max_of_le_left (sub_nonneg.mpr B.hx.le)
      linarith
    let trect : V → TorusRect := fun v ↦
      have hv := (PlaneRect.covers_iff B (rect v)).mp (hBcov v (Set.mem_univ v))
      { x0 := ((rect v).xMin - B.xMin) / M
        w := ((rect v).xMax - (rect v).xMin) / M
        y0 := ((rect v).yMin - B.yMin) / M
        h := ((rect v).yMax - (rect v).yMin) / M
        hw_pos := div_pos (sub_pos.mpr (rect v).hx) hM
        hw_lt := (div_lt_one hM).mpr (by
          have := le_max_left (B.xMax - B.xMin) (B.yMax - B.yMin); linarith)
        hh_pos := div_pos (sub_pos.mpr (rect v).hy) hM
        hh_lt := (div_lt_one hM).mpr (by
          have := le_max_right (B.xMax - B.xMin) (B.yMax - B.yMin); linarith) }
    have hx0_nonneg : ∀ v : V, 0 ≤ (trect v).x0 := fun v ↦ by
      have hv := (PlaneRect.covers_iff B (rect v)).mp (hBcov v (Set.mem_univ v))
      exact div_nonneg (sub_nonneg.mpr hv.1) hM.le
    have hy0_nonneg : ∀ v : V, 0 ≤ (trect v).y0 := fun v ↦ by
      have hv := (PlaneRect.covers_iff B (rect v)).mp (hBcov v (Set.mem_univ v))
      exact div_nonneg (sub_nonneg.mpr hv.2.2.1) hM.le
    have hx_sum_le : ∀ v : V, (trect v).x0 + (trect v).w ≤ 1 := fun v ↦ by
      have hv := (PlaneRect.covers_iff B (rect v)).mp (hBcov v (Set.mem_univ v))
      have hmax := le_max_left (B.xMax - B.xMin) (B.yMax - B.yMin)
      dsimp only [trect]
      rw [← add_div, div_le_one hM]
      linarith
    have hy_sum_le : ∀ v : V, (trect v).y0 + (trect v).h ≤ 1 := fun v ↦ by
      have hv := (PlaneRect.covers_iff B (rect v)).mp (hBcov v (Set.mem_univ v))
      have hmax := le_max_right (B.xMax - B.xMin) (B.yMax - B.yMin)
      dsimp only [trect]
      rw [← add_div, div_le_one hM]
      linarith
    have hSeeH : ∀ u v : V, (trect u).SeeHoriz (trect v) ↔ (rect u).SeeHoriz (rect v) := by
      intro u v
      rw [TorusRect.seeHoriz_def,
        not_disjoint_torusArc_iff_of_Ioo_unit (trect u).hh_pos (trect v).hh_pos
          (hy0_nonneg u) (hy_sum_le u) (hy0_nonneg v) (hy_sum_le v),
        PlaneRect.seeHoriz_iff]
      dsimp only [trect]
      rw [← add_div, ← add_div, div_lt_div_iff_of_pos_right hM, div_lt_div_iff_of_pos_right hM]
      exact ⟨fun ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩,
        fun ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩⟩
    have hSeeV : ∀ u v : V, (trect u).SeeVert (trect v) ↔ (rect u).SeeVert (rect v) := by
      intro u v
      rw [TorusRect.seeVert_def,
        not_disjoint_torusArc_iff_of_Ioo_unit (trect u).hw_pos (trect v).hw_pos
          (hx0_nonneg u) (hx_sum_le u) (hx0_nonneg v) (hx_sum_le v),
        PlaneRect.seeVert_iff]
      dsimp only [trect]
      rw [← add_div, ← add_div, div_lt_div_iff_of_pos_right hM, div_lt_div_iff_of_pos_right hM]
      exact ⟨fun ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩,
        fun ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩⟩
    refine ⟨trect, fun u v huv ↦ ?_, ?_⟩
    · dsimp only
      rw [TorusRect.nonOverlapping_iff_not_seeHoriz_or_not_seeVert, hSeeH, hSeeV]
      rintro ⟨hh, hv⟩
      exact PlaneRect.not_seeVert_of_nonOverlapping_of_seeHoriz (hno huv) hh hv
    · ext u v
      simp only [trvgGraph_adj, torusTrvgGraph_adj, PlaneRect.see_def, TorusRect.see_def,
        hSeeH, hSeeV]

/-! ### Cyclic distance and canonical `graphPower` bridge on `cycleGraph n` -/

/-- Cyclic distance between two vertices `u, v : Fin n` on `C_n`. -/
def cyclicDist (n : ℕ) (u v : Fin n) : ℕ :=
  min ((u.1 + n - v.1) % n) ((v.1 + n - u.1) % n)

/-- Definitional unfolding of `cyclicDist`. -/
lemma cyclicDist_def (n : ℕ) (u v : Fin n) :
    cyclicDist n u v = min ((u.1 + n - v.1) % n) ((v.1 + n - u.1) % n) := by rfl

/-- Symmetry of `cyclicDist`. -/
theorem cyclicDist_comm (n : ℕ) (u v : Fin n) : cyclicDist n u v = cyclicDist n v u :=
  Nat.min_comm _ _

/-- Cyclic distance from a vertex to itself is `0`. -/
@[simp]
theorem cyclicDist_self (n : ℕ) (u : Fin n) : cyclicDist n u u = 0 := by
  simp [cyclicDist_def]

private lemma mod_eq_zero_sub_self_eq {n a b : ℕ} (ha : a < n) (hb : b < n)
    (h : (a + n - b) % n = 0) : a = b := by
  rcases Nat.dvd_of_mod_eq_zero h with ⟨k, hk⟩
  rcases k with _ | _ | k
  · omega
  · omega
  · have : n * (k + 1 + 1) ≥ 2 * n := by nlinarith
    omega

/-- Cyclic distance is zero iff the vertices are equal. -/
theorem cyclicDist_eq_zero_iff {n : ℕ} {u v : Fin n} : cyclicDist n u v = 0 ↔ u = v := by
  constructor
  · intro h
    rw [cyclicDist_def, Nat.min_eq_zero_iff] at h
    ext
    rcases h with h1 | h2
    · exact mod_eq_zero_sub_self_eq u.isLt v.isLt h1
    · exact (mod_eq_zero_sub_self_eq v.isLt u.isLt h2).symm
  · rintro rfl
    exact cyclicDist_self n u

/-- Direct formula for `cyclicDist` in terms of `|u - v|` and `n - |u - v|`. -/
theorem cyclicDist_eq_min_sub {n : ℕ} (u v : Fin n) :
    cyclicDist n u v =
      if u.1 ≤ v.1 then min (v.1 - u.1) (n - (v.1 - u.1))
      else min (u.1 - v.1) (n - (u.1 - v.1)) := by
  rw [cyclicDist_def]
  have hu := u.isLt
  have hv := v.isLt
  split_ifs with huv
  · by_cases heq : u.1 = v.1
    · simp [heq]
    · have h1 : (v.1 + n - u.1) % n = v.1 - u.1 := by
        rw [show v.1 + n - u.1 = (v.1 - u.1) + n by omega, Nat.add_mod_right,
          Nat.mod_eq_of_lt (by omega)]
      have h2 : (u.1 + n - v.1) % n = n - (v.1 - u.1) := by
        rw [show u.1 + n - v.1 = n - (v.1 - u.1) by omega, Nat.mod_eq_of_lt (by omega)]
      rw [h1, h2, Nat.min_comm]
  · have h1 : (u.1 + n - v.1) % n = u.1 - v.1 := by
      rw [show u.1 + n - v.1 = (u.1 - v.1) + n by omega, Nat.add_mod_right,
        Nat.mod_eq_of_lt (by omega)]
    have h2 : (v.1 + n - u.1) % n = n - (u.1 - v.1) := by
      rw [show v.1 + n - u.1 = n - (u.1 - v.1) by omega, Nat.mod_eq_of_lt (by omega)]
    rw [h1, h2]

/-- Cyclic distance on `C_n` is at most `n / 2`. -/
theorem cyclicDist_le_half (n : ℕ) (u v : Fin n) : cyclicDist n u v ≤ n / 2 := by
  rw [cyclicDist_eq_min_sub]
  have hu := u.isLt
  have hv := v.isLt
  split_ifs <;> omega

private lemma edist_cycleGraph_add_nat_le (m : ℕ) (u : Fin (m + 2)) :
    ∀ k : ℕ, (cycleGraph (m + 2)).edist u (u + Fin.ofNat (m + 2) k) ≤ (k : ℕ∞)
  | 0 => by simp
  | k + 1 => by
      have hadj : (cycleGraph (m + 2)).Adj (u + Fin.ofNat (m + 2) k)
          (u + Fin.ofNat (m + 2) (k + 1)) := by
        rw [cycleGraph_adj]
        right
        have hstep : Fin.ofNat (m + 2) (k + 1) = Fin.ofNat (m + 2) k + 1 := by
          ext
          simp [Fin.ofNat_eq_cast, Fin.val_add]
        rw [hstep]
        abel
      have h1 : (cycleGraph (m + 2)).edist (u + Fin.ofNat (m + 2) k)
          (u + Fin.ofNat (m + 2) (k + 1)) ≤ 1 :=
        SimpleGraph.Walk.edist_le (Walk.cons hadj .nil)
      exact (cycleGraph (m + 2)).edist_triangle.trans
        (by simpa [Nat.cast_add, Nat.cast_one] using
          add_le_add (edist_cycleGraph_add_nat_le m u k) h1)

private lemma cyclicDist_step_le (m : ℕ) (u : Fin (m + 2)) {x y : Fin (m + 2)}
    (hadj : (cycleGraph (m + 2)).Adj x y) :
    cyclicDist (m + 2) u y ≤ cyclicDist (m + 2) u x + 1 := by
  rw [cycleGraph_adj'] at hadj
  have hx_sub : (x - y).1 = (x.1 + (m + 2) - y.1) % (m + 2) := by
    rw [Fin.val_sub]; congr 1; omega
  have hy_sub : (y - x).1 = (y.1 + (m + 2) - x.1) % (m + 2) := by
    rw [Fin.val_sub]; congr 1; omega
  rw [hx_sub, hy_sub] at hadj
  rw [cyclicDist_eq_min_sub, cyclicDist_eq_min_sub]
  have hu := u.isLt; have hx := x.isLt; have hy := y.isLt
  rcases hadj with h1 | h2
  · have hxy : x.1 = y.1 + 1 ∨ (x.1 = 0 ∧ y.1 = m + 1) := by
      by_cases hle : y.1 ≤ x.1
      · left
        have : (x.1 + (m + 2) - y.1) % (m + 2) = x.1 - y.1 := by
          rw [show x.1 + (m + 2) - y.1 = (x.1 - y.1) + (m + 2) by omega, Nat.add_mod_right,
            Nat.mod_eq_of_lt (by omega)]
        omega
      · right
        have : (x.1 + (m + 2) - y.1) % (m + 2) = x.1 + (m + 2) - y.1 :=
          Nat.mod_eq_of_lt (by omega)
        omega
    split_ifs <;> omega
  · have hyx : y.1 = x.1 + 1 ∨ (y.1 = 0 ∧ x.1 = m + 1) := by
      by_cases hle : x.1 ≤ y.1
      · left
        have : (y.1 + (m + 2) - x.1) % (m + 2) = y.1 - x.1 := by
          rw [show y.1 + (m + 2) - x.1 = (y.1 - x.1) + (m + 2) by omega, Nat.add_mod_right,
            Nat.mod_eq_of_lt (by omega)]
        omega
      · right
        have : (y.1 + (m + 2) - x.1) % (m + 2) = y.1 + (m + 2) - x.1 :=
          Nat.mod_eq_of_lt (by omega)
        omega
    split_ifs <;> omega

private lemma cyclicDist_le_walk_length (m : ℕ) {u v : Fin (m + 2)}
    (w : (cycleGraph (m + 2)).Walk u v) : cyclicDist (m + 2) u v ≤ w.length := by
  induction w with
  | nil => simp
  | @cons a b c hadj tail ih =>
      have hstep := cyclicDist_step_le m c hadj.symm
      rw [cyclicDist_comm (m + 2) c a, cyclicDist_comm (m + 2) c b] at hstep
      simp only [Walk.length_cons]
      omega

/-- Exact shortest-path extended distance on `SimpleGraph.cycleGraph n`. -/
theorem edist_cycleGraph (n : ℕ) (u v : Fin n) :
    (cycleGraph n).edist u v = cyclicDist n u v := by
  match n with
  | 0 => exact u.elim0
  | 1 => simp [Subsingleton.elim u v]
  | m + 2 =>
      apply le_antisymm
      · rw [cyclicDist_def]
        set k₁ := (u.1 + (m + 2) - v.1) % (m + 2)
        set k₂ := (v.1 + (m + 2) - u.1) % (m + 2)
        rcases le_total k₁ k₂ with hle | hle
        · rw [min_eq_left hle]
          have hvk : v + Fin.ofNat (m + 2) k₁ = u := by
            ext
            have := u.isLt; have := v.isLt
            simp only [Fin.val_add, Fin.val_ofNat, k₁, Nat.mod_mod, Nat.add_mod_mod]
            rw [show v.1 + (u.1 + (m + 2) - v.1) = u.1 + (m + 2) by omega,
              Nat.add_mod_right, Nat.mod_eq_of_lt u.isLt]
          rw [SimpleGraph.edist_comm, ← hvk]
          exact edist_cycleGraph_add_nat_le m v k₁
        · rw [min_eq_right hle]
          have huk : u + Fin.ofNat (m + 2) k₂ = v := by
            ext
            have := u.isLt; have := v.isLt
            simp only [Fin.val_add, Fin.val_ofNat, k₂, Nat.mod_mod, Nat.add_mod_mod]
            rw [show u.1 + (v.1 + (m + 2) - u.1) = v.1 + (m + 2) by omega,
              Nat.add_mod_right, Nat.mod_eq_of_lt v.isLt]
          rw [← huk]
          exact edist_cycleGraph_add_nat_le m u k₂
      · refine le_iInf fun w ↦ ?_
        exact_mod_cast cyclicDist_le_walk_length m w

/-- The `a`-th power `C^a_n` of the cycle graph `C_n` (`TRVGs.tex:170`), defined canonically via
`SimpleGraph.graphPower` on `SimpleGraph.cycleGraph n`. -/
abbrev cyclePower (n a : ℕ) : SimpleGraph (Fin n) :=
  (cycleGraph n).graphPower a

/-- The complement `D^a_n` of the `a`-th power of the cycle graph `C_n` (`TRVGs.tex:170`). -/
abbrev cyclePowerCompl (n a : ℕ) : SimpleGraph (Fin n) :=
  ((cycleGraph n).graphPower a)ᶜ

/-- Adjacency characterization in `cyclePower n a` in terms of `cyclicDist`. -/
theorem cyclePower_adj {n a : ℕ} {u v : Fin n} :
    (cyclePower n a).Adj u v ↔ u ≠ v ∧ cyclicDist n u v ≤ a := by
  rw [graphPower_adj, edist_cycleGraph, Nat.cast_le]

/-- Adjacency characterization in `cyclePowerCompl n a` in terms of `cyclicDist`. -/
theorem cyclePowerCompl_adj {n a : ℕ} {u v : Fin n} :
    (cyclePowerCompl n a).Adj u v ↔ u ≠ v ∧ a < cyclicDist n u v := by
  rw [compl_adj, cyclePower_adj, not_and, not_le]
  exact ⟨fun ⟨hne, h⟩ ↦ ⟨hne, h hne⟩, fun ⟨hne, h⟩ ↦ ⟨hne, fun _ ↦ h⟩⟩

/-- When `n ≤ 2a + 1`, `C^a_n` is the complete graph `⊤`. -/
theorem cyclePower_eq_top_of_le {n a : ℕ} (h : n ≤ 2 * a + 1) : cyclePower n a = ⊤ := by
  ext u v
  rw [cyclePower_adj, top_adj]
  exact ⟨fun h1 ↦ h1.1, fun hne ↦ ⟨hne, (cyclicDist_le_half n u v).trans (by omega)⟩⟩

/-- When `n ≤ 2a + 1`, `D^a_n` is the empty graph `⊥`. -/
theorem cyclePowerCompl_eq_bot_of_le {n a : ℕ} (h : n ≤ 2 * a + 1) : cyclePowerCompl n a = ⊥ := by
  change (cyclePower n a)ᶜ = ⊥
  rw [cyclePower_eq_top_of_le h, compl_top]

end Papers.arxiv_2506_14522
