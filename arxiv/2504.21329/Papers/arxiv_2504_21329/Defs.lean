module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Erin Chambers, Brittany Terese Fasy, Erfan
   Hosseini Sereshgi, Maarten Löffler, "Drawing Reeb Graphs", arXiv:2504.21329,
   https://arxiv.org/abs/2504.21329. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Basic.Real.Basic
public import Mathlib.Combinatorics.SimpleGraph.Basic
public import Mathlib.Data.ENat.Defs
public import Mathlib.Data.Set.Card
public import Mathlib.Topology.Order.Basic
public import Mathlib.Topology.Path

import Mathlib.Data.ENat.Basic
import Mathlib.Data.ENat.Lattice
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.Instances.Real.Lemmas

/-!
# Core Definitions for Drawing Reeb Graphs

Defines Reeb graphs `(G, h)`, downward/upward degrees, generic and refined Reeb graphs,
strictly `y`-monotone Reeb graph drawings, `xy`-monotone and straight-line drawings,
crossing counts, and the Reeb graph crossing number (RGCN), following Section 2 of
Erin Chambers, Brittany Terese Fasy, Erfan Hosseini Sereshgi, and Maarten Löffler,
*Drawing Reeb Graphs* (`arXiv:2504.21329`, `main.tex`).

## Main definitions

* `Papers.arxiv_2504_21329.ReebGraph`: a simple graph `G` with a real height function `h`
  assigning distinct heights to adjacent vertices (`main.tex:303-315`).
* `Papers.arxiv_2504_21329.ReebGraph.IsGeneric`: unique heights, degrees in `{1, 3}`, and
  downward/upward degrees at most `2` (`main.tex:317-320`).
* `Papers.arxiv_2504_21329.ReebGraph.IsRefined`: every edge connects consecutive height levels
  and `downDeg ≤ 2`, `upDeg ≤ 2`, `deg ≤ 3` (`main.tex:371-382`).
* `Papers.arxiv_2504_21329.ReebDrawing`: an injective vertex placement `(x(v), h(v))` with
  continuous strictly `y`-monotone edge curves avoiding non-endpoint vertices (`main.tex:324-332`).
* `Papers.arxiv_2504_21329.ReebDrawing.crossingCount`,
  `Papers.arxiv_2504_21329.ReebDrawing.pairCrossingCount`,
  `Papers.arxiv_2504_21329.ReebGraph.crossingNumber`: crossing counts and RGCN
  (`main.tex:348-351`).

## Main results

* `Papers.arxiv_2504_21329.ReebGraph.downDeg_add_upDeg`: `downDeg v + upDeg v = deg v`.
* `Papers.arxiv_2504_21329.ReebDrawing.exists_cross_of_xEdge_lt_gt`: 1D IVT crossing criterion.
* `Papers.arxiv_2504_21329.ReebGraph.exists_straightLine_finite_crossings` and
  `Papers.arxiv_2504_21329.ReebGraph.exists_optimal_drawing`: every finite Reeb graph admits a
  finite-crossing straight-line drawing and an optimal crossing-minimizing drawing.
-/

public section

namespace Papers.arxiv_2504_21329

open Set

/-- A combinatorial **Reeb graph** `(G, h)` consists of a simple graph `G` on vertex type `V`
together with a height function `h : V → ℝ` such that adjacent vertices have distinct heights
(`main.tex:303-315`). -/
@[ext]
structure ReebGraph (V : Type*) where
  /-- The underlying simple graph. -/
  graph : SimpleGraph V
  /-- The real-valued height function on vertices. -/
  height : V → ℝ
  /-- Adjacent vertices lie at distinct heights so every edge is strictly vertical-monotone. -/
  height_ne_of_adj : ∀ ⦃u v : V⦄, graph.Adj u v → height u ≠ height v

namespace ReebGraph

variable {V : Type*}

/-- The lower endpoint height `min (h u) (h v)` of a pair of vertices. -/
@[expose] def lo (R : ReebGraph V) (u v : V) : ℝ := min (R.height u) (R.height v)

/-- The upper endpoint height `max (h u) (h v)` of a pair of vertices. -/
@[expose] def hi (R : ReebGraph V) (u v : V) : ℝ := max (R.height u) (R.height v)

theorem lo_symm (R : ReebGraph V) (u v : V) : R.lo u v = R.lo v u := min_comm _ _

theorem hi_symm (R : ReebGraph V) (u v : V) : R.hi u v = R.hi v u := max_comm _ _

theorem lo_eq_min (R : ReebGraph V) (u v : V) : R.lo u v = min (R.height u) (R.height v) := rfl

theorem hi_eq_max (R : ReebGraph V) (u v : V) : R.hi u v = max (R.height u) (R.height v) := rfl

theorem lo_eq_left {R : ReebGraph V} {u v : V} (h : R.height u ≤ R.height v) :
    R.lo u v = R.height u := min_eq_left h

theorem lo_eq_right {R : ReebGraph V} {u v : V} (h : R.height v ≤ R.height u) :
    R.lo u v = R.height v := min_eq_right h

theorem hi_eq_right {R : ReebGraph V} {u v : V} (h : R.height u ≤ R.height v) :
    R.hi u v = R.height v := max_eq_right h

theorem hi_eq_left {R : ReebGraph V} {u v : V} (h : R.height v ≤ R.height u) :
    R.hi u v = R.height u := max_eq_left h

theorem lo_le_left (R : ReebGraph V) (u v : V) : R.lo u v ≤ R.height u := min_le_left _ _

theorem lo_le_right (R : ReebGraph V) (u v : V) : R.lo u v ≤ R.height v := min_le_right _ _

theorem left_le_hi (R : ReebGraph V) (u v : V) : R.height u ≤ R.hi u v := le_max_left _ _

theorem right_le_hi (R : ReebGraph V) (u v : V) : R.height v ≤ R.hi u v := le_max_right _ _

theorem left_mem_Icc (R : ReebGraph V) (u v : V) :
    R.height u ∈ Icc (R.lo u v) (R.hi u v) :=
  ⟨R.lo_le_left u v, R.left_le_hi u v⟩

theorem right_mem_Icc (R : ReebGraph V) (u v : V) :
    R.height v ∈ Icc (R.lo u v) (R.hi u v) :=
  ⟨R.lo_le_right u v, R.right_le_hi u v⟩

theorem lo_lt_hi_of_adj (R : ReebGraph V) {u v : V} (h : R.graph.Adj u v) :
    R.lo u v < R.hi u v := by
  have hne := R.height_ne_of_adj h
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · simp [lo, hi, min_eq_left hlt.le, max_eq_right hlt.le, hlt]
  · simp [lo, hi, min_eq_right hgt.le, max_eq_left hgt.le, hgt]

/-- Neighbors of `v` with strictly lower height (`main.tex:307-309`). -/
def downNeighbors (R : ReebGraph V) (v : V) : Set V :=
  {w | R.graph.Adj v w ∧ R.height w < R.height v}

/-- Neighbors of `v` with strictly higher height (`main.tex:310-312`). -/
def upNeighbors (R : ReebGraph V) (v : V) : Set V :=
  {w | R.graph.Adj v w ∧ R.height v < R.height w}

theorem mem_downNeighbors_iff {R : ReebGraph V} {v w : V} :
    w ∈ R.downNeighbors v ↔ R.graph.Adj v w ∧ R.height w < R.height v := Iff.rfl

theorem mem_upNeighbors_iff {R : ReebGraph V} {v w : V} :
    w ∈ R.upNeighbors v ↔ R.graph.Adj v w ∧ R.height v < R.height w := Iff.rfl

/-- The downward degree `deg_↓(v)` of vertex `v` (`main.tex:307-309`). -/
noncomputable def downDeg (R : ReebGraph V) (v : V) : ℕ := (R.downNeighbors v).ncard

/-- The upward degree `deg_↑(v)` of vertex `v` (`main.tex:310-312`). -/
noncomputable def upDeg (R : ReebGraph V) (v : V) : ℕ := (R.upNeighbors v).ncard

/-- The degree `deg(v)` of vertex `v` (`main.tex:306`). -/
noncomputable def deg (R : ReebGraph V) (v : V) : ℕ := (R.graph.neighborSet v).ncard

theorem downDeg_eq_ncard (R : ReebGraph V) (v : V) :
    R.downDeg v = (R.downNeighbors v).ncard := by rfl

theorem upDeg_eq_ncard (R : ReebGraph V) (v : V) :
    R.upDeg v = (R.upNeighbors v).ncard := by rfl

theorem deg_eq_ncard (R : ReebGraph V) (v : V) :
    R.deg v = (R.graph.neighborSet v).ncard := by rfl

theorem downNeighbors_disjoint_upNeighbors (R : ReebGraph V) (v : V) :
    Disjoint (R.downNeighbors v) (R.upNeighbors v) := by
  rw [Set.disjoint_left]
  intro w hdown hup
  exact lt_asymm hdown.2 hup.2

theorem downNeighbors_union_upNeighbors (R : ReebGraph V) (v : V) :
    R.downNeighbors v ∪ R.upNeighbors v = R.graph.neighborSet v := by
  ext w
  simp only [Set.mem_union, mem_downNeighbors_iff, mem_upNeighbors_iff, SimpleGraph.mem_neighborSet]
  constructor
  · rintro (⟨hadj, _⟩ | ⟨hadj, _⟩) <;> exact hadj
  · intro hadj
    rcases lt_or_gt_of_ne (R.height_ne_of_adj hadj) with hlt | hgt
    · exact Or.inr ⟨hadj, hlt⟩
    · exact Or.inl ⟨hadj, hgt⟩

/-- For every vertex `v` of a finite Reeb graph, `deg_↓(v) + deg_↑(v) = deg(v)`
(`main.tex:314-315`). -/
theorem downDeg_add_upDeg [Finite V] (R : ReebGraph V) (v : V) :
    R.downDeg v + R.upDeg v = R.deg v := by
  rw [downDeg, upDeg, deg, ← R.downNeighbors_union_upNeighbors v,
    Set.ncard_union_eq (R.downNeighbors_disjoint_upNeighbors v) (Set.toFinite _) (Set.toFinite _)]

/-- A Reeb graph `(G, h)` is **generic** if `h` is injective, every vertex has degree `1` or `3`,
and every vertex satisfies `deg_↓(v) ≤ 2` and `deg_↑(v) ≤ 2` (`main.tex:317-320`). -/
def IsGeneric (R : ReebGraph V) : Prop :=
  Function.Injective R.height ∧
    (∀ v, R.deg v = 1 ∨ R.deg v = 3) ∧
    (∀ v, R.downDeg v ≤ 2 ∧ R.upDeg v ≤ 2)

theorem isGeneric_iff {R : ReebGraph V} :
    R.IsGeneric ↔
      Function.Injective R.height ∧
      (∀ v, R.deg v = 1 ∨ R.deg v = 3) ∧
      (∀ v, R.downDeg v ≤ 2 ∧ R.upDeg v ≤ 2) := Iff.rfl

theorem IsGeneric.height_injective {R : ReebGraph V} (h : R.IsGeneric) :
    Function.Injective R.height := h.1

theorem IsGeneric.deg_eq_one_or_three {R : ReebGraph V} (h : R.IsGeneric) (v : V) :
    R.deg v = 1 ∨ R.deg v = 3 := h.2.1 v

theorem IsGeneric.downDeg_le_two {R : ReebGraph V} (h : R.IsGeneric) (v : V) :
    R.downDeg v ≤ 2 := (h.2.2 v).1

theorem IsGeneric.upDeg_le_two {R : ReebGraph V} (h : R.IsGeneric) (v : V) :
    R.upDeg v ≤ 2 := (h.2.2 v).2

/-- Two vertices lie on consecutive levels of `R` if their heights are distinct and no vertex of
`R` has height strictly between them (`main.tex:365-376`). -/
def ConsecutiveLevels (R : ReebGraph V) (u v : V) : Prop :=
  R.height u ≠ R.height v ∧ ∀ w : V, ¬ (R.lo u v < R.height w ∧ R.height w < R.hi u v)

theorem consecutiveLevels_iff {R : ReebGraph V} {u v : V} :
    R.ConsecutiveLevels u v ↔
      R.height u ≠ R.height v ∧ ∀ w : V, ¬ (R.lo u v < R.height w ∧ R.height w < R.hi u v) :=
  Iff.rfl

/-- A Reeb graph `(G, h)` is **refined** if every edge connects vertices on consecutive levels and
every vertex has `deg_↓(v) ≤ 2`, `deg_↑(v) ≤ 2`, and `deg(v) ≤ 3` (`main.tex:371-382`). -/
def IsRefined (R : ReebGraph V) : Prop :=
  (∀ ⦃u v : V⦄, R.graph.Adj u v → R.ConsecutiveLevels u v) ∧
    (∀ v, R.downDeg v ≤ 2 ∧ R.upDeg v ≤ 2 ∧ R.deg v ≤ 3)

theorem isRefined_iff {R : ReebGraph V} :
    R.IsRefined ↔
      (∀ ⦃u v : V⦄, R.graph.Adj u v → R.ConsecutiveLevels u v) ∧
      (∀ v, R.downDeg v ≤ 2 ∧ R.upDeg v ≤ 2 ∧ R.deg v ≤ 3) := Iff.rfl

theorem IsRefined.consecutiveLevels {R : ReebGraph V} (h : R.IsRefined) {u v : V}
    (hadj : R.graph.Adj u v) : R.ConsecutiveLevels u v := h.1 hadj

theorem IsRefined.no_height_between {R : ReebGraph V} (h : R.IsRefined) {u v : V}
    (hadj : R.graph.Adj u v) (w : V) : ¬ (R.lo u v < R.height w ∧ R.height w < R.hi u v) :=
  (h.1 hadj).2 w

theorem IsRefined.deg_bounds {R : ReebGraph V} (h : R.IsRefined) (v : V) :
    R.downDeg v ≤ 2 ∧ R.upDeg v ≤ 2 ∧ R.deg v ≤ 3 := h.2 v

end ReebGraph

/-- Linear interpolation of the `x`-coordinate at height `y` along the straight line segment
joining `(x₁, y₁)` and `(x₂, y₂)`. -/
@[expose] noncomputable def linearInterp (x₁ y₁ x₂ y₂ y : ℝ) : ℝ :=
  x₁ + (y - y₁) / (y₂ - y₁) * (x₂ - x₁)

theorem linearInterp_eq (x₁ y₁ x₂ y₂ y : ℝ) :
    linearInterp x₁ y₁ x₂ y₂ y = x₁ + (y - y₁) / (y₂ - y₁) * (x₂ - x₁) := rfl

theorem linearInterp_const (x y₁ y₂ y : ℝ) : linearInterp x y₁ x y₂ y = x := by
  simp [linearInterp]

theorem linearInterp_left (x₁ y₁ x₂ y₂ : ℝ) : linearInterp x₁ y₁ x₂ y₂ y₁ = x₁ := by
  simp [linearInterp]

theorem linearInterp_right {x₁ y₁ x₂ y₂ : ℝ} (h : y₁ ≠ y₂) :
    linearInterp x₁ y₁ x₂ y₂ y₂ = x₂ := by
  have hsub : y₂ - y₁ ≠ 0 := sub_ne_zero.mpr h.symm
  simp [linearInterp, div_self hsub]

theorem linearInterp_symm {x₁ y₁ x₂ y₂ y : ℝ} (h : y₁ ≠ y₂) :
    linearInterp x₂ y₂ x₁ y₁ y = linearInterp x₁ y₁ x₂ y₂ y := by
  have h12 : y₂ - y₁ ≠ 0 := sub_ne_zero.mpr h.symm
  have h21 : y₁ - y₂ ≠ 0 := sub_ne_zero.mpr h
  unfold linearInterp
  field_simp [h12, h21]
  ring

theorem continuous_linearInterp (x₁ y₁ x₂ y₂ : ℝ) :
    Continuous (linearInterp x₁ y₁ x₂ y₂) := by
  unfold linearInterp
  fun_prop

theorem linearInterp_monotoneOn_or_antitoneOn (x₁ y₁ x₂ y₂ : ℝ) (s : Set ℝ) :
    MonotoneOn (linearInterp x₁ y₁ x₂ y₂) s ∨ AntitoneOn (linearInterp x₁ y₁ x₂ y₂) s := by
  rcases le_total 0 ((x₂ - x₁) / (y₂ - y₁)) with hnn | hnp
  · left
    intro a _ b _ hab
    have hmul : (a - y₁) * ((x₂ - x₁) / (y₂ - y₁)) ≤ (b - y₁) * ((x₂ - x₁) / (y₂ - y₁)) :=
      mul_le_mul_of_nonneg_right (sub_le_sub_right hab y₁) hnn
    unfold linearInterp
    linarith [show (a - y₁) / (y₂ - y₁) * (x₂ - x₁) = (a - y₁) * ((x₂ - x₁) / (y₂ - y₁)) by ring,
      show (b - y₁) / (y₂ - y₁) * (x₂ - x₁) = (b - y₁) * ((x₂ - x₁) / (y₂ - y₁)) by ring]
  · right
    intro a _ b _ hab
    have hmul : (b - y₁) * ((x₂ - x₁) / (y₂ - y₁)) ≤ (a - y₁) * ((x₂ - x₁) / (y₂ - y₁)) :=
      mul_le_mul_of_nonpos_right (sub_le_sub_right hab y₁) hnp
    unfold linearInterp
    linarith [show (a - y₁) / (y₂ - y₁) * (x₂ - x₁) = (a - y₁) * ((x₂ - x₁) / (y₂ - y₁)) by ring,
      show (b - y₁) / (y₂ - y₁) * (x₂ - x₁) = (b - y₁) * ((x₂ - x₁) / (y₂ - y₁)) by ring]

theorem linearInterp_midpoint {x₁ y₁ x₂ y₂ : ℝ} (h : y₁ ≠ y₂) :
    linearInterp x₁ y₁ x₂ y₂ ((y₁ + y₂) / 2) = (x₁ + x₂) / 2 := by
  have h12 : y₂ - y₁ ≠ 0 := sub_ne_zero.mpr h.symm
  unfold linearInterp
  field_simp [h12]
  ring

theorem linearInterp_lt_of_endpoints_le_lt {x₁ x₂ x₁' x₂' y₁ y₂ y : ℝ}
    (hy1 : y₁ < y) (hy2 : y < y₂) (h1 : x₁ ≤ x₁') (h2 : x₂ ≤ x₂')
    (hstrict : x₁ < x₁' ∨ x₂ < x₂') :
    linearInterp x₁ y₁ x₂ y₂ y < linearInterp x₁' y₁ x₂' y₂ y := by
  have hden : 0 < y₂ - y₁ := by linarith
  have ht0 : 0 < (y - y₁) / (y₂ - y₁) := div_pos (by linarith) hden
  have ht1 : 0 < 1 - (y - y₁) / (y₂ - y₁) := by
    rw [sub_pos, div_lt_one hden]; linarith
  set t := (y - y₁) / (y₂ - y₁)
  have hL : linearInterp x₁ y₁ x₂ y₂ y = (1 - t) * x₁ + t * x₂ := by
    unfold linearInterp; ring
  have hR : linearInterp x₁' y₁ x₂' y₂ y = (1 - t) * x₁' + t * x₂' := by
    unfold linearInterp; ring
  rw [hL, hR]
  rcases hstrict with h1s | h2s
  · linarith [mul_lt_mul_of_pos_left h1s ht1, mul_le_mul_of_nonneg_left h2 ht0.le]
  · linarith [mul_le_mul_of_nonneg_left h1 ht1.le, mul_lt_mul_of_pos_left h2s ht0]

theorem linearInterp_sub_eq_zero_unique {x₁ x₂ x₁' x₂' y₁ y₂ y₁' y₂' : ℝ}
    (h12 : y₁ ≠ y₂) (h12' : y₁' ≠ y₂')
    (hslope : (x₂ - x₁) / (y₂ - y₁) ≠ (x₂' - x₁') / (y₂' - y₁'))
    {a b : ℝ}
    (ha : linearInterp x₁ y₁ x₂ y₂ a = linearInterp x₁' y₁' x₂' y₂' a)
    (hb : linearInterp x₁ y₁ x₂ y₂ b = linearInterp x₁' y₁' x₂' y₂' b) :
    a = b := by
  unfold linearInterp at ha hb
  have hdiff : ((x₂ - x₁) / (y₂ - y₁) - (x₂' - x₁') / (y₂' - y₁')) * (a - b) = 0 := by
    have h1 : (a - y₁) / (y₂ - y₁) * (x₂ - x₁) - (b - y₁) / (y₂ - y₁) * (x₂ - x₁) =
        (x₂ - x₁) / (y₂ - y₁) * (a - b) := by
      have : y₂ - y₁ ≠ 0 := sub_ne_zero.mpr h12.symm
      field_simp [this]; ring
    have h2 : (a - y₁') / (y₂' - y₁') * (x₂' - x₁') - (b - y₁') / (y₂' - y₁') * (x₂' - x₁') =
        (x₂' - x₁') / (y₂' - y₁') * (a - b) := by
      have : y₂' - y₁' ≠ 0 := sub_ne_zero.mpr h12'.symm
      field_simp [this]; ring
    linarith
  rcases mul_eq_zero.mp hdiff with hs | hab
  · exact absurd (sub_eq_zero.mp hs) hslope
  · exact sub_eq_zero.mp hab

/-- A **Reeb graph drawing** of `R = (G, h)` into `ℝ²` (`main.tex:324-332`): each vertex `v` is
placed at a unique point `(xPos v, R.height v)`, and each edge `{u, v}` is drawn as the graph
`y ↦ (xEdge h y, y)` of a continuous function on `[lo u v, hi u v]` matching its endpoints and
not passing through any other vertex in its open interior. -/
structure ReebDrawing {V : Type*} (R : ReebGraph V) where
  /-- Horizontal coordinate of each vertex. -/
  xPos : V → ℝ
  /-- Distinct vertices map to distinct points in `ℝ²`. -/
  pos_injective : Function.Injective (fun v ↦ (xPos v, R.height v))
  /-- For each adjacent pair `(u, v)`, the horizontal coordinate `x(y)` along the edge curve. -/
  xEdge : ∀ ⦃u v : V⦄, R.graph.Adj u v → ℝ → ℝ
  /-- Edge curves are undirected on `[lo u v, hi u v]`. -/
  xEdge_symm : ∀ ⦃u v : V⦄ (h : R.graph.Adj u v) (y : ℝ),
    y ∈ Icc (R.lo u v) (R.hi u v) → xEdge h.symm y = xEdge h y
  /-- Edge curves are continuous on `[lo u v, hi u v]`. -/
  xEdge_continuousOn : ∀ ⦃u v : V⦄ (h : R.graph.Adj u v),
    ContinuousOn (xEdge h) (Icc (R.lo u v) (R.hi u v))
  /-- Edge curve starts at `xPos u` at height `R.height u`. -/
  xEdge_left : ∀ ⦃u v : V⦄ (h : R.graph.Adj u v), xEdge h (R.height u) = xPos u
  /-- Edge curve ends at `xPos v` at height `R.height v`. -/
  xEdge_right : ∀ ⦃u v : V⦄ (h : R.graph.Adj u v), xEdge h (R.height v) = xPos v
  /-- No vertex lies in the open interior of an edge curve. -/
  xEdge_ne_vertex : ∀ ⦃u v : V⦄ (h : R.graph.Adj u v) (w : V),
    R.lo u v < R.height w → R.height w < R.hi u v → xEdge h (R.height w) ≠ xPos w

namespace ReebDrawing

variable {V : Type*} {R : ReebGraph V}

theorem xPos_ne_of_height_eq (D : ReebDrawing R) {u v : V} (hne : u ≠ v)
    (hh : R.height u = R.height v) : D.xPos u ≠ D.xPos v := by
  intro hx
  exact hne (D.pos_injective (Prod.ext hx hh))

/-- Any `ReebDrawing` edge yields a continuous `y`-monotone topological `Path` in `ℝ × ℝ`. -/
noncomputable def toPath (D : ReebDrawing R) {u v : V} (h : R.graph.Adj u v) :
    _root_.Path (D.xPos u, R.height u) (D.xPos v, R.height v) where
  toFun t :=
    let y := (1 - (t : ℝ)) * R.height u + (t : ℝ) * R.height v
    (D.xEdge h y, y)
  continuous_toFun := by
    have hy_cont : Continuous (fun t : unitInterval ↦
        (1 - (t : ℝ)) * R.height u + (t : ℝ) * R.height v) := by
      fun_prop
    have hy_mem : ∀ t : unitInterval,
        (1 - (t : ℝ)) * R.height u + (t : ℝ) * R.height v ∈ Icc (R.lo u v) (R.hi u v) := by
      intro t
      have ht0 : (0 : ℝ) ≤ t := t.2.1
      have ht1 : (t : ℝ) ≤ 1 := t.2.2
      constructor
      · calc R.lo u v = (1 - (t : ℝ)) * R.lo u v + (t : ℝ) * R.lo u v := by ring
          _ ≤ (1 - (t : ℝ)) * R.height u + (t : ℝ) * R.height v :=
            add_le_add (mul_le_mul_of_nonneg_left (R.lo_le_left u v) (by linarith))
              (mul_le_mul_of_nonneg_left (R.lo_le_right u v) ht0)
      · calc (1 - (t : ℝ)) * R.height u + (t : ℝ) * R.height v
            ≤ (1 - (t : ℝ)) * R.hi u v + (t : ℝ) * R.hi u v :=
              add_le_add (mul_le_mul_of_nonneg_left (R.left_le_hi u v) (by linarith))
                (mul_le_mul_of_nonneg_left (R.right_le_hi u v) ht0)
          _ = R.hi u v := by ring
    exact Continuous.prodMk ((D.xEdge_continuousOn h).comp_continuous hy_cont hy_mem) hy_cont
  source' := by simp [D.xEdge_left h]
  target' := by simp [D.xEdge_right h]

theorem toPath_y_strictMono (D : ReebDrawing R) {u v : V} (h : R.graph.Adj u v)
    (hlt : R.height u < R.height v) :
    StrictMono (fun t : unitInterval ↦ (D.toPath h t).2) := by
  intro t₁ t₂ ht
  have ht' : (t₁ : ℝ) < (t₂ : ℝ) := ht
  change (1 - (t₁ : ℝ)) * R.height u + (t₁ : ℝ) * R.height v <
    (1 - (t₂ : ℝ)) * R.height u + (t₂ : ℝ) * R.height v
  nlinarith

theorem toPath_y_strictAnti (D : ReebDrawing R) {u v : V} (h : R.graph.Adj u v)
    (hgt : R.height v < R.height u) :
    StrictAnti (fun t : unitInterval ↦ (D.toPath h t).2) := by
  intro t₁ t₂ ht
  have ht' : (t₁ : ℝ) < (t₂ : ℝ) := ht
  change (1 - (t₂ : ℝ)) * R.height u + (t₂ : ℝ) * R.height v <
    (1 - (t₁ : ℝ)) * R.height u + (t₁ : ℝ) * R.height v
  nlinarith

/-- A drawing is **`xy`-monotone** if every edge curve is also monotone (nondecreasing or
nonincreasing) in its `x`-coordinate as a function of `y` (`main.tex:435, 493`). -/
def IsXYMonotone (D : ReebDrawing R) : Prop :=
  ∀ ⦃u v : V⦄ (h : R.graph.Adj u v),
    MonotoneOn (D.xEdge h) (Icc (R.lo u v) (R.hi u v)) ∨
    AntitoneOn (D.xEdge h) (Icc (R.lo u v) (R.hi u v))

/-- Unfolding characterization of `ReebDrawing.IsXYMonotone`. -/
theorem isXYMonotone_iff {D : ReebDrawing R} :
    D.IsXYMonotone ↔
      ∀ ⦃u v : V⦄ (h : R.graph.Adj u v),
        MonotoneOn (D.xEdge h) (Icc (R.lo u v) (R.hi u v)) ∨
        AntitoneOn (D.xEdge h) (Icc (R.lo u v) (R.hi u v)) := by
  rfl

/-- A drawing is **straight-line** if every edge curve is the affine linear segment connecting its
endpoints (`main.tex:439, 494`). -/
def IsStraightLine (D : ReebDrawing R) : Prop :=
  ∀ ⦃u v : V⦄ (h : R.graph.Adj u v) (y : ℝ),
    y ∈ Icc (R.lo u v) (R.hi u v) →
      D.xEdge h y = linearInterp (D.xPos u) (R.height u) (D.xPos v) (R.height v) y

/-- Unfolding characterization of `ReebDrawing.IsStraightLine`. -/
theorem isStraightLine_iff {D : ReebDrawing R} :
    D.IsStraightLine ↔
      ∀ ⦃u v : V⦄ (h : R.graph.Adj u v) (y : ℝ),
        y ∈ Icc (R.lo u v) (R.hi u v) →
          D.xEdge h y = linearInterp (D.xPos u) (R.height u) (D.xPos v) (R.height v) y := by
  rfl

theorem IsStraightLine.isXYMonotone {D : ReebDrawing R} (hs : D.IsStraightLine) :
    D.IsXYMonotone := by
  intro u v h
  rcases linearInterp_monotoneOn_or_antitoneOn (D.xPos u) (R.height u) (D.xPos v) (R.height v)
      (Icc (R.lo u v) (R.hi u v)) with hm | hant
  · left
    intro a ha b hb hab
    rw [hs h a ha, hs h b hb]
    exact hm ha hb hab
  · right
    intro a ha b hb hab
    rw [hs h a ha, hs h b hb]
    exact hant ha hb hab

/-- Build a straight-line `ReebDrawing R` directly from vertex `x`-coordinates, provided distinct
vertices have distinct points and no vertex lies in the open interior of any edge segment. -/
noncomputable def ofStraightLine (R : ReebGraph V) (xPos : V → ℝ)
    (hinj : Function.Injective (fun v ↦ (xPos v, R.height v)))
    (havoid : ∀ ⦃u v : V⦄ (_ : R.graph.Adj u v) (w : V),
      R.lo u v < R.height w → R.height w < R.hi u v →
      linearInterp (xPos u) (R.height u) (xPos v) (R.height v) (R.height w) ≠ xPos w) :
    ReebDrawing R where
  xPos := xPos
  pos_injective := hinj
  xEdge u v _ := linearInterp (xPos u) (R.height u) (xPos v) (R.height v)
  xEdge_symm _ _ h _ _ := linearInterp_symm (R.height_ne_of_adj h)
  xEdge_continuousOn _ _ _ := (continuous_linearInterp _ _ _ _).continuousOn
  xEdge_left _ _ _ := linearInterp_left _ _ _ _
  xEdge_right _ _ h := linearInterp_right (R.height_ne_of_adj h)
  xEdge_ne_vertex := havoid

theorem ofStraightLine_isStraightLine (R : ReebGraph V) (xPos : V → ℝ)
    (hinj : Function.Injective (fun v ↦ (xPos v, R.height v)))
    (havoid : ∀ ⦃u v : V⦄ (_ : R.graph.Adj u v) (w : V),
      R.lo u v < R.height w → R.height w < R.hi u v →
      linearInterp (xPos u) (R.height u) (xPos v) (R.height v) (R.height w) ≠ xPos w) :
    (ofStraightLine R xPos hinj havoid).IsStraightLine := by
  intro u v h y _
  rfl

@[simp] theorem ofStraightLine_xPos (R : ReebGraph V) (xPos : V → ℝ)
    (hinj : Function.Injective (fun v ↦ (xPos v, R.height v)))
    (havoid : ∀ ⦃u v : V⦄ (_ : R.graph.Adj u v) (w : V),
      R.lo u v < R.height w → R.height w < R.hi u v →
      linearInterp (xPos u) (R.height u) (xPos v) (R.height v) (R.height w) ≠ xPos w) (v : V) :
    (ofStraightLine R xPos hinj havoid).xPos v = xPos v := by rfl

@[simp] theorem ofStraightLine_xEdge (R : ReebGraph V) (xPos : V → ℝ)
    (hinj : Function.Injective (fun v ↦ (xPos v, R.height v)))
    (havoid : ∀ ⦃u v : V⦄ (_ : R.graph.Adj u v) (w : V),
      R.lo u v < R.height w → R.height w < R.hi u v →
      linearInterp (xPos u) (R.height u) (xPos v) (R.height v) (R.height w) ≠ xPos w)
    {u v : V} (h : R.graph.Adj u v) (y : ℝ) :
    (ofStraightLine R xPos hinj havoid).xEdge h y =
      linearInterp (xPos u) (R.height u) (xPos v) (R.height v) y := by rfl

/-- An unordered pair of distinct edges `p` crosses at height `y` in drawing `D`. -/
def EdgeCrossesAt (D : ReebDrawing R) (p : Sym2 (Sym2 V)) (y : ℝ) : Prop :=
  ∃ (u₁ v₁ u₂ v₂ : V) (h₁ : R.graph.Adj u₁ v₁) (h₂ : R.graph.Adj u₂ v₂),
    p = s(s(u₁, v₁), s(u₂, v₂)) ∧ s(u₁, v₁) ≠ s(u₂, v₂) ∧
    R.lo u₁ v₁ < y ∧ y < R.hi u₁ v₁ ∧
    R.lo u₂ v₂ < y ∧ y < R.hi u₂ v₂ ∧
    D.xEdge h₁ y = D.xEdge h₂ y

theorem edgeCrossesAt_iff {D : ReebDrawing R} {p : Sym2 (Sym2 V)} {y : ℝ} :
    D.EdgeCrossesAt p y ↔
      ∃ (u₁ v₁ u₂ v₂ : V) (h₁ : R.graph.Adj u₁ v₁) (h₂ : R.graph.Adj u₂ v₂),
        p = s(s(u₁, v₁), s(u₂, v₂)) ∧ s(u₁, v₁) ≠ s(u₂, v₂) ∧
        R.lo u₁ v₁ < y ∧ y < R.hi u₁ v₁ ∧
        R.lo u₂ v₂ < y ∧ y < R.hi u₂ v₂ ∧
        D.xEdge h₁ y = D.xEdge h₂ y := Iff.rfl

theorem xEdge_eq_of_sym2_eq (D : ReebDrawing R) {u₁ v₁ u₂ v₂ : V}
    (h₁ : R.graph.Adj u₁ v₁) (h₂ : R.graph.Adj u₂ v₂) (heq : s(u₁, v₁) = s(u₂, v₂))
    {y : ℝ} (hy : y ∈ Icc (R.lo u₁ v₁) (R.hi u₁ v₁)) :
    D.xEdge h₁ y = D.xEdge h₂ y := by
  rcases Sym2.eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · rfl
  · exact (D.xEdge_symm h₁ y hy).symm

theorem lo_eq_of_sym2_eq (R : ReebGraph V) {u₁ v₁ u₂ v₂ : V}
    (heq : s(u₁, v₁) = s(u₂, v₂)) : R.lo u₁ v₁ = R.lo u₂ v₂ := by
  rcases Sym2.eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · rfl
  · exact R.lo_symm u₁ v₁

theorem hi_eq_of_sym2_eq (R : ReebGraph V) {u₁ v₁ u₂ v₂ : V}
    (heq : s(u₁, v₁) = s(u₂, v₂)) : R.hi u₁ v₁ = R.hi u₂ v₂ := by
  rcases Sym2.eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · rfl
  · exact R.hi_symm u₁ v₁

theorem edgeCrossesAt_mk_iff (D : ReebDrawing R) {u₁ v₁ u₂ v₂ : V}
    (h₁ : R.graph.Adj u₁ v₁) (h₂ : R.graph.Adj u₂ v₂) (y : ℝ) :
    D.EdgeCrossesAt s(s(u₁, v₁), s(u₂, v₂)) y ↔
      s(u₁, v₁) ≠ s(u₂, v₂) ∧
      R.lo u₁ v₁ < y ∧ y < R.hi u₁ v₁ ∧
      R.lo u₂ v₂ < y ∧ y < R.hi u₂ v₂ ∧
      D.xEdge h₁ y = D.xEdge h₂ y := by
  constructor
  · rintro ⟨a₁, b₁, a₂, b₂, ha₁, ha₂, hp, hne, hlo₁, hhi₁, hlo₂, hhi₂, hx⟩
    rcases Sym2.eq_iff.mp hp with ⟨he₁, he₂⟩ | ⟨he₁, he₂⟩
    · have hlo₁' : R.lo u₁ v₁ = R.lo a₁ b₁ := lo_eq_of_sym2_eq R he₁
      have hhi₁' : R.hi u₁ v₁ = R.hi a₁ b₁ := hi_eq_of_sym2_eq R he₁
      have hlo₂' : R.lo u₂ v₂ = R.lo a₂ b₂ := lo_eq_of_sym2_eq R he₂
      have hhi₂' : R.hi u₂ v₂ = R.hi a₂ b₂ := hi_eq_of_sym2_eq R he₂
      refine ⟨by rwa [he₁, he₂], hlo₁'.symm ▸ hlo₁, hhi₁'.symm ▸ hhi₁,
        hlo₂'.symm ▸ hlo₂, hhi₂'.symm ▸ hhi₂, ?_⟩
      rw [D.xEdge_eq_of_sym2_eq h₁ ha₁ he₁ ⟨(hlo₁'.symm ▸ hlo₁).le, (hhi₁'.symm ▸ hhi₁).le⟩,
        D.xEdge_eq_of_sym2_eq h₂ ha₂ he₂ ⟨(hlo₂'.symm ▸ hlo₂).le, (hhi₂'.symm ▸ hhi₂).le⟩, hx]
    · have hlo₁' : R.lo u₁ v₁ = R.lo a₂ b₂ := lo_eq_of_sym2_eq R he₁
      have hhi₁' : R.hi u₁ v₁ = R.hi a₂ b₂ := hi_eq_of_sym2_eq R he₁
      have hlo₂' : R.lo u₂ v₂ = R.lo a₁ b₁ := lo_eq_of_sym2_eq R he₂
      have hhi₂' : R.hi u₂ v₂ = R.hi a₁ b₁ := hi_eq_of_sym2_eq R he₂
      refine ⟨by rw [he₁, he₂]; exact hne.symm, hlo₁'.symm ▸ hlo₂, hhi₁'.symm ▸ hhi₂,
        hlo₂'.symm ▸ hlo₁, hhi₂'.symm ▸ hhi₁, ?_⟩
      rw [D.xEdge_eq_of_sym2_eq h₁ ha₂ he₁ ⟨(hlo₁'.symm ▸ hlo₂).le, (hhi₁'.symm ▸ hhi₂).le⟩,
        D.xEdge_eq_of_sym2_eq h₂ ha₁ he₂ ⟨(hlo₂'.symm ▸ hlo₁).le, (hhi₂'.symm ▸ hhi₁).le⟩, hx.symm]
  · rintro ⟨hne, hlo₁, hhi₁, hlo₂, hhi₂, hx⟩
    exact ⟨u₁, v₁, u₂, v₂, h₁, h₂, rfl, hne, hlo₁, hhi₁, hlo₂, hhi₂, hx⟩

/-- The set of all edge-pair crossing events `(s(e₁, e₂), y)` in drawing `D`. -/
def crossingSet (D : ReebDrawing R) : Set (Sym2 (Sym2 V) × ℝ) :=
  {q | D.EdgeCrossesAt q.1 q.2}

/-- The total number of crossings of `D`, valued in `ℕ∞` (so infinite intersections count as `⊤`
rather than returning the totalized `Set.ncard` default `0`). -/
noncomputable def crossingCount (D : ReebDrawing R) : ℕ∞ := D.crossingSet.encard

/-- Predicate stating that an unordered pair of distinct edges crosses at least once in `D`. -/
def EdgePairCrosses (D : ReebDrawing R) (p : Sym2 (Sym2 V)) : Prop :=
  ∃ y : ℝ, D.EdgeCrossesAt p y

/-- The set of unordered pairs of distinct edges that cross in `D`. -/
def pairCrossingSet (D : ReebDrawing R) : Set (Sym2 (Sym2 V)) :=
  {p | D.EdgePairCrosses p}

/-- The number of crossing edge pairs in `D`. -/
noncomputable def pairCrossingCount (D : ReebDrawing R) : ℕ := D.pairCrossingSet.ncard

theorem edgePairCrosses_iff {D : ReebDrawing R} {p : Sym2 (Sym2 V)} :
    D.EdgePairCrosses p ↔ ∃ y : ℝ, D.EdgeCrossesAt p y := by rfl

theorem edgePairCrosses_of_crossesAt {D : ReebDrawing R} {p : Sym2 (Sym2 V)} {y : ℝ}
    (h : D.EdgeCrossesAt p y) : D.EdgePairCrosses p := ⟨y, h⟩

theorem mem_crossingSet_iff {D : ReebDrawing R} {q : Sym2 (Sym2 V) × ℝ} :
    q ∈ D.crossingSet ↔ D.EdgeCrossesAt q.1 q.2 := by rfl

theorem mem_pairCrossingSet_iff {D : ReebDrawing R} {p : Sym2 (Sym2 V)} :
    p ∈ D.pairCrossingSet ↔ D.EdgePairCrosses p := by rfl

theorem crossingCount_eq_encard (D : ReebDrawing R) :
    D.crossingCount = D.crossingSet.encard := by rfl

theorem pairCrossingCount_eq_ncard (D : ReebDrawing R) :
    D.pairCrossingCount = D.pairCrossingSet.ncard := by rfl

theorem crossingCount_lt_top_iff (D : ReebDrawing R) :
    D.crossingCount < ⊤ ↔ D.crossingSet.Finite := by
  exact Set.encard_lt_top_iff

theorem crossingCount_le_of_inj {W : Type*} {R₂ : ReebGraph W}
    (D₁ : ReebDrawing R) (D₂ : ReebDrawing R₂)
    (f : D₁.crossingSet → D₂.crossingSet) (hf : Function.Injective f) :
    D₁.crossingCount ≤ D₂.crossingCount := by
  classical
  rw [crossingCount, crossingCount]
  by_cases h1 : D₁.crossingSet.Nonempty
  · obtain ⟨q0, hq0⟩ := h1
    let g : Sym2 (Sym2 V) × ℝ → Sym2 (Sym2 W) × ℝ :=
      fun q ↦ if hq : q ∈ D₁.crossingSet then (f ⟨q, hq⟩).1 else (f ⟨q0, hq0⟩).1
    have hinj : Set.InjOn g D₁.crossingSet := by
      intro x hx y hy hxy
      simp only [g, hx, hy, ↓reduceDIte] at hxy
      have := hf (Subtype.ext hxy)
      exact congrArg Subtype.val this
    have hsub : g '' D₁.crossingSet ⊆ D₂.crossingSet := by
      rintro _ ⟨x, hx, rfl⟩
      simp only [g, hx, ↓reduceDIte]
      exact (f ⟨x, hx⟩).2
    rw [← hinj.encard_image]
    exact Set.encard_mono hsub
  · rw [Set.not_nonempty_iff_eq_empty.mp h1, Set.encard_empty]
    exact bot_le

theorem crossingCount_eq_of_equiv {W : Type*} {R₂ : ReebGraph W}
    (D₁ : ReebDrawing R) (D₂ : ReebDrawing R₂)
    (e : D₁.crossingSet ≃ D₂.crossingSet) :
    D₁.crossingCount = D₂.crossingCount :=
  le_antisymm (crossingCount_le_of_inj D₁ D₂ e e.injective)
    (crossingCount_le_of_inj D₂ D₁ e.symm e.symm.injective)

theorem pairCrossingCount_le_crossingCount [Finite V] (D : ReebDrawing R) :
    (D.pairCrossingCount : ℕ∞) ≤ D.crossingCount := by
  classical
  have hfin : D.pairCrossingSet.Finite := Set.toFinite _
  rw [pairCrossingCount, crossingCount, hfin.cast_ncard_eq]
  have hsub : D.pairCrossingSet ⊆ Prod.fst '' D.crossingSet := by
    intro p hp
    rcases hp with ⟨y, hy⟩
    exact ⟨(p, y), hy, rfl⟩
  exact (Set.encard_mono hsub).trans (Set.encard_image_le Prod.fst D.crossingSet)

theorem crossingCount_eq_zero_iff (D : ReebDrawing R) :
    D.crossingCount = 0 ↔
      ∀ ⦃u₁ v₁ u₂ v₂ : V⦄ (h₁ : R.graph.Adj u₁ v₁) (h₂ : R.graph.Adj u₂ v₂),
        s(u₁, v₁) ≠ s(u₂, v₂) →
        ∀ y : ℝ, R.lo u₁ v₁ < y → y < R.hi u₁ v₁ → R.lo u₂ v₂ < y → y < R.hi u₂ v₂ →
          D.xEdge h₁ y ≠ D.xEdge h₂ y := by
  rw [crossingCount, Set.encard_eq_zero, Set.eq_empty_iff_forall_notMem]
  constructor
  · intro hempty u₁ v₁ u₂ v₂ h₁ h₂ hne y hlo₁ hhi₁ hlo₂ hhi₂ hx
    exact hempty (s(s(u₁, v₁), s(u₂, v₂)), y)
      ⟨u₁, v₁, u₂, v₂, h₁, h₂, rfl, hne, hlo₁, hhi₁, hlo₂, hhi₂, hx⟩
  · rintro hno ⟨p, y⟩ ⟨u₁, v₁, u₂, v₂, h₁, h₂, _, hne, hlo₁, hhi₁, hlo₂, hhi₂, hx⟩
    exact hno h₁ h₂ hne y hlo₁ hhi₁ hlo₂ hhi₂ hx

theorem crossingCount_eq_pairCrossingCount_of_unique [Finite V] (D : ReebDrawing R)
    (huniq : ∀ p y₁ y₂, D.EdgeCrossesAt p y₁ → D.EdgeCrossesAt p y₂ → y₁ = y₂) :
    D.crossingCount = (D.pairCrossingCount : ℕ∞) := by
  classical
  have hfin : D.pairCrossingSet.Finite := Set.toFinite _
  rw [pairCrossingCount, crossingCount, hfin.cast_ncard_eq]
  have himg : Prod.fst '' D.crossingSet = D.pairCrossingSet := by
    ext p
    simp only [Set.mem_image, Prod.exists, exists_and_right, exists_eq_right, mem_crossingSet_iff,
      mem_pairCrossingSet_iff, EdgePairCrosses]
  rw [← himg]
  refine (Set.InjOn.encard_image ?_).symm
  rintro ⟨p₁, y₁⟩ h₁ ⟨p₂, y₂⟩ h₂ hp
  dsimp only at hp
  subst hp
  exact Prod.ext rfl (huniq p₁ y₁ y₂ h₁ h₂)

/-- 1D Intermediate Value Theorem crossing criterion: if two distinct edges swap left-to-right
order between heights `y₁ < y₂` inside their common `y`-span, they must cross strictly between
`y₁` and `y₂`. -/
theorem exists_cross_of_xEdge_lt_gt (D : ReebDrawing R) {u₁ v₁ u₂ v₂ : V}
    (h₁ : R.graph.Adj u₁ v₁) (h₂ : R.graph.Adj u₂ v₂) (hne : s(u₁, v₁) ≠ s(u₂, v₂))
    {y₁ y₂ : ℝ} (hy : y₁ < y₂)
    (hsub₁ : Icc y₁ y₂ ⊆ Icc (R.lo u₁ v₁) (R.hi u₁ v₁))
    (hsub₂ : Icc y₁ y₂ ⊆ Icc (R.lo u₂ v₂) (R.hi u₂ v₂))
    (hlt : D.xEdge h₁ y₁ < D.xEdge h₂ y₁)
    (hgt : D.xEdge h₂ y₂ < D.xEdge h₁ y₂) :
    ∃ y ∈ Ioo y₁ y₂, D.EdgeCrossesAt s(s(u₁, v₁), s(u₂, v₂)) y := by
  have hcont : ContinuousOn (fun y ↦ D.xEdge h₁ y - D.xEdge h₂ y) (Icc y₁ y₂) :=
    ((D.xEdge_continuousOn h₁).mono hsub₁).sub ((D.xEdge_continuousOn h₂).mono hsub₂)
  have h0 : (0 : ℝ) ∈ Icc (D.xEdge h₁ y₁ - D.xEdge h₂ y₁) (D.xEdge h₁ y₂ - D.xEdge h₂ y₂) :=
    ⟨by linarith, by linarith⟩
  obtain ⟨y, hy_mem, hy_eq⟩ := intermediate_value_Icc hy.le hcont h0
  have hy1 : y₁ < y := lt_of_le_of_ne hy_mem.1 (by rintro rfl; linarith)
  have hy2 : y < y₂ := lt_of_le_of_ne hy_mem.2 (by rintro rfl; linarith)
  have hlo₁ : R.lo u₁ v₁ < y := lt_of_le_of_lt (hsub₁ ⟨le_rfl, hy.le⟩).1 hy1
  have hhi₁ : y < R.hi u₁ v₁ := lt_of_lt_of_le hy2 (hsub₁ ⟨hy.le, le_rfl⟩).2
  have hlo₂ : R.lo u₂ v₂ < y := lt_of_le_of_lt (hsub₂ ⟨le_rfl, hy.le⟩).1 hy1
  have hhi₂ : y < R.hi u₂ v₂ := lt_of_lt_of_le hy2 (hsub₂ ⟨hy.le, le_rfl⟩).2
  exact ⟨y, ⟨hy1, hy2⟩, (D.edgeCrossesAt_mk_iff h₁ h₂ y).mpr
    ⟨hne, hlo₁, hhi₁, hlo₂, hhi₂, sub_eq_zero.mp hy_eq⟩⟩

/-- Symmetric IVT crossing criterion (when `h₂` starts strictly left of `h₁` and ends strictly
right of `h₁`). -/
theorem exists_cross_of_xEdge_gt_lt (D : ReebDrawing R) {u₁ v₁ u₂ v₂ : V}
    (h₁ : R.graph.Adj u₁ v₁) (h₂ : R.graph.Adj u₂ v₂) (hne : s(u₁, v₁) ≠ s(u₂, v₂))
    {y₁ y₂ : ℝ} (hy : y₁ < y₂)
    (hsub₁ : Icc y₁ y₂ ⊆ Icc (R.lo u₁ v₁) (R.hi u₁ v₁))
    (hsub₂ : Icc y₁ y₂ ⊆ Icc (R.lo u₂ v₂) (R.hi u₂ v₂))
    (hgt : D.xEdge h₂ y₁ < D.xEdge h₁ y₁)
    (hlt : D.xEdge h₁ y₂ < D.xEdge h₂ y₂) :
    ∃ y ∈ Ioo y₁ y₂, D.EdgeCrossesAt s(s(u₁, v₁), s(u₂, v₂)) y := by
  obtain ⟨y, hy_mem, hcross⟩ :=
    D.exists_cross_of_xEdge_lt_gt h₂ h₁ hne.symm hy hsub₂ hsub₁ hgt hlt
  rw [Sym2.eq_swap] at hcross
  exact ⟨y, hy_mem, hcross⟩

/-- Horizontal reflection `x ↦ -x` of a Reeb drawing. -/
def reflect (D : ReebDrawing R) : ReebDrawing R where
  xPos v := -D.xPos v
  pos_injective u v h := by
    have hx : D.xPos u = D.xPos v := neg_injective (congrArg Prod.fst h)
    have hy : R.height u = R.height v := congrArg Prod.snd h
    exact D.pos_injective (Prod.ext hx hy)
  xEdge _ _ h y := -D.xEdge h y
  xEdge_symm _ _ h y hy := congrArg Neg.neg (D.xEdge_symm h y hy)
  xEdge_continuousOn _ _ h := (D.xEdge_continuousOn h).neg
  xEdge_left _ _ h := congrArg Neg.neg (D.xEdge_left h)
  xEdge_right _ _ h := congrArg Neg.neg (D.xEdge_right h)
  xEdge_ne_vertex _ _ h w hlo hhi hEq :=
    D.xEdge_ne_vertex h w hlo hhi (neg_injective hEq)

@[simp] theorem reflect_xPos (D : ReebDrawing R) (v : V) : D.reflect.xPos v = -D.xPos v := by rfl

@[simp] theorem reflect_xEdge (D : ReebDrawing R) {u v : V} (h : R.graph.Adj u v) (y : ℝ) :
    D.reflect.xEdge h y = -D.xEdge h y := by rfl

theorem reflect_isStraightLine {D : ReebDrawing R} (hs : D.IsStraightLine) :
    D.reflect.IsStraightLine := by
  intro u v h y hy
  simp only [reflect_xEdge, reflect_xPos, hs h y hy, linearInterp]
  ring

theorem reflect_crossingSet (D : ReebDrawing R) : D.reflect.crossingSet = D.crossingSet := by
  ext ⟨p, y⟩
  simp only [mem_crossingSet_iff, EdgeCrossesAt, reflect_xEdge, neg_inj]

theorem reflect_crossingCount (D : ReebDrawing R) :
    D.reflect.crossingCount = D.crossingCount := by
  rw [crossingCount, crossingCount, reflect_crossingSet]

theorem reflect_pairCrossingSet (D : ReebDrawing R) :
    D.reflect.pairCrossingSet = D.pairCrossingSet := by
  ext p
  simp only [mem_pairCrossingSet_iff, EdgePairCrosses, EdgeCrossesAt, reflect_xEdge, neg_inj]

theorem reflect_pairCrossingCount (D : ReebDrawing R) :
    D.reflect.pairCrossingCount = D.pairCrossingCount := by
  rw [pairCrossingCount, pairCrossingCount, reflect_pairCrossingSet]

end ReebDrawing

namespace ReebGraph

variable {V : Type*}

/-- The **Reeb graph crossing number** (RGCN) of `R = (G, h)`: the infimum of crossing counts over
all valid Reeb drawings of `R` (`main.tex:348-351`). -/
noncomputable def crossingNumber (R : ReebGraph V) : ℕ∞ :=
  ⨅ D : ReebDrawing R, D.crossingCount

theorem crossingNumber_le (R : ReebGraph V) (D : ReebDrawing R) :
    R.crossingNumber ≤ D.crossingCount :=
  iInf_le (fun D : ReebDrawing R ↦ D.crossingCount) D

theorem le_crossingNumber (R : ReebGraph V) {c : ℕ∞}
    (h : ∀ D : ReebDrawing R, c ≤ D.crossingCount) :
    c ≤ R.crossingNumber :=
  le_iInf h

/-- Helper: given any finite set `S : Finset ℝ`, there exists `x : ℝ` outside `S`. -/
private theorem exists_notMem_finset_real (S : Finset ℝ) : ∃ x : ℝ, x ∉ S := by
  by_cases hne : S.Nonempty
  · refine ⟨S.max' hne + 1, fun hmem ↦ ?_⟩
    have hle := S.le_max' _ hmem
    linarith
  · rw [Finset.not_nonempty_iff_eq_empty] at hne
    exact ⟨0, by simp [hne]⟩

/-- Helper: inductively place vertices of `Fin n` in general position so that no two points
coincide and no three placed vertices are collinear on distinct-height triples. -/
private theorem exists_generalPosition_xPos :
    ∀ (n : ℕ) (h : Fin n → ℝ),
      ∃ x : Fin n → ℝ,
        Function.Injective (fun i ↦ (x i, h i)) ∧
        (∀ i j k : Fin n, i ≠ j → i ≠ k → j ≠ k → h i ≠ h j →
          linearInterp (x i) (h i) (x j) (h j) (h k) ≠ x k)
  | 0, _ => ⟨Fin.elim0, fun i ↦ Fin.elim0 i, fun i ↦ Fin.elim0 i⟩
  | n + 1, h => by
    classical
    obtain ⟨x₀, hinj₀, hcol₀⟩ := exists_generalPosition_xPos n (fun i ↦ h i.castSucc)
    -- Forbidden `x`-values for the last vertex `Fin.last n`:
    -- (1) existing `x₀ i`,
    -- (2) `linearInterp (x₀ i) (h i) (x₀ j) (h j) (h (last n))` for `i ≠ j` with `h i ≠ h j`,
    -- (3) solving `linearInterp (x₀ i) (h i) x_last (h (last n)) (h k) = x₀ k` for `x_last`.
    let S₁ : Finset ℝ := Finset.univ.image x₀
    let S₂ : Finset ℝ := (Finset.univ ×ˢ Finset.univ).image fun p : Fin n × Fin n ↦
      linearInterp (x₀ p.1) (h p.1.castSucc) (x₀ p.2) (h p.2.castSucc) (h (Fin.last n))
    let S₃ : Finset ℝ := (Finset.univ ×ˢ Finset.univ).image fun p : Fin n × Fin n ↦
      linearInterp (x₀ p.1) (h p.1.castSucc) (x₀ p.2) (h p.2.castSucc) (h (Fin.last n))
    -- Note: collinearity of `(x₀ i, h i)`, `(x_last, h (last n))`, `(x₀ k, h k)` when `h i ≠ h k`
    -- is equivalent to `x_last = linearInterp (x₀ i) (h i) (x₀ k) (h k) (h (last n))`,
    -- already covered by `S₂`!
    let S : Finset ℝ := S₁ ∪ S₂ ∪ S₃
    obtain ⟨xLast, hxLast⟩ := exists_notMem_finset_real S
    have hx₁ : ∀ i : Fin n, xLast ≠ x₀ i := fun i heq ↦
      hxLast (Finset.mem_union_left _ (Finset.mem_union_left _
        (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, heq.symm⟩)))
    have hx₂ : ∀ i j : Fin n,
        xLast ≠ linearInterp (x₀ i) (h i.castSucc) (x₀ j) (h j.castSucc) (h (Fin.last n)) :=
      fun i j heq ↦ hxLast (Finset.mem_union_left _ (Finset.mem_union_right _
        (Finset.mem_image.mpr ⟨(i, j), Finset.mem_univ _, heq.symm⟩)))
    let x : Fin (n + 1) → ℝ := Fin.snoc x₀ xLast
    refine ⟨x, ?_, ?_⟩
    · intro a b
      refine Fin.lastCases (motive := fun a ↦ (x a, h a) = (x b, h b) → a = b) ?_ (fun a' ↦ ?_) a
      · refine Fin.lastCases (motive := fun b ↦ (x (Fin.last n), h (Fin.last n)) = (x b, h b) →
            Fin.last n = b) (fun _ ↦ rfl) (fun b' hEq ↦ ?_) b
        exfalso
        have hfst : xLast = x₀ b' := by simpa [x] using congrArg Prod.fst hEq
        exact hx₁ b' hfst
      · refine Fin.lastCases (motive := fun b ↦ (x a'.castSucc, h a'.castSucc) = (x b, h b) →
            a'.castSucc = b) (fun hEq ↦ ?_) (fun b' hEq ↦ ?_) b
        · exfalso
          have hfst : x₀ a' = xLast := by simpa [x] using congrArg Prod.fst hEq
          exact hx₁ a' hfst.symm
        · have hEq' : (x₀ a', h a'.castSucc) = (x₀ b', h b'.castSucc) := by
            simpa [x] using hEq
          exact congrArg Fin.castSucc (hinj₀ hEq')
    · -- Three distinct points with `h i ≠ h j` cannot be collinear:
      have hcol_equiv : ∀ {a b c : Fin (n + 1)}, h a ≠ h b → h a ≠ h c →
          linearInterp (x a) (h a) (x b) (h b) (h c) = x c →
          linearInterp (x a) (h a) (x c) (h c) (h b) = x b := by
        intro a b c hab hac hEq
        have hab' : h b - h a ≠ 0 := sub_ne_zero.mpr hab.symm
        have hac' : h c - h a ≠ 0 := sub_ne_zero.mpr hac.symm
        unfold linearInterp at hEq ⊢
        field_simp [hab', hac'] at hEq ⊢
        linarith
      intro i j k
      revert i j k
      refine fun i ↦ Fin.lastCases ?_ (fun i' ↦ ?_) i
      · refine fun j ↦ Fin.lastCases (fun _ _ _ _ _ _ ↦ by contradiction) (fun j' ↦ ?_) j
        refine fun k ↦ Fin.lastCases (fun _ _ _ _ _ ↦ by contradiction)
          (fun k' _ _ hjk hhij hEq ↦ ?_) k
        have hjk' : j' ≠ k' := fun h' ↦ hjk (congrArg Fin.castSucc h')
        by_cases hhjk : h j'.castSucc = h k'.castSucc
        · rw [← hhjk, linearInterp_right hhij] at hEq
          have hxjk : x₀ j' = x₀ k' := by simpa [x] using hEq
          exact hjk' (hinj₀ (Prod.ext hxjk hhjk))
        · have hsym : linearInterp (x j'.castSucc) (h j'.castSucc)
              (x (Fin.last n)) (h (Fin.last n)) (h k'.castSucc) = x k'.castSucc := by
            rwa [linearInterp_symm hhij]
          have hrew := hcol_equiv hhij.symm hhjk hsym
          exact hx₂ j' k' (by simpa [x] using hrew.symm)
      · refine fun j ↦ Fin.lastCases ?_ (fun j' ↦ ?_) j
        · refine fun k ↦ Fin.lastCases (fun _ _ _ _ _ ↦ by contradiction)
            (fun k' _ hik _ hhij hEq ↦ ?_) k
          have hik' : i' ≠ k' := fun h' ↦ hik (congrArg Fin.castSucc h')
          by_cases hhik : h i'.castSucc = h k'.castSucc
          · rw [← hhik, linearInterp_left] at hEq
            have hxik : x₀ i' = x₀ k' := by simpa [x] using hEq
            exact hik' (hinj₀ (Prod.ext hxik hhik))
          · have hrew := hcol_equiv hhij hhik hEq
            exact hx₂ i' k' (by simpa [x] using hrew.symm)
        · refine fun k ↦ Fin.lastCases (fun _ _ _ _ hEq ↦ ?_)
            (fun k' hij hik hjk hhij hEq ↦ ?_) k
          · exact hx₂ i' j' (by simpa [x] using hEq.symm)
          · have hij' : i' ≠ j' := fun h' ↦ hij (congrArg Fin.castSucc h')
            have hik' : i' ≠ k' := fun h' ↦ hik (congrArg Fin.castSucc h')
            have hjk' : j' ≠ k' := fun h' ↦ hjk (congrArg Fin.castSucc h')
            exact hcol₀ i' j' k' hij' hik' hjk' hhij (by simpa [x] using hEq)

/-- Every finite Reeb graph admits a straight-line Reeb drawing with finitely many crossings
(and in particular `R.crossingNumber < ⊤`). -/
theorem exists_straightLine_finite_crossings [Finite V] (R : ReebGraph V) :
    ∃ D : ReebDrawing R, D.IsStraightLine ∧ D.crossingCount < ⊤ := by
  classical
  obtain ⟨n, ⟨e⟩⟩ := Finite.exists_equiv_fin V
  obtain ⟨xFin, hinjFin, hcolFin⟩ := exists_generalPosition_xPos n (fun i ↦ R.height (e.symm i))
  let xPos : V → ℝ := fun v ↦ xFin (e v)
  have hinj : Function.Injective (fun v ↦ (xPos v, R.height v)) := by
    intro u v huv
    have h1 : xFin (e u) = xFin (e v) := congrArg Prod.fst huv
    have h2 : R.height (e.symm (e u)) = R.height (e.symm (e v)) := by
      simpa using congrArg Prod.snd huv
    exact e.injective (hinjFin (Prod.ext h1 h2))
  have havoid : ∀ ⦃u v : V⦄ (_ : R.graph.Adj u v) (w : V),
      R.lo u v < R.height w → R.height w < R.hi u v →
      linearInterp (xPos u) (R.height u) (xPos v) (R.height v) (R.height w) ≠ xPos w := by
    intro u v hadj w hlo hhi
    have huv : u ≠ v := hadj.ne
    have huw : u ≠ w := by
      rintro rfl
      rcases lt_or_gt_of_ne (R.height_ne_of_adj hadj) with hlt | hgt
      · simp [ReebGraph.lo, min_eq_left hlt.le] at hlo
      · simp [ReebGraph.hi, max_eq_left hgt.le] at hhi
    have hvw : v ≠ w := by
      rintro rfl
      rcases lt_or_gt_of_ne (R.height_ne_of_adj hadj) with hlt | hgt
      · simp [ReebGraph.hi, max_eq_right hlt.le] at hhi
      · simp [ReebGraph.lo, min_eq_right hgt.le] at hlo
    have hhuv : R.height (e.symm (e u)) ≠ R.height (e.symm (e v)) := by
      simpa using R.height_ne_of_adj hadj
    have hcol := hcolFin (e u) (e v) (e w) (e.injective.ne huv) (e.injective.ne huw)
      (e.injective.ne hvw) hhuv
    simpa [xPos] using hcol
  let D := ReebDrawing.ofStraightLine R xPos hinj havoid
  refine ⟨D, ReebDrawing.ofStraightLine_isStraightLine R xPos hinj havoid, ?_⟩
  -- Every crossing pair in `D` meets at a unique height because no three vertices are collinear
  -- (so no two distinct edges can have the same slope AND share a point!).
  have huniq : ∀ p y₁ y₂, D.EdgeCrossesAt p y₁ → D.EdgeCrossesAt p y₂ → y₁ = y₂ := by
    intro p y₁ y₂ hc₁ hc₂
    rcases hc₁ with ⟨u₁, v₁, u₂, v₂, h₁, h₂, rfl, hne, hlo₁, hhi₁, hlo₂, hhi₂, hx₁⟩
    rw [D.edgeCrossesAt_mk_iff h₁ h₂ y₂] at hc₂
    rcases hc₂ with ⟨_, _, _, _, _, hx₂⟩
    by_cases hslope : (xPos v₁ - xPos u₁) / (R.height v₁ - R.height u₁) =
        (xPos v₂ - xPos u₂) / (R.height v₂ - R.height u₂)
    · exfalso
      -- Same slope + common point `y₁` means the two affine lines are identical,
      -- so `u₂` or `v₂` (whichever is not in `{u₁, v₁}`) is collinear with `u₁, v₁`!
      have hline : ∀ y : ℝ,
          linearInterp (xPos u₁) (R.height u₁) (xPos v₁) (R.height v₁) y =
            linearInterp (xPos u₂) (R.height u₂) (xPos v₂) (R.height v₂) y := by
        intro y
        have h1d : R.height v₁ - R.height u₁ ≠ 0 := sub_ne_zero.mpr (R.height_ne_of_adj h₁).symm
        have h2d : R.height v₂ - R.height u₂ ≠ 0 := sub_ne_zero.mpr (R.height_ne_of_adj h₂).symm
        simp only [D, ReebDrawing.ofStraightLine_xEdge, linearInterp] at hx₁ ⊢
        have hmul1 : (y - R.height u₁) / (R.height v₁ - R.height u₁) * (xPos v₁ - xPos u₁) -
            (y₁ - R.height u₁) / (R.height v₁ - R.height u₁) * (xPos v₁ - xPos u₁) =
            (y - y₁) * ((xPos v₁ - xPos u₁) / (R.height v₁ - R.height u₁)) := by
          field_simp [h1d]; ring
        have hmul2 : (y - R.height u₂) / (R.height v₂ - R.height u₂) * (xPos v₂ - xPos u₂) -
            (y₁ - R.height u₂) / (R.height v₂ - R.height u₂) * (xPos v₂ - xPos u₂) =
            (y - y₁) * ((xPos v₂ - xPos u₂) / (R.height v₂ - R.height u₂)) := by
          field_simp [h2d]; ring
        rw [hslope] at hmul1
        linarith
      have hex : ∃ w : V, (w = u₂ ∨ w = v₂) ∧ w ≠ u₁ ∧ w ≠ v₁ := by
        by_contra hall
        push Not at hall
        have hu2 : u₂ = u₁ ∨ u₂ = v₁ := by
          by_cases h1u : u₂ = u₁
          · exact Or.inl h1u
          · exact Or.inr (hall u₂ (Or.inl rfl) h1u)
        have hv2 : v₂ = u₁ ∨ v₂ = v₁ := by
          by_cases h1v : v₂ = u₁
          · exact Or.inl h1v
          · exact Or.inr (hall v₂ (Or.inr rfl) h1v)
        rcases hu2 with rfl | rfl <;> rcases hv2 with rfl | rfl
        · exact h₂.ne rfl
        · exact hne rfl
        · exact hne Sym2.eq_swap
        · exact h₂.ne rfl
      obtain ⟨w, hw_mem, hwu₁, hwv₁⟩ := hex
      have hcol := hcolFin (e u₁) (e v₁) (e w) (e.injective.ne h₁.ne)
        (e.injective.ne hwu₁.symm) (e.injective.ne hwv₁.symm) (by simpa using R.height_ne_of_adj h₁)
      have hval := hline (R.height w)
      rcases hw_mem with rfl | rfl
      · rw [linearInterp_left] at hval
        exact hcol (by simpa [xPos] using hval)
      · rw [linearInterp_right (R.height_ne_of_adj h₂)] at hval
        exact hcol (by simpa [xPos] using hval)
    · exact linearInterp_sub_eq_zero_unique (R.height_ne_of_adj h₁) (R.height_ne_of_adj h₂)
        hslope hx₁ hx₂
  rw [D.crossingCount_eq_pairCrossingCount_of_unique huniq]
  exact ENat.natCast_lt_top _

theorem crossingNumber_lt_top [Finite V] (R : ReebGraph V) : R.crossingNumber < ⊤ := by
  obtain ⟨D, _, hlt⟩ := R.exists_straightLine_finite_crossings
  exact lt_of_le_of_lt (R.crossingNumber_le D) hlt

/-- Every finite Reeb graph admits an optimal drawing achieving `R.crossingNumber`. -/
theorem exists_optimal_drawing [Finite V] (R : ReebGraph V) :
    ∃ D : ReebDrawing R, D.crossingCount = R.crossingNumber := by
  obtain ⟨D₀, _, hlt⟩ := R.exists_straightLine_finite_crossings
  let S : Set ℕ := {k : ℕ | ∃ D : ReebDrawing R, D.crossingCount = (k : ℕ∞)}
  have hS : S.Nonempty := by
    lift D₀.crossingCount to ℕ using hlt.ne with k hk
    exact ⟨k, D₀, hk.symm⟩
  obtain ⟨D, hD⟩ := Nat.sInf_mem hS
  refine ⟨D, le_antisymm ?_ (R.crossingNumber_le D)⟩
  rw [hD]
  refine R.le_crossingNumber fun D' ↦ ?_
  by_cases htop : D'.crossingCount = ⊤
  · rw [htop]; exact le_top
  · lift D'.crossingCount to ℕ using htop with m hm
    have hmS : m ∈ S := ⟨D', hm.symm⟩
    exact_mod_cast Nat.sInf_le hmS

end ReebGraph

/-! ### Unconditional Non-Degenerate Intended-Domain Witnesses -/

/-- A concrete 4-vertex star `K_{1,3}` Reeb graph with heights `0, 1, 2, 3`: center at height `1`,
one downward leaf at `0`, and two upward leaves at `2, 3`. -/
def starGenericReebGraph : ReebGraph (Fin 4) where
  graph := SimpleGraph.fromRel fun i j ↦ i = 1 ∧ j ≠ 1
  height i := (i : ℝ)
  height_ne_of_adj := by
    intro u v hadj
    exact Nat.cast_injective.ne (Fin.val_ne_of_ne hadj.ne)

/-- Unconditional non-vacuity witness: `starGenericReebGraph` is a non-degenerate finite generic
Reeb graph with `Nontrivial (Fin 4)` and both degree-1 and degree-3 vertices. -/
theorem nonvacuity_isGeneric :
    ∃ R : ReebGraph (Fin 4), R.IsGeneric ∧ R.deg 1 = 3 ∧ R.deg 0 = 1 := by
  classical
  refine ⟨starGenericReebGraph, ⟨?_, ?_, ?_⟩, ?_, ?_⟩
  · intro a b hab
    exact Fin.ext (Nat.cast_injective hab)
  · intro v
    have hdeg : ∀ u : Fin 4,
        starGenericReebGraph.deg u = if u = 1 then 3 else 1 := by
      intro u
      have hset : starGenericReebGraph.graph.neighborSet u =
          if u = 1 then ({0, 2, 3} : Finset (Fin 4)) else ({1} : Finset (Fin 4)) := by
        ext w
        fin_cases u <;> fin_cases w <;>
          simp [starGenericReebGraph, SimpleGraph.fromRel]
      rw [ReebGraph.deg, hset]
      split_ifs <;> simp
    rw [hdeg v]
    split_ifs <;> simp
  · intro v
    have hdn : starGenericReebGraph.downNeighbors v =
        if v = 0 then (∅ : Finset (Fin 4))
        else if v = 1 then ({0} : Finset (Fin 4))
        else ({1} : Finset (Fin 4)) := by
      ext w
      fin_cases v <;> fin_cases w <;>
        simp [ReebGraph.downNeighbors, starGenericReebGraph, SimpleGraph.fromRel]
    have hup : starGenericReebGraph.upNeighbors v =
        if v = 0 then ({1} : Finset (Fin 4))
        else if v = 1 then ({2, 3} : Finset (Fin 4))
        else (∅ : Finset (Fin 4)) := by
      ext w
      fin_cases v <;> fin_cases w <;>
        simp [ReebGraph.upNeighbors, starGenericReebGraph, SimpleGraph.fromRel]
    rw [ReebGraph.downDeg, ReebGraph.upDeg, hdn, hup]
    split_ifs <;> simp
  · have hset : starGenericReebGraph.graph.neighborSet 1 = ({0, 2, 3} : Finset (Fin 4)) := by
      ext w
      fin_cases w <;> simp [starGenericReebGraph, SimpleGraph.fromRel]
    rw [ReebGraph.deg, hset]
    simp
  · have hset : starGenericReebGraph.graph.neighborSet 0 = ({1} : Finset (Fin 4)) := by
      ext w
      fin_cases w <;> simp [starGenericReebGraph, SimpleGraph.fromRel]
    rw [ReebGraph.deg, hset]
    simp

/-- A concrete 3-vertex path Reeb graph on `Fin 3` with heights `0, 1, 2`. -/
def pathRefinedReebGraph : ReebGraph (Fin 3) where
  graph := SimpleGraph.fromRel fun i j ↦ (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 2)
  height i := (i : ℝ)
  height_ne_of_adj := by
    intro u v hadj
    exact Nat.cast_injective.ne (Fin.val_ne_of_ne hadj.ne)

/-- Unconditional non-vacuity witness: `pathRefinedReebGraph` is a refined Reeb graph admitting a
zero-crossing straight-line drawing. -/
theorem nonvacuity_isRefined_and_drawing :
    ∃ (R : ReebGraph (Fin 3)) (D : ReebDrawing R),
      R.IsRefined ∧ D.IsStraightLine ∧ D.crossingCount = 0 := by
  classical
  refine ⟨pathRefinedReebGraph, ReebDrawing.ofStraightLine pathRefinedReebGraph (fun i ↦ (i : ℝ))
    (fun a b h ↦ Fin.ext (Nat.cast_injective (congrArg Prod.snd h))) ?_, ?_,
    ReebDrawing.ofStraightLine_isStraightLine _ _ _ _, ?_⟩
  · intro u v hadj w hlo hhi
    fin_cases u <;> fin_cases v <;> fin_cases w <;>
      simp_all [pathRefinedReebGraph, ReebGraph.lo, ReebGraph.hi, SimpleGraph.fromRel] <;>
      linarith
  · refine ⟨?_, ?_⟩
    · intro u v hadj
      refine ⟨pathRefinedReebGraph.height_ne_of_adj hadj, fun w ⟨hlo, hhi⟩ ↦ ?_⟩
      fin_cases u <;> fin_cases v <;> fin_cases w <;>
        simp_all [pathRefinedReebGraph, ReebGraph.lo, ReebGraph.hi, SimpleGraph.fromRel] <;>
        linarith
    · intro v
      have hdn : pathRefinedReebGraph.downNeighbors v =
          if v = 0 then (∅ : Finset (Fin 3))
          else if v = 1 then ({0} : Finset (Fin 3))
          else ({1} : Finset (Fin 3)) := by
        ext w
        fin_cases v <;> fin_cases w <;>
          simp [ReebGraph.downNeighbors, pathRefinedReebGraph, SimpleGraph.fromRel]
      have hup : pathRefinedReebGraph.upNeighbors v =
          if v = 0 then ({1} : Finset (Fin 3))
          else if v = 1 then ({2} : Finset (Fin 3))
          else (∅ : Finset (Fin 3)) := by
        ext w
        fin_cases v <;> fin_cases w <;>
          simp [ReebGraph.upNeighbors, pathRefinedReebGraph, SimpleGraph.fromRel]
      have hdg : pathRefinedReebGraph.graph.neighborSet v =
          if v = 0 then ({1} : Finset (Fin 3))
          else if v = 1 then ({0, 2} : Finset (Fin 3))
          else ({1} : Finset (Fin 3)) := by
        ext w
        fin_cases v <;> fin_cases w <;>
          simp [pathRefinedReebGraph, SimpleGraph.fromRel]
      rw [ReebGraph.downDeg, ReebGraph.upDeg, ReebGraph.deg, hdn, hup, hdg]
      split_ifs <;> simp
  · rw [ReebDrawing.crossingCount_eq_zero_iff]
    intro u₁ v₁ u₂ v₂ h₁ h₂ hne y hlo₁ hhi₁ hlo₂ hhi₂
    have hadj₁ : (u₁ = 0 ∧ v₁ = 1) ∨ (u₁ = 1 ∧ v₁ = 0) ∨ (u₁ = 1 ∧ v₁ = 2) ∨ (u₁ = 2 ∧ v₁ = 1) := by
      fin_cases u₁ <;> fin_cases v₁ <;>
        simp_all [pathRefinedReebGraph, SimpleGraph.fromRel]
    have hadj₂ : (u₂ = 0 ∧ v₂ = 1) ∨ (u₂ = 1 ∧ v₂ = 0) ∨ (u₂ = 1 ∧ v₂ = 2) ∨ (u₂ = 2 ∧ v₂ = 1) := by
      fin_cases u₂ <;> fin_cases v₂ <;>
        simp_all [pathRefinedReebGraph, SimpleGraph.fromRel]
    rcases hadj₁ with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      rcases hadj₂ with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      simp_all [pathRefinedReebGraph, ReebGraph.lo, ReebGraph.hi, Sym2.eq_swap] <;>
      linarith

end Papers.arxiv_2504_21329
