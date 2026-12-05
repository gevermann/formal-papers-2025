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

public import PaperLib.Combinatorics.Grid.HexagonalLattice
public import PaperLib.Combinatorics.Grid.Polyomino
public import PaperLib.Combinatorics.Grid.RectGrid
public import Papers.arxiv_2506_14522.Defs

import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Infinite Rectangular, Triangular, and Hexagonal Grid TRVGs

Formalization of Section 4 (`\section{Grid Graph}\label{secgrid}`, lines 417–758) of Juntarapomdach
and Kittipassorn, *Transparent Rectangle Visibility Graphs* (`arXiv:2506.14522v1`), proving
Theorem 1(iv), Theorem 1(v), and Theorem 1(vi): the infinite rectangular, triangular, and hexagonal
grid graphs are transparent rectangle visibility graphs (TRVGs), together with the induced finite
rectangular grid corollary.

## Main declarations

- **Infinite and finite rectangular grids (Theorem 1(iv))**: `rectGridBox`, `rectGridPlaneRect`,
  `rectGridPlaneRect_center_shift`, `isBoundingBox_rectGridPlaneRect`,
  `pairwise_nonOverlapping_rectGridPlaneRect`, `trvgGraph_rectGridPlaneRect`,
  `isTRVG_gridGraphZ2`, `isTRVG_rectGridGraph`.
- **Infinite triangular grid (Theorem 1(v))**: `paperTriGridGraph`, `paperTriGridIso`,
  `triRowBox`, `triGridPlaneRect`, `triGridPlaneRect_odd_sight_eq`,
  `isBoundingBox_triGridPlaneRect_row`, `pairwise_nonOverlapping_triGridPlaneRect`,
  `trvgGraph_triGridPlaneRect`, `isTRVG_paperTriGridGraph`, `isTRVG_triangularLatticeGraph`.
- **Infinite hexagonal grid (Theorem 1(vi))**: `paperHexVertSet`, `mem_paperHexVertSet_iff_emod`,
  `paperHexGridGraph`, `paperHexGridIso`, `isTRVG_paperHexGridGraph`,
  `isTRVG_hexagonalLatticeGraph`.

## Source correspondence

Corresponds to Theorem 1(iv)–(vi) and Section 4 (`\label{secgrid}`,
Figures 4–7 `\label{fig:rectangleside}`) of
`TRVGs.tex` (`arXiv:2506.14522v1`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2506_14522

open SimpleGraph Combinatorics.Grid

/-! ### Bounded order-preserving compression into `(-1/2, 1/2)` -/

private noncomputable def gridPsi (t : ℝ) : ℝ :=
  t / (2 * (|t| + 1))

private lemma gridPsi_den_pos (t : ℝ) : 0 < 2 * (|t| + 1) := by
  have h : 0 ≤ |t| := abs_nonneg t
  linarith

private lemma neg_half_lt_gridPsi (t : ℝ) : -1 / 2 < gridPsi t := by
  unfold gridPsi
  rw [lt_div_iff₀ (gridPsi_den_pos t)]
  linarith [neg_abs_le t]

private lemma gridPsi_lt_half (t : ℝ) : gridPsi t < 1 / 2 := by
  unfold gridPsi
  rw [div_lt_iff₀ (gridPsi_den_pos t)]
  linarith [le_abs_self t]

private lemma gridPsi_strictMono : StrictMono gridPsi := by
  intro a b hab
  unfold gridPsi
  rw [div_lt_div_iff₀ (gridPsi_den_pos a) (gridPsi_den_pos b)]
  rcases le_or_gt 0 a with ha | ha
  · have hb : 0 < b := lt_of_le_of_lt ha hab
    rw [abs_of_nonneg ha, abs_of_pos hb]; nlinarith
  · rcases le_or_gt b 0 with hb | hb
    · rw [abs_of_neg ha, abs_of_nonpos hb]; nlinarith
    · exact lt_trans (mul_neg_of_neg_of_pos ha (gridPsi_den_pos b))
        (mul_pos hb (gridPsi_den_pos a))

private lemma gridPsi_lt_iff {a b : ℝ} : gridPsi a < gridPsi b ↔ a < b :=
  gridPsi_strictMono.lt_iff_lt

private lemma gridPsi_le_iff {a b : ℝ} : gridPsi a ≤ gridPsi b ↔ a ≤ b :=
  gridPsi_strictMono.le_iff_le

private lemma adj_int_of_real_bounds {a b : ℤ} (hab : a ≠ b)
    (h1 : (b : ℝ) - 2 < (a : ℝ)) (h2 : (a : ℝ) < (b : ℝ) + 2) : a = b + 1 ∨ a = b - 1 := by
  have h1Z : b - 2 < a := by exact_mod_cast h1
  have h2Z : a < b + 2 := by exact_mod_cast h2
  omega

private lemma false_of_real_unit_bounds {a b : ℤ} (hab : a ≠ b)
    (h1 : (b : ℝ) - 1 < (a : ℝ)) (h2 : (a : ℝ) < (b : ℝ) + 1) : False := by
  have h1Z : b - 1 < a := by exact_mod_cast h1
  have h2Z : a < b + 1 := by exact_mod_cast h2
  omega

private lemma step_int_of_real_bounds {a b : ℤ}
    (h1 : (a : ℝ) - 2 < (b : ℝ)) (h2 : (b : ℝ) < (a : ℝ) + 1) : b = a - 1 ∨ b = a := by
  have h1Z : a - 2 < b := by exact_mod_cast h1
  have h2Z : b < a + 1 := by exact_mod_cast h2
  omega

/-! ### Section 4.1: Infinite and Finite Rectangular Grid Graphs (Theorem 1(iv), Figure 4) -/

/-- Unit square bounding box `B_{i,j} = [i - 1/2, i + 1/2] × [j - 1/2, j + 1/2]` centered at
`(i, j) ∈ ℤ × ℤ` (`TRVGs.tex:426`, Figure 4 `\label{fig:rectangleside}`). -/
noncomputable def rectGridBox (p : ℤ × ℤ) : PlaneRect where
  xMin := (p.1 : ℝ) - 1 / 2
  xMax := (p.1 : ℝ) + 1 / 2
  yMin := (p.2 : ℝ) - 1 / 2
  yMax := (p.2 : ℝ) + 1 / 2
  hx := by linarith
  hy := by linarith

@[simp] lemma rectGridBox_xMin (p : ℤ × ℤ) : (rectGridBox p).xMin = (p.1 : ℝ) - 1 / 2 := by rfl
@[simp] lemma rectGridBox_xMax (p : ℤ × ℤ) : (rectGridBox p).xMax = (p.1 : ℝ) + 1 / 2 := by rfl
@[simp] lemma rectGridBox_yMin (p : ℤ × ℤ) : (rectGridBox p).yMin = (p.2 : ℝ) - 1 / 2 := by rfl
@[simp] lemma rectGridBox_yMax (p : ℤ × ℤ) : (rectGridBox p).yMax = (p.2 : ℝ) + 1 / 2 := by rfl

/-- Plane rectangle `R_{i,j}` representing vertex `v_{i,j}` of the infinite rectangular grid inside
`rectGridBox (i, j)` (`TRVGs.tex:426–438`, Figure 4 `\label{fig:rectangleside}`), whose center lies
strictly lower than `R_{i-1,j}` and strictly to the right of `R_{i,j-1}`. -/
noncomputable def rectGridPlaneRect (p : ℤ × ℤ) : PlaneRect where
  xMin := (p.1 : ℝ) + gridPsi ((p.2 : ℝ) - 3 / 4)
  xMax := (p.1 : ℝ) + gridPsi ((p.2 : ℝ) + 3 / 4)
  yMin := (p.2 : ℝ) + gridPsi (-(p.1 : ℝ) - 3 / 4)
  yMax := (p.2 : ℝ) + gridPsi (-(p.1 : ℝ) + 3 / 4)
  hx := (add_lt_add_iff_left _).mpr (gridPsi_strictMono (by linarith))
  hy := (add_lt_add_iff_left _).mpr (gridPsi_strictMono (by linarith))

/-- Center-monotonicity property (`TRVGs.tex:428`): the center of `R_{i,j}` is strictly lower than
that of `R_{i-1,j}` and strictly to the right of that of `R_{i,j-1}` for all `i, j ∈ ℤ`. -/
theorem rectGridPlaneRect_center_shift (i j : ℤ) :
    ((rectGridPlaneRect (i, j)).yMin + (rectGridPlaneRect (i, j)).yMax) / 2 <
        ((rectGridPlaneRect (i - 1, j)).yMin + (rectGridPlaneRect (i - 1, j)).yMax) / 2 ∧
      ((rectGridPlaneRect (i, j - 1)).xMin + (rectGridPlaneRect (i, j - 1)).xMax) / 2 <
        ((rectGridPlaneRect (i, j)).xMin + (rectGridPlaneRect (i, j)).xMax) / 2 := by
  dsimp only [rectGridPlaneRect]
  refine ⟨?_, ?_⟩
  · have h1 : gridPsi (-(i : ℝ) - 3 / 4) < gridPsi (-((i - 1 : ℤ) : ℝ) - 3 / 4) :=
      gridPsi_strictMono (by push_cast; linarith)
    have h2 : gridPsi (-(i : ℝ) + 3 / 4) < gridPsi (-((i - 1 : ℤ) : ℝ) + 3 / 4) :=
      gridPsi_strictMono (by push_cast; linarith)
    linarith
  · have h1 : gridPsi (((j - 1 : ℤ) : ℝ) - 3 / 4) < gridPsi ((j : ℝ) - 3 / 4) :=
      gridPsi_strictMono (by push_cast; linarith)
    have h2 : gridPsi (((j - 1 : ℤ) : ℝ) + 3 / 4) < gridPsi ((j : ℝ) + 3 / 4) :=
      gridPsi_strictMono (by push_cast; linarith)
    linarith

private lemma rectGridPlaneRect_strict_bounds (p : ℤ × ℤ) :
    (rectGridBox p).xMin < (rectGridPlaneRect p).xMin ∧
      (rectGridPlaneRect p).xMax < (rectGridBox p).xMax ∧
      (rectGridBox p).yMin < (rectGridPlaneRect p).yMin ∧
      (rectGridPlaneRect p).yMax < (rectGridBox p).yMax := by
  dsimp only [rectGridBox, rectGridPlaneRect]
  exact ⟨by linarith [neg_half_lt_gridPsi ((p.2 : ℝ) - 3 / 4)],
    by linarith [gridPsi_lt_half ((p.2 : ℝ) + 3 / 4)],
    by linarith [neg_half_lt_gridPsi (-(p.1 : ℝ) - 3 / 4)],
    by linarith [gridPsi_lt_half (-(p.1 : ℝ) + 3 / 4)]⟩

private lemma rectGridBox_covers_self (p : ℤ × ℤ) :
    (rectGridBox p).Covers (rectGridPlaneRect p) := by
  rw [PlaneRect.covers_iff]
  obtain ⟨h1, h2, h3, h4⟩ := rectGridPlaneRect_strict_bounds p
  exact ⟨h1.le, h2.le, h3.le, h4.le⟩

private lemma nonOverlapping_rectGridBox {p q : ℤ × ℤ} (hpq : p ≠ q) :
    (rectGridBox p).NonOverlapping (rectGridBox q) := by
  rw [PlaneRect.nonOverlapping_iff]
  simp only [rectGridBox_xMax, rectGridBox_xMin, rectGridBox_yMax, rectGridBox_yMin]
  have hne : p.1 + 1 ≤ q.1 ∨ q.1 + 1 ≤ p.1 ∨ p.2 + 1 ≤ q.2 ∨ q.2 + 1 ≤ p.2 := by
    rcases p with ⟨i₁, j₁⟩; rcases q with ⟨i₂, j₂⟩
    simp only [ne_eq, Prod.mk.injEq] at hpq; omega
  rcases hne with h | h | h | h
  · left; linarith [show (p.1 : ℝ) + 1 ≤ q.1 by exact_mod_cast h]
  · right; left; linarith [show (q.1 : ℝ) + 1 ≤ p.1 by exact_mod_cast h]
  · right; right; left; linarith [show (p.2 : ℝ) + 1 ≤ q.2 by exact_mod_cast h]
  · right; right; right; linarith [show (q.2 : ℝ) + 1 ≤ p.2 by exact_mod_cast h]

/-- Each unit square `rectGridBox p` is a bounding box of `{p}` for `rectGridPlaneRect`
(`TRVGs.tex:426`). -/
theorem isBoundingBox_rectGridPlaneRect (p : ℤ × ℤ) :
    IsBoundingBox rectGridPlaneRect {p} (rectGridBox p) := by
  rw [isBoundingBox_def]
  refine ⟨fun u hu ↦ ?_, fun v hv ↦ ?_⟩
  · rw [Set.mem_singleton_iff] at hu; rw [hu]; exact rectGridBox_covers_self p
  · rw [Set.mem_singleton_iff] at hv
    exact (PlaneRect.NonOverlapping.of_covers_left (rectGridBox_covers_self v)
      (nonOverlapping_rectGridBox hv)).symm

/-- Distinct vertices receive non-overlapping rectangles under `rectGridPlaneRect`. -/
theorem pairwise_nonOverlapping_rectGridPlaneRect :
    Pairwise fun p q ↦ (rectGridPlaneRect p).NonOverlapping (rectGridPlaneRect q) := by
  intro p q hpq
  have hbb := isBoundingBox_rectGridPlaneRect p
  rw [isBoundingBox_def] at hbb
  exact PlaneRect.NonOverlapping.of_covers_left
    (hbb.1 p (Set.mem_singleton p)) (hbb.2 q hpq.symm)

private lemma rectGridPlaneRect_seeHoriz_iff {p q : ℤ × ℤ} (hpq : p ≠ q) :
    (rectGridPlaneRect p).SeeHoriz (rectGridPlaneRect q) ↔
      p.2 = q.2 ∧ (p.1 = q.1 + 1 ∨ p.1 = q.1 - 1) := by
  rw [PlaneRect.seeHoriz_iff]
  constructor
  · rintro ⟨h1, h2⟩
    obtain ⟨_, _, hp1, hp2⟩ := rectGridPlaneRect_strict_bounds p
    obtain ⟨_, _, hq1, hq2⟩ := rectGridPlaneRect_strict_bounds q
    have hj : p.2 = q.2 := by
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · linarith [show (p.2 : ℝ) + 1 ≤ q.2 by exact_mod_cast Int.add_one_le_iff.mpr hlt,
          show (rectGridBox p).yMax = (p.2 : ℝ) + 1 / 2 from rfl,
          show (rectGridBox q).yMin = (q.2 : ℝ) - 1 / 2 from rfl]
      · linarith [show (q.2 : ℝ) + 1 ≤ p.2 by exact_mod_cast Int.add_one_le_iff.mpr hgt,
          show (rectGridBox p).yMin = (p.2 : ℝ) - 1 / 2 from rfl,
          show (rectGridBox q).yMax = (q.2 : ℝ) + 1 / 2 from rfl]
    dsimp only [rectGridPlaneRect] at h1 h2
    rw [hj, add_lt_add_iff_left, gridPsi_lt_iff] at h1 h2
    exact ⟨hj, adj_int_of_real_bounds (fun hi ↦ hpq (Prod.ext hi hj)) (by linarith) (by linarith)⟩
  · rintro ⟨hj, hi⟩
    dsimp only [rectGridPlaneRect]
    rw [hj, add_lt_add_iff_left, add_lt_add_iff_left, gridPsi_lt_iff, gridPsi_lt_iff]
    rcases hi with hi | hi
    · have hiR : (p.1 : ℝ) = q.1 + 1 := by exact_mod_cast hi
      exact ⟨by linarith, by linarith⟩
    · have hiR : (p.1 : ℝ) = q.1 - 1 := by exact_mod_cast hi
      exact ⟨by linarith, by linarith⟩

private lemma rectGridPlaneRect_seeVert_iff {p q : ℤ × ℤ} (hpq : p ≠ q) :
    (rectGridPlaneRect p).SeeVert (rectGridPlaneRect q) ↔
      p.1 = q.1 ∧ (p.2 = q.2 + 1 ∨ p.2 = q.2 - 1) := by
  rw [PlaneRect.seeVert_iff]
  constructor
  · rintro ⟨h1, h2⟩
    obtain ⟨hp1, hp2, _, _⟩ := rectGridPlaneRect_strict_bounds p
    obtain ⟨hq1, hq2, _, _⟩ := rectGridPlaneRect_strict_bounds q
    have hi : p.1 = q.1 := by
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · linarith [show (p.1 : ℝ) + 1 ≤ q.1 by exact_mod_cast Int.add_one_le_iff.mpr hlt,
          show (rectGridBox p).xMax = (p.1 : ℝ) + 1 / 2 from rfl,
          show (rectGridBox q).xMin = (q.1 : ℝ) - 1 / 2 from rfl]
      · linarith [show (q.1 : ℝ) + 1 ≤ p.1 by exact_mod_cast Int.add_one_le_iff.mpr hgt,
          show (rectGridBox p).xMin = (p.1 : ℝ) - 1 / 2 from rfl,
          show (rectGridBox q).xMax = (q.1 : ℝ) + 1 / 2 from rfl]
    dsimp only [rectGridPlaneRect] at h1 h2
    rw [hi, add_lt_add_iff_left, gridPsi_lt_iff] at h1 h2
    exact ⟨hi, adj_int_of_real_bounds (fun hj ↦ hpq (Prod.ext hi hj)) (by linarith) (by linarith)⟩
  · rintro ⟨hi, hj⟩
    dsimp only [rectGridPlaneRect]
    rw [hi, add_lt_add_iff_left, add_lt_add_iff_left, gridPsi_lt_iff, gridPsi_lt_iff]
    rcases hj with hj | hj
    · have hjR : (p.2 : ℝ) = q.2 + 1 := by exact_mod_cast hj
      exact ⟨by linarith, by linarith⟩
    · have hjR : (p.2 : ℝ) = q.2 - 1 := by exact_mod_cast hj
      exact ⟨by linarith, by linarith⟩

/-- `rectGridPlaneRect` realizes `Combinatorics.Grid.gridGraphZ2` as its TRVG. -/
theorem trvgGraph_rectGridPlaneRect :
    trvgGraph rectGridPlaneRect = gridGraphZ2 := by
  ext p q
  rw [trvgGraph_adj, PlaneRect.see_def, gridGraphZ2_adj_iff]
  by_cases hpq : p = q
  · subst hpq; simp only [ne_eq, not_true_eq_false, false_and, false_iff]; omega
  · rw [rectGridPlaneRect_seeHoriz_iff hpq, rectGridPlaneRect_seeVert_iff hpq]
    exact ⟨fun h ↦ h.2.symm, fun h ↦ ⟨hpq, h.symm⟩⟩

/-- **Theorem 1(iv)** (`\label{thm:istrvg}`, `TRVGs.tex:138, 422–444`): the infinite rectangular
grid graph `Combinatorics.Grid.gridGraphZ2` is a transparent rectangle visibility graph. -/
theorem isTRVG_gridGraphZ2 : IsTRVG Combinatorics.Grid.gridGraphZ2 := by
  rw [isTRVG_def]
  exact ⟨rectGridPlaneRect, pairwise_nonOverlapping_rectGridPlaneRect,
    trvgGraph_rectGridPlaneRect.symm⟩

/-- Every finite `m × n` rectangular grid graph `Combinatorics.Grid.rectGridGraph m n` is a TRVG as
an induced subgraph of `Combinatorics.Grid.gridGraphZ2` (`TRVGs.tex:128, 422`). -/
theorem isTRVG_rectGridGraph (m n : ℕ) : IsTRVG (Combinatorics.Grid.rectGridGraph m n) :=
  isTRVG_gridGraphZ2.of_embedding (rectGridToZ2Embedding m n)

/-! ### Section 4.2: Infinite Triangular Grid Graph (Theorem 1(v), Figures 5–7) -/

/-- The paper's row and tilted-column coordinate presentation of the infinite triangular grid graph
(`TRVGs.tex:617–623`, Figure 5 `\label{fig:infinitytriangulartile}`), in which `v_{i,j}` is
adjacent to `v_{i±1,j}` in row `j`, `v_{i,j-1}` and `v_{i+1,j-1}` in row `j - 1`, and `v_{i-1,j+1}`
and `v_{i,j+1}` in row `j + 1`. -/
def paperTriGridGraph : SimpleGraph (ℤ × ℤ) where
  Adj p q :=
    q = (p.1 + 1, p.2) ∨ q = (p.1 - 1, p.2) ∨
      q = (p.1, p.2 - 1) ∨ q = (p.1 + 1, p.2 - 1) ∨
      q = (p.1 - 1, p.2 + 1) ∨ q = (p.1, p.2 + 1)
  symm := ⟨by rintro ⟨i₁, j₁⟩ ⟨i₂, j₂⟩ h; simp only [Prod.mk.injEq] at h ⊢; omega⟩
  loopless := ⟨by rintro ⟨i, j⟩ h; simp only [Prod.mk.injEq] at h; omega⟩

/-- Definitional unfolding of adjacency in `paperTriGridGraph`. -/
@[simp]
lemma paperTriGridGraph_adj {p q : ℤ × ℤ} :
    paperTriGridGraph.Adj p q ↔
      q = (p.1 + 1, p.2) ∨ q = (p.1 - 1, p.2) ∨
        q = (p.1, p.2 - 1) ∨ q = (p.1 + 1, p.2 - 1) ∨
        q = (p.1 - 1, p.2 + 1) ∨ q = (p.1, p.2 + 1) := by rfl

/-- Graph isomorphism `(i, j) ↦ (i, -j)` identifying the paper's row/column model
`paperTriGridGraph` with the canonical `SimpleGraph.triangularLatticeGraph`. -/
def paperTriGridIso : paperTriGridGraph ≃g SimpleGraph.triangularLatticeGraph where
  toFun p := (p.1, -p.2)
  invFun p := (p.1, -p.2)
  left_inv p := Prod.ext rfl (neg_neg p.2)
  right_inv p := Prod.ext rfl (neg_neg p.2)
  map_rel_iff' := by
    rintro ⟨i₁, j₁⟩ ⟨i₂, j₂⟩
    simp only [Equiv.coe_fn_mk, ← mem_triangularNeighbors, triangularNeighbors_def,
      Finset.mem_insert, Finset.mem_singleton, paperTriGridGraph_adj, Prod.mk.injEq]
    omega

@[simp] lemma paperTriGridIso_apply (p : ℤ × ℤ) : paperTriGridIso p = (p.1, -p.2) := by rfl
@[simp] lemma paperTriGridIso_symm_apply (p : ℤ × ℤ) :
    paperTriGridIso.symm p = (p.1, -p.2) := by rfl

private lemma eq_two_mul_or_add_one (j : ℤ) :
    (∃ k : ℤ, j = 2 * k) ∨ (∃ k : ℤ, j = 2 * k + 1) := by
  rcases (by omega : j % 2 = 0 ∨ j % 2 = 1) with h | h
  · exact Or.inl ⟨j / 2, by omega⟩
  · exact Or.inr ⟨j / 2, by omega⟩

private lemma ceil_half_int (j : ℤ) : ⌈(j : ℝ) / 2⌉ = (j + 1) / 2 := by
  rcases eq_two_mul_or_add_one j with ⟨k, rfl⟩ | ⟨k, rfl⟩
  · rw [show (2 * k + 1) / 2 = k by omega, show ((2 * k : ℤ) : ℝ) / 2 = k by push_cast; ring,
      Int.ceil_intCast]
  · rw [show (2 * k + 1 + 1) / 2 = k + 1 by omega, Int.ceil_eq_iff]
    constructor <;> · push_cast; linarith

private lemma floor_half_int (j : ℤ) : ⌊(j : ℝ) / 2⌋ = j / 2 := by
  rcases eq_two_mul_or_add_one j with ⟨k, rfl⟩ | ⟨k, rfl⟩
  · rw [show (2 * k) / 2 = k by omega, show ((2 * k : ℤ) : ℝ) / 2 = k by push_cast; ring,
      Int.floor_intCast]
  · rw [show (2 * k + 1) / 2 = k by omega, Int.floor_eq_iff]
    constructor <;> · push_cast; linarith

/-- Unit square bounding box `B_j` for row `j` of the infinite triangular grid, centered at
`(⌈j / 2⌉, ⌊j / 2⌋)` in `ℝ²` (`TRVGs.tex:618`, Figure 6 `\label{fig:trueboxtri}`). -/
noncomputable def triRowBox (j : ℤ) : PlaneRect where
  xMin := (⌈(j : ℝ) / 2⌉ : ℝ) - 1 / 2
  xMax := (⌈(j : ℝ) / 2⌉ : ℝ) + 1 / 2
  yMin := (⌊(j : ℝ) / 2⌋ : ℝ) - 1 / 2
  yMax := (⌊(j : ℝ) / 2⌋ : ℝ) + 1 / 2
  hx := by linarith
  hy := by linarith

@[simp] lemma triRowBox_xMin (j : ℤ) : (triRowBox j).xMin = (⌈(j : ℝ) / 2⌉ : ℝ) - 1 / 2 := by rfl
@[simp] lemma triRowBox_xMax (j : ℤ) : (triRowBox j).xMax = (⌈(j : ℝ) / 2⌉ : ℝ) + 1 / 2 := by rfl
@[simp] lemma triRowBox_yMin (j : ℤ) : (triRowBox j).yMin = (⌊(j : ℝ) / 2⌋ : ℝ) - 1 / 2 := by rfl
@[simp] lemma triRowBox_yMax (j : ℤ) : (triRowBox j).yMax = (⌊(j : ℝ) / 2⌋ : ℝ) + 1 / 2 := by rfl

private noncomputable def triEvenRect (i k : ℤ) : PlaneRect where
  xMin := (k : ℝ) + gridPsi (i : ℝ)
  xMax := (k : ℝ) + gridPsi ((i : ℝ) + 1)
  yMin := (k : ℝ) + gridPsi ((i : ℝ) - 1 / 2)
  yMax := (k : ℝ) + gridPsi ((i : ℝ) + 3 / 2)
  hx := (add_lt_add_iff_left _).mpr (gridPsi_strictMono (by linarith))
  hy := (add_lt_add_iff_left _).mpr (gridPsi_strictMono (by linarith))

private noncomputable def triOddRect (i k : ℤ) : PlaneRect where
  xMin := ((k + 1 : ℤ) : ℝ) + gridPsi ((i : ℝ) - 1)
  xMax := ((k + 1 : ℤ) : ℝ) + gridPsi ((i : ℝ) + 1)
  yMin := (k : ℝ) + gridPsi ((i : ℝ) + 1 / 2)
  yMax := (k : ℝ) + gridPsi ((i : ℝ) + 3 / 2)
  hx := (add_lt_add_iff_left _).mpr (gridPsi_strictMono (by linarith))
  hy := (add_lt_add_iff_left _).mpr (gridPsi_strictMono (by linarith))

/-- Plane rectangle `R_{i,j}` representing vertex `v_{i,j}` of `paperTriGridGraph` inside the row
bounding box `triRowBox j` (`TRVGs.tex:621–625`, Figure 7 `\label{fig:triangulartrvg}`). -/
noncomputable def triGridPlaneRect (p : ℤ × ℤ) : PlaneRect :=
  if p.2 % 2 = 0 then triEvenRect p.1 (p.2 / 2) else triOddRect p.1 (p.2 / 2)

private lemma triGridPlaneRect_even (i k : ℤ) :
    triGridPlaneRect (i, 2 * k) = triEvenRect i k := by
  unfold triGridPlaneRect
  simp [show (2 * k) % 2 = 0 by omega, show (2 * k) / 2 = k by omega]

private lemma triGridPlaneRect_odd (i k : ℤ) :
    triGridPlaneRect (i, 2 * k + 1) = triOddRect i k := by
  unfold triGridPlaneRect
  simp [show (2 * k + 1) % 2 = 1 by omega, show (2 * k + 1) / 2 = k by omega]

/-- Explicit verification of the sight-line construction for odd rows (`TRVGs.tex:624`): for odd
`j`, the horizontal span of `R_{i,j}` is the union of the vertical lines of sight of `R_{i-1,j+1}`
and `R_{i,j+1}`, and its vertical span is the intersection of the horizontal lines of sight of
`R_{i,j-1}` and `R_{i+1,j-1}`. -/
theorem triGridPlaneRect_odd_sight_eq (i : ℤ) {j : ℤ} (hj : Odd j) :
    (triGridPlaneRect (i, j)).xMin = (triGridPlaneRect (i - 1, j + 1)).xMin ∧
      (triGridPlaneRect (i, j)).xMax = (triGridPlaneRect (i, j + 1)).xMax ∧
      (triGridPlaneRect (i, j)).yMin =
        max (triGridPlaneRect (i, j - 1)).yMin (triGridPlaneRect (i + 1, j - 1)).yMin ∧
      (triGridPlaneRect (i, j)).yMax =
        min (triGridPlaneRect (i, j - 1)).yMax (triGridPlaneRect (i + 1, j - 1)).yMax := by
  rcases hj with ⟨k, rfl⟩
  have hjp : 2 * k + 1 + 1 = 2 * (k + 1) := by omega
  have hjm : 2 * k + 1 - 1 = 2 * k := by omega
  rw [triGridPlaneRect_odd, hjp, hjm, triGridPlaneRect_even, triGridPlaneRect_even,
    triGridPlaneRect_even, triGridPlaneRect_even]
  dsimp only [triOddRect, triEvenRect]
  refine ⟨by push_cast; rfl, rfl, ?_, ?_⟩
  · have hle : (k : ℝ) + gridPsi ((i : ℝ) - 1 / 2) ≤
        (k : ℝ) + gridPsi (((i + 1 : ℤ) : ℝ) - 1 / 2) :=
      (add_le_add_iff_left _).mpr (gridPsi_le_iff.mpr (by push_cast; linarith))
    rw [max_eq_right hle]
    congr 2; push_cast; ring
  · have hle : (k : ℝ) + gridPsi ((i : ℝ) + 3 / 2) ≤
        (k : ℝ) + gridPsi (((i + 1 : ℤ) : ℝ) + 3 / 2) :=
      (add_le_add_iff_left _).mpr (gridPsi_le_iff.mpr (by push_cast; linarith))
    exact (min_eq_left hle).symm

private lemma triGridPlaneRect_strict_in_rowBox (i j : ℤ) :
    (triRowBox j).xMin < (triGridPlaneRect (i, j)).xMin ∧
      (triGridPlaneRect (i, j)).xMax < (triRowBox j).xMax ∧
      (triRowBox j).yMin < (triGridPlaneRect (i, j)).yMin ∧
      (triGridPlaneRect (i, j)).yMax < (triRowBox j).yMax := by
  simp only [triRowBox_xMin, triRowBox_xMax, triRowBox_yMin, triRowBox_yMax,
    ceil_half_int, floor_half_int]
  rcases eq_two_mul_or_add_one j with ⟨k, rfl⟩ | ⟨k, rfl⟩
  · rw [show (2 * k + 1) / 2 = k by omega, show (2 * k) / 2 = k by omega, triGridPlaneRect_even]
    dsimp only [triEvenRect]
    exact ⟨by linarith [neg_half_lt_gridPsi (i : ℝ)],
      by linarith [gridPsi_lt_half ((i : ℝ) + 1)],
      by linarith [neg_half_lt_gridPsi ((i : ℝ) - 1 / 2)],
      by linarith [gridPsi_lt_half ((i : ℝ) + 3 / 2)]⟩
  · rw [show (2 * k + 1 + 1) / 2 = k + 1 by omega, show (2 * k + 1) / 2 = k by omega,
      triGridPlaneRect_odd]
    dsimp only [triOddRect]
    exact ⟨by linarith [neg_half_lt_gridPsi ((i : ℝ) - 1)],
      by linarith [gridPsi_lt_half ((i : ℝ) + 1)],
      by linarith [neg_half_lt_gridPsi ((i : ℝ) + 1 / 2)],
      by linarith [gridPsi_lt_half ((i : ℝ) + 3 / 2)]⟩

private lemma triRowBox_covers_row (i j : ℤ) :
    (triRowBox j).Covers (triGridPlaneRect (i, j)) := by
  rw [PlaneRect.covers_iff]
  obtain ⟨h1, h2, h3, h4⟩ := triGridPlaneRect_strict_in_rowBox i j
  exact ⟨h1.le, h2.le, h3.le, h4.le⟩

private lemma nonOverlapping_triRowBox {j₁ j₂ : ℤ} (hj : j₁ ≠ j₂) :
    (triRowBox j₁).NonOverlapping (triRowBox j₂) := by
  rw [PlaneRect.nonOverlapping_iff]
  simp only [triRowBox_xMin, triRowBox_xMax, triRowBox_yMin, triRowBox_yMax,
    ceil_half_int, floor_half_int]
  rcases (by omega : (j₁ + 1) / 2 + 1 ≤ (j₂ + 1) / 2 ∨ (j₂ + 1) / 2 + 1 ≤ (j₁ + 1) / 2 ∨
      j₁ / 2 + 1 ≤ j₂ / 2 ∨ j₂ / 2 + 1 ≤ j₁ / 2) with h | h | h | h
  · left; linarith [show (((j₁ + 1) / 2 : ℤ) : ℝ) + 1 ≤ ((j₂ + 1) / 2 : ℤ) by exact_mod_cast h]
  · right; left
    linarith [show (((j₂ + 1) / 2 : ℤ) : ℝ) + 1 ≤ ((j₁ + 1) / 2 : ℤ) by exact_mod_cast h]
  · right; right; left; linarith [show ((j₁ / 2 : ℤ) : ℝ) + 1 ≤ (j₂ / 2 : ℤ) by exact_mod_cast h]
  · right; right; right; linarith [show ((j₂ / 2 : ℤ) : ℝ) + 1 ≤ (j₁ / 2 : ℤ) by exact_mod_cast h]

/-- For every row `j : ℤ`, `triRowBox j` is a bounding box of `{p | p.2 = j}` under
`triGridPlaneRect` (`TRVGs.tex:618`, Figure 6 `\label{fig:trueboxtri}`). -/
theorem isBoundingBox_triGridPlaneRect_row (j : ℤ) :
    IsBoundingBox triGridPlaneRect {p : ℤ × ℤ | p.2 = j} (triRowBox j) := by
  rw [isBoundingBox_def]
  refine ⟨fun ⟨i, j'⟩ hu ↦ ?_, fun ⟨i, j'⟩ hv ↦ ?_⟩
  · change j' = j at hu; rw [hu]; exact triRowBox_covers_row i j
  · change j' ≠ j at hv
    exact (PlaneRect.NonOverlapping.of_covers_left (triRowBox_covers_row i j')
      (nonOverlapping_triRowBox hv)).symm

private lemma nonOverlapping_triGridPlaneRect_same_row {i₁ i₂ : ℤ} (hi : i₁ ≠ i₂) (j : ℤ) :
    (triGridPlaneRect (i₁, j)).NonOverlapping (triGridPlaneRect (i₂, j)) := by
  rw [PlaneRect.nonOverlapping_iff]
  rcases eq_two_mul_or_add_one j with ⟨k, rfl⟩ | ⟨k, rfl⟩
  · rw [triGridPlaneRect_even, triGridPlaneRect_even]; dsimp only [triEvenRect]
    rcases lt_or_gt_of_ne hi with hlt | hgt
    · left; rw [add_le_add_iff_left, gridPsi_le_iff]
      linarith [show (i₁ : ℝ) + 1 ≤ i₂ by exact_mod_cast Int.add_one_le_iff.mpr hlt]
    · right; left; rw [add_le_add_iff_left, gridPsi_le_iff]
      linarith [show (i₂ : ℝ) + 1 ≤ i₁ by exact_mod_cast Int.add_one_le_iff.mpr hgt]
  · rw [triGridPlaneRect_odd, triGridPlaneRect_odd]; dsimp only [triOddRect]
    rcases lt_or_gt_of_ne hi with hlt | hgt
    · right; right; left; rw [add_le_add_iff_left, gridPsi_le_iff]
      linarith [show (i₁ : ℝ) + 1 ≤ i₂ by exact_mod_cast Int.add_one_le_iff.mpr hlt]
    · right; right; right; rw [add_le_add_iff_left, gridPsi_le_iff]
      linarith [show (i₂ : ℝ) + 1 ≤ i₁ by exact_mod_cast Int.add_one_le_iff.mpr hgt]

/-- Distinct vertices of `ℤ × ℤ` receive non-overlapping rectangles under `triGridPlaneRect`. -/
theorem pairwise_nonOverlapping_triGridPlaneRect :
    Pairwise fun p q ↦ (triGridPlaneRect p).NonOverlapping (triGridPlaneRect q) := by
  rintro ⟨i₁, j₁⟩ ⟨i₂, j₂⟩ hpq
  by_cases hj : j₁ = j₂
  · subst hj; exact nonOverlapping_triGridPlaneRect_same_row (fun hi ↦ hpq (Prod.ext hi rfl)) j₁
  · have hbb := isBoundingBox_triGridPlaneRect_row j₁
    rw [isBoundingBox_def] at hbb
    exact PlaneRect.NonOverlapping.of_covers_left
      (hbb.1 (i₁, j₁) rfl) (hbb.2 (i₂, j₂) (Ne.symm hj))

private lemma not_see_triGridPlaneRect_of_row_gap {i₁ j₁ i₂ j₂ : ℤ} (hgap : j₁ + 2 ≤ j₂) :
    ¬ (triGridPlaneRect (i₁, j₁)).See (triGridPlaneRect (i₂, j₂)) := by
  rw [PlaneRect.see_iff]
  obtain ⟨_, hx1, _, hy1⟩ := triGridPlaneRect_strict_in_rowBox i₁ j₁
  obtain ⟨hx2, _, hy2, _⟩ := triGridPlaneRect_strict_in_rowBox i₂ j₂
  simp only [triRowBox_xMax, triRowBox_xMin, triRowBox_yMax, triRowBox_yMin,
    ceil_half_int, floor_half_int] at hx1 hx2 hy1 hy2
  have hcx : (((j₁ + 1) / 2 : ℤ) : ℝ) + 1 ≤ (((j₂ + 1) / 2 : ℤ) : ℝ) := by
    exact_mod_cast (by omega : (j₁ + 1) / 2 + 1 ≤ (j₂ + 1) / 2)
  have hcy : ((j₁ / 2 : ℤ) : ℝ) + 1 ≤ ((j₂ / 2 : ℤ) : ℝ) := by
    exact_mod_cast (by omega : j₁ / 2 + 1 ≤ j₂ / 2)
  rintro (⟨_, h⟩ | ⟨_, h⟩) <;> linarith

private lemma see_triGridPlaneRect_same_row_iff {i₁ i₂ : ℤ} (hi : i₁ ≠ i₂) (j : ℤ) :
    (triGridPlaneRect (i₁, j)).See (triGridPlaneRect (i₂, j)) ↔
      i₂ = i₁ + 1 ∨ i₂ = i₁ - 1 := by
  rw [PlaneRect.see_iff]
  rcases eq_two_mul_or_add_one j with ⟨k, rfl⟩ | ⟨k, rfl⟩
  · rw [triGridPlaneRect_even, triGridPlaneRect_even]; dsimp only [triEvenRect]
    simp only [add_lt_add_iff_left, gridPsi_lt_iff]
    refine ⟨?_, fun h ↦ ?_⟩
    · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
      · exact adj_int_of_real_bounds hi.symm (by linarith) (by linarith)
      · exact (false_of_real_unit_bounds hi.symm (by linarith) (by linarith)).elim
    · rcases h with rfl | rfl <;> left <;> push_cast <;> exact ⟨by linarith, by linarith⟩
  · rw [triGridPlaneRect_odd, triGridPlaneRect_odd]; dsimp only [triOddRect]
    simp only [add_lt_add_iff_left, gridPsi_lt_iff]
    refine ⟨?_, fun h ↦ ?_⟩
    · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
      · exact (false_of_real_unit_bounds hi.symm (by linarith) (by linarith)).elim
      · exact adj_int_of_real_bounds hi.symm (by linarith) (by linarith)
    · rcases h with rfl | rfl <;> right <;> push_cast <;> exact ⟨by linarith, by linarith⟩

private lemma see_triGridPlaneRect_next_row_iff (i₁ i₂ j : ℤ) :
    (triGridPlaneRect (i₁, j)).See (triGridPlaneRect (i₂, j + 1)) ↔
      i₂ = i₁ - 1 ∨ i₂ = i₁ := by
  rw [PlaneRect.see_iff]
  rcases eq_two_mul_or_add_one j with ⟨k, rfl⟩ | ⟨k, rfl⟩
  · rw [triGridPlaneRect_even, triGridPlaneRect_odd]; dsimp only [triEvenRect, triOddRect]
    refine ⟨?_, fun h ↦ ?_⟩
    · rintro (⟨h1, h2⟩ | ⟨_, h2⟩)
      · rw [add_lt_add_iff_left, gridPsi_lt_iff] at h1 h2
        exact step_int_of_real_bounds (by linarith) (by linarith)
      · push_cast at h2
        linarith [gridPsi_lt_half ((i₁ : ℝ) + 1), neg_half_lt_gridPsi ((i₂ : ℝ) - 1)]
    · rcases h with rfl | rfl <;> left <;>
        simp only [add_lt_add_iff_left, gridPsi_lt_iff] <;> push_cast <;>
        exact ⟨by linarith, by linarith⟩
  · rw [triGridPlaneRect_odd, show 2 * k + 1 + 1 = 2 * (k + 1) by omega, triGridPlaneRect_even]
    dsimp only [triOddRect, triEvenRect]
    refine ⟨?_, fun h ↦ ?_⟩
    · rintro (⟨_, h2⟩ | ⟨h1, h2⟩)
      · push_cast at h2
        linarith [gridPsi_lt_half ((i₁ : ℝ) + 3 / 2), neg_half_lt_gridPsi ((i₂ : ℝ) - 1 / 2)]
      · rw [add_lt_add_iff_left, gridPsi_lt_iff] at h1 h2
        exact step_int_of_real_bounds (by linarith) (by linarith)
    · rcases h with rfl | rfl <;> right <;>
        simp only [add_lt_add_iff_left, gridPsi_lt_iff] <;> push_cast <;>
        exact ⟨by linarith, by linarith⟩

/-- `triGridPlaneRect` realizes `paperTriGridGraph` as its TRVG. -/
theorem trvgGraph_triGridPlaneRect :
    trvgGraph triGridPlaneRect = paperTriGridGraph := by
  ext ⟨i₁, j₁⟩ ⟨i₂, j₂⟩
  rw [trvgGraph_adj, paperTriGridGraph_adj]
  simp only [ne_eq, Prod.mk.injEq]
  rcases (by omega : j₂ = j₁ ∨ j₂ = j₁ + 1 ∨ j₁ = j₂ + 1 ∨ j₁ + 2 ≤ j₂ ∨ j₂ + 2 ≤ j₁) with
    hsame | hnext | hprev | hgap1 | hgap2
  · rw [hsame]
    by_cases hi : i₁ = i₂
    · subst hi; simp only [and_self, not_true_eq_false, false_and, false_iff]; omega
    · rw [see_triGridPlaneRect_same_row_iff hi j₁]; omega
  · rw [hnext, see_triGridPlaneRect_next_row_iff i₁ i₂ j₁]; omega
  · have hsymm : (triGridPlaneRect (i₁, j₁)).See (triGridPlaneRect (i₂, j₂)) ↔
        (triGridPlaneRect (i₂, j₂)).See (triGridPlaneRect (i₁, j₂ + 1)) := by
      rw [hprev]; exact ⟨PlaneRect.See.symm, PlaneRect.See.symm⟩
    rw [hsymm, see_triGridPlaneRect_next_row_iff i₂ i₁ j₂]; omega
  · simp only [not_see_triGridPlaneRect_of_row_gap hgap1, and_false, false_iff]; omega
  · have hnot : ¬ (triGridPlaneRect (i₁, j₁)).See (triGridPlaneRect (i₂, j₂)) :=
      fun h ↦ not_see_triGridPlaneRect_of_row_gap hgap2 h.symm
    simp only [hnot, and_false, false_iff]; omega

/-- The paper's coordinate model `paperTriGridGraph` of the infinite triangular grid graph is a
TRVG (`TRVGs.tex:616–753`, Figure 7 `\label{fig:triangulartrvg}`). -/
theorem isTRVG_paperTriGridGraph : IsTRVG paperTriGridGraph := by
  rw [isTRVG_def]
  exact ⟨triGridPlaneRect, pairwise_nonOverlapping_triGridPlaneRect,
    trvgGraph_triGridPlaneRect.symm⟩

/-- **Theorem 1(v)** (`\label{thm:istrvg}`, `TRVGs.tex:139, 616–753`): the infinite planar
triangular lattice graph `SimpleGraph.triangularLatticeGraph` is a transparent rectangle visibility
graph. -/
theorem isTRVG_triangularLatticeGraph : IsTRVG SimpleGraph.triangularLatticeGraph :=
  isTRVG_paperTriGridGraph.of_iso paperTriGridIso.symm

/-! ### Section 4.3: Infinite Hexagonal Grid Graph (Theorem 1(vi)) -/

/-- The paper's honeycomb vertex subset `{p ∈ ℤ × ℤ | ¬ ∃ a b : ℤ, p = (a + 3b, a)}` obtained by
deleting the sublattice `{v_{a+3b, a} : a, b ∈ ℤ}` from `paperTriGridGraph` (`TRVGs.tex:756`). -/
def paperHexVertSet : Set (ℤ × ℤ) :=
  {p : ℤ × ℤ | ¬ ∃ a b : ℤ, p = (a + 3 * b, a)}

@[simp] lemma mem_paperHexVertSet {p : ℤ × ℤ} :
    p ∈ paperHexVertSet ↔ ¬ ∃ a b : ℤ, p = (a + 3 * b, a) := by rfl

/-- Modulo-`3` characterization of `paperHexVertSet`. -/
lemma mem_paperHexVertSet_iff_emod {p : ℤ × ℤ} :
    p ∈ paperHexVertSet ↔ (p.1 - p.2) % 3 ≠ 0 := by
  rw [mem_paperHexVertSet]
  exact ⟨fun h hmod ↦ h ⟨p.2, (p.1 - p.2) / 3, Prod.ext (by omega) rfl⟩,
    fun hmod ⟨a, b, hp⟩ ↦ hmod (by rw [hp]; dsimp only; omega)⟩

/-- The paper's coordinate model of the infinite hexagonal grid graph as the induced subgraph of
`paperTriGridGraph` on `paperHexVertSet` (`TRVGs.tex:756`). -/
def paperHexGridGraph : SimpleGraph paperHexVertSet :=
  paperTriGridGraph.induce paperHexVertSet

@[simp] lemma paperHexGridGraph_adj {u v : paperHexVertSet} :
    paperHexGridGraph.Adj u v ↔ paperTriGridGraph.Adj u.1 v.1 := by rfl

private lemma reflect_mem_hexagonalVertSet {p : ℤ × ℤ} (hp : p ∈ paperHexVertSet) :
    (p.1, -p.2) ∈ hexagonalVertSet := by
  rw [mem_paperHexVertSet_iff_emod] at hp; rw [mem_hexagonalVertSet]; dsimp only; omega

private lemma reflect_mem_paperHexVertSet {p : ℤ × ℤ} (hp : p ∈ hexagonalVertSet) :
    (p.1, -p.2) ∈ paperHexVertSet := by
  rw [mem_hexagonalVertSet] at hp; rw [mem_paperHexVertSet_iff_emod]; dsimp only; omega

/-- Graph isomorphism `(i, j) ↦ (i, -j)` identifying the paper's `paperHexGridGraph` with the
canonical planar hexagonal lattice graph `SimpleGraph.hexagonalLatticeGraph`. -/
def paperHexGridIso : paperHexGridGraph ≃g SimpleGraph.hexagonalLatticeGraph where
  toFun u := ⟨(u.1.1, -u.1.2), reflect_mem_hexagonalVertSet u.2⟩
  invFun u := ⟨(u.1.1, -u.1.2), reflect_mem_paperHexVertSet u.2⟩
  left_inv u := Subtype.ext (Prod.ext rfl (neg_neg u.1.2))
  right_inv u := Subtype.ext (Prod.ext rfl (neg_neg u.1.2))
  map_rel_iff' {u v} := by
    simp only [Equiv.coe_fn_mk, hexagonalLatticeGraph_adj, paperHexGridGraph_adj]
    exact paperTriGridIso.map_adj_iff (v := u.1) (w := v.1)

@[simp] lemma paperHexGridIso_apply_coe (u : paperHexVertSet) :
    (paperHexGridIso u).1 = (u.1.1, -u.1.2) := by rfl

@[simp] lemma paperHexGridIso_symm_apply_coe (u : hexagonalVertSet) :
    (paperHexGridIso.symm u).1 = (u.1.1, -u.1.2) := by rfl

/-- The paper's coordinate model `paperHexGridGraph` of the infinite hexagonal grid graph is a TRVG
(`TRVGs.tex:755–757`). -/
theorem isTRVG_paperHexGridGraph : IsTRVG paperHexGridGraph :=
  isTRVG_paperTriGridGraph.induce paperHexVertSet

/-- **Theorem 1(vi)** (`\label{thm:istrvg}`, `TRVGs.tex:140, 755–757`): the infinite planar
hexagonal (honeycomb) lattice graph `SimpleGraph.hexagonalLatticeGraph` is a transparent rectangle
visibility graph. -/
theorem isTRVG_hexagonalLatticeGraph : IsTRVG SimpleGraph.hexagonalLatticeGraph :=
  isTRVG_paperHexGridGraph.of_iso paperHexGridIso.symm

end Papers.arxiv_2506_14522
