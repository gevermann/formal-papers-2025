module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jan Goedgebeur, Jorik Jooken, Michiel
   Provoost, Carol T. Zamfirescu, "On a conjecture of Faudree and Schelp", arXiv:2506.09667,
   https://arxiv.org/abs/2506.09667v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Topology.JordanCurve.PlanarGraph.Basic
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Convex.PathConnected
public import Papers.arxiv_2506_09667.Families

import PaperLib.Topology.Path.Arc
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Tauto

/-!
# Straight-Line and Topological Planarity of $H_k$ (`arXiv:2506.09667`)

This module constructs explicit straight-line planar drawings in `ℂ` and establishes topological
planarity for every graph $H_k$ in the cubic planar family of Jan Goedgebeur, Jorik Jooken,
Michiel Provoost, and Carol T. Zamfirescu, *On a conjecture of Faudree and Schelp*
(`arXiv:2506.09667v1`), under standard Lean axioms:

* **Base drawing of $H_0$ (`h0_exists_goodDrawing`)**: verified integer-lattice coordinates in `ℂ`
  whose active triangle `(hA 0, hB 0, hC 0)` is positively oriented and strictly separated from all
  other vertices and non-triangle edges.
* **Inductive gadget subdivision (`step_goodDrawing`)**: orientation-preserving barycentric
  placement of the six fresh gadget vertices inside the open active triangle `(hA k, hB k, hC k)`,
  preserving straight-line planarity and the empty-active-triangle invariant at step `k + 1`.
* **Planarity theorems**: `exists_straightLine_isPlanarDrawing_hGraph` and
  `isTopologicallyPlanar_hGraph`.

## Main declarations

* `Papers.arxiv_2506_09667.exists_straightLine_isPlanarDrawing_hGraph`: every `HGraph k` admits a
  straight-line planar drawing in `ℂ`.
* `Papers.arxiv_2506_09667.isTopologicallyPlanar_hGraph`: every `HGraph k` is topologically
  planar.

## Source correspondence

* Section 2.1, Figures 2–3 (`revision.tex:198`): `exists_straightLine_isPlanarDrawing_hGraph`,
  `isTopologicallyPlanar_hGraph`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2506_09667

open Complex Function Set SimpleGraph

/-! ### 1. Local Adjacency Enumeration Helpers -/

private def h0Nbrs (u : Fin 16) : List (Fin 16) :=
  match u.val with
  | 0 => [1, 2, 6] | 1 => [0, 3, 4] | 2 => [0, 3, 9] | 3 => [1, 2, 12]
  | 4 => [1, 5, 7] | 5 => [4, 6, 7] | 6 => [0, 5, 8] | 7 => [4, 5, 8]
  | 8 => [6, 7, 15] | 9 => [2, 10, 15] | 10 => [9, 11, 13] | 11 => [10, 12, 13]
  | 12 => [3, 11, 14] | 13 => [10, 11, 14] | 14 => [12, 13, 15] | _ => [8, 9, 14]

private lemma mem_h0Nbrs_of_adj {u v : Fin 16} (h : H0Graph.Adj u v) : v ∈ h0Nbrs u := by
  have hall : ∀ x : Fin 16, (List.finRange 16).all (fun y ↦ !h0Adj x y || (h0Nbrs x).contains y) =
      true := by decide
  have hy := List.all_eq_true.mp (hall u) v (List.mem_finRange v)
  have hadj : h0Adj u v = true := (h0Graph_adj u v).mp h
  simp only [hadj, Bool.not_true, Bool.false_or] at hy
  exact List.mem_of_elem_eq_true hy

private def hShellNbrs : Fin 9 → List (Fin 9)
  | 0 => [3] | 1 => [5] | 2 => [3, 7]
  | 3 => [0, 2, 4] | 4 => [3, 6, 8] | 5 => [1, 6, 7]
  | 6 => [4, 5, 8] | 7 => [2, 5, 8] | 8 => [4, 6, 7]

private def hShellVert (k : ℕ) : Fin 9 → HVert (k + 1)
  | 0 => .inl (hA k) | 1 => .inl (hB k) | 2 => .inl (hC k)
  | 3 => .inr .ap | 4 => .inr .app | 5 => .inr .bp
  | 6 => .inr .bpp | 7 => .inr .cp | 8 => .inr .cpp

private def hExtIdx : HExtVert → Fin 9
  | .ap => 3 | .app => 4 | .bp => 5 | .bpp => 6 | .cp => 7 | .cpp => 8

private lemma hShell_step {k : ℕ} {u v : HVert (k + 1)} (h : (HGraph (k + 1)).Adj u v)
    (hnot : ¬ ((∃ x, u = .inl x) ∧ (∃ y, v = .inl y))) :
    ∃ i j : Fin 9, u = hShellVert k i ∧ v = hShellVert k j ∧ j ∈ hShellNbrs i := by
  rcases u with x | x <;> rcases v with y | y
  · exact (hnot ⟨⟨x, rfl⟩, ⟨y, rfl⟩⟩).elim
  · rw [hGraph_succ_adj_inl_inr, hCrossProp_iff] at h
    rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨0, 3, rfl, rfl, by decide⟩
    · exact ⟨2, 3, rfl, rfl, by decide⟩
    · exact ⟨2, 7, rfl, rfl, by decide⟩
    · exact ⟨1, 5, rfl, rfl, by decide⟩
  · rw [hGraph_succ_adj_inr_inl, hCrossProp_iff] at h
    rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨3, 0, rfl, rfl, by decide⟩
    · exact ⟨3, 2, rfl, rfl, by decide⟩
    · exact ⟨7, 2, rfl, rfl, by decide⟩
    · exact ⟨5, 1, rfl, rfl, by decide⟩
  · rw [hGraph_succ_adj_inr_inr] at h
    refine ⟨hExtIdx x, hExtIdx y, by cases x <;> rfl, by cases y <;> rfl, ?_⟩
    clear hnot; revert x y h; decide

/-! ### 2. Planar Orientation Predicates and Open-Segment Separation -/

private def orient2 (p q r : ℂ) : ℝ :=
  (q.re - p.re) * (r.im - p.im) - (q.im - p.im) * (r.re - p.re)

private def closedTri (a b c : ℂ) : Set ℂ :=
  {z | 0 ≤ orient2 a b z ∧ 0 ≤ orient2 b c z ∧ 0 ≤ orient2 c a z}

private def openTri (a b c : ℂ) : Set ℂ :=
  {z | 0 < orient2 a b z ∧ 0 < orient2 b c z ∧ 0 < orient2 c a z}

private lemma orient2_segment (p q u v : ℂ) (t : unitInterval) :
    orient2 p q (_root_.Path.segment u v t) =
      (1 - (t : ℝ)) * orient2 p q u + (t : ℝ) * orient2 p q v := by
  change orient2 p q (AffineMap.lineMap u v (t : ℝ)) = _
  simp only [orient2, AffineMap.lineMap_apply_module, Complex.add_re, Complex.add_im,
    Complex.real_smul, Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im]
  ring

private lemma orient2_cycle (a b c : ℂ) : orient2 b c a = orient2 a b c := by
  simp only [orient2]; ring

private lemma orient2_self_left (a b : ℂ) : orient2 a b a = 0 := by simp only [orient2]; ring
private lemma orient2_self_right (a b : ℂ) : orient2 a b b = 0 := by simp only [orient2]; ring

private lemma orient2_sum_tri (a b c z : ℂ) :
    orient2 b c z + orient2 c a z + orient2 a b z = orient2 a b c := by simp only [orient2]; ring

private lemma orient2_bary_ident (a b c x y z : ℂ) :
    orient2 a b c * orient2 x y z =
      orient2 b c z * orient2 x y a + orient2 c a z * orient2 x y b +
        orient2 a b z * orient2 x y c := by simp only [orient2]; ring

private lemma orient2_segment_pos {p q u v : ℂ} {t : unitInterval}
    (ht : t ∈ Set.Ioo (0 : unitInterval) 1) (hu : 0 ≤ orient2 p q u) (hv : 0 ≤ orient2 p q v)
    (hsum : 0 < orient2 p q u + orient2 p q v) : 0 < orient2 p q (_root_.Path.segment u v t) := by
  rw [orient2_segment]
  have ht0 : (0 : ℝ) < (t : ℝ) := ht.1
  have ht1 : 0 < 1 - (t : ℝ) := sub_pos.mpr ht.2
  rcases eq_or_lt_of_le hu with hu0 | hupos
  · rw [← hu0] at hsum ⊢
    simpa using mul_pos ht0 (by linarith)
  · exact add_pos_of_pos_of_nonneg (mul_pos ht1 hupos) (mul_nonneg ht0.le hv)

private lemma orient2_segment_neg {p q u v : ℂ} {t : unitInterval}
    (ht : t ∈ Set.Ioo (0 : unitInterval) 1) (hu : orient2 p q u ≤ 0) (hv : orient2 p q v ≤ 0)
    (hsum : orient2 p q u + orient2 p q v < 0) : orient2 p q (_root_.Path.segment u v t) < 0 := by
  rw [orient2_segment]
  have ht0 : (0 : ℝ) < (t : ℝ) := ht.1
  have ht1 : 0 < 1 - (t : ℝ) := sub_pos.mpr ht.2
  rcases eq_or_lt_of_le hu with hu0 | huneg
  · rw [hu0] at hsum ⊢
    simpa using mul_neg_of_pos_of_neg ht0 (by linarith)
  · exact add_neg_of_neg_of_nonpos (mul_neg_of_pos_of_neg ht1 huneg)
      (mul_nonpos_of_nonneg_of_nonpos ht0.le hv)

private lemma orient2_segment_self (p q : ℂ) (t : unitInterval) :
    orient2 p q (_root_.Path.segment p q t) = 0 := by
  rw [orient2_segment, orient2_self_left, orient2_self_right]; ring

private lemma openTri_subset_closedTri (a b c : ℂ) : openTri a b c ⊆ closedTri a b c :=
  fun _ h ↦ ⟨h.1.le, h.2.1.le, h.2.2.le⟩

private lemma segment_mem_openTri_of_closed_open {a b c u v : ℂ}
    (hu : u ∈ closedTri a b c) (hv : v ∈ openTri a b c) {t : unitInterval}
    (ht : t ∈ Set.Ioo (0 : unitInterval) 1) : _root_.Path.segment u v t ∈ openTri a b c :=
  ⟨orient2_segment_pos ht hu.1 hv.1.le (by linarith [hu.1, hv.1]),
   orient2_segment_pos ht hu.2.1 hv.2.1.le (by linarith [hu.2.1, hv.2.1]),
   orient2_segment_pos ht hu.2.2 hv.2.2.le (by linarith [hu.2.2, hv.2.2])⟩

private lemma segment_mem_openTri_of_open_closed {a b c u v : ℂ}
    (hu : u ∈ openTri a b c) (hv : v ∈ closedTri a b c) {t : unitInterval}
    (ht : t ∈ Set.Ioo (0 : unitInterval) 1) : _root_.Path.segment u v t ∈ openTri a b c :=
  ⟨orient2_segment_pos ht hu.1.le hv.1 (by linarith [hu.1, hv.1]),
   orient2_segment_pos ht hu.2.1.le hv.2.1 (by linarith [hu.2.1, hv.2.1]),
   orient2_segment_pos ht hu.2.2.le hv.2.2 (by linarith [hu.2.2, hv.2.2])⟩

private lemma segment_image_Ioo_symm {x y : ℂ} (hne : x ≠ y) :
    _root_.Path.segment y x '' Set.Ioo (0 : unitInterval) 1 =
      _root_.Path.segment x y '' Set.Ioo (0 : unitInterval) 1 := by
  have hinj1 := _root_.Path.segment_injective_of_ne hne.symm
  have hinj2 := _root_.Path.segment_injective_of_ne hne
  rw [← _root_.Path.range_sdiff_endpoints_eq_image_Ioo hinj1,
    ← _root_.Path.range_sdiff_endpoints_eq_image_Ioo hinj2,
    ← _root_.Path.segment_symm, _root_.Path.symm_range, Set.pair_comm]

private lemma disjoint_segment_Ioo_of_orient {p1 q1 p2 q2 : ℂ}
    (h : (0 ≤ orient2 p1 q1 p2 ∧ 0 ≤ orient2 p1 q1 q2 ∧ 0 < orient2 p1 q1 p2 + orient2 p1 q1 q2) ∨
      (orient2 p1 q1 p2 ≤ 0 ∧ orient2 p1 q1 q2 ≤ 0 ∧ orient2 p1 q1 p2 + orient2 p1 q1 q2 < 0) ∨
      (0 ≤ orient2 p2 q2 p1 ∧ 0 ≤ orient2 p2 q2 q1 ∧ 0 < orient2 p2 q2 p1 + orient2 p2 q2 q1) ∨
      (orient2 p2 q2 p1 ≤ 0 ∧ orient2 p2 q2 q1 ≤ 0 ∧ orient2 p2 q2 p1 + orient2 p2 q2 q1 < 0)) :
    Disjoint (_root_.Path.segment p1 q1 '' Set.Ioo (0 : unitInterval) 1)
      (_root_.Path.segment p2 q2 '' Set.Ioo (0 : unitInterval) 1) := by
  refine Set.disjoint_left.mpr ?_
  rintro _ ⟨s, hs, rfl⟩ ⟨t, ht, hst⟩
  rcases h with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
  · have := orient2_segment_pos ht h1 h2 h3; rw [hst, orient2_segment_self] at this; linarith
  · have := orient2_segment_neg ht h1 h2 h3; rw [hst, orient2_segment_self] at this; linarith
  · have := orient2_segment_pos hs h1 h2 h3; rw [← hst, orient2_segment_self] at this; linarith
  · have := orient2_segment_neg hs h1 h2 h3; rw [← hst, orient2_segment_self] at this; linarith

private lemma disjoint_segment_Ioo_of_re {p1 q1 p2 q2 : ℂ}
    (h : max p1.re q1.re ≤ min p2.re q2.re ∨ max p2.re q2.re ≤ min p1.re q1.re)
    (hne : p1.re ≠ q1.re) :
    Disjoint (_root_.Path.segment p1 q1 '' Set.Ioo (0 : unitInterval) 1)
      (_root_.Path.segment p2 q2 '' Set.Ioo (0 : unitInterval) 1) := by
  refine Set.disjoint_left.mpr ?_
  rintro _ ⟨s, hs, rfl⟩ ⟨t, ht, hst⟩
  have hre : (1 - (s : ℝ)) * p1.re + (s : ℝ) * q1.re =
      (1 - (t : ℝ)) * p2.re + (t : ℝ) * q2.re := by
    have h0 : (_root_.Path.segment p2 q2 t).re = (_root_.Path.segment p1 q1 s).re :=
      congrArg Complex.re hst
    simpa [AffineMap.lineMap_apply_module] using h0.symm
  have hs0 : (0 : ℝ) < (s : ℝ) := hs.1; have hs1 : (s : ℝ) < 1 := hs.2
  have ht0 : (0 : ℝ) < (t : ℝ) := ht.1; have ht1 : (t : ℝ) < 1 := ht.2
  have hs1' : 0 < 1 - (s : ℝ) := sub_pos.mpr hs1
  have ht1' : 0 < 1 - (t : ℝ) := sub_pos.mpr ht1
  have hmin1 : min p1.re q1.re < (1 - (s : ℝ)) * p1.re + (s : ℝ) * q1.re := by
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · rw [min_eq_left hlt.le]
      have : (s : ℝ) * p1.re < (s : ℝ) * q1.re := mul_lt_mul_of_pos_left hlt hs0
      linarith
    · rw [min_eq_right hgt.le]
      have : (1 - (s : ℝ)) * q1.re < (1 - (s : ℝ)) * p1.re := mul_lt_mul_of_pos_left hgt hs1'
      linarith
  have hmax1 : (1 - (s : ℝ)) * p1.re + (s : ℝ) * q1.re < max p1.re q1.re := by
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · rw [max_eq_right hlt.le]
      have : (1 - (s : ℝ)) * p1.re < (1 - (s : ℝ)) * q1.re := mul_lt_mul_of_pos_left hlt hs1'
      linarith
    · rw [max_eq_left hgt.le]
      have : (s : ℝ) * q1.re < (s : ℝ) * p1.re := mul_lt_mul_of_pos_left hgt hs0
      linarith
  have hmin2 : min p2.re q2.re ≤ (1 - (t : ℝ)) * p2.re + (t : ℝ) * q2.re := by
    rcases le_total p2.re q2.re with hle | hle
    · rw [min_eq_left hle]
      have : (t : ℝ) * p2.re ≤ (t : ℝ) * q2.re := mul_le_mul_of_nonneg_left hle ht0.le
      linarith
    · rw [min_eq_right hle]
      have : (1 - (t : ℝ)) * q2.re ≤ (1 - (t : ℝ)) * p2.re :=
        mul_le_mul_of_nonneg_left hle ht1'.le
      linarith
  have hmax2 : (1 - (t : ℝ)) * p2.re + (t : ℝ) * q2.re ≤ max p2.re q2.re := by
    rcases le_total p2.re q2.re with hle | hle
    · rw [max_eq_right hle]
      have : (1 - (t : ℝ)) * p2.re ≤ (1 - (t : ℝ)) * q2.re :=
        mul_le_mul_of_nonneg_left hle ht1'.le
      linarith
    · rw [max_eq_left hle]
      have : (t : ℝ) * q2.re ≤ (t : ℝ) * p2.re := mul_le_mul_of_nonneg_left hle ht0.le
      linarith
  rcases h with hle | hle <;> linarith

private lemma notMem_segment_Ioo_of_orient_or_bbox {p q w : ℂ}
    (h : orient2 p q w ≠ 0 ∨
      (p.re ≠ q.re ∧ (w.re ≤ min p.re q.re ∨ max p.re q.re ≤ w.re)) ∨
      (p.im ≠ q.im ∧ (w.im ≤ min p.im q.im ∨ max p.im q.im ≤ w.im))) :
    w ∉ _root_.Path.segment p q '' Set.Ioo (0 : unitInterval) 1 := by
  rintro ⟨t, ht, htw⟩
  have ht0 : (0 : ℝ) < (t : ℝ) := ht.1
  have ht1 : 0 < 1 - (t : ℝ) := sub_pos.mpr ht.2
  rcases h with hor | ⟨hne, hre_b⟩ | ⟨hne, him_b⟩
  · have h0 := orient2_segment_self p q t; rw [htw] at h0; exact hor h0
  · have hre : (1 - (t : ℝ)) * p.re + (t : ℝ) * q.re = w.re := by
      simpa [AffineMap.lineMap_apply_module] using congrArg Complex.re htw
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · rw [min_eq_left hlt.le, max_eq_right hlt.le] at hre_b
      have h1 : (t : ℝ) * p.re < (t : ℝ) * q.re := mul_lt_mul_of_pos_left hlt ht0
      have h2 : (1 - (t : ℝ)) * p.re < (1 - (t : ℝ)) * q.re := mul_lt_mul_of_pos_left hlt ht1
      rcases hre_b with _ | _ <;> linarith
    · rw [min_eq_right hgt.le, max_eq_left hgt.le] at hre_b
      have h1 : (1 - (t : ℝ)) * q.re < (1 - (t : ℝ)) * p.re := mul_lt_mul_of_pos_left hgt ht1
      have h2 : (t : ℝ) * q.re < (t : ℝ) * p.re := mul_lt_mul_of_pos_left hgt ht0
      rcases hre_b with _ | _ <;> linarith
  · have him : (1 - (t : ℝ)) * p.im + (t : ℝ) * q.im = w.im := by
      simpa [AffineMap.lineMap_apply_module] using congrArg Complex.im htw
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · rw [min_eq_left hlt.le, max_eq_right hlt.le] at him_b
      have h1 : (t : ℝ) * p.im < (t : ℝ) * q.im := mul_lt_mul_of_pos_left hlt ht0
      have h2 : (1 - (t : ℝ)) * p.im < (1 - (t : ℝ)) * q.im := mul_lt_mul_of_pos_left hlt ht1
      rcases him_b with _ | _ <;> linarith
    · rw [min_eq_right hgt.le, max_eq_left hgt.le] at him_b
      have h1 : (1 - (t : ℝ)) * q.im < (1 - (t : ℝ)) * p.im := mul_lt_mul_of_pos_left hgt ht1
      have h2 : (t : ℝ) * q.im < (t : ℝ) * p.im := mul_lt_mul_of_pos_left hgt ht0
      rcases him_b with _ | _ <;> linarith

private lemma orient2_pos_of_mem_closedTri {a b c x y z : ℂ} (hpos : 0 < orient2 a b c)
    (hz : z ∈ closedTri a b c) (ha : 0 < orient2 x y a) (hb : 0 < orient2 x y b)
    (hc : 0 < orient2 x y c) : 0 < orient2 x y z := by
  have hid := orient2_bary_ident a b c x y z
  have hsum := orient2_sum_tri a b c z
  let m := min (orient2 x y a) (min (orient2 x y b) (orient2 x y c))
  have hmin : 0 < m := lt_min ha (lt_min hb hc)
  have ha' : m ≤ orient2 x y a := min_le_left _ _
  have hb' : m ≤ orient2 x y b := le_trans (min_le_right _ _) (min_le_left _ _)
  have hc' : m ≤ orient2 x y c := le_trans (min_le_right _ _) (min_le_right _ _)
  rcases hz with ⟨hab, hbc, hca⟩
  have h1 : orient2 b c z * m ≤ orient2 b c z * orient2 x y a :=
    mul_le_mul_of_nonneg_left ha' hbc
  have h2 : orient2 c a z * m ≤ orient2 c a z * orient2 x y b :=
    mul_le_mul_of_nonneg_left hb' hca
  have h3 : orient2 a b z * m ≤ orient2 a b z * orient2 x y c :=
    mul_le_mul_of_nonneg_left hc' hab
  have hprod : 0 < orient2 a b c * orient2 x y z := by
    have hm : orient2 a b c * m =
        orient2 b c z * m + orient2 c a z * m + orient2 a b z * m := by
      rw [← hsum]; ring
    linarith [mul_pos hpos hmin]
  exact pos_of_mul_pos_right hprod hpos.le

private lemma disjoint_segment_Ioo_closedTri_of_sep {p q a b c : ℂ}
    (h : (orient2 a b p ≤ 0 ∧ orient2 a b q ≤ 0 ∧ orient2 a b p + orient2 a b q < 0) ∨
      (orient2 b c p ≤ 0 ∧ orient2 b c q ≤ 0 ∧ orient2 b c p + orient2 b c q < 0) ∨
      (orient2 c a p ≤ 0 ∧ orient2 c a q ≤ 0 ∧ orient2 c a p + orient2 c a q < 0) ∨
      (0 < orient2 a b c ∧ 0 < orient2 p q a ∧ 0 < orient2 p q b ∧ 0 < orient2 p q c) ∨
      (0 < orient2 a b c ∧ orient2 p q a < 0 ∧ orient2 p q b < 0 ∧ orient2 p q c < 0)) :
    Disjoint (_root_.Path.segment p q '' Set.Ioo (0 : unitInterval) 1) (closedTri a b c) := by
  refine Set.disjoint_left.mpr ?_
  rintro _ ⟨t, ht, rfl⟩ hz
  rcases h with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨hpos, ha, hb, hc⟩ |
      ⟨hpos, ha, hb, hc⟩
  · linarith [orient2_segment_neg ht h1 h2 h3, hz.1]
  · linarith [orient2_segment_neg ht h1 h2 h3, hz.2.1]
  · linarith [orient2_segment_neg ht h1 h2 h3, hz.2.2]
  · linarith [orient2_pos_of_mem_closedTri hpos hz ha hb hc, orient2_segment_self p q t]
  · have hpos' : 0 < orient2 q p (_root_.Path.segment p q t) :=
      orient2_pos_of_mem_closedTri hpos hz
        (by simp only [orient2] at ha ⊢; linarith)
        (by simp only [orient2] at hb ⊢; linarith)
        (by simp only [orient2] at hc ⊢; linarith)
    have h0 : orient2 q p (_root_.Path.segment p q t) = 0 := by
      have := orient2_segment_self p q t; simp only [orient2] at this ⊢; linarith
    linarith

/-! ### 3. Integer-Lattice Certificates and Barycentric Subdivision -/

private def orientZ (p q r : ℤ × ℤ) : ℤ :=
  (q.1 - p.1) * (r.2 - p.2) - (q.2 - p.2) * (r.1 - p.1)

private def toComplex (p : ℤ × ℤ) : ℂ := (p.1 : ℝ) + (p.2 : ℝ) * Complex.I

private lemma orient2_toComplex (p q r : ℤ × ℤ) :
    orient2 (toComplex p) (toComplex q) (toComplex r) = (orientZ p q r : ℝ) := by
  simp only [orient2, orientZ, toComplex, Complex.add_re, Complex.add_im, Complex.ofReal_re,
    Complex.ofReal_im, Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im,
    Int.cast_sub, Int.cast_mul]; ring

private def sepOrientZ (p1 q1 p2 q2 : ℤ × ℤ) : Bool :=
  let o1 := orientZ p1 q1 p2; let o2 := orientZ p1 q1 q2
  let o3 := orientZ p2 q2 p1; let o4 := orientZ p2 q2 q1
  (o1 >= 0 && o2 >= 0 && o1 + o2 > 0) || (o1 <= 0 && o2 <= 0 && o1 + o2 < 0) ||
  (o3 >= 0 && o4 >= 0 && o3 + o4 > 0) || (o3 <= 0 && o4 <= 0 && o3 + o4 < 0)

private def sepSegZ (p1 q1 p2 q2 : ℤ × ℤ) : Bool :=
  sepOrientZ p1 q1 p2 q2 ||
  (p1.1 != q1.1 && (max p1.1 q1.1 <= min p2.1 q2.1 || max p2.1 q2.1 <= min p1.1 q1.1))

private def avoidVertZ (p q w : ℤ × ℤ) : Bool :=
  orientZ p q w != 0 ||
  (p.1 != q.1 && (w.1 <= min p.1 q.1 || max p.1 q.1 <= w.1)) ||
  (p.2 != q.2 && (w.2 <= min p.2 q.2 || max p.2 q.2 <= w.2))

private def disjTriZ (p q a b c : ℤ × ℤ) : Bool :=
  let oab1 := orientZ a b p; let oab2 := orientZ a b q
  let obc1 := orientZ b c p; let obc2 := orientZ b c q
  let oca1 := orientZ c a p; let oca2 := orientZ c a q
  let oa := orientZ p q a; let ob := orientZ p q b; let oc := orientZ p q c
  (oab1 <= 0 && oab2 <= 0 && oab1 + oab2 < 0) ||
  (obc1 <= 0 && obc2 <= 0 && obc1 + obc2 < 0) ||
  (oca1 <= 0 && oca2 <= 0 && oca1 + oca2 < 0) ||
  (orientZ a b c > 0 && ((oa > 0 && ob > 0 && oc > 0) || (oa < 0 && ob < 0 && oc < 0)))

/-- Scale-invariant transfer of `sepOrientZ` under any orientation-preserving affine map `f`
satisfying `orient2 (f p) (f q) (f r) = c * (orientZ p q r : ℝ)` with `0 < c`. -/
private lemma disjoint_of_sepOrientZ_scale {f : ℤ × ℤ → ℂ} {c : ℝ} (hc : 0 < c)
    (hf : ∀ p q r, orient2 (f p) (f q) (f r) = c * (orientZ p q r : ℝ))
    {p1 q1 p2 q2 : ℤ × ℤ} (h : sepOrientZ p1 q1 p2 q2 = true) :
    Disjoint (_root_.Path.segment (f p1) (f q1) '' Set.Ioo (0 : unitInterval) 1)
      (_root_.Path.segment (f p2) (f q2) '' Set.Ioo (0 : unitInterval) 1) := by
  simp only [sepOrientZ, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
  refine disjoint_segment_Ioo_of_orient ?_
  simp only [hf]
  rcases h with ((⟨⟨a1, a2⟩, a3⟩ | ⟨⟨a1, a2⟩, a3⟩) | ⟨⟨a1, a2⟩, a3⟩) | ⟨⟨a1, a2⟩, a3⟩
  · have h1 : (0 : ℝ) ≤ (orientZ p1 q1 p2 : ℝ) := by exact_mod_cast a1
    have h2 : (0 : ℝ) ≤ (orientZ p1 q1 q2 : ℝ) := by exact_mod_cast a2
    have h3 : (0 : ℝ) < (orientZ p1 q1 p2 : ℝ) + (orientZ p1 q1 q2 : ℝ) := by exact_mod_cast a3
    exact Or.inl ⟨mul_nonneg hc.le h1, mul_nonneg hc.le h2,
      by rw [← mul_add]; exact mul_pos hc h3⟩
  · have h1 : (orientZ p1 q1 p2 : ℝ) ≤ 0 := by exact_mod_cast a1
    have h2 : (orientZ p1 q1 q2 : ℝ) ≤ 0 := by exact_mod_cast a2
    have h3 : (orientZ p1 q1 p2 : ℝ) + (orientZ p1 q1 q2 : ℝ) < 0 := by exact_mod_cast a3
    exact Or.inr (Or.inl ⟨mul_nonpos_of_nonneg_of_nonpos hc.le h1,
      mul_nonpos_of_nonneg_of_nonpos hc.le h2,
      by rw [← mul_add]; exact mul_neg_of_pos_of_neg hc h3⟩)
  · have h1 : (0 : ℝ) ≤ (orientZ p2 q2 p1 : ℝ) := by exact_mod_cast a1
    have h2 : (0 : ℝ) ≤ (orientZ p2 q2 q1 : ℝ) := by exact_mod_cast a2
    have h3 : (0 : ℝ) < (orientZ p2 q2 p1 : ℝ) + (orientZ p2 q2 q1 : ℝ) := by exact_mod_cast a3
    exact Or.inr (Or.inr (Or.inl ⟨mul_nonneg hc.le h1, mul_nonneg hc.le h2,
      by rw [← mul_add]; exact mul_pos hc h3⟩))
  · have h1 : (orientZ p2 q2 p1 : ℝ) ≤ 0 := by exact_mod_cast a1
    have h2 : (orientZ p2 q2 q1 : ℝ) ≤ 0 := by exact_mod_cast a2
    have h3 : (orientZ p2 q2 p1 : ℝ) + (orientZ p2 q2 q1 : ℝ) < 0 := by exact_mod_cast a3
    exact Or.inr (Or.inr (Or.inr ⟨mul_nonpos_of_nonneg_of_nonpos hc.le h1,
      mul_nonpos_of_nonneg_of_nonpos hc.le h2,
      by rw [← mul_add]; exact mul_neg_of_pos_of_neg hc h3⟩))

/-- Scale-invariant transfer of `disjTriZ` under any orientation-preserving affine map `f`. -/
private lemma disjoint_closedTri_of_disjTriZ_scale {f : ℤ × ℤ → ℂ} {c : ℝ} (hc : 0 < c)
    (hf : ∀ p q r, orient2 (f p) (f q) (f r) = c * (orientZ p q r : ℝ))
    {p q a b c' : ℤ × ℤ} (h : disjTriZ p q a b c' = true) :
    Disjoint (_root_.Path.segment (f p) (f q) '' Set.Ioo (0 : unitInterval) 1)
      (closedTri (f a) (f b) (f c')) := by
  simp only [disjTriZ, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
  refine disjoint_segment_Ioo_closedTri_of_sep ?_
  simp only [hf]
  rcases h with ((⟨⟨a1, a2⟩, a3⟩ | ⟨⟨a1, a2⟩, a3⟩) | ⟨⟨a1, a2⟩, a3⟩) |
      ⟨hp', ⟨⟨a1, a2⟩, a3⟩ | ⟨⟨a1, a2⟩, a3⟩⟩
  · have h1 : (orientZ a b p : ℝ) ≤ 0 := by exact_mod_cast a1
    have h2 : (orientZ a b q : ℝ) ≤ 0 := by exact_mod_cast a2
    have h3 : (orientZ a b p : ℝ) + (orientZ a b q : ℝ) < 0 := by exact_mod_cast a3
    exact Or.inl ⟨mul_nonpos_of_nonneg_of_nonpos hc.le h1,
      mul_nonpos_of_nonneg_of_nonpos hc.le h2,
      by rw [← mul_add]; exact mul_neg_of_pos_of_neg hc h3⟩
  · have h1 : (orientZ b c' p : ℝ) ≤ 0 := by exact_mod_cast a1
    have h2 : (orientZ b c' q : ℝ) ≤ 0 := by exact_mod_cast a2
    have h3 : (orientZ b c' p : ℝ) + (orientZ b c' q : ℝ) < 0 := by exact_mod_cast a3
    exact Or.inr (Or.inl ⟨mul_nonpos_of_nonneg_of_nonpos hc.le h1,
      mul_nonpos_of_nonneg_of_nonpos hc.le h2,
      by rw [← mul_add]; exact mul_neg_of_pos_of_neg hc h3⟩)
  · have h1 : (orientZ c' a p : ℝ) ≤ 0 := by exact_mod_cast a1
    have h2 : (orientZ c' a q : ℝ) ≤ 0 := by exact_mod_cast a2
    have h3 : (orientZ c' a p : ℝ) + (orientZ c' a q : ℝ) < 0 := by exact_mod_cast a3
    exact Or.inr (Or.inr (Or.inl ⟨mul_nonpos_of_nonneg_of_nonpos hc.le h1,
      mul_nonpos_of_nonneg_of_nonpos hc.le h2,
      by rw [← mul_add]; exact mul_neg_of_pos_of_neg hc h3⟩))
  · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨mul_pos hc (by exact_mod_cast hp'),
      mul_pos hc (by exact_mod_cast a1), mul_pos hc (by exact_mod_cast a2),
      mul_pos hc (by exact_mod_cast a3)⟩)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨mul_pos hc (by exact_mod_cast hp'),
      mul_neg_of_pos_of_neg hc (by exact_mod_cast a1),
      mul_neg_of_pos_of_neg hc (by exact_mod_cast a2),
      mul_neg_of_pos_of_neg hc (by exact_mod_cast a3)⟩)))

private lemma disjoint_of_sepSegZ {p1 q1 p2 q2 : ℤ × ℤ} (h : sepSegZ p1 q1 p2 q2 = true) :
    Disjoint (_root_.Path.segment (toComplex p1) (toComplex q1) '' Set.Ioo (0 : unitInterval) 1)
      (_root_.Path.segment (toComplex p2) (toComplex q2) '' Set.Ioo (0 : unitInterval) 1) := by
  simp only [sepSegZ, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne] at h
  rcases h with hor | ⟨hne, hre⟩
  · exact disjoint_of_sepOrientZ_scale zero_lt_one
      (fun p q r ↦ by rw [orient2_toComplex, one_mul]) hor
  · have hne_re : (toComplex p1).re ≠ (toComplex q1).re := by
      simp only [toComplex, Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re,
        mul_zero, Complex.ofReal_im, Complex.I_im, zero_mul, sub_zero, add_zero]
      exact_mod_cast hne
    refine disjoint_segment_Ioo_of_re ?_ hne_re
    simp only [toComplex, Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re,
      mul_zero, Complex.ofReal_im, Complex.I_im, zero_mul, sub_zero, add_zero]
    exact hre.imp (fun h1 ↦ by exact_mod_cast h1) (fun h2 ↦ by exact_mod_cast h2)

private lemma notMem_of_avoidVertZ {p q w : ℤ × ℤ} (h : avoidVertZ p q w = true) :
    toComplex w ∉
      _root_.Path.segment (toComplex p) (toComplex q) '' Set.Ioo (0 : unitInterval) 1 := by
  simp only [avoidVertZ, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne] at h
  refine notMem_segment_Ioo_of_orient_or_bbox ?_
  rcases h with (hor | ⟨hne, hre⟩) | ⟨hne, him⟩
  · left; rw [orient2_toComplex]; exact_mod_cast hor
  · right; left
    simp only [toComplex, Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re,
      mul_zero, Complex.ofReal_im, Complex.I_im, zero_mul, sub_zero, add_zero]
    exact ⟨by exact_mod_cast hne,
      hre.imp (fun h1 ↦ by exact_mod_cast h1) (fun h2 ↦ by exact_mod_cast h2)⟩
  · right; right
    simp only [toComplex, Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re,
      Complex.I_im, mul_one, Complex.I_re, mul_zero, add_zero, zero_add]
    exact ⟨by exact_mod_cast hne,
      him.imp (fun h1 ↦ by exact_mod_cast h1) (fun h2 ↦ by exact_mod_cast h2)⟩

/-! ### 4. Inductive Straight-Line Planar Drawing of $H_k$ -/

private def HasGoodDrawing (k : ℕ) (ν : HVert k → ℂ) : Prop :=
  (HGraph k).IsPlanarDrawing ν (fun u v _ ↦ _root_.Path.segment (ν u) (ν v)) ∧
  0 < orient2 (ν (hA k)) (ν (hB k)) (ν (hC k)) ∧
  (∀ w : HVert k, w ≠ hA k → w ≠ hB k → w ≠ hC k →
    ν w ∉ closedTri (ν (hA k)) (ν (hB k)) (ν (hC k))) ∧
  (∀ u v : HVert k, (HGraph k).Adj u v →
    ¬ ((u = hA k ∨ u = hB k ∨ u = hC k) ∧ (v = hA k ∨ v = hB k ∨ v = hC k)) →
    Disjoint (_root_.Path.segment (ν u) (ν v) '' Set.Ioo (0 : unitInterval) 1)
      (closedTri (ν (hA k)) (ν (hB k)) (ν (hC k))))

private def h0CoordZ (u : Fin 16) : ℤ × ℤ :=
  match u.val with
  | 0 => (-8, 8) | 1 => (-12, 4) | 2 => (-4, 8) | 3 => (0, 4)
  | 4 => (-20, 12) | 5 => (-16, 12) | 6 => (-12, 12) | 7 => (-18, 16)
  | 8 => (-14, 18) | 9 => (-2, 12) | 10 => (1, 12) | 11 => (3, 10)
  | 12 => (6, 10) | 13 => (3, 14) | 14 => (6, 14) | _ => (0, 18)

private def checkH0GeomRow (i : Fin 16) : Bool :=
  let a := h0CoordZ 10; let b := h0CoordZ 11; let c := h0CoordZ 13
  (List.finRange 16).all (fun j ↦ (i == j) || (h0CoordZ i != h0CoordZ j)) &&
  (i == 10 || i == 11 || i == 13 ||
    orientZ a b (h0CoordZ i) < 0 || orientZ b c (h0CoordZ i) < 0 ||
    orientZ c a (h0CoordZ i) < 0) &&
  (h0Nbrs i).all fun j ↦
    (List.finRange 16).all (fun w ↦ avoidVertZ (h0CoordZ i) (h0CoordZ j) (h0CoordZ w)) &&
    (((i == 10 || i == 11 || i == 13) && (j == 10 || j == 11 || j == 13)) ||
      disjTriZ (h0CoordZ i) (h0CoordZ j) a b c) &&
    h0EdgePairs.all fun e ↦
      ((i == e.1 && j == e.2) || (i == e.2 && j == e.1)) ||
        sepSegZ (h0CoordZ i) (h0CoordZ j) (h0CoordZ e.1) (h0CoordZ e.2)

private lemma checkH0GeomRow_all : ∀ i : Fin 16, checkH0GeomRow i = true := by decide

private lemma h0_exists_goodDrawing : ∃ ν : HVert 0 → ℂ, HasGoodDrawing 0 ν := by
  let ν : Fin 16 → ℂ := fun u ↦ toComplex (h0CoordZ u)
  have hinj : Injective ν := by
    intro u v huv
    have hrow := checkH0GeomRow_all u; simp only [checkH0GeomRow, Bool.and_eq_true] at hrow
    have hj := List.all_eq_true.mp hrow.1.1 v (List.mem_finRange v)
    simp only [Bool.or_eq_true, beq_iff_eq, bne_iff_ne] at hj
    rcases hj with rfl | hne
    · rfl
    · exfalso
      have hre : ((h0CoordZ u).1 : ℝ) = ((h0CoordZ v).1 : ℝ) := by
        simpa [ν, toComplex] using congrArg Complex.re huv
      have him : ((h0CoordZ u).2 : ℝ) = ((h0CoordZ v).2 : ℝ) := by
        simpa [ν, toComplex] using congrArg Complex.im huv
      exact hne (Prod.ext (by exact_mod_cast hre) (by exact_mod_cast him))
  refine ⟨ν, ?_, ?_, ?_, ?_⟩
  · rw [hGraph_zero]
    refine SimpleGraph.isPlanarDrawing_iff.mpr ⟨hinj,
      fun u v h ↦ _root_.Path.segment_injective_of_ne (hinj.ne h.ne),
      fun u v _ ↦ by rw [← _root_.Path.segment_symm, _root_.Path.symm_range], ?_, ?_⟩
    · intro u v h w
      have hrow := checkH0GeomRow_all u; simp only [checkH0GeomRow, Bool.and_eq_true] at hrow
      have hv := List.all_eq_true.mp hrow.2 v (mem_h0Nbrs_of_adj h)
      simp only [Bool.and_eq_true] at hv
      exact notMem_of_avoidVertZ (List.all_eq_true.mp hv.1.1 w (List.mem_finRange w))
    · intro u v u' v' h h' hne
      have hrow := checkH0GeomRow_all u; simp only [checkH0GeomRow, Bool.and_eq_true] at hrow
      have hv := List.all_eq_true.mp hrow.2 v (mem_h0Nbrs_of_adj h)
      simp only [Bool.and_eq_true] at hv
      obtain ⟨e, he, hmatch⟩ := List.any_eq_true.mp ((h0Graph_adj u' v').mp h')
      simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at hmatch
      have hchk := List.all_eq_true.mp hv.2 e he
      simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at hchk
      have hsep : sepSegZ (h0CoordZ u) (h0CoordZ v) (h0CoordZ e.1) (h0CoordZ e.2) = true := by
        rcases hchk with (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) | hsep
        · rcases hmatch with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact (hne rfl).elim
          · exact (hne Sym2.eq_swap).elim
        · rcases hmatch with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact (hne Sym2.eq_swap).elim
          · exact (hne rfl).elim
        · exact hsep
      have hdisj := disjoint_of_sepSegZ hsep
      rcases hmatch with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact hdisj
      · simpa only [segment_image_Ioo_symm (hinj.ne h'.symm.ne)] using hdisj
  · change 0 < orient2 (toComplex (h0CoordZ 10)) (toComplex (h0CoordZ 11))
      (toComplex (h0CoordZ 13))
    rw [orient2_toComplex]
    exact_mod_cast (by decide : (0 : ℤ) < orientZ (h0CoordZ 10) (h0CoordZ 11) (h0CoordZ 13))
  · intro w hwA hwB hwC ⟨h1, h2, h3⟩
    have hrow := checkH0GeomRow_all w
    simp only [checkH0GeomRow, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq,
      decide_eq_true_eq] at hrow
    simp only [ν, hA_zero, hB_zero, hC_zero, orient2_toComplex] at h1 h2 h3
    rcases hrow.1.2 with ((((rfl | rfl) | rfl) | hlt) | hlt) | hlt
    · exact hwA rfl
    · exact hwB rfl
    · exact hwC rfl
    · have hlt' : (orientZ (h0CoordZ 10) (h0CoordZ 11) (h0CoordZ w) : ℝ) < 0 := by
        exact_mod_cast hlt
      linarith
    · have hlt' : (orientZ (h0CoordZ 11) (h0CoordZ 13) (h0CoordZ w) : ℝ) < 0 := by
        exact_mod_cast hlt
      linarith
    · have hlt' : (orientZ (h0CoordZ 13) (h0CoordZ 10) (h0CoordZ w) : ℝ) < 0 := by
        exact_mod_cast hlt
      linarith
  · intro u v h hnot
    rw [hGraph_zero] at h
    have hrow := checkH0GeomRow_all u; simp only [checkH0GeomRow, Bool.and_eq_true] at hrow
    have hv := List.all_eq_true.mp hrow.2 v (mem_h0Nbrs_of_adj h)
    simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at hv
    rcases hv.1.2 with ⟨hu_abc, hv_abc⟩ | hdisj
    · exfalso; apply hnot; simp only [hA_zero, hB_zero, hC_zero]; exact ⟨by tauto, by tauto⟩
    · exact disjoint_closedTri_of_disjTriZ_scale zero_lt_one
        (fun p q r ↦ by rw [orient2_toComplex, one_mul]) hdisj

private def hGadZ : Fin 9 → ℤ × ℤ
  | 0 => (0, 0) | 1 => (24, 0) | 2 => (0, 24)
  | 3 => (3, 8) | 4 => (6, 8) | 5 => (13, 5)
  | 6 => (9, 6) | 7 => (7, 12) | 8 => (6, 9)

private def hGadEdges : List (Fin 9 × Fin 9) :=
  [(0, 3), (2, 3), (2, 7), (1, 5), (7, 8), (8, 6), (6, 5), (5, 7), (8, 4), (4, 6), (3, 4)]

private def isGadEdge (i j : Fin 9) : Bool :=
  hGadEdges.any (fun e ↦ (i == e.1 && j == e.2) || (i == e.2 && j == e.1))

private def checkGadGeom (i : Fin 9) : Bool :=
  let a := hGadZ 0; let b := hGadZ 1; let c := hGadZ 2
  let a2 := hGadZ 4; let b2 := hGadZ 6; let c2 := hGadZ 8
  (i.val < 3 || (orientZ a b (hGadZ i) > 0 && orientZ b c (hGadZ i) > 0 &&
    orientZ c a (hGadZ i) > 0)) &&
  (i == 4 || i == 6 || i == 8 ||
    orientZ a2 b2 (hGadZ i) < 0 || orientZ b2 c2 (hGadZ i) < 0 || orientZ c2 a2 (hGadZ i) < 0) &&
  (List.finRange 9).all (fun j ↦
    if isGadEdge i j then
      (List.finRange 9).all
        (fun w ↦ w == i || w == j || orientZ (hGadZ i) (hGadZ j) (hGadZ w) != 0) &&
      (((i == 4 || i == 6 || i == 8) && (j == 4 || j == 6 || j == 8)) ||
        disjTriZ (hGadZ i) (hGadZ j) a2 b2 c2) &&
      hGadEdges.all (fun e ↦
        ((i == e.1 && j == e.2) || (i == e.2 && j == e.1)) ||
          sepOrientZ (hGadZ i) (hGadZ j) (hGadZ e.1) (hGadZ e.2))
    else true)

private lemma checkGadGeom_all : ∀ i : Fin 9, checkGadGeom i = true := by decide
private lemma hGadZ_distinct : ∀ i j : Fin 9, i ≠ j → hGadZ i ≠ hGadZ j := by decide

private noncomputable def baryMap (a b c : ℂ) (p : ℤ × ℤ) : ℂ :=
  (((24 - p.1 - p.2 : ℤ) : ℝ) / 24) • a + (((p.1 : ℤ) : ℝ) / 24) • b +
    (((p.2 : ℤ) : ℝ) / 24) • c

private lemma orient2_baryMap (a b c : ℂ) (p q r : ℤ × ℤ) :
    orient2 (baryMap a b c p) (baryMap a b c q) (baryMap a b c r) =
      (orient2 a b c / 576) * (orientZ p q r : ℝ) := by
  simp only [orient2, orientZ, baryMap, Complex.add_re, Complex.add_im, Complex.real_smul,
    Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Int.cast_sub,
    Int.cast_mul, Int.cast_ofNat]; ring

private lemma baryMap_injective {a b c : ℂ} (hpos : 0 < orient2 a b c) :
    Injective (baryMap a b c) := by
  intro p q hpq
  have hre :
      ((q.1 - p.1 : ℤ) : ℝ) * (b.re - a.re) + ((q.2 - p.2 : ℤ) : ℝ) * (c.re - a.re) = 0 := by
    have := congrArg Complex.re hpq
    simp only [baryMap, Complex.add_re, Complex.real_smul, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, Int.cast_sub, Int.cast_ofNat] at this ⊢
    linarith
  have him :
      ((q.1 - p.1 : ℤ) : ℝ) * (b.im - a.im) + ((q.2 - p.2 : ℤ) : ℝ) * (c.im - a.im) = 0 := by
    have := congrArg Complex.im hpq
    simp only [baryMap, Complex.add_im, Complex.real_smul, Complex.mul_im, Complex.ofReal_re,
      Complex.ofReal_im, Int.cast_sub, Int.cast_ofNat] at this ⊢
    linarith
  have h1 : ((q.1 - p.1 : ℤ) : ℝ) * orient2 a b c = 0 := by
    have : ((q.1 - p.1 : ℤ) : ℝ) * orient2 a b c =
        (((q.1 - p.1 : ℤ) : ℝ) * (b.re - a.re) + ((q.2 - p.2 : ℤ) : ℝ) * (c.re - a.re)) *
          (c.im - a.im) -
        (((q.1 - p.1 : ℤ) : ℝ) * (b.im - a.im) + ((q.2 - p.2 : ℤ) : ℝ) * (c.im - a.im)) *
          (c.re - a.re) := by simp only [orient2]; ring
    rw [this, hre, him]; ring
  have h2 : ((q.2 - p.2 : ℤ) : ℝ) * orient2 a b c = 0 := by
    have : ((q.2 - p.2 : ℤ) : ℝ) * orient2 a b c =
        (b.re - a.re) *
          (((q.1 - p.1 : ℤ) : ℝ) * (b.im - a.im) + ((q.2 - p.2 : ℤ) : ℝ) * (c.im - a.im)) -
        (b.im - a.im) *
          (((q.1 - p.1 : ℤ) : ℝ) * (b.re - a.re) + ((q.2 - p.2 : ℤ) : ℝ) * (c.re - a.re)) := by
      simp only [orient2]; ring
    rw [this, hre, him]; ring
  have hp1 : q.1 - p.1 = 0 := by exact_mod_cast (mul_eq_zero.mp h1).resolve_right hpos.ne'
  have hp2 : q.2 - p.2 = 0 := by exact_mod_cast (mul_eq_zero.mp h2).resolve_right hpos.ne'
  exact Prod.ext (by omega) (by omega)

private lemma baryMap_hGadZ_0 (a b c : ℂ) : baryMap a b c (hGadZ 0) = a := by simp [baryMap, hGadZ]
private lemma baryMap_hGadZ_1 (a b c : ℂ) : baryMap a b c (hGadZ 1) = b := by simp [baryMap, hGadZ]
private lemma baryMap_hGadZ_2 (a b c : ℂ) : baryMap a b c (hGadZ 2) = c := by simp [baryMap, hGadZ]

private lemma step_goodDrawing {k : ℕ} {ν : HVert k → ℂ} (hG : HasGoodDrawing k ν) :
    ∃ ν' : HVert (k + 1) → ℂ, HasGoodDrawing (k + 1) ν' := by
  rcases hG with ⟨hD, hpos, hVertOut, hEdgeOut⟩
  let A := ν (hA k); let B := ν (hB k); let C := ν (hC k)
  let cscale : ℝ := orient2 A B C / 576
  have hcpos : 0 < cscale := div_pos hpos (by norm_num)
  let ν' : HVert (k + 1) → ℂ
    | .inl x => ν x
    | .inr y => baryMap A B C (hGadZ (hExtIdx y))
  have hsh : ∀ i : Fin 9, ν' (hShellVert k i) = baryMap A B C (hGadZ i) := by
    intro i; fin_cases i <;>
      simp [ν', hShellVert, hExtIdx, baryMap_hGadZ_0, baryMap_hGadZ_1, baryMap_hGadZ_2, A, B, C]
  have hTriVert : ∀ i : Fin 9, 3 ≤ i.val → baryMap A B C (hGadZ i) ∈ openTri A B C := by
    intro i hi
    have hchk := checkGadGeom_all i
    simp only [checkGadGeom, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at hchk
    have hgt : orientZ (hGadZ 0) (hGadZ 1) (hGadZ i) > 0 ∧
        orientZ (hGadZ 1) (hGadZ 2) (hGadZ i) > 0 ∧
        orientZ (hGadZ 2) (hGadZ 0) (hGadZ i) > 0 := by
      rcases hchk.1.1 with hlt | h3
      · omega
      · exact ⟨h3.1.1, h3.1.2, h3.2⟩
    refine ⟨?_, ?_, ?_⟩
    · have h0 := orient2_baryMap A B C (hGadZ 0) (hGadZ 1) (hGadZ i)
      rw [baryMap_hGadZ_0, baryMap_hGadZ_1] at h0; rw [h0]
      exact mul_pos hcpos (by exact_mod_cast hgt.1)
    · have h0 := orient2_baryMap A B C (hGadZ 1) (hGadZ 2) (hGadZ i)
      rw [baryMap_hGadZ_1, baryMap_hGadZ_2] at h0; rw [h0]
      exact mul_pos hcpos (by exact_mod_cast hgt.2.1)
    · have h0 := orient2_baryMap A B C (hGadZ 2) (hGadZ 0) (hGadZ i)
      rw [baryMap_hGadZ_2, baryMap_hGadZ_0] at h0; rw [h0]
      exact mul_pos hcpos (by exact_mod_cast hgt.2.2)
  have hTriClosed : ∀ i : Fin 9, baryMap A B C (hGadZ i) ∈ closedTri A B C := by
    intro i
    by_cases hi : 3 ≤ i.val
    · exact openTri_subset_closedTri A B C (hTriVert i hi)
    · fin_cases i
      · change baryMap A B C (hGadZ 0) ∈ _; rw [baryMap_hGadZ_0]
        exact ⟨by rw [orient2_self_left], by rw [orient2_cycle]; exact hpos.le,
          by rw [orient2_self_right]⟩
      · change baryMap A B C (hGadZ 1) ∈ _; rw [baryMap_hGadZ_1]
        exact ⟨by rw [orient2_self_right], by rw [orient2_self_left],
          by rw [orient2_cycle, orient2_cycle]; exact hpos.le⟩
      · change baryMap A B C (hGadZ 2) ∈ _; rw [baryMap_hGadZ_2]
        exact ⟨hpos.le, by rw [orient2_self_right], by rw [orient2_self_left]⟩
      · exact absurd (by decide) hi
      · exact absurd (by decide) hi
      · exact absurd (by decide) hi
      · exact absurd (by decide) hi
      · exact absurd (by decide) hi
      · exact absurd (by decide) hi
  have hExtOpen : ∀ y : HExtVert, ν' (.inr y) ∈ openTri A B C := fun y ↦
    hTriVert (hExtIdx y) (by cases y <;> decide)
  have hInlNotOpen : ∀ x : HVert k, ν x ∉ openTri A B C := by
    intro x hx
    by_cases hxA : x = hA k
    · subst hxA; have := hx.1; rw [orient2_self_left] at this; linarith
    · by_cases hxB : x = hB k
      · subst hxB; have := hx.1; rw [orient2_self_right] at this; linarith
      · by_cases hxC : x = hC k
        · subst hxC; have := hx.2.1; rw [orient2_self_right] at this; linarith
        · exact hVertOut x hxA hxB hxC (openTri_subset_closedTri A B C hx)
  have hinj : Injective ν' := by
    intro u v huv
    rcases u with x | x <;> rcases v with y | y
    · exact congrArg Sum.inl (hD.injective_vertex huv)
    · have hx : ν x ∈ openTri A B C := by
        change ν' (.inl x) ∈ _; rw [huv]; exact hExtOpen y
      exact (hInlNotOpen x hx).elim
    · have hy : ν y ∈ openTri A B C := by
        change ν' (.inl y) ∈ _; rw [← huv]; exact hExtOpen x
      exact (hInlNotOpen y hy).elim
    · have hpq := baryMap_injective hpos huv
      have hidx : hExtIdx x = hExtIdx y := by
        by_contra hne; exact hGadZ_distinct _ _ hne hpq
      cases x <;> cases y <;> simp [hExtIdx] at hidx ⊢
  have hGadEdgeOf : ∀ {u v : HVert (k + 1)}, (HGraph (k + 1)).Adj u v →
      ¬ ((∃ x, u = .inl x) ∧ (∃ y, v = .inl y)) →
      ∃ i j : Fin 9, u = hShellVert k i ∧ v = hShellVert k j ∧ isGadEdge i j = true ∧
        (3 ≤ i.val ∨ 3 ≤ j.val) := by
    intro u v hadj hnot
    obtain ⟨i, j, hi, hj, hmem⟩ := hShell_step hadj hnot
    refine ⟨i, j, hi, hj, ?_, ?_⟩
    · clear hi hj hadj hnot u v; revert i j hmem; decide
    · clear hi hj hadj hnot u v; revert i j hmem; decide
  have hGadSegInOpen : ∀ {u v : HVert (k + 1)}, (HGraph (k + 1)).Adj u v →
      ¬ ((∃ x, u = .inl x) ∧ (∃ y, v = .inl y)) →
      _root_.Path.segment (ν' u) (ν' v) '' Set.Ioo (0 : unitInterval) 1 ⊆ openTri A B C := by
    rintro u v hadj hnot _ ⟨t, ht, rfl⟩
    obtain ⟨i, j, rfl, rfl, _, h3⟩ := hGadEdgeOf hadj hnot
    rw [hsh i, hsh j]
    rcases h3 with hi | hj
    · exact segment_mem_openTri_of_open_closed (hTriVert i hi) (hTriClosed j) ht
    · exact segment_mem_openTri_of_closed_open (hTriClosed i) (hTriVert j hj) ht
  have hInlSegDisjOpen : ∀ {x y : HVert k}, (HGraph (k + 1)).Adj (.inl x) (.inl y) →
      Disjoint (_root_.Path.segment (ν x) (ν y) '' Set.Ioo (0 : unitInterval) 1)
        (openTri A B C) := by
    intro x y hadj
    obtain ⟨hadjk, hneAC, hneBC⟩ := (hGraph_succ_adj_inl_inl k x y).mp hadj
    by_cases hboth : (x = hA k ∨ x = hB k ∨ x = hC k) ∧ (y = hA k ∨ y = hB k ∨ y = hC k)
    · have hpair : (x = hA k ∧ y = hB k) ∨ (x = hB k ∧ y = hA k) := by
        rcases hboth with ⟨rfl | rfl | rfl, rfl | rfl | rfl⟩
        · exact (hadjk.ne rfl).elim
        · exact Or.inl ⟨rfl, rfl⟩
        · exact (hneAC rfl).elim
        · exact Or.inr ⟨rfl, rfl⟩
        · exact (hadjk.ne rfl).elim
        · exact (hneBC rfl).elim
        · exact (hneAC Sym2.eq_swap).elim
        · exact (hneBC Sym2.eq_swap).elim
        · exact (hadjk.ne rfl).elim
      refine Set.disjoint_left.mpr ?_
      rintro _ ⟨t, _, rfl⟩ hz
      rcases hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · linarith [orient2_segment_self A B t, hz.1]
      · have h1 : orient2 A B (_root_.Path.segment B A t) = 0 := by
          rw [orient2_segment, orient2_self_right, orient2_self_left]; ring
        linarith [hz.1]
    · exact (hEdgeOut x y hadjk hboth).mono_right (openTri_subset_closedTri A B C)
  have hpos2 : 0 < orient2 (baryMap A B C (hGadZ 4)) (baryMap A B C (hGadZ 6))
      (baryMap A B C (hGadZ 8)) := by
    rw [orient2_baryMap]
    have hor : (0 : ℤ) < orientZ (hGadZ 4) (hGadZ 6) (hGadZ 8) := by decide
    exact mul_pos hcpos (by exact_mod_cast hor)
  have hTri2Sub : closedTri (ν' (hA (k + 1))) (ν' (hB (k + 1))) (ν' (hC (k + 1))) ⊆
      openTri A B C := by
    intro z hz
    have h4 := hTriVert 4 (by decide)
    have h6 := hTriVert 6 (by decide)
    have h8 := hTriVert 8 (by decide)
    exact ⟨orient2_pos_of_mem_closedTri hpos2 hz h4.1 h6.1 h8.1,
      orient2_pos_of_mem_closedTri hpos2 hz h4.2.1 h6.2.1 h8.2.1,
      orient2_pos_of_mem_closedTri hpos2 hz h4.2.2 h6.2.2 h8.2.2⟩
  refine ⟨ν', ?_, hpos2, ?_, ?_⟩
  · refine SimpleGraph.isPlanarDrawing_iff.mpr ⟨hinj,
      fun u v h ↦ _root_.Path.segment_injective_of_ne (hinj.ne h.ne),
      fun u v _ ↦ by rw [← _root_.Path.segment_symm, _root_.Path.symm_range], ?_, ?_⟩
    · intro u v hadj w hmem
      by_cases hinl_e : (∃ x, u = .inl x) ∧ (∃ y, v = .inl y)
      · rcases hinl_e with ⟨⟨x, rfl⟩, ⟨y, rfl⟩⟩
        rcases w with z | z
        · exact hD.vertex_notMem_image_Ioo ((hGraph_succ_adj_inl_inl k x y).mp hadj).1 z hmem
        · exact Set.disjoint_left.mp (hInlSegDisjOpen hadj) hmem (hExtOpen z)
      · obtain ⟨i, j, rfl, rfl, hedge, _⟩ := hGadEdgeOf hadj hinl_e
        have hopen := hGadSegInOpen hadj hinl_e hmem
        rcases w with z | z
        · exact hInlNotOpen z hopen
        · have hchk := checkGadGeom_all i; simp only [checkGadGeom, Bool.and_eq_true] at hchk
          have hj := List.all_eq_true.mp hchk.2 j (List.mem_finRange j)
          simp only [hedge, ↓reduceIte, Bool.and_eq_true] at hj
          have hw := List.all_eq_true.mp hj.1.1 (hExtIdx z) (List.mem_finRange _)
          simp only [Bool.or_eq_true, beq_iff_eq, bne_iff_ne] at hw
          rcases hw with (heq | heq) | hor
          · have h0 := @hinj (.inr z) (hShellVert k i)
              (by rw [hsh i]; exact congrArg (baryMap A B C ∘ hGadZ) heq)
            rw [h0] at hmem; rcases hmem with ⟨t, ht, ht0⟩
            have hinj_seg := _root_.Path.segment_injective_of_ne (hinj.ne hadj.ne)
            exact ht.1.ne' (hinj_seg (ht0.trans (_root_.Path.segment _ _).source.symm))
          · have h0 := @hinj (.inr z) (hShellVert k j)
              (by rw [hsh j]; exact congrArg (baryMap A B C ∘ hGadZ) heq)
            rw [h0] at hmem; rcases hmem with ⟨t, ht, ht1⟩
            have hinj_seg := _root_.Path.segment_injective_of_ne (hinj.ne hadj.ne)
            exact ht.2.ne (hinj_seg (ht1.trans (_root_.Path.segment _ _).target.symm))
          · rcases hmem with ⟨t, _, ht⟩
            have h0 := orient2_segment_self (ν' (hShellVert k i)) (ν' (hShellVert k j)) t
            rw [ht, hsh i, hsh j] at h0
            change orient2 (baryMap A B C (hGadZ i)) (baryMap A B C (hGadZ j))
              (baryMap A B C (hGadZ (hExtIdx z))) = 0 at h0
            rw [orient2_baryMap] at h0
            exact mul_ne_zero hcpos.ne' (by exact_mod_cast hor) h0
    · intro u v u' v' hadj hadj' hne
      by_cases h1 : (∃ x, u = .inl x) ∧ (∃ y, v = .inl y)
      · rcases h1 with ⟨⟨x, rfl⟩, ⟨y, rfl⟩⟩
        by_cases h2 : (∃ x', u' = .inl x') ∧ (∃ y', v' = .inl y')
        · rcases h2 with ⟨⟨x', rfl⟩, ⟨y', rfl⟩⟩
          refine hD.disjoint_image_Ioo ((hGraph_succ_adj_inl_inl k x y).mp hadj).1
            ((hGraph_succ_adj_inl_inl k x' y').mp hadj').1 (fun heq ↦ hne ?_)
          rcases Sym2.eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · rfl
          · exact Sym2.eq_swap
        · exact (hInlSegDisjOpen hadj).mono_right (hGadSegInOpen hadj' h2)
      · by_cases h2 : (∃ x', u' = .inl x') ∧ (∃ y', v' = .inl y')
        · rcases h2 with ⟨⟨x', rfl⟩, ⟨y', rfl⟩⟩
          exact (hInlSegDisjOpen hadj').symm.mono_left (hGadSegInOpen hadj h1)
        · obtain ⟨i, j, rfl, rfl, hedge, _⟩ := hGadEdgeOf hadj h1
          obtain ⟨i', j', rfl, rfl, hedge', _⟩ := hGadEdgeOf hadj' h2
          obtain ⟨e, he, hmatch⟩ := List.any_eq_true.mp hedge'
          simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at hmatch
          have hchk := checkGadGeom_all i; simp only [checkGadGeom, Bool.and_eq_true] at hchk
          have hj := List.all_eq_true.mp hchk.2 j (List.mem_finRange j)
          simp only [hedge, ↓reduceIte, Bool.and_eq_true] at hj
          have hsep := List.all_eq_true.mp hj.2 e he
          simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at hsep
          have hsep' : sepOrientZ (hGadZ i) (hGadZ j) (hGadZ e.1) (hGadZ e.2) = true := by
            rcases hsep with (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) | hok
            · rcases hmatch with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
              · exact (hne rfl).elim
              · exact (hne Sym2.eq_swap).elim
            · rcases hmatch with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
              · exact (hne Sym2.eq_swap).elim
              · exact (hne rfl).elim
            · exact hok
          have hdisj := disjoint_of_sepOrientZ_scale hcpos (orient2_baryMap A B C) hsep'
          rw [hsh i, hsh j, hsh i', hsh j']
          rcases hmatch with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact hdisj
          · have hne' : baryMap A B C (hGadZ e.1) ≠ baryMap A B C (hGadZ e.2) := by
              rw [← hsh e.1, ← hsh e.2]; exact hinj.ne hadj'.symm.ne
            simpa only [segment_image_Ioo_symm hne'] using hdisj
  · intro w hwA hwB hwC hmem
    rcases w with x | y
    · exact hInlNotOpen x (hTri2Sub hmem)
    · have hchk := checkGadGeom_all (hExtIdx y)
      simp only [checkGadGeom, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq,
        decide_eq_true_eq] at hchk
      rcases hmem with ⟨h1, h2, h3⟩
      change 0 ≤ orient2 (baryMap A B C (hGadZ 4)) (baryMap A B C (hGadZ 6))
        (baryMap A B C (hGadZ (hExtIdx y))) at h1
      change 0 ≤ orient2 (baryMap A B C (hGadZ 6)) (baryMap A B C (hGadZ 8))
        (baryMap A B C (hGadZ (hExtIdx y))) at h2
      change 0 ≤ orient2 (baryMap A B C (hGadZ 8)) (baryMap A B C (hGadZ 4))
        (baryMap A B C (hGadZ (hExtIdx y))) at h3
      rw [orient2_baryMap] at h1 h2 h3
      change 0 ≤ cscale * _ at h1 h2 h3
      rcases hchk.1.2 with ((((heq | heq) | heq) | hlt) | hlt) | hlt
      · exact hwA (by cases y <;> simp [hExtIdx] at heq ⊢)
      · exact hwB (by cases y <;> simp [hExtIdx] at heq ⊢)
      · exact hwC (by cases y <;> simp [hExtIdx] at heq ⊢)
      · have hlt' : (orientZ (hGadZ 4) (hGadZ 6) (hGadZ (hExtIdx y)) : ℝ) < 0 := by
          exact_mod_cast hlt
        linarith [mul_neg_of_pos_of_neg hcpos hlt']
      · have hlt' : (orientZ (hGadZ 6) (hGadZ 8) (hGadZ (hExtIdx y)) : ℝ) < 0 := by
          exact_mod_cast hlt
        linarith [mul_neg_of_pos_of_neg hcpos hlt']
      · have hlt' : (orientZ (hGadZ 8) (hGadZ 4) (hGadZ (hExtIdx y)) : ℝ) < 0 := by
          exact_mod_cast hlt
        linarith [mul_neg_of_pos_of_neg hcpos hlt']
  · intro u v hadj hnot
    by_cases h1 : (∃ x, u = .inl x) ∧ (∃ y, v = .inl y)
    · rcases h1 with ⟨⟨x, rfl⟩, ⟨y, rfl⟩⟩
      exact (hInlSegDisjOpen hadj).mono_right hTri2Sub
    · obtain ⟨i, j, rfl, rfl, hedge, _⟩ := hGadEdgeOf hadj h1
      have hchk := checkGadGeom_all i; simp only [checkGadGeom, Bool.and_eq_true] at hchk
      have hj := List.all_eq_true.mp hchk.2 j (List.mem_finRange j)
      simp only [hedge, ↓reduceIte, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at hj
      rcases hj.1.2 with ⟨hi468, hj468⟩ | hdt
      · exfalso; apply hnot
        refine ⟨?_, ?_⟩
        · rcases hi468 with (rfl | rfl) | rfl <;> simp [hShellVert]
        · rcases hj468 with (rfl | rfl) | rfl <;> simp [hShellVert]
      · rw [hsh i, hsh j]
        exact disjoint_closedTri_of_disjTriZ_scale hcpos (orient2_baryMap A B C) hdt

private lemma exists_goodDrawing_hGraph : ∀ k : ℕ, ∃ ν : HVert k → ℂ, HasGoodDrawing k ν
  | 0 => h0_exists_goodDrawing
  | k + 1 => let ⟨_, hG⟩ := exists_goodDrawing_hGraph k; step_goodDrawing hG

/-- Every graph `HGraph k` admits a straight-line planar drawing in `ℂ`. -/
theorem exists_straightLine_isPlanarDrawing_hGraph (k : ℕ) :
    ∃ ν : HVert k → ℂ,
      (HGraph k).IsPlanarDrawing ν (fun u v _ ↦ _root_.Path.segment (ν u) (ν v)) := by
  obtain ⟨ν, hG⟩ := exists_goodDrawing_hGraph k
  exact ⟨ν, hG.1⟩

/-- Every graph `HGraph k` is topologically planar. -/
theorem isTopologicallyPlanar_hGraph (k : ℕ) : (HGraph k).IsTopologicallyPlanar := by
  obtain ⟨ν, hD⟩ := exists_straightLine_isPlanarDrawing_hGraph k
  exact hD.isTopologicallyPlanar

end Papers.arxiv_2506_09667
