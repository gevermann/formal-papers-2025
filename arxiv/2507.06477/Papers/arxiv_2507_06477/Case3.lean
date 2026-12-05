module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hugo A. Akitaya, Greg Aloupis, Ahmad
   Biniaz, Prosenjit Bose, Jean-Lou De Carufel, Cyril Gavoille, John Iacono, Linda Kleist,
   Michiel Smid, Diane Souvaine, Leonidas Theocharous, "An Improved Bound for Plane Covering
   Paths", arXiv:2507.06477, https://arxiv.org/abs/2507.06477. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2507_06477.Cases12

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Plane Covering Paths: Case 3a and Case 3b Subcases

Constructive `SlabStep` proofs for Case 3 (`main.tex:307-397`) and the complete, general
8-point intermediate step `intermediateStep` (requiring only strictly increasing `x`-coordinates,
with no general-position assumption):

- **Case 3a** (`main.tex:310-329`, Figure 4): `CH(S)` is a convex quadrilateral with `a` and `b`
  on opposite sides of `ℓ(l, r)`.
- **Case 3b** (`main.tex:346-397`, Figure 5): `CH(S)` is a convex quadrilateral with `a` and `b`
  on the same side of `ℓ(l, r)`, returning either 5 segments covering 6 points or 6 segments
  covering 7 points (`Step6Or7`).
- **`intermediateStep`**: exhaustive dispatch covering every 8-point configuration
  `l' < q₁ < q₂ < q₃ < q₄ < q₅ < q₆ < q₇` (collinear or not).
-/

public section

namespace Papers.arxiv_2507_06477

open EuclideanGeometry

/-! ### Sum Type for 6-Point (5-Segment) or 7-Point (6-Segment) Intermediate Steps -/

/-- Outcome of one intermediate iteration (`main.tex:221, 400-404`): either 6 newly scanned points
covered by at most 5 segments ending at `q₆`, or 7 newly scanned points covered by at most 6
segments ending at `q₇`. -/
inductive Step6Or7 (l' q₁ q₂ q₃ q₄ q₅ q₆ q₇ : EuclideanSpace ℝ (Fin 2)) where
  /-- Scan 6 points `q₁, …, q₆` and cover them with at most 5 segments ending at `q₆`. -/
  | six (step : SlabStep 5 l' q₆ [q₁, q₂, q₃, q₄, q₅, q₆])
  /-- Scan 7 points `q₁, …, q₇` and cover them with at most 6 segments ending at `q₇`. -/
  | seven (step : SlabStep 6 l' q₇ [q₁, q₂, q₃, q₄, q₅, q₆, q₇])

/-- Vertical reflection transformer on `Step6Or7`. -/
noncomputable def Step6Or7.reflectY {l' q₁ q₂ q₃ q₄ q₅ q₆ q₇ : EuclideanSpace ℝ (Fin 2)}
    (S : Step6Or7 (reflectYEquiv l') (reflectYEquiv q₁) (reflectYEquiv q₂) (reflectYEquiv q₃)
      (reflectYEquiv q₄) (reflectYEquiv q₅) (reflectYEquiv q₆) (reflectYEquiv q₇)) :
    Step6Or7 l' q₁ q₂ q₃ q₄ q₅ q₆ q₇ :=
  match S with
  | .six step => .six (SlabStep.reflectY step)
  | .seven step => .seven (SlabStep.reflectY step)

private theorem mem_support_mk_v {vs : List (EuclideanSpace ℝ (Fin 2))}
    (hne : vs ≠ []) (hlen : 2 ≤ vs.length) {p : EuclideanSpace ℝ (Fin 2)} (hp : p ∈ vs) :
    p ∈ (PolygonalPath.mk vs hne).support :=
  PolygonalPath.vertex_mem_support (γ :=
    ⟨vs, hne⟩) (by simp only [PolygonalPath.numSegments_mk]; omega) hp

private theorem mem_support_mk_s {vs : List (EuclideanSpace ℝ (Fin 2))}
    (hne : vs ≠ []) (i : ℕ) (hi : i < vs.length - 1) {p : EuclideanSpace ℝ (Fin 2)}
    (hp : p ∈ segment ℝ (vs[i]'(by omega)) (vs[i + 1]'(by omega))) :
    p ∈ (PolygonalPath.mk vs hne).support := by
  rw [PolygonalPath.mem_support_iff]
  exact ⟨i, by simpa using hi, hp⟩

/-! ### Case 3a: Convex Quadrilateral with `a` and `b` on Opposite Sides of `lr` -/

/-- Case 3a, subcase 1a (`main.tex:322-327`, Figure 4(a)): `a` below `ℓ(l, r)`, `b` above `ℓ(l, r)`,
`c ∈ int(△(l, a, b))` with `c 0 < a 0`, `c 0 < b 0`, and `orient l' l c ≤ 0` (`c` on or below
`ℓ(l', l)`). Path: `(l', x, a, b, r, r')` where `x = lineInter l' l a c` (or `x = c`). -/
noncomputable def stepCase3a_sub1_le {l' l a b c r r' : EuclideanSpace ℝ (Fin 2)}
    (hl'l : l' 0 < l 0) (hlc : l 0 < c 0) (hca : c 0 < a 0) (hcb : c 0 < b 0)
    (har : a 0 < r 0) (hbr : b 0 < r 0) (hrr' : r 0 < r' 0)
    (hlra : orient l r a < 0) (hlrb : 0 < orient l r b)
    (hlac : 0 < orient l a c) (hlbc : orient l b c < 0) (habc : 0 < orient a b c)
    (hl'lc : orient l' l c ≤ 0) :
    SlabStep 5 l' r' [l, a, b, c, r, r'] := by
  have hla : l 0 < a 0 := hlc.trans hca
  have hlb : l 0 < b 0 := hlc.trans hcb
  have hlr : l 0 < r 0 := hla.trans har
  have hacl : 0 < orient a c l := by rw [orient_cycle]; exact hlac
  have hacb : orient a c b < 0 := by rw [orient_swap_right]; linarith
  -- `orient a c r < 0`: `slope c a < slope l a < slope l r < slope a r`
  have hacr : orient a c r < 0 := by
    have h1 : slope c a < slope l a := by
      have hcy : lineY l a (c 0) < c 1 := (orient_pos_iff_lineY_lt hla).mp hlac
      have := lineY_sub_lineY l a c a (c 0) (a 0)
      rw [lineY_left, lineY_right hla.ne, lineY_right hca.ne] at this; nlinarith
    have h2 : slope l a < slope l r := (orient_neg_iff_slope_gt_right hlr hla).mp hlra
    have h3 : slope l r < slope a r := by
      have h : orient l r a = (r 0 - l 0) * (r 0 - a 0) * (slope l r - slope a r) := by
        have d1 : r 0 - l 0 ≠ 0 := by linarith
        have d2 : r 0 - a 0 ≠ 0 := by linarith
        simp only [orient_eq, slope_eq]; field_simp [d1, d2]; ring
      nlinarith [mul_pos (sub_pos.mpr hlr) (sub_pos.mpr har)]
    have hpos : 0 < orient c a r :=
      (orient_pos_iff_slope_lt_mid hca har).mpr (h1.trans (h2.trans h3))
    rw [orient_swap_left]; linarith
  have hac_above_l : l 1 < lineY a c (l 0) := by
    have hneg : orient c a l < 0 := by rw [orient_swap_left]; linarith
    have := (orient_neg_iff_lt_lineY hca).mp hneg
    rwa [lineY_symm hca.ne']
  by_cases heq : orient l' l c = 0
  · -- Degenerate: `x = c`, path `(l', c, a, b, r, r')`
    have hl_seg : l ∈ segment ℝ l' c :=
      mem_segment_of_orient_zero (hl'l.trans hlc)
        (by rw [orient_swap_right]; exact neg_eq_zero.mpr heq) hl'l.le hlc.le
    have hacl' : 0 < orient a c l' := by
      rcases hl_seg with ⟨s, t, hs, ht, hst, hl_eq⟩
      have ho := orient_comb a c l' c hst
      rw [hl_eq, orient_self_right, mul_zero, add_zero] at ho
      have hspos : 0 < s := by
        by_contra h0
        have hs0 : s = 0 := le_antisymm (not_lt.mp h0) hs
        rw [hs0, zero_mul] at ho; linarith
      nlinarith
    have hnc : (PolygonalPath.mk [l', c, a, b, r, r'] (List.cons_ne_nil _ _)).IsNoncrossing := by
      apply isNoncrossing_path5
      · exact ne_of_x_lt (hl'l.trans hlc)
      · exact ne_of_x_lt (hl'l.trans hla)
      · exact ne_of_x_lt (hl'l.trans hlb)
      · exact ne_of_x_lt (by linarith)
      · exact ne_of_x_lt (by linarith)
      · exact ne_of_x_lt hca
      · exact ne_of_x_lt hcb
      · exact ne_of_x_lt (hca.trans har)
      · exact ne_of_x_lt (by linarith)
      · exact ne_of_orient_ne (p := l) (q := r) (by linarith)
      · exact ne_of_x_lt har
      · exact ne_of_x_lt (har.trans hrr')
      · exact ne_of_x_lt hbr
      · exact ne_of_x_lt (hbr.trans hrr')
      · exact ne_of_x_lt hrr'
      · exact segmentsNoncrossing_of_shared_x (hl'l.trans hlc) hca
      · exact segmentsNoncrossing_of_orient_strict_one (p := a) (q := c)
          (by simp) hacl' (by simp) hacb |>.swap_left
      · exact segmentsNoncrossing_of_orient_nonneg_neg (p := a) (q := c)
          hacl'.le (by simp) hacb hacr
      · exact segmentsNoncrossing_of_x_lt (by apply max_lt <;> apply lt_min <;> linarith)
      · exact segmentsNoncrossing_of_shared_orient (by rw [orient_swap_left]; linarith)
      · exact segmentsNoncrossing_of_orient_nonneg_neg (p := a) (q := c)
          (by simp) (by simp) hacb hacr
      · exact segmentsNoncrossing_of_x_lt (by apply max_lt <;> apply lt_min <;> linarith)
      · exact segmentsNoncrossing_of_shared_orient (by
          -- `orient a b r < 0` since `a` below `lr`, `b` above `lr`!
          have habr : orient a b r < 0 := by
            have h1 : orient l r b > 0 := hlrb
            have h2 : orient l r a < 0 := hlra
            have hpos : 0 < orient a r b := by
              have h_ar_l : lineY a r (l 0) < l 1 := by
                have h : orient l r a = (r 0 - l 0) * (r 0 - a 0) * (slope l r - slope a r) := by
                  have d1 : r 0 - l 0 ≠ 0 := by linarith
                  have d2 : r 0 - a 0 ≠ 0 := by linarith
                  simp only [orient_eq, slope_eq]; field_simp [d1, d2]; ring
                have hsl : slope l r < slope a r := by
                  nlinarith [mul_pos (sub_pos.mpr hlr) (sub_pos.mpr har)]
                have := lineY_sub_lineY l r a r (l 0) (r 0)
                rw [lineY_left, lineY_right hlr.ne, lineY_right har.ne] at this; nlinarith
              have h_ar_b : lineY a r (b 0) < lineY l r (b 0) := by
                have hlin1 := lineY_sub_lineY a r l r (l 0) (b 0)
                have hlin2 := lineY_sub_lineY a r l r (b 0) (r 0)
                rw [lineY_left] at hlin1; rw [lineY_right hlr.ne, lineY_right har.ne] at hlin2
                nlinarith
              exact (orient_pos_iff_lineY_lt har).mpr
                (h_ar_b.trans ((orient_pos_iff_lineY_lt hlr).mp hlrb))
            rw [orient_swap_right]; linarith
          exact habr.ne)
      · exact segmentsNoncrossing_of_x_lt (by apply max_lt <;> apply lt_min <;> linarith)
      · exact segmentsNoncrossing_of_shared_x hbr hrr'
    refine mkSlabStep5 hnc (hl'l.trans hlc) (hl'l.trans hla) (hl'l.trans hlb) (by linarith)
      (by linarith) (by linarith) (har.trans hrr') (hbr.trans hrr') hrr' ?_
    intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl
    · exact mem_support_mk_s _ 0 (by simp) hl_seg
    · exact mem_support_mk_v _ (by simp) (by simp)
    · exact mem_support_mk_v _ (by simp) (by simp)
    · exact mem_support_mk_v _ (by simp) (by simp)
    · exact mem_support_mk_v _ (by simp) (by simp)
    · exact mem_support_mk_v _ (by simp) (by simp)
  · -- Strict: `orient l' l c < 0`, so `x = lineInter l' l a c` has `l 0 < x 0 < c 0`
    have hlt : orient l' l c < 0 := lt_of_le_of_ne hl'lc heq
    have h1 : lineY l' l (l 0) < lineY a c (l 0) := by
      rw [lineY_right hl'l.ne]; exact hac_above_l
    have h2 : lineY a c (c 0) < lineY l' l (c 0) := by
      rw [lineY_right hca.ne']; exact (orient_neg_iff_lt_lineY hl'l).mp hlt
    have hspec := lineInter_spec_of_cross_up hl'l.ne hca.ne' hlc h1 h2
    let x := lineInter l' l a c
    have hlx : l 0 < x 0 := hspec.1
    have hxc : x 0 < c 0 := hspec.2.1
    have hxa : x 0 < a 0 := hxc.trans hca
    have hl_seg : l ∈ segment ℝ l' x :=
      mem_segment_of_orient_zero (hl'l.trans hlx)
        (by rw [orient_swap_right]; exact neg_eq_zero.mpr hspec.2.2.1) hl'l.le hlx.le
    have hc_seg : c ∈ segment ℝ x a :=
      mem_segment_of_orient_zero hxa
        (by rw [orient_cycle, orient_cycle]; exact hspec.2.2.2) hxc.le hca.le
    have hacl' : 0 < orient a c l' := by
      rcases hl_seg with ⟨s, t, hs, ht, hst, hl_eq⟩
      have ho := orient_comb a c l' x hst
      rw [hl_eq, hspec.2.2.2, mul_zero, add_zero] at ho
      have hspos : 0 < s := by
        by_contra h0
        have hs0 : s = 0 := le_antisymm (not_lt.mp h0) hs
        rw [hs0, zero_mul] at ho; linarith
      nlinarith
    have hnc : (PolygonalPath.mk [l', x, a, b, r, r'] (List.cons_ne_nil _ _)).IsNoncrossing := by
      apply isNoncrossing_path5
      · exact ne_of_x_lt (hl'l.trans hlx)
      · exact ne_of_x_lt (hl'l.trans hla)
      · exact ne_of_x_lt (hl'l.trans hlb)
      · exact ne_of_x_lt (by linarith)
      · exact ne_of_x_lt (by linarith)
      · exact ne_of_x_lt hxa
      · exact ne_of_x_lt (hxc.trans hcb)
      · exact ne_of_x_lt (hxa.trans har)
      · exact ne_of_x_lt (by linarith)
      · exact ne_of_orient_ne (p := l) (q := r) (by linarith)
      · exact ne_of_x_lt har
      · exact ne_of_x_lt (har.trans hrr')
      · exact ne_of_x_lt hbr
      · exact ne_of_x_lt (hbr.trans hrr')
      · exact ne_of_x_lt hrr'
      · exact segmentsNoncrossing_of_shared_x (hl'l.trans hlx) hxa
      · exact segmentsNoncrossing_of_orient_strict_one (p := a) (q := c)
          (by rw [hspec.2.2.2]) hacl' (by simp) hacb |>.swap_left
      · exact segmentsNoncrossing_of_orient_nonneg_neg (p := a) (q := c)
          hacl'.le (by rw [hspec.2.2.2]) hacb hacr
      · exact segmentsNoncrossing_of_x_lt (by apply max_lt <;> apply lt_min <;> linarith)
      · exact segmentsNoncrossing_of_shared_orient (fun h0 ↦
          hacb.ne (orient_zero_of_collinear hca.ne' hxa.ne hspec.2.2.2 (orient_self_mid a c) h0))
      · exact segmentsNoncrossing_of_orient_nonneg_neg (p := a) (q := c)
          (by rw [hspec.2.2.2]) (by simp) hacb hacr
      · exact segmentsNoncrossing_of_x_lt (by apply max_lt <;> apply lt_min <;> linarith)
      · exact segmentsNoncrossing_of_shared_orient (by
          have hpos : 0 < orient a r b := by
            have h_ar_l : lineY a r (l 0) < l 1 := by
              have h : orient l r a = (r 0 - l 0) * (r 0 - a 0) * (slope l r - slope a r) := by
                have d1 : r 0 - l 0 ≠ 0 := sub_ne_zero.mpr hlr.ne'
                have d2 : r 0 - a 0 ≠ 0 := sub_ne_zero.mpr har.ne'
                simp only [orient_eq, slope_eq]; field_simp [d1, d2]; ring
              have hsl : slope l r < slope a r := by
                have hmul := mul_pos (sub_pos.mpr hlr) (sub_pos.mpr har)
                nlinarith only [hlra, h, hmul]
              have hsub := lineY_sub_lineY l r a r (l 0) (r 0)
              rw [lineY_left, lineY_right hlr.ne, lineY_right har.ne] at hsub
              nlinarith only [hlr, hsl, hsub]
            have h_ar_b : lineY a r (b 0) < lineY l r (b 0) := by
              have hlin1 := lineY_sub_lineY a r l r (l 0) (b 0)
              have hlin2 := lineY_sub_lineY a r l r (b 0) (r 0)
              rw [lineY_left] at hlin1; rw [lineY_right hlr.ne, lineY_right har.ne] at hlin2
              nlinarith only [h_ar_l, hlin1, hlin2, hlb, hbr]
            exact (orient_pos_iff_lineY_lt har).mpr
              (h_ar_b.trans ((orient_pos_iff_lineY_lt hlr).mp hlrb))
          rw [orient_swap_right]; linarith only [hpos])
      · exact segmentsNoncrossing_of_x_lt (by apply max_lt <;> apply lt_min <;> linarith)
      · exact segmentsNoncrossing_of_shared_x hbr hrr'
    refine mkSlabStep5 hnc (hl'l.trans hlx) (hl'l.trans hla) (hl'l.trans hlb) (by linarith)
      (by linarith) (by linarith) (har.trans hrr') (hbr.trans hrr') hrr' ?_
    intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl
    · exact mem_support_mk_s _ 0 (by simp) hl_seg
    · exact mem_support_mk_v _ (by simp) (by simp)
    · exact mem_support_mk_v _ (by simp) (by simp)
    · exact mem_support_mk_s _ 1 (by simp) hc_seg
    · exact mem_support_mk_v _ (by simp) (by simp)
    · exact mem_support_mk_v _ (by simp) (by simp)

/-- Case 3a, subcase 1 (both branches, `main.tex:322-327`, Figure 4(a)–(b)): `c 0 < a 0` and
`c 0 < b 0`, dispatching `orient l' l c ≤ 0` vs `0 < orient l' l c` via `SlabStep.reflectY`. -/
noncomputable def stepCase3a_sub1 {l' l a b c r r' : EuclideanSpace ℝ (Fin 2)}
    (hl'l : l' 0 < l 0) (hlc : l 0 < c 0) (hca : c 0 < a 0) (hcb : c 0 < b 0)
    (har : a 0 < r 0) (hbr : b 0 < r 0) (hrr' : r 0 < r' 0)
    (hlra : orient l r a < 0) (hlrb : 0 < orient l r b)
    (hlac : 0 < orient l a c) (hlbc : orient l b c < 0) (habc : 0 < orient a b c) :
    SlabStep 5 l' r' [l, a, b, c, r, r'] := by
  by_cases hle : orient l' l c ≤ 0
  · exact stepCase3a_sub1_le hl'l hlc hca hcb har hbr hrr' hlra hlrb hlac hlbc habc hle
  · have hsub := stepCase3a_sub1_le
      (l' := reflectYEquiv l') (l := reflectYEquiv l) (a := reflectYEquiv b)
      (b := reflectYEquiv a) (c := reflectYEquiv c) (r := reflectYEquiv r) (r' := reflectYEquiv r')
      (by simp only [reflectYEquiv_apply_zero]; linarith)
        (by simp only [reflectYEquiv_apply_zero]; linarith)
          (by simp only [reflectYEquiv_apply_zero]; linarith)
            (by simp only [reflectYEquiv_apply_zero]; linarith)
      (by simp only [reflectYEquiv_apply_zero]; linarith)
        (by simp only [reflectYEquiv_apply_zero]; linarith)
          (by simp only [reflectYEquiv_apply_zero]; linarith)
      (by rw [orient_reflectY]; linarith) (by rw [orient_reflectY]; linarith)
      (by rw [orient_reflectY]; linarith) (by rw [orient_reflectY]; linarith)
      (by rw [orient_reflectY, orient_swap_left]; linarith)
      (by rw [orient_reflectY]; linarith)
    refine SlabStep.reflectY { hsub with covers := fun p hp ↦ ?_ }
    simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hp
    apply hsub.covers
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl <;> simp

/-- Case 3a, subcase 2 (`main.tex:328`, Figure 4(c)): `a` below `ℓ(l, r)`, `b` above `ℓ(l, r)`,
`c ∈ int(△(l, a, b))`, and `b 0 < c 0 < a 0`. Path: `(l', l, b, u, r, r')` (strictly
`x`-monotone) where `u = lineInter b c a r`. -/
noncomputable def stepCase3a_sub2 {l' l a b c r r' : EuclideanSpace ℝ (Fin 2)}
    (hl'l : l' 0 < l 0) (hlb : l 0 < b 0) (hbc : b 0 < c 0) (hca : c 0 < a 0)
    (har : a 0 < r 0) (hrr' : r 0 < r' 0)
    (hlra : orient l r a < 0) (hlrb : 0 < orient l r b)
    (hlac : 0 < orient l a c) (habc : 0 < orient a b c) :
    SlabStep 5 l' r' [l, a, b, c, r, r'] := by
  have hla : l 0 < a 0 := hlb.trans (hbc.trans hca)
  have hlr : l 0 < r 0 := hla.trans har
  have h_ar_l : lineY a r (l 0) < l 1 := by
    have h : orient l r a = (r 0 - l 0) * (r 0 - a 0) * (slope l r - slope a r) := by
      have d1 : r 0 - l 0 ≠ 0 := by linarith
      have d2 : r 0 - a 0 ≠ 0 := by linarith
      simp only [orient_eq, slope_eq]; field_simp [d1, d2]; ring
    have hsl : slope l r < slope a r := by nlinarith [mul_pos (sub_pos.mpr hlr) (sub_pos.mpr har)]
    have := lineY_sub_lineY l r a r (l 0) (r 0)
    rw [lineY_left, lineY_right hlr.ne, lineY_right har.ne] at this; nlinarith
  have h1 : lineY a r (c 0) < lineY b c (c 0) := by
    rw [lineY_right hbc.ne]
    -- `c` is strictly above `ℓ(l, a)`, and for `x ∈ (l 0, a 0)`, `lineY a r x < lineY l a x`
    have hsl : slope l a < slope a r := by
      have h1' : slope l a < slope l r := (orient_neg_iff_slope_gt_right hlr hla).mp hlra
      have h : orient l r a = (r 0 - l 0) * (r 0 - a 0) * (slope l r - slope a r) := by
        have d1 : r 0 - l 0 ≠ 0 := by linarith
        have d2 : r 0 - a 0 ≠ 0 := by linarith
        simp only [orient_eq, slope_eq]; field_simp [d1, d2]; ring
      have h2' : slope l r < slope a r := by
        nlinarith [mul_pos (sub_pos.mpr hlr) (sub_pos.mpr har)]
      exact h1'.trans h2'
    have h_ar_la : lineY a r (c 0) < lineY l a (c 0) := by
      have := lineY_sub_lineY l a a r (c 0) (a 0)
      rw [lineY_right hla.ne, lineY_left] at this; nlinarith
    exact h_ar_la.trans ((orient_pos_iff_lineY_lt hla).mp hlac)
  have h2 : lineY b c (a 0) < lineY a r (a 0) := by
    rw [lineY_left]
    exact (orient_pos_iff_lineY_lt hbc).mp (by rw [orient_cycle]; exact habc)
  have hspec := lineInter_spec_of_cross_down hbc.ne har.ne hca h1 h2
  let u := lineInter b c a r
  have hcu : c 0 < u 0 := hspec.1
  have hua : u 0 < a 0 := hspec.2.1
  have hc_seg : c ∈ segment ℝ b u :=
    mem_segment_of_orient_zero (hbc.trans hcu)
      (by rw [orient_swap_right]; exact neg_eq_zero.mpr hspec.2.2.1) hbc.le hcu.le
  have ha_seg : a ∈ segment ℝ u r :=
    mem_segment_of_orient_zero (hua.trans har)
      (by rw [orient_swap_outer, hspec.2.2.2, neg_zero]) hua.le har.le
  refine xMonoSlabStep5 hl'l hlb (hbc.trans hcu) (hua.trans har) hrr' ?_
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl
  · exact mem_support_mk_v _ (by simp) (by simp)
  · exact mem_support_mk_s _ 3 (by simp) ha_seg
  · exact mem_support_mk_v _ (by simp) (by simp)
  · exact mem_support_mk_s _ 2 (by simp) hc_seg
  · exact mem_support_mk_v _ (by simp) (by simp)
  · exact mem_support_mk_v _ (by simp) (by simp)

/-! ### Case 3b: Convex Quadrilateral with `a, b` on the Same Side of `lr` -/

/-- Case 3b, subcase 1 (`main.tex:351`, Figure 5(a)): `l'` strictly above `ℓ(l, c)`
(`0 < orient l c l'`). Path: `(l', c, l, x, r, r')` where `x = lineInter l a b r`. -/
noncomputable def stepCase3b_aboveL {l' l a b c r r' : EuclideanSpace ℝ (Fin 2)}
    (hl'l : l' 0 < l 0) (hla : l 0 < a 0) (hab : a 0 < b 0) (hbr : b 0 < r 0)
    (hlc : l 0 < c 0) (hcr : c 0 < r 0) (hrr' : r 0 < r' 0)
    (hlra : orient l r a < 0) (hlrb : orient l r b < 0) (hlrc : orient l r c ≤ 0)
    (hlab : 0 < orient l a b) (habr : 0 < orient a b r)
    (hlac : 0 < orient l a c) (hbrc : 0 < orient b r c)
    (hlcl' : 0 < orient l c l') :
    SlabStep 5 l' r' [l, a, b, c, r, r'] := by
  have hlr : l 0 < r 0 := hlc.trans hcr
  have hx := lowerHullInter_spec hla hab hbr hlab habr
  let x := lineInter l a b r
  have hax : a 0 < x 0 := hx.1
  have hxb : x 0 < b 0 := hx.2.1
  have hlx : l 0 < x 0 := hla.trans hax
  have hxr : x 0 < r 0 := hxb.trans hbr
  -- `x` is strictly below `ℓ(l, c)` (since `slope l a < slope l c` and `x ∈ ℓ(l, a)` with `l 0 < x
  -- 0`):
  have hlcx : orient l c x < 0 := by
    have hsl : slope l a < slope l c := (orient_pos_iff_slope_lt_right hla hlc).mp hlac
    have hx1 : x 1 = lineY l a (x 0) := (orient_zero_iff_eq_lineY hla.ne).mp hx.2.2.2.2.1
    rw [orient_neg_iff_lt_lineY hlc, hx1]; simp only [lineY_eq]; nlinarith
  -- `l`, `c`, and `l'` are ALL strictly above `ℓ(b, r) = ℓ(x, r)`:
  have hbrl : 0 < orient b r l := by
    have hpos : 0 < orient l b r := by rw [orient_swap_right]; linarith
    rw [orient_cycle]; exact hpos
  have hsl_lc_br : slope l c < slope b r := by
    have h1 : slope l c ≤ slope l r := by
      have := orient_eq_mul_slope_sub hlr.ne hlc.ne
      have hpos : 0 < (r 0 - l 0) * (c 0 - l 0) := mul_pos (sub_pos.mpr hlr) (sub_pos.mpr hlc)
      nlinarith
    have h2 : slope l r < slope b r := by
      have h : orient l r b = (r 0 - l 0) * (r 0 - b 0) * (slope l r - slope b r) := by
        have d1 : r 0 - l 0 ≠ 0 := by linarith
        have d2 : r 0 - b 0 ≠ 0 := by linarith
        simp only [orient_eq, slope_eq]; field_simp [d1, d2]; ring
      nlinarith [mul_pos (sub_pos.mpr hlr) (sub_pos.mpr hbr)]
    exact lt_of_le_of_lt h1 h2
  have hbrl' : 0 < orient b r l' := by
    have hl'y : lineY l c (l' 0) < l' 1 := (orient_pos_iff_lineY_lt hlc).mp hlcl'
    have hly : lineY b r (l 0) < l 1 := (orient_pos_iff_lineY_lt hbr).mp hbrl
    have hcmp : lineY b r (l' 0) < lineY l c (l' 0) := by
      have := lineY_sub_lineY b r l c (l' 0) (l 0)
      rw [lineY_left] at this; nlinarith
    exact (orient_pos_iff_lineY_lt hbr).mpr (hcmp.trans hl'y)
  have hnc : (PolygonalPath.mk [l', c, l, x, r, r'] (List.cons_ne_nil _ _)).IsNoncrossing := by
    apply isNoncrossing_path5
    · exact ne_of_x_lt (hl'l.trans hlc)
    · exact ne_of_x_lt hl'l
    · exact ne_of_x_lt (hl'l.trans hlx)
    · exact ne_of_x_lt (hl'l.trans hlr)
    · exact ne_of_x_lt (by linarith)
    · exact ne_of_x_lt hlc |>.symm
    · exact ne_of_orient_ne (p := l) (q := c) (by simp [hlcx.ne'])
    · exact ne_of_x_lt hcr
    · exact ne_of_x_lt (hcr.trans hrr')
    · exact ne_of_x_lt hlx
    · exact ne_of_x_lt hlr
    · exact ne_of_x_lt (hlr.trans hrr')
    · exact ne_of_x_lt hxr
    · exact ne_of_x_lt (hxr.trans hrr')
    · exact ne_of_x_lt hrr'
    · exact segmentsNoncrossing_of_shared_orient (by rw [orient_swap_outer]; linarith)
    · exact segmentsNoncrossing_of_orient_strict_one (p := l) (q := c)
        (by simp) hlcl' (by simp) hlcx |>.swap_left
    · exact segmentsNoncrossing_of_orient_pos_nonpos (p := b) (q := r)
        hbrl' hbrc (by rw [hx.2.2.2.2.2.1]) (by simp)
    · exact segmentsNoncrossing_of_x_lt (by apply max_lt <;> apply lt_min <;> linarith)
    · exact segmentsNoncrossing_of_shared_orient (by rw [orient_swap_left]; linarith)
    · exact segmentsNoncrossing_of_orient_pos_nonpos (p := b) (q := r)
        hbrc hbrl (by rw [hx.2.2.2.2.2.1]) (by simp)
    · exact segmentsNoncrossing_of_x_lt (by apply max_lt <;> apply lt_min <;> linarith)
    · exact segmentsNoncrossing_of_shared_x hlx hxr
    · exact segmentsNoncrossing_of_x_lt (by apply max_lt <;> apply lt_min <;> linarith)
    · exact segmentsNoncrossing_of_shared_x hxr hrr'
  refine mkSlabStep5 hnc (hl'l.trans hlc) hl'l (hl'l.trans hlx) (hl'l.trans hlr) (by linarith)
    (hcr.trans hrr') (hlr.trans hrr') (hxr.trans hrr') hrr' ?_
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl
  · exact mem_support_mk_v _ (by simp) (by simp)
  · exact mem_support_mk_s _ 2 (by simp) hx.2.2.1
  · exact mem_support_mk_s _ 3 (by simp) hx.2.2.2.1
  · exact mem_support_mk_v _ (by simp) (by simp)
  · exact mem_support_mk_v _ (by simp) (by simp)
  · exact mem_support_mk_v _ (by simp) (by simp)

/-- Case 3b, degenerate `orient l c l' = 0`: path `(l', c, a, b, r, r')` covers `l ∈ l' c`. -/
noncomputable def stepCase3b_onL {l' l a b c r r' : EuclideanSpace ℝ (Fin 2)}
    (hl'l : l' 0 < l 0) (hla : l 0 < a 0) (hab : a 0 < b 0) (hbr : b 0 < r 0)
    (hlc : l 0 < c 0) (hcr : c 0 < r 0) (hrr' : r 0 < r' 0)
    (hlra : orient l r a < 0) (hlrb : orient l r b < 0) (hlrc : orient l r c ≤ 0)
    (hlab : 0 < orient l a b) (habr : 0 < orient a b r)
    (hlac : 0 < orient l a c) (habc : 0 < orient a b c) (hbrc : 0 < orient b r c)
    (hlcl' : orient l c l' = 0) :
    SlabStep 5 l' r' [l, a, b, c, r, r'] := by
  have hlr : l 0 < r 0 := hlc.trans hcr
  have hl_seg : l ∈ segment ℝ l' c :=
    mem_segment_of_orient_zero (hl'l.trans hlc)
      (by rw [orient_swap_outer, hlcl', neg_zero]) hl'l.le hlc.le
  have habl : 0 < orient a b l := by rw [orient_cycle]; exact hlab
  have hbrl : 0 < orient b r l := by rw [orient_cycle, orient_swap_right]; linarith
  have hbra : 0 < orient b r a := by rw [orient_cycle]; exact habr
  have hlca : orient l c a < 0 := by rw [orient_swap_right]; linarith
  have hnc : (PolygonalPath.mk [l', c, a, b, r, r'] (List.cons_ne_nil _ _)).IsNoncrossing := by
    apply isNoncrossing_path5
    · exact ne_of_x_lt (hl'l.trans hlc)
    · exact ne_of_x_lt (hl'l.trans hla)
    · exact ne_of_x_lt (hl'l.trans (hla.trans hab))
    · exact ne_of_x_lt (hl'l.trans hlr)
    · exact ne_of_x_lt (by linarith)
    · exact ne_of_orient_ne (p := a) (q := b) (by simp [habc.ne'])
    · exact ne_of_orient_ne (p := a) (q := b) (by simp [habc.ne'])
    · exact ne_of_x_lt hcr
    · exact ne_of_x_lt (hcr.trans hrr')
    · exact ne_of_x_lt hab
    · exact ne_of_x_lt (hab.trans hbr)
    · exact ne_of_x_lt (by linarith)
    · exact ne_of_x_lt hbr
    · exact ne_of_x_lt (hbr.trans hrr')
    · exact ne_of_x_lt hrr'
    · exact segmentsNoncrossing_of_shared_orient (fun h0 ↦
        hlca.ne (orient_zero_of_collinear hlc.ne (hl'l.trans hlc).ne hlcl'
          (orient_self_right l c) h0))
    · exact segmentsNoncrossing_split hl_seg
        (segments_disjoint_of_x_lt (by apply max_lt <;> apply lt_min <;> linarith))
        (segments_disjoint_of_orient_pos_nonpos (p := a) (q := b) habl habc (by simp) (by simp))
    · exact segmentsNoncrossing_split hl_seg
        (segments_disjoint_of_x_lt (by apply max_lt <;> apply lt_min <;> linarith))
        (segments_disjoint_of_orient_pos_nonpos (p := b) (q := r) hbrl hbrc (by simp) (by simp))
    · exact segmentsNoncrossing_of_x_lt (by apply max_lt <;> apply lt_min <;> linarith)
    · exact segmentsNoncrossing_of_shared_orient (by rw [orient_cycle, orient_cycle]; linarith)
    · exact segmentsNoncrossing_of_orient_pos_nonpos (p := b) (q := r)
        hbrc hbra (by simp) (by simp)
    · exact segmentsNoncrossing_of_x_lt (by apply max_lt <;> apply lt_min <;> linarith)
    · exact segmentsNoncrossing_of_shared_x hab hbr
    · exact segmentsNoncrossing_of_x_lt (by apply max_lt <;> apply lt_min <;> linarith)
    · exact segmentsNoncrossing_of_shared_x hbr hrr'
  refine mkSlabStep5 hnc (hl'l.trans hlc) (hl'l.trans hla) (hl'l.trans (hla.trans hab))
    (hl'l.trans hlr) (by linarith) (hcr.trans hrr') (by linarith) (hbr.trans hrr') hrr' ?_
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl
  · exact mem_support_mk_s _ 0 (by simp) hl_seg
  · exact mem_support_mk_v _ (by simp) (by simp)
  · exact mem_support_mk_v _ (by simp) (by simp)
  · exact mem_support_mk_v _ (by simp) (by simp)
  · exact mem_support_mk_v _ (by simp) (by simp)
  · exact mem_support_mk_v _ (by simp) (by simp)

/-- Case 3b, subcase 3 (`main.tex:380`, Figure 5(b)): `l'` strictly below `ℓ(l, c)`, `c` strictly
below `ℓ(l, b)` (`orient l b c < 0`). Path: `(l', a, l, u, r, r')` where `u = lineInter l c b r`
(or `(l', a, c, b, r, r')` if `orient l' l a = 0`). -/
noncomputable def stepCase3b_sub3 {l' l a b c r r' : EuclideanSpace ℝ (Fin 2)}
    (hl'l : l' 0 < l 0) (hla : l 0 < a 0) (hab : a 0 < b 0) (hbr : b 0 < r 0)
    (hlc : l 0 < c 0) (hcr : c 0 < r 0) (hrr' : r 0 < r' 0)
    (hlra : orient l r a < 0) (hlrb : orient l r b < 0)
    (hlab : 0 < orient l a b) (habr : 0 < orient a b r)
    (hlac : 0 < orient l a c) (habc : 0 < orient a b c) (hbrc : 0 < orient b r c)
    (hlcl' : orient l c l' < 0) (hlbc : orient l b c < 0) :
    SlabStep 5 l' r' [l, a, b, c, r, r'] := by
  have hlr : l 0 < r 0 := hlc.trans hcr
  have hlb : l 0 < b 0 := hla.trans hab
  have hcb : c 0 < b 0 := by
    have hsl : slope l b < slope b r := (orient_pos_iff_slope_lt_mid hlb hbr).mp
      (by rw [orient_swap_right]; linarith)
    have h1 : lineY b r (c 0) < c 1 := (orient_pos_iff_lineY_lt hbr).mp hbrc
    have h2 : c 1 < lineY l b (c 0) := (orient_neg_iff_lt_lineY hlb).mp hlbc
    have := lineY_sub_lineY l b b r (c 0) (b 0)
    rw [lineY_right hlb.ne, lineY_left] at this; nlinarith
  by_cases hcol : orient l' l a = 0
  · -- Degenerate: `l ∈ segment ℝ l' a`, path `(l', a, c, b, r, r')`
    have hl_seg : l ∈ segment ℝ l' a :=
      mem_segment_of_orient_zero (hl'l.trans hla)
        (by rw [orient_swap_right]; exact neg_eq_zero.mpr hcol) hl'l.le hla.le
    have hl'a_col : orient l a l' = 0 := by rw [orient_cycle]; exact hcol
    have hlar : 0 < orient l a r := by rw [orient_swap_right]; linarith
    have hbra : 0 < orient b r a := by rw [orient_cycle]; exact habr
    have hnc : (PolygonalPath.mk [l', a, c, b, r, r'] (List.cons_ne_nil _ _)).IsNoncrossing := by
      apply isNoncrossing_path5
      · exact ne_of_x_lt (hl'l.trans hla)
      · exact ne_of_x_lt (hl'l.trans hlc)
      · exact ne_of_x_lt (hl'l.trans hlb)
      · exact ne_of_x_lt (hl'l.trans hlr)
      · exact ne_of_x_lt (by linarith)
      · exact ne_of_orient_ne (p := l) (q := a) (by simp [hlac.ne])
      · exact ne_of_x_lt hab
      · exact ne_of_x_lt (hab.trans hbr)
      · exact ne_of_x_lt (by linarith)
      · exact ne_of_x_lt hcb
      · exact ne_of_x_lt hcr
      · exact ne_of_x_lt (hcr.trans hrr')
      · exact ne_of_x_lt hbr
      · exact ne_of_x_lt (hbr.trans hrr')
      · exact ne_of_x_lt hrr'
      · exact segmentsNoncrossing_of_shared_orient (fun h0 ↦
          hlac.ne' (orient_zero_of_collinear hla.ne (hl'l.trans hla).ne hl'a_col
            (orient_self_right l a) h0))
      · exact (segmentsNoncrossing_of_orient_pos_nonpos (p := l) (q := a)
          hlac hlab (by rw [hl'a_col]) (by simp)).symm
      · exact (segmentsNoncrossing_of_orient_pos_nonpos (p := l) (q := a)
          hlab hlar (by rw [hl'a_col]) (by simp)).symm
      · exact segmentsNoncrossing_of_x_lt (by apply max_lt <;> apply lt_min <;> linarith)
      · exact segmentsNoncrossing_of_shared_orient (by rw [orient_swap_right]; linarith)
      · exact segmentsNoncrossing_of_orient_pos_nonpos (p := b) (q := r)
          hbra hbrc (by simp) (by simp)
      · exact segmentsNoncrossing_of_x_lt (by apply max_lt <;> apply lt_min <;> linarith)
      · exact segmentsNoncrossing_of_shared_x hcb hbr
      · exact segmentsNoncrossing_of_x_lt (by apply max_lt <;> apply lt_min <;> linarith)
      · exact segmentsNoncrossing_of_shared_x hbr hrr'
    refine mkSlabStep5 hnc (hl'l.trans hla) (hl'l.trans hlc) (hl'l.trans hlb) (hl'l.trans hlr)
      (by linarith) (by linarith) (hcr.trans hrr') (hbr.trans hrr') hrr' ?_
    intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl
    · exact mem_support_mk_s _ 0 (by simp) hl_seg
    · exact mem_support_mk_v _ (by simp) (by simp)
    · exact mem_support_mk_v _ (by simp) (by simp)
    · exact mem_support_mk_v _ (by simp) (by simp)
    · exact mem_support_mk_v _ (by simp) (by simp)
    · exact mem_support_mk_v _ (by simp) (by simp)
  · -- Non-degenerate: `u = lineInter l c b r` has `a 0 < u 0 < b 0` and `c 0 < u 0 < b 0`
    have h1a : lineY b r (a 0) < lineY l c (a 0) := by
      have ha_above_br : lineY b r (a 0) < a 1 :=
        (orient_pos_iff_lineY_lt hbr).mp (by rw [orient_cycle]; exact habr)
      have ha_below_lc : a 1 < lineY l c (a 0) :=
        (orient_neg_iff_lt_lineY hlc).mp (by rw [orient_swap_right]; linarith)
      exact ha_above_br.trans ha_below_lc
    have h2b : lineY l c (b 0) < lineY b r (b 0) := by
      rw [lineY_left]
      have hsl : slope l c < slope l b := (orient_neg_iff_slope_gt_right hlb hlc).mp hlbc
      have := lineY_sub_lineY l c l b (l 0) (b 0)
      rw [lineY_left, lineY_left, lineY_right hlb.ne] at this; nlinarith
    have hspecA := lineInter_spec_of_cross_down hlc.ne hbr.ne hab h1a h2b
    have h1c : lineY b r (c 0) < lineY l c (c 0) := by
      rw [lineY_right hlc.ne]; exact (orient_pos_iff_lineY_lt hbr).mp hbrc
    have hspecC := lineInter_spec_of_cross_down hlc.ne hbr.ne hcb h1c h2b
    let u := lineInter l c b r
    have hau : a 0 < u 0 := hspecA.1
    have hcu : c 0 < u 0 := hspecC.1
    have hub : u 0 < b 0 := hspecA.2.1
    have hlu : l 0 < u 0 := hla.trans hau
    have hur : u 0 < r 0 := hub.trans hbr
    have hc_seg : c ∈ segment ℝ l u :=
      mem_segment_of_orient_zero hlu
        (by rw [orient_swap_right]; exact neg_eq_zero.mpr hspecA.2.2.1) hlc.le hcu.le
    have hb_seg : b ∈ segment ℝ u r :=
      mem_segment_of_orient_zero hur
        (by
          have hu1 : u 1 = lineY b r (u 0) := (orient_zero_iff_eq_lineY hbr.ne).mp hspecA.2.2.2
          have d1 : r 0 - b 0 ≠ 0 := by linarith
          simp only [orient_eq, lineY_eq, slope_eq] at hu1 ⊢
          field_simp [d1] at hu1 ⊢; nlinarith) hub.le hbr.le
    have hlca : orient l c a < 0 := by rw [orient_swap_right]; linarith
    have hnc : (PolygonalPath.mk [l', a, l, u, r, r'] (List.cons_ne_nil _ _)).IsNoncrossing := by
      apply isNoncrossing_path5
      · exact ne_of_x_lt (hl'l.trans hla)
      · exact ne_of_x_lt hl'l
      · exact ne_of_x_lt (hl'l.trans hlu)
      · exact ne_of_x_lt (hl'l.trans hlr)
      · exact ne_of_x_lt (by linarith)
      · exact ne_of_x_lt hla |>.symm
      · exact ne_of_x_lt hau
      · exact ne_of_x_lt (hab.trans hbr)
      · exact ne_of_x_lt (by linarith)
      · exact ne_of_x_lt hlu
      · exact ne_of_x_lt hlr
      · exact ne_of_x_lt (hlr.trans hrr')
      · exact ne_of_x_lt hur
      · exact ne_of_x_lt (hur.trans hrr')
      · exact ne_of_x_lt hrr'
      · exact segmentsNoncrossing_of_shared_orient
          (by rw [orient_swap_right]; exact neg_ne_zero.mpr hcol)
      · exact (segmentsNoncrossing_of_orient_nonneg_neg (p := l) (q := c)
          (by simp) (by rw [hspecA.2.2.1]) hlcl' hlca).symm
      · exact segmentsNoncrossing_of_x_lt (by apply max_lt <;> apply lt_min <;> linarith)
      · exact segmentsNoncrossing_of_x_lt (by apply max_lt <;> apply lt_min <;> linarith)
      · exact segmentsNoncrossing_of_shared_orient (fun h0 ↦
          hlca.ne (orient_zero_of_collinear hlc.ne hlu.ne (orient_self_mid l c) hspecA.2.2.1
            (by rw [orient_cycle]; exact h0)))
      · exact segmentsNoncrossing_of_x_lt (by apply max_lt <;> apply lt_min <;> linarith)
      · exact segmentsNoncrossing_of_x_lt (by apply max_lt <;> apply lt_min <;> linarith)
      · exact segmentsNoncrossing_of_shared_x hlu hur
      · exact segmentsNoncrossing_of_x_lt (by apply max_lt <;> apply lt_min <;> linarith)
      · exact segmentsNoncrossing_of_shared_x hur hrr'
    refine mkSlabStep5 hnc (hl'l.trans hla) hl'l (hl'l.trans hlu) (hl'l.trans hlr) (by linarith)
      (by linarith) (hlr.trans hrr') (hur.trans hrr') hrr' ?_
    intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl
    · exact mem_support_mk_v _ (by simp) (by simp)
    · exact mem_support_mk_v _ (by simp) (by simp)
    · exact mem_support_mk_s _ 3 (by simp) hb_seg
    · exact mem_support_mk_s _ 2 (by simp) hc_seg
    · exact mem_support_mk_v _ (by simp) (by simp)
    · exact mem_support_mk_v _ (by simp) (by simp)

/-- Case 3b, subcase 4a (`main.tex:387-388`, Figure 5(c)): `b 0 < c 0`, `0 ≤ orient l b c`,
`orient c r r' < 0`. Ray `b → c` meets ray `r' → r` at `z = lineInter b c r r'` with
`c 0 < z 0 < r 0`. Path: `(l', l, a, b, z, r')`. -/
noncomputable def stepCase3b_sub4_right {l' l a b c r r' : EuclideanSpace ℝ (Fin 2)}
    (hl'l : l' 0 < l 0) (hla : l 0 < a 0) (hab : a 0 < b 0) (hbc : b 0 < c 0)
    (hcr : c 0 < r 0) (hrr' : r 0 < r' 0)
    (hlrb : orient l r b < 0) (hlab : 0 < orient l a b) (hbrc : 0 < orient b r c)
    (hlbc : 0 ≤ orient l b c) (hcrr' : orient c r r' < 0) :
    SlabStep 5 l' r' [l, a, b, c, r, r'] := by
  have hbr : b 0 < r 0 := hbc.trans hcr
  have hlb : l 0 < b 0 := hla.trans hab
  -- At `c 0`: `lineY b c (c 0) = c 1 < lineY r r' (c 0)` (since `r'` below `ℓ(c, r)` ↔ `c` below
  -- `ℓ(r, r')`)
  have h1 : lineY b c (c 0) < lineY r r' (c 0) := by
    rw [lineY_right hbc.ne]
    have hneg : orient r r' c < 0 := by
      have : orient r r' c = orient c r r' := orient_cycle c r r'
      linarith
    exact (orient_neg_iff_lt_lineY hrr').mp hneg
  -- At `r 0`: `lineY r r' (r 0) = r 1 < lineY b c (r 0)` (since `0 < orient b r c` ↔ `r` below
  -- `ℓ(b, c)`)
  have h2 : lineY r r' (r 0) < lineY b c (r 0) := by
    rw [lineY_left]
    have hneg : orient b c r < 0 := by rw [orient_swap_right]; linarith
    exact (orient_neg_iff_lt_lineY hbc).mp hneg
  have hspec := lineInter_spec_of_cross_up hbc.ne hrr'.ne hcr h1 h2
  let z := lineInter b c r r'
  have hcz : c 0 < z 0 := hspec.1
  have hzr : z 0 < r 0 := hspec.2.1
  have hbz : b 0 < z 0 := hbc.trans hcz
  have hc_seg : c ∈ segment ℝ b z :=
    mem_segment_of_orient_zero hbz
      (by rw [orient_swap_right]; exact neg_eq_zero.mpr hspec.2.2.1) hbc.le hcz.le
  have hr_seg : r ∈ segment ℝ z r' :=
    mem_segment_of_orient_zero (hzr.trans hrr')
      (by
        have hz1 : z 1 = lineY r r' (z 0) := (orient_zero_iff_eq_lineY hrr'.ne).mp hspec.2.2.2
        have d1 : r' 0 - r 0 ≠ 0 := by linarith
        simp only [orient_eq, lineY_eq, slope_eq] at hz1 ⊢
        field_simp [d1] at hz1 ⊢; nlinarith) hzr.le hrr'.le
  -- `a` is strictly below `ℓ(l, b)`, while `r` and `z` are strictly above `ℓ(l, b)`!
  have hlba : orient l b a < 0 := by rw [orient_swap_right]; linarith
  have hlbr : 0 < orient l b r := by rw [orient_swap_right]; linarith
  have hlbz : 0 < orient l b z := by
    -- `z` is strictly above `ℓ(b, r)` (since `c` is above `ℓ(b, r)` and `z ∈ overrightarrow{bc}`
    -- past `c`),
    -- and for `x > b 0`, `lineY l b x < lineY b r x` (since `0 < orient l b r`)!
    have hsl_lb_br : slope l b < slope b r := (orient_pos_iff_slope_lt_mid hlb hbr).mp hlbr
    have hsl_br_bc : slope b r < slope b c := (orient_pos_iff_slope_lt_right hbr hbc).mp hbrc
    have hz1 : z 1 = lineY b c (z 0) := (orient_zero_iff_eq_lineY hbc.ne).mp hspec.2.2.1
    rw [orient_pos_iff_lineY_lt hlb, hz1]
    have hdiff := lineY_sub_lineY l b b c (b 0) (z 0)
    rw [lineY_right hlb.ne, lineY_left] at hdiff
    nlinarith [hsl_lb_br.trans hsl_br_bc]
  have hnc : (PolygonalPath.mk [l', l, a, b, z, r'] (List.cons_ne_nil _ _)).IsNoncrossing := by
    apply isNoncrossing_path5
    · exact ne_of_x_lt hl'l
    · exact ne_of_x_lt (hl'l.trans hla)
    · exact ne_of_x_lt (hl'l.trans hlb)
    · exact ne_of_x_lt (hl'l.trans (hlb.trans hbz))
    · exact ne_of_x_lt (by linarith)
    · exact ne_of_x_lt hla
    · exact ne_of_x_lt hlb
    · exact ne_of_x_lt (hlb.trans hbz)
    · exact ne_of_x_lt (by linarith)
    · exact ne_of_x_lt hab
    · exact ne_of_x_lt (hab.trans hbz)
    · exact ne_of_x_lt (by linarith)
    · exact ne_of_x_lt hbz
    · exact ne_of_x_lt (by linarith)
    · exact ne_of_x_lt (hzr.trans hrr')
    · exact segmentsNoncrossing_of_shared_x hl'l hla
    · exact segmentsNoncrossing_of_x_lt (by apply max_lt <;> apply lt_min <;> linarith)
    · exact segmentsNoncrossing_of_x_lt (by apply max_lt <;> apply lt_min <;> linarith)
    · exact segmentsNoncrossing_of_x_lt (by apply max_lt <;> apply lt_min <;> linarith)
    · exact segmentsNoncrossing_of_shared_x hla hab
    · exact segmentsNoncrossing_of_x_lt (by apply max_lt <;> apply lt_min <;> linarith)
    · exact segmentsNoncrossing_of_x_lt (by apply max_lt <;> apply lt_min <;> linarith)
    · exact segmentsNoncrossing_of_shared_x hab hbz
    · exact segmentsNoncrossing_of_x_lt (by apply max_lt <;> apply lt_min <;> linarith)
    · exact segmentsNoncrossing_of_shared_x hbz (hzr.trans hrr')
  refine mkSlabStep5 hnc hl'l (hl'l.trans hla) (hl'l.trans hlb) (hl'l.trans (hlb.trans hbz))
    (by linarith) (by linarith) (by linarith) (hbr.trans hrr') (hzr.trans hrr') ?_
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl
  · exact mem_support_mk_v _ (by simp) (by simp)
  · exact mem_support_mk_v _ (by simp) (by simp)
  · exact mem_support_mk_v _ (by simp) (by simp)
  · exact mem_support_mk_s _ 3 (by simp) hc_seg
  · exact mem_support_mk_s _ 4 (by simp) hr_seg
  · exact mem_support_mk_v _ (by simp) (by simp)

/-- Case 3b, subcase 4b(i) (`main.tex:392`, Figure 5(d)): `c 0 < b 0`, `0 ≤ orient l b c`,
`orient c r r' < 0`, and `orient r r' r'' ≤ 0`. Returns 6 segments covering 7 points ending at
`r''`. Path: `(l', l, a, c, b, v, r'')` where `v = lineInter b r r' r''` (or `v = r` when `= 0`). -/
noncomputable def stepCase3b_sub4_d {l' l a b c r r' r'' : EuclideanSpace ℝ (Fin 2)}
    (hl'l : l' 0 < l 0) (hla : l 0 < a 0) (hab : a 0 < b 0) (hbr : b 0 < r 0)
    (hlc : l 0 < c 0) (hcb : c 0 < b 0) (hrr' : r 0 < r' 0) (hr'r'' : r' 0 < r'' 0)
    (hlab : 0 < orient l a b) (habc : 0 < orient a b c) (hbrc : 0 < orient b r c)
    (hlbc : 0 ≤ orient l b c) (hcrr' : orient c r r' < 0) (hrr'r'' : orient r r' r'' ≤ 0) :
    SlabStep 6 l' r'' [l, a, b, c, r, r', r''] := by
  have hcr : c 0 < r 0 := hcb.trans hbr
  have hlb : l 0 < b 0 := hla.trans hab
  have hlba : orient l b a < 0 := by rw [orient_swap_right]; linarith
  -- Common non-crossing check for prefix `(l', l, a, c, b)` vs any `x ≥ b 0` suffix!
  -- Helper: `la` vs `cb` is non-crossing (even if `orient l b c = 0`, since `l 0 < c 0 < b 0` and
  -- `a` is strictly below `ℓ(l, b)`!):
  have h_la_cb : SegmentsNoncrossing l a c b := by
    apply segmentsNoncrossing_of_disjoint
    rw [Set.disjoint_left]
    intro z hz1 hz2
    rcases hz1 with ⟨s₁, t₁, hs₁, ht₁, hst₁, rfl⟩
    rcases hz2 with ⟨s₂, t₂, hs₂, ht₂, hst₂, hz_eq⟩
    have ho1 := orient_comb l b l a hst₁
    rw [orient_self_mid, mul_zero, zero_add] at ho1
    have ho2 : orient l b (s₁ • l + t₁ • a) = s₂ * orient l b c + t₂ * orient l b b := by
      rw [← hz_eq, orient_comb l b c b hst₂]
    rw [orient_self_right, mul_zero, add_zero] at ho2
    have ht1 : t₁ = 0 := by nlinarith
    have hs1 : s₁ = 1 := by linarith
    rw [hs1, ht1, one_smul, zero_smul, add_zero] at hz_eq
    have hbd := (linearFunctional_mem_segment_bounds PolygonalPath.xCoordLin
      (show l ∈ segment ℝ c b from ⟨s₂, t₂, hs₂, ht₂, hst₂, hz_eq⟩)).1
    simp only [PolygonalPath.xCoordLin_apply, min_eq_left hcb.le] at hbd
    linarith
  have h_ac_cb : SegmentsNoncrossing a c c b :=
    segmentsNoncrossing_of_shared_orient (by rw [orient_swap_right]; linarith)
  have h_la_ac : SegmentsNoncrossing l a a c :=
    segmentsNoncrossing_of_shared_orient (by
      -- `0 < orient l a c`? We didn't pass `hlac` yet — derive from `hlba < 0`, `habc > 0`, `hlbc ≥
      -- 0`!
      have hpos : 0 < orient l a c := by
        -- `c` is on/above `ℓ(l, b)` and above `ℓ(a, b)`, `a` is below `ℓ(l, b)`!
        have hl_ab : lineY a b (l 0) < l 1 := by
          have := (orient_pos_iff_slope_lt_mid hla hab).mp hlab
          have h := lineY_sub_lineY l a a b (l 0) (a 0)
          rw [lineY_left, lineY_right hla.ne, lineY_left] at h; nlinarith
        -- Actually simpler: `orient l a c` via `lineY`:
        -- `l 0 < c 0 < b 0`: `lineY l b (c 0) ≤ c 1` and `lineY l a (c 0) < lineY l b (c 0)`
        -- because `slope l a < slope l b` (from `0 < orient l a b`)!
        have hsl : slope l a < slope l b := (orient_pos_iff_slope_lt_right hla hlb).mp hlab
        have h1 : lineY l a (c 0) < lineY l b (c 0) := by
          have := lineY_sub_lineY l a l b (l 0) (c 0)
          rw [lineY_left, lineY_left] at this; nlinarith
        have h2 : lineY l b (c 0) ≤ c 1 := by
          have := orient_eq_mul_sub_lineY hlb.ne c; nlinarith
        exact (orient_pos_iff_lineY_lt hla).mpr (lt_of_lt_of_le h1 h2)
      exact hpos.ne')
  by_cases heq : orient r r' r'' = 0
  · -- Degenerate: `r' ∈ segment ℝ r r''`, path `(l', l, a, c, b, r, r'')`
    have hr'_seg : r' ∈ segment ℝ r r'' :=
      mem_segment_of_orient_zero (hrr'.trans hr'r'')
        (by rw [orient_swap_right]; exact neg_eq_zero.mpr heq) hrr'.le hr'r''.le
    have hnc : (PolygonalPath.mk [l', l, a, c, b, r, r'']
        (List.cons_ne_nil _ _)).IsNoncrossing := by
      apply isNoncrossing_path6
      · exact ne_of_x_lt hl'l
      · exact ne_of_x_lt (hl'l.trans hla)
      · exact ne_of_x_lt (hl'l.trans hlc)
      · exact ne_of_x_lt (hl'l.trans hlb)
      · exact ne_of_x_lt (by linarith)
      · exact ne_of_x_lt (by linarith)
      · exact ne_of_x_lt hla
      · exact ne_of_x_lt hlc
      · exact ne_of_x_lt hlb
      · exact ne_of_x_lt (hlb.trans hbr)
      · exact ne_of_x_lt (by linarith)
      · exact ne_of_orient_ne (p := l) (q := b) (by linarith)
      · exact ne_of_x_lt hab
      · exact ne_of_x_lt (hab.trans hbr)
      · exact ne_of_x_lt (by linarith)
      · exact ne_of_x_lt hcb
      · exact ne_of_x_lt hcr
      · exact ne_of_x_lt (by linarith)
      · exact ne_of_x_lt hbr
      · exact ne_of_x_lt (by linarith)
      · exact ne_of_x_lt (hrr'.trans hr'r'')
      · exact segmentsNoncrossing_of_shared_x hl'l hla
      · exact segmentsNoncrossing_of_x_lt (by apply max_lt <;> apply lt_min <;> linarith)
      · exact segmentsNoncrossing_of_x_lt (by apply max_lt <;> apply lt_min <;> linarith)
      · exact segmentsNoncrossing_of_x_lt (by apply max_lt <;> apply lt_min <;> linarith)
      · exact segmentsNoncrossing_of_x_lt (by apply max_lt <;> apply lt_min <;> linarith)
      · exact h_la_ac
      · exact h_la_cb
      · exact segmentsNoncrossing_of_x_lt (by apply max_lt <;> apply lt_min <;> linarith)
      · exact segmentsNoncrossing_of_x_lt (by apply max_lt <;> apply lt_min <;> linarith)
      · exact h_ac_cb
      · exact segmentsNoncrossing_of_x_lt (by apply max_lt <;> apply lt_min <;> linarith)
      · exact segmentsNoncrossing_of_x_lt (by apply max_lt <;> apply lt_min <;> linarith)
      · exact segmentsNoncrossing_of_shared_x hcb hbr
      · exact segmentsNoncrossing_of_x_lt (by apply max_lt <;> apply lt_min <;> linarith)
      · exact segmentsNoncrossing_of_shared_x hbr (hrr'.trans hr'r'')
    refine mkSlabStep6 hnc hl'l (hl'l.trans hla) (hl'l.trans hlc) (hl'l.trans hlb) (by linarith)
      (by linarith) (by linarith) (by linarith) (by linarith) (by linarith) (hrr'.trans hr'r'') ?_
    intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact mem_support_mk_v _ (by simp) (by simp)
    · exact mem_support_mk_v _ (by simp) (by simp)
    · exact mem_support_mk_v _ (by simp) (by simp)
    · exact mem_support_mk_v _ (by simp) (by simp)
    · exact mem_support_mk_v _ (by simp) (by simp)
    · exact mem_support_mk_s _ 5 (by simp) hr'_seg
    · exact mem_support_mk_v _ (by simp) (by simp)
  · -- Strict: `orient r r' r'' < 0` → `v = lineInter b r r' r''` has `r 0 < v 0 < r' 0`
    have hlt : orient r r' r'' < 0 := lt_of_le_of_ne hrr'r'' heq
    have hsl_cr_br : slope c r < slope b r := by
      have h : orient b r c = (r 0 - b 0) * (r 0 - c 0) * (slope b r - slope c r) := by
        have d1 : r 0 - b 0 ≠ 0 := by linarith
        have d2 : r 0 - c 0 ≠ 0 := by linarith
        simp only [orient_eq, slope_eq]; field_simp [d1, d2]; ring
      nlinarith [mul_pos (sub_pos.mpr hbr) (sub_pos.mpr hcr)]
    have hsl_rr'_cr : slope r r' < slope c r := (orient_neg_iff_slope_gt_mid hcr hrr').mp hcrr'
    have hsl_r'r''_rr' : slope r' r'' < slope r r' :=
      (orient_neg_iff_slope_gt_mid hrr' hr'r'').mp hlt
    have h1 : lineY b r (r 0) < lineY r' r'' (r 0) := by
      rw [lineY_right hbr.ne]
      have := lineY_sub_lineY r' r'' r r' (r 0) (r' 0)
      rw [lineY_left, lineY_left, lineY_right hrr'.ne] at this; nlinarith
    have h2 : lineY r' r'' (r' 0) < lineY b r (r' 0) := by
      rw [lineY_left]
      have hsl : slope r r' < slope b r := hsl_rr'_cr.trans hsl_cr_br
      have := lineY_sub_lineY r r' b r (r 0) (r' 0)
      rw [lineY_left, lineY_right hrr'.ne, lineY_right hbr.ne] at this; nlinarith
    have hspec := lineInter_spec_of_cross_up hbr.ne hr'r''.ne hrr' h1 h2
    let v := lineInter b r r' r''
    have hrv : r 0 < v 0 := hspec.1
    have hvr' : v 0 < r' 0 := hspec.2.1
    have hbv : b 0 < v 0 := hbr.trans hrv
    have hvr'' : v 0 < r'' 0 := hvr'.trans hr'r''
    have hr_seg : r ∈ segment ℝ b v :=
      mem_segment_of_orient_zero hbv
        (by rw [orient_swap_right]; exact neg_eq_zero.mpr hspec.2.2.1) hbr.le hrv.le
    have hr'_seg : r' ∈ segment ℝ v r'' :=
      mem_segment_of_orient_zero hvr''
        (by
          have hv1 : v 1 = lineY r' r'' (v 0) := (orient_zero_iff_eq_lineY hr'r''.ne).mp hspec.2.2.2
          have d1 : r'' 0 - r' 0 ≠ 0 := by linarith
          simp only [orient_eq, lineY_eq, slope_eq] at hv1 ⊢
          field_simp [d1] at hv1 ⊢; nlinarith) hvr'.le hr'r''.le
    have hnc : (PolygonalPath.mk [l', l, a, c, b, v, r'']
        (List.cons_ne_nil _ _)).IsNoncrossing := by
      apply isNoncrossing_path6
      · exact ne_of_x_lt hl'l
      · exact ne_of_x_lt (hl'l.trans hla)
      · exact ne_of_x_lt (hl'l.trans hlc)
      · exact ne_of_x_lt (hl'l.trans hlb)
      · exact ne_of_x_lt (by linarith)
      · exact ne_of_x_lt (by linarith)
      · exact ne_of_x_lt hla
      · exact ne_of_x_lt hlc
      · exact ne_of_x_lt hlb
      · exact ne_of_x_lt (hlb.trans hbv)
      · exact ne_of_x_lt (by linarith)
      · exact ne_of_orient_ne (p := l) (q := b) (by linarith)
      · exact ne_of_x_lt hab
      · exact ne_of_x_lt (hab.trans hbv)
      · exact ne_of_x_lt (by linarith)
      · exact ne_of_x_lt hcb
      · exact ne_of_x_lt (hcb.trans hbv)
      · exact ne_of_x_lt (by linarith)
      · exact ne_of_x_lt hbv
      · exact ne_of_x_lt (by linarith)
      · exact ne_of_x_lt hvr''
      · exact segmentsNoncrossing_of_shared_x hl'l hla
      · exact segmentsNoncrossing_of_x_lt (by apply max_lt <;> apply lt_min <;> linarith)
      · exact segmentsNoncrossing_of_x_lt (by apply max_lt <;> apply lt_min <;> linarith)
      · exact segmentsNoncrossing_of_x_lt (by apply max_lt <;> apply lt_min <;> linarith)
      · exact segmentsNoncrossing_of_x_lt (by apply max_lt <;> apply lt_min <;> linarith)
      · exact h_la_ac
      · exact h_la_cb
      · exact segmentsNoncrossing_of_x_lt (by apply max_lt <;> apply lt_min <;> linarith)
      · exact segmentsNoncrossing_of_x_lt (by apply max_lt <;> apply lt_min <;> linarith)
      · exact h_ac_cb
      · exact segmentsNoncrossing_of_x_lt (by apply max_lt <;> apply lt_min <;> linarith)
      · exact segmentsNoncrossing_of_x_lt (by apply max_lt <;> apply lt_min <;> linarith)
      · exact segmentsNoncrossing_of_shared_x hcb hbv
      · exact segmentsNoncrossing_of_x_lt (by apply max_lt <;> apply lt_min <;> linarith)
      · exact segmentsNoncrossing_of_shared_x hbv hvr''
    refine mkSlabStep6 hnc hl'l (hl'l.trans hla) (hl'l.trans hlc) (hl'l.trans hlb) (by linarith)
      (by linarith) (by linarith) (by linarith) (by linarith) (by linarith) hvr'' ?_
    intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact mem_support_mk_v _ (by simp) (by simp)
    · exact mem_support_mk_v _ (by simp) (by simp)
    · exact mem_support_mk_v _ (by simp) (by simp)
    · exact mem_support_mk_v _ (by simp) (by simp)
    · exact mem_support_mk_s _ 4 (by simp) hr_seg
    · exact mem_support_mk_s _ 5 (by simp) hr'_seg
    · exact mem_support_mk_v _ (by simp) (by simp)


end Papers.arxiv_2507_06477
