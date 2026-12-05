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

public import Papers.arxiv_2507_06477.Case3

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Plane Covering Paths: Case 3b Completion and Master Intermediate Step

Completes Case 3b (`main.tex:395-397`, Figure 5(e)–(f)) and assembles the complete, general
8-point intermediate step `intermediateStep` (`main.tex:238-404`), handling every 8-point
configuration `l' < q₁ < q₂ < q₃ < q₄ < q₅ < q₆ < q₇` (collinear or general position).
-/

public section

namespace Papers.arxiv_2507_06477

open EuclideanGeometry

private theorem mem_support_mk_v {vs : List (EuclideanSpace ℝ (Fin 2))}
    (hne : vs ≠ []) (hlen : 2 ≤ vs.length) {p : EuclideanSpace ℝ (Fin 2)} (hp : p ∈ vs) :
    p ∈ (PolygonalPath.mk vs hne).support :=
  PolygonalPath.vertex_mem_support (γ := ⟨vs, hne⟩)
    (by simp only [PolygonalPath.numSegments_mk]; omega) hp

private theorem mem_support_mk_s {vs : List (EuclideanSpace ℝ (Fin 2))}
    (hne : vs ≠ []) (i : ℕ) (hi : i < vs.length - 1) {p : EuclideanSpace ℝ (Fin 2)}
    (hp : p ∈ segment ℝ (vs[i]'(by omega)) (vs[i + 1]'(by omega))) :
    p ∈ (PolygonalPath.mk vs hne).support := by
  rw [PolygonalPath.mem_support_iff]
  exact ⟨i, by simpa using hi, hp⟩

/-- Case 3b, subcase 4b(ii) (`main.tex:395`, Figure 5(e)): `c 0 < b 0`, `0 ≤ orient l b c`,
`orient c r r' < 0`, `0 < orient r r' r''`, and `0 ≤ orient a b r'`. Path:
`(l', l, w, r', c, r, r'')` where `w = lineInter l a b r'` (or `w = a` when `orient a b r' = 0`). -/
noncomputable def stepCase3b_sub4_e {l' l a b c r r' r'' : EuclideanSpace ℝ (Fin 2)}
    (hl'l : l' 0 < l 0) (hla : l 0 < a 0) (hab : a 0 < b 0) (hbr : b 0 < r 0)
    (hlc : l 0 < c 0) (hcb : c 0 < b 0) (hrr' : r 0 < r' 0) (hr'r'' : r' 0 < r'' 0)
    (hlra : orient l r a < 0) (hlrb : orient l r b < 0)
    (hlab : 0 < orient l a b) (habr : 0 < orient a b r)
    (hlac : 0 < orient l a c) (hbrc : 0 < orient b r c)
    (hlbc : 0 ≤ orient l b c) (hcrr' : orient c r r' < 0)
    (hrr'r'' : 0 < orient r r' r'') (habr' : 0 ≤ orient a b r') :
    SlabStep 6 l' r'' [l, a, b, c, r, r', r''] := by
  have hcr : c 0 < r 0 := hcb.trans hbr
  have hlb : l 0 < b 0 := hla.trans hab
  have hlr : l 0 < r 0 := hlc.trans hcr
  have hbr' : b 0 < r' 0 := hbr.trans hrr'
  have hcr' : c 0 < r' 0 := hcr.trans hrr'
  have hrr'' : r 0 < r'' 0 := hrr'.trans hr'r''
  have hlar : 0 < orient l a r := by rw [orient_swap_right]; linarith
  -- Shared slope chain: `slope l a < slope a b ≤ slope b r'` and `slope c b ≤ slope l b < slope a
  -- b`!
  have hsl_la_ab : slope l a < slope a b := (orient_pos_iff_slope_lt_mid hla hab).mp hlab
  have hsl_ab_br' : slope a b ≤ slope b r' := by
    have h : orient a b r' = (b 0 - a 0) * (r' 0 - b 0) * (slope b r' - slope a b) := by
      have d1 : b 0 - a 0 ≠ 0 := by linarith
      have d2 : r' 0 - b 0 ≠ 0 := by linarith
      simp only [orient_eq, slope_eq]; field_simp [d1, d2]; ring
    nlinarith [mul_pos (sub_pos.mpr hab) (sub_pos.mpr hbr')]
  have hsl_cb_lb : slope c b ≤ slope l b := by
    have h : orient l b c = (b 0 - l 0) * (b 0 - c 0) * (slope l b - slope c b) := by
      have d1 : b 0 - l 0 ≠ 0 := by linarith
      have d2 : b 0 - c 0 ≠ 0 := by linarith
      simp only [orient_eq, slope_eq]; field_simp [d1, d2]; ring
    nlinarith [mul_pos (sub_pos.mpr hlb) (sub_pos.mpr hcb)]
  have hsl_lb_ab : slope l b < slope a b := by
    have h : orient l a b = (b 0 - l 0) * (b 0 - a 0) * (slope a b - slope l b) := by
      have d1 : b 0 - l 0 ≠ 0 := by linarith
      have d2 : b 0 - a 0 ≠ 0 := by linarith
      simp only [orient_eq, slope_eq]; field_simp [d1, d2]; ring
    nlinarith [mul_pos (sub_pos.mpr hlb) (sub_pos.mpr hab)]
  -- `r'` is strictly above `ℓ(l, a)`:
  have hlar' : 0 < orient l a r' := by
    have h1 : slope l a < slope a r' := by
      have h_b : lineY l a (b 0) < b 1 := (orient_pos_iff_lineY_lt hla).mp hlab
      have h_r' : lineY a b (r' 0) ≤ r' 1 := by
        have := orient_eq_mul_sub_lineY hab.ne r'; nlinarith
      have h_la_ab : lineY l a (r' 0) < lineY a b (r' 0) := by
        have := lineY_sub_lineY l a a b (a 0) (r' 0)
        rw [lineY_right hla.ne, lineY_left] at this; nlinarith
      have hr'y : lineY l a (r' 0) < r' 1 := lt_of_lt_of_le h_la_ab h_r'
      exact (orient_pos_iff_slope_lt_mid hla (hab.trans hbr')).mp
        ((orient_pos_iff_lineY_lt hla).mpr hr'y)
    exact (orient_pos_iff_slope_lt_mid hla (hab.trans hbr')).mpr h1
  -- `c` and `r` are strictly above `ℓ(b, r')`:
  have hbr'c : 0 < orient b r' c := by
    have hsl : slope c b < slope b r' :=
      lt_of_le_of_lt hsl_cb_lb (hsl_lb_ab.trans_le hsl_ab_br')
    have hneg : orient c b r' > 0 := (orient_pos_iff_slope_lt_mid hcb hbr').mpr hsl
    rw [orient_cycle]; exact hneg
  have hbr'r : 0 < orient b r' r := by
    have hsl_cr_br : slope c r < slope b r := by
      have h : orient b r c = (r 0 - b 0) * (r 0 - c 0) * (slope b r - slope c r) := by
        have d1 : r 0 - b 0 ≠ 0 := sub_ne_zero.mpr hbr.ne'
        have d2 : r 0 - c 0 ≠ 0 := sub_ne_zero.mpr hcr.ne'
        simp only [orient_eq, slope_eq]; field_simp [d1, d2]; ring
      have hmul := mul_pos (sub_pos.mpr hbr) (sub_pos.mpr hcr)
      nlinarith only [hbrc, h, hmul]
    have hsl_rr'_cr : slope r r' < slope c r := (orient_neg_iff_slope_gt_mid hcr hrr').mp hcrr'
    have hneg : orient b r r' < 0 :=
      (orient_neg_iff_slope_gt_mid hbr hrr').mpr (hsl_rr'_cr.trans hsl_cr_br)
    rw [orient_swap_right]; linarith only [hneg]
  -- `r' c` and `r r''` are disjoint via `segmentsNoncrossing_of_lineY_lt` on `[r 0, r' 0]`!
  have h_r'c_rr'' : SegmentsNoncrossing r' c r r'' := by
    apply SegmentsNoncrossing.swap_left
    apply segmentsNoncrossing_of_lineY_lt hcr' hrr''
    · rw [max_eq_right hcr.le, lineY_left]
      have hsl : slope c r' < slope c r := by
        have h' : orient c r r' = (r 0 - c 0) * (r' 0 - c 0) * (slope c r' - slope c r) :=
          orient_eq_mul_slope_sub hcr.ne hcr'.ne
        have hmul := mul_pos (sub_pos.mpr hcr) (sub_pos.mpr hcr')
        nlinarith only [hcrr', h', hmul]
      have hsub := lineY_sub_lineY c r' c r (c 0) (r 0)
      rw [lineY_left, lineY_left, lineY_right hcr.ne] at hsub
      nlinarith only [hsl, hcr, hsub]
    · rw [min_eq_left hr'r''.le, lineY_right hcr'.ne]
      -- `r' 1 < lineY r r'' (r' 0)` because `0 < orient r r' r''`!
      have hneg : orient r r'' r' < 0 := by rw [orient_swap_right]; linarith
      exact (orient_neg_iff_lt_lineY hrr'').mp hneg
  -- `w r'` (on line `b r'`) and `r r''` are disjoint for any `w` on `ℓ(b, r')` with `w 0 < r 0`:
  have h_wr'_rr''_of : ∀ (w : EuclideanSpace ℝ (Fin 2)), w 0 < b 0 → orient b r' w = 0 →
      SegmentsNoncrossing w r' r r'' := by
    intro w hwb hw_col
    have hwr' : w 0 < r' 0 := hwb.trans hbr'
    have hwr : w 0 < r 0 := hwb.trans hbr
    have heqY : ∀ x, lineY w r' x = lineY b r' x := fun x ↦
      lineY_eq_of_orient_zero hbr'.ne hwr'.ne hw_col (orient_self_right b r') x
    apply segmentsNoncrossing_of_lineY_lt hwr' hrr''
    · rw [max_eq_right hwr.le, heqY, lineY_left]
      exact (orient_pos_iff_lineY_lt hbr').mp hbr'r
    · rw [min_eq_left hr'r''.le, lineY_right hwr'.ne]
      have hneg : orient r r'' r' < 0 := by rw [orient_swap_right]; linarith
      exact (orient_neg_iff_lt_lineY hrr'').mp hneg
  by_cases heq : orient a b r' = 0
  · -- Degenerate: `w = a`, `b ∈ segment ℝ a r'`, path `(l', l, a, r', c, r, r'')`
    have hb_seg : b ∈ segment ℝ a r' :=
      mem_segment_of_orient_zero (hab.trans hbr')
        (by rw [orient_swap_right]; exact neg_eq_zero.mpr heq) hab.le hbr'.le
    have hbr'a : orient b r' a = 0 := by rw [orient_cycle]; exact heq
    have hnc : (PolygonalPath.mk [l', l, a, r', c, r, r'']
        (List.cons_ne_nil _ _)).IsNoncrossing := by
      apply isNoncrossing_path6
      · exact ne_of_x_lt hl'l
      · exact ne_of_x_lt (hl'l.trans hla)
      · exact ne_of_x_lt (by linarith)
      · exact ne_of_x_lt (hl'l.trans hlc)
      · exact ne_of_x_lt (hl'l.trans hlr)
      · exact ne_of_x_lt (by linarith)
      · exact ne_of_x_lt hla
      · exact ne_of_x_lt (by linarith)
      · exact ne_of_x_lt hlc
      · exact ne_of_x_lt hlr
      · exact ne_of_x_lt (by linarith)
      · exact ne_of_x_lt (hab.trans hbr')
      · exact ne_of_orient_ne (p := l) (q := a) (by simp [hlac.ne])
      · exact ne_of_x_lt (hab.trans hbr)
      · exact ne_of_x_lt (by linarith)
      · exact ne_of_x_lt hcr' |>.symm
      · exact ne_of_x_lt hrr' |>.symm
      · exact ne_of_x_lt hr'r''
      · exact ne_of_x_lt hcr
      · exact ne_of_x_lt (hcr.trans hrr'')
      · exact ne_of_x_lt hrr''
      · exact segmentsNoncrossing_of_shared_x hl'l hla
      · exact segmentsNoncrossing_of_x_lt (by apply max_lt <;> apply lt_min <;> linarith)
      · exact segmentsNoncrossing_of_x_lt (by apply max_lt <;> apply lt_min <;> linarith)
      · exact segmentsNoncrossing_of_x_lt (by apply max_lt <;> apply lt_min <;> linarith)
      · exact segmentsNoncrossing_of_x_lt (by apply max_lt <;> apply lt_min <;> linarith)
      · exact segmentsNoncrossing_of_shared_x hla (hab.trans hbr')
      · exact (segmentsNoncrossing_of_orient_pos_nonpos (p := l) (q := a)
          hlar' hlac (by simp) (by simp)).symm
      · exact (segmentsNoncrossing_of_orient_pos_nonpos (p := l) (q := a)
          hlac hlar (by simp) (by simp)).symm
      · exact segmentsNoncrossing_of_x_lt (by apply max_lt <;> apply lt_min <;> linarith)
      · exact segmentsNoncrossing_of_shared_orient (fun h0 ↦
          hbr'c.ne' (orient_zero_of_collinear hbr'.ne (hab.trans hbr').ne hbr'a
            (orient_self_right b r') h0))
      · exact (segmentsNoncrossing_of_orient_pos_nonpos (p := b) (q := r')
          hbr'c hbr'r (by rw [hbr'a]) (by simp)).symm
      · exact h_wr'_rr''_of a hab hbr'a
      · exact segmentsNoncrossing_of_shared_orient (by rw [orient_cycle, orient_cycle]; linarith)
      · exact h_r'c_rr''
      · exact segmentsNoncrossing_of_shared_x hcr hrr''
    refine mkSlabStep6 hnc hl'l (hl'l.trans hla) (by linarith) (hl'l.trans hlc) (hl'l.trans hlr)
      (by linarith) (by linarith) (by linarith) hr'r'' (by linarith) hrr'' ?_
    intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact mem_support_mk_v _ (by simp) (by simp)
    · exact mem_support_mk_v _ (by simp) (by simp)
    · exact mem_support_mk_s _ 2 (by simp) hb_seg
    · exact mem_support_mk_v _ (by simp) (by simp)
    · exact mem_support_mk_v _ (by simp) (by simp)
    · exact mem_support_mk_v _ (by simp) (by simp)
    · exact mem_support_mk_v _ (by simp) (by simp)
  · -- Strict: `0 < orient a b r'` → `w = lineInter l a b r'` has `a 0 < w 0 < b 0`
    have hgt : 0 < orient a b r' := lt_of_le_of_ne habr' (Ne.symm heq)
    have hsl_ab_br'_lt : slope a b < slope b r' := (orient_pos_iff_slope_lt_mid hab hbr').mp hgt
    have h1 : lineY b r' (a 0) < lineY l a (a 0) := by
      rw [lineY_right hla.ne]
      have hsub := lineY_sub_lineY a b b r' (a 0) (b 0)
      rw [lineY_left, lineY_right hab.ne, lineY_left] at hsub
      nlinarith only [hsl_ab_br'_lt, hab, hsub]
    have h2 : lineY l a (b 0) < lineY b r' (b 0) := by
      rw [lineY_left]; exact (orient_pos_iff_lineY_lt hla).mp hlab
    have hspec := lineInter_spec_of_cross_down hla.ne hbr'.ne hab h1 h2
    let w := lineInter l a b r'
    have haw : a 0 < w 0 := hspec.1
    have hwb : w 0 < b 0 := hspec.2.1
    have hlw : l 0 < w 0 := hla.trans haw
    have hwr' : w 0 < r' 0 := hwb.trans hbr'
    have ha_seg : a ∈ segment ℝ l w :=
      mem_segment_of_orient_zero hlw
        (by rw [orient_swap_right]; exact neg_eq_zero.mpr hspec.2.2.1) hla.le haw.le
    have hb_seg : b ∈ segment ℝ w r' :=
      mem_segment_of_orient_zero hwr'
        (by rw [orient_swap_outer, hspec.2.2.2, neg_zero]) hwb.le hbr'.le
    have hnc : (PolygonalPath.mk [l', l, w, r', c, r, r'']
        (List.cons_ne_nil _ _)).IsNoncrossing := by
      apply isNoncrossing_path6
      · exact ne_of_x_lt hl'l
      · exact ne_of_x_lt (hl'l.trans hlw)
      · exact ne_of_x_lt (by linarith)
      · exact ne_of_x_lt (hl'l.trans hlc)
      · exact ne_of_x_lt (hl'l.trans hlr)
      · exact ne_of_x_lt (by linarith)
      · exact ne_of_x_lt hlw
      · exact ne_of_x_lt (by linarith)
      · exact ne_of_x_lt hlc
      · exact ne_of_x_lt hlr
      · exact ne_of_x_lt (by linarith)
      · exact ne_of_x_lt hwr'
      · exact ne_of_orient_ne (p := l) (q := a) (by rw [hspec.2.2.1]; exact hlac.ne)
      · exact ne_of_x_lt (hwb.trans hbr)
      · exact ne_of_x_lt (by linarith)
      · exact ne_of_x_lt hcr' |>.symm
      · exact ne_of_x_lt hrr' |>.symm
      · exact ne_of_x_lt hr'r''
      · exact ne_of_x_lt hcr
      · exact ne_of_x_lt (hcr.trans hrr'')
      · exact ne_of_x_lt hrr''
      · exact segmentsNoncrossing_of_shared_x hl'l hlw
      · exact segmentsNoncrossing_of_x_lt (by apply max_lt <;> apply lt_min <;> linarith)
      · exact segmentsNoncrossing_of_x_lt (by apply max_lt <;> apply lt_min <;> linarith)
      · exact segmentsNoncrossing_of_x_lt (by apply max_lt <;> apply lt_min <;> linarith)
      · exact segmentsNoncrossing_of_x_lt (by apply max_lt <;> apply lt_min <;> linarith)
      · exact segmentsNoncrossing_of_shared_x hlw hwr'
      · exact (segmentsNoncrossing_of_orient_pos_nonpos (p := l) (q := a)
          hlar' hlac (by simp) (by rw [hspec.2.2.1])).symm
      · exact (segmentsNoncrossing_of_orient_pos_nonpos (p := l) (q := a)
          hlac hlar (by simp) (by rw [hspec.2.2.1])).symm
      · exact segmentsNoncrossing_of_x_lt (by apply max_lt <;> apply lt_min <;> linarith)
      · exact segmentsNoncrossing_of_shared_orient (fun h0 ↦
          hbr'c.ne' (orient_zero_of_collinear hbr'.ne hwr'.ne hspec.2.2.2
            (orient_self_right b r') h0))
      · exact (segmentsNoncrossing_of_orient_pos_nonpos (p := b) (q := r')
          hbr'c hbr'r (by rw [hspec.2.2.2]) (by simp)).symm
      · exact h_wr'_rr''_of w hwb hspec.2.2.2
      · exact segmentsNoncrossing_of_shared_orient (by rw [orient_cycle, orient_cycle]; linarith)
      · exact h_r'c_rr''
      · exact segmentsNoncrossing_of_shared_x hcr hrr''
    refine mkSlabStep6 hnc hl'l (hl'l.trans hlw) (by linarith) (hl'l.trans hlc) (hl'l.trans hlr)
      (by linarith) (by linarith) (by linarith) hr'r'' (by linarith) hrr'' ?_
    intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact mem_support_mk_v _ (by simp) (by simp)
    · exact mem_support_mk_s _ 1 (by simp) ha_seg
    · exact mem_support_mk_s _ 2 (by simp) hb_seg
    · exact mem_support_mk_v _ (by simp) (by simp)
    · exact mem_support_mk_v _ (by simp) (by simp)
    · exact mem_support_mk_v _ (by simp) (by simp)
    · exact mem_support_mk_v _ (by simp) (by simp)

/-- Case 3b, subcase 4b(iii) (`main.tex:396`, Figure 5(f)): `c 0 < b 0`, `0 ≤ orient l b c`,
`orient l c l' < 0`, `0 < orient r r' r''`, and `orient a b r' < 0`. Path:
`(l', z, b, a, r', r, r'')` where `z = lineInter l' l b c` (or `z = l` when `orient l b c = 0`). -/
noncomputable def stepCase3b_sub4_f {l' l a b c r r' r'' : EuclideanSpace ℝ (Fin 2)}
    (hl'l : l' 0 < l 0) (hla : l 0 < a 0) (hab : a 0 < b 0) (hbr : b 0 < r 0)
    (hlc : l 0 < c 0) (hcb : c 0 < b 0) (hrr' : r 0 < r' 0) (hr'r'' : r' 0 < r'' 0)
    (hlab : 0 < orient l a b) (habr : 0 < orient a b r) (habc : 0 < orient a b c)
    (hlbc : 0 ≤ orient l b c) (hlcl' : orient l c l' < 0)
    (hrr'r'' : 0 < orient r r' r'') (habr' : orient a b r' < 0) :
    SlabStep 6 l' r'' [l, a, b, c, r, r', r''] := by
  have har : a 0 < r 0 := hab.trans hbr
  have har' : a 0 < r' 0 := har.trans hrr'
  have hrr'' : r 0 < r'' 0 := hrr'.trans hr'r''
  have habl : 0 < orient a b l := by rw [orient_cycle]; exact hlab
  -- `a r'` and `r r''` are disjoint via `segmentsNoncrossing_of_lineY_lt` on `[r 0, r' 0]`!
  have h_ar'_r : lineY a r' (r 0) < r 1 := by
    have h1 : lineY a r' (r 0) < lineY a b (r 0) := by
      have hsl : slope a r' < slope a b := (orient_neg_iff_slope_gt_right hab har').mp habr'
      have := lineY_sub_lineY a r' a b (a 0) (r 0)
      rw [lineY_left, lineY_left] at this; nlinarith
    exact h1.trans ((orient_pos_iff_lineY_lt hab).mp habr)
  have h_ar'_rr'' : SegmentsNoncrossing a r' r r'' := by
    apply segmentsNoncrossing_of_lineY_lt har' hrr''
    · rw [max_eq_right har.le, lineY_left]; exact h_ar'_r
    · rw [min_eq_left hr'r''.le, lineY_right har'.ne]
      have hneg : orient r r'' r' < 0 := by rw [orient_swap_right]; linarith
      exact (orient_neg_iff_lt_lineY hrr'').mp hneg
  have h_ar'_r'r : SegmentsNoncrossing a r' r' r :=
    segmentsNoncrossing_of_shared_orient (by
      have hpos : 0 < orient a r' r := (orient_pos_iff_lineY_lt har').mpr h_ar'_r
      exact hpos.ne')
  by_cases heq : orient l b c = 0
  · -- Degenerate: `c ∈ segment ℝ l b`, `z = l`, path `(l', l, b, a, r', r, r'')`
    have hc_seg : c ∈ segment ℝ l b :=
      mem_segment_of_orient_zero (hla.trans hab) heq hlc.le hcb.le
    have hnc : (PolygonalPath.mk [l', l, b, a, r', r, r'']
        (List.cons_ne_nil _ _)).IsNoncrossing := by
      apply isNoncrossing_path6
      · exact ne_of_x_lt hl'l
      · exact ne_of_x_lt (hl'l.trans (hla.trans hab))
      · exact ne_of_x_lt (hl'l.trans hla)
      · exact ne_of_x_lt (by linarith)
      · exact ne_of_x_lt (by linarith)
      · exact ne_of_x_lt (by linarith)
      · exact ne_of_x_lt (hla.trans hab)
      · exact ne_of_x_lt hla
      · exact ne_of_x_lt (by linarith)
      · exact ne_of_x_lt (by linarith)
      · exact ne_of_x_lt (by linarith)
      · exact ne_of_x_lt hab |>.symm
      · exact ne_of_x_lt (hbr.trans hrr')
      · exact ne_of_x_lt hbr
      · exact ne_of_x_lt (by linarith)
      · exact ne_of_x_lt har'
      · exact ne_of_x_lt har
      · exact ne_of_x_lt (by linarith)
      · exact ne_of_x_lt hrr' |>.symm
      · exact ne_of_x_lt hr'r''
      · exact ne_of_x_lt hrr''
      · exact segmentsNoncrossing_of_shared_x hl'l (hla.trans hab)
      · exact segmentsNoncrossing_of_x_lt (by apply max_lt <;> apply lt_min <;> linarith)
      · exact segmentsNoncrossing_of_x_lt (by apply max_lt <;> apply lt_min <;> linarith)
      · exact segmentsNoncrossing_of_x_lt (by apply max_lt <;> apply lt_min <;> linarith)
      · exact segmentsNoncrossing_of_x_lt (by apply max_lt <;> apply lt_min <;> linarith)
      · exact segmentsNoncrossing_of_shared_orient (by rw [orient_swap_right]; linarith)
      · exact segmentsNoncrossing_of_orient_strict_one (p := a) (q := b)
          (by simp) habl (by simp) habr' |>.swap_left
      · exact segmentsNoncrossing_of_x_lt (by apply max_lt <;> apply lt_min <;> linarith)
      · exact segmentsNoncrossing_of_x_lt (by apply max_lt <;> apply lt_min <;> linarith)
      · exact segmentsNoncrossing_of_shared_orient (by rw [orient_swap_left]; linarith)
      · exact segmentsNoncrossing_of_x_lt (by apply max_lt <;> apply lt_min <;> linarith)
      · exact segmentsNoncrossing_of_x_lt (by apply max_lt <;> apply lt_min <;> linarith)
      · exact h_ar'_r'r
      · exact h_ar'_rr''
      · exact segmentsNoncrossing_of_shared_orient (by rw [orient_swap_left]; linarith)
    refine mkSlabStep6 hnc hl'l (hl'l.trans (hla.trans hab)) (hl'l.trans hla) (by linarith)
      (by linarith) (by linarith) (by linarith) (by linarith) (by linarith) hr'r'' hrr'' ?_
    intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact mem_support_mk_v _ (by simp) (by simp)
    · exact mem_support_mk_v _ (by simp) (by simp)
    · exact mem_support_mk_v _ (by simp) (by simp)
    · exact mem_support_mk_s _ 1 (by simp) hc_seg
    · exact mem_support_mk_v _ (by simp) (by simp)
    · exact mem_support_mk_v _ (by simp) (by simp)
    · exact mem_support_mk_v _ (by simp) (by simp)
  · -- Strict: `0 < orient l b c` → `z = lineInter l' l b c` has `l 0 < z 0 < c 0`
    have hgt : 0 < orient l b c := lt_of_le_of_ne hlbc (Ne.symm heq)
    have h1 : lineY l' l (l 0) < lineY c b (l 0) := by
      rw [lineY_right hl'l.ne]
      have hneg : orient c b l < 0 := by rw [orient_swap_outer]; linarith only [hgt]
      exact (orient_neg_iff_lt_lineY hcb).mp hneg
    have h2 : lineY c b (c 0) < lineY l' l (c 0) := by
      rw [lineY_left]
      have hsl : slope l c < slope l' l := (orient_neg_iff_slope_lt_left hlc hl'l).mp hlcl'
      have := lineY_sub_lineY l c l' l (l 0) (c 0)
      rw [lineY_left, lineY_right hlc.ne, lineY_right hl'l.ne] at this; nlinarith
    have hspec := lineInter_spec_of_cross_up hl'l.ne hcb.ne hlc h1 h2
    let z := lineInter l' l c b
    have hlz : l 0 < z 0 := hspec.1
    have hzc : z 0 < c 0 := hspec.2.1
    have hzb : z 0 < b 0 := hzc.trans hcb
    have hl_seg : l ∈ segment ℝ l' z :=
      mem_segment_of_orient_zero (hl'l.trans hlz)
        (by rw [orient_swap_right]; exact neg_eq_zero.mpr hspec.2.2.1) hl'l.le hlz.le
    have hc_seg : c ∈ segment ℝ z b :=
      mem_segment_of_orient_zero hzb
        (by rw [orient_swap_outer, hspec.2.2.2, neg_zero]) hzc.le hcb.le
    -- `z` is strictly above `ℓ(a, b)` (since `c ∈ segment ℝ z b`, `orient a b c > 0`, `orient a b b
    -- = 0`):
    have habz : 0 < orient a b z := by
      rcases hc_seg with ⟨s, t, hs, ht, hst, hc_eq⟩
      have ho := orient_comb a b z b hst
      rw [hc_eq, orient_self_right, mul_zero, add_zero] at ho
      have hspos : 0 < s := by
        by_contra h0
        have hs0 : s = 0 := le_antisymm (not_lt.mp h0) hs
        rw [hs0, zero_mul] at ho; linarith
      nlinarith
    have hnc : (PolygonalPath.mk [l', z, b, a, r', r, r'']
        (List.cons_ne_nil _ _)).IsNoncrossing := by
      apply isNoncrossing_path6
      · exact ne_of_x_lt (hl'l.trans hlz)
      · exact ne_of_x_lt (hl'l.trans (hla.trans hab))
      · exact ne_of_x_lt (hl'l.trans hla)
      · exact ne_of_x_lt (by linarith)
      · exact ne_of_x_lt (by linarith)
      · exact ne_of_x_lt (by linarith)
      · exact ne_of_x_lt hzb
      · exact ne_of_orient_ne (p := a) (q := b) (by simp [habz.ne'])
      · exact ne_of_x_lt (by linarith)
      · exact ne_of_x_lt (hzb.trans hbr)
      · exact ne_of_x_lt (by linarith)
      · exact ne_of_x_lt hab |>.symm
      · exact ne_of_x_lt (hbr.trans hrr')
      · exact ne_of_x_lt hbr
      · exact ne_of_x_lt (by linarith)
      · exact ne_of_x_lt har'
      · exact ne_of_x_lt har
      · exact ne_of_x_lt (by linarith)
      · exact ne_of_x_lt hrr' |>.symm
      · exact ne_of_x_lt hr'r''
      · exact ne_of_x_lt hrr''
      · exact segmentsNoncrossing_of_shared_x (hl'l.trans hlz) hzb
      · exact segmentsNoncrossing_split hl_seg
          (segments_disjoint_of_x_lt (by apply max_lt <;> apply lt_min <;> linarith))
          (segments_disjoint_of_orient_pos_nonpos (p := a) (q := b) habl habz (by simp) (by simp))
      · exact segmentsNoncrossing_split hl_seg
          (segments_disjoint_of_x_lt (by apply max_lt <;> apply lt_min <;> linarith))
          (segments_disjoint_of_orient_pos_nonpos (p := a) (q := b) habl habz (by simp) habr'.le)
      · exact segmentsNoncrossing_of_x_lt (by apply max_lt <;> apply lt_min <;> linarith)
      · exact segmentsNoncrossing_of_x_lt (by apply max_lt <;> apply lt_min <;> linarith)
      · exact segmentsNoncrossing_of_shared_orient (by rw [orient_swap_outer]; linarith only [habz])
      · exact segmentsNoncrossing_of_orient_strict_one (p := a) (q := b)
          (by simp) habz (by simp) habr' |>.swap_left
      · exact segmentsNoncrossing_of_x_lt (by apply max_lt <;> apply lt_min <;> linarith)
      · exact segmentsNoncrossing_of_x_lt (by apply max_lt <;> apply lt_min <;> linarith)
      · exact segmentsNoncrossing_of_shared_orient (by rw [orient_swap_left]; linarith)
      · exact segmentsNoncrossing_of_x_lt (by apply max_lt <;> apply lt_min <;> linarith)
      · exact segmentsNoncrossing_of_x_lt (by apply max_lt <;> apply lt_min <;> linarith)
      · exact h_ar'_r'r
      · exact h_ar'_rr''
      · exact segmentsNoncrossing_of_shared_orient (by rw [orient_swap_left]; linarith)
    refine mkSlabStep6 hnc (hl'l.trans hlz) (hl'l.trans (hla.trans hab)) (hl'l.trans hla)
      (by linarith) (by linarith) (by linarith) (by linarith) (by linarith) (by linarith)
      hr'r'' hrr'' ?_
    intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact mem_support_mk_s _ 0 (by simp) hl_seg
    · exact mem_support_mk_v _ (by simp) (by simp)
    · exact mem_support_mk_v _ (by simp) (by simp)
    · exact mem_support_mk_s _ 1 (by simp) hc_seg
    · exact mem_support_mk_v _ (by simp) (by simp)
    · exact mem_support_mk_v _ (by simp) (by simp)
    · exact mem_support_mk_v _ (by simp) (by simp)

/-- Case 3b (complete, `main.tex:346-397`, Figure 5(a)–(f)): `a, b` strictly below `ℓ(l, r)` in
convex position with `l 0 < a 0 < b 0 < r 0`, and `c` inside `CH(l, a, b, r)` (possibly on
`openSegment ℝ l r` or `openSegment ℝ l b`), returning `Step6Or7`. -/
noncomputable def stepCase3b {l' l a b c r r' r'' : EuclideanSpace ℝ (Fin 2)}
    (hl'l : l' 0 < l 0) (hla : l 0 < a 0) (hab : a 0 < b 0) (hbr : b 0 < r 0)
    (hlc : l 0 < c 0) (hcr : c 0 < r 0) (hcb0 : c 0 ≠ b 0)
    (hrr' : r 0 < r' 0) (hr'r'' : r' 0 < r'' 0)
    (hlra : orient l r a < 0) (hlrb : orient l r b < 0) (hlrc : orient l r c ≤ 0)
    (hlab : 0 < orient l a b) (habr : 0 < orient a b r)
    (hlac : 0 < orient l a c) (habc : 0 < orient a b c) (hbrc : 0 < orient b r c) :
    Step6Or7 l' l a c b r r' r'' := by
  have reord6 : SlabStep 5 l' r' [l, a, b, c, r, r'] → Step6Or7 l' l a c b r r' r'' := fun s ↦
    .six { s with covers := fun p hp ↦ (by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      apply s.covers; rcases hp with rfl | rfl | rfl | rfl | rfl | rfl <;> simp) }
  have reord7 : SlabStep 6 l' r'' [l, a, b, c, r, r', r''] → Step6Or7 l' l a c b r r' r'' :=
    fun s ↦ .seven { s with covers := fun p hp ↦ (by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      apply s.covers; rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp) }
  by_cases hl_neg : orient l c l' < 0
  · by_cases hr_neg : orient c r r' < 0
    · by_cases hbc_neg : orient l b c < 0
      · exact reord6 (stepCase3b_sub3 hl'l hla hab hbr hlc hcr hrr'
          hlra hlrb hlab habr hlac habc hbrc hl_neg hbc_neg)
      · have hlbc : 0 ≤ orient l b c := not_lt.mp hbc_neg
        by_cases hcb : c 0 < b 0
        · by_cases hd : orient r r' r'' ≤ 0
          · exact reord7 (stepCase3b_sub4_d hl'l hla hab hbr hlc hcb hrr' hr'r''
              hlab habc hbrc hlbc hr_neg hd)
          · have hrr'r'' : 0 < orient r r' r'' := not_le.mp hd
            by_cases he : 0 ≤ orient a b r'
            · exact reord7 (stepCase3b_sub4_e hl'l hla hab hbr hlc hcb hrr' hr'r''
                hlra hlrb hlab habr hlac hbrc hlbc hr_neg hrr'r'' he)
            · exact reord7 (stepCase3b_sub4_f hl'l hla hab hbr hlc hcb hrr' hr'r''
                hlab habr habc hlbc hl_neg hrr'r'' (not_le.mp he))
        · have hbc : b 0 < c 0 := lt_of_le_of_ne (not_lt.mp hcb) hcb0.symm
          exact reord6 (stepCase3b_sub4_right hl'l hla hab hbc hcr hrr'
            hlrb hlab hbrc hlbc hr_neg)
    · by_cases hr_zero : orient c r r' = 0
      · have hsub := stepCase3b_onL
          (l' := reflectXEquiv r') (l := reflectXEquiv r) (a := reflectXEquiv b)
          (b := reflectXEquiv a) (c := reflectXEquiv c) (r := reflectXEquiv l)
          (r' := reflectXEquiv l')
          (by simp only [reflectXEquiv_apply_zero]; linarith)
          (by simp only [reflectXEquiv_apply_zero]; linarith)
          (by simp only [reflectXEquiv_apply_zero]; linarith)
          (by simp only [reflectXEquiv_apply_zero]; linarith)
          (by simp only [reflectXEquiv_apply_zero]; linarith)
          (by simp only [reflectXEquiv_apply_zero]; linarith)
          (by simp only [reflectXEquiv_apply_zero]; linarith)
          (by rw [orient_reflectX, orient_swap_left]; linarith)
          (by rw [orient_reflectX, orient_swap_left]; linarith)
          (by rw [orient_reflectX, orient_swap_left]; linarith)
          (by rw [orient_reflectX, orient_swap_outer, neg_neg]; exact habr)
          (by rw [orient_reflectX, orient_swap_outer, neg_neg]; exact hlab)
          (by rw [orient_reflectX, orient_swap_left, neg_neg]; exact hbrc)
          (by rw [orient_reflectX, orient_swap_left, neg_neg]; exact habc)
          (by rw [orient_reflectX, orient_swap_left, neg_neg]; exact hlac)
          (by rw [orient_reflectX, orient_swap_left]; simpa using hr_zero)
        exact reord6 (SlabStep.reflectX_of hsub (fun p hp ↦ by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
          rcases hp with rfl | rfl | rfl | rfl | rfl | rfl <;> simp))
      · have hr_pos : 0 < orient c r r' := lt_of_le_of_ne (not_lt.mp hr_neg) (Ne.symm hr_zero)
        have hsub := stepCase3b_aboveL
          (l' := reflectXEquiv r') (l := reflectXEquiv r) (a := reflectXEquiv b)
          (b := reflectXEquiv a) (c := reflectXEquiv c) (r := reflectXEquiv l)
          (r' := reflectXEquiv l')
          (by simp only [reflectXEquiv_apply_zero]; linarith)
          (by simp only [reflectXEquiv_apply_zero]; linarith)
          (by simp only [reflectXEquiv_apply_zero]; linarith)
          (by simp only [reflectXEquiv_apply_zero]; linarith)
          (by simp only [reflectXEquiv_apply_zero]; linarith)
          (by simp only [reflectXEquiv_apply_zero]; linarith)
          (by simp only [reflectXEquiv_apply_zero]; linarith)
          (by rw [orient_reflectX, orient_swap_left]; linarith)
          (by rw [orient_reflectX, orient_swap_left]; linarith)
          (by rw [orient_reflectX, orient_swap_left]; linarith)
          (by rw [orient_reflectX, orient_swap_outer, neg_neg]; exact habr)
          (by rw [orient_reflectX, orient_swap_outer, neg_neg]; exact hlab)
          (by rw [orient_reflectX, orient_swap_left, neg_neg]; exact hbrc)
          (by rw [orient_reflectX, orient_swap_left, neg_neg]; exact hlac)
          (by rw [orient_reflectX, orient_swap_left]; linarith)
        exact reord6 (SlabStep.reflectX_of hsub (fun p hp ↦ by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
          rcases hp with rfl | rfl | rfl | rfl | rfl | rfl <;> simp))
  · by_cases hl_zero : orient l c l' = 0
    · exact reord6 (stepCase3b_onL hl'l hla hab hbr hlc hcr hrr'
        hlra hlrb hlrc hlab habr hlac habc hbrc hl_zero)
    · have hl_pos : 0 < orient l c l' := lt_of_le_of_ne (not_lt.mp hl_neg) (Ne.symm hl_zero)
      exact reord6 (stepCase3b_aboveL hl'l hla hab hbr hlc hcr hrr'
        hlra hlrb hlrc hlab habr hlac hbrc hl_pos)

/-! ### Master 8-Point Intermediate Step (All Configurations, Collinear or General Position) -/

/-- Helper for the "W"-shape subcase where `0 < orient q₁ q₄ q₂` (so `q₄` is below `q₂` relative
to `q₁`), handling Cases 1 and 3a cleanly. -/
private noncomputable def stepW_leftHigh {l' q₁ q₂ q₃ q₄ q₅ q₆ : EuclideanSpace ℝ (Fin 2)}
    (h01 : l' 0 < q₁ 0) (h12 : q₁ 0 < q₂ 0) (h23 : q₂ 0 < q₃ 0)
    (h34 : q₃ 0 < q₄ 0) (h45 : q₄ 0 < q₅ 0) (h56 : q₅ 0 < q₆ 0)
    (ht1 : 0 < orient q₁ q₂ q₃) (ht2 : orient q₂ q₃ q₄ < 0) (ht3 : 0 < orient q₃ q₄ q₅)
    (h142 : 0 < orient q₁ q₄ q₂) :
    SlabStep 5 l' q₆ [q₁, q₂, q₃, q₄, q₅, q₆] := by
  have h13 : q₁ 0 < q₃ 0 := h12.trans h23
  have h14 : q₁ 0 < q₄ 0 := h13.trans h34
  have h15 : q₁ 0 < q₅ 0 := h14.trans h45
  have h24 : q₂ 0 < q₄ 0 := h23.trans h34
  have h35 : q₃ 0 < q₅ 0 := h34.trans h45
  have h143 : 0 < orient q₁ q₄ q₃ := by
    have h1 : slope q₁ q₄ < slope q₁ q₂ := (orient_pos_iff_slope_lt_right h14 h12).mp h142
    have h2 : slope q₁ q₂ < slope q₁ q₃ := by
      have h : orient q₁ q₂ q₃ = (q₂ 0 - q₁ 0) * (q₃ 0 - q₁ 0) * (slope q₁ q₃ - slope q₁ q₂) :=
        orient_eq_mul_slope_sub h12.ne h13.ne
      nlinarith [mul_pos (sub_pos.mpr h12) (sub_pos.mpr h13)]
    exact (orient_pos_iff_slope_lt_right h14 h13).mpr (h1.trans h2)
  have h453 : 0 < orient q₄ q₅ q₃ := by rw [orient_cycle]; exact ht3
  by_cases h4neg : orient q₁ q₅ q₄ < 0
  · have h14_lt_45 : slope q₁ q₄ < slope q₄ q₅ :=
      (orient_pos_iff_slope_lt_mid h14 h45).mp (by rw [orient_swap_right]; linarith)
    have h452_ok : 0 < orient q₄ q₅ q₂ := by
      have h2y : lineY q₁ q₄ (q₂ 0) < q₂ 1 := (orient_pos_iff_lineY_lt h14).mp h142
      have hcmp : lineY q₄ q₅ (q₂ 0) < lineY q₁ q₄ (q₂ 0) := by
        have := lineY_sub_lineY q₄ q₅ q₁ q₄ (q₂ 0) (q₄ 0)
        rw [lineY_left, lineY_right h14.ne] at this; nlinarith
      exact (orient_pos_iff_lineY_lt h45).mpr (hcmp.trans h2y)
    by_cases h3pos : 0 < orient q₁ q₅ q₃
    · have hsub := stepCase3a_sub1 h01 h12 h24 h23 h45 h35 h56 h4neg h3pos h142
        (by rw [orient_swap_right]; linarith)
        (by have : orient q₄ q₃ q₂ = -orient q₂ q₃ q₄ := by simp only [orient_eq]; ring
            linarith)
      refine { hsub with covers := fun p hp ↦ ?_ }
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      apply hsub.covers; rcases hp with rfl | rfl | rfl | rfl | rfl | rfl <;> simp
    · have h3le : orient q₁ q₅ q₃ ≤ 0 := not_lt.mp h3pos
      have h2le : orient q₁ q₅ q₂ ≤ 0 := by
        have hsl1 : slope q₁ q₂ < slope q₁ q₃ := by
          have h := orient_eq_mul_slope_sub h12.ne h13.ne
          nlinarith [mul_pos (sub_pos.mpr h12) (sub_pos.mpr h13)]
        have hsl2 : slope q₁ q₃ ≤ slope q₁ q₅ := by
          have h := orient_eq_mul_slope_sub h15.ne h13.ne
          nlinarith [mul_pos (sub_pos.mpr h15) (sub_pos.mpr h13)]
        have h := orient_eq_mul_slope_sub h15.ne h12.ne
        nlinarith [mul_pos (sub_pos.mpr h15) (sub_pos.mpr h12)]
      have hsub := stepCase1 h01 h14 h12 h23 h45 h35 h56 h24.ne' h4neg h2le h3le
        h142 h143 h452_ok h453 (by rw [orient_cycle, orient_cycle]; exact ht2.ne)
      refine { hsub with covers := fun p hp ↦ ?_ }
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      apply hsub.covers; rcases hp with rfl | rfl | rfl | rfl | rfl | rfl <;> simp
  · have h4ge : 0 ≤ orient q₁ q₅ q₄ := not_lt.mp h4neg
    have h2pos : 0 < orient q₁ q₅ q₂ := by
      have hsl1 : slope q₁ q₅ ≤ slope q₁ q₄ := by
        have h := orient_eq_mul_slope_sub h15.ne h14.ne
        nlinarith [mul_pos (sub_pos.mpr h15) (sub_pos.mpr h14)]
      have hsl2 : slope q₁ q₄ < slope q₁ q₂ := (orient_pos_iff_slope_lt_right h14 h12).mp h142
      exact (orient_pos_iff_slope_lt_right h15 h12).mpr (lt_of_le_of_lt hsl1 hsl2)
    have h3pos : 0 < orient q₁ q₅ q₃ := by
      have hsl1 : slope q₁ q₅ < slope q₁ q₂ := (orient_pos_iff_slope_lt_right h15 h12).mp h2pos
      have hsl2 : slope q₁ q₂ < slope q₁ q₃ := by
        have h := orient_eq_mul_slope_sub h12.ne h13.ne
        nlinarith [mul_pos (sub_pos.mpr h12) (sub_pos.mpr h13)]
      exact (orient_pos_iff_slope_lt_right h15 h13).mpr (hsl1.trans hsl2)
    have h132 : orient q₁ q₃ q₂ < 0 := by rw [orient_swap_right]; linarith
    have h354 : orient q₃ q₅ q₄ < 0 := by rw [orient_swap_right]; linarith
    have hsl_35_13 : slope q₃ q₅ < slope q₁ q₃ :=
      (orient_neg_iff_slope_gt_mid h13 h35).mp (by rw [orient_swap_right]; linarith)
    have h352 : orient q₃ q₅ q₂ < 0 := by
      have h2y : q₂ 1 < lineY q₁ q₃ (q₂ 0) := (orient_neg_iff_lt_lineY h13).mp h132
      have hcmp : lineY q₁ q₃ (q₂ 0) < lineY q₃ q₅ (q₂ 0) := by
        have := lineY_sub_lineY q₁ q₃ q₃ q₅ (q₂ 0) (q₃ 0)
        rw [lineY_right h13.ne, lineY_left] at this; nlinarith
      exact (orient_neg_iff_lt_lineY h35).mpr (h2y.trans hcmp)
    have h134 : orient q₁ q₃ q₄ < 0 := by
      have h4y : q₄ 1 < lineY q₃ q₅ (q₄ 0) := (orient_neg_iff_lt_lineY h35).mp h354
      have hcmp : lineY q₃ q₅ (q₄ 0) < lineY q₁ q₃ (q₄ 0) := by
        have := lineY_sub_lineY q₃ q₅ q₁ q₃ (q₃ 0) (q₄ 0)
        rw [lineY_left, lineY_right h13.ne] at this; nlinarith
      exact (orient_neg_iff_lt_lineY h13).mpr (h4y.trans hcmp)
    have hsub := stepCase1
      (l' := reflectYEquiv l') (l := reflectYEquiv q₁) (a := reflectYEquiv q₃)
      (b := reflectYEquiv q₂) (c := reflectYEquiv q₄) (r := reflectYEquiv q₅)
      (r' := reflectYEquiv q₆)
      (by simp only [reflectYEquiv_apply_zero]; linarith)
      (by simp only [reflectYEquiv_apply_zero]; linarith)
      (by simp only [reflectYEquiv_apply_zero]; linarith)
      (by simp only [reflectYEquiv_apply_zero]; linarith)
      (by simp only [reflectYEquiv_apply_zero]; linarith)
      (by simp only [reflectYEquiv_apply_zero]; linarith)
      (by simp only [reflectYEquiv_apply_zero]; linarith)
      (by simp only [reflectYEquiv_apply_zero]; linarith)
      (by rw [orient_reflectY]; linarith) (by rw [orient_reflectY]; linarith)
      (by rw [orient_reflectY]; linarith) (by rw [orient_reflectY]; linarith)
      (by rw [orient_reflectY]; linarith) (by rw [orient_reflectY]; linarith)
      (by rw [orient_reflectY]; linarith)
      (by rw [orient_reflectY, orient_swap_left, neg_neg]; exact ht2.ne)
    refine SlabStep.reflectY { hsub with covers := fun p hp ↦ ?_ }
    simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hp
    apply hsub.covers
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl <;> simp

/-- Helper for the "W"-shape (`0 < orient q₁ q₂ q₃`, `orient q₂ q₃ q₄ < 0`,
`0 < orient q₃ q₄ q₅`). -/
private noncomputable def stepW {l' q₁ q₂ q₃ q₄ q₅ q₆ q₇ : EuclideanSpace ℝ (Fin 2)}
    (h01 : l' 0 < q₁ 0) (h12 : q₁ 0 < q₂ 0) (h23 : q₂ 0 < q₃ 0)
    (h34 : q₃ 0 < q₄ 0) (h45 : q₄ 0 < q₅ 0) (h56 : q₅ 0 < q₆ 0) (h67 : q₆ 0 < q₇ 0)
    (ht1 : 0 < orient q₁ q₂ q₃) (ht2 : orient q₂ q₃ q₄ < 0) (ht3 : 0 < orient q₃ q₄ q₅) :
    Step6Or7 l' q₁ q₂ q₃ q₄ q₅ q₆ q₇ := by
  have h14 : q₁ 0 < q₄ 0 := h12.trans (h23.trans h34)
  have h24 : q₂ 0 < q₄ 0 := h23.trans h34
  have h25 : q₂ 0 < q₅ 0 := h24.trans h45
  have h15 : q₁ 0 < q₅ 0 := h14.trans h45
  by_cases h142_neg : orient q₁ q₄ q₂ < 0
  · by_cases h254_neg : orient q₂ q₅ q₄ < 0
    · have h124 : 0 < orient q₁ q₂ q₄ := by rw [orient_swap_right]; linarith
      have h245 : 0 < orient q₂ q₄ q₅ := by rw [orient_swap_right]; linarith
      have hsl_12_24 : slope q₁ q₂ < slope q₂ q₄ := (orient_pos_iff_slope_lt_mid h12 h24).mp h124
      have hsl_24_45 : slope q₂ q₄ < slope q₄ q₅ := (orient_pos_iff_slope_lt_mid h24 h45).mp h245
      have h152 : orient q₁ q₅ q₂ < 0 := by
        have h1 : lineY q₂ q₄ (q₁ 0) < q₁ 1 := by
          have := lineY_sub_lineY q₁ q₂ q₂ q₄ (q₁ 0) (q₂ 0)
          rw [lineY_left, lineY_right h12.ne, lineY_left] at this; nlinarith
        have h2 : lineY q₂ q₄ (q₅ 0) < q₅ 1 := by
          have := lineY_sub_lineY q₂ q₄ q₄ q₅ (q₄ 0) (q₅ 0)
          rw [lineY_right h24.ne, lineY_left, lineY_right h45.ne] at this; nlinarith
        have h3 : q₂ 1 < lineY q₁ q₅ (q₂ 0) := by
          have hlin1 := lineY_sub_lineY q₂ q₄ q₁ q₅ (q₁ 0) (q₂ 0)
          have hlin2 := lineY_sub_lineY q₂ q₄ q₁ q₅ (q₂ 0) (q₅ 0)
          rw [lineY_left] at hlin1; rw [lineY_right h15.ne] at hlin2
          rw [lineY_left] at hlin1 hlin2; nlinarith
        exact (orient_neg_iff_lt_lineY h15).mpr h3
      have h154 : orient q₁ q₅ q₄ < 0 := by
        have h1 : lineY q₂ q₄ (q₁ 0) < q₁ 1 := by
          have := lineY_sub_lineY q₁ q₂ q₂ q₄ (q₁ 0) (q₂ 0)
          rw [lineY_left, lineY_right h12.ne, lineY_left] at this; nlinarith
        have h2 : lineY q₂ q₄ (q₅ 0) < q₅ 1 := by
          have := lineY_sub_lineY q₂ q₄ q₄ q₅ (q₄ 0) (q₅ 0)
          rw [lineY_right h24.ne, lineY_left, lineY_right h45.ne] at this; nlinarith
        have h3 : q₄ 1 < lineY q₁ q₅ (q₄ 0) := by
          have hlin1 := lineY_sub_lineY q₂ q₄ q₁ q₅ (q₁ 0) (q₄ 0)
          have hlin2 := lineY_sub_lineY q₂ q₄ q₁ q₅ (q₄ 0) (q₅ 0)
          rw [lineY_left] at hlin1; rw [lineY_right h15.ne] at hlin2
          rw [lineY_right h24.ne] at hlin1 hlin2; nlinarith
        exact (orient_neg_iff_lt_lineY h15).mpr h3
      by_cases h3pos : 0 < orient q₁ q₅ q₃
      · have hsub := stepCase2_oppSide h01 h12 h24 h45 (h12.trans h23) (h34.trans h45) h56
          h152 h154 h3pos h124 h245
        refine .six { hsub with covers := fun p hp ↦ ?_ }
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
        apply hsub.covers; rcases hp with rfl | rfl | rfl | rfl | rfl | rfl <;> simp
      · exact stepCase3b h01 h12 h24 h45 (h12.trans h23) (h34.trans h45) h34.ne h56 h67
          h152 h154 (not_lt.mp h3pos) h124 h245 ht1
          (by rw [orient_swap_right]; linarith) (by rw [orient_cycle]; exact ht3)
    · by_cases h254_zero : orient q₂ q₅ q₄ = 0
      · have h3ne : orient q₂ q₅ q₃ ≠ 0 := by
          intro h0
          have h4y : q₄ 1 = lineY q₂ q₅ (q₄ 0) := (orient_zero_iff_eq_lineY h25.ne).mp h254_zero
          have h3y : q₃ 1 = lineY q₂ q₅ (q₃ 0) := (orient_zero_iff_eq_lineY h25.ne).mp h0
          have : orient q₂ q₃ q₄ = 0 := by
            have d1 : q₅ 0 - q₂ 0 ≠ 0 := by linarith
            simp only [orient_eq, lineY_eq, slope_eq] at h4y h3y ⊢
            field_simp [d1] at h4y h3y ⊢; nlinarith
          linarith
        by_cases h3neg : orient q₂ q₅ q₃ < 0
        · have hsub := stepCol_124_pos
            (l' := reflectXEquiv (reflectYEquiv q₆)) (q₁ := reflectXEquiv (reflectYEquiv q₅))
            (q₂ := reflectXEquiv (reflectYEquiv q₄)) (q₃ := reflectXEquiv (reflectYEquiv q₃))
            (q₄ := reflectXEquiv (reflectYEquiv q₂)) (q₅ := reflectXEquiv (reflectYEquiv q₁))
            (q₆ := reflectXEquiv (reflectYEquiv l'))
            (by simp only [reflectXEquiv_apply_zero, reflectYEquiv_apply_zero]; linarith)
            (by simp only [reflectXEquiv_apply_zero, reflectYEquiv_apply_zero]; linarith)
            (by simp only [reflectXEquiv_apply_zero, reflectYEquiv_apply_zero]; linarith)
            (by simp only [reflectXEquiv_apply_zero, reflectYEquiv_apply_zero]; linarith)
            (by simp only [reflectXEquiv_apply_zero, reflectYEquiv_apply_zero]; linarith)
            (by simp only [reflectXEquiv_apply_zero, reflectYEquiv_apply_zero]; linarith)
            (by rw [orient_reflectX, orient_reflectY, orient_swap_left]; simp [h254_zero])
            (by rw [orient_reflectX, orient_reflectY, orient_swap_left]; linarith)
            (by rw [orient_reflectX, orient_reflectY, neg_neg,
              orient_swap_outer]; exact neg_ne_zero.mpr ht1.ne')
          exact .six (SlabStep.reflectY (SlabStep.reflectX_of hsub (fun p hp ↦ by
            simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil,
              or_false] at hp
            rcases hp with rfl | rfl | rfl | rfl | rfl | rfl <;> simp)))
        · have h3pos : 0 < orient q₂ q₅ q₃ := lt_of_le_of_ne (not_lt.mp h3neg) h3ne.symm
          have hsub := stepCol_124_pos
            (l' := reflectXEquiv q₆) (q₁ := reflectXEquiv q₅) (q₂ := reflectXEquiv q₄)
            (q₃ := reflectXEquiv q₃) (q₄ := reflectXEquiv q₂) (q₅ := reflectXEquiv q₁)
            (q₆ := reflectXEquiv l')
            (by simp only [reflectXEquiv_apply_zero]; linarith)
            (by simp only [reflectXEquiv_apply_zero]; linarith)
            (by simp only [reflectXEquiv_apply_zero]; linarith)
            (by simp only [reflectXEquiv_apply_zero]; linarith)
            (by simp only [reflectXEquiv_apply_zero]; linarith)
            (by simp only [reflectXEquiv_apply_zero]; linarith)
            (by rw [orient_reflectX, orient_swap_left]; simpa using h254_zero)
            (by rw [orient_reflectX, orient_swap_left]; linarith)
            (by rw [orient_reflectX, orient_swap_outer, neg_neg]; exact ht1.ne')
          exact .six (SlabStep.reflectX_of hsub (fun p hp ↦ by
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
            rcases hp with rfl | rfl | rfl | rfl | rfl | rfl <;> simp))
      · have h254_pos : 0 < orient q₂ q₅ q₄ :=
          lt_of_le_of_ne (not_lt.mp h254_neg) (Ne.symm h254_zero)
        have hsub := stepW_leftHigh
          (l' := reflectXEquiv q₆) (q₁ := reflectXEquiv q₅) (q₂ := reflectXEquiv q₄)
          (q₃ := reflectXEquiv q₃) (q₄ := reflectXEquiv q₂) (q₅ := reflectXEquiv q₁)
          (q₆ := reflectXEquiv l')
          (by simp only [reflectXEquiv_apply_zero]; linarith)
          (by simp only [reflectXEquiv_apply_zero]; linarith)
          (by simp only [reflectXEquiv_apply_zero]; linarith)
          (by simp only [reflectXEquiv_apply_zero]; linarith)
          (by simp only [reflectXEquiv_apply_zero]; linarith)
          (by simp only [reflectXEquiv_apply_zero]; linarith)
          (by rw [orient_reflectX, orient_swap_outer, neg_neg]; exact ht3)
          (by rw [orient_reflectX, orient_swap_outer, neg_neg]; exact ht2)
          (by rw [orient_reflectX, orient_swap_outer, neg_neg]; exact ht1)
          (by rw [orient_reflectX, orient_swap_left, neg_neg]; exact h254_pos)
        exact .six (SlabStep.reflectX_of hsub (fun p hp ↦ by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
          rcases hp with rfl | rfl | rfl | rfl | rfl | rfl <;> simp))
  · by_cases h142_zero : orient q₁ q₄ q₂ = 0
    · have h3ne : orient q₁ q₄ q₃ ≠ 0 := by
        intro h0
        have h2y : q₂ 1 = lineY q₁ q₄ (q₂ 0) := (orient_zero_iff_eq_lineY h14.ne).mp h142_zero
        have h3y : q₃ 1 = lineY q₁ q₄ (q₃ 0) := (orient_zero_iff_eq_lineY h14.ne).mp h0
        have : orient q₁ q₂ q₃ = 0 := by
          have d1 : q₄ 0 - q₁ 0 ≠ 0 := by linarith
          simp only [orient_eq, lineY_eq, slope_eq] at h2y h3y ⊢
          field_simp [d1] at h2y h3y ⊢; nlinarith
        linarith
      by_cases h3neg : orient q₁ q₄ q₃ < 0
      · have hsub := stepCol_124_pos
          (l' := reflectYEquiv l') (q₁ := reflectYEquiv q₁) (q₂ := reflectYEquiv q₂)
          (q₃ := reflectYEquiv q₃) (q₄ := reflectYEquiv q₄) (q₅ := reflectYEquiv q₅)
          (q₆ := reflectYEquiv q₆)
          (by simp only [reflectYEquiv_apply_zero]; linarith)
          (by simp only [reflectYEquiv_apply_zero]; linarith)
          (by simp only [reflectYEquiv_apply_zero]; linarith)
          (by simp only [reflectYEquiv_apply_zero]; linarith)
          (by simp only [reflectYEquiv_apply_zero]; linarith)
          (by simp only [reflectYEquiv_apply_zero]; linarith)
          (by rw [orient_reflectY]; simp [h142_zero])
          (by rw [orient_reflectY]; linarith)
          (by rw [orient_reflectY]; exact neg_ne_zero.mpr ht3.ne')
        exact .six (SlabStep.reflectY hsub)
      · have h3pos : 0 < orient q₁ q₄ q₃ := lt_of_le_of_ne (not_lt.mp h3neg) h3ne.symm
        exact .six (stepCol_124_pos h01 h12 h23 h34 h45 h56 h142_zero h3pos ht3.ne')
    · have h142_pos : 0 < orient q₁ q₄ q₂ :=
        lt_of_le_of_ne (not_lt.mp h142_neg) (Ne.symm h142_zero)
      exact .six (stepW_leftHigh h01 h12 h23 h34 h45 h56 ht1 ht2 ht3 h142_pos)

/-- Master intermediate iteration (`main.tex:238-404`): for ANY 8 points
`l' < q₁ < q₂ < q₃ < q₄ < q₅ < q₆ < q₇` with strictly increasing `x`-coordinates (no general
position assumption required), constructs either a 5-segment `SlabStep` covering `[q₁, …, q₆]`
ending at `q₆` or a 6-segment `SlabStep` covering `[q₁, …, q₇]` ending at `q₇`. -/
noncomputable def intermediateStep {l' q₁ q₂ q₃ q₄ q₅ q₆ q₇ : EuclideanSpace ℝ (Fin 2)}
    (h01 : l' 0 < q₁ 0) (h12 : q₁ 0 < q₂ 0) (h23 : q₂ 0 < q₃ 0)
    (h34 : q₃ 0 < q₄ 0) (h45 : q₄ 0 < q₅ 0) (h56 : q₅ 0 < q₆ 0) (h67 : q₆ 0 < q₇ 0) :
    Step6Or7 l' q₁ q₂ q₃ q₄ q₅ q₆ q₇ := by
  by_cases ht1_neg : orient q₁ q₂ q₃ < 0
  · by_cases ht2_neg : orient q₂ q₃ q₄ < 0
    · have hsub := stepCase2_sameSide
        (l' := reflectYEquiv l') (l := reflectYEquiv q₁) (a := reflectYEquiv q₂)
        (b := reflectYEquiv q₃) (c := reflectYEquiv q₄) (r := reflectYEquiv q₅)
        (r' := reflectYEquiv q₆)
        (by simp only [reflectYEquiv_apply_zero]; linarith)
        (by simp only [reflectYEquiv_apply_zero]; linarith)
        (by simp only [reflectYEquiv_apply_zero]; linarith)
        (by simp only [reflectYEquiv_apply_zero]; linarith)
        (by simp only [reflectYEquiv_apply_zero]; linarith)
        (by simp only [reflectYEquiv_apply_zero]; linarith)
        (by rw [orient_reflectY]; linarith) (by rw [orient_reflectY]; linarith)
      exact .six (SlabStep.reflectY hsub)
    · by_cases ht2_zero : orient q₂ q₃ q₄ = 0
      · exact .six (stepCol_234 h01 h12 h23 h34 h45 h56 ht2_zero)
      · have ht2_pos : 0 < orient q₂ q₃ q₄ := lt_of_le_of_ne (not_lt.mp ht2_neg) (Ne.symm ht2_zero)
        by_cases ht3_neg : orient q₃ q₄ q₅ < 0
        · exact Step6Or7.reflectY (stepW
            (l' := reflectYEquiv l') (q₁ := reflectYEquiv q₁) (q₂ := reflectYEquiv q₂)
            (q₃ := reflectYEquiv q₃) (q₄ := reflectYEquiv q₄) (q₅ := reflectYEquiv q₅)
            (q₆ := reflectYEquiv q₆) (q₇ := reflectYEquiv q₇)
            (by simp only [reflectYEquiv_apply_zero]; linarith)
            (by simp only [reflectYEquiv_apply_zero]; linarith)
            (by simp only [reflectYEquiv_apply_zero]; linarith)
            (by simp only [reflectYEquiv_apply_zero]; linarith)
            (by simp only [reflectYEquiv_apply_zero]; linarith)
            (by simp only [reflectYEquiv_apply_zero]; linarith)
            (by simp only [reflectYEquiv_apply_zero]; linarith)
            (by rw [orient_reflectY]; linarith) (by rw [orient_reflectY]; linarith)
            (by rw [orient_reflectY]; linarith))
        · by_cases ht3_zero : orient q₃ q₄ q₅ = 0
          · exact .six (stepCol_345 h01 h12 h23 h34 h45 h56 ht3_zero)
          · have ht3_pos : 0 < orient q₃ q₄ q₅ :=
              lt_of_le_of_ne (not_lt.mp ht3_neg) (Ne.symm ht3_zero)
            have hsub := stepCase2_sameSide
              (l' := reflectXEquiv q₆) (l := reflectXEquiv q₅) (a := reflectXEquiv q₄)
              (b := reflectXEquiv q₃) (c := reflectXEquiv q₂) (r := reflectXEquiv q₁)
              (r' := reflectXEquiv l')
              (by simp only [reflectXEquiv_apply_zero]; linarith)
              (by simp only [reflectXEquiv_apply_zero]; linarith)
              (by simp only [reflectXEquiv_apply_zero]; linarith)
              (by simp only [reflectXEquiv_apply_zero]; linarith)
              (by simp only [reflectXEquiv_apply_zero]; linarith)
              (by simp only [reflectXEquiv_apply_zero]; linarith)
              (by rw [orient_reflectX, orient_swap_outer, neg_neg]; exact ht3_pos)
              (by rw [orient_reflectX, orient_swap_outer, neg_neg]; exact ht2_pos)
            exact .six (SlabStep.reflectX_of hsub (fun p hp ↦ by
              simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
              rcases hp with rfl | rfl | rfl | rfl | rfl | rfl <;> simp))
  · by_cases ht1_zero : orient q₁ q₂ q₃ = 0
    · exact .six (stepCol_123 h01 h12 h23 h34 h45 h56 ht1_zero)
    · have ht1_pos : 0 < orient q₁ q₂ q₃ := lt_of_le_of_ne (not_lt.mp ht1_neg) (Ne.symm ht1_zero)
      by_cases ht2_neg : orient q₂ q₃ q₄ < 0
      · by_cases ht3_neg : orient q₃ q₄ q₅ < 0
        · have hsub := stepCase2_sameSide
            (l' := reflectXEquiv (reflectYEquiv q₆)) (l := reflectXEquiv (reflectYEquiv q₅))
            (a := reflectXEquiv (reflectYEquiv q₄)) (b := reflectXEquiv (reflectYEquiv q₃))
            (c := reflectXEquiv (reflectYEquiv q₂)) (r := reflectXEquiv (reflectYEquiv q₁))
            (r' := reflectXEquiv (reflectYEquiv l'))
            (by simp only [reflectXEquiv_apply_zero, reflectYEquiv_apply_zero]; linarith)
            (by simp only [reflectXEquiv_apply_zero, reflectYEquiv_apply_zero]; linarith)
            (by simp only [reflectXEquiv_apply_zero, reflectYEquiv_apply_zero]; linarith)
            (by simp only [reflectXEquiv_apply_zero, reflectYEquiv_apply_zero]; linarith)
            (by simp only [reflectXEquiv_apply_zero, reflectYEquiv_apply_zero]; linarith)
            (by simp only [reflectXEquiv_apply_zero, reflectYEquiv_apply_zero]; linarith)
            (by rw [orient_reflectX, orient_reflectY, neg_neg, orient_swap_outer]; linarith)
            (by rw [orient_reflectX, orient_reflectY, neg_neg, orient_swap_outer]; linarith)
          exact .six (SlabStep.reflectY (SlabStep.reflectX_of hsub (fun p hp ↦ by
            simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil,
              or_false] at hp
            rcases hp with rfl | rfl | rfl | rfl | rfl | rfl <;> simp)))
        · by_cases ht3_zero : orient q₃ q₄ q₅ = 0
          · exact .six (stepCol_345 h01 h12 h23 h34 h45 h56 ht3_zero)
          · have ht3_pos : 0 < orient q₃ q₄ q₅ :=
              lt_of_le_of_ne (not_lt.mp ht3_neg) (Ne.symm ht3_zero)
            exact stepW h01 h12 h23 h34 h45 h56 h67 ht1_pos ht2_neg ht3_pos
      · by_cases ht2_zero : orient q₂ q₃ q₄ = 0
        · exact .six (stepCol_234 h01 h12 h23 h34 h45 h56 ht2_zero)
        · have ht2_pos : 0 < orient q₂ q₃ q₄ :=
            lt_of_le_of_ne (not_lt.mp ht2_neg) (Ne.symm ht2_zero)
          exact .six (stepCase2_sameSide h01 h12 h23 h34 h45 h56 ht1_pos ht2_pos)

end Papers.arxiv_2507_06477
