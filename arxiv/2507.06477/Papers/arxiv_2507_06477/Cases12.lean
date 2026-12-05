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

public import Papers.arxiv_2507_06477.Geometry

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Plane Covering Paths: Case 1, Case 2, and Collinear Steps

Constructive 5-segment `SlabStep` proofs covering 6 newly scanned points for:
- **Case 1** (`main.tex:246-273`): `CH(S)` is a triangle `△(a, l, r)` (including degenerate cases
  where one of `b, c` lies on `openSegment ℝ l r` or `ℓ(b, c)` passes through `l` or `r`).
- **Case 2** (`main.tex:277-290`): `CH(S)` is a convex pentagon (same-side and opposite-side
  subcases, including `l' ∈ ℓ(l, c)` or `r' ∈ ℓ(r, c)`).
- **Collinear fast-paths**: consecutive collinear triples, `(q₁, q₂, q₄)` / `(q₂, q₄, q₅)`,
  `(q₁, q₃, q₅)` with opposite-side points, and simultaneous `(q₁, q₂, q₅)` & `(q₁, q₃, q₄)`.
-/

public section

namespace Papers.arxiv_2507_06477

open EuclideanGeometry

/-! ### Auxiliary Segment and Intersection Helpers -/

private theorem mem_segment_of_lineMap_gt_one {a b : EuclideanSpace ℝ (Fin 2)} {t : ℝ}
    (ht : 1 < t) : b ∈ segment ℝ a (AffineMap.lineMap a b t) := by
  have ht0 : 0 < t := by linarith
  refine ⟨1 - t⁻¹, t⁻¹, sub_nonneg.mpr (inv_le_one_of_one_le₀ ht.le),
    inv_nonneg.mpr ht0.le, by ring, ?_⟩
  rw [point2_ext_iff]
  constructor <;>
    · simp only [AffineMap.lineMap_apply_module, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      field_simp [ht0.ne']; ring

private theorem lineInter_eq_lineMap_right {a b c d : EuclideanSpace ℝ (Fin 2)}
    (hne : orient c d a ≠ orient c d b) :
    lineInter a b c d =
      AffineMap.lineMap c d (orient a b c / (orient a b c - orient a b d)) := by
  have hden : orient c d a - orient c d b ≠ 0 := sub_ne_zero.mpr hne
  have hden_eq : orient a b c - orient a b d = -(orient c d a - orient c d b) := by
    simp only [orient_eq]; ring
  have hden2 : orient a b c - orient a b d ≠ 0 := by rw [hden_eq]; exact neg_ne_zero.mpr hden
  rw [point2_ext_iff]
  constructor <;>
    · simp only [lineInter_eq, AffineMap.lineMap_apply_module, PiLp.add_apply, PiLp.smul_apply,
        smul_eq_mul]
      field_simp [hden, hden2]
      simp only [orient_eq]
      ring

private theorem mem_support_mk_vertex {vs : List (EuclideanSpace ℝ (Fin 2))}
    (hne : vs ≠ []) (hlen : 2 ≤ vs.length) {p : EuclideanSpace ℝ (Fin 2)} (hp : p ∈ vs) :
    p ∈ (PolygonalPath.mk vs hne).support :=
  PolygonalPath.vertex_mem_support (γ :=
    ⟨vs, hne⟩) (by simp only [PolygonalPath.numSegments_mk]; omega) hp

private theorem mem_support_mk_seg {vs : List (EuclideanSpace ℝ (Fin 2))}
    (hne : vs ≠ []) (i : ℕ) (hi : i < vs.length - 1) {p : EuclideanSpace ℝ (Fin 2)}
    (hp : p ∈ segment ℝ (vs[i]'(by omega)) (vs[i + 1]'(by omega))) :
    p ∈ (PolygonalPath.mk vs hne).support := by
  rw [PolygonalPath.mem_support_iff]
  exact ⟨i, by simpa using hi, hp⟩

/-- Build a 5-segment strictly `x`-monotone `SlabStep` from 6 vertices `[v₀, …, v₅]`. -/
def xMonoSlabStep5 {v₀ v₁ v₂ v₃ v₄ v₅ : EuclideanSpace ℝ (Fin 2)}
    (h01 : v₀ 0 < v₁ 0) (h12 : v₁ 0 < v₂ 0) (h23 : v₂ 0 < v₃ 0)
    (h34 : v₃ 0 < v₄ 0) (h45 : v₄ 0 < v₅ 0)
    {pts : List (EuclideanSpace ℝ (Fin 2))}
    (hcov : ∀ p ∈ pts,
      p ∈ (PolygonalPath.mk [v₀, v₁, v₂, v₃, v₄, v₅] (List.cons_ne_nil _ _)).support) :
    SlabStep 5 v₀ v₅ pts := by
  have hstep := xMonotoneSlabStep [v₀, v₁, v₂, v₃, v₄, v₅] (by simp) (by
    intro i j hi hj hij
    simp only [List.length_cons, List.length_nil] at hi hj
    interval_cases i <;> interval_cases j <;> first
      | omega
      | (simp only [List.getElem_cons_zero, List.getElem_cons_succ]; linarith)) hcov
  simpa using hstep

/-! ### Case 1: Convex Hull of `S = {l, a, b, c, r}` Has 3 Vertices -/

private theorem plucker_case1 (l a b c r : EuclideanSpace ℝ (Fin 2)) :
    (-orient l r a) * (orient a c l - orient a c b) =
      orient l a c * (-orient l r b + orient l a b) + orient l a b * orient a r c := by
  have hpoly : ∀ ax ay bx by_ cx cy rx ry : ℝ,
      (ax * ry - ay * rx) * ((cx - ax) * (-by_) - (cy - ay) * (-bx)) =
        (ax * cy - ay * cx) * (bx * ry - by_ * rx + (ax * by_ - ay * bx)) +
          (ax * by_ - ay * bx) * ((rx - ax) * (cy - ay) - (ry - ay) * (cx - ax)) := by
    intros; ring
  have h1 : -orient l r a = (a 0 - l 0) * (r 1 - l 1) - (a 1 - l 1) * (r 0 - l 0) := by
    simp only [orient_eq]; ring
  have h2 : orient a c l - orient a c b =
      ((c 0 - l 0) - (a 0 - l 0)) * (-(b 1 - l 1)) -
        ((c 1 - l 1) - (a 1 - l 1)) * (-(b 0 - l 0)) := by
    simp only [orient_eq]; ring
  have h3 : orient l a c = (a 0 - l 0) * (c 1 - l 1) - (a 1 - l 1) * (c 0 - l 0) :=
    orient_eq l a c
  have h4 : -orient l r b = (b 0 - l 0) * (r 1 - l 1) - (b 1 - l 1) * (r 0 - l 0) := by
    simp only [orient_eq]; ring
  have h5 : orient l a b = (a 0 - l 0) * (b 1 - l 1) - (a 1 - l 1) * (b 0 - l 0) :=
    orient_eq l a b
  have h6 : orient a r c =
      ((r 0 - l 0) - (a 0 - l 0)) * ((c 1 - l 1) - (a 1 - l 1)) -
        ((r 1 - l 1) - (a 1 - l 1)) * ((c 0 - l 0) - (a 0 - l 0)) := by
    simp only [orient_eq]; ring
  rw [h1, h2, h3, h4, h5, h6]
  exact hpoly _ _ _ _ _ _ _ _

/-- Case 1, subcase 1 (`main.tex:253`, Figure 2(a)): `a` is below `ℓ(l, r)`, `b, c` lie in
`△(a, l, r)` strictly above `la` and `ar`, and `ℓ(b, c)` separates `r` from `{l, a}` with
`orient b c l < 0`, `orient b c a < 0`, `0 < orient b c r`. Path: `(l', l, x, a, r, r')` where
`x = lineInter l b a c`. -/
noncomputable def stepCase1_sub1 {l' l a b c r r' : EuclideanSpace ℝ (Fin 2)}
    (hl'l : l' 0 < l 0) (hla : l 0 < a 0) (hlb : l 0 < b 0) (hlc : l 0 < c 0)
    (har : a 0 < r 0) (hbr : b 0 < r 0) (hcr : c 0 < r 0) (hrr' : r 0 < r' 0)
    (hlra : orient l r a < 0) (hlrb : orient l r b ≤ 0) (hlrc : orient l r c ≤ 0)
    (hlab : 0 < orient l a b) (hlac : 0 < orient l a c)
    (harb : 0 < orient a r b) (harc : 0 < orient a r c)
    (hbcl : orient b c l < 0) (hbca : orient b c a < 0) :
    SlabStep 5 l' r' [l, a, b, c, r, r'] := by
  let x := lineInter l b a c
  have hd_id := plucker_case1 l a b c r
  have hd_pos : 0 < orient a c l - orient a c b := by
    nlinarith only [hlra, hlrb, hlab, hlac, harc, hd_id]
  have hacl : 0 < orient a c l := by rw [orient_cycle]; exact hlac
  have hacb : 0 < orient a c b := by rw [orient_swap_outer]; linarith only [hbca]
  have ht_gt : 1 < orient a c l / (orient a c l - orient a c b) := by
    rw [one_lt_div hd_pos]; linarith only [hacb]
  have hx_eq_right : x = AffineMap.lineMap a c (orient l b a / (orient l b a - orient l b c)) :=
    lineInter_eq_lineMap_right (sub_ne_zero.mp hd_pos.ne')
  have hs_den : orient l b a - orient l b c < 0 := by
    have : orient l b a - orient l b c = -(orient a c l - orient a c b) := by
      simp only [orient_eq]; ring
    linarith only [hd_pos, this]
  have hlba : orient l b a < 0 := by rw [orient_swap_right]; linarith only [hlab]
  have hlbc : orient l b c < 0 := by rw [← orient_cycle]; exact hbcl
  have hs_gt : 1 < orient l b a / (orient l b a - orient l b c) := by
    rw [one_lt_div_of_neg hs_den]; linarith only [hlbc]
  have hbx : b ∈ segment ℝ l x := by
    dsimp only [x]; rw [lineInter_eq]; exact mem_segment_of_lineMap_gt_one ht_gt
  have hcx : c ∈ segment ℝ a x := hx_eq_right ▸ mem_segment_of_lineMap_gt_one hs_gt
  have hlax : 0 < orient l a x := by
    dsimp only [x]
    rw [lineInter_eq, orient_lineMap, orient_self_mid, mul_zero, zero_add]
    exact mul_pos (by linarith only [ht_gt]) hlab
  have hlrx : orient l r x ≤ 0 := by
    dsimp only [x]
    rw [lineInter_eq, orient_lineMap, orient_self_mid, mul_zero, zero_add]
    exact mul_nonpos_of_nonneg_of_nonpos (by linarith only [ht_gt]) hlrb
  have harx : 0 < orient a r x := by
    rw [hx_eq_right, orient_lineMap, orient_self_mid, mul_zero, zero_add]
    exact mul_pos (by linarith only [hs_gt]) harc
  have hlx0 : l 0 < x 0 := by
    dsimp only [x]
    rw [lineInter_eq]
    simp only [AffineMap.lineMap_apply_module, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    nlinarith only [hlb, ht_gt]
  have hlr : l 0 < r 0 := hla.trans har
  have hxr0 : x 0 < r 0 := by
    have h1 : x 1 ≤ lineY l r (x 0) := by
      have hfac := orient_eq_mul_sub_lineY hlr.ne x
      nlinarith only [hlr, hlrx, hfac]
    have h2 : lineY a r (x 0) < x 1 := (orient_pos_iff_lineY_lt har).mp harx
    have hsl : slope l r < slope a r := by
      have hpos : 0 < orient l a r := by rw [orient_swap_right]; linarith only [hlra]
      have h2' : orient l a r = (r 0 - l 0) * (r 0 - a 0) * (slope a r - slope l r) := by
        have d1 : r 0 - l 0 ≠ 0 := sub_ne_zero.mpr hlr.ne'
        have d2 : r 0 - a 0 ≠ 0 := sub_ne_zero.mpr har.ne'
        simp only [orient_eq, slope_eq]; field_simp [d1, d2]; ring
      have hmul : 0 < (r 0 - l 0) * (r 0 - a 0) := mul_pos (sub_pos.mpr hlr) (sub_pos.mpr har)
      nlinarith only [hpos, h2', hmul]
    have hdiff := lineY_sub_lineY l r a r (x 0) (r 0)
    rw [lineY_right hlr.ne, lineY_right har.ne] at hdiff
    nlinarith only [h1, h2, hsl, hdiff]
  have hl'r0 : l' 0 < r' 0 := (hl'l.trans hlr).trans hrr'
  have hnc : (PolygonalPath.mk [l', l, x, a, r, r'] (List.cons_ne_nil _ _)).IsNoncrossing := by
    apply isNoncrossing_path5
    · exact ne_of_x_lt hl'l
    · exact ne_of_x_lt (hl'l.trans hlx0)
    · exact ne_of_x_lt (hl'l.trans hla)
    · exact ne_of_x_lt (hl'l.trans hlr)
    · exact ne_of_x_lt hl'r0
    · exact ne_of_x_lt hlx0
    · exact ne_of_x_lt hla
    · exact ne_of_x_lt hlr
    · exact ne_of_x_lt (hlr.trans hrr')
    · exact ne_of_orient_ne (p := l) (q := a) (by simp [hlax.ne'])
    · exact ne_of_x_lt hxr0
    · exact ne_of_x_lt (hxr0.trans hrr')
    · exact ne_of_x_lt har
    · exact ne_of_x_lt (har.trans hrr')
    · exact ne_of_x_lt hrr'
    · exact segmentsNoncrossing_of_shared_x hl'l hlx0
    · exact segmentsNoncrossing_of_x_lt
        (by apply max_lt <;> apply lt_min <;> linarith only [hl'l, hlx0, hla])
    · exact segmentsNoncrossing_of_x_lt
        (by apply max_lt <;> apply lt_min <;> linarith only [hl'l, hla, har])
    · exact segmentsNoncrossing_of_x_lt
        (by apply max_lt <;> apply lt_min <;> linarith only [hl'l, hlr, hrr'])
    · exact segmentsNoncrossing_of_shared_orient (by rw [orient_swap_right]; linarith only [hlax])
    · exact segmentsNoncrossing_of_orient_pos_nonpos (p := a) (q := r)
        (by rw [orient_cycle, orient_swap_right]; linarith only [hlra]) harx (by simp) (by simp)
    · exact segmentsNoncrossing_of_x_lt
        (by apply max_lt <;> apply lt_min <;> linarith only [hlr, hxr0, hrr'])
    · exact segmentsNoncrossing_of_shared_orient (by rw [← orient_cycle]; linarith only [harx])
    · exact segmentsNoncrossing_of_x_lt
        (by apply max_lt <;> apply lt_min <;> linarith only [hxr0, har, hrr'])
    · exact segmentsNoncrossing_of_shared_x har hrr'
  refine mkSlabStep5 hnc hl'l (hl'l.trans hlx0) (hl'l.trans hla) (hl'l.trans hlr) hl'r0
    (hlr.trans hrr') (hxr0.trans hrr') (har.trans hrr') hrr' ?_
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl
  · exact mem_support_mk_vertex _ (by simp) (by simp)
  · exact mem_support_mk_vertex _ (by simp) (by simp)
  · exact mem_support_mk_seg _ 1 (by simp) hbx
  · exact mem_support_mk_seg _ 2 (by simp) (by rw [segment_symm]; exact hcx)
  · exact mem_support_mk_vertex _ (by simp) (by simp)
  · exact mem_support_mk_vertex _ (by simp) (by simp)

/-- Case 1, subcase 2 (`main.tex:267`): `ℓ(b, c)` separates `l` from `{a, r}` (horizontal mirror of
`stepCase1_sub1`). -/
noncomputable def stepCase1_sub2 {l' l a b c r r' : EuclideanSpace ℝ (Fin 2)}
    (hl'l : l' 0 < l 0) (hla : l 0 < a 0) (hlb : l 0 < b 0) (hlc : l 0 < c 0)
    (har : a 0 < r 0) (hbr : b 0 < r 0) (hcr : c 0 < r 0) (hrr' : r 0 < r' 0)
    (hlra : orient l r a < 0) (hlrb : orient l r b ≤ 0) (hlrc : orient l r c ≤ 0)
    (hlab : 0 < orient l a b) (hlac : 0 < orient l a c)
    (harb : 0 < orient a r b) (harc : 0 < orient a r c)
    (hbcr : orient b c r < 0) (hbca : orient b c a < 0) :
    SlabStep 5 l' r' [l, a, b, c, r, r'] := by
  have hsub := stepCase1_sub1
    (l' := reflectXEquiv r') (l := reflectXEquiv r) (a := reflectXEquiv a)
    (b := reflectXEquiv c) (c := reflectXEquiv b) (r := reflectXEquiv l) (r' := reflectXEquiv l')
    (by simp only [reflectXEquiv_apply_zero]; linarith)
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
    (by rw [orient_reflectX, orient_swap_left]; linarith)
    (by rw [orient_reflectX, orient_swap_left]; linarith)
    (by rw [orient_reflectX, orient_swap_left]; linarith)
    (by rw [orient_reflectX, orient_swap_left]; linarith)
    (by rw [orient_reflectX, orient_swap_left]; linarith)
    (by rw [orient_reflectX, orient_swap_left]; linarith)
  refine SlabStep.reflectX_of hsub (fun p hp ↦ by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl <;> simp)

/-- Degenerate Case 1: `orient b c l = 0` with `b 0 < c 0` (so `b ∈ segment ℝ l c`).
Path: `(l', l, c, a, r, r')`. -/
noncomputable def stepCase1_colLeft {l' l a b c r r' : EuclideanSpace ℝ (Fin 2)}
    (hl'l : l' 0 < l 0) (hla : l 0 < a 0) (hlb : l 0 < b 0) (hbc : b 0 < c 0)
    (har : a 0 < r 0) (hcr : c 0 < r 0) (hrr' : r 0 < r' 0)
    (hlra : orient l r a < 0) (harc : 0 < orient a r c)
    (hbcl : orient b c l = 0) (hbca : orient b c a ≠ 0) :
    SlabStep 5 l' r' [l, a, b, c, r, r'] := by
  have hlc : l 0 < c 0 := hlb.trans hbc
  have hlcb : orient l c b = 0 := by rw [orient_swap_outer, hbcl, neg_zero]
  have hb_seg : b ∈ segment ℝ l c := mem_segment_of_orient_zero hlc hlcb hlb.le hbc.le
  have hlca : orient l c a ≠ 0 := by
    intro h0
    apply hbca
    have h1 : l 1 = lineY b c (l 0) := (orient_zero_iff_eq_lineY hbc.ne).mp hbcl
    have h2 : a 1 = lineY l c (a 0) := (orient_zero_iff_eq_lineY hlc.ne).mp h0
    have h3 : lineY l c (a 0) = lineY b c (a 0) := by
      have d1 : c 0 - b 0 ≠ 0 := by linarith
      have d2 : c 0 - l 0 ≠ 0 := by linarith
      simp only [lineY_eq, slope_eq] at h1 ⊢
      field_simp [d1, d2] at h1 ⊢
      nlinarith
    rw [orient_zero_iff_eq_lineY hbc.ne, h2, h3]
  have hnc : (PolygonalPath.mk [l', l, c, a, r, r'] (List.cons_ne_nil _ _)).IsNoncrossing := by
    apply isNoncrossing_path5
    · exact ne_of_x_lt hl'l
    · exact ne_of_x_lt (hl'l.trans hlc)
    · exact ne_of_x_lt (hl'l.trans hla)
    · exact ne_of_x_lt (by linarith)
    · exact ne_of_x_lt (by linarith)
    · exact ne_of_x_lt hlc
    · exact ne_of_x_lt hla
    · exact ne_of_x_lt (by linarith)
    · exact ne_of_x_lt (by linarith)
    · exact ne_of_orient_ne (p := l) (q := c) (by simp [hlca.symm])
    · exact ne_of_x_lt hcr
    · exact ne_of_x_lt (hcr.trans hrr')
    · exact ne_of_x_lt har
    · exact ne_of_x_lt (har.trans hrr')
    · exact ne_of_x_lt hrr'
    · exact segmentsNoncrossing_of_shared_x hl'l hlc
    · exact segmentsNoncrossing_of_x_lt (by apply max_lt <;> apply lt_min <;> linarith)
    · exact segmentsNoncrossing_of_x_lt (by apply max_lt <;> apply lt_min <;> linarith)
    · exact segmentsNoncrossing_of_x_lt (by apply max_lt <;> apply lt_min <;> linarith)
    · exact segmentsNoncrossing_of_shared_orient hlca
    · exact segmentsNoncrossing_of_orient_pos_nonpos (p := a) (q := r)
        (by rw [orient_cycle, orient_swap_right]; linarith) harc (by simp) (by simp)
    · exact segmentsNoncrossing_of_x_lt (by apply max_lt <;> apply lt_min <;> linarith)
    · exact segmentsNoncrossing_of_shared_orient (by rw [← orient_cycle]; linarith)
    · exact segmentsNoncrossing_of_x_lt (by apply max_lt <;> apply lt_min <;> linarith)
    · exact segmentsNoncrossing_of_shared_x har hrr'
  refine mkSlabStep5 hnc hl'l (hl'l.trans hlc) (hl'l.trans hla) (by linarith) (by linarith)
    (by linarith) (hcr.trans hrr') (har.trans hrr') hrr' ?_
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl
  · exact mem_support_mk_vertex _ (by simp) (by simp)
  · exact mem_support_mk_vertex _ (by simp) (by simp)
  · exact mem_support_mk_seg _ 1 (by simp) hb_seg
  · exact mem_support_mk_vertex _ (by simp) (by simp)
  · exact mem_support_mk_vertex _ (by simp) (by simp)
  · exact mem_support_mk_vertex _ (by simp) (by simp)

/-- Case 1, subcase 3 (left branch, `main.tex:269-272`, Figure 2(b)–(c)): `b 0 < c 0`, `b 0 < a 0`,
and `ℓ(b, c)` separates `a` from `{l, r}` (`0 < orient b c l`, `0 < orient b c r`,
`orient b c a < 0`). -/
noncomputable def stepCase1_sub3_left {l' l a b c r r' : EuclideanSpace ℝ (Fin 2)}
    (hl'l : l' 0 < l 0) (hlb : l 0 < b 0) (hba : b 0 < a 0) (hbc : b 0 < c 0)
    (har : a 0 < r 0) (hcr : c 0 < r 0) (hrr' : r 0 < r' 0)
    (hlra : orient l r a < 0) (hlab : 0 < orient l a b) (harb : 0 < orient a r b)
    (harc : 0 < orient a r c)
    (hbcl : 0 < orient b c l) (hbcr : 0 < orient b c r) (hbca : orient b c a < 0) :
    SlabStep 5 l' r' [l, a, b, c, r, r'] := by
  have hla : l 0 < a 0 := hlb.trans hba
  have hlc : l 0 < c 0 := hlb.trans hbc
  -- `b` is above `ℓ(l, a)`, so at `x = l 0`, `ℓ(a, b)` is strictly above `l`
  have hab_above_l : l 1 < lineY a b (l 0) := by
    have h1 : orient b a l < 0 := by
      have : orient b a l = -orient l a b := by simp only [orient_eq]; ring
      linarith
    have h2 : orient b a l = (a 0 - b 0) * (l 1 - lineY b a (l 0)) :=
      orient_eq_mul_sub_lineY hba.ne l
    rw [lineY_symm hba.ne] at h2
    nlinarith
  -- `0 < orient b c l` with `b 0 < c 0` means `l` is strictly above `ℓ(b, c)`
  have hbc_below_l : lineY b c (l 0) < l 1 := (orient_pos_iff_lineY_lt hbc).mp hbcl
  have habc : orient a b c < 0 := by rw [← orient_cycle]; exact hbca
  have habr : orient a b r < 0 := by rw [orient_swap_right]; linarith
  have habl : 0 < orient a b l := by rw [orient_cycle]; exact hlab
  by_cases hlt : orient l' l b < 0
  · -- Subcase 1.3a: `b` strictly below `ℓ(l', l)` → `ℓ(l', l)` intersects `by` at `u`
    have h1 : lineY l' l (l 0) < lineY a b (l 0) := by
      rw [lineY_right hl'l.ne]; exact hab_above_l
    have h2 : lineY a b (b 0) < lineY l' l (b 0) := by
      rw [lineY_right hba.ne']; exact (orient_neg_iff_lt_lineY hl'l).mp hlt
    have hspec := lineInter_spec_of_cross_up hl'l.ne hba.ne' hlb h1 h2
    let u := lineInter l' l a b
    have hlu0 : l 0 < u 0 := hspec.1
    have hub0 : u 0 < b 0 := hspec.2.1
    have hl'lu : orient l' l u = 0 := hspec.2.2.1
    have habu : orient a b u = 0 := hspec.2.2.2
    have hl_seg : l ∈ segment ℝ l' u :=
      mem_segment_of_orient_zero (hl'l.trans hlu0)
        (by rw [orient_swap_right]; exact neg_eq_zero.mpr hl'lu) hl'l.le hlu0.le
    have hb_seg : b ∈ segment ℝ u a :=
      mem_segment_of_orient_zero (hub0.trans hba)
        (by rw [orient_cycle, orient_cycle]; exact habu) hub0.le hba.le
    have habl' : 0 < orient a b l' := by
      rcases hl_seg with ⟨s, t, hs, ht, hst, hl_eq⟩
      have ho := orient_comb a b l' u hst
      rw [hl_eq, habu, mul_zero, add_zero] at ho
      have hspos : 0 < s := by
        by_contra h0
        have hs0 : s = 0 := le_antisymm (not_lt.mp h0) hs
        rw [hs0, zero_mul] at ho; linarith only [ho, habl]
      nlinarith only [habl, ho, hspos]
    have hu_ne_a : u ≠ a := ne_of_x_lt (hub0.trans hba)
    have hnc : (PolygonalPath.mk [l', u, a, c, r, r'] (List.cons_ne_nil _ _)).IsNoncrossing := by
      apply isNoncrossing_path5
      · exact ne_of_x_lt (hl'l.trans hlu0)
      · exact ne_of_x_lt (hl'l.trans hla)
      · exact ne_of_x_lt (hl'l.trans hlc)
      · exact ne_of_x_lt (by linarith)
      · exact ne_of_x_lt (by linarith)
      · exact hu_ne_a
      · exact ne_of_x_lt (hub0.trans hbc)
      · exact ne_of_x_lt (by linarith)
      · exact ne_of_x_lt (by linarith)
      · exact ne_of_orient_ne (p := a) (q := b) (by simp [habc.ne'])
      · exact ne_of_x_lt har
      · exact ne_of_x_lt (har.trans hrr')
      · exact ne_of_x_lt hcr
      · exact ne_of_x_lt (hcr.trans hrr')
      · exact ne_of_x_lt hrr'
      · exact segmentsNoncrossing_of_shared_orient (fun h0 ↦
          habl'.ne' (orient_zero_of_collinear hba.ne' (hub0.trans hba).ne habu
            (orient_self_mid a b) (by rw [orient_cycle]; exact h0)))
      · exact segmentsNoncrossing_of_orient_strict_one (p := a) (q := b)
          (by rw [habu]) habl' (by simp) habc |>.swap_left
      · exact segmentsNoncrossing_of_orient_nonneg_neg (p := a) (q := b)
          habl'.le (by rw [habu]) habc habr
      · exact segmentsNoncrossing_of_x_lt
          (by apply max_lt <;> apply lt_min <;> linarith only [hl'l, hlu0, hub0, hba, har, hrr'])
      · exact segmentsNoncrossing_of_shared_orient (fun h0 ↦
          habc.ne (orient_zero_of_collinear hba.ne' (hub0.trans hba).ne habu
            (orient_self_mid a b) h0))
      · exact segmentsNoncrossing_of_orient_nonneg_neg (p := a) (q := b)
          (by rw [habu]) (by simp) habc habr
      · exact segmentsNoncrossing_of_x_lt
          (by apply max_lt <;> apply lt_min <;> linarith only [hub0, hba, har, hrr'])
      · exact segmentsNoncrossing_of_shared_orient
          (by rw [orient_swap_right]; linarith only [harc])
      · exact segmentsNoncrossing_of_x_lt
          (by apply max_lt <;> apply lt_min <;> linarith only [har, hcr, hrr'])
      · exact segmentsNoncrossing_of_shared_x hcr hrr'
    refine mkSlabStep5 hnc (hl'l.trans hlu0) (hl'l.trans hla) (hl'l.trans hlc)
      ((hl'l.trans hla).trans har) (((hl'l.trans hla).trans har).trans hrr')
      ((hub0.trans hba).trans (har.trans hrr')) (har.trans hrr') (hcr.trans hrr') hrr' ?_
    intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl
    · exact mem_support_mk_seg _ 0 (by simp) hl_seg
    · exact mem_support_mk_vertex _ (by simp) (by simp)
    · exact mem_support_mk_seg _ 1 (by simp) hb_seg
    · exact mem_support_mk_vertex _ (by simp) (by simp)
    · exact mem_support_mk_vertex _ (by simp) (by simp)
    · exact mem_support_mk_vertex _ (by simp) (by simp)
  · -- `0 ≤ orient l' l b`
    by_cases heq : orient l' l b = 0
    · -- Degenerate boundary: `orient l' l b = 0`, `l ∈ segment ℝ l' b`, path `(l', b, a, c, r, r')`
      have hl_seg : l ∈ segment ℝ l' b :=
        mem_segment_of_orient_zero (hl'l.trans hlb)
          (by rw [orient_swap_right]; exact neg_eq_zero.mpr heq) hl'l.le hlb.le
      have habl' : 0 < orient a b l' := by
        rcases hl_seg with ⟨s, t, hs, ht, hst, hl_eq⟩
        have ho := orient_comb a b l' b hst
        rw [hl_eq, orient_self_right, mul_zero, add_zero] at ho
        have hspos : 0 < s := by
          by_contra h0
          have hs0 : s = 0 := le_antisymm (not_lt.mp h0) hs
          rw [hs0, zero_mul] at ho; linarith
        nlinarith
      have hnc : (PolygonalPath.mk [l', b, a, c, r, r'] (List.cons_ne_nil _ _)).IsNoncrossing := by
        apply isNoncrossing_path5
        · exact ne_of_x_lt (hl'l.trans hlb)
        · exact ne_of_x_lt (hl'l.trans hla)
        · exact ne_of_x_lt (hl'l.trans hlc)
        · exact ne_of_x_lt (by linarith)
        · exact ne_of_x_lt (by linarith)
        · exact ne_of_x_lt hba
        · exact ne_of_x_lt hbc
        · exact ne_of_x_lt (by linarith)
        · exact ne_of_x_lt (by linarith)
        · exact ne_of_orient_ne (p := a) (q := b) (by simp [habc.ne'])
        · exact ne_of_x_lt har
        · exact ne_of_x_lt (har.trans hrr')
        · exact ne_of_x_lt hcr
        · exact ne_of_x_lt (hcr.trans hrr')
        · exact ne_of_x_lt hrr'
        · exact segmentsNoncrossing_of_shared_x (hl'l.trans hlb) hba
        · exact segmentsNoncrossing_of_orient_strict_one (p := a) (q := b)
            (by simp) habl' (by simp) habc |>.swap_left
        · exact segmentsNoncrossing_of_orient_nonneg_neg (p := a) (q := b)
            habl'.le (by simp) habc habr
        · exact segmentsNoncrossing_of_x_lt (by apply max_lt <;> apply lt_min <;> linarith)
        · exact segmentsNoncrossing_of_shared_orient (by rw [orient_swap_left]; linarith)
        · exact segmentsNoncrossing_of_orient_nonneg_neg (p := a) (q := b)
            (by simp) (by simp) habc habr
        · exact segmentsNoncrossing_of_x_lt (by apply max_lt <;> apply lt_min <;> linarith)
        · exact segmentsNoncrossing_of_shared_orient (by rw [orient_swap_right]; linarith)
        · exact segmentsNoncrossing_of_x_lt (by apply max_lt <;> apply lt_min <;> linarith)
        · exact segmentsNoncrossing_of_shared_x hcr hrr'
      refine mkSlabStep5 hnc (hl'l.trans hlb) (hl'l.trans hla) (hl'l.trans hlc) (by linarith)
        (by linarith) (by linarith) (har.trans hrr') (hcr.trans hrr') hrr' ?_
      intro p hp
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl | rfl | rfl | rfl
      · exact mem_support_mk_seg _ 0 (by simp) hl_seg
      · exact mem_support_mk_vertex _ (by simp) (by simp)
      · exact mem_support_mk_vertex _ (by simp) (by simp)
      · exact mem_support_mk_vertex _ (by simp) (by simp)
      · exact mem_support_mk_vertex _ (by simp) (by simp)
      · exact mem_support_mk_vertex _ (by simp) (by simp)
    · have hgt : 0 < orient l' l b := lt_of_le_of_ne (not_lt.mp hlt) (Ne.symm heq)
      -- Subcase 1.3b: `b` strictly above `ℓ(l', l)` → `ℓ(l', l)` intersects `by'` at `u`
      have h1 : lineY b c (l 0) < lineY l' l (l 0) := by
        rw [lineY_right hl'l.ne]; exact hbc_below_l
      have h2 : lineY l' l (b 0) < lineY b c (b 0) := by
        rw [lineY_left]; exact (orient_pos_iff_lineY_lt hl'l).mp hgt
      have hspec := lineInter_spec_of_cross_down hl'l.ne hbc.ne hlb h1 h2
      let u := lineInter l' l b c
      have hlu0 : l 0 < u 0 := hspec.1
      have hub0 : u 0 < b 0 := hspec.2.1
      have hl'lu : orient l' l u = 0 := hspec.2.2.1
      have hbcu : orient b c u = 0 := hspec.2.2.2
      have hl_seg : l ∈ segment ℝ l' u :=
        mem_segment_of_orient_zero (hl'l.trans hlu0)
          (by rw [orient_swap_right]; exact neg_eq_zero.mpr hl'lu) hl'l.le hlu0.le
      have hb_seg : b ∈ segment ℝ u c :=
        mem_segment_of_orient_zero (hub0.trans hbc)
          (by rw [orient_swap_outer, hbcu, neg_zero]) hub0.le hbc.le
      have hbcl' : 0 < orient b c l' := by
        rcases hl_seg with ⟨s, t, hs, ht, hst, hl_eq⟩
        have ho := orient_comb b c l' u hst
        rw [hl_eq, hbcu, mul_zero, add_zero] at ho
        have hspos : 0 < s := by
          by_contra h0
          have hs0 : s = 0 := le_antisymm (not_lt.mp h0) hs
          rw [hs0, zero_mul] at ho; linarith only [ho, hbcl]
        nlinarith only [hbcl, ho, hspos]
      have haru : 0 < orient a r u := by
        have hd : orient a r b - orient a r c = orient b c r - orient b c a := by
          simp only [orient_eq]; ring
        have hinc : orient a r c < orient a r b := by linarith only [hd, hbcr, hbca]
        have hu1 : u 1 = lineY b c (u 0) := (orient_zero_iff_eq_lineY hbc.ne).mp hbcu
        have hlin : orient a r u =
            orient a r b + ((b 0 - u 0) / (c 0 - b 0)) * (orient a r b - orient a r c) := by
          have d1 : c 0 - b 0 ≠ 0 := sub_ne_zero.mpr hbc.ne'
          simp only [orient_eq, lineY_eq, slope_eq] at hu1 ⊢
          rw [hu1]; field_simp [d1]; ring
        have hpos : 0 < (b 0 - u 0) / (c 0 - b 0) := div_pos (sub_pos.mpr hub0) (sub_pos.mpr hbc)
        nlinarith only [harb, hinc, hlin, hpos]
      have hnc : (PolygonalPath.mk [l', u, c, a, r, r'] (List.cons_ne_nil _ _)).IsNoncrossing := by
        apply isNoncrossing_path5
        · exact ne_of_x_lt (hl'l.trans hlu0)
        · exact ne_of_x_lt (hl'l.trans hlc)
        · exact ne_of_x_lt (hl'l.trans hla)
        · exact ne_of_x_lt (by linarith)
        · exact ne_of_x_lt (by linarith)
        · exact ne_of_x_lt (hub0.trans hbc)
        · exact ne_of_x_lt (hub0.trans hba)
        · exact ne_of_x_lt (by linarith)
        · exact ne_of_x_lt (by linarith)
        · exact ne_of_orient_ne (p := b) (q := c) (by simp [hbca.ne'])
        · exact ne_of_x_lt hcr
        · exact ne_of_x_lt (hcr.trans hrr')
        · exact ne_of_x_lt har
        · exact ne_of_x_lt (har.trans hrr')
        · exact ne_of_x_lt hrr'
        · exact segmentsNoncrossing_of_shared_x (hl'l.trans hlu0) (hub0.trans hbc)
        · exact segmentsNoncrossing_of_orient_strict_one (p := b) (q := c)
            (by rw [hbcu]) hbcl' (by simp) hbca |>.swap_left
        · exact segmentsNoncrossing_of_x_lt (by apply max_lt <;> apply lt_min <;> linarith)
        · exact segmentsNoncrossing_of_x_lt (by apply max_lt <;> apply lt_min <;> linarith)
        · exact segmentsNoncrossing_of_shared_orient (fun h0 ↦
            hbca.ne (orient_zero_of_collinear hbc.ne (hub0.trans hbc).ne hbcu
              (orient_self_right b c) h0))
        · exact segmentsNoncrossing_of_orient_pos_nonpos (p := a) (q := r)
            haru harc (by simp) (by simp)
        · exact segmentsNoncrossing_of_x_lt
            (by apply max_lt <;> apply lt_min <;> linarith only [hub0, hbc, hcr, hrr'])
        · exact segmentsNoncrossing_of_shared_orient
            (by rw [← orient_cycle]; linarith only [harc])
        · exact segmentsNoncrossing_of_x_lt
            (by apply max_lt <;> apply lt_min <;> linarith only [hcr, har, hrr'])
        · exact segmentsNoncrossing_of_shared_x har hrr'
      refine mkSlabStep5 hnc (hl'l.trans hlu0) (hl'l.trans hlc) (hl'l.trans hla)
        ((hl'l.trans hla).trans har) (((hl'l.trans hla).trans har).trans hrr')
        ((hub0.trans hbc).trans (hcr.trans hrr')) (hcr.trans hrr') (har.trans hrr') hrr' ?_
      intro p hp
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl | rfl | rfl | rfl
      · exact mem_support_mk_seg _ 0 (by simp) hl_seg
      · exact mem_support_mk_vertex _ (by simp) (by simp)
      · exact mem_support_mk_seg _ 1 (by simp) hb_seg
      · exact mem_support_mk_vertex _ (by simp) (by simp)
      · exact mem_support_mk_vertex _ (by simp) (by simp)
      · exact mem_support_mk_vertex _ (by simp) (by simp)

/-- Case 1 (complete, `main.tex:246-273`): `a` is strictly below `ℓ(l, r)` and `b, c` lie inside
`△(a, l, r)` (possibly on `openSegment ℝ l r`), with `orient a b c ≠ 0`. -/
noncomputable def stepCase1 {l' l a b c r r' : EuclideanSpace ℝ (Fin 2)}
    (hl'l : l' 0 < l 0) (hla : l 0 < a 0) (hlb : l 0 < b 0) (hbc : b 0 < c 0)
    (har : a 0 < r 0) (hcr : c 0 < r 0) (hrr' : r 0 < r' 0) (hab0 : a 0 ≠ b 0)
    (hlra : orient l r a < 0) (hlrb : orient l r b ≤ 0) (hlrc : orient l r c ≤ 0)
    (hlab : 0 < orient l a b) (hlac : 0 < orient l a c)
    (harb : 0 < orient a r b) (harc : 0 < orient a r c)
    (habc : orient a b c ≠ 0) :
    SlabStep 5 l' r' [l, a, b, c, r, r'] := by
  have hlc : l 0 < c 0 := hlb.trans hbc
  have hbr : b 0 < r 0 := hbc.trans hcr
  have hbca : orient b c a ≠ 0 := by rw [orient_cycle]; exact habc
  by_cases hcolL : orient b c l = 0
  · exact stepCase1_colLeft hl'l hla hlb hbc har hcr hrr' hlra harc hcolL hbca
  · by_cases hcolR : orient b c r = 0
    · have hsub := stepCase1_colLeft
        (l' := reflectXEquiv r') (l := reflectXEquiv r) (a := reflectXEquiv a)
        (b := reflectXEquiv c) (c := reflectXEquiv b) (r := reflectXEquiv l)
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
        (by rw [orient_reflectX, orient_swap_left]; simpa using hcolR)
        (by rw [orient_reflectX, orient_swap_left]; simpa using hbca)
      exact SlabStep.reflectX_of hsub (fun p hp ↦ by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
        rcases hp with rfl | rfl | rfl | rfl | rfl | rfl <;> simp)
    · by_cases h1a : orient b c l < 0 ∧ orient b c a < 0
      · exact stepCase1_sub1 hl'l hla hlb hlc har hbr hcr hrr'
          hlra hlrb hlrc hlab hlac harb harc h1a.1 h1a.2
      · by_cases h1b : 0 < orient b c l ∧ 0 < orient b c a
        · have hsub := stepCase1_sub1 hl'l hla hlc hlb har hcr hbr hrr'
            hlra hlrc hlrb hlac hlab harc harb
            (by rw [orient_swap_left]; linarith) (by rw [orient_swap_left]; linarith)
          refine { hsub with covers := fun p hp ↦ ?_ }
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
          apply hsub.covers
          rcases hp with rfl | rfl | rfl | rfl | rfl | rfl <;> simp
        · by_cases h2a : orient b c r < 0 ∧ orient b c a < 0
          · exact stepCase1_sub2 hl'l hla hlb hlc har hbr hcr hrr'
              hlra hlrb hlrc hlab hlac harb harc h2a.1 h2a.2
          · by_cases h2b : 0 < orient b c r ∧ 0 < orient b c a
            · have hsub := stepCase1_sub2 hl'l hla hlc hlb har hcr hbr hrr'
                hlra hlrc hlrb hlac hlab harc harb
                (by rw [orient_swap_left]; linarith) (by rw [orient_swap_left]; linarith)
              refine { hsub with covers := fun p hp ↦ ?_ }
              simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
              apply hsub.covers
              rcases hp with rfl | rfl | rfl | rfl | rfl | rfl <;> simp
            · have ha_neg : orient b c a < 0 := by
                by_contra hge
                have ha_pos : 0 < orient b c a := lt_of_le_of_ne (not_lt.mp hge) hbca.symm
                have hl_neg : orient b c l < 0 := by
                  rcases lt_or_gt_of_ne hcolL with h | h
                  · exact h
                  · exact (h1b ⟨h, ha_pos⟩).elim
                have hr_neg : orient b c r < 0 := by
                  rcases lt_or_gt_of_ne hcolR with h | h
                  · exact h
                  · exact (h2b ⟨h, ha_pos⟩).elim
                have hl_y : l 1 < lineY b c (l 0) := (orient_neg_iff_lt_lineY hbc).mp hl_neg
                have hr_y : r 1 < lineY b c (r 0) := (orient_neg_iff_lt_lineY hbc).mp hr_neg
                have hbl : lineY l r (b 0) < b 1 := by
                  have hlr : l 0 < r 0 := hlb.trans hbr
                  have hlin1 := lineY_sub_lineY l r b c (l 0) (b 0)
                  have hlin2 := lineY_sub_lineY l r b c (b 0) (r 0)
                  rw [lineY_left, lineY_left] at hlin1
                  rw [lineY_right hlr.ne, lineY_left] at hlin2
                  nlinarith only [hl_y, hr_y, hlin1, hlin2, hlb, hbr]
                have hpos : 0 < orient l r b := (orient_pos_iff_lineY_lt (by linarith)).mpr hbl
                linarith
              have hl_pos : 0 < orient b c l := by
                rcases lt_or_gt_of_ne hcolL with h | h
                · exact (h1a ⟨h, ha_neg⟩).elim
                · exact h
              have hr_pos : 0 < orient b c r := by
                rcases lt_or_gt_of_ne hcolR with h | h
                · exact (h2a ⟨h, ha_neg⟩).elim
                · exact h
              by_cases hab : a 0 < b 0
              · have hsub := stepCase1_sub3_left
                  (l' := reflectXEquiv r') (l := reflectXEquiv r) (a := reflectXEquiv a)
                  (b := reflectXEquiv c) (c := reflectXEquiv b) (r := reflectXEquiv l)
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
                  (by rw [orient_reflectX, orient_swap_left]; linarith)
                  (by rw [orient_reflectX, orient_swap_left]; linarith)
                  (by rw [orient_reflectX, orient_swap_left]; linarith)
                  (by rw [orient_reflectX, orient_swap_left]; linarith)
                exact SlabStep.reflectX_of hsub (fun p hp ↦ by
                  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
                  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl <;> simp)
              · have hba : b 0 < a 0 := lt_of_le_of_ne (not_lt.mp hab) hab0.symm
                exact stepCase1_sub3_left hl'l hlb hba hbc har hcr hrr'
                  hlra hlab harb harc hl_pos hr_pos ha_neg

/-! ### Case 2: Convex Hull of `S = {l, a, b, c, r}` Has 5 Vertices -/

/-- Case 2, subcase 1 (`main.tex:279`, Figure 3(a)): `a, b, c` lie strictly below `ℓ(l, r)` in
convex position with `l 0 < a 0 < b 0 < c 0 < r 0`. Path: `(l', l, x, c, r, r')` (strictly
`x`-monotone). -/
noncomputable def stepCase2_sameSide {l' l a b c r r' : EuclideanSpace ℝ (Fin 2)}
    (hl'l : l' 0 < l 0) (hla : l 0 < a 0) (hab : a 0 < b 0) (hbc : b 0 < c 0)
    (hcr : c 0 < r 0) (hrr' : r 0 < r' 0)
    (hlab : 0 < orient l a b) (habc : 0 < orient a b c) :
    SlabStep 5 l' r' [l, a, b, c, r, r'] := by
  have h1 : lineY b c (a 0) < lineY l a (a 0) := by
    rw [lineY_right hla.ne]
    have hpos : 0 < orient b c a := by rw [orient_cycle]; exact habc
    have hsl : slope a b < slope b c := (orient_pos_iff_slope_lt_mid hab hbc).mp habc
    have hdiff := lineY_sub_lineY a b b c (a 0) (b 0)
    rw [lineY_left, lineY_right hab.ne, lineY_left] at hdiff
    nlinarith
  have h2 : lineY l a (b 0) < lineY b c (b 0) := by
    rw [lineY_left]
    exact (orient_pos_iff_lineY_lt hla).mp hlab
  have hspec := lineInter_spec_of_cross_down hla.ne hbc.ne hab h1 h2
  let x := lineInter l a b c
  have hax : a 0 < x 0 := hspec.1
  have hxb : x 0 < b 0 := hspec.2.1
  have ha_seg : a ∈ segment ℝ l x :=
    mem_segment_of_orient_zero (hla.trans hax)
      (by rw [orient_swap_right]; exact neg_eq_zero.mpr hspec.2.2.1) hla.le hax.le
  have hb_seg : b ∈ segment ℝ x c :=
    mem_segment_of_orient_zero (hxb.trans hbc)
      (by
        have hx1 : x 1 = lineY b c (x 0) := (orient_zero_iff_eq_lineY hbc.ne).mp hspec.2.2.2
        have d1 : c 0 - b 0 ≠ 0 := by linarith
        simp only [orient_eq, lineY_eq, slope_eq] at hx1 ⊢
        field_simp [d1] at hx1 ⊢; nlinarith) hxb.le hbc.le
  refine xMonoSlabStep5 hl'l (hla.trans hax) (hxb.trans hbc) hcr hrr' ?_
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl
  · exact mem_support_mk_vertex _ (by simp) (by simp)
  · exact mem_support_mk_seg _ 1 (by simp) ha_seg
  · exact mem_support_mk_seg _ 2 (by simp) hb_seg
  · exact mem_support_mk_vertex _ (by simp) (by simp)
  · exact mem_support_mk_vertex _ (by simp) (by simp)
  · exact mem_support_mk_vertex _ (by simp) (by simp)

/-- Helper: intersection `u = lineInter l a b r` of the lower hull edges `la` and `br` for a
convex chain `(l, a, b, r)` below `ℓ(l, r)`. -/
theorem lowerHullInter_spec {l a b r : EuclideanSpace ℝ (Fin 2)}
    (hla : l 0 < a 0) (hab : a 0 < b 0) (hbr : b 0 < r 0)
    (hlab : 0 < orient l a b) (habr : 0 < orient a b r) :
    let u := lineInter l a b r
    a 0 < u 0 ∧ u 0 < b 0 ∧ a ∈ segment ℝ l u ∧ b ∈ segment ℝ u r ∧
      orient l a u = 0 ∧ orient b r u = 0 ∧ orient a b u < 0 := by
  have h1 : lineY b r (a 0) < lineY l a (a 0) := by
    rw [lineY_right hla.ne]
    have hsl : slope a b < slope b r := (orient_pos_iff_slope_lt_mid hab hbr).mp habr
    have hdiff := lineY_sub_lineY a b b r (a 0) (b 0)
    rw [lineY_left, lineY_right hab.ne, lineY_left] at hdiff
    nlinarith
  have h2 : lineY l a (b 0) < lineY b r (b 0) := by
    rw [lineY_left]; exact (orient_pos_iff_lineY_lt hla).mp hlab
  have hspec := lineInter_spec_of_cross_down hla.ne hbr.ne hab h1 h2
  let u := lineInter l a b r
  have hau : a 0 < u 0 := hspec.1
  have hub : u 0 < b 0 := hspec.2.1
  have ha_seg : a ∈ segment ℝ l u :=
    mem_segment_of_orient_zero (hla.trans hau)
      (by rw [orient_swap_right]; exact neg_eq_zero.mpr hspec.2.2.1) hla.le hau.le
  have hb_seg : b ∈ segment ℝ u r :=
    mem_segment_of_orient_zero (hub.trans hbr)
      (by
        have hu1 : u 1 = lineY b r (u 0) := (orient_zero_iff_eq_lineY hbr.ne).mp hspec.2.2.2
        have d1 : r 0 - b 0 ≠ 0 := by linarith
        simp only [orient_eq, lineY_eq, slope_eq] at hu1 ⊢
        field_simp [d1] at hu1 ⊢; nlinarith) hub.le hbr.le
  have habu : orient a b u < 0 := by
    have h1' : orient a b l > 0 := by rw [orient_cycle]; exact hlab
    rcases ha_seg with ⟨s, t, hs, ht, hst, ha_eq⟩
    have ho := orient_comb a b l u hst
    rw [ha_eq, orient_self_mid] at ho
    have hs_pos : 0 < s := by
      by_contra h
      have hs0 : s = 0 := le_antisymm (not_lt.mp h) hs
      have ht1 : t = 1 := by linarith
      have hx := congrArg (fun p : EuclideanSpace ℝ (Fin 2) ↦ p 0) ha_eq
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, hs0, ht1] at hx
      linarith
    have ht_pos : 0 < t := by
      by_contra h
      have ht0 : t = 0 := le_antisymm (not_lt.mp h) ht
      have hs1 : s = 1 := by linarith
      have hx := congrArg (fun p : EuclideanSpace ℝ (Fin 2) ↦ p 0) ha_eq
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, hs1, ht0] at hx
      linarith
    nlinarith
  exact ⟨hau, hub, ha_seg, hb_seg, hspec.2.2.1, hspec.2.2.2, habu⟩

/-- Case 2, subcase 2a (`main.tex:285`, Figure 3(b)): `a, b` below `ℓ(l, r)`, `c` above `ℓ(l, r)`,
and `l'` strictly above `ℓ(l, c)` (`0 < orient l c l'`). Path: `(l', c, l, u, r, r')`. -/
noncomputable def stepCase2_oppSide_aboveL {l' l a b c r r' : EuclideanSpace ℝ (Fin 2)}
    (hl'l : l' 0 < l 0) (hla : l 0 < a 0) (hab : a 0 < b 0) (hbr : b 0 < r 0)
    (hlc : l 0 < c 0) (hcr : c 0 < r 0) (hrr' : r 0 < r' 0)
    (hlra : orient l r a < 0) (hlrb : orient l r b < 0) (hlrc : 0 < orient l r c)
    (hlab : 0 < orient l a b) (habr : 0 < orient a b r)
    (hlcl' : 0 < orient l c l') :
    SlabStep 5 l' r' [l, a, b, c, r, r'] := by
  have hlr : l 0 < r 0 := hlc.trans hcr
  have hu := lowerHullInter_spec hla hab hbr hlab habr
  let u := lineInter l a b r
  have hau : a 0 < u 0 := hu.1
  have hub : u 0 < b 0 := hu.2.1
  have hlu : l 0 < u 0 := hla.trans hau
  have hur : u 0 < r 0 := hub.trans hbr
  -- `u` is strictly below `ℓ(l, r)` and strictly below `ℓ(l, c)`
  have hlru : orient l r u < 0 := by
    have hsl : slope l a < slope l r := (orient_neg_iff_slope_gt_right hlr hla).mp hlra
    have hu1 : u 1 = lineY l a (u 0) := (orient_zero_iff_eq_lineY hla.ne).mp hu.2.2.2.2.1
    rw [orient_neg_iff_lt_lineY hlr, hu1]
    simp only [lineY_eq]; nlinarith
  have hlcu : orient l c u < 0 := by
    have hsl1 : slope l a < slope l r := (orient_neg_iff_slope_gt_right hlr hla).mp hlra
    have hsl2 : slope l r < slope l c := (orient_pos_iff_slope_lt_right hlr hlc).mp hlrc
    have hu1 : u 1 = lineY l a (u 0) := (orient_zero_iff_eq_lineY hla.ne).mp hu.2.2.2.2.1
    rw [orient_neg_iff_lt_lineY hlc, hu1]
    simp only [lineY_eq]; nlinarith
  have hlcr : orient l c r < 0 := by rw [orient_swap_right]; linarith
  have hnc : (PolygonalPath.mk [l', c, l, u, r, r'] (List.cons_ne_nil _ _)).IsNoncrossing := by
    apply isNoncrossing_path5
    · exact ne_of_x_lt (hl'l.trans hlc)
    · exact ne_of_x_lt hl'l
    · exact ne_of_x_lt (hl'l.trans hlu)
    · exact ne_of_x_lt (hl'l.trans hlr)
    · exact ne_of_x_lt (by linarith)
    · exact ne_of_x_lt hlc |>.symm
    · exact ne_of_orient_ne (p := l) (q := r) (by linarith)
    · exact ne_of_x_lt hcr
    · exact ne_of_x_lt (hcr.trans hrr')
    · exact ne_of_x_lt hlu
    · exact ne_of_x_lt hlr
    · exact ne_of_x_lt (hlr.trans hrr')
    · exact ne_of_x_lt hur
    · exact ne_of_x_lt (hur.trans hrr')
    · exact ne_of_x_lt hrr'
    · exact segmentsNoncrossing_of_shared_orient (by rw [orient_swap_outer]; linarith)
    · exact segmentsNoncrossing_of_orient_strict_one (p := l) (q := c)
        (by simp) hlcl' (by simp) hlcu |>.swap_left
    · exact segmentsNoncrossing_of_orient_nonneg_neg (p := l) (q := c)
        hlcl'.le (by simp) hlcu hlcr
    · exact segmentsNoncrossing_of_x_lt (by apply max_lt <;> apply lt_min <;> linarith)
    · exact segmentsNoncrossing_of_shared_orient (by rw [orient_swap_left]; linarith)
    · exact segmentsNoncrossing_of_orient_strict_one (p := l) (q := r)
        (by simp) hlrc (by simp) hlru |>.swap_left |>.swap_right
    · exact segmentsNoncrossing_of_x_lt (by apply max_lt <;> apply lt_min <;> linarith)
    · exact segmentsNoncrossing_of_shared_x hlu hur
    · exact segmentsNoncrossing_of_x_lt (by apply max_lt <;> apply lt_min <;> linarith)
    · exact segmentsNoncrossing_of_shared_x hur hrr'
  refine mkSlabStep5 hnc (hl'l.trans hlc) hl'l (hl'l.trans hlu) (hl'l.trans hlr) (by linarith)
    (hcr.trans hrr') (hlr.trans hrr') (hur.trans hrr') hrr' ?_
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl
  · exact mem_support_mk_vertex _ (by simp) (by simp)
  · exact mem_support_mk_seg _ 2 (by simp) hu.2.2.1
  · exact mem_support_mk_seg _ 3 (by simp) hu.2.2.2.1
  · exact mem_support_mk_vertex _ (by simp) (by simp)
  · exact mem_support_mk_vertex _ (by simp) (by simp)
  · exact mem_support_mk_vertex _ (by simp) (by simp)

/-- Case 2, subcase 2 (collinear `l' ∈ ℓ(l, c)`): path `(l', c, a, b, r, r')` covers `l ∈ l'c`. -/
noncomputable def stepCase2_oppSide_onL {l' l a b c r r' : EuclideanSpace ℝ (Fin 2)}
    (hl'l : l' 0 < l 0) (hla : l 0 < a 0) (hab : a 0 < b 0) (hbr : b 0 < r 0)
    (hlc : l 0 < c 0) (hcr : c 0 < r 0) (hrr' : r 0 < r' 0)
    (hlra : orient l r a < 0) (hlrb : orient l r b < 0) (hlrc : 0 < orient l r c)
    (hlab : 0 < orient l a b) (habr : 0 < orient a b r)
    (hlcl' : orient l c l' = 0) :
    SlabStep 5 l' r' [l, a, b, c, r, r'] := by
  have hlr : l 0 < r 0 := hlc.trans hcr
  have hl_seg : l ∈ segment ℝ l' c :=
    mem_segment_of_orient_zero (hl'l.trans hlc)
      (by rw [orient_swap_outer, hlcl', neg_zero]) hl'l.le hlc.le
  have hlca : orient l c a < 0 := by
    have h1 : slope l a < slope l r := (orient_neg_iff_slope_gt_right hlr hla).mp hlra
    have h2 : slope l r < slope l c := (orient_pos_iff_slope_lt_right hlr hlc).mp hlrc
    exact (orient_neg_iff_slope_gt_right hlc hla).mpr (h1.trans h2)
  have hlcb : orient l c b < 0 := by
    have h1 : slope l b < slope l r := (orient_neg_iff_slope_gt_right hlr (hla.trans hab)).mp hlrb
    have h2 : slope l r < slope l c := (orient_pos_iff_slope_lt_right hlr hlc).mp hlrc
    exact (orient_neg_iff_slope_gt_right hlc (hla.trans hab)).mpr (h1.trans h2)
  have hlcr : orient l c r < 0 := by rw [orient_swap_right]; linarith
  have habc : 0 < orient a b c := by
    -- `l, a, b, r, c` convex: `c` is strictly above `ℓ(l, r)` and `a, b` below `ℓ(l, r)`,
    -- so `c` is strictly above `ℓ(a, b)`!
    have h1 : slope l a < slope a b := (orient_pos_iff_slope_lt_mid hla hab).mp hlab
    have h2 : slope a b < slope b r := (orient_pos_iff_slope_lt_mid hab hbr).mp habr
    -- Line `ℓ(a, b)` at `l 0` is `< l 1`, at `r 0` is `< r 1`!
    have h_ab_l : lineY a b (l 0) < l 1 := by
      have := lineY_sub_lineY l a a b (l 0) (a 0)
      rw [lineY_left, lineY_right hla.ne, lineY_left] at this; nlinarith
    have h_ab_r : lineY a b (r 0) < r 1 := by
      have := lineY_sub_lineY a b b r (b 0) (r 0)
      rw [lineY_right hab.ne, lineY_left, lineY_right hbr.ne] at this; nlinarith
    have h_ab_c : lineY a b (c 0) < lineY l r (c 0) := by
      have hlin1 := lineY_sub_lineY a b l r (l 0) (c 0)
      have hlin2 := lineY_sub_lineY a b l r (c 0) (r 0)
      rw [lineY_left] at hlin1; rw [lineY_right hlr.ne] at hlin2
      nlinarith
    have hc_above : lineY l r (c 0) < c 1 := (orient_pos_iff_lineY_lt hlr).mp hlrc
    exact (orient_pos_iff_lineY_lt hab).mpr (h_ab_c.trans hc_above)
  have hbrc : 0 < orient b r c := by
    have h_br_l : lineY b r (l 0) < l 1 := by
      have hsl : slope l r < slope b r := by
        have hpos : 0 < orient l b r := by rw [orient_swap_right]; linarith
        have h3 : orient l b r = (r 0 - l 0) * (r 0 - b 0) * (slope b r - slope l r) := by
          have d1 : r 0 - l 0 ≠ 0 := by linarith
          have d2 : r 0 - b 0 ≠ 0 := by linarith
          simp only [orient_eq, slope_eq]; field_simp [d1, d2]; ring
        nlinarith [mul_pos (sub_pos.mpr hlr) (sub_pos.mpr hbr)]
      have := lineY_sub_lineY l r b r (l 0) (r 0)
      rw [lineY_left, lineY_right hlr.ne, lineY_right hbr.ne] at this; nlinarith
    have h_br_c : lineY b r (c 0) < lineY l r (c 0) := by
      have hlin1 := lineY_sub_lineY b r l r (l 0) (c 0)
      have hlin2 := lineY_sub_lineY b r l r (c 0) (r 0)
      rw [lineY_left] at hlin1; rw [lineY_right hlr.ne, lineY_right hbr.ne] at hlin2
      nlinarith
    exact (orient_pos_iff_lineY_lt hbr).mpr (h_br_c.trans ((orient_pos_iff_lineY_lt hlr).mp hlrc))
  have hnc : (PolygonalPath.mk [l', c, a, b, r, r'] (List.cons_ne_nil _ _)).IsNoncrossing := by
    apply isNoncrossing_path5
    · exact ne_of_x_lt (hl'l.trans hlc)
    · exact ne_of_x_lt (hl'l.trans hla)
    · exact ne_of_x_lt (hl'l.trans (hla.trans hab))
    · exact ne_of_x_lt (hl'l.trans hlr)
    · exact ne_of_x_lt (by linarith)
    · exact ne_of_orient_ne (p := l) (q := r) (by linarith)
    · exact ne_of_orient_ne (p := l) (q := r) (by linarith)
    · exact ne_of_x_lt hcr
    · exact ne_of_x_lt (hcr.trans hrr')
    · exact ne_of_x_lt hab
    · exact ne_of_x_lt (hab.trans hbr)
    · exact ne_of_x_lt (by linarith)
    · exact ne_of_x_lt hbr
    · exact ne_of_x_lt (hbr.trans hrr')
    · exact ne_of_x_lt hrr'
    · exact segmentsNoncrossing_of_shared_orient (by
        intro h0
        have hl'1 : l' 1 = lineY l c (l' 0) := (orient_zero_iff_eq_lineY hlc.ne).mp hlcl'
        have ha1 : a 1 = lineY l' c (a 0) := (orient_zero_iff_eq_lineY (hl'l.trans hlc).ne).mp h0
        have heqY : lineY l' c (a 0) = lineY l c (a 0) := by
          have d1 : c 0 - l' 0 ≠ 0 := by linarith
          have d2 : c 0 - l 0 ≠ 0 := by linarith
          simp only [lineY_eq, slope_eq] at hl'1 ⊢
          field_simp [d1, d2] at hl'1 ⊢; nlinarith
        have : orient l c a = 0 := (orient_zero_iff_eq_lineY hlc.ne).mpr (ha1.trans heqY)
        linarith)
    · exact segmentsNoncrossing_of_orient_nonneg_neg (p := l) (q := c)
        (by rw [hlcl']) (by simp) hlca hlcb
    · exact segmentsNoncrossing_of_orient_nonneg_neg (p := l) (q := c)
        (by rw [hlcl']) (by simp) hlcb hlcr
    · exact segmentsNoncrossing_of_x_lt (by apply max_lt <;> apply lt_min <;> linarith)
    · exact segmentsNoncrossing_of_shared_orient (by rw [orient_cycle, orient_cycle]; linarith)
    · exact segmentsNoncrossing_of_orient_pos_nonpos (p := b) (q := r)
        hbrc (by rw [orient_cycle]; exact habr) (by simp) (by simp)
    · exact segmentsNoncrossing_of_x_lt (by apply max_lt <;> apply lt_min <;> linarith)
    · exact segmentsNoncrossing_of_shared_x hab hbr
    · exact segmentsNoncrossing_of_x_lt (by apply max_lt <;> apply lt_min <;> linarith)
    · exact segmentsNoncrossing_of_shared_x hbr hrr'
  refine mkSlabStep5 hnc (hl'l.trans hlc) (hl'l.trans hla) (hl'l.trans (hla.trans hab))
    (hl'l.trans hlr) (by linarith) (hcr.trans hrr') (by linarith) (hbr.trans hrr') hrr' ?_
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl
  · exact mem_support_mk_seg _ 0 (by simp) hl_seg
  · exact mem_support_mk_vertex _ (by simp) (by simp)
  · exact mem_support_mk_vertex _ (by simp) (by simp)
  · exact mem_support_mk_vertex _ (by simp) (by simp)
  · exact mem_support_mk_vertex _ (by simp) (by simp)
  · exact mem_support_mk_vertex _ (by simp) (by simp)

/-- Case 2, subcase 2c (`main.tex:286-288`, Figure 3(c)): `a, b` below `ℓ(l, r)`, `c` above
`ℓ(l, r)`, `l'` strictly below `ℓ(l, c)` (`orient l c l' < 0`), and `r'` strictly below `ℓ(c, r)`
(`orient c r r' < 0`). Path: `(l', v, r, a, b, r')` where `v = lineInter l' l c r`. -/
noncomputable def stepCase2_oppSide_bothBelow {l' l a b c r r' : EuclideanSpace ℝ (Fin 2)}
    (hl'l : l' 0 < l 0) (hla : l 0 < a 0) (hab : a 0 < b 0) (hbr : b 0 < r 0)
    (hlc : l 0 < c 0) (hcr : c 0 < r 0) (hrr' : r 0 < r' 0)
    (hlra : orient l r a < 0) (hlrb : orient l r b < 0) (hlrc : 0 < orient l r c)
    (hlab : 0 < orient l a b) (habr : 0 < orient a b r)
    (hlcl' : orient l c l' < 0) (hcrr' : orient c r r' < 0) :
    SlabStep 5 l' r' [l, a, b, c, r, r'] := by
  have hlr : l 0 < r 0 := hlc.trans hcr
  have har : a 0 < r 0 := hab.trans hbr
  -- Compare `ℓ(l', l)` and `ℓ(c, r)` at `l 0` and `c 0`:
  have hsl_l'l : slope l c < slope l' l := (orient_neg_iff_slope_lt_left hlc hl'l).mp hlcl'
  have hsl_lc_cr : slope c r < slope l c := by
    have h1 : slope l r < slope l c := (orient_pos_iff_slope_lt_right hlr hlc).mp hlrc
    have h2 : slope c r < slope l r := by
      have h : orient l r c = (r 0 - l 0) * (r 0 - c 0) * (slope l r - slope c r) := by
        have d1 : r 0 - l 0 ≠ 0 := by linarith
        have d2 : r 0 - c 0 ≠ 0 := by linarith
        simp only [orient_eq, slope_eq]; field_simp [d1, d2]; ring
      nlinarith [mul_pos (sub_pos.mpr hlr) (sub_pos.mpr hcr)]
    exact h2.trans h1
  have h1 : lineY l' l (l 0) < lineY c r (l 0) := by
    rw [lineY_right hl'l.ne]
    have := lineY_sub_lineY c r l c (l 0) (c 0)
    rw [lineY_left, lineY_right hlc.ne, lineY_left] at this; nlinarith
  have h2 : lineY c r (c 0) < lineY l' l (c 0) := by
    rw [lineY_left]
    have := lineY_sub_lineY l c l' l (l 0) (c 0)
    rw [lineY_left, lineY_right hlc.ne, lineY_right hl'l.ne] at this; nlinarith
  have hspec := lineInter_spec_of_cross_up hl'l.ne hcr.ne hlc h1 h2
  let v := lineInter l' l c r
  have hlv : l 0 < v 0 := hspec.1
  have hvc : v 0 < c 0 := hspec.2.1
  have hvr : v 0 < r 0 := hvc.trans hcr
  have hl_seg : l ∈ segment ℝ l' v :=
    mem_segment_of_orient_zero (hl'l.trans hlv)
      (by rw [orient_swap_right]; exact neg_eq_zero.mpr hspec.2.2.1) hl'l.le hlv.le
  have hc_seg : c ∈ segment ℝ v r :=
    mem_segment_of_orient_zero hvr
      (by
        have hv1 : v 1 = lineY c r (v 0) := (orient_zero_iff_eq_lineY hcr.ne).mp hspec.2.2.2
        have d1 : r 0 - c 0 ≠ 0 := by linarith
        simp only [orient_eq, lineY_eq, slope_eq] at hv1 ⊢
        field_simp [d1] at hv1 ⊢; nlinarith) hvc.le hcr.le
  -- `v` is strictly above `ℓ(l, r)`
  have hlrv : 0 < orient l r v := by
    have hv1 : v 1 = lineY c r (v 0) := (orient_zero_iff_eq_lineY hcr.ne).mp hspec.2.2.2
    have hsl : slope c r < slope l r := by
      have h : orient l r c = (r 0 - l 0) * (r 0 - c 0) * (slope l r - slope c r) := by
        have d1 : r 0 - l 0 ≠ 0 := by linarith
        have d2 : r 0 - c 0 ≠ 0 := by linarith
        simp only [orient_eq, slope_eq]; field_simp [d1, d2]; ring
      nlinarith [mul_pos (sub_pos.mpr hlr) (sub_pos.mpr hcr)]
    rw [orient_pos_iff_lineY_lt hlr, hv1]
    have := lineY_sub_lineY l r c r (v 0) (r 0)
    rw [lineY_right hlr.ne, lineY_right hcr.ne] at this; nlinarith
  -- `r'` is strictly below `ℓ(l, r)` and strictly below `ℓ(a, r)`:
  have hsl_cr_lr : slope c r < slope l r := by
    have h : orient l r c = (r 0 - l 0) * (r 0 - c 0) * (slope l r - slope c r) := by
      have d1 : r 0 - l 0 ≠ 0 := by linarith
      have d2 : r 0 - c 0 ≠ 0 := by linarith
      simp only [orient_eq, slope_eq]; field_simp [d1, d2]; ring
    nlinarith [mul_pos (sub_pos.mpr hlr) (sub_pos.mpr hcr)]
  have hsl_lr_ar : slope l r < slope a r := by
    have h : orient l r a = (r 0 - l 0) * (r 0 - a 0) * (slope l r - slope a r) := by
      have d1 : r 0 - l 0 ≠ 0 := by linarith
      have d2 : r 0 - a 0 ≠ 0 := by linarith
      simp only [orient_eq, slope_eq]; field_simp [d1, d2]; ring
    nlinarith [mul_pos (sub_pos.mpr hlr) (sub_pos.mpr har)]
  have hsl_rr' : slope r r' < slope c r := (orient_neg_iff_slope_gt_mid hcr hrr').mp hcrr'
  have hlrr' : orient l r r' < 0 :=
    (orient_neg_iff_slope_gt_mid hlr hrr').mpr (hsl_rr'.trans hsl_cr_lr)
  have harr' : orient a r r' < 0 :=
    (orient_neg_iff_slope_gt_mid har hrr').mpr (hsl_rr'.trans (hsl_cr_lr.trans hsl_lr_ar))
  have harb : orient a r b < 0 := by rw [orient_swap_right]; linarith
  -- Split `l' v` at `l` to separate from `r a`, `a b`, `b r'`:
  have hnc : (PolygonalPath.mk [l', v, r, a, b, r'] (List.cons_ne_nil _ _)).IsNoncrossing := by
    apply isNoncrossing_path5
    · exact ne_of_x_lt (hl'l.trans hlv)
    · exact ne_of_x_lt (hl'l.trans hlr)
    · exact ne_of_x_lt (hl'l.trans hla)
    · exact ne_of_x_lt (hl'l.trans (hla.trans hab))
    · exact ne_of_x_lt (by linarith)
    · exact ne_of_x_lt hvr
    · exact ne_of_orient_ne (p := l) (q := r) (by linarith)
    · exact ne_of_orient_ne (p := l) (q := r) (by linarith)
    · exact ne_of_x_lt (hvr.trans hrr')
    · exact ne_of_x_lt har |>.symm
    · exact ne_of_x_lt hbr |>.symm
    · exact ne_of_x_lt hrr'
    · exact ne_of_x_lt hab
    · exact ne_of_x_lt (har.trans hrr')
    · exact ne_of_x_lt (hbr.trans hrr')
    · exact segmentsNoncrossing_of_shared_x (hl'l.trans hlv) hvr
    · exact segmentsNoncrossing_split hl_seg
        (segments_disjoint_of_x_lt (by apply max_lt <;> apply lt_min <;> linarith))
        (segments_disjoint_of_orient_strict_one_ne (p := l) (q := r)
          (by simp) hlrv (by simp) hlra (ne_of_x_lt hlr))
    · exact segmentsNoncrossing_split hl_seg
        (segments_disjoint_of_x_lt (by apply max_lt <;> apply lt_min <;> linarith))
        (segments_disjoint_of_orient_nonneg_neg (p := l) (q := r)
          (by simp) hlrv.le hlra hlrb)
    · exact segmentsNoncrossing_split hl_seg
        (segments_disjoint_of_x_lt (by apply max_lt <;> apply lt_min <;> linarith))
        (segments_disjoint_of_orient_nonneg_neg (p := l) (q := r)
          (by simp) hlrv.le hlrb hlrr')
    · exact segmentsNoncrossing_of_orient_strict_one (p := l) (q := r)
        (by simp) hlrv (by simp) hlra |>.swap_left
    · exact segmentsNoncrossing_of_orient_nonneg_neg (p := l) (q := r)
        hlrv.le (by simp) hlra hlrb
    · exact segmentsNoncrossing_of_orient_nonneg_neg (p := l) (q := r)
        hlrv.le (by simp) hlrb hlrr'
    · exact segmentsNoncrossing_of_shared_orient (by rw [orient_cycle, orient_cycle]; linarith)
    · exact segmentsNoncrossing_of_orient_nonneg_neg (p := a) (q := r)
        (by simp) (by simp) harb harr'
    · exact segmentsNoncrossing_of_shared_x hab (hbr.trans hrr')
  refine mkSlabStep5 hnc (hl'l.trans hlv) (hl'l.trans hlr) (hl'l.trans hla)
    (hl'l.trans (hla.trans hab)) (by linarith) (hvr.trans hrr') hrr' (har.trans hrr')
    (hbr.trans hrr') ?_
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl
  · exact mem_support_mk_seg _ 0 (by simp) hl_seg
  · exact mem_support_mk_vertex _ (by simp) (by simp)
  · exact mem_support_mk_vertex _ (by simp) (by simp)
  · exact mem_support_mk_seg _ 1 (by simp) hc_seg
  · exact mem_support_mk_vertex _ (by simp) (by simp)
  · exact mem_support_mk_vertex _ (by simp) (by simp)

/-- Case 2, subcase 2 (complete, `main.tex:281-289`): `a, b` strictly below `ℓ(l, r)` in convex
position with `l 0 < a 0 < b 0 < r 0`, and `c` strictly above `ℓ(l, r)`. -/
noncomputable def stepCase2_oppSide {l' l a b c r r' : EuclideanSpace ℝ (Fin 2)}
    (hl'l : l' 0 < l 0) (hla : l 0 < a 0) (hab : a 0 < b 0) (hbr : b 0 < r 0)
    (hlc : l 0 < c 0) (hcr : c 0 < r 0) (hrr' : r 0 < r' 0)
    (hlra : orient l r a < 0) (hlrb : orient l r b < 0) (hlrc : 0 < orient l r c)
    (hlab : 0 < orient l a b) (habr : 0 < orient a b r) :
    SlabStep 5 l' r' [l, a, b, c, r, r'] := by
  by_cases hl_neg : orient l c l' < 0
  · by_cases hr_neg : orient c r r' < 0
    · exact stepCase2_oppSide_bothBelow hl'l hla hab hbr hlc hcr hrr'
        hlra hlrb hlrc hlab habr hl_neg hr_neg
    · by_cases hr_zero : orient c r r' = 0
      · have hsub := stepCase2_oppSide_onL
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
          (by rw [orient_reflectX, orient_swap_left]; simpa using hr_zero)
        exact SlabStep.reflectX_of hsub (fun p hp ↦ by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
          rcases hp with rfl | rfl | rfl | rfl | rfl | rfl <;> simp)
      · have hr_pos : 0 < orient c r r' := lt_of_le_of_ne (not_lt.mp hr_neg) (Ne.symm hr_zero)
        have hsub := stepCase2_oppSide_aboveL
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
          (by rw [orient_reflectX, orient_swap_left]; linarith)
        exact SlabStep.reflectX_of hsub (fun p hp ↦ by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
          rcases hp with rfl | rfl | rfl | rfl | rfl | rfl <;> simp)
  · by_cases hl_zero : orient l c l' = 0
    · exact stepCase2_oppSide_onL hl'l hla hab hbr hlc hcr hrr'
        hlra hlrb hlrc hlab habr hl_zero
    · have hl_pos : 0 < orient l c l' := lt_of_le_of_ne (not_lt.mp hl_neg) (Ne.symm hl_zero)
      exact stepCase2_oppSide_aboveL hl'l hla hab hbr hlc hcr hrr'
        hlra hlrb hlrc hlab habr hl_pos

/-! ### Collinear Fast-Paths -/

/-- Consecutive collinear triple `(q₁, q₂, q₃)`: strictly `x`-monotone 5-segment step. -/
noncomputable def stepCol_123 {l' q₁ q₂ q₃ q₄ q₅ q₆ : EuclideanSpace ℝ (Fin 2)}
    (h01 : l' 0 < q₁ 0) (h12 : q₁ 0 < q₂ 0) (h23 : q₂ 0 < q₃ 0)
    (h34 : q₃ 0 < q₄ 0) (h45 : q₄ 0 < q₅ 0) (h56 : q₅ 0 < q₆ 0)
    (hcol : orient q₁ q₂ q₃ = 0) :
    SlabStep 5 l' q₆ [q₁, q₂, q₃, q₄, q₅, q₆] := by
  have h13 : q₁ 0 < q₃ 0 := h12.trans h23
  have hq2 : q₂ ∈ segment ℝ q₁ q₃ :=
    mem_segment_of_orient_zero h13 (by rw [orient_swap_right]; exact neg_eq_zero.mpr hcol)
      h12.le h23.le
  refine xMonoSlabStep5 h01 h13 h34 h45 h56 ?_
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl
  · exact mem_support_mk_vertex _ (by simp) (by simp)
  · exact mem_support_mk_seg _ 1 (by simp) hq2
  · exact mem_support_mk_vertex _ (by simp) (by simp)
  · exact mem_support_mk_vertex _ (by simp) (by simp)
  · exact mem_support_mk_vertex _ (by simp) (by simp)
  · exact mem_support_mk_vertex _ (by simp) (by simp)

/-- Consecutive collinear triple `(q₂, q₃, q₄)`: strictly `x`-monotone 5-segment step. -/
noncomputable def stepCol_234 {l' q₁ q₂ q₃ q₄ q₅ q₆ : EuclideanSpace ℝ (Fin 2)}
    (h01 : l' 0 < q₁ 0) (h12 : q₁ 0 < q₂ 0) (h23 : q₂ 0 < q₃ 0)
    (h34 : q₃ 0 < q₄ 0) (h45 : q₄ 0 < q₅ 0) (h56 : q₅ 0 < q₆ 0)
    (hcol : orient q₂ q₃ q₄ = 0) :
    SlabStep 5 l' q₆ [q₁, q₂, q₃, q₄, q₅, q₆] := by
  have h24 : q₂ 0 < q₄ 0 := h23.trans h34
  have hq3 : q₃ ∈ segment ℝ q₂ q₄ :=
    mem_segment_of_orient_zero h24 (by rw [orient_swap_right]; exact neg_eq_zero.mpr hcol)
      h23.le h34.le
  refine xMonoSlabStep5 h01 h12 h24 h45 h56 ?_
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl
  · exact mem_support_mk_vertex _ (by simp) (by simp)
  · exact mem_support_mk_vertex _ (by simp) (by simp)
  · exact mem_support_mk_seg _ 2 (by simp) hq3
  · exact mem_support_mk_vertex _ (by simp) (by simp)
  · exact mem_support_mk_vertex _ (by simp) (by simp)
  · exact mem_support_mk_vertex _ (by simp) (by simp)

/-- Consecutive collinear triple `(q₃, q₄, q₅)`: strictly `x`-monotone 5-segment step. -/
noncomputable def stepCol_345 {l' q₁ q₂ q₃ q₄ q₅ q₆ : EuclideanSpace ℝ (Fin 2)}
    (h01 : l' 0 < q₁ 0) (h12 : q₁ 0 < q₂ 0) (h23 : q₂ 0 < q₃ 0)
    (h34 : q₃ 0 < q₄ 0) (h45 : q₄ 0 < q₅ 0) (h56 : q₅ 0 < q₆ 0)
    (hcol : orient q₃ q₄ q₅ = 0) :
    SlabStep 5 l' q₆ [q₁, q₂, q₃, q₄, q₅, q₆] := by
  have h35 : q₃ 0 < q₅ 0 := h34.trans h45
  have hq4 : q₄ ∈ segment ℝ q₃ q₅ :=
    mem_segment_of_orient_zero h35 (by rw [orient_swap_right]; exact neg_eq_zero.mpr hcol)
      h34.le h45.le
  refine xMonoSlabStep5 h01 h12 h23 h35 h56 ?_
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl
  · exact mem_support_mk_vertex _ (by simp) (by simp)
  · exact mem_support_mk_vertex _ (by simp) (by simp)
  · exact mem_support_mk_vertex _ (by simp) (by simp)
  · exact mem_support_mk_seg _ 3 (by simp) hq4
  · exact mem_support_mk_vertex _ (by simp) (by simp)
  · exact mem_support_mk_vertex _ (by simp) (by simp)

/-- Non-consecutive collinear triple `(q₁, q₂, q₄)` with `q₃` strictly above `ℓ(q₁, q₄)` and
`q₅` not on `ℓ(q₁, q₄)` (if `q₅ ∈ ℓ(q₁, q₄)`, wait: we handle `orient q₁ q₄ q₅ = 0` too!). -/
noncomputable def stepCol_124_pos {l' q₁ q₂ q₃ q₄ q₅ q₆ : EuclideanSpace ℝ (Fin 2)}
    (h01 : l' 0 < q₁ 0) (h12 : q₁ 0 < q₂ 0) (h23 : q₂ 0 < q₃ 0)
    (h34 : q₃ 0 < q₄ 0) (h45 : q₄ 0 < q₅ 0) (h56 : q₅ 0 < q₆ 0)
    (h124 : orient q₁ q₄ q₂ = 0) (h3pos : 0 < orient q₁ q₄ q₃)
    (h345 : orient q₃ q₄ q₅ ≠ 0) :
    SlabStep 5 l' q₆ [q₁, q₂, q₃, q₄, q₅, q₆] := by
  have h14 : q₁ 0 < q₄ 0 := h12.trans (h23.trans h34)
  have h35 : q₃ 0 < q₅ 0 := h34.trans h45
  have hq2_seg : q₂ ∈ segment ℝ q₁ q₄ :=
    mem_segment_of_orient_zero h14 h124 h12.le (h23.trans h34).le
  -- Check `orient q₃ q₅ q₄`:
  -- If `orient q₃ q₅ q₄ < 0` (i.e., `q₄` strictly below `ℓ(q₃, q₅)`, which ALSO holds whenever
  -- `0 < orient q₁ q₄ q₅`!): then `(l', q₁, q₄, q₃, q₅, q₆)` is non-crossing!
  by_cases h4below : orient q₃ q₅ q₄ < 0
  · have hdisj' : SegmentsNoncrossing q₁ q₄ q₃ q₅ := by
      by_cases h5pos : 0 < orient q₁ q₄ q₅
      · exact (segmentsNoncrossing_of_orient_pos_nonpos (p := q₁) (q := q₄)
          h3pos h5pos (by simp) (by simp)).symm
      · have h5le : orient q₁ q₄ q₅ ≤ 0 := not_lt.mp h5pos
        have h3y : lineY q₁ q₄ (q₃ 0) < q₃ 1 := (orient_pos_iff_lineY_lt h14).mp h3pos
        have h5y : q₅ 1 ≤ lineY q₁ q₄ (q₅ 0) := by
          have := orient_eq_mul_sub_lineY h14.ne q₅; nlinarith
        have hsl : slope q₃ q₅ < slope q₁ q₄ := by
          have := lineY_sub_lineY q₃ q₅ q₁ q₄ (q₃ 0) (q₅ 0)
          rw [lineY_left, lineY_right h35.ne] at this; nlinarith
        have h4y : q₄ 1 < lineY q₃ q₅ (q₄ 0) := (orient_neg_iff_lt_lineY h35).mp h4below
        have h1y : q₁ 1 < lineY q₃ q₅ (q₁ 0) := by
          have := lineY_sub_lineY q₁ q₄ q₃ q₅ (q₁ 0) (q₄ 0)
          rw [lineY_left, lineY_right h14.ne] at this; nlinarith
        have h1neg : orient q₃ q₅ q₁ < 0 := (orient_neg_iff_lt_lineY h35).mpr h1y
        exact (segmentsNoncrossing_of_orient_nonneg_neg (p := q₃) (q := q₅)
          (by simp) (by simp) h1neg h4below).symm
    have hnc : (PolygonalPath.mk [l', q₁, q₄, q₃, q₅,
      q₆] (List.cons_ne_nil _ _)).IsNoncrossing := by
      apply isNoncrossing_path5
      · exact ne_of_x_lt h01
      · exact ne_of_x_lt (h01.trans h14)
      · exact ne_of_x_lt (h01.trans (h12.trans h23))
      · exact ne_of_x_lt (by linarith)
      · exact ne_of_x_lt (by linarith)
      · exact ne_of_x_lt h14
      · exact ne_of_x_lt (h12.trans h23)
      · exact ne_of_x_lt (by linarith)
      · exact ne_of_x_lt (by linarith)
      · exact ne_of_x_lt h34 |>.symm
      · exact ne_of_x_lt h45
      · exact ne_of_x_lt (h45.trans h56)
      · exact ne_of_x_lt h35
      · exact ne_of_x_lt (h35.trans h56)
      · exact ne_of_x_lt h56
      · exact segmentsNoncrossing_of_shared_x h01 h14
      · exact segmentsNoncrossing_of_x_lt (by apply max_lt <;> apply lt_min <;> linarith)
      · exact segmentsNoncrossing_of_x_lt (by apply max_lt <;> apply lt_min <;> linarith)
      · exact segmentsNoncrossing_of_x_lt (by apply max_lt <;> apply lt_min <;> linarith)
      · exact segmentsNoncrossing_of_shared_orient (by linarith)
      · exact hdisj'
      · exact segmentsNoncrossing_of_x_lt (by apply max_lt <;> apply lt_min <;> linarith)
      · exact segmentsNoncrossing_of_shared_orient
          (by rw [orient_swap_left]; exact neg_ne_zero.mpr h345)
      · exact segmentsNoncrossing_of_x_lt (by apply max_lt <;> apply lt_min <;> linarith)
      · exact segmentsNoncrossing_of_shared_x h35 h56
    refine mkSlabStep5 hnc h01 (h01.trans h14) (h01.trans (h12.trans h23)) (by linarith)
      (by linarith) (by linarith) (h45.trans h56) (h35.trans h56) h56 ?_
    intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl
    · exact mem_support_mk_vertex _ (by simp) (by simp)
    · exact mem_support_mk_seg _ 1 (by simp) hq2_seg
    · exact mem_support_mk_vertex _ (by simp) (by simp)
    · exact mem_support_mk_vertex _ (by simp) (by simp)
    · exact mem_support_mk_vertex _ (by simp) (by simp)
    · exact mem_support_mk_vertex _ (by simp) (by simp)
  · -- `0 < orient q₃ q₅ q₄` (since `orient q₃ q₄ q₅ ≠ 0`):
    -- Then `q₄` is strictly ABOVE `ℓ(q₃, q₅)`, so ray `q₂ → q₃` and ray `q₅ → q₄` intersect at
    -- `w = lineInter q₂ q₃ q₄ q₅` with `q₃ 0 < w 0 < q₄ 0`! Strictly `x`-monotone path `(l', q₁,
    -- q₂, w, q₅, q₆)`!
    have h4above : 0 < orient q₃ q₅ q₄ := by
      have hne : orient q₃ q₅ q₄ ≠ 0 := by rw [orient_swap_right]; exact neg_ne_zero.mpr h345
      exact lt_of_le_of_ne (not_lt.mp h4below) hne.symm
    -- At `q₃ 0`: `lineY q₂ q₃ (q₃ 0) = q₃ 1 < lineY q₄ q₅ (q₃ 0)` (since `0 < orient q₃ q₅ q₄` ↔
    -- `q₃` below `ℓ(q₄, q₅)`!)
    have h1 : lineY q₂ q₃ (q₃ 0) < lineY q₄ q₅ (q₃ 0) := by
      rw [lineY_right h23.ne]
      have hneg : orient q₄ q₅ q₃ < 0 := by
        have : orient q₄ q₅ q₃ = -orient q₃ q₅ q₄ := by simp only [orient_eq]; ring
        linarith
      exact (orient_neg_iff_lt_lineY h45).mp hneg
    -- At `q₄ 0`: `lineY q₄ q₅ (q₄ 0) = q₄ 1 < lineY q₂ q₃ (q₄ 0)` (since `q₂, q₄ ∈ ℓ(q₁, q₄)` and
    -- `q₃` is above `ℓ(q₁, q₄)`)
    have h2 : lineY q₄ q₅ (q₄ 0) < lineY q₂ q₃ (q₄ 0) := by
      rw [lineY_left]
      have hq2y : q₂ 1 = lineY q₁ q₄ (q₂ 0) := (orient_zero_iff_eq_lineY h14.ne).mp h124
      have hq3y : lineY q₁ q₄ (q₃ 0) < q₃ 1 := (orient_pos_iff_lineY_lt h14).mp h3pos
      have hsl : slope q₁ q₄ < slope q₂ q₃ := by
        have := lineY_sub_lineY q₁ q₄ q₂ q₃ (q₂ 0) (q₃ 0)
        rw [lineY_left, lineY_right h23.ne] at this; nlinarith
      have := lineY_sub_lineY q₁ q₄ q₂ q₃ (q₂ 0) (q₄ 0)
      rw [lineY_left, lineY_right h14.ne] at this; nlinarith
    have hspec := lineInter_spec_of_cross_up h23.ne h45.ne h34 h1 h2
    let w := lineInter q₂ q₃ q₄ q₅
    have h3w : q₃ 0 < w 0 := hspec.1
    have hw4 : w 0 < q₄ 0 := hspec.2.1
    have hq3_seg : q₃ ∈ segment ℝ q₂ w :=
      mem_segment_of_orient_zero (h23.trans h3w)
        (by rw [orient_swap_right]; exact neg_eq_zero.mpr hspec.2.2.1) h23.le h3w.le
    have hq4_seg : q₄ ∈ segment ℝ w q₅ :=
      mem_segment_of_orient_zero (hw4.trans h45)
        (by
          have hw1 : w 1 = lineY q₄ q₅ (w 0) := (orient_zero_iff_eq_lineY h45.ne).mp hspec.2.2.2
          have d1 : q₅ 0 - q₄ 0 ≠ 0 := by linarith
          simp only [orient_eq, lineY_eq, slope_eq] at hw1 ⊢
          field_simp [d1] at hw1 ⊢; nlinarith) hw4.le h45.le
    refine xMonoSlabStep5 h01 h12 (h23.trans h3w) (hw4.trans h45) h56 ?_
    intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl
    · exact mem_support_mk_vertex _ (by simp) (by simp)
    · exact mem_support_mk_vertex _ (by simp) (by simp)
    · exact mem_support_mk_seg _ 2 (by simp) hq3_seg
    · exact mem_support_mk_seg _ 3 (by simp) hq4_seg
    · exact mem_support_mk_vertex _ (by simp) (by simp)
    · exact mem_support_mk_vertex _ (by simp) (by simp)

end Papers.arxiv_2507_06477
