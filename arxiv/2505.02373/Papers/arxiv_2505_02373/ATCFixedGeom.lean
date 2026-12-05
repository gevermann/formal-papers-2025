module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Byeonguk Kang, Hwi Kim, Hee-Kap Ahn,
   "Guarding Terrains with Guards on a Line", arXiv:2505.02373,
   https://arxiv.org/abs/2505.02373. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2505_02373.HullDeque

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Geometry and Greedy Dominance for Fixed-Altitude Guarding

This file provides the geometric lemmas and greedy-dominance optimality framework supporting the
$O(n)$-time fixed-altitude terrain guarding algorithm (**Lemma 9**, `lem:ATC.comparison_time`,
`main.tex:583-588`; Theorem 3 in Daescu et al. 2019).

## Main definitions

- `Papers.arxiv_2505_02373.shadowHitPoint`: intersection of a shadow ray from `(u_x, h)` of
  slope `M` with an edge segment `[a, b]`.
- `Papers.arxiv_2505_02373.Terrain.GreedyDominates`: prefix dominance property asserting that a
  greedy guard prefix covers at least as much as the corresponding prefix of any valid cover.

## Main results

- `Papers.arxiv_2505_02373.Terrain.shadowHitPoint_spec`: exact geometric characterization of the
  shadow hit point splitting an edge into unseen and visible sub-segments.
- `Papers.arxiv_2505_02373.Terrain.le_fPoint_on_subseg`: convexity of `fPoint` along any
  sub-segment of a terrain edge.
- `Papers.arxiv_2505_02373.Terrain.exists_fPoint_lt_on_open_subseg`: open-subsegment sharpness
  for `fPoint`.
- `Papers.arxiv_2505_02373.Terrain.greedyDominates_append`: inductive extension of greedy
  dominance.
-/

public section

namespace Papers.arxiv_2505_02373

/-- Intersection point of the shadow ray from `(u_x, h)` of slope `M` with segment `[a, b]`. -/
noncomputable def shadowHitPoint (u_x h M : ℝ) (a b : ℝ × ℝ) : ℝ × ℝ :=
  let da := (h + M * (a.1 - u_x)) - a.2
  let db := b.2 - (h + M * (b.1 - u_x))
  let t := da / (da + db)
  (a.1 + t * (b.1 - a.1), a.2 + t * (b.2 - a.2))

namespace Terrain

variable (T : Terrain)

/-- Every point on `T.graph` has `y`-coordinate at most `T.maxY`. -/
theorem point_y_le_maxY {p : ℝ × ℝ} (hp : p ∈ T.graph) : p.2 ≤ T.maxY := by
  have h := (T.mem_graph_iff p).mp hp
  rw [h.2.2]
  exact T.eval_le_maxY h.1 h.2.1

/-- Vertical visibility helper using `T.maxY ≤ h`. -/
theorem visible_vertical_of_maxY {p : ℝ × ℝ} {h : ℝ} (hh : T.maxY ≤ h) (hp : p ∈ T.graph) :
    T.Visible (p.1, h) p :=
  T.visible_vertical hp ((T.point_y_le_maxY hp).trans hh)

/-- The left endpoint of edge `e` belongs to `T.edgeSeg e`. -/
theorem leftVert_mem_edgeSeg (e : Fin T.numEdges) : T.leftVert e ∈ T.edgeSeg e :=
  (T.mem_edgeSeg_iff e (T.leftVert e)).mpr
    ⟨le_rfl, (T.leftVert_x_lt_rightVert_x e).le, (T.edgeLine_left e).symm⟩

/-- The right endpoint of edge `e` belongs to `T.edgeSeg e`. -/
theorem rightVert_mem_edgeSeg (e : Fin T.numEdges) : T.rightVert e ∈ T.edgeSeg e :=
  (T.mem_edgeSeg_iff e (T.rightVert e)).mpr
    ⟨(T.leftVert_x_lt_rightVert_x e).le, le_rfl, (T.edgeLine_right e).symm⟩

/-- Geometric specification of `shadowHitPoint` on an edge `e`: `q` lies on `T.edgeSeg e` with
`a.1 < q.1 ≤ b.1`, lies on the shadow ray `y = h + M * (x - u_x)`, and splits `T.edgeSeg e` into
the unseen prefix (`p.1 < q.1`) and visible suffix (`q.1 ≤ p.1`). -/
theorem shadowHitPoint_spec {e : Fin T.numEdges} {u_x h M : ℝ}
    (ha_lt : (T.leftVert e).2 < h + M * ((T.leftVert e).1 - u_x))
    (hb_ge : h + M * ((T.rightVert e).1 - u_x) ≤ (T.rightVert e).2) :
    let a := T.leftVert e
    let b := T.rightVert e
    let q := shadowHitPoint u_x h M a b
    q ∈ T.edgeSeg e ∧ a.1 < q.1 ∧ q.1 ≤ b.1 ∧
    q.2 = h + M * (q.1 - u_x) ∧
    (∀ p ∈ T.edgeSeg e, p.1 < q.1 → p.2 < h + M * (p.1 - u_x)) ∧
    (∀ p ∈ T.edgeSeg e, q.1 ≤ p.1 → h + M * (p.1 - u_x) ≤ p.2) := by
  set a := T.leftVert e
  set b := T.rightVert e
  set da := (h + M * (a.1 - u_x)) - a.2
  set db := b.2 - (h + M * (b.1 - u_x))
  set t := da / (da + db)
  set q := shadowHitPoint u_x h M a b
  have hda : 0 < da := sub_pos.mpr ha_lt
  have hdb : 0 ≤ db := sub_nonneg.mpr hb_ge
  have hsum : 0 < da + db := by linarith
  have ht_pos : 0 < t := div_pos hda hsum
  have ht_le : t ≤ 1 := (div_le_one hsum).mpr (by linarith)
  have hdx : 0 < b.1 - a.1 := T.edgeDx_pos e
  have hq1 : q.1 = a.1 + t * (b.1 - a.1) := rfl
  have hq2 : q.2 = a.2 + t * (b.2 - a.2) := rfl
  have hqa : a.1 < q.1 := by rw [hq1]; nlinarith
  have hqb : q.1 ≤ b.1 := by rw [hq1]; nlinarith
  have hq_line : q.2 = T.edgeLine e q.1 := by
    rw [hq2, T.edgeLine_eq, T.edgeSlope_eq, hq1]
    have hne : (T.rightVert e).1 - (T.leftVert e).1 ≠ 0 := hdx.ne'
    dsimp only [a, b]
    field_simp [hne]
    ring
  have hq_mem : q ∈ T.edgeSeg e := (T.mem_edgeSeg_iff e q).mpr ⟨hqa.le, hqb, hq_line⟩
  have hq_ray : q.2 = h + M * (q.1 - u_x) := by
    rw [hq1, hq2]
    dsimp only [t, da, db]
    have hne : h + M * (a.1 - u_x) - a.2 + (b.2 - (h + M * (b.1 - u_x))) ≠ 0 := hsum.ne'
    field_simp [hne]
    ring
  have hslope_gt : M < T.edgeSlope e := by
    rw [T.edgeSlope_eq, lt_div_iff₀ hdx]
    nlinarith
  have hdiff : ∀ p ∈ T.edgeSeg e,
      p.2 - (h + M * (p.1 - u_x)) = (T.edgeSlope e - M) * (p.1 - q.1) := by
    intro p hp
    have hp' := (T.mem_edgeSeg_iff e p).mp hp
    rw [hp'.2.2, T.edgeLine_eq]
    have hq_line' : a.2 + T.edgeSlope e * (q.1 - a.1) = h + M * (q.1 - u_x) := by
      rw [← T.edgeLine_eq, ← hq_line, hq_ray]
    linarith
  refine ⟨hq_mem, hqa, hqb, hq_ray, fun p hp hlt => ?_, fun p hp hge => ?_⟩
  · have := hdiff p hp
    nlinarith
  · have := hdiff p hp
    nlinarith

/-- Helper: if `p, q ∈ T.graph` share the same `x`-coordinate then `p = q`. -/
theorem eq_of_mem_graph_of_fst_eq {p q : ℝ × ℝ} (hp : p ∈ T.graph) (hq : q ∈ T.graph)
    (hx : p.1 = q.1) : p = q := by
  have hp' := (T.mem_graph_iff p).mp hp
  have hq' := (T.mem_graph_iff q).mp hq
  ext
  · exact hx
  · rw [hp'.2.2, hq'.2.2, hx]

/-- Helper: if a vertex `v_j` lies strictly right of `p ∈ T.edgeSeg e`, then `T.rightVert e ≤ v_j`
in `x`-coordinate. -/
theorem rightVert_x_le_of_edge_lt {e : Fin T.numEdges} {p : ℝ × ℝ} {j : Fin T.n}
    (hp : p ∈ T.edgeSeg e) (hjp : p.1 < (T.verts j).1) :
    (T.rightVert e).1 ≤ (T.verts j).1 := by
  have hp' := (T.mem_edgeSeg_iff e p).mp hp
  have hjl : (T.verts (T.leftIdx e)).1 < (T.verts j).1 := by
    rw [← T.leftVert_eq]; exact hp'.1.trans_lt hjp
  have hlt_idx : T.leftIdx e < j := T.strictMono_x.lt_iff_lt.mp hjl
  have hge_idx : T.rightIdx e ≤ j := by
    change (T.rightIdx e).val ≤ j.val
    rw [T.rightIdx_val]
    exact Nat.succ_le_of_lt hlt_idx
  rw [T.rightVert_eq]
  exact T.strictMono_x.monotone hge_idx

/-- Helper: if `(x, h)` sees both `a` and `b` on `T.edgeSeg e` with `a.1 ≤ p.1 ≤ b.1 ≤ x`, then
`(x, h)` sees `p ∈ T.edgeSeg e`. -/
private lemma visible_on_subseg_of_endpoints {e : Fin T.numEdges} {a b p : ℝ × ℝ} {h x : ℝ}
    (hh : T.maxY ≤ h) (ha : a ∈ T.edgeSeg e) (hb : b ∈ T.edgeSeg e) (hp : p ∈ T.edgeSeg e)
    (hap : a.1 ≤ p.1) (hpb : p.1 ≤ b.1) (hbx : b.1 ≤ x)
    (hva : T.Visible (x, h) a) (hvb : T.Visible (x, h) b) :
    T.Visible (x, h) p := by
  rcases (hap.trans hpb).eq_or_lt with hab_eq | hab_lt
  · have hpa : p = a :=
      T.eq_of_mem_graph_of_fst_eq (T.edgeSeg_subset_graph e hp) (T.edgeSeg_subset_graph e ha)
        (by linarith)
    rwa [hpa]
  · rcases (hpb.trans hbx).eq_or_lt with hpx_eq | hpx_lt
    · have hpb_eq : p = b :=
        T.eq_of_mem_graph_of_fst_eq (T.edgeSeg_subset_graph e hp) (T.edgeSeg_subset_graph e hb)
          (by linarith)
      rwa [hpb_eq]
    · rw [T.visible_altitude_iff_right hh (T.edgeSeg_subset_graph e hp) hpx_lt]
      intro j hjp hjx
      have hja : a.1 < (T.verts j).1 := hap.trans_lt hjp
      have ha_vis := (T.visible_altitude_iff_right hh (T.edgeSeg_subset_graph e ha)
        (hap.trans_lt hpx_lt)).mp hva j hja hjx
      have hp' := (T.mem_edgeSeg_iff e p).mp hp
      have ha' := (T.mem_edgeSeg_iff e a).mp ha
      have hb' := (T.mem_edgeSeg_iff e b).mp hb
      have hjb_ge : b.1 ≤ (T.verts j).1 := hb'.2.1.trans (T.rightVert_x_le_of_edge_lt hp hjp)
      have hb_ineq : ((T.verts j).2 - b.2) * (x - b.1) ≤ (h - b.2) * ((T.verts j).1 - b.1) := by
        rcases hjb_ge.eq_or_lt with heq | hlt
        · have hbe : b = T.verts j :=
            T.eq_of_mem_graph_of_fst_eq (T.edgeSeg_subset_graph e hb) (T.vert_mem_graph j) heq
          rw [← hbe]; nlinarith
        · exact (T.visible_altitude_iff_right hh (T.edgeSeg_subset_graph e hb)
            (hlt.trans_le hjx)).mp hvb j hlt hjx
      have hdx_ab : 0 < b.1 - a.1 := sub_pos.mpr hab_lt
      have hp_comb : p.2 = a.2 + (b.2 - a.2) * (p.1 - a.1) / (b.1 - a.1) := by
        rw [hp'.2.2, ha'.2.2, hb'.2.2, T.edgeLine_eq, T.edgeLine_eq, T.edgeLine_eq]
        field_simp [hdx_ab.ne']
        ring
      have hmul : (b.1 - a.1) * (((T.verts j).2 - p.2) * (x - p.1) -
            (h - p.2) * ((T.verts j).1 - p.1)) =
          (b.1 - p.1) * (((T.verts j).2 - a.2) * (x - a.1) -
            (h - a.2) * ((T.verts j).1 - a.1)) +
          (p.1 - a.1) * (((T.verts j).2 - b.2) * (x - b.1) -
            (h - b.2) * ((T.verts j).1 - b.1)) := by
        rw [hp_comb]
        field_simp [hdx_ab.ne']
        ring
      have hle_prod : (b.1 - a.1) * (((T.verts j).2 - p.2) * (x - p.1) -
          (h - p.2) * ((T.verts j).1 - p.1)) ≤ 0 := by
        rw [hmul]; nlinarith
      linarith [nonpos_of_mul_nonpos_right hle_prod hdx_ab]

/-- Convexity of `fPoint` along any sub-segment `[a, b]` of a terrain edge `e`. -/
theorem le_fPoint_on_subseg {e : Fin T.numEdges} {a b p : ℝ × ℝ} {h : ℝ} {r : WithTop ℝ}
    (hh : T.maxY ≤ h) (ha : a ∈ T.edgeSeg e) (hb : b ∈ T.edgeSeg e) (hp : p ∈ T.edgeSeg e)
    (hap : a.1 ≤ p.1) (hpb : p.1 ≤ b.1)
    (hra : r ≤ T.fPoint a h) (hrb : r ≤ T.fPoint b h) :
    r ≤ T.fPoint p h := by
  cases r with
  | top =>
    have hfa : T.fPoint a h = ⊤ := top_le_iff.mp hra
    have hfb : T.fPoint b h = ⊤ := top_le_iff.mp hrb
    rw [top_le_iff]
    by_contra hne
    cases hfp : T.fPoint p h with
    | top => exact hne hfp
    | coe fx =>
      set x := max (b.1 + 1) (fx + 1)
      have hxb : b.1 < x := by linarith [le_max_left (b.1 + 1) (fx + 1)]
      have hxf : fx < x := by linarith [le_max_right (b.1 + 1) (fx + 1)]
      have hva : T.Visible (x, h) a :=
        (T.visible_right_iff_le_fPoint hh (T.edgeSeg_subset_graph e ha)
          (hap.trans (hpb.trans hxb.le))).mpr (by rw [hfa]; exact le_top)
      have hvb : T.Visible (x, h) b :=
        (T.visible_right_iff_le_fPoint hh (T.edgeSeg_subset_graph e hb) hxb.le).mpr
          (by rw [hfb]; exact le_top)
      have hvp := T.visible_on_subseg_of_endpoints hh ha hb hp hap hpb hxb.le hva hvb
      have hle_fp := (T.visible_right_iff_le_fPoint hh (T.edgeSeg_subset_graph e hp)
        (hpb.trans hxb.le)).mp hvp
      rw [hfp] at hle_fp
      exact hxf.not_ge (WithTop.coe_le_coe.mp hle_fp)
  | coe x =>
    rcases le_or_gt b.1 x with hbx | hxb
    · have hva : T.Visible (x, h) a :=
        (T.visible_right_iff_le_fPoint hh (T.edgeSeg_subset_graph e ha)
          (hap.trans (hpb.trans hbx))).mpr hra
      have hvb : T.Visible (x, h) b :=
        (T.visible_right_iff_le_fPoint hh (T.edgeSeg_subset_graph e hb) hbx).mpr hrb
      have hvp := T.visible_on_subseg_of_endpoints hh ha hb hp hap hpb hbx hva hvb
      exact (T.visible_right_iff_le_fPoint hh (T.edgeSeg_subset_graph e hp)
        (hpb.trans hbx)).mp hvp
    · rcases le_or_gt p.1 x with hpx | hxp
      · have hvp : T.Visible (x, h) p := by
          rcases hpx.eq_or_lt with rfl | hpx_lt
          · exact T.visible_vertical_of_maxY hh (T.edgeSeg_subset_graph e hp)
          · rw [T.visible_altitude_iff_right hh (T.edgeSeg_subset_graph e hp) hpx_lt]
            intro j hjp hjx
            exfalso
            have hb' := (T.mem_edgeSeg_iff e b).mp hb
            have hjb : b.1 ≤ (T.verts j).1 := hb'.2.1.trans (T.rightVert_x_le_of_edge_lt hp hjp)
            linarith
        exact (T.visible_right_iff_le_fPoint hh (T.edgeSeg_subset_graph e hp) hpx).mp hvp
      · exact (WithTop.coe_le_coe.mpr hxp.le).trans (T.le_fPoint hh)

/-- Algebraic perturbation lemma: if `q` lies strictly left of `v` with `q.2 < v.2` and
`rayHitX q v h < x`, then points `p = (1 - t) q + t p₀` for small `t ∈ (0, 1)` also satisfy
`p.1 < v.1`, `p.2 < v.2`, and `rayHitX p v h < x`. -/
private lemma perturb_rayHitX_lt {p₀ q v : ℝ × ℝ} {h x : ℝ}
    (hqv : q.1 < v.1) (hqy : q.2 < v.2) (hhit : rayHitX q v h < x) :
    ∃ t ∈ Set.Ioo (0 : ℝ) 1,
      let p := (q.1 + t * (p₀.1 - q.1), q.2 + t * (p₀.2 - q.2))
      p.1 < v.1 ∧ p.2 < v.2 ∧ rayHitX p v h < x := by
  have hdx : 0 < v.1 - q.1 := sub_pos.mpr hqv
  have hdy : 0 < v.2 - q.2 := sub_pos.mpr hqy
  set L0 := (v.2 - q.2) * (x - q.1) - (h - q.2) * (v.1 - q.1)
  have hL0 : 0 < L0 := by
    rw [rayHitX_eq] at hhit
    have h1 : (h - q.2) * (v.1 - q.1) / (v.2 - q.2) < x - q.1 := by linarith
    have h2 := (div_lt_iff₀ hdy).mp h1
    dsimp only [L0]
    linarith
  set dx0 := p₀.1 - q.1
  set dy0 := p₀.2 - q.2
  set c1 := -dy0 * (x - q.1) - (v.2 - q.2) * dx0 + dy0 * (v.1 - q.1) + (h - q.2) * dx0
  set t1 := (v.1 - q.1) / (2 * (|dx0| + 1))
  set t2 := (v.2 - q.2) / (2 * (|dy0| + 1))
  set t3 := L0 / (2 * (|c1| + 1))
  set t := min (1 / 2) (min t1 (min t2 t3))
  have ht1 : 0 < t1 := div_pos hdx (by positivity)
  have ht2 : 0 < t2 := div_pos hdy (by positivity)
  have ht3 : 0 < t3 := div_pos hL0 (by positivity)
  have ht_pos : 0 < t := lt_min (by norm_num) (lt_min ht1 (lt_min ht2 ht3))
  have ht_lt1 : t < 1 := (min_le_left _ _).trans_lt (by norm_num)
  have ht_le1 : t ≤ t1 := (min_le_right _ _).trans (min_le_left _ _)
  have ht_le2 : t ≤ t2 := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have ht_le3 : t ≤ t3 := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
  have bound : ∀ (B d : ℝ), 0 < B → t ≤ B / (2 * (|d| + 1)) → t * |d| < B := by
    intro B d hB hle
    have hpos : (0 : ℝ) < |d| + 1 := by positivity
    have h1 : t * (|d| + 1) ≤ B / 2 := by
      have := mul_le_mul_of_nonneg_right hle hpos.le
      have heq : B / (2 * (|d| + 1)) * (|d| + 1) = B / 2 := by field_simp [hpos.ne']
      linarith
    nlinarith [abs_nonneg d]
  have hm1 : t * |dx0| < v.1 - q.1 := bound _ _ hdx ht_le1
  have hm2 : t * |dy0| < v.2 - q.2 := bound _ _ hdy ht_le2
  have hm3 : t * |c1| < L0 := bound _ _ hL0 ht_le3
  have hp_x : q.1 + t * dx0 < v.1 := by
    have := mul_le_mul_of_nonneg_left (le_abs_self dx0) ht_pos.le
    linarith
  have hp_y : q.2 + t * dy0 < v.2 := by
    have := mul_le_mul_of_nonneg_left (le_abs_self dy0) ht_pos.le
    linarith
  refine ⟨t, ⟨ht_pos, ht_lt1⟩, hp_x, hp_y, ?_⟩
  have hL_ident :
      (v.2 - (q.2 + t * dy0)) * (x - (q.1 + t * dx0)) -
        (h - (q.2 + t * dy0)) * (v.1 - (q.1 + t * dx0)) = L0 + t * c1 := by
    dsimp only [L0, c1]
    ring
  have hLt_pos : 0 < L0 + t * c1 := by
    have := neg_abs_le c1
    nlinarith
  have hpy_pos : 0 < v.2 - (q.2 + t * dy0) := sub_pos.mpr hp_y
  rw [rayHitX_eq]
  have hdiv : (h - (q.2 + t * dy0)) * (v.1 - (q.1 + t * dx0)) / (v.2 - (q.2 + t * dy0)) <
      x - (q.1 + t * dx0) := by
    rw [div_lt_iff₀ hpy_pos]
    linarith
  dsimp only [dx0, dy0] at hdiv
  linarith

/-- Endpoint sharpness on an open sub-segment `(a, b) ⊆ T.edgeSeg e`: if either endpoint
`q ∈ {a, b}` has a blocker vertex `v` strictly right of `q` with `q.2 < v.2` and
`rayHitX q (T.verts v) h < x`, then some interior point `p ∈ (a, b)` satisfies `T.fPoint p h < x`.
-/
theorem exists_fPoint_lt_on_open_subseg {e : Fin T.numEdges} {a b : ℝ × ℝ} {h x : ℝ}
    (ha : a ∈ T.edgeSeg e) (hb : b ∈ T.edgeSeg e) (hab : a.1 < b.1)
    {q : ℝ × ℝ} (hq : q = a ∨ q = b)
    {v : Fin T.n} (hqv : q.1 < (T.verts v).1) (hqy : q.2 < (T.verts v).2)
    (hhit : rayHitX q (T.verts v) h < x) :
    ∃ p ∈ T.edgeSeg e, a.1 < p.1 ∧ p.1 < b.1 ∧ T.fPoint p h < (x : WithTop ℝ) := by
  have ha' := (T.mem_edgeSeg_iff e a).mp ha
  have hb' := (T.mem_edgeSeg_iff e b).mp hb
  have hdx_ab : 0 < b.1 - a.1 := sub_pos.mpr hab
  rcases hq with hqa | hqb
  · rw [hqa] at hqv hqy hhit
    obtain ⟨t, ⟨ht0, ht1⟩, hpv, hpy, hphit⟩ :=
      perturb_rayHitX_lt (p₀ := b) hqv hqy hhit
    set p := (a.1 + t * (b.1 - a.1), a.2 + t * (b.2 - a.2))
    have hpa : a.1 < p.1 := by dsimp only [p]; nlinarith
    have hpb : p.1 < b.1 := by dsimp only [p]; nlinarith
    have hp_line : p.2 = T.edgeLine e p.1 := by
      dsimp only [p]
      rw [T.edgeLine_eq, ha'.2.2, hb'.2.2, T.edgeLine_eq, T.edgeLine_eq]
      ring
    have hp_mem : p ∈ T.edgeSeg e :=
      (T.mem_edgeSeg_iff e p).mpr ⟨ha'.1.trans hpa.le, hpb.le.trans hb'.2.1, hp_line⟩
    exact ⟨p, hp_mem, hpa, hpb,
      (T.fPoint_le_rayHitX hpv hpy).trans_lt (WithTop.coe_lt_coe.mpr hphit)⟩
  · rw [hqb] at hqv hqy hhit
    obtain ⟨t, ⟨ht0, ht1⟩, hpv, hpy, hphit⟩ :=
      perturb_rayHitX_lt (p₀ := a) hqv hqy hhit
    set p := (b.1 + t * (a.1 - b.1), b.2 + t * (a.2 - b.2))
    have hpa : a.1 < p.1 := by dsimp only [p]; nlinarith
    have hpb : p.1 < b.1 := by dsimp only [p]; nlinarith
    have hp_line : p.2 = T.edgeLine e p.1 := by
      dsimp only [p]
      rw [T.edgeLine_eq, ha'.2.2, hb'.2.2, T.edgeLine_eq, T.edgeLine_eq]
      ring
    have hp_mem : p ∈ T.edgeSeg e :=
      (T.mem_edgeSeg_iff e p).mpr ⟨ha'.1.trans hpa.le, hpb.le.trans hb'.2.1, hp_line⟩
    exact ⟨p, hp_mem, hpa, hpb,
      (T.fPoint_le_rayHitX hpv hpy).trans_lt (WithTop.coe_lt_coe.mpr hphit)⟩

/-! ### Greedy dominance optimality framework -/

/-- A list of guard $x$-coordinates `gs` on $L(h)$ dominates every valid cover `G` on $L(h)$
prefix-by-prefix: `gs.length ≤ G.length` and the first `gs.length` guards of `G` (sorted) cover
a subset of what `gs` covers. -/
def GreedyDominates (h : ℝ) (gs : List ℝ) : Prop :=
  ∀ (G : List ℝ), G.Pairwise (· < ·) →
    T.Covers (G.map (fun x => (x, h))).toFinset →
    gs.length ≤ G.length ∧
      ∀ p ∈ T.graph, (∃ x ∈ G.take gs.length, T.Visible (x, h) p) →
        ∃ g ∈ gs, T.Visible (g, h) p

/-- Unfolding characterization of `GreedyDominates`. -/
theorem greedyDominates_apply {h : ℝ} {gs G : List ℝ} (hdom : T.GreedyDominates h gs)
    (hGpw : G.Pairwise (· < ·)) (hGcov : T.Covers (G.map (fun x => (x, h))).toFinset) :
    gs.length ≤ G.length ∧
      ∀ p ∈ T.graph, (∃ x ∈ G.take gs.length, T.Visible (x, h) p) →
        ∃ g ∈ gs, T.Visible (g, h) p :=
  hdom G hGpw hGcov

/-- Empty guard list trivially satisfies `GreedyDominates`. -/
theorem greedyDominates_nil (h : ℝ) : T.GreedyDominates h [] := by
  intro G _ _
  exact ⟨Nat.zero_le _, fun _ _ ⟨_, hx, _⟩ => by simp at hx⟩

/-- Extending a dominating greedy prefix `gs` by `r_x` (the exact infimum of `fPoint p h` over
unseen points) preserves `GreedyDominates`. -/
theorem greedyDominates_append {h r_x : ℝ} {gs : List ℝ} (hh : T.maxY ≤ h)
    (hdom : T.GreedyDominates h gs)
    (hne : ∃ p ∈ T.graph, ∀ g ∈ gs, ¬ T.Visible (g, h) p)
    (hle : ∀ p ∈ T.graph, (∀ g ∈ gs, ¬ T.Visible (g, h) p) → (r_x : WithTop ℝ) ≤ T.fPoint p h)
    (hsharp : ∀ x, r_x < x →
      ∃ p ∈ T.graph, (∀ g ∈ gs, ¬ T.Visible (g, h) p) ∧ T.fPoint p h < (x : WithTop ℝ)) :
    T.GreedyDominates h (gs ++ [r_x]) := by
  intro G hGpw hGcov
  obtain ⟨hlen, hsub⟩ := hdom G hGpw hGcov
  have hgt : gs.length < G.length := by
    rcases hlen.eq_or_lt with heq | hlt
    · exfalso
      obtain ⟨p, hp, hunseen⟩ := hne
      obtain ⟨u, hu, hvis⟩ := (T.covers_iff _).mp hGcov p hp
      simp only [List.mem_toFinset, List.mem_map] at hu
      obtain ⟨x, hx, rfl⟩ := hu
      have hx_take : x ∈ G.take gs.length := by rw [heq, List.take_length]; exact hx
      obtain ⟨g, hg, hgvis⟩ := hsub p hp ⟨x, hx_take, hvis⟩
      exact hunseen g hg hgvis
    · exact hlt
  refine ⟨by simp [Nat.succ_le_of_lt hgt], fun p hp ⟨x, hx, hvis⟩ => ?_⟩
  set w := G[gs.length]'hgt
  have hw_le : w ≤ r_x := by
    by_contra hlt_w
    have hrw : r_x < w := not_le.mp hlt_w
    obtain ⟨q, hq, hqunseen, hqf⟩ := hsharp w hrw
    obtain ⟨u, hu, hqvis⟩ := (T.covers_iff _).mp hGcov q hq
    simp only [List.mem_toFinset, List.mem_map] at hu
    obtain ⟨z, hz, rfl⟩ := hu
    obtain ⟨idx, hidx, rfl⟩ := List.getElem_of_mem hz
    rcases lt_or_ge idx gs.length with hlt_i | hge_i
    · have hz_take : G[idx]'hidx ∈ G.take gs.length := by
        rw [List.mem_iff_getElem]
        exact ⟨idx, by simp [hlt_i, hidx], by simp⟩
      obtain ⟨g, hg, hgvis⟩ := hsub q hq ⟨G[idx]'hidx, hz_take, hqvis⟩
      exact hqunseen g hg hgvis
    · have hwz : w ≤ G[idx]'hidx := by
        rcases hge_i.eq_or_lt with rfl | hlt_idx
        · exact le_rfl
        · exact (List.pairwise_iff_getElem.mp hGpw gs.length idx hgt hidx hlt_idx).le
      have hle_qf := ((T.visible_iff_mem_gPoint_fPoint hh hq).mp hqvis).2
      exact (hqf.trans_le (WithTop.coe_le_coe.mpr hwz)).not_ge hle_qf
  have htake_eq : G.take (gs.length + 1) = G.take gs.length ++ [w] :=
    List.take_succ_eq_append_getElem hgt
  rw [List.length_append, List.length_singleton, htake_eq] at hx
  rcases List.mem_append.mp hx with hx_pre | hx_w
  · obtain ⟨g, hg, hgvis⟩ := hsub p hp ⟨x, hx_pre, hvis⟩
    exact ⟨g, List.mem_append_left _ hg, hgvis⟩
  · rcases List.mem_singleton.mp hx_w with rfl
    by_cases hcov_pre : ∃ g ∈ gs, T.Visible (g, h) p
    · obtain ⟨g, hg, hgvis⟩ := hcov_pre
      exact ⟨g, List.mem_append_left _ hg, hgvis⟩
    · push Not at hcov_pre
      refine ⟨r_x, List.mem_append_right _ List.mem_cons_self, ?_⟩
      rcases le_or_gt p.1 r_x with hpr | hrp
      · exact (T.visible_right_iff_le_fPoint hh hp hpr).mpr (hle p hp hcov_pre)
      · exact T.visible_of_le_le_x hh hw_le hrp.le hvis

/-- Visibility from the rightmost guard `g` on $L(h)$ for points right of `g` is equivalent to
visibility from the entire prefix `gs` bounded above by `g`. -/
theorem covered_right_iff_last {h g : ℝ} {gs : List ℝ} (hh : T.maxY ≤ h)
    (hlast : ∀ u ∈ gs, u ≤ g) (hg : g ∈ gs) {p : ℝ × ℝ} (hgp : g ≤ p.1) :
    (∃ u ∈ gs, T.Visible (u, h) p) ↔ T.Visible (g, h) p := by
  constructor
  · rintro ⟨u, hu, hvis⟩
    exact T.visible_of_le_le_x hh (hlast u hu) hgp hvis
  · intro hvis
    exact ⟨g, hg, hvis⟩

/-- Rightward visibility from `(g, h)` of a point `p ∈ T.graph` with `g < p.1` is equivalent to
`segSlope (g, h) p` lying at or above `segSlope (g, h) (T.verts j)` for all vertices `v_j` with
`g < (T.verts j).1 < p.1`. -/
theorem visible_right_of_guard_iff_slope {h g : ℝ} {p : ℝ × ℝ} (hh : T.maxY ≤ h)
    (hp : p ∈ T.graph) (hgp : g < p.1) :
    T.Visible (g, h) p ↔
      ∀ j : Fin T.n, g < (T.verts j).1 → (T.verts j).1 < p.1 →
        segSlope (g, h) (T.verts j) ≤ segSlope (g, h) p := by
  rw [T.visible_altitude_iff_left hh hp hgp]
  constructor
  · intro hall j hgj hjp
    have hv := hall j hgj.le hjp
    have d1 : 0 < (T.verts j).1 - g := sub_pos.mpr hgj
    have d2 : 0 < p.1 - g := sub_pos.mpr hgp
    rw [segSlope_eq, segSlope_eq, div_le_div_iff₀ d1 d2]
    linarith
  · intro hall j hgj hjp
    rcases hgj.eq_or_lt with heq | hlt
    · have hjh : (T.verts j).2 ≤ h := (T.vert_y_le_maxY j).trans hh
      have d2 : 0 < p.1 - g := sub_pos.mpr hgp
      rw [← heq]
      nlinarith
    · have hs := hall j hlt hjp
      have d1 : 0 < (T.verts j).1 - g := sub_pos.mpr hlt
      have d2 : 0 < p.1 - g := sub_pos.mpr hgp
      rw [segSlope_eq, segSlope_eq, div_le_div_iff₀ d1 d2] at hs
      linarith

/-- Helper: placing a guard at `r_x` with `v_{k-1}.1 < r_x ≤ v_k.1` when `R = some r_x` dominates
all unseen points and covers everything up to `r_x`. -/
theorem place_guard_step {h r_x : ℝ} {k : ℕ} (hk : k < T.n) (hk1 : 1 ≤ k)
    (hh : T.maxY ≤ h) {gs : List ℝ} {A : List (ℝ × ℝ)}
    (hgs_pw : gs.Pairwise (· < ·))
    (hgs_le : ∀ g ∈ gs, g ≤ (T.verts ⟨k - 1, by omega⟩).1)
    (hdom : T.GreedyDominates h gs)
    (hA_mem : ∀ a ∈ A, a ∈ T.graph ∧ a.1 ≤ (T.verts ⟨k - 1, by omega⟩).1 ∧ ∀ g ∈ gs, g < a.1)
    (hR_bound : ∀ a ∈ A, ∀ j : Fin T.n, j.val < k → a.1 < (T.verts j).1 → a.2 < (T.verts j).2 →
      r_x ≤ rayHitX a (T.verts j) h)
    (hR_wit : ∃ a ∈ A, ∃ j : Fin T.n, j.val < k ∧ a.1 < (T.verts j).1 ∧ a.2 < (T.verts j).2 ∧
      rayHitX a (T.verts j) h = r_x)
    (hA_cov : ∀ p ∈ T.graph, p.1 ≤ (T.verts ⟨k - 1, by omega⟩).1 →
      (∀ g ∈ gs, ¬ T.Visible (g, h) p) →
      ∃ e : Fin T.numEdges, ∃ a ∈ A, ∃ b ∈ A,
        a ∈ T.edgeSeg e ∧ b ∈ T.edgeSeg e ∧ p ∈ T.edgeSeg e ∧ a.1 ≤ p.1 ∧ p.1 ≤ b.1)
    (hA_cl : ∀ a ∈ A, (∀ g ∈ gs, ¬ T.Visible (g, h) a) ∨
      ∀ (j : Fin T.n) (x : ℝ), a.1 < (T.verts j).1 → a.2 < (T.verts j).2 →
        rayHitX a (T.verts j) h < x →
        ∃ p ∈ T.graph, p.1 ≤ (T.verts ⟨k - 1, by omega⟩).1 ∧
          (∀ g ∈ gs, ¬ T.Visible (g, h) p) ∧ T.fPoint p h < (x : WithTop ℝ))
    (hA_ne : A ≠ [] → ∃ p ∈ T.graph, p.1 ≤ (T.verts ⟨k - 1, by omega⟩).1 ∧
      ∀ g ∈ gs, ¬ T.Visible (g, h) p)
    (hr_gt : (T.verts ⟨k - 1, by omega⟩).1 < r_x) (hr_le : r_x ≤ (T.verts ⟨k, hk⟩).1) :
    (gs ++ [r_x]).Pairwise (· < ·) ∧
    T.GreedyDominates h (gs ++ [r_x]) ∧
    (∀ p ∈ T.graph, p.1 ≤ r_x → ∃ u ∈ gs ++ [r_x], T.Visible (u, h) p) := by
  have hpw' : (gs ++ [r_x]).Pairwise (· < ·) := by
    rw [List.pairwise_append]
    refine ⟨hgs_pw, List.pairwise_singleton _ _, fun g hg y hy => ?_⟩
    rcases List.mem_singleton.mp hy with rfl
    exact (hgs_le g hg).trans_lt hr_gt
  have hr_fA : ∀ a ∈ A, (r_x : WithTop ℝ) ≤ T.fPoint a h := by
    intro a ha
    rw [T.le_fPoint_iff]
    intro j haj hay
    rw [WithTop.coe_le_coe]
    by_cases hjk : j.val < k
    · exact hR_bound a ha j hjk haj hay
    · have hkj : (⟨k, hk⟩ : Fin T.n) ≤ j := by change k ≤ j.val; omega
      have hge_v : (T.verts ⟨k, hk⟩).1 ≤ (T.verts j).1 := T.strictMono_x.monotone hkj
      exact hr_le.trans (hge_v.trans (rayHitX_ge_right_x haj hay ((T.vert_y_le_maxY j).trans hh)))
  have hle_all : ∀ p ∈ T.graph, (∀ g ∈ gs, ¬ T.Visible (g, h) p) →
      (r_x : WithTop ℝ) ≤ T.fPoint p h := by
    intro p hp hunseen
    rcases le_or_gt p.1 (T.verts ⟨k - 1, by omega⟩).1 with hp_le | hp_gt
    · obtain ⟨e, a, ha, b, hb, hae, hbe, hpe, hap, hpb⟩ := hA_cov p hp hp_le hunseen
      exact T.le_fPoint_on_subseg hh hae hbe hpe hap hpb (hr_fA a ha) (hr_fA b hb)
    · rcases le_or_gt p.1 r_x with hpr | hrp
      · have hvp : T.Visible (r_x, h) p := by
          rcases hpr.eq_or_lt with rfl | hpr_lt
          · exact T.visible_vertical_of_maxY hh hp
          · rw [T.visible_altitude_iff_right hh hp hpr_lt]
            intro j hjp hjr
            have hj_gt : (⟨k - 1, by omega⟩ : Fin T.n) < j :=
              T.strictMono_x.lt_iff_lt.mp (hp_gt.trans hjp)
            have hj_ge : (⟨k, hk⟩ : Fin T.n) ≤ j := by
              change k ≤ j.val; have : k - 1 < j.val := hj_gt; omega
            have hvk_le : (T.verts ⟨k, hk⟩).1 ≤ (T.verts j).1 := T.strictMono_x.monotone hj_ge
            have hjeq : (T.verts j).1 = r_x := le_antisymm hjr (hr_le.trans hvk_le)
            have hjh : (T.verts j).2 ≤ h := (T.vert_y_le_maxY j).trans hh
            rw [hjeq]
            nlinarith [sub_pos.mpr hpr_lt]
        exact (T.visible_right_iff_le_fPoint hh hp hpr).mp hvp
      · exact (WithTop.coe_le_coe.mpr hrp.le).trans (T.le_fPoint hh)
  have hne_unseen : ∃ p ∈ T.graph, ∀ g ∈ gs, ¬ T.Visible (g, h) p := by
    obtain ⟨a, ha, _⟩ := hR_wit
    obtain ⟨p, hp, _, hun⟩ := hA_ne (List.ne_nil_of_mem ha)
    exact ⟨p, hp, hun⟩
  have hsharp : ∀ x, r_x < x →
      ∃ p ∈ T.graph, (∀ g ∈ gs, ¬ T.Visible (g, h) p) ∧ T.fPoint p h < (x : WithTop ℝ) := by
    intro x hx
    obtain ⟨a, ha, j, _, haj, hay, heq⟩ := hR_wit
    rcases hA_cl a ha with ha_un | ha_lim
    · exact ⟨a, (hA_mem a ha).1, ha_un,
        (T.fPoint_le_rayHitX haj hay).trans_lt (WithTop.coe_lt_coe.mpr (heq.symm ▸ hx))⟩
    · obtain ⟨p, hp, _, hun, hfp⟩ := ha_lim j x haj hay (heq.symm ▸ hx)
      exact ⟨p, hp, hun, hfp⟩
  have hdom' := T.greedyDominates_append hh hdom hne_unseen hle_all hsharp
  refine ⟨hpw', hdom', fun p hp hpr => ?_⟩
  by_cases hcov : ∃ g ∈ gs, T.Visible (g, h) p
  · obtain ⟨g, hg, hgv⟩ := hcov
    exact ⟨g, List.mem_append_left _ hg, hgv⟩
  · push Not at hcov
    exact ⟨r_x, List.mem_append_right _ List.mem_cons_self,
      (T.visible_right_iff_le_fPoint hh hp hpr).mpr (hle_all p hp hcov)⟩

end Terrain

end Papers.arxiv_2505_02373
