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

public import Cslib.Algorithms.Lean.TimeM
public import Mathlib.Data.Nat.Log
public import Papers.arxiv_2505_02373.ATCMultiRayHits
public import Papers.arxiv_2505_02373.EnvelopeFG

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Single-Line Edge Formulas and $O(n \log n)$ Tangent Blocker Scans

This module provides two preprocessing primitives for Phase 1 of **Lemma 16** (`main.tex:897-907`)
and **Theorem 3**:
1. Single-line representations `fEdgeLine` / `gEdgeLine` of `T.fEdge e h` / `T.gEdge e h` valid
   for all $h \ge y(T)$.
2. $O(n \log n)$-time tangent blocker scans `scanRightBlockersM` and `scanLeftBlockersM` computing
   for every edge `e` the blocker vertex maximizing `segSlope (q e) (T.verts w)` over
   `w ≥ T.rightIdx e` (resp. `revSlope (q e) (T.verts w)` over `w ≤ T.leftIdx e`) via unimodal
   binary search on the incrementally maintained upper convex hull array.

## Main definitions

- `Papers.arxiv_2505_02373.Terrain.gVertLine`, `fEdgeLine`, `gEdgeLine`: single-line formulas
  for `T.fEdge e h` and `T.gEdge e h` on $[y(T), \infty)$.
- `Papers.arxiv_2505_02373.Terrain.unimodalMaxM`, `scanRightBlockersM`, `scanLeftBlockersM`:
  $O(n \log n)$-time tangent blocker scanners.

## Main results

- `Papers.arxiv_2505_02373.Terrain.fEdgeLine_spec`, `gEdgeLine_spec`.
- `Papers.arxiv_2505_02373.Terrain.scanRightBlockersM_time`, `scanRightBlockersM_spec` (and
  left-side counterparts).
-/

public section

namespace Papers.arxiv_2505_02373

open Cslib.Algorithms.Lean Cslib.Algorithms.Lean.TimeM

namespace Terrain

variable (T : Terrain)

/-! ### Single affine-line formulas for `T.fEdge e h` and `T.gEdge e h` on $[y(T), \infty)$ -/

/-- Affine line $h \mapsto \mathrm{rayHitX}(v_i, v_q, h)$ for `q < i` with `y(v_i) < y(v_q)`. -/
noncomputable def gVertLine (i q : Fin T.n) : AffineLine :=
  let r := revSlope (T.verts i) (T.verts q)
  ⟨-(1 / r), (T.verts i).1 + (T.verts i).2 / r⟩

/-- `gVertLine` evaluates to `rayHitX (verts i) (verts q) h`. -/
theorem gVertLine_eval_eq_rayHitX {i q : Fin T.n} (hqi : q < i)
    (hy : (T.verts i).2 < (T.verts q).2) (h : ℝ) :
    (T.gVertLine i q).eval h = rayHitX (T.verts i) (T.verts q) h := by
  unfold gVertLine
  rw [AffineLine.eval_eq, rayHitX_eq, revSlope_eq]
  have hdx : (T.verts i).1 - (T.verts q).1 ≠ 0 := (sub_pos.mpr (T.strictMono_x hqi)).ne'
  have hdy : (T.verts q).2 - (T.verts i).2 ≠ 0 := (sub_pos.mpr hy).ne'
  field_simp [hdx, hdy]
  ring

/-- Single affine line representing `T.fEdge e h` for all $h \ge y(T)$ (`none` iff `⊤`), computed
in $O(1)$ given the right shortest-path tree parent table `parR`. -/
noncomputable def fEdgeLine (parR : Fin T.n → Fin T.n) (e : Fin T.numEdges) : Option AffineLine :=
  let L :=
    if (T.leftVert e).2 < (T.rightVert e).2 then
      some (T.fVertLine (T.leftIdx e) (T.rightIdx e))
    else none
  let R :=
    if (T.rightIdx e).val + 1 < T.n ∧
        (T.rightVert e).2 < (T.verts (parR (T.rightIdx e))).2 then
      some (T.fVertLine (T.rightIdx e) (parR (T.rightIdx e)))
    else none
  match L, R with
  | none, none => none
  | some l, none => some l
  | none, some r => some r
  | some l, some r =>
      if segSlope (T.rightVert e) (T.verts (parR (T.rightIdx e))) ≤ T.edgeSlope e then
        some l
      else some r

private lemma fEdge_eq_min_fPoint (e : Fin T.numEdges) {h : ℝ} (hh : T.maxY ≤ h) :
    T.fEdge e h = min (T.fPoint (T.leftVert e) h) (T.fPoint (T.rightVert e) h) := by
  have hiff : ∀ x : ℝ, (T.rightVert e).1 ≤ x →
      ((x : WithTop ℝ) ≤ T.fEdge e h ↔
        (x : WithTop ℝ) ≤ min (T.fPoint (T.leftVert e) h) (T.fPoint (T.rightVert e) h)) := by
    intro x hx
    have hge : T.gEdge e h ≤ (x : WithBot ℝ) :=
      (T.gEdge_le_leftVert_x hh).trans
        (WithBot.coe_le_coe.mpr ((T.leftVert_x_lt_rightVert_x e).le.trans hx))
    have hgl : T.gPoint (T.leftVert e) h ≤ (x : WithBot ℝ) :=
      (T.gPoint_le hh).trans
        (WithBot.coe_le_coe.mpr ((T.leftVert_x_lt_rightVert_x e).le.trans hx))
    have hgr : T.gPoint (T.rightVert e) h ≤ (x : WithBot ℝ) :=
      (T.gPoint_le hh).trans (WithBot.coe_le_coe.mpr hx)
    have h1 := T.fullyVisible_edge_iff_mem_gEdge_fEdge (i := e) (x := x) hh
    have h2 := T.fullyVisible_edge_iff_endpoints (i := e) (x := x) hh
    have h3 := T.visible_iff_mem_gPoint_fPoint hh (T.leftVert_mem_graph e) (x := x)
    have h4 := T.visible_iff_mem_gPoint_fPoint hh (T.rightVert_mem_graph e) (x := x)
    simp only [hge, hgl, hgr, true_and, le_min_iff] at h1 h3 h4 ⊢
    tauto
  have hr1 : ((T.rightVert e).1 : WithTop ℝ) ≤ T.fEdge e h := T.rightVert_x_le_fEdge hh
  have hr2 : ((T.rightVert e).1 : WithTop ℝ) ≤
      min (T.fPoint (T.leftVert e) h) (T.fPoint (T.rightVert e) h) :=
    (hiff _ le_rfl).mp hr1
  cases ha : T.fEdge e h with
  | top =>
    cases hb : min (T.fPoint (T.leftVert e) h) (T.fPoint (T.rightVert e) h) with
    | top => rfl
    | coe b =>
      exfalso
      have hb_ge : (T.rightVert e).1 ≤ b := WithTop.coe_le_coe.mp (hb ▸ hr2)
      have := (hiff (b + 1) (by linarith)).mp (by rw [ha]; exact le_top)
      rw [hb, WithTop.coe_le_coe] at this; linarith
  | coe a =>
    cases hb : min (T.fPoint (T.leftVert e) h) (T.fPoint (T.rightVert e) h) with
    | top =>
      exfalso
      have ha_ge : (T.rightVert e).1 ≤ a := WithTop.coe_le_coe.mp (ha ▸ hr1)
      have := (hiff (a + 1) (by linarith)).mpr (by rw [hb]; exact le_top)
      rw [ha, WithTop.coe_le_coe] at this; linarith
    | coe b =>
      have ha_ge : (T.rightVert e).1 ≤ a := WithTop.coe_le_coe.mp (ha ▸ hr1)
      have hb_ge : (T.rightVert e).1 ≤ b := WithTop.coe_le_coe.mp (hb ▸ hr2)
      have h1 : a ≤ b := WithTop.coe_le_coe.mp (hb ▸ (hiff a ha_ge).mp (ha ▸ le_rfl))
      have h2 : b ≤ a := WithTop.coe_le_coe.mp (ha ▸ (hiff b hb_ge).mpr (hb ▸ le_rfl))
      rw [le_antisymm h1 h2]

private lemma gEdge_eq_max_gPoint (e : Fin T.numEdges) {h : ℝ} (hh : T.maxY ≤ h) :
    T.gEdge e h = max (T.gPoint (T.leftVert e) h) (T.gPoint (T.rightVert e) h) := by
  have hiff : ∀ x : ℝ, x ≤ (T.leftVert e).1 →
      (T.gEdge e h ≤ (x : WithBot ℝ) ↔
        max (T.gPoint (T.leftVert e) h) (T.gPoint (T.rightVert e) h) ≤ (x : WithBot ℝ)) := by
    intro x hx
    have hfe : (x : WithTop ℝ) ≤ T.fEdge e h :=
      (WithTop.coe_le_coe.mpr (hx.trans (T.leftVert_x_lt_rightVert_x e).le)).trans
        (T.rightVert_x_le_fEdge hh)
    have hfl : (x : WithTop ℝ) ≤ T.fPoint (T.leftVert e) h :=
      (WithTop.coe_le_coe.mpr hx).trans (T.le_fPoint hh)
    have hfr : (x : WithTop ℝ) ≤ T.fPoint (T.rightVert e) h :=
      (WithTop.coe_le_coe.mpr (hx.trans (T.leftVert_x_lt_rightVert_x e).le)).trans
        (T.le_fPoint hh)
    have h1 := T.fullyVisible_edge_iff_mem_gEdge_fEdge (i := e) (x := x) hh
    have h2 := T.fullyVisible_edge_iff_endpoints (i := e) (x := x) hh
    have h3 := T.visible_iff_mem_gPoint_fPoint hh (T.leftVert_mem_graph e) (x := x)
    have h4 := T.visible_iff_mem_gPoint_fPoint hh (T.rightVert_mem_graph e) (x := x)
    simp only [hfe, hfl, hfr, and_true, max_le_iff] at h1 h3 h4 ⊢
    tauto
  have hl1 : T.gEdge e h ≤ ((T.leftVert e).1 : WithBot ℝ) := T.gEdge_le_leftVert_x hh
  have hl2 : max (T.gPoint (T.leftVert e) h) (T.gPoint (T.rightVert e) h) ≤
      ((T.leftVert e).1 : WithBot ℝ) := (hiff _ le_rfl).mp hl1
  cases ha : T.gEdge e h with
  | bot =>
    cases hb : max (T.gPoint (T.leftVert e) h) (T.gPoint (T.rightVert e) h) with
    | bot => rfl
    | coe b =>
      exfalso
      have hb_le : b ≤ (T.leftVert e).1 := WithBot.coe_le_coe.mp (hb ▸ hl2)
      have := (hiff (b - 1) (by linarith)).mp (by rw [ha]; exact bot_le)
      rw [hb, WithBot.coe_le_coe] at this; linarith
  | coe a =>
    cases hb : max (T.gPoint (T.leftVert e) h) (T.gPoint (T.rightVert e) h) with
    | bot =>
      exfalso
      have ha_le : a ≤ (T.leftVert e).1 := WithBot.coe_le_coe.mp (ha ▸ hl1)
      have := (hiff (a - 1) (by linarith)).mpr (by rw [hb]; exact bot_le)
      rw [ha, WithBot.coe_le_coe] at this; linarith
    | coe b =>
      have ha_le : a ≤ (T.leftVert e).1 := WithBot.coe_le_coe.mp (ha ▸ hl1)
      have hb_le : b ≤ (T.leftVert e).1 := WithBot.coe_le_coe.mp (hb ▸ hl2)
      have h1 : b ≤ a := WithBot.coe_le_coe.mp (hb ▸ (hiff a ha_le).mp (ha ▸ le_rfl))
      have h2 : a ≤ b := WithBot.coe_le_coe.mp (ha ▸ (hiff b hb_le).mpr (hb ▸ le_rfl))
      rw [le_antisymm h2 h1]

/-- Exactness of `fEdgeLine` for all $h \ge y(T)$. -/
theorem fEdgeLine_spec {parR : Fin T.n → Fin T.n}
    (hpar : ∀ v : Fin T.n, (hv : v.val + 1 < T.n) → parR v = T.sptRightParent v hv)
    (e : Fin T.numEdges) {h : ℝ} (hh : T.maxY ≤ h) :
    match T.fEdgeLine parR e with
    | none => T.fEdge e h = ⊤
    | some l => T.fEdge e h = (l.eval h : WithTop ℝ) := by
  have hfe : T.fEdge e h =
      min (if (T.leftVert e).2 < (T.rightVert e).2 then
        (rayHitX (T.leftVert e) (T.rightVert e) h : WithTop ℝ) else ⊤)
      (T.fPoint (T.rightVert e) h) := by
    apply le_antisymm
    · rw [T.fEdge_eq_min_fPoint e hh, le_min_iff]
      refine ⟨?_, min_le_right _ _⟩
      split_ifs with hLy
      · refine (min_le_left _ _).trans ?_
        rw [T.rightVert_eq]
        exact T.fPoint_le_rayHitX (j := T.rightIdx e)
          (by rw [← T.rightVert_eq]; exact T.leftVert_x_lt_rightVert_x e)
          (by rw [← T.rightVert_eq]; exact hLy)
      · exact le_top
    · rw [T.fEdge_eq_min_fPoint e hh, le_min_iff]
      refine ⟨?_, min_le_right _ _⟩
      rw [T.le_fPoint_iff]
      intro w hLw hLy
      have hw_ge : (T.rightVert e).1 ≤ (T.verts w).1 :=
        T.rightVert_x_le_of_edge_lt (T.leftVert_mem_edgeSeg e) hLw
      have hdx_e : 0 < (T.rightVert e).1 - (T.leftVert e).1 :=
        sub_pos.mpr (T.leftVert_x_lt_rightVert_x e)
      rcases hw_ge.eq_or_lt with hweq | hwgt
      · have hw_eq : T.verts w = T.rightVert e :=
          T.eq_of_mem_graph_of_fst_eq (T.vert_mem_graph w) (T.rightVert_mem_graph e) hweq.symm
        rw [hw_eq] at hLy ⊢
        exact (min_le_left _ _).trans (by simp [hLy])
      · by_cases hab : segSlope (T.leftVert e) (T.verts w) ≤ T.edgeSlope e
        · have hpos : 0 < segSlope (T.leftVert e) (T.verts w) := by
            rw [segSlope_eq]; exact div_pos (sub_pos.mpr hLy) (sub_pos.mpr hLw)
          have hLyR : (T.leftVert e).2 < (T.rightVert e).2 := by
            have : (T.rightVert e).2 - (T.leftVert e).2 =
                T.edgeSlope e * ((T.rightVert e).1 - (T.leftVert e).1) := by
              rw [← T.edgeLine_right e, T.edgeLine_eq]; ring
            nlinarith
          refine (min_le_left _ _).trans ?_
          simp only [hLyR, ↓reduceIte, WithTop.coe_le_coe]
          rw [rayHitX_eq, rayHitX_eq]
          have hd1 : 0 < (T.rightVert e).2 - (T.leftVert e).2 := sub_pos.mpr hLyR
          have hd2 : 0 < (T.verts w).2 - (T.leftVert e).2 := sub_pos.mpr hLy
          have hhL : 0 ≤ h - (T.leftVert e).2 := by
            rw [T.leftVert_eq]; exact sub_nonneg.mpr ((T.vert_y_le_maxY (T.leftIdx e)).trans hh)
          rw [segSlope_eq, T.edgeSlope_eq, div_le_div_iff₀ (sub_pos.mpr hLw) hdx_e] at hab
          have h1 : (h - (T.leftVert e).2) * ((T.rightVert e).1 - (T.leftVert e).1) /
              ((T.rightVert e).2 - (T.leftVert e).2) ≤
              (h - (T.leftVert e).2) * ((T.verts w).1 - (T.leftVert e).1) /
              ((T.verts w).2 - (T.leftVert e).2) := by
            rw [div_le_div_iff₀ hd1 hd2]; nlinarith
          linarith
        · have hgt : T.edgeSlope e < segSlope (T.leftVert e) (T.verts w) := not_le.mp hab
          rw [T.edgeSlope_eq, segSlope_eq, div_lt_div_iff₀ hdx_e (sub_pos.mpr hLw)] at hgt
          have hRyw : (T.rightVert e).2 < (T.verts w).2 := by nlinarith [sub_pos.mpr hLy]
          refine (min_le_right _ _).trans ((T.fPoint_le_rayHitX hwgt hRyw).trans ?_)
          rw [WithTop.coe_le_coe, rayHitX_eq, rayHitX_eq]
          have hd1 : 0 < (T.verts w).2 - (T.rightVert e).2 := sub_pos.mpr hRyw
          have hd2 : 0 < (T.verts w).2 - (T.leftVert e).2 := sub_pos.mpr hLy
          have hhw : 0 ≤ h - (T.verts w).2 := sub_nonneg.mpr ((T.vert_y_le_maxY w).trans hh)
          rw [← sub_nonneg]
          have hrew : (T.leftVert e).1 + (h - (T.leftVert e).2) *
                ((T.verts w).1 - (T.leftVert e).1) / ((T.verts w).2 - (T.leftVert e).2) -
              ((T.rightVert e).1 + (h - (T.rightVert e).2) *
                ((T.verts w).1 - (T.rightVert e).1) / ((T.verts w).2 - (T.rightVert e).2)) =
              (h - (T.verts w).2) *
                (((T.verts w).2 - (T.leftVert e).2) * ((T.rightVert e).1 - (T.leftVert e).1) -
                  ((T.rightVert e).2 - (T.leftVert e).2) * ((T.verts w).1 - (T.leftVert e).1)) /
                (((T.verts w).2 - (T.rightVert e).2) * ((T.verts w).2 - (T.leftVert e).2)) := by
            field_simp [hd1.ne', hd2.ne']; ring
          rw [hrew]
          exact div_nonneg (mul_nonneg hhw (by linarith)) (mul_pos hd1 hd2).le
  have hfR : T.fPoint (T.rightVert e) h =
      if (T.rightIdx e).val + 1 < T.n ∧
          (T.rightVert e).2 < (T.verts (parR (T.rightIdx e))).2 then
        ((T.fVertLine (T.rightIdx e) (parR (T.rightIdx e))).eval h : WithTop ℝ) else ⊤ := by
    by_cases hlt : (T.rightIdx e).val + 1 < T.n
    · have hp := hpar (T.rightIdx e) hlt
      by_cases hy : (T.rightVert e).2 < (T.verts (parR (T.rightIdx e))).2
      · simp only [hlt, hy, and_self, ↓reduceIte]
        rw [T.rightVert_eq, T.fPoint_vert_eq_rayHitX_sptRight hlt hh (by rwa [← hp,
          ← T.rightVert_eq]),
          hp, T.fVertLine_eval_eq_rayHitX (T.sptRightParent_gt _ hlt)
            (by rwa [← hp, ← T.rightVert_eq])]
      · simp only [hlt, hy, and_false, ↓reduceIte]
        rw [T.rightVert_eq,
          T.fPoint_vert_eq_top_of_sptRight_le hlt
            (by rw [← hp, ← T.rightVert_eq]; exact not_lt.mp hy)]
    · simp only [hlt, false_and, ↓reduceIte]
      have hlast : T.rightVert e = T.lastVert := by
        rw [T.rightVert_eq, T.lastVert_eq]; congr 1
        exact Fin.ext (by have := (T.rightIdx e).isLt; simp; omega)
      rw [hlast, T.fPoint_lastVert_eq_top]
  rw [hfe, hfR]
  unfold fEdgeLine
  dsimp only
  have hLR_lt : T.leftIdx e < T.rightIdx e := by
    change (T.leftIdx e).val < (T.rightIdx e).val; rw [T.leftIdx_val, T.rightIdx_val]; omega
  by_cases hL : (T.leftVert e).2 < (T.rightVert e).2
  · have hL_ev : (T.fVertLine (T.leftIdx e) (T.rightIdx e)).eval h =
        rayHitX (T.leftVert e) (T.rightVert e) h := by
      rw [T.leftVert_eq, T.rightVert_eq]
      exact T.fVertLine_eval_eq_rayHitX hLR_lt
        (by rw [← T.leftVert_eq, ← T.rightVert_eq]; exact hL) h
    by_cases hR : (T.rightIdx e).val + 1 < T.n ∧
        (T.rightVert e).2 < (T.verts (parR (T.rightIdx e))).2
    · have hR1 : (T.rightIdx e).val + 1 < T.n := hR.1
      have hR2 : (T.rightVert e).2 < (T.verts (parR (T.rightIdx e))).2 := hR.2
      simp only [hL, hR1, hR2, and_self, ↓reduceIte]
      have hR_ev : (T.fVertLine (T.rightIdx e) (parR (T.rightIdx e))).eval h =
          rayHitX (T.rightVert e) (T.verts (parR (T.rightIdx e))) h := by
        rw [hpar _ hR1, T.rightVert_eq]
        exact T.fVertLine_eval_eq_rayHitX (T.sptRightParent_gt _ hR1)
          (by rw [← hpar _ hR1, ← T.rightVert_eq]; exact hR2) h
      have hRx_lt : (T.rightVert e).1 < (T.verts (parR (T.rightIdx e))).1 := by
        rw [hpar _ hR1, T.rightVert_eq]; exact T.strictMono_x (T.sptRightParent_gt _ hR1)
      have hdx_e : 0 < (T.rightVert e).1 - (T.leftVert e).1 :=
        sub_pos.mpr (T.leftVert_x_lt_rightVert_x e)
      have hdx_p : 0 < (T.verts (parR (T.rightIdx e))).1 - (T.rightVert e).1 := sub_pos.mpr hRx_lt
      have hdy_e : 0 < (T.rightVert e).2 - (T.leftVert e).2 := sub_pos.mpr hL
      have hdy_p : 0 < (T.verts (parR (T.rightIdx e))).2 - (T.rightVert e).2 := sub_pos.mpr hR.2
      have hhR : 0 ≤ h - (T.rightVert e).2 := by
        rw [T.rightVert_eq]; exact sub_nonneg.mpr ((T.vert_y_le_maxY (T.rightIdx e)).trans hh)
      have hdiff : rayHitX (T.leftVert e) (T.rightVert e) h -
            rayHitX (T.rightVert e) (T.verts (parR (T.rightIdx e))) h =
          (h - (T.rightVert e).2) *
            (((T.verts (parR (T.rightIdx e))).2 - (T.rightVert e).2) *
              ((T.rightVert e).1 - (T.leftVert e).1) -
              ((T.rightVert e).2 - (T.leftVert e).2) *
              ((T.verts (parR (T.rightIdx e))).1 - (T.rightVert e).1)) /
            (((T.rightVert e).2 - (T.leftVert e).2) *
              ((T.verts (parR (T.rightIdx e))).2 - (T.rightVert e).2)) := by
        rw [rayHitX_eq, rayHitX_eq]; field_simp [hdy_e.ne', hdy_p.ne']; ring
      split_ifs with hsl
      · rw [segSlope_eq, T.edgeSlope_eq, div_le_div_iff₀ hdx_p hdx_e] at hsl
        have hle : rayHitX (T.leftVert e) (T.rightVert e) h ≤
            (T.fVertLine (T.rightIdx e) (parR (T.rightIdx e))).eval h := by
          rw [hR_ev, ← sub_nonpos, hdiff]
          exact div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos hhR (by linarith))
            (mul_pos hdy_e hdy_p).le
        rw [← WithTop.coe_min, min_eq_left hle]
        dsimp only
        rw [hL_ev]
      · have hgt := not_le.mp hsl
        rw [T.edgeSlope_eq, segSlope_eq, div_lt_div_iff₀ hdx_e hdx_p] at hgt
        have hle : (T.fVertLine (T.rightIdx e) (parR (T.rightIdx e))).eval h ≤
            rayHitX (T.leftVert e) (T.rightVert e) h := by
          rw [hR_ev, ← sub_nonneg, hdiff]
          exact div_nonneg (mul_nonneg hhR (by linarith)) (mul_pos hdy_e hdy_p).le
        rw [← WithTop.coe_min, min_eq_right hle]
    · simp only [hL, hR, ↓reduceIte, min_top_right, hL_ev]
  · by_cases hR : (T.rightIdx e).val + 1 < T.n ∧
        (T.rightVert e).2 < (T.verts (parR (T.rightIdx e))).2
    · simp only [hL, hR.1, hR.2, and_self, ↓reduceIte, min_top_left]
    · simp only [hL, hR, ↓reduceIte, min_top_left]

/-- Single affine line representing `T.gEdge e h` for all $h \ge y(T)$ (`none` iff `⊥`), computed
in $O(1)$ given the left shortest-path tree parent table `parL`. -/
noncomputable def gEdgeLine (parL : Fin T.n → Fin T.n) (e : Fin T.numEdges) : Option AffineLine :=
  let R :=
    if (T.rightVert e).2 < (T.leftVert e).2 then
      some (T.gVertLine (T.rightIdx e) (T.leftIdx e))
    else none
  let L :=
    if 0 < (T.leftIdx e).val ∧ (T.leftVert e).2 < (T.verts (parL (T.leftIdx e))).2 then
      some (T.gVertLine (T.leftIdx e) (parL (T.leftIdx e)))
    else none
  match R, L with
  | none, none => none
  | some r, none => some r
  | none, some l => some l
  | some r, some l =>
      if revSlope (T.leftVert e) (T.verts (parL (T.leftIdx e))) ≤ -T.edgeSlope e then
        some r
      else some l

/-- Exactness of `gEdgeLine` for all $h \ge y(T)$. -/
theorem gEdgeLine_spec {parL : Fin T.n → Fin T.n}
    (hpar : ∀ v : Fin T.n, (hv : 0 < v.val) → parL v = T.sptLeftParent v hv)
    (e : Fin T.numEdges) {h : ℝ} (hh : T.maxY ≤ h) :
    match T.gEdgeLine parL e with
    | none => T.gEdge e h = ⊥
    | some l => T.gEdge e h = (l.eval h : WithBot ℝ) := by
  have hge : T.gEdge e h =
      max (if (T.rightVert e).2 < (T.leftVert e).2 then
        (rayHitX (T.rightVert e) (T.leftVert e) h : WithBot ℝ) else ⊥)
      (T.gPoint (T.leftVert e) h) := by
    apply le_antisymm
    · rw [T.gEdge_eq_max_gPoint e hh, max_le_iff]
      refine ⟨le_max_right _ _, ?_⟩
      rw [T.gPoint_le_iff]
      intro w hwR hRy
      have hw_le : (T.verts w).1 ≤ (T.leftVert e).1 := by
        rcases le_or_gt w.val e.val with hle | hgt
        · rw [T.leftVert_eq]; exact T.strictMono_x.monotone hle
        · exfalso
          have : (T.rightVert e).1 ≤ (T.verts w).1 := by
            rw [T.rightVert_eq]
            exact T.strictMono_x.monotone (by change e.val + 1 ≤ w.val; omega)
          linarith
      have hdx_e : 0 < (T.rightVert e).1 - (T.leftVert e).1 :=
        sub_pos.mpr (T.leftVert_x_lt_rightVert_x e)
      rcases hw_le.eq_or_lt with hweq | hwlt
      · have hw_eq : T.verts w = T.leftVert e :=
          T.eq_of_mem_graph_of_fst_eq (T.vert_mem_graph w) (T.leftVert_mem_graph e) hweq
        rw [hw_eq] at hRy ⊢
        exact (by simp [hRy] : _ ≤ _).trans (le_max_left _ _)
      · by_cases hab : revSlope (T.rightVert e) (T.verts w) ≤ -T.edgeSlope e
        · have hpos : 0 < revSlope (T.rightVert e) (T.verts w) := by
            rw [revSlope_eq]; exact div_pos (sub_pos.mpr hRy) (sub_pos.mpr hwR)
          have hRyL : (T.rightVert e).2 < (T.leftVert e).2 := by
            have : (T.rightVert e).2 - (T.leftVert e).2 =
                T.edgeSlope e * ((T.rightVert e).1 - (T.leftVert e).1) := by
              rw [← T.edgeLine_right e, T.edgeLine_eq]; ring
            nlinarith
          refine le_trans ?_ (le_max_left _ _)
          simp only [hRyL, ↓reduceIte, WithBot.coe_le_coe]
          rw [rayHitX_eq, rayHitX_eq]
          have hd1 : 0 < (T.leftVert e).2 - (T.rightVert e).2 := sub_pos.mpr hRyL
          have hd2 : 0 < (T.verts w).2 - (T.rightVert e).2 := sub_pos.mpr hRy
          have hhR : 0 ≤ h - (T.rightVert e).2 := by
            rw [T.rightVert_eq]; exact sub_nonneg.mpr ((T.vert_y_le_maxY (T.rightIdx e)).trans hh)
          rw [revSlope_eq, T.edgeSlope_eq, neg_div', div_le_div_iff₀ (sub_pos.mpr hwR) hdx_e] at hab
          have h1 : (h - (T.rightVert e).2) * ((T.verts w).1 - (T.rightVert e).1) /
              ((T.verts w).2 - (T.rightVert e).2) ≤
              (h - (T.rightVert e).2) * ((T.leftVert e).1 - (T.rightVert e).1) /
              ((T.leftVert e).2 - (T.rightVert e).2) := by
            rw [div_le_div_iff₀ hd2 hd1]; nlinarith
          linarith
        · have hgt : -T.edgeSlope e < revSlope (T.rightVert e) (T.verts w) := not_le.mp hab
          rw [T.edgeSlope_eq, neg_div', revSlope_eq,
            div_lt_div_iff₀ hdx_e (sub_pos.mpr hwR)] at hgt
          have hLyw : (T.leftVert e).2 < (T.verts w).2 := by nlinarith [sub_pos.mpr hRy]
          refine le_trans ?_ (le_max_right _ _)
          refine le_trans ?_ (T.rayHitX_le_gPoint hwlt hLyw)
          rw [WithBot.coe_le_coe, rayHitX_eq, rayHitX_eq]
          have hd1 : 0 < (T.verts w).2 - (T.leftVert e).2 := sub_pos.mpr hLyw
          have hd2 : 0 < (T.verts w).2 - (T.rightVert e).2 := sub_pos.mpr hRy
          have hhw : 0 ≤ h - (T.verts w).2 := sub_nonneg.mpr ((T.vert_y_le_maxY w).trans hh)
          rw [← sub_nonneg]
          have hrew : (T.leftVert e).1 + (h - (T.leftVert e).2) *
                ((T.verts w).1 - (T.leftVert e).1) / ((T.verts w).2 - (T.leftVert e).2) -
              ((T.rightVert e).1 + (h - (T.rightVert e).2) *
                ((T.verts w).1 - (T.rightVert e).1) / ((T.verts w).2 - (T.rightVert e).2)) =
              (h - (T.verts w).2) *
                (((T.verts w).2 - (T.rightVert e).2) * ((T.rightVert e).1 - (T.leftVert e).1) -
                  ((T.leftVert e).2 - (T.rightVert e).2) * ((T.rightVert e).1 - (T.verts w).1)) /
                (((T.verts w).2 - (T.leftVert e).2) * ((T.verts w).2 - (T.rightVert e).2)) := by
            field_simp [hd1.ne', hd2.ne']; ring
          rw [hrew]
          exact div_nonneg (mul_nonneg hhw (by linarith)) (mul_pos hd1 hd2).le
    · rw [T.gEdge_eq_max_gPoint e hh, max_le_iff]
      refine ⟨?_, le_max_left _ _⟩
      split_ifs with hRy
      · refine le_trans ?_ (le_max_right _ _)
        rw [T.leftVert_eq]
        exact T.rayHitX_le_gPoint (j := T.leftIdx e)
          (by rw [← T.leftVert_eq]; exact T.leftVert_x_lt_rightVert_x e)
          (by rw [← T.leftVert_eq]; exact hRy)
      · exact bot_le
  have hgL : T.gPoint (T.leftVert e) h =
      if 0 < (T.leftIdx e).val ∧
          (T.leftVert e).2 < (T.verts (parL (T.leftIdx e))).2 then
        ((T.gVertLine (T.leftIdx e) (parL (T.leftIdx e))).eval h : WithBot ℝ) else ⊥ := by
    by_cases hpos : 0 < (T.leftIdx e).val
    · have hp := hpar (T.leftIdx e) hpos
      by_cases hy : (T.leftVert e).2 < (T.verts (parL (T.leftIdx e))).2
      · simp only [hpos, hy, and_self, ↓reduceIte]
        rw [T.leftVert_eq, T.gPoint_vert_eq_rayHitX_sptLeft hpos hh (by rwa [← hp,
          ← T.leftVert_eq]),
          hp, T.gVertLine_eval_eq_rayHitX (T.sptLeftParent_lt _ hpos)
            (by rwa [← hp, ← T.leftVert_eq])]
      · simp only [hpos, hy, and_false, ↓reduceIte]
        rw [T.leftVert_eq,
          T.gPoint_vert_eq_bot_of_sptLeft_le hpos
            (by rw [← hp, ← T.leftVert_eq]; exact not_lt.mp hy)]
    · simp only [hpos, false_and, ↓reduceIte]
      have hfirst : T.leftVert e = T.firstVert := by
        rw [T.leftVert_eq, T.firstVert_eq]; congr 1
        exact Fin.ext (by simp; omega)
      rw [hfirst, T.gPoint_firstVert_eq_bot]
  rw [hge, hgL]
  unfold gEdgeLine
  dsimp only
  have hLR_lt : T.leftIdx e < T.rightIdx e := by
    change (T.leftIdx e).val < (T.rightIdx e).val; rw [T.leftIdx_val, T.rightIdx_val]; omega
  by_cases hR : (T.rightVert e).2 < (T.leftVert e).2
  · have hR_ev : (T.gVertLine (T.rightIdx e) (T.leftIdx e)).eval h =
        rayHitX (T.rightVert e) (T.leftVert e) h := by
      rw [T.leftVert_eq, T.rightVert_eq]
      exact T.gVertLine_eval_eq_rayHitX hLR_lt
        (by rw [← T.leftVert_eq, ← T.rightVert_eq]; exact hR) h
    by_cases hL : 0 < (T.leftIdx e).val ∧ (T.leftVert e).2 < (T.verts (parL (T.leftIdx e))).2
    · have hL1 : 0 < (T.leftIdx e).val := hL.1
      have hL2 : (T.leftVert e).2 < (T.verts (parL (T.leftIdx e))).2 := hL.2
      simp only [hR, hL1, hL2, and_self, ↓reduceIte]
      have hL_ev : (T.gVertLine (T.leftIdx e) (parL (T.leftIdx e))).eval h =
          rayHitX (T.leftVert e) (T.verts (parL (T.leftIdx e))) h := by
        rw [hpar _ hL1, T.leftVert_eq]
        exact T.gVertLine_eval_eq_rayHitX (T.sptLeftParent_lt _ hL1)
          (by rw [← hpar _ hL1, ← T.leftVert_eq]; exact hL2) h
      have hLx_gt : (T.verts (parL (T.leftIdx e))).1 < (T.leftVert e).1 := by
        rw [hpar _ hL1, T.leftVert_eq]; exact T.strictMono_x (T.sptLeftParent_lt _ hL1)
      have hdx_e : 0 < (T.rightVert e).1 - (T.leftVert e).1 :=
        sub_pos.mpr (T.leftVert_x_lt_rightVert_x e)
      have hdx_p : 0 < (T.leftVert e).1 - (T.verts (parL (T.leftIdx e))).1 := sub_pos.mpr hLx_gt
      have hdy_e : 0 < (T.leftVert e).2 - (T.rightVert e).2 := sub_pos.mpr hR
      have hdy_p : 0 < (T.verts (parL (T.leftIdx e))).2 - (T.leftVert e).2 := sub_pos.mpr hL.2
      have hhL : 0 ≤ h - (T.leftVert e).2 := by
        rw [T.leftVert_eq]; exact sub_nonneg.mpr ((T.vert_y_le_maxY (T.leftIdx e)).trans hh)
      have hdiff : rayHitX (T.rightVert e) (T.leftVert e) h -
            rayHitX (T.leftVert e) (T.verts (parL (T.leftIdx e))) h =
          (h - (T.leftVert e).2) *
            (((T.leftVert e).2 - (T.rightVert e).2) *
              ((T.leftVert e).1 - (T.verts (parL (T.leftIdx e))).1) -
              ((T.verts (parL (T.leftIdx e))).2 - (T.leftVert e).2) *
              ((T.rightVert e).1 - (T.leftVert e).1)) /
            (((T.leftVert e).2 - (T.rightVert e).2) *
              ((T.verts (parL (T.leftIdx e))).2 - (T.leftVert e).2)) := by
        rw [rayHitX_eq, rayHitX_eq]; field_simp [hdy_e.ne', hdy_p.ne']; ring
      split_ifs with hsl
      · rw [revSlope_eq, T.edgeSlope_eq, neg_div', div_le_div_iff₀ hdx_p hdx_e] at hsl
        have hge' : (T.gVertLine (T.leftIdx e) (parL (T.leftIdx e))).eval h ≤
            rayHitX (T.rightVert e) (T.leftVert e) h := by
          rw [hL_ev, ← sub_nonneg, hdiff]
          exact div_nonneg (mul_nonneg hhL (by linarith)) (mul_pos hdy_e hdy_p).le
        rw [← WithBot.coe_max, max_eq_left hge']
        dsimp only
        rw [hR_ev]
      · have hgt := not_le.mp hsl
        rw [T.edgeSlope_eq, neg_div', revSlope_eq, div_lt_div_iff₀ hdx_e hdx_p] at hgt
        have hle' : rayHitX (T.rightVert e) (T.leftVert e) h ≤
            (T.gVertLine (T.leftIdx e) (parL (T.leftIdx e))).eval h := by
          rw [hL_ev, ← sub_nonpos, hdiff]
          exact div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos hhL (by linarith))
            (mul_pos hdy_e hdy_p).le
        rw [← WithBot.coe_max, max_eq_right hle']
    · simp only [hR, hL, ↓reduceIte, max_bot_right, hR_ev]
  · by_cases hL : 0 < (T.leftIdx e).val ∧ (T.leftVert e).2 < (T.verts (parL (T.leftIdx e))).2
    · simp only [hR, hL.1, hL.2, and_self, ↓reduceIte, max_bot_left]
    · simp only [hR, hL, ↓reduceIte, max_bot_left]


/-! ### $O(n \log n)$ tangent blocker scans on incremental upper-hull arrays -/

/-- Binary search for the peak of a unimodal sequence `f : ℕ → ℝ` on `[lo, hi]` where
`f t < f (t + 1) → f (t - 1) < f t`: returns an index `t* ∈ [lo, hi]` maximizing `f` over
`[lo, hi]` in at most `Nat.log 2 (hi - lo) + 1` ticks. -/
noncomputable def unimodalMaxM (f : ℕ → ℝ) (lo hi : ℕ) : TimeM ℕ ℕ :=
  if h : lo < hi then do
    ✓
    let mid := lo + (hi - lo) / 2
    if f mid < f (mid + 1) then
      unimodalMaxM f (mid + 1) hi
    else
      unimodalMaxM f lo mid
  else pure lo
termination_by hi - lo

private lemma unimodalMaxM_time (f : ℕ → ℝ) (lo hi : ℕ) :
    (unimodalMaxM f lo hi).time ≤ Nat.log 2 (hi - lo) + 1 := by
  induction hd : hi - lo using Nat.strong_induction_on generalizing lo hi with
  | ind d ih =>
    rw [unimodalMaxM]
    by_cases h : lo < hi
    · simp only [h, ↓reduceDIte, time_bind, time_tick]
      rcases eq_or_lt_of_le (show 1 ≤ d by omega) with rfl | hd2
      · have hhi : hi = lo + 1 := by omega
        subst hhi
        split_ifs
        · rw [unimodalMaxM]; simp
        · rw [unimodalMaxM]; simp
      · have hlog_pos : 1 ≤ Nat.log 2 d := Nat.log_pos one_lt_two (by omega)
        have hlog : Nat.log 2 (d / 2) + 1 ≤ Nat.log 2 d := by
          have := Nat.log_div_base 2 d; omega
        split_ifs with hlt
        · have hsub : hi - (lo + (hi - lo) / 2 + 1) ≤ d / 2 := by omega
          have ht := ih _ (by omega) (lo + (hi - lo) / 2 + 1) hi rfl
          have hlm := Nat.log_mono_right (b := 2) hsub
          omega
        · have hsub : lo + (hi - lo) / 2 - lo ≤ d / 2 := by omega
          have ht := ih _ (by omega) lo (lo + (hi - lo) / 2) rfl
          have hlm := Nat.log_mono_right (b := 2) hsub
          omega
    · simp only [h, ↓reduceDIte, time_pure]; omega

private lemma unimodalMaxM_spec (f : ℕ → ℝ) (lo hi : ℕ) (hle : lo ≤ hi)
    (huni : ∀ t, lo ≤ t → t + 1 < hi → f (t + 1) < f (t + 2) → f t < f (t + 1)) :
    let m := ⟪unimodalMaxM f lo hi⟫
    lo ≤ m ∧ m ≤ hi ∧ ∀ t, lo ≤ t → t ≤ hi → f t ≤ f m := by
  induction hd : hi - lo using Nat.strong_induction_on generalizing lo hi with
  | ind d ih =>
    rw [unimodalMaxM]
    by_cases h : lo < hi
    · simp only [h, ↓reduceDIte, ret_bind]
      set mid := lo + (hi - lo) / 2
      have hmid_lt : mid < hi := by omega
      split_ifs with hlt
      · have hrec := ih _ (by omega) (mid + 1) hi (by omega)
          (fun t ht1 ht2 => huni t (by omega) ht2) rfl
        set m := ⟪unimodalMaxM f (mid + 1) hi⟫
        refine ⟨by omega, hrec.2.1, fun t ht1 ht2 => ?_⟩
        by_cases ht_ge : mid + 1 ≤ t
        · exact hrec.2.2 t ht_ge ht2
        · have hinc : ∀ k, t ≤ k → k ≤ mid → f k < f (k + 1) := by
            intro k htk hkm
            induction hk : mid - k generalizing k with
            | zero =>
              have : k = mid := by omega
              rwa [this]
            | succ r ihr =>
              have hk1 : f (k + 1) < f (k + 2) := ihr (k + 1) (by omega) (by omega) (by omega)
              exact huni k (by omega) (by omega) hk1
          have hchain : ∀ k, t ≤ k → k ≤ mid + 1 → f t ≤ f k := by
            intro k htk hkm
            induction k with
            | zero =>
              have : t = 0 := by omega
              rw [this]
            | succ k' ihk =>
              by_cases he : t = k' + 1
              · rw [he]
              · exact (ihk (by omega) (by omega)).trans (hinc k' (by omega) (by omega)).le
          exact (hchain (mid + 1) (by omega) le_rfl).trans (hrec.2.2 (mid + 1) le_rfl (by omega))
      · have hrec := ih _ (by omega) lo mid (by omega)
          (fun t ht1 ht2 => huni t ht1 (by omega)) rfl
        set m := ⟪unimodalMaxM f lo mid⟫
        refine ⟨hrec.1, by omega, fun t ht1 ht2 => ?_⟩
        by_cases ht_le : t ≤ mid
        · exact hrec.2.2 t ht1 ht_le
        · have hdec : ∀ k, mid ≤ k → k < hi → f (k + 1) ≤ f k := by
            intro k hmk hkhi
            induction hk : k - mid generalizing k with
            | zero =>
              have : k = mid := by omega
              rw [this]; exact not_lt.mp hlt
            | succ r ihr =>
              by_contra hgt
              have hprev := huni (k - 1) (by omega) (by omega)
                (by rw [show k - 1 + 1 = k by omega, show k - 1 + 2 = k + 1 by omega]
                    exact not_le.mp hgt)
              have hle_prev := ihr (k - 1) (by omega) (by omega) (by omega)
              rw [show k - 1 + 1 = k by omega] at hprev hle_prev
              linarith
          have hchain : ∀ k, mid ≤ k → k ≤ hi → f k ≤ f mid := by
            intro k hmk hkhi
            induction k with
            | zero =>
              have : mid = 0 := by omega
              rw [this]
            | succ k' ihk =>
              by_cases he : mid = k' + 1
              · rw [← he]
              · exact (hdec k' (by omega) (by omega)).trans (ihk (by omega) (by omega))
          exact (hchain t (by omega) ht2).trans (hrec.2.2 mid (by omega) le_rfl)
    · simp only [h, ↓reduceDIte, ret_pure]
      have heq : lo = hi := by omega
      exact ⟨le_rfl, hle, fun t ht1 ht2 => by rw [show t = lo by omega]⟩

private lemma array_pop_toList_reverse {α : Type*} (H : Array α) (hpos : 0 < H.size) :
    H.toList.reverse = H[H.size - 1] :: H.pop.toList.reverse := by
  have h1 : H.toList = H.pop.toList ++ [H[H.size - 1]] := by
    apply List.ext_getElem
    · simp; omega
    · intro i hi1 hi2
      by_cases hilt : i < H.size - 1
      · rw [List.getElem_append_left (by simp; omega)]
        simp
      · have hieq : i = H.size - 1 := by simp at hi1; omega
        subst hieq
        rw [List.getElem_append_right (by simp)]
        simp
  rw [h1, List.reverse_append]; simp

/-- Pop back of upper-hull array `H` while `H.size ≥ 2` and
`segSlope v H.back ≤ segSlope H.back H[sz-2]`.
-/
noncomputable def rightHullArrayPopM (v : Fin T.n) (H : Array (Fin T.n)) :
    TimeM ℕ (Array (Fin T.n)) :=
  if h : 2 ≤ H.size then do
    ✓
    let s₀ := H[H.size - 1]'(by omega)
    let s₁ := H[H.size - 2]'(by omega)
    if segSlope (T.verts v) (T.verts s₀) ≤ segSlope (T.verts s₀) (T.verts s₁) then
      rightHullArrayPopM v H.pop
    else pure H
  else pure H
termination_by H.size

private lemma rightHullArrayPopM_spec (e : Fin T.numEdges) (H : Array (Fin T.n)) :
    (T.rightHullArrayPopM (T.leftIdx e) H).time + ⟪T.rightHullArrayPopM (T.leftIdx e) H⟫.size ≤
      H.size + 1 ∧
    ⟪T.rightHullArrayPopM (T.leftIdx e) H⟫.toList.reverse =
      ⟪T.rightRayPopM e H.toList.reverse []⟫.1 := by
  induction hsz : H.size using Nat.strong_induction_on generalizing H with
  | ind sz ih =>
    rw [rightHullArrayPopM]
    by_cases h2 : 2 ≤ H.size
    · simp only [h2, ↓reduceDIte, time_bind, time_tick, ret_bind]
      have hrev1 := array_pop_toList_reverse H (by omega)
      have hrev2 := array_pop_toList_reverse H.pop (by simp [Array.size_pop]; omega)
      have hs1_eq : H.pop[H.pop.size - 1]'(by simp [Array.size_pop]; omega) =
          H[H.size - 2]'(by omega) := by
        simp only [Array.getElem_pop, Array.size_pop]
        congr 1
      rw [hs1_eq] at hrev2
      rw [hrev1, hrev2, T.rightRayPopM_cons_cons, ret_bind, T.leftVert_eq]
      by_cases hpop : segSlope (T.verts (T.leftIdx e)) (T.verts H[H.size - 1]) ≤
          segSlope (T.verts H[H.size - 1]) (T.verts H[H.size - 2])
      · simp only [hpop, ↓reduceIte]
        obtain ⟨ht, hrev⟩ := ih H.pop.size (by simp [Array.size_pop]; omega) H.pop rfl
        have hind : ∀ (l : List (Fin T.n)) (a b : List (Fin T.numEdges × ℝ)),
            ⟪T.rightRayPopM e l a⟫.1 = ⟪T.rightRayPopM e l b⟫.1 := by
          intro l; induction l with
          | nil => intro _ _; simp [T.rightRayPopM_nil]
          | cons x tl iht =>
            cases tl with
            | nil => intro _ _; simp [T.rightRayPopM_singleton]
            | cons y rs =>
              intro a b
              simp only [T.rightRayPopM_cons_cons, ret_bind]
              by_cases hc : segSlope (T.leftVert e) (T.verts x) ≤
                  segSlope (T.verts x) (T.verts y)
              · simp only [hc, ↓reduceIte]; exact iht _ _
              · simp only [hc, ↓reduceIte, ret_pure]
        have hpop_eq := hind (H[H.size - 2] :: H.pop.pop.toList.reverse)
          (if T.edgeSlope e < segSlope (T.verts H[H.size - 1]) (T.verts H[H.size - 2]) then
            [(e, T.edgeRayHitX e H[H.size - 1] H[H.size - 2])] else []) []
        rw [hpop_eq, ← hrev2, ← hrev]
        simp only [Array.size_pop] at ht
        exact ⟨by omega, rfl⟩
      · simp only [hpop, ↓reduceIte, time_pure, ret_pure]
        rw [hrev1, hrev2]; exact ⟨by omega, rfl⟩
    · simp only [h2, ↓reduceDIte, time_pure, ret_pure]
      have hlen : H.toList.reverse.length ≤ 1 := by simp; omega
      cases hL : H.toList.reverse with
      | nil => simp [T.rightRayPopM_nil]; omega
      | cons a tl =>
        cases tl with
        | nil => simp [T.rightRayPopM_singleton]; omega
        | cons b rs => rw [hL] at hlen; simp at hlen

/-- Right-to-left incremental upper-hull sweep + $O(\log n)$ binary search computing for every
edge `e : Fin T.numEdges` a vertex `v ≥ T.rightIdx e` maximizing `segSlope (q e) (T.verts w)`
over `w ≥ T.rightIdx e` (for any query function `q : Fin T.numEdges → ℝ × ℝ`). -/
noncomputable def scanRightBlockersAuxM (q : Fin T.numEdges → ℝ × ℝ) :
    (k : ℕ) → k ≤ T.numEdges → Array (Fin T.n) → Array (Fin T.n) → TimeM ℕ (Array (Fin T.n))
  | 0, _, _, ans => pure ans
  | j + 1, hj, H, ans => do
    ✓
    let e : Fin T.numEdges := ⟨j, by omega⟩
    let idx ← unimodalMaxM (fun t => segSlope (q e) (T.verts (H.getD t T.lastIdx))) 0 (H.size - 1)
    let ans' := ans.set! j (H.getD idx T.lastIdx)
    let H' ← T.rightHullArrayPopM (T.leftIdx e) H
    scanRightBlockersAuxM q j (by omega) (H'.push (T.leftIdx e)) ans'

/-- $O(n \log n)$ tangent blocker scanner for the right side of every edge `e`. -/
noncomputable def scanRightBlockersM (q : Fin T.numEdges → ℝ × ℝ) : TimeM ℕ (Array (Fin T.n)) :=
  T.scanRightBlockersAuxM q T.numEdges le_rfl #[T.lastIdx] (Array.replicate T.numEdges T.lastIdx)

/-- Running time of `scanRightBlockersM`: at most `T.n * (Nat.log 2 T.n + 5)` ticks. -/
theorem scanRightBlockersM_time (q : Fin T.numEdges → ℝ × ℝ) :
    (T.scanRightBlockersM q).time ≤ T.n * (Nat.log 2 T.n + 5) := by
  have hstrong : ∀ (k : ℕ) (hk : k ≤ T.numEdges) (H ans : Array (Fin T.n)),
      H.size ≤ T.n - k →
      (T.scanRightBlockersAuxM q k hk H ans).time ≤ H.size + k * (Nat.log 2 T.n + 4) := by
    intro k
    induction k with
    | zero => intro _ _ _ _; simp [scanRightBlockersAuxM]
    | succ j ih =>
      intro hk H ans hsz
      simp only [scanRightBlockersAuxM, time_bind, time_tick]
      set e : Fin T.numEdges := ⟨j, by omega⟩
      have hbin := unimodalMaxM_time (fun t => segSlope (q e) (T.verts (H.getD t T.lastIdx)))
        0 (H.size - 1)
      have hlog : Nat.log 2 (H.size - 1 - 0) ≤ Nat.log 2 T.n := Nat.log_mono_right (by omega)
      have hpop := (T.rightHullArrayPopM_spec e H).1
      set H' := ⟪T.rightHullArrayPopM (T.leftIdx e) H⟫
      have hH'_le : H'.size ≤ H.size := by
        have hlen := congrArg List.length (T.rightHullArrayPopM_spec e H).2
        have hlen2 := (T.rightRayPopM_bounds e H.toList.reverse []).2.1
        simp only [List.length_reverse, Array.length_toList, List.length_nil,
          zero_add] at hlen hlen2
        rw [hlen]; omega
      have hne_n : T.numEdges = T.n - 1 := rfl
      have hrec := ih (by omega) (H'.push (T.leftIdx e))
        (ans.set! j (H.getD
          ⟪unimodalMaxM (fun t => segSlope (q e) (T.verts (H.getD t T.lastIdx))) 0 (H.size - 1)⟫
          T.lastIdx))
        (by simp [Array.size_push]; omega)
      simp only [Array.size_push] at hrec
      have hmul : (j + 1) * (Nat.log 2 T.n + 4) =
        j * (Nat.log 2 T.n + 4) + (Nat.log 2 T.n + 4) := by
        ring
      omega
  unfold scanRightBlockersM
  have h := hstrong T.numEdges le_rfl #[T.lastIdx] (Array.replicate T.numEdges T.lastIdx)
    (by have : T.numEdges = T.n - 1 := rfl; have := T.hn; simp; omega)
  have hne : T.numEdges ≤ T.n := by change T.n - 1 ≤ T.n; omega
  have h1 : T.numEdges * (Nat.log 2 T.n + 4) ≤ T.n * (Nat.log 2 T.n + 4) :=
    Nat.mul_le_mul_right _ hne
  have h2 : T.n * (Nat.log 2 T.n + 5) = T.n * (Nat.log 2 T.n + 4) + T.n := by ring
  have := T.hn; simp at h; omega

/-- Exactness of `scanRightBlockersM`: for every edge `e : Fin T.numEdges` with
`(q e).1 < (T.rightVert e).1`, the returned vertex `v := ans.getD e.val T.lastIdx` satisfies
`T.rightIdx e ≤ v` and maximizes `segSlope (q e) (T.verts w)` over all `w ≥ T.rightIdx e`. -/
theorem scanRightBlockersM_spec (q : Fin T.numEdges → ℝ × ℝ)
    (hq : ∀ e : Fin T.numEdges, (q e).1 < (T.rightVert e).1) :
    let ans := ⟪T.scanRightBlockersM q⟫
    ans.size = T.numEdges ∧
    ∀ e : Fin T.numEdges,
      let v := ans.getD e.val T.lastIdx
      T.rightIdx e ≤ v ∧
      ∀ w : Fin T.n, T.rightIdx e ≤ w →
        segSlope (q e) (T.verts w) ≤ segSlope (q e) (T.verts v) := by
  have hgen : ∀ (k : ℕ) (hk : k ≤ T.numEdges) (H ans : Array (Fin T.n)),
      T.UpperHullRightInv k H.toList.reverse → ans.size = T.numEdges →
      (∀ e : Fin T.numEdges, k ≤ e.val →
        let v := ans.getD e.val T.lastIdx
        T.rightIdx e ≤ v ∧
        ∀ w : Fin T.n, T.rightIdx e ≤ w →
          segSlope (q e) (T.verts w) ≤ segSlope (q e) (T.verts v)) →
      let out := ⟪T.scanRightBlockersAuxM q k hk H ans⟫
      out.size = T.numEdges ∧
      ∀ e : Fin T.numEdges,
        let v := out.getD e.val T.lastIdx
        T.rightIdx e ≤ v ∧
        ∀ w : Fin T.n, T.rightIdx e ≤ w →
          segSlope (q e) (T.verts w) ≤ segSlope (q e) (T.verts v) := by
    intro k
    induction k with
    | zero =>
      intro hk H ans _ hsz hall
      simp only [scanRightBlockersAuxM, ret_pure]
      exact ⟨hsz, fun e => hall e (Nat.zero_le _)⟩
    | succ j ih =>
      intro hk H ans hinv hsz hall
      obtain ⟨hinv1, hinv2, hinv3, hinv4⟩ :=
        (T.upperHullRightInv_iff (j + 1) H.toList.reverse).mp hinv
      simp only [scanRightBlockersAuxM, ret_bind]
      set e : Fin T.numEdges := ⟨j, by omega⟩
      have hH_pos : 0 < H.size := by
        by_contra h0
        have hnil : H.toList.reverse = [] := by
          rw [List.reverse_eq_nil_iff, Array.toList_eq_nil_iff]
          exact Array.eq_empty_of_size_eq_zero (by omega)
        have hlast := hinv4 T.lastIdx (by
          rw [T.lastIdx_val]; have : T.numEdges = T.n - 1 := rfl; omega)
        rw [hnil] at hlast
        rcases hlast with h1 | ⟨l₁, _, _, _, h2, _⟩
        · cases h1
        · cases l₁ <;> simp at h2
      -- Prove unimodality of `segSlope (q e) (T.verts H[t])` on `0 ≤ t ≤ H.size - 1`.
      have hH_get : ∀ (t : ℕ) (ht : t < H.size),
          H.toList.reverse[H.size - 1 - t]'(by simp; omega) = H[t]'ht := by
        intro t ht
        rw [List.getElem_reverse]
        simp only [Array.length_toList, Array.getElem_toList]
        congr 1; omega
      have hH_getD : ∀ (t : ℕ) (ht : t < H.size), H.getD t T.lastIdx = H[t]'ht := fun t ht => by
        simp only [Array.getD, ht, ↓reduceDIte]; rfl
      have hH_gt : ∀ (t : ℕ) (ht : t + 1 < H.size), H[t + 1]'ht < H[t]'(by omega) := by
        intro t ht
        have hpw := List.pairwise_iff_getElem.mp hinv2
        have h := hpw (H.size - 1 - (t + 1)) (H.size - 1 - t) (by simp; omega) (by simp; omega)
          (by omega)
        rwa [hH_get (t + 1) ht, hH_get t (by omega)] at h
      have hH_conc : ∀ (t : ℕ) (ht : t + 2 < H.size),
          segSlope (T.verts (H[t + 1]'(by omega))) (T.verts (H[t]'(by omega))) <
          segSlope (T.verts (H[t + 2]'ht)) (T.verts (H[t + 1]'(by omega))) := by
        intro t ht
        set r := H.size - 1 - (t + 2)
        have hsplit : H.toList.reverse =
            H.toList.reverse.take r ++
              H[t + 2]'ht :: H[t + 1]'(by omega) :: H[t]'(by omega) ::
                H.toList.reverse.drop (r + 3) := by
          calc H.toList.reverse
              = H.toList.reverse.take r ++ H.toList.reverse.drop r :=
                (List.take_append_drop r _).symm
            _ = H.toList.reverse.take r ++
                H[t + 2]'ht :: H[t + 1]'(by omega) :: H[t]'(by omega) ::
                  H.toList.reverse.drop (r + 3) := by
                congr 1
                rw [List.drop_eq_getElem_cons (by simp [r]; omega),
                  List.drop_eq_getElem_cons (by simp [r]; omega),
                  List.drop_eq_getElem_cons (by simp [r]; omega)]
                have h0 : H.toList.reverse[r]'(by simp [r]; omega) = H[t + 2]'ht := by
                  have := hH_get (t + 2) ht; convert this using 2
                have h1' : H.toList.reverse[r + 1]'(by simp [r]; omega) = H[t + 1]'(by omega) := by
                  have := hH_get (t + 1) (by omega); convert this using 2; omega
                have h2' : H.toList.reverse[r + 2]'(by simp [r]; omega) = H[t]'(by omega) := by
                  have := hH_get t (by omega); convert this using 2; omega
                rw [h0, h1', h2']
        exact hinv3 _ _ _ _ _ hsplit
      have huni : ∀ t, 0 ≤ t → t + 1 < H.size - 1 →
          segSlope (q e) (T.verts (H.getD (t + 1) T.lastIdx)) <
            segSlope (q e) (T.verts (H.getD (t + 2) T.lastIdx)) →
          segSlope (q e) (T.verts (H.getD t T.lastIdx)) <
            segSlope (q e) (T.verts (H.getD (t + 1) T.lastIdx)) := by
        intro t _ ht hlt
        have ht2 : t + 2 < H.size := by omega
        have ht1 : t + 1 < H.size := by omega
        have ht0 : t < H.size := by omega
        rw [hH_getD (t + 1) ht1, hH_getD (t + 2) ht2] at hlt
        rw [hH_getD t ht0, hH_getD (t + 1) ht1]
        have hq2 : (q e).1 < (T.verts (H[t + 2]'ht2)).1 :=
          (hq e).trans_le (by
            rw [T.rightVert_eq]; exact T.strictMono_x.monotone
              (hinv1 (H[t + 2]'ht2) (by rw [← hH_get (t + 2) ht2]; exact List.getElem_mem _)))
        have h21 : (T.verts (H[t + 2]'ht2)).1 < (T.verts (H[t + 1]'ht1)).1 :=
          T.strictMono_x (hH_gt (t + 1) ht2)
        have h10 : (T.verts (H[t + 1]'ht1)).1 < (T.verts (H[t]'ht0)).1 :=
          T.strictMono_x (hH_gt t ht1)
        have hc := hH_conc t ht2
        have hmid : segSlope (T.verts (H[t + 2]'ht2)) (T.verts (H[t + 1]'ht1)) <
            segSlope (q e) (T.verts (H[t + 1]'ht1)) := by
          have d1 : 0 < (T.verts (H[t + 2]'ht2)).1 - (q e).1 := sub_pos.mpr hq2
          have d2 : 0 < (T.verts (H[t + 1]'ht1)).1 - (q e).1 := sub_pos.mpr (hq2.trans h21)
          have d3 : 0 < (T.verts (H[t + 1]'ht1)).1 - (T.verts (H[t + 2]'ht2)).1 := sub_pos.mpr h21
          rw [segSlope_eq, segSlope_eq, div_lt_div_iff₀ d2 d1] at hlt
          rw [segSlope_eq, segSlope_eq, div_lt_div_iff₀ d3 d2]; nlinarith
        have hst : segSlope (T.verts (H[t + 1]'ht1)) (T.verts (H[t]'ht0)) <
            segSlope (q e) (T.verts (H[t + 1]'ht1)) := hc.trans hmid
        have d2 : 0 < (T.verts (H[t + 1]'ht1)).1 - (q e).1 := sub_pos.mpr (hq2.trans h21)
        have d3 : 0 < (T.verts (H[t]'ht0)).1 - (T.verts (H[t + 1]'ht1)).1 := sub_pos.mpr h10
        have d4 : 0 < (T.verts (H[t]'ht0)).1 - (q e).1 := sub_pos.mpr ((hq2.trans h21).trans h10)
        rw [segSlope_eq, segSlope_eq, div_lt_div_iff₀ d3 d2] at hst
        rw [segSlope_eq, segSlope_eq, div_lt_div_iff₀ d4 d2]; nlinarith
      obtain ⟨hidx0, hidx_le, hidx_max⟩ :=
        unimodalMaxM_spec (fun t => segSlope (q e) (T.verts (H.getD t T.lastIdx)))
          0 (H.size - 1) (Nat.zero_le _) huni
      set idx := ⟪unimodalMaxM (fun t => segSlope (q e) (T.verts (H.getD t T.lastIdx)))
        0 (H.size - 1)⟫
      set v := H.getD idx T.lastIdx
      have hv_mem : v ∈ H.toList.reverse := by
        have hlt : idx < H.size := by omega
        have hv_eq : v = H[idx]'hlt := hH_getD idx hlt
        rw [hv_eq, ← hH_get idx hlt]; exact List.getElem_mem _
      have hv_ge : T.rightIdx e ≤ v := hinv1 v hv_mem
      have hv_max : ∀ w : Fin T.n, T.rightIdx e ≤ w →
          segSlope (q e) (T.verts w) ≤ segSlope (q e) (T.verts v) := by
        have hmem_le : ∀ s ∈ H.toList.reverse,
            segSlope (q e) (T.verts s) ≤ segSlope (q e) (T.verts v) := by
          intro s hs
          have hs_a : s ∈ H.toList := List.mem_reverse.mp hs
          obtain ⟨t, ht, rfl⟩ := List.getElem_of_mem hs_a
          have ht' : t < H.size := by simpa using ht
          have := hidx_max t (Nat.zero_le _) (by omega)
          rw [hH_getD t ht'] at this
          simpa [v] using this
        intro w hw
        rcases hinv4 w hw with hm | ⟨l₁, x, y, l₂, hl, hxw, hwy, hbl⟩
        · exact hmem_le w hm
        · have hx_m : x ∈ H.toList.reverse := by rw [hl]; simp
          have hy_m : y ∈ H.toList.reverse := by rw [hl]; simp
          have hqx : (q e).1 < (T.verts x).1 := (hq e).trans_le (by
            rw [T.rightVert_eq]; exact T.strictMono_x.monotone (hinv1 x hx_m))
          exact (segSlope_mid_le_max hqx (T.strictMono_x hxw) (T.strictMono_x hwy) hbl).trans
            (max_le (hmem_le x hx_m) (hmem_le y hy_m))
      set H' := ⟪T.rightHullArrayPopM (T.leftIdx e) H⟫
      have hH'_rev := (T.rightHullArrayPopM_spec e H).2
      have hinv_next : T.UpperHullRightInv j (H'.push (T.leftIdx e)).toList.reverse := by
        rw [Array.toList_push, List.reverse_append, List.reverse_singleton, List.singleton_append,
          hH'_rev]
        apply T.rightRayPopM_inv e H.toList.reverse [] hinv1 hinv2 hinv3 _
          (by intro hnil
              have hl := congrArg List.length hnil
              simp only [List.length_reverse, Array.length_toList, List.length_nil] at hl
              omega)
        intro w hw
        refine ⟨fun s₀ rest hstk hws => ?_, fun s₀ rest hstk _ => hinv4 w hw⟩
        rcases hinv4 w hw with hm | ⟨l₁, x, y, l₂, hl, hxw, _⟩
        · rw [hstk] at hm
          rcases List.mem_cons.mp hm with rfl | hm'
          · exact (hws.ne rfl).elim
          · exact (((List.pairwise_cons.mp (hstk ▸ hinv2)).1 w hm').not_gt hws).elim
        · have hx_mem : x ∈ H.toList.reverse := by rw [hl]; simp
          rw [hstk] at hx_mem
          have hs0_le_x : s₀ ≤ x := by
            rcases List.mem_cons.mp hx_mem with rfl | hx'
            · exact le_rfl
            · exact ((List.pairwise_cons.mp (hstk ▸ hinv2)).1 x hx').le
          exact ((hs0_le_x.trans_lt hxw).not_gt hws).elim
      have hans'_sz : (ans.set! j v).size = T.numEdges := by simp [hsz]
      apply ih (by omega) (H'.push (T.leftIdx e)) (ans.set! j v) hinv_next hans'_sz
      intro e' he'
      rcases he'.eq_or_lt with heq_e | hlt_e
      · have he_eq : e' = e := Fin.ext heq_e.symm
        rw [he_eq]
        have hget : (ans.set! j v).getD e.val T.lastIdx = v := by
          have hj_lt : j < T.numEdges := by omega
          dsimp only [e]; simp [Array.getD, Array.set!, hsz, hj_lt]
        rw [hget]; exact ⟨hv_ge, hv_max⟩
      · have hne_j : j ≠ e'.val := by omega
        have hget : (ans.set! j v).getD e'.val T.lastIdx = ans.getD e'.val T.lastIdx := by
          simp [Array.getD, Array.set!, hsz, e'.isLt, hne_j]
        rw [hget]; exact hall e' hlt_e
  unfold scanRightBlockersM
  apply hgen T.numEdges le_rfl #[T.lastIdx] (Array.replicate T.numEdges T.lastIdx)
  · rw [T.upperHullRightInv_iff]
    change (∀ s ∈ [T.lastIdx], T.numEdges ≤ s.val) ∧ _
    refine ⟨fun s hs => by rw [List.mem_singleton.mp hs, lastIdx_val], by simp,
      fun l₁ x y z l₂ h => by exfalso; have := congrArg List.length h; simp at this; omega,
      fun w hw => by
        left; change w ∈ [T.lastIdx]; rw [List.mem_singleton]
        exact Fin.ext (by have := w.isLt; rw [lastIdx_val]; change T.n - 1 ≤ w.val at hw; omega)⟩
  · simp
  · intro e he; have := e.isLt; omega

/-- Pop back of left-to-right upper-hull array `H`. -/
noncomputable def leftHullArrayPopM (v : Fin T.n) (H : Array (Fin T.n)) :
    TimeM ℕ (Array (Fin T.n)) :=
  if h : 2 ≤ H.size then do
    ✓
    let s₀ := H[H.size - 1]'(by omega)
    let s₁ := H[H.size - 2]'(by omega)
    if revSlope (T.verts v) (T.verts s₀) ≤ revSlope (T.verts s₀) (T.verts s₁) then
      leftHullArrayPopM v H.pop
    else pure H
  else pure H
termination_by H.size

private lemma leftHullArrayPopM_spec (e : Fin T.numEdges) (H : Array (Fin T.n)) :
    (T.leftHullArrayPopM (T.rightIdx e) H).time + ⟪T.leftHullArrayPopM (T.rightIdx e) H⟫.size ≤
      H.size + 1 ∧
    ⟪T.leftHullArrayPopM (T.rightIdx e) H⟫.toList.reverse =
      ⟪T.leftRayPopM e H.toList.reverse []⟫.1 := by
  induction hsz : H.size using Nat.strong_induction_on generalizing H with
  | ind sz ih =>
    rw [leftHullArrayPopM]
    by_cases h2 : 2 ≤ H.size
    · simp only [h2, ↓reduceDIte, time_bind, time_tick, ret_bind]
      have hrev1 := array_pop_toList_reverse H (by omega)
      have hrev2 := array_pop_toList_reverse H.pop (by simp [Array.size_pop]; omega)
      have hs1_eq : H.pop[H.pop.size - 1]'(by simp [Array.size_pop]; omega) =
          H[H.size - 2]'(by omega) := by
        simp only [Array.getElem_pop, Array.size_pop]
        congr 1
      rw [hs1_eq] at hrev2
      rw [hrev1, hrev2, T.leftRayPopM_cons_cons, ret_bind, T.rightVert_eq]
      by_cases hpop : revSlope (T.verts (T.rightIdx e)) (T.verts H[H.size - 1]) ≤
          revSlope (T.verts H[H.size - 1]) (T.verts H[H.size - 2])
      · simp only [hpop, ↓reduceIte]
        obtain ⟨ht, hrev⟩ := ih H.pop.size (by simp [Array.size_pop]; omega) H.pop rfl
        have hind : ∀ (l : List (Fin T.n)) (a b : List (Fin T.numEdges × ℝ)),
            ⟪T.leftRayPopM e l a⟫.1 = ⟪T.leftRayPopM e l b⟫.1 := by
          intro l; induction l with
          | nil => intro _ _; simp [T.leftRayPopM_nil]
          | cons x tl iht =>
            cases tl with
            | nil => intro _ _; simp [T.leftRayPopM_singleton]
            | cons y rs =>
              intro a b
              simp only [T.leftRayPopM_cons_cons, ret_bind]
              by_cases hc : revSlope (T.rightVert e) (T.verts x) ≤
                  revSlope (T.verts x) (T.verts y)
              · simp only [hc, ↓reduceIte]; exact iht _ _
              · simp only [hc, ↓reduceIte, ret_pure]
        have hpop_eq := hind (H[H.size - 2] :: H.pop.pop.toList.reverse)
          (if -T.edgeSlope e < revSlope (T.verts H[H.size - 1]) (T.verts H[H.size - 2]) then
            [(e, T.edgeLeftRayHitX e H[H.size - 1] H[H.size - 2])] else []) []
        rw [hpop_eq, ← hrev2, ← hrev]
        simp only [Array.size_pop] at ht
        exact ⟨by omega, rfl⟩
      · simp only [hpop, ↓reduceIte, time_pure, ret_pure]
        rw [hrev1, hrev2]; exact ⟨by omega, rfl⟩
    · simp only [h2, ↓reduceDIte, time_pure, ret_pure]
      have hlen : H.toList.reverse.length ≤ 1 := by simp; omega
      cases hL : H.toList.reverse with
      | nil => simp [T.leftRayPopM_nil]; omega
      | cons a tl =>
        cases tl with
        | nil => simp [T.leftRayPopM_singleton]; omega
        | cons b rs => rw [hL] at hlen; simp at hlen

/-- Left-to-right incremental upper-hull sweep + $O(\log n)$ binary search computing for every edge
`e` a vertex `v ≤ T.leftIdx e` maximizing `revSlope (q e) (T.verts w)` over `w ≤ T.leftIdx e`. -/
noncomputable def scanLeftBlockersAuxM (q : Fin T.numEdges → ℝ × ℝ) (k : ℕ)
    (H ans : Array (Fin T.n)) : TimeM ℕ (Array (Fin T.n)) :=
  if hk : k < T.numEdges then do
    ✓
    let e : Fin T.numEdges := ⟨k, hk⟩
    let d0 : Fin T.n := ⟨0, by have := T.hn; omega⟩
    let idx ← unimodalMaxM (fun t => revSlope (q e) (T.verts (H.getD t d0))) 0 (H.size - 1)
    let ans' := ans.set! k (H.getD idx d0)
    let H' ← T.leftHullArrayPopM (T.rightIdx e) H
    scanLeftBlockersAuxM q (k + 1) (H'.push (T.rightIdx e)) ans'
  else pure ans
termination_by T.numEdges - k

/-- $O(n \log n)$ tangent blocker scanner for the left side of every edge `e`. -/
noncomputable def scanLeftBlockersM (q : Fin T.numEdges → ℝ × ℝ) : TimeM ℕ (Array (Fin T.n)) :=
  let d0 : Fin T.n := ⟨0, by have := T.hn; omega⟩
  T.scanLeftBlockersAuxM q 0 #[d0] (Array.replicate T.numEdges d0)

/-- Running time of `scanLeftBlockersM`: at most `T.n * (Nat.log 2 T.n + 5)` ticks. -/
theorem scanLeftBlockersM_time (q : Fin T.numEdges → ℝ × ℝ) :
    (T.scanLeftBlockersM q).time ≤ T.n * (Nat.log 2 T.n + 5) := by
  have hstrong : ∀ (rem k : ℕ) (H ans : Array (Fin T.n)),
      T.numEdges - k = rem → H.size ≤ k + 1 →
      (T.scanLeftBlockersAuxM q k H ans).time ≤ H.size + rem * (Nat.log 2 T.n + 4) := by
    intro rem
    induction rem with
    | zero =>
      intro k H ans hrem _
      rw [scanLeftBlockersAuxM]; simp only [show ¬ k < T.numEdges by omega, ↓reduceDIte, time_pure]
      omega
    | succ r ih =>
      intro k H ans hrem hsz
      have hk : k < T.numEdges := by omega
      rw [scanLeftBlockersAuxM]; simp only [hk, ↓reduceDIte, time_bind, time_tick]
      set e : Fin T.numEdges := ⟨k, hk⟩
      set d0 : Fin T.n := ⟨0, by have := T.hn; omega⟩
      have hbin := unimodalMaxM_time (fun t => revSlope (q e) (T.verts (H.getD t d0))) 0 (H.size -
        1)
      have hlog : Nat.log 2 (H.size - 1 - 0) ≤ Nat.log 2 T.n :=
        Nat.log_mono_right (by have : T.numEdges = T.n - 1 := rfl; omega)
      have hpop := (T.leftHullArrayPopM_spec e H).1
      set H' := ⟪T.leftHullArrayPopM (T.rightIdx e) H⟫
      have hH'_le : H'.size ≤ H.size := by
        have hlen := congrArg List.length (T.leftHullArrayPopM_spec e H).2
        have hlen2 := (T.leftRayPopM_bounds e H.toList.reverse []).2.1
        simp only [List.length_reverse, Array.length_toList, List.length_nil,
          zero_add] at hlen hlen2
        rw [hlen]; omega
      have hrec := ih (k + 1) (H'.push (T.rightIdx e))
        (ans.set! k (H.getD
          ⟪unimodalMaxM (fun t => revSlope (q e) (T.verts (H.getD t d0))) 0 (H.size - 1)⟫ d0))
        (by omega)
        (by simp [Array.size_push]; omega)
      simp only [Array.size_push] at hrec
      have hmul : (r + 1) * (Nat.log 2 T.n + 4) =
        r * (Nat.log 2 T.n + 4) + (Nat.log 2 T.n + 4) := by
        ring
      omega
  unfold scanLeftBlockersM
  dsimp only
  have h := hstrong T.numEdges 0 #[⟨0, by have := T.hn; omega⟩]
    (Array.replicate T.numEdges ⟨0, by have := T.hn; omega⟩) (Nat.sub_zero _) (by simp)
  have hne : T.numEdges ≤ T.n := by change T.n - 1 ≤ T.n; omega
  have h1 : T.numEdges * (Nat.log 2 T.n + 4) ≤ T.n * (Nat.log 2 T.n + 4) :=
    Nat.mul_le_mul_right _ hne
  have h2 : T.n * (Nat.log 2 T.n + 5) = T.n * (Nat.log 2 T.n + 4) + T.n := by ring
  have := T.hn; simp at h; omega

/-- Exactness of `scanLeftBlockersM`: for every edge `e : Fin T.numEdges` with
`(T.leftVert e).1 < (q e).1`, the returned vertex `v := ans.getD e.val d0` satisfies
`v ≤ T.leftIdx e` and maximizes `revSlope (q e) (T.verts w)` over all `w ≤ T.leftIdx e`. -/
theorem scanLeftBlockersM_spec (q : Fin T.numEdges → ℝ × ℝ)
    (hq : ∀ e : Fin T.numEdges, (T.leftVert e).1 < (q e).1) :
    let d0 : Fin T.n := ⟨0, by have := T.hn; omega⟩
    let ans := ⟪T.scanLeftBlockersM q⟫
    ans.size = T.numEdges ∧
    ∀ e : Fin T.numEdges,
      let v := ans.getD e.val d0
      v ≤ T.leftIdx e ∧
      ∀ w : Fin T.n, w ≤ T.leftIdx e →
        revSlope (q e) (T.verts w) ≤ revSlope (q e) (T.verts v) := by
  set d0 : Fin T.n := ⟨0, by have := T.hn; omega⟩
  have hgen : ∀ (rem k : ℕ) (H ans : Array (Fin T.n)),
      T.numEdges - k = rem → T.UpperHullLeftInv k H.toList.reverse → ans.size = T.numEdges →
      (∀ e : Fin T.numEdges, e.val < k →
        let v := ans.getD e.val d0
        v ≤ T.leftIdx e ∧
        ∀ w : Fin T.n, w ≤ T.leftIdx e →
          revSlope (q e) (T.verts w) ≤ revSlope (q e) (T.verts v)) →
      let out := ⟪T.scanLeftBlockersAuxM q k H ans⟫
      out.size = T.numEdges ∧
      ∀ e : Fin T.numEdges,
        let v := out.getD e.val d0
        v ≤ T.leftIdx e ∧
        ∀ w : Fin T.n, w ≤ T.leftIdx e →
          revSlope (q e) (T.verts w) ≤ revSlope (q e) (T.verts v) := by
    intro rem
    induction rem with
    | zero =>
      intro k H ans hrem _ hsz hall
      rw [scanLeftBlockersAuxM]; simp only [show ¬ k < T.numEdges by omega, ↓reduceDIte, ret_pure]
      exact ⟨hsz, fun e => hall e (by have := e.isLt; omega)⟩
    | succ r ih =>
      intro k H ans hrem hinv hsz hall
      obtain ⟨hinv1, hinv2, hinv3, hinv4⟩ := (T.upperHullLeftInv_iff k H.toList.reverse).mp hinv
      have hk : k < T.numEdges := by omega
      rw [scanLeftBlockersAuxM]; simp only [hk, ↓reduceDIte, ret_bind]
      set e : Fin T.numEdges := ⟨k, hk⟩
      have hH_pos : 0 < H.size := by
        by_contra h0
        have hnil : H.toList.reverse = [] := by
          rw [List.reverse_eq_nil_iff, Array.toList_eq_nil_iff]
          exact Array.eq_empty_of_size_eq_zero (by omega)
        have h0' := hinv4 d0 (Nat.zero_le k)
        rw [hnil] at h0'
        rcases h0' with h1 | ⟨l₁, _, _, _, h2, _⟩
        · cases h1
        · cases l₁ <;> simp at h2
      have hH_get : ∀ (t : ℕ) (ht : t < H.size),
          H.toList.reverse[H.size - 1 - t]'(by simp; omega) = H[t]'ht := by
        intro t ht
        rw [List.getElem_reverse]; simp only [Array.length_toList, Array.getElem_toList]
        congr 1; omega
      have hH_getD : ∀ (t : ℕ) (ht : t < H.size), H.getD t d0 = H[t]'ht := fun t ht => by
        simp only [Array.getD, ht, ↓reduceDIte]; rfl
      have hH_lt : ∀ (t : ℕ) (ht : t + 1 < H.size), H[t]'(by omega) < H[t + 1]'ht := by
        intro t ht
        have hpw := List.pairwise_iff_getElem.mp hinv2
        have h := hpw (H.size - 1 - (t + 1)) (H.size - 1 - t) (by simp; omega) (by simp; omega)
          (by omega)
        rwa [hH_get (t + 1) ht, hH_get t (by omega)] at h
      have hH_conc : ∀ (t : ℕ) (ht : t + 2 < H.size),
          revSlope (T.verts (H[t + 1]'(by omega))) (T.verts (H[t]'(by omega))) <
          revSlope (T.verts (H[t + 2]'ht)) (T.verts (H[t + 1]'(by omega))) := by
        intro t ht
        set rr := H.size - 1 - (t + 2)
        have hsplit : H.toList.reverse =
            H.toList.reverse.take rr ++
              H[t + 2]'ht :: H[t + 1]'(by omega) :: H[t]'(by omega) ::
                H.toList.reverse.drop (rr + 3) := by
          calc H.toList.reverse
              = H.toList.reverse.take rr ++ H.toList.reverse.drop rr :=
                (List.take_append_drop rr _).symm
            _ = H.toList.reverse.take rr ++
                H[t + 2]'ht :: H[t + 1]'(by omega) :: H[t]'(by omega) ::
                  H.toList.reverse.drop (rr + 3) := by
                congr 1
                rw [List.drop_eq_getElem_cons (by simp [rr]; omega),
                  List.drop_eq_getElem_cons (by simp [rr]; omega),
                  List.drop_eq_getElem_cons (by simp [rr]; omega)]
                have h0 : H.toList.reverse[rr]'(by simp [rr]; omega) = H[t + 2]'ht := by
                  have := hH_get (t + 2) ht; convert this using 2
                have h1' : H.toList.reverse[rr + 1]'(by simp [rr]; omega) =
                    H[t + 1]'(by omega) := by
                  have := hH_get (t + 1) (by omega); convert this using 2; omega
                have h2' : H.toList.reverse[rr + 2]'(by simp [rr]; omega) = H[t]'(by omega) := by
                  have := hH_get t (by omega); convert this using 2; omega
                rw [h0, h1', h2']
        exact hinv3 _ _ _ _ _ hsplit
      have huni : ∀ t, 0 ≤ t → t + 1 < H.size - 1 →
          revSlope (q e) (T.verts (H.getD (t + 1) d0)) <
            revSlope (q e) (T.verts (H.getD (t + 2) d0)) →
          revSlope (q e) (T.verts (H.getD t d0)) <
            revSlope (q e) (T.verts (H.getD (t + 1) d0)) := by
        intro t _ ht hlt
        have ht2 : t + 2 < H.size := by omega
        have ht1 : t + 1 < H.size := by omega
        have ht0 : t < H.size := by omega
        rw [hH_getD (t + 1) ht1, hH_getD (t + 2) ht2] at hlt
        rw [hH_getD t ht0, hH_getD (t + 1) ht1]
        have h2q : (T.verts (H[t + 2]'ht2)).1 < (q e).1 := by
          have hle : (T.verts (H[t + 2]'ht2)).1 ≤ (T.leftVert e).1 := by
            rw [T.leftVert_eq]
            exact T.strictMono_x.monotone
              (hinv1 (H[t + 2]'ht2) (by rw [← hH_get (t + 2) ht2]; exact List.getElem_mem _))
          exact hle.trans_lt (hq e)
        have h12 : (T.verts (H[t + 1]'ht1)).1 < (T.verts (H[t + 2]'ht2)).1 :=
          T.strictMono_x (hH_lt (t + 1) ht2)
        have h01 : (T.verts (H[t]'ht0)).1 < (T.verts (H[t + 1]'ht1)).1 :=
          T.strictMono_x (hH_lt t ht1)
        have hc := hH_conc t ht2
        have hmid : revSlope (T.verts (H[t + 2]'ht2)) (T.verts (H[t + 1]'ht1)) <
            revSlope (q e) (T.verts (H[t + 1]'ht1)) := by
          have d1 : 0 < (q e).1 - (T.verts (H[t + 2]'ht2)).1 := sub_pos.mpr h2q
          have d2 : 0 < (q e).1 - (T.verts (H[t + 1]'ht1)).1 := sub_pos.mpr (h12.trans h2q)
          have d3 : 0 < (T.verts (H[t + 2]'ht2)).1 - (T.verts (H[t + 1]'ht1)).1 := sub_pos.mpr h12
          rw [revSlope_eq, revSlope_eq, div_lt_div_iff₀ d2 d1] at hlt
          rw [revSlope_eq, revSlope_eq, div_lt_div_iff₀ d3 d2]; nlinarith
        have hst : revSlope (T.verts (H[t + 1]'ht1)) (T.verts (H[t]'ht0)) <
            revSlope (q e) (T.verts (H[t + 1]'ht1)) := hc.trans hmid
        have d2 : 0 < (q e).1 - (T.verts (H[t + 1]'ht1)).1 := sub_pos.mpr (h12.trans h2q)
        have d3 : 0 < (T.verts (H[t + 1]'ht1)).1 - (T.verts (H[t]'ht0)).1 := sub_pos.mpr h01
        have d4 : 0 < (q e).1 - (T.verts (H[t]'ht0)).1 := sub_pos.mpr ((h01.trans h12).trans h2q)
        rw [revSlope_eq, revSlope_eq, div_lt_div_iff₀ d3 d2] at hst
        rw [revSlope_eq, revSlope_eq, div_lt_div_iff₀ d4 d2]; nlinarith
      obtain ⟨hidx0, hidx_le, hidx_max⟩ :=
        unimodalMaxM_spec (fun t => revSlope (q e) (T.verts (H.getD t d0)))
          0 (H.size - 1) (Nat.zero_le _) huni
      set idx := ⟪unimodalMaxM (fun t => revSlope (q e) (T.verts (H.getD t d0))) 0 (H.size - 1)⟫
      set v := H.getD idx d0
      have hv_mem : v ∈ H.toList.reverse := by
        have hlt : idx < H.size := by omega
        have hv_eq : v = H[idx]'hlt := hH_getD idx hlt
        rw [hv_eq, ← hH_get idx hlt]; exact List.getElem_mem _
      have hv_le : v ≤ T.leftIdx e := hinv1 v hv_mem
      have hv_max : ∀ w : Fin T.n, w ≤ T.leftIdx e →
          revSlope (q e) (T.verts w) ≤ revSlope (q e) (T.verts v) := by
        have hmem_le : ∀ s ∈ H.toList.reverse,
            revSlope (q e) (T.verts s) ≤ revSlope (q e) (T.verts v) := by
          intro s hs
          have hs_a : s ∈ H.toList := List.mem_reverse.mp hs
          obtain ⟨t, ht, rfl⟩ := List.getElem_of_mem hs_a
          have ht' : t < H.size := by simpa using ht
          have := hidx_max t (Nat.zero_le _) (by omega)
          rw [hH_getD t ht'] at this
          simpa [v] using this
        intro w hw
        rcases hinv4 w hw with hm | ⟨l₁, x, y, l₂, hl, hyw, hwx, hbl⟩
        · exact hmem_le w hm
        · have hx_m : x ∈ H.toList.reverse := by rw [hl]; simp
          have hy_m : y ∈ H.toList.reverse := by rw [hl]; simp
          have hxq : (T.verts x).1 < (q e).1 := by
            have hle : (T.verts x).1 ≤ (T.leftVert e).1 := by
              rw [T.leftVert_eq]; exact T.strictMono_x.monotone (hinv1 x hx_m)
            exact hle.trans_lt (hq e)
          exact (revSlope_mid_le_max hxq (T.strictMono_x hwx) (T.strictMono_x hyw) hbl).trans
            (max_le (hmem_le x hx_m) (hmem_le y hy_m))
      set H' := ⟪T.leftHullArrayPopM (T.rightIdx e) H⟫
      have hH'_rev := (T.leftHullArrayPopM_spec e H).2
      have hinv_next : T.UpperHullLeftInv (k + 1) (H'.push (T.rightIdx e)).toList.reverse := by
        rw [Array.toList_push, List.reverse_append, List.reverse_singleton, List.singleton_append,
          hH'_rev]
        apply T.leftRayPopM_inv e H.toList.reverse [] hinv1 hinv2 hinv3 _
          (by intro hnil
              have hl := congrArg List.length hnil
              simp only [List.length_reverse, Array.length_toList, List.length_nil] at hl
              omega)
        intro w hw
        refine ⟨fun s₀ rest hstk hsw => ?_, fun s₀ rest hstk _ => hinv4 w hw⟩
        rcases hinv4 w hw with hm | ⟨l₁, x, y, l₂, hl, _, hwx, _⟩
        · rw [hstk] at hm
          rcases List.mem_cons.mp hm with rfl | hm'
          · exact (hsw.ne rfl).elim
          · exact (((List.pairwise_cons.mp (hstk ▸ hinv2)).1 w hm').not_gt hsw).elim
        · have hx_mem : x ∈ H.toList.reverse := by rw [hl]; simp
          rw [hstk] at hx_mem
          have hx_le : x ≤ s₀ := by
            rcases List.mem_cons.mp hx_mem with rfl | hx'
            · exact le_rfl
            · exact ((List.pairwise_cons.mp (hstk ▸ hinv2)).1 x hx').le
          exact ((hwx.trans_le hx_le).not_gt hsw).elim
      have hans'_sz : (ans.set! k v).size = T.numEdges := by simp [hsz]
      apply ih (k + 1) (H'.push (T.rightIdx e)) (ans.set! k v) (by omega) hinv_next hans'_sz
      intro e' he'
      rcases (Nat.lt_succ_iff.mp he').eq_or_lt with heq_e | hlt_e
      · have he_eq : e' = e := Fin.ext heq_e
        rw [he_eq]
        have hget : (ans.set! k v).getD e.val d0 = v := by
          dsimp only [e]; simp [Array.getD, Array.set!, hsz, hk]
        rw [hget]; exact ⟨hv_le, hv_max⟩
      · have hne_k : k ≠ e'.val := by omega
        have hget : (ans.set! k v).getD e'.val d0 = ans.getD e'.val d0 := by
          simp [Array.getD, Array.set!, hsz, e'.isLt, hne_k]
        rw [hget]; exact hall e' hlt_e
  unfold scanLeftBlockersM
  dsimp only
  apply hgen T.numEdges 0 #[d0] (Array.replicate T.numEdges d0) (Nat.sub_zero _)
  · rw [T.upperHullLeftInv_iff]
    change (∀ s ∈ [d0], s.val ≤ 0) ∧ _
    refine ⟨fun s hs => by rw [List.mem_singleton.mp hs], by simp,
      fun l₁ x y z l₂ h => by exfalso; have := congrArg List.length h; simp at this; omega,
      fun w hw => by
        left; change w ∈ [d0]; rw [List.mem_singleton]
        exact Fin.ext (by dsimp only [d0]; omega)⟩
  · simp
  · intro e he; omega

end Terrain

end Papers.arxiv_2505_02373
