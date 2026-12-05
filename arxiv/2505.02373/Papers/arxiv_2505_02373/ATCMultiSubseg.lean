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

public import Papers.arxiv_2505_02373.ATCFixedGeom
public import Papers.arxiv_2505_02373.ATCOptBasic
public import Papers.arxiv_2505_02373.ATCTwoPeaks

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Sub-Segment Visibility Bounds, Lemma 12, and Edge Visibility Cuts

This module establishes the geometric primitives for multi-guard ATC (Section 3.3 of Kang–Kim–Ahn,
`main.tex:725-758`):
1. Elementary upper bound `k_lt_n_of_not_atcFeasible_maxY` (`T.numEdges` guards always suffice at
   `T.maxY`, so every non-trivial instance satisfies `k < T.n`).
2. Sub-segment visibility extrema `fSubEdge` / `gSubEdge`, convexity, sharpness, and monotonicity.
3. **Lemma 12** (`guard_location_necessary_recursive`, `main.tex:741-750`).
4. Exact left/right visibility cutpoints `leftVisCut` / `rightVisCut` along a terrain edge and the
   exact two-guard edge coverage criterion `covers_edge_two_iff_cuts`.

## Main definitions

- `Papers.arxiv_2505_02373.Terrain.fSubEdge`, `gSubEdge`: sub-segment visibility extrema.
- `Papers.arxiv_2505_02373.Terrain.leftVisCut`, `rightVisCut`: left and right visibility
  cutpoints along a terrain edge.

## Main results

- `Papers.arxiv_2505_02373.Terrain.k_lt_n_of_not_atcFeasible_maxY`.
- `Papers.arxiv_2505_02373.Terrain.guard_location_necessary_recursive` (**Lemma 12**).
- `Papers.arxiv_2505_02373.Terrain.leftVisCut_spec`, `rightVisCut_spec`,
  `covers_edge_two_iff_cuts`.
-/

public section

namespace Papers.arxiv_2505_02373

namespace Terrain

variable (T : Terrain)

private lemma verts_x_le {i j : Fin T.n} (h : i.val ≤ j.val) :
    (T.verts i).1 ≤ (T.verts j).1 :=
  T.strictMono_x.monotone (Fin.mk_le_mk.mpr h)

private lemma verts_x_lt {i j : Fin T.n} (h : i.val < j.val) :
    (T.verts i).1 < (T.verts j).1 :=
  T.strictMono_x (Fin.mk_lt_mk.mpr h)

/-! ### Elementary upper bound on required guards at `T.maxY` -/

/-- `T.numEdges` guards placed directly above the edge midpoints cover `T` at altitude `T.maxY`. -/
theorem atcFeasible_of_numEdges {k : ℕ} (hk : T.numEdges ≤ k) : T.ATCFeasible k T.maxY := by
  let G : Finset (ℝ × ℝ) :=
    Finset.univ.image (fun e : Fin T.numEdges =>
      (((T.leftVert e).1 + (T.rightVert e).1) / 2, T.maxY))
  rw [T.atcFeasible_iff]
  refine ⟨le_rfl, G, (Finset.card_image_le.trans (by simp)).trans hk, ?_, ?_⟩
  · intro u hu
    obtain ⟨e, _, rfl⟩ := Finset.mem_image.mp hu
    exact (mem_altitudeLine_iff _ _).mpr rfl
  · rw [T.covers_iff]
    intro p hp
    have hpU := T.graph_eq_iUnion_edgeSeg ▸ hp
    obtain ⟨e, hpe⟩ := Set.mem_iUnion.mp hpU
    refine ⟨(((T.leftVert e).1 + (T.rightVert e).1) / 2, T.maxY),
      Finset.mem_image_of_mem _ (Finset.mem_univ e), ?_⟩
    have hdx := T.leftVert_x_lt_rightVert_x e
    exact (T.fullyVisible_iff _ _).mp
      (T.fullyVisible_edge_of_x_mem le_rfl (by linarith) (by linarith)) p hpe

/-- If `k` guards do not suffice at `T.maxY`, then strictly `k < T.numEdges` (hence `k < T.n`). -/
theorem k_lt_n_of_not_atcFeasible_maxY {k : ℕ} (hnot : ¬ T.ATCFeasible k T.maxY) :
    k < T.n := by
  have hlt : k < T.numEdges := lt_of_not_ge fun hge => hnot (T.atcFeasible_of_numEdges hge)
  have hne : T.numEdges = T.n - 1 := rfl
  omega

/-! ### Sub-segment visibility bounds `fSubEdge` and `gSubEdge` -/

/-- Left-right symmetric visibility convexity on a sub-segment `[a, b] ⊆ T.edgeSeg e` from a guard
`(x, h)` to the left of `a`. -/
private lemma visible_on_subseg_of_endpoints_left {e : Fin T.numEdges} {a b p : ℝ × ℝ} {x h : ℝ}
    (hh : T.maxY ≤ h) (ha : a ∈ T.edgeSeg e) (hb : b ∈ T.edgeSeg e) (hp : p ∈ T.edgeSeg e)
    (hap : a.1 ≤ p.1) (hpb : p.1 ≤ b.1) (hxa : x ≤ a.1)
    (hva : T.Visible (x, h) a) (hvb : T.Visible (x, h) b) : T.Visible (x, h) p := by
  rcases eq_or_lt_of_le hap with hpa_eq | hpa_lt
  · have : p = a := T.eq_of_mem_graph_of_fst_eq (T.edgeSeg_subset_graph e hp)
      (T.edgeSeg_subset_graph e ha) hpa_eq.symm
    rwa [this]
  rcases eq_or_lt_of_le hpb with hpb_eq | hpb_lt
  · have : p = b := T.eq_of_mem_graph_of_fst_eq (T.edgeSeg_subset_graph e hp)
      (T.edgeSeg_subset_graph e hb) hpb_eq
    rwa [this]
  have hxp : x < p.1 := hxa.trans_lt hpa_lt
  have hxb : x < b.1 := hxp.trans hpb_lt
  have hdx_ab : 0 < b.1 - a.1 := sub_pos.mpr (hpa_lt.trans hpb_lt)
  have ha' := (T.mem_edgeSeg_iff e a).mp ha
  have hb' := (T.mem_edgeSeg_iff e b).mp hb
  have hp' := (T.mem_edgeSeg_iff e p).mp hp
  have hcol : (b.1 - a.1) * p.2 = (b.1 - p.1) * a.2 + (p.1 - a.1) * b.2 := by
    rw [ha'.2.2, hb'.2.2, hp'.2.2, T.edgeLine_eq, T.edgeLine_eq, T.edgeLine_eq]
    ring
  rw [T.visible_altitude_iff_left hh (T.edgeSeg_subset_graph e hp) hxp]
  intro j hxj hjp
  have hja : (T.verts j).1 ≤ a.1 := by
    rcases le_or_gt j.val e.val with hjle | hjgt
    · have h1 : (T.verts j).1 ≤ (T.leftVert e).1 := by
        rw [T.leftVert_eq]; exact T.verts_x_le hjle
      exact h1.trans ha'.1
    · exfalso
      have hge : (T.rightVert e).1 ≤ (T.verts j).1 := by
        rw [T.rightVert_eq]; exact T.verts_x_le (by change e.val + 1 ≤ j.val; omega)
      linarith [hp'.2.1]
  have hvb_j := (T.visible_altitude_iff_left hh (T.edgeSeg_subset_graph e hb) hxb).mp hvb j hxj
    (hja.trans_lt (hpa_lt.trans hpb_lt))
  have hva_j : ((T.verts j).2 - h) * (a.1 - x) ≤ (a.2 - h) * ((T.verts j).1 - x) := by
    rcases hja.eq_or_lt with hja_eq | hja_lt
    · have hya : (T.verts j).2 = a.2 := by
        have := T.eq_of_mem_graph_of_fst_eq (T.vert_mem_graph j)
          (T.edgeSeg_subset_graph e ha) hja_eq
        exact congrArg Prod.snd this
      rw [hja_eq, hya]
    · have h1 := (T.visible_altitude_iff_left hh (T.edgeSeg_subset_graph e ha)
        (hxj.trans_lt hja_lt)).mp hva j hxj hja_lt
      linarith
  have hvb_j' : ((T.verts j).2 - h) * (b.1 - x) ≤ (b.2 - h) * ((T.verts j).1 - x) := by linarith
  have hmul : (b.1 - a.1) * (((T.verts j).2 - h) * (p.1 - x) - (p.2 - h) * ((T.verts j).1 - x)) =
      (b.1 - p.1) * (((T.verts j).2 - h) * (a.1 - x) - (a.2 - h) * ((T.verts j).1 - x)) +
      (p.1 - a.1) * (((T.verts j).2 - h) * (b.1 - x) - (b.2 - h) * ((T.verts j).1 - x)) := by
    linear_combination -((T.verts j).1 - x) * hcol
  have hle_prod : (b.1 - a.1) *
      (((T.verts j).2 - h) * (p.1 - x) - (p.2 - h) * ((T.verts j).1 - x)) ≤ 0 := by
    rw [hmul]; nlinarith
  linarith [nonpos_of_mul_nonpos_right hle_prod hdx_ab]

/-- Convexity of `gPoint` along any sub-segment `[a, b]` of a terrain edge `e`. -/
theorem gPoint_le_on_subseg {e : Fin T.numEdges} {a b p : ℝ × ℝ} {h : ℝ} {l : WithBot ℝ}
    (hh : T.maxY ≤ h) (ha : a ∈ T.edgeSeg e) (hb : b ∈ T.edgeSeg e) (hp : p ∈ T.edgeSeg e)
    (hap : a.1 ≤ p.1) (hpb : p.1 ≤ b.1)
    (hla : T.gPoint a h ≤ l) (hlb : T.gPoint b h ≤ l) :
    T.gPoint p h ≤ l := by
  cases l with
  | bot =>
    have hga : T.gPoint a h = ⊥ := le_bot_iff.mp hla
    have hgb : T.gPoint b h = ⊥ := le_bot_iff.mp hlb
    rw [le_bot_iff]
    by_contra hne
    cases hgp : T.gPoint p h with
    | bot => exact hne hgp
    | coe gx =>
      set x := min (a.1 - 1) (gx - 1)
      have hxa : x < a.1 := by linarith [min_le_left (a.1 - 1) (gx - 1)]
      have hxg : x < gx := by linarith [min_le_right (a.1 - 1) (gx - 1)]
      have hva : T.Visible (x, h) a :=
        (T.visible_left_iff_gPoint_le hh (T.edgeSeg_subset_graph e ha) hxa.le).mpr
          (by rw [hga]; exact bot_le)
      have hvb : T.Visible (x, h) b :=
        (T.visible_left_iff_gPoint_le hh (T.edgeSeg_subset_graph e hb)
          ((hxa.le.trans hap).trans hpb)).mpr (by rw [hgb]; exact bot_le)
      have hvp := T.visible_on_subseg_of_endpoints_left hh ha hb hp hap hpb hxa.le hva hvb
      have hge_gp := (T.visible_left_iff_gPoint_le hh (T.edgeSeg_subset_graph e hp)
        (hxa.le.trans hap)).mp hvp
      rw [hgp] at hge_gp
      exact hxg.not_ge (WithBot.coe_le_coe.mp hge_gp)
  | coe x =>
    rcases le_or_gt x a.1 with hxa | hax
    · have hva : T.Visible (x, h) a :=
        (T.visible_left_iff_gPoint_le hh (T.edgeSeg_subset_graph e ha) hxa).mpr hla
      have hvb : T.Visible (x, h) b :=
        (T.visible_left_iff_gPoint_le hh (T.edgeSeg_subset_graph e hb)
          ((hxa.trans hap).trans hpb)).mpr hlb
      have hvp := T.visible_on_subseg_of_endpoints_left hh ha hb hp hap hpb hxa hva hvb
      exact (T.visible_left_iff_gPoint_le hh (T.edgeSeg_subset_graph e hp) (hxa.trans hap)).mp hvp
    · rcases le_or_gt x p.1 with hxp | hpx
      · have hvp : T.Visible (x, h) p := by
          rcases hxp.eq_or_lt with rfl | hxp_lt
          · exact T.visible_vertical_of_maxY hh (T.edgeSeg_subset_graph e hp)
          · rw [T.visible_altitude_iff_left hh (T.edgeSeg_subset_graph e hp) hxp_lt]
            intro j hxj hjp
            exfalso
            have ha' := (T.mem_edgeSeg_iff e a).mp ha
            have hp' := (T.mem_edgeSeg_iff e p).mp hp
            rcases le_or_gt j.val e.val with hjle | hjgt
            · have : (T.verts j).1 ≤ (T.leftVert e).1 := by
                rw [T.leftVert_eq]; exact T.verts_x_le hjle
              linarith
            · have : (T.rightVert e).1 ≤ (T.verts j).1 := by
                rw [T.rightVert_eq]; exact T.verts_x_le (by change e.val + 1 ≤ j.val; omega)
              linarith [hp'.2.1]
        exact (T.visible_left_iff_gPoint_le hh (T.edgeSeg_subset_graph e hp) hxp).mp hvp
      · exact (T.gPoint_le hh).trans (WithBot.coe_le_coe.mpr hpx.le)

/-- Symmetric perturbation lemma for left blockers `v.1 < q.1`. -/
private lemma perturb_rayHitX_gt {p₀ q v : ℝ × ℝ} {h x : ℝ}
    (hvq : v.1 < q.1) (hqy : q.2 < v.2) (hhit : x < rayHitX q v h) :
    ∃ t ∈ Set.Ioo (0 : ℝ) 1,
      let p := (q.1 + t * (p₀.1 - q.1), q.2 + t * (p₀.2 - q.2))
      v.1 < p.1 ∧ p.2 < v.2 ∧ x < rayHitX p v h := by
  have hdx : 0 < q.1 - v.1 := sub_pos.mpr hvq
  have hdy : 0 < v.2 - q.2 := sub_pos.mpr hqy
  set L0 := (v.2 - q.2) * (q.1 - x) - (h - q.2) * (q.1 - v.1)
  have hL0 : 0 < L0 := by
    rw [rayHitX_eq] at hhit
    have h1 : (h - q.2) * (q.1 - v.1) / (v.2 - q.2) < q.1 - x := by
      have : (h - q.2) * (v.1 - q.1) / (v.2 - q.2) = -((h - q.2) * (q.1 - v.1) / (v.2 - q.2)) := by
        ring
      linarith
    have h2 := (div_lt_iff₀ hdy).mp h1
    dsimp only [L0]; linarith
  set dx0 := p₀.1 - q.1
  set dy0 := p₀.2 - q.2
  set c1 := -dy0 * (q.1 - x) + (v.2 - q.2) * dx0 + dy0 * (q.1 - v.1) - (h - q.2) * dx0
  set t1 := (q.1 - v.1) / (2 * (|dx0| + 1))
  set t2 := (v.2 - q.2) / (2 * (|dy0| + 1))
  set t3 := L0 / (2 * (|c1| + 1))
  set t := min (1 / 2) (min t1 (min t2 t3))
  have ht_pos : 0 < t := lt_min (by norm_num) (lt_min (div_pos hdx (by positivity))
    (lt_min (div_pos hdy (by positivity)) (div_pos hL0 (by positivity))))
  have ht_lt1 : t < 1 := (min_le_left _ _).trans_lt (by norm_num)
  have bound : ∀ (B d : ℝ), 0 < B → t ≤ B / (2 * (|d| + 1)) → t * |d| < B := by
    intro B d hB hle
    have hpos : (0 : ℝ) < |d| + 1 := by positivity
    have h1 : t * (|d| + 1) ≤ B / 2 := by
      have := mul_le_mul_of_nonneg_right hle hpos.le
      have heq : B / (2 * (|d| + 1)) * (|d| + 1) = B / 2 := by field_simp [hpos.ne']
      linarith
    nlinarith [abs_nonneg d]
  have hm1 : t * |dx0| < q.1 - v.1 :=
    bound _ _ hdx ((min_le_right _ _).trans (min_le_left _ _))
  have hm2 : t * |dy0| < v.2 - q.2 :=
    bound _ _ hdy ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have hm3 : t * |c1| < L0 :=
    bound _ _ hL0 ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
  have hp_x : v.1 < q.1 + t * dx0 := by
    have := mul_le_mul_of_nonneg_left (neg_abs_le dx0) ht_pos.le; linarith
  have hp_y : q.2 + t * dy0 < v.2 := by
    have := mul_le_mul_of_nonneg_left (le_abs_self dy0) ht_pos.le; linarith
  refine ⟨t, ⟨ht_pos, ht_lt1⟩, hp_x, hp_y, ?_⟩
  have hL_ident :
      (v.2 - (q.2 + t * dy0)) * ((q.1 + t * dx0) - x) -
        (h - (q.2 + t * dy0)) * ((q.1 + t * dx0) - v.1) = L0 + t * c1 := by
    dsimp only [L0, c1]; ring
  have hLt_pos : 0 < L0 + t * c1 := by have := neg_abs_le c1; nlinarith
  have hpy_pos : 0 < v.2 - (q.2 + t * dy0) := sub_pos.mpr hp_y
  rw [rayHitX_eq]
  have hdiv : (h - (q.2 + t * dy0)) * ((q.1 + t * dx0) - v.1) / (v.2 - (q.2 + t * dy0)) <
      (q.1 + t * dx0) - x := by
    rw [div_lt_iff₀ hpy_pos]; linarith
  have hneg : (h - (q.2 + t * dy0)) * (v.1 - (q.1 + t * dx0)) / (v.2 - (q.2 + t * dy0)) =
      -((h - (q.2 + t * dy0)) * ((q.1 + t * dx0) - v.1) / (v.2 - (q.2 + t * dy0))) := by ring
  dsimp only [dx0, dy0] at hdiv hneg ⊢
  linarith

/-- Symmetric endpoint sharpness on an open sub-segment `(a, b) ⊆ T.edgeSeg e` for `gPoint`. -/
theorem exists_gPoint_gt_on_open_subseg {e : Fin T.numEdges} {a b : ℝ × ℝ} {h x : ℝ}
    (ha : a ∈ T.edgeSeg e) (hb : b ∈ T.edgeSeg e) (hab : a.1 < b.1)
    {q : ℝ × ℝ} (hq : q = a ∨ q = b)
    {v : Fin T.n} (hvq : (T.verts v).1 < q.1) (hqy : q.2 < (T.verts v).2)
    (hhit : x < rayHitX q (T.verts v) h) :
    ∃ p ∈ T.edgeSeg e, a.1 < p.1 ∧ p.1 < b.1 ∧ (x : WithBot ℝ) < T.gPoint p h := by
  have ha' := (T.mem_edgeSeg_iff e a).mp ha
  have hb' := (T.mem_edgeSeg_iff e b).mp hb
  rcases hq with hqa | hqb
  · rw [hqa] at hvq hqy hhit
    obtain ⟨t, ⟨ht0, ht1⟩, hpv, hpy, hphit⟩ := perturb_rayHitX_gt (p₀ := b) hvq hqy hhit
    set p := (a.1 + t * (b.1 - a.1), a.2 + t * (b.2 - a.2))
    have hpa : a.1 < p.1 := by dsimp only [p]; nlinarith
    have hpb : p.1 < b.1 := by dsimp only [p]; nlinarith
    have hp_line : p.2 = T.edgeLine e p.1 := by
      dsimp only [p]; rw [T.edgeLine_eq, ha'.2.2, hb'.2.2, T.edgeLine_eq, T.edgeLine_eq]; ring
    have hp_mem : p ∈ T.edgeSeg e :=
      (T.mem_edgeSeg_iff e p).mpr ⟨ha'.1.trans hpa.le, hpb.le.trans hb'.2.1, hp_line⟩
    exact ⟨p, hp_mem, hpa, hpb,
      (WithBot.coe_lt_coe.mpr hphit).trans_le (T.rayHitX_le_gPoint hpv hpy)⟩
  · rw [hqb] at hvq hqy hhit
    obtain ⟨t, ⟨ht0, ht1⟩, hpv, hpy, hphit⟩ := perturb_rayHitX_gt (p₀ := a) hvq hqy hhit
    set p := (b.1 + t * (a.1 - b.1), b.2 + t * (a.2 - b.2))
    have hpa : a.1 < p.1 := by dsimp only [p]; nlinarith
    have hpb : p.1 < b.1 := by dsimp only [p]; nlinarith
    have hp_line : p.2 = T.edgeLine e p.1 := by
      dsimp only [p]; rw [T.edgeLine_eq, ha'.2.2, hb'.2.2, T.edgeLine_eq, T.edgeLine_eq]; ring
    have hp_mem : p ∈ T.edgeSeg e :=
      (T.mem_edgeSeg_iff e p).mpr ⟨ha'.1.trans hpa.le, hpb.le.trans hb'.2.1, hp_line⟩
    exact ⟨p, hp_mem, hpa, hpb,
      (WithBot.coe_lt_coe.mpr hphit).trans_le (T.rayHitX_le_gPoint hpv hpy)⟩

/-- Rightmost guard coordinate $f(ab, h)$ covering a sub-segment `[a, b]` of edge `e`:
`min (T.fPoint a h) (T.fPoint b h)`. -/
noncomputable def fSubEdge (a b : ℝ × ℝ) (h : ℝ) : WithTop ℝ :=
  min (T.fPoint a h) (T.fPoint b h)

/-- Leftmost guard coordinate $g(ab, h)$ covering a sub-segment `[a, b]` of edge `e`:
`max (T.gPoint a h) (T.gPoint b h)`. -/
noncomputable def gSubEdge (a b : ℝ × ℝ) (h : ℝ) : WithBot ℝ :=
  max (T.gPoint a h) (T.gPoint b h)

/-- `fSubEdge` on the full edge `[leftVert e, rightVert e]` equals `T.fEdge e h` for `h ≥ T.maxY`.
-/
theorem fSubEdge_full {h : ℝ} (hh : T.maxY ≤ h) (e : Fin T.numEdges) :
    T.fSubEdge (T.leftVert e) (T.rightVert e) h = T.fEdge e h := by
  have hge_iff : ∀ x : ℝ, (T.rightVert e).1 ≤ x →
      ((x : WithTop ℝ) ≤ T.fSubEdge (T.leftVert e) (T.rightVert e) h ↔
        (x : WithTop ℝ) ≤ T.fEdge e h) := by
    intro x hx
    have hgE : T.gEdge e h ≤ (x : WithBot ℝ) :=
      (T.gEdge_le_leftVert_x hh).trans
        (WithBot.coe_le_coe.mpr ((T.leftVert_x_lt_rightVert_x e).le.trans hx))
    have hgL : T.gPoint (T.leftVert e) h ≤ (x : WithBot ℝ) :=
      (T.gPoint_le hh).trans (WithBot.coe_le_coe.mpr ((T.leftVert_x_lt_rightVert_x e).le.trans hx))
    have hgR : T.gPoint (T.rightVert e) h ≤ (x : WithBot ℝ) :=
      (T.gPoint_le hh).trans (WithBot.coe_le_coe.mpr hx)
    have h1 := T.fullyVisible_edge_iff_mem_gEdge_fEdge (i := e) (x := x) hh
    have h2 := T.fullyVisible_edge_iff_endpoints (i := e) (x := x) hh
    have h3 := T.visible_iff_mem_gPoint_fPoint (x := x) hh (T.leftVert_mem_graph e)
    have h4 := T.visible_iff_mem_gPoint_fPoint (x := x) hh (T.rightVert_mem_graph e)
    unfold fSubEdge
    rw [le_min_iff]
    tauto
  have hsub_ge : ((T.rightVert e).1 : WithTop ℝ) ≤ T.fSubEdge (T.leftVert e) (T.rightVert e) h :=
    (hge_iff _ le_rfl).mpr (T.rightVert_x_le_fEdge hh)
  have hedge_ge : ((T.rightVert e).1 : WithTop ℝ) ≤ T.fEdge e h := T.rightVert_x_le_fEdge hh
  cases h1 : T.fSubEdge (T.leftVert e) (T.rightVert e) h with
  | top =>
    cases h2 : T.fEdge e h with
    | top => rfl
    | coe b =>
      have hb : (T.rightVert e).1 ≤ b := WithTop.coe_le_coe.mp (h2 ▸ hedge_ge)
      have := (hge_iff (b + 1) (by linarith)).mp (by rw [h1]; exact le_top)
      rw [h2, WithTop.coe_le_coe] at this; linarith
  | coe a =>
    cases h2 : T.fEdge e h with
    | top =>
      have ha : (T.rightVert e).1 ≤ a := WithTop.coe_le_coe.mp (h1 ▸ hsub_ge)
      have := (hge_iff (a + 1) (by linarith)).mpr (by rw [h2]; exact le_top)
      rw [h1, WithTop.coe_le_coe] at this; linarith
    | coe b =>
      have ha : (T.rightVert e).1 ≤ a := WithTop.coe_le_coe.mp (h1 ▸ hsub_ge)
      have hb : (T.rightVert e).1 ≤ b := WithTop.coe_le_coe.mp (h2 ▸ hedge_ge)
      have hab : a ≤ b := WithTop.coe_le_coe.mp (h2 ▸ (hge_iff a ha).mp (by rw [h1]))
      have hba : b ≤ a := WithTop.coe_le_coe.mp (h1 ▸ (hge_iff b hb).mpr (by rw [h2]))
      exact congrArg _ (le_antisymm hab hba)

/-- `gSubEdge` on the full edge `[leftVert e, rightVert e]` equals `T.gEdge e h` for `h ≥ T.maxY`.
-/
theorem gSubEdge_full {h : ℝ} (hh : T.maxY ≤ h) (e : Fin T.numEdges) :
    T.gSubEdge (T.leftVert e) (T.rightVert e) h = T.gEdge e h := by
  have hle_iff : ∀ x : ℝ, x ≤ (T.leftVert e).1 →
      (T.gSubEdge (T.leftVert e) (T.rightVert e) h ≤ (x : WithBot ℝ) ↔
        T.gEdge e h ≤ (x : WithBot ℝ)) := by
    intro x hx
    have hfE : (x : WithTop ℝ) ≤ T.fEdge e h :=
      (WithTop.coe_le_coe.mpr (hx.trans (T.leftVert_x_lt_rightVert_x e).le)).trans
        (T.rightVert_x_le_fEdge hh)
    have hfL : (x : WithTop ℝ) ≤ T.fPoint (T.leftVert e) h :=
      (WithTop.coe_le_coe.mpr hx).trans (T.le_fPoint hh)
    have hfR : (x : WithTop ℝ) ≤ T.fPoint (T.rightVert e) h :=
      (WithTop.coe_le_coe.mpr (hx.trans (T.leftVert_x_lt_rightVert_x e).le)).trans (T.le_fPoint hh)
    have h1 := T.fullyVisible_edge_iff_mem_gEdge_fEdge (i := e) (x := x) hh
    have h2 := T.fullyVisible_edge_iff_endpoints (i := e) (x := x) hh
    have h3 := T.visible_iff_mem_gPoint_fPoint (x := x) hh (T.leftVert_mem_graph e)
    have h4 := T.visible_iff_mem_gPoint_fPoint (x := x) hh (T.rightVert_mem_graph e)
    unfold gSubEdge
    rw [max_le_iff]
    tauto
  have hsub_le : T.gSubEdge (T.leftVert e) (T.rightVert e) h ≤ ((T.leftVert e).1 : WithBot ℝ) :=
    (hle_iff _ le_rfl).mpr (T.gEdge_le_leftVert_x hh)
  have hedge_le : T.gEdge e h ≤ ((T.leftVert e).1 : WithBot ℝ) := T.gEdge_le_leftVert_x hh
  cases h1 : T.gSubEdge (T.leftVert e) (T.rightVert e) h with
  | bot =>
    cases h2 : T.gEdge e h with
    | bot => rfl
    | coe b =>
      have hb : b ≤ (T.leftVert e).1 := WithBot.coe_le_coe.mp (h2 ▸ hedge_le)
      have := (hle_iff (b - 1) (by linarith)).mp (by rw [h1]; exact bot_le)
      rw [h2, WithBot.coe_le_coe] at this; linarith
  | coe a =>
    cases h2 : T.gEdge e h with
    | bot =>
      have ha : a ≤ (T.leftVert e).1 := WithBot.coe_le_coe.mp (h1 ▸ hsub_le)
      have := (hle_iff (a - 1) (by linarith)).mpr (by rw [h2]; exact bot_le)
      rw [h1, WithBot.coe_le_coe] at this; linarith
    | coe b =>
      have ha : a ≤ (T.leftVert e).1 := WithBot.coe_le_coe.mp (h1 ▸ hsub_le)
      have hb : b ≤ (T.leftVert e).1 := WithBot.coe_le_coe.mp (h2 ▸ hedge_le)
      have hba : b ≤ a := WithBot.coe_le_coe.mp (h2 ▸ (hle_iff a ha).mp (by rw [h1]))
      have hab : a ≤ b := WithBot.coe_le_coe.mp (h1 ▸ (hle_iff b hb).mpr (by rw [h2]))
      exact congrArg _ (le_antisymm hab hba)

/-- Every point `p ∈ [a, b] ⊆ T.edgeSeg e` satisfies `T.fSubEdge a b h ≤ T.fPoint p h`. -/
theorem fSubEdge_le_fPoint {e : Fin T.numEdges} {a b p : ℝ × ℝ} {h : ℝ}
    (hh : T.maxY ≤ h) (ha : a ∈ T.edgeSeg e) (hb : b ∈ T.edgeSeg e) (hp : p ∈ T.edgeSeg e)
    (hap : a.1 ≤ p.1) (hpb : p.1 ≤ b.1) : T.fSubEdge a b h ≤ T.fPoint p h :=
  T.le_fPoint_on_subseg hh ha hb hp hap hpb (min_le_left _ _) (min_le_right _ _)

/-- Every point `p ∈ [a, b] ⊆ T.edgeSeg e` satisfies `T.gPoint p h ≤ T.gSubEdge a b h`. -/
theorem gPoint_le_gSubEdge {e : Fin T.numEdges} {a b p : ℝ × ℝ} {h : ℝ}
    (hh : T.maxY ≤ h) (ha : a ∈ T.edgeSeg e) (hb : b ∈ T.edgeSeg e) (hp : p ∈ T.edgeSeg e)
    (hap : a.1 ≤ p.1) (hpb : p.1 ≤ b.1) : T.gPoint p h ≤ T.gSubEdge a b h :=
  T.gPoint_le_on_subseg hh ha hb hp hap hpb (le_max_left _ _) (le_max_right _ _)

/-- Sharpness of `fSubEdge`: if `T.fSubEdge a b h < x` on a non-degenerate sub-segment
`a.1 < b.1`, then some interior point `p ∈ (a, b)` satisfies `T.fPoint p h < x`. -/
theorem exists_fPoint_lt_of_fSubEdge_lt {e : Fin T.numEdges} {a b : ℝ × ℝ} {h x : ℝ}
    (ha : a ∈ T.edgeSeg e) (hb : b ∈ T.edgeSeg e) (hab : a.1 < b.1)
    (hlt : T.fSubEdge a b h < (x : WithTop ℝ)) :
    ∃ p ∈ T.edgeSeg e, a.1 < p.1 ∧ p.1 < b.1 ∧ T.fPoint p h < (x : WithTop ℝ) := by
  have h1 : T.fPoint a h < (x : WithTop ℝ) ∨ T.fPoint b h < (x : WithTop ℝ) := min_lt_iff.mp hlt
  rcases h1 with ha_lt | hb_lt
  · have hnot : ¬ (x : WithTop ℝ) ≤ T.fPoint a h := ha_lt.not_ge
    rw [T.le_fPoint_iff] at hnot; push Not at hnot
    obtain ⟨v, hav, hay, hhit⟩ := hnot
    exact T.exists_fPoint_lt_on_open_subseg ha hb hab (Or.inl rfl) hav hay
      (WithTop.coe_lt_coe.mp hhit)
  · have hnot : ¬ (x : WithTop ℝ) ≤ T.fPoint b h := hb_lt.not_ge
    rw [T.le_fPoint_iff] at hnot; push Not at hnot
    obtain ⟨v, hbv, hby, hhit⟩ := hnot
    exact T.exists_fPoint_lt_on_open_subseg ha hb hab (Or.inr rfl) hbv hby
      (WithTop.coe_lt_coe.mp hhit)

/-- Sharpness of `gSubEdge`: if `x < T.gSubEdge a b h` on a non-degenerate sub-segment
`a.1 < b.1`, then some interior point `p ∈ (a, b)` satisfies `x < T.gPoint p h`. -/
theorem exists_gPoint_gt_of_lt_gSubEdge {e : Fin T.numEdges} {a b : ℝ × ℝ} {h x : ℝ}
    (ha : a ∈ T.edgeSeg e) (hb : b ∈ T.edgeSeg e) (hab : a.1 < b.1)
    (hlt : (x : WithBot ℝ) < T.gSubEdge a b h) :
    ∃ p ∈ T.edgeSeg e, a.1 < p.1 ∧ p.1 < b.1 ∧ (x : WithBot ℝ) < T.gPoint p h := by
  have h1 : (x : WithBot ℝ) < T.gPoint a h ∨ (x : WithBot ℝ) < T.gPoint b h := lt_max_iff.mp hlt
  rcases h1 with ha_lt | hb_lt
  · have hnot : ¬ T.gPoint a h ≤ (x : WithBot ℝ) := ha_lt.not_ge
    rw [T.gPoint_le_iff] at hnot; push Not at hnot
    obtain ⟨v, hva, hay, hhit⟩ := hnot
    exact T.exists_gPoint_gt_on_open_subseg ha hb hab (Or.inl rfl) hva hay
      (WithBot.coe_lt_coe.mp hhit)
  · have hnot : ¬ T.gPoint b h ≤ (x : WithBot ℝ) := hb_lt.not_ge
    rw [T.gPoint_le_iff] at hnot; push Not at hnot
    obtain ⟨v, hvb, hby, hhit⟩ := hnot
    exact T.exists_gPoint_gt_on_open_subseg ha hb hab (Or.inr rfl) hvb hby
      (WithBot.coe_lt_coe.mp hhit)

/-- Along an edge `e`, for `a, b ∈ T.edgeSeg e` with `a.1 ≤ b.1 < (T.rightVert e).1`,
`T.fPoint b h ≤ T.fPoint a h` (hence `T.fSubEdge a b h = T.fPoint b h`). -/
theorem fPoint_anti_of_lt_rightVert {e : Fin T.numEdges} {a b : ℝ × ℝ} {h : ℝ}
    (hh : T.maxY ≤ h) (ha : a ∈ T.edgeSeg e) (hb : b ∈ T.edgeSeg e)
    (hab : a.1 ≤ b.1) (hb_lt : b.1 < (T.rightVert e).1) :
    T.fPoint b h ≤ T.fPoint a h := by
  cases hfb : T.fPoint b h with
  | top =>
    rw [top_le_iff]
    by_contra hne
    cases hfa : T.fPoint a h with
    | top => exact hne hfa
    | coe fx =>
      have hnot : ¬ ((fx + 1 : ℝ) : WithTop ℝ) ≤ T.fPoint a h := by
        rw [hfa]; exact (WithTop.coe_lt_coe.mpr (by linarith)).not_ge
      rw [T.le_fPoint_iff] at hnot; push Not at hnot
      obtain ⟨v, hav, hay, _⟩ := hnot
      have hbv : b.1 < (T.verts v).1 := hb_lt.trans_le (T.rightVert_x_le_of_edge_lt ha hav)
      have hnot_b : (T.verts v).2 ≤ b.2 := by
        by_contra hby
        have hle := T.fPoint_le_rayHitX (h := h) hbv (not_le.mp hby)
        rw [hfb] at hle; simp at hle
      have hrv_y : (T.rightVert e).2 ≤ b.2 := by
        by_contra hgt
        have hle := T.fPoint_le_rayHitX (h := h) (j := T.rightIdx e)
          (by rw [← T.rightVert_eq]; exact hb_lt)
          (by rw [← T.rightVert_eq]; exact not_le.mp hgt)
        rw [hfb] at hle; simp at hle
      have ha' := (T.mem_edgeSeg_iff e a).mp ha
      have hb' := (T.mem_edgeSeg_iff e b).mp hb
      have hslope_nonpos : T.edgeSlope e ≤ 0 := by
        have h1 : (T.rightVert e).2 - b.2 = T.edgeSlope e * ((T.rightVert e).1 - b.1) := by
          rw [hb'.2.2, ← T.edgeLine_right e, T.edgeLine_eq, T.edgeLine_eq]; ring
        nlinarith [sub_pos.mpr hb_lt]
      have hba_y : b.2 ≤ a.2 := by
        have h1 : b.2 - a.2 = T.edgeSlope e * (b.1 - a.1) := by
          rw [ha'.2.2, hb'.2.2, T.edgeLine_eq, T.edgeLine_eq]; ring
        nlinarith [sub_nonneg.mpr hab]
      linarith
  | coe x =>
    have hbx : b.1 ≤ x := WithTop.coe_le_coe.mp (hfb ▸ T.le_fPoint hh)
    have hvb : T.Visible (x, h) b :=
      (T.visible_right_iff_le_fPoint hh (T.edgeSeg_subset_graph e hb) hbx).mpr (by rw [hfb])
    have hva : T.Visible (x, h) a := by
      rcases (hab.trans hbx).eq_or_lt with hax | hax
      · rw [← hax]; exact T.visible_vertical_of_maxY hh (T.edgeSeg_subset_graph e ha)
      · rw [T.visible_altitude_iff_right hh (T.edgeSeg_subset_graph e ha) hax]
        intro j haj hjx
        have hjb : b.1 < (T.verts j).1 := hb_lt.trans_le (T.rightVert_x_le_of_edge_lt ha haj)
        have hbx_lt : b.1 < x := hjb.trans_le hjx
        have hv_j := (T.visible_altitude_iff_right hh (T.edgeSeg_subset_graph e hb) hbx_lt).mp
          hvb j hjb hjx
        have hrv_le_x : (T.rightVert e).1 ≤ x := (T.rightVert_x_le_of_edge_lt ha haj).trans hjx
        have hv_rv := (T.visible_altitude_iff_right hh (T.edgeSeg_subset_graph e hb) hbx_lt).mp
          hvb (T.rightIdx e) (by rw [← T.rightVert_eq]; exact hb_lt)
          (by rw [← T.rightVert_eq]; exact hrv_le_x)
        rw [← T.rightVert_eq] at hv_rv
        have ha' := (T.mem_edgeSeg_iff e a).mp ha
        have hb' := (T.mem_edgeSeg_iff e b).mp hb
        have hdx_rb : 0 < (T.rightVert e).1 - b.1 := sub_pos.mpr hb_lt
        have hb_below : (b.2 - a.2) * (x - a.1) ≤ (h - a.2) * (b.1 - a.1) := by
          have hcol : ((T.rightVert e).2 - b.2) * (b.1 - a.1) =
              (b.2 - a.2) * ((T.rightVert e).1 - b.1) := by
            rw [ha'.2.2, hb'.2.2, ← T.edgeLine_right e, T.edgeLine_eq, T.edgeLine_eq,
              T.edgeLine_eq]; ring
          have h1 : (b.2 - a.2) * (x - b.1) * ((T.rightVert e).1 - b.1) ≤
              (h - b.2) * (b.1 - a.1) * ((T.rightVert e).1 - b.1) := by
            have h2 := mul_le_mul_of_nonneg_right hv_rv (sub_nonneg.mpr hab)
            linear_combination h2 - (x - b.1) * hcol
          have h3 : (b.2 - a.2) * (x - b.1) ≤ (h - b.2) * (b.1 - a.1) :=
            le_of_mul_le_mul_right h1 hdx_rb
          linarith
        have hxj_nn : 0 ≤ x - (T.verts j).1 := sub_nonneg.mpr hjx
        have hxb_pos : 0 < x - b.1 := sub_pos.mpr hbx_lt
        have hident : (x - b.1) * (((T.verts j).2 - a.2) * (x - a.1) -
              (h - a.2) * ((T.verts j).1 - a.1)) =
            (x - a.1) * (((T.verts j).2 - b.2) * (x - b.1) - (h - b.2) * ((T.verts j).1 - b.1)) +
            (x - (T.verts j).1) * ((b.2 - a.2) * (x - a.1) - (h - a.2) * (b.1 - a.1)) := by ring
        have hle0 : (x - b.1) * (((T.verts j).2 - a.2) * (x - a.1) -
            (h - a.2) * ((T.verts j).1 - a.1)) ≤ 0 := by
          rw [hident]
          have h1 : ((T.verts j).2 - b.2) * (x - b.1) - (h - b.2) * ((T.verts j).1 - b.1) ≤ 0 := by
            linarith
          have h2 : (b.2 - a.2) * (x - a.1) - (h - a.2) * (b.1 - a.1) ≤ 0 := by linarith
          nlinarith [sub_pos.mpr hax]
        linarith [nonpos_of_mul_nonpos_right hle0 hxb_pos]
    exact (T.visible_right_iff_le_fPoint hh (T.edgeSeg_subset_graph e ha) (hab.trans hbx)).mp hva

/-- Symmetric monotonicity: for `a, b ∈ T.edgeSeg e` with `(T.leftVert e).1 < a.1 ≤ b.1`,
`T.gPoint b h ≤ T.gPoint a h` (hence `T.gSubEdge a b h = T.gPoint a h`). -/
theorem gPoint_anti_of_leftVert_lt {e : Fin T.numEdges} {a b : ℝ × ℝ} {h : ℝ}
    (hh : T.maxY ≤ h) (ha : a ∈ T.edgeSeg e) (hb : b ∈ T.edgeSeg e)
    (ha_gt : (T.leftVert e).1 < a.1) (hab : a.1 ≤ b.1) :
    T.gPoint b h ≤ T.gPoint a h := by
  cases hga : T.gPoint a h with
  | bot =>
    rw [le_bot_iff]
    by_contra hne
    cases hgb : T.gPoint b h with
    | bot => exact hne hgb
    | coe gx =>
      have hnot : ¬ T.gPoint b h ≤ ((gx - 1 : ℝ) : WithBot ℝ) := by
        rw [hgb]; exact (WithBot.coe_lt_coe.mpr (by linarith)).not_ge
      rw [T.gPoint_le_iff] at hnot; push Not at hnot
      obtain ⟨v, hvb, hby, _⟩ := hnot
      have hva : (T.verts v).1 < a.1 := by
        have hb' := (T.mem_edgeSeg_iff e b).mp hb
        rcases le_or_gt v.val e.val with hvle | hvgt
        · have : (T.verts v).1 ≤ (T.leftVert e).1 := by
            rw [T.leftVert_eq]; exact T.verts_x_le hvle
          exact this.trans_lt ha_gt
        · exfalso
          have : (T.rightVert e).1 ≤ (T.verts v).1 := by
            rw [T.rightVert_eq]; exact T.verts_x_le (by change e.val + 1 ≤ v.val; omega)
          linarith [hb'.2.1]
      have hnot_a : (T.verts v).2 ≤ a.2 := by
        by_contra hay
        have hge := T.rayHitX_le_gPoint (h := h) hva (not_le.mp hay)
        rw [hga] at hge; simp at hge
      have hlv_y : (T.leftVert e).2 ≤ a.2 := by
        by_contra hgt
        have hge := T.rayHitX_le_gPoint (h := h) (j := T.leftIdx e)
          (by rw [← T.leftVert_eq]; exact ha_gt)
          (by rw [← T.leftVert_eq]; exact not_le.mp hgt)
        rw [hga] at hge; simp at hge
      have ha' := (T.mem_edgeSeg_iff e a).mp ha
      have hb' := (T.mem_edgeSeg_iff e b).mp hb
      have hslope_nonneg : 0 ≤ T.edgeSlope e := by
        have h1 : a.2 - (T.leftVert e).2 = T.edgeSlope e * (a.1 - (T.leftVert e).1) := by
          rw [ha'.2.2, T.edgeLine_eq]; ring
        nlinarith [sub_pos.mpr ha_gt]
      have hab_y : a.2 ≤ b.2 := by
        have h1 : b.2 - a.2 = T.edgeSlope e * (b.1 - a.1) := by
          rw [ha'.2.2, hb'.2.2, T.edgeLine_eq, T.edgeLine_eq]; ring
        nlinarith [sub_nonneg.mpr hab]
      linarith
  | coe x =>
    have hxa : x ≤ a.1 := WithBot.coe_le_coe.mp (hga ▸ T.gPoint_le hh)
    have hva : T.Visible (x, h) a :=
      (T.visible_left_iff_gPoint_le hh (T.edgeSeg_subset_graph e ha) hxa).mpr (by rw [hga])
    have hvb : T.Visible (x, h) b := by
      rcases (hxa.trans hab).eq_or_lt with hxb | hxb
      · rw [hxb]; exact T.visible_vertical_of_maxY hh (T.edgeSeg_subset_graph e hb)
      · rw [T.visible_altitude_iff_left hh (T.edgeSeg_subset_graph e hb) hxb]
        intro j hxj hjb
        have hja : (T.verts j).1 < a.1 := by
          have hb' := (T.mem_edgeSeg_iff e b).mp hb
          rcases le_or_gt j.val e.val with hjle | hjgt
          · have : (T.verts j).1 ≤ (T.leftVert e).1 := by
              rw [T.leftVert_eq]; exact T.verts_x_le hjle
            exact this.trans_lt ha_gt
          · exfalso
            have : (T.rightVert e).1 ≤ (T.verts j).1 := by
              rw [T.rightVert_eq]; exact T.verts_x_le (by change e.val + 1 ≤ j.val; omega)
            linarith [hb'.2.1]
        have hxa_lt : x < a.1 := hxj.trans_lt hja
        have hv_j := (T.visible_altitude_iff_left hh (T.edgeSeg_subset_graph e ha) hxa_lt).mp
          hva j hxj hja
        have hx_lv : x ≤ (T.leftVert e).1 := by
          have hb' := (T.mem_edgeSeg_iff e b).mp hb
          rcases le_or_gt j.val e.val with hjle | hjgt
          · exact hxj.trans (by rw [T.leftVert_eq]; exact T.verts_x_le hjle)
          · exfalso
            have : (T.rightVert e).1 ≤ (T.verts j).1 := by
              rw [T.rightVert_eq]; exact T.verts_x_le (by change e.val + 1 ≤ j.val; omega)
            linarith [hb'.2.1]
        have hv_lv := (T.visible_altitude_iff_left hh (T.edgeSeg_subset_graph e ha) hxa_lt).mp
          hva (T.leftIdx e) (by rw [← T.leftVert_eq]; exact hx_lv)
          (by rw [← T.leftVert_eq]; exact ha_gt)
        rw [← T.leftVert_eq] at hv_lv
        have ha' := (T.mem_edgeSeg_iff e a).mp ha
        have hb' := (T.mem_edgeSeg_iff e b).mp hb
        have hdx_al : 0 < a.1 - (T.leftVert e).1 := sub_pos.mpr ha_gt
        have ha_below : (a.2 - b.2) * (b.1 - x) ≤ (h - b.2) * (b.1 - a.1) := by
          have hcol : (a.2 - (T.leftVert e).2) * (b.1 - a.1) =
              (b.2 - a.2) * (a.1 - (T.leftVert e).1) := by
            rw [ha'.2.2, hb'.2.2, T.edgeLine_eq, T.edgeLine_eq]; ring
          have hv_lv' : ((T.leftVert e).2 - a.2) * (a.1 - x) ≤
              (h - a.2) * (a.1 - (T.leftVert e).1) := by linarith
          have h1 : (a.2 - b.2) * (a.1 - x) * (a.1 - (T.leftVert e).1) ≤
              (h - a.2) * (b.1 - a.1) * (a.1 - (T.leftVert e).1) := by
            have h2 := mul_le_mul_of_nonneg_right hv_lv' (sub_nonneg.mpr hab)
            linear_combination h2 + (a.1 - x) * hcol
          have h3 : (a.2 - b.2) * (a.1 - x) ≤ (h - a.2) * (b.1 - a.1) :=
            le_of_mul_le_mul_right h1 hdx_al
          linarith
        have hjx_nn : 0 ≤ (T.verts j).1 - x := sub_nonneg.mpr hxj
        have hax_pos : 0 < a.1 - x := sub_pos.mpr hxa_lt
        have hident : (a.1 - x) * (((T.verts j).2 - h) * (b.1 - x) -
              (b.2 - h) * ((T.verts j).1 - x)) =
            (b.1 - x) * (((T.verts j).2 - h) * (a.1 - x) - (a.2 - h) * ((T.verts j).1 - x)) +
            ((T.verts j).1 - x) * ((a.2 - b.2) * (b.1 - x) - (h - b.2) * (b.1 - a.1)) := by ring
        have hle0 : (a.1 - x) * (((T.verts j).2 - h) * (b.1 - x) -
            (b.2 - h) * ((T.verts j).1 - x)) ≤ 0 := by
          rw [hident]
          have h1 : ((T.verts j).2 - h) * (a.1 - x) - (a.2 - h) * ((T.verts j).1 - x) ≤ 0 := by
            linarith
          have h2 : (a.2 - b.2) * (b.1 - x) - (h - b.2) * (b.1 - a.1) ≤ 0 := by linarith
          nlinarith [sub_pos.mpr hxb]
        linarith [nonpos_of_mul_nonpos_right hle0 hax_pos]
    exact (T.visible_left_iff_gPoint_le hh (T.edgeSeg_subset_graph e hb) (hxa.trans hab)).mp hvb

/-- When `b.1 < (T.rightVert e).1`, `T.fSubEdge a b h = T.fPoint b h`. -/
theorem fSubEdge_eq_fPoint_of_lt {e : Fin T.numEdges} {a b : ℝ × ℝ} {h : ℝ}
    (hh : T.maxY ≤ h) (ha : a ∈ T.edgeSeg e) (hb : b ∈ T.edgeSeg e)
    (hab : a.1 ≤ b.1) (hb_lt : b.1 < (T.rightVert e).1) :
    T.fSubEdge a b h = T.fPoint b h :=
  min_eq_right (T.fPoint_anti_of_lt_rightVert hh ha hb hab hb_lt)

/-- When `(T.leftVert e).1 < a.1`, `T.gSubEdge a b h = T.gPoint a h`. -/
theorem gSubEdge_eq_gPoint_of_gt {e : Fin T.numEdges} {a b : ℝ × ℝ} {h : ℝ}
    (hh : T.maxY ≤ h) (ha : a ∈ T.edgeSeg e) (hb : b ∈ T.edgeSeg e)
    (ha_gt : (T.leftVert e).1 < a.1) (hab : a.1 ≤ b.1) :
    T.gSubEdge a b h = T.gPoint a h :=
  max_eq_left (T.gPoint_anti_of_leftVert_lt hh ha hb ha_gt hab)

/-- When `b = T.rightVert e` and `a.1 < b.1`, `T.fSubEdge a b h = T.fEdge e h`. -/
theorem fSubEdge_eq_fEdge_of_rightVert {e : Fin T.numEdges} {a : ℝ × ℝ} {h : ℝ}
    (hh : T.maxY ≤ h) (ha : a ∈ T.edgeSeg e) (ha_lt : a.1 < (T.rightVert e).1) :
    T.fSubEdge a (T.rightVert e) h = T.fEdge e h := by
  rw [← T.fSubEdge_full hh e]
  have ha' := (T.mem_edgeSeg_iff e a).mp ha
  unfold fSubEdge
  apply le_antisymm
  · exact le_min ((min_le_left _ _).trans (T.fPoint_anti_of_lt_rightVert hh
      (T.leftVert_mem_edgeSeg e) ha ha'.1 ha_lt)) (min_le_right _ _)
  · exact le_min (T.fSubEdge_le_fPoint hh (T.leftVert_mem_edgeSeg e) (T.rightVert_mem_edgeSeg e) ha
      ha'.1 ha'.2.1) (min_le_right _ _)

/-- When `a = T.leftVert e` and `a.1 < b.1`, `T.gSubEdge a b h = T.gEdge e h`. -/
theorem gSubEdge_eq_gEdge_of_leftVert {e : Fin T.numEdges} {b : ℝ × ℝ} {h : ℝ}
    (hh : T.maxY ≤ h) (hb : b ∈ T.edgeSeg e) (hb_gt : (T.leftVert e).1 < b.1) :
    T.gSubEdge (T.leftVert e) b h = T.gEdge e h := by
  rw [← T.gSubEdge_full hh e]
  have hb' := (T.mem_edgeSeg_iff e b).mp hb
  unfold gSubEdge
  apply le_antisymm
  · exact max_le (le_max_left _ _) (T.gPoint_le_gSubEdge hh (T.leftVert_mem_edgeSeg e)
      (T.rightVert_mem_edgeSeg e) hb hb'.1 hb'.2.1)
  · exact max_le (le_max_left _ _) ((T.gPoint_anti_of_leftVert_lt hh hb
      (T.rightVert_mem_edgeSeg e) hb_gt hb'.2.1).trans (le_max_right _ _))

/-! ### Lemma 12: Recursive necessary condition on guard locations -/

/-- **Lemma 12** (`lem:ATC_even.guard_location_necessary_recursive`, `main.tex:741-750`):
Suppose $k$ guards `u : Fin k → ℝ` in nondecreasing order on $L(h)$ ($h \ge y(T)$) cover $T$,
and `1 ≤ i` with `2 * i < k`. Let `S` be the portion of $T$ not covered by the $i$ leftmost
guards $u_0, \dots, u_{i-1}$ and $i$ rightmost guards $u_{k-i}, \dots, u_{k-1}$. Then:
- (a) every point `p ∈ S` satisfies `(u ⟨i, _⟩ : WithTop ℝ) ≤ T.fPoint p h` (and every uncovered
  edge sub-segment `(a, b) ⊆ S` satisfies `(u ⟨i, _⟩ : WithTop ℝ) ≤ T.fSubEdge a b h`);
- (b) every point `q ∈ S` satisfies `T.gPoint q h ≤ (u ⟨k - i - 1, _⟩ : WithBot ℝ)` (and every
  uncovered edge sub-segment `(a, b) ⊆ S` satisfies `T.gSubEdge a b h ≤ u ⟨k - i - 1, _⟩`). -/
theorem guard_location_necessary_recursive {k i : ℕ} {h : ℝ} (hh : T.maxY ≤ h)
    (_hi1 : 1 ≤ i) (hik : 2 * i < k) {u : Fin k → ℝ} (hmono : Monotone u)
    (hcov : T.Covers (Finset.univ.image (fun j : Fin k => (u j, h)))) :
    let S : Set (ℝ × ℝ) := T.graph \ ⋃ j : Fin k,
      if j.val < i ∨ k - i ≤ j.val then T.visSet (u j, h) else ∅
    (∀ p ∈ S, ((u ⟨i, by omega⟩ : ℝ) : WithTop ℝ) ≤ T.fPoint p h) ∧
    (∀ q ∈ S, T.gPoint q h ≤ ((u ⟨k - i - 1, by omega⟩ : ℝ) : WithBot ℝ)) ∧
    (∀ (e : Fin T.numEdges) (a b : ℝ × ℝ), a ∈ T.edgeSeg e → b ∈ T.edgeSeg e → a.1 < b.1 →
      (∀ p ∈ T.edgeSeg e, a.1 < p.1 → p.1 < b.1 → p ∈ S) →
      ((u ⟨i, by omega⟩ : ℝ) : WithTop ℝ) ≤ T.fSubEdge a b h ∧
      T.gSubEdge a b h ≤ ((u ⟨k - i - 1, by omega⟩ : ℝ) : WithBot ℝ)) := by
  intro S
  have hpoint : ∀ p ∈ S,
      ((u ⟨i, by omega⟩ : ℝ) : WithTop ℝ) ≤ T.fPoint p h ∧
      T.gPoint p h ≤ ((u ⟨k - i - 1, by omega⟩ : ℝ) : WithBot ℝ) := by
    intro p hp
    obtain ⟨hpg, hp_not⟩ := hp
    obtain ⟨w, hw, hvis⟩ := (T.covers_iff _).mp hcov p hpg
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hw
    have hj_mid : i ≤ j.val ∧ j.val ≤ k - i - 1 := by
      by_contra hnot
      have hor : j.val < i ∨ k - i ≤ j.val := by omega
      apply hp_not
      refine Set.mem_iUnion.mpr ⟨j, ?_⟩
      simp only [hor, ↓reduceIte]
      exact (T.mem_visSet_iff _ _).mpr hvis
    have ⟨hg, hf⟩ := (T.visible_iff_mem_gPoint_fPoint hh hpg).mp hvis
    have hle1 : u ⟨i, by omega⟩ ≤ u j := hmono (Fin.mk_le_mk.mpr hj_mid.1)
    have hle2 : u j ≤ u ⟨k - i - 1, by omega⟩ := hmono (Fin.mk_le_mk.mpr hj_mid.2)
    exact ⟨(WithTop.coe_le_coe.mpr hle1).trans hf, hg.trans (WithBot.coe_le_coe.mpr hle2)⟩
  refine ⟨fun p hp => (hpoint p hp).1, fun q hq => (hpoint q hq).2,
    fun e a b ha hb hab hsub => ⟨?_, ?_⟩⟩
  · by_contra hlt
    obtain ⟨p, hpe, hpa, hpb, hfp⟩ := T.exists_fPoint_lt_of_fSubEdge_lt ha hb hab (not_le.mp hlt)
    exact hfp.not_ge (hpoint p (hsub p hpe hpa hpb)).1
  · by_contra hlt
    obtain ⟨p, hpe, hpa, hpb, hgp⟩ := T.exists_gPoint_gt_of_lt_gSubEdge ha hb hab (not_le.mp hlt)
    exact hgp.not_ge (hpoint p (hsub p hpe hpa hpb)).2

/-! ### Edge visibility cuts `leftVisCut` / `rightVisCut` -/

/-- The left boundary point of `T.visSet (fx, h) ∩ T.edgeSeg e` when `fx < (T.leftVert e).1`:
returns `T.leftVert e` if `e` is fully visible from `(fx, h)`, `T.rightVert e` if `T.rightVert e`
is not visible, and otherwise the exact shadow hit point `p ∈ T.edgeSeg e`. -/
noncomputable def leftVisCut (e : Fin T.numEdges) (fx h : ℝ) : ℝ × ℝ := by
  classical
  exact
    if T.FullyVisible (T.edgeSeg e) (fx, h) then T.leftVert e
    else if ¬ T.Visible (fx, h) (T.rightVert e) then T.rightVert e
    else
      let S : Finset (Fin T.n) := Finset.univ.filter (fun w => fx < (T.verts w).1 ∧ w.val ≤ e.val)
      if hS : S.Nonempty then
        let m := argMaxMinIdx S hS (fun w => segSlope (fx, h) (T.verts w))
        shadowHitPoint fx h (segSlope (fx, h) (T.verts m)) (T.leftVert e) (T.rightVert e)
      else T.leftVert e

/-- The right boundary point of `T.visSet (gx, h) ∩ T.edgeSeg e` when `(T.rightVert e).1 < gx`:
returns `T.rightVert e` if `e` is fully visible from `(gx, h)`, `T.leftVert e` if `T.leftVert e`
is not visible, and otherwise the exact shadow hit point `p ∈ T.edgeSeg e`. -/
noncomputable def rightVisCut (e : Fin T.numEdges) (gx h : ℝ) : ℝ × ℝ := by
  classical
  exact
    if T.FullyVisible (T.edgeSeg e) (gx, h) then T.rightVert e
    else if ¬ T.Visible (gx, h) (T.leftVert e) then T.leftVert e
    else
      let S : Finset (Fin T.n) :=
        Finset.univ.filter (fun w => (T.verts w).1 < gx ∧ e.val + 1 ≤ w.val)
      if hS : S.Nonempty then
        let m := argMaxMaxIdx S hS (fun w => revSlope (gx, h) (T.verts w))
        let M := -revSlope (gx, h) (T.verts m)
        let a := T.leftVert e
        let b := T.rightVert e
        let da := a.2 - (h + M * (a.1 - gx))
        let db := (h + M * (b.1 - gx)) - b.2
        let t := da / (da + db)
        (a.1 + t * (b.1 - a.1), a.2 + t * (b.2 - a.2))
      else T.rightVert e

/-- Exact characterization of `leftVisCut` for an edge strictly right of `(fx, h)`:
`leftVisCut ∈ T.edgeSeg e`; every `p ∈ T.edgeSeg e` with `(leftVisCut).1 ≤ p.1` (when
`T.Visible (fx, h) (T.rightVert e)`) or `(leftVisCut).1 < p.1` is visible from `(fx, h)`, and
every `p ∈ T.edgeSeg e` with `(T.leftVert e).1 < p.1 < (leftVisCut).1` is NOT visible. -/
theorem leftVisCut_spec {e : Fin T.numEdges} {fx h : ℝ} (hh : T.maxY ≤ h)
    (hfx : fx < (T.leftVert e).1) :
    T.leftVisCut e fx h ∈ T.edgeSeg e ∧
    (∀ p ∈ T.edgeSeg e, (T.leftVisCut e fx h).1 < p.1 → T.Visible (fx, h) p) ∧
    (T.Visible (fx, h) (T.rightVert e) →
      ∀ p ∈ T.edgeSeg e, (T.leftVisCut e fx h).1 ≤ p.1 → T.Visible (fx, h) p) ∧
    (∀ p ∈ T.edgeSeg e, (T.leftVert e).1 < p.1 → p.1 < (T.leftVisCut e fx h).1 →
      ¬ T.Visible (fx, h) p) := by
  classical
  unfold leftVisCut
  by_cases hfv : T.FullyVisible (T.edgeSeg e) (fx, h)
  · simp only [hfv, ↓reduceIte]
    exact ⟨T.leftVert_mem_edgeSeg e,
      fun p hp _ => (T.fullyVisible_iff _ _).mp hfv p hp,
      fun _ p hp _ => (T.fullyVisible_iff _ _).mp hfv p hp,
      fun _ _ h1 h2 => (h1.trans h2 |> lt_irrefl _).elim⟩
  · simp only [hfv, ↓reduceIte]
    by_cases hrv : T.Visible (fx, h) (T.rightVert e)
    · simp only [hrv, not_true_eq_false, ↓reduceIte]
      have hnotL : ¬ T.Visible (fx, h) (T.leftVert e) := fun hLv =>
        hfv ((T.fullyVisible_edge_iff_endpoints hh).mpr ⟨hLv, hrv⟩)
      set S : Finset (Fin T.n) := Finset.univ.filter (fun w => fx < (T.verts w).1 ∧ w.val ≤ e.val)
      have hS : S.Nonempty := ⟨T.leftIdx e, by
        simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨by rw [← T.leftVert_eq]; exact hfx, le_rfl⟩⟩
      simp only [hS, ↓reduceDIte]
      set m := argMaxMinIdx S hS (fun w => segSlope (fx, h) (T.verts w))
      set M := segSlope (fx, h) (T.verts m)
      have hm_prop : fx < (T.verts m).1 ∧ m.val ≤ e.val :=
        (Finset.mem_filter.mp (argMaxMinIdx_mem S hS _)).2
      have hvis_iff : ∀ p ∈ T.edgeSeg e, T.Visible (fx, h) p ↔ M ≤ segSlope (fx, h) p := by
        intro p hp
        have hp' := (T.mem_edgeSeg_iff e p).mp hp
        rw [T.visible_right_of_guard_iff_slope hh (T.edgeSeg_subset_graph e hp)
          (hfx.trans_le hp'.1)]
        constructor
        · intro hall
          rcases lt_or_eq_of_le hm_prop.2 with hmlt | hmeq
          · have h1 : (T.verts m).1 < (T.leftVert e).1 := by
              rw [T.leftVert_eq]; exact T.verts_x_lt hmlt
            exact hall m hm_prop.1 (h1.trans_le hp'.1)
          · rcases hp'.1.eq_or_lt with hpeq | hplt
            · have hm_eq : m = T.leftIdx e := Fin.ext hmeq
              have hpm : p = T.verts m := T.eq_of_mem_graph_of_fst_eq
                (T.edgeSeg_subset_graph e hp) (T.vert_mem_graph m)
                (by rw [← hpeq, hm_eq, ← T.leftVert_eq])
              rw [hpm]
            · have hm_eq : m = T.leftIdx e := Fin.ext hmeq
              have : (T.verts m).1 = (T.leftVert e).1 := by rw [hm_eq, ← T.leftVert_eq]
              exact hall m hm_prop.1 (by linarith)
        · intro hle j hj1 hj2
          have hj_le : j.val ≤ e.val := by
            by_contra hgt
            have : (T.rightVert e).1 ≤ (T.verts j).1 := by
              rw [T.rightVert_eq]; exact T.verts_x_le (by change e.val + 1 ≤ j.val; omega)
            linarith [hp'.2.1]
          exact (argMaxMinIdx_ge S hS (fun w => segSlope (fx, h) (T.verts w))
            (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj1, hj_le⟩)).trans hle
      have hM_gt : segSlope (fx, h) (T.leftVert e) < M :=
        lt_of_not_ge fun hle => hnotL ((hvis_iff _ (T.leftVert_mem_edgeSeg e)).mpr hle)
      have hM_le : M ≤ segSlope (fx, h) (T.rightVert e) :=
        (hvis_iff _ (T.rightVert_mem_edgeSeg e)).mp hrv
      have ha_lt : (T.leftVert e).2 < h + M * ((T.leftVert e).1 - fx) := by
        rw [segSlope_eq, div_lt_iff₀ (sub_pos.mpr hfx)] at hM_gt; linarith
      have hb_ge : h + M * ((T.rightVert e).1 - fx) ≤ (T.rightVert e).2 := by
        rw [segSlope_eq, le_div_iff₀
          (sub_pos.mpr (hfx.trans (T.leftVert_x_lt_rightVert_x e)))] at hM_le
        linarith
      have hsh := T.shadowHitPoint_spec (e := e) (u_x := fx) (h := h) (M := M) ha_lt hb_ge
      have hge_vis : ∀ p ∈ T.edgeSeg e,
          (shadowHitPoint fx h M (T.leftVert e) (T.rightVert e)).1 ≤ p.1 →
          T.Visible (fx, h) p := fun p hp hle => by
        rw [hvis_iff p hp]
        have hp' := (T.mem_edgeSeg_iff e p).mp hp
        rw [segSlope_eq, le_div_iff₀ (sub_pos.mpr (hfx.trans_le hp'.1))]
        linarith [hsh.2.2.2.2.2 p hp hle]
      refine ⟨hsh.1, fun p hp hlt => hge_vis p hp hlt.le, fun _ => hge_vis,
        fun p hp _ hlt hvis => ?_⟩
      have hle := (hvis_iff p hp).mp hvis
      have hp' := (T.mem_edgeSeg_iff e p).mp hp
      rw [segSlope_eq, le_div_iff₀ (sub_pos.mpr (hfx.trans_le hp'.1))] at hle
      linarith [hsh.2.2.2.2.1 p hp hlt]
    · simp only [hrv, not_false_eq_true, ↓reduceIte]
      refine ⟨T.rightVert_mem_edgeSeg e,
        fun p hp hgt => ((T.mem_edgeSeg_iff e p).mp hp).2.1.not_gt hgt |>.elim,
        fun hv => hv.elim,
        fun p hp hLp hpR hvis => ?_⟩
      rw [T.visible_right_of_guard_iff_slope hh
        (T.edgeSeg_subset_graph e (T.rightVert_mem_edgeSeg e))
        (hfx.trans (T.leftVert_x_lt_rightVert_x e))] at hrv
      push Not at hrv
      obtain ⟨j, hj1, hj2, hj_gt⟩ := hrv
      have hj_le : j.val ≤ e.val := by
        by_contra hgt
        have : (T.rightVert e).1 ≤ (T.verts j).1 := by
          rw [T.rightVert_eq]; exact T.verts_x_le (by change e.val + 1 ≤ j.val; omega)
        linarith
      have hjp : (T.verts j).1 < p.1 :=
        (by rw [T.leftVert_eq]; exact T.verts_x_le hj_le :
          (T.verts j).1 ≤ (T.leftVert e).1).trans_lt hLp
      have hp_vis := (T.visible_right_of_guard_iff_slope hh (T.edgeSeg_subset_graph e hp)
        (hfx.trans hLp)).mp hvis
      have hjp_le : segSlope (fx, h) (T.verts j) ≤ segSlope (fx, h) p := hp_vis j hj1 hjp
      have hLp_le : segSlope (fx, h) (T.leftVert e) ≤ segSlope (fx, h) p := by
        rw [T.leftVert_eq]
        exact hp_vis (T.leftIdx e) (by rw [← T.leftVert_eq]; exact hfx)
          (by rw [← T.leftVert_eq]; exact hLp)
      have hp' := (T.mem_edgeSeg_iff e p).mp hp
      have hdxL : 0 < (T.leftVert e).1 - fx := sub_pos.mpr hfx
      have hdxp : 0 < p.1 - fx := sub_pos.mpr (hfx.trans hLp)
      have hdxR : 0 < (T.rightVert e).1 - fx :=
        sub_pos.mpr (hfx.trans (T.leftVert_x_lt_rightVert_x e))
      have h1 : ((T.leftVert e).2 - h) * (p.1 - fx) ≤ (p.2 - h) * ((T.leftVert e).1 - fx) := by
        rw [segSlope_eq, segSlope_eq, div_le_div_iff₀ hdxL hdxp] at hLp_le; exact hLp_le
      have hcol1 : ((T.rightVert e).1 - (T.leftVert e).1) *
          ((p.2 - h) * ((T.leftVert e).1 - fx) - ((T.leftVert e).2 - h) * (p.1 - fx)) =
          (p.1 - (T.leftVert e).1) *
          (((T.rightVert e).2 - h) * ((T.leftVert e).1 - fx) -
            ((T.leftVert e).2 - h) * ((T.rightVert e).1 - fx)) := by
        rw [hp'.2.2, ← T.edgeLine_right e, T.edgeLine_eq, T.edgeLine_eq]; ring
      have hcol2 : ((T.rightVert e).1 - (T.leftVert e).1) *
          (((T.rightVert e).2 - h) * (p.1 - fx) - (p.2 - h) * ((T.rightVert e).1 - fx)) =
          ((T.rightVert e).1 - p.1) *
          (((T.rightVert e).2 - h) * ((T.leftVert e).1 - fx) -
            ((T.leftVert e).2 - h) * ((T.rightVert e).1 - fx)) := by
        rw [hp'.2.2, ← T.edgeLine_right e, T.edgeLine_eq, T.edgeLine_eq]; ring
      have hLR_nonneg : 0 ≤ ((T.rightVert e).2 - h) * ((T.leftVert e).1 - fx) -
          ((T.leftVert e).2 - h) * ((T.rightVert e).1 - fx) := by
        nlinarith [T.leftVert_x_lt_rightVert_x e]
      have hpR_le : segSlope (fx, h) p ≤ segSlope (fx, h) (T.rightVert e) := by
        rw [segSlope_eq, segSlope_eq, div_le_div_iff₀ hdxp hdxR]
        nlinarith [T.leftVert_x_lt_rightVert_x e]
      linarith

/-- Symmetric exact characterization of `rightVisCut` for an edge strictly left of `(gx, h)`. -/
theorem rightVisCut_spec {e : Fin T.numEdges} {gx h : ℝ} (hh : T.maxY ≤ h)
    (hgx : (T.rightVert e).1 < gx) :
    T.rightVisCut e gx h ∈ T.edgeSeg e ∧
    (∀ p ∈ T.edgeSeg e, p.1 < (T.rightVisCut e gx h).1 → T.Visible (gx, h) p) ∧
    (T.Visible (gx, h) (T.leftVert e) →
      ∀ p ∈ T.edgeSeg e, p.1 ≤ (T.rightVisCut e gx h).1 → T.Visible (gx, h) p) ∧
    (∀ p ∈ T.edgeSeg e, (T.rightVisCut e gx h).1 < p.1 → p.1 < (T.rightVert e).1 →
      ¬ T.Visible (gx, h) p) := by
  classical
  unfold rightVisCut
  by_cases hfv : T.FullyVisible (T.edgeSeg e) (gx, h)
  · simp only [hfv, ↓reduceIte]
    exact ⟨T.rightVert_mem_edgeSeg e,
      fun p hp _ => (T.fullyVisible_iff _ _).mp hfv p hp,
      fun _ p hp _ => (T.fullyVisible_iff _ _).mp hfv p hp,
      fun _ _ h1 h2 => (h1.trans h2 |> lt_irrefl _).elim⟩
  · simp only [hfv, ↓reduceIte]
    by_cases hlv : T.Visible (gx, h) (T.leftVert e)
    · simp only [hlv, not_true_eq_false, ↓reduceIte]
      have hnotR : ¬ T.Visible (gx, h) (T.rightVert e) := fun hRv =>
        hfv ((T.fullyVisible_edge_iff_endpoints hh).mpr ⟨hlv, hRv⟩)
      set S : Finset (Fin T.n) :=
        Finset.univ.filter (fun w => (T.verts w).1 < gx ∧ e.val + 1 ≤ w.val)
      have hS : S.Nonempty := ⟨T.rightIdx e, by
        simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨by rw [← T.rightVert_eq]; exact hgx, le_rfl⟩⟩
      simp only [hS, ↓reduceDIte]
      set m := argMaxMaxIdx S hS (fun w => revSlope (gx, h) (T.verts w))
      set R := revSlope (gx, h) (T.verts m)
      have hm_prop : (T.verts m).1 < gx ∧ e.val + 1 ≤ m.val :=
        (Finset.mem_filter.mp (argMaxMaxIdx_mem S hS _)).2
      have hvis_iff : ∀ p ∈ T.edgeSeg e, T.Visible (gx, h) p ↔ R ≤ revSlope (gx, h) p := by
        intro p hp
        have hp' := (T.mem_edgeSeg_iff e p).mp hp
        rw [T.visible_left_of_guard_iff_revSlope hh (T.edgeSeg_subset_graph e hp)
          (hp'.2.1.trans_lt hgx)]
        constructor
        · intro hall
          rcases lt_or_eq_of_le hm_prop.2 with hmlt | hmeq
          · have h1 : (T.rightVert e).1 < (T.verts m).1 := by
              rw [T.rightVert_eq]; exact T.verts_x_lt hmlt
            exact hall m (hp'.2.1.trans_lt h1) hm_prop.1
          · rcases hp'.2.1.eq_or_lt with hpeq | hplt
            · have hm_eq : m = T.rightIdx e := Fin.ext hmeq.symm
              have hpm : p = T.verts m := T.eq_of_mem_graph_of_fst_eq
                (T.edgeSeg_subset_graph e hp) (T.vert_mem_graph m)
                (by rw [hpeq, hm_eq, ← T.rightVert_eq])
              rw [hpm]
            · have hm_eq : m = T.rightIdx e := Fin.ext hmeq.symm
              have : (T.verts m).1 = (T.rightVert e).1 := by rw [hm_eq, ← T.rightVert_eq]
              exact hall m (by linarith) hm_prop.1
        · intro hle j hj1 hj2
          have hj_ge : e.val + 1 ≤ j.val := by
            by_contra hlt
            have : (T.verts j).1 ≤ (T.leftVert e).1 := by
              rw [T.leftVert_eq]; exact T.verts_x_le (by change j.val ≤ e.val; omega)
            linarith [hp'.1]
          exact (argMaxMaxIdx_ge S hS (fun w => revSlope (gx, h) (T.verts w))
            (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj2, hj_ge⟩)).trans hle
      have hR_le : R ≤ revSlope (gx, h) (T.leftVert e) :=
        (hvis_iff _ (T.leftVert_mem_edgeSeg e)).mp hlv
      have hR_gt : revSlope (gx, h) (T.rightVert e) < R :=
        lt_of_not_ge fun hle => hnotR ((hvis_iff _ (T.rightVert_mem_edgeSeg e)).mpr hle)
      have hdxL : 0 < gx - (T.leftVert e).1 :=
        sub_pos.mpr ((T.leftVert_x_lt_rightVert_x e).trans hgx)
      have hdxR : 0 < gx - (T.rightVert e).1 := sub_pos.mpr hgx
      have h1_L : R * (gx - (T.leftVert e).1) ≤ (T.leftVert e).2 - h :=
        (le_div_iff₀ hdxL).mp (by rwa [revSlope_eq] at hR_le)
      have h1_R : (T.rightVert e).2 - h < R * (gx - (T.rightVert e).1) :=
        (div_lt_iff₀ hdxR).mp (by rwa [revSlope_eq] at hR_gt)
      have hslope_diff : 0 < -R - T.edgeSlope e := by
        have he : (T.rightVert e).2 - (T.leftVert e).2 =
            T.edgeSlope e * ((T.rightVert e).1 - (T.leftVert e).1) := by
          rw [← T.edgeLine_right e, T.edgeLine_eq]; ring
        nlinarith [T.leftVert_x_lt_rightVert_x e]
      set da := (T.leftVert e).2 - (h + (-R) * ((T.leftVert e).1 - gx))
      set db := (h + (-R) * ((T.rightVert e).1 - gx)) - (T.rightVert e).2
      have hda_nn : 0 ≤ da := by dsimp [da]; linarith
      have hdb_pos : 0 < db := by dsimp [db]; linarith
      have hsum_pos : 0 < da + db := by linarith
      set t := da / (da + db)
      set sh : ℝ × ℝ := ((T.leftVert e).1 + t * ((T.rightVert e).1 - (T.leftVert e).1),
        (T.leftVert e).2 + t * ((T.rightVert e).2 - (T.leftVert e).2))
      have hsh_eq : sh.2 = T.edgeLine e sh.1 ∧ sh.2 = h + (-R) * (sh.1 - gx) := by
        have hdx : (T.rightVert e).1 - (T.leftVert e).1 ≠ 0 :=
          (sub_pos.mpr (T.leftVert_x_lt_rightVert_x e)).ne'
        constructor
        · dsimp only [sh]; rw [T.edgeLine_eq, T.edgeSlope_eq]; field_simp [hdx]; ring
        · dsimp only [sh, t]
          have hsum_ne : da + db ≠ 0 := hsum_pos.ne'
          field_simp [hsum_ne]
          dsimp only [da, db]; ring
      have hsh_mem : sh ∈ T.edgeSeg e := by
        rw [T.mem_edgeSeg_iff]
        have ht0 : 0 ≤ t := div_nonneg hda_nn hsum_pos.le
        have ht1 : t ≤ 1 := (div_le_one hsum_pos).mpr (by linarith)
        have hdx_pos := T.edgeDx_pos e
        exact ⟨by dsimp [sh]; nlinarith, by dsimp [sh]; nlinarith, hsh_eq.1⟩
      have hle_vis : ∀ p ∈ T.edgeSeg e, p.1 ≤ sh.1 → T.Visible (gx, h) p := fun p hp hle => by
        rw [hvis_iff p hp]
        have hp' := (T.mem_edgeSeg_iff e p).mp hp
        rw [revSlope_eq, le_div_iff₀ (sub_pos.mpr (hp'.2.1.trans_lt hgx))]
        have hp_y : p.2 - sh.2 = T.edgeSlope e * (p.1 - sh.1) := by
          rw [hp'.2.2, hsh_eq.1, T.edgeLine_eq, T.edgeLine_eq]; ring
        nlinarith [hsh_eq.2]
      refine ⟨hsh_mem, fun p hp hlt => hle_vis p hp hlt.le, fun _ => hle_vis,
        fun p hp hlt _ hvis => ?_⟩
      have hle := (hvis_iff p hp).mp hvis
      have hp' := (T.mem_edgeSeg_iff e p).mp hp
      rw [revSlope_eq, le_div_iff₀ (sub_pos.mpr (hp'.2.1.trans_lt hgx))] at hle
      have hp_y : p.2 - sh.2 = T.edgeSlope e * (p.1 - sh.1) := by
        rw [hp'.2.2, hsh_eq.1, T.edgeLine_eq, T.edgeLine_eq]; ring
      nlinarith [hsh_eq.2]
    · simp only [hlv, not_false_eq_true, ↓reduceIte]
      refine ⟨T.leftVert_mem_edgeSeg e,
        fun p hp hlt => ((T.mem_edgeSeg_iff e p).mp hp).1.not_gt hlt |>.elim,
        fun hv => hv.elim,
        fun p hp hLp hpR hvis => ?_⟩
      rw [T.visible_left_of_guard_iff_revSlope hh
        (T.edgeSeg_subset_graph e (T.leftVert_mem_edgeSeg e))
        ((T.leftVert_x_lt_rightVert_x e).trans hgx)] at hlv
      push Not at hlv
      obtain ⟨j, hj1, hj2, hj_gt⟩ := hlv
      have hj_ge : e.val + 1 ≤ j.val := by
        by_contra hlt
        have : (T.verts j).1 ≤ (T.leftVert e).1 := by
          rw [T.leftVert_eq]; exact T.verts_x_le (by change j.val ≤ e.val; omega)
        linarith
      have hpj : p.1 < (T.verts j).1 :=
        hpR.trans_le (by rw [T.rightVert_eq]; exact T.verts_x_le hj_ge)
      have hp_vis := (T.visible_left_of_guard_iff_revSlope hh (T.edgeSeg_subset_graph e hp)
        (hpR.trans hgx)).mp hvis
      have hjp_le : revSlope (gx, h) (T.verts j) ≤ revSlope (gx, h) p := hp_vis j hpj hj2
      have hRp_le : revSlope (gx, h) (T.rightVert e) ≤ revSlope (gx, h) p := by
        rw [T.rightVert_eq]
        exact hp_vis (T.rightIdx e) (by rw [← T.rightVert_eq]; exact hpR)
          (by rw [← T.rightVert_eq]; exact hgx)
      have hp' := (T.mem_edgeSeg_iff e p).mp hp
      have hdxL : 0 < gx - (T.leftVert e).1 :=
        sub_pos.mpr ((T.leftVert_x_lt_rightVert_x e).trans hgx)
      have hdxp : 0 < gx - p.1 := sub_pos.mpr (hpR.trans hgx)
      have hdxR : 0 < gx - (T.rightVert e).1 := sub_pos.mpr hgx
      have h1 : ((T.rightVert e).2 - h) * (gx - p.1) ≤ (p.2 - h) * (gx - (T.rightVert e).1) := by
        rw [revSlope_eq, revSlope_eq, div_le_div_iff₀ hdxR hdxp] at hRp_le; exact hRp_le
      have hcol1 : ((T.rightVert e).1 - (T.leftVert e).1) *
          ((p.2 - h) * (gx - (T.rightVert e).1) - ((T.rightVert e).2 - h) * (gx - p.1)) =
          ((T.rightVert e).1 - p.1) *
          (((T.leftVert e).2 - h) * (gx - (T.rightVert e).1) -
            ((T.rightVert e).2 - h) * (gx - (T.leftVert e).1)) := by
        rw [hp'.2.2, ← T.edgeLine_right e, T.edgeLine_eq, T.edgeLine_eq]; ring
      have hcol2 : ((T.rightVert e).1 - (T.leftVert e).1) *
          (((T.leftVert e).2 - h) * (gx - p.1) - (p.2 - h) * (gx - (T.leftVert e).1)) =
          (p.1 - (T.leftVert e).1) *
          (((T.leftVert e).2 - h) * (gx - (T.rightVert e).1) -
            ((T.rightVert e).2 - h) * (gx - (T.leftVert e).1)) := by
        rw [hp'.2.2, ← T.edgeLine_right e, T.edgeLine_eq, T.edgeLine_eq]; ring
      have hLR_nonneg : 0 ≤ ((T.leftVert e).2 - h) * (gx - (T.rightVert e).1) -
          ((T.rightVert e).2 - h) * (gx - (T.leftVert e).1) := by
        nlinarith [T.leftVert_x_lt_rightVert_x e]
      have hpL_le : revSlope (gx, h) p ≤ revSlope (gx, h) (T.leftVert e) := by
        rw [revSlope_eq, revSlope_eq, div_le_div_iff₀ hdxp hdxL]
        nlinarith [T.leftVert_x_lt_rightVert_x e]
      linarith

/-- For an edge strictly between `(fx, h)` and `(gx, h)`, the edge is covered by
`{(fx, h), (gx, h)}` if and only if `(T.leftVisCut e fx h).1 ≤ (T.rightVisCut e gx h).1`. -/
theorem covers_edge_two_iff_cuts {e : Fin T.numEdges} {fx gx h : ℝ} (hh : T.maxY ≤ h)
    (hfx : fx < (T.leftVert e).1) (hgx : (T.rightVert e).1 < gx) :
    T.CoversSet {(fx, h), (gx, h)} (T.edgeSeg e) ↔
      (T.leftVisCut e fx h).1 ≤ (T.rightVisCut e gx h).1 := by
  have ⟨hLm, hLgt, hLge, hLnot⟩ := T.leftVisCut_spec hh hfx
  have ⟨hRm, hRlt, hRle, hRnot⟩ := T.rightVisCut_spec hh hgx
  have hL' := (T.mem_edgeSeg_iff e _).mp hLm
  have hR' := (T.mem_edgeSeg_iff e _).mp hRm
  constructor
  · intro hcov
    by_contra hgt
    have hlt : (T.rightVisCut e gx h).1 < (T.leftVisCut e fx h).1 := not_le.mp hgt
    set xm := ((T.rightVisCut e gx h).1 + (T.leftVisCut e fx h).1) / 2
    set pm : ℝ × ℝ := (xm, T.edgeLine e xm)
    have hpm : pm ∈ T.edgeSeg e :=
      (T.mem_edgeSeg_iff e pm).mpr ⟨by dsimp [pm, xm]; linarith, by dsimp [pm, xm]; linarith, rfl⟩
    obtain ⟨u, hu, hvis⟩ := (T.coversSet_iff _ _).mp hcov pm hpm
    simp only [Finset.mem_insert, Finset.mem_singleton] at hu
    rcases hu with rfl | rfl
    · exact hLnot pm hpm (by dsimp [pm, xm]; linarith) (by dsimp [pm, xm]; linarith) hvis
    · exact hRnot pm hpm (by dsimp [pm, xm]; linarith) (by dsimp [pm, xm]; linarith) hvis
  · intro hle
    rw [T.coversSet_iff]
    intro p hp
    rcases lt_or_ge p.1 (T.rightVisCut e gx h).1 with hltR | hgeR
    · exact ⟨(gx, h), Finset.mem_insert_of_mem (Finset.mem_singleton_self _), hRlt p hp hltR⟩
    · rcases lt_or_ge (T.leftVisCut e fx h).1 p.1 with hgtL | hleL
      · exact ⟨(fx, h), Finset.mem_insert_self _ _, hLgt p hp hgtL⟩
      · have hp_eqL : p.1 = (T.leftVisCut e fx h).1 := le_antisymm hleL (hle.trans hgeR)
        have hp_eqR : p.1 = (T.rightVisCut e gx h).1 := le_antisymm (hleL.trans hle) hgeR
        by_cases hrv : T.Visible (fx, h) (T.rightVert e)
        · exact ⟨(fx, h), Finset.mem_insert_self _ _, hLge hrv p hp hp_eqL.ge⟩
        · have hcutL : T.leftVisCut e fx h = T.rightVert e := by
            classical
            unfold leftVisCut
            have hnfv : ¬ T.FullyVisible (T.edgeSeg e) (fx, h) := fun hfv =>
              hrv ((T.fullyVisible_iff _ _).mp hfv _ (T.rightVert_mem_edgeSeg e))
            simp only [hnfv, hrv, not_false_eq_true, ↓reduceIte]
          have hp_rv : p.1 = (T.rightVert e).1 := hp_eqL.trans (congrArg Prod.fst hcutL)
          have hcutR_rv : (T.rightVisCut e gx h).1 = (T.rightVert e).1 := hp_eqR.symm.trans hp_rv
          have hlv : T.Visible (gx, h) (T.leftVert e) := by
            by_contra hnlv
            have hcutR : T.rightVisCut e gx h = T.leftVert e := by
              classical
              unfold rightVisCut
              have hnfv : ¬ T.FullyVisible (T.edgeSeg e) (gx, h) := fun hfv =>
                hnlv ((T.fullyVisible_iff _ _).mp hfv _ (T.leftVert_mem_edgeSeg e))
              simp only [hnfv, hnlv, not_false_eq_true, ↓reduceIte]
            linarith [T.leftVert_x_lt_rightVert_x e, congrArg Prod.fst hcutR]
          exact ⟨(gx, h), Finset.mem_insert_of_mem (Finset.mem_singleton_self _),
            hRle hlv p hp hp_eqR.le⟩

/-- When `e` is fully visible from `(fx, h)`, `leftVisCut e fx h = T.leftVert e`. -/
theorem leftVisCut_of_fullyVisible {e : Fin T.numEdges} {fx h : ℝ}
    (hfv : T.FullyVisible (T.edgeSeg e) (fx, h)) :
    T.leftVisCut e fx h = T.leftVert e := by
  classical unfold leftVisCut; simp only [hfv, ↓reduceIte]

/-- When `T.rightVert e` is not visible from `(fx, h)`, `leftVisCut e fx h = T.rightVert e`. -/
theorem leftVisCut_of_not_visible_right {e : Fin T.numEdges} {fx h : ℝ}
    (hrv : ¬ T.Visible (fx, h) (T.rightVert e)) :
    T.leftVisCut e fx h = T.rightVert e := by
  classical
  unfold leftVisCut
  have hnfv : ¬ T.FullyVisible (T.edgeSeg e) (fx, h) := fun hfv =>
    hrv ((T.fullyVisible_iff _ _).mp hfv _ (T.rightVert_mem_edgeSeg e))
  simp only [hnfv, hrv, not_false_eq_true, ↓reduceIte]

/-- When `e` is fully visible from `(gx, h)`, `rightVisCut e gx h = T.rightVert e`. -/
theorem rightVisCut_of_fullyVisible {e : Fin T.numEdges} {gx h : ℝ}
    (hfv : T.FullyVisible (T.edgeSeg e) (gx, h)) :
    T.rightVisCut e gx h = T.rightVert e := by
  classical unfold rightVisCut; simp only [hfv, ↓reduceIte]

/-- When `T.leftVert e` is not visible from `(gx, h)`, `rightVisCut e gx h = T.leftVert e`. -/
theorem rightVisCut_of_not_visible_left {e : Fin T.numEdges} {gx h : ℝ}
    (hlv : ¬ T.Visible (gx, h) (T.leftVert e)) :
    T.rightVisCut e gx h = T.leftVert e := by
  classical
  unfold rightVisCut
  have hnfv : ¬ T.FullyVisible (T.edgeSeg e) (gx, h) := fun hfv =>
    hlv ((T.fullyVisible_iff _ _).mp hfv _ (T.leftVert_mem_edgeSeg e))
  simp only [hnfv, hlv, not_false_eq_true, ↓reduceIte]

/-- Exact ray identity for `leftVisCut` in the shadow-cast regime (`¬ FullyVisible`, `Visible`
right endpoint): for any peak vertex `vL ≤ T.leftIdx e` maximizing `segSlope (fx, h) (T.verts w)`
over `fx < w.1, w ≤ T.leftIdx e`, `leftVisCut` lies on the ray `(fx, h) → vL` with
`segSlope (fx, h) (T.verts vL) < T.edgeSlope e`, and if `T.gPoint (T.rightVert e) h < fx` strictly
(with `T.maxY < h`) then `(T.leftVisCut e fx h).1 < (T.rightVert e).1`. -/
theorem leftVisCut_shadow_ray {e : Fin T.numEdges} {fx h : ℝ} (hh : T.maxY ≤ h)
    (hfx : fx < (T.leftVert e).1) (hnf : ¬ T.FullyVisible (T.edgeSeg e) (fx, h))
    (hrv : T.Visible (fx, h) (T.rightVert e)) {vL : Fin T.n}
    (hvL_x : fx < (T.verts vL).1) (hvL_le : vL ≤ T.leftIdx e)
    (hvL_max : ∀ w : Fin T.n, fx < (T.verts w).1 → w ≤ T.leftIdx e →
      segSlope (fx, h) (T.verts w) ≤ segSlope (fx, h) (T.verts vL)) :
    segSlope (fx, h) (T.verts vL) < T.edgeSlope e ∧
    (T.leftVisCut e fx h).2 =
      h + segSlope (fx, h) (T.verts vL) * ((T.leftVisCut e fx h).1 - fx) ∧
    (T.maxY < h → T.gPoint (T.rightVert e) h < (fx : WithBot ℝ) →
      (T.leftVisCut e fx h).1 < (T.rightVert e).1) := by
  have hL_not : ¬ T.Visible (fx, h) (T.leftVert e) := fun hLv =>
    hnf ((T.fullyVisible_edge_iff_endpoints hh).mpr ⟨hLv, hrv⟩)
  have hSL_lt : segSlope (fx, h) (T.leftVert e) < segSlope (fx, h) (T.verts vL) := by
    by_contra hge
    apply hL_not
    rw [T.visible_right_of_guard_iff_slope hh (T.leftVert_mem_graph e) hfx]
    intro j hj1 hj2
    have hjle : j ≤ T.leftIdx e :=
      (T.strictMono_x.lt_iff_lt.mp (by rw [← T.leftVert_eq]; exact hj2)).le
    exact (hvL_max j hj1 hjle).trans (not_lt.mp hge)
  have hSL_le : segSlope (fx, h) (T.verts vL) ≤ segSlope (fx, h) (T.rightVert e) := by
    have hv := (T.visible_right_of_guard_iff_slope hh (T.rightVert_mem_graph e)
      (hfx.trans (T.leftVert_x_lt_rightVert_x e))).mp hrv
    exact hv vL hvL_x ((by rw [T.leftVert_eq]; exact T.strictMono_x.monotone hvL_le :
      (T.verts vL).1 ≤ (T.leftVert e).1).trans_lt (T.leftVert_x_lt_rightVert_x e))
  have hha : (T.leftVert e).2 < h + segSlope (fx, h) (T.verts vL) * ((T.leftVert e).1 - fx) := by
    have h1 := hSL_lt
    rw [segSlope_eq (fx, h) (T.leftVert e), div_lt_iff₀ (sub_pos.mpr hfx)] at h1; linarith
  have hhb : h + segSlope (fx, h) (T.verts vL) * ((T.rightVert e).1 - fx) ≤ (T.rightVert e).2 := by
    have h2 := hSL_le
    rw [segSlope_eq (fx, h) (T.rightVert e),
      le_div_iff₀ (sub_pos.mpr (hfx.trans (T.leftVert_x_lt_rightVert_x e)))] at h2
    linarith
  have hslopeL : segSlope (fx, h) (T.verts vL) < T.edgeSlope e := by
    have he : (T.rightVert e).2 - (T.leftVert e).2 =
        T.edgeSlope e * ((T.rightVert e).1 - (T.leftVert e).1) := by
      rw [← T.edgeLine_right e, T.edgeLine_eq]; ring
    nlinarith [T.leftVert_x_lt_rightVert_x e]
  have hcut_eq : T.leftVisCut e fx h =
      shadowHitPoint fx h (segSlope (fx, h) (T.verts vL)) (T.leftVert e) (T.rightVert e) := by
    classical
    unfold leftVisCut
    simp only [hnf, hrv, not_true_eq_false, ↓reduceIte]
    set S : Finset (Fin T.n) := Finset.univ.filter (fun w => fx < (T.verts w).1 ∧ w.val ≤ e.val)
    have hS : S.Nonempty := ⟨T.leftIdx e, by
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨by rw [← T.leftVert_eq]; exact hfx, le_rfl⟩⟩
    simp only [hS, ↓reduceDIte]
    have hMeq : segSlope (fx, h)
        (T.verts (argMaxMinIdx S hS (fun w => segSlope (fx, h) (T.verts w)))) =
        segSlope (fx, h) (T.verts vL) := by
      apply le_antisymm
      · have hm := (Finset.mem_filter.mp
          (argMaxMinIdx_mem S hS (fun w => segSlope (fx, h) (T.verts w)))).2
        exact hvL_max _ hm.1 hm.2
      · exact argMaxMinIdx_ge S hS (fun w => segSlope (fx, h) (T.verts w))
          (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hvL_x, hvL_le⟩)
    rw [hMeq]
  refine ⟨hslopeL, ?_, ?_⟩
  · rw [hcut_eq]; exact (T.shadowHitPoint_spec (e := e) hha hhb).2.2.2.1
  · intro hh_gt hg_lt
    by_contra hge
    have hsh := (T.shadowHitPoint_spec (e := e) hha hhb)
    have hmem := (T.mem_edgeSeg_iff e _).mp hsh.1
    have hxe : (T.leftVisCut e fx h).1 = (T.rightVert e).1 :=
      le_antisymm (hcut_eq ▸ hmem.2.1) (not_lt.mp hge)
    have hye : (T.leftVisCut e fx h).2 = (T.rightVert e).2 := by
      rw [hcut_eq, hmem.2.2, ← hcut_eq, hxe, T.edgeLine_right]
    have hray := hsh.2.2.2.1
    rw [← hcut_eq, hxe, hye] at hray
    have hdx_v : 0 < (T.verts vL).1 - fx := sub_pos.mpr hvL_x
    have hdx_r : 0 < (T.rightVert e).1 - fx :=
      sub_pos.mpr (hfx.trans (T.leftVert_x_lt_rightVert_x e))
    have hv_lt_r : (T.verts vL).1 < (T.rightVert e).1 :=
      (by rw [T.leftVert_eq]; exact T.strictMono_x.monotone hvL_le :
        (T.verts vL).1 ≤ (T.leftVert e).1).trans_lt (T.leftVert_x_lt_rightVert_x e)
    have hsl_eq : segSlope (fx, h) (T.verts vL) = segSlope (fx, h) (T.rightVert e) := by
      rw [segSlope_eq (fx, h) (T.rightVert e), eq_div_iff hdx_r.ne']; linarith
    have hvy_gt : (T.rightVert e).2 < (T.verts vL).2 := by
      have h1 : ((T.verts vL).2 - h) * ((T.rightVert e).1 - fx) =
          ((T.rightVert e).2 - h) * ((T.verts vL).1 - fx) := by
        rw [segSlope_eq, segSlope_eq, div_eq_div_iff hdx_v.ne' hdx_r.ne'] at hsl_eq; exact hsl_eq
      have hvh : (T.verts vL).2 < h := (T.vert_y_le_maxY vL).trans_lt hh_gt
      nlinarith
    have hray_eq : rayHitX (T.rightVert e) (T.verts vL) h = fx := by
      rw [rayHitX_eq]
      have hdy : (T.verts vL).2 - (T.rightVert e).2 ≠ 0 := (sub_pos.mpr hvy_gt).ne'
      have h1 : ((T.verts vL).2 - h) * ((T.rightVert e).1 - fx) =
          ((T.rightVert e).2 - h) * ((T.verts vL).1 - fx) := by
        rw [segSlope_eq, segSlope_eq, div_eq_div_iff hdx_v.ne' hdx_r.ne'] at hsl_eq; exact hsl_eq
      field_simp [hdy]; linarith
    have hle := T.rayHitX_le_gPoint (p := T.rightVert e) (j := vL) (h := h) hv_lt_r hvy_gt
    rw [hray_eq] at hle
    exact hg_lt.not_ge hle

/-- Exact ray identity for `rightVisCut` in the shadow-cast regime (`¬ FullyVisible`, `Visible`
left endpoint): symmetric counterpart of `leftVisCut_shadow_ray`. -/
theorem rightVisCut_shadow_ray {e : Fin T.numEdges} {gx h : ℝ} (hh : T.maxY ≤ h)
    (hgx : (T.rightVert e).1 < gx) (hnf : ¬ T.FullyVisible (T.edgeSeg e) (gx, h))
    (hlv : T.Visible (gx, h) (T.leftVert e)) {vR : Fin T.n}
    (hvR_x : (T.verts vR).1 < gx) (hvR_ge : T.rightIdx e ≤ vR)
    (hvR_max : ∀ w : Fin T.n, (T.verts w).1 < gx → T.rightIdx e ≤ w →
      revSlope (gx, h) (T.verts w) ≤ revSlope (gx, h) (T.verts vR)) :
    T.edgeSlope e < -revSlope (gx, h) (T.verts vR) ∧
    (T.rightVisCut e gx h).2 =
      h + (-revSlope (gx, h) (T.verts vR)) * ((T.rightVisCut e gx h).1 - gx) ∧
    (T.maxY < h → (gx : WithTop ℝ) < T.fPoint (T.leftVert e) h →
      (T.leftVert e).1 < (T.rightVisCut e gx h).1) := by
  have hR_not : ¬ T.Visible (gx, h) (T.rightVert e) := fun hRv =>
    hnf ((T.fullyVisible_edge_iff_endpoints hh).mpr ⟨hlv, hRv⟩)
  have hSR_lt : revSlope (gx, h) (T.rightVert e) < revSlope (gx, h) (T.verts vR) := by
    by_contra hge
    apply hR_not
    rw [T.visible_left_of_guard_iff_revSlope hh (T.rightVert_mem_graph e) hgx]
    intro j hj1 hj2
    have hjge : T.rightIdx e ≤ j :=
      (T.strictMono_x.lt_iff_lt.mp (by rw [← T.rightVert_eq]; exact hj1)).le
    exact (hvR_max j hj2 hjge).trans (not_lt.mp hge)
  have hSR_le : revSlope (gx, h) (T.verts vR) ≤ revSlope (gx, h) (T.leftVert e) := by
    have hv := (T.visible_left_of_guard_iff_revSlope hh (T.leftVert_mem_graph e)
      ((T.leftVert_x_lt_rightVert_x e).trans hgx)).mp hlv
    exact hv vR ((T.leftVert_x_lt_rightVert_x e).trans_le
      (by rw [T.rightVert_eq]; exact T.strictMono_x.monotone hvR_ge)) hvR_x
  have h1R : (T.rightVert e).2 - h < revSlope (gx, h) (T.verts vR) * (gx - (T.rightVert e).1) := by
    have h1 := hSR_lt
    rw [revSlope_eq (gx, h) (T.rightVert e), div_lt_iff₀ (sub_pos.mpr hgx)] at h1; exact h1
  have h2L : revSlope (gx, h) (T.verts vR) * (gx - (T.leftVert e).1) ≤ (T.leftVert e).2 - h := by
    have h2 := hSR_le
    rw [revSlope_eq (gx, h) (T.leftVert e),
      le_div_iff₀ (sub_pos.mpr ((T.leftVert_x_lt_rightVert_x e).trans hgx))] at h2; exact h2
  have hslopeR : T.edgeSlope e < -revSlope (gx, h) (T.verts vR) := by
    have he : (T.rightVert e).2 - (T.leftVert e).2 =
        T.edgeSlope e * ((T.rightVert e).1 - (T.leftVert e).1) := by
      rw [← T.edgeLine_right e, T.edgeLine_eq]; ring
    nlinarith [T.leftVert_x_lt_rightVert_x e]
  have hray_eq : (T.rightVisCut e gx h).2 =
      h + (-revSlope (gx, h) (T.verts vR)) * ((T.rightVisCut e gx h).1 - gx) := by
    classical
    unfold rightVisCut
    simp only [hnf, hlv, not_true_eq_false, ↓reduceIte]
    set S : Finset (Fin T.n) :=
      Finset.univ.filter (fun w => (T.verts w).1 < gx ∧ e.val + 1 ≤ w.val)
    have hS : S.Nonempty := ⟨T.rightIdx e, by
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨by rw [← T.rightVert_eq]; exact hgx, le_rfl⟩⟩
    simp only [hS, ↓reduceDIte]
    have hMeq : revSlope (gx, h)
        (T.verts (argMaxMaxIdx S hS (fun w => revSlope (gx, h) (T.verts w)))) =
        revSlope (gx, h) (T.verts vR) := by
      apply le_antisymm
      · have hm := (Finset.mem_filter.mp
          (argMaxMaxIdx_mem S hS (fun w => revSlope (gx, h) (T.verts w)))).2
        exact hvR_max _ hm.1 hm.2
      · exact argMaxMaxIdx_ge S hS (fun w => revSlope (gx, h) (T.verts w))
          (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hvR_x, hvR_ge⟩)
    rw [hMeq]
    set R := revSlope (gx, h) (T.verts vR)
    set da := (T.leftVert e).2 - (h + (-R) * ((T.leftVert e).1 - gx))
    set db := (h + (-R) * ((T.rightVert e).1 - gx)) - (T.rightVert e).2
    have hda_nn : 0 ≤ da := by dsimp [da, R]; linarith
    have hdb_pos : 0 < db := by dsimp [db, R]; linarith
    have hsum_ne : da + db ≠ 0 := (by linarith : 0 < da + db).ne'
    field_simp [hsum_ne]
    dsimp only [da, db]; ring
  refine ⟨hslopeR, hray_eq, fun hh_gt hf_lt => ?_⟩
  by_contra hle
  have hmem := (T.mem_edgeSeg_iff e _).mp (T.rightVisCut_spec hh hgx).1
  have hxe : (T.rightVisCut e gx h).1 = (T.leftVert e).1 := le_antisymm (not_lt.mp hle) hmem.1
  have hye : (T.rightVisCut e gx h).2 = (T.leftVert e).2 := by
    rw [hmem.2.2, hxe, T.edgeLine_left]
  rw [hxe, hye] at hray_eq
  have hdx_v : 0 < gx - (T.verts vR).1 := sub_pos.mpr hvR_x
  have hdx_l : 0 < gx - (T.leftVert e).1 := sub_pos.mpr ((T.leftVert_x_lt_rightVert_x e).trans hgx)
  have hl_lt_v : (T.leftVert e).1 < (T.verts vR).1 :=
    (T.leftVert_x_lt_rightVert_x e).trans_le
      (by rw [T.rightVert_eq]; exact T.strictMono_x.monotone hvR_ge)
  have hsl_eq : revSlope (gx, h) (T.verts vR) = revSlope (gx, h) (T.leftVert e) := by
    rw [revSlope_eq (gx, h) (T.leftVert e), eq_div_iff hdx_l.ne']; linarith
  have hvy_gt : (T.leftVert e).2 < (T.verts vR).2 := by
    have h1 : ((T.verts vR).2 - h) * (gx - (T.leftVert e).1) =
        ((T.leftVert e).2 - h) * (gx - (T.verts vR).1) := by
      rw [revSlope_eq, revSlope_eq, div_eq_div_iff hdx_v.ne' hdx_l.ne'] at hsl_eq; exact hsl_eq
    have hvh : (T.verts vR).2 < h := (T.vert_y_le_maxY vR).trans_lt hh_gt
    nlinarith
  have hray_gx : rayHitX (T.leftVert e) (T.verts vR) h = gx := by
    rw [rayHitX_eq]
    have hdy : (T.verts vR).2 - (T.leftVert e).2 ≠ 0 := (sub_pos.mpr hvy_gt).ne'
    have h1 : ((T.verts vR).2 - h) * (gx - (T.leftVert e).1) =
        ((T.leftVert e).2 - h) * (gx - (T.verts vR).1) := by
      rw [revSlope_eq, revSlope_eq, div_eq_div_iff hdx_v.ne' hdx_l.ne'] at hsl_eq; exact hsl_eq
    field_simp [hdy]; linarith
  have hle_f := T.fPoint_le_rayHitX (p := T.leftVert e) (j := vR) (h := h) hl_lt_v hvy_gt
  rw [hray_gx] at hle_f
  exact hf_lt.not_ge hle_f

end Terrain

end Papers.arxiv_2505_02373
