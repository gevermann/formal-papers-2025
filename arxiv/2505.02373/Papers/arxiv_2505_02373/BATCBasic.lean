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

public import Papers.arxiv_2505_02373.ATCOptBasic
public import Papers.arxiv_2505_02373.PiecewiseLinear

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Structural Lemmas for Bijective Altitude Terrain Cover (Lemmas 17–18)

This file establishes the foundational geometric structure for Section 4 of Kang–Kim–Ahn
(`arXiv:2505.02373`, `main.tex:961-1039`):

## Main definitions

- `Papers.arxiv_2505_02373.Terrain.subchainRegion`, `posHalfPlanes`, `negHalfPlanes`:
  the half-plane intersections $\mathcal{E}(i, j)$, $\mathcal{E}^+(i, j)$, and $\mathcal{E}^-(i, j)$
  for consecutive terrain edges $v_i v_{i+1}, \dots, v_{j-1} v_j$.
- `Papers.arxiv_2505_02373.Terrain.IsSubchainLowestVert`: exact specification of the canonical
  lowest vertex $w(i, j)$ of $\mathcal{E}(i, j) \cap \{y \ge y(T)\}$.
- `Papers.arxiv_2505_02373.Terrain.batcMaxReach`, `batcGreedyReach`: greedy left-to-right vertex
  reach functions characterizing `BATCFeasible`.

## Main results

- `Papers.arxiv_2505_02373.Terrain.single_guard_on_terrain_x_range`: **Lemma 17**
  (`lem:BATC.lowest_guard_location_main`, `main.tex:976-988`), clamping a single covering guard
  into the $x$-interval $[x(v_1), x(v_n)]$ (and more generally into $[a, b]$ for any subchain
  $T(a, b)$ via `subchain_guard_on_x_range`).
- `Papers.arxiv_2505_02373.Terrain.exists_vertex_partition_of_batcPartition`,
  `exists_optimal_vertex_partition_guards`, `exists_optimal_vertex_partition_altitude`:
  **Lemma 18** (`lem:BATC.edge_fully_covered_main`, `main.tex:1000-1017`), existence of an optimal
  vertex (edge) partition for both BATC optimization objectives, paired with the compiling
  counterexample `lemma18_literal_counterexample` to the literal universal reading.
- `Papers.arxiv_2505_02373.Terrain.batcFeasible_iff_batcGreedyReach_eq`: exact greedy
  characterization of BATC feasibility.
-/

public section

namespace Papers.arxiv_2505_02373

namespace Terrain

variable (T : Terrain)

/-! ### Lemma 17: Clamping a guard into the $x$-range of a subchain or full terrain -/

/-- If a guard `(x, h)` at altitude `h ≥ T.maxY` covers the subchain $T(a, b)$
(`T.xMin ≤ a ≤ b ≤ T.xMax`), then clamping its $x$-coordinate into `[a, b]` still covers
$T(a, b)$. -/
theorem subchain_guard_on_x_range {h a b : ℝ} (hh : T.maxY ≤ h)
    (_ha : T.xMin ≤ a) (hab : a ≤ b) (_hb : b ≤ T.xMax)
    {u : ℝ × ℝ} (hu_line : u ∈ altitudeLine h)
    (hvis : T.FullyVisible (T.subchain a b) u) :
    ∃ u' ∈ altitudeLine h, a ≤ u'.1 ∧ u'.1 ≤ b ∧ T.FullyVisible (T.subchain a b) u' := by
  have hu2 : u.2 = h := (mem_altitudeLine_iff h u).mp hu_line
  rcases le_or_gt a u.1 with hau | hua
  · rcases le_or_gt u.1 b with hub | hbu
    · exact ⟨u, hu_line, hau, hub, hvis⟩
    · refine ⟨(b, h), (mem_altitudeLine_iff h (b, h)).mpr rfl, hab, le_rfl, ?_⟩
      rw [T.fullyVisible_iff] at hvis ⊢
      intro p hp
      have hp' := (T.mem_subchain_iff a b p).mp hp
      have hpu : T.Visible (u.1, h) p := by
        have h1 := hvis p hp
        rwa [show (u.1, h) = u from Prod.ext rfl hu2.symm]
      rcases lt_or_eq_of_le hp'.2.2 with hpb | hpb
      · rw [T.visible_altitude_iff_right hh hp'.1 hpb]
        intro j hjp hjb
        have hju := (T.visible_altitude_iff_right hh hp'.1 (hpb.trans hbu)).mp hpu j hjp
          (hjb.trans hbu.le)
        have hhp : 0 ≤ h - p.2 := sub_nonneg.mpr ((T.point_y_le_maxY hp'.1).trans hh)
        have hd1 : 0 < b - p.1 := sub_pos.mpr hpb
        have hd2 : 0 < u.1 - p.1 := sub_pos.mpr (hpb.trans hbu)
        have hjp_nn : 0 ≤ (T.verts j).1 - p.1 := sub_nonneg.mpr hjp.le
        have hmul : ((T.verts j).2 - p.2) * (u.1 - p.1) * (b - p.1) ≤
            (h - p.2) * ((T.verts j).1 - p.1) * (b - p.1) :=
          mul_le_mul_of_nonneg_right hju hd1.le
        have hle_rhs : (h - p.2) * ((T.verts j).1 - p.1) * (b - p.1) ≤
            (h - p.2) * ((T.verts j).1 - p.1) * (u.1 - p.1) :=
          mul_le_mul_of_nonneg_left (by linarith) (mul_nonneg hhp hjp_nn)
        nlinarith
      · rw [← hpb]; exact T.visible_vertical_of_maxY hh hp'.1
  · refine ⟨(a, h), (mem_altitudeLine_iff h (a, h)).mpr rfl, le_rfl, hab, ?_⟩
    rw [T.fullyVisible_iff] at hvis ⊢
    intro p hp
    have hp' := (T.mem_subchain_iff a b p).mp hp
    have hpu : T.Visible (u.1, h) p := by
      have h1 := hvis p hp
      rwa [show (u.1, h) = u from Prod.ext rfl hu2.symm]
    rcases lt_or_eq_of_le hp'.2.1 with hap | hap
    · rw [T.visible_altitude_iff_left hh hp'.1 hap]
      intro j haj hjp
      have hju := (T.visible_altitude_iff_left hh hp'.1 (hua.trans hap)).mp hpu j
        (hua.le.trans haj) hjp
      have hhp : 0 ≤ h - p.2 := sub_nonneg.mpr ((T.point_y_le_maxY hp'.1).trans hh)
      have hd1 : 0 < p.1 - a := sub_pos.mpr hap
      have hd2 : 0 < p.1 - u.1 := sub_pos.mpr (hua.trans hap)
      have hjp_nn : 0 ≤ p.1 - (T.verts j).1 := sub_nonneg.mpr hjp.le
      have hmul : ((T.verts j).2 - p.2) * (p.1 - u.1) * (p.1 - a) ≤
          (h - p.2) * (p.1 - (T.verts j).1) * (p.1 - a) :=
        mul_le_mul_of_nonneg_right hju hd1.le
      have hle_rhs : (h - p.2) * (p.1 - (T.verts j).1) * (p.1 - a) ≤
          (h - p.2) * (p.1 - (T.verts j).1) * (p.1 - u.1) :=
        mul_le_mul_of_nonneg_left (by linarith) (mul_nonneg hhp hjp_nn)
      nlinarith
    · rw [hap]; exact T.visible_vertical_of_maxY hh hp'.1

/-- **Lemma 17** (`lem:BATC.lowest_guard_location_main`, `main.tex:976-988`): for any
`h ≥ T.maxY`, if $T$ is covered by a single guard $u \in L(h)$, then there exists a guard
$u' \in L(h)$ with $x(v_1) \le x(u') \le x(v_n)$ that covers $T$. -/
theorem single_guard_on_terrain_x_range {h : ℝ} (hh : T.maxY ≤ h)
    {u : ℝ × ℝ} (hu_line : u ∈ altitudeLine h) (hcov : T.Covers {u}) :
    ∃ u' ∈ altitudeLine h, T.xMin ≤ u'.1 ∧ u'.1 ≤ T.xMax ∧ T.Covers {u'} := by
  have hsub : T.FullyVisible (T.subchain T.xMin T.xMax) u := by
    rw [T.fullyVisible_iff]
    intro p hp
    obtain ⟨v, hv, hvu⟩ := (T.covers_iff _).mp hcov p ((T.mem_subchain_iff _ _ p).mp hp).1
    rwa [Finset.mem_singleton.mp hv] at hvu
  obtain ⟨u', hu'_line, hmin, hmax, hvis'⟩ :=
    T.subchain_guard_on_x_range hh le_rfl T.xMin_lt_xMax.le le_rfl hu_line hsub
  refine ⟨u', hu'_line, hmin, hmax, ?_⟩
  rw [T.covers_iff]
  intro p hp
  have hp' := (T.mem_graph_iff p).mp hp
  exact ⟨u', Finset.mem_singleton_self _,
    (T.fullyVisible_iff _ _).mp hvis' p ((T.mem_subchain_iff _ _ p).mpr ⟨hp, hp'.1, hp'.2.1⟩)⟩

/-! ### Lemma 18: Existence of an optimal vertex (edge) partition -/

/-- If a guard `u = (ux, h)` (`h ≥ T.maxY`) lies in `[a, b]` and covers $T(a, b)$ where `a` lies
on edge `e` (`(T.leftVert e).1 ≤ a < (T.rightVert e).1 ≤ b`), then `u` also covers the full edge
prefix $T(x(v_e), b)$. -/
private lemma subchain_extend_left_to_vert {h a b : ℝ} (hh : T.maxY ≤ h)
    {e : Fin T.numEdges} (hLa : (T.leftVert e).1 ≤ a) (haR : a < (T.rightVert e).1)
    (hRb : (T.rightVert e).1 ≤ b)
    {ux : ℝ} (hau : a ≤ ux) (_hub : ux ≤ b)
    (hvis : T.FullyVisible (T.subchain a b) (ux, h)) :
    T.FullyVisible (T.subchain (T.leftVert e).1 b) (ux, h) := by
  rw [T.fullyVisible_iff] at hvis ⊢
  intro p hp
  have hp' := (T.mem_subchain_iff _ _ p).mp hp
  rcases le_or_gt a p.1 with hap | hpa
  · exact hvis p ((T.mem_subchain_iff _ _ p).mpr ⟨hp'.1, hap, hp'.2.2⟩)
  · have hpR : p.1 < (T.rightVert e).1 := hpa.trans haR
    have hpu : p.1 < ux := hpa.trans_le hau
    rw [T.visible_altitude_iff_right hh hp'.1 hpu]
    intro j hjp hju
    rcases hju.eq_or_lt with hjeq | hju_lt
    · rw [hjeq]
      have hvy : (T.verts j).2 ≤ h := (T.vert_y_le_maxY j).trans hh
      nlinarith [sub_pos.mpr hpu]
    have hRj : (T.rightVert e).1 ≤ (T.verts j).1 := by
      have hj_gt : (T.leftIdx e).val < j.val := by
        by_contra hle
        have : (T.verts j).1 ≤ (T.leftVert e).1 := by
          rw [T.leftVert_eq]; exact T.strictMono_x.monotone (by omega)
        linarith [hp'.2.1]
      rw [T.rightVert_eq]
      exact T.strictMono_x.monotone (by change (T.leftIdx e).val + 1 ≤ j.val; omega)
    have hRu : (T.rightVert e).1 < ux := hRj.trans_lt hju_lt
    set wa : ℝ × ℝ := (a, T.eval a)
    have hwa_g : wa ∈ T.graph :=
      (T.mem_graph_iff wa).mpr ⟨(by rw [← T.leftVert_eq]; exact hLa : (T.verts (T.leftIdx e)).1 ≤ a)
        |> (T.xMin_le_vert_x (T.leftIdx e)).trans,
        (by rw [← T.rightVert_eq]; exact haR.le : a ≤ (T.verts (T.rightIdx e)).1).trans
          (T.vert_x_le_xMax (T.rightIdx e)), rfl⟩
    have hwa_vis : T.Visible (ux, h) wa :=
      hvis wa ((T.mem_subchain_iff _ _ wa).mpr ⟨hwa_g, le_rfl, haR.le.trans hRb⟩)
    have hwa_y : wa.2 = T.edgeLine e a := T.eval_eq_edgeLine hLa haR.le
    have hp_y : p.2 = T.edgeLine e p.1 := by
      rw [((T.mem_graph_iff p).mp hp'.1).2.2, T.eval_eq_edgeLine hp'.2.1 hpR.le]
    -- Since `(ux, h)` sees `wa` and `a < x(rightVert e) < ux`, `(ux, h)` lies in `e^+`.
    have hvR_le := (T.visible_altitude_iff_right hh hwa_g (haR.trans hRu)).mp hwa_vis
      (T.rightIdx e) (by rw [← T.rightVert_eq]; exact haR) (by rw [← T.rightVert_eq]; exact hRu.le)
    rw [← T.rightVert_eq] at hvR_le
    have hdx_au : 0 < ux - a := sub_pos.mpr (haR.trans hRu)
    have hdx_aR : 0 < (T.rightVert e).1 - a := sub_pos.mpr haR
    have hR_line : (T.rightVert e).2 - wa.2 = T.edgeSlope e * ((T.rightVert e).1 - a) := by
      rw [hwa_y, ← T.edgeLine_right e, T.edgeLine_eq, T.edgeLine_eq]; ring
    have hu_above : T.edgeLine e ux ≤ h := by
      have h2 : T.edgeSlope e * (ux - a) ≤ h - wa.2 := by nlinarith
      rw [T.edgeLine_eq]; rw [T.edgeLine_eq] at hwa_y; linarith
    -- Also `v_j` lies below segment `wa -- (ux, h)`.
    have hvj_le := (T.visible_altitude_iff_right hh hwa_g (haR.trans hRu)).mp hwa_vis
      j (haR.trans_le hRj) hju
    -- Segment `p -- (ux, h)` lies on or above `wa -- (ux, h)` at `v_j.1 ∈ [a, ux]`.
    have hdx_pu : 0 < ux - p.1 := sub_pos.mpr hpu
    have hdx_pa : 0 < a - p.1 := sub_pos.mpr hpa
    have hdx_ju : 0 < ux - (T.verts j).1 := sub_pos.mpr hju_lt
    have hdiff : ((h - p.2) * ((T.verts j).1 - p.1)) * (ux - a) -
        ((h - wa.2) * ((T.verts j).1 - a)) * (ux - p.1) -
        (wa.2 - p.2) * (ux - p.1) * (ux - a) =
        (h - T.edgeLine e ux) * (a - p.1) * (ux - (T.verts j).1) := by
      rw [hwa_y, hp_y, T.edgeLine_eq, T.edgeLine_eq, T.edgeLine_eq]; ring
    have hnn : 0 ≤ (h - T.edgeLine e ux) * (a - p.1) * (ux - (T.verts j).1) :=
      mul_nonneg (mul_nonneg (sub_nonneg.mpr hu_above) hdx_pa.le) hdx_ju.le
    have hstep1 : ((T.verts j).2 - wa.2) * (ux - a) * (ux - p.1) ≤
        (h - wa.2) * ((T.verts j).1 - a) * (ux - p.1) :=
      mul_le_mul_of_nonneg_right hvj_le hdx_pu.le
    nlinarith

/-- Largest vertex index `v : Fin T.n` with `(T.verts v).1 ≤ x` (for `T.xMin ≤ x`). -/
private noncomputable def snapLeftVert (x : ℝ) : Fin T.n :=
  let _ := Classical.decPred fun v : Fin T.n => (T.verts v).1 ≤ x
  let S := Finset.univ.filter fun v : Fin T.n => (T.verts v).1 ≤ x
  if hS : S.Nonempty then S.max' hS else ⟨0, by have := T.hn; omega⟩

private lemma snapLeftVert_spec {x : ℝ} (hx : T.xMin ≤ x) :
    (T.verts (T.snapLeftVert x)).1 ≤ x ∧
    ∀ v : Fin T.n, (T.verts v).1 ≤ x → v ≤ T.snapLeftVert x := by
  classical
  unfold snapLeftVert
  set S := Finset.univ.filter fun v : Fin T.n => (T.verts v).1 ≤ x
  have h0 : (⟨0, by have := T.hn; omega⟩ : Fin T.n) ∈ S := by
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]
    rw [T.xMin_eq, T.firstVert_eq] at hx; exact hx
  have hS : S.Nonempty := ⟨_, h0⟩
  rw [dite_eq_left hS]
  exact ⟨(Finset.mem_filter.mp (Finset.max'_mem S hS)).2,
    fun v hv => Finset.le_max' S v (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv⟩)⟩

private lemma snapLeftVert_mono {x y : ℝ} (hx : T.xMin ≤ x) (hxy : x ≤ y) :
    T.snapLeftVert x ≤ T.snapLeftVert y :=
  (T.snapLeftVert_spec (hx.trans hxy)).2 _ ((T.snapLeftVert_spec hx).1.trans hxy)

private lemma snapLeftVert_vert (v : Fin T.n) : T.snapLeftVert (T.verts v).1 = v := by
  have ⟨h1, h2⟩ := T.snapLeftVert_spec (T.xMin_le_vert_x v)
  exact le_antisymm (T.strictMono_x.le_iff_le.mp h1) (h2 v le_rfl)

/-- **Lemma 18** (`lem:BATC.edge_fully_covered_main`, `main.tex:1000-1017`): every feasible BATC
partition at altitude `h ≥ T.maxY` can be converted into a vertex (edge) partition with the same
number of guards `k` and altitude `h`. -/
theorem exists_vertex_partition_of_batcPartition {k : ℕ} {h : ℝ} (hh : T.maxY ≤ h)
    (P : T.BATCPartition k h) :
    ∃ P' : T.BATCPartition k h, P'.IsVertexPartition := by
  have hsplit_ge : ∀ i : Fin (k + 1), T.xMin ≤ P.splits i := fun i =>
    P.splits_zero ▸ P.splits_mono (Fin.zero_le i)
  have hsplit_le : ∀ i : Fin (k + 1), P.splits i ≤ T.xMax := fun i =>
    P.splits_last ▸ P.splits_mono (Fin.le_last i)
  set sv : Fin (k + 1) → Fin T.n := fun i => T.snapLeftVert (P.splits i)
  have hsv_mono : Monotone sv := fun i j hij =>
    T.snapLeftVert_mono (hsplit_ge i) (P.splits_mono hij)
  have hsv0 : (T.verts (sv 0)).1 = T.xMin := by
    have h0 : P.splits 0 = (T.verts ⟨0, by have := T.hn; omega⟩).1 := by
      rw [P.splits_zero, T.xMin_eq, T.firstVert_eq]
    dsimp only [sv]; rw [h0, T.snapLeftVert_vert, T.xMin_eq, T.firstVert_eq]
  have hsvk : (T.verts (sv (Fin.last k))).1 = T.xMax := by
    have hk : P.splits (Fin.last k) = (T.verts ⟨T.n - 1, by have := T.hn; omega⟩).1 := by
      rw [P.splits_last, T.xMax_eq, T.lastVert_eq]
    dsimp only [sv]; rw [hk, T.snapLeftVert_vert, T.xMax_eq, T.lastVert_eq]
  have hguard_ex : ∀ i : Fin k, ∃ u ∈ altitudeLine h,
      T.FullyVisible (T.subchain (T.verts (sv i.castSucc)).1 (T.verts (sv i.succ)).1) u := by
    intro i
    rcases (hsv_mono (Fin.castSucc_le_succ i)).eq_or_lt with heq | hlt
    · refine ⟨((T.verts (sv i.castSucc)).1, h), (mem_altitudeLine_iff _ _).mpr rfl, ?_⟩
      rw [T.fullyVisible_iff]
      intro p hp
      have hp' := (T.mem_subchain_iff _ _ p).mp hp
      have hpx : p.1 = (T.verts (sv i.castSucc)).1 := le_antisymm (heq ▸ hp'.2.2) hp'.2.1
      rw [← hpx]; exact T.visible_vertical_of_maxY hh hp'.1
    · have hj_lt : (sv i.castSucc).val < T.numEdges := by
        have h1 : (sv i.succ).val < T.n := (sv i.succ).isLt
        have h2 : (sv i.castSucc).val < (sv i.succ).val := hlt
        change (sv i.castSucc).val < T.n - 1; omega
      set e : Fin T.numEdges := ⟨(sv i.castSucc).val, hj_lt⟩
      have heL : T.leftVert e = T.verts (sv i.castSucc) := by rw [T.leftVert_eq]; rfl
      have hLa : (T.leftVert e).1 ≤ P.splits i.castSucc := by
        rw [heL]; exact (T.snapLeftVert_spec (hsplit_ge i.castSucc)).1
      have haR : P.splits i.castSucc < (T.rightVert e).1 := by
        by_contra hle
        have h1 := (T.snapLeftVert_spec (hsplit_ge i.castSucc)).2 (T.rightIdx e)
          (by rw [← T.rightVert_eq]; exact not_lt.mp hle)
        change (sv i.castSucc).val + 1 ≤ (sv i.castSucc).val at h1; omega
      have hRb' : (T.rightVert e).1 ≤ (T.verts (sv i.succ)).1 := by
        rw [T.rightVert_eq]
        exact T.strictMono_x.monotone
          (by change (sv i.castSucc).val + 1 ≤ (sv i.succ).val; exact hlt)
      have hRb : (T.rightVert e).1 ≤ P.splits i.succ :=
        hRb'.trans (T.snapLeftVert_spec (hsplit_ge i.succ)).1
      obtain ⟨u', hu'_line, hau', hu'b, hvis'⟩ := T.subchain_guard_on_x_range hh
        (hsplit_ge i.castSucc) (P.splits_mono (Fin.castSucc_le_succ i)) (hsplit_le i.succ)
        (P.guards_on_line i) (P.guards_cover i)
      have hu'2 : u'.2 = h := (mem_altitudeLine_iff _ _).mp hu'_line
      have hext := T.subchain_extend_left_to_vert hh hLa haR hRb hau' hu'b
        (show T.FullyVisible (T.subchain (P.splits i.castSucc) (P.splits i.succ)) (u'.1, h) by
          rwa [show (u'.1, h) = u' from Prod.ext rfl hu'2.symm])
      refine ⟨(u'.1, h), (mem_altitudeLine_iff _ _).mpr rfl, ?_⟩
      rw [T.fullyVisible_iff] at hext ⊢
      intro p hp
      have hp' := (T.mem_subchain_iff _ _ p).mp hp
      exact hext p ((T.mem_subchain_iff _ _ p).mpr
        ⟨hp'.1, heL.symm ▸ hp'.2.1, hp'.2.2.trans (T.snapLeftVert_spec (hsplit_ge i.succ)).1⟩)
  choose g hg_line hg_cov using hguard_ex
  refine ⟨⟨fun i => (T.verts (sv i)).1, hsv0, hsvk, fun i j hij => T.strictMono_x.monotone
    (hsv_mono hij), g, hg_line, hg_cov⟩, ?_⟩
  rw [T.isVertexPartition_iff]
  intro i; exact ⟨sv i, rfl⟩

/-- **Lemma 18** (guard-optimization form, `main.tex:997-1017`): for any optimal BATC case (1)
solution, there exists an optimal vertex partition with the same guard count `k`. -/
theorem exists_optimal_vertex_partition_guards {h : ℝ} {k : ℕ} {P : T.BATCPartition k h}
    (hopt : T.IsOptimalBATCGuards h k P) :
    ∃ P' : T.BATCPartition k h, T.IsOptimalBATCGuards h k P' ∧ P'.IsVertexPartition := by
  have ⟨hh, hmin⟩ := (T.isOptimalBATCGuards_iff h k P).mp hopt
  obtain ⟨P', hvp⟩ := T.exists_vertex_partition_of_batcPartition hh P
  exact ⟨P', (T.isOptimalBATCGuards_iff h k P').mpr ⟨hh, hmin⟩, hvp⟩

/-- **Lemma 18** (altitude-optimization form, `main.tex:997-1017`): for any optimal BATC case (2)
solution, there exists an optimal vertex partition at the same optimal altitude `h`. -/
theorem exists_optimal_vertex_partition_altitude {k : ℕ} {h : ℝ} {P : T.BATCPartition k h}
    (hopt : T.IsOptimalBATCAltitude k h P) :
    ∃ P' : T.BATCPartition k h, T.IsOptimalBATCAltitude k h P' ∧ P'.IsVertexPartition := by
  have ⟨hh, hmin⟩ := (T.isOptimalBATCAltitude_iff k h P).mp hopt
  obtain ⟨P', hvp⟩ := T.exists_vertex_partition_of_batcPartition hh P
  exact ⟨P', (T.isOptimalBATCAltitude_iff k h P').mpr ⟨hh, hmin⟩, hvp⟩

/-- Counterexample to the literal universal reading of **Lemma 18** (`main.tex:1000-1004`):
on the 4-vertex trapezoid `(0, 0), (1, 1), (2, 1), (3, 0)`, splitting at the interior midpoint
`x = 3/2` of the flat edge `(1, 1)--(2, 1)` with guards `(1, 1)` and `(2, 1)` on $L(1)$ yields a
partition that is optimal for both BATC case (1) (`h = 1, k = 2`) and BATC case (2)
(`k = 2, h = 1`), yet is not a vertex partition. -/
theorem lemma18_literal_counterexample :
    ∃ (T : Terrain) (P : T.BATCPartition 2 1),
      T.IsOptimalBATCGuards 1 2 P ∧ T.IsOptimalBATCAltitude 2 1 P ∧ ¬ P.IsVertexPartition := by
  let v : Fin 4 → ℝ × ℝ := ![(0, 0), (1, 1), (2, 1), (3, 0)]
  have hv_mono : StrictMono (fun i => (v i).1) := by
    intro a b hab
    fin_cases a <;> fin_cases b <;> simp_all [v]
    norm_num
  let T : Terrain := ⟨4, by omega, v, hv_mono⟩
  have hn4 : T.n = 4 := rfl
  have hne3 : T.numEdges = 3 := rfl
  have hmax : T.maxY = 1 := by
    apply le_antisymm
    · obtain ⟨i, hi⟩ := T.exists_vert_y_eq_maxY
      rw [← hi]; fin_cases i <;> norm_num [T, v]
    · exact le_trans (by norm_num [T, v] : (1 : ℝ) ≤ (T.verts ⟨1, by omega⟩).2)
        (T.vert_y_le_maxY ⟨1, by omega⟩)
  have hxmin : T.xMin = 0 := by rw [T.xMin_eq, T.firstVert_eq]; norm_num [T, v]
  have hxmax : T.xMax = 3 := by rw [T.xMax_eq, T.lastVert_eq]; norm_num [T, v]
  let splits : Fin 3 → ℝ := ![0, 3 / 2, 3]
  let guards : Fin 2 → ℝ × ℝ := ![(1, 1), (2, 1)]
  have hmono : Monotone splits := by
    intro a b hab; fin_cases a <;> fin_cases b <;> simp_all [splits]
    norm_num
  have hcov : ∀ i : Fin 2,
      T.FullyVisible (T.subchain (splits i.castSucc) (splits i.succ)) (guards i) := by
    intro i; rw [T.fullyVisible_iff]; intro p hp
    have hp' := (T.mem_subchain_iff _ _ p).mp hp
    fin_cases i
    · change p ∈ T.graph ∧ (0 : ℝ) ≤ p.1 ∧ p.1 ≤ 3 / 2 at hp'
      change T.Visible (1, 1) p
      rcases lt_trichotomy p.1 1 with hlt | heq | hgt
      · rw [T.visible_altitude_iff_right hmax.le hp'.1 hlt]
        intro j hjp hj1; fin_cases j <;> simp [T, v] at hjp hj1 ⊢
        nlinarith [hp'.2.1]
      · have h1 : ((1 : ℝ), (1 : ℝ)) = (p.1, 1) := Prod.ext heq.symm rfl
        rw [h1]; exact T.visible_vertical_of_maxY hmax.le hp'.1
      · rw [T.visible_altitude_iff_left hmax.le hp'.1 hgt]
        intro j h1j hjp; fin_cases j <;> simp [T, v] at h1j hjp ⊢ <;> nlinarith [hp'.2.2]
    · change p ∈ T.graph ∧ (3 / 2 : ℝ) ≤ p.1 ∧ p.1 ≤ 3 at hp'
      change T.Visible (2, 1) p
      rcases lt_trichotomy p.1 2 with hlt | heq | hgt
      · rw [T.visible_altitude_iff_right hmax.le hp'.1 hlt]
        intro j hjp hj2; fin_cases j <;> simp [T, v] at hjp hj2 ⊢ <;> nlinarith [hp'.2.1]
      · have h2 : ((2 : ℝ), (1 : ℝ)) = (p.1, 1) := Prod.ext heq.symm rfl
        rw [h2]; exact T.visible_vertical_of_maxY hmax.le hp'.1
      · rw [T.visible_altitude_iff_left hmax.le hp'.1 hgt]
        intro j h2j hjp; fin_cases j <;> simp [T, v] at h2j hjp ⊢ <;> nlinarith [hp'.2.2]
  let P : T.BATCPartition 2 1 :=
    ⟨splits, by simp [splits, hxmin], by simp [splits, hxmax], hmono, guards,
      fun i => by fin_cases i <;> exact (mem_altitudeLine_iff 1 _).mpr rfl, hcov⟩
  refine ⟨T, P, ?_, ?_, ?_⟩
  · rw [T.isOptimalBATCGuards_iff]
    refine ⟨hmax.le, fun k' hk' => ?_⟩
    obtain ⟨_, ⟨Q⟩⟩ := (T.batcFeasible_iff k' 1).mp hk'
    by_contra hlt
    have hk1 : k' = 0 ∨ k' = 1 := by omega
    rcases hk1 with rfl | rfl
    · have h0 := Q.splits_zero; have h1 := Q.splits_last
      have heq : (0 : Fin 1) = Fin.last 0 := rfl
      rw [← heq, h0] at h1; linarith [hxmin, hxmax]
    · have hcov0 := Q.guards_cover ⟨0, by omega⟩
      have hu2 : (Q.guards ⟨0, by omega⟩).2 = 1 :=
        (mem_altitudeLine_iff 1 _).mp (Q.guards_on_line ⟨0, by omega⟩)
      have hfull : T.Covers {Q.guards ⟨0, by omega⟩} := by
        rw [T.covers_iff]; intro p hp
        have hp' := (T.mem_graph_iff p).mp hp
        refine ⟨Q.guards ⟨0, by omega⟩, Finset.mem_singleton_self _,
          (T.fullyVisible_iff _ _).mp hcov0 p ((T.mem_subchain_iff _ _ p).mpr
            ⟨hp, Q.splits_zero.symm ▸ hp'.1, Q.splits_last.symm ▸ hp'.2.1⟩)⟩
      have hall := (T.covers_singleton_iff_mem_all_edgeUpperHalfPlane hmax.le).mp
        (show T.Covers {((Q.guards ⟨0, by omega⟩).1, 1)} by
          rwa [show ((Q.guards ⟨0, by omega⟩).1, 1) = Q.guards ⟨0, by omega⟩ from
            Prod.ext rfl hu2.symm])
      have he0 := (T.mem_edgeUpperHalfPlane_iff ⟨0, by omega⟩ _).mp (hall ⟨0, by omega⟩)
      have he2 := (T.mem_edgeUpperHalfPlane_iff ⟨2, by omega⟩ _).mp (hall ⟨2, by omega⟩)
      have h0L : T.leftVert ⟨0, by omega⟩ = (0, 0) := by rw [T.leftVert_eq]; rfl
      have h0R : T.rightVert ⟨0, by omega⟩ = (1, 1) := by rw [T.rightVert_eq]; rfl
      have h2L : T.leftVert ⟨2, by omega⟩ = (2, 1) := by rw [T.leftVert_eq]; rfl
      have h2R : T.rightVert ⟨2, by omega⟩ = (3, 0) := by rw [T.rightVert_eq]; rfl
      rw [T.edgeLine_eq, T.edgeSlope_eq, h0L, h0R] at he0
      rw [T.edgeLine_eq, T.edgeSlope_eq, h2L, h2R] at he2
      norm_num at he0 he2; linarith
  · rw [T.isOptimalBATCAltitude_iff]
    exact ⟨hmax.le, fun h' hh' => hmax ▸ ((T.batcFeasible_iff 2 h').mp hh').1⟩
  · rw [T.isVertexPartition_iff]; push Not
    refine ⟨⟨1, by omega⟩, fun w => ?_⟩
    fin_cases w <;> simp [P, splits, T, v] <;> norm_num

/-! ### Half-plane intersections $\mathcal{E}(i, j)$, $\mathcal{E}^+(i, j)$, and $\mathcal{E}^-$ -/

/-- The intersection $\mathcal{E}(i, j) = \bigcap_{i \le e < j} e^+$ of upper half-planes of edges
$v_i v_{i+1}, \dots, v_{j-1} v_j$ (`main.tex:1024`). -/
def subchainRegion (i j : ℕ) : Set (ℝ × ℝ) :=
  {p | ∀ e : Fin T.numEdges, i ≤ e.val → e.val < j → p ∈ T.edgeUpperHalfPlane e}

/-- Membership in `subchainRegion`. -/
theorem mem_subchainRegion_iff (i j : ℕ) (p : ℝ × ℝ) :
    p ∈ T.subchainRegion i j ↔
      ∀ e : Fin T.numEdges, i ≤ e.val → e.val < j → p ∈ T.edgeUpperHalfPlane e := Iff.rfl

/-- Positive-slope half-plane intersection $\mathcal{E}^+(i, j)$ (`main.tex:1042`). -/
def posHalfPlanes (i j : ℕ) : Set (ℝ × ℝ) :=
  {p | ∀ e : Fin T.numEdges, i ≤ e.val → e.val < j → 0 < T.edgeSlope e →
    p ∈ T.edgeUpperHalfPlane e}

/-- Membership in `posHalfPlanes`. -/
theorem mem_posHalfPlanes_iff (i j : ℕ) (p : ℝ × ℝ) :
    p ∈ T.posHalfPlanes i j ↔
      ∀ e : Fin T.numEdges, i ≤ e.val → e.val < j → 0 < T.edgeSlope e →
        p ∈ T.edgeUpperHalfPlane e := Iff.rfl

/-- Negative-slope half-plane intersection $\mathcal{E}^-(i, j)$ (`main.tex:1042`). -/
def negHalfPlanes (i j : ℕ) : Set (ℝ × ℝ) :=
  {p | ∀ e : Fin T.numEdges, i ≤ e.val → e.val < j → T.edgeSlope e < 0 →
    p ∈ T.edgeUpperHalfPlane e}

/-- Membership in `negHalfPlanes`. -/
theorem mem_negHalfPlanes_iff (i j : ℕ) (p : ℝ × ℝ) :
    p ∈ T.negHalfPlanes i j ↔
      ∀ e : Fin T.numEdges, i ≤ e.val → e.val < j → T.edgeSlope e < 0 →
        p ∈ T.edgeUpperHalfPlane e := Iff.rfl

/-- On $\{y \ge y(T)\}$, horizontal edges are automatically satisfied, so
$\mathcal{E}(i, j) = \mathcal{E}^+(i, j) \cap \mathcal{E}^-(i, j)$. -/
theorem mem_subchainRegion_iff_pos_neg {i j : ℕ} {p : ℝ × ℝ} (hp : T.maxY ≤ p.2) :
    p ∈ T.subchainRegion i j ↔ p ∈ T.posHalfPlanes i j ∧ p ∈ T.negHalfPlanes i j := by
  constructor
  · intro h; exact ⟨fun e h1 h2 _ => h e h1 h2, fun e h1 h2 _ => h e h1 h2⟩
  · rintro ⟨hpos, hneg⟩ e h1 h2
    rcases lt_trichotomy (T.edgeSlope e) 0 with hlt | heq | hgt
    · exact hneg e h1 h2 hlt
    · rw [T.mem_edgeUpperHalfPlane_iff, T.edgeLine_eq, heq, zero_mul, add_zero]
      exact (T.point_y_le_maxY (T.leftVert_mem_graph e)).trans hp
    · exact hpos e h1 h2 hgt

/-- Vertical monotonicity of `subchainRegion`. -/
theorem mem_subchainRegion_of_y_le {i j : ℕ} {x h₁ h₂ : ℝ}
    (hm : (x, h₁) ∈ T.subchainRegion i j) (hle : h₁ ≤ h₂) :
    (x, h₂) ∈ T.subchainRegion i j := fun e h1 h2 =>
  (T.mem_edgeUpperHalfPlane_iff e _).mpr
    (((T.mem_edgeUpperHalfPlane_iff e _).mp (hm e h1 h2)).trans hle)

/-- Anti-monotonicity of `subchainRegion` in the subchain interval `[i, j]`. -/
theorem subchainRegion_mono {i₁ i₂ j₁ j₂ : ℕ} (hi : i₁ ≤ i₂) (hj : j₂ ≤ j₁) :
    T.subchainRegion i₁ j₁ ⊆ T.subchainRegion i₂ j₂ :=
  fun _ hp e h1 h2 => hp e (hi.trans h1) (h2.trans_le hj)

/-- Clamping the $x$-coordinate of `(x, h) ∈ E(i, j)` (`h ≥ T.maxY`) into `[x(v_i), x(v_j)]`
keeps the point inside `E(i, j)`. -/
theorem subchainRegion_clamp_x {i j : ℕ} (hi : i < T.n) (hj : j < T.n) (hij : i ≤ j)
    {x h : ℝ} (hh : T.maxY ≤ h) (hm : (x, h) ∈ T.subchainRegion i j) :
    let x' := max (T.verts ⟨i, hi⟩).1 (min (T.verts ⟨j, hj⟩).1 x)
    (T.verts ⟨i, hi⟩).1 ≤ x' ∧ x' ≤ (T.verts ⟨j, hj⟩).1 ∧ (x', h) ∈ T.subchainRegion i j := by
  have hij_x : (T.verts ⟨i, hi⟩).1 ≤ (T.verts ⟨j, hj⟩).1 := T.strictMono_x.monotone hij
  dsimp only
  refine ⟨le_max_left _ _, max_le hij_x (min_le_left _ _), fun e h1 h2 => ?_⟩
  rw [T.mem_edgeUpperHalfPlane_iff]
  have he_hm : T.edgeLine e x ≤ h := (T.mem_edgeUpperHalfPlane_iff e _).mp (hm e h1 h2)
  have hvi_le : (T.verts ⟨i, hi⟩).1 ≤ (T.leftVert e).1 := by
    rw [T.leftVert_eq]; exact T.strictMono_x.monotone h1
  have hvj_ge : (T.rightVert e).1 ≤ (T.verts ⟨j, hj⟩).1 := by
    rw [T.rightVert_eq]; exact T.strictMono_x.monotone (by change e.val + 1 ≤ j; omega)
  rcases le_or_gt x (T.verts ⟨i, hi⟩).1 with hxi | hix
  · have hx' : max (T.verts ⟨i, hi⟩).1 (min (T.verts ⟨j, hj⟩).1 x) = (T.verts ⟨i, hi⟩).1 := by
      rw [min_eq_right (hxi.trans hij_x), max_eq_left hxi]
    rw [hx', T.edgeLine_eq]
    rcases le_or_gt 0 (T.edgeSlope e) with hs | hs
    · have : T.edgeSlope e * ((T.verts ⟨i, hi⟩).1 - (T.leftVert e).1) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos hs (sub_nonpos.mpr hvi_le)
      linarith [T.point_y_le_maxY (T.leftVert_mem_graph e)]
    · rw [T.edgeLine_eq] at he_hm; nlinarith
  · rcases le_or_gt (T.verts ⟨j, hj⟩).1 x with hjx | hxj
    · have hx' : max (T.verts ⟨i, hi⟩).1 (min (T.verts ⟨j, hj⟩).1 x) = (T.verts ⟨j, hj⟩).1 := by
        rw [min_eq_left hjx, max_eq_right hij_x]
      rw [hx']
      rcases le_or_gt (T.edgeSlope e) 0 with hs | hs
      · have hR : T.edgeLine e (T.verts ⟨j, hj⟩).1 =
            (T.rightVert e).2 + T.edgeSlope e * ((T.verts ⟨j, hj⟩).1 - (T.rightVert e).1) := by
          rw [← T.edgeLine_right e, T.edgeLine_eq, T.edgeLine_eq]; ring
        rw [hR]
        have : T.edgeSlope e * ((T.verts ⟨j, hj⟩).1 - (T.rightVert e).1) ≤ 0 :=
          mul_nonpos_of_nonpos_of_nonneg hs (sub_nonneg.mpr hvj_ge)
        linarith [T.point_y_le_maxY (T.rightVert_mem_graph e)]
      · rw [T.edgeLine_eq] at he_hm ⊢; nlinarith
    · have hx' : max (T.verts ⟨i, hi⟩).1 (min (T.verts ⟨j, hj⟩).1 x) = x := by
        rw [min_eq_right hxj.le, max_eq_right hix.le]
      rw [hx']; exact he_hm

/-- Helper: if a line `m_L * x + b_L` agrees with `p ∈ T.graph` (`x(v_i) ≤ p.1 < x(v_r)`) and
passes strictly below vertex `v_r`, then some edge `e` with `i ≤ e < r` lies strictly above the
line for all `x ≥ x(v_r)`. -/
private lemma exists_edge_in_range_above_line_right {i : ℕ} (hi : i < T.n) {p : ℝ × ℝ}
    {r : Fin T.n} {m_L b_L : ℝ} (hp : p ∈ T.graph) (hip : (T.verts ⟨i, hi⟩).1 ≤ p.1)
    (hrp : p.1 < (T.verts r).1)
    (hLp : m_L * p.1 + b_L = p.2) (hLr : m_L * (T.verts r).1 + b_L < (T.verts r).2) :
    ∃ e : Fin T.numEdges, i ≤ e.val ∧ e.val < r.val ∧
      ∀ x, (T.verts r).1 ≤ x → m_L * x + b_L < T.edgeLine e x := by
  suffices ∀ (k : ℕ) (hk : k < T.n), p.1 < (T.verts ⟨k, hk⟩).1 →
      m_L * (T.verts ⟨k, hk⟩).1 + b_L < (T.verts ⟨k, hk⟩).2 →
      ∃ e : Fin T.numEdges, i ≤ e.val ∧ e.val < k ∧
        ∀ x, (T.verts ⟨k, hk⟩).1 ≤ x → m_L * x + b_L < T.edgeLine e x from
    this r.val r.isLt hrp hLr
  intro k
  induction k with
  | zero =>
    intro hk hp0 _; exfalso
    have : (T.verts ⟨0, hk⟩).1 ≤ (T.verts ⟨i, hi⟩).1 := T.strictMono_x.monotone (Nat.zero_le i)
    linarith
  | succ k ih =>
    intro hk hp_lt hL_lt
    have hik : i ≤ k := by
      by_contra hlt
      have : (T.verts ⟨k + 1, hk⟩).1 ≤ (T.verts ⟨i, hi⟩).1 :=
        T.strictMono_x.monotone (Fin.mk_le_mk.mpr (by omega))
      linarith
    set e : Fin T.numEdges := ⟨k, by change k < T.n - 1; omega⟩
    have heL : T.leftVert e = T.verts ⟨k, by omega⟩ := by rw [T.leftVert_eq]; rfl
    have heR : T.rightVert e = T.verts ⟨k + 1, hk⟩ := by rw [T.rightVert_eq]; congr 1
    by_cases hprev : p.1 < (T.verts ⟨k, by omega⟩).1 ∧
        m_L * (T.verts ⟨k, by omega⟩).1 + b_L < (T.verts ⟨k, by omega⟩).2
    · obtain ⟨e', h1, h2, hgt'⟩ := ih (by omega) hprev.1 hprev.2
      have hvk_lt : (T.verts ⟨k, by omega⟩).1 < (T.verts ⟨k + 1, hk⟩).1 :=
        T.strictMono_x (by change k < k + 1; omega)
      exact ⟨e', h1, by omega, fun x hx => hgt' x (hvk_lt.le.trans hx)⟩
    · refine ⟨e, hik, Nat.lt_succ_self k, fun x hx => ?_⟩
      have hdx : 0 < (T.rightVert e).1 - (T.leftVert e).1 := T.edgeDx_pos e
      have hR_val : T.edgeLine e (T.rightVert e).1 = (T.verts ⟨k + 1, hk⟩).2 := by
        rw [T.edgeLine_right, heR]
      have hslope : m_L < T.edgeSlope e := by
        by_cases hpk : p.1 < (T.verts ⟨k, by omega⟩).1
        · have hge : (T.verts ⟨k, by omega⟩).2 ≤ m_L * (T.verts ⟨k, by omega⟩).1 + b_L :=
            not_lt.mp (fun h => hprev ⟨hpk, h⟩)
          rw [T.edgeSlope_eq, heL, heR, lt_div_iff₀ (heL ▸ heR ▸ hdx)]; linarith
        · have hkp : (T.leftVert e).1 ≤ p.1 := heL.symm ▸ not_lt.mp hpk
          have hp_eq : p.2 = T.edgeLine e p.1 := by
            rw [((T.mem_graph_iff p).mp hp).2.2, T.eval_eq_edgeLine hkp (heR.symm ▸ hp_lt.le)]
          rw [T.edgeLine_eq] at hp_eq
          have hR_eq : (T.verts ⟨k + 1, hk⟩).2 =
              (T.leftVert e).2 + T.edgeSlope e * ((T.verts ⟨k + 1, hk⟩).1 - (T.leftVert e).1) := by
            rw [← T.edgeLine_eq, ← heR, T.edgeLine_right, heR]
          nlinarith [sub_pos.mpr hp_lt]
      have hlin : T.edgeLine e x - (m_L * x + b_L) =
          ((T.verts ⟨k + 1, hk⟩).2 - (m_L * (T.verts ⟨k + 1, hk⟩).1 + b_L)) +
          (T.edgeSlope e - m_L) * (x - (T.verts ⟨k + 1, hk⟩).1) := by
        rw [T.edgeLine_eq, ← hR_val, T.edgeLine_eq, heR]; ring
      nlinarith

/-- Symmetric helper for leftward visibility inside `[v_i, v_j]`. -/
private lemma exists_edge_in_range_above_line_left {j : ℕ} (hj : j < T.n) {p : ℝ × ℝ}
    {r : Fin T.n} {m_L b_L : ℝ} (hp : p ∈ T.graph) (hpj : p.1 ≤ (T.verts ⟨j, hj⟩).1)
    (hrp : (T.verts r).1 < p.1)
    (hLp : m_L * p.1 + b_L = p.2) (hLr : m_L * (T.verts r).1 + b_L < (T.verts r).2) :
    ∃ e : Fin T.numEdges, r.val ≤ e.val ∧ e.val < j ∧
      ∀ x, x ≤ (T.verts r).1 → m_L * x + b_L < T.edgeLine e x := by
  suffices ∀ (d : ℕ) (k : ℕ) (hk : k < T.n), j - k = d →
      (T.verts ⟨k, hk⟩).1 < p.1 →
      m_L * (T.verts ⟨k, hk⟩).1 + b_L < (T.verts ⟨k, hk⟩).2 →
      ∃ e : Fin T.numEdges, k ≤ e.val ∧ e.val < j ∧
        ∀ x, x ≤ (T.verts ⟨k, hk⟩).1 → m_L * x + b_L < T.edgeLine e x from
    this (j - r.val) r.val r.isLt rfl hrp hLr
  intro d
  induction d with
  | zero =>
    intro k hk hd hkp _; exfalso
    have : (T.verts ⟨j, hj⟩).1 ≤ (T.verts ⟨k, hk⟩).1 :=
      T.strictMono_x.monotone (Fin.mk_le_mk.mpr (by omega))
    linarith
  | succ d ih =>
    intro k hk hd hkp hL_lt
    have hkj : k < j := by omega
    have hk1 : k + 1 < T.n := by omega
    set e : Fin T.numEdges := ⟨k, by change k < T.n - 1; omega⟩
    have heL : T.leftVert e = T.verts ⟨k, hk⟩ := by rw [T.leftVert_eq]; rfl
    have heR : T.rightVert e = T.verts ⟨k + 1, hk1⟩ := by rw [T.rightVert_eq]; congr 1
    by_cases hnext : (T.verts ⟨k + 1, hk1⟩).1 < p.1 ∧
        m_L * (T.verts ⟨k + 1, hk1⟩).1 + b_L < (T.verts ⟨k + 1, hk1⟩).2
    · obtain ⟨e', h1, h2, hgt'⟩ := ih (k + 1) hk1 (by omega) hnext.1 hnext.2
      have hvk_lt : (T.verts ⟨k, hk⟩).1 < (T.verts ⟨k + 1, hk1⟩).1 :=
        T.strictMono_x (by change k < k + 1; omega)
      exact ⟨e', by omega, h2, fun x hx => hgt' x (hx.trans hvk_lt.le)⟩
    · refine ⟨e, le_rfl, hkj, fun x hx => ?_⟩
      have hdx : 0 < (T.rightVert e).1 - (T.leftVert e).1 := T.edgeDx_pos e
      have hL_val : T.edgeLine e (T.leftVert e).1 = (T.verts ⟨k, hk⟩).2 := by
        rw [T.edgeLine_left, heL]
      have hslope : T.edgeSlope e < m_L := by
        by_cases hpk : (T.verts ⟨k + 1, hk1⟩).1 < p.1
        · have hge : (T.verts ⟨k + 1, hk1⟩).2 ≤ m_L * (T.verts ⟨k + 1, hk1⟩).1 + b_L :=
            not_lt.mp (fun h => hnext ⟨hpk, h⟩)
          rw [T.edgeSlope_eq, heL, heR, div_lt_iff₀ (heL ▸ heR ▸ hdx)]; linarith
        · have hpk' : p.1 ≤ (T.rightVert e).1 := heR.symm ▸ not_lt.mp hpk
          have hp_eq : p.2 = T.edgeLine e p.1 := by
            rw [((T.mem_graph_iff p).mp hp).2.2, T.eval_eq_edgeLine (heL.symm ▸ hkp.le) hpk']
          rw [T.edgeLine_eq, heL] at hp_eq
          nlinarith [sub_pos.mpr hkp]
      have hlin : T.edgeLine e x - (m_L * x + b_L) =
          ((T.verts ⟨k, hk⟩).2 - (m_L * (T.verts ⟨k, hk⟩).1 + b_L)) +
          (T.edgeSlope e - m_L) * (x - (T.verts ⟨k, hk⟩).1) := by
        rw [T.edgeLine_eq, heL]; ring
      nlinarith

/-- For a guard `(x, h)` at altitude `h ≥ T.maxY` with `x(v_i) ≤ x ≤ x(v_j)`, `(x, h)` covers the
subchain $T(v_i, v_j)$ if and only if `(x, h) ∈ E(i, j)`. -/
theorem fullyVisible_subchain_iff_mem_subchainRegion {i j : ℕ} (hi : i < T.n) (hj : j < T.n)
    (_hij : i ≤ j) {x h : ℝ} (hh : T.maxY ≤ h)
    (hix : (T.verts ⟨i, hi⟩).1 ≤ x) (hxj : x ≤ (T.verts ⟨j, hj⟩).1) :
    T.FullyVisible (T.subchain (T.verts ⟨i, hi⟩).1 (T.verts ⟨j, hj⟩).1) (x, h) ↔
      (x, h) ∈ T.subchainRegion i j := by
  constructor
  · intro hcov e h1 h2
    rw [T.fullyVisible_iff] at hcov
    have hL_in : T.leftVert e ∈ T.subchain (T.verts ⟨i, hi⟩).1 (T.verts ⟨j, hj⟩).1 :=
      (T.mem_subchain_iff _ _ _).mpr ⟨T.leftVert_mem_graph e,
        by rw [T.leftVert_eq]; exact T.strictMono_x.monotone h1,
        by rw [T.leftVert_eq]; exact T.strictMono_x.monotone (by change e.val ≤ j; omega)⟩
    have hR_in : T.rightVert e ∈ T.subchain (T.verts ⟨i, hi⟩).1 (T.verts ⟨j, hj⟩).1 :=
      (T.mem_subchain_iff _ _ _).mpr ⟨T.rightVert_mem_graph e,
        by rw [T.rightVert_eq]; exact T.strictMono_x.monotone (by change i ≤ e.val + 1; omega),
        by rw [T.rightVert_eq]; exact T.strictMono_x.monotone (by change e.val + 1 ≤ j; omega)⟩
    exact T.mem_edgeUpperHalfPlane_of_visible_endpoints hh (hcov _ hL_in) (hcov _ hR_in)
  · intro hm
    rw [T.fullyVisible_iff]
    intro p hp
    have hp' := (T.mem_subchain_iff _ _ p).mp hp
    rcases lt_trichotomy p.1 x with hpx | hpx | hxp
    · rw [T.visible_altitude_iff_right hh hp'.1 hpx]
      intro r hrp hrx
      by_contra hlt; push Not at hlt
      set m_L := (h - p.2) / (x - p.1)
      set b_L := p.2 - m_L * p.1
      have hdx : 0 < x - p.1 := sub_pos.mpr hpx
      have hLp : m_L * p.1 + b_L = p.2 := by dsimp only [b_L]; ring
      have hLx : m_L * x + b_L = h := by dsimp only [m_L, b_L]; field_simp [hdx.ne']; ring
      have hLr : m_L * (T.verts r).1 + b_L < (T.verts r).2 := by
        have h1 : m_L * ((T.verts r).1 - p.1) < (T.verts r).2 - p.2 := by
          dsimp only [m_L]; rw [div_mul_eq_mul_div, div_lt_iff₀ hdx]; linarith
        dsimp only [b_L]; linarith
      obtain ⟨e, he1, he2, hgt⟩ :=
        T.exists_edge_in_range_above_line_right hi hp'.1 hp'.2.1 hrp hLp hLr
      have hrj : r.val < j := by
        by_contra hge
        have h1 : (T.verts ⟨j, hj⟩).1 ≤ (T.verts r).1 :=
          T.strictMono_x.monotone (by change j ≤ r.val; omega)
        have hreq : (T.verts r).1 = x := le_antisymm hrx (hxj.trans h1)
        have hvy : (T.verts r).2 ≤ h := (T.vert_y_le_maxY r).trans hh
        rw [hreq] at hLr; linarith
      have he_le : T.edgeLine e x ≤ h :=
        (T.mem_edgeUpperHalfPlane_iff e _).mp (hm e he1 (he2.trans hrj))
      linarith [hgt x hrx]
    · rw [← hpx]; exact T.visible_vertical_of_maxY hh hp'.1
    · rw [T.visible_altitude_iff_left hh hp'.1 hxp]
      intro r hxr hrp
      by_contra hlt; push Not at hlt
      set m_L := (p.2 - h) / (p.1 - x)
      set b_L := p.2 - m_L * p.1
      have hdx : 0 < p.1 - x := sub_pos.mpr hxp
      have hLp : m_L * p.1 + b_L = p.2 := by dsimp only [b_L]; ring
      have hLx : m_L * x + b_L = h := by dsimp only [m_L, b_L]; field_simp [hdx.ne']; ring
      have hLr : m_L * (T.verts r).1 + b_L < (T.verts r).2 := by
        have h1 : m_L * ((T.verts r).1 - p.1) < (T.verts r).2 - p.2 := by
          dsimp only [m_L]
          have h2 : (p.2 - h) * (p.1 - (T.verts r).1) / (p.1 - x) > p.2 - (T.verts r).2 := by
            rw [gt_iff_lt, lt_div_iff₀ hdx]; linarith
          have heq : (p.2 - h) / (p.1 - x) * ((T.verts r).1 - p.1) =
              -((p.2 - h) * (p.1 - (T.verts r).1) / (p.1 - x)) := by ring
          linarith
        dsimp only [b_L]; linarith
      obtain ⟨e, he1, he2, hgt⟩ :=
        T.exists_edge_in_range_above_line_left hj hp'.1 hp'.2.2 hrp hLp hLr
      have hir : i < r.val := by
        by_contra hle
        have h1 : (T.verts r).1 ≤ (T.verts ⟨i, hi⟩).1 :=
          T.strictMono_x.monotone (by change r.val ≤ i; omega)
        have hreq : (T.verts r).1 = x := le_antisymm (h1.trans hix) hxr
        have hvy : (T.verts r).2 ≤ h := (T.vert_y_le_maxY r).trans hh
        rw [hreq] at hLr; linarith
      have he_le : T.edgeLine e x ≤ h :=
        (T.mem_edgeUpperHalfPlane_iff e _).mp (hm e (hir.le.trans he1) he2)
      linarith [hgt x hxr]

/-- Exact characterization of single-guard coverage of a vertex subchain $T(v_i, v_j)$ on $L(h)$:
a guard on $L(h)$ covers $T(v_i, v_j)$ iff $\mathcal{E}(i, j) \cap L(h) \ne \emptyset$. -/
theorem exists_guard_subchain_iff_exists_mem_subchainRegion {i j : ℕ} (hi : i < T.n) (hj : j < T.n)
    (hij : i ≤ j) {h : ℝ} (hh : T.maxY ≤ h) :
    (∃ u ∈ altitudeLine h,
      T.FullyVisible (T.subchain (T.verts ⟨i, hi⟩).1 (T.verts ⟨j, hj⟩).1) u) ↔
    ∃ x : ℝ, (x, h) ∈ T.subchainRegion i j := by
  constructor
  · rintro ⟨u, hu_line, hcov⟩
    obtain ⟨u', hu'_line, hix, hxj, hcov'⟩ := T.subchain_guard_on_x_range hh
      (T.xMin_le_vert_x _) (T.strictMono_x.monotone hij) (T.vert_x_le_xMax _) hu_line hcov
    have hu'2 : u'.2 = h := (mem_altitudeLine_iff _ _).mp hu'_line
    refine ⟨u'.1, (T.fullyVisible_subchain_iff_mem_subchainRegion hi hj hij hh hix hxj).mp ?_⟩
    rwa [show (u'.1, h) = u' from Prod.ext rfl hu'2.symm]
  · rintro ⟨x, hm⟩
    obtain ⟨hix, hxj, hm'⟩ := T.subchainRegion_clamp_x hi hj hij hh hm
    exact ⟨(_, h), (mem_altitudeLine_iff _ _).mpr rfl,
      (T.fullyVisible_subchain_iff_mem_subchainRegion hi hj hij hh hix hxj).mpr hm'⟩

/-! ### Canonical lowest vertex $w(i, j)$ and greedy reach characterization -/

/-- Exact specification of the canonical lowest vertex $w(i, j)$ of
$\mathcal{E}(i, j) \cap \{y \ge y(T)\}$: minimum altitude $y \ge y(T)$ in $\mathcal{E}(i, j)$,
and minimum $x \ge x(v_i)$ among points in $\mathcal{E}(i, j)$ attaining that minimum altitude. -/
def IsSubchainLowestVert (i j : ℕ) (hi : i < T.n) (w : ℝ × ℝ) : Prop :=
  T.maxY ≤ w.2 ∧ (T.verts ⟨i, hi⟩).1 ≤ w.1 ∧ w ∈ T.subchainRegion i j ∧
  ∀ p : ℝ × ℝ, T.maxY ≤ p.2 → p ∈ T.subchainRegion i j →
    w.2 ≤ p.2 ∧ (p.2 = w.2 → (T.verts ⟨i, hi⟩).1 ≤ p.1 → w.1 ≤ p.1)

/-- Characterization of `IsSubchainLowestVert`. -/
theorem isSubchainLowestVert_iff (i j : ℕ) (hi : i < T.n) (w : ℝ × ℝ) :
    T.IsSubchainLowestVert i j hi w ↔
      T.maxY ≤ w.2 ∧ (T.verts ⟨i, hi⟩).1 ≤ w.1 ∧ w ∈ T.subchainRegion i j ∧
      ∀ p : ℝ × ℝ, T.maxY ≤ p.2 → p ∈ T.subchainRegion i j →
        w.2 ≤ p.2 ∧ (p.2 = w.2 → (T.verts ⟨i, hi⟩).1 ≤ p.1 → w.1 ≤ p.1) := Iff.rfl

/-- Uniqueness of the canonical lowest vertex $w(i, j)$. -/
theorem isSubchainLowestVert_unique {i j : ℕ} {hi : i < T.n} {w₁ w₂ : ℝ × ℝ}
    (h1 : T.IsSubchainLowestVert i j hi w₁) (h2 : T.IsSubchainLowestVert i j hi w₂) :
    w₁ = w₂ := by
  have hy : w₁.2 = w₂.2 := le_antisymm (h1.2.2.2 w₂ h2.1 h2.2.2.1).1 (h2.2.2.2 w₁ h1.1 h1.2.2.1).1
  have hx : w₁.1 = w₂.1 := le_antisymm
    ((h1.2.2.2 w₂ h2.1 h2.2.2.1).2 hy.symm h2.2.1) ((h2.2.2.2 w₁ h1.1 h1.2.2.1).2 hy h1.2.1)
  exact Prod.ext hx hy

/-- Exact feasibility test from `IsSubchainLowestVert`: for `h ≥ T.maxY`,
$\mathcal{E}(i, j) \cap L(h) \ne \emptyset \iff w(i, j).2 \le h$. -/
theorem exists_mem_subchainRegion_iff_lowestVert_y_le {i j : ℕ} {hi : i < T.n} {w : ℝ × ℝ}
    (hw : T.IsSubchainLowestVert i j hi w) {h : ℝ} (hh : T.maxY ≤ h) :
    (∃ x : ℝ, (x, h) ∈ T.subchainRegion i j) ↔ w.2 ≤ h :=
  ⟨fun ⟨x, hx⟩ => (hw.2.2.2 (x, h) hh hx).1,
   fun hle => ⟨w.1, T.mem_subchainRegion_of_y_le hw.2.2.1 hle⟩⟩

/-- For `i ≤ j < T.n`, the canonical lowest vertex satisfies `w.1 ≤ (T.verts j).1`. -/
theorem isSubchainLowestVert_x_le {i j : ℕ} {hi : i < T.n} (hj : j < T.n) (hij : i ≤ j)
    {w : ℝ × ℝ} (hw : T.IsSubchainLowestVert i j hi w) :
    w.1 ≤ (T.verts ⟨j, hj⟩).1 := by
  obtain ⟨hix, hxj, hcm⟩ := T.subchainRegion_clamp_x hi hj hij hw.1 hw.2.2.1
  have hle := (hw.2.2.2 (max (T.verts ⟨i, hi⟩).1 (min (T.verts ⟨j, hj⟩).1 w.1), w.2) hw.1 hcm).2
    rfl hix
  exact hle.trans hxj

/-- Maximum vertex index `ℓ ≥ i` reachable by a single guard on $L(h)$ from vertex `i`. -/
noncomputable def batcMaxReach (i : Fin T.n) (h : ℝ) : Fin T.n :=
  let _ := Classical.decPred fun ℓ : Fin T.n =>
    i ≤ ℓ ∧ ∃ x : ℝ, (x, h) ∈ T.subchainRegion i.val ℓ.val
  let S := Finset.univ.filter fun ℓ : Fin T.n =>
    i ≤ ℓ ∧ ∃ x : ℝ, (x, h) ∈ T.subchainRegion i.val ℓ.val
  if hS : S.Nonempty then S.max' hS else i

/-- Specification of `batcMaxReach`: `i ≤ batcMaxReach i h`, `E(i, batcMaxReach i h) ∩ L(h) ≠ ∅`,
and every larger `ℓ` is infeasible. -/
theorem batcMaxReach_spec (i : Fin T.n) (h : ℝ) :
    i ≤ T.batcMaxReach i h ∧
    (∃ x : ℝ, (x, h) ∈ T.subchainRegion i.val (T.batcMaxReach i h).val) ∧
    ∀ ℓ : Fin T.n, i ≤ ℓ → (∃ x : ℝ, (x, h) ∈ T.subchainRegion i.val ℓ.val) →
      ℓ ≤ T.batcMaxReach i h := by
  let _inst := Classical.decPred fun ℓ : Fin T.n =>
    i ≤ ℓ ∧ ∃ x : ℝ, (x, h) ∈ T.subchainRegion i.val ℓ.val
  unfold batcMaxReach
  dsimp only
  split_ifs with hS
  · have hm := Finset.mem_filter.mp (Finset.max'_mem _ hS)
    exact ⟨hm.2.1, hm.2.2, fun ℓ h1 h2 =>
      Finset.le_max' _ ℓ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1, h2⟩)⟩
  · exfalso; apply hS
    refine ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, le_rfl, (T.verts i).1,
      fun e h1 h2 => by omega⟩⟩

/-- Strict progress of `batcMaxReach` when `i < n - 1` and `h ≥ T.maxY`: a single guard always
covers at least one edge `v_i v_{i+1}`. -/
theorem batcMaxReach_gt_of_lt {i : Fin T.n} {h : ℝ} (hh : T.maxY ≤ h) (hi : i.val + 1 < T.n) :
    i < T.batcMaxReach i h := by
  set nxt : Fin T.n := ⟨i.val + 1, hi⟩
  have hfeas : ∃ x : ℝ, (x, h) ∈ T.subchainRegion i.val nxt.val := by
    refine ⟨(T.verts i).1, fun e h1 h2 => ?_⟩
    have heq : e.val = i.val := by change e.val < i.val + 1 at h2; omega
    have hL : (T.leftVert e).1 = (T.verts i).1 := by
      rw [T.leftVert_eq]; congr 2; exact Fin.ext heq
    rw [T.mem_edgeUpperHalfPlane_iff, ← hL, T.edgeLine_left]
    exact (T.point_y_le_maxY (T.leftVert_mem_graph e)).trans hh
  have hle := (T.batcMaxReach_spec i h).2.2 nxt (by change i.val ≤ i.val + 1; omega) hfeas
  exact lt_of_lt_of_le (by change i.val < i.val + 1; omega) hle

/-- Monotonicity of `batcMaxReach` in both starting vertex `i` and altitude `h`. -/
theorem batcMaxReach_mono {i₁ i₂ : Fin T.n} {h₁ h₂ : ℝ} (hi : i₁ ≤ i₂) (hh : h₁ ≤ h₂) :
    T.batcMaxReach i₁ h₁ ≤ T.batcMaxReach i₂ h₂ := by
  have ⟨_, ⟨x, hx⟩, _⟩ := T.batcMaxReach_spec i₁ h₁
  rcases le_or_gt (T.batcMaxReach i₁ h₁) i₂ with hle | hgt
  · exact hle.trans (T.batcMaxReach_spec i₂ h₂).1
  · exact (T.batcMaxReach_spec i₂ h₂).2.2 _ hgt.le
      ⟨x, T.subchainRegion_mono hi le_rfl (T.mem_subchainRegion_of_y_le hx hh)⟩

/-- Greedy vertex index reached by `k` guards at altitude `h`. -/
noncomputable def batcGreedyReach (k : ℕ) (h : ℝ) : Fin T.n :=
  match k with
  | 0 => ⟨0, by have := T.hn; omega⟩
  | k' + 1 => T.batcMaxReach (batcGreedyReach k' h) h

/-- Base value of `batcGreedyReach`: `0` guards stay at vertex `0`. -/
theorem batcGreedyReach_zero (h : ℝ) :
    T.batcGreedyReach 0 h = ⟨0, by have := T.hn; omega⟩ := by rfl

/-- Step equation for `batcGreedyReach`. -/
theorem batcGreedyReach_succ (k : ℕ) (h : ℝ) :
    T.batcGreedyReach (k + 1) h = T.batcMaxReach (T.batcGreedyReach k h) h := by rfl

/-- Monotonicity of `batcGreedyReach k h` in `h`. -/
theorem batcGreedyReach_mono_h (k : ℕ) {h₁ h₂ : ℝ} (hh : h₁ ≤ h₂) :
    T.batcGreedyReach k h₁ ≤ T.batcGreedyReach k h₂ := by
  induction k with
  | zero => exact le_rfl
  | succ k ih => exact T.batcMaxReach_mono ih hh

/-- Monotonicity of `batcGreedyReach k h` in `k`. -/
theorem batcGreedyReach_mono_k {k₁ k₂ : ℕ} (hk : k₁ ≤ k₂) (h : ℝ) :
    T.batcGreedyReach k₁ h ≤ T.batcGreedyReach k₂ h := by
  induction hk with
  | refl => exact le_rfl
  | step _ ih => exact ih.trans (T.batcMaxReach_spec (T.batcGreedyReach _ h) h).1

/-- Exact greedy characterization of `BATCFeasible`: for `h ≥ T.maxY`, `T.BATCFeasible k h` holds
if and only if `k` greedy guards reach the rightmost vertex `n - 1`. -/
theorem batcFeasible_iff_batcGreedyReach_eq (k : ℕ) {h : ℝ} (hh : T.maxY ≤ h) :
    T.BATCFeasible k h ↔ (T.batcGreedyReach k h).val = T.n - 1 := by
  constructor
  · intro hfeas
    obtain ⟨_, ⟨P⟩⟩ := (T.batcFeasible_iff k h).mp hfeas
    obtain ⟨P', hvp⟩ := T.exists_vertex_partition_of_batcPartition hh P
    choose v hv using (T.isVertexPartition_iff P').mp hvp
    have hv_mono : Monotone v := fun a b hab =>
      T.strictMono_x.le_iff_le.mp (hv a ▸ hv b ▸ P'.splits_mono hab)
    have hle_all : ∀ r : ℕ, (hr : r ≤ k) → v ⟨r, by omega⟩ ≤ T.batcGreedyReach r h := by
      intro r
      induction r with
      | zero =>
        intro hr
        have h0 : P'.splits 0 = (T.verts (v ⟨0, by omega⟩)).1 := hv ⟨0, by omega⟩
        rw [P'.splits_zero, T.xMin_eq, T.firstVert_eq] at h0
        have heq := T.strictMono_x.injective h0.symm
        rw [heq]; exact le_rfl
      | succ r ih =>
        intro hr
        have hprev := ih (by omega)
        set idx : Fin k := ⟨r, by omega⟩
        have hcov := P'.guards_cover idx
        have hl_eq : P'.splits idx.castSucc = (T.verts (v ⟨r, by omega⟩)).1 := hv ⟨r, by omega⟩
        have hr_eq : P'.splits idx.succ = (T.verts (v ⟨r + 1, by omega⟩)).1 :=
          hv ⟨r + 1, by omega⟩
        rw [hl_eq, hr_eq] at hcov
        have ⟨x, hx⟩ :=
          (T.exists_guard_subchain_iff_exists_mem_subchainRegion (v ⟨r, by omega⟩).isLt
          (v ⟨r + 1, by omega⟩).isLt (hv_mono (by change r ≤ r + 1; omega)) hh).mp
          ⟨P'.guards idx, P'.guards_on_line idx, hcov⟩
        change v ⟨r + 1, by omega⟩ ≤ T.batcMaxReach (T.batcGreedyReach r h) h
        rcases le_or_gt (v ⟨r + 1, by omega⟩) (T.batcGreedyReach r h) with hle | hgt
        · exact hle.trans (T.batcMaxReach_spec (T.batcGreedyReach r h) h).1
        · exact (T.batcMaxReach_spec (T.batcGreedyReach r h) h).2.2 _ hgt.le
            ⟨x, T.subchainRegion_mono hprev le_rfl hx⟩
    have hlast := hle_all k le_rfl
    have hk_eq : (v ⟨k, by omega⟩).val = T.n - 1 := by
      have h1 := hv ⟨k, by omega⟩
      change P'.splits (Fin.last k) = _ at h1
      rw [P'.splits_last, T.xMax_eq, T.lastVert_eq] at h1
      exact congrArg Fin.val (T.strictMono_x.injective h1.symm)
    have hlt := (T.batcGreedyReach k h).isLt
    change (v ⟨k, by omega⟩).val ≤ (T.batcGreedyReach k h).val at hlast
    omega
  · intro hreach
    rw [T.batcFeasible_iff]
    refine ⟨hh, ?_⟩
    have hcov_ex : ∀ i : Fin k, ∃ u ∈ altitudeLine h,
        T.FullyVisible (T.subchain (T.verts (T.batcGreedyReach i.val h)).1
          (T.verts (T.batcGreedyReach (i.val + 1) h)).1) u := by
      intro i
      have ⟨h1, ⟨x, hx⟩, _⟩ := T.batcMaxReach_spec (T.batcGreedyReach i.val h) h
      have hsucc : T.batcGreedyReach (i.val + 1) h =
          T.batcMaxReach (T.batcGreedyReach i.val h) h := rfl
      rw [hsucc]
      exact (T.exists_guard_subchain_iff_exists_mem_subchainRegion
        (T.batcGreedyReach i.val h).isLt (T.batcMaxReach (T.batcGreedyReach i.val h) h).isLt
        h1 hh).mpr ⟨x, hx⟩
    choose g hg_line hg_cov using hcov_ex
    refine ⟨⟨fun i => (T.verts (T.batcGreedyReach i.val h)).1, ?_, ?_, ?_, g, hg_line, hg_cov⟩⟩
    · rw [T.xMin_eq, T.firstVert_eq]; rfl
    · rw [T.xMax_eq, T.lastVert_eq]; congr 2; exact Fin.ext hreach
    · intro a b hab; exact T.strictMono_x.monotone (T.batcGreedyReach_mono_k hab h)

end Terrain

end Papers.arxiv_2505_02373
