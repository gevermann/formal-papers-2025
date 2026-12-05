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

public import Mathlib.Order.WithBot
public import Papers.arxiv_2505_02373.Defs
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Visibility Monotonicity, Extreme Guard Functions, and Shortest Path Tree Properties

This module formalizes Section 3.1 (Lemmas 2–7) of Byeonguk Kang, Hwi Kim, and Hee-Kap Ahn,
*"Guarding Terrains with Guards on a Line"* (`arXiv:2505.02373`).

## Main definitions

- `Papers.arxiv_2505_02373.segSlope`, `revSlope`, `rayHitX`: segment slopes and altitude-line
  ray intersections.
- `Papers.arxiv_2505_02373.Terrain.fPoint`, `Terrain.gPoint`: rightmost/leftmost guard
  positions $f(p, h) \in \mathbb{R} \cup \{+\infty\}$ and $g(p, h) \in \mathbb{R} \cup \{-\infty\}$
  on $L(h)$ seeing `p`.
- `Papers.arxiv_2505_02373.Terrain.fEdge`, `Terrain.gEdge`, `Terrain.fFunc`, `Terrain.gFunc`:
  edge visibility bounds $f(e, h), g(e, h)$ and extreme guard functions $f(h), g(h)$.
- `Papers.arxiv_2505_02373.Terrain.sptRightParent`, `Terrain.sptLeftParent`: parent maps
  $\pi_n(v)$ and $\pi_1(v)$ in $\mathsf{S}_n = \mathsf{SPT}(v_n)$ and
  $\mathsf{S}_1 = \mathsf{SPT}(v_1)$.

## Main results

- `Papers.arxiv_2505_02373.Terrain.not_visible_of_lt_x`, `not_visible_of_gt_x`: Lemma 4
  (`lem:ATC.visibility_of_left_guards`, `main.tex:430-437`).
- `Papers.arxiv_2505_02373.Terrain.two_guards_cover_necessary`: Lemma 2
  (`lem:ATC.guard_location_Necessary_Condition`, `lem:onlyIf`, `main.tex:396-402`).
- `Papers.arxiv_2505_02373.Terrain.visible_of_le_fFunc`, `visible_of_gFunc_le`: Lemma 5
  (`lem:ATC.f(h)_left_visible`, `main.tex:439-442`).
- `Papers.arxiv_2505_02373.Terrain.visSet_subset_visSet_fFunc`,
  `visSet_subset_visSet_gFunc`: Lemma 3 (`lem:ATC.g_1_location`, `main.tex:422-425`).
- `Papers.arxiv_2505_02373.Terrain.fPoint_vert_eq_rayHitX_sptRight`,
  `gPoint_vert_eq_rayHitX_sptLeft`, `lemma6_literal_counterexample`: Lemma 6
  (`lem:ATC.vertex_visibility_SPT`, `main.tex:489-494`).
- `Papers.arxiv_2505_02373.Terrain.fEdge_eq_case`, `gEdge_eq_case`: Lemma 7
  (`lem:ATC.edge_strong_visibility_case`, `main.tex:517-521`).
-/

public section

namespace Papers.arxiv_2505_02373

/-- Slope $(y(q) - y(p)) / (x(q) - x(p))$ of segment `pq`. -/
noncomputable def segSlope (p q : ℝ × ℝ) : ℝ :=
  (q.2 - p.2) / (q.1 - p.1)

/-- Formula for `segSlope`. -/
theorem segSlope_eq (p q : ℝ × ℝ) : segSlope p q = (q.2 - p.2) / (q.1 - p.1) := by rfl

/-- Leftward slope $(y(q) - y(p)) / (x(p) - x(q))$ for `q.1 < p.1`. -/
noncomputable def revSlope (p q : ℝ × ℝ) : ℝ :=
  (q.2 - p.2) / (p.1 - q.1)

/-- Formula for `revSlope`. -/
theorem revSlope_eq (p q : ℝ × ℝ) : revSlope p q = (q.2 - p.2) / (p.1 - q.1) := by rfl

/-- The $x$-coordinate where the line $\overline{pq}$ intersects $L(h)$ (for $y(p) \ne y(q)$). -/
noncomputable def rayHitX (p q : ℝ × ℝ) (h : ℝ) : ℝ :=
  p.1 + (h - p.2) * (q.1 - p.1) / (q.2 - p.2)

/-- Formula for `rayHitX`. -/
theorem rayHitX_eq (p q : ℝ × ℝ) (h : ℝ) :
    rayHitX p q h = p.1 + (h - p.2) * (q.1 - p.1) / (q.2 - p.2) := by rfl

/-- `rayHitX` is symmetric in `p` and `q` when `p.2 ≠ q.2`. -/
theorem rayHitX_symm {p q : ℝ × ℝ} {h : ℝ} (hne : q.2 - p.2 ≠ 0) :
    rayHitX p q h = rayHitX q p h := by
  unfold rayHitX
  have hne' : p.2 - q.2 ≠ 0 := by intro h0; exact hne (by linarith)
  field_simp [hne, hne']
  ring

/-- Algebraic equivalence between cross-product visibility bound and `x ≤ rayHitX p q h`
when `p.2 < q.2`. -/
theorem cross_le_iff_le_rayHitX {p q : ℝ × ℝ} {h x : ℝ} (hy : p.2 < q.2) :
    (q.2 - p.2) * (x - p.1) ≤ (h - p.2) * (q.1 - p.1) ↔ x ≤ rayHitX p q h := by
  have hdy : 0 < q.2 - p.2 := sub_pos.mpr hy
  unfold rayHitX
  constructor
  · intro hle
    have hdiv := (le_div_iff₀ hdy).mpr
      (by linarith : (x - p.1) * (q.2 - p.2) ≤ (h - p.2) * (q.1 - p.1))
    linarith
  · intro hle
    have hdiv : x - p.1 ≤ (h - p.2) * (q.1 - p.1) / (q.2 - p.2) := by linarith
    have hmul := (le_div_iff₀ hdy).mp hdiv
    linarith

/-- Algebraic equivalence between left-guard cross-product visibility bound and `rayHitX p q h ≤ x`
when `p.2 < q.2`. -/
theorem cross_le_iff_rayHitX_le {p q : ℝ × ℝ} {h x : ℝ} (hy : p.2 < q.2) :
    (q.2 - p.2) * (p.1 - x) ≤ (h - p.2) * (p.1 - q.1) ↔ rayHitX p q h ≤ x := by
  have hdy : 0 < q.2 - p.2 := sub_pos.mpr hy
  unfold rayHitX
  have hneg : (h - p.2) * (q.1 - p.1) / (q.2 - p.2) =
      -((h - p.2) * (p.1 - q.1) / (q.2 - p.2)) := by
    have hne := hdy.ne'
    field_simp [hne]
    ring
  constructor
  · intro hle
    have hdiv := (le_div_iff₀ hdy).mpr
      (by linarith : (p.1 - x) * (q.2 - p.2) ≤ (h - p.2) * (p.1 - q.1))
    linarith
  · intro hle
    have hdiv : p.1 - x ≤ (h - p.2) * (p.1 - q.1) / (q.2 - p.2) := by linarith
    have hmul := (le_div_iff₀ hdy).mp hdiv
    linarith

/-- If `p.1 < q.1` and `p.2 < q.2 ≤ h`, then `q.1 ≤ rayHitX p q h`. -/
theorem le_rayHitX_of_le_h {p q : ℝ × ℝ} {h : ℝ} (hx : p.1 < q.1) (hy : p.2 < q.2)
    (hh : q.2 ≤ h) : q.1 ≤ rayHitX p q h := by
  rw [← cross_le_iff_le_rayHitX hy]
  nlinarith [sub_pos.mpr hx, sub_pos.mpr hy]

/-- If `q.1 < p.1` and `p.2 < q.2 ≤ h`, then `rayHitX p q h ≤ q.1`. -/
theorem rayHitX_le_of_le_h {p q : ℝ × ℝ} {h : ℝ} (hx : q.1 < p.1) (hy : p.2 < q.2)
    (hh : q.2 ≤ h) : rayHitX p q h ≤ q.1 := by
  rw [← cross_le_iff_rayHitX_le hy]
  nlinarith [sub_pos.mpr hx, sub_pos.mpr hy]

namespace Terrain

variable (T : Terrain)

/-! ### Lemma 4: Horizontal visibility monotonicity (`lem:ATC.visibility_of_left_guards`) -/

/-- **Lemma 4 (part 1)** (`lem:ATC.visibility_of_left_guards`, `main.tex:430-433`):
For $u = (x_u, h) \in L(h)$ ($h \ge y(T)$) and $p \in T$ with $x_u < x(p)$, if $p$ is not visible
from $u$, then $p$ is not visible from any $w = (x_w, h) \in L(h)$ with $x_w < x_u$. -/
theorem not_visible_of_lt_x {h x_u x_w : ℝ} (hh : T.maxY ≤ h) {p : ℝ × ℝ} (hp : p ∈ T.graph)
    (hup : x_u < p.1) (hwu : x_w < x_u) (hnot : ¬ T.Visible (x_u, h) p) :
    ¬ T.Visible (x_w, h) p := by
  intro hvis_w
  apply hnot
  rw [T.visible_altitude_iff_left hh hp hup]
  rw [T.visible_altitude_iff_left hh hp (hwu.trans hup)] at hvis_w
  have ⟨hp1, hp2, hpy⟩ := (T.mem_graph_iff p).mp hp
  intro j hju hjp
  have hv := hvis_w j (hwu.le.trans hju) hjp
  have hhp : 0 ≤ h - p.2 := by
    have : p.2 ≤ T.maxY := hpy ▸ T.eval_le_maxY hp1 hp2
    linarith
  have h1 : 0 < p.1 - x_u := sub_pos.mpr hup
  have h2 : 0 < p.1 - x_w := sub_pos.mpr (hwu.trans hup)
  have h3 : 0 < p.1 - (T.verts j).1 := sub_pos.mpr hjp
  have h4 : 0 < x_u - x_w := sub_pos.mpr hwu
  rcases le_or_gt (T.verts j).2 p.2 with hjle | hjgt <;> nlinarith

/-- **Lemma 4 (part 2)** (`lem:ATC.visibility_of_left_guards`, `main.tex:434-437`):
For $u = (x_u, h) \in L(h)$ ($h \ge y(T)$) and $q \in T$ with $x(q) < x_u$, if $q$ is not visible
from $u$, then $q$ is not visible from any $w = (x_w, h) \in L(h)$ with $x_u < x_w$. -/
theorem not_visible_of_gt_x {h x_u x_w : ℝ} (hh : T.maxY ≤ h) {q : ℝ × ℝ} (hq : q ∈ T.graph)
    (hqu : q.1 < x_u) (huw : x_u < x_w) (hnot : ¬ T.Visible (x_u, h) q) :
    ¬ T.Visible (x_w, h) q := by
  intro hvis_w
  apply hnot
  rw [T.visible_altitude_iff_right hh hq hqu]
  rw [T.visible_altitude_iff_right hh hq (hqu.trans huw)] at hvis_w
  have ⟨hq1, hq2, hqy⟩ := (T.mem_graph_iff q).mp hq
  intro j hqj hju
  have hv := hvis_w j hqj (hju.trans huw.le)
  have hhq : 0 ≤ h - q.2 := by
    have : q.2 ≤ T.maxY := hqy ▸ T.eval_le_maxY hq1 hq2
    linarith
  have h1 : 0 < x_u - q.1 := sub_pos.mpr hqu
  have h2 : 0 < x_w - q.1 := sub_pos.mpr (hqu.trans huw)
  have h3 : 0 < (T.verts j).1 - q.1 := sub_pos.mpr hqj
  have h4 : 0 < x_w - x_u := sub_pos.mpr huw
  rcases le_or_gt (T.verts j).2 q.2 with hjle | hjgt <;> nlinarith

/-- Contrapositive of Lemma 4 (left): moving a guard rightward toward `p` preserves visibility. -/
theorem visible_of_le_le_x {h x_w x_u : ℝ} (hh : T.maxY ≤ h) {p : ℝ × ℝ}
    (hwu : x_w ≤ x_u) (hup : x_u ≤ p.1) (hvis : T.Visible (x_w, h) p) :
    T.Visible (x_u, h) p := by
  have hp := hvis.mem_graph
  have ⟨hp1, hp2, hpy⟩ := (T.mem_graph_iff p).mp hp
  rcases eq_or_lt_of_le hup with rfl | hlt_p
  · exact T.visible_vertical hp (hpy.trans_le ((T.eval_le_maxY hp1 hp2).trans hh))
  · rcases eq_or_lt_of_le hwu with rfl | hlt_w
    · exact hvis
    · by_contra hnot
      exact T.not_visible_of_lt_x hh hp hlt_p hlt_w hnot hvis

/-- Contrapositive of Lemma 4 (right): moving a guard leftward toward `q` preserves visibility. -/
theorem visible_of_x_le_le {h x_u x_w : ℝ} (hh : T.maxY ≤ h) {q : ℝ × ℝ}
    (hqu : q.1 ≤ x_u) (huw : x_u ≤ x_w) (hvis : T.Visible (x_w, h) q) :
    T.Visible (x_u, h) q := by
  have hq := hvis.mem_graph
  have ⟨hq1, hq2, hqy⟩ := (T.mem_graph_iff q).mp hq
  rcases eq_or_lt_of_le hqu with rfl | hlt_q
  · exact T.visible_vertical hq (hqy.trans_le ((T.eval_le_maxY hq1 hq2).trans hh))
  · rcases eq_or_lt_of_le huw with rfl | hlt_w
    · exact hvis
    · by_contra hnot
      exact T.not_visible_of_gt_x hh hq hlt_q hlt_w hnot hvis

/-- Convexity of visibility on $L(h)$: if `p` is visible from `(x₁, h)` and `(x₂, h)`,
then `p` is visible from `(x, h)` for every `x ∈ [x₁, x₂]`. -/
theorem visible_of_mem_Icc {h x₁ x₂ x : ℝ} (hh : T.maxY ≤ h) {p : ℝ × ℝ}
    (h1 : T.Visible (x₁, h) p) (h2 : T.Visible (x₂, h) p) (hx1 : x₁ ≤ x) (hx2 : x ≤ x₂) :
    T.Visible (x, h) p := by
  rcases le_total x p.1 with hxp | hpx
  · exact T.visible_of_le_le_x hh hx1 hxp h1
  · exact T.visible_of_x_le_le hh hpx hx2 h2

/-! ### Extreme visibility functions $f(p, h), g(p, h), f(e, h), g(e, h), f(h), g(h)$ -/

/-- Rightmost guard $x$-coordinate $f(p, h) \in \mathbb{R} \cup \{+\infty\}$ on $L(h)$ from which
`p` is visible (`main.tex:372-374`). Equals `⊤` when no vertex right of `p` lies strictly higher
than `p`. -/
noncomputable def fPoint (p : ℝ × ℝ) (h : ℝ) : WithTop ℝ :=
  Finset.univ.inf fun j : Fin T.n =>
    let _ := Classical.dec (p.1 < (T.verts j).1 ∧ p.2 < (T.verts j).2)
    if p.1 < (T.verts j).1 ∧ p.2 < (T.verts j).2 then (rayHitX p (T.verts j) h : WithTop ℝ) else ⊤

/-- Leftmost guard $x$-coordinate $g(p, h) \in \mathbb{R} \cup \{-\infty\}$ on $L(h)$ from which
`p` is visible (`main.tex:375-378`). Equals `⊥` when no vertex left of `p` lies strictly higher
than `p`. -/
noncomputable def gPoint (p : ℝ × ℝ) (h : ℝ) : WithBot ℝ :=
  Finset.univ.sup fun j : Fin T.n =>
    let _ := Classical.dec ((T.verts j).1 < p.1 ∧ p.2 < (T.verts j).2)
    if (T.verts j).1 < p.1 ∧ p.2 < (T.verts j).2 then (rayHitX p (T.verts j) h : WithBot ℝ) else ⊥

/-- Characterization of `x ≤ fPoint p h`. -/
theorem le_fPoint_iff {p : ℝ × ℝ} {h : ℝ} {z : WithTop ℝ} :
    z ≤ T.fPoint p h ↔
      ∀ j : Fin T.n, p.1 < (T.verts j).1 → p.2 < (T.verts j).2 →
        z ≤ (rayHitX p (T.verts j) h : WithTop ℝ) := by
  classical
  unfold fPoint
  rw [Finset.le_inf_iff]
  constructor
  · intro hinf j hx hy
    have h1 := hinf j (Finset.mem_univ j)
    simpa only [hx, hy, and_self, ↓reduceIte] using h1
  · intro hall j _
    split_ifs with hc
    · exact hall j hc.1 hc.2
    · exact le_top

/-- Characterization of `gPoint p h ≤ z`. -/
theorem gPoint_le_iff {p : ℝ × ℝ} {h : ℝ} {z : WithBot ℝ} :
    T.gPoint p h ≤ z ↔
      ∀ j : Fin T.n, (T.verts j).1 < p.1 → p.2 < (T.verts j).2 →
        (rayHitX p (T.verts j) h : WithBot ℝ) ≤ z := by
  classical
  unfold gPoint
  rw [Finset.sup_le_iff]
  constructor
  · intro hsup j hx hy
    have h1 := hsup j (Finset.mem_univ j)
    simpa only [hx, hy, and_self, ↓reduceIte] using h1
  · intro hall j _
    split_ifs with hc
    · exact hall j hc.1 hc.2
    · exact bot_le

/-- Bound `fPoint p h ≤ rayHitX p (T.verts j) h` for any higher vertex right of `p`. -/
theorem fPoint_le_rayHitX {p : ℝ × ℝ} {h : ℝ} {j : Fin T.n}
    (hx : p.1 < (T.verts j).1) (hy : p.2 < (T.verts j).2) :
    T.fPoint p h ≤ (rayHitX p (T.verts j) h : WithTop ℝ) :=
  (T.le_fPoint_iff.mp le_rfl) j hx hy

/-- Bound `rayHitX p (T.verts j) h ≤ gPoint p h` for any higher vertex left of `p`. -/
theorem rayHitX_le_gPoint {p : ℝ × ℝ} {h : ℝ} {j : Fin T.n}
    (hx : (T.verts j).1 < p.1) (hy : p.2 < (T.verts j).2) :
    (rayHitX p (T.verts j) h : WithBot ℝ) ≤ T.gPoint p h :=
  (T.gPoint_le_iff.mp le_rfl) j hx hy

/-- Always `p.1 ≤ fPoint p h` for `h ≥ T.maxY`. -/
theorem le_fPoint {p : ℝ × ℝ} {h : ℝ} (hh : T.maxY ≤ h) :
    (p.1 : WithTop ℝ) ≤ T.fPoint p h := by
  rw [T.le_fPoint_iff]
  intro j hx hy
  have hq := le_rayHitX_of_le_h hx hy ((T.vert_y_le_maxY j).trans hh)
  exact WithTop.coe_le_coe.mpr (hx.le.trans hq)

/-- Always `gPoint p h ≤ p.1` for `h ≥ T.maxY`. -/
theorem gPoint_le {p : ℝ × ℝ} {h : ℝ} (hh : T.maxY ≤ h) :
    T.gPoint p h ≤ (p.1 : WithBot ℝ) := by
  rw [T.gPoint_le_iff]
  intro j hx hy
  have hq := rayHitX_le_of_le_h hx hy ((T.vert_y_le_maxY j).trans hh)
  exact WithBot.coe_le_coe.mpr (hq.trans hx.le)

/-- Exact characterization of right visibility via `fPoint`. -/
theorem visible_right_iff_le_fPoint {h x : ℝ} (hh : T.maxY ≤ h) {p : ℝ × ℝ}
    (hp : p ∈ T.graph) (hpx : p.1 ≤ x) :
    T.Visible (x, h) p ↔ (x : WithTop ℝ) ≤ T.fPoint p h := by
  have ⟨hp1, hp2, hpy⟩ := (T.mem_graph_iff p).mp hp
  rw [T.le_fPoint_iff]
  rcases eq_or_lt_of_le hpx with rfl | hlt
  · constructor
    · intro _ j hx hy
      have hq := le_rayHitX_of_le_h hx hy ((T.vert_y_le_maxY j).trans hh)
      exact WithTop.coe_le_coe.mpr (hx.le.trans hq)
    · intro _
      exact T.visible_vertical hp (hpy.trans_le ((T.eval_le_maxY hp1 hp2).trans hh))
  · rw [T.visible_altitude_iff_right hh hp hlt]
    constructor
    · intro hverts j hx hy
      apply WithTop.coe_le_coe.mpr
      by_cases hju : (T.verts j).1 ≤ x
      · exact (cross_le_iff_le_rayHitX hy).mp (hverts j hx hju)
      · have hq := le_rayHitX_of_le_h hx hy ((T.vert_y_le_maxY j).trans hh)
        linarith [not_le.mp hju]
    · intro hinf j hjp hjx
      by_cases hy : p.2 < (T.verts j).2
      · exact (cross_le_iff_le_rayHitX hy).mpr (WithTop.coe_le_coe.mp (hinf j hjp hy))
      · have hyl : (T.verts j).2 ≤ p.2 := not_lt.mp hy
        have hhp : 0 ≤ h - p.2 := by
          have : p.2 ≤ T.maxY := hpy ▸ T.eval_le_maxY hp1 hp2
          linarith
        nlinarith [sub_pos.mpr hlt, sub_pos.mpr hjp]

/-- Exact characterization of left visibility via `gPoint`. -/
theorem visible_left_iff_gPoint_le {h x : ℝ} (hh : T.maxY ≤ h) {p : ℝ × ℝ}
    (hp : p ∈ T.graph) (hxp : x ≤ p.1) :
    T.Visible (x, h) p ↔ T.gPoint p h ≤ (x : WithBot ℝ) := by
  have ⟨hp1, hp2, hpy⟩ := (T.mem_graph_iff p).mp hp
  rw [T.gPoint_le_iff]
  rcases eq_or_lt_of_le hxp with rfl | hlt
  · constructor
    · intro _ j hx hy
      have hq := rayHitX_le_of_le_h hx hy ((T.vert_y_le_maxY j).trans hh)
      exact WithBot.coe_le_coe.mpr (hq.trans hx.le)
    · intro _
      exact T.visible_vertical hp (hpy.trans_le ((T.eval_le_maxY hp1 hp2).trans hh))
  · rw [T.visible_altitude_iff_left hh hp hlt]
    constructor
    · intro hverts j hx hy
      apply WithBot.coe_le_coe.mpr
      by_cases hju : x ≤ (T.verts j).1
      · exact (cross_le_iff_rayHitX_le hy).mp (hverts j hju hx)
      · have hq := rayHitX_le_of_le_h hx hy ((T.vert_y_le_maxY j).trans hh)
        linarith [not_le.mp hju]
    · intro hsup j hjx hjp
      by_cases hy : p.2 < (T.verts j).2
      · exact (cross_le_iff_rayHitX_le hy).mpr (WithBot.coe_le_coe.mp (hsup j hjp hy))
      · have hyl : (T.verts j).2 ≤ p.2 := not_lt.mp hy
        have hhp : 0 ≤ h - p.2 := by
          have : p.2 ≤ T.maxY := hpy ▸ T.eval_le_maxY hp1 hp2
          linarith
        nlinarith [sub_pos.mpr hlt, sub_pos.mpr hjp]

/-- Exact characterization of visibility of `p ∈ T.graph` from `(x, h)` (`h ≥ T.maxY`):
`p` is visible from `(x, h)` iff `g(p, h) ≤ x ≤ f(p, h)`. -/
theorem visible_iff_mem_gPoint_fPoint {h x : ℝ} (hh : T.maxY ≤ h) {p : ℝ × ℝ}
    (hp : p ∈ T.graph) :
    T.Visible (x, h) p ↔ T.gPoint p h ≤ (x : WithBot ℝ) ∧ (x : WithTop ℝ) ≤ T.fPoint p h := by
  rcases le_total x p.1 with hxp | hpx
  · rw [T.visible_left_iff_gPoint_le hh hp hxp]
    exact ⟨fun h1 => ⟨h1, (WithTop.coe_le_coe.mpr hxp).trans (T.le_fPoint hh)⟩, fun h => h.1⟩
  · rw [T.visible_right_iff_le_fPoint hh hp hpx]
    exact ⟨fun h1 => ⟨(T.gPoint_le hh).trans (WithBot.coe_le_coe.mpr hpx), h1⟩, fun h => h.2⟩

/-- Rightmost point $f(e, h)$ on $L(h)$ from which edge `e` is fully visible
(`main.tex:375-378`). -/
noncomputable def fEdge (i : Fin T.numEdges) (h : ℝ) : WithTop ℝ :=
  min (T.fPoint (T.leftVert i) h) (T.fPoint (T.rightVert i) h)

/-- Leftmost point $g(e, h)$ on $L(h)$ from which edge `e` is fully visible
(`main.tex:375-378`). -/
noncomputable def gEdge (i : Fin T.numEdges) (h : ℝ) : WithBot ℝ :=
  max (T.gPoint (T.leftVert i) h) (T.gPoint (T.rightVert i) h)

/-- Edge `e` is fully visible from `(x, h)` iff `g(e, h) ≤ x ≤ f(e, h)`. -/
theorem fullyVisible_edge_iff_mem_gEdge_fEdge {i : Fin T.numEdges} {h x : ℝ} (hh : T.maxY ≤ h) :
    T.FullyVisible (T.edgeSeg i) (x, h) ↔
      T.gEdge i h ≤ (x : WithBot ℝ) ∧ (x : WithTop ℝ) ≤ T.fEdge i h := by
  rw [T.fullyVisible_edge_iff_endpoints hh,
    T.visible_iff_mem_gPoint_fPoint hh (T.leftVert_mem_graph i),
    T.visible_iff_mem_gPoint_fPoint hh (T.rightVert_mem_graph i)]
  unfold fEdge gEdge
  simp only [max_le_iff, le_min_iff]
  tauto

/-- Always `gEdge i h ≤ leftVert i.1` for `h ≥ T.maxY`. -/
theorem gEdge_le_leftVert_x {i : Fin T.numEdges} {h : ℝ} (hh : T.maxY ≤ h) :
    T.gEdge i h ≤ ((T.leftVert i).1 : WithBot ℝ) := by
  have hfv := T.fullyVisible_edge_of_x_mem hh le_rfl (T.leftVert_x_lt_rightVert_x i).le
  exact ((T.fullyVisible_edge_iff_mem_gEdge_fEdge hh).mp hfv).1

/-- Always `rightVert i.1 ≤ fEdge i h` for `h ≥ T.maxY`. -/
theorem rightVert_x_le_fEdge {i : Fin T.numEdges} {h : ℝ} (hh : T.maxY ≤ h) :
    ((T.rightVert i).1 : WithTop ℝ) ≤ T.fEdge i h := by
  have hfv := T.fullyVisible_edge_of_x_mem hh (T.leftVert_x_lt_rightVert_x i).le le_rfl
  exact ((T.fullyVisible_edge_iff_mem_gEdge_fEdge hh).mp hfv).2

/-- Extreme leftmost-guard function $f(h) = \min_{e \subset T} f(e, h)$ (`main.tex:379-380`). -/
noncomputable def fFunc (h : ℝ) : WithTop ℝ :=
  Finset.univ.inf fun i : Fin T.numEdges => T.fEdge i h

/-- Extreme rightmost-guard function $g(h) = \max_{e \subset T} g(e, h)$ (`main.tex:381-383`). -/
noncomputable def gFunc (h : ℝ) : WithBot ℝ :=
  Finset.univ.sup fun i : Fin T.numEdges => T.gEdge i h

/-- `fFunc h ≤ fEdge i h` for every edge `i`. -/
theorem fFunc_le_fEdge (i : Fin T.numEdges) (h : ℝ) : T.fFunc h ≤ T.fEdge i h :=
  Finset.inf_le (Finset.mem_univ i)

/-- `gEdge i h ≤ gFunc h` for every edge `i`. -/
theorem gEdge_le_gFunc (i : Fin T.numEdges) (h : ℝ) : T.gEdge i h ≤ T.gFunc h :=
  Finset.le_sup (f := fun j : Fin T.numEdges => T.gEdge j h) (Finset.mem_univ i)

/-- Every vertex has `fFunc h ≤ fPoint (verts i) h`. -/
theorem fFunc_le_fPoint_vert (i : Fin T.n) (h : ℝ) :
    T.fFunc h ≤ T.fPoint (T.verts i) h := by
  by_cases hi : i.val < T.n - 1
  · let e : Fin T.numEdges := ⟨i.val, hi⟩
    have hl : T.leftVert e = T.verts i := by
      rw [T.leftVert_eq]
      congr 1
    exact (T.fFunc_le_fEdge e h).trans (hl ▸ min_le_left _ _)
  · let e : Fin T.numEdges := ⟨T.n - 2, by change T.n - 2 < T.n - 1; have := T.hn; omega⟩
    have hr : T.rightVert e = T.verts i := by
      rw [T.rightVert_eq]
      congr 1
      apply Fin.ext
      rw [T.rightIdx_val]
      change T.n - 2 + 1 = i.val
      have := i.isLt
      have := T.hn
      omega
    exact (T.fFunc_le_fEdge e h).trans (hr ▸ min_le_right _ _)

/-- Every vertex has `gPoint (verts i) h ≤ gFunc h`. -/
theorem gPoint_vert_le_gFunc (i : Fin T.n) (h : ℝ) :
    T.gPoint (T.verts i) h ≤ T.gFunc h := by
  by_cases hi : i.val < T.n - 1
  · let e : Fin T.numEdges := ⟨i.val, hi⟩
    have hl : T.leftVert e = T.verts i := by
      rw [T.leftVert_eq]
      congr 1
    exact (hl ▸ le_max_left _ _ : T.gPoint (T.verts i) h ≤ T.gEdge e h).trans (T.gEdge_le_gFunc e h)
  · let e : Fin T.numEdges := ⟨T.n - 2, by change T.n - 2 < T.n - 1; have := T.hn; omega⟩
    have hr : T.rightVert e = T.verts i := by
      rw [T.rightVert_eq]
      congr 1
      apply Fin.ext
      rw [T.rightIdx_val]
      change T.n - 2 + 1 = i.val
      have := i.isLt
      have := T.hn
      omega
    exact (hr ▸ le_max_right _ _ : T.gPoint (T.verts i) h ≤ T.gEdge e h).trans
      (T.gEdge_le_gFunc e h)

/-- `fFunc h` equals the infimum of `fPoint` over all vertices of `T`. -/
theorem fFunc_eq_inf_verts (h : ℝ) :
    T.fFunc h = Finset.univ.inf fun i : Fin T.n => T.fPoint (T.verts i) h := by
  apply le_antisymm
  · rw [Finset.le_inf_iff]
    intro i _
    exact T.fFunc_le_fPoint_vert i h
  · unfold fFunc
    rw [Finset.le_inf_iff]
    intro e _
    unfold fEdge
    rw [T.leftVert_eq, T.rightVert_eq]
    exact le_min (Finset.inf_le (Finset.mem_univ (T.leftIdx e)))
      (Finset.inf_le (Finset.mem_univ (T.rightIdx e)))

/-- `gFunc h` equals the supremum of `gPoint` over all vertices of `T`. -/
theorem gFunc_eq_sup_verts (h : ℝ) :
    T.gFunc h = Finset.univ.sup fun i : Fin T.n => T.gPoint (T.verts i) h := by
  apply le_antisymm
  · unfold gFunc
    rw [Finset.sup_le_iff]
    intro e _
    unfold gEdge
    rw [T.leftVert_eq, T.rightVert_eq]
    exact max_le
      (Finset.le_sup (f := fun i => T.gPoint (T.verts i) h) (Finset.mem_univ (T.leftIdx e)))
      (Finset.le_sup (f := fun i => T.gPoint (T.verts i) h) (Finset.mem_univ (T.rightIdx e)))
  · rw [Finset.sup_le_iff]
    intro i _
    exact T.gPoint_vert_le_gFunc i h

/-! ### Lemmas 2, 5, 3: Necessary conditions and greedy optimality for 2 guards -/

/-- **Lemma 2** (`lem:ATC.guard_location_Necessary_Condition`, `lem:onlyIf`, `main.tex:396-402`):
Two guards $u_1 = (x_1, h)$ and $u_2 = (x_2, h)$ on $L(h)$ ($h \ge y(T)$, $x_1 < x_2$) can guard
$T$ only if $x_1 \le f(h)$ and $g(h) \le x_2$. -/
theorem two_guards_cover_necessary {h x₁ x₂ : ℝ} (hh : T.maxY ≤ h) (hx : x₁ < x₂)
    (hcov : T.Covers {(x₁, h), (x₂, h)}) :
    (x₁ : WithTop ℝ) ≤ T.fFunc h ∧ T.gFunc h ≤ (x₂ : WithBot ℝ) := by
  rw [T.covers_iff] at hcov
  constructor
  · rw [T.fFunc_eq_inf_verts, Finset.le_inf_iff]
    intro i _
    by_contra hlt
    have hgt : T.fPoint (T.verts i) h < (x₁ : WithTop ℝ) := not_le.mp hlt
    have h1 : ¬ T.Visible (x₁, h) (T.verts i) := fun hv =>
      hgt.not_ge ((T.visible_iff_mem_gPoint_fPoint hh (T.vert_mem_graph i)).mp hv).2
    have h2 : ¬ T.Visible (x₂, h) (T.verts i) := fun hv =>
      (hgt.trans (WithTop.coe_lt_coe.mpr hx)).not_ge
        ((T.visible_iff_mem_gPoint_fPoint hh (T.vert_mem_graph i)).mp hv).2
    obtain ⟨u, hu, hvis⟩ := hcov (T.verts i) (T.vert_mem_graph i)
    simp only [Finset.mem_insert, Finset.mem_singleton] at hu
    rcases hu with rfl | rfl
    · exact h1 hvis
    · exact h2 hvis
  · rw [T.gFunc_eq_sup_verts, Finset.sup_le_iff]
    intro i _
    by_contra hlt
    have hgt : (x₂ : WithBot ℝ) < T.gPoint (T.verts i) h := not_le.mp hlt
    have h2 : ¬ T.Visible (x₂, h) (T.verts i) := fun hv =>
      hgt.not_ge ((T.visible_iff_mem_gPoint_fPoint hh (T.vert_mem_graph i)).mp hv).1
    have h1 : ¬ T.Visible (x₁, h) (T.verts i) := fun hv =>
      ((WithBot.coe_lt_coe.mpr hx).trans hgt).not_ge
        ((T.visible_iff_mem_gPoint_fPoint hh (T.vert_mem_graph i)).mp hv).1
    obtain ⟨u, hu, hvis⟩ := hcov (T.verts i) (T.vert_mem_graph i)
    simp only [Finset.mem_insert, Finset.mem_singleton] at hu
    rcases hu with rfl | rfl
    · exact h1 hvis
    · exact h2 hvis

/-- **Lemma 5 (part 1)** (`lem:ATC.f(h)_left_visible`, `main.tex:439-441`):
Any point $p \in T$ with $x(v_1) \le x(p) \le x$ (where $x \le f(h)$) is visible from $(x, h)$. -/
theorem visible_of_le_fFunc {h x : ℝ} (hh : T.maxY ≤ h) (hxf : (x : WithTop ℝ) ≤ T.fFunc h)
    {p : ℝ × ℝ} (hp : p ∈ T.graph) (hpx : p.1 ≤ x) : T.Visible (x, h) p := by
  have hp_union := T.graph_eq_iUnion_edgeSeg ▸ hp
  rcases Set.mem_iUnion.mp hp_union with ⟨i, hi⟩
  have hi' := (T.mem_edgeSeg_iff i p).mp hi
  have hg : T.gEdge i h ≤ (x : WithBot ℝ) :=
    (T.gEdge_le_leftVert_x hh).trans (WithBot.coe_le_coe.mpr (hi'.1.trans hpx))
  have hf : (x : WithTop ℝ) ≤ T.fEdge i h := hxf.trans (T.fFunc_le_fEdge i h)
  have hfv := (T.fullyVisible_edge_iff_mem_gEdge_fEdge hh).mpr ⟨hg, hf⟩
  exact (T.fullyVisible_iff _ _).mp hfv p hi

/-- **Lemma 5 (part 2)** (`lem:ATC.f(h)_left_visible`, `main.tex:441-442`):
Any point $q \in T$ with $x \le x(q) \le x(v_n)$ (where $g(h) \le x$) is visible from $(x, h)$. -/
theorem visible_of_gFunc_le {h x : ℝ} (hh : T.maxY ≤ h) (hgx : T.gFunc h ≤ (x : WithBot ℝ))
    {q : ℝ × ℝ} (hq : q ∈ T.graph) (hxq : x ≤ q.1) : T.Visible (x, h) q := by
  have hq_union := T.graph_eq_iUnion_edgeSeg ▸ hq
  rcases Set.mem_iUnion.mp hq_union with ⟨i, hi⟩
  have hi' := (T.mem_edgeSeg_iff i q).mp hi
  have hg : T.gEdge i h ≤ (x : WithBot ℝ) := (T.gEdge_le_gFunc i h).trans hgx
  have hf : (x : WithTop ℝ) ≤ T.fEdge i h :=
    (WithTop.coe_le_coe.mpr (hxq.trans hi'.2.1)).trans (T.rightVert_x_le_fEdge hh)
  have hfv := (T.fullyVisible_edge_iff_mem_gEdge_fEdge hh).mpr ⟨hg, hf⟩
  exact (T.fullyVisible_iff _ _).mp hfv q hi

/-- **Lemma 3 (part 1)** (`lem:ATC.g_1_location`, `main.tex:422-423`):
$\mathsf{Vis}(u) \subseteq \mathsf{Vis}(f(h))$ for any $u = (x, h) \in L(h)$ with
$x \le f_x \le f(h)$. -/
theorem visSet_subset_visSet_fFunc {h x fx : ℝ} (hh : T.maxY ≤ h)
    (hfx : (fx : WithTop ℝ) ≤ T.fFunc h) (hxfx : x ≤ fx) :
    T.visSet (x, h) ⊆ T.visSet (fx, h) := by
  intro p hp
  rw [T.mem_visSet_iff] at hp ⊢
  rcases le_total p.1 fx with hpf | hfp
  · exact T.visible_of_le_fFunc hh hfx hp.mem_graph hpf
  · exact T.visible_of_le_le_x hh hxfx hfp hp

/-- **Lemma 3 (part 2)** (`lem:ATC.g_1_location`, `main.tex:424-425`):
$\mathsf{Vis}(w) \subseteq \mathsf{Vis}(g(h))$ for any $w = (x, h) \in L(h)$ with
$g(h) \le g_x \le x$. -/
theorem visSet_subset_visSet_gFunc {h x gx : ℝ} (hh : T.maxY ≤ h)
    (hgx : T.gFunc h ≤ (gx : WithBot ℝ)) (hgxx : gx ≤ x) :
    T.visSet (x, h) ⊆ T.visSet (gx, h) := by
  intro q hq
  rw [T.mem_visSet_iff] at hq ⊢
  rcases le_total gx q.1 with hgq | hqg
  · exact T.visible_of_gFunc_le hh hgx hq.mem_graph hgq
  · exact T.visible_of_x_le_le hh hqg hgxx hq

/-! ### Shortest Path Trees $\mathsf{S}_n = \mathsf{SPT}(v_n)$ and
$\mathsf{S}_1 = \mathsf{SPT}(v_1)$ -/

/-- Minimum index among `j ∈ S` maximizing a real-valued score `val j`. -/
noncomputable def argMaxMinIdx {α : Type*} [LinearOrder α] (S : Finset α) (hS : S.Nonempty)
    (val : α → ℝ) : α :=
  let _ := Classical.decPred fun x : α => val x = S.sup' hS val
  (S.filter fun x => val x = S.sup' hS val).min' (by
    obtain ⟨x, hx, hxv⟩ := Finset.exists_mem_eq_sup' hS val
    exact ⟨x, Finset.mem_filter.mpr ⟨hx, hxv.symm⟩⟩)

/-- `argMaxMinIdx` returns a member of `S`. -/
theorem argMaxMinIdx_mem {α : Type*} [LinearOrder α] (S : Finset α) (hS : S.Nonempty)
    (val : α → ℝ) : argMaxMinIdx S hS val ∈ S := by
  classical
  exact (Finset.mem_filter.mp (Finset.min'_mem _ _)).1

/-- `argMaxMinIdx` achieves the maximum value on `S`. -/
theorem argMaxMinIdx_ge {α : Type*} [LinearOrder α] (S : Finset α) (hS : S.Nonempty)
    (val : α → ℝ) {x : α} (hx : x ∈ S) : val x ≤ val (argMaxMinIdx S hS val) := by
  classical
  have hmem := Finset.min'_mem (S.filter fun y => val y = S.sup' hS val) (by
    obtain ⟨y, hy, hyv⟩ := Finset.exists_mem_eq_sup' hS val
    exact ⟨y, Finset.mem_filter.mpr ⟨hy, hyv.symm⟩⟩)
  have heq : val (argMaxMinIdx S hS val) = S.sup' hS val := (Finset.mem_filter.mp hmem).2
  rw [heq]
  exact Finset.le_sup' val hx

/-- Any element strictly smaller than `argMaxMinIdx` has strictly smaller score. -/
theorem argMaxMinIdx_lt_strict {α : Type*} [LinearOrder α] (S : Finset α) (hS : S.Nonempty)
    (val : α → ℝ) {x : α} (hx : x ∈ S) (hlt : x < argMaxMinIdx S hS val) :
    val x < val (argMaxMinIdx S hS val) := by
  classical
  have hle := argMaxMinIdx_ge S hS val hx
  rcases eq_or_lt_of_le hle with heq | hstrict
  · exfalso
    have hsup : val (argMaxMinIdx S hS val) = S.sup' hS val := by
      have hmem := Finset.min'_mem (S.filter fun y => val y = S.sup' hS val) (by
        obtain ⟨y, hy, hyv⟩ := Finset.exists_mem_eq_sup' hS val
        exact ⟨y, Finset.mem_filter.mpr ⟨hy, hyv.symm⟩⟩)
      exact (Finset.mem_filter.mp hmem).2
    have hxmem : x ∈ S.filter fun y => val y = S.sup' hS val :=
      Finset.mem_filter.mpr ⟨hx, heq.trans hsup⟩
    exact hlt.not_ge (Finset.min'_le _ x hxmem)
  · exact hstrict

/-- Maximum index among `j ∈ S` maximizing a real-valued score `val j`. -/
noncomputable def argMaxMaxIdx {α : Type*} [LinearOrder α] (S : Finset α) (hS : S.Nonempty)
    (val : α → ℝ) : α :=
  let _ := Classical.decPred fun x : α => val x = S.sup' hS val
  (S.filter fun x => val x = S.sup' hS val).max' (by
    obtain ⟨x, hx, hxv⟩ := Finset.exists_mem_eq_sup' hS val
    exact ⟨x, Finset.mem_filter.mpr ⟨hx, hxv.symm⟩⟩)

/-- `argMaxMaxIdx` returns a member of `S`. -/
theorem argMaxMaxIdx_mem {α : Type*} [LinearOrder α] (S : Finset α) (hS : S.Nonempty)
    (val : α → ℝ) : argMaxMaxIdx S hS val ∈ S := by
  classical
  exact (Finset.mem_filter.mp (Finset.max'_mem _ _)).1

/-- `argMaxMaxIdx` achieves the maximum value on `S`. -/
theorem argMaxMaxIdx_ge {α : Type*} [LinearOrder α] (S : Finset α) (hS : S.Nonempty)
    (val : α → ℝ) {x : α} (hx : x ∈ S) : val x ≤ val (argMaxMaxIdx S hS val) := by
  classical
  have hmem := Finset.max'_mem (S.filter fun y => val y = S.sup' hS val) (by
    obtain ⟨y, hy, hyv⟩ := Finset.exists_mem_eq_sup' hS val
    exact ⟨y, Finset.mem_filter.mpr ⟨hy, hyv.symm⟩⟩)
  have heq : val (argMaxMaxIdx S hS val) = S.sup' hS val := (Finset.mem_filter.mp hmem).2
  rw [heq]
  exact Finset.le_sup' val hx

/-- Any element strictly larger than `argMaxMaxIdx` has strictly smaller score. -/
theorem argMaxMaxIdx_gt_strict {α : Type*} [LinearOrder α] (S : Finset α) (hS : S.Nonempty)
    (val : α → ℝ) {x : α} (hx : x ∈ S) (hgt : argMaxMaxIdx S hS val < x) :
    val x < val (argMaxMaxIdx S hS val) := by
  classical
  have hle := argMaxMaxIdx_ge S hS val hx
  rcases eq_or_lt_of_le hle with heq | hstrict
  · exfalso
    have hsup : val (argMaxMaxIdx S hS val) = S.sup' hS val := by
      have hmem := Finset.max'_mem (S.filter fun y => val y = S.sup' hS val) (by
        obtain ⟨y, hy, hyv⟩ := Finset.exists_mem_eq_sup' hS val
        exact ⟨y, Finset.mem_filter.mpr ⟨hy, hyv.symm⟩⟩)
      exact (Finset.mem_filter.mp hmem).2
    have hxmem : x ∈ S.filter fun y => val y = S.sup' hS val :=
      Finset.mem_filter.mpr ⟨hx, heq.trans hsup⟩
    exact hgt.not_ge (Finset.le_max' _ x hxmem)
  · exact hstrict

/-- Parent $\pi_n(v_i)$ of vertex `i` (`i.val + 1 < T.n`) in the right shortest path tree
$\mathsf{S}_n = \mathsf{SPT}(v_n)$ (`main.tex:485-487`). -/
noncomputable def sptRightParent (i : Fin T.n) (hi : i.val + 1 < T.n) : Fin T.n :=
  let S := Finset.univ.filter fun j : Fin T.n => i < j
  have hS : S.Nonempty := ⟨⟨i.val + 1, hi⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
    change i.val < i.val + 1; omega⟩⟩
  argMaxMinIdx S hS fun j => segSlope (T.verts i) (T.verts j)

/-- Parent $\pi_1(v_i)$ of vertex `i` (`0 < i.val`) in the left shortest path tree
$\mathsf{S}_1 = \mathsf{SPT}(v_1)$ (`main.tex:485-487`). -/
noncomputable def sptLeftParent (i : Fin T.n) (hi : 0 < i.val) : Fin T.n :=
  let S := Finset.univ.filter fun j : Fin T.n => j < i
  have hS : S.Nonempty := ⟨⟨i.val - 1, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
    change i.val - 1 < i.val; omega⟩⟩
  argMaxMaxIdx S hS fun j => revSlope (T.verts i) (T.verts j)

/-- `sptRightParent i hi` lies strictly to the right of `i`. -/
theorem sptRightParent_gt (i : Fin T.n) (hi : i.val + 1 < T.n) :
    i < T.sptRightParent i hi := by
  unfold sptRightParent
  dsimp only
  exact (Finset.mem_filter.mp (argMaxMinIdx_mem _ _ _)).2

/-- `sptLeftParent i hi` lies strictly to the left of `i`. -/
theorem sptLeftParent_lt (i : Fin T.n) (hi : 0 < i.val) :
    T.sptLeftParent i hi < i := by
  unfold sptLeftParent
  dsimp only
  exact (Finset.mem_filter.mp (argMaxMaxIdx_mem (Finset.univ.filter fun k : Fin T.n => k < i) _
    (fun k => revSlope (T.verts i) (T.verts k)))).2

/-- `sptRightParent i hi` maximizes `segSlope` among all `j > i`. -/
theorem sptRightParent_slope_ge (i : Fin T.n) (hi : i.val + 1 < T.n) {j : Fin T.n} (hij : i < j) :
    segSlope (T.verts i) (T.verts j) ≤
      segSlope (T.verts i) (T.verts (T.sptRightParent i hi)) := by
  unfold sptRightParent
  dsimp only
  exact argMaxMinIdx_ge (Finset.univ.filter fun k : Fin T.n => i < k) _
    (fun k => segSlope (T.verts i) (T.verts k)) (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hij⟩)

/-- Any vertex strictly between `i` and `sptRightParent i hi` has strictly smaller slope. -/
theorem sptRightParent_slope_strict_of_lt (i : Fin T.n) (hi : i.val + 1 < T.n) {j : Fin T.n}
    (hij : i < j) (hj : j < T.sptRightParent i hi) :
    segSlope (T.verts i) (T.verts j) <
      segSlope (T.verts i) (T.verts (T.sptRightParent i hi)) := by
  unfold sptRightParent at hj ⊢
  dsimp only at hj ⊢
  exact argMaxMinIdx_lt_strict (Finset.univ.filter fun k : Fin T.n => i < k) _
    (fun k => segSlope (T.verts i) (T.verts k)) (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hij⟩) hj

/-- `sptLeftParent i hi` maximizes `revSlope` among all `j < i`. -/
theorem sptLeftParent_slope_ge (i : Fin T.n) (hi : 0 < i.val) {j : Fin T.n} (hji : j < i) :
    revSlope (T.verts i) (T.verts j) ≤
      revSlope (T.verts i) (T.verts (T.sptLeftParent i hi)) := by
  unfold sptLeftParent
  dsimp only
  exact argMaxMaxIdx_ge (Finset.univ.filter fun k : Fin T.n => k < i) _
    (fun k => revSlope (T.verts i) (T.verts k)) (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hji⟩)

/-- Any vertex strictly between `sptLeftParent i hi` and `i` has strictly smaller `revSlope`. -/
theorem sptLeftParent_slope_strict_of_gt (i : Fin T.n) (hi : 0 < i.val) {j : Fin T.n}
    (hji : j < i) (hj : T.sptLeftParent i hi < j) :
    revSlope (T.verts i) (T.verts j) <
      revSlope (T.verts i) (T.verts (T.sptLeftParent i hi)) := by
  unfold sptLeftParent at hj ⊢
  dsimp only at hj ⊢
  exact argMaxMaxIdx_gt_strict (Finset.univ.filter fun k : Fin T.n => k < i) _
    (fun k => revSlope (T.verts i) (T.verts k)) (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hji⟩) hj

/-- Every vertex to the right of `i` lies on or below $\overline{v_i \pi_n(v_i)}$. -/
theorem vert_below_sptRightLine (i : Fin T.n) (hi : i.val + 1 < T.n) {j : Fin T.n} (hij : i < j) :
    (T.verts j).2 ≤ lineThrough (T.verts i) (T.verts (T.sptRightParent i hi)) (T.verts j).1 := by
  have hle := T.sptRightParent_slope_ge i hi hij
  rw [segSlope_eq, segSlope_eq] at hle
  rw [lineThrough_eq]
  have hdx : 0 < (T.verts j).1 - (T.verts i).1 := sub_pos.mpr (T.strictMono_x hij)
  have hmul := (div_le_iff₀ hdx).mp hle
  linarith

/-- Every vertex to the left of `i` lies on or below $\overline{v_i \pi_1(v_i)}$. -/
theorem vert_below_sptLeftLine (i : Fin T.n) (hi : 0 < i.val) {j : Fin T.n} (hji : j < i) :
    (T.verts j).2 ≤ lineThrough (T.verts i) (T.verts (T.sptLeftParent i hi)) (T.verts j).1 := by
  have hle := T.sptLeftParent_slope_ge i hi hji
  rw [revSlope_eq, revSlope_eq] at hle
  rw [lineThrough_eq]
  have hdx : 0 < (T.verts i).1 - (T.verts j).1 := sub_pos.mpr (T.strictMono_x hji)
  have hdxp : 0 < (T.verts i).1 - (T.verts (T.sptLeftParent i hi)).1 :=
    sub_pos.mpr (T.strictMono_x (T.sptLeftParent_lt i hi))
  have hmul := (div_le_iff₀ hdx).mp hle
  have hsign : ((T.verts (T.sptLeftParent i hi)).2 - (T.verts i).2) /
      ((T.verts (T.sptLeftParent i hi)).1 - (T.verts i).1) * ((T.verts j).1 - (T.verts i).1) =
      ((T.verts (T.sptLeftParent i hi)).2 - (T.verts i).2) /
        ((T.verts i).1 - (T.verts (T.sptLeftParent i hi)).1) * ((T.verts i).1 - (T.verts j).1) := by
    have h1 : (T.verts (T.sptLeftParent i hi)).1 - (T.verts i).1 ≠ 0 := by linarith
    have h2 : (T.verts i).1 - (T.verts (T.sptLeftParent i hi)).1 ≠ 0 := hdxp.ne'
    field_simp [h1, h2]
    ring
  linarith

/-- Uniqueness characterization of `sptRightParent`. -/
theorem eq_sptRightParent_iff (i : Fin T.n) (hi : i.val + 1 < T.n) (p : Fin T.n) :
    p = T.sptRightParent i hi ↔
      i < p ∧
      (∀ j : Fin T.n, i < j → segSlope (T.verts i) (T.verts j) ≤
        segSlope (T.verts i) (T.verts p)) ∧
      (∀ j : Fin T.n, i < j → j < p → segSlope (T.verts i) (T.verts j) <
        segSlope (T.verts i) (T.verts p)) := by
  constructor
  · rintro rfl
    exact ⟨T.sptRightParent_gt i hi, fun _ hj => T.sptRightParent_slope_ge i hi hj,
      fun _ hj1 hj2 => T.sptRightParent_slope_strict_of_lt i hi hj1 hj2⟩
  · rintro ⟨hip, hge, hlt⟩
    set q := T.sptRightParent i hi
    rcases lt_trichotomy p q with hpq | hpq | hqp
    · exfalso
      have h1 := T.sptRightParent_slope_strict_of_lt i hi hip hpq
      have h2 := hge q (T.sptRightParent_gt i hi)
      linarith
    · exact hpq
    · exfalso
      have h1 := hlt q (T.sptRightParent_gt i hi) hqp
      have h2 := T.sptRightParent_slope_ge i hi hip
      linarith

/-- Uniqueness characterization of `sptLeftParent`. -/
theorem eq_sptLeftParent_iff (i : Fin T.n) (hi : 0 < i.val) (p : Fin T.n) :
    p = T.sptLeftParent i hi ↔
      p < i ∧
      (∀ j : Fin T.n, j < i → revSlope (T.verts i) (T.verts j) ≤
        revSlope (T.verts i) (T.verts p)) ∧
      (∀ j : Fin T.n, p < j → j < i → revSlope (T.verts i) (T.verts j) <
        revSlope (T.verts i) (T.verts p)) := by
  constructor
  · rintro rfl
    exact ⟨T.sptLeftParent_lt i hi, fun _ hj => T.sptLeftParent_slope_ge i hi hj,
      fun _ hj1 hj2 => T.sptLeftParent_slope_strict_of_gt i hi hj2 hj1⟩
  · rintro ⟨hpi, hge, hlt⟩
    set q := T.sptLeftParent i hi
    rcases lt_trichotomy p q with hpq | hpq | hqp
    · exfalso
      have h1 := hlt q hpq (T.sptLeftParent_lt i hi)
      have h2 := T.sptLeftParent_slope_ge i hi hpi
      linarith
    · exact hpq
    · exfalso
      have h1 := T.sptLeftParent_slope_strict_of_gt i hi hpi hqp
      have h2 := hge q (T.sptLeftParent_lt i hi)
      linarith

/-! ### Lemma 6 (`lem:ATC.vertex_visibility_SPT`) and Counterexample for Non-Positive Slope -/

/-- **Lemma 6 (right, positive slope)** (`lem:ATC.vertex_visibility_SPT`, `main.tex:489-494`):
For a vertex $v_i$ ($i < n - 1$) whose SPT edge $v_i \pi_n(v_i)$ has strictly positive slope
($y(v_i) < y(\pi_n(v_i))$), $f(v_i, h) = L(h) \cap \overline{v_i \pi_n(v_i)}$ for all
$h \ge y(T)$. -/
theorem fPoint_vert_eq_rayHitX_sptRight {i : Fin T.n} (hi : i.val + 1 < T.n) {h : ℝ}
    (hh : T.maxY ≤ h) (hpos : (T.verts i).2 < (T.verts (T.sptRightParent i hi)).2) :
    T.fPoint (T.verts i) h =
      (rayHitX (T.verts i) (T.verts (T.sptRightParent i hi)) h : WithTop ℝ) := by
  set p := T.sptRightParent i hi
  have hip : i < p := T.sptRightParent_gt i hi
  have hxip : (T.verts i).1 < (T.verts p).1 := T.strictMono_x hip
  apply le_antisymm
  · exact T.fPoint_le_rayHitX hxip hpos
  · rw [T.le_fPoint_iff]
    intro j hxij hyij
    have hij : i < j := T.strictMono_x.lt_iff_lt.mp hxij
    have hslope := T.sptRightParent_slope_ge i hi hij
    rw [segSlope_eq, segSlope_eq] at hslope
    apply WithTop.coe_le_coe.mpr
    rw [rayHitX_eq, rayHitX_eq]
    have hdxj : 0 < (T.verts j).1 - (T.verts i).1 := sub_pos.mpr hxij
    have hdxp : 0 < (T.verts p).1 - (T.verts i).1 := sub_pos.mpr hxip
    have hdyj : 0 < (T.verts j).2 - (T.verts i).2 := sub_pos.mpr hyij
    have hdyp : 0 < (T.verts p).2 - (T.verts i).2 := sub_pos.mpr hpos
    have hhi : 0 ≤ h - (T.verts i).2 := sub_nonneg.mpr ((T.vert_y_le_maxY i).trans hh)
    have hcross : ((T.verts j).2 - (T.verts i).2) * ((T.verts p).1 - (T.verts i).1) ≤
        ((T.verts p).2 - (T.verts i).2) * ((T.verts j).1 - (T.verts i).1) :=
      (div_le_div_iff₀ hdxj hdxp).mp hslope
    have hdiv : ((T.verts p).1 - (T.verts i).1) / ((T.verts p).2 - (T.verts i).2) ≤
        ((T.verts j).1 - (T.verts i).1) / ((T.verts j).2 - (T.verts i).2) := by
      rw [div_le_div_iff₀ hdyp hdyj]
      linarith
    have hmul := mul_le_mul_of_nonneg_left hdiv hhi
    simp only [mul_div_assoc'] at hmul
    linarith

/-- **Lemma 6 (right, non-positive slope)**: when $y(\pi_n(v_i)) \le y(v_i)$, `fPoint` is `⊤`. -/
theorem fPoint_vert_eq_top_of_sptRight_le {i : Fin T.n} (hi : i.val + 1 < T.n) {h : ℝ}
    (hnonpos : (T.verts (T.sptRightParent i hi)).2 ≤ (T.verts i).2) :
    T.fPoint (T.verts i) h = ⊤ := by
  rw [eq_top_iff, T.le_fPoint_iff]
  intro j hxij hyij
  exfalso
  have hij : i < j := T.strictMono_x.lt_iff_lt.mp hxij
  have hslope := T.sptRightParent_slope_ge i hi hij
  rw [segSlope_eq, segSlope_eq] at hslope
  have h1 : 0 < ((T.verts j).2 - (T.verts i).2) / ((T.verts j).1 - (T.verts i).1) :=
    div_pos (sub_pos.mpr hyij) (sub_pos.mpr hxij)
  have h2 : ((T.verts (T.sptRightParent i hi)).2 - (T.verts i).2) /
      ((T.verts (T.sptRightParent i hi)).1 - (T.verts i).1) ≤ 0 :=
    div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hnonpos)
      (sub_nonneg.mpr (T.strictMono_x (T.sptRightParent_gt i hi)).le)
  linarith

/-- At the last vertex $v_n$, `fPoint` is always `⊤`. -/
theorem fPoint_lastVert_eq_top (h : ℝ) : T.fPoint T.lastVert h = ⊤ := by
  rw [eq_top_iff, T.le_fPoint_iff]
  intro j hx _
  exfalso
  have hle : (T.verts j).1 ≤ T.lastVert.1 := by
    rw [← T.xMax_eq]
    exact T.vert_x_le_xMax j
  exact hx.not_ge hle

/-- **Lemma 6 (left, negative slope)** (`lem:ATC.vertex_visibility_SPT`, `main.tex:489-494`):
For a vertex $v_i$ ($0 < i$) whose left SPT edge $\pi_1(v_i) v_i$ has strictly negative slope
($y(v_i) < y(\pi_1(v_i))$), $g(v_i, h) = L(h) \cap \overline{v_i \pi_1(v_i)}$ for all
$h \ge y(T)$. -/
theorem gPoint_vert_eq_rayHitX_sptLeft {i : Fin T.n} (hi : 0 < i.val) {h : ℝ}
    (hh : T.maxY ≤ h) (hpos : (T.verts i).2 < (T.verts (T.sptLeftParent i hi)).2) :
    T.gPoint (T.verts i) h =
      (rayHitX (T.verts i) (T.verts (T.sptLeftParent i hi)) h : WithBot ℝ) := by
  set p := T.sptLeftParent i hi
  have hpi : p < i := T.sptLeftParent_lt i hi
  have hxpi : (T.verts p).1 < (T.verts i).1 := T.strictMono_x hpi
  apply le_antisymm
  · rw [T.gPoint_le_iff]
    intro j hxji hyij
    have hji : j < i := T.strictMono_x.lt_iff_lt.mp hxji
    have hslope := T.sptLeftParent_slope_ge i hi hji
    rw [revSlope_eq, revSlope_eq] at hslope
    apply WithBot.coe_le_coe.mpr
    rw [rayHitX_eq, rayHitX_eq]
    have hdxj : 0 < (T.verts i).1 - (T.verts j).1 := sub_pos.mpr hxji
    have hdxp : 0 < (T.verts i).1 - (T.verts p).1 := sub_pos.mpr hxpi
    have hdyj : 0 < (T.verts j).2 - (T.verts i).2 := sub_pos.mpr hyij
    have hdyp : 0 < (T.verts p).2 - (T.verts i).2 := sub_pos.mpr hpos
    have hhi : 0 ≤ h - (T.verts i).2 := sub_nonneg.mpr ((T.vert_y_le_maxY i).trans hh)
    have hcross : ((T.verts j).2 - (T.verts i).2) * ((T.verts i).1 - (T.verts p).1) ≤
        ((T.verts p).2 - (T.verts i).2) * ((T.verts i).1 - (T.verts j).1) :=
      (div_le_div_iff₀ hdxj hdxp).mp hslope
    have hdiv : ((T.verts i).1 - (T.verts p).1) / ((T.verts p).2 - (T.verts i).2) ≤
        ((T.verts i).1 - (T.verts j).1) / ((T.verts j).2 - (T.verts i).2) := by
      rw [div_le_div_iff₀ hdyp hdyj]
      linarith
    have hmul := mul_le_mul_of_nonneg_left hdiv hhi
    have heq1 : (h - (T.verts i).2) * ((T.verts j).1 - (T.verts i).1) /
        ((T.verts j).2 - (T.verts i).2) =
        -((h - (T.verts i).2) * (((T.verts i).1 - (T.verts j).1) /
          ((T.verts j).2 - (T.verts i).2))) := by
      have hne := hdyj.ne'
      field_simp [hne]
      ring
    have heq2 : (h - (T.verts i).2) * ((T.verts p).1 - (T.verts i).1) /
        ((T.verts p).2 - (T.verts i).2) =
        -((h - (T.verts i).2) * (((T.verts i).1 - (T.verts p).1) /
          ((T.verts p).2 - (T.verts i).2))) := by
      have hne := hdyp.ne'
      field_simp [hne]
      ring
    linarith
  · exact T.rayHitX_le_gPoint hxpi hpos

/-- **Lemma 6 (left, non-negative slope)**: when $y(\pi_1(v_i)) \le y(v_i)$, `gPoint` is `⊥`. -/
theorem gPoint_vert_eq_bot_of_sptLeft_le {i : Fin T.n} (hi : 0 < i.val) {h : ℝ}
    (hnonpos : (T.verts (T.sptLeftParent i hi)).2 ≤ (T.verts i).2) :
    T.gPoint (T.verts i) h = ⊥ := by
  rw [eq_bot_iff, T.gPoint_le_iff]
  intro j hxji hyij
  exfalso
  have hji : j < i := T.strictMono_x.lt_iff_lt.mp hxji
  have hslope := T.sptLeftParent_slope_ge i hi hji
  rw [revSlope_eq, revSlope_eq] at hslope
  have h1 : 0 < ((T.verts j).2 - (T.verts i).2) / ((T.verts i).1 - (T.verts j).1) :=
    div_pos (sub_pos.mpr hyij) (sub_pos.mpr hxji)
  have h2 : ((T.verts (T.sptLeftParent i hi)).2 - (T.verts i).2) /
      ((T.verts i).1 - (T.verts (T.sptLeftParent i hi)).1) ≤ 0 :=
    div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hnonpos)
      (sub_nonneg.mpr (T.strictMono_x (T.sptLeftParent_lt i hi)).le)
  linarith

/-- At the first vertex $v_1$, `gPoint` is always `⊥`. -/
theorem gPoint_firstVert_eq_bot (h : ℝ) : T.gPoint T.firstVert h = ⊥ := by
  rw [eq_bot_iff, T.gPoint_le_iff]
  intro j hx _
  exfalso
  have hle : T.firstVert.1 ≤ (T.verts j).1 := by
    rw [← T.xMin_eq]
    exact T.xMin_le_vert_x j
  exact hx.not_ge hle

/-- **Formalization Note Counterexample for Literal Lemma 6** (`lem:ATC.vertex_visibility_SPT`,
`main.tex:489-494`): on the non-degenerate 4-vertex terrain
$\langle (0, 0), (1, 2), (2, 0), (3, 1) \rangle$ at altitude $h = 3 \ge y(T) = 2$,
vertex $v_1 = (1, 2)$ has parent $\pi_n(v_1) = v_3 = (3, 1)$ with negative slope $-1/2$, so
$\overline{v_1 \pi_n(v_1)} \cap L(3) = (-1, 3)$, whereas $v_1$ is visible from $(x, 3)$ for all
$x \ge 1$ (`fPoint = ⊤ ≠ (-1 : WithTop ℝ)`). -/
theorem lemma6_literal_counterexample :
    ∃ (T : Terrain) (i : Fin T.n) (hi : i.val + 1 < T.n) (h : ℝ),
      T.maxY ≤ h ∧
      T.fPoint (T.verts i) h ≠
        (rayHitX (T.verts i) (T.verts (T.sptRightParent i hi)) h : WithTop ℝ) ∧
      ∀ x : ℝ, (T.verts i).1 ≤ x → T.Visible (x, h) (T.verts i) := by
  let verts : Fin 4 → ℝ × ℝ
    | ⟨0, _⟩ => (0, 0)
    | ⟨1, _⟩ => (1, 2)
    | ⟨2, _⟩ => (2, 0)
    | ⟨3, _⟩ => (3, 1)
  have hmono : StrictMono (fun k : Fin 4 => (verts k).1) := by
    intro a b hab
    fin_cases a <;> fin_cases b <;> simp [Fin.lt_def] at hab <;> norm_num [verts]
  let T : Terrain := ⟨4, by omega, verts, hmono⟩
  have hmaxY : T.maxY ≤ 3 := by
    obtain ⟨k, hk⟩ := T.exists_vert_y_eq_maxY
    rw [← hk]
    fin_cases k <;> norm_num [T, verts]
  have hpi : T.sptRightParent ⟨1, by change 1 < 4; omega⟩ (by change 2 < 4; omega) =
      ⟨3, by change 3 < 4; omega⟩ := by
    symm
    rw [T.eq_sptRightParent_iff]
    refine ⟨by simp [Fin.lt_def], ?_, ?_⟩
    · intro j hj
      fin_cases j
      · simp at hj
      · simp at hj
      · norm_num [T, verts, segSlope]
      · exact le_rfl
    · intro j hj1 hj2
      fin_cases j
      · simp at hj1
      · simp at hj1
      · norm_num [T, verts, segSlope]
      · simp at hj2
  have htop : T.fPoint (T.verts ⟨1, by change 1 < 4; omega⟩) 3 = ⊤ := by
    apply T.fPoint_vert_eq_top_of_sptRight_le (by change 2 < 4; omega)
    rw [hpi]
    norm_num [T, verts]
  refine ⟨T, ⟨1, by change 1 < 4; omega⟩, by change 2 < 4; omega, 3, hmaxY, ?_, ?_⟩
  · rw [htop]
    exact WithTop.top_ne_coe
  · intro x hx
    rw [T.visible_right_iff_le_fPoint hmaxY (T.vert_mem_graph _) hx, htop]
    exact le_top

/-! ### Lemma 7 (`lem:ATC.edge_strong_visibility_case`, `main.tex:517-521`) -/

/-- **Lemma 7** (`lem:ATC.edge_strong_visibility_case`, `main.tex:517-521`):
For an edge $v v'$ (`e : Fin T.numEdges`) with $x(v) < x(v')$ and `e.val + 2 < T.n` and any
$h \ge y(T)$, $f(v v', h) = f(v, h)$ if $x(\pi_n(v)) < x(\pi_n(v'))$, and
$f(v v', h) = f(v', h)$ otherwise. -/
theorem fEdge_eq_case {e : Fin T.numEdges} (he : e.val + 2 < T.n) {h : ℝ} (hh : T.maxY ≤ h) :
    T.fEdge e h =
      if (T.verts (T.sptRightParent (T.leftIdx e) (by rw [T.leftIdx_val]; omega))).1 <
          (T.verts (T.sptRightParent (T.rightIdx e) (by rw [T.rightIdx_val]; omega))).1 then
        T.fPoint (T.leftVert e) h
      else
        T.fPoint (T.rightVert e) h := by
  have hlv : (T.leftIdx e).val + 1 < T.n := by rw [T.leftIdx_val]; omega
  have hrv : (T.rightIdx e).val + 1 < T.n := by rw [T.rightIdx_val]; omega
  set v := T.leftIdx e
  set v' := T.rightIdx e
  set pv := T.sptRightParent v hlv
  set pv' := T.sptRightParent v' hrv
  have hvv' : v < v' := by
    change (T.leftIdx e).val < (T.rightIdx e).val
    rw [T.leftIdx_val, T.rightIdx_val]; omega
  have hvpv : v < pv := T.sptRightParent_gt v hlv
  have hv'pv' : v' < pv' := T.sptRightParent_gt v' hrv
  unfold fEdge
  rw [T.leftVert_eq, T.rightVert_eq]
  split_ifs with hlt
  · have hpv_lt_pv' : pv < pv' := T.strictMono_x.lt_iff_lt.mp hlt
    have hpv_eq_v' : pv = v' := by
      have hv'_le_pv : v' ≤ pv := by
        change (T.rightIdx e).val ≤ pv.val
        have : (T.leftIdx e).val < pv.val := hvpv
        rw [T.leftIdx_val] at this; rw [T.rightIdx_val]
        omega
      rcases eq_or_lt_of_le hv'_le_pv with heq | hv'_lt_pv
      · exact heq.symm
      · exfalso
        have h1 := T.sptRightParent_slope_strict_of_lt v hlv hvv' hv'_lt_pv
        have h2 := T.sptRightParent_slope_ge v hlv (hvv'.trans hv'pv')
        have h3 := T.sptRightParent_slope_strict_of_lt v' hrv hv'_lt_pv hpv_lt_pv'
        rw [segSlope_eq, segSlope_eq] at h1 h2 h3
        have dx1 : 0 < (T.verts v').1 - (T.verts v).1 := sub_pos.mpr (T.strictMono_x hvv')
        have dx2 : 0 < (T.verts pv).1 - (T.verts v).1 := sub_pos.mpr (T.strictMono_x hvpv)
        have dx3 : 0 < (T.verts pv').1 - (T.verts v).1 :=
          sub_pos.mpr (T.strictMono_x (hvv'.trans hv'pv'))
        have dx4 : 0 < (T.verts pv).1 - (T.verts v').1 := sub_pos.mpr (T.strictMono_x hv'_lt_pv)
        have dx5 : 0 < (T.verts pv').1 - (T.verts v').1 := sub_pos.mpr (T.strictMono_x hv'pv')
        have c1 := (div_lt_div_iff₀ dx1 dx2).mp h1
        have c2 := (div_le_div_iff₀ dx3 dx2).mp h2
        have c3 := (div_lt_div_iff₀ dx4 dx5).mp h3
        have dx6 : 0 < (T.verts pv').1 - (T.verts pv).1 := sub_pos.mpr (T.strictMono_x hpv_lt_pv')
        nlinarith
    apply min_eq_left
    by_cases hpos' : (T.verts v').2 < (T.verts pv').2
    · have hslope_le : segSlope (T.verts v') (T.verts pv') ≤ segSlope (T.verts v) (T.verts v') := by
        have hle : segSlope (T.verts v) (T.verts pv') ≤ segSlope (T.verts v) (T.verts pv) :=
          T.sptRightParent_slope_ge v hlv (hvv'.trans hv'pv')
        rw [hpv_eq_v', segSlope_eq, segSlope_eq] at hle
        rw [segSlope_eq, segSlope_eq]
        have dx1 : 0 < (T.verts v').1 - (T.verts v).1 := sub_pos.mpr (T.strictMono_x hvv')
        have dx2 : 0 < (T.verts pv').1 - (T.verts v').1 := sub_pos.mpr (T.strictMono_x hv'pv')
        have dx3 : 0 < (T.verts pv').1 - (T.verts v).1 :=
          sub_pos.mpr (T.strictMono_x (hvv'.trans hv'pv'))
        rw [div_le_div_iff₀ dx3 dx1] at hle
        rw [div_le_div_iff₀ dx2 dx1]
        nlinarith
      have hpos : (T.verts v).2 < (T.verts v').2 := by
        have h1 : 0 < segSlope (T.verts v') (T.verts pv') :=
          div_pos (sub_pos.mpr hpos') (sub_pos.mpr (T.strictMono_x hv'pv'))
        have h2 : 0 < segSlope (T.verts v) (T.verts v') := h1.trans_le hslope_le
        rw [segSlope_eq] at h2
        have dx1 : 0 < (T.verts v').1 - (T.verts v).1 := sub_pos.mpr (T.strictMono_x hvv')
        have := (div_pos_iff_of_pos_right dx1).mp h2
        linarith
      have hpos_pv : (T.verts v).2 < (T.verts (T.sptRightParent v hlv)).2 := by
        change (T.verts v).2 < (T.verts pv).2
        rwa [hpv_eq_v']
      rw [T.fPoint_vert_eq_rayHitX_sptRight hlv hh hpos_pv,
        T.fPoint_vert_eq_rayHitX_sptRight hrv hh hpos']
      change (rayHitX (T.verts v) (T.verts pv) h : WithTop ℝ) ≤
        (rayHitX (T.verts v') (T.verts pv') h : WithTop ℝ)
      rw [hpv_eq_v']
      apply WithTop.coe_le_coe.mpr
      rw [rayHitX_symm (sub_pos.mpr hpos).ne', rayHitX_eq, rayHitX_eq]
      have dx1 : 0 < (T.verts v').1 - (T.verts v).1 := sub_pos.mpr (T.strictMono_x hvv')
      have dx2 : 0 < (T.verts pv').1 - (T.verts v').1 := sub_pos.mpr (T.strictMono_x hv'pv')
      have dy1 : 0 < (T.verts v').2 - (T.verts v).2 := sub_pos.mpr hpos
      have dy2 : 0 < (T.verts pv').2 - (T.verts v').2 := sub_pos.mpr hpos'
      have hhv' : 0 ≤ h - (T.verts v').2 := sub_nonneg.mpr ((T.vert_y_le_maxY v').trans hh)
      rw [segSlope_eq, segSlope_eq, div_le_div_iff₀ dx2 dx1] at hslope_le
      have hdiv : ((T.verts v').1 - (T.verts v).1) / ((T.verts v').2 - (T.verts v).2) ≤
          ((T.verts pv').1 - (T.verts v').1) / ((T.verts pv').2 - (T.verts v').2) := by
        rw [div_le_div_iff₀ dy1 dy2]
        linarith
      have hmul := mul_le_mul_of_nonneg_left hdiv hhv'
      have heq1 : (h - (T.verts v').2) * ((T.verts v).1 - (T.verts v').1) /
          ((T.verts v).2 - (T.verts v').2) =
          (h - (T.verts v').2) * (((T.verts v').1 - (T.verts v).1) /
            ((T.verts v').2 - (T.verts v).2)) := by
        have h1 : (T.verts v).2 - (T.verts v').2 ≠ 0 := by linarith
        have h2 : (T.verts v').2 - (T.verts v).2 ≠ 0 := dy1.ne'
        field_simp [h1, h2]
        ring
      have heq2 : (h - (T.verts v').2) * ((T.verts pv').1 - (T.verts v').1) /
          ((T.verts pv').2 - (T.verts v').2) =
          (h - (T.verts v').2) * (((T.verts pv').1 - (T.verts v').1) /
            ((T.verts pv').2 - (T.verts v').2)) := by
        rw [mul_div_assoc]
      linarith
    · rw [T.fPoint_vert_eq_top_of_sptRight_le hrv (not_lt.mp hpos')]
      exact le_top
  · have hpv'_le_pv : pv' ≤ pv := T.strictMono_x.le_iff_le.mp (not_lt.mp hlt)
    have hv'_lt_pv : v' < pv := hv'pv'.trans_le hpv'_le_pv
    apply min_eq_right
    by_cases hpos : (T.verts v).2 < (T.verts pv).2
    · have h1 := T.sptRightParent_slope_ge v hlv hvv'
      have h2 := T.sptRightParent_slope_ge v' hrv hv'_lt_pv
      rw [segSlope_eq, segSlope_eq] at h1 h2
      have dx1 : 0 < (T.verts v').1 - (T.verts v).1 := sub_pos.mpr (T.strictMono_x hvv')
      have dx2 : 0 < (T.verts pv).1 - (T.verts v).1 := sub_pos.mpr (T.strictMono_x hvpv)
      have dx3 : 0 < (T.verts pv).1 - (T.verts v').1 := sub_pos.mpr (T.strictMono_x hv'_lt_pv)
      have dx4 : 0 < (T.verts pv').1 - (T.verts v').1 := sub_pos.mpr (T.strictMono_x hv'pv')
      have c1 := (div_le_div_iff₀ dx1 dx2).mp h1
      have c2 := (div_le_div_iff₀ dx3 dx4).mp h2
      have hdy_pv : 0 < (T.verts pv).2 - (T.verts v).2 := sub_pos.mpr hpos
      have hslope_le : ((T.verts pv).2 - (T.verts v).2) * ((T.verts pv).1 - (T.verts v').1) ≤
          ((T.verts pv).2 - (T.verts v').2) * ((T.verts pv).1 - (T.verts v).1) := by
        nlinarith
      have hpos_pv : 0 < (T.verts pv).2 - (T.verts v').2 := by nlinarith
      have hpos' : (T.verts v').2 < (T.verts pv').2 := by
        have : 0 < ((T.verts pv').2 - (T.verts v').2) * ((T.verts pv).1 - (T.verts v').1) := by
          nlinarith
        nlinarith
      rw [T.fPoint_vert_eq_rayHitX_sptRight hlv hh hpos,
        T.fPoint_vert_eq_rayHitX_sptRight hrv hh hpos']
      apply WithTop.coe_le_coe.mpr
      have hhv_pv : (T.verts pv).2 ≤ h := (T.vert_y_le_maxY pv).trans hh
      rw [rayHitX_eq, rayHitX_eq, ← sub_nonneg]
      have hdyp' : 0 < (T.verts pv').2 - (T.verts v').2 := sub_pos.mpr hpos'
      have hstep1 : ((T.verts pv).2 - (T.verts v).2) * ((T.verts pv').1 - (T.verts v').1) ≤
          ((T.verts pv').2 - (T.verts v').2) * ((T.verts pv).1 - (T.verts v).1) := by
        nlinarith
      have hnum : 0 ≤ (h - (T.verts v).2) * ((T.verts pv).1 - (T.verts v).1) *
            ((T.verts pv').2 - (T.verts v').2) -
          (h - (T.verts v').2) * ((T.verts pv').1 - (T.verts v').1) *
            ((T.verts pv).2 - (T.verts v).2) -
          ((T.verts v').1 - (T.verts v).1) * ((T.verts pv).2 - (T.verts v).2) *
            ((T.verts pv').2 - (T.verts v').2) := by
        nlinarith
      have hdiv_nonneg := div_nonneg hnum (mul_pos hdy_pv hdyp').le
      have hident : (T.verts v).1 + (h - (T.verts v).2) * ((T.verts pv).1 - (T.verts v).1) /
            ((T.verts pv).2 - (T.verts v).2) -
          ((T.verts v').1 + (h - (T.verts v').2) * ((T.verts pv').1 - (T.verts v').1) /
            ((T.verts pv').2 - (T.verts v').2)) =
          ((h - (T.verts v).2) * ((T.verts pv).1 - (T.verts v).1) *
              ((T.verts pv').2 - (T.verts v').2) -
            (h - (T.verts v').2) * ((T.verts pv').1 - (T.verts v').1) *
              ((T.verts pv).2 - (T.verts v).2) -
            ((T.verts v').1 - (T.verts v).1) * ((T.verts pv).2 - (T.verts v).2) *
              ((T.verts pv').2 - (T.verts v').2)) /
          (((T.verts pv).2 - (T.verts v).2) * ((T.verts pv').2 - (T.verts v').2)) := by
        have hne1 := hdy_pv.ne'
        have hne2 := hdyp'.ne'
        field_simp [hne1, hne2]
        ring
      rw [hident]
      exact hdiv_nonneg
    · rw [T.fPoint_vert_eq_top_of_sptRight_le hlv (not_lt.mp hpos)]
      exact le_top

/-- Boundary case of Lemma 7 for the last edge $v_{n-1} v_n$:
$f(v_{n-1} v_n, h) = f(v_{n-1}, h)$. -/
theorem fEdge_last_eq (h : ℝ) :
    T.fEdge ⟨T.n - 2, by change T.n - 2 < T.n - 1; have := T.hn; omega⟩ h =
      T.fPoint (T.leftVert ⟨T.n - 2, by change T.n - 2 < T.n - 1; have := T.hn; omega⟩) h := by
  unfold fEdge
  have hrl :
      T.rightVert ⟨T.n - 2, by change T.n - 2 < T.n - 1; have := T.hn; omega⟩ = T.lastVert := by
    rw [T.rightVert_eq, T.lastVert_eq]
    congr 1
    apply Fin.ext
    rw [T.rightIdx_val]
    change T.n - 2 + 1 = T.n - 1
    have := T.hn
    omega
  rw [hrl, T.fPoint_lastVert_eq_top]
  exact min_eq_left le_top

/-- Symmetric **Lemma 7** for `gEdge` and $\mathsf{S}_1$: for `0 < e.val` and `T.maxY ≤ h`,
$g(v v', h) = g(v', h)$ if $x(\pi_1(v)) < x(\pi_1(v'))$, and $g(v v', h) = g(v, h)$ otherwise. -/
theorem gEdge_eq_case {e : Fin T.numEdges} (he : 0 < e.val) {h : ℝ} (hh : T.maxY ≤ h) :
    T.gEdge e h =
      if (T.verts (T.sptLeftParent (T.leftIdx e) (by rw [T.leftIdx_val]; omega))).1 <
          (T.verts (T.sptLeftParent (T.rightIdx e) (by rw [T.rightIdx_val]; omega))).1 then
        T.gPoint (T.rightVert e) h
      else
        T.gPoint (T.leftVert e) h := by
  have hlv : 0 < (T.leftIdx e).val := by rw [T.leftIdx_val]; omega
  have hrv : 0 < (T.rightIdx e).val := by rw [T.rightIdx_val]; omega
  set v := T.leftIdx e
  set v' := T.rightIdx e
  set pv := T.sptLeftParent v hlv
  set pv' := T.sptLeftParent v' hrv
  have hvv' : v < v' := by
    change (T.leftIdx e).val < (T.rightIdx e).val
    rw [T.leftIdx_val, T.rightIdx_val]; omega
  have hpvv : pv < v := T.sptLeftParent_lt v hlv
  have hpv'v' : pv' < v' := T.sptLeftParent_lt v' hrv
  unfold gEdge
  rw [T.leftVert_eq, T.rightVert_eq]
  split_ifs with hlt
  · have hpv_lt_pv' : pv < pv' := T.strictMono_x.lt_iff_lt.mp hlt
    have hpv'_eq_v : pv' = v := by
      have hpv'_le_v : pv' ≤ v := by
        change pv'.val ≤ (T.leftIdx e).val
        have : pv'.val < (T.rightIdx e).val := hpv'v'
        rw [T.rightIdx_val] at this; rw [T.leftIdx_val]
        omega
      rcases eq_or_lt_of_le hpv'_le_v with heq | hpv'_lt_v
      · exact heq
      · exfalso
        have h1 := T.sptLeftParent_slope_strict_of_gt v' hrv hvv' hpv'_lt_v
        have h2 := T.sptLeftParent_slope_ge v' hrv (hpvv.trans hvv')
        have h3 := T.sptLeftParent_slope_strict_of_gt v hlv hpv'_lt_v hpv_lt_pv'
        rw [revSlope_eq, revSlope_eq] at h1 h2 h3
        have dx1 : 0 < (T.verts v').1 - (T.verts v).1 := sub_pos.mpr (T.strictMono_x hvv')
        have dx2 : 0 < (T.verts v').1 - (T.verts pv').1 := sub_pos.mpr (T.strictMono_x hpv'v')
        have dx3 : 0 < (T.verts v').1 - (T.verts pv).1 :=
          sub_pos.mpr (T.strictMono_x (hpvv.trans hvv'))
        have dx4 : 0 < (T.verts v).1 - (T.verts pv').1 := sub_pos.mpr (T.strictMono_x hpv'_lt_v)
        have dx5 : 0 < (T.verts v).1 - (T.verts pv).1 := sub_pos.mpr (T.strictMono_x hpvv)
        have c1 := (div_lt_div_iff₀ dx1 dx2).mp h1
        have c2 := (div_le_div_iff₀ dx3 dx2).mp h2
        have c3 := (div_lt_div_iff₀ dx4 dx5).mp h3
        have dx6 : 0 < (T.verts pv').1 - (T.verts pv).1 := sub_pos.mpr (T.strictMono_x hpv_lt_pv')
        nlinarith
    apply max_eq_right
    by_cases hpos : (T.verts v).2 < (T.verts pv).2
    · have hslope_le : revSlope (T.verts v) (T.verts pv) ≤ revSlope (T.verts v') (T.verts v) := by
        have hle : revSlope (T.verts v') (T.verts pv) ≤ revSlope (T.verts v') (T.verts pv') :=
          T.sptLeftParent_slope_ge v' hrv (hpvv.trans hvv')
        rw [hpv'_eq_v, revSlope_eq, revSlope_eq] at hle
        rw [revSlope_eq, revSlope_eq]
        have dx1 : 0 < (T.verts v').1 - (T.verts v).1 := sub_pos.mpr (T.strictMono_x hvv')
        have dx2 : 0 < (T.verts v).1 - (T.verts pv).1 := sub_pos.mpr (T.strictMono_x hpvv)
        have dx3 : 0 < (T.verts v').1 - (T.verts pv).1 :=
          sub_pos.mpr (T.strictMono_x (hpvv.trans hvv'))
        rw [div_le_div_iff₀ dx3 dx1] at hle
        rw [div_le_div_iff₀ dx2 dx1]
        nlinarith
      have hpos' : (T.verts v').2 < (T.verts v).2 := by
        have h1 : 0 < revSlope (T.verts v) (T.verts pv) :=
          div_pos (sub_pos.mpr hpos) (sub_pos.mpr (T.strictMono_x hpvv))
        have h2 := h1.trans_le hslope_le
        rw [revSlope_eq] at h2
        have dx1 : 0 < (T.verts v').1 - (T.verts v).1 := sub_pos.mpr (T.strictMono_x hvv')
        have := (div_pos_iff_of_pos_right dx1).mp h2
        linarith
      have hpos_pv' : (T.verts v').2 < (T.verts (T.sptLeftParent v' hrv)).2 := by
        change (T.verts v').2 < (T.verts pv').2
        rwa [hpv'_eq_v]
      rw [T.gPoint_vert_eq_rayHitX_sptLeft hlv hh hpos,
        T.gPoint_vert_eq_rayHitX_sptLeft hrv hh hpos_pv']
      change (rayHitX (T.verts v) (T.verts pv) h : WithBot ℝ) ≤
        (rayHitX (T.verts v') (T.verts pv') h : WithBot ℝ)
      rw [hpv'_eq_v]
      apply WithBot.coe_le_coe.mpr
      rw [rayHitX_symm (sub_pos.mpr hpos').ne', rayHitX_eq, rayHitX_eq]
      have dx1 : 0 < (T.verts v').1 - (T.verts v).1 := sub_pos.mpr (T.strictMono_x hvv')
      have dx2 : 0 < (T.verts v).1 - (T.verts pv).1 := sub_pos.mpr (T.strictMono_x hpvv)
      have dy1 : 0 < (T.verts v).2 - (T.verts v').2 := sub_pos.mpr hpos'
      have dy2 : 0 < (T.verts pv).2 - (T.verts v).2 := sub_pos.mpr hpos
      have hhv : 0 ≤ h - (T.verts v).2 := sub_nonneg.mpr ((T.vert_y_le_maxY v).trans hh)
      rw [revSlope_eq, revSlope_eq, div_le_div_iff₀ dx2 dx1] at hslope_le
      have hdiv : ((T.verts v').1 - (T.verts v).1) / ((T.verts v).2 - (T.verts v').2) ≤
          ((T.verts v).1 - (T.verts pv).1) / ((T.verts pv).2 - (T.verts v).2) := by
        rw [div_le_div_iff₀ dy1 dy2]
        linarith
      have hmul := mul_le_mul_of_nonneg_left hdiv hhv
      have heq1 : (h - (T.verts v).2) * ((T.verts pv).1 - (T.verts v).1) /
          ((T.verts pv).2 - (T.verts v).2) =
          -((h - (T.verts v).2) * (((T.verts v).1 - (T.verts pv).1) /
            ((T.verts pv).2 - (T.verts v).2))) := by
        have hne := dy2.ne'
        field_simp [hne]
        ring
      have heq2 : (h - (T.verts v).2) * ((T.verts v').1 - (T.verts v).1) /
          ((T.verts v').2 - (T.verts v).2) =
          -((h - (T.verts v).2) * (((T.verts v').1 - (T.verts v).1) /
            ((T.verts v).2 - (T.verts v').2))) := by
        have h1 : (T.verts v').2 - (T.verts v).2 ≠ 0 := by linarith
        have h2 : (T.verts v).2 - (T.verts v').2 ≠ 0 := dy1.ne'
        field_simp [h1, h2]
        ring
      linarith
    · rw [T.gPoint_vert_eq_bot_of_sptLeft_le hlv (not_lt.mp hpos)]
      exact bot_le
  · have hpv'_le_pv : pv' ≤ pv := T.strictMono_x.le_iff_le.mp (not_lt.mp hlt)
    have hpv'_lt_v : pv' < v := hpv'_le_pv.trans_lt hpvv
    apply max_eq_left
    by_cases hpos' : (T.verts v').2 < (T.verts pv').2
    · have h1 := T.sptLeftParent_slope_ge v' hrv hvv'
      have h2 := T.sptLeftParent_slope_ge v hlv hpv'_lt_v
      rw [revSlope_eq, revSlope_eq] at h1 h2
      have dx1 : 0 < (T.verts v').1 - (T.verts v).1 := sub_pos.mpr (T.strictMono_x hvv')
      have dx2 : 0 < (T.verts v').1 - (T.verts pv').1 := sub_pos.mpr (T.strictMono_x hpv'v')
      have dx3 : 0 < (T.verts v).1 - (T.verts pv').1 := sub_pos.mpr (T.strictMono_x hpv'_lt_v)
      have dx4 : 0 < (T.verts v).1 - (T.verts pv).1 := sub_pos.mpr (T.strictMono_x hpvv)
      have c1 := (div_le_div_iff₀ dx1 dx2).mp h1
      have c2 := (div_le_div_iff₀ dx3 dx4).mp h2
      have hdyp' : 0 < (T.verts pv').2 - (T.verts v').2 := sub_pos.mpr hpos'
      have hslope_le : ((T.verts pv').2 - (T.verts v').2) * ((T.verts v).1 - (T.verts pv').1) ≤
          ((T.verts pv').2 - (T.verts v).2) * ((T.verts v').1 - (T.verts pv').1) := by
        nlinarith
      have hpos_pv' : 0 < (T.verts pv').2 - (T.verts v).2 := by nlinarith
      have hpos : (T.verts v).2 < (T.verts pv).2 := by
        have : 0 < ((T.verts pv).2 - (T.verts v).2) * ((T.verts v).1 - (T.verts pv').1) := by
          nlinarith
        nlinarith
      rw [T.gPoint_vert_eq_rayHitX_sptLeft hlv hh hpos,
        T.gPoint_vert_eq_rayHitX_sptLeft hrv hh hpos']
      apply WithBot.coe_le_coe.mpr
      have hhv_pv' : (T.verts pv').2 ≤ h := (T.vert_y_le_maxY pv').trans hh
      rw [rayHitX_eq, rayHitX_eq, ← sub_nonneg]
      have hdyp : 0 < (T.verts pv).2 - (T.verts v).2 := sub_pos.mpr hpos
      have hstep1 : ((T.verts pv').2 - (T.verts v').2) * ((T.verts v).1 - (T.verts pv).1) ≤
          ((T.verts pv).2 - (T.verts v).2) * ((T.verts v').1 - (T.verts pv').1) := by
        nlinarith
      have hnum : 0 ≤ (h - (T.verts v').2) * ((T.verts v').1 - (T.verts pv').1) *
            ((T.verts pv).2 - (T.verts v).2) -
          (h - (T.verts v).2) * ((T.verts v).1 - (T.verts pv).1) *
            ((T.verts pv').2 - (T.verts v').2) -
          ((T.verts v').1 - (T.verts v).1) * ((T.verts pv').2 - (T.verts v').2) *
            ((T.verts pv).2 - (T.verts v).2) := by
        nlinarith
      have hdiv_nonneg := div_nonneg hnum (mul_pos hdyp' hdyp).le
      have hident : (T.verts v).1 + (h - (T.verts v).2) * ((T.verts pv).1 - (T.verts v).1) /
            ((T.verts pv).2 - (T.verts v).2) -
          ((T.verts v').1 + (h - (T.verts v').2) * ((T.verts pv').1 - (T.verts v').1) /
            ((T.verts pv').2 - (T.verts v').2)) =
          ((h - (T.verts v').2) * ((T.verts v').1 - (T.verts pv').1) *
              ((T.verts pv).2 - (T.verts v).2) -
            (h - (T.verts v).2) * ((T.verts v).1 - (T.verts pv).1) *
              ((T.verts pv').2 - (T.verts v').2) -
            ((T.verts v').1 - (T.verts v).1) * ((T.verts pv').2 - (T.verts v').2) *
              ((T.verts pv).2 - (T.verts v).2)) /
          (((T.verts pv').2 - (T.verts v').2) * ((T.verts pv).2 - (T.verts v).2)) := by
        have hne1 := hdyp'.ne'
        have hne2 := hdyp.ne'
        field_simp [hne1, hne2]
        ring
      rw [hident]
      exact hdiv_nonneg
    · rw [T.gPoint_vert_eq_bot_of_sptLeft_le hrv (not_lt.mp hpos')]
      exact bot_le

/-- Boundary case of symmetric Lemma 7 for the first edge $v_0 v_1$: $g(v_0 v_1, h) = g(v_1, h)$. -/
theorem gEdge_first_eq (h : ℝ) :
    T.gEdge ⟨0, T.numEdges_pos⟩ h = T.gPoint (T.rightVert ⟨0, T.numEdges_pos⟩) h := by
  unfold gEdge
  have hfl : T.leftVert ⟨0, T.numEdges_pos⟩ = T.firstVert := by
    rw [T.leftVert_eq, T.firstVert_eq]
    rfl
  rw [hfl, T.gPoint_firstVert_eq_bot]
  exact max_eq_right bot_le

end Terrain

end Papers.arxiv_2505_02373
