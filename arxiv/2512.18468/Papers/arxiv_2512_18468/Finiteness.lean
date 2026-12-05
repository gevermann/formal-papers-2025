module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daniel Berend, Michael D. Boshernitzan, "A
   cop-robber game on metric graphs", arXiv:2512.18468, https://arxiv.org/abs/2512.18468v1.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Daniel Berend and Michael D. Boshernitzan,
"A cop-robber game on metric graphs", arXiv:2512.18468 (v1), https://arxiv.org/abs/2512.18468v1.
Original paper copyright (c) 2025 Daniel Berend and Michael D. Boshernitzan, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original authors
is implied. See Papers/arxiv_2512_18468/README.md.
-/

public import Papers.arxiv_2512_18468.CoveringWalk
public import Papers.arxiv_2512_18468.Stars
public import Papers.arxiv_2512_18468.OptimalStrategy

/-!
# Finiteness of the Critical Cop Speed on Compact Metric Graphs

This module formalizes the finiteness of the critical cop speed on every connected, combinatorially
compact metric multigraph (possibly carrying self-loops, parallel edges, or zero edges) from Daniel
Berend and Michael D. Boshernitzan (`arXiv:2512.18468v1`, Sections 2 and 5) under standard Lean
axioms:

1. **Vertex collar distance and tent projection onto $(k_v + 2)$-stars**: `collarDist`,
   `collarStar`, `collarStarProj`, and `collarStarIncl`, folding a radius-$r_0$ neighborhood
   ($3 r_0 \le \ell_e$) of each vertex $v$ onto a $(k_v + 2)$-star of arm length $r_0 / 2$ via
   $1$-Lipschitz maps satisfying `collarStarIncl (collarStarProj x) = x` for
   $\mathrm{collarDist}(v, x) < r_0 / 2$.
2. **Local vertex-collar clearing ($s_0 > 2 k_v + 1$)**: `exists_vertex_collar_clear_loop`,
   transferring the geometric schedule on `collarStar` (ending on a dummy arm) to obtain a closed
   speed-$s_0$ loop at $v$ that captures or forces $\mathrm{dist}(v, g(T_v)) \ge \varepsilon_v$.
3. **Two-stage global pursuit with $\alpha$-speedup**: splicing local clearing loops along the
   double-tree covering walk (Stage 1), following with a covering-walk sweep (Stage 2), and scaling
   speed by $\alpha \ge 1$ so duration drops below $\varepsilon_{\min} / 2$, trapping any surviving
   robber on one open edge where linear sweep captures (`exists_hasWinningSpeed`,
   `criticalSpeed_ne_top`, `criticalSpeed_lt_top`, `exists_winningSpeed_and_isOptimalStrategy`).

## Main declarations

- `collarDist`, `collarStar`, `collarStarProj`, `collarStarIncl`,
  `collarStarIncl_collarStarProj_of_lt`: $1$-Lipschitz vertex-collar distance, tent projection, and
  star inclusion around any vertex $v$.
- `exists_vertex_collar_clear_loop`: local vertex-collar clearing loop at speed $s_0 > 2 k_v + 1$.
- `exists_hasWinningSpeed`, `criticalSpeed_ne_top`, `criticalSpeed_lt_top`,
  `exists_winningSpeed_and_isOptimalStrategy`: finiteness of the critical cop speed and existence
  of an optimal cop strategy on every connected, combinatorially compact metric multigraph.

## Source correspondence

- `arXiv:2512.18468v1`, Section 2 and Section 5 (proof):
  `collarDist`, `collarStarProj`, `collarStarIncl`, `exists_vertex_collar_clear_loop`,
  `exists_hasWinningSpeed`, `criticalSpeed_ne_top`, `criticalSpeed_lt_top`.
- `arXiv:2512.18468v1`, Section 2 (`\label{finiteness-of-critical-speed}` combined with
  `\label{optimal-strategy-exists}`): `exists_winningSpeed_and_isOptimalStrategy`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2512_18468

open MetricGraph
open scoped Papers.arxiv_2512_18468

/-! ### 1. Vertex Collar Distance and Tent Projection onto $(k_v + 2)$-Stars -/

section VertexCollar

private lemma abs_dist_sub_dist_le {X : Type*} [PseudoMetricSpace X] (p a b : X) :
    |dist p b - dist p a| ≤ dist a b := by
  rw [dist_comm p b, dist_comm p a]; exact (abs_dist_sub_le b a p).trans_eq (dist_comm b a)

private lemma dist_map_le_of_edge_ray {V₁ E₁ R₁ V₂ E₂ R₂ : Type*}
    {G : MetricGraph V₁ E₁ R₁} {H : MetricGraph V₂ E₂ R₂}
    [Fact G.IsPreconnected] [Fact H.IsPreconnected] (f : G.Point → H.Point)
    (hE : ∀ e, ∀ s ∈ Set.Icc 0 (G.edgeLen e), ∀ t ∈ Set.Icc 0 (G.edgeLen e),
      dist (f (G.edgeMap e s)) (f (G.edgeMap e t)) ≤ |t - s|)
    (hR : ∀ r, ∀ s ≥ 0, ∀ t ≥ 0, dist (f (G.rayMap r s)) (f (G.rayMap r t)) ≤ |t - s|)
    (x y : G.Point) : dist (f x) (f y) ≤ dist x y := by
  have h := G.abs_sub_le_dist_of_edge_ray_lipschitz (f := fun z ↦ dist (f x) (f z))
    (fun e s hs t ht ↦ (abs_dist_sub_dist_le _ _ _).trans (hE e s hs t ht))
    (fun r s hs t ht ↦ (abs_dist_sub_dist_le _ _ _).trans (hR r s hs t ht)) x y
  simpa [dist_self, abs_of_nonneg dist_nonneg] using h

private lemma abs_min_const_sub_le (r₀ a b : ℝ) : |min r₀ a - min r₀ b| ≤ |a - b| := by
  simpa using abs_min_sub_min_le_max r₀ a r₀ b

/-- Clamped shortest-path distance up to radius `r₀` from vertex `v` in `G`: equal to `0` at
`.vertex v`, `r₀` at all other vertices, and the minimum of the clamped endpoint distances to `v`
along each bounded edge and ray. -/
noncomputable def collarDist {V BEdge Ray : Type*} (G : MetricGraph V BEdge Ray)
    (r₀ : ℝ) (v : V) : G.Point → ℝ := by
  classical
  exact G.mkFun (fun w ↦ if w = v then 0 else r₀)
    (fun e t ↦ min (if G.src e = v then min r₀ t else r₀)
      (if G.tgt e = v then min r₀ (G.edgeLen e - t) else r₀))
    (fun r t ↦ if G.rayOrigin r = v then min r₀ t else r₀)

/-- Definitional unfolding of `collarDist G r₀ v` at `.vertex w`. -/
lemma collarDist_vertex {V BEdge Ray : Type*} (G : MetricGraph V BEdge Ray)
    (r₀ : ℝ) (v w : V) [Decidable (w = v)] :
    collarDist G r₀ v (.vertex w) = if w = v then 0 else r₀ := by
  dsimp only [collarDist]; rw [G.mkFun_vertex]; split_ifs <;> rfl

/-- At `.vertex v`, `collarDist G r₀ v` vanishes. -/
@[simp] theorem collarDist_vertex_self {V BEdge Ray : Type*} (G : MetricGraph V BEdge Ray)
    (r₀ : ℝ) (v : V) : collarDist G r₀ v (.vertex v) = 0 := by
  classical rw [collarDist_vertex]; simp

/-- Evaluation of `collarDist G r₀ v` at an interior bounded-edge point `.edge e t`. -/
lemma collarDist_edge {V BEdge Ray : Type*} (G : MetricGraph V BEdge Ray)
    (r₀ : ℝ) (v : V) (e : BEdge) (t : Set.Ioo (0 : ℝ) (G.edgeLen e))
    [Decidable (G.src e = v)] [Decidable (G.tgt e = v)] :
    collarDist G r₀ v (.edge e t) =
      min (if G.src e = v then min r₀ t.1 else r₀)
        (if G.tgt e = v then min r₀ (G.edgeLen e - t.1) else r₀) := by
  dsimp only [collarDist]; rw [G.mkFun_edge]; split_ifs <;> rfl

private lemma collarDist_ray {V BEdge Ray : Type*} (G : MetricGraph V BEdge Ray)
    (r₀ : ℝ) (v : V) (r : Ray) (t : Set.Ioi (0 : ℝ)) [Decidable (G.rayOrigin r = v)] :
    collarDist G r₀ v (.ray r t) = if G.rayOrigin r = v then min r₀ t.1 else r₀ := by
  dsimp only [collarDist]; rw [G.mkFun_ray]; split_ifs <;> rfl

/-- Evaluation of `collarDist G r₀ v` along `G.edgeMap e t` for `t ∈ [0, G.edgeLen e]` when
`0 ≤ r₀ ≤ G.edgeLen e`. -/
theorem collarDist_edgeMap {V BEdge Ray : Type*} (G : MetricGraph V BEdge Ray)
    {r₀ : ℝ} (hr₀ : 0 ≤ r₀) (v : V) (e : BEdge) (hle : r₀ ≤ G.edgeLen e)
    {t : ℝ} (ht : t ∈ Set.Icc 0 (G.edgeLen e))
    [Decidable (G.src e = v)] [Decidable (G.tgt e = v)] :
    collarDist G r₀ v (G.edgeMap e t) =
      min (if G.src e = v then min r₀ t else r₀)
        (if G.tgt e = v then min r₀ (G.edgeLen e - t) else r₀) := by
  classical
  dsimp only [collarDist]
  refine (G.mkFun_edgeMap _ _ _ e ?_ ?_ ht).trans ?_
  · rw [sub_zero, min_eq_right hr₀, min_eq_left hle]; split_ifs <;> simp [hr₀]
  · rw [sub_self, min_eq_left hle, min_eq_right hr₀]; split_ifs <;> simp [hr₀]
  · congr 1 <;> (split_ifs <;> rfl)

/-- For `r₀ ≥ 0`, `collarDist G r₀ v x` is nonnegative at every point `x : G.Point`. -/
theorem collarDist_nonneg {V BEdge Ray : Type*} (G : MetricGraph V BEdge Ray)
    {r₀ : ℝ} (hr₀ : 0 ≤ r₀) (v : V) (x : G.Point) : 0 ≤ collarDist G r₀ v x := by
  classical
  cases x with
  | vertex w => rw [collarDist_vertex]; split_ifs <;> linarith
  | edge e t =>
    rw [collarDist_edge]; refine le_min ?_ ?_
    · split_ifs; exacts [le_min hr₀ t.2.1.le, hr₀]
    · split_ifs; exacts [le_min hr₀ (sub_nonneg.mpr t.2.2.le), hr₀]
  | ray r t => rw [collarDist_ray]; split_ifs; exacts [le_min hr₀ t.2.le, hr₀]

/-- `collarDist G r₀ v x` never exceeds `r₀`. -/
theorem collarDist_le {V BEdge Ray : Type*} (G : MetricGraph V BEdge Ray)
    {r₀ : ℝ} (hr₀ : 0 ≤ r₀) (v : V) (x : G.Point) : collarDist G r₀ v x ≤ r₀ := by
  classical
  cases x with
  | vertex w => rw [collarDist_vertex]; split_ifs <;> linarith
  | edge e t =>
    rw [collarDist_edge]; refine (min_le_left _ _).trans ?_
    split_ifs; exacts [min_le_left _ _, le_rfl]
  | ray r t => rw [collarDist_ray]; split_ifs; exacts [min_le_left _ _, le_rfl]

/-- For `r₀ > 0`, `collarDist G r₀ v x = 0` holds if and only if `x = .vertex v`. -/
theorem collarDist_eq_zero_iff {V BEdge Ray : Type*} (G : MetricGraph V BEdge Ray)
    {r₀ : ℝ} (hr₀ : 0 < r₀) (v : V) (x : G.Point) :
    collarDist G r₀ v x = 0 ↔ x = .vertex v := by
  classical
  refine ⟨fun h0 ↦ ?_, fun hx ↦ hx ▸ collarDist_vertex_self G r₀ v⟩
  cases x with
  | vertex w =>
    rw [collarDist_vertex] at h0
    by_cases hw : w = v
    · exact congrArg Point.vertex hw
    · simp [hw, hr₀.ne'] at h0
  | edge e t =>
    rw [collarDist_edge] at h0
    have hpos : 0 < min (if G.src e = v then min r₀ t.1 else r₀)
        (if G.tgt e = v then min r₀ (G.edgeLen e - t.1) else r₀) := by
      refine lt_min ?_ ?_
      · split_ifs; exacts [lt_min hr₀ t.2.1, hr₀]
      · split_ifs; exacts [lt_min hr₀ (sub_pos.mpr t.2.2), hr₀]
    linarith
  | ray r t =>
    rw [collarDist_ray] at h0
    have hpos : 0 < (if G.rayOrigin r = v then min r₀ t.1 else r₀) := by
      split_ifs; exacts [lt_min hr₀ t.2, hr₀]
    linarith

/-- Whenever `0 ≤ r₀` and every bounded edge has length at least `r₀`, `collarDist G r₀ v` is
globally $1$-Lipschitz on `G.Point`. -/
theorem lipschitzWith_one_collarDist {V BEdge Ray : Type*} (G : MetricGraph V BEdge Ray)
    [Fact G.IsPreconnected] {r₀ : ℝ} (hr₀ : 0 ≤ r₀) (hle : ∀ e : BEdge, r₀ ≤ G.edgeLen e)
    (v : V) : LipschitzWith 1 (collarDist G r₀ v) := by
  classical
  refine G.lipschitzWith_one_of_edge_ray_lipschitz (fun e s hs t ht ↦ ?_) (fun r s hs t ht ↦ ?_)
  · rw [collarDist_edgeMap G hr₀ v e (hle e) ht, collarDist_edgeMap G hr₀ v e (hle e) hs]
    refine (abs_min_sub_min_le_max _ _ _ _).trans (max_le ?_ ?_)
    · split_ifs
      · exact abs_min_const_sub_le r₀ t s
      · rw [sub_self, abs_zero]; exact abs_nonneg _
    · split_ifs
      · exact (abs_min_const_sub_le r₀ (G.edgeLen e - t) (G.edgeLen e - s)).trans_eq
          (by rw [show (G.edgeLen e - t) - (G.edgeLen e - s) = -(t - s) by ring, abs_neg])
      · rw [sub_self, abs_zero]; exact abs_nonneg _
  · have hray : ∀ u ≥ 0, collarDist G r₀ v (G.rayMap r u) =
        if G.rayOrigin r = v then min r₀ u else r₀ := fun u hu ↦
      G.mkFun_rayMap _ _ _ r (by rw [min_eq_right hr₀]) hu
    rw [hray t ht, hray s hs]; split_ifs
    · exact abs_min_const_sub_le r₀ t s
    · rw [sub_self, abs_zero]; exact abs_nonneg _

/-- `collarDist G r₀ v x` is bounded above by the true graph distance `dist (.vertex v) x`. -/
theorem collarDist_le_dist_vertex {V BEdge Ray : Type*} (G : MetricGraph V BEdge Ray)
    [Fact G.IsPreconnected] {r₀ : ℝ} (hr₀ : 0 ≤ r₀) (hle : ∀ e : BEdge, r₀ ≤ G.edgeLen e)
    (v : V) (x : G.Point) : collarDist G r₀ v x ≤ dist (.vertex v) x := by
  have h := (lipschitzWith_one_collarDist G hr₀ hle v).dist_le_mul (.vertex v) x
  rwa [NNReal.coe_one, one_mul, collarDist_vertex_self, Real.dist_eq, zero_sub, abs_neg,
    abs_of_nonneg (collarDist_nonneg G hr₀ v x)] at h

/-- Auxiliary $(k + 2)$-star metric graph of uniform arm length `r₀ / 2` modeling the radius-`r₀`
collar around a vertex of incident half-edge degree `k` together with two dummy arms `k, k + 1`. -/
noncomputable abbrev collarStar (k : ℕ) (r₀ : ℝ) (hr₀ : 0 < r₀) :
    MetricGraph (Option (Fin (k + 2))) (Fin (k + 2)) Empty :=
  starGraph (k + 2) (fun _ ↦ r₀ / 2) (fun _ ↦ half_pos hr₀)

private noncomputable def tentVal (r₀ u : ℝ) : ℝ := max 0 (min u (r₀ - u))

private lemma tentVal_of_nonpos {r₀ u : ℝ} (hu : u ≤ 0) : tentVal r₀ u = 0 :=
  max_eq_left ((min_le_left _ _).trans hu)

private lemma tentVal_of_ge {r₀ u : ℝ} (hu : r₀ ≤ u) : tentVal r₀ u = 0 :=
  max_eq_left ((min_le_right _ _).trans (by linarith))

private lemma tentVal_of_le_half {r₀ u : ℝ} (hu0 : 0 ≤ u) (huh : u ≤ r₀ / 2) :
    tentVal r₀ u = u := by rw [tentVal, min_eq_left (by linarith), max_eq_right hu0]

private lemma abs_tentVal_sub_le (r₀ u₁ u₂ : ℝ) :
    |tentVal r₀ u₁ - tentVal r₀ u₂| ≤ |u₁ - u₂| := by
  refine (abs_max_sub_max_le_max 0 _ 0 _).trans ?_
  rw [sub_self, abs_zero]
  refine max_le (abs_nonneg _) ((abs_min_sub_min_le_max _ _ _ _).trans ?_)
  rw [show (r₀ - u₁) - (r₀ - u₂) = -(u₁ - u₂) by ring, abs_neg, max_self]

/-- Tent projection from `G.Point` onto `collarStar k r₀ hr₀` associated with an enumeration
`σ : Fin k ≃ G.IncidHalfEdge v`, folding `[0, r₀]` along each incident half-edge onto `[0, r₀ / 2]`
and collapsing `G.Point` outside the open `r₀`-collar of `v` to `.vertex none`. -/
noncomputable def collarStarProj {V BEdge Ray : Type*} {G : MetricGraph V BEdge Ray}
    {v : V} {k : ℕ} (σ : Fin k ≃ G.IncidHalfEdge v) (r₀ : ℝ) (hr₀ : 0 < r₀) :
    G.Point → (collarStar k r₀ hr₀).Point := by
  classical
  exact G.mkFun (fun _ ↦ .vertex none)
    (fun e t ↦
      if hs : G.src e = v ∧ t ≤ r₀ then
        (collarStar k r₀ hr₀).edgeMap ⟨(σ.symm (.outEdge e hs.1)).1, by omega⟩ (tentVal r₀ t)
      else if ht : G.tgt e = v ∧ G.edgeLen e - r₀ ≤ t then
        (collarStar k r₀ hr₀).edgeMap ⟨(σ.symm (.inEdge e ht.1)).1, by omega⟩
          (tentVal r₀ (G.edgeLen e - t))
      else .vertex none)
    (fun _ _ ↦ .vertex none)

/-- Every vertex of `G` maps to `.vertex none` under `collarStarProj`. -/
@[simp] theorem collarStarProj_vertex {V BEdge Ray : Type*} {G : MetricGraph V BEdge Ray}
    {v : V} {k : ℕ} (σ : Fin k ≃ G.IncidHalfEdge v) (r₀ : ℝ) (hr₀ : 0 < r₀) (w : V) :
    collarStarProj σ r₀ hr₀ (.vertex w) = .vertex none := by rfl

private lemma collarStarProj_edge_of_src {V BEdge Ray : Type*} {G : MetricGraph V BEdge Ray}
    {v : V} {k : ℕ} (σ : Fin k ≃ G.IncidHalfEdge v) {r₀ : ℝ} (hr₀ : 0 < r₀)
    {e : BEdge} (hsrc : G.src e = v) {t : Set.Ioo (0 : ℝ) (G.edgeLen e)} (ht : t.1 ≤ r₀ / 2) :
    collarStarProj σ r₀ hr₀ (.edge e t) =
      (collarStar k r₀ hr₀).edgeMap ⟨(σ.symm (.outEdge e hsrc)).1, by omega⟩ t.1 := by
  dsimp only [collarStarProj]; rw [G.mkFun_edge]
  have hle : t.1 ≤ r₀ := by linarith
  split_ifs
  · exact congrArg _ (tentVal_of_le_half t.2.1.le ht)
  · exfalso; rename_i hnot _; exact hnot ⟨hsrc, hle⟩
  · exfalso; rename_i hnot _; exact hnot ⟨hsrc, hle⟩

private lemma collarStarProj_edge_of_tgt {V BEdge Ray : Type*} {G : MetricGraph V BEdge Ray}
    {v : V} {k : ℕ} (σ : Fin k ≃ G.IncidHalfEdge v) {r₀ : ℝ} (hr₀ : 0 < r₀)
    {e : BEdge} (hlen : 3 * r₀ ≤ G.edgeLen e) (htgt : G.tgt e = v)
    {t : Set.Ioo (0 : ℝ) (G.edgeLen e)} (ht : G.edgeLen e - t.1 ≤ r₀ / 2) :
    collarStarProj σ r₀ hr₀ (.edge e t) =
      (collarStar k r₀ hr₀).edgeMap ⟨(σ.symm (.inEdge e htgt)).1, by omega⟩
        (G.edgeLen e - t.1) := by
  dsimp only [collarStarProj]; rw [G.mkFun_edge]; split_ifs
  · exfalso; rename_i h1; linarith [h1.2]
  · exact congrArg _ (tentVal_of_le_half (sub_nonneg.mpr t.2.2.le) ht)
  · exfalso; rename_i _ hnot; exact hnot ⟨htgt, by linarith⟩

/-- Whenever `3 * r₀ ≤ G.edgeLen e` for all `e : BEdge`, `collarStarProj σ r₀ hr₀` is globally
$1$-Lipschitz from `G.Point` to `(collarStar k r₀ hr₀).Point`. -/
theorem lipschitzWith_one_collarStarProj {V BEdge Ray : Type*} {G : MetricGraph V BEdge Ray}
    [Fact G.IsPreconnected] {v : V} {k : ℕ} (σ : Fin k ≃ G.IncidHalfEdge v)
    {r₀ : ℝ} (hr₀ : 0 < r₀) (h3 : ∀ e : BEdge, 3 * r₀ ≤ G.edgeLen e) :
    LipschitzWith 1 (collarStarProj σ r₀ hr₀) := by
  classical
  let S := collarStar k r₀ hr₀
  have hcenter : ∀ i : Fin (k + 2), S.edgeMap i 0 = .vertex none := fun i ↦ by
    rw [S.edgeMap_zero, starGraph_src]
  refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
  rw [NNReal.coe_one, one_mul]
  refine dist_map_le_of_edge_ray (collarStarProj σ r₀ hr₀) (fun e s hs t ht ↦ ?_)
    (fun r s hs t ht ↦ ?_) x y
  · have hlen := h3 e
    let uE : ℝ → S.Point := fun u ↦
      if hsrc : G.src e = v ∧ u ≤ r₀ then
        S.edgeMap ⟨(σ.symm (.outEdge e hsrc.1)).1, by omega⟩ (tentVal r₀ u)
      else if htgt : G.tgt e = v ∧ G.edgeLen e - r₀ ≤ u then
        S.edgeMap ⟨(σ.symm (.inEdge e htgt.1)).1, by omega⟩ (tentVal r₀ (G.edgeLen e - u))
      else .vertex none
    have huE_0 : uE 0 = .vertex none := by
      dsimp only [uE]; split_ifs
      · rw [tentVal_of_nonpos le_rfl, hcenter]
      · rename_i _ h2; linarith [h2.2]
      · rfl
    have huE_len : uE (G.edgeLen e) = .vertex none := by
      dsimp only [uE]; split_ifs
      · rename_i h1; linarith [h1.2]
      · rw [sub_self, tentVal_of_nonpos le_rfl, hcenter]
      · rfl
    have hproj_eq : ∀ u ∈ Set.Icc 0 (G.edgeLen e),
        collarStarProj σ r₀ hr₀ (G.edgeMap e u) = uE u := fun u hu ↦
      G.mkFun_edgeMap _ _ _ e huE_0 huE_len hu
    rw [hproj_eq s hs, hproj_eq t ht]
    have h_low : ∀ u ≤ G.edgeLen e - r₀, uE u = if hsrc : G.src e = v then
        S.edgeMap ⟨(σ.symm (.outEdge e hsrc)).1, by omega⟩ (tentVal r₀ u) else .vertex none :=
      fun u hu ↦ by
        dsimp only [uE]; by_cases hsrc : G.src e = v
        · simp only [hsrc, true_and, ↓reduceDIte]; split_ifs with h1 h2
          · rfl
          · rw [tentVal_of_ge (by linarith [h2.2]), tentVal_of_ge (by linarith), hcenter, hcenter]
          · rw [tentVal_of_ge (by linarith), hcenter]
        · simp only [hsrc, false_and, ↓reduceDIte]; split_ifs with h2
          · rw [tentVal_of_ge (by linarith [h2.2]), hcenter]
          · rfl
    have h_high : ∀ u ≥ r₀, uE u = if htgt : G.tgt e = v then
        S.edgeMap ⟨(σ.symm (.inEdge e htgt)).1, by omega⟩ (tentVal r₀ (G.edgeLen e - u))
        else .vertex none := fun u hu ↦ by
      dsimp only [uE]; by_cases htgt : G.tgt e = v
      · simp only [htgt, true_and, ↓reduceDIte]; split_ifs with h1 h2
        · rw [tentVal_of_ge hu, tentVal_of_ge (by linarith [h1.2]), hcenter, hcenter]
        · rfl
        · rw [tentVal_of_ge (by linarith), hcenter]
      · simp only [htgt, false_and, ↓reduceDIte]; split_ifs with h1
        · rw [tentVal_of_ge hu, hcenter]
        · rfl
    have hd_low : ∀ {a b : ℝ}, a ≤ b → b ≤ G.edgeLen e - r₀ → dist (uE a) (uE b) ≤ b - a := by
      intro a b hab hb; rw [h_low a (hab.trans hb), h_low b hb]; split_ifs with hsrc
      · exact (S.dist_edgeMap_le _ _ _).trans
          ((abs_tentVal_sub_le r₀ b a).trans_eq (abs_of_nonneg (sub_nonneg.mpr hab)))
      · rw [dist_self]; exact sub_nonneg.mpr hab
    have hd_high : ∀ {a b : ℝ}, r₀ ≤ a → a ≤ b → dist (uE a) (uE b) ≤ b - a := by
      intro a b ha hab; rw [h_high a ha, h_high b (ha.trans hab)]; split_ifs with htgt
      · exact (S.dist_edgeMap_le _ _ _).trans
          ((abs_tentVal_sub_le r₀ (G.edgeLen e - b) (G.edgeLen e - a)).trans_eq
            (by rw [show (G.edgeLen e - b) - (G.edgeLen e - a) = -(b - a) by ring, abs_neg,
              abs_of_nonneg (sub_nonneg.mpr hab)]))
      · rw [dist_self]; exact sub_nonneg.mpr hab
    have hord : ∀ {a b : ℝ}, a ≤ b → dist (uE a) (uE b) ≤ b - a := by
      intro a b hab
      by_cases hb : b ≤ G.edgeLen e - r₀
      · exact hd_low hab hb
      · by_cases ha : r₀ ≤ a
        · exact hd_high ha hab
        · have hur₀ : uE r₀ = .vertex none := by
            rw [h_high r₀ le_rfl]; split_ifs
            · rw [tentVal_of_ge (by linarith), hcenter]
            · rfl
          have hub : uE (G.edgeLen e - r₀) = .vertex none := by
            rw [h_low (G.edgeLen e - r₀) le_rfl]; split_ifs
            · rw [tentVal_of_ge (by linarith), hcenter]
            · rfl
          calc dist (uE a) (uE b) ≤ dist (uE a) (uE r₀) + dist (uE r₀) (uE b) := dist_triangle ..
            _ ≤ (r₀ - a) + (b - (G.edgeLen e - r₀)) := add_le_add
                (hd_low (not_le.mp ha).le (by linarith))
                (by rw [hur₀, ← hub]; exact hd_high (by linarith) (not_le.mp hb).le)
            _ ≤ b - a := by linarith
    rcases le_total s t with hst | hts
    · exact (hord hst).trans_eq (abs_of_nonneg (sub_nonneg.mpr hst)).symm
    · rw [dist_comm, abs_sub_comm]
      exact (hord hts).trans_eq (abs_of_nonneg (sub_nonneg.mpr hts)).symm
  · have hray : ∀ u ≥ 0, collarStarProj σ r₀ hr₀ (G.rayMap r u) = .vertex none := fun u hu ↦
      G.mkFun_rayMap _ _ _ r rfl hu
    rw [hray s hs, hray t ht, dist_self]; exact abs_nonneg _

private noncomputable def halfEdgeIncl {V BEdge Ray : Type*} {G : MetricGraph V BEdge Ray}
    {v : V} : G.IncidHalfEdge v → ℝ → G.Point
  | .outEdge e _, t => G.edgeMap e t
  | .inEdge e _, t => G.edgeMap e (G.edgeLen e - t)
  | .ray r _, t => G.rayMap r t

private lemma halfEdgeIncl_zero {V BEdge Ray : Type*} {G : MetricGraph V BEdge Ray}
    {v : V} (h : G.IncidHalfEdge v) : halfEdgeIncl h 0 = .vertex v := by
  cases h with
  | outEdge e hs => rw [halfEdgeIncl, G.edgeMap_zero, hs]
  | inEdge e ht => rw [halfEdgeIncl, sub_zero, G.edgeMap_edgeLen, ht]
  | ray r hr => rw [halfEdgeIncl, G.rayMap_zero, hr]

private lemma dist_halfEdgeIncl_le {V BEdge Ray : Type*} {G : MetricGraph V BEdge Ray}
    [Fact G.IsPreconnected] {v : V} (h : G.IncidHalfEdge v) (s t : ℝ) :
    dist (halfEdgeIncl h s) (halfEdgeIncl h t) ≤ |t - s| := by
  cases h with
  | outEdge e _ => exact G.dist_edgeMap_le e s t
  | inEdge e _ =>
    exact (G.dist_edgeMap_le e _ _).trans_eq
      (by rw [show (G.edgeLen e - t) - (G.edgeLen e - s) = -(t - s) by ring, abs_neg])
  | ray r _ => exact G.dist_rayMap_le r s t

private noncomputable def collarArmIncl {V BEdge Ray : Type*} {G : MetricGraph V BEdge Ray}
    {v : V} {k : ℕ} (σ : Fin k ≃ G.IncidHalfEdge v) (j : Fin (k + 2)) (t : ℝ) : G.Point :=
  if hj : j.1 < k then halfEdgeIncl (σ ⟨j.1, hj⟩) t else .vertex v

private lemma collarArmIncl_zero {V BEdge Ray : Type*} {G : MetricGraph V BEdge Ray}
    {v : V} {k : ℕ} (σ : Fin k ≃ G.IncidHalfEdge v) (j : Fin (k + 2)) :
    collarArmIncl σ j 0 = .vertex v := by
  dsimp only [collarArmIncl]; split_ifs with hj; exacts [halfEdgeIncl_zero _, rfl]

/-- Inclusion from `collarStar k r₀ hr₀` into `G.Point` mapping `.vertex none` and both dummy arms
`k, k + 1` to `.vertex v`, and mapping coordinate `t ∈ [0, r₀ / 2]` on real arm `j < k` to distance
`t` from `v` along `σ ⟨j, _⟩`. -/
noncomputable def collarStarIncl {V BEdge Ray : Type*} {G : MetricGraph V BEdge Ray}
    {v : V} {k : ℕ} (σ : Fin k ≃ G.IncidHalfEdge v) (r₀ : ℝ) (hr₀ : 0 < r₀) :
    (collarStar k r₀ hr₀).Point → G.Point :=
  (collarStar k r₀ hr₀).mkFun (fun | none => .vertex v | some j => collarArmIncl σ j (r₀ / 2))
    (fun j t ↦ collarArmIncl σ j t) Empty.elim

/-- `collarStarIncl` maps `.vertex none` to `.vertex v`. -/
@[simp] theorem collarStarIncl_center {V BEdge Ray : Type*} {G : MetricGraph V BEdge Ray}
    {v : V} {k : ℕ} (σ : Fin k ≃ G.IncidHalfEdge v) (r₀ : ℝ) (hr₀ : 0 < r₀) :
    collarStarIncl σ r₀ hr₀ (.vertex none) = .vertex v := by rfl

private lemma collarStarIncl_edgeMap {V BEdge Ray : Type*} {G : MetricGraph V BEdge Ray}
    {v : V} {k : ℕ} (σ : Fin k ≃ G.IncidHalfEdge v) (r₀ : ℝ) (hr₀ : 0 < r₀)
    (j : Fin (k + 2)) {t : ℝ} (ht : t ∈ Set.Icc 0 (r₀ / 2)) :
    collarStarIncl σ r₀ hr₀ ((collarStar k r₀ hr₀).edgeMap j t) = collarArmIncl σ j t :=
  (collarStar k r₀ hr₀).mkFun_edgeMap _ _ Empty.elim j (collarArmIncl_zero σ j)
    (by rw [starGraph_edgeLen, starGraph_tgt]) ht

/-- `collarStarIncl σ r₀ hr₀` is globally $1$-Lipschitz from `(collarStar k r₀ hr₀).Point` to
`G.Point`. -/
theorem lipschitzWith_one_collarStarIncl {V BEdge Ray : Type*} {G : MetricGraph V BEdge Ray}
    [Fact G.IsPreconnected] {v : V} {k : ℕ} (σ : Fin k ≃ G.IncidHalfEdge v)
    (r₀ : ℝ) (hr₀ : 0 < r₀) : LipschitzWith 1 (collarStarIncl σ r₀ hr₀) := by
  refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_; rw [NNReal.coe_one, one_mul]
  refine dist_map_le_of_edge_ray (collarStarIncl σ r₀ hr₀) (fun j s hs t ht ↦ ?_)
    (fun r ↦ r.elim) x y
  rw [starGraph_edgeLen] at hs ht
  rw [collarStarIncl_edgeMap σ r₀ hr₀ j hs, collarStarIncl_edgeMap σ r₀ hr₀ j ht]
  dsimp only [collarArmIncl]; split_ifs with hj
  · exact dist_halfEdgeIncl_le _ s t
  · rw [dist_self]; exact abs_nonneg _

/-- On the open radius-`r₀ / 2` collar `{x | collarDist G r₀ v x < r₀ / 2}` of a rayless graph with
`3 * r₀ ≤ G.edgeLen e`, `collarStarIncl` is a left inverse to `collarStarProj`. -/
theorem collarStarIncl_collarStarProj_of_lt {V BEdge Ray : Type*} {G : MetricGraph V BEdge Ray}
    [IsEmpty Ray] {v : V} {k : ℕ} (σ : Fin k ≃ G.IncidHalfEdge v)
    {r₀ : ℝ} (hr₀ : 0 < r₀) (h3 : ∀ e : BEdge, 3 * r₀ ≤ G.edgeLen e)
    {x : G.Point} (hx : collarDist G r₀ v x < r₀ / 2) :
    collarStarIncl σ r₀ hr₀ (collarStarProj σ r₀ hr₀ x) = x := by
  classical
  cases x with
  | vertex w =>
    rw [collarDist_vertex] at hx; by_cases hw : w = v
    · subst hw; simp
    · simp only [hw, ↓reduceIte] at hx; linarith
  | edge e t =>
    have hlen := h3 e; rw [collarDist_edge] at hx
    rcases min_lt_iff.mp hx with hleft | hright
    · by_cases hsrc : G.src e = v
      · simp only [hsrc, ↓reduceIte] at hleft
        have ht_lt : t.1 < r₀ / 2 := by rcases min_lt_iff.mp hleft with h | h <;> linarith
        rw [collarStarProj_edge_of_src σ hr₀ hsrc ht_lt.le,
          collarStarIncl_edgeMap σ r₀ hr₀ _ ⟨t.2.1.le, ht_lt.le⟩]
        dsimp only [collarArmIncl]; split_ifs with hj_lt
        · rw [show (⟨(σ.symm (.outEdge e hsrc)).1, hj_lt⟩ : Fin k) = σ.symm (.outEdge e hsrc) from
              Fin.ext rfl, σ.apply_symm_apply, halfEdgeIncl, G.edgeMap_coe_Ioo e t]
        · exact absurd (σ.symm (.outEdge e hsrc)).2 hj_lt
      · simp only [hsrc, ↓reduceIte] at hleft; linarith
    · by_cases htgt : G.tgt e = v
      · simp only [htgt, ↓reduceIte] at hright
        have hsub_lt : G.edgeLen e - t.1 < r₀ / 2 := by
          rcases min_lt_iff.mp hright with h | h <;> linarith
        rw [collarStarProj_edge_of_tgt σ hr₀ hlen htgt hsub_lt.le,
          collarStarIncl_edgeMap σ r₀ hr₀ _ ⟨sub_nonneg.mpr t.2.2.le, hsub_lt.le⟩]
        dsimp only [collarArmIncl]; split_ifs with hj_lt
        · rw [show (⟨(σ.symm (.inEdge e htgt)).1, hj_lt⟩ : Fin k) = σ.symm (.inEdge e htgt) from
              Fin.ext rfl, σ.apply_symm_apply, halfEdgeIncl, sub_sub_cancel, G.edgeMap_coe_Ioo e t]
        · exact absurd (σ.symm (.inEdge e htgt)).2 hj_lt
      · simp only [htgt, ↓reduceIte] at hright; linarith
  | ray r _ => exact isEmptyElim r

private lemma collarStarProj_pos_lt_props {V BEdge Ray : Type*} {G : MetricGraph V BEdge Ray}
    [IsEmpty Ray] {v : V} {k : ℕ} (σ : Fin k ≃ G.IncidHalfEdge v)
    {r₀ : ℝ} (hr₀ : 0 < r₀) (h3 : ∀ e : BEdge, 3 * r₀ ≤ G.edgeLen e)
    {x : G.Point} (hpos : 0 < collarDist G r₀ v x) (hlt : collarDist G r₀ v x < r₀ / 2) :
    collarStarProj σ r₀ hr₀ x ≠ .vertex none ∧
      starArmCoord (fun _ ↦ r₀ / 2) (fun _ ↦ half_pos hr₀) ⟨k, by omega⟩
        (collarStarProj σ r₀ hr₀ x) = 0 ∧
      starArmCoord (fun _ ↦ r₀ / 2) (fun _ ↦ half_pos hr₀) ⟨k + 1, by omega⟩
        (collarStarProj σ r₀ hr₀ x) = 0 ∧
      (∑ j : Fin (k + 2), starArmCoord (fun _ ↦ r₀ / 2) (fun _ ↦ half_pos hr₀) j
        (collarStarProj σ r₀ hr₀ x)) = collarDist G r₀ v x := by
  classical
  let ℓS : Fin (k + 2) → ℝ := fun _ ↦ r₀ / 2
  have hℓS : ∀ i : Fin (k + 2), 0 < ℓS i := fun _ ↦ half_pos hr₀
  have h_arm : ∀ (i : Fin (k + 2)), i.1 < k → ∀ u, 0 < u → u < r₀ / 2 →
      (collarStar k r₀ hr₀).edgeMap i u ≠ .vertex none ∧
        starArmCoord ℓS hℓS ⟨k, by omega⟩ ((collarStar k r₀ hr₀).edgeMap i u) = 0 ∧
        starArmCoord ℓS hℓS ⟨k + 1, by omega⟩ ((collarStar k r₀ hr₀).edgeMap i u) = 0 ∧
        (∑ j : Fin (k + 2), starArmCoord ℓS hℓS j ((collarStar k r₀ hr₀).edgeMap i u)) = u := by
    intro i hi u hu0 huh; have hu_Icc : u ∈ Set.Icc 0 (ℓS i) := ⟨hu0.le, huh.le⟩
    have hself := starArmCoord_edgeMap_self ℓS hℓS i hu_Icc
    refine ⟨fun heq ↦ ?_, starArmCoord_edgeMap_of_ne ℓS hℓS (fun h ↦ by
        have := congrArg Fin.val h; dsimp at this; omega) u,
      starArmCoord_edgeMap_of_ne ℓS hℓS (fun h ↦ by
        have := congrArg Fin.val h; dsimp at this; omega) u, ?_⟩
    · rw [heq, starArmCoord_center] at hself; linarith
    · rw [← dist_center_starGraph_eq_sum ℓS hℓS, dist_center_edgeMap_starGraph ℓS hℓS i hu_Icc]
  cases x with
  | vertex w =>
    rw [collarDist_vertex] at hpos hlt; by_cases hw : w = v
    · simp [hw] at hpos
    · simp [hw] at hlt; linarith
  | edge e t =>
    have hlen := h3 e; rw [collarDist_edge] at hlt
    rcases min_lt_iff.mp hlt with hleft | hright
    · by_cases hsrc : G.src e = v
      · simp only [hsrc, ↓reduceIte] at hleft
        have ht_lt : t.1 < r₀ / 2 := by rcases min_lt_iff.mp hleft with h | h <;> linarith
        have hcd_eq : collarDist G r₀ v (.edge e t) = t.1 := by
          rw [collarDist_edge]
          have h2 : (if G.tgt e = v then min r₀ (G.edgeLen e - t.1) else r₀) = r₀ := by
            split_ifs; exacts [min_eq_left (by linarith), rfl]
          simp [hsrc, h2, min_eq_right (by linarith : t.1 ≤ r₀),
            min_eq_left (by linarith : t.1 ≤ r₀)]
        rw [collarStarProj_edge_of_src σ hr₀ hsrc ht_lt.le, hcd_eq]
        exact h_arm _ (σ.symm (.outEdge e hsrc)).2 t.1 t.2.1 ht_lt
      · simp [hsrc] at hleft; linarith
    · by_cases htgt : G.tgt e = v
      · simp only [htgt, ↓reduceIte] at hright
        have hsub_lt : G.edgeLen e - t.1 < r₀ / 2 := by
          rcases min_lt_iff.mp hright with h | h <;> linarith
        have hcd_eq : collarDist G r₀ v (.edge e t) = G.edgeLen e - t.1 := by
          rw [collarDist_edge]
          have h1 : (if G.src e = v then min r₀ t.1 else r₀) = r₀ := by
            split_ifs; exacts [min_eq_left (by linarith), rfl]
          simp [htgt, h1, min_eq_right (by linarith : G.edgeLen e - t.1 ≤ r₀)]
        rw [collarStarProj_edge_of_tgt σ hr₀ hlen htgt hsub_lt.le, hcd_eq]
        exact h_arm _ (σ.symm (.inEdge e htgt)).2 _ (sub_pos.mpr t.2.2) hsub_lt
      · simp [htgt] at hright; linarith
  | ray r _ => exact isEmptyElim r

end VertexCollar

/-! ### 2. Base-Speed Local Vertex-Collar Clearing ($s_0 > 2 k_v + 1$) -/

section LocalCollarClearing

private lemma exists_nat_pow_gt_of_one_lt {q : ℝ} (hq : 1 < q) (B : ℝ) : ∃ K : ℕ, B < q ^ K := by
  have hbern : ∀ n : ℕ, 1 + (n : ℝ) * (q - 1) ≤ q ^ n := fun n ↦ by
    induction n with
    | zero => simp
    | succ m ih =>
      have hmul := mul_le_mul_of_nonneg_right ih (by linarith : 0 ≤ q)
      have hsq := mul_nonneg (mul_nonneg (Nat.cast_nonneg m) (by linarith : 0 ≤ q - 1))
        (by linarith : 0 ≤ q - 1)
      rw [pow_succ, Nat.cast_add, Nat.cast_one]; linarith
  obtain ⟨K, hK⟩ := exists_nat_gt (B / (q - 1))
  exact ⟨K, by linarith [(div_lt_iff₀ (by linarith : 0 < q - 1)).mp hK, hbern K]⟩

private lemma starActiveArm_neg_mul_add_dummy {k : ℕ} (hk : 3 ≤ k + 2) :
    ∀ M : ℕ, starActiveArm (k + 2) hk (-(M : ℤ) * ((k + 1 : ℕ) : ℤ) + (k : ℤ)) = ⟨k, by omega⟩
  | 0 => by simp [starActiveArm_of_lt hk (j := k) (by omega)]
  | M + 1 => by
    have hstep := starActiveArm_add_period hk (-((M + 1 : ℕ) : ℤ) * ((k + 1 : ℕ) : ℤ) + (k : ℤ))
    rw [show -((M + 1 : ℕ) : ℤ) * ((k + 1 : ℕ) : ℤ) + (k : ℤ) + ((k + 2 - 1 : ℕ) : ℤ) =
        -(M : ℤ) * ((k + 1 : ℕ) : ℤ) + (k : ℤ) by
      rw [show (k + 2 - 1 : ℕ) = k + 1 by omega]; push_cast; ring] at hstep
    exact hstep.symm.trans (starActiveArm_neg_mul_add_dummy hk M)

/-- **Local vertex-collar clearing loop**: on a connected, combinatorially compact metric multigraph
with `Nonempty BEdge` and `3 * r₀ ≤ G.edgeLen e` (`r₀ > 0`), for any vertex `v : V` and speed
`s₀ > 2 * Nat.card (G.IncidHalfEdge v) + 1`, there exist a duration `T_v > 0`, a clearance radius
`ε_v > 0`, and a globally `s₀.toNNReal`-Lipschitz trajectory `f_v : ℝ → G.Point` starting and
ending at `.vertex v` such that against every $1$-Lipschitz robber `g` on `[0, T_v]`, either `f_v`
captures `g` on `[0, T_v]` or `ε_v ≤ dist (.vertex v) (g T_v)`. -/
theorem exists_vertex_collar_clear_loop {V BEdge Ray : Type*} (G : MetricGraph V BEdge Ray)
    [Fact G.IsConnected] [Fact G.IsCompactGraph] [Nonempty BEdge]
    {r₀ : ℝ} (hr₀ : 0 < r₀) (h3 : ∀ e : BEdge, 3 * r₀ ≤ G.edgeLen e)
    (v : V) {s₀ : ℝ} (hs₀ : 2 * (Nat.card (G.IncidHalfEdge v) : ℝ) + 1 < s₀) :
    ∃ (T_v ε_v : ℝ) (f_v : ℝ → G.Point), 0 < T_v ∧ 0 < ε_v ∧ LipschitzWith s₀.toNNReal f_v ∧
      f_v 0 = .vertex v ∧ f_v T_v = .vertex v ∧
      ∀ g : ℝ → G.Point, LipschitzOnWith 1 g (Set.Icc 0 T_v) →
        (∃ u ∈ Set.Icc 0 T_v, f_v u = g u) ∨ ε_v ≤ dist (.vertex v) (g T_v) := by
  have hconn : G.IsConnected := Fact.out
  have : Finite BEdge := (G.isCompactGraph_iff.mp Fact.out).1
  have : IsEmpty Ray := (G.isCompactGraph_iff.mp Fact.out).2
  have : Nonempty (G.IncidHalfEdge v) :=
    hconn.isPreconnected.nonempty_incidHalfEdge (Nonempty.map Sum.inl inferInstance) v
  let k : ℕ := Nat.card (G.IncidHalfEdge v)
  have hk_pos : 1 ≤ k := Nat.one_le_iff_ne_zero.mpr (Nat.card_pos.ne')
  have hk3 : 3 ≤ k + 2 := by omega
  let σ : Fin k ≃ G.IncidHalfEdge v := (Finite.equivFinOfCardEq rfl).symm
  have hs₀' : 2 * ((k + 2 : ℕ) : ℝ) - 3 < s₀ := by
    have : (k : ℝ) = (Nat.card (G.IncidHalfEdge v) : ℝ) := rfl
    push_cast; linarith
  let ℓS : Fin (k + 2) → ℝ := fun _ ↦ r₀ / 2
  let hℓS : ∀ i : Fin (k + 2), 0 < ℓS i := fun _ ↦ half_pos hr₀
  let q : ℝ := starGrowthRoot (k + 2) s₀
  have hq : 1 < q := one_lt_starGrowthRoot hk3 hs₀'
  have hq_pos : 0 < q := by linarith
  obtain ⟨K, hK⟩ := exists_nat_pow_gt_of_one_lt hq ((r₀ / 4 * (q - 1))⁻¹)
  let M : ℕ := K + 1
  let m : ℕ := M * (k + 1) - k
  have hm_ge_K : K ≤ m := by
    have : K + k ≤ (K + 1) * (k + 1) := by nlinarith
    dsimp only [m, M]; omega
  let N_v : ℤ := -(M : ℤ) * ((k + 1 : ℕ) : ℤ) + (k : ℤ)
  have hNv_eq : N_v = -(m : ℤ) := by
    have hle_m : k ≤ M * (k + 1) := by dsimp only [M]; nlinarith
    dsimp only [N_v, m]; rw [Nat.cast_sub hle_m]; push_cast; ring
  have hactive_Nv : starActiveArm (k + 2) hk3 N_v = ⟨k, by omega⟩ :=
    starActiveArm_neg_mul_add_dummy hk3 M
  let T_v : ℝ := starScheduleTime q N_v
  have hTv_pos : 0 < T_v := starScheduleTime_pos hq N_v
  have hTv_le : T_v ≤ r₀ / 4 := by
    have hq_gt : (r₀ / 4 * (q - 1))⁻¹ < q ^ m := hK.trans_le (pow_le_pow_right₀ hq.le hm_ge_K)
    refine le_of_lt ?_; dsimp only [T_v]
    rwa [hNv_eq, starScheduleTime_def, zpow_neg, zpow_natCast,
      div_lt_iff₀ (by linarith : 0 < q - 1),
      inv_lt_comm₀ (pow_pos hq_pos m) (mul_pos (by linarith) (by linarith))]
  let f_v : ℝ → G.Point := fun u ↦
    collarStarIncl σ r₀ hr₀ (starGeometricSchedule hk3 ℓS hℓS hs₀' u)
  have hlip_fv : LipschitzWith s₀.toNNReal f_v := LipschitzWith.of_dist_le_mul fun u₁ u₂ ↦ by
    have h1 := (lipschitzWith_one_collarStarIncl σ r₀ hr₀).dist_le_mul
      (starGeometricSchedule hk3 ℓS hℓS hs₀' u₁) (starGeometricSchedule hk3 ℓS hℓS hs₀' u₂)
    rw [NNReal.coe_one, one_mul] at h1
    exact h1.trans ((lipschitzWith_starGeometricSchedule hk3 ℓS hℓS hs₀').dist_le_mul u₁ u₂)
  have hfv_0 : f_v 0 = .vertex v := by
    dsimp only [f_v]
    rw [starGeometricSchedule_of_nonpos hk3 ℓS hℓS hs₀' le_rfl, collarStarIncl_center]
  have hfv_Tv : f_v T_v = .vertex v := by
    dsimp only [f_v, T_v, q]
    rw [starGeometricSchedule_scheduleTime hk3 ℓS hℓS hs₀' N_v, collarStarIncl_center]
  let ε_v : ℝ := min (r₀ / 4) (q ^ N_v)
  have hεv_pos : 0 < ε_v := lt_min (by linarith) (zpow_pos hq_pos N_v)
  have hr₀_le_edge : ∀ e : BEdge, r₀ ≤ G.edgeLen e := fun e ↦ by linarith [h3 e]
  refine ⟨T_v, ε_v, f_v, hTv_pos, hεv_pos, hlip_fv, hfv_0, hfv_Tv, fun g hg ↦ ?_⟩
  by_cases hfar : ∃ u ∈ Set.Icc 0 T_v, r₀ / 2 ≤ collarDist G r₀ v (g u)
  · obtain ⟨u, hu, hcd_u⟩ := hfar; right
    have hcd_lip := lipschitzWith_one_collarDist G hr₀.le hr₀_le_edge v
    have h1 : |collarDist G r₀ v (g u) - collarDist G r₀ v (g T_v)| ≤ dist (g u) (g T_v) := by
      simpa [Real.dist_eq] using hcd_lip.dist_le_mul (g u) (g T_v)
    have h2 : dist (g u) (g T_v) ≤ T_v - u := by
      simpa [Real.dist_eq, abs_sub_comm u T_v, abs_of_nonneg (sub_nonneg.mpr hu.2)] using
        hg.dist_le_mul u hu T_v ⟨hTv_pos.le, le_rfl⟩
    have hdiff := (le_abs_self _).trans (h1.trans h2)
    have hcd_end : r₀ / 4 ≤ collarDist G r₀ v (g T_v) := by linarith [hu.1]
    exact (min_le_left _ _).trans
      (hcd_end.trans (collarDist_le_dist_vertex G hr₀.le hr₀_le_edge v (g T_v)))
  · push Not at hfar
    by_cases hg0 : g 0 = .vertex v
    · exact Or.inl ⟨0, ⟨le_rfl, hTv_pos.le⟩, hfv_0.trans hg0.symm⟩
    · have hcd0_pos : 0 < collarDist G r₀ v (g 0) :=
        lt_of_le_of_ne (collarDist_nonneg G hr₀.le v (g 0))
          (Ne.symm (mt (collarDist_eq_zero_iff G hr₀ v (g 0)).mp hg0))
      obtain ⟨hgS_ne0, _, hgS_last0, _⟩ :=
        collarStarProj_pos_lt_props σ hr₀ h3 hcd0_pos (hfar 0 ⟨le_rfl, hTv_pos.le⟩)
      let gS : ℝ → (collarStar k r₀ hr₀).Point := collarStarProj σ r₀ hr₀ ∘ g
      have hgS_lip : LipschitzOnWith 1 gS (Set.Icc 0 T_v) := by
        simpa using (lipschitzWith_one_collarStarProj σ hr₀ h3).comp_lipschitzOnWith hg
      have hgS_last0' : starArmCoord ℓS hℓS ⟨(k + 2) - 1, by omega⟩ (gS 0) = 0 := by
        rwa [show (⟨(k + 2) - 1, by omega⟩ : Fin (k + 2)) = ⟨k + 1, by omega⟩ from Fin.ext rfl]
      rcases starGeometricSchedule_expansion_or_capture hk3 ℓS hℓS hs₀' N_v
          hgS_lip hgS_ne0 hgS_last0' with ⟨u, hu, hcapS⟩ | ⟨⟨i_rob, ⟨hi_lt, hstay⟩, _⟩, hexp⟩
      · exact Or.inl ⟨u, hu, (congrArg (collarStarIncl σ r₀ hr₀) hcapS).trans
          (collarStarIncl_collarStarProj_of_lt σ hr₀ h3 (hfar u hu))⟩
      · right
        have hpos_Tv : 0 < starArmCoord ℓS hℓS i_rob (gS T_v) := hstay T_v ⟨hTv_pos.le, le_rfl⟩
        have hg_Tv_ne : g T_v ≠ .vertex v := fun heq ↦ by
          have : gS T_v = .vertex none := by simp [gS, heq]
          rw [this, starArmCoord_center] at hpos_Tv; exact lt_irrefl 0 hpos_Tv
        have hcd_Tv_pos : 0 < collarDist G r₀ v (g T_v) :=
          lt_of_le_of_ne (collarDist_nonneg G hr₀.le v (g T_v))
            (Ne.symm (mt (collarDist_eq_zero_iff G hr₀ v (g T_v)).mp hg_Tv_ne))
        obtain ⟨_, hdum_k, _, hsum_Tv⟩ :=
          collarStarProj_pos_lt_props σ hr₀ h3 hcd_Tv_pos (hfar T_v ⟨hTv_pos.le, le_rfl⟩)
        have hi_ne_k : i_rob.1 ≠ k := fun heq ↦
          hpos_Tv.ne' ((show i_rob = ⟨k, by omega⟩ from Fin.ext heq) ▸ hdum_k)
        obtain ⟨j, hj_lt, hj_eq⟩ := exists_offset_starActiveArm hk3 N_v hi_lt
        have hj_pos : 1 ≤ j := by
          rcases Nat.eq_zero_or_pos j with rfl | hpos
          · rw [Nat.cast_zero, add_zero, hactive_Nv] at hj_eq
            exact absurd (congrArg Fin.val hj_eq.symm) hi_ne_k
          · exact hpos
        have hexp_j := hexp j hj_pos hj_lt (by rwa [hj_eq]); rw [hj_eq] at hexp_j
        have hsum_ge_one : 1 ≤ ∑ r ∈ Finset.range j, q ^ r := by
          simpa using Finset.single_le_sum (f := fun r ↦ q ^ r)
            (fun r _ ↦ pow_nonneg hq_pos.le r) (Finset.mem_range.mpr hj_pos)
        have hq_le_prod : q ^ N_v ≤ (∑ r ∈ Finset.range j, q ^ r) * q ^ N_v := by
          simpa only [one_mul] using mul_le_mul_of_nonneg_right hsum_ge_one (zpow_pos hq_pos N_v).le
        have harm_le_sum : starArmCoord ℓS hℓS i_rob (gS T_v) ≤
            ∑ r : Fin (k + 2), starArmCoord ℓS hℓS r (gS T_v) :=
          Finset.single_le_sum (fun r _ ↦ starArmCoord_nonneg ℓS hℓS r _) (Finset.mem_univ _)
        have hq_le_cd : q ^ N_v ≤ collarDist G r₀ v (g T_v) :=
          (hq_le_prod.trans_lt hexp_j).le.trans (harm_le_sum.trans_eq hsum_Tv)
        exact (min_le_right _ _).trans
          (hq_le_cd.trans (collarDist_le_dist_vertex G hr₀.le hr₀_le_edge v (g T_v)))

end LocalCollarClearing

/-! ### 3. Two-Stage Global Pursuit with $\alpha$-Speedup and Main Finiteness Theorems -/

section GlobalStrategyAndMainTheorems

private noncomputable def concatTraj {X : Type*} (A : ℝ) (F₁ F₂ : ℝ → X) (t : ℝ) : X :=
  if t ≤ A then F₁ t else F₂ (t - A)

private lemma concatTraj_of_le {X : Type*} {A : ℝ} (F₁ F₂ : ℝ → X) {t : ℝ} (ht : t ≤ A) :
    concatTraj A F₁ F₂ t = F₁ t := ite_eq_left_iff.mpr fun h ↦ absurd ht h

private lemma concatTraj_add {X : Type*} {A : ℝ} {F₁ F₂ : ℝ → X} (hseam : F₁ A = F₂ 0)
    {τ : ℝ} (hτ : 0 ≤ τ) : concatTraj A F₁ F₂ (A + τ) = F₂ τ := by
  dsimp only [concatTraj]; rcases eq_or_lt_of_le hτ with rfl | hpos
  · rw [add_zero, ite_eq_left_iff.mpr fun h ↦ absurd le_rfl h, hseam]
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h (by linarith), add_sub_cancel_left]

private lemma lipschitzWith_concatTraj {X : Type*} [PseudoMetricSpace X] {s₀ A : ℝ}
    (hs₀ : 0 ≤ s₀) {F₁ F₂ : ℝ → X} (h₁ : LipschitzWith s₀.toNNReal F₁)
    (h₂ : LipschitzWith s₀.toNNReal F₂) (hseam : F₁ A = F₂ 0) :
    LipschitzWith s₀.toNNReal (concatTraj A F₁ F₂) := by
  have hd₁ : ∀ a b, dist (F₁ a) (F₁ b) ≤ s₀ * |a - b| := fun a b ↦ by
    simpa [Real.coe_toNNReal s₀ hs₀, Real.dist_eq] using h₁.dist_le_mul a b
  have hd₂ : ∀ a b, dist (F₂ a) (F₂ b) ≤ s₀ * |a - b| := fun a b ↦ by
    simpa [Real.coe_toNNReal s₀ hs₀, Real.dist_eq] using h₂.dist_le_mul a b
  have hord : ∀ {t₁ t₂ : ℝ}, t₁ ≤ t₂ →
      dist (concatTraj A F₁ F₂ t₁) (concatTraj A F₁ F₂ t₂) ≤ s₀ * (t₂ - t₁) := by
    intro t₁ t₂ hle; by_cases ht₂ : t₂ ≤ A
    · rw [concatTraj_of_le F₁ F₂ (hle.trans ht₂), concatTraj_of_le F₁ F₂ ht₂]
      exact (hd₁ t₁ t₂).trans_eq (by rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hle)])
    · by_cases ht₁ : A < t₁
      · dsimp only [concatTraj]
        rw [ite_eq_right_iff.mpr fun h ↦ absurd h ht₁.not_ge,
          ite_eq_right_iff.mpr fun h ↦ absurd h ht₂]
        exact (hd₂ _ _).trans_eq (by
          rw [show (t₁ - A) - (t₂ - A) = -(t₂ - t₁) by ring, abs_neg,
            abs_of_nonneg (sub_nonneg.mpr hle)])
      · have ht₁_le : t₁ ≤ A := not_lt.mp ht₁
        have ht₂_gt : A < t₂ := not_le.mp ht₂
        rw [concatTraj_of_le F₁ F₂ ht₁_le,
          show concatTraj A F₁ F₂ t₂ = F₂ (t₂ - A) from ite_eq_right_iff.mpr fun h ↦ absurd h ht₂]
        have hstep₁ : dist (F₁ t₁) (F₁ A) ≤ s₀ * (A - t₁) :=
          (hd₁ t₁ A).trans_eq (by rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr ht₁_le)])
        have hstep₂ : dist (F₁ A) (F₂ (t₂ - A)) ≤ s₀ * (t₂ - A) := by
          rw [hseam]; exact (hd₂ 0 (t₂ - A)).trans_eq
            (by rw [zero_sub, abs_neg, abs_of_nonneg (sub_nonneg.mpr ht₂_gt.le)])
        linarith [dist_triangle (F₁ t₁) (F₁ A) (F₂ (t₂ - A))]
  refine LipschitzWith.of_dist_le_mul fun t₁ t₂ ↦ ?_
  rw [Real.coe_toNNReal s₀ hs₀, Real.dist_eq]
  rcases le_total t₁ t₂ with hle | hle
  · simpa [abs_sub_comm t₁ t₂, abs_of_nonneg (sub_nonneg.mpr hle)] using hord hle
  · rw [dist_comm, abs_of_nonneg (sub_nonneg.mpr hle)]; exact hord hle

private lemma exists_stage_one_walk_with_loops {V BEdge Ray : Type*}
    (G : MetricGraph V BEdge Ray) [Fact G.IsPreconnected]
    {s₀ : ℝ} (hs₀ : 0 < s₀) (T_loop : V → ℝ) (f_loop : V → ℝ → G.Point)
    (hT_nn : ∀ v, 0 ≤ T_loop v) (hlip : ∀ v, LipschitzWith s₀.toNNReal (f_loop v))
    (h0 : ∀ v, f_loop v 0 = .vertex v) (hend : ∀ v, f_loop v (T_loop v) = .vertex v)
    {u w : V} (p : G.Walk u w) :
    ∀ (S : Finset V), (∀ v ∈ S, Walk.visitsVertex v p) →
      ∃ (D : ℝ) (F : ℝ → G.Point), 0 ≤ D ∧ LipschitzWith s₀.toNNReal F ∧
        F 0 = .vertex u ∧ F D = .vertex w ∧
        ∀ v ∈ S, ∃ a : ℝ, 0 ≤ a ∧ a + T_loop v ≤ D ∧
          ∀ τ ∈ Set.Icc 0 (T_loop v), F (a + τ) = f_loop v τ := by
  classical
  have prepend_step : ∀ {u y w : V} {de : ℝ} (stepCurve Fq : ℝ → G.Point) (S : Finset V),
      0 ≤ de → LipschitzWith s₀.toNNReal stepCurve →
      stepCurve 0 = .vertex u → stepCurve de = .vertex y →
      ∀ {Dq : ℝ}, 0 ≤ Dq → LipschitzWith s₀.toNNReal Fq →
        Fq 0 = .vertex y → Fq Dq = .vertex w →
        (∀ v ∈ S.erase u, ∃ a : ℝ, 0 ≤ a ∧ a + T_loop v ≤ Dq ∧
          ∀ τ ∈ Set.Icc 0 (T_loop v), Fq (a + τ) = f_loop v τ) →
        ∃ (D : ℝ) (F : ℝ → G.Point), 0 ≤ D ∧ LipschitzWith s₀.toNNReal F ∧
          F 0 = .vertex u ∧ F D = .vertex w ∧
          ∀ v ∈ S, ∃ a : ℝ, 0 ≤ a ∧ a + T_loop v ≤ D ∧
            ∀ τ ∈ Set.Icc 0 (T_loop v), F (a + τ) = f_loop v τ := by
    intro u y w de stepCurve Fq S hde0 hstep_lip hstep0 hstep_end Dq hDq0 hlip_q hFq0 hFq_end hemb_q
    let tailCurve : ℝ → G.Point := concatTraj de stepCurve Fq
    have htail_lip := lipschitzWith_concatTraj hs₀.le hstep_lip hlip_q (hstep_end.trans hFq0.symm)
    have htail0 : tailCurve 0 = .vertex u := (concatTraj_of_le stepCurve Fq hde0).trans hstep0
    have htail_end : tailCurve (de + Dq) = .vertex w :=
      (concatTraj_add (hstep_end.trans hFq0.symm) hDq0).trans hFq_end
    by_cases huS : u ∈ S
    · let F : ℝ → G.Point := concatTraj (T_loop u) (f_loop u) tailCurve
      refine ⟨T_loop u + (de + Dq), F, add_nonneg (hT_nn u) (add_nonneg hde0 hDq0),
        lipschitzWith_concatTraj hs₀.le (hlip u) htail_lip ((hend u).trans htail0.symm),
        (concatTraj_of_le _ _ (hT_nn u)).trans (h0 u),
        (concatTraj_add ((hend u).trans htail0.symm) (add_nonneg hde0 hDq0)).trans htail_end,
        fun v hv ↦ ?_⟩
      by_cases hvu : v = u
      · subst hvu; exact ⟨0, le_rfl, by linarith [hde0, hDq0],
          fun τ hτ ↦ by rw [zero_add]; exact concatTraj_of_le _ _ hτ.2⟩
      · obtain ⟨aq, haq0, haq_le, haq_eq⟩ := hemb_q v (Finset.mem_erase.mpr ⟨hvu, hv⟩)
        refine ⟨T_loop u + de + aq, by linarith [hT_nn u], by linarith, fun τ hτ ↦ ?_⟩
        dsimp only [F]; rw [show T_loop u + de + aq + τ = T_loop u + (de + (aq + τ)) by ring,
          concatTraj_add ((hend u).trans htail0.symm) (by linarith [hτ.1])]
        dsimp only [tailCurve]
        rw [concatTraj_add (hstep_end.trans hFq0.symm) (by linarith [hτ.1]), haq_eq τ hτ]
    · have hS'_eq : S.erase u = S := Finset.erase_eq_of_notMem huS
      refine ⟨de + Dq, tailCurve, add_nonneg hde0 hDq0, htail_lip, htail0, htail_end, fun v hv ↦ ?_⟩
      obtain ⟨aq, haq0, haq_le, haq_eq⟩ := hemb_q v (hS'_eq.symm ▸ hv)
      refine ⟨de + aq, by linarith, by linarith, fun τ hτ ↦ ?_⟩
      dsimp only [tailCurve]
      rw [add_assoc, concatTraj_add (hstep_end.trans hFq0.symm) (by linarith [hτ.1]), haq_eq τ hτ]
  induction p with
  | nil u =>
    intro S hS; by_cases huS : u ∈ S
    · refine ⟨T_loop u, f_loop u, hT_nn u, hlip u, h0 u, hend u, fun v hv ↦ ?_⟩
      have huv := (Walk.visitsVertex_nil v u).mp (hS v hv)
      subst huv; exact ⟨0, le_rfl, (zero_add _).le, fun τ _ ↦ by rw [zero_add]⟩
    · refine ⟨0, fun _ ↦ Point.vertex u, le_rfl, LipschitzWith.const' (Point.vertex u), rfl, rfl,
        fun v hv ↦ absurd (((Walk.visitsVertex_nil v u).mp (hS v hv)).symm ▸ hv) huS⟩
  | @consFwd u y w e hs ht q ih =>
    intro S hS
    obtain ⟨Dq, Fq, hDq0, hlip_q, hFq0, hFq_end, hemb_q⟩ := ih (S.erase u) fun v hv ↦
      ((Walk.visitsVertex_consFwd v e hs ht q).mp
        (hS v (Finset.mem_erase.mp hv).2)).resolve_left (Finset.mem_erase.mp hv).1.symm
    have hlen : (Walk.consFwd e hs ht (.nil y)).length = G.edgeLen e := by simp
    exact prepend_step (walkCurve (.consFwd e hs ht (.nil y)) s₀) Fq S
      (div_nonneg (G.edgeLen_nonneg e) hs₀.le) (lipschitzWith_walkCurve _ hs₀.le)
      (walkCurve_zero _ s₀) (hlen ▸ walkCurve_div_speed _ hs₀) hDq0 hlip_q hFq0 hFq_end hemb_q
  | @consBwd u y w e ht hs q ih =>
    intro S hS
    obtain ⟨Dq, Fq, hDq0, hlip_q, hFq0, hFq_end, hemb_q⟩ := ih (S.erase u) fun v hv ↦
      ((Walk.visitsVertex_consBwd v e ht hs q).mp
        (hS v (Finset.mem_erase.mp hv).2)).resolve_left (Finset.mem_erase.mp hv).1.symm
    have hlen : (Walk.consBwd e ht hs (.nil y)).length = G.edgeLen e := by simp
    exact prepend_step (walkCurve (.consBwd e ht hs (.nil y)) s₀) Fq S
      (div_nonneg (G.edgeLen_nonneg e) hs₀.le) (lipschitzWith_walkCurve _ hs₀.le)
      (walkCurve_zero _ s₀) (hlen ▸ walkCurve_div_speed _ hs₀) hDq0 hlip_q hFq0 hFq_end hemb_q

private noncomputable def openEdgeCoord {V BEdge Ray : Type*} (G : MetricGraph V BEdge Ray)
    (e : BEdge) : G.Point → ℝ := by
  classical exact G.mkFun (fun _ ↦ 0) (fun e' r ↦ if e' = e then r else 0) (fun _ _ ↦ 0)

private lemma openEdgeCoord_mem_and_edgeMap {V BEdge Ray : Type*} {G : MetricGraph V BEdge Ray}
    {e : BEdge} {x : G.Point} (hx : x ∈ G.openEdgeSet e) :
    openEdgeCoord G e x ∈ Set.Ioo 0 (G.edgeLen e) ∧ G.edgeMap e (openEdgeCoord G e x) = x := by
  classical
  obtain ⟨r, rfl⟩ := (G.mem_openEdgeSet_iff e).mp hx
  have hval : openEdgeCoord G e (.edge e r) = r.1 := by simp [openEdgeCoord]
  rw [hval]; exact ⟨r.2, G.edgeMap_coe_Ioo e r⟩

/-- **Finiteness of winning cop speeds**: every connected, combinatorially compact metric
multigraph admits a finite winning speed $s \in \mathbb{R}$. -/
theorem exists_hasWinningSpeed {V BEdge Ray : Type*} (G : MetricGraph V BEdge Ray)
    [Fact G.IsConnected] [Fact G.IsCompactGraph] : ∃ s : ℝ, HasWinningSpeed G s := by
  classical
  have hconn : G.IsConnected := Fact.out
  have : Finite BEdge := (G.isCompactGraph_iff.mp Fact.out).1
  have : IsEmpty Ray := (G.isCompactGraph_iff.mp Fact.out).2
  let v₀ : V := hconn.nonempty.some
  by_cases hE : Nonempty BEdge
  · have : Finite V := hconn.finite_of_finite_edges
    let _ : Fintype V := Fintype.ofFinite V
    let _ : Fintype BEdge := Fintype.ofFinite BEdge
    obtain ⟨ℓ₀, hℓ₀_pos, hℓ₀⟩ := G.hasPosInfEdgeLen_iff.mp Fact.out
    let r₀ : ℝ := ℓ₀ / 3
    have hr₀_pos : 0 < r₀ := by dsimp only [r₀]; linarith
    have h3 : ∀ e : BEdge, 3 * r₀ ≤ G.edgeLen e := fun e ↦ by dsimp only [r₀]; linarith [hℓ₀ e]
    let s₀ : ℝ := 2 * (∑ v : V, (Nat.card (G.IncidHalfEdge v) : ℝ)) + 2
    have hs₀_gt : ∀ v : V, 2 * (Nat.card (G.IncidHalfEdge v) : ℝ) + 1 < s₀ := fun v ↦ by
      have hle := Finset.single_le_sum (f := fun w : V ↦ (Nat.card (G.IncidHalfEdge w) : ℝ))
        (fun w _ ↦ Nat.cast_nonneg _) (Finset.mem_univ v)
      dsimp only [s₀]; linarith
    have hs₀_pos : 0 < s₀ := by
      linarith [hs₀_gt v₀, (Nat.cast_nonneg (Nat.card (G.IncidHalfEdge v₀)) : (0 : ℝ) ≤ _)]
    choose T_loop ε_loop f_loop hT_pos hε_pos hlip_loop h0_loop hend_loop hclear_loop using
      fun v : V ↦ exists_vertex_collar_clear_loop G hr₀_pos h3 v (hs₀_gt v)
    obtain ⟨p, hvis, huse, _, _⟩ := exists_covering_closed_walk G v₀
    obtain ⟨T₁, F₁, hT₁_nn, hlip₁, _, hF₁_end, hstage₁⟩ :=
      exists_stage_one_walk_with_loops G hs₀_pos T_loop f_loop (fun v ↦ (hT_pos v).le)
        hlip_loop h0_loop hend_loop p Finset.univ (fun v _ ↦ hvis v)
    let T₂ : ℝ := p.length / s₀
    have hT₂_pos : 0 < T₂ := by
      obtain ⟨e₀⟩ := hE
      obtain ⟨a, ha0, halen, _⟩ := exists_subinterval_walkUnitCurve_sweep (huse e₀)
      exact div_pos (by linarith [G.edgeLen_pos e₀]) hs₀_pos
    let F₂ : ℝ → G.Point := walkCurve p s₀
    have hF₂_0 : F₂ 0 = .vertex v₀ := walkCurve_zero p s₀
    let T_base : ℝ := T₁ + T₂
    have hT_base_pos : 0 < T_base := by linarith
    let F_base : ℝ → G.Point := concatTraj T₁ F₁ F₂
    have hlip_base : LipschitzWith s₀.toNNReal F_base :=
      lipschitzWith_concatTraj hs₀_pos.le hlip₁ (lipschitzWith_walkCurve p hs₀_pos.le)
        (hF₁_end.trans hF₂_0.symm)
    let ε_min : ℝ := Finset.univ.inf' ⟨v₀, Finset.mem_univ v₀⟩ ε_loop
    have hε_min_pos : 0 < ε_min := (Finset.lt_inf'_iff _).mpr fun v _ ↦ hε_pos v
    have hε_min_le : ∀ v : V, ε_min ≤ ε_loop v := fun v ↦ Finset.inf'_le ε_loop (Finset.mem_univ v)
    let α : ℝ := max 1 (T_base / (ε_min / 2) + 1)
    have hα_ge_one : 1 ≤ α := le_max_left _ _
    have hα_pos : 0 < α := lt_of_lt_of_le zero_lt_one hα_ge_one
    let s : ℝ := α * s₀
    have hs_pos : 0 < s := mul_pos hα_pos hs₀_pos
    let T : ℝ := T_base / α
    have hT_pos_tot : 0 < T := div_pos hT_base_pos hα_pos
    have hT_lt_half : T < ε_min / 2 := by
      have hgt : T_base / (ε_min / 2) < α :=
        lt_of_lt_of_le (by linarith) (le_max_right 1 (T_base / (ε_min / 2) + 1))
      rw [show T = T_base / α from rfl, div_lt_iff₀ hα_pos]
      linarith [(div_lt_iff₀ (half_pos hε_min_pos)).mp hgt]
    let f : ℝ → G.Point := fun t ↦ F_base (α * t)
    have hf_cop : IsCopStrategy G s T f := by
      refine isCopStrategy_iff_dist.mpr ⟨hs_pos.le, hT_pos_tot.le, fun t₁ _ t₂ _ ↦ ?_⟩
      have hd := hlip_base.dist_le_mul (α * t₁) (α * t₂)
      rw [Real.coe_toNNReal s₀ hs₀_pos.le, Real.dist_eq, ← mul_sub, abs_mul,
        abs_of_pos hα_pos] at hd
      exact hd.trans_eq (by dsimp only [s]; ring)
    refine ⟨s, T, f, hf_cop, fun g hg ↦ ?_⟩
    by_contra hmiss; rw [captures_iff] at hmiss; push Not at hmiss
    have hvertex_clear : ∀ t ∈ Set.Icc (T₁ / α) T, ∀ v : V, ε_min / 2 < dist (.vertex v) (g t) := by
      intro t ht v
      obtain ⟨a_v, ha_v0, ha_v_le, ha_v_eq⟩ := hstage₁ v (Finset.mem_univ v)
      let g_v : ℝ → G.Point := fun u ↦ g ((a_v + u) / α)
      have hmem_gv : ∀ u ∈ Set.Icc 0 (T_loop v), (a_v + u) / α ∈ Set.Icc 0 T := fun u hu ↦
        ⟨div_nonneg (by linarith [hu.1]) hα_pos.le,
         div_le_div_of_nonneg_right (by dsimp only [T_base]; linarith [hu.2, hT₂_pos]) hα_pos.le⟩
      have hgv_lip : LipschitzOnWith 1 g_v (Set.Icc 0 (T_loop v)) := by
        refine LipschitzOnWith.mk_one fun u₁ hu₁ u₂ hu₂ ↦ ?_; rw [Real.dist_eq]
        calc dist (g ((a_v + u₁) / α)) (g ((a_v + u₂) / α))
            ≤ |(a_v + u₁) / α - (a_v + u₂) / α| := hg.dist_le (hmem_gv u₁ hu₁) (hmem_gv u₂ hu₂)
          _ = |u₁ - u₂| / α := by
            rw [show (a_v + u₁) / α - (a_v + u₂) / α = (u₁ - u₂) / α by ring, abs_div,
              abs_of_pos hα_pos]
          _ ≤ |u₁ - u₂| := div_le_self (abs_nonneg _) hα_ge_one
      rcases hclear_loop v g_v hgv_lip with ⟨u, hu, hcap_u⟩ | hdist_Tv
      · refine False.elim (hmiss ((a_v + u) / α) (hmem_gv u hu) ?_); dsimp only [f, F_base]
        rw [mul_div_cancel₀ _ hα_pos.ne', concatTraj_of_le F₁ F₂ (by linarith [hu.2]),
          ha_v_eq u hu, hcap_u]
      · let t_v : ℝ := (a_v + T_loop v) / α
        have htv_mem : t_v ∈ Set.Icc 0 T := hmem_gv (T_loop v) ⟨(hT_pos v).le, le_rfl⟩
        have htv_le_t : t_v ≤ t := (div_le_div_of_nonneg_right ha_v_le hα_pos.le).trans ht.1
        have hstep_g : dist (g t_v) (g t) ≤ T :=
          (hg.dist_le htv_mem ⟨(div_nonneg hT₁_nn hα_pos.le).trans ht.1, ht.2⟩).trans (by
            rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr htv_le_t)]; linarith [htv_mem.1, ht.2])
        have htri := dist_triangle (.vertex v) (g t) (g t_v)
        rw [dist_comm (g t) (g t_v)] at htri; linarith [hε_min_le v]
    have hnot_vertex : ∀ t ∈ Set.Icc (T₁ / α) T, g t ∈ (⋃ e : BEdge, G.openEdgeSet e) := by
      intro t ht
      have hmem_compl : g t ∈ G.vertexSetᶜ := fun ⟨v, hv⟩ ↦ by
        have hpos := hvertex_clear t ht v; rw [← hv, dist_self] at hpos; linarith
      rw [G.compl_vertexSet] at hmem_compl
      rcases hmem_compl with he | ⟨_, ⟨r, rfl⟩, _⟩; exacts [he, isEmptyElim r]
    have ht_start_mem : T₁ / α ∈ Set.Icc (T₁ / α) T :=
      ⟨le_rfl, div_le_div_of_nonneg_right (by dsimp only [T_base]; linarith) hα_pos.le⟩
    obtain ⟨_, ⟨e_star, rfl⟩, hstart_edge⟩ := hnot_vertex (T₁ / α) ht_start_mem
    have hstay_edge : ∀ t ∈ Set.Icc (T₁ / α) T, g t ∈ G.openEdgeSet e_star := by
      let J := Set.Icc (T₁ / α) T; let U₁ := G.openEdgeSet e_star
      let U₂ := ⋃ e ∈ ({e_star}ᶜ : Set BEdge), G.openEdgeSet e
      have hsub_J : J ⊆ Set.Icc 0 T := Set.Icc_subset_Icc_left (div_nonneg hT₁_nn hα_pos.le)
      have hpre_img : IsPreconnected (g '' J) :=
        isPreconnected_Icc.image g (hg.continuousOn.mono hsub_J)
      have hcov : g '' J ⊆ U₁ ∪ U₂ := by
        rintro _ ⟨t, ht, rfl⟩; obtain ⟨_, ⟨e, rfl⟩, hte⟩ := hnot_vertex t ht
        by_cases he : e = e_star
        · subst he; exact Or.inl hte
        · exact Or.inr (Set.mem_biUnion he hte)
      have hdisj : Disjoint U₁ U₂ :=
        Set.disjoint_iUnion₂_right.mpr fun e he ↦ G.disjoint_openEdgeSet (Ne.symm he)
      have hempty : g '' J ∩ (U₁ ∩ U₂) = ∅ := by
        rw [Set.disjoint_iff_inter_eq_empty.mp hdisj, Set.inter_empty]
      rcases isPreconnected_iff_subset_of_disjoint.mp hpre_img U₁ U₂
          (G.isOpen_openEdgeSet e_star) (isOpen_biUnion fun e _ ↦ G.isOpen_openEdgeSet e)
          hcov hempty with hsub₁ | hsub₂
      · exact fun t ht ↦ hsub₁ ⟨t, ht, rfl⟩
      · exact absurd (hsub₂ ⟨T₁ / α, ht_start_mem, rfl⟩) (Set.disjoint_left.mp hdisj hstart_edge)
    obtain ⟨a₀, b₀, ha₀0, hb₀_le, hba₀, hsweep⟩ :=
      exists_subinterval_walkCurve_sweep (huse e_star) hs₀_pos
    let c : ℝ := (T₁ + a₀) / α; let d : ℝ := (T₁ + b₀) / α
    have hab₀_le : a₀ ≤ b₀ := by linarith [div_pos (G.edgeLen_pos e_star) hs₀_pos]
    have hcd_le : c ≤ d := div_le_div_of_nonneg_right (by linarith) hα_pos.le
    have hcd_sub_J : Set.Icc c d ⊆ Set.Icc (T₁ / α) T := fun t ht ↦
      ⟨(div_le_div_of_nonneg_right (by linarith) hα_pos.le).trans ht.1,
       ht.2.trans (div_le_div_of_nonneg_right (by dsimp only [T_base]; linarith) hα_pos.le)⟩
    have hcd_sub_tot : Set.Icc c d ⊆ Set.Icc 0 T :=
      hcd_sub_J.trans (Set.Icc_subset_Icc_left (div_nonneg hT₁_nn hα_pos.le))
    have hdc_len : s * (d - c) = G.edgeLen e_star := by
      rw [show d - c = (b₀ - a₀) / α by dsimp only [c, d]; ring, hba₀]
      dsimp only [s]; field_simp [hα_pos.ne', hs₀_pos.ne']
    let r : ℝ → ℝ := fun t ↦ openEdgeCoord G e_star (g t)
    have hr_prop : ∀ t ∈ Set.Icc c d, r t ∈ Set.Ioo 0 (G.edgeLen e_star) ∧
        G.edgeMap e_star (r t) = g t ∧ ε_min / 2 < r t ∧ r t < G.edgeLen e_star - ε_min / 2 := by
      intro t ht
      obtain ⟨hIoo, heq_g⟩ := openEdgeCoord_mem_and_edgeMap (hstay_edge t (hcd_sub_J ht))
      have hd_src := hvertex_clear t (hcd_sub_J ht) (G.src e_star)
      have hd_tgt := hvertex_clear t (hcd_sub_J ht) (G.tgt e_star)
      have hle_src : dist (.vertex (G.src e_star)) (g t) ≤ r t := by
        rw [← heq_g, ← G.edgeMap_zero e_star]
        exact (G.dist_edgeMap_le e_star 0 (r t)).trans_eq (by rw [sub_zero, abs_of_pos hIoo.1])
      have hle_tgt : dist (.vertex (G.tgt e_star)) (g t) ≤ G.edgeLen e_star - r t := by
        rw [← heq_g, ← G.edgeMap_edgeLen e_star]
        exact (G.dist_edgeMap_le e_star (G.edgeLen e_star) (r t)).trans_eq
          (by rw [show r t - G.edgeLen e_star = -(G.edgeLen e_star - r t) by ring, abs_neg,
            abs_of_pos (sub_pos.mpr hIoo.2)])
      exact ⟨hIoo, heq_g, hd_src.trans_le hle_src, by linarith⟩
    have hr_lip : LipschitzOnWith 1 r (Set.Icc c d) := by
      refine LipschitzOnWith.mk_one fun t₁ ht₁ t₂ ht₂ ↦ ?_; rw [Real.dist_eq, Real.dist_eq]
      obtain ⟨hIoo₁, heq₁, hlow₁, hhigh₁⟩ := hr_prop t₁ ht₁
      obtain ⟨hIoo₂, heq₂, hlow₂, hhigh₂⟩ := hr_prop t₂ ht₂
      have hmin_le := G.min_abs_sub_le_dist_edgeMap e_star ⟨hIoo₁.1.le, hIoo₁.2.le⟩
        ⟨hIoo₂.1.le, hIoo₂.2.le⟩
      rw [heq₁, heq₂] at hmin_le
      have hg_dist : dist (g t₁) (g t₂) ≤ |t₁ - t₂| :=
        hg.dist_le (hcd_sub_tot ht₁) (hcd_sub_tot ht₂)
      have ht_span : |t₁ - t₂| ≤ T := by
        have h0c : 0 ≤ c := (div_nonneg hT₁_nn hα_pos.le).trans (hcd_sub_J ⟨le_rfl, hcd_le⟩).1
        have hdT : d ≤ T := (hcd_sub_J ⟨hcd_le, le_rfl⟩).2
        rw [abs_le]; exact ⟨by linarith [ht₁.1, ht₂.2], by linarith [ht₂.1, ht₁.2]⟩
      have hdiff_lt : |r t₂ - r t₁| < G.edgeLen e_star - ε_min := by
        rw [abs_lt]; exact ⟨by linarith, by linarith⟩
      have hmin_eq : min |r t₂ - r t₁| (G.edgeLen e_star - |r t₂ - r t₁|) = |r t₂ - r t₁| := by
        refine min_eq_left ?_; by_contra! hlt_other
        linarith [(min_eq_right hlt_other.le) ▸ hmin_le]
      rw [hmin_eq, abs_sub_comm] at hmin_le; exact hmin_le.trans hg_dist
    have hf_on_cd : ∀ t ∈ Set.Icc c d, f t = walkCurve p s₀ (a₀ + α * (t - c)) ∧
        a₀ + α * (t - c) ∈ Set.Icc a₀ b₀ ∧ s₀ * (a₀ + α * (t - c) - a₀) = s * (t - c) := by
      intro t ht
      have htau_nn : 0 ≤ a₀ + α * (t - c) :=
        add_nonneg ha₀0 (mul_nonneg hα_pos.le (sub_nonneg.mpr ht.1))
      have hαt : α * t = T₁ + (a₀ + α * (t - c)) := by
        dsimp only [c]; linarith [mul_div_cancel₀ (T₁ + a₀) hα_pos.ne', mul_sub α t ((T₁ + a₀) / α)]
      have hmem_ab : a₀ + α * (t - c) ∈ Set.Icc a₀ b₀ := by
        refine ⟨by linarith [mul_nonneg hα_pos.le (sub_nonneg.mpr ht.1)], ?_⟩
        have := mul_le_mul_of_nonneg_left ht.2 hα_pos.le
        rw [mul_div_cancel₀ _ hα_pos.ne'] at this; linarith
      refine ⟨?_, hmem_ab, by dsimp only [s]; ring⟩
      dsimp only [f, F_base, F₂]; rw [hαt, concatTraj_add (hF₁_end.trans hF₂_0.symm) htau_nn]
    have hcont_lin : ContinuousOn (fun t ↦ s * (t - c)) (Set.Icc c d) :=
      (continuous_const.mul (continuous_id.sub continuous_const)).continuousOn
    rcases hsweep with hfwd | hbwd
    · obtain ⟨t_hit, ht_hit, hψ_hit⟩ :=
        intermediate_value_Icc' (f := fun t ↦ r t - s * (t - c)) hcd_le
          (hr_lip.continuousOn.sub hcont_lin) (Set.mem_Icc.mpr
            ⟨by linarith [hdc_len, (hr_prop d ⟨hcd_le, le_rfl⟩).1.2],
             by linarith [(hr_prop c ⟨le_rfl, hcd_le⟩).1.1]⟩ : (0 : ℝ) ∈ Set.Icc _ _)
      obtain ⟨hf_eq, hab_mem, hspeed_eq⟩ := hf_on_cd t_hit ht_hit
      refine hmiss t_hit (hcd_sub_tot ht_hit) ?_
      rw [hf_eq, hfwd _ hab_mem, hspeed_eq, ← sub_eq_zero.mp hψ_hit, (hr_prop t_hit ht_hit).2.1]
    · obtain ⟨t_hit, ht_hit, hψ_hit⟩ :=
        intermediate_value_Icc (f := fun t ↦ r t - (G.edgeLen e_star - s * (t - c))) hcd_le
          (hr_lip.continuousOn.sub (continuousOn_const.sub hcont_lin)) (Set.mem_Icc.mpr
            ⟨by linarith [(hr_prop c ⟨le_rfl, hcd_le⟩).1.2],
             by linarith [hdc_len, (hr_prop d ⟨hcd_le, le_rfl⟩).1.1]⟩ : (0 : ℝ) ∈ Set.Icc _ _)
      obtain ⟨hf_eq, hab_mem, hspeed_eq⟩ := hf_on_cd t_hit ht_hit
      refine hmiss t_hit (hcd_sub_tot ht_hit) ?_
      rw [hf_eq, hbwd _ hab_mem, hspeed_eq, ← sub_eq_zero.mp hψ_hit, (hr_prop t_hit ht_hit).2.1]
  · have : IsEmpty BEdge := not_nonempty_iff.mp hE
    have hpt_eq : ∀ x : G.Point, x = .vertex v₀ := fun x ↦ by
      cases x with
      | vertex v =>
        obtain ⟨q⟩ := hconn.isPreconnected v₀ v; cases q with
        | nil _ => rfl
        | consFwd e _ _ _ | consBwd e _ _ _ => exact False.elim (IsEmpty.false e)
      | edge e _ => exact False.elim (IsEmpty.false e)
      | ray r _ => exact False.elim (IsEmpty.false r)
    refine ⟨0, 0, fun _ ↦ .vertex v₀, ⟨le_rfl, le_rfl, ?_⟩, fun g _ ↦
      ⟨0, ⟨le_rfl, le_rfl⟩, (hpt_eq (g 0)).symm⟩⟩
    simp

/-- The critical cop speed `criticalSpeed G` of any connected, combinatorially compact metric
multigraph is never `⊤`. -/
theorem criticalSpeed_ne_top {V BEdge Ray : Type*} (G : MetricGraph V BEdge Ray)
    [Fact G.IsConnected] [Fact G.IsCompactGraph] : criticalSpeed G ≠ ⊤ :=
  criticalSpeed_ne_top_iff.mpr (exists_hasWinningSpeed G)

/-- The critical cop speed `criticalSpeed G` of any connected, combinatorially compact metric
multigraph is strictly less than `⊤`. -/
theorem criticalSpeed_lt_top {V BEdge Ray : Type*} (G : MetricGraph V BEdge Ray)
    [Fact G.IsConnected] [Fact G.IsCompactGraph] : criticalSpeed G < ⊤ :=
  criticalSpeed_lt_top_iff.mpr (exists_hasWinningSpeed G)

/-- Every connected, combinatorially compact metric multigraph admits a finite speed $s$, a time
horizon $T_0$, and a cop trajectory $f$ forming an optimal strategy `IsOptimalStrategy G s T₀ f`. -/
theorem exists_winningSpeed_and_isOptimalStrategy {V BEdge Ray : Type*}
    (G : MetricGraph V BEdge Ray) [Fact G.IsConnected] [Fact G.IsCompactGraph] :
    ∃ (s T₀ : ℝ) (f : ℝ → G.Point), IsOptimalStrategy G s T₀ f := by
  obtain ⟨s, hs⟩ := exists_hasWinningSpeed G
  obtain ⟨T₀, f, hf⟩ := exists_isOptimalStrategy G hs
  exact ⟨s, T₀, f, hf⟩

end GlobalStrategyAndMainTheorems

end Papers.arxiv_2512_18468
