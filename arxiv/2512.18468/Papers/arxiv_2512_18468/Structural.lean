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

public import PaperLib.Analysis.MetricGraph.MetricTree
public import Papers.arxiv_2512_18468.Defs

/-!
# Structural Reductions and Cycle Critical Speed for the Cop–Robber Game

This module formalizes the structural lemmas and the cycle benchmark for the continuous-time
zero-visibility cop–robber pursuit–evasion game on metric graphs from Daniel Berend and Michael D.
Boshernitzan (`arXiv:2512.18468v1`, Sections 1 and 3):

1. **Shortening an edge incident to a leaf**: `shortenLeafEdge` replaces the length of a bounded
   edge `e₀` by `L' > 0` while preserving vertices, endpoints, and ray origins. When `v` is a
   leaf incident to `e₀` (in either orientation `G.src e₀ = v` or `G.tgt e₀ = v`) and
   `L' ≤ G.edgeLen e₀`, the canonical inclusion `shortenLeafEdgeIncl` and clamped retraction
   `shortenLeafEdgeRetract` form a $1$-Lipschitz retraction pair, yielding monotonicity of winning
   times, winning speeds, critical speed `criticalSpeed_shortenLeafEdge_le`, and attached
   pendant-segment critical speed `criticalSpeed_attachLeafSegment_mono`.
2. **Uniform edge-length scaling invariance**: `scaleEdges` multiplies every bounded edge length
   by a constant `c > 0`, inducing a point bijection `scaleEdgesEquiv` that scales shortest-path
   distances by `c` (`dist_scaleEdgesEquiv`), scales winning times by `c`
   (`isWinningTime_scaleEdges_iff`), and leaves winning speeds and critical speed invariant
   (`hasWinningSpeed_scaleEdges_iff`, `criticalSpeed_scaleEdges`).
3. **Exact critical speed of a cycle**: on the single-cycle metric graph `MetricGraph.cycleGraph L`
   ($L > 0$), no speed $s \le 1$ is winning (`not_hasWinningSpeed_cycleGraph_of_le_one`, via
   antipodal evasion at distance $L / 2$), every speed $s > 1$ is winning
   (`hasWinningSpeed_cycleGraph_of_one_lt`, via uniform periodic wrapping and lifting $1$-Lipschitz
   robber trajectories to $\mathbb{R}$), and consequently $s^*(\mathcal{C}_L) = 1^+$
   (`criticalSpeed_cycleGraph`).

## Main declarations

- `shortenLeafEdge`, `shortenLeafEdgeIncl`, `shortenLeafEdgeRetract`,
  `shortenLeafEdgeRetract_shortenLeafEdgeIncl`, `dist_shortenLeafEdgeIncl_le`,
  `dist_shortenLeafEdgeRetract_le`: shortened-edge graph and $1$-Lipschitz retraction pair at a
  leaf.
- `isWinningTime_shortenLeafEdge_of_le`, `hasWinningSpeed_shortenLeafEdge_of_le`,
  `criticalSpeed_shortenLeafEdge_le`, `criticalSpeed_attachLeafSegment_mono`: monotonicity of
  winning horizons, winning speeds, and critical speed under shortening a leaf-incident edge.
- `scaleEdges`, `scaleEdgesEquiv`, `dist_scaleEdgesEquiv`, `isWinningTime_scaleEdges_iff`,
  `hasWinningSpeed_scaleEdges_iff`, `criticalSpeed_scaleEdges`: uniform edge-length scaling and
  critical speed invariance.
- `isWinningTime_subdivideEdge_iff`, `hasWinningSpeed_subdivideEdge_iff`,
  `criticalSpeed_subdivideEdge`: invariance of winning horizons, winning speeds, and critical speed
  under subdividing any bounded edge (including loops and parallel edges) at an interior point.
- `not_hasWinningSpeed_cycleGraph_of_le_one`, `hasWinningSpeed_cycleGraph_of_one_lt`,
  `criticalSpeed_cycleGraph`: exact critical speed $1^+$ of `cycleGraph L hL`.

## Source correspondence

- `arXiv:2512.18468v1`, Section 2 (`\label{sec:main-results}`, multigraph subdivision invariance):
  `isWinningTime_subdivideEdge_iff`, `hasWinningSpeed_subdivideEdge_iff`,
  `criticalSpeed_subdivideEdge`.
- `arXiv:2512.18468v1`, Section 3:
  - `\label{shorten-edge}`: `shortenLeafEdge`, `shortenLeafEdgeIncl`, `shortenLeafEdgeRetract`,
    `shortenLeafEdgeRetract_shortenLeafEdgeIncl`, `dist_shortenLeafEdgeIncl_le`,
    `dist_shortenLeafEdgeRetract_le`, `isWinningTime_shortenLeafEdge_of_le`,
    `hasWinningSpeed_shortenLeafEdge_of_le`, `criticalSpeed_shortenLeafEdge_le`,
    `criticalSpeed_attachLeafSegment_mono`.
  - `\label{constant-factor}`: `scaleEdges`, `scaleEdgesEquiv`, `dist_scaleEdgesEquiv`,
    `isWinningTime_scaleEdges_iff`, `hasWinningSpeed_scaleEdges_iff`, `criticalSpeed_scaleEdges`.
- `arXiv:2512.18468v1`, Section 1 (Introduction, cyclic graph benchmark):
  `not_hasWinningSpeed_cycleGraph_of_le_one`, `hasWinningSpeed_cycleGraph_of_one_lt`,
  `criticalSpeed_cycleGraph`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2512_18468
open MetricGraph
open scoped Papers.arxiv_2512_18468

private lemma abs_dist_sub_dist_le_dist {X : Type*} [PseudoMetricSpace X] (p a b : X) :
    |dist p b - dist p a| ≤ dist a b := by
  rw [dist_comm p b, dist_comm p a]
  exact (abs_dist_sub_le b a p).trans_eq (dist_comm b a)

private lemma dist_map_le_mul_of_edge_ray {V₁ E₁ R₁ V₂ E₂ R₂ : Type*}
    {G : MetricGraph V₁ E₁ R₁} {H : MetricGraph V₂ E₂ R₂}
    [Fact G.IsPreconnected] [Fact H.IsPreconnected] (f : G.Point → H.Point) {c : ℝ} (hc : 0 < c)
    (hE : ∀ e, ∀ s ∈ Set.Icc 0 (G.edgeLen e), ∀ t ∈ Set.Icc 0 (G.edgeLen e),
      dist (f (G.edgeMap e s)) (f (G.edgeMap e t)) ≤ c * |t - s|)
    (hR : ∀ r, ∀ s ≥ 0, ∀ t ≥ 0,
      dist (f (G.rayMap r s)) (f (G.rayMap r t)) ≤ c * |t - s|)
    (x y : G.Point) : dist (f x) (f y) ≤ c * dist x y := by
  have h := G.abs_sub_le_dist_of_edge_ray_lipschitz (f := fun z ↦ c⁻¹ * dist (f x) (f z))
    (fun e s hs t ht ↦ by
      rw [← mul_sub, abs_mul, abs_of_pos (inv_pos.mpr hc)]
      exact (mul_le_mul_of_nonneg_left ((abs_dist_sub_dist_le_dist _ _ _).trans (hE e s hs t ht))
        (inv_nonneg.mpr hc.le)).trans_eq (inv_mul_cancel_left₀ hc.ne' _))
    (fun r s hs t ht ↦ by
      rw [← mul_sub, abs_mul, abs_of_pos (inv_pos.mpr hc)]
      exact (mul_le_mul_of_nonneg_left ((abs_dist_sub_dist_le_dist _ _ _).trans (hR r s hs t ht))
        (inv_nonneg.mpr hc.le)).trans_eq (inv_mul_cancel_left₀ hc.ne' _)) x y
  rw [dist_self, mul_zero, sub_zero,
    abs_of_nonneg (mul_nonneg (inv_nonneg.mpr hc.le) dist_nonneg)] at h
  exact (mul_inv_cancel_left₀ hc.ne' (dist (f x) (f y))) ▸ mul_le_mul_of_nonneg_left h hc.le

private lemma dist_map_le_of_edge_ray {V₁ E₁ R₁ V₂ E₂ R₂ : Type*}
    {G : MetricGraph V₁ E₁ R₁} {H : MetricGraph V₂ E₂ R₂}
    [Fact G.IsPreconnected] [Fact H.IsPreconnected] (f : G.Point → H.Point)
    (hE : ∀ e, ∀ s ∈ Set.Icc 0 (G.edgeLen e), ∀ t ∈ Set.Icc 0 (G.edgeLen e),
      dist (f (G.edgeMap e s)) (f (G.edgeMap e t)) ≤ |t - s|)
    (hR : ∀ r, ∀ s ≥ 0, ∀ t ≥ 0, dist (f (G.rayMap r s)) (f (G.rayMap r t)) ≤ |t - s|)
    (x y : G.Point) : dist (f x) (f y) ≤ dist x y := by
  simpa using dist_map_le_mul_of_edge_ray f zero_lt_one
    (fun e s hs t ht ↦ by simpa using hE e s hs t ht)
    (fun r s hs t ht ↦ by simpa using hR r s hs t ht) x y

private def walkSameSkeleton {V BEdge R₁ R₂ : Type*} (G₁ : MetricGraph V BEdge R₁)
    (G₂ : MetricGraph V BEdge R₂) (hs : G₁.src = G₂.src) (ht : G₁.tgt = G₂.tgt) {u w : V} :
    G₁.Walk u w → G₂.Walk u w
  | .nil x => .nil x
  | .consFwd e hsrc htgt p =>
    .consFwd e (hs ▸ hsrc) (ht ▸ htgt) (walkSameSkeleton G₁ G₂ hs ht p)
  | .consBwd e htgt hsrc p =>
    .consBwd e (ht ▸ htgt) (hs ▸ hsrc) (walkSameSkeleton G₁ G₂ hs ht p)

/-! ### 1. Shortening an Edge Incident to a Leaf -/

section ShortenLeafEdge
variable {V BEdge Ray : Type*}

/-- Metric multigraph obtained from `G` by replacing the length of bounded edge `e₀` with `L' > 0`,
keeping `src`, `tgt`, `rayOrigin`, and all other bounded-edge lengths unchanged. -/
noncomputable def shortenLeafEdge (G : MetricGraph V BEdge Ray) (e₀ : BEdge) (L' : ℝ)
    (hL' : 0 < L') : MetricGraph V BEdge Ray := by
  let dec := Classical.decEq BEdge
  exact ofEdgeLen G.src G.tgt (fun e ↦ @ite _ (e = e₀) (dec e e₀) L' (G.edgeLen e))
    (fun e ↦ by split_ifs; exacts [hL', G.edgeLen_pos e]) G.rayOrigin

lemma shortenLeafEdge_def [DecidableEq BEdge] (G : MetricGraph V BEdge Ray) (e₀ : BEdge)
    (L' : ℝ) (hL' : 0 < L') :
    shortenLeafEdge G e₀ L' hL' =
      ofEdgeLen G.src G.tgt (fun e ↦ if e = e₀ then L' else G.edgeLen e)
        (fun e ↦ by split_ifs; exacts [hL', G.edgeLen_pos e]) G.rayOrigin := by
  rw [ext_iff_edgeLen]
  refine ⟨rfl, rfl, funext fun e ↦ ?_, rfl⟩
  change (@ite _ (e = e₀) (Classical.decEq BEdge e e₀) L' (G.edgeLen e)) =
    if e = e₀ then L' else G.edgeLen e
  split_ifs <;> rfl

section ShortenLeafEdgeBasic
variable (G : MetricGraph V BEdge Ray) (e₀ : BEdge) (L' : ℝ) (hL' : 0 < L')

@[simp, grind =] lemma shortenLeafEdge_src : (shortenLeafEdge G e₀ L' hL').src = G.src := rfl
@[simp, grind =] lemma shortenLeafEdge_tgt : (shortenLeafEdge G e₀ L' hL').tgt = G.tgt := rfl
@[simp, grind =] lemma shortenLeafEdge_rayOrigin :
    (shortenLeafEdge G e₀ L' hL').rayOrigin = G.rayOrigin := rfl

/-- The shortened edge `e₀` has length `L'` in `shortenLeafEdge G e₀ L' hL'`. -/
@[simp, grind =] theorem shortenLeafEdge_edgeLen_self :
    (shortenLeafEdge G e₀ L' hL').edgeLen e₀ = L' := by
  classical rw [shortenLeafEdge_def, ofEdgeLen_edgeLen]; simp

/-- Every bounded edge `e ≠ e₀` retains its original length `G.edgeLen e` in
`shortenLeafEdge G e₀ L' hL'`. -/
theorem shortenLeafEdge_edgeLen_of_ne {e : BEdge} (he : e ≠ e₀) :
    (shortenLeafEdge G e₀ L' hL').edgeLen e = G.edgeLen e := by
  classical rw [shortenLeafEdge_def, ofEdgeLen_edgeLen]; simp [he]

/-- Replacing the length of an edge preserves walk-preconnectedness. -/
@[simp, grind =] theorem isPreconnected_shortenLeafEdge_iff :
    (shortenLeafEdge G e₀ L' hL').IsPreconnected ↔ G.IsPreconnected :=
  ⟨fun h u w ↦ let ⟨p⟩ := h u w; ⟨walkSameSkeleton (shortenLeafEdge G e₀ L' hL') G rfl rfl p⟩,
   fun h u w ↦ let ⟨p⟩ := h u w; ⟨walkSameSkeleton G (shortenLeafEdge G e₀ L' hL') rfl rfl p⟩⟩

/-- Replacing the length of an edge preserves connectedness. -/
@[simp, grind =] theorem isConnected_shortenLeafEdge_iff :
    (shortenLeafEdge G e₀ L' hL').IsConnected ↔ G.IsConnected := by
  rw [isConnected_iff, isConnected_iff, isPreconnected_shortenLeafEdge_iff]

/-- Replacing the length of an edge preserves combinatorial compactness. -/
@[simp, grind =] theorem isCompactGraph_shortenLeafEdge_iff :
    (shortenLeafEdge G e₀ L' hL').IsCompactGraph ↔ G.IsCompactGraph := by
  rw [isCompactGraph_iff, isCompactGraph_iff]

/-- Replacing the length of an edge with `L' > 0` preserves `HasPosInfEdgeLen`. -/
theorem hasPosInfEdgeLen_shortenLeafEdge (hG : G.HasPosInfEdgeLen) :
    (shortenLeafEdge G e₀ L' hL').HasPosInfEdgeLen := by
  obtain ⟨ℓ₀, hℓ₀_pos, hℓ₀⟩ := G.hasPosInfEdgeLen_iff.mp hG
  refine (shortenLeafEdge G e₀ L' hL').hasPosInfEdgeLen_iff.mpr
    ⟨min ℓ₀ L', lt_min hℓ₀_pos hL', fun e ↦ ?_⟩
  by_cases he : e = e₀
  · subst he; rw [shortenLeafEdge_edgeLen_self]; exact min_le_right _ _
  · rw [shortenLeafEdge_edgeLen_of_ne G e₀ L' hL' he]; exact (min_le_left _ _).trans (hℓ₀ e)

/-- Replacing the length of an edge preserves `IsLeaf` at every vertex. -/
@[simp, grind =] theorem isLeaf_shortenLeafEdge_iff (u : V) :
    (shortenLeafEdge G e₀ L' hL').IsLeaf u ↔ G.IsLeaf u := by
  let eH : (shortenLeafEdge G e₀ L' hL').IncidHalfEdge u ≃ G.IncidHalfEdge u :=
    ⟨fun | .outEdge e h => .outEdge e h | .inEdge e h => .inEdge e h | .ray r h => .ray r h,
     fun | .outEdge e h => .outEdge e h | .inEdge e h => .inEdge e h | .ray r h => .ray r h,
     fun x ↦ by cases x <;> rfl, fun x ↦ by cases x <;> rfl⟩
  rw [isLeaf_iff, isLeaf_iff, enatVertexDegree_def, enatVertexDegree_def, ENat.card_congr eH]

/-- `Fact` instance witnessing walk-preconnectedness of `shortenLeafEdge G e₀ L' hL'`. -/
scoped instance instFactIsPreconnectedShortenLeafEdge [Fact G.IsPreconnected] :
    Fact (shortenLeafEdge G e₀ L' hL').IsPreconnected :=
  ⟨(isPreconnected_shortenLeafEdge_iff G e₀ L' hL').mpr Fact.out⟩

/-- `Fact` instance witnessing connectedness of `shortenLeafEdge G e₀ L' hL'`. -/
scoped instance instFactIsConnectedShortenLeafEdge [Fact G.IsConnected] :
    Fact (shortenLeafEdge G e₀ L' hL').IsConnected :=
  ⟨(isConnected_shortenLeafEdge_iff G e₀ L' hL').mpr Fact.out⟩

/-- `Fact` instance witnessing combinatorial compactness of `shortenLeafEdge G e₀ L' hL'`. -/
scoped instance instFactIsCompactGraphShortenLeafEdge [Fact G.IsCompactGraph] :
    Fact (shortenLeafEdge G e₀ L' hL').IsCompactGraph :=
  ⟨(isCompactGraph_shortenLeafEdge_iff G e₀ L' hL').mpr Fact.out⟩

/-- `Fact` instance witnessing positive infimal edge length of
`shortenLeafEdge G e₀ L' hL'`. -/
scoped instance instFactHasPosInfEdgeLenShortenLeafEdge [Fact G.HasPosInfEdgeLen] :
    Fact (shortenLeafEdge G e₀ L' hL').HasPosInfEdgeLen :=
  ⟨hasPosInfEdgeLen_shortenLeafEdge G e₀ L' hL' Fact.out⟩

end ShortenLeafEdgeBasic

section ShortenLeafRetract

private lemma leaf_not_selfLoop_e₀ {G : MetricGraph V BEdge Ray} {v : V} (hv : G.IsLeaf v)
    {e₀ : BEdge} (hinc : G.src e₀ = v ∨ G.tgt e₀ = v) : G.src e₀ ≠ G.tgt e₀ := fun hloop ↦
  hv.not_selfLoop e₀ (hinc.elim id fun ht ↦ hloop.trans ht)
    (hinc.elim (fun hs ↦ hloop.symm.trans hs) id)

private lemma leaf_incident_ne_bEdge {G : MetricGraph V BEdge Ray} {v : V} (hv : G.IsLeaf v)
    {e₀ : BEdge} (hinc : G.src e₀ = v ∨ G.tgt e₀ = v) {e : BEdge} (hne : e ≠ e₀) :
    G.src e ≠ v ∧ G.tgt e ≠ v := by
  obtain ⟨_, hsub⟩ := isLeaf_iff_nonempty_subsingleton_incidHalfEdge.mp hv
  refine ⟨fun hs ↦ hne ?_, fun ht ↦ hne ?_⟩
  · rcases hinc with hs₀ | ht₀
    · cases hsub.elim (.outEdge e hs) (.outEdge e₀ hs₀); rfl
    · cases hsub.elim (.outEdge e hs) (.inEdge e₀ ht₀)
  · rcases hinc with hs₀ | ht₀
    · cases hsub.elim (.inEdge e ht) (.outEdge e₀ hs₀)
    · cases hsub.elim (.inEdge e ht) (.inEdge e₀ ht₀); rfl

private lemma leaf_rayOrigin_ne {G : MetricGraph V BEdge Ray} {v : V} (hv : G.IsLeaf v)
    {e₀ : BEdge} (hinc : G.src e₀ = v ∨ G.tgt e₀ = v) (r : Ray) : G.rayOrigin r ≠ v := by
  obtain ⟨_, hsub⟩ := isLeaf_iff_nonempty_subsingleton_incidHalfEdge.mp hv
  intro hr
  rcases hinc with hs₀ | ht₀
  · cases hsub.elim (.ray r hr) (.outEdge e₀ hs₀)
  · cases hsub.elim (.ray r hr) (.inEdge e₀ ht₀)

/-- Canonical $1$-Lipschitz inclusion `(shortenLeafEdge G e₀ L' hL').Point → G.Point` associated
with shortening an edge `e₀` incident to leaf `v`, anchoring at the non-leaf endpoint of `e₀` in
either orientation (`G.tgt e₀ = v` or `G.src e₀ = v`). -/
noncomputable def shortenLeafEdgeIncl (G : MetricGraph V BEdge Ray) (v : V) (e₀ : BEdge)
    (L' : ℝ) (hL' : 0 < L') : (shortenLeafEdge G e₀ L' hL').Point → G.Point
  | .vertex w => by
    classical
    exact if w = v then
      if G.tgt e₀ = v then G.edgeMap e₀ L' else G.edgeMap e₀ (G.edgeLen e₀ - L')
    else .vertex w
  | .edge e s => by
    classical
    exact if he : e = e₀ then
      if G.tgt e₀ = v then G.edgeMap e₀ s.1 else G.edgeMap e₀ (G.edgeLen e₀ - L' + s.1)
    else .edge e ⟨s.1, s.2.1, s.2.2.trans_eq (shortenLeafEdge_edgeLen_of_ne G e₀ L' hL' he)⟩
  | .ray r s => .ray r s

lemma shortenLeafEdgeIncl_def [DecidableEq V] [DecidableEq BEdge] (G : MetricGraph V BEdge Ray)
    (v : V) (e₀ : BEdge) (L' : ℝ) (hL' : 0 < L') (x : (shortenLeafEdge G e₀ L' hL').Point) :
    shortenLeafEdgeIncl G v e₀ L' hL' x =
      match x with
      | .vertex w =>
        if w = v then
          if G.tgt e₀ = v then G.edgeMap e₀ L' else G.edgeMap e₀ (G.edgeLen e₀ - L')
        else .vertex w
      | .edge e s =>
        if he : e = e₀ then
          if G.tgt e₀ = v then G.edgeMap e₀ s.1 else G.edgeMap e₀ (G.edgeLen e₀ - L' + s.1)
        else .edge e ⟨s.1, s.2.1, s.2.2.trans_eq (shortenLeafEdge_edgeLen_of_ne G e₀ L' hL' he)⟩
      | .ray r s => .ray r s := by
  cases x with
  | vertex _ | edge _ _ => dsimp only [shortenLeafEdgeIncl]; split_ifs <;> rfl
  | ray _ _ => rfl

/-- Canonical $1$-Lipschitz retraction `G.Point → (shortenLeafEdge G e₀ L' hL').Point` clamping the
leaf-end excess `[L', G.edgeLen e₀]` (when `G.tgt e₀ = v`) or `[0, G.edgeLen e₀ - L']` (when
`G.src e₀ = v`) onto `.vertex v`. -/
noncomputable def shortenLeafEdgeRetract (G : MetricGraph V BEdge Ray) (v : V) (e₀ : BEdge)
    (L' : ℝ) (hL' : 0 < L') : G.Point → (shortenLeafEdge G e₀ L' hL').Point
  | .vertex w => .vertex w
  | .edge e s => by
    classical
    exact if he : e = e₀ then
      if G.tgt e₀ = v then (shortenLeafEdge G e₀ L' hL').edgeMap e₀ (min s.1 L')
      else (shortenLeafEdge G e₀ L' hL').edgeMap e₀ (max 0 (s.1 - (G.edgeLen e₀ - L')))
    else .edge e ⟨s.1, s.2.1, s.2.2.trans_eq (shortenLeafEdge_edgeLen_of_ne G e₀ L' hL' he).symm⟩
  | .ray r s => .ray r s

lemma shortenLeafEdgeRetract_def [DecidableEq V] [DecidableEq BEdge] (G : MetricGraph V BEdge Ray)
    (v : V) (e₀ : BEdge) (L' : ℝ) (hL' : 0 < L') (x : G.Point) :
    shortenLeafEdgeRetract G v e₀ L' hL' x =
      match x with
      | .vertex w => .vertex w
      | .edge e s =>
        if he : e = e₀ then
          if G.tgt e₀ = v then (shortenLeafEdge G e₀ L' hL').edgeMap e₀ (min s.1 L')
          else (shortenLeafEdge G e₀ L' hL').edgeMap e₀ (max 0 (s.1 - (G.edgeLen e₀ - L')))
        else .edge e ⟨s.1, s.2.1,
          s.2.2.trans_eq (shortenLeafEdge_edgeLen_of_ne G e₀ L' hL' he).symm⟩
      | .ray r s => .ray r s := by
  cases x with
  | vertex _ | ray _ _ => rfl
  | edge _ _ => dsimp only [shortenLeafEdgeRetract]; split_ifs <;> rfl

private lemma shortenLeafEdgeIncl_edgeMap_self_of_tgt (G : MetricGraph V BEdge Ray) {v : V}
    (hv : G.IsLeaf v) {e₀ : BEdge} (htgt : G.tgt e₀ = v) {L' : ℝ} (hL' : 0 < L')
    {s : ℝ} (hs : s ∈ Set.Icc 0 L') :
    shortenLeafEdgeIncl G v e₀ L' hL' ((shortenLeafEdge G e₀ L' hL').edgeMap e₀ s) =
      G.edgeMap e₀ s := by
  classical
  let G' := shortenLeafEdge G e₀ L' hL'
  have hsrc_ne : G.src e₀ ≠ v := fun hs₀ ↦
    leaf_not_selfLoop_e₀ hv (Or.inr htgt) (hs₀.trans htgt.symm)
  have hlen : G'.edgeLen e₀ = L' := shortenLeafEdge_edgeLen_self G e₀ L' hL'
  rcases eq_or_lt_of_le hs.1 with rfl | hs0
  · rw [G'.edgeMap_zero, shortenLeafEdge_src, shortenLeafEdgeIncl_def]; simp [hsrc_ne]
  · rcases eq_or_lt_of_le hs.2 with hseq | hsL
    · rw [hseq, G'.edgeMap_of_ge_edgeLen e₀ hlen.le, shortenLeafEdge_tgt, htgt,
        shortenLeafEdgeIncl_def]; simp [htgt]
    · rw [G'.edgeMap_of_mem_Ioo e₀ ⟨hs0, hsL.trans_eq hlen.symm⟩, shortenLeafEdgeIncl_def]
      simp [htgt]

private lemma shortenLeafEdgeIncl_edgeMap_self_of_src (G : MetricGraph V BEdge Ray) {v : V}
    (hv : G.IsLeaf v) {e₀ : BEdge} (hsrc : G.src e₀ = v) {L' : ℝ} (hL' : 0 < L')
    {s : ℝ} (hs : s ∈ Set.Icc 0 L') :
    shortenLeafEdgeIncl G v e₀ L' hL' ((shortenLeafEdge G e₀ L' hL').edgeMap e₀ s) =
      G.edgeMap e₀ (G.edgeLen e₀ - L' + s) := by
  classical
  let G' := shortenLeafEdge G e₀ L' hL'
  have htgt_ne : G.tgt e₀ ≠ v := hv.not_selfLoop e₀ hsrc
  have hlen : G'.edgeLen e₀ = L' := shortenLeafEdge_edgeLen_self G e₀ L' hL'
  rcases eq_or_lt_of_le hs.1 with rfl | hs0
  · rw [G'.edgeMap_zero, shortenLeafEdge_src, hsrc, shortenLeafEdgeIncl_def, add_zero]
    simp [htgt_ne]
  · rcases eq_or_lt_of_le hs.2 with hseq | hsL
    · rw [hseq, G'.edgeMap_of_ge_edgeLen e₀ hlen.le, shortenLeafEdge_tgt, shortenLeafEdgeIncl_def,
        show G.edgeLen e₀ - L' + L' = G.edgeLen e₀ by ring, G.edgeMap_edgeLen]
      simp [htgt_ne]
    · rw [G'.edgeMap_of_mem_Ioo e₀ ⟨hs0, hsL.trans_eq hlen.symm⟩, shortenLeafEdgeIncl_def]
      simp [htgt_ne]

private lemma shortenLeafEdgeIncl_edgeMap_of_ne (G : MetricGraph V BEdge Ray) {v : V}
    (hv : G.IsLeaf v) {e₀ : BEdge} (hinc : G.src e₀ = v ∨ G.tgt e₀ = v) {L' : ℝ} (hL' : 0 < L')
    {e : BEdge} (he : e ≠ e₀)
    {s : ℝ} (hs : s ∈ Set.Icc 0 ((shortenLeafEdge G e₀ L' hL').edgeLen e)) :
    shortenLeafEdgeIncl G v e₀ L' hL' ((shortenLeafEdge G e₀ L' hL').edgeMap e s) =
      G.edgeMap e s := by
  classical
  let G' := shortenLeafEdge G e₀ L' hL'
  have ⟨hs_ne, ht_ne⟩ := leaf_incident_ne_bEdge hv hinc he
  have hlen : G'.edgeLen e = G.edgeLen e := shortenLeafEdge_edgeLen_of_ne G e₀ L' hL' he
  rcases eq_or_lt_of_le hs.1 with rfl | hs0
  · rw [G'.edgeMap_zero, shortenLeafEdge_src, shortenLeafEdgeIncl_def]; simp [hs_ne]
  · rcases eq_or_lt_of_le hs.2 with hseq | hsL
    · rw [hseq, G'.edgeMap_edgeLen, shortenLeafEdge_tgt, shortenLeafEdgeIncl_def, hlen,
        G.edgeMap_edgeLen]; simp [ht_ne]
    · rw [G'.edgeMap_of_mem_Ioo e ⟨hs0, hsL⟩, shortenLeafEdgeIncl_def,
        G.edgeMap_of_mem_Ioo e ⟨hs0, hsL.trans_eq hlen⟩]; simp [he]

private lemma shortenLeafEdgeIncl_rayMap (G : MetricGraph V BEdge Ray) {v : V}
    (hv : G.IsLeaf v) {e₀ : BEdge} (hinc : G.src e₀ = v ∨ G.tgt e₀ = v) {L' : ℝ} (hL' : 0 < L')
    (r : Ray) {s : ℝ} (hs : 0 ≤ s) :
    shortenLeafEdgeIncl G v e₀ L' hL' ((shortenLeafEdge G e₀ L' hL').rayMap r s) =
      G.rayMap r s := by
  classical
  let G' := shortenLeafEdge G e₀ L' hL'
  rcases eq_or_lt_of_le hs with rfl | hs0
  · rw [G'.rayMap_zero, shortenLeafEdge_rayOrigin, shortenLeafEdgeIncl_def]
    simp [leaf_rayOrigin_ne hv hinc r]
  · rw [G'.rayMap_of_pos r hs0, G.rayMap_of_pos r hs0, shortenLeafEdgeIncl_def]

private lemma shortenLeafEdgeRetract_edgeMap_self_of_tgt (G : MetricGraph V BEdge Ray) {v : V}
    {e₀ : BEdge} (htgt : G.tgt e₀ = v) {L' : ℝ} (hL' : 0 < L') (hL'_le : L' ≤ G.edgeLen e₀)
    {s : ℝ} (hs : s ∈ Set.Icc 0 (G.edgeLen e₀)) :
    shortenLeafEdgeRetract G v e₀ L' hL' (G.edgeMap e₀ s) =
      (shortenLeafEdge G e₀ L' hL').edgeMap e₀ (min s L') := by
  classical
  let G' := shortenLeafEdge G e₀ L' hL'
  have hlen : G'.edgeLen e₀ = L' := shortenLeafEdge_edgeLen_self G e₀ L' hL'
  rcases eq_or_lt_of_le hs.1 with rfl | hs0
  · rw [G.edgeMap_zero, min_eq_left hL'.le, G'.edgeMap_zero, shortenLeafEdge_src]; rfl
  · rcases eq_or_lt_of_le hs.2 with rfl | hsL
    · rw [G.edgeMap_edgeLen, min_eq_right hL'_le, G'.edgeMap_of_ge_edgeLen e₀ hlen.le,
        shortenLeafEdge_tgt]; rfl
    · rw [G.edgeMap_of_mem_Ioo e₀ ⟨hs0, hsL⟩, shortenLeafEdgeRetract_def]; simp [htgt]

private lemma shortenLeafEdgeRetract_edgeMap_self_of_src (G : MetricGraph V BEdge Ray) {v : V}
    (hv : G.IsLeaf v) {e₀ : BEdge} (hsrc : G.src e₀ = v) {L' : ℝ} (hL' : 0 < L')
    (hL'_le : L' ≤ G.edgeLen e₀) {s : ℝ} (hs : s ∈ Set.Icc 0 (G.edgeLen e₀)) :
    shortenLeafEdgeRetract G v e₀ L' hL' (G.edgeMap e₀ s) =
      (shortenLeafEdge G e₀ L' hL').edgeMap e₀ (max 0 (s - (G.edgeLen e₀ - L'))) := by
  classical
  let G' := shortenLeafEdge G e₀ L' hL'
  have hlen : G'.edgeLen e₀ = L' := shortenLeafEdge_edgeLen_self G e₀ L' hL'
  rcases eq_or_lt_of_le hs.1 with rfl | hs0
  · rw [G.edgeMap_zero, max_eq_left (by linarith), G'.edgeMap_zero, shortenLeafEdge_src]; rfl
  · rcases eq_or_lt_of_le hs.2 with rfl | hsL
    · rw [G.edgeMap_edgeLen, show G.edgeLen e₀ - (G.edgeLen e₀ - L') = L' by ring,
        max_eq_right hL'.le, G'.edgeMap_of_ge_edgeLen e₀ hlen.le, shortenLeafEdge_tgt]; rfl
    · rw [G.edgeMap_of_mem_Ioo e₀ ⟨hs0, hsL⟩, shortenLeafEdgeRetract_def]
      simp [hv.not_selfLoop e₀ hsrc]

private lemma shortenLeafEdgeRetract_edgeMap_of_ne (G : MetricGraph V BEdge Ray) (v : V)
    {e₀ : BEdge} {L' : ℝ} (hL' : 0 < L') {e : BEdge} (he : e ≠ e₀)
    {s : ℝ} (hs : s ∈ Set.Icc 0 (G.edgeLen e)) :
    shortenLeafEdgeRetract G v e₀ L' hL' (G.edgeMap e s) =
      (shortenLeafEdge G e₀ L' hL').edgeMap e s := by
  classical
  let G' := shortenLeafEdge G e₀ L' hL'
  have hlen : G'.edgeLen e = G.edgeLen e := shortenLeafEdge_edgeLen_of_ne G e₀ L' hL' he
  rcases eq_or_lt_of_le hs.1 with rfl | hs0
  · rw [G.edgeMap_zero, shortenLeafEdgeRetract_def, G'.edgeMap_zero, shortenLeafEdge_src]
  · rcases eq_or_lt_of_le hs.2 with rfl | hsL
    · rw [G.edgeMap_edgeLen, shortenLeafEdgeRetract_def, ← hlen, G'.edgeMap_edgeLen,
        shortenLeafEdge_tgt]
    · rw [G.edgeMap_of_mem_Ioo e ⟨hs0, hsL⟩, shortenLeafEdgeRetract_def,
        G'.edgeMap_of_mem_Ioo e ⟨hs0, hsL.trans_eq hlen.symm⟩]; simp [he]

private lemma shortenLeafEdgeRetract_rayMap (G : MetricGraph V BEdge Ray) (v : V) (e₀ : BEdge)
    {L' : ℝ} (hL' : 0 < L') (r : Ray) {s : ℝ} (hs : 0 ≤ s) :
    shortenLeafEdgeRetract G v e₀ L' hL' (G.rayMap r s) =
      (shortenLeafEdge G e₀ L' hL').rayMap r s := by
  classical
  let G' := shortenLeafEdge G e₀ L' hL'
  rcases eq_or_lt_of_le hs with rfl | hs0
  · rw [G.rayMap_zero, shortenLeafEdgeRetract_def, G'.rayMap_zero, shortenLeafEdge_rayOrigin]
  · rw [G.rayMap_of_pos r hs0, shortenLeafEdgeRetract_def, G'.rayMap_of_pos r hs0]

/-- `shortenLeafEdgeRetract` is a left inverse to `shortenLeafEdgeIncl` on the shortened graph
`(shortenLeafEdge G e₀ L' hL').Point`. -/
@[simp, grind =] theorem shortenLeafEdgeRetract_shortenLeafEdgeIncl
    (G : MetricGraph V BEdge Ray) {v : V} (hv : G.IsLeaf v) {e₀ : BEdge}
    (hinc : G.src e₀ = v ∨ G.tgt e₀ = v) {L' : ℝ} (hL' : 0 < L') (hL'_le : L' ≤ G.edgeLen e₀)
    (y : (shortenLeafEdge G e₀ L' hL').Point) :
    shortenLeafEdgeRetract G v e₀ L' hL' (shortenLeafEdgeIncl G v e₀ L' hL' y) = y := by
  classical
  let G' := shortenLeafEdge G e₀ L' hL'
  have hlen : G'.edgeLen e₀ = L' := shortenLeafEdge_edgeLen_self G e₀ L' hL'
  cases y with
  | vertex w =>
    by_cases hw : w = v
    · subst hw
      rcases hinc with hsrc | htgt
      · rw [shortenLeafEdgeIncl_def]; simp only [↓reduceIte, hv.not_selfLoop e₀ hsrc]
        rw [shortenLeafEdgeRetract_edgeMap_self_of_src G hv hsrc hL' hL'_le
          ⟨by linarith, by linarith⟩]
        simp [hsrc]
      · rw [shortenLeafEdgeIncl_def]; simp only [↓reduceIte, htgt]
        rw [shortenLeafEdgeRetract_edgeMap_self_of_tgt G htgt hL' hL'_le ⟨hL'.le, hL'_le⟩, min_self,
          G'.edgeMap_of_ge_edgeLen e₀ hlen.le, shortenLeafEdge_tgt, htgt]
    · rw [shortenLeafEdgeIncl_def]; simp [hw, shortenLeafEdgeRetract_def]
  | edge e s =>
    by_cases he : e = e₀
    · subst he
      have hs_Icc : s.1 ∈ Set.Icc 0 L' := ⟨s.2.1.le, (s.2.2.trans_eq hlen).le⟩
      rw [← G'.edgeMap_coe_Ioo e s]
      rcases hinc with hsrc | htgt
      · rw [shortenLeafEdgeIncl_edgeMap_self_of_src G hv hsrc hL' hs_Icc,
          shortenLeafEdgeRetract_edgeMap_self_of_src G hv hsrc hL' hL'_le
            ⟨by linarith [hs_Icc.1], by linarith [hs_Icc.2]⟩,
          show G.edgeLen e - L' + s.1 - (G.edgeLen e - L') = s.1 by ring, max_eq_right hs_Icc.1]
      · rw [shortenLeafEdgeIncl_edgeMap_self_of_tgt G hv htgt hL' hs_Icc,
          shortenLeafEdgeRetract_edgeMap_self_of_tgt G htgt hL' hL'_le
            ⟨hs_Icc.1, hs_Icc.2.trans hL'_le⟩, min_eq_left hs_Icc.2]
    · rw [shortenLeafEdgeIncl_def]; simp only [he, ↓reduceDIte]
      rw [shortenLeafEdgeRetract_def]; simp [he]
  | ray r s => rfl

/-- The inclusion `shortenLeafEdgeIncl` from `(shortenLeafEdge G e₀ L' hL').Point` into `G.Point`
is $1$-Lipschitz (`dist (ι x) (ι y) ≤ dist x y`). -/
theorem dist_shortenLeafEdgeIncl_le (G : MetricGraph V BEdge Ray) [Fact G.IsPreconnected]
    {v : V} (hv : G.IsLeaf v) {e₀ : BEdge} (hinc : G.src e₀ = v ∨ G.tgt e₀ = v)
    {L' : ℝ} (hL' : 0 < L') (x y : (shortenLeafEdge G e₀ L' hL').Point) :
    dist (shortenLeafEdgeIncl G v e₀ L' hL' x)
      (shortenLeafEdgeIncl G v e₀ L' hL' y) ≤ dist x y := by
  refine dist_map_le_of_edge_ray (shortenLeafEdgeIncl G v e₀ L' hL')
    (fun e s hs t ht ↦ ?_) (fun r s hs t ht ↦ ?_) x y
  · by_cases he : e = e₀
    · subst he
      have hs' : s ∈ Set.Icc 0 L' := ⟨hs.1, hs.2.trans_eq (shortenLeafEdge_edgeLen_self G e L' hL')⟩
      have ht' : t ∈ Set.Icc 0 L' := ⟨ht.1, ht.2.trans_eq (shortenLeafEdge_edgeLen_self G e L' hL')⟩
      rcases hinc with hsrc | htgt
      · rw [shortenLeafEdgeIncl_edgeMap_self_of_src G hv hsrc hL' hs',
          shortenLeafEdgeIncl_edgeMap_self_of_src G hv hsrc hL' ht']
        exact (G.dist_edgeMap_le e _ _).trans_eq
          (by rw [show (G.edgeLen e - L' + t) - (G.edgeLen e - L' + s) = t - s by ring])
      · rw [shortenLeafEdgeIncl_edgeMap_self_of_tgt G hv htgt hL' hs',
          shortenLeafEdgeIncl_edgeMap_self_of_tgt G hv htgt hL' ht']
        exact G.dist_edgeMap_le e s t
    · rw [shortenLeafEdgeIncl_edgeMap_of_ne G hv hinc hL' he hs,
        shortenLeafEdgeIncl_edgeMap_of_ne G hv hinc hL' he ht]
      exact G.dist_edgeMap_le e s t
  · rw [shortenLeafEdgeIncl_rayMap G hv hinc hL' r hs,
      shortenLeafEdgeIncl_rayMap G hv hinc hL' r ht]
    exact G.dist_rayMap_le r s t

/-- The clamped retraction `shortenLeafEdgeRetract` from `G.Point` onto
`(shortenLeafEdge G e₀ L' hL').Point` is $1$-Lipschitz (`dist (π x) (π y) ≤ dist x y`). -/
theorem dist_shortenLeafEdgeRetract_le (G : MetricGraph V BEdge Ray) [Fact G.IsPreconnected]
    {v : V} (hv : G.IsLeaf v) {e₀ : BEdge} (hinc : G.src e₀ = v ∨ G.tgt e₀ = v)
    {L' : ℝ} (hL' : 0 < L') (hL'_le : L' ≤ G.edgeLen e₀) (x y : G.Point) :
    dist (shortenLeafEdgeRetract G v e₀ L' hL' x)
      (shortenLeafEdgeRetract G v e₀ L' hL' y) ≤ dist x y := by
  refine dist_map_le_of_edge_ray (shortenLeafEdgeRetract G v e₀ L' hL')
    (fun e s hs t ht ↦ ?_) (fun r s hs t ht ↦ ?_) x y
  · by_cases he : e = e₀
    · subst he
      rcases hinc with hsrc | htgt
      · rw [shortenLeafEdgeRetract_edgeMap_self_of_src G hv hsrc hL' hL'_le hs,
          shortenLeafEdgeRetract_edgeMap_self_of_src G hv hsrc hL' hL'_le ht]
        exact ((shortenLeafEdge G e L' hL').dist_edgeMap_le e _ _).trans
          ((abs_max_sub_max_le_max 0 _ 0 _).trans_eq (by
            rw [sub_self, abs_zero, max_eq_right (abs_nonneg _),
              show (t - (G.edgeLen e - L')) - (s - (G.edgeLen e - L')) = t - s by ring]))
      · rw [shortenLeafEdgeRetract_edgeMap_self_of_tgt G htgt hL' hL'_le hs,
          shortenLeafEdgeRetract_edgeMap_self_of_tgt G htgt hL' hL'_le ht]
        exact ((shortenLeafEdge G e L' hL').dist_edgeMap_le e _ _).trans
          ((abs_min_sub_min_le_max t L' s L').trans_eq
            (by rw [sub_self, abs_zero, max_eq_left (abs_nonneg _)]))
    · rw [shortenLeafEdgeRetract_edgeMap_of_ne G v hL' he hs,
        shortenLeafEdgeRetract_edgeMap_of_ne G v hL' he ht]
      exact (shortenLeafEdge G e₀ L' hL').dist_edgeMap_le e s t
  · rw [shortenLeafEdgeRetract_rayMap G v e₀ hL' r hs,
      shortenLeafEdgeRetract_rayMap G v e₀ hL' r ht]
    exact (shortenLeafEdge G e₀ L' hL').dist_rayMap_le r s t

/-- Shortening a bounded edge `e₀` incident to a leaf `v` preserves winning time horizons `T` at
any cop speed `s`. -/
theorem isWinningTime_shortenLeafEdge_of_le (G : MetricGraph V BEdge Ray) [Fact G.IsPreconnected]
    {v : V} (hv : G.IsLeaf v) {e₀ : BEdge} (hinc : G.src e₀ = v ∨ G.tgt e₀ = v)
    {L' : ℝ} (hL' : 0 < L') (hL'_le : L' ≤ G.edgeLen e₀) {s T : ℝ}
    (hT : IsWinningTime G s T) : IsWinningTime (shortenLeafEdge G e₀ L' hL') s T :=
  hT.of_lipschitz_retract
    (dist_shortenLeafEdgeIncl_le G hv hinc hL')
    (dist_shortenLeafEdgeRetract_le G hv hinc hL' hL'_le)
    (shortenLeafEdgeRetract_shortenLeafEdgeIncl G hv hinc hL' hL'_le)

/-- Shortening a bounded edge `e₀` incident to a leaf `v` preserves winning speeds `s`. -/
theorem hasWinningSpeed_shortenLeafEdge_of_le (G : MetricGraph V BEdge Ray) [Fact G.IsPreconnected]
    {v : V} (hv : G.IsLeaf v) {e₀ : BEdge} (hinc : G.src e₀ = v ∨ G.tgt e₀ = v)
    {L' : ℝ} (hL' : 0 < L') (hL'_le : L' ≤ G.edgeLen e₀) {s : ℝ}
    (hs : HasWinningSpeed G s) : HasWinningSpeed (shortenLeafEdge G e₀ L' hL') s :=
  hs.of_lipschitz_retract
    (dist_shortenLeafEdgeIncl_le G hv hinc hL')
    (dist_shortenLeafEdgeRetract_le G hv hinc hL' hL'_le)
    (shortenLeafEdgeRetract_shortenLeafEdgeIncl G hv hinc hL' hL'_le)

/-- Shortening a bounded edge `e₀` incident to a leaf vertex `v` from length `G.edgeLen e₀` to
`L' ∈ (0, G.edgeLen e₀]` cannot increase the critical cop speed:
`s*(shortenLeafEdge G e₀ L' hL') ≤ s*(G)`. -/
theorem criticalSpeed_shortenLeafEdge_le (G : MetricGraph V BEdge Ray) [Fact G.IsPreconnected]
    {v : V} (hv : G.IsLeaf v) {e₀ : BEdge} (hinc : G.src e₀ = v ∨ G.tgt e₀ = v)
    {L' : ℝ} (hL' : 0 < L') (hL'_le : L' ≤ G.edgeLen e₀) :
    criticalSpeed (shortenLeafEdge G e₀ L' hL') ≤ criticalSpeed G :=
  criticalSpeed_le_of_lipschitz_retract
    (dist_shortenLeafEdgeIncl_le G hv hinc hL')
    (dist_shortenLeafEdgeRetract_le G hv hinc hL' hL'_le)
    (shortenLeafEdgeRetract_shortenLeafEdgeIncl G hv hinc hL' hL'_le)

end ShortenLeafRetract

/-- Attaching a pendant leaf segment of length `L₁` at `v₀` yields critical speed at most that of
attaching a pendant leaf segment of length `L₂ ≥ L₁` at `v₀`. -/
theorem criticalSpeed_attachLeafSegment_mono {V BEdge : Type*} (G : MetricGraph V BEdge Empty)
    [Fact G.IsPreconnected] (v₀ : V) {L₁ L₂ : ℝ} (hL₁ : 0 < L₁) (hL₂ : 0 < L₂)
    (hL : L₁ ≤ L₂) :
    criticalSpeed (G.attachLeafSegment v₀ L₁ hL₁) ≤
      criticalSpeed (G.attachLeafSegment v₀ L₂ hL₂) := by
  let G₂ := G.attachLeafSegment v₀ L₂ hL₂
  let vLeaf : WedgeVertex V Bool false := .inr ⟨true, by decide⟩
  have htgt : G₂.tgt (.inr ()) = vLeaf := by
    change (G.pointedWedgeRayless (segmentGraph L₂ hL₂) v₀ false).tgt (.inr ()) = vLeaf
    rw [pointedWedgeRayless_tgt_inr, segmentGraph_tgt, wedgeVertexInr_of_ne v₀ (by decide)]
  have hvLeaf : G₂.IsLeaf vLeaf := by
    rw [isLeaf_iff_nonempty_subsingleton_incidHalfEdge]
    refine ⟨⟨.inEdge (.inr ()) htgt⟩, ⟨fun a b ↦ ?_⟩⟩
    have honly : ∀ x : G₂.IncidHalfEdge vLeaf, x = .inEdge (.inr ()) htgt := fun x ↦ by
      cases x with
      | outEdge e hs =>
        rcases e with e₁ | ⟨⟩
        · change (G.pointedWedgeRayless (segmentGraph L₂ hL₂) v₀ false).src (.inl e₁) = vLeaf at hs
          exact absurd hs (by rw [pointedWedgeRayless_src_inl]; simp [vLeaf])
        · change (G.pointedWedgeRayless (segmentGraph L₂ hL₂) v₀ false).src (.inr ()) = vLeaf at hs
          exact absurd hs (by rw [pointedWedgeRayless_src_inr, segmentGraph_src,
            wedgeVertexInr_self]; simp [vLeaf])
      | inEdge e ht =>
        rcases e with e₁ | ⟨⟩
        · change (G.pointedWedgeRayless (segmentGraph L₂ hL₂) v₀ false).tgt (.inl e₁) = vLeaf at ht
          exact absurd ht (by rw [pointedWedgeRayless_tgt_inl]; simp [vLeaf])
        · rfl
      | ray r _ => exact r.elim
    exact (honly a).trans (honly b).symm
  have heq : shortenLeafEdge G₂ (.inr ()) L₁ hL₁ = G.attachLeafSegment v₀ L₁ hL₁ := by
    rw [ext_iff_edgeLen]
    refine ⟨rfl, rfl, funext fun e ↦ ?_, funext fun r ↦ r.elim⟩
    rcases e with e₁ | ⟨⟩
    · rw [shortenLeafEdge_edgeLen_of_ne G₂ (.inr ()) L₁ hL₁ (by simp)]; rfl
    · rw [shortenLeafEdge_edgeLen_self]; rfl
  have hcs_eq : ∀ {H₁ H₂ : MetricGraph (WedgeVertex V Bool false) (BEdge ⊕ PUnit.{1}) Empty}
      [Fact H₁.IsPreconnected] [Fact H₂.IsPreconnected],
      H₁ = H₂ → criticalSpeed H₁ = criticalSpeed H₂ := by
    rintro H₁ H₂ _ _ rfl
    exact criticalSpeed_eq_of_isometryEquiv (CombIso.refl H₁).toIsometryEquiv
  rw [← hcs_eq heq]
  exact criticalSpeed_shortenLeafEdge_le G₂ hvLeaf (Or.inr htgt) hL₁ hL

end ShortenLeafEdge

/-! ### 2. Uniform Edge-Length Scaling Invariance -/

section ScaleEdges
variable {V BEdge Ray : Type*}

/-- Metric multigraph obtained from `G` by multiplying every bounded-edge length by `c > 0`,
keeping `src`, `tgt`, and `rayOrigin` unchanged. -/
noncomputable def scaleEdges (G : MetricGraph V BEdge Ray) (c : ℝ) (hc : 0 < c) :
    MetricGraph V BEdge Ray :=
  ofEdgeLen G.src G.tgt (fun e ↦ c * G.edgeLen e) (fun e ↦ mul_pos hc (G.edgeLen_pos e)) G.rayOrigin

lemma scaleEdges_def (G : MetricGraph V BEdge Ray) (c : ℝ) (hc : 0 < c) :
    scaleEdges G c hc =
      ofEdgeLen G.src G.tgt (fun e ↦ c * G.edgeLen e) (fun e ↦ mul_pos hc (G.edgeLen_pos e))
        G.rayOrigin := rfl

section ScaleEdgesAPI
variable (G : MetricGraph V BEdge Ray) (c : ℝ) (hc : 0 < c)

@[simp, grind =] lemma scaleEdges_src : (scaleEdges G c hc).src = G.src := rfl
@[simp, grind =] lemma scaleEdges_tgt : (scaleEdges G c hc).tgt = G.tgt := rfl
@[simp, grind =] lemma scaleEdges_rayOrigin : (scaleEdges G c hc).rayOrigin = G.rayOrigin := rfl
@[simp, grind =] lemma scaleEdges_edgeLen (e : BEdge) :
    (scaleEdges G c hc).edgeLen e = c * G.edgeLen e := rfl

/-- Uniform edge-length scaling preserves walk-preconnectedness. -/
@[simp, grind =] theorem isPreconnected_scaleEdges_iff :
    (scaleEdges G c hc).IsPreconnected ↔ G.IsPreconnected :=
  ⟨fun h u w ↦ let ⟨p⟩ := h u w; ⟨walkSameSkeleton (scaleEdges G c hc) G rfl rfl p⟩,
   fun h u w ↦ let ⟨p⟩ := h u w; ⟨walkSameSkeleton G (scaleEdges G c hc) rfl rfl p⟩⟩

/-- Uniform edge-length scaling preserves connectedness. -/
@[simp, grind =] theorem isConnected_scaleEdges_iff :
    (scaleEdges G c hc).IsConnected ↔ G.IsConnected := by
  rw [isConnected_iff, isConnected_iff, isPreconnected_scaleEdges_iff]

/-- Uniform edge-length scaling preserves combinatorial compactness. -/
@[simp, grind =] theorem isCompactGraph_scaleEdges_iff :
    (scaleEdges G c hc).IsCompactGraph ↔ G.IsCompactGraph := by
  rw [isCompactGraph_iff, isCompactGraph_iff]

/-- Uniform edge-length scaling preserves `HasPosInfEdgeLen`. -/
@[simp, grind =] theorem hasPosInfEdgeLen_scaleEdges_iff :
    (scaleEdges G c hc).HasPosInfEdgeLen ↔ G.HasPosInfEdgeLen := by
  rw [hasPosInfEdgeLen_iff, hasPosInfEdgeLen_iff]
  refine ⟨fun ⟨ℓ₀, hℓ₀_pos, hℓ₀⟩ ↦ ⟨c⁻¹ * ℓ₀, mul_pos (inv_pos.mpr hc) hℓ₀_pos, fun e ↦ ?_⟩,
    fun ⟨ℓ₀, hℓ₀_pos, hℓ₀⟩ ↦ ⟨c * ℓ₀, mul_pos hc hℓ₀_pos, fun e ↦
      mul_le_mul_of_nonneg_left (hℓ₀ e) hc.le⟩⟩
  have h := mul_le_mul_of_nonneg_left (hℓ₀ e) (inv_nonneg.mpr hc.le)
  rwa [scaleEdges_edgeLen, inv_mul_cancel_left₀ hc.ne'] at h

/-- `Fact` instance witnessing walk-preconnectedness of `scaleEdges G c hc`. -/
scoped instance instFactIsPreconnectedScaleEdges [Fact G.IsPreconnected] :
    Fact (scaleEdges G c hc).IsPreconnected :=
  ⟨(isPreconnected_scaleEdges_iff G c hc).mpr Fact.out⟩

/-- `Fact` instance witnessing connectedness of `scaleEdges G c hc`. -/
scoped instance instFactIsConnectedScaleEdges [Fact G.IsConnected] :
    Fact (scaleEdges G c hc).IsConnected :=
  ⟨(isConnected_scaleEdges_iff G c hc).mpr Fact.out⟩

/-- `Fact` instance witnessing combinatorial compactness of `scaleEdges G c hc`. -/
scoped instance instFactIsCompactGraphScaleEdges [Fact G.IsCompactGraph] :
    Fact (scaleEdges G c hc).IsCompactGraph :=
  ⟨(isCompactGraph_scaleEdges_iff G c hc).mpr Fact.out⟩

/-- `Fact` instance witnessing positive infimal edge length of `scaleEdges G c hc`. -/
scoped instance instFactHasPosInfEdgeLenScaleEdges [Fact G.HasPosInfEdgeLen] :
    Fact (scaleEdges G c hc).HasPosInfEdgeLen :=
  ⟨(hasPosInfEdgeLen_scaleEdges_iff G c hc).mpr Fact.out⟩

/-- Canonical point bijection `G.Point ≃ (scaleEdges G c hc).Point` multiplying bounded-edge and
ray coordinates by `c > 0`. -/
noncomputable def scaleEdgesEquiv : G.Point ≃ (scaleEdges G c hc).Point where
  toFun
    | .vertex v => .vertex v
    | .edge e ⟨t, ht⟩ => .edge e ⟨c * t, mul_pos hc ht.1, mul_lt_mul_of_pos_left ht.2 hc⟩
    | .ray r ⟨t, ht⟩ => .ray r ⟨c * t, mul_pos hc ht⟩
  invFun
    | .vertex v => .vertex v
    | .edge e ⟨t, ht⟩ =>
      .edge e ⟨c⁻¹ * t, mul_pos (inv_pos.mpr hc) ht.1,
        (mul_lt_mul_of_pos_left (ht.2 : t < c * G.edgeLen e) (inv_pos.mpr hc)).trans_eq
          (inv_mul_cancel_left₀ hc.ne' _)⟩
    | .ray r ⟨t, ht⟩ => .ray r ⟨c⁻¹ * t, mul_pos (inv_pos.mpr hc) ht⟩
  left_inv x := by
    cases x with
    | vertex _ => rfl
    | edge e t => exact congrArg (Point.edge e) (Subtype.ext (inv_mul_cancel_left₀ hc.ne' t.1))
    | ray r t => exact congrArg (Point.ray r) (Subtype.ext (inv_mul_cancel_left₀ hc.ne' t.1))
  right_inv y := by
    cases y with
    | vertex _ => rfl
    | edge e t => exact congrArg (Point.edge e) (Subtype.ext (mul_inv_cancel_left₀ hc.ne' t.1))
    | ray r t => exact congrArg (Point.ray r) (Subtype.ext (mul_inv_cancel_left₀ hc.ne' t.1))

lemma scaleEdgesEquiv_def (x : G.Point) :
    scaleEdgesEquiv G c hc x =
      match x with
      | .vertex v => .vertex v
      | .edge e ⟨t, ht⟩ => .edge e ⟨c * t, mul_pos hc ht.1, mul_lt_mul_of_pos_left ht.2 hc⟩
      | .ray r ⟨t, ht⟩ => .ray r ⟨c * t, mul_pos hc ht⟩ := by cases x <;> rfl

@[simp, grind =] lemma scaleEdgesEquiv_vertex (v : V) :
    scaleEdgesEquiv G c hc (.vertex v) = .vertex v := rfl
@[simp, grind =] lemma scaleEdgesEquiv_edge (e : BEdge) (t : Set.Ioo (0 : ℝ) (G.edgeLen e)) :
    scaleEdgesEquiv G c hc (.edge e t) =
      .edge e ⟨c * t.1, mul_pos hc t.2.1, mul_lt_mul_of_pos_left t.2.2 hc⟩ := rfl
@[simp, grind =] lemma scaleEdgesEquiv_ray (r : Ray) (t : Set.Ioi (0 : ℝ)) :
    scaleEdgesEquiv G c hc (.ray r t) = .ray r ⟨c * t.1, mul_pos hc t.2⟩ := rfl
@[simp, grind =] lemma scaleEdgesEquiv_symm_vertex (v : V) :
    (scaleEdgesEquiv G c hc).symm (.vertex v) = .vertex v := rfl

/-- `scaleEdgesEquiv` intertwines `G.edgeMap e t` with `(scaleEdges G c hc).edgeMap e (c * t)`. -/
@[simp, grind =] theorem scaleEdgesEquiv_edgeMap (e : BEdge) (t : ℝ) :
    scaleEdgesEquiv G c hc (G.edgeMap e t) = (scaleEdges G c hc).edgeMap e (c * t) := by
  by_cases ht0 : t ≤ 0
  · rw [G.edgeMap_of_le_zero e ht0,
      (scaleEdges G c hc).edgeMap_of_le_zero e (mul_nonpos_of_nonneg_of_nonpos hc.le ht0)]; rfl
  · by_cases htl : G.edgeLen e ≤ t
    · rw [G.edgeMap_of_ge_edgeLen e htl,
        (scaleEdges G c hc).edgeMap_of_ge_edgeLen e (mul_le_mul_of_nonneg_left htl hc.le)]; rfl
    · have ht : t ∈ Set.Ioo 0 (G.edgeLen e) := ⟨not_le.mp ht0, not_le.mp htl⟩
      rw [G.edgeMap_of_mem_Ioo e ht, (scaleEdges G c hc).edgeMap_of_mem_Ioo e
        ⟨mul_pos hc ht.1, mul_lt_mul_of_pos_left ht.2 hc⟩]; rfl

/-- `scaleEdgesEquiv` intertwines `G.rayMap r t` with `(scaleEdges G c hc).rayMap r (c * t)`. -/
@[simp, grind =] theorem scaleEdgesEquiv_rayMap (r : Ray) (t : ℝ) :
    scaleEdgesEquiv G c hc (G.rayMap r t) = (scaleEdges G c hc).rayMap r (c * t) := by
  by_cases ht0 : t ≤ 0
  · rw [G.rayMap_of_le_zero r ht0,
      (scaleEdges G c hc).rayMap_of_le_zero r (mul_nonpos_of_nonneg_of_nonpos hc.le ht0)]; rfl
  · have ht : 0 < t := not_le.mp ht0
    rw [G.rayMap_of_pos r ht, (scaleEdges G c hc).rayMap_of_pos r (mul_pos hc ht)]; rfl

private lemma scaleEdgesEquiv_symm_edgeMap (e : BEdge) (t : ℝ) :
    (scaleEdgesEquiv G c hc).symm ((scaleEdges G c hc).edgeMap e t) = G.edgeMap e (c⁻¹ * t) :=
  (scaleEdgesEquiv G c hc).injective (by
    rw [(scaleEdgesEquiv G c hc).apply_symm_apply, scaleEdgesEquiv_edgeMap,
      mul_inv_cancel_left₀ hc.ne'])

private lemma scaleEdgesEquiv_symm_rayMap (r : Ray) (t : ℝ) :
    (scaleEdgesEquiv G c hc).symm ((scaleEdges G c hc).rayMap r t) = G.rayMap r (c⁻¹ * t) :=
  (scaleEdgesEquiv G c hc).injective (by
    rw [(scaleEdgesEquiv G c hc).apply_symm_apply, scaleEdgesEquiv_rayMap,
      mul_inv_cancel_left₀ hc.ne'])

/-- Exact shortest-path distance scaling under `scaleEdgesEquiv`: multiplying all edge lengths by
`c > 0` multiplies all shortest-path distances by `c`. -/
@[simp, grind =] theorem dist_scaleEdgesEquiv [Fact G.IsPreconnected] (x y : G.Point) :
    dist (scaleEdgesEquiv G c hc x) (scaleEdgesEquiv G c hc y) = c * dist x y := by
  refine le_antisymm ?_ ?_
  · refine dist_map_le_mul_of_edge_ray (scaleEdgesEquiv G c hc) hc
      (fun e s _ t _ ↦ ?_) (fun r s _ t _ ↦ ?_) x y
    · rw [scaleEdgesEquiv_edgeMap, scaleEdgesEquiv_edgeMap]
      exact ((scaleEdges G c hc).dist_edgeMap_le e _ _).trans_eq
        (by rw [← mul_sub, abs_mul, abs_of_pos hc])
    · rw [scaleEdgesEquiv_rayMap, scaleEdgesEquiv_rayMap]
      exact ((scaleEdges G c hc).dist_rayMap_le r _ _).trans_eq
        (by rw [← mul_sub, abs_mul, abs_of_pos hc])
  · have hinv := dist_map_le_mul_of_edge_ray (scaleEdgesEquiv G c hc).symm (inv_pos.mpr hc)
      (fun e s _ t _ ↦ by
        rw [scaleEdgesEquiv_symm_edgeMap, scaleEdgesEquiv_symm_edgeMap]
        exact (G.dist_edgeMap_le e _ _).trans_eq
          (by rw [← mul_sub, abs_mul, abs_of_pos (inv_pos.mpr hc)]))
      (fun r s _ t _ ↦ by
        rw [scaleEdgesEquiv_symm_rayMap, scaleEdgesEquiv_symm_rayMap]
        exact (G.dist_rayMap_le r _ _).trans_eq
          (by rw [← mul_sub, abs_mul, abs_of_pos (inv_pos.mpr hc)]))
      (scaleEdgesEquiv G c hc x) (scaleEdgesEquiv G c hc y)
    rw [(scaleEdgesEquiv G c hc).symm_apply_apply, (scaleEdgesEquiv G c hc).symm_apply_apply]
      at hinv
    have hmul := mul_le_mul_of_nonneg_left hinv hc.le
    rwa [mul_inv_cancel_left₀ hc.ne'] at hmul

@[simp, grind =] theorem dist_scaleEdgesEquiv_symm [Fact G.IsPreconnected]
    (x y : (scaleEdges G c hc).Point) :
    dist ((scaleEdgesEquiv G c hc).symm x) ((scaleEdgesEquiv G c hc).symm y) = c⁻¹ * dist x y := by
  have h := dist_scaleEdgesEquiv G c hc ((scaleEdgesEquiv G c hc).symm x)
    ((scaleEdgesEquiv G c hc).symm y)
  rw [(scaleEdgesEquiv G c hc).apply_symm_apply, (scaleEdgesEquiv G c hc).apply_symm_apply] at h
  rw [h, inv_mul_cancel_left₀ hc.ne']

private lemma isWinningTime_scaleEdges_forward [Fact G.IsPreconnected] {s T : ℝ}
    (h : IsWinningTime G s T) : IsWinningTime (scaleEdges G c hc) s (c * T) := by
  let e := scaleEdgesEquiv G c hc
  obtain ⟨f, hf⟩ := h
  have hT : 0 ≤ T := hf.time_nonneg
  have hmem_inv : ∀ {u : ℝ}, u ∈ Set.Icc 0 (c * T) → c⁻¹ * u ∈ Set.Icc 0 T := fun hu ↦
    ⟨mul_nonneg (inv_nonneg.mpr hc.le) hu.1,
      (mul_le_mul_of_nonneg_left hu.2 (inv_nonneg.mpr hc.le)).trans_eq
        (inv_mul_cancel_left₀ hc.ne' T)⟩
  refine ⟨fun u ↦ e (f (c⁻¹ * u)),
    isCopStrategy_iff_dist.mpr ⟨hf.speed_nonneg, mul_nonneg hc.le hT, fun u₁ hu₁ u₂ hu₂ ↦ ?_⟩,
    fun g' hg' ↦ ?_⟩
  · rw [dist_scaleEdgesEquiv]
    exact (mul_le_mul_of_nonneg_left (hf.isCopStrategy.dist_le (hmem_inv hu₁) (hmem_inv hu₂))
      hc.le).trans_eq (by
        rw [← mul_sub, abs_mul, abs_of_pos (inv_pos.mpr hc), ← mul_assoc, mul_comm c s,
          mul_assoc s c, mul_inv_cancel_left₀ hc.ne'])
  · have hg : IsRobberStrategy G T (fun t ↦ e.symm (g' (c * t))) :=
      isRobberStrategy_iff_dist.mpr ⟨hT, fun t₁ ht₁ t₂ ht₂ ↦ by
        rw [dist_scaleEdgesEquiv_symm]
        exact (mul_le_mul_of_nonneg_left (hg'.dist_le
          ⟨mul_nonneg hc.le ht₁.1, mul_le_mul_of_nonneg_left ht₁.2 hc.le⟩
          ⟨mul_nonneg hc.le ht₂.1, mul_le_mul_of_nonneg_left ht₂.2 hc.le⟩)
          (inv_nonneg.mpr hc.le)).trans_eq
          (by rw [← mul_sub, abs_mul, abs_of_pos hc, inv_mul_cancel_left₀ hc.ne'])⟩
    obtain ⟨t, ht, hcap⟩ := hf.captures hg
    refine ⟨c * t, ⟨mul_nonneg hc.le ht.1, mul_le_mul_of_nonneg_left ht.2 hc.le⟩, ?_⟩
    dsimp only; rw [inv_mul_cancel_left₀ hc.ne', hcap, e.apply_symm_apply]

/-- Time horizon `c * T` is winning at speed `s` on `scaleEdges G c hc` if and only if `T` is
winning at speed `s` on `G`. -/
theorem isWinningTime_scaleEdges_iff [Fact G.IsPreconnected] {s T : ℝ} :
    IsWinningTime (scaleEdges G c hc) s (c * T) ↔ IsWinningTime G s T := by
  refine ⟨fun h' ↦ ?_, isWinningTime_scaleEdges_forward G c hc⟩
  have hscale : scaleEdges (scaleEdges G c hc) c⁻¹ (inv_pos.mpr hc) = G := by
    rw [ext_iff_edgeLen]
    exact ⟨rfl, rfl, funext fun _ ↦ inv_mul_cancel_left₀ hc.ne' _, rfl⟩
  have h1 := isWinningTime_scaleEdges_forward (scaleEdges G c hc) c⁻¹ (inv_pos.mpr hc) h'
  rw [inv_mul_cancel_left₀ hc.ne' T] at h1
  have hw_eq : ∀ {H₁ H₂ : MetricGraph V BEdge Ray}
      [Fact H₁.IsPreconnected] [Fact H₂.IsPreconnected],
      H₁ = H₂ → IsWinningTime H₁ s T → IsWinningTime H₂ s T := by
    rintro H₁ _ _ _ rfl hw
    exact (isWinningTime_iff_of_isometryEquiv (CombIso.refl H₁).toIsometryEquiv).mp hw
  exact hw_eq hscale h1

/-- Multiplying all bounded-edge lengths by `c > 0` preserves the set of winning speeds. -/
@[simp, grind =] theorem hasWinningSpeed_scaleEdges_iff [Fact G.IsPreconnected] {s : ℝ} :
    HasWinningSpeed (scaleEdges G c hc) s ↔ HasWinningSpeed G s := by
  refine ⟨fun ⟨T', hT'⟩ ↦ ⟨c⁻¹ * T', ?_⟩, fun ⟨T, hT⟩ ↦ ⟨c * T,
    (isWinningTime_scaleEdges_iff G c hc).mpr hT⟩⟩
  rwa [← isWinningTime_scaleEdges_iff G c hc, mul_inv_cancel_left₀ hc.ne']

/-- Uniform edge-length scaling invariance: multiplying every bounded-edge length of `G` by `c > 0`
leaves the critical speed unchanged (`s*(scaleEdges G c hc) = s*(G)`). -/
@[simp, grind =] theorem criticalSpeed_scaleEdges [Fact G.IsPreconnected] :
    criticalSpeed (scaleEdges G c hc) = criticalSpeed G := by
  cases h : criticalSpeed G with
  | top =>
    rw [criticalSpeed_eq_top_iff] at h ⊢
    exact fun s ↦ by rw [hasWinningSpeed_scaleEdges_iff]; exact h s
  | coe cs =>
    rcases cs.eq_exact_or_eq_plus with heq | heq <;> rw [heq] at h ⊢
    · rw [criticalSpeed_eq_exact_iff] at h ⊢; simp_rw [hasWinningSpeed_scaleEdges_iff]; exact h
    · rw [criticalSpeed_eq_plus_iff] at h ⊢; simp_rw [hasWinningSpeed_scaleEdges_iff]; exact h

end ScaleEdgesAPI
end ScaleEdges

section SubdivideEdge
variable {V BEdge Ray : Type*}

/-- Subdividing any bounded edge `e₀` at an interior coordinate `t₀ ∈ (0, G.edgeLen e₀)` preserves
`IsWinningTime` at every speed `s` and horizon `T`. -/
@[simp, grind =] theorem isWinningTime_subdivideEdge_iff (G : MetricGraph V BEdge Ray)
    [Fact G.IsPreconnected] (e₀ : BEdge) (t₀ : ℝ) (ht₀ : t₀ ∈ Set.Ioo 0 (G.edgeLen e₀))
    {s T : ℝ} :
    IsWinningTime (G.subdivideEdge e₀ t₀ ht₀) s T ↔ IsWinningTime G s T :=
  isWinningTime_iff_of_isometryEquiv (G.subdivideEdgeIsometryEquiv e₀ t₀ ht₀)

/-- Subdividing any bounded edge `e₀` at an interior coordinate `t₀ ∈ (0, G.edgeLen e₀)` preserves
`HasWinningSpeed` at every speed `s`. -/
@[simp, grind =] theorem hasWinningSpeed_subdivideEdge_iff (G : MetricGraph V BEdge Ray)
    [Fact G.IsPreconnected] (e₀ : BEdge) (t₀ : ℝ) (ht₀ : t₀ ∈ Set.Ioo 0 (G.edgeLen e₀)) {s : ℝ} :
    HasWinningSpeed (G.subdivideEdge e₀ t₀ ht₀) s ↔ HasWinningSpeed G s :=
  hasWinningSpeed_iff_of_isometryEquiv (G.subdivideEdgeIsometryEquiv e₀ t₀ ht₀)

/-- Subdividing any bounded edge `e₀` (including self-loops and parallel edges) at an interior
coordinate `t₀ ∈ (0, G.edgeLen e₀)` leaves the critical cop speed unchanged. -/
@[simp, grind =] theorem criticalSpeed_subdivideEdge (G : MetricGraph V BEdge Ray)
    [Fact G.IsPreconnected] (e₀ : BEdge) (t₀ : ℝ) (ht₀ : t₀ ∈ Set.Ioo 0 (G.edgeLen e₀)) :
    criticalSpeed (G.subdivideEdge e₀ t₀ ht₀) = criticalSpeed G :=
  criticalSpeed_eq_of_isometryEquiv (G.subdivideEdgeIsometryEquiv e₀ t₀ ht₀)

end SubdivideEdge

/-! ### 3. Exact Critical Speed of a Cycle -/

section CycleBenchmark

private noncomputable def cycleWrap (L : ℝ) (hL : 0 < L) (u : ℝ) : (cycleGraph L hL).Point :=
  (cycleGraph L hL).edgeMap 0 (Int.fract (u / L) * L)

private lemma fract_mul_mem_Ico (L : ℝ) (hL : 0 < L) (u : ℝ) :
    Int.fract (u / L) * L ∈ Set.Ico 0 L :=
  ⟨mul_nonneg (Int.fract_nonneg _) hL.le,
    (mul_lt_mul_of_pos_right (Int.fract_lt_one _) hL).trans_eq (one_mul L)⟩

private lemma fract_mul_add_floor_mul (L : ℝ) (hL : 0 < L) (u : ℝ) :
    Int.fract (u / L) * L + (⌊u / L⌋ : ℝ) * L = u := by
  dsimp only [Int.fract]
  have : u / L * L = u := div_mul_cancel₀ u hL.ne'
  linarith

private lemma cycleWrap_add_int_mul (L : ℝ) (hL : 0 < L) (u : ℝ) (k : ℤ) :
    cycleWrap L hL (u + (k : ℝ) * L) = cycleWrap L hL u := by
  dsimp only [cycleWrap]
  rw [add_div, mul_div_cancel_right₀ _ hL.ne', Int.fract_add_intCast]

private lemma cycleWrap_of_mem_Ico (L : ℝ) (hL : 0 < L) {u : ℝ} (hu : u ∈ Set.Ico 0 L) :
    cycleWrap L hL u = (cycleGraph L hL).edgeMap 0 u := by
  dsimp only [cycleWrap]
  rw [Int.fract_eq_self.mpr ⟨div_nonneg hu.1 hL.le, (div_lt_one hL).mpr hu.2⟩,
    div_mul_cancel₀ _ hL.ne']

private lemma cycleWrap_zero (L : ℝ) (hL : 0 < L) : cycleWrap L hL 0 = .vertex () := by
  rw [cycleWrap_of_mem_Ico L hL ⟨le_rfl, hL⟩, (cycleGraph L hL).edgeMap_zero 0]

private lemma dist_cycleWrap_le (L : ℝ) (hL : 0 < L) (u v : ℝ) :
    dist (cycleWrap L hL u) (cycleWrap L hL v) ≤ |v - u| := by
  let a := Int.fract (u / L) * L
  let b := Int.fract (v / L) * L
  have ha0 : a ∈ Set.Ico 0 L := fract_mul_mem_Ico L hL u
  have hb0 : b ∈ Set.Ico 0 L := fract_mul_mem_Ico L hL v
  change dist ((cycleGraph L hL).edgeMap 0 a) ((cycleGraph L hL).edgeMap 0 b) ≤ |v - u|
  rw [dist_cycleGraph_edgeMap L hL ⟨ha0.1, ha0.2.le⟩ ⟨hb0.1, hb0.2.le⟩]
  let k : ℤ := ⌊v / L⌋ - ⌊u / L⌋
  have hba : v - u = (b - a) + (k : ℝ) * L := by
    have hu := fract_mul_add_floor_mul L hL u
    have hv := fract_mul_add_floor_mul L hL v
    dsimp only [a, b, k]; push_cast; linarith
  by_cases hk0 : k = 0
  · rw [hk0, Int.cast_zero, zero_mul, add_zero] at hba
    exact hba ▸ min_le_left _ _
  · by_cases hk1 : k = 1
    · rw [hk1, Int.cast_one, one_mul] at hba
      have hpos : 0 ≤ (b - a) + L := by linarith [ha0.2, hb0.1]
      rw [hba, abs_of_nonneg hpos]
      by_cases hle : b - a ≤ 0
      · refine (min_le_right _ _).trans ?_
        rw [abs_of_nonpos hle]; linarith
      · refine (min_le_left _ _).trans ?_
        rw [abs_of_pos (not_le.mp hle)]; linarith
    · by_cases hkm1 : k = -1
      · rw [hkm1, Int.cast_neg, Int.cast_one, neg_one_mul] at hba
        have hneg : (b - a) + -L ≤ 0 := by linarith [ha0.1, hb0.2]
        rw [hba, abs_of_nonpos hneg]
        by_cases hge : 0 ≤ b - a
        · refine (min_le_right _ _).trans ?_
          rw [abs_of_nonneg hge]; linarith
        · refine (min_le_left _ _).trans ?_
          rw [abs_of_neg (not_le.mp hge)]; linarith
      · have hk_abs : (2 : ℝ) ≤ |(k : ℝ)| := by
          rcases (by omega : 2 ≤ k ∨ k ≤ -2) with hk2 | hk2
          · exact (show (2 : ℝ) ≤ k by exact_mod_cast hk2).trans (le_abs_self _)
          · exact (by linarith [show (k : ℝ) ≤ -2 by exact_mod_cast hk2] : (2 : ℝ) ≤ -(k : ℝ)).trans
              (neg_le_abs _)
        have h2r : 2 * L ≤ |(k : ℝ)| * L := mul_le_mul_of_nonneg_right hk_abs hL.le
        have hba_lt : |b - a| ≤ L :=
          abs_le.mpr ⟨by linarith [ha0.2, hb0.1], by linarith [ha0.1, hb0.2]⟩
        have htri : |(k : ℝ)| * L ≤ |v - u| + |b - a| := by
          have := abs_add_le (v - u) (a - b)
          rwa [show (v - u) + (a - b) = (k : ℝ) * L by linarith, abs_mul, abs_of_pos hL,
            abs_sub_comm a b] at this
        exact (min_le_left _ _).trans (by linarith)

private lemma dist_cycleWrap_eq_half (L : ℝ) (hL : 0 < L) (u : ℝ) :
    dist (cycleWrap L hL u) (cycleWrap L hL (u + L / 2)) = L / 2 := by
  let a := Int.fract (u / L) * L
  have ha : a ∈ Set.Ico 0 L := fract_mul_mem_Ico L hL u
  have hu_eq := fract_mul_add_floor_mul L hL u
  have hw1 : cycleWrap L hL u = (cycleGraph L hL).edgeMap 0 a := rfl
  by_cases hlt : a < L / 2
  · have hb : a + L / 2 ∈ Set.Ico 0 L := ⟨by linarith [ha.1], by linarith⟩
    have hw2 : cycleWrap L hL (u + L / 2) = (cycleGraph L hL).edgeMap 0 (a + L / 2) := by
      have h := cycleWrap_add_int_mul L hL (a + L / 2) ⌊u / L⌋
      rw [show (a + L / 2) + (⌊u / L⌋ : ℝ) * L = u + L / 2 by dsimp [a]; linarith] at h
      exact h.trans (cycleWrap_of_mem_Ico L hL hb)
    rw [hw1, hw2, dist_cycleGraph_edgeMap L hL ⟨ha.1, ha.2.le⟩ ⟨hb.1, hb.2.le⟩,
      show (a + L / 2) - a = L / 2 by ring, abs_of_pos (half_pos hL),
      show L - L / 2 = L / 2 by ring, min_self]
  · have hb : a - L / 2 ∈ Set.Ico 0 L := ⟨by linarith [not_lt.mp hlt], by linarith [ha.2]⟩
    have hw2 : cycleWrap L hL (u + L / 2) = (cycleGraph L hL).edgeMap 0 (a - L / 2) := by
      have h := cycleWrap_add_int_mul L hL (a - L / 2) (⌊u / L⌋ + 1)
      rw [show (a - L / 2) + ((⌊u / L⌋ + 1 : ℤ) : ℝ) * L = u + L / 2 by
        dsimp [a]; push_cast; linarith] at h
      exact h.trans (cycleWrap_of_mem_Ico L hL hb)
    rw [hw1, hw2, dist_cycleGraph_edgeMap L hL ⟨ha.1, ha.2.le⟩ ⟨hb.1, hb.2.le⟩,
      show (a - L / 2) - a = -(L / 2) by ring, abs_neg, abs_of_pos (half_pos hL),
      show L - L / 2 = L / 2 by ring, min_self]

private lemma exists_cycleWrap_Ico (L : ℝ) (hL : 0 < L) (x : (cycleGraph L hL).Point) :
    ∃ u ∈ Set.Ico (0 : ℝ) L, cycleWrap L hL u = x := by
  cases x with
  | vertex w => cases w; exact ⟨0, ⟨le_rfl, hL⟩, cycleWrap_zero L hL⟩
  | edge i s =>
    obtain rfl : i = 0 := Subsingleton.elim i 0
    exact ⟨s.1, ⟨s.2.1.le, s.2.2⟩,
      (cycleWrap_of_mem_Ico L hL ⟨s.2.1.le, s.2.2⟩).trans ((cycleGraph L hL).edgeMap_coe_Ioo 0 s)⟩
  | ray r _ => exact r.elim

private lemma exists_short_step (L : ℝ) (hL : 0 < L) (u : ℝ) (y : (cycleGraph L hL).Point) :
    ∃ δ : ℝ, |δ| = dist (cycleWrap L hL u) y ∧ cycleWrap L hL (u + δ) = y := by
  let a := Int.fract (u / L) * L
  have ha : a ∈ Set.Ico 0 L := fract_mul_mem_Ico L hL u
  have hu_eq := fract_mul_add_floor_mul L hL u
  obtain ⟨b, hb, rfl⟩ := exists_cycleWrap_Ico L hL y
  have hdist : dist (cycleWrap L hL u) (cycleWrap L hL b) = min |b - a| (L - |b - a|) := by
    change dist ((cycleGraph L hL).edgeMap 0 a) _ = _
    rw [cycleWrap_of_mem_Ico L hL hb, dist_cycleGraph_edgeMap L hL ⟨ha.1, ha.2.le⟩ ⟨hb.1, hb.2.le⟩]
  rcases le_total |b - a| (L - |b - a|) with hle | hge
  · refine ⟨b - a, by rw [hdist, min_eq_left hle], ?_⟩
    rw [show u + (b - a) = b + (⌊u / L⌋ : ℝ) * L by dsimp [a] at hu_eq ⊢; linarith,
      cycleWrap_add_int_mul L hL b ⌊u / L⌋]
  · have hmin : dist (cycleWrap L hL u) (cycleWrap L hL b) = L - |b - a| := by
      rw [hdist, min_eq_right hge]
    by_cases hba : 0 ≤ b - a
    · refine ⟨b - a - L, ?_, ?_⟩
      · rw [hmin, abs_of_nonneg hba, abs_of_nonpos (by linarith [ha.1, hb.2])]; ring
      · rw [show u + (b - a - L) = b + ((⌊u / L⌋ - 1 : ℤ) : ℝ) * L by
          dsimp [a] at hu_eq ⊢; push_cast; linarith, cycleWrap_add_int_mul L hL b (⌊u / L⌋ - 1)]
    · refine ⟨b - a + L, ?_, ?_⟩
      · rw [hmin, abs_of_neg (not_le.mp hba), abs_of_nonneg (by linarith [ha.2, hb.1])]; ring
      · rw [show u + (b - a + L) = b + ((⌊u / L⌋ + 1 : ℤ) : ℝ) * L by
          dsimp [a] at hu_eq ⊢; push_cast; linarith, cycleWrap_add_int_mul L hL b (⌊u / L⌋ + 1)]

private lemma eq_of_cycleWrap_eq_of_abs_lt (L : ℝ) (hL : 0 < L) {u v : ℝ}
    (hwrap : cycleWrap L hL u = cycleWrap L hL v) (hlt : |v - u| < L) : u = v := by
  let a := Int.fract (u / L) * L
  let b := Int.fract (v / L) * L
  have ha : a ∈ Set.Ico 0 L := fract_mul_mem_Ico L hL u
  have hb : b ∈ Set.Ico 0 L := fract_mul_mem_Ico L hL v
  have hd0 : dist ((cycleGraph L hL).edgeMap 0 a) ((cycleGraph L hL).edgeMap 0 b) = 0 := by
    change dist (cycleWrap L hL u) (cycleWrap L hL v) = 0; rw [hwrap, dist_self]
  rw [dist_cycleGraph_edgeMap L hL ⟨ha.1, ha.2.le⟩ ⟨hb.1, hb.2.le⟩] at hd0
  have hab : a = b := by
    have hlt_ab : |b - a| < L := abs_lt.mpr ⟨by linarith [ha.2, hb.1], by linarith [ha.1, hb.2]⟩
    rcases le_total |b - a| (L - |b - a|) with hle | hge
    · rw [min_eq_left hle] at hd0; exact (sub_eq_zero.mp (abs_eq_zero.mp hd0)).symm
    · rw [min_eq_right hge] at hd0; linarith
  let m : ℤ := ⌊v / L⌋ - ⌊u / L⌋
  have hdiff : v - u = (m : ℝ) * L := by
    have hu := fract_mul_add_floor_mul L hL u
    have hv := fract_mul_add_floor_mul L hL v
    dsimp only [a, b] at hab; dsimp only [m]; push_cast; linarith
  rw [hdiff, abs_mul, abs_of_pos hL] at hlt
  have hm_bd := abs_lt.mp ((mul_lt_iff_lt_one_left hL).mp hlt)
  have hm1 : (-1 : ℤ) < m := by exact_mod_cast hm_bd.1
  have hm2 : m < 1 := by exact_mod_cast hm_bd.2
  have hm0 : m = 0 := by omega
  rw [hm0, Int.cast_zero, zero_mul] at hdiff; linarith

private lemma extend_lipschitz_lift_step (L : ℝ) (hL : 0 < L) {K T a b : ℝ}
    (hK : 0 ≤ K) (ha : 0 ≤ a) (hab : a ≤ b) (hbT : b ≤ T) (hstep : K * (b - a) < L / 4)
    {p : ℝ → (cycleGraph L hL).Point}
    (hp : ∀ t₁ ∈ Set.Icc 0 T, ∀ t₂ ∈ Set.Icc 0 T, dist (p t₁) (p t₂) ≤ K * |t₁ - t₂|)
    {u₀ : ℝ} {Pm : ℝ → ℝ} (hPm0 : Pm 0 = u₀)
    (hPm_wrap : ∀ t ∈ Set.Icc 0 a, cycleWrap L hL (Pm t) = p t)
    (hPm_lip : ∀ t₁ ∈ Set.Icc 0 a, ∀ t₂ ∈ Set.Icc 0 a, |Pm t₁ - Pm t₂| ≤ K * |t₁ - t₂|) :
    ∃ Pnext : ℝ → ℝ, Pnext 0 = u₀ ∧
      (∀ t ∈ Set.Icc 0 b, cycleWrap L hL (Pnext t) = p t) ∧
      (∀ t₁ ∈ Set.Icc 0 b, ∀ t₂ ∈ Set.Icc 0 b, |Pnext t₁ - Pnext t₂| ≤ K * |t₁ - t₂|) := by
  have ha_wrap : cycleWrap L hL (Pm a) = p a := hPm_wrap a ⟨ha, le_rfl⟩
  choose δf hδf using fun t ↦ exists_short_step L hL (Pm a) (p t)
  have hδa : δf a = 0 := abs_eq_zero.mp (by have h := (hδf a).1; rwa [ha_wrap, dist_self] at h)
  let Pnext : ℝ → ℝ := fun t ↦ by classical exact if t ≤ a then Pm t else Pm a + δf t
  have hleft : ∀ t ≤ a, Pnext t = Pm t := fun t ht ↦ by simp [Pnext, ht]
  have hright : ∀ t ∈ Set.Icc a b, Pnext t = Pm a + δf t := fun t ht ↦ by
    rcases eq_or_lt_of_le ht.1 with rfl | hlt
    · rw [hleft a le_rfl, hδa, add_zero]
    · simp [Pnext, not_le.mpr hlt]
  have hlip_ab : ∀ t₁ ∈ Set.Icc a b, ∀ t₂ ∈ Set.Icc a b,
      |Pnext t₁ - Pnext t₂| ≤ K * |t₁ - t₂| := by
    intro t₁ ht₁ t₂ ht₂
    have ht₁_T : t₁ ∈ Set.Icc 0 T := ⟨ha.trans ht₁.1, ht₁.2.trans hbT⟩
    have ht₂_T : t₂ ∈ Set.Icc 0 T := ⟨ha.trans ht₂.1, ht₂.2.trans hbT⟩
    have hδ_lt : ∀ t ∈ Set.Icc a b, |δf t| < L / 4 := fun t ht ↦ by
      rw [(hδf t).1, ha_wrap]
      have hlen : |a - t| ≤ b - a := by
        rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr ht.1)]; linarith [ht.2]
      exact (hp a ⟨ha, hab.trans hbT⟩ t ⟨ha.trans ht.1, ht.2.trans hbT⟩).trans_lt
        ((mul_le_mul_of_nonneg_left hlen hK).trans_lt hstep)
    obtain ⟨η, hη_abs, hη_wrap⟩ := exists_short_step L hL (Pm a + δf t₁) (p t₂)
    rw [(hδf t₁).2] at hη_abs
    have hη_lt : |η| < L / 4 := by
      rw [hη_abs]
      have hlen : |t₁ - t₂| ≤ b - a :=
        abs_le.mpr ⟨by linarith [ht₁.1, ht₂.2], by linarith [ht₁.2, ht₂.1]⟩
      exact (hp t₁ ht₁_T t₂ ht₂_T).trans_lt ((mul_le_mul_of_nonneg_left hlen hK).trans_lt hstep)
    have heq_pts : Pm a + δf t₁ + η = Pm a + δf t₂ := by
      refine eq_of_cycleWrap_eq_of_abs_lt L hL (hη_wrap.trans (hδf t₂).2.symm) ?_
      have hsub : |(Pm a + δf t₂) - (Pm a + δf t₁ + η)| ≤ |δf t₂| + |δf t₁| + |η| := by
        rw [show (Pm a + δf t₂) - (Pm a + δf t₁ + η) = (δf t₂ - δf t₁) - η by ring]
        exact (abs_sub _ _).trans (add_le_add_left (abs_sub _ _) _)
      linarith [hδ_lt t₁ ht₁, hδ_lt t₂ ht₂]
    rw [hright t₁ ht₁, hright t₂ ht₂, ← heq_pts,
      show (Pm a + δf t₁) - (Pm a + δf t₁ + η) = -η by ring, abs_neg, hη_abs]
    exact hp t₁ ht₁_T t₂ ht₂_T
  refine ⟨Pnext, (hleft 0 ha).trans hPm0, fun t ht ↦ ?_, fun t₁ ht₁ t₂ ht₂ ↦ ?_⟩
  · by_cases hta : t ≤ a
    · exact (hleft t hta) ▸ hPm_wrap t ⟨ht.1, hta⟩
    · exact (hright t ⟨le_of_not_ge hta, ht.2⟩) ▸ (hδf t).2
  · by_cases h1 : t₁ ≤ a <;> by_cases h2 : t₂ ≤ a
    · rw [hleft t₁ h1, hleft t₂ h2]; exact hPm_lip t₁ ⟨ht₁.1, h1⟩ t₂ ⟨ht₂.1, h2⟩
    · have ht₂_ab : t₂ ∈ Set.Icc a b := ⟨le_of_not_ge h2, ht₂.2⟩
      calc |Pnext t₁ - Pnext t₂|
          ≤ |Pnext t₁ - Pnext a| + |Pnext a - Pnext t₂| := abs_sub_le _ _ _
        _ ≤ K * |t₁ - a| + K * |a - t₂| := add_le_add
            (by rw [hleft t₁ h1, hleft a le_rfl]; exact hPm_lip t₁ ⟨ht₁.1, h1⟩ a ⟨ha, le_rfl⟩)
            (hlip_ab a ⟨le_rfl, hab⟩ t₂ ht₂_ab)
        _ = K * |t₁ - t₂| := by
            rw [abs_sub_comm t₁ a, abs_of_nonneg (sub_nonneg.mpr h1), abs_sub_comm a t₂,
              abs_of_nonneg (sub_nonneg.mpr ht₂_ab.1), abs_sub_comm t₁ t₂,
              abs_of_nonneg (sub_nonneg.mpr (h1.trans ht₂_ab.1))]; ring
    · have ht₁_ab : t₁ ∈ Set.Icc a b := ⟨le_of_not_ge h1, ht₁.2⟩
      calc |Pnext t₁ - Pnext t₂|
          ≤ |Pnext t₁ - Pnext a| + |Pnext a - Pnext t₂| := abs_sub_le _ _ _
        _ ≤ K * |t₁ - a| + K * |a - t₂| := add_le_add (hlip_ab t₁ ht₁_ab a ⟨le_rfl, hab⟩)
            (by rw [hleft a le_rfl, hleft t₂ h2]; exact hPm_lip a ⟨ha, le_rfl⟩ t₂ ⟨ht₂.1, h2⟩)
        _ = K * |t₁ - t₂| := by
            rw [abs_of_nonneg (sub_nonneg.mpr ht₁_ab.1), abs_of_nonneg (sub_nonneg.mpr h2),
              abs_of_nonneg (sub_nonneg.mpr (h2.trans ht₁_ab.1))]; ring
    · exact hlip_ab t₁ ⟨le_of_not_ge h1, ht₁.2⟩ t₂ ⟨le_of_not_ge h2, ht₂.2⟩

private lemma exists_lipschitz_lift_cycleGraph (L : ℝ) (hL : 0 < L) {K T : ℝ}
    (hK : 0 ≤ K) (hT : 0 ≤ T) {p : ℝ → (cycleGraph L hL).Point}
    (hp : ∀ t₁ ∈ Set.Icc 0 T, ∀ t₂ ∈ Set.Icc 0 T, dist (p t₁) (p t₂) ≤ K * |t₁ - t₂|)
    (u₀ : ℝ) (hu₀ : cycleWrap L hL u₀ = p 0) :
    ∃ P : ℝ → ℝ, P 0 = u₀ ∧
      (∀ t ∈ Set.Icc 0 T, cycleWrap L hL (P t) = p t) ∧
      (∀ t₁ ∈ Set.Icc 0 T, ∀ t₂ ∈ Set.Icc 0 T, |P t₁ - P t₂| ≤ K * |t₁ - t₂|) := by
  obtain ⟨N, hN_gt⟩ := exists_nat_gt ((K * T + 1) / (L / 4))
  have hL4 : 0 < L / 4 := by linarith
  have hN_pos : 0 < N := by
    by_contra h0
    rw [show N = 0 by omega, Nat.cast_zero] at hN_gt
    linarith [div_pos (by positivity : 0 < K * T + 1) hL4]
  have hN_real_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN_pos
  let h : ℝ := T / N
  have hh_nonneg : 0 ≤ h := div_nonneg hT hN_real_pos.le
  have hKh_lt : K * h < L / 4 := by
    have hmul : K * T + 1 < (N : ℝ) * (L / 4) := (div_lt_iff₀ hL4).mp hN_gt
    calc K * (T / N) = (K * T) / N := by ring
      _ < ((N : ℝ) * (L / 4)) / N := div_lt_div_of_pos_right (by linarith) hN_real_pos
      _ = L / 4 := mul_div_cancel_left₀ (L / 4) hN_real_pos.ne'
  have hbuild : ∀ k : ℕ, k ≤ N →
      ∃ P : ℝ → ℝ, P 0 = u₀ ∧
        (∀ t ∈ Set.Icc 0 ((k : ℝ) * h), cycleWrap L hL (P t) = p t) ∧
        (∀ t₁ ∈ Set.Icc 0 ((k : ℝ) * h), ∀ t₂ ∈ Set.Icc 0 ((k : ℝ) * h),
          |P t₁ - P t₂| ≤ K * |t₁ - t₂|) := by
    intro k
    induction k with
    | zero =>
      exact fun _ ↦ ⟨fun _ ↦ u₀, rfl, fun t ht ↦ by
          rw [Nat.cast_zero, zero_mul] at ht
          obtain rfl : t = 0 := le_antisymm ht.2 ht.1; exact hu₀,
        fun _ _ _ _ ↦ by simp only [sub_self, abs_zero]; exact mul_nonneg hK (abs_nonneg _)⟩
    | succ m ih =>
      intro hm_le
      obtain ⟨Pm, hPm0, hPm_wrap, hPm_lip⟩ := ih (Nat.le_of_succ_le hm_le)
      have hb_le_T : ((m + 1 : ℕ) : ℝ) * h ≤ T := by
        calc ((m + 1 : ℕ) : ℝ) * (T / N) = T * (((m + 1 : ℕ) : ℝ) / N) := by ring
          _ ≤ T * 1 := mul_le_mul_of_nonneg_left
              ((div_le_one hN_real_pos).mpr (by exact_mod_cast hm_le)) hT
          _ = T := mul_one T
      have hdiff : ((m + 1 : ℕ) : ℝ) * h - (m : ℝ) * h = h := by push_cast; ring
      exact extend_lipschitz_lift_step L hL hK (mul_nonneg (Nat.cast_nonneg m) hh_nonneg)
        (by linarith) hb_le_T (hdiff.symm ▸ hKh_lt) hp hPm0 hPm_wrap hPm_lip
  obtain ⟨PN, hPN0, hPN_wrap, hPN_lip⟩ := hbuild N le_rfl
  have hNh : (N : ℝ) * h = T := mul_div_cancel₀ T hN_real_pos.ne'
  rw [hNh] at hPN_wrap hPN_lip
  exact ⟨PN, hPN0, hPN_wrap, hPN_lip⟩

/-- On the single-cycle metric graph `cycleGraph L hL` ($L > 0$), no speed `s ≤ 1` is winning:
for any cop strategy `f` of speed `s ≤ 1` on `[0, T]`, lifting `f` to $\mathbb{R}$ and shifting
by half the circumference $L / 2$ yields an admissible $1$-Lipschitz robber strategy maintaining
distance $L / 2 > 0$ from `f` at all times. -/
theorem not_hasWinningSpeed_cycleGraph_of_le_one (L : ℝ) (hL : 0 < L) {s : ℝ} (hs : s ≤ 1) :
    ¬ HasWinningSpeed (cycleGraph L hL) s := by
  rintro ⟨T, f, hf⟩
  obtain ⟨u₀, _, hu₀⟩ := exists_cycleWrap_Ico L hL (f 0)
  obtain ⟨F, _, hF_wrap, hF_lip⟩ := exists_lipschitz_lift_cycleGraph L hL hf.speed_nonneg
    hf.time_nonneg (fun t₁ ht₁ t₂ ht₂ ↦ hf.isCopStrategy.dist_le ht₁ ht₂) u₀ hu₀
  let g : ℝ → (cycleGraph L hL).Point := fun t ↦ cycleWrap L hL (F t + L / 2)
  have hg : IsRobberStrategy (cycleGraph L hL) T g :=
    isRobberStrategy_iff_dist.mpr ⟨hf.time_nonneg, fun t₁ ht₁ t₂ ht₂ ↦ by
      calc dist (g t₁) (g t₂)
          ≤ |(F t₂ + L / 2) - (F t₁ + L / 2)| := dist_cycleWrap_le L hL _ _
        _ = |F t₁ - F t₂| := by
            rw [show (F t₂ + L / 2) - (F t₁ + L / 2) = -(F t₁ - F t₂) by ring, abs_neg]
        _ ≤ s * |t₁ - t₂| := hF_lip t₁ ht₁ t₂ ht₂
        _ ≤ 1 * |t₁ - t₂| := mul_le_mul_of_nonneg_right hs (abs_nonneg _)
        _ = |t₁ - t₂| := one_mul _⟩
  obtain ⟨t, ht, hcap⟩ := hf.captures hg
  have hd : dist (f t) (g t) = L / 2 := by
    rw [← hF_wrap t ht]; exact dist_cycleWrap_eq_half L hL (F t)
  rw [hcap, dist_self] at hd; linarith

/-- On the single-cycle metric graph `cycleGraph L hL` ($L > 0$), every speed `s > 1` is winning:
wrapping around the cycle at constant speed `s` over horizon `T = L / (s - 1)` overtakes any
$1$-Lipschitz robber lift on $\mathbb{R}$ by the intermediate value theorem. -/
theorem hasWinningSpeed_cycleGraph_of_one_lt (L : ℝ) (hL : 0 < L) {s : ℝ} (hs : 1 < s) :
    HasWinningSpeed (cycleGraph L hL) s := by
  have hs_pos : 0 < s := zero_lt_one.trans hs
  have hs1_pos : 0 < s - 1 := sub_pos.mpr hs
  let T : ℝ := L / (s - 1)
  have hT_pos : 0 < T := div_pos hL hs1_pos
  let f : ℝ → (cycleGraph L hL).Point := fun t ↦ cycleWrap L hL (s * t)
  refine ⟨T, f,
    isCopStrategy_iff_dist.mpr ⟨hs_pos.le, hT_pos.le, fun t₁ _ t₂ _ ↦ ?_⟩, fun g hg ↦ ?_⟩
  · exact (dist_cycleWrap_le L hL _ _).trans_eq
      (by rw [abs_sub_comm, ← mul_sub, abs_mul, abs_of_pos hs_pos])
  · by_cases h0 : f 0 = g 0
    · exact ⟨0, ⟨le_rfl, hT_pos.le⟩, h0⟩
    · obtain ⟨u₀, hu₀_mem, hu₀_wrap⟩ := exists_cycleWrap_Ico L hL (g 0)
      have hu₀_pos : 0 < u₀ := lt_of_le_of_ne hu₀_mem.1 fun hzero ↦ h0 <| by
        dsimp only [f]; rw [mul_zero, ← hu₀_wrap, hzero]
      obtain ⟨R, hR0, hR_wrap, hR_lip⟩ := exists_lipschitz_lift_cycleGraph L hL zero_le_one
        hT_pos.le (fun t₁ ht₁ t₂ ht₂ ↦ by simpa using hg.dist_le ht₁ ht₂) u₀ hu₀_wrap
      let φ : ℝ → ℝ := fun t ↦ s * t - R t
      have hR_cont : ContinuousOn R (Set.Icc 0 T) :=
        (LipschitzOnWith.mk_one fun t₁ ht₁ t₂ ht₂ ↦ by
          simpa [Real.dist_eq] using hR_lip t₁ ht₁ t₂ ht₂).continuousOn
      have hφ_cont : ContinuousOn φ (Set.Icc 0 T) :=
        ((continuous_const.mul continuous_id).continuousOn).sub hR_cont
      have hRT : R T ≤ u₀ + T := by
        have h := hR_lip T ⟨hT_pos.le, le_rfl⟩ 0 ⟨le_rfl, hT_pos.le⟩
        rw [hR0, one_mul, sub_zero, abs_of_pos hT_pos] at h
        linarith [(le_abs_self (R T - u₀)).trans h]
      have hsT : (s - 1) * T = L := mul_div_cancel₀ L hs1_pos.ne'
      have hφ0 : φ 0 ≤ 0 := by dsimp only [φ]; rw [mul_zero, hR0]; linarith
      have hφT : 0 ≤ φ T := by dsimp only [φ]; linarith [hu₀_mem.2.le]
      obtain ⟨t, ht, hφt⟩ := intermediate_value_Icc hT_pos.le hφ_cont ⟨hφ0, hφT⟩
      refine ⟨t, ht, ?_⟩
      dsimp only [f]; rw [sub_eq_zero.mp hφt, hR_wrap t ht]

/-- The critical cop speed of the single-cycle metric graph `cycleGraph L hL` ($L > 0$) is $1^+$
(`CriticalSpeed.plus 1`). -/
@[simp] theorem criticalSpeed_cycleGraph (L : ℝ) (hL : 0 < L) :
    criticalSpeed (cycleGraph L hL) = ↑(CriticalSpeed.plus 1) :=
  criticalSpeed_eq_plus_iff.mpr
    ⟨not_hasWinningSpeed_cycleGraph_of_le_one L hL le_rfl,
     fun _ hs ↦ hasWinningSpeed_cycleGraph_of_one_lt L hL hs⟩

end CycleBenchmark

end Papers.arxiv_2512_18468
