module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Martín Matamala and Luciano
Villarroel-Sepúlveda, "Chen-Chvátal Conjecture for Graphs of Diameter 3",
arXiv:2512.12047 (v1), https://arxiv.org/abs/2512.12047v1. Original paper copyright
(c) 2025 the authors, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import Papers.arxiv_2512_12047.CaseR1EmptyA2
public import Papers.arxiv_2512_12047.CaseREmpty

/-!
# Main Classification Theorem and the Chen-Chvátal Property for Diameter-3 Graphs

This module combines Case 1 ($R \neq \emptyset$: Propositions 3.1--3.4) and Case 2
($R = \emptyset$: Proposition 4.1) with the backward verification of the 14-graph family
$\mathcal{F}$ (`familyF_backward`) to prove the main classification theorem
(`\label{MainTheorem}`, `main.tex:182-186`) and deduce the Chen-Chvátal conjecture for
every finite graph of diameter 3 — both in `SimpleGraph` form (`SatisfiesChenChvatal`)
and in genuine `MetricSpace` form (`HasMetricUniversalLine` / `metricLines` on the
shortest-path metric space induced by `G.dist`).

## Main declarations

* `main_theorem`: for any finite graph $G$ of diameter 3,
  $\ell(G) < |V|$ holds if and only if $G$ is isomorphic to one of the 14 graphs in
  $\mathcal{F}$ (`\label{MainTheorem}`, Theorem 2.1).
* `satisfiesChenChvatal_of_diam_eq_three`: every finite graph of diameter 3 either has a
  universal line or determines at least $|V|$ distinct lines.
* `graphMetricSpace`: the `MetricSpace V` induced by shortest-path distance `G.dist` on a
  connected graph `G`.
* `metricChenChvatal_of_diam_eq_three`: the shortest-path metric space of every finite
  graph of diameter 3 without a metric universal line determines at least $|V|$ metric
  lines (resolving `\label{CCconjecture}` for diameter-3 graph metrics).
* `joint_diameter_three_witness`: unconditional joint non-vacuity witness simultaneously
  instantiating `IsIsoToFamilyF`, `HasUniversalLine`, `SatisfiesChenChvatal`,
  `GraphBetween`, `MetricBetween`, and `HasMetricUniversalLine`.
-/

namespace Papers.arxiv_2512_12047

open SimpleGraph

public section

section MainResults

variable {V : Type*} {G : SimpleGraph V}

/-- Forward direction of the main classification theorem: if $G$ has diameter 3 and
$\ell(G) < |V|$, then $G$ is isomorphic to one of the 14 graphs in $\mathcal{F}$. -/
theorem isIsoToFamilyF_of_lineCount_lt_card [Fintype V] (hdiam : G.diam = 3)
    (hlt : lineCount G < Fintype.card V) :
    IsIsoToFamilyF G := by
  classical
  by_cases hR : (setR G).Nonempty
  · by_cases hR1 : (setR1 G).Nonempty
    · obtain ⟨x, hx⟩ := hR1
      by_cases hA1 : (setA1 G x).Nonempty
      · rcases prop_r1_setA1_nonempty hdiam hlt hx hA1 with
          h211 | h311 | h3111 | h321 | h41111 | h4211 | h431
        · exact ⟨.m211, h211⟩
        · exact ⟨.m311, h311⟩
        · exact ⟨.m3111, h3111⟩
        · exact ⟨.m321, h321⟩
        · exact ⟨.m41111, h41111⟩
        · exact ⟨.m4211, h4211⟩
        · exact ⟨.m431, h431⟩
      · have hA1_emp : setA1 G x = ∅ := Set.not_nonempty_iff_eq_empty.mp hA1
        exact ⟨.gd, prop_r1_setA1_empty hdiam hlt hx hA1_emp⟩
    · have hR1_emp : setR1 G = ∅ := Set.not_nonempty_iff_eq_empty.mp hR1
      let FR := (Set.toFinite (setR G)).toFinset
      have hFR_ne : FR.Nonempty := (Set.Finite.toFinset_nonempty _).mpr hR
      obtain ⟨x, hx_FR, hmax_FR⟩ :=
        Finset.exists_max_image FR (fun y ↦ (setA G y).ncard) hFR_ne
      have hx : x ∈ setR G := (Set.Finite.mem_toFinset _).mp hx_FR
      have hmax : ∀ y ∈ setR G, (setA G y).ncard ≤ (setA G x).ncard :=
        fun y hy ↦ hmax_FR y ((Set.Finite.mem_toFinset _).mpr hy)
      by_cases hA1 : (setA1 G x).Nonempty
      · exact ⟨.m422, prop_r1_empty_setA1_nonempty hdiam hlt hR1_emp hx hmax hA1⟩
      · have hA1_emp : setA1 G x = ∅ := Set.not_nonempty_iff_eq_empty.mp hA1
        rcases prop_r1_empty_setA1_empty hdiam hlt hR1_emp hx hA1_emp with ha | hb | hc
        · exact ⟨.ga, ha⟩
        · exact ⟨.gb, hb⟩
        · exact ⟨.gc, hc⟩
  · have hR_emp : setR G = ∅ := Set.not_nonempty_iff_eq_empty.mp hR
    rcases prop_r_empty hdiam hlt hR_emp with hm6 | hm8
    · exact ⟨.mPrime6, hm6⟩
    · exact ⟨.mPrime8, hm8⟩

/-- Let $G = (V, E)$ be a finite simple graph with diameter 3. Then $\ell(G) < |V|$ holds
if and only if $G$ is isomorphic to a graph in the 14-graph family $\mathcal{F}$. -/
theorem main_theorem [Fintype V] (hdiam : G.diam = 3) :
    lineCount G < Fintype.card V ↔ IsIsoToFamilyF G :=
  ⟨isIsoToFamilyF_of_lineCount_lt_card hdiam, fun h ↦ (familyF_backward h).2.1⟩

/-- Every finite simple graph of diameter 3 satisfies the Chen-Chvátal property: either
$G$ has a universal line or $|V| \le \ell(G)$. -/
theorem satisfiesChenChvatal_of_diam_eq_three [Fintype V] (hdiam : G.diam = 3) :
    SatisfiesChenChvatal G := by
  by_cases hlt : lineCount G < Fintype.card V
  · exact Or.inl (familyF_backward ((main_theorem hdiam).mp hlt)).2.2
  · exact Or.inr (Nat.le_of_not_lt hlt)

/-! ### Shortest-path `MetricSpace` bridge for connected graphs of diameter 3 -/

/-- The shortest-path `MetricSpace` on the vertices of a connected graph `G`, with
real-valued distance `fun x y ↦ (G.dist x y : ℝ)`. -/
@[expose, instance_reducible]
noncomputable def graphMetricSpace (hconn : G.Connected) : MetricSpace V where
  dist x y := (G.dist x y : ℝ)
  dist_self x := by simp
  dist_comm x y := by rw [SimpleGraph.dist_comm]
  dist_triangle x y z := by
    exact_mod_cast hconn.dist_triangle (u := x) (v := y) (w := z)
  eq_of_dist_eq_zero {x y} h := by
    have hz : G.dist x y = 0 := Nat.cast_eq_zero.mp h
    exact hconn.dist_eq_zero_iff.mp hz

/-- Metric betweenness in `graphMetricSpace hconn` coincides with `GraphBetween G`. -/
lemma metricBetween_graphMetricSpace_iff (hconn : G.Connected) (x z y : V) :
    @MetricBetween V (graphMetricSpace hconn) x z y ↔ GraphBetween G x z y := by
  rw [@metricBetween_iff V (graphMetricSpace hconn), graphBetween_def]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ and_congr_right fun _ ↦ ?_
  change (G.dist x y : ℝ) = (G.dist x z : ℝ) + (G.dist z y : ℝ) ↔ _
  rw [← Nat.cast_add]
  exact Nat.cast_inj

/-- Metric lines in `graphMetricSpace hconn` coincide with graph lines `line G x y`. -/
lemma metricLine_graphMetricSpace_eq (hconn : G.Connected) (x y : V) :
    @metricLine V (graphMetricSpace hconn) x y = line G x y := by
  ext z
  simp only [@metricLine_def V (graphMetricSpace hconn), line_def, Set.mem_union,
    Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_ofPred_eq,
    metricBetween_graphMetricSpace_iff]

/-- The family of metric lines of `graphMetricSpace hconn` equals `graphLines G`. -/
lemma metricLines_graphMetricSpace_eq (hconn : G.Connected) :
    @metricLines V (graphMetricSpace hconn) = graphLines G := by
  ext l
  simp only [@metricLines_def V (graphMetricSpace hconn), graphLines_def,
    Set.mem_ofPred_eq, metricLine_graphMetricSpace_eq]

/-- `HasMetricUniversalLine` for `graphMetricSpace hconn` is equivalent to
`HasUniversalLine G`. -/
lemma hasMetricUniversalLine_graphMetricSpace_iff (hconn : G.Connected) :
    @HasMetricUniversalLine V (graphMetricSpace hconn) ↔ HasUniversalLine G := by
  simp only [@hasMetricUniversalLine_def V (graphMetricSpace hconn), hasUniversalLine_def,
    metricLines_graphMetricSpace_eq]

/-- Chen-Chvátal theorem in `MetricSpace` form for finite graphs of diameter 3: the
shortest-path metric space `(V, G.dist)` of any finite graph `G` with `G.diam = 3`
has at least `2` points, and if it has no metric universal line then it determines at
least `Fintype.card V` distinct metric lines. -/
theorem metricChenChvatal_of_diam_eq_three [Fintype V] (hdiam : G.diam = 3) :
    let ms := graphMetricSpace (connected_of_diam_eq_three hdiam)
    2 ≤ Fintype.card V ∧
      (¬ @HasMetricUniversalLine V ms →
        Fintype.card V ≤ (@metricLines V ms).ncard) := by
  intro ms
  have hconn := connected_of_diam_eq_three hdiam
  obtain ⟨x, w, hd⟩ := exists_dist_eq_three_of_diam_eq_three hdiam
  have hcard2 : 2 ≤ Fintype.card V := by
    have hxw : x ≠ w := by
      intro h
      rw [h, SimpleGraph.dist_self] at hd
      omega
    exact Fintype.one_lt_card_iff.mpr ⟨x, w, hxw⟩
  refine ⟨hcard2, fun hno_univ ↦ ?_⟩
  rw [hasMetricUniversalLine_graphMetricSpace_iff hconn] at hno_univ
  rw [metricLines_graphMetricSpace_eq hconn]
  rcases satisfiesChenChvatal_of_diam_eq_three hdiam with huniv | hge
  · exact absurd huniv hno_univ
  · exact hge

/-! ### Unconditional joint non-vacuity witnesses -/

/-- Unconditional joint non-vacuity witness on `graphGa` (`Fin 5`) simultaneously
instantiating `IsIsoToFamilyF`, `HasUniversalLine`, `SatisfiesChenChvatal`,
`GraphBetween`, `MetricBetween`, and `HasMetricUniversalLine`,
as well as a non-universal-line diameter-3 witness on the 7-cycle $C_7$ (`Fin 7`). -/
theorem joint_diameter_three_witness :
    graphGa.diam = 3 ∧
    lineCount graphGa = 4 ∧
    IsIsoToFamilyF graphGa ∧
    HasUniversalLine graphGa ∧
    SatisfiesChenChvatal graphGa ∧
    GraphBetween graphGa 0 1 3 ∧
    GraphBetween graphGa 0 1 4 ∧
    (∃ (ms : MetricSpace (Fin 5)),
      @MetricBetween (Fin 5) ms 0 1 3 ∧ @HasMetricUniversalLine (Fin 5) ms) ∧
    (∃ G₇ : SimpleGraph (Fin 7),
      G₇.diam = 3 ∧ ¬ HasUniversalLine G₇ ∧ Fintype.card (Fin 7) ≤ lineCount G₇ ∧
      SatisfiesChenChvatal G₇) := by
  obtain ⟨hdiam_ga, hlc_ga, huniv_ga, -⟩ := graphGa_props
  have hiso_ga : IsIsoToFamilyF graphGa := ⟨.ga, ⟨SimpleGraph.Iso.refl⟩⟩
  have hcc_ga : SatisfiesChenChvatal graphGa := satisfiesChenChvatal_of_diam_eq_three hdiam_ga
  have hconn_ga := connected_of_diam_eq_three hdiam_ga
  have h01 : graphGa.Adj 0 1 := by simp
  have h13 : graphGa.Adj 1 3 := by simp
  have h34 : graphGa.Adj 3 4 := by simp
  have hnot03 : ¬ graphGa.Adj 0 3 := by simp
  have hnot14 : ¬ graphGa.Adj 1 4 := by simp
  have hnot04 : ¬ graphGa.Adj 0 4 := by simp
  have hd03 : graphGa.dist 0 3 = 2 := by
    have hge := hconn_ga.one_lt_dist_of_ne_of_not_adj (by decide) hnot03
    have hle := dist_le (Walk.cons h01 (Walk.cons h13 Walk.nil))
    simp only [Walk.length_cons, Walk.length_nil] at hle
    omega
  have hd14 : graphGa.dist 1 4 = 2 := by
    have hge := hconn_ga.one_lt_dist_of_ne_of_not_adj (by decide) hnot14
    have hle := dist_le (Walk.cons h13 (Walk.cons h34 Walk.nil))
    simp only [Walk.length_cons, Walk.length_nil] at hle
    omega
  have hd04 : graphGa.dist 0 4 = 3 := by
    by_contra hne3
    have hle3 := dist_le_three_of_diam_eq_three hdiam_ga 0 4
    have hge2 := hconn_ga.one_lt_dist_of_ne_of_not_adj (by decide) hnot04
    have hd2 : graphGa.dist 0 4 = 2 := by omega
    obtain ⟨q, hq⟩ := hconn_ga.exists_walk_length_eq_dist 0 4
    have hlen2 : q.length = 2 := hq.trans hd2
    cases q with
    | @cons _ z _ hadj1 q1 =>
      cases q1 with
      | nil => simp at hlen2
      | @cons _ _ _ hadj2 q2 =>
        cases q2 with
        | nil =>
          fin_cases z
          all_goals
            simp at hadj1 hadj2
        | cons _ _ =>
          simp only [Walk.length_cons] at hlen2
          omega
  have hbet_ga : GraphBetween graphGa 0 1 3 := by
    refine ⟨by decide, by decide, by decide, ?_⟩
    rw [hd03, dist_eq_one_iff_adj.mpr h01, dist_eq_one_iff_adj.mpr h13]
  have hsp_ga : GraphBetween graphGa 0 1 4 := by
    refine ⟨by decide, by decide, by decide, ?_⟩
    rw [dist_eq_one_iff_adj.mpr h01, hd14, hd04]
  let ms_ga := graphMetricSpace hconn_ga
  have hm_bet : @MetricBetween (Fin 5) ms_ga 0 1 3 :=
    (metricBetween_graphMetricSpace_iff hconn_ga 0 1 3).mpr hbet_ga
  have hm_univ : @HasMetricUniversalLine (Fin 5) ms_ga :=
    (hasMetricUniversalLine_graphMetricSpace_iff hconn_ga).mpr huniv_ga
  let adjC7 : Fin 7 → Fin 7 → Bool := fun i j ↦
    decide (j = i + 1 ∨ i = j + 1)
  let C7 : SimpleGraph (Fin 7) := {
    Adj := fun i j ↦ adjC7 i j = true
    symm := ⟨by
      intro i j
      revert i j
      decide⟩
    loopless := ⟨by
      intro i
      revert i
      decide⟩
  }
  let distC7 : Fin 7 → Fin 7 → ℕ := fun i j ↦
    ![![0, 1, 2, 3, 3, 2, 1],
      ![1, 0, 1, 2, 3, 3, 2],
      ![2, 1, 0, 1, 2, 3, 3],
      ![3, 2, 1, 0, 1, 2, 3],
      ![3, 3, 2, 1, 0, 1, 2],
      ![2, 3, 3, 2, 1, 0, 1],
      ![1, 2, 3, 3, 2, 1, 0]] i j
  have hm_c7 := connected_and_dist_eq_of_matrix (G := C7) distC7
    (by decide)
    (by
      change ∀ i j k : Fin 7, adjC7 i k = true → distC7 i j ≤ distC7 k j + 1
      decide)
    (by
      change ∀ i j : Fin 7, 0 < distC7 i j →
        ∃ k : Fin 7, adjC7 i k = true ∧ distC7 k j + 1 = distC7 i j
      decide)
  have hdiam_c7 : C7.diam = 3 :=
    diam_eq_three_of_dist_bounds hm_c7.1
      (fun i j ↦ by
        rw [hm_c7.2 i j]
        revert i j
        decide)
      ⟨0, 3, (hm_c7.2 0 3).trans rfl⟩
  have hno_univ_c7 : ¬ HasUniversalLine C7 := by
    rintro ⟨i, j, hij, hij_eq⟩
    have hex_miss : ∃ k : Fin 7,
        k ≠ i ∧ k ≠ j ∧
        distC7 k i + distC7 i j ≠ distC7 k j ∧
        distC7 i k + distC7 k j ≠ distC7 i j ∧
        distC7 i j + distC7 j k ≠ distC7 i k := by
      clear hij_eq
      revert i j hij
      decide
    obtain ⟨k, _, _, hn1, hn2, hn3⟩ := hex_miss
    have hk_in : k ∈ line C7 i j := hij_eq ▸ trivial
    rw [mem_line_iff_dist hij] at hk_in
    simp only [hm_c7.2] at hk_in
    rcases hk_in with h1 | h2 | h3
    · exact hn1 h1.symm
    · exact hn2 h2.symm
    · exact hn3 h3.symm
  have hcc_c7 : SatisfiesChenChvatal C7 := satisfiesChenChvatal_of_diam_eq_three hdiam_c7
  have hge_c7 : Fintype.card (Fin 7) ≤ lineCount C7 :=
    hcc_c7.resolve_left hno_univ_c7
  exact ⟨hdiam_ga, hlc_ga, hiso_ga, huniv_ga, hcc_ga, hbet_ga, hsp_ga,
    ⟨ms_ga, hm_bet, hm_univ⟩, ⟨C7, hdiam_c7, hno_univ_c7, hge_c7, hcc_c7⟩⟩

end MainResults

end

end Papers.arxiv_2512_12047
