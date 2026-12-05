module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michael T. Goodrich, Songyu Liu, Ioannis
   Panageas, "Exact Learning of Weighted Graphs Using Composite Queries", arXiv:2511.14882,
   https://arxiv.org/abs/2511.14882, DOI: https://doi.org/10.1007/978-3-031-98740-3_8. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2511_14882.RandAlgorithms
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Exact Reconstruction Correctness (`LBL-R`, `RECONSTRUCT-SUB`, and `NT-R`)

Correctness proofs from Michael T. Goodrich, Songyu Liu, and Ioannis Panageas,
*"Exact Learning of Weighted Graphs Using Composite Queries"* (`arXiv:2511.14882`).

## Main results

* `reconstructSub_covers_layer`: Lemma (`main.tex:688-710`) showing
  `G_c[w < 2 W_thr] ⊆ ⋃_{a ∈ A} G_c[D_a]` for every connected component `G_c` of `G[w ≥ W_thr]`
  and every nonempty center subset `A ⊆ c`.
* `reconstruct_support_correct`: every output in the support of `RECONSTRUCT` is a sound sub-edge
  map discovering all edges of `G_c` with weights in `[W_thr, 2 W_thr)`.
* `lblr_correct`: Theorem `thm:all` (`main.tex:720-734`) showing every output of `LBL-R` equals
  `G.weight` (recovers all edges and exact weights with zero false edges).
* `ntrs_covers_graph`: Lemma `lem:2.4` (`main.tex:987-990, 1002-1023`) showing
  `G ⊆ ⋃_{a ∈ A} G[D_a]` for the no-threshold subroutine `NT-RS`.
* `ntr_correct`: every output of `NT-R` on a connected weighted graph equals `G.weight`.
-/

public section

open Finset SimpleGraph

namespace Papers.arxiv_2511_14882

/-! ### Lemma (`main.tex:688-710`): Layer Coverage of `RECONSTRUCT-SUB` -/

private theorem reconstructSub_covers_layer_aux {V : Type} [Fintype V]
    (G : WeightedSimpleGraph V) {thr : ℝ} (hthr : 0 < thr)
    {c A : Finset V} (hAc : A ⊆ c) (hAne : A.Nonempty)
    (hconn : ∀ x ∈ c, ∀ y ∈ c, (G.layer thr).Reachable x y)
    {u v : V} (hu : u ∈ c) (hadj : (G.layer thr).Adj u v)
    (hlt : G.weight s(u, v) < 2 * thr)
    (hle : G.layerDistSet thr A u ≤ G.layerDistSet thr A v) :
    ∃ a ∈ A, u ∈ extendedVoronoiCell G thr A a ∧ v ∈ extendedVoronoiCell G thr A a := by
  obtain ⟨a, haA, hau_eq⟩ := G.exists_layerDist_eq_layerDistSet thr hAne u
  have hac : a ∈ c := hAc haA
  have hreach_au : (G.layer thr).Reachable a u := hconn a hac u hu
  have hw : ∀ ⦃x y : V⦄, (G.layer thr).Adj x y → 0 ≤ G.weight s(x, y) :=
    fun _ _ hxy => (G.layer_weight_pos hxy).le
  obtain ⟨p, -, hp⟩ := SimpleGraph.exists_isPath_walkLength_eq_vertexDist hw hreach_au
  refine ⟨a, haA, ?_⟩
  cases p with
  | nil =>
    rw [mem_extendedVoronoiCell_iff, mem_extendedVoronoiCell_iff]
    exact ⟨Or.inl (self_mem_twoHopNeighborhood _ _),
      Or.inl (adj_mem_twoHopNeighborhood hadj)⟩
  | @cons _ x _ h1 q =>
    cases q with
    | nil =>
      rw [mem_extendedVoronoiCell_iff, mem_extendedVoronoiCell_iff]
      exact ⟨Or.inl (adj_mem_twoHopNeighborhood h1),
        Or.inl (two_step_mem_twoHopNeighborhood h1 hadj)⟩
    | @cons _ b _ h2 q2 =>
      have hbN2 : b ∈ twoHopNeighborhood (G.layer thr) a :=
        two_step_mem_twoHopNeighborhood h1 h2
      have hreach_bu : (G.layer thr).Reachable b u := q2.reachable
      have hreach_bv : (G.layer thr).Reachable b v := hreach_bu.trans hadj.reachable
      have hbu_le : SimpleGraph.vertexDist (G.layer thr) G.weight b u ≤
          SimpleGraph.walkLength G.weight q2 :=
        SimpleGraph.vertexDist_le hw q2
      have hlen_eq : SimpleGraph.vertexDist (G.layer thr) G.weight a u =
          G.weight s(a, x) + G.weight s(x, b) + SimpleGraph.walkLength G.weight q2 := by
        rw [← hp, SimpleGraph.walkLength_cons, SimpleGraph.walkLength_cons]
        ring
      have h1w : thr ≤ G.weight s(a, x) := G.layer_weight_ge_thr h1
      have h2w : thr ≤ G.weight s(x, b) := G.layer_weight_ge_thr h2
      have hbu_lt : SimpleGraph.vertexDist (G.layer thr) G.weight b u <
          SimpleGraph.vertexDist (G.layer thr) G.weight a u := by
        linarith
      have hu_cl : u ∈ voronoiCluster G thr A b := by
        rw [mem_voronoiCluster_iff, ← hau_eq,
          G.layerDist_of_reachable hreach_bu, G.layerDist_of_reachable hreach_au,
          WithTop.coe_lt_coe]
        exact hbu_lt
      have hbv_lt : SimpleGraph.vertexDist (G.layer thr) G.weight b v <
          SimpleGraph.vertexDist (G.layer thr) G.weight a u := by
        have htri := SimpleGraph.vertexDist_triangle hw hreach_bu hadj.reachable
        have huv_le := SimpleGraph.vertexDist_adj_le hw hadj
        linarith
      have hv_cl : v ∈ voronoiCluster G thr A b := by
        rw [mem_voronoiCluster_iff]
        have hlt_au : G.layerDist thr b v < G.layerDist thr a u := by
          rw [G.layerDist_of_reachable hreach_bv, G.layerDist_of_reachable hreach_au,
            WithTop.coe_lt_coe]
          exact hbv_lt
        exact lt_of_lt_of_le (by rwa [hau_eq] at hlt_au) hle
      rw [mem_extendedVoronoiCell_iff, mem_extendedVoronoiCell_iff]
      exact ⟨Or.inr ⟨b, hbN2, hu_cl⟩, Or.inr ⟨b, hbN2, hv_cl⟩⟩

/-- **Lemma (`main.tex:688-710`)**: For any connected component `c` of `G[w ≥ W_thr]` (`W_thr > 0`)
and any nonempty center set `A ⊆ c`, every edge `uv` of `G_c` with weight `< 2 W_thr` has both
endpoints inside some extended Voronoi cell `D_a` (`a ∈ A`), i.e.,
`G_c[w < 2 W_thr] ⊆ ⋃_{a ∈ A} G_c[D_a]`. -/
public theorem reconstructSub_covers_layer {V : Type} [Fintype V]
    (G : WeightedSimpleGraph V) {thr : ℝ} (hthr : 0 < thr)
    {c A : Finset V} (hAc : A ⊆ c) (hAne : A.Nonempty)
    (hconn : ∀ x ∈ c, ∀ y ∈ c, (G.layer thr).Reachable x y)
    {u v : V} (hu : u ∈ c) (hv : v ∈ c) (hadj : (G.layer thr).Adj u v)
    (hlt : G.weight s(u, v) < 2 * thr) :
    ∃ a ∈ A, u ∈ extendedVoronoiCell G thr A a ∧ v ∈ extendedVoronoiCell G thr A a := by
  rcases le_total (G.layerDistSet thr A u) (G.layerDistSet thr A v) with hle | hle
  · exact reconstructSub_covers_layer_aux G hthr hAc hAne hconn hu hadj hlt hle
  · have hlt' : G.weight s(v, u) < 2 * thr := by simpa [Sym2.eq_swap] using hlt
    obtain ⟨a, haA, hvD, huD⟩ :=
      reconstructSub_covers_layer_aux G hthr hAc hAne hconn hv hadj.symm hlt' hle
    exact ⟨a, haA, huD, hvD⟩

/-! ### Soundness and Layer Coverage of `reconstructSub` and `reconstruct` -/

/-- `reconstructSubCells` is always a sound sub-edge map and discovers every edge of `G[w ≥ thr]`
with both endpoints in `c` and weight `< 2 thr`. -/
public theorem eval_reconstructSubCells_correct {V : Type} [Finite V] [LinearOrder V]
    (G : WeightedSimpleGraph V) {thr : ℝ} (hthr : 0 < thr)
    {c : Finset V} (hcomp : ∀ u ∈ c, ∀ w : V, w ∈ c ↔ (G.layer thr).Reachable u w)
    {out : EstimatedCentersOutput V}
    (hAc : out.centers ⊆ c) (hAne : out.centers.Nonempty)
    (hdA : ∀ v ∈ c, out.distSet v = G.layerDistSet thr out.centers v) :
    let E := (reconstructSubCells c thr out).eval G.compositeOracle
    IsSubEdgeMap G E ∧
      ∀ u ∈ c, ∀ v ∈ c, (G.layer thr).Adj u v → G.weight s(u, v) < 2 * thr →
        E s(u, v) = G.weight s(u, v) := by
  classical
  have : Fintype V := Fintype.ofFinite V
  obtain ⟨hsub, hcov⟩ := eval_reconstructSubCells_spec G c thr out
  refine ⟨hsub, fun u hu v hv hadj hlt => ?_⟩
  have hconn : ∀ x ∈ c, ∀ y ∈ c, (G.layer thr).Reachable x y :=
    fun x hx y hy => (hcomp x hx y).mp hy
  have hcard2 : 2 ≤ c.card := by
    have hne : u ≠ v := hadj.ne
    have hsub2 : ({u, v} : Finset V) ⊆ c := by
      intro x hx
      rcases Finset.mem_insert.mp hx with rfl | hx'
      · exact hu
      · rcases Finset.mem_singleton.mp hx' with rfl; exact hv
    have h2 : ({u, v} : Finset V).card = 2 := Finset.card_pair hne
    exact h2 ▸ Finset.card_le_card hsub2
  obtain ⟨a, haA, huD, hvD⟩ := reconstructSub_covers_layer G hthr hAc hAne hconn hu hv hadj hlt
  have hN2 : (findNeighbors c a thr).eval G.compositeOracle = twoHopNeighborhood (G.layer thr) a :=
    findNeighbors_eq_twoHopNeighborhood G c a thr (hAc haA) hcard2 hcomp
  have hmem_cell : ∀ x ∈ c, x ∈ extendedVoronoiCell G thr out.centers a →
      x ∈ (findNeighbors c a thr).eval G.compositeOracle ∪
        ((findNeighbors c a thr).eval G.compositeOracle).biUnion (fun b =>
          c.filter (fun v =>
            (queryDistFromSet (fun b v => CompositeQuery.dist b v thr)
              ((findNeighbors c a thr).eval G.compositeOracle) c).eval G.compositeOracle b v <
                out.distSet v)) := by
    intro x hx hxD
    rw [mem_extendedVoronoiCell_iff] at hxD
    rw [hN2]
    simp only [Finset.mem_union, Finset.mem_biUnion, Finset.mem_filter]
    rcases hxD with hxN2 | ⟨b, hbN2, hxC⟩
    · exact Or.inl hxN2
    · right
      refine ⟨b, hbN2, hx, ?_⟩
      rw [eval_queryDistFromSet _ _ _ _ b hbN2 x hx, G.compositeOracle_dist, hdA x hx]
      exact (mem_voronoiCluster_iff G thr out.centers b x).mp hxC
  exact hcov a haA u (hmem_cell u hu huD) v (hmem_cell v hv hvD) hadj

/-- Helper ensuring `5 ≤ D √|c| ∨ |c| ≤ D √|c|` whenever `3 ≤ D` and `1 ≤ |c|`. -/
public theorem reconstruct_s_cond {D n : ℕ} (hD : 3 ≤ D) (hn : 1 ≤ n) :
    5 ≤ (D : ℝ) * Real.sqrt (n : ℝ) ∨ (n : ℝ) ≤ (D : ℝ) * Real.sqrt (n : ℝ) := by
  by_cases h3 : 3 ≤ n
  · left
    have hD' : (3 : ℝ) ≤ (D : ℝ) := by exact_mod_cast hD
    have hn' : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast h3
    have hsq : (25 : ℝ) ≤ ((D : ℝ) * Real.sqrt (n : ℝ)) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (by positivity : (0 : ℝ) ≤ (n : ℝ))]
      nlinarith
    have hnn : 0 ≤ (D : ℝ) * Real.sqrt (n : ℝ) := by positivity
    nlinarith [sq_nonneg ((D : ℝ) * Real.sqrt (n : ℝ) - 5)]
  · right
    have hn2 : n ≤ 2 := by omega
    have hle : (n : ℝ) ≤ (D : ℝ) := by exact_mod_cast (hn2.trans (by omega : 2 ≤ D))
    have hsqrt : (1 : ℝ) ≤ Real.sqrt (n : ℝ) := by
      rw [← Real.sqrt_one]
      exact Real.sqrt_le_sqrt (by exact_mod_cast hn)
    have hD0 : (0 : ℝ) ≤ (D : ℝ) := Nat.cast_nonneg D
    nlinarith

/-- Every `some E` in the support of `reconstructSub` is sound and covers `G_c[w < 2 thr]`. -/
public theorem reconstructSub_support_correct {V : Type} [Fintype V] [LinearOrder V]
    (G : WeightedSimpleGraph V) {thr K : ℝ} (hthr : 0 < thr) {D : ℕ} (hD : 3 ≤ D)
    {c : Finset V} (hc : c.Nonempty)
    (hcomp : ∀ u ∈ c, ∀ w : V, w ∈ c ↔ (G.layer thr).Reachable u w)
    {E : Sym2 V → ℝ} {q : ℕ}
    (hmem : (some E, q) ∈ ((reconstructSub c hc D thr K).eval G.compositeOracle).support) :
    IsSubEdgeMap G E ∧
      ∀ u ∈ c, ∀ v ∈ c, (G.layer thr).Adj u v → G.weight s(u, v) < 2 * thr →
        E s(u, v) = G.weight s(u, v) := by
  rw [eval_reconstructSub, PMF.mem_support_bind_iff] at hmem
  obtain ⟨⟨res, q1⟩, hres, hcont⟩ := hmem
  cases res with
  | none =>
    simp at hcont
  | some out =>
    simp only [PMF.mem_support_pure_iff, Prod.mk.injEq, Option.some.injEq] at hcont
    obtain ⟨rfl, -⟩ := hcont
    have hconn : ∀ u ∈ c, ∀ v ∈ c, (G.layer thr).Reachable u v :=
      fun u hu v hv => (hcomp u hu v).mp hv
    have hs : 5 ≤ (D : ℝ) * Real.sqrt (c.card : ℝ) ∨
        (c.card : ℝ) ≤ (D : ℝ) * Real.sqrt (c.card : ℝ) :=
      reconstruct_s_cond hD (Finset.card_pos.mpr hc)
    obtain ⟨hAc, hAne, hdA, -⟩ :=
      estimatedCenters_support_spec (fun u v => CompositeQuery.dist u v thr) G.compositeOracle
        G thr (fun u v => G.compositeOracle_dist u v thr) c hc ((D : ℝ) * Real.sqrt (c.card : ℝ))
        K hs hconn hres
    exact eval_reconstructSubCells_correct G hthr hcomp hAc hAne hdA

/-- Every `(E, q)` in the support of Algorithm 6 (`RECONSTRUCT`) is a sound sub-edge map
discovering every edge of `G_c` with weight in `[W_thr, 2 W_thr)`. -/
public theorem reconstruct_support_correct {V : Type} [Fintype V] [LinearOrder V]
    (G : WeightedSimpleGraph V) {thr K : ℝ} (hthr : 0 < thr) {D Q : ℕ} (hD : 3 ≤ D)
    {c : Finset V} (hc : c.Nonempty)
    (hcomp : ∀ u ∈ c, ∀ w : V, w ∈ c ↔ (G.layer thr).Reachable u w)
    (hsucc : ∃ E q, (some E, q) ∈
      ((reconstructAttempt c hc D thr K Q).eval G.compositeOracle).support)
    {E : Sym2 V → ℝ} {q : ℕ}
    (hmem : (E, q) ∈ (reconstruct G c hc D thr K Q hsucc).support) :
    IsSubEdgeMap G E ∧
      ∀ u ∈ c, ∀ v ∈ c, (G.layer thr).Adj u v → G.weight s(u, v) < 2 * thr →
        E s(u, v) = G.weight s(u, v) := by
  obtain ⟨q', hq'⟩ := reconstruct_support_mem_attempt G c hc D thr K Q hsucc hmem
  rw [eval_reconstructAttempt, PMF.mem_support_map_iff] at hq'
  obtain ⟨⟨o, q1⟩, ho, heq⟩ := hq'
  cases o with
  | none => simp at heq
  | some o' =>
    cases o' with
    | none => simp at heq
    | some E' =>
      simp only [Option.join_some, Prod.mk.injEq, Option.some.injEq] at heq
      obtain ⟨rfl, rfl⟩ := heq
      have hsub := (RandFreeM.truncate_some_mem_support G.compositeOracle Q _ ho).1
      exact reconstructSub_support_correct G hthr hD hc hcomp hsub

/-! ### Theorem `thm:all` (`main.tex:720-734`): Main Correctness of `LBL-R` -/

/-- Support correctness of `lblrInnerLoop` on a list of connected components `cs` of `G.layer thr`:
returns a sound sub-edge map discovering all edges inside `cs` with weight `< 2 thr`, and if every
component in `cs` is small, discovers ALL edges inside `cs` of weight `≥ thr`. -/
public theorem lblrInnerLoop_support_correct {V : Type} [Fintype V] [LinearOrder V]
    (G : WeightedSimpleGraph V) {D : ℕ} (hD : 3 ≤ D) {thr K : ℝ} (hthr : 0 < thr)
    (budgetFn : ℕ → ℕ) (cs : List (Finset V))
    (hne : ∀ c ∈ cs, c.Nonempty)
    (hcomp : ∀ c ∈ cs, ∀ u ∈ c, ∀ w : V, w ∈ c ↔ (G.layer thr).Reachable u w)
    (hsucc : ∀ c (hc : c ∈ cs), ¬ isSmallComponent (Fintype.card V) c.card →
      ∃ E q, (some E, q) ∈
        ((reconstructAttempt c (hne c hc) D thr K (budgetFn c.card)).eval
          G.compositeOracle).support)
    {E : Sym2 V → ℝ} {q : ℕ}
    (hmem : (E, q) ∈ (lblrInnerLoop G D thr K budgetFn cs hne hsucc).support) :
    IsSubEdgeMap G E ∧
      (∀ c ∈ cs, ∀ u ∈ c, ∀ v ∈ c, (G.layer thr).Adj u v → G.weight s(u, v) < 2 * thr →
        E s(u, v) = G.weight s(u, v)) ∧
      ((∀ c ∈ cs, isSmallComponent (Fintype.card V) c.card) →
        ∀ c ∈ cs, ∀ u ∈ c, ∀ v ∈ c, (G.layer thr).Adj u v → E s(u, v) = G.weight s(u, v)) := by
  classical
  induction cs generalizing E q with
  | nil =>
    rw [lblrInnerLoop_nil, PMF.mem_support_pure_iff, Prod.mk.injEq] at hmem
    obtain ⟨rfl, rfl⟩ := hmem
    exact ⟨isSubEdgeMap_empty G, fun _ hc => absurd hc List.not_mem_nil,
      fun _ _ hc => absurd hc List.not_mem_nil⟩
  | cons c rest ih =>
    by_cases hsm : isSmallComponent (Fintype.card V) c.card
    · rw [lblrInnerLoop_cons_small G D thr K budgetFn c rest hne hsucc hsm,
        PMF.mem_support_bind_iff] at hmem
      obtain ⟨⟨E1, q1⟩, hE1, htail⟩ := hmem
      rw [PMF.mem_support_map_iff] at htail
      obtain ⟨⟨E2, q2⟩, hE2, heq⟩ := htail
      cases heq
      rw [RandFreeM.eval_ofFreeM, PMF.mem_support_pure_iff, Prod.mk.injEq] at hE1
      obtain ⟨rfl, -⟩ := hE1
      obtain ⟨hsub1, hcov1⟩ := eval_exhaustiveQuery G c thr
      obtain ⟨hsub2, hcov2, hall2⟩ := ih
        (fun c' hc' => hne c' (List.mem_cons_of_mem c hc'))
        (fun c' hc' => hcomp c' (List.mem_cons_of_mem c hc'))
        (fun c' hc' hlg => hsucc c' (List.mem_cons_of_mem c hc') hlg) hE2
      refine ⟨isSubEdgeMap_merge hsub1 hsub2, ?_, ?_⟩
      · intro c' hc' u hu v hv hadj hlt
        rcases List.mem_cons.mp hc' with rfl | hmem_rest
        · exact mergeEdgeMap_eq_weight_of_left hsub2 (hcov1 u hu v hv hadj)
        · exact mergeEdgeMap_eq_weight_of_right hsub1 (hcov2 c' hmem_rest u hu v hv hadj hlt)
      · intro hall_sm c' hc' u hu v hv hadj
        rcases List.mem_cons.mp hc' with rfl | hmem_rest
        · exact mergeEdgeMap_eq_weight_of_left hsub2 (hcov1 u hu v hv hadj)
        · exact mergeEdgeMap_eq_weight_of_right hsub1
            (hall2 (fun c'' hc'' => hall_sm c'' (List.mem_cons_of_mem c hc''))
              c' hmem_rest u hu v hv hadj)
    · rw [lblrInnerLoop_cons_large G D thr K budgetFn c rest hne hsucc hsm,
        PMF.mem_support_bind_iff] at hmem
      obtain ⟨⟨E1, q1⟩, hE1, htail⟩ := hmem
      rw [PMF.mem_support_map_iff] at htail
      obtain ⟨⟨E2, q2⟩, hE2, heq⟩ := htail
      cases heq
      obtain ⟨hsub1, hcov1⟩ := reconstruct_support_correct G hthr hD
        (hne c (List.mem_cons_self ..)) (hcomp c (List.mem_cons_self ..))
        (hsucc c (List.mem_cons_self ..) hsm) hE1
      obtain ⟨hsub2, hcov2, -⟩ := ih
        (fun c' hc' => hne c' (List.mem_cons_of_mem c hc'))
        (fun c' hc' => hcomp c' (List.mem_cons_of_mem c hc'))
        (fun c' hc' hlg => hsucc c' (List.mem_cons_of_mem c hc') hlg) hE2
      refine ⟨isSubEdgeMap_merge hsub1 hsub2, ?_, ?_⟩
      · intro c' hc' u hu v hv hadj hlt
        rcases List.mem_cons.mp hc' with rfl | hmem_rest
        · exact mergeEdgeMap_eq_weight_of_left hsub2 (hcov1 u hu v hv hadj hlt)
        · exact mergeEdgeMap_eq_weight_of_right hsub1 (hcov2 c' hmem_rest u hu v hv hadj hlt)
      · intro hall_sm
        exact absurd (hall_sm c (List.mem_cons_self ..)) hsm

/-- Support correctness of one outer iteration `lblrIteration` at threshold `2 ^ j`. -/
public theorem lblrIteration_support_correct {V : Type} [Fintype V] [LinearOrder V]
    (G : WeightedSimpleGraph V) {D : ℕ} (hD : 3 ≤ D) (j : ℕ) (K : ℝ) (budgetFn : ℕ → ℕ)
    (hsucc : ∀ c (hc : c ∈ (findConnectedComponents (V := V) ((2 : ℝ) ^ j)).eval
        G.compositeOracle),
      ¬ isSmallComponent (Fintype.card V) c.card →
      ∃ E q, (some E, q) ∈
        ((reconstructAttempt c ((findConnectedComponents_correct G ((2 : ℝ) ^ j)).1 c hc)
          D ((2 : ℝ) ^ j) K (budgetFn c.card)).eval G.compositeOracle).support)
    {E : Sym2 V → ℝ} {broke : Bool} {q : ℕ}
    (hmem : (E, broke, q) ∈ (lblrIteration G D j K budgetFn hsucc).support) :
    IsSubEdgeMap G E ∧
      (∀ u v : V, (G.layer ((2 : ℝ) ^ j)).Adj u v → G.weight s(u, v) < (2 : ℝ) ^ (j + 1) →
        E s(u, v) = G.weight s(u, v)) ∧
      (broke = true → ∀ u v : V, (G.layer ((2 : ℝ) ^ j)).Adj u v →
        E s(u, v) = G.weight s(u, v)) := by
  classical
  rw [lblrIteration_eq, PMF.mem_support_map_iff] at hmem
  obtain ⟨⟨E', q'⟩, hE', heq⟩ := hmem
  cases heq
  obtain ⟨hne, -, hcovV, hcomp⟩ := findConnectedComponents_correct G ((2 : ℝ) ^ j)
  have hthr : (0 : ℝ) < (2 : ℝ) ^ j := by positivity
  obtain ⟨hsub, hcov_lt, hcov_all⟩ :=
    lblrInnerLoop_support_correct G hD hthr budgetFn _ hne hcomp hsucc hE'
  refine ⟨hsub, ?_, ?_⟩
  · intro u v hadj hlt
    obtain ⟨c, hc, hu⟩ := hcovV u
    have hv : v ∈ c := (hcomp c hc u hu v).mpr hadj.reachable
    have hlt' : G.weight s(u, v) < 2 * (2 : ℝ) ^ j := by
      simpa [pow_succ, mul_comm] using hlt
    exact hcov_lt c hc u hu v hv hadj hlt'
  · intro hb u v hadj
    obtain ⟨c, hc, hu⟩ := hcovV u
    have hv : v ∈ c := (hcomp c hc u hu v).mpr hadj.reachable
    have hall : ∀ c' ∈ (findConnectedComponents (V := V) ((2 : ℝ) ^ j)).eval G.compositeOracle,
        isSmallComponent (Fintype.card V) c'.card := of_decide_eq_true hb
    exact hcov_all hall c hc u hu v hv hadj

/-- Inductive invariant of `lblrLoop` (`main.tex:725-734`): executing `remaining` iterations
starting at `jStart` returns a sound sub-edge map covering all edges with weights in
`[2 ^ jStart, 2 ^ (jStart + remaining))`. -/
public theorem lblrLoop_support_correct {V : Type} [Fintype V] [LinearOrder V]
    (G : WeightedSimpleGraph V) {D : ℕ} (hD : 3 ≤ D) (K : ℝ) (budgetFn : ℕ → ℕ)
    (jStart remaining : ℕ)
    (hsucc : ∀ j, jStart ≤ j → j < jStart + remaining →
      ∀ c (hc : c ∈ (findConnectedComponents (V := V) ((2 : ℝ) ^ j)).eval G.compositeOracle),
        ¬ isSmallComponent (Fintype.card V) c.card →
        ∃ E q, (some E, q) ∈
          ((reconstructAttempt c ((findConnectedComponents_correct G ((2 : ℝ) ^ j)).1 c hc)
            D ((2 : ℝ) ^ j) K (budgetFn c.card)).eval G.compositeOracle).support)
    {E : Sym2 V → ℝ} {q : ℕ}
    (hmem : (E, q) ∈ (lblrLoop G D K budgetFn jStart remaining hsucc).support) :
    IsSubEdgeMap G E ∧
      ∀ u v : V, G.graph.Adj u v → (2 : ℝ) ^ jStart ≤ G.weight s(u, v) →
        G.weight s(u, v) < (2 : ℝ) ^ (jStart + remaining) → E s(u, v) = G.weight s(u, v) := by
  induction remaining generalizing jStart E q with
  | zero =>
    rw [lblrLoop_zero, PMF.mem_support_pure_iff, Prod.mk.injEq] at hmem
    obtain ⟨rfl, rfl⟩ := hmem
    refine ⟨isSubEdgeMap_empty G, fun u v _ hge hlt => ?_⟩
    simp only [add_zero] at hlt
    linarith
  | succ r ih =>
    rw [lblrLoop_succ, PMF.mem_support_bind_iff] at hmem
    obtain ⟨⟨E1, broke, q1⟩, hiter, hcont⟩ := hmem
    obtain ⟨hsub1, hcov1, hbrk1⟩ :=
      lblrIteration_support_correct G hD jStart K budgetFn _ hiter
    cases broke with
    | true =>
      simp only [↓reduceIte, PMF.mem_support_pure_iff, Prod.mk.injEq] at hcont
      obtain ⟨rfl, -⟩ := hcont
      refine ⟨hsub1, fun u v hadj hge _ => hbrk1 rfl u v ((G.layer_adj_iff _ _ _).mpr ⟨hadj, hge⟩)⟩
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte, PMF.mem_support_map_iff] at hcont
      obtain ⟨⟨E2, q2⟩, hloop2, heq⟩ := hcont
      cases heq
      obtain ⟨hsub2, hcov2⟩ := ih (jStart + 1) _ hloop2
      refine ⟨isSubEdgeMap_merge hsub1 hsub2, fun u v hadj hge hlt => ?_⟩
      by_cases hmid : G.weight s(u, v) < (2 : ℝ) ^ (jStart + 1)
      · exact mergeEdgeMap_eq_weight_of_left hsub2
          (hcov1 u v ((G.layer_adj_iff _ _ _).mpr ⟨hadj, hge⟩) hmid)
      · push Not at hmid
        have hlt' : G.weight s(u, v) < (2 : ℝ) ^ (jStart + 1 + r) := by
          have : jStart + 1 + r = jStart + (r + 1) := by omega
          rwa [this]
        exact mergeEdgeMap_eq_weight_of_right hsub1 (hcov2 u v hadj hmid hlt')

/-- **Theorem `thm:all` (Main correctness, `main.tex:720-734`)**: For any weighted simple graph `G`
and degree parameter `D ≥ 3` (matching the standing assumption `D ≫ 1` at `main.tex:440`), every
output `(E, q)` in the support of Algorithm 1 (`LBL-R`) equals `G.weight` (recovers all edges and
their exact weights with zero false edges). -/
public theorem lblr_correct {V : Type} [Fintype V] [LinearOrder V]
    (G : WeightedSimpleGraph V) {D : ℕ} (hD : 3 ≤ D) (K : ℝ) (budgetFn : ℕ → ℕ)
    (hsucc : ∀ j ≤ ⌊Real.logb 2 G.maxWeight⌋₊,
      ∀ c (hc : c ∈ (findConnectedComponents (V := V) ((2 : ℝ) ^ j)).eval G.compositeOracle),
        ¬ isSmallComponent (Fintype.card V) c.card →
        ∃ E q, (some E, q) ∈
          ((reconstructAttempt c ((findConnectedComponents_correct G ((2 : ℝ) ^ j)).1 c hc)
            D ((2 : ℝ) ^ j) K (budgetFn c.card)).eval G.compositeOracle).support)
    {E : Sym2 V → ℝ} {q : ℕ}
    (hmem : (E, q) ∈ (lblr G D K budgetFn hsucc).support) :
    E = G.weight := by
  rw [lblr_eq_loop] at hmem
  obtain ⟨hsub, hcov⟩ := lblrLoop_support_correct G hD K budgetFn 0
    (⌊Real.logb 2 G.maxWeight⌋₊ + 1) _ hmem
  refine eq_weight_of_isSubEdgeMap_of_covers hsub fun u v hadj => ?_
  have hge1 : (2 : ℝ) ^ (0 : ℕ) ≤ G.weight s(u, v) := by
    simpa using G.weight_ge_one hadj
  have hle_max : G.weight s(u, v) ≤ G.maxWeight := G.weight_le_maxWeight hadj
  have hmax_pos : 0 < G.maxWeight := lt_of_lt_of_le (G.weight_pos hadj) hle_max
  have hlt_pow : G.maxWeight < (2 : ℝ) ^ (⌊Real.logb 2 G.maxWeight⌋₊ + 1) := by
    have hlog_lt : Real.logb 2 G.maxWeight < ((⌊Real.logb 2 G.maxWeight⌋₊ + 1 : ℕ) : ℝ) := by
      simpa [Nat.cast_add, Nat.cast_one] using Nat.lt_floor_add_one (Real.logb 2 G.maxWeight)
    calc G.maxWeight
        = (2 : ℝ) ^ (Real.logb 2 G.maxWeight) :=
          (Real.rpow_logb (by norm_num : (0 : ℝ) < 2) (by norm_num : (2 : ℝ) ≠ 1) hmax_pos).symm
      _ < (2 : ℝ) ^ (((⌊Real.logb 2 G.maxWeight⌋₊ + 1 : ℕ) : ℝ)) :=
          Real.rpow_lt_rpow_of_exponent_lt (by norm_num : (1 : ℝ) < 2) hlog_lt
      _ = (2 : ℝ) ^ (⌊Real.logb 2 G.maxWeight⌋₊ + 1) := Real.rpow_natCast 2 _
  exact hcov u v hadj hge1 (by simpa using lt_of_le_of_lt hle_max hlt_pow)

/-! ### Lemma `lem:2.4` (`main.tex:987-990, 1002-1023`): Correctness of `NT-RS` and `NT-R` -/

/-- Any walk in `G.layer 1` with total weight exceeding `t ≥ 0` and edge weights `≤ Wmax` admits an
intermediate vertex `b` splitting the walk into prefix `p₁` and suffix `p₂` with
`t < walkLength p₁ ≤ t + Wmax` (`main.tex:1020-1021`). -/
private theorem exists_walk_split_in_Ioc {V : Type} (G : WeightedSimpleGraph V) {Wmax : ℝ}
    (hW : ∀ x y : V, G.graph.Adj x y → G.weight s(x, y) ≤ Wmax) :
    ∀ {x u : V} (p : (G.layer 1).Walk x u) (t : ℝ),
      0 ≤ t → t < SimpleGraph.walkLength G.weight p →
      ∃ (b : V) (p₁ : (G.layer 1).Walk x b) (p₂ : (G.layer 1).Walk b u),
        SimpleGraph.walkLength G.weight p₁ + SimpleGraph.walkLength G.weight p₂ =
          SimpleGraph.walkLength G.weight p ∧
        t < SimpleGraph.walkLength G.weight p₁ ∧
        SimpleGraph.walkLength G.weight p₁ ≤ t + Wmax := by
  intro x u p
  induction p with
  | nil =>
    intro t ht hlt
    simp only [SimpleGraph.walkLength_nil] at hlt
    linarith
  | @cons x y u hadj q ih =>
    intro t ht hlt
    rw [SimpleGraph.walkLength_cons] at hlt
    have hw_le : G.weight s(x, y) ≤ Wmax := hW x y (G.layer_le 1 hadj)
    by_cases hgt : t < G.weight s(x, y)
    · refine ⟨y, Walk.cons hadj Walk.nil, q, ?_, ?_, ?_⟩
      · simp [SimpleGraph.walkLength_cons]
      · simpa [SimpleGraph.walkLength_cons] using hgt
      · simp only [SimpleGraph.walkLength_cons, SimpleGraph.walkLength_nil, add_zero]
        linarith
    · push Not at hgt
      have ht' : 0 ≤ t - G.weight s(x, y) := by linarith
      have hlt' : t - G.weight s(x, y) < SimpleGraph.walkLength G.weight q := by linarith
      obtain ⟨b, q₁, q₂, hsum, hq1_gt, hq1_le⟩ := ih (t - G.weight s(x, y)) ht' hlt'
      refine ⟨b, Walk.cons hadj q₁, q₂, ?_, ?_, ?_⟩
      · rw [SimpleGraph.walkLength_cons, SimpleGraph.walkLength_cons]
        linarith
      · rw [SimpleGraph.walkLength_cons]
        linarith
      · rw [SimpleGraph.walkLength_cons]
        linarith

private theorem ntrs_covers_graph_aux {V : Type} [Fintype V]
    (G : WeightedSimpleGraph V) (hconn : G.graph.Connected) {Wmax : ℝ}
    (hW : ∀ x y : V, G.graph.Adj x y → G.weight s(x, y) ≤ Wmax)
    {A : Finset V} (hAne : A.Nonempty)
    {u v : V} (hadj : G.graph.Adj u v)
    (hle : G.layerDistSet 1 A u ≤ G.layerDistSet 1 A v) :
    ∃ a ∈ A, u ∈ ntExtendedVoronoiCell G A (2 * Wmax) a ∧
      v ∈ ntExtendedVoronoiCell G A (2 * Wmax) a := by
  obtain ⟨a, haA, hau_eq⟩ := G.exists_layerDist_eq_layerDistSet 1 hAne u
  have hreach : ∀ x y : V, (G.layer 1).Reachable x y := by
    intro x y
    rw [G.layer_one]
    exact hconn x y
  have hw : ∀ ⦃x y : V⦄, (G.layer 1).Adj x y → 0 ≤ G.weight s(x, y) :=
    fun _ _ hxy => (G.layer_weight_pos hxy).le
  have hWpos : 0 < Wmax := lt_of_lt_of_le (G.weight_pos hadj) (hW u v hadj)
  have hadj1 : (G.layer 1).Adj u v := by rwa [G.layer_one]
  refine ⟨a, haA, ?_⟩
  by_cases hsmall : SimpleGraph.vertexDist (G.layer 1) G.weight a u ≤ Wmax
  · have hu_ball : u ∈ weightedClosedBall G 1 a (2 * Wmax) := by
      rw [mem_weightedClosedBall_iff, G.layerDist_of_reachable (hreach a u), WithTop.coe_le_coe]
      linarith
    have hv_ball : v ∈ weightedClosedBall G 1 a (2 * Wmax) := by
      rw [mem_weightedClosedBall_iff, G.layerDist_of_reachable (hreach a v), WithTop.coe_le_coe]
      have htri := SimpleGraph.vertexDist_triangle hw (hreach a u) (hreach u v)
      have huv_le := SimpleGraph.vertexDist_adj_le hw hadj1
      linarith [hW u v hadj]
    rw [mem_ntExtendedVoronoiCell_iff, mem_ntExtendedVoronoiCell_iff]
    exact ⟨Or.inl hu_ball, Or.inl hv_ball⟩
  · push Not at hsmall
    obtain ⟨p, -, hp⟩ := SimpleGraph.exists_isPath_walkLength_eq_vertexDist hw (hreach a u)
    obtain ⟨b, p₁, p₂, hsum, hp1_gt, hp1_le⟩ :=
      exists_walk_split_in_Ioc G hW p Wmax hWpos.le (hp ▸ hsmall)
    have hb_ball : b ∈ weightedClosedBall G 1 a (2 * Wmax) := by
      rw [mem_weightedClosedBall_iff, G.layerDist_of_reachable (hreach a b), WithTop.coe_le_coe]
      exact (SimpleGraph.vertexDist_le hw p₁).trans (by linarith)
    have hbu_le : SimpleGraph.vertexDist (G.layer 1) G.weight b u ≤
        SimpleGraph.walkLength G.weight p₂ :=
      SimpleGraph.vertexDist_le hw p₂
    have hbu_lt : SimpleGraph.vertexDist (G.layer 1) G.weight b u <
        SimpleGraph.vertexDist (G.layer 1) G.weight a u := by
      linarith
    have hu_cl : u ∈ voronoiCluster G 1 A b := by
      rw [mem_voronoiCluster_iff, ← hau_eq,
        G.layerDist_of_reachable (hreach b u), G.layerDist_of_reachable (hreach a u),
        WithTop.coe_lt_coe]
      exact hbu_lt
    have hbv_lt : SimpleGraph.vertexDist (G.layer 1) G.weight b v <
        SimpleGraph.vertexDist (G.layer 1) G.weight a u := by
      have htri := SimpleGraph.vertexDist_triangle hw (hreach b u) (hreach u v)
      have huv_le := SimpleGraph.vertexDist_adj_le hw hadj1
      linarith [hW u v hadj]
    have hv_cl : v ∈ voronoiCluster G 1 A b := by
      rw [mem_voronoiCluster_iff]
      have hlt_au : G.layerDist 1 b v < G.layerDist 1 a u := by
        rw [G.layerDist_of_reachable (hreach b v), G.layerDist_of_reachable (hreach a u),
          WithTop.coe_lt_coe]
        exact hbv_lt
      exact lt_of_lt_of_le (by rwa [hau_eq] at hlt_au) hle
    rw [mem_ntExtendedVoronoiCell_iff, mem_ntExtendedVoronoiCell_iff]
    exact ⟨Or.inr ⟨b, hb_ball, hu_cl⟩, Or.inr ⟨b, hb_ball, hv_cl⟩⟩

/-- **Lemma `lem:2.4` (`main.tex:987-990, 1002-1023`)**: For any connected weighted graph `G` with
all edge weights at most `Wmax` and any nonempty center set `A ⊆ V`, every edge `uv` of `G` has
both endpoints in some no-threshold extended Voronoi cell `D_a = B̄(a, 2 Wmax) ∪ ⋃ C(b)` (`a ∈ A`),
i.e., `G ⊆ ⋃_{a ∈ A} G[D_a]`. -/
public theorem ntrs_covers_graph {V : Type} [Fintype V]
    (G : WeightedSimpleGraph V) (hconn : G.graph.Connected) {Wmax : ℝ}
    (hW : ∀ x y : V, G.graph.Adj x y → G.weight s(x, y) ≤ Wmax)
    {A : Finset V} (hAne : A.Nonempty) {u v : V} (hadj : G.graph.Adj u v) :
    ∃ a ∈ A, u ∈ ntExtendedVoronoiCell G A (2 * Wmax) a ∧
      v ∈ ntExtendedVoronoiCell G A (2 * Wmax) a := by
  rcases le_total (G.layerDistSet 1 A u) (G.layerDistSet 1 A v) with hle | hle
  · exact ntrs_covers_graph_aux G hconn hW hAne hadj hle
  · obtain ⟨a, haA, hvD, huD⟩ := ntrs_covers_graph_aux G hconn hW hAne hadj.symm hle
    exact ⟨a, haA, huD, hvD⟩

/-- Helper showing `ntBallBound D Wmax ≥ 7` whenever `2 ≤ D` and `1 ≤ Wmax`. -/
public theorem ntBallBound_ge_seven {D : ℕ} {Wmax : ℝ} (hD : 2 ≤ D) (hW : 1 ≤ Wmax) :
    7 ≤ ntBallBound D Wmax := by
  rw [ntBallBound_eq_sum]
  have h2 : 2 ≤ ⌊2 * Wmax⌋₊ := Nat.le_floor (by norm_num; linarith)
  have hsub : Finset.range 3 ⊆ Finset.range (⌊2 * Wmax⌋₊ + 1) :=
    Finset.range_mono (by omega)
  have hsum := Finset.sum_le_sum_of_subset (f := fun i => D ^ i) hsub
  have h3 : ∑ i ∈ Finset.range 3, D ^ i = 1 + D + D ^ 2 := by
    simp [Finset.sum_range_succ]
  have hD2 : 4 ≤ D ^ 2 := by nlinarith
  omega

/-- Helper showing `5 ≤ √(b * n) ∨ n ≤ √(b * n)` whenever `7 ≤ b` and `1 ≤ n`. -/
public theorem ntrs_s_cond {b n : ℕ} (hb : 7 ≤ b) (hn : 1 ≤ n) :
    5 ≤ Real.sqrt ((b : ℝ) * (n : ℝ)) ∨ (n : ℝ) ≤ Real.sqrt ((b : ℝ) * (n : ℝ)) := by
  by_cases h4 : 4 ≤ n
  · left
    have h25 : (25 : ℝ) ≤ (b : ℝ) * (n : ℝ) := by
      have hb' : (7 : ℝ) ≤ (b : ℝ) := by exact_mod_cast hb
      have hn' : (4 : ℝ) ≤ (n : ℝ) := by exact_mod_cast h4
      nlinarith
    calc (5 : ℝ) = Real.sqrt ((5 : ℝ) ^ 2) := (Real.sqrt_sq (by norm_num)).symm
      _ = Real.sqrt 25 := by norm_num
      _ ≤ Real.sqrt ((b : ℝ) * (n : ℝ)) := Real.sqrt_le_sqrt h25
  · right
    have hle : n ≤ b := by omega
    have hsq : (n : ℝ) ^ 2 ≤ (b : ℝ) * (n : ℝ) := by
      have hle' : (n : ℝ) ≤ (b : ℝ) := by exact_mod_cast hle
      have hn0 : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
      nlinarith
    calc (n : ℝ) = Real.sqrt ((n : ℝ) ^ 2) := (Real.sqrt_sq (Nat.cast_nonneg n)).symm
      _ ≤ Real.sqrt ((b : ℝ) * (n : ℝ)) := Real.sqrt_le_sqrt hsq

/-- `ntrsCells` reconstructs `G.weight` exactly from any valid `ESTIMATED-CENTERS` output. -/
public theorem eval_ntrsCells_eq_weight {V : Type} [Fintype V] [LinearOrder V]
    (G : WeightedSimpleGraph V) (hconn : G.graph.Connected) {Wmax : ℝ}
    (hW : ∀ x y : V, G.graph.Adj x y → G.weight s(x, y) ≤ Wmax)
    {out : EstimatedCentersOutput V} (hAne : out.centers.Nonempty)
    (hdA : ∀ v : V, out.distSet v = G.layerDistSet 1 out.centers v)
    (hdt : ∀ a ∈ out.centers, ∀ v : V, out.distTable a v = G.layerDist 1 a v) :
    (ntrsCells Wmax out).eval G.noThresholdOracle = G.weight := by
  classical
  obtain ⟨hsub, hcov⟩ := eval_ntrsCells_spec G Wmax out
  refine eq_weight_of_isSubEdgeMap_of_covers hsub fun u v hadj => ?_
  obtain ⟨a, haA, huD, hvD⟩ := ntrs_covers_graph G hconn hW hAne hadj
  have hBa : Finset.univ.filter (fun v => out.distTable a v ≤ (2 * Wmax : WithTop ℝ)) =
      weightedClosedBall G 1 a (2 * Wmax) := by
    ext x
    rw [Finset.mem_filter, mem_weightedClosedBall_iff, hdt a haA x]
    simp
  have hmem_cell : ∀ x : V, x ∈ ntExtendedVoronoiCell G out.centers (2 * Wmax) a →
      x ∈ Finset.univ.filter (fun v => out.distTable a v ≤ (2 * Wmax : WithTop ℝ)) ∪
        (Finset.univ.filter (fun v => out.distTable a v ≤ (2 * Wmax : WithTop ℝ))).biUnion
          (fun b => Finset.univ.filter (fun v =>
            (queryDistFromSet NoThresholdQuery.dist
              (Finset.univ.filter (fun v => out.distTable a v ≤ (2 * Wmax : WithTop ℝ)))
              Finset.univ).eval G.noThresholdOracle b v < out.distSet v)) := by
    intro x hxD
    rw [mem_ntExtendedVoronoiCell_iff] at hxD
    rw [hBa]
    simp only [Finset.mem_union, Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and]
    rcases hxD with hxB | ⟨b, hbB, hxC⟩
    · exact Or.inl hxB
    · right
      refine ⟨b, hbB, ?_⟩
      rw [eval_queryDistFromSet _ _ _ _ b hbB x (Finset.mem_univ x), G.noThresholdOracle_dist,
        hdA x]
      exact (mem_voronoiCluster_iff G 1 out.centers b x).mp hxC
  exact hcov a haA u (hmem_cell u huD) v (hmem_cell v hvD) hadj

/-- **Correctness of `NT-R` (§A.2, `main.tex:983-990`)**: For any connected weighted graph `G`
with `D ≥ 2` and `Wmax ≥ 1` upper-bounding all edge weights, every output `(E, q)` in the support
of `NT-R` equals `G.weight`. -/
public theorem ntr_correct {V : Type} [Fintype V] [LinearOrder V] [Nonempty V]
    (G : WeightedSimpleGraph V) (hconn : G.graph.Connected)
    {D Q : ℕ} (hD : 2 ≤ D) {Wmax K : ℝ} (hW1 : 1 ≤ Wmax)
    (hW : ∀ x y : V, G.graph.Adj x y → G.weight s(x, y) ≤ Wmax)
    (hsucc : ∃ E q, (some E, q) ∈
      ((ntrAttempt (V := V) D Wmax K Q).eval G.noThresholdOracle).support)
    {E : Sym2 V → ℝ} {q : ℕ}
    (hmem : (E, q) ∈ (ntr G D Wmax K Q hsucc).support) :
    E = G.weight := by
  obtain ⟨q', hq'⟩ := ntr_support_mem_attempt G D Wmax K Q hsucc hmem
  rw [eval_ntrAttempt, PMF.mem_support_map_iff] at hq'
  obtain ⟨⟨o, q1⟩, ho, heq⟩ := hq'
  cases o with
  | none => simp at heq
  | some o' =>
    cases o' with
    | none => simp at heq
    | some E' =>
      simp only [Option.join_some, Prod.mk.injEq, Option.some.injEq] at heq
      obtain ⟨rfl, rfl⟩ := heq
      have hsub := (RandFreeM.truncate_some_mem_support G.noThresholdOracle Q _ ho).1
      rw [eval_ntrs, PMF.mem_support_bind_iff] at hsub
      obtain ⟨⟨res, q2⟩, hres, hcont⟩ := hsub
      cases res with
      | none => simp at hcont
      | some out =>
        simp only [PMF.mem_support_pure_iff, Prod.mk.injEq, Option.some.injEq] at hcont
        obtain ⟨rfl, -⟩ := hcont
        have hreach : ∀ u ∈ (Finset.univ : Finset V), ∀ v ∈ (Finset.univ : Finset V),
            (G.layer 1).Reachable u v := by
          intro u _ v _
          rw [G.layer_one]
          exact hconn u v
        have hs : 5 ≤ Real.sqrt ((ntBallBound D Wmax : ℝ) * (Fintype.card V : ℝ)) ∨
            ((Finset.univ : Finset V).card : ℝ) ≤
              Real.sqrt ((ntBallBound D Wmax : ℝ) * (Fintype.card V : ℝ)) := by
          simpa [Finset.card_univ] using
            ntrs_s_cond (ntBallBound_ge_seven hD hW1) Fintype.card_pos
        obtain ⟨-, hAne, hdA, hdt⟩ :=
          estimatedCenters_support_spec NoThresholdQuery.dist G.noThresholdOracle G 1
            (fun u v => G.noThresholdOracle_dist u v) Finset.univ Finset.univ_nonempty
            (Real.sqrt ((ntBallBound D Wmax : ℝ) * (Fintype.card V : ℝ))) K hs hreach hres
        exact eval_ntrsCells_eq_weight G hconn hW hAne
          (fun v => hdA v (Finset.mem_univ v))
          (fun a ha v => hdt a ha v (Finset.mem_univ v))

end Papers.arxiv_2511_14882
