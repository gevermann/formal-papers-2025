module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: V. Manuilov, "Paths in graphs: bounded
   geometry and property A", arXiv:2511.15855, https://arxiv.org/abs/2511.15855. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2511_15855.BoundedGeometry
public import Papers.arxiv_2511_15855.ExamplesGraphs
public import Papers.arxiv_2511_15855.ExamplesNowak
public import Papers.arxiv_2511_15855.HammingObstacles
public import Papers.arxiv_2511_15855.LoopSpace
public import Papers.arxiv_2511_15855.PathMetric
public import Papers.arxiv_2511_15855.PropertyA

/-!
# Concluding Remarks (Theorem 12 and Concrete $L(\Gamma)$ Examples) for `arXiv:2511.15855`

Formalization of Section 7, items 1 and 2 of V. Manuilov, *Paths in graphs: bounded geometry and
property A* (`arXiv:2511.15855`), proved under standard Lean axioms:

1. **Theorem 12 (Section 7, item 1)**:
   * `exists_boundedGeometry_not_hasPropertyA_of_not_hasBoundedGeometry_of_boundedDegree`:
     for a rooted loopless graph $\Gamma$ with controlled cycles and uniformly bounded vertex
     degrees, if $P(\Gamma)$ fails bounded geometry then $P(\Gamma)$ contains a subset $W$ of
     bounded geometry without Yu's property $\mathrm{A}$.
   * `exists_boundedGeometry_not_hasPropertyA_of_not_hasBoundedGeometry_of_cactus`: the same
     conclusion for any loopless cactus graph without any vertex-degree bound.
   * Concrete instantiation on Example 5 (`gammaKL id 2`):
     `exists_gammaKL_id_two_pathCoarseUnionData`, `gammaKL_id_two_not_hasBoundedGeometry`, and
     `gammaKL_id_two_exists_boundedGeometry_not_hasPropertyA`.
2. **Concrete Remark 2 ($L(\Gamma)$) Instantiations on Cactus Graphs**:
   * On $\Gamma_{\mathrm{id}, 2}$ (`example5Graph`):
     `gammaKL_id_two_orientedLoopSpace_not_hasBoundedGeometry`,
     `gammaKL_id_two_orientedLoopSpace_not_hasPropertyA`,
     `gammaKL_id_two_orientedLoopSpace_not_satisfiesHigsonRoe`, and
     `gammaKL_id_two_orientedLoopSpace_exists_boundedGeometry_not_hasPropertyA`.
   * On $\Gamma_{i \mapsto i^2, 2}$:
     `gammaKL_sq_two_orientedLoopSpace_hasBoundedGeometry`,
     `gammaKL_sq_two_orientedLoopSpace_hasPropertyA`, and
     `gammaKL_sq_two_orientedLoopSpace_satisfiesHigsonRoe`.
-/

public section

namespace Papers.arxiv_2511_15855

open scoped symmDiff ENNReal Graph

variable {V E : Type*}

/-! ## Section 1: Theorem 12 — Bounded-Geometry Non-Property-A Subspaces -/

section Theorem12

/-- **Theorem 12** (Section 7, item 1): let $\Gamma$ be a rooted loopless graph with controlled
cycles and uniformly bounded vertex degrees. If $P(\Gamma)$ does not have bounded geometry, then
$P(\Gamma)$ contains a subset $W \subseteq P(\Gamma)$ of bounded geometry without Yu's
property $\mathrm{A}$. -/
theorem exists_boundedGeometry_not_hasPropertyA_of_not_hasBoundedGeometry_of_boundedDegree
    [DecidableEq E] {G : Graph V E} [G.Loopless] (hG : HasControlledCycles G)
    (hdeg : HasUniformlyBoundedDegree G) {v₀ : V} (D : PathCoarseUnionData G v₀)
    [DecidableEq (PathSpace D)]
    (hnotBG : ¬ @HasBoundedGeometry (PathSpace D) (PathSpace.metricSpace D).toPseudoMetricSpace) :
    ∃ W : Set (PathSpace D),
      @HasBoundedGeometry W (@Subtype.pseudoMetricSpace (PathSpace D)
        (PathSpace.metricSpace D).toPseudoMetricSpace (· ∈ W)) ∧
      ¬ @HasPropertyA W (@Subtype.pseudoMetricSpace (PathSpace D)
        (PathSpace.metricSpace D).toPseudoMetricSpace (· ∈ W)) _ := by
  let _ : MetricSpace (PathSpace D) := PathSpace.metricSpace D
  obtain ⟨n, hn, f, hf_low, hf_up⟩ :=
    exists_hammingCube_embeddings_of_not_hasBoundedGeometry_of_boundedDegree hG hdeg D hnotBG
  exact exists_boundedGeometry_not_hasPropertyA_of_hammingCube_embeddings hn f hf_low hf_up

/-- **Theorem 12 (cactus variant)** (Section 7, item 1): for any rooted loopless cactus graph
$\Gamma$ (with no vertex-degree bound), if $P(\Gamma)$ does not have bounded geometry, then
$P(\Gamma)$ contains a subset $W \subseteq P(\Gamma)$ of bounded geometry without Yu's
property $\mathrm{A}$. -/
theorem exists_boundedGeometry_not_hasPropertyA_of_not_hasBoundedGeometry_of_cactus
    [DecidableEq E] {G : Graph V E} [G.Loopless] (hG : IsCactusGraph G) {v₀ : V}
    (D : PathCoarseUnionData G v₀) [DecidableEq (PathSpace D)]
    (hnotBG : ¬ @HasBoundedGeometry (PathSpace D) (PathSpace.metricSpace D).toPseudoMetricSpace) :
    ∃ W : Set (PathSpace D),
      @HasBoundedGeometry W (@Subtype.pseudoMetricSpace (PathSpace D)
        (PathSpace.metricSpace D).toPseudoMetricSpace (· ∈ W)) ∧
      ¬ @HasPropertyA W (@Subtype.pseudoMetricSpace (PathSpace D)
        (PathSpace.metricSpace D).toPseudoMetricSpace (· ∈ W)) _ := by
  let _ : MetricSpace (PathSpace D) := PathSpace.metricSpace D
  obtain ⟨n, hn, f, hf_low, hf_up⟩ :=
    exists_hammingCube_embeddings_of_not_hasBoundedGeometry_of_cactus hG D hnotBG
  exact exists_boundedGeometry_not_hasPropertyA_of_hammingCube_embeddings hn f hf_low hf_up

private lemma cut_mem_gammaKL_id_two (n : ℕ) : GammaKLVert.cut n ∈ (gammaKL id 2).vertexSet := by
  have h := (gammaKL_isLink_step id 2 n 0 ⟨0, by simp⟩).left_mem
  rwa [gammaKLBranchVert_zero] at h

/-- The graph $\Gamma_{\mathrm{id}, 2}$ (Example 5) admits path coarse union data at `cut 0`. -/
theorem exists_gammaKL_id_two_pathCoarseUnionData :
    Nonempty (PathCoarseUnionData (gammaKL id 2) (.cut 0)) :=
  exists_pathCoarseUnionData (gammaKL_connected strictMono_id (l := 2) le_rfl)
    (cut_mem_gammaKL_id_two 0)

/-- The path space $P(\Gamma_{\mathrm{id}, 2})$ does not have bounded geometry. -/
theorem gammaKL_id_two_not_hasBoundedGeometry (D : PathCoarseUnionData (gammaKL id 2) (.cut 0)) :
    ¬ @HasBoundedGeometry (PathSpace D)
      (PathSpace.metricSpace D).toPseudoMetricSpace := fun hBG ↦ by
  obtain ⟨m, hm⟩ := cyclesLeIntersecting_bounded_of_hasBoundedGeometry
    (gammaKL_hasControlledCycles strictMono_id (l := 2) le_rfl) D hBG 2
  obtain ⟨γ, _, hge⟩ := gammaKL_exists_path_intersecting_many_cycles (l := 2) le_rfl (m + 1)
  have hle := (hm ⟨.cut (m + 1), cut_mem_gammaKL_id_two (m + 1)⟩ γ).2
  rw [cyclesLeIntersecting_def] at hle; omega

/-- Concrete instantiation of Theorem 12 on $\Gamma_{\mathrm{id}, 2}$ (Example 5):
$P(\Gamma_{\mathrm{id}, 2})$ contains a subset of bounded geometry without Yu's
property $\mathrm{A}$. -/
theorem gammaKL_id_two_exists_boundedGeometry_not_hasPropertyA
    (D : PathCoarseUnionData (gammaKL id 2) (.cut 0)) [DecidableEq (PathSpace D)] :
    ∃ W : Set (PathSpace D),
      @HasBoundedGeometry W (@Subtype.pseudoMetricSpace (PathSpace D)
        (PathSpace.metricSpace D).toPseudoMetricSpace (· ∈ W)) ∧
      ¬ @HasPropertyA W (@Subtype.pseudoMetricSpace (PathSpace D)
        (PathSpace.metricSpace D).toPseudoMetricSpace (· ∈ W)) _ :=
  exists_boundedGeometry_not_hasPropertyA_of_not_hasBoundedGeometry_of_boundedDegree
    (gammaKL_hasControlledCycles strictMono_id (l := 2) le_rfl)
    (gammaKL_hasUniformlyBoundedDegree strictMono_id (l := 2) le_rfl)
    D (gammaKL_id_two_not_hasBoundedGeometry D)

end Theorem12

/-! ## Section 2: Concrete $L(\Gamma)$ Instantiations on Cactus Graphs -/

section ConcreteOrientedLoopSpaces

private def gammaKLIdBranchPath (j : Fin 2) :
    ∀ m : ℕ, (gammaKL id 2).Walk (.cut 0) (.cut m)
  | 0 => Graph.Walk.nil
  | m + 1 =>
    (gammaKLIdBranchPath j m).append
      (Graph.Walk.cons (.step m j ⟨0, by simp⟩) (gammaKL_isLink_id 2 m j) Graph.Walk.nil)

private lemma mem_edges_gammaKLIdBranchPath_iff (j : Fin 2) (m : ℕ) (e : GammaKLEdge id 2) :
    e ∈ (gammaKLIdBranchPath j m).edges ↔ ∃ (i : ℕ), i < m ∧ e = .step i j ⟨0, by simp⟩ := by
  induction m with
  | zero => simp [gammaKLIdBranchPath]
  | succ m ih =>
    simp only [gammaKLIdBranchPath, Graph.Walk.edges_append, Graph.Walk.edges_cons,
      Graph.Walk.edges_nil, List.mem_append, List.mem_singleton, ih]
    constructor
    · rintro (⟨i, hi, rfl⟩ | rfl)
      · exact ⟨i, by omega, rfl⟩
      · exact ⟨m, Nat.lt_succ_self m, rfl⟩
    · rintro ⟨i, hi, rfl⟩
      by_cases him : i < m
      · exact Or.inl ⟨i, him, rfl⟩
      · have hEq : i = m := by omega
        subst hEq; exact Or.inr rfl

private lemma gammaKLIdBranchPath_nodup (j : Fin 2) (m : ℕ) :
    (gammaKLIdBranchPath j m).edges.Nodup := by
  induction m with
  | zero => simp [gammaKLIdBranchPath]
  | succ m ih =>
    rw [gammaKLIdBranchPath, Graph.Walk.edges_append, Graph.Walk.edges_cons,
      Graph.Walk.edges_nil, List.nodup_append]
    refine ⟨ih, List.nodup_singleton _, fun a ha b hb hEq ↦ ?_⟩
    rw [List.mem_singleton] at hb
    subst hb; subst hEq
    obtain ⟨i, hi, heq⟩ := (mem_edges_gammaKLIdBranchPath_iff j m _).mp ha
    cases heq; omega

private lemma gammaKL_id_two_isCactus : IsCactusGraph (gammaKL id 2) :=
  (gammaKL_isCactusGraph_iff strictMono_id le_rfl).mpr rfl

private lemma gammaKL_sq_two_isCactus : IsCactusGraph (gammaKL (fun i ↦ i ^ 2) 2) :=
  (gammaKL_isCactusGraph_iff strictMono_sq le_rfl).mpr rfl

/-- The oriented loop space $L(\Gamma_{\mathrm{id}, 2})$ based at `cut 0` does not have
bounded geometry: the closed trail traversing branch `0` from `cut 0` to `cut (m + 1)` and
returning along branch `1` touches `m + 1` distinct $2$-cycles. -/
theorem gammaKL_id_two_orientedLoopSpace_not_hasBoundedGeometry :
    ¬ @HasBoundedGeometry (OrientedLoopSpace (gammaKL id 2) (.cut 0))
      (OrientedLoopSpace.metricSpace (gammaKL id 2) (.cut 0)).toPseudoMetricSpace := fun hBG ↦ by
  obtain ⟨m, hm⟩ :=
    (orientedLoopSpace_hasBoundedGeometry_iff_of_cactus gammaKL_id_two_isCactus).mp hBG 2
  let p₀ := gammaKLIdBranchPath 0 (m + 1)
  let p₁ := gammaKLIdBranchPath 1 (m + 1)
  let w : (gammaKL id 2).Walk (.cut 0) (.cut 0) := p₀.append p₁.reverse
  have hw : w.IsTrail := by
    rw [Graph.Walk.isTrail_def, Graph.Walk.edges_append, Graph.Walk.edges_reverse,
      List.nodup_append]
    refine ⟨gammaKLIdBranchPath_nodup 0 (m + 1),
      List.nodup_reverse.mpr (gammaKLIdBranchPath_nodup 1 (m + 1)), fun a ha b hb hEq ↦ ?_⟩
    subst hEq
    rw [List.mem_reverse] at hb
    obtain ⟨i₀, _, h0⟩ := (mem_edges_gammaKLIdBranchPath_iff 0 (m + 1) a).mp ha
    obtain ⟨i₁, _, h1⟩ := (mem_edges_gammaKLIdBranchPath_iff 1 (m + 1) a).mp hb
    rw [h0] at h1
    cases h1
  let S : OrientedLoopSpace (gammaKL id 2) (.cut 0) := orientedLoopOfTrail w hw
  have hC_cyc : ∀ i : Fin (m + 1),
      IsCycleEdgeFinset (gammaKL id 2)
        (gammaKLBranchEdges id 2 i.1 0 ∪ gammaKLBranchEdges id 2 i.1 1) := fun i ↦
    gammaKL_isCycle_two_branches strictMono_id i.1 (by decide : (0 : Fin 2) ≠ 1)
  let C : Fin (m + 1) → Finset (GammaKLEdge id 2) :=
    fun i ↦ gammaKLBranchEdges id 2 i.1 0 ∪ gammaKLBranchEdges id 2 i.1 1
  have hC_inj : Function.Injective C := by
    intro i j hEq
    have hmem : GammaKLEdge.step i.1 0 ⟨0, by simp⟩ ∈ C j := by
      rw [← hEq]
      exact Finset.mem_union_left _
        ((mem_gammaKLBranchEdges_iff id 2 i.1 0 _).mpr ⟨⟨0, by simp⟩, rfl⟩)
    rcases Finset.mem_union.mp hmem with h0 | h1
    · obtain ⟨_, h⟩ := (mem_gammaKLBranchEdges_iff id 2 j.1 0 _).mp h0
      injection h with h1; exact Fin.ext h1
    · obtain ⟨_, h⟩ := (mem_gammaKLBranchEdges_iff id 2 j.1 1 _).mp h1
      injection h with _ h2; exact absurd h2 (by decide)
  have hC_card : ∀ i : Fin (m + 1), (C i).card ≤ 2 := fun i ↦ by
    dsimp only [C]
    calc (gammaKLBranchEdges id 2 i.1 0 ∪ gammaKLBranchEdges id 2 i.1 1).card
        ≤ (gammaKLBranchEdges id 2 i.1 0).card + (gammaKLBranchEdges id 2 i.1 1).card :=
          Finset.card_union_le _ _
      _ = 2 := by rw [card_gammaKLBranchEdges, card_gammaKLBranchEdges]; simp
  have hC_touch : ∀ i : Fin (m + 1),
      loopTouchesCycle (gammaKL id 2) (.cut 0) S (C i) := fun i ↦ by
    have heS : GammaKLEdge.step i.1 0 ⟨0, by simp⟩ ∈ loopUndirectedEdges S := by
      rw [loopUndirectedEdges_eq_walkEdgeFinset (S := S) (w := w)
        (orientedLoopOfTrail_val w hw).symm, mem_walkEdgeFinset_iff,
        Graph.Walk.edges_append, List.mem_append]
      exact Or.inl ((mem_edges_gammaKLIdBranchPath_iff 0 (m + 1) _).mpr ⟨i.1, i.2, rfl⟩)
    obtain ⟨d, hdS, hde⟩ := (mem_loopUndirectedEdges_iff S _).mp heS
    have hlink := gammaKL_isLink_id 2 i.1 0
    refine loopTouchesCycle_iff.mpr ⟨.cut i.1, hlink.left_mem,
      ⟨.step i.1 0 ⟨0, by simp⟩,
        Finset.mem_union_left _ ((mem_gammaKLBranchEdges_iff id 2 i.1 0 _).mpr ⟨⟨0, by simp⟩, rfl⟩),
        hlink.inc_left⟩,
      Or.inr ⟨d, hdS, hde.symm ▸ hlink.inc_left⟩⟩
  let CycS : Set (Finset (GammaKLEdge id 2)) :=
    {D | IsCycleEdgeFinset (gammaKL id 2) D ∧ D.card ≤ 2 ∧
      loopTouchesCycle (gammaKL id 2) (.cut 0) S D}
  have hsub : ((Finset.univ.image C : Finset _) : Set _) ⊆ CycS := by
    intro D hD
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hD)
    exact ⟨hC_cyc i, hC_card i, hC_touch i⟩
  obtain ⟨hfin, hle⟩ := hm S
  have hcard : m + 1 ≤ CycS.ncard := by
    calc m + 1 = (Finset.univ.image C).card := by
          rw [Finset.card_image_of_injective _ hC_inj, Finset.card_fin]
      _ = ((Finset.univ.image C : Finset _) : Set _).ncard := (Set.ncard_coe_finset _).symm
      _ ≤ CycS.ncard := Set.ncard_le_ncard hsub hfin
  dsimp only [CycS] at hcard
  omega

/-- The oriented loop space $L(\Gamma_{\mathrm{id}, 2})$ does not have Yu's property
$\mathrm{A}$. -/
theorem gammaKL_id_two_orientedLoopSpace_not_hasPropertyA :
    ¬ @HasPropertyA (OrientedLoopSpace (gammaKL id 2) (.cut 0))
      (OrientedLoopSpace.metricSpace (gammaKL id 2) (.cut 0)).toPseudoMetricSpace _ := fun hA ↦
  gammaKL_id_two_orientedLoopSpace_not_hasBoundedGeometry
    ((orientedLoopSpace_hasBoundedGeometry_iff_hasPropertyA_of_cactus
      gammaKL_id_two_isCactus).mpr hA)

/-- The oriented loop space $L(\Gamma_{\mathrm{id}, 2})$ fails the Higson–Roe condition. -/
theorem gammaKL_id_two_orientedLoopSpace_not_satisfiesHigsonRoe :
    ¬ @SatisfiesHigsonRoe (OrientedLoopSpace (gammaKL id 2) (.cut 0))
      (OrientedLoopSpace.metricSpace (gammaKL id 2) (.cut 0)).toPseudoMetricSpace := fun hHR ↦
  gammaKL_id_two_orientedLoopSpace_not_hasBoundedGeometry
    ((orientedLoopSpace_hasBoundedGeometry_iff_satisfiesHigsonRoe_of_cactus
      gammaKL_id_two_isCactus).mpr hHR)

/-- Concrete instantiation of Theorem 12 for $L(\Gamma_{\mathrm{id}, 2})$: the oriented loop space
contains a subset of bounded geometry without Yu's property $\mathrm{A}$. -/
theorem gammaKL_id_two_orientedLoopSpace_exists_boundedGeometry_not_hasPropertyA :
    ∃ W : Set (OrientedLoopSpace (gammaKL id 2) (.cut 0)),
      @HasBoundedGeometry W
        (@Subtype.pseudoMetricSpace (OrientedLoopSpace (gammaKL id 2) (.cut 0))
          (OrientedLoopSpace.metricSpace (gammaKL id 2) (.cut 0)).toPseudoMetricSpace (· ∈ W)) ∧
      ¬ @HasPropertyA W
        (@Subtype.pseudoMetricSpace (OrientedLoopSpace (gammaKL id 2) (.cut 0))
          (OrientedLoopSpace.metricSpace (gammaKL id 2) (.cut 0)).toPseudoMetricSpace (· ∈ W))
        (@Subtype.instDecidableEq (OrientedLoopSpace (gammaKL id 2) (.cut 0))
          (· ∈ W) inferInstance) :=
  orientedLoopSpace_exists_boundedGeometry_not_hasPropertyA_of_cactus
    gammaKL_id_two_isCactus gammaKL_id_two_orientedLoopSpace_not_hasBoundedGeometry

/-- The oriented loop space $L(\Gamma_{i \mapsto i^2, 2})$ based at `cut 0` has bounded geometry,
since $\Gamma_{i \mapsto i^2, 2}$ is a cactus graph with only finitely many cycles of length
$\le n$ for every $n \in \mathbb{N}$. -/
theorem gammaKL_sq_two_orientedLoopSpace_hasBoundedGeometry :
    @HasBoundedGeometry (OrientedLoopSpace (gammaKL (fun i ↦ i ^ 2) 2) (.cut 0))
      (OrientedLoopSpace.metricSpace (gammaKL (fun i ↦ i ^ 2) 2) (.cut 0)).toPseudoMetricSpace := by
  rw [orientedLoopSpace_hasBoundedGeometry_iff_of_cactus gammaKL_sq_two_isCactus]
  intro n
  have hfin := gammaKL_cycles_le_finite (l := 2) strictMono_sq tendsto_sq_succ_sub n
  refine ⟨{C : Finset (GammaKLEdge (fun i ↦ i ^ 2) 2) |
    IsCycleEdgeFinset (gammaKL (fun i ↦ i ^ 2) 2) C ∧ C.card ≤ n}.ncard, fun S ↦ ?_⟩
  have hsub : {C : Finset (GammaKLEdge (fun i ↦ i ^ 2) 2) |
      IsCycleEdgeFinset (gammaKL (fun i ↦ i ^ 2) 2) C ∧ C.card ≤ n ∧
      loopTouchesCycle (gammaKL (fun i ↦ i ^ 2) 2) (.cut 0) S C} ⊆
      {C : Finset (GammaKLEdge (fun i ↦ i ^ 2) 2) |
        IsCycleEdgeFinset (gammaKL (fun i ↦ i ^ 2) 2) C ∧ C.card ≤ n} :=
    fun _ h ↦ ⟨h.1, h.2.1⟩
  exact ⟨hfin.subset hsub, Set.ncard_le_ncard hsub hfin⟩

/-- The oriented loop space $L(\Gamma_{i \mapsto i^2, 2})$ has Yu's property $\mathrm{A}$. -/
theorem gammaKL_sq_two_orientedLoopSpace_hasPropertyA :
    @HasPropertyA (OrientedLoopSpace (gammaKL (fun i ↦ i ^ 2) 2) (.cut 0))
      (OrientedLoopSpace.metricSpace (gammaKL (fun i ↦ i ^ 2) 2) (.cut 0)).toPseudoMetricSpace _ :=
  (orientedLoopSpace_hasBoundedGeometry_iff_hasPropertyA_of_cactus gammaKL_sq_two_isCactus).mp
    gammaKL_sq_two_orientedLoopSpace_hasBoundedGeometry

/-- The oriented loop space $L(\Gamma_{i \mapsto i^2, 2})$ satisfies the Higson–Roe condition. -/
theorem gammaKL_sq_two_orientedLoopSpace_satisfiesHigsonRoe :
    @SatisfiesHigsonRoe (OrientedLoopSpace (gammaKL (fun i ↦ i ^ 2) 2) (.cut 0))
      (OrientedLoopSpace.metricSpace (gammaKL (fun i ↦ i ^ 2) 2) (.cut 0)).toPseudoMetricSpace :=
  (orientedLoopSpace_hasBoundedGeometry_iff_satisfiesHigsonRoe_of_cactus
    gammaKL_sq_two_isCactus).mp gammaKL_sq_two_orientedLoopSpace_hasBoundedGeometry

end ConcreteOrientedLoopSpaces

end Papers.arxiv_2511_15855
