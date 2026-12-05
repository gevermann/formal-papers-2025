module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yacine Mokhtari, "A Heuristic Alternating
   Direction Method of Multipliers Framework for Distributed and Centralized Tree-Constrained
   Optimization: Applications to Hop-Constrained Spanning Tree Multicommodity Flow Design",
   arXiv:2508.11078 (2026-03-08), https://arxiv.org/abs/2508.11078. Original paper copyright (c)
   2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements, formulations, and proofs translated and formalized in
   Lean 4; no endorsement by the original author is implied. See
   Papers/arxiv_2508_11078/README.md.
-/

public import Papers.arxiv_2508_11078.ArborescenceProjection
public import Papers.arxiv_2508_11078.SpanningTreePolytope

import Mathlib.Tactic.Positivity

/-!
# Distributed Consensus ADMM, Lagrangian Derivation, and Tree Subproblem Equivalences

This module formalizes the distributed consensus Alternating Direction Method of Multipliers
(ADMM) algorithm, the Appendix augmented Lagrangian derivation and dual elimination, and the
spanning-tree / rooted-arborescence subproblem equivalences from Yacine Mokhtari, *A Heuristic
Alternating Direction Method of Multipliers Framework for Distributed and Centralized
Tree-Constrained Optimization: Applications to Hop-Constrained Spanning Tree Multicommodity Flow
Design* (`arXiv:2508.11078`, `interacttfssample.tex`).

## Main declarations

* `Papers.arxiv_2508_11078.outNeighborFinset`, `Papers.arxiv_2508_11078.inNeighborFinset`,
  `Papers.arxiv_2508_11078.DArc`, `Papers.arxiv_2508_11078.incidentSum_eq_union_of_isOriented`,
  `Papers.arxiv_2508_11078.incidentSum_toDigraph_eq_two_mul`,
  `Papers.arxiv_2508_11078.exists_union_vs_incident_sum_discrepancy`.
* `Papers.arxiv_2508_11078.localSigma`, `Papers.arxiv_2508_11078.sumConstraintFeasible`,
  `Papers.arxiv_2508_11078.inter_localSigma_subset_sumConstraintFeasible`,
  `Papers.arxiv_2508_11078.exists_sumConstraintFeasible_not_mem_localSigma`,
  `Papers.arxiv_2508_11078.consensus_feasible_iff_common`.
* `Papers.arxiv_2508_11078.distConsensusLag`,
  `Papers.arxiv_2508_11078.isMinOn_t_subproblem_iff_eq`,
  `Papers.arxiv_2508_11078.isMinOn_s_subproblem_iff_eq`,
  `Papers.arxiv_2508_11078.AppendixEdgeDualState`,
  `Papers.arxiv_2508_11078.appendixEdgeDualUpdate`,
  `Papers.arxiv_2508_11078.appendixEdgeDualSeq`,
  `Papers.arxiv_2508_11078.appendixEdgeDualSeq_invariant`.
* `Papers.arxiv_2508_11078.aggDualX`, `Papers.arxiv_2508_11078.aggDualW`,
  `Papers.arxiv_2508_11078.aggDualX_step`, `Papers.arxiv_2508_11078.aggDualW_step`,
  `Papers.arxiv_2508_11078.sum_aggDualX_eq_zero`,
  `Papers.arxiv_2508_11078.sum_aggDualW_eq_zero`,
  `Papers.arxiv_2508_11078.distLocalObjUnscaled`, `Papers.arxiv_2508_11078.distLocalObjScaled`,
  `Papers.arxiv_2508_11078.distConsensusLag_decouple_eq`,
  `Papers.arxiv_2508_11078.isMinOn_distConsensusLag_iff_forall_distLocalObjUnscaled`,
  `Papers.arxiv_2508_11078.isMinOn_distLocalObjUnscaled_iff_scaled`,
  `Papers.arxiv_2508_11078.convexOn_distLocalObjScaled`,
  `Papers.arxiv_2508_11078.exists_missing_rho_scaled_subproblem_discrepancy`.
* `Papers.arxiv_2508_11078.distributed_admm_z_update_iff_mst`,
  `Papers.arxiv_2508_11078.distributed_admm_z_update_iff_mwra`,
  `Papers.arxiv_2508_11078.DistAdmmState`, `Papers.arxiv_2508_11078.distResidual`,
  `Papers.arxiv_2508_11078.distResidual_nonneg`,
  `Papers.arxiv_2508_11078.distResidual_eq_zero_iff`,
  `Papers.arxiv_2508_11078.distFixedPoint_feasible_and_consensus`.

## Source correspondence

Source file: `interacttfssample.tex` (`arXiv:2508.11078`):

* Section 2.3: `localSigma`, `sumConstraintFeasible`,
  `inter_localSigma_subset_sumConstraintFeasible`, `distLocalObjScaled`,
  `incidentSum_toDigraph_eq_two_mul` (undirected Remark).
* Section 2.3:
  `distributed_admm_z_update_iff_mst`, `distributed_admm_z_update_iff_mwra`.
* Section 2.4: `DistAdmmState`, `distResidual`, `distResidual_nonneg`,
  `distResidual_eq_zero_iff`, `distFixedPoint_feasible_and_consensus`.
* Appendix (`\label{Appendix}`, lines 1068–1297): `DArc`, `consensus_feasible_iff_common`,
  `distConsensusLag`, `isMinOn_t_subproblem_iff_eq`, `isMinOn_s_subproblem_iff_eq`,
  `AppendixEdgeDualState`, `appendixEdgeDualUpdate`, `appendixEdgeDualSeq_invariant`,
  `aggDualX`, `aggDualW`, `aggDualX_step`, `aggDualW_step`, `sum_aggDualX_eq_zero`,
  `sum_aggDualW_eq_zero`, `distLocalObjUnscaled`, `distConsensusLag_decouple_eq`,
  `isMinOn_distConsensusLag_iff_forall_distLocalObjUnscaled`,
  `isMinOn_distLocalObjUnscaled_iff_scaled`.

## Formalization Notes

* Section 2.3 (`\label{distributed}` vs. `\label{local-constraints}`): replacing `\sum_i g^i \le 0`
  by local constraints `g^i \le 0` in `\Sigma^i` optimizes over `\bigcap_i \Sigma^i`, strictly
  smaller in general (`exists_sumConstraintFeasible_not_mem_localSigma`).
* Section 2.3 (`\label{distr1}`, undirected Remark) and Appendix (lines 1291–1296): dividing all
  multipliers by `\rho > 0` leaves `\rho` factors on `\tilde{\nu}_k^i` and `\tilde{\xi}_k^i`
  inner products; omitting `\rho` shifts subproblem minimizers when `\rho \ne 1`
  (`exists_missing_rho_scaled_subproblem_discrepancy`).
* Section 2.3 (`\label{distributed1}`–`\label{distributed4}`) and Appendix (lines 1276–1289):
  collapsing `\sum_{N^+(i)} + \sum_{N^-(i)}` to `\sum_{N^-(i) \cup N^+(i)}` holds for oriented
  digraphs (`incidentSum_eq_union_of_isOriented`) but drops a factor of `2` on bidirected pairs;
  the incident-arc sum reconciles the undirected Remark (`incidentSum_toDigraph_eq_two_mul`,
  `exists_union_vs_incident_sum_discrepancy`).
-/

@[expose] public section

namespace Papers.arxiv_2508_11078

open scoped BigOperators InnerProductSpace

/-! ### Directed Neighborhoods, Arc Subtypes, and Incidence Sums -/

section DirectedNeighborhoods

/-- The finite out-neighborhood `{j | D.Adj i j}` of vertex `i` in `D`. -/
noncomputable def outNeighborFinset {V : Type*} [Fintype V] (D : Digraph V) (i : V) : Finset V :=
  @Finset.filter V (fun j ↦ D.Adj i j) (Classical.decPred _) Finset.univ

/-- Definitional unfolding of `outNeighborFinset`. -/
theorem outNeighborFinset_def {V : Type*} [Fintype V] (D : Digraph V) (i : V) :
    outNeighborFinset D i =
      @Finset.filter V (fun j ↦ D.Adj i j) (Classical.decPred _) Finset.univ := rfl

/-- Membership characterization for `outNeighborFinset`. -/
@[simp, grind =] theorem mem_outNeighborFinset {V : Type*} [Fintype V] {D : Digraph V}
    {i j : V} : j ∈ outNeighborFinset D i ↔ D.Adj i j := by simp [outNeighborFinset_def]

/-- The finite in-neighborhood `{j | D.Adj j i}` of vertex `i` in `D`. -/
noncomputable def inNeighborFinset {V : Type*} [Fintype V] (D : Digraph V) (i : V) : Finset V :=
  @Finset.filter V (fun j ↦ D.Adj j i) (Classical.decPred _) Finset.univ

/-- Definitional unfolding of `inNeighborFinset`. -/
theorem inNeighborFinset_def {V : Type*} [Fintype V] (D : Digraph V) (i : V) :
    inNeighborFinset D i =
      @Finset.filter V (fun j ↦ D.Adj j i) (Classical.decPred _) Finset.univ := rfl

/-- Membership characterization for `inNeighborFinset`. -/
@[simp, grind =] theorem mem_inNeighborFinset {V : Type*} [Fintype V] {D : Digraph V}
    {i j : V} : j ∈ inNeighborFinset D i ↔ D.Adj j i := by simp [inNeighborFinset_def]

/-- On a bidirected simple graph `G.toDigraph`, `outNeighborFinset` equals `G.neighborFinset`. -/
theorem outNeighborFinset_toDigraph {V : Type*} [Fintype V] (G : SimpleGraph V) (i : V)
    [Fintype (G.neighborSet i)] : outNeighborFinset G.toDigraph i = G.neighborFinset i := by
  ext j; simp [SimpleGraph.toDigraph_adj]

/-- On a bidirected simple graph `G.toDigraph`, `inNeighborFinset` equals `G.neighborFinset`. -/
theorem inNeighborFinset_toDigraph {V : Type*} [Fintype V] (G : SimpleGraph V) (i : V)
    [Fintype (G.neighborSet i)] : inNeighborFinset G.toDigraph i = G.neighborFinset i := by
  ext j; simp [SimpleGraph.toDigraph_adj, SimpleGraph.adj_comm]

/-- In an oriented digraph `D`, out-neighbors and in-neighbors of any vertex `i` are disjoint. -/
theorem disjoint_outNeighborFinset_inNeighborFinset_of_isOriented {V : Type*} [Fintype V]
    {D : Digraph V} (hD : D.IsOriented) (i : V) :
    Disjoint (outNeighborFinset D i) (inNeighborFinset D i) := by
  rw [Finset.disjoint_left]
  intro j hij hji
  exact (Digraph.isOriented_iff.mp hD) (mem_outNeighborFinset.mp hij) (mem_inNeighborFinset.mp hji)

/-- Canonical subtype of directed arcs `(u, v)` of a digraph `D : Digraph V`. -/
abbrev DArc {V : Type*} (D : Digraph V) : Type _ := { a : V × V // D.Adj a.1 a.2 }

private lemma sum_outNeighborFinset_dite {V M : Type*} [Fintype V] [AddCommMonoid M]
    (D : Digraph V) (i : V) (f : ∀ j, D.Adj i j → M) :
    ∑ j ∈ outNeighborFinset D i,
        @dite M (D.Adj i j) (Classical.propDecidable _) (f j) (fun _ ↦ 0) =
      ∑ j : V, @dite M (D.Adj i j) (Classical.propDecidable _) (f j) (fun _ ↦ 0) := by
  classical
  refine Finset.sum_subset (Finset.filter_subset _ _) fun j _ hj ↦ ?_
  rw [dite_eq_right (by simpa [mem_outNeighborFinset] using hj)]

private lemma sum_inNeighborFinset_dite {V M : Type*} [Fintype V] [AddCommMonoid M]
    (D : Digraph V) (i : V) (f : ∀ j, D.Adj j i → M) :
    ∑ j ∈ inNeighborFinset D i,
        @dite M (D.Adj j i) (Classical.propDecidable _) (f j) (fun _ ↦ 0) =
      ∑ j : V, @dite M (D.Adj j i) (Classical.propDecidable _) (f j) (fun _ ↦ 0) := by
  classical
  refine Finset.sum_subset (Finset.filter_subset _ _) fun j _ hj ↦ ?_
  rw [dite_eq_right (by simpa [mem_inNeighborFinset] using hj)]

/-- Summing a function over all directed arcs `DArc D` splits by tail vertex over
`outNeighborFinset`. -/
theorem sum_dArc_eq_sum_outNeighborFinset {V M : Type*} [Fintype V] [AddCommMonoid M]
    (D : Digraph V) [DecidableRel D.Adj] (F : DArc D → M) :
    ∑ a : DArc D, F a =
      ∑ i : V, ∑ j ∈ outNeighborFinset D i,
        @dite M (D.Adj i j) (Classical.propDecidable _) (fun h ↦ F ⟨(i, j), h⟩) (fun _ ↦ 0) := by
  classical
  simp_rw [sum_outNeighborFinset_dite]
  rw [← Fintype.sum_prod_type (f := fun p : V × V ↦
    @dite M (D.Adj p.1 p.2) (Classical.propDecidable _) (fun h ↦ F ⟨p, h⟩) (fun _ ↦ 0))]
  have hfilt : ∑ p ∈ Finset.univ.filter (fun p : V × V ↦ D.Adj p.1 p.2),
      @dite M (D.Adj p.1 p.2) (Classical.propDecidable _) (fun h ↦ F ⟨p, h⟩) (fun _ ↦ 0) =
      ∑ p : V × V, @dite M (D.Adj p.1 p.2) (Classical.propDecidable _)
        (fun h ↦ F ⟨p, h⟩) (fun _ ↦ 0) := by
    refine Finset.sum_subset (Finset.filter_subset _ _) fun p _ hp ↦ ?_
    rw [dite_eq_right (by simpa using hp)]
  rw [← hfilt]
  refine Finset.sum_bij (fun a _ ↦ a.1)
    (fun a _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, a.2⟩)
    (fun _ _ _ _ h ↦ Subtype.ext h)
    (fun p hp ↦ ⟨⟨p, (Finset.mem_filter.mp hp).2⟩, Finset.mem_univ _, rfl⟩)
    (fun a _ ↦ by rw [dite_eq_left a.2])

/-- Summing a function over all directed arcs `DArc D` splits by head vertex over
`inNeighborFinset`. -/
theorem sum_dArc_eq_sum_inNeighborFinset {V M : Type*} [Fintype V] [AddCommMonoid M]
    (D : Digraph V) [DecidableRel D.Adj] (F : DArc D → M) :
    ∑ a : DArc D, F a =
      ∑ i : V, ∑ j ∈ inNeighborFinset D i,
        @dite M (D.Adj j i) (Classical.propDecidable _) (fun h ↦ F ⟨(j, i), h⟩) (fun _ ↦ 0) := by
  rw [sum_dArc_eq_sum_outNeighborFinset]
  simp_rw [sum_outNeighborFinset_dite, sum_inNeighborFinset_dite]
  exact Finset.sum_comm

/-- For any oriented digraph `D`, summing over out-neighbors and in-neighbors of `i` equals
summing once over `outNeighborFinset D i ∪ inNeighborFinset D i`. -/
theorem incidentSum_eq_union_of_isOriented {V M : Type*} [Fintype V] [DecidableEq V]
    [AddCommMonoid M] {D : Digraph V} (hD : D.IsOriented) (i : V) (φ : V → M) :
    ∑ j ∈ outNeighborFinset D i, φ j + ∑ j ∈ inNeighborFinset D i, φ j =
      ∑ j ∈ outNeighborFinset D i ∪ inNeighborFinset D i, φ j :=
  (Finset.sum_union (disjoint_outNeighborFinset_inNeighborFinset_of_isOriented hD i)).symm

/-- For the bidirected digraph `G.toDigraph` of a simple graph `G`, summing over out-neighbors and
in-neighbors of `i` doubles `∑ j ∈ G.neighborFinset i, φ j`. -/
theorem incidentSum_toDigraph_eq_two_mul {V M : Type*} [Fintype V] [AddCommMonoid M]
    [Module ℝ M] (G : SimpleGraph V) (i : V) [Fintype (G.neighborSet i)] (φ : V → M) :
    ∑ j ∈ outNeighborFinset G.toDigraph i, φ j + ∑ j ∈ inNeighborFinset G.toDigraph i, φ j =
      (2 : ℝ) • ∑ j ∈ G.neighborFinset i, φ j := by
  rw [outNeighborFinset_toDigraph, inNeighborFinset_toDigraph, ← two_smul ℝ]

/-- On `G.toDigraph`, halving the incident-arc sum recovers `∑ j ∈ G.neighborFinset i, φ j`,
justifying the coefficient `1` on dual updates in the undirected algorithm. -/
theorem incidentSum_toDigraph_half_eq {V M : Type*} [Fintype V] [AddCommMonoid M]
    [Module ℝ M] (G : SimpleGraph V) (i : V) [Fintype (G.neighborSet i)] (φ : V → M) :
    (1 / 2 : ℝ) • (∑ j ∈ outNeighborFinset G.toDigraph i, φ j +
        ∑ j ∈ inNeighborFinset G.toDigraph i, φ j) = ∑ j ∈ G.neighborFinset i, φ j := by
  rw [incidentSum_toDigraph_eq_two_mul, smul_smul]; norm_num

/-- **Union vs. incident-arc sum discrepancy**: on bidirected `K_2`, replacing the incident-arc
multiset sum `∑_{j ∈ N⁺} + ∑_{j ∈ N⁻}` by `∑_{j ∈ N⁻ ∪ N⁺}` drops a factor of `2`. -/
theorem exists_union_vs_incident_sum_discrepancy :
    let D : Digraph (Fin 2) := (⊤ : SimpleGraph (Fin 2)).toDigraph
    ∃ (x : Fin 2 → EuclideanSpace ℝ (Fin 1)) (i : Fin 2),
      (1 / 2 : ℝ) • ∑ j ∈ inNeighborFinset D i ∪ outNeighborFinset D i, (x i - x j) ≠
        ∑ j ∈ outNeighborFinset D i, (1 / 2 : ℝ) • (x i - x j) +
          ∑ j ∈ inNeighborFinset D i, (1 / 2 : ℝ) • (x i - x j) := by
  let x : Fin 2 → EuclideanSpace ℝ (Fin 1) := fun k ↦
    if k = 0 then WithLp.toLp 2 (fun _ ↦ (1 : ℝ)) else 0
  refine ⟨x, 0, fun heq ↦ ?_⟩
  have hout : outNeighborFinset (⊤ : SimpleGraph (Fin 2)).toDigraph 0 = {1} := by
    ext j; fin_cases j <;> simp [mem_outNeighborFinset, SimpleGraph.toDigraph_adj]
  have hin : inNeighborFinset (⊤ : SimpleGraph (Fin 2)).toDigraph 0 = {1} := by
    ext j; fin_cases j <;> simp [mem_inNeighborFinset, SimpleGraph.toDigraph_adj]
  have hval := congrArg (fun v : EuclideanSpace ℝ (Fin 1) ↦ v 0) heq
  dsimp only at hval
  rw [hout, hin, Finset.union_idempotent] at hval
  simp only [Finset.sum_singleton, PiLp.smul_apply, PiLp.add_apply, PiLp.sub_apply,
    smul_eq_mul] at hval
  norm_num [x] at hval

end DirectedNeighborhoods

/-! ### Local vs. Sum Constraint Sets and Consensus Feasibility -/

section ConstraintsAndConsensus

/-- Local continuous feasible set `\Sigma^i` for agent `i`, enforcing `x ∈ 𝒳`, `w ∈ [0, 1]^E`,
and `gi (x, w) j ≤ 0` for all `j`. -/
def localSigma {P E Q : Type*} (𝒳 : Set (EuclideanSpace ℝ P))
    (gi : EuclideanSpace ℝ P × EuclideanSpace ℝ E → Q → ℝ) :
    Set (EuclideanSpace ℝ P × EuclideanSpace ℝ E) :=
  { p | p.1 ∈ 𝒳 ∧ p.2 ∈ unitCube E ∧ ∀ j, gi p j ≤ 0 }

/-- Definitional unfolding of `localSigma`. -/
theorem localSigma_def {P E Q : Type*} (𝒳 : Set (EuclideanSpace ℝ P))
    (gi : EuclideanSpace ℝ P × EuclideanSpace ℝ E → Q → ℝ) :
    localSigma 𝒳 gi = { p | p.1 ∈ 𝒳 ∧ p.2 ∈ unitCube E ∧ ∀ j, gi p j ≤ 0 } := rfl

/-- Membership characterization for `localSigma`. -/
@[simp, grind =] theorem mem_localSigma_iff {P E Q : Type*} {𝒳 : Set (EuclideanSpace ℝ P)}
    {gi : EuclideanSpace ℝ P × EuclideanSpace ℝ E → Q → ℝ}
    {p : EuclideanSpace ℝ P × EuclideanSpace ℝ E} :
    p ∈ localSigma 𝒳 gi ↔ p.1 ∈ 𝒳 ∧ p.2 ∈ unitCube E ∧ ∀ j, gi p j ≤ 0 := Iff.rfl

/-- If `𝒳` is convex and each `p ↦ gi p j` is convex on `𝒳 ×ˢ unitCube E`, then `localSigma 𝒳 gi`
is convex. -/
theorem convex_localSigma {P E Q : Type*} {𝒳 : Set (EuclideanSpace ℝ P)} (h𝒳 : Convex ℝ 𝒳)
    {gi : EuclideanSpace ℝ P × EuclideanSpace ℝ E → Q → ℝ}
    (hg : ∀ j, ConvexOn ℝ (𝒳 ×ˢ unitCube E) (fun p ↦ gi p j)) :
    Convex ℝ (localSigma 𝒳 gi) := by
  intro p hp q hq a b ha hb hab
  refine ⟨h𝒳 hp.1 hq.1 ha hb hab, convex_unitCube E hp.2.1 hq.2.1 ha hb hab, fun j ↦ ?_⟩
  have hconv := (hg j).2 ⟨hp.1, hp.2.1⟩ ⟨hq.1, hq.2.1⟩ ha hb hab
  have hle : a * gi p j + b * gi q j ≤ 0 :=
    add_nonpos (mul_nonpos_of_nonneg_of_nonpos ha (hp.2.2 j))
      (mul_nonpos_of_nonneg_of_nonpos hb (hq.2.2 j))
  exact hconv.trans hle

/-- Global sum-constrained feasible set enforcing `x ∈ 𝒳`, `w ∈ [0, 1]^E`, and
`∑ i, g i (x, w) j ≤ 0` for all `j`. -/
def sumConstraintFeasible {V P E Q : Type*} [Fintype V] (𝒳 : Set (EuclideanSpace ℝ P))
    (g : V → EuclideanSpace ℝ P × EuclideanSpace ℝ E → Q → ℝ) :
    Set (EuclideanSpace ℝ P × EuclideanSpace ℝ E) :=
  { p | p.1 ∈ 𝒳 ∧ p.2 ∈ unitCube E ∧ ∀ j, ∑ i : V, g i p j ≤ 0 }

/-- Definitional unfolding of `sumConstraintFeasible`. -/
theorem sumConstraintFeasible_def {V P E Q : Type*} [Fintype V] (𝒳 : Set (EuclideanSpace ℝ P))
    (g : V → EuclideanSpace ℝ P × EuclideanSpace ℝ E → Q → ℝ) :
    sumConstraintFeasible 𝒳 g = { p | p.1 ∈ 𝒳 ∧ p.2 ∈ unitCube E ∧ ∀ j, ∑ i : V, g i p j ≤ 0 } :=
  rfl

/-- Membership characterization for `sumConstraintFeasible`. -/
@[simp, grind =] theorem mem_sumConstraintFeasible_iff {V P E Q : Type*} [Fintype V]
    {𝒳 : Set (EuclideanSpace ℝ P)} {g : V → EuclideanSpace ℝ P × EuclideanSpace ℝ E → Q → ℝ}
    {p : EuclideanSpace ℝ P × EuclideanSpace ℝ E} :
    p ∈ sumConstraintFeasible 𝒳 g ↔
      p.1 ∈ 𝒳 ∧ p.2 ∈ unitCube E ∧ ∀ j, ∑ i : V, g i p j ≤ 0 := Iff.rfl

/-- On a nonempty finite agent set `V`, any point lying in every `localSigma 𝒳 (g i)` lies in
`sumConstraintFeasible 𝒳 g`. -/
theorem inter_localSigma_subset_sumConstraintFeasible {V P E Q : Type*} [Fintype V] [Nonempty V]
    {𝒳 : Set (EuclideanSpace ℝ P)} {g : V → EuclideanSpace ℝ P × EuclideanSpace ℝ E → Q → ℝ}
    {p : EuclideanSpace ℝ P × EuclideanSpace ℝ E} (hp : ∀ i, p ∈ localSigma 𝒳 (g i)) :
    p ∈ sumConstraintFeasible 𝒳 g := by
  obtain ⟨i₀⟩ := ‹Nonempty V›
  exact ⟨(hp i₀).1, (hp i₀).2.1, fun j ↦ Finset.sum_nonpos fun i _ ↦ (hp i).2.2 j⟩

/-- **Local vs. sum constraint discrepancy**: on `V = Fin 2` (`K_2`), with convex `𝒳 = Set.univ`
and jointly affine constraint maps `g`, `sumConstraintFeasible 𝒳 g` strictly contains
`⋂ i, localSigma 𝒳 (g i)`. -/
theorem exists_sumConstraintFeasible_not_mem_localSigma :
    ∃ (𝒳 : Set (EuclideanSpace ℝ (Fin 1)))
      (g : Fin 2 → EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1) → Fin 1 → ℝ)
      (p : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1)),
      Convex ℝ 𝒳 ∧ (∀ i j, ConvexOn ℝ Set.univ (fun q ↦ g i q j)) ∧
      p ∈ sumConstraintFeasible 𝒳 g ∧ ∃ i : Fin 2, p ∉ localSigma 𝒳 (g i) := by
  let 𝒳 : Set (EuclideanSpace ℝ (Fin 1)) := Set.univ
  let g : Fin 2 → EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1) → Fin 1 → ℝ :=
    fun i q _ ↦ if i.1 = 0 then q.1 0 else -(2 : ℝ) * q.1 0
  let p : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1) :=
    (WithLp.toLp 2 (fun _ ↦ (1 : ℝ)), 0)
  refine ⟨𝒳, g, p, convex_univ, fun i _ ↦ ⟨convex_univ, fun x _ y _ a b _ _ _ ↦ ?_⟩, ?_, 0, ?_⟩
  · fin_cases i
    · simp [g]
    · simp [g]; linarith
  · refine ⟨Set.mem_univ _, zero_mem_unitCube _, fun j ↦ ?_⟩
    rw [Fin.sum_univ_two]; norm_num [g, p]
  · intro hm; have h0 := hm.2.2 0; norm_num [g, p] at h0

private lemma consensus_of_arc_eq {V α : Type*} {D : Digraph V}
    (hD : D.toSimpleGraphInclusive.Connected) (u : V → α)
    (hu : ∀ a : DArc D, u a.1.1 = u a.1.2) : ∃ u₀ : α, ∀ i : V, u i = u₀ := by
  have hadj : ∀ ⦃x y : V⦄, D.toSimpleGraphInclusive.Adj x y → u x = u y := fun x y hxy ↦
    hxy.2.elim (fun h ↦ hu ⟨(x, y), h⟩) (fun h ↦ (hu ⟨(y, x), h⟩).symm)
  have hwalk : ∀ ⦃x y : V⦄ (p : D.toSimpleGraphInclusive.Walk x y), u x = u y := fun x y p ↦ by
    induction p with
    | nil => rfl
    | cons h _ ih => exact (hadj h).trans ih
  let i₀ : V := hD.nonempty.some
  exact ⟨u i₀, fun i ↦ let ⟨p⟩ := hD i₀ i; (hwalk p).symm⟩

/-- **Connected consensus equivalence**: whenever `D.toSimpleGraphInclusive` is connected,
local feasibility and auxiliary edge agreement `x^i = t^{ij} = x^j` and `w^i = s^{ij} = w^j`
along all directed arcs hold if and only if all agents and arcs share a common vector triple
`(x₀, w₀, z₀)` satisfying all local, coupling, and discrete constraints. -/
theorem consensus_feasible_iff_common {V P E Q : Type*} {D : Digraph V}
    (hD : D.toSimpleGraphInclusive.Connected) {𝒳 : Set (EuclideanSpace ℝ P)}
    {g : V → EuclideanSpace ℝ P × EuclideanSpace ℝ E → Q → ℝ} {𝒵 : Set (EuclideanSpace ℝ E)}
    (x : V → EuclideanSpace ℝ P) (w z : V → EuclideanSpace ℝ E)
    (t : DArc D → EuclideanSpace ℝ P) (s : DArc D → EuclideanSpace ℝ E) :
    ((∀ i, (x i, w i) ∈ localSigma 𝒳 (g i) ∧ w i = z i ∧ z i ∈ 𝒵) ∧
        (∀ a : DArc D, x a.1.1 = t a ∧ x a.1.2 = t a ∧ w a.1.1 = s a ∧ w a.1.2 = s a)) ↔
      ∃ (x₀ : EuclideanSpace ℝ P) (w₀ z₀ : EuclideanSpace ℝ E),
        (∀ i, x i = x₀ ∧ w i = w₀ ∧ z i = z₀) ∧ (∀ a : DArc D, t a = x₀ ∧ s a = w₀) ∧
        (∀ i, (x₀, w₀) ∈ localSigma 𝒳 (g i)) ∧ w₀ = z₀ ∧ z₀ ∈ 𝒵 := by
  constructor
  · rintro ⟨hloc, harc⟩
    obtain ⟨x₀, hx⟩ := consensus_of_arc_eq hD x fun a ↦ (harc a).1.trans (harc a).2.1.symm
    obtain ⟨w₀, hw⟩ := consensus_of_arc_eq hD w fun a ↦ (harc a).2.2.1.trans (harc a).2.2.2.symm
    let i₀ : V := hD.nonempty.some
    refine ⟨x₀, w₀, w₀, fun i ↦ ⟨hx i, hw i, (hloc i).2.1.symm.trans (hw i)⟩,
      fun a ↦ ⟨(harc a).1.symm.trans (hx a.1.1), (harc a).2.2.1.symm.trans (hw a.1.1)⟩,
      fun i ↦ by simpa only [hx i, hw i] using (hloc i).1, rfl,
      by simpa only [← (hloc i₀).2.1, hw i₀] using (hloc i₀).2.2⟩
  · rintro ⟨x₀, w₀, z₀, hvar, harc, hsig, hwz, hzZ⟩
    refine ⟨fun i ↦ ?_, fun a ↦ ?_⟩
    · obtain ⟨hxi, hwi, hzi⟩ := hvar i; rw [hxi, hwi, hzi]; exact ⟨hsig i, hwz, hzZ⟩
    · obtain ⟨hx1, hw1, _⟩ := hvar a.1.1; obtain ⟨hx2, hw2, _⟩ := hvar a.1.2
      obtain ⟨ht, hs⟩ := harc a
      exact ⟨hx1.trans ht.symm, hx2.trans ht.symm, hw1.trans hs.symm, hw2.trans hs.symm⟩

/-- Every consensus-feasible point on a finite connected communication graph satisfies the
global sum constraint `sumConstraintFeasible 𝒳 g` as well as `w₀ = z₀ ∈ 𝒵`. -/
theorem sumConstraintFeasible_of_consensus_feasible {V P E Q : Type*} [Fintype V]
    {D : Digraph V} (hD : D.toSimpleGraphInclusive.Connected) {𝒳 : Set (EuclideanSpace ℝ P)}
    {g : V → EuclideanSpace ℝ P × EuclideanSpace ℝ E → Q → ℝ} {𝒵 : Set (EuclideanSpace ℝ E)}
    {x : V → EuclideanSpace ℝ P} {w z : V → EuclideanSpace ℝ E}
    {t : DArc D → EuclideanSpace ℝ P} {s : DArc D → EuclideanSpace ℝ E}
    (hloc : ∀ i, (x i, w i) ∈ localSigma 𝒳 (g i) ∧ w i = z i ∧ z i ∈ 𝒵)
    (harc : ∀ a : DArc D, x a.1.1 = t a ∧ x a.1.2 = t a ∧ w a.1.1 = s a ∧ w a.1.2 = s a) :
    ∃ (x₀ : EuclideanSpace ℝ P) (w₀ z₀ : EuclideanSpace ℝ E),
      (∀ i, x i = x₀ ∧ w i = w₀ ∧ z i = z₀) ∧
      (x₀, w₀) ∈ sumConstraintFeasible 𝒳 g ∧ w₀ = z₀ ∧ z₀ ∈ 𝒵 := by
  obtain ⟨x₀, w₀, z₀, hvar, _, hsig, hwz, hzZ⟩ :=
    (consensus_feasible_iff_common hD x w z t s).mp ⟨hloc, harc⟩
  have hne : Nonempty V := hD.nonempty
  exact ⟨x₀, w₀, z₀, hvar, @inter_localSigma_subset_sumConstraintFeasible _ _ _ _ _ hne _ _ _ hsig,
    hwz, hzZ⟩

end ConstraintsAndConsensus

/-! ### Full Appendix Augmented Lagrangian Derivation -/

section AppendixDerivation

section LagDefs
variable {V P E : Type*} [Fintype V] [Fintype P] [Fintype E]

/-- Corrected consensus augmented Lagrangian `\mathcal{L}_\rho` over agents `V` and directed
arcs `DArc D`. -/
noncomputable def distConsensusLag (D : Digraph V) [DecidableRel D.Adj]
    (f : V → EuclideanSpace ℝ P × EuclideanSpace ℝ E → ℝ) (ρ : ℝ)
    (x : V → EuclideanSpace ℝ P) (w z μ : V → EuclideanSpace ℝ E)
    (t : DArc D → EuclideanSpace ℝ P) (s : DArc D → EuclideanSpace ℝ E)
    (α β : DArc D → EuclideanSpace ℝ P) (γ δ : DArc D → EuclideanSpace ℝ E) : ℝ :=
  ∑ i : V, (f i (x i, w i) + ⟪μ i, z i - w i⟫_ℝ + (ρ / 2) * ‖z i - w i‖ ^ 2) +
    ∑ a : DArc D,
      (⟪α a, x a.1.1 - t a⟫_ℝ + (ρ / 2) * ‖x a.1.1 - t a‖ ^ 2 +
        ⟪β a, x a.1.2 - t a⟫_ℝ + (ρ / 2) * ‖x a.1.2 - t a‖ ^ 2 +
        ⟪γ a, w a.1.1 - s a⟫_ℝ + (ρ / 2) * ‖w a.1.1 - s a‖ ^ 2 +
        ⟪δ a, w a.1.2 - s a⟫_ℝ + (ρ / 2) * ‖w a.1.2 - s a‖ ^ 2)

/-- Definitional unfolding of `distConsensusLag`. -/
theorem distConsensusLag_def (D : Digraph V) [DecidableRel D.Adj]
    (f : V → EuclideanSpace ℝ P × EuclideanSpace ℝ E → ℝ) (ρ : ℝ)
    (x : V → EuclideanSpace ℝ P) (w z μ : V → EuclideanSpace ℝ E)
    (t : DArc D → EuclideanSpace ℝ P) (s : DArc D → EuclideanSpace ℝ E)
    (α β : DArc D → EuclideanSpace ℝ P) (γ δ : DArc D → EuclideanSpace ℝ E) :
    distConsensusLag D f ρ x w z μ t s α β γ δ =
      ∑ i : V, (f i (x i, w i) + ⟪μ i, z i - w i⟫_ℝ + (ρ / 2) * ‖z i - w i‖ ^ 2) +
        ∑ a : DArc D,
          (⟪α a, x a.1.1 - t a⟫_ℝ + (ρ / 2) * ‖x a.1.1 - t a‖ ^ 2 +
            ⟪β a, x a.1.2 - t a⟫_ℝ + (ρ / 2) * ‖x a.1.2 - t a‖ ^ 2 +
            ⟪γ a, w a.1.1 - s a⟫_ℝ + (ρ / 2) * ‖w a.1.1 - s a‖ ^ 2 +
            ⟪δ a, w a.1.2 - s a⟫_ℝ + (ρ / 2) * ‖w a.1.2 - s a‖ ^ 2) := rfl

private lemma arc_quad_complete_square {ι : Type*} [Fintype ι] (ρ : ℝ) (hρ : ρ ≠ 0)
    (x₁ x₂ α β u : EuclideanSpace ℝ ι) :
    let uStar : EuclideanSpace ℝ ι := (1 / (2 * ρ)) • (α + β) + (1 / 2 : ℝ) • (x₁ + x₂)
    (⟪α, x₁ - u⟫_ℝ + (ρ / 2) * ‖x₁ - u‖ ^ 2 + ⟪β, x₂ - u⟫_ℝ + (ρ / 2) * ‖x₂ - u‖ ^ 2) -
      (⟪α, x₁ - uStar⟫_ℝ + (ρ / 2) * ‖x₁ - uStar‖ ^ 2 +
        ⟪β, x₂ - uStar⟫_ℝ + (ρ / 2) * ‖x₂ - uStar‖ ^ 2) = ρ * ‖u - uStar‖ ^ 2 := by
  intro uStar
  have hx₁ : x₁ - u = (x₁ - uStar) - (u - uStar) := by abel
  have hx₂ : x₂ - u = (x₂ - uStar) - (u - uStar) := by abel
  have hlin₁ : ⟪α, x₁ - u⟫_ℝ - ⟪α, x₁ - uStar⟫_ℝ = -⟪α, u - uStar⟫_ℝ := by
    rw [← inner_sub_right, sub_sub_sub_cancel_left, ← neg_sub u uStar, inner_neg_right]
  have hlin₂ : ⟪β, x₂ - u⟫_ℝ - ⟪β, x₂ - uStar⟫_ℝ = -⟪β, u - uStar⟫_ℝ := by
    rw [← inner_sub_right, sub_sub_sub_cancel_left, ← neg_sub u uStar, inner_neg_right]
  have hq₁ : ‖x₁ - u‖ ^ 2 - ‖x₁ - uStar‖ ^ 2 =
      ‖u - uStar‖ ^ 2 - 2 * ⟪x₁ - uStar, u - uStar⟫_ℝ := by rw [hx₁, norm_sub_sq_real]; ring
  have hq₂ : ‖x₂ - u‖ ^ 2 - ‖x₂ - uStar‖ ^ 2 =
      ‖u - uStar‖ ^ 2 - 2 * ⟪x₂ - uStar, u - uStar⟫_ℝ := by rw [hx₂, norm_sub_sq_real]; ring
  have hstar : α + β + ρ • (x₁ + x₂) - (2 * ρ) • uStar = 0 := by
    have h1 : (2 * ρ) * (1 / (2 * ρ)) = 1 := mul_one_div_cancel (mul_ne_zero two_ne_zero hρ)
    have h2 : (2 * ρ) * (1 / 2 : ℝ) = ρ := by ring
    dsimp only [uStar]
    rw [smul_add (2 * ρ), smul_smul, smul_smul, h1, h2, one_smul, smul_add]; abel
  have hinner : ⟪α + β + ρ • (x₁ + x₂) - (2 * ρ) • uStar, u - uStar⟫_ℝ = 0 := by
    rw [hstar, inner_zero_left]
  simp only [inner_sub_left, inner_add_left, real_inner_smul_left] at hinner
  have hqsplit : ρ * (⟪x₁ - uStar, u - uStar⟫_ℝ + ⟪x₂ - uStar, u - uStar⟫_ℝ) =
      ρ * (⟪x₁, u - uStar⟫_ℝ + ⟪x₂, u - uStar⟫_ℝ - 2 * ⟪uStar, u - uStar⟫_ℝ) := by
    simp only [inner_sub_left]; ring
  have hcomb : (⟪α, x₁ - u⟫_ℝ - ⟪α, x₁ - uStar⟫_ℝ) + (⟪β, x₂ - u⟫_ℝ - ⟪β, x₂ - uStar⟫_ℝ) +
      (ρ / 2) * (‖x₁ - u‖ ^ 2 - ‖x₁ - uStar‖ ^ 2) +
      (ρ / 2) * (‖x₂ - u‖ ^ 2 - ‖x₂ - uStar‖ ^ 2) =
      ρ * ‖u - uStar‖ ^ 2 - (⟪α, u - uStar⟫_ℝ + ⟪β, u - uStar⟫_ℝ +
        ρ * (⟪x₁ - uStar, u - uStar⟫_ℝ + ⟪x₂ - uStar, u - uStar⟫_ℝ)) := by
    rw [hlin₁, hlin₂, hq₁, hq₂]; ring
  rw [hqsplit] at hcomb
  linarith

private lemma isMinOn_of_diff_sq {A ι : Type*} [Fintype A] [Fintype ι] {ρ : ℝ} (hρ : 0 < ρ)
    (F : (A → EuclideanSpace ℝ ι) → ℝ) (u uStar : A → EuclideanSpace ℝ ι)
    (hdiff : ∀ u', F u' - F uStar = ρ * ∑ a : A, ‖u' a - uStar a‖ ^ 2) :
    IsMinOn F Set.univ u ↔ ∀ a : A, u a = uStar a := by
  constructor
  · intro hmin a
    have hsub : F u - F uStar ≤ 0 := sub_nonpos.mpr (hmin (Set.mem_univ uStar))
    rw [hdiff u] at hsub
    have hsum : ∑ b : A, ‖u b - uStar b‖ ^ 2 ≤ 0 := nonpos_of_mul_nonpos_right hsub hρ
    have hle : ‖u a - uStar a‖ ^ 2 ≤ ∑ b : A, ‖u b - uStar b‖ ^ 2 :=
      Finset.single_le_sum (fun b _ ↦ sq_nonneg ‖u b - uStar b‖) (Finset.mem_univ a)
    have hsq : ‖u a - uStar a‖ ^ 2 = 0 := by linarith [sq_nonneg ‖u a - uStar a‖]
    exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hsq))
  · intro hu u' _
    have hueq : u = uStar := funext hu
    have hnn : 0 ≤ ρ * ∑ a : A, ‖u' a - uStar a‖ ^ 2 :=
      mul_nonneg hρ.le (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
    have hd := hdiff u'
    change F u ≤ F u'; rw [hueq]; linarith

/-- Exact closed-form minimization of `distConsensusLag` with respect to `t`: for `0 < ρ`, `t`
minimizes `distConsensusLag` over `Set.univ` if and only if
`t a = (1 / (2 * ρ)) • (α a + β a) + (1 / 2) • (x a.1.1 + x a.1.2)` for every arc `a`. -/
theorem isMinOn_t_subproblem_iff_eq {D : Digraph V} [DecidableRel D.Adj]
    (f : V → EuclideanSpace ℝ P × EuclideanSpace ℝ E → ℝ) {ρ : ℝ} (hρ : 0 < ρ)
    (x : V → EuclideanSpace ℝ P) (w z μ : V → EuclideanSpace ℝ E)
    (t : DArc D → EuclideanSpace ℝ P) (s : DArc D → EuclideanSpace ℝ E)
    (α β : DArc D → EuclideanSpace ℝ P) (γ δ : DArc D → EuclideanSpace ℝ E) :
    IsMinOn (fun t' ↦ distConsensusLag D f ρ x w z μ t' s α β γ δ) Set.univ t ↔
      ∀ a : DArc D, t a = (1 / (2 * ρ)) • (α a + β a) + (1 / 2 : ℝ) • (x a.1.1 + x a.1.2) := by
  let tStar : DArc D → EuclideanSpace ℝ P := fun a ↦
    (1 / (2 * ρ)) • (α a + β a) + (1 / 2 : ℝ) • (x a.1.1 + x a.1.2)
  refine isMinOn_of_diff_sq hρ _ t tStar fun t' ↦ ?_
  simp only [distConsensusLag_def]
  have hsub :
      (∑ a : DArc D, (⟪α a, x a.1.1 - t' a⟫_ℝ + (ρ / 2) * ‖x a.1.1 - t' a‖ ^ 2 +
        ⟪β a, x a.1.2 - t' a⟫_ℝ + (ρ / 2) * ‖x a.1.2 - t' a‖ ^ 2 +
        ⟪γ a, w a.1.1 - s a⟫_ℝ + (ρ / 2) * ‖w a.1.1 - s a‖ ^ 2 +
        ⟪δ a, w a.1.2 - s a⟫_ℝ + (ρ / 2) * ‖w a.1.2 - s a‖ ^ 2)) -
      (∑ a : DArc D, (⟪α a, x a.1.1 - tStar a⟫_ℝ + (ρ / 2) * ‖x a.1.1 - tStar a‖ ^ 2 +
        ⟪β a, x a.1.2 - tStar a⟫_ℝ + (ρ / 2) * ‖x a.1.2 - tStar a‖ ^ 2 +
        ⟪γ a, w a.1.1 - s a⟫_ℝ + (ρ / 2) * ‖w a.1.1 - s a‖ ^ 2 +
        ⟪δ a, w a.1.2 - s a⟫_ℝ + (ρ / 2) * ‖w a.1.2 - s a‖ ^ 2)) =
        ∑ a : DArc D, ρ * ‖t' a - tStar a‖ ^ 2 := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    have hc := arc_quad_complete_square ρ hρ.ne' (x a.1.1) (x a.1.2) (α a) (β a) (t' a)
    dsimp only [tStar] at hc ⊢; linarith
  rw [← Finset.mul_sum] at hsub; linarith

/-- Exact closed-form minimization of `distConsensusLag` with respect to `s`: for `0 < ρ`, `s`
minimizes `distConsensusLag` over `Set.univ` if and only if
`s a = (1 / (2 * ρ)) • (γ a + δ a) + (1 / 2) • (w a.1.1 + w a.1.2)` for every arc `a`. -/
theorem isMinOn_s_subproblem_iff_eq {D : Digraph V} [DecidableRel D.Adj]
    (f : V → EuclideanSpace ℝ P × EuclideanSpace ℝ E → ℝ) {ρ : ℝ} (hρ : 0 < ρ)
    (x : V → EuclideanSpace ℝ P) (w z μ : V → EuclideanSpace ℝ E)
    (t : DArc D → EuclideanSpace ℝ P) (s : DArc D → EuclideanSpace ℝ E)
    (α β : DArc D → EuclideanSpace ℝ P) (γ δ : DArc D → EuclideanSpace ℝ E) :
    IsMinOn (fun s' ↦ distConsensusLag D f ρ x w z μ t s' α β γ δ) Set.univ s ↔
      ∀ a : DArc D, s a = (1 / (2 * ρ)) • (γ a + δ a) + (1 / 2 : ℝ) • (w a.1.1 + w a.1.2) := by
  let sStar : DArc D → EuclideanSpace ℝ E := fun a ↦
    (1 / (2 * ρ)) • (γ a + δ a) + (1 / 2 : ℝ) • (w a.1.1 + w a.1.2)
  refine isMinOn_of_diff_sq hρ _ s sStar fun s' ↦ ?_
  simp only [distConsensusLag_def]
  have hsub :
      (∑ a : DArc D, (⟪α a, x a.1.1 - t a⟫_ℝ + (ρ / 2) * ‖x a.1.1 - t a‖ ^ 2 +
        ⟪β a, x a.1.2 - t a⟫_ℝ + (ρ / 2) * ‖x a.1.2 - t a‖ ^ 2 +
        ⟪γ a, w a.1.1 - s' a⟫_ℝ + (ρ / 2) * ‖w a.1.1 - s' a‖ ^ 2 +
        ⟪δ a, w a.1.2 - s' a⟫_ℝ + (ρ / 2) * ‖w a.1.2 - s' a‖ ^ 2)) -
      (∑ a : DArc D, (⟪α a, x a.1.1 - t a⟫_ℝ + (ρ / 2) * ‖x a.1.1 - t a‖ ^ 2 +
        ⟪β a, x a.1.2 - t a⟫_ℝ + (ρ / 2) * ‖x a.1.2 - t a‖ ^ 2 +
        ⟪γ a, w a.1.1 - sStar a⟫_ℝ + (ρ / 2) * ‖w a.1.1 - sStar a‖ ^ 2 +
        ⟪δ a, w a.1.2 - sStar a⟫_ℝ + (ρ / 2) * ‖w a.1.2 - sStar a‖ ^ 2)) =
        ∑ a : DArc D, ρ * ‖s' a - sStar a‖ ^ 2 := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    have hc := arc_quad_complete_square ρ hρ.ne' (w a.1.1) (w a.1.2) (γ a) (δ a) (s' a)
    dsimp only [sStar] at hc ⊢; linarith
  rw [← Finset.mul_sum] at hsub; linarith

end LagDefs

section EdgeDualSeq
variable {V P E : Type*}

/-- Edge-level primal/dual auxiliary state `(\alpha, \beta, \gamma, \delta, t, s)` in the
Appendix derivation of distributed ADMM. -/
@[ext]
structure AppendixEdgeDualState (D : Digraph V) (P E : Type*) where
  /-- Outgoing-endpoint consensus multiplier `\alpha^{ij}` on each arc `(i, j)`. -/
  α : DArc D → EuclideanSpace ℝ P
  /-- Incoming-endpoint consensus multiplier `\beta^{ij}` on each arc `(i, j)`. -/
  β : DArc D → EuclideanSpace ℝ P
  /-- Outgoing-endpoint surrogate multiplier `\gamma^{ij}` on each arc `(i, j)`. -/
  γ : DArc D → EuclideanSpace ℝ E
  /-- Incoming-endpoint surrogate multiplier `\delta^{ij}` on each arc `(i, j)`. -/
  δ : DArc D → EuclideanSpace ℝ E
  /-- Auxiliary consensus variable `t^{ij}` for `x` on each arc `(i, j)`. -/
  t : DArc D → EuclideanSpace ℝ P
  /-- Auxiliary consensus variable `s^{ij}` for `w` on each arc `(i, j)`. -/
  s : DArc D → EuclideanSpace ℝ E

/-- One Appendix dual-ascent and exact `(t, s)` minimization step from `(xNext, wNext)` and
edge state `st`. -/
noncomputable def appendixEdgeDualUpdate {D : Digraph V} (ρ : ℝ)
    (xNext : V → EuclideanSpace ℝ P) (wNext : V → EuclideanSpace ℝ E)
    (st : AppendixEdgeDualState D P E) : AppendixEdgeDualState D P E :=
  let tNext : DArc D → EuclideanSpace ℝ P := fun a ↦
    (1 / (2 * ρ)) • (st.α a + st.β a) + (1 / 2 : ℝ) • (xNext a.1.1 + xNext a.1.2)
  let sNext : DArc D → EuclideanSpace ℝ E := fun a ↦
    (1 / (2 * ρ)) • (st.γ a + st.δ a) + (1 / 2 : ℝ) • (wNext a.1.1 + wNext a.1.2)
  { α := fun a ↦ st.α a + ρ • (xNext a.1.1 - tNext a)
    β := fun a ↦ st.β a + ρ • (xNext a.1.2 - tNext a)
    γ := fun a ↦ st.γ a + ρ • (wNext a.1.1 - sNext a)
    δ := fun a ↦ st.δ a + ρ • (wNext a.1.2 - sNext a)
    t := tNext, s := sNext }

/-- Definitional unfolding of `appendixEdgeDualUpdate`. -/
theorem appendixEdgeDualUpdate_def {D : Digraph V} (ρ : ℝ)
    (xNext : V → EuclideanSpace ℝ P) (wNext : V → EuclideanSpace ℝ E)
    (st : AppendixEdgeDualState D P E) :
    appendixEdgeDualUpdate ρ xNext wNext st =
      let tNext : DArc D → EuclideanSpace ℝ P := fun a ↦
        (1 / (2 * ρ)) • (st.α a + st.β a) + (1 / 2 : ℝ) • (xNext a.1.1 + xNext a.1.2)
      let sNext : DArc D → EuclideanSpace ℝ E := fun a ↦
        (1 / (2 * ρ)) • (st.γ a + st.δ a) + (1 / 2 : ℝ) • (wNext a.1.1 + wNext a.1.2)
      { α := fun a ↦ st.α a + ρ • (xNext a.1.1 - tNext a)
        β := fun a ↦ st.β a + ρ • (xNext a.1.2 - tNext a)
        γ := fun a ↦ st.γ a + ρ • (wNext a.1.1 - sNext a)
        δ := fun a ↦ st.δ a + ρ • (wNext a.1.2 - sNext a)
        t := tNext, s := sNext } := rfl

private lemma update_add_cancel {ι : Type*} (ρ : ℝ) (hρ : ρ ≠ 0)
    (a b u₁ u₂ : EuclideanSpace ℝ ι) :
    let t := (1 / (2 * ρ)) • (a + b) + (1 / 2 : ℝ) • (u₁ + u₂)
    (a + ρ • (u₁ - t)) + (b + ρ • (u₂ - t)) = 0 := by
  intro t
  have h2ρ : 2 * ρ ≠ 0 := mul_ne_zero two_ne_zero hρ
  have h1 : (2 : ℝ) * (1 / (2 * ρ)) = 1 / ρ := by field_simp
  have h2 : (2 : ℝ) * (1 / 2 : ℝ) = 1 := by norm_num
  have ht2 : (2 : ℝ) • t = (1 / ρ) • (a + b) + (u₁ + u₂) := by
    dsimp only [t]; rw [smul_add (2 : ℝ), smul_smul, smul_smul, h1, h2, one_smul]
  have h1 : (a + ρ • (u₁ - t)) + (b + ρ • (u₂ - t)) =
      (a + b) + ρ • ((u₁ + u₂) - (2 : ℝ) • t) := by
    rw [add_add_add_comm, ← smul_add, sub_add_sub_comm, ← two_smul ℝ t]
  have hsub : (u₁ + u₂) - ((1 / ρ) • (a + b) + (u₁ + u₂)) = -((1 / ρ) • (a + b)) := by abel
  rw [h1, ht2, hsub, smul_neg, smul_smul, mul_one_div_cancel hρ, one_smul, add_neg_cancel]

/-- After any single update with `ρ ≠ 0`, the edge-dual sums `α + β` and `γ + δ` cancel
identically to `0`. -/
theorem appendixEdgeDualUpdate_add_eq_zero {D : Digraph V} {ρ : ℝ} (hρ : ρ ≠ 0)
    (xNext : V → EuclideanSpace ℝ P) (wNext : V → EuclideanSpace ℝ E)
    (st : AppendixEdgeDualState D P E) (a : DArc D) :
    (appendixEdgeDualUpdate ρ xNext wNext st).α a +
        (appendixEdgeDualUpdate ρ xNext wNext st).β a = 0 ∧
      (appendixEdgeDualUpdate ρ xNext wNext st).γ a +
        (appendixEdgeDualUpdate ρ xNext wNext st).δ a = 0 :=
  ⟨update_add_cancel ρ hρ (st.α a) (st.β a) (xNext a.1.1) (xNext a.1.2),
    update_add_cancel ρ hρ (st.γ a) (st.δ a) (wNext a.1.1) (wNext a.1.2)⟩

/-- Inductive edge-dual sequence generated by iterating `appendixEdgeDualUpdate` along primal
iterates `(xSeq, wSeq)` starting from `st₀`. -/
noncomputable def appendixEdgeDualSeq {D : Digraph V} (ρ : ℝ)
    (xSeq : ℕ → V → EuclideanSpace ℝ P) (wSeq : ℕ → V → EuclideanSpace ℝ E)
    (st₀ : AppendixEdgeDualState D P E) : ℕ → AppendixEdgeDualState D P E
  | 0 => st₀
  | k + 1 =>
    appendixEdgeDualUpdate ρ (xSeq (k + 1)) (wSeq (k + 1))
      (appendixEdgeDualSeq ρ xSeq wSeq st₀ k)

/-- Definitional base case of `appendixEdgeDualSeq`. -/
@[simp] theorem appendixEdgeDualSeq_zero {D : Digraph V} (ρ : ℝ)
    (xSeq : ℕ → V → EuclideanSpace ℝ P) (wSeq : ℕ → V → EuclideanSpace ℝ E)
    (st₀ : AppendixEdgeDualState D P E) : appendixEdgeDualSeq ρ xSeq wSeq st₀ 0 = st₀ := rfl

/-- Definitional step equation of `appendixEdgeDualSeq`. -/
@[simp] theorem appendixEdgeDualSeq_succ {D : Digraph V} (ρ : ℝ)
    (xSeq : ℕ → V → EuclideanSpace ℝ P) (wSeq : ℕ → V → EuclideanSpace ℝ E)
    (st₀ : AppendixEdgeDualState D P E) (k : ℕ) :
    appendixEdgeDualSeq ρ xSeq wSeq st₀ (k + 1) =
      appendixEdgeDualUpdate ρ (xSeq (k + 1)) (wSeq (k + 1))
        (appendixEdgeDualSeq ρ xSeq wSeq st₀ k) := rfl

private lemma rho_smul_sub_half_add {ι : Type*} (ρ : ℝ) (u v : EuclideanSpace ℝ ι) :
    ρ • (u - (1 / 2 : ℝ) • (u + v)) = (ρ / 2) • (u - v) := by
  have huv : u - (1 / 2 : ℝ) • (u + v) = (1 / 2 : ℝ) • (u - v) := by
    rw [smul_add, smul_sub]; module
  rw [huv, smul_smul, show ρ * (1 / 2 : ℝ) = ρ / 2 by ring]

/-- **Appendix dual cancellation and recurrence**: starting from `α₀ = β₀ = γ₀ = δ₀ = 0` with
`ρ ≠ 0`, every iteration `k : ℕ` satisfies `α_k + β_k = 0`, `γ_k + δ_k = 0`, midpoint formulas
for `(t_{k+1}, s_{k+1})`, and simplified dual recurrences `(B1)-(B4)`. -/
theorem appendixEdgeDualSeq_invariant {D : Digraph V} {ρ : ℝ} (hρ : ρ ≠ 0)
    (xSeq : ℕ → V → EuclideanSpace ℝ P) (wSeq : ℕ → V → EuclideanSpace ℝ E)
    {st₀ : AppendixEdgeDualState D P E}
    (hα₀ : st₀.α = 0) (hβ₀ : st₀.β = 0) (hγ₀ : st₀.γ = 0) (hδ₀ : st₀.δ = 0) :
    ∀ k : ℕ,
      (∀ a : DArc D,
        (appendixEdgeDualSeq ρ xSeq wSeq st₀ k).α a +
            (appendixEdgeDualSeq ρ xSeq wSeq st₀ k).β a = 0 ∧
          (appendixEdgeDualSeq ρ xSeq wSeq st₀ k).γ a +
            (appendixEdgeDualSeq ρ xSeq wSeq st₀ k).δ a = 0) ∧
      (∀ a : DArc D,
        (appendixEdgeDualSeq ρ xSeq wSeq st₀ (k + 1)).t a =
            (1 / 2 : ℝ) • (xSeq (k + 1) a.1.1 + xSeq (k + 1) a.1.2) ∧
          (appendixEdgeDualSeq ρ xSeq wSeq st₀ (k + 1)).s a =
            (1 / 2 : ℝ) • (wSeq (k + 1) a.1.1 + wSeq (k + 1) a.1.2)) ∧
      (∀ a : DArc D,
        (appendixEdgeDualSeq ρ xSeq wSeq st₀ (k + 1)).α a =
            (appendixEdgeDualSeq ρ xSeq wSeq st₀ k).α a +
              (ρ / 2) • (xSeq (k + 1) a.1.1 - xSeq (k + 1) a.1.2) ∧
          (appendixEdgeDualSeq ρ xSeq wSeq st₀ (k + 1)).β a =
            (appendixEdgeDualSeq ρ xSeq wSeq st₀ k).β a +
              (ρ / 2) • (xSeq (k + 1) a.1.2 - xSeq (k + 1) a.1.1) ∧
          (appendixEdgeDualSeq ρ xSeq wSeq st₀ (k + 1)).γ a =
            (appendixEdgeDualSeq ρ xSeq wSeq st₀ k).γ a +
              (ρ / 2) • (wSeq (k + 1) a.1.1 - wSeq (k + 1) a.1.2) ∧
          (appendixEdgeDualSeq ρ xSeq wSeq st₀ (k + 1)).δ a =
            (appendixEdgeDualSeq ρ xSeq wSeq st₀ k).δ a +
              (ρ / 2) • (wSeq (k + 1) a.1.2 - wSeq (k + 1) a.1.1)) := by
  have hcancel : ∀ k : ℕ, ∀ a : DArc D,
      (appendixEdgeDualSeq ρ xSeq wSeq st₀ k).α a +
          (appendixEdgeDualSeq ρ xSeq wSeq st₀ k).β a = 0 ∧
        (appendixEdgeDualSeq ρ xSeq wSeq st₀ k).γ a +
          (appendixEdgeDualSeq ρ xSeq wSeq st₀ k).δ a = 0 := by
    intro k
    induction k with
    | zero => intro a; simp [hα₀, hβ₀, hγ₀, hδ₀]
    | succ k _ => intro a; exact appendixEdgeDualUpdate_add_eq_zero hρ _ _ _ a
  intro k
  refine ⟨hcancel k, fun a ↦ ?_, fun a ↦ ?_⟩
  · obtain ⟨hx, hw⟩ := hcancel k a
    simp only [appendixEdgeDualSeq_succ, appendixEdgeDualUpdate_def, hx, hw, smul_zero, zero_add,
      true_and]
  · obtain ⟨hx, hw⟩ := hcancel k a
    simp only [appendixEdgeDualSeq_succ, appendixEdgeDualUpdate_def, hx, hw, smul_zero, zero_add]
    refine ⟨congrArg _ (rho_smul_sub_half_add ρ _ _), ?_,
      congrArg _ (rho_smul_sub_half_add ρ _ _), ?_⟩
    · rw [add_comm (xSeq (k + 1) a.1.1), rho_smul_sub_half_add]
    · rw [add_comm (wSeq (k + 1) a.1.1), rho_smul_sub_half_add]

end EdgeDualSeq

section AggDualAndDecoupling
variable {V P E : Type*} [Fintype V]

/-- Node-aggregated consensus multiplier `\nu^i = \sum_{j \in N^+(i)} \alpha^{ij} +
\sum_{j \in N^-(i)} \beta^{ji}` for the `x`-variables. -/
noncomputable def aggDualX (D : Digraph V) (α β : DArc D → EuclideanSpace ℝ P) (i : V) :
    EuclideanSpace ℝ P :=
  ∑ j ∈ outNeighborFinset D i,
      @dite _ (D.Adj i j) (Classical.propDecidable _) (fun h ↦ α ⟨(i, j), h⟩) (fun _ ↦ 0) +
    ∑ j ∈ inNeighborFinset D i,
      @dite _ (D.Adj j i) (Classical.propDecidable _) (fun h ↦ β ⟨(j, i), h⟩) (fun _ ↦ 0)

/-- Definitional unfolding of `aggDualX`. -/
theorem aggDualX_def (D : Digraph V) (α β : DArc D → EuclideanSpace ℝ P) (i : V) :
    aggDualX D α β i =
      ∑ j ∈ outNeighborFinset D i,
          @dite _ (D.Adj i j) (Classical.propDecidable _) (fun h ↦ α ⟨(i, j), h⟩) (fun _ ↦ 0) +
        ∑ j ∈ inNeighborFinset D i,
          @dite _ (D.Adj j i) (Classical.propDecidable _) (fun h ↦ β ⟨(j, i), h⟩) (fun _ ↦ 0) :=
  rfl

/-- Node-aggregated consensus multiplier `\xi^i = \sum_{j \in N^+(i)} \gamma^{ij} +
\sum_{j \in N^-(i)} \delta^{ji}` for the `w`-variables. -/
noncomputable def aggDualW (D : Digraph V) (γ δ : DArc D → EuclideanSpace ℝ E) (i : V) :
    EuclideanSpace ℝ E :=
  ∑ j ∈ outNeighborFinset D i,
      @dite _ (D.Adj i j) (Classical.propDecidable _) (fun h ↦ γ ⟨(i, j), h⟩) (fun _ ↦ 0) +
    ∑ j ∈ inNeighborFinset D i,
      @dite _ (D.Adj j i) (Classical.propDecidable _) (fun h ↦ δ ⟨(j, i), h⟩) (fun _ ↦ 0)

/-- Definitional unfolding of `aggDualW`. -/
theorem aggDualW_def (D : Digraph V) (γ δ : DArc D → EuclideanSpace ℝ E) (i : V) :
    aggDualW D γ δ i =
      ∑ j ∈ outNeighborFinset D i,
          @dite _ (D.Adj i j) (Classical.propDecidable _) (fun h ↦ γ ⟨(i, j), h⟩) (fun _ ↦ 0) +
        ∑ j ∈ inNeighborFinset D i,
          @dite _ (D.Adj j i) (Classical.propDecidable _) (fun h ↦ δ ⟨(j, i), h⟩) (fun _ ↦ 0) :=
  rfl

private lemma aggDual_step_aux {ι : Type*} {D : Digraph V} (ρ : ℝ)
    (u : V → EuclideanSpace ℝ ι) (a b : DArc D → EuclideanSpace ℝ ι)
    (hcancel : ∀ e : DArc D, a e + b e = 0) (i : V) :
    let m : DArc D → EuclideanSpace ℝ ι := fun e ↦
      (1 / (2 * ρ)) • (a e + b e) + (1 / 2 : ℝ) • (u e.1.1 + u e.1.2)
    (∑ j ∈ outNeighborFinset D i,
        @dite (EuclideanSpace ℝ ι) (D.Adj i j) (Classical.propDecidable _)
          (fun h ↦ a ⟨(i, j), h⟩ + ρ • (u i - m ⟨(i, j), h⟩)) (fun _ ↦ 0) +
      ∑ j ∈ inNeighborFinset D i,
        @dite (EuclideanSpace ℝ ι) (D.Adj j i) (Classical.propDecidable _)
          (fun h ↦ b ⟨(j, i), h⟩ + ρ • (u i - m ⟨(j, i), h⟩)) (fun _ ↦ 0)) =
      (∑ j ∈ outNeighborFinset D i,
          @dite (EuclideanSpace ℝ ι) (D.Adj i j) (Classical.propDecidable _)
            (fun h ↦ a ⟨(i, j), h⟩) (fun _ ↦ 0) +
        ∑ j ∈ inNeighborFinset D i,
          @dite (EuclideanSpace ℝ ι) (D.Adj j i) (Classical.propDecidable _)
            (fun h ↦ b ⟨(j, i), h⟩) (fun _ ↦ 0)) +
        (ρ / 2) • (∑ j ∈ outNeighborFinset D i, (u i - u j) +
          ∑ j ∈ inNeighborFinset D i, (u i - u j)) := by
  intro m
  have hout :
      ∑ j ∈ outNeighborFinset D i,
          @dite (EuclideanSpace ℝ ι) (D.Adj i j) (Classical.propDecidable _)
            (fun h ↦ a ⟨(i, j), h⟩ + ρ • (u i - m ⟨(i, j), h⟩)) (fun _ ↦ 0) =
        ∑ j ∈ outNeighborFinset D i,
          @dite (EuclideanSpace ℝ ι) (D.Adj i j) (Classical.propDecidable _)
            (fun h ↦ a ⟨(i, j), h⟩) (fun _ ↦ 0) +
        ∑ j ∈ outNeighborFinset D i, (ρ / 2) • (u i - u j) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hadj : D.Adj i j := mem_outNeighborFinset.mp hj
    rw [@dite_eq_left (D.Adj i j) (Classical.propDecidable _) hadj,
      @dite_eq_left (D.Adj i j) (Classical.propDecidable _) hadj]
    dsimp only [m]; rw [hcancel ⟨(i, j), hadj⟩, smul_zero, zero_add, rho_smul_sub_half_add]
  have hin :
      ∑ j ∈ inNeighborFinset D i,
          @dite (EuclideanSpace ℝ ι) (D.Adj j i) (Classical.propDecidable _)
            (fun h ↦ b ⟨(j, i), h⟩ + ρ • (u i - m ⟨(j, i), h⟩)) (fun _ ↦ 0) =
        ∑ j ∈ inNeighborFinset D i,
          @dite (EuclideanSpace ℝ ι) (D.Adj j i) (Classical.propDecidable _)
            (fun h ↦ b ⟨(j, i), h⟩) (fun _ ↦ 0) +
        ∑ j ∈ inNeighborFinset D i, (ρ / 2) • (u i - u j) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hadj : D.Adj j i := mem_inNeighborFinset.mp hj
    rw [@dite_eq_left (D.Adj j i) (Classical.propDecidable _) hadj,
      @dite_eq_left (D.Adj j i) (Classical.propDecidable _) hadj]
    dsimp only [m]
    rw [hcancel ⟨(j, i), hadj⟩, smul_zero, zero_add, add_comm (u j) (u i), rho_smul_sub_half_add]
  rw [hout, hin, ← Finset.smul_sum, ← Finset.smul_sum, add_add_add_comm, ← smul_add]

/-- One step of `appendixEdgeDualUpdate` updates `aggDualX` by
`(ρ / 2) • (∑ j ∈ outNeighborFinset D i, (x' i - x' j) + ∑ j ∈ inNeighborFinset D i, (x' i - x' j))`
whenever `∀ a, st.α a + st.β a = 0`. -/
theorem aggDualX_step {D : Digraph V} {ρ : ℝ}
    (xNext : V → EuclideanSpace ℝ P) (wNext : V → EuclideanSpace ℝ E)
    (st : AppendixEdgeDualState D P E) (hcancel : ∀ a : DArc D, st.α a + st.β a = 0) (i : V) :
    aggDualX D (appendixEdgeDualUpdate ρ xNext wNext st).α
        (appendixEdgeDualUpdate ρ xNext wNext st).β i =
      aggDualX D st.α st.β i +
        (ρ / 2) • (∑ j ∈ outNeighborFinset D i, (xNext i - xNext j) +
          ∑ j ∈ inNeighborFinset D i, (xNext i - xNext j)) := by
  simpa only [aggDualX_def, appendixEdgeDualUpdate_def] using
    aggDual_step_aux ρ xNext st.α st.β hcancel i

/-- One step of `appendixEdgeDualUpdate` updates `aggDualW` by
`(ρ / 2) • (∑ j ∈ outNeighborFinset D i, (w' i - w' j) + ∑ j ∈ inNeighborFinset D i, (w' i - w' j))`
whenever `∀ a, st.γ a + st.δ a = 0`. -/
theorem aggDualW_step {D : Digraph V} {ρ : ℝ}
    (xNext : V → EuclideanSpace ℝ P) (wNext : V → EuclideanSpace ℝ E)
    (st : AppendixEdgeDualState D P E) (hcancel : ∀ a : DArc D, st.γ a + st.δ a = 0) (i : V) :
    aggDualW D (appendixEdgeDualUpdate ρ xNext wNext st).γ
        (appendixEdgeDualUpdate ρ xNext wNext st).δ i =
      aggDualW D st.γ st.δ i +
        (ρ / 2) • (∑ j ∈ outNeighborFinset D i, (wNext i - wNext j) +
          ∑ j ∈ inNeighborFinset D i, (wNext i - wNext j)) := by
  simpa only [aggDualW_def, appendixEdgeDualUpdate_def] using
    aggDual_step_aux ρ wNext st.γ st.δ hcancel i

/-- Zero-sum conservation law for `aggDualX`: whenever `∀ a, α a + β a = 0`,
`∑ i : V, aggDualX D α β i = 0`. -/
theorem sum_aggDualX_eq_zero (D : Digraph V) (α β : DArc D → EuclideanSpace ℝ P)
    (hcancel : ∀ a : DArc D, α a + β a = 0) : ∑ i : V, aggDualX D α β i = 0 := by
  classical
  simp_rw [aggDualX_def, Finset.sum_add_distrib]
  rw [← sum_dArc_eq_sum_outNeighborFinset D α, ← sum_dArc_eq_sum_inNeighborFinset D β,
    ← Finset.sum_add_distrib]
  exact Finset.sum_eq_zero fun a _ ↦ hcancel a

/-- Zero-sum conservation law for `aggDualW`: whenever `∀ a, γ a + δ a = 0`,
`∑ i : V, aggDualW D γ δ i = 0`. -/
theorem sum_aggDualW_eq_zero (D : Digraph V) (γ δ : DArc D → EuclideanSpace ℝ E)
    (hcancel : ∀ a : DArc D, γ a + δ a = 0) : ∑ i : V, aggDualW D γ δ i = 0 := by
  classical
  simp_rw [aggDualW_def, Finset.sum_add_distrib]
  rw [← sum_dArc_eq_sum_outNeighborFinset D γ, ← sum_dArc_eq_sum_inNeighborFinset D δ,
    ← Finset.sum_add_distrib]
  exact Finset.sum_eq_zero fun a _ ↦ hcancel a

variable [Fintype P] [Fintype E]

/-- Unscaled per-agent local augmented Lagrangian objective (repaired with incident-arc sums
`∑_{j ∈ N^+(i)} + ∑_{j ∈ N^-(i)}`), matching Appendix lines 1285–1289. -/
noncomputable def distLocalObjUnscaled (D : Digraph V)
    (fi : EuclideanSpace ℝ P × EuclideanSpace ℝ E → ℝ) (ρ : ℝ)
    (zᵢ μᵢ : EuclideanSpace ℝ E) (νᵢ : EuclideanSpace ℝ P) (ξᵢ : EuclideanSpace ℝ E)
    (x₀ : V → EuclideanSpace ℝ P) (w₀ : V → EuclideanSpace ℝ E) (i : V)
    (p : EuclideanSpace ℝ P × EuclideanSpace ℝ E) : ℝ :=
  fi p + ⟪μᵢ, zᵢ - p.2⟫_ℝ + (ρ / 2) * ‖zᵢ - p.2‖ ^ 2 + ⟪νᵢ, p.1⟫_ℝ +
    (ρ / 2) *
      (∑ j ∈ outNeighborFinset D i, ‖p.1 - (1 / 2 : ℝ) • (x₀ i + x₀ j)‖ ^ 2 +
        ∑ j ∈ inNeighborFinset D i, ‖p.1 - (1 / 2 : ℝ) • (x₀ i + x₀ j)‖ ^ 2) +
    ⟪ξᵢ, p.2⟫_ℝ +
    (ρ / 2) *
      (∑ j ∈ outNeighborFinset D i, ‖p.2 - (1 / 2 : ℝ) • (w₀ i + w₀ j)‖ ^ 2 +
        ∑ j ∈ inNeighborFinset D i, ‖p.2 - (1 / 2 : ℝ) • (w₀ i + w₀ j)‖ ^ 2)

/-- Definitional unfolding of `distLocalObjUnscaled`. -/
theorem distLocalObjUnscaled_def (D : Digraph V)
    (fi : EuclideanSpace ℝ P × EuclideanSpace ℝ E → ℝ) (ρ : ℝ)
    (zᵢ μᵢ : EuclideanSpace ℝ E) (νᵢ : EuclideanSpace ℝ P) (ξᵢ : EuclideanSpace ℝ E)
    (x₀ : V → EuclideanSpace ℝ P) (w₀ : V → EuclideanSpace ℝ E) (i : V)
    (p : EuclideanSpace ℝ P × EuclideanSpace ℝ E) :
    distLocalObjUnscaled D fi ρ zᵢ μᵢ νᵢ ξᵢ x₀ w₀ i p =
      fi p + ⟪μᵢ, zᵢ - p.2⟫_ℝ + (ρ / 2) * ‖zᵢ - p.2‖ ^ 2 + ⟪νᵢ, p.1⟫_ℝ +
        (ρ / 2) *
          (∑ j ∈ outNeighborFinset D i, ‖p.1 - (1 / 2 : ℝ) • (x₀ i + x₀ j)‖ ^ 2 +
            ∑ j ∈ inNeighborFinset D i, ‖p.1 - (1 / 2 : ℝ) • (x₀ i + x₀ j)‖ ^ 2) +
        ⟪ξᵢ, p.2⟫_ℝ +
        (ρ / 2) *
          (∑ j ∈ outNeighborFinset D i, ‖p.2 - (1 / 2 : ℝ) • (w₀ i + w₀ j)‖ ^ 2 +
            ∑ j ∈ inNeighborFinset D i, ‖p.2 - (1 / 2 : ℝ) • (w₀ i + w₀ j)‖ ^ 2) := rfl

/-- Scaled-dual per-agent local primal objective with the repaired `ρ` factors on `⟪νTilde, p.1⟫`
and `⟪ξTilde, p.2⟫` and repaired incident-arc sums `∑_{j ∈ N^+(i)} + ∑_{j ∈ N^-(i)}`. -/
noncomputable def distLocalObjScaled (D : Digraph V)
    (fi : EuclideanSpace ℝ P × EuclideanSpace ℝ E → ℝ) (ρ : ℝ)
    (zᵢ μTilde : EuclideanSpace ℝ E) (νTilde : EuclideanSpace ℝ P) (ξTilde : EuclideanSpace ℝ E)
    (x₀ : V → EuclideanSpace ℝ P) (w₀ : V → EuclideanSpace ℝ E) (i : V)
    (p : EuclideanSpace ℝ P × EuclideanSpace ℝ E) : ℝ :=
  fi p + (ρ / 2) * ‖zᵢ - p.2 + μTilde‖ ^ 2 + ρ * ⟪νTilde, p.1⟫_ℝ + ρ * ⟪ξTilde, p.2⟫_ℝ +
    (ρ / 2) *
      (∑ j ∈ outNeighborFinset D i, ‖p.1 - (1 / 2 : ℝ) • (x₀ i + x₀ j)‖ ^ 2 +
        ∑ j ∈ inNeighborFinset D i, ‖p.1 - (1 / 2 : ℝ) • (x₀ i + x₀ j)‖ ^ 2) +
    (ρ / 2) *
      (∑ j ∈ outNeighborFinset D i, ‖p.2 - (1 / 2 : ℝ) • (w₀ i + w₀ j)‖ ^ 2 +
        ∑ j ∈ inNeighborFinset D i, ‖p.2 - (1 / 2 : ℝ) • (w₀ i + w₀ j)‖ ^ 2)

/-- Definitional unfolding of `distLocalObjScaled`. -/
theorem distLocalObjScaled_def (D : Digraph V)
    (fi : EuclideanSpace ℝ P × EuclideanSpace ℝ E → ℝ) (ρ : ℝ)
    (zᵢ μTilde : EuclideanSpace ℝ E) (νTilde : EuclideanSpace ℝ P) (ξTilde : EuclideanSpace ℝ E)
    (x₀ : V → EuclideanSpace ℝ P) (w₀ : V → EuclideanSpace ℝ E) (i : V)
    (p : EuclideanSpace ℝ P × EuclideanSpace ℝ E) :
    distLocalObjScaled D fi ρ zᵢ μTilde νTilde ξTilde x₀ w₀ i p =
      fi p + (ρ / 2) * ‖zᵢ - p.2 + μTilde‖ ^ 2 + ρ * ⟪νTilde, p.1⟫_ℝ + ρ * ⟪ξTilde, p.2⟫_ℝ +
        (ρ / 2) *
          (∑ j ∈ outNeighborFinset D i, ‖p.1 - (1 / 2 : ℝ) • (x₀ i + x₀ j)‖ ^ 2 +
            ∑ j ∈ inNeighborFinset D i, ‖p.1 - (1 / 2 : ℝ) • (x₀ i + x₀ j)‖ ^ 2) +
        (ρ / 2) *
          (∑ j ∈ outNeighborFinset D i, ‖p.2 - (1 / 2 : ℝ) • (w₀ i + w₀ j)‖ ^ 2 +
            ∑ j ∈ inNeighborFinset D i, ‖p.2 - (1 / 2 : ℝ) • (w₀ i + w₀ j)‖ ^ 2) := rfl

private lemma lin_arc_sum_decouple {ι : Type*} [Fintype ι] (D : Digraph V) [DecidableRel D.Adj]
    (u : V → EuclideanSpace ℝ ι) (a b m : DArc D → EuclideanSpace ℝ ι) :
    ∑ e : DArc D, (⟪a e, u e.1.1 - m e⟫_ℝ + ⟪b e, u e.1.2 - m e⟫_ℝ) =
      ∑ i : V, ⟪∑ j ∈ outNeighborFinset D i,
          @dite _ (D.Adj i j) (Classical.propDecidable _) (fun h ↦ a ⟨(i, j), h⟩) (fun _ ↦ 0) +
        ∑ j ∈ inNeighborFinset D i,
          @dite _ (D.Adj j i) (Classical.propDecidable _) (fun h ↦ b ⟨(j, i), h⟩) (fun _ ↦ 0),
        u i⟫_ℝ - ∑ e : DArc D, ⟪a e + b e, m e⟫_ℝ := by
  have hsplit :
      ∑ e : DArc D, (⟪a e, u e.1.1 - m e⟫_ℝ + ⟪b e, u e.1.2 - m e⟫_ℝ) =
        ∑ e : DArc D, (⟪a e, u e.1.1⟫_ℝ + ⟪b e, u e.1.2⟫_ℝ) -
          ∑ e : DArc D, ⟪a e + b e, m e⟫_ℝ := by
    simp_rw [inner_sub_right, inner_add_left]
    rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun e _ ↦ by ring
  rw [hsplit, Finset.sum_add_distrib,
    sum_dArc_eq_sum_outNeighborFinset D (fun e ↦ ⟪a e, u e.1.1⟫_ℝ),
    sum_dArc_eq_sum_inNeighborFinset D (fun e ↦ ⟪b e, u e.1.2⟫_ℝ), ← Finset.sum_add_distrib]
  congr 1; refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [inner_add_left, sum_inner, sum_inner]
  congr 1
  · refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hadj : D.Adj i j := mem_outNeighborFinset.mp hj
    rw [@dite_eq_left (D.Adj i j) (Classical.propDecidable _) hadj,
      @dite_eq_left (D.Adj i j) (Classical.propDecidable _) hadj]
  · refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hadj : D.Adj j i := mem_inNeighborFinset.mp hj
    rw [@dite_eq_left (D.Adj j i) (Classical.propDecidable _) hadj,
      @dite_eq_left (D.Adj j i) (Classical.propDecidable _) hadj]

private lemma quad_arc_sum_mul_decouple {ι : Type*} [Fintype ι] (D : Digraph V)
    [DecidableRel D.Adj] (ρ : ℝ) (u u₀ : V → EuclideanSpace ℝ ι)
    (m : DArc D → EuclideanSpace ℝ ι)
    (hm : ∀ a : DArc D, m a = (1 / 2 : ℝ) • (u₀ a.1.1 + u₀ a.1.2)) :
    ∑ a : DArc D, ((ρ / 2) * ‖u a.1.1 - m a‖ ^ 2 + (ρ / 2) * ‖u a.1.2 - m a‖ ^ 2) =
      ∑ i : V, (ρ / 2) *
        (∑ j ∈ outNeighborFinset D i, ‖u i - (1 / 2 : ℝ) • (u₀ i + u₀ j)‖ ^ 2 +
          ∑ j ∈ inNeighborFinset D i, ‖u i - (1 / 2 : ℝ) • (u₀ i + u₀ j)‖ ^ 2) := by
  have hl :
      ∑ a : DArc D, ((ρ / 2) * ‖u a.1.1 - m a‖ ^ 2 + (ρ / 2) * ‖u a.1.2 - m a‖ ^ 2) =
        (ρ / 2) * ∑ a : DArc D, (‖u a.1.1 - m a‖ ^ 2 + ‖u a.1.2 - m a‖ ^ 2) := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [hl, Finset.sum_add_distrib,
    sum_dArc_eq_sum_outNeighborFinset D (fun a ↦ ‖u a.1.1 - m a‖ ^ 2),
    sum_dArc_eq_sum_inNeighborFinset D (fun a ↦ ‖u a.1.2 - m a‖ ^ 2),
    ← Finset.sum_add_distrib, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  congr 2
  · refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hadj : D.Adj i j := mem_outNeighborFinset.mp hj
    rw [@dite_eq_left (D.Adj i j) (Classical.propDecidable _) hadj, hm ⟨(i, j), hadj⟩]
  · refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hadj : D.Adj j i := mem_inNeighborFinset.mp hj
    rw [@dite_eq_left (D.Adj j i) (Classical.propDecidable _) hadj,
      hm ⟨(j, i), hadj⟩, add_comm (u₀ j) (u₀ i)]

/-- **Incident-arc decoupling identity**: when `t a = (x₀ a.1.1 + x₀ a.1.2) / 2` and
`s a = (w₀ a.1.1 + w₀ a.1.2) / 2`, `distConsensusLag` decomposes into the sum over `i : V` of
`distLocalObjUnscaled` minus a constant term independent of `(x, w)`. -/
theorem distConsensusLag_decouple_eq (D : Digraph V) [DecidableRel D.Adj]
    (f : V → EuclideanSpace ℝ P × EuclideanSpace ℝ E → ℝ) (ρ : ℝ)
    (x x₀ : V → EuclideanSpace ℝ P) (w z μ w₀ : V → EuclideanSpace ℝ E)
    (t : DArc D → EuclideanSpace ℝ P) (s : DArc D → EuclideanSpace ℝ E)
    (α β : DArc D → EuclideanSpace ℝ P) (γ δ : DArc D → EuclideanSpace ℝ E)
    (ht : ∀ a : DArc D, t a = (1 / 2 : ℝ) • (x₀ a.1.1 + x₀ a.1.2))
    (hs : ∀ a : DArc D, s a = (1 / 2 : ℝ) • (w₀ a.1.1 + w₀ a.1.2)) :
    distConsensusLag D f ρ x w z μ t s α β γ δ =
      (∑ i : V,
          distLocalObjUnscaled D (f i) ρ (z i) (μ i)
            (aggDualX D α β i) (aggDualW D γ δ i) x₀ w₀ i (x i, w i)) -
        ∑ a : DArc D, (⟪α a + β a, t a⟫_ℝ + ⟪γ a + δ a, s a⟫_ℝ) := by
  have harc_reorg :
      ∑ a : DArc D, (⟪α a, x a.1.1 - t a⟫_ℝ + (ρ / 2) * ‖x a.1.1 - t a‖ ^ 2 +
        ⟪β a, x a.1.2 - t a⟫_ℝ + (ρ / 2) * ‖x a.1.2 - t a‖ ^ 2 +
        ⟪γ a, w a.1.1 - s a⟫_ℝ + (ρ / 2) * ‖w a.1.1 - s a‖ ^ 2 +
        ⟪δ a, w a.1.2 - s a⟫_ℝ + (ρ / 2) * ‖w a.1.2 - s a‖ ^ 2) =
        ∑ a : DArc D, (⟪α a, x a.1.1 - t a⟫_ℝ + ⟪β a, x a.1.2 - t a⟫_ℝ) +
        ∑ a : DArc D, ((ρ / 2) * ‖x a.1.1 - t a‖ ^ 2 + (ρ / 2) * ‖x a.1.2 - t a‖ ^ 2) +
        ∑ a : DArc D, (⟪γ a, w a.1.1 - s a⟫_ℝ + ⟪δ a, w a.1.2 - s a⟫_ℝ) +
        ∑ a : DArc D, ((ρ / 2) * ‖w a.1.1 - s a‖ ^ 2 + (ρ / 2) * ‖w a.1.2 - s a‖ ^ 2) := by
    simp only [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [distConsensusLag_def, harc_reorg, lin_arc_sum_decouple D x α β t,
    lin_arc_sum_decouple D w γ δ s, quad_arc_sum_mul_decouple D ρ x x₀ t ht,
    quad_arc_sum_mul_decouple D ρ w w₀ s hs]
  simp only [distLocalObjUnscaled_def, aggDualX_def, aggDualW_def, Finset.sum_add_distrib]
  ring

/-- **Primal product minimization decoupling**: when `(t, s)` are edge midpoints of `(x₀, w₀)`
and `(x i, w i) ∈ localSigma 𝒳 (g i)` for all `i`, minimizing `distConsensusLag` over
`Set.univ.pi (fun i ↦ localSigma 𝒳 (g i))` is equivalent to each agent `(x i, w i)` minimizing
`distLocalObjUnscaled` over `localSigma 𝒳 (g i)`. -/
theorem isMinOn_distConsensusLag_iff_forall_distLocalObjUnscaled {Q : Type*} {D : Digraph V}
    [DecidableRel D.Adj] (f : V → EuclideanSpace ℝ P × EuclideanSpace ℝ E → ℝ) (ρ : ℝ)
    {𝒳 : Set (EuclideanSpace ℝ P)} {g : V → EuclideanSpace ℝ P × EuclideanSpace ℝ E → Q → ℝ}
    (x x₀ : V → EuclideanSpace ℝ P) (w z μ w₀ : V → EuclideanSpace ℝ E)
    (t : DArc D → EuclideanSpace ℝ P) (s : DArc D → EuclideanSpace ℝ E)
    (α β : DArc D → EuclideanSpace ℝ P) (γ δ : DArc D → EuclideanSpace ℝ E)
    (ht : ∀ a : DArc D, t a = (1 / 2 : ℝ) • (x₀ a.1.1 + x₀ a.1.2))
    (hs : ∀ a : DArc D, s a = (1 / 2 : ℝ) • (w₀ a.1.1 + w₀ a.1.2))
    (hfeas : ∀ i : V, (x i, w i) ∈ localSigma 𝒳 (g i)) :
    IsMinOn
        (fun p : V → EuclideanSpace ℝ P × EuclideanSpace ℝ E ↦
          distConsensusLag D f ρ (fun i ↦ (p i).1) (fun i ↦ (p i).2) z μ t s α β γ δ)
        (Set.univ.pi fun i ↦ localSigma 𝒳 (g i)) (fun i ↦ (x i, w i)) ↔
      ∀ i : V, IsMinOn
        (distLocalObjUnscaled D (f i) ρ (z i) (μ i)
          (aggDualX D α β i) (aggDualW D γ δ i) x₀ w₀ i)
        (localSigma 𝒳 (g i)) (x i, w i) := by
  classical
  have hdec : ∀ p : V → EuclideanSpace ℝ P × EuclideanSpace ℝ E,
      distConsensusLag D f ρ (fun i ↦ (p i).1) (fun i ↦ (p i).2) z μ t s α β γ δ =
        (∑ i : V, distLocalObjUnscaled D (f i) ρ (z i) (μ i)
            (aggDualX D α β i) (aggDualW D γ δ i) x₀ w₀ i (p i)) -
          ∑ a : DArc D, (⟪α a + β a, t a⟫_ℝ + ⟪γ a + δ a, s a⟫_ℝ) := fun p ↦ by
    simpa only [Prod.mk.eta] using
      distConsensusLag_decouple_eq D f ρ (fun i ↦ (p i).1) x₀ (fun i ↦ (p i).2) z μ w₀ t s
        α β γ δ ht hs
  simp only [isMinOn_iff, hdec]
  constructor
  · intro hmin i q hq
    let p : V → EuclideanSpace ℝ P × EuclideanSpace ℝ E := fun j ↦
      if j = i then q else (x j, w j)
    have hp_mem : p ∈ Set.univ.pi fun j ↦ localSigma 𝒳 (g j) := fun j _ ↦ by
      dsimp only [p]; split_ifs with hji
      · subst hji; exact hq
      · exact hfeas j
    have hle := hmin p hp_mem
    have hsum_le :
        ∑ j : V, distLocalObjUnscaled D (f j) ρ (z j) (μ j)
            (aggDualX D α β j) (aggDualW D γ δ j) x₀ w₀ j (x j, w j) ≤
          ∑ j : V, distLocalObjUnscaled D (f j) ρ (z j) (μ j)
            (aggDualX D α β j) (aggDualW D γ δ j) x₀ w₀ j (p j) := by linarith
    have hsplit_lhs := Finset.add_sum_erase Finset.univ
      (fun j ↦ distLocalObjUnscaled D (f j) ρ (z j) (μ j)
        (aggDualX D α β j) (aggDualW D γ δ j) x₀ w₀ j (x j, w j)) (Finset.mem_univ i)
    have hsplit_rhs := Finset.add_sum_erase Finset.univ
      (fun j ↦ distLocalObjUnscaled D (f j) ρ (z j) (μ j)
        (aggDualX D α β j) (aggDualW D γ δ j) x₀ w₀ j (p j)) (Finset.mem_univ i)
    have herase :
        ∑ j ∈ Finset.univ.erase i, distLocalObjUnscaled D (f j) ρ (z j) (μ j)
            (aggDualX D α β j) (aggDualW D γ δ j) x₀ w₀ j (p j) =
          ∑ j ∈ Finset.univ.erase i, distLocalObjUnscaled D (f j) ρ (z j) (μ j)
            (aggDualX D α β j) (aggDualW D γ δ j) x₀ w₀ j (x j, w j) :=
      Finset.sum_congr rfl fun j hj ↦ by
        dsimp only [p]; rw [ite_eq_right (Finset.mem_erase.mp hj).1]
    have hpi : p i = q := by simp [p]
    rw [← hsplit_lhs, ← hsplit_rhs, herase, hpi] at hsum_le; linarith
  · intro hmin p hp
    have hsum := Finset.sum_le_sum (s := Finset.univ) fun i _ ↦ hmin i (p i) (hp i (Set.mem_univ i))
    linarith

/-- Exact algebraic relation between `distLocalObjUnscaled` at `(ρ • μTilde, ρ • νTilde,
ρ • ξTilde)` and `distLocalObjScaled` at `(μTilde, νTilde, ξTilde)`. -/
theorem distLocalObjUnscaled_eq_distLocalObjScaled_sub (D : Digraph V)
    (fi : EuclideanSpace ℝ P × EuclideanSpace ℝ E → ℝ) (ρ : ℝ)
    (zᵢ μTilde : EuclideanSpace ℝ E) (νTilde : EuclideanSpace ℝ P) (ξTilde : EuclideanSpace ℝ E)
    (x₀ : V → EuclideanSpace ℝ P) (w₀ : V → EuclideanSpace ℝ E) (i : V)
    (p : EuclideanSpace ℝ P × EuclideanSpace ℝ E) :
    distLocalObjUnscaled D fi ρ zᵢ (ρ • μTilde) (ρ • νTilde) (ρ • ξTilde) x₀ w₀ i p =
      distLocalObjScaled D fi ρ zᵢ μTilde νTilde ξTilde x₀ w₀ i p - (ρ / 2) * ‖μTilde‖ ^ 2 := by
  simp only [distLocalObjUnscaled_def, distLocalObjScaled_def, norm_add_sq_real,
    real_inner_smul_left]
  rw [real_inner_comm (zᵢ - p.2) μTilde]; ring

/-- Rescaling equivalence (`μ = ρ • μTilde`, `ν = ρ • νTilde`, `ξ = ρ • ξTilde`): minimizing
`distLocalObjUnscaled` over `S` is equivalent to minimizing `distLocalObjScaled` over `S`. -/
theorem isMinOn_distLocalObjUnscaled_iff_scaled (D : Digraph V)
    (fi : EuclideanSpace ℝ P × EuclideanSpace ℝ E → ℝ) (ρ : ℝ)
    (zᵢ μTilde : EuclideanSpace ℝ E) (νTilde : EuclideanSpace ℝ P) (ξTilde : EuclideanSpace ℝ E)
    (x₀ : V → EuclideanSpace ℝ P) (w₀ : V → EuclideanSpace ℝ E) (i : V)
    (S : Set (EuclideanSpace ℝ P × EuclideanSpace ℝ E))
    (p : EuclideanSpace ℝ P × EuclideanSpace ℝ E) :
    IsMinOn (distLocalObjUnscaled D fi ρ zᵢ (ρ • μTilde) (ρ • νTilde) (ρ • ξTilde) x₀ w₀ i)
        S p ↔
      IsMinOn (distLocalObjScaled D fi ρ zᵢ μTilde νTilde ξTilde x₀ w₀ i) S p := by
  simp only [isMinOn_iff, distLocalObjUnscaled_eq_distLocalObjScaled_sub]
  exact forall₂_congr fun q _ ↦ ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩

private lemma convexOn_norm_sq_comp_linear {M ι₂ : Type*} [AddCommMonoid M] [Module ℝ M]
    [Fintype ι₂] {S : Set M} (hS : Convex ℝ S) (L : M →ₗ[ℝ] EuclideanSpace ℝ ι₂)
    (c : EuclideanSpace ℝ ι₂) : ConvexOn ℝ S (fun p ↦ ‖L p - c‖ ^ 2) := by
  refine ⟨hS, fun x _ y _ a b ha hb hab ↦ ?_⟩
  have hlin : L (a • x + b • y) - c = a • (L x - c) + b • (L y - c) := by
    rw [smul_sub, smul_sub, sub_add_sub_comm, ← add_smul, hab, one_smul, map_add, map_smul,
      map_smul]
  have hquad_uv : ∀ u v : EuclideanSpace ℝ ι₂,
      a * ‖u‖ ^ 2 + b * ‖v‖ ^ 2 - ‖a • u + b • v‖ ^ 2 = (a * b) * ‖u - v‖ ^ 2 := fun u v ↦ by
    rw [norm_add_sq_real, norm_sub_sq_real, norm_smul, norm_smul, Real.norm_of_nonneg ha,
      Real.norm_of_nonneg hb, inner_smul_left, inner_smul_right, conj_trivial]
    have ha2 : a = a * (a + b) := by rw [hab, mul_one]
    have hb2 : b = b * (a + b) := by rw [hab, mul_one]
    conv_lhs => lhs; lhs; rw [ha2]
    conv_lhs => lhs; rhs; rw [hb2]
    ring
  have hquad := hquad_uv (L x - c) (L y - c)
  have hnonneg : 0 ≤ (a * b) * ‖(L x - c) - (L y - c)‖ ^ 2 :=
    mul_nonneg (mul_nonneg ha hb) (sq_nonneg _)
  dsimp only; rw [hlin]; dsimp only [smul_eq_mul]; linarith

private lemma convexOn_mul_inner_comp_linear {M ι : Type*} [AddCommMonoid M] [Module ℝ M]
    [Fintype ι] {S : Set M} (hS : Convex ℝ S) (ρ : ℝ) (v : EuclideanSpace ℝ ι)
    (L : M →ₗ[ℝ] EuclideanSpace ℝ ι) : ConvexOn ℝ S (fun p ↦ ρ * ⟪v, L p⟫_ℝ) :=
  ⟨hS, fun x _ y _ a b _ _ _ ↦ by
    simp only [map_add, map_smul, inner_add_right, real_inner_smul_right, smul_eq_mul]
    ring_nf; exact le_rfl⟩

private lemma convexOn_sum_norm_sq_comp_linear {V M ι : Type*} [AddCommMonoid M] [Module ℝ M]
    [Fintype ι] {S : Set M} (hS : Convex ℝ S) (L : M →ₗ[ℝ] EuclideanSpace ℝ ι)
    (T : Finset V) (c : V → EuclideanSpace ℝ ι) :
    ConvexOn ℝ S (fun p ↦ ∑ j ∈ T, ‖L p - c j‖ ^ 2) := by
  classical
  induction T using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact convexOn_const 0 hS
  | @insert j s hjs ih =>
    simp_rw [Finset.sum_insert hjs]; exact (convexOn_norm_sq_comp_linear hS L (c j)).add ih

/-- **Convexity of the distributed primal subproblem**: if `fi` is convex on a convex set `S`
and `0 ≤ ρ`, then `distLocalObjScaled` is convex on `S`. -/
theorem convexOn_distLocalObjScaled (D : Digraph V)
    {fi : EuclideanSpace ℝ P × EuclideanSpace ℝ E → ℝ}
    {S : Set (EuclideanSpace ℝ P × EuclideanSpace ℝ E)} (hfi : ConvexOn ℝ S fi)
    {ρ : ℝ} (hρ : 0 ≤ ρ)
    (zᵢ μTilde : EuclideanSpace ℝ E) (νTilde : EuclideanSpace ℝ P) (ξTilde : EuclideanSpace ℝ E)
    (x₀ : V → EuclideanSpace ℝ P) (w₀ : V → EuclideanSpace ℝ E) (i : V) :
    ConvexOn ℝ S (distLocalObjScaled D fi ρ zᵢ μTilde νTilde ξTilde x₀ w₀ i) := by
  have hS : Convex ℝ S := hfi.1
  have hhalf : 0 ≤ ρ / 2 := div_nonneg hρ zero_le_two
  have hnorm_z : ConvexOn ℝ S (fun p : EuclideanSpace ℝ P × EuclideanSpace ℝ E ↦
      (ρ / 2) * ‖zᵢ - p.2 + μTilde‖ ^ 2) := by
    have hL := (convexOn_norm_sq_comp_linear hS
      (-LinearMap.snd ℝ (EuclideanSpace ℝ P) (EuclideanSpace ℝ E)) (-(zᵢ + μTilde))).smul hhalf
    refine hL.congr fun p _ ↦ ?_
    simp only [LinearMap.neg_apply, LinearMap.snd_apply, sub_neg_eq_add, smul_eq_mul]
    congr 2; abel_nf
  have hlin1 := convexOn_mul_inner_comp_linear hS ρ νTilde
    (LinearMap.fst ℝ (EuclideanSpace ℝ P) (EuclideanSpace ℝ E))
  have hlin2 := convexOn_mul_inner_comp_linear hS ρ ξTilde
    (LinearMap.snd ℝ (EuclideanSpace ℝ P) (EuclideanSpace ℝ E))
  have hqx := ((convexOn_sum_norm_sq_comp_linear hS
      (LinearMap.fst ℝ (EuclideanSpace ℝ P) (EuclideanSpace ℝ E)) (outNeighborFinset D i)
      (fun j ↦ (1 / 2 : ℝ) • (x₀ i + x₀ j))).add
    (convexOn_sum_norm_sq_comp_linear hS
      (LinearMap.fst ℝ (EuclideanSpace ℝ P) (EuclideanSpace ℝ E)) (inNeighborFinset D i)
      (fun j ↦ (1 / 2 : ℝ) • (x₀ i + x₀ j)))).smul hhalf
  have hqw := ((convexOn_sum_norm_sq_comp_linear hS
      (LinearMap.snd ℝ (EuclideanSpace ℝ P) (EuclideanSpace ℝ E)) (outNeighborFinset D i)
      (fun j ↦ (1 / 2 : ℝ) • (w₀ i + w₀ j))).add
    (convexOn_sum_norm_sq_comp_linear hS
      (LinearMap.snd ℝ (EuclideanSpace ℝ P) (EuclideanSpace ℝ E)) (inNeighborFinset D i)
      (fun j ↦ (1 / 2 : ℝ) • (w₀ i + w₀ j)))).smul hhalf
  refine (((((hfi.add hnorm_z).add hlin1).add hlin2).add hqx).add hqw).congr fun p _ ↦ ?_
  simp only [Pi.add_apply, smul_eq_mul, LinearMap.coe_fst, LinearMap.coe_snd,
    distLocalObjScaled_def]

end AggDualAndDecoupling

/-- **Missing-`ρ` scaled-dual subproblem discrepancy**: on `K_2` (`Fin 2`, `ρ = 2`, `f = 0`,
nonzero `νTilde`), omitting the factor `ρ` on `⟪νTilde, x⟫` in the scaled-dual primal subproblem
yields a strictly different unique minimizer (`-1/4` vs. `-1/2`). -/
theorem exists_missing_rho_scaled_subproblem_discrepancy :
    let D : Digraph (Fin 2) := (⊤ : SimpleGraph (Fin 2)).toDigraph
    let 𝒳 : Set (EuclideanSpace ℝ (Fin 1)) := Set.univ
    let g : Fin 2 → EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1) → Fin 1 → ℝ :=
      fun _ _ _ ↦ 0
    let νTilde : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 (fun _ ↦ (1 : ℝ))
    let paperObj : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1) → ℝ := fun p ↦
      (2 / 2 : ℝ) * ‖(0 : EuclideanSpace ℝ (Fin 1)) - p.2 + 0‖ ^ 2 +
        ⟪νTilde, p.1⟫_ℝ + ⟪(0 : EuclideanSpace ℝ (Fin 1)), p.2⟫_ℝ +
        (2 / 2 : ℝ) *
          (∑ _j ∈ outNeighborFinset D 0,
              ‖p.1 - (1 / 2 : ℝ) • ((0 : EuclideanSpace ℝ (Fin 1)) + 0)‖ ^ 2 +
            ∑ _j ∈ inNeighborFinset D 0,
              ‖p.1 - (1 / 2 : ℝ) • ((0 : EuclideanSpace ℝ (Fin 1)) + 0)‖ ^ 2) +
        (2 / 2 : ℝ) *
          (∑ _j ∈ outNeighborFinset D 0,
              ‖p.2 - (1 / 2 : ℝ) • ((0 : EuclideanSpace ℝ (Fin 1)) + 0)‖ ^ 2 +
            ∑ _j ∈ inNeighborFinset D 0,
              ‖p.2 - (1 / 2 : ℝ) • ((0 : EuclideanSpace ℝ (Fin 1)) + 0)‖ ^ 2)
    ∃ pTrue pPaper : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1),
      pTrue ∈ localSigma 𝒳 (g 0) ∧ pPaper ∈ localSigma 𝒳 (g 0) ∧ pTrue ≠ pPaper ∧
      IsMinOn (distLocalObjScaled D (fun _ ↦ 0) 2 0 0 νTilde 0 0 0 0)
        (localSigma 𝒳 (g 0)) pTrue ∧
      IsMinOn paperObj (localSigma 𝒳 (g 0)) pPaper ∧
      ¬ IsMinOn paperObj (localSigma 𝒳 (g 0)) pTrue ∧
      ¬ IsMinOn (distLocalObjScaled D (fun _ ↦ 0) 2 0 0 νTilde 0 0 0 0)
        (localSigma 𝒳 (g 0)) pPaper := by
  dsimp only
  let pTrue : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1) :=
    (WithLp.toLp 2 (fun _ ↦ (-1 / 2 : ℝ)), 0)
  let pPaper : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1) :=
    (WithLp.toLp 2 (fun _ ↦ (-1 / 4 : ℝ)), 0)
  have hout : outNeighborFinset (⊤ : SimpleGraph (Fin 2)).toDigraph 0 = {1} := by
    ext j; fin_cases j <;> simp [mem_outNeighborFinset, SimpleGraph.toDigraph_adj]
  have hin : inNeighborFinset (⊤ : SimpleGraph (Fin 2)).toDigraph 0 = {1} := by
    ext j; fin_cases j <;> simp [mem_inNeighborFinset, SimpleGraph.toDigraph_adj]
  have hnorm_eval : ∀ u : EuclideanSpace ℝ (Fin 1), ‖u‖ ^ 2 = (u 0) ^ 2 := fun u ↦ by
    rw [EuclideanSpace.real_norm_sq_eq]; simp
  have hinner_eval : ∀ u : EuclideanSpace ℝ (Fin 1),
      ⟪WithLp.toLp 2 (fun _ : Fin 1 ↦ (1 : ℝ)), u⟫_ℝ = u 0 := fun u ↦ by
    rw [PiLp.inner_apply]; simp [RCLike.inner_apply]
  have heval_true : ∀ p : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1),
      distLocalObjScaled (⊤ : SimpleGraph (Fin 2)).toDigraph (fun _ ↦ 0) 2 0 0
          (WithLp.toLp 2 (fun _ ↦ (1 : ℝ))) 0 0 0 0 p =
        2 * (p.1 0) ^ 2 + 2 * p.1 0 + 3 * (p.2 0) ^ 2 := fun p ↦ by
    simp only [distLocalObjScaled_def, hout, hin, Finset.sum_singleton, Pi.zero_apply, add_zero,
      smul_zero, sub_zero, zero_sub, norm_neg, inner_zero_left, mul_zero]
    rw [hnorm_eval p.1, hnorm_eval p.2, hinner_eval p.1]
    ring
  have heval_paper : ∀ p : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1),
      (2 / 2 : ℝ) * ‖(0 : EuclideanSpace ℝ (Fin 1)) - p.2 + 0‖ ^ 2 +
        ⟪WithLp.toLp 2 (fun _ : Fin 1 ↦ (1 : ℝ)), p.1⟫_ℝ +
        ⟪(0 : EuclideanSpace ℝ (Fin 1)), p.2⟫_ℝ +
        (2 / 2 : ℝ) *
          (∑ _j ∈ outNeighborFinset (⊤ : SimpleGraph (Fin 2)).toDigraph 0,
              ‖p.1 - (1 / 2 : ℝ) • ((0 : EuclideanSpace ℝ (Fin 1)) + 0)‖ ^ 2 +
            ∑ _j ∈ inNeighborFinset (⊤ : SimpleGraph (Fin 2)).toDigraph 0,
              ‖p.1 - (1 / 2 : ℝ) • ((0 : EuclideanSpace ℝ (Fin 1)) + 0)‖ ^ 2) +
        (2 / 2 : ℝ) *
          (∑ _j ∈ outNeighborFinset (⊤ : SimpleGraph (Fin 2)).toDigraph 0,
              ‖p.2 - (1 / 2 : ℝ) • ((0 : EuclideanSpace ℝ (Fin 1)) + 0)‖ ^ 2 +
            ∑ _j ∈ inNeighborFinset (⊤ : SimpleGraph (Fin 2)).toDigraph 0,
              ‖p.2 - (1 / 2 : ℝ) • ((0 : EuclideanSpace ℝ (Fin 1)) + 0)‖ ^ 2) =
        2 * (p.1 0) ^ 2 + p.1 0 + 3 * (p.2 0) ^ 2 := fun p ↦ by
    simp only [hout, hin, Finset.sum_singleton, smul_zero, add_zero, sub_zero, zero_sub,
      norm_neg, inner_zero_left]
    rw [hnorm_eval p.1, hnorm_eval p.2, hinner_eval p.1]; ring
  have hpTrue_mem : pTrue ∈ localSigma (Set.univ : Set (EuclideanSpace ℝ (Fin 1)))
      (fun _ (_ : Fin 1) ↦ (0 : ℝ)) :=
    ⟨Set.mem_univ _, zero_mem_unitCube _, fun _ ↦ le_rfl⟩
  have hpPaper_mem : pPaper ∈ localSigma (Set.univ : Set (EuclideanSpace ℝ (Fin 1)))
      (fun _ (_ : Fin 1) ↦ (0 : ℝ)) :=
    ⟨Set.mem_univ _, zero_mem_unitCube _, fun _ ↦ le_rfl⟩
  refine ⟨pTrue, pPaper, hpTrue_mem, hpPaper_mem, ?_, ?_, ?_, ?_, ?_⟩
  · intro heq
    have h0 := congrArg (fun p : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1) ↦ p.1 0) heq
    norm_num [pTrue, pPaper] at h0
  · rw [isMinOn_iff]; intro q _; rw [heval_true pTrue, heval_true q]
    change 2 * (-1 / 2 : ℝ) ^ 2 + 2 * (-1 / 2) + 3 * (0 : ℝ) ^ 2 ≤ _
    nlinarith [sq_nonneg (q.1 0 + 1 / 2), sq_nonneg (q.2 0)]
  · rw [isMinOn_iff]; intro q _; rw [heval_paper pPaper, heval_paper q]
    change 2 * (-1 / 4 : ℝ) ^ 2 + (-1 / 4) + 3 * (0 : ℝ) ^ 2 ≤ _
    nlinarith [sq_nonneg (q.1 0 + 1 / 4), sq_nonneg (q.2 0)]
  · intro hmin
    have hle : _ ≤ _ := hmin hpPaper_mem
    dsimp only at hle
    rw [heval_paper pTrue, heval_paper pPaper] at hle
    norm_num [pTrue, pPaper] at hle
  · intro hmin
    have hle : _ ≤ _ := hmin hpTrue_mem
    rw [heval_true pPaper, heval_true pTrue] at hle
    norm_num [pTrue, pPaper] at hle

end AppendixDerivation

/-! ### Distributed `z`-Subproblem Equivalences and Stopping Residual -/

section PropositionAndResidual

/-- **Undirected distributed `z`-update equivalence**: for every
agent `i`, minimizing `‖z' - w i + μ i‖^2` over `spanningTreeIndicatorSet G` at `z i` is
equivalent to minimizing `⟪z', μ i - w i⟫_ℝ` over `spanningTreeIndicatorSet G`. -/
theorem distributed_admm_z_update_iff_mst {V Vg : Type*} [Finite Vg] [DecidableEq Vg]
    {G : SimpleGraph Vg} [Fintype G.edgeSet] (w μ z : V → EuclideanSpace ℝ G.edgeFinset)
    (hz : ∀ i, z i ∈ spanningTreeIndicatorSet G) :
    (∀ i, IsMinOn (fun z' ↦ ‖z' - w i + μ i‖ ^ 2) (spanningTreeIndicatorSet G) (z i)) ↔
      ∀ i, IsMinOn (fun z' ↦ ⟪z', μ i - w i⟫_ℝ) (spanningTreeIndicatorSet G) (z i) := by
  let _ : Fintype Vg := Fintype.ofFinite Vg
  refine forall_congr' fun i ↦ ?_
  have hexpand : ∀ z' ∈ spanningTreeIndicatorSet G,
      ‖z' - w i + μ i‖ ^ 2 =
        ((Fintype.card Vg : ℝ) - 1) + ‖μ i - w i‖ ^ 2 + 2 * ⟪z', μ i - w i⟫_ℝ := fun z' hz' ↦ by
    have hnorm' := norm_sq_eq_card_sub_one_of_mem_spanningTreeIndicatorSet hz'
    have hsplit : z' - w i + μ i = z' + (μ i - w i) := by abel
    rw [hsplit, norm_add_sq_real, hnorm']; ring
  simp only [isMinOn_iff]
  refine ⟨fun h z' hz' ↦ ?_, fun h z' hz' ↦ ?_⟩
  · have hle := h z' hz'; rw [hexpand (z i) (hz i), hexpand z' hz'] at hle; linarith
  · have hle := h z' hz'; rw [hexpand (z i) (hz i), hexpand z' hz']; linarith

/-- **Directed distributed `z`-update equivalence**: for every agent
`i`, minimizing `‖z' - w i + μ i‖^2` over `arborescenceIndicatorSet E r` at `z i` is equivalent
to minimizing `⟪z', μ i - w i⟫_ℝ` over `arborescenceIndicatorSet E r`. -/
theorem distributed_admm_z_update_iff_mwra {V Va : Type*} [Finite Va]
    {Q : Va → Va → Type*} {E : Finset (Σ u v, Q u v)} {r : Va}
    (w μ z : V → EuclideanSpace ℝ E) (hz : ∀ i, z i ∈ arborescenceIndicatorSet E r) :
    (∀ i, IsMinOn (fun z' ↦ ‖z' - w i + μ i‖ ^ 2) (arborescenceIndicatorSet E r) (z i)) ↔
      ∀ i, IsMinOn (fun z' ↦ ⟪z', μ i - w i⟫_ℝ) (arborescenceIndicatorSet E r) (z i) := by
  refine forall_congr' fun i ↦ ?_
  have heq : (fun z' : EuclideanSpace ℝ E ↦ ‖z' - w i + μ i‖ ^ 2) =
      fun z' ↦ ‖z' + (μ i - w i)‖ ^ 2 := by ext z'; abel_nf
  rw [heq]
  exact isMinOn_norm_sq_add_arborescenceIndicatorSet_iff (hz i) (μ i - w i)

/-- Per-agent primal and scaled-dual iterate state `(x, w, z, μ, ν, ξ)` of distributed ADMM. -/
@[ext]
structure DistAdmmState (V P E : Type*) where
  /-- Agent continuous primal variables `x^i`. -/
  x : V → EuclideanSpace ℝ P
  /-- Agent relaxed surrogate variables `w^i`. -/
  w : V → EuclideanSpace ℝ E
  /-- Agent discrete tree-indicator variables `z^i`. -/
  z : V → EuclideanSpace ℝ E
  /-- Agent coupling multipliers `μ^i`. -/
  μ : V → EuclideanSpace ℝ E
  /-- Agent aggregated consensus multipliers `ν^i` for `x`. -/
  ν : V → EuclideanSpace ℝ P
  /-- Agent aggregated consensus multipliers `ξ^i` for `w`. -/
  ξ : V → EuclideanSpace ℝ E

section Residual
variable {V P E : Type*} [Fintype V] [Fintype P] [Fintype E]

/-- Distributed stopping residual averaging per-agent primal and dual iterate
changes over `V`. -/
noncomputable def distResidual (curr prev : DistAdmmState V P E) : ℝ :=
  (1 / (Fintype.card V : ℝ)) *
    ∑ i : V,
      (‖(curr.μ i, curr.ν i, curr.ξ i) - (prev.μ i, prev.ν i, prev.ξ i)‖ +
        ‖(curr.x i, curr.w i) - (prev.x i, prev.w i)‖)

/-- Definitional unfolding of `distResidual`. -/
theorem distResidual_def (curr prev : DistAdmmState V P E) :
    distResidual curr prev =
      (1 / (Fintype.card V : ℝ)) *
        ∑ i : V,
          (‖(curr.μ i, curr.ν i, curr.ξ i) - (prev.μ i, prev.ν i, prev.ξ i)‖ +
            ‖(curr.x i, curr.w i) - (prev.x i, prev.w i)‖) := rfl

/-- The distributed stopping residual `distResidual` is always nonnegative. -/
theorem distResidual_nonneg (curr prev : DistAdmmState V P E) : 0 ≤ distResidual curr prev := by
  rw [distResidual_def]; positivity

/-- For any nonempty finite agent set `V`, `distResidual curr prev = 0` holds if and only if
`(μ, ν, ξ, x, w)` are unchanged across every agent `i`. -/
theorem distResidual_eq_zero_iff [Nonempty V] (curr prev : DistAdmmState V P E) :
    distResidual curr prev = 0 ↔
      ∀ i : V, curr.μ i = prev.μ i ∧ curr.ν i = prev.ν i ∧ curr.ξ i = prev.ξ i ∧
        curr.x i = prev.x i ∧ curr.w i = prev.w i := by
  rw [distResidual_def]
  have hcard : (0 : ℝ) < 1 / (Fintype.card V : ℝ) := by
    have hpos : (0 : ℝ) < Fintype.card V := Nat.cast_pos.mpr Fintype.card_pos
    positivity
  have hterm_nn : ∀ i : V,
      0 ≤ ‖(curr.μ i, curr.ν i, curr.ξ i) - (prev.μ i, prev.ν i, prev.ξ i)‖ +
        ‖(curr.x i, curr.w i) - (prev.x i, prev.w i)‖ := fun i ↦ by positivity
  rw [mul_eq_zero, or_iff_right hcard.ne',
    Finset.sum_eq_zero_iff_of_nonneg (fun i _ ↦ hterm_nn i)]
  refine forall_congr' fun i ↦ ?_
  have hn1 : 0 ≤ ‖(curr.μ i, curr.ν i, curr.ξ i) - (prev.μ i, prev.ν i, prev.ξ i)‖ :=
    norm_nonneg _
  have hn2 : 0 ≤ ‖(curr.x i, curr.w i) - (prev.x i, prev.w i)‖ := norm_nonneg _
  simp only [Finset.mem_univ, forall_true_left, add_eq_zero_iff_of_nonneg hn1 hn2, norm_eq_zero,
    sub_eq_zero, Prod.mk.injEq]
  tauto

private lemma arc_eq_of_laplacian_eq_zero {ι : Type*} [Finite ι]
    (D : Digraph V) (u : V → EuclideanSpace ℝ ι)
    (hzero : ∀ i : V,
      (1 / 2 : ℝ) • (∑ j ∈ outNeighborFinset D i, (u i - u j) +
        ∑ j ∈ inNeighborFinset D i, (u i - u j)) = 0) :
    ∀ a : DArc D, u a.1.1 = u a.1.2 := by
  classical
  let _ : Fintype ι := Fintype.ofFinite ι
  have hquad :
      ∑ i : V, ⟪u i, ∑ j ∈ outNeighborFinset D i, (u i - u j) +
          ∑ j ∈ inNeighborFinset D i, (u i - u j)⟫_ℝ =
        ∑ a : DArc D, ‖u a.1.1 - u a.1.2‖ ^ 2 := by
    have hout :
        ∑ i : V, ⟪u i, ∑ j ∈ outNeighborFinset D i, (u i - u j)⟫_ℝ =
          ∑ a : DArc D, ⟪u a.1.1, u a.1.1 - u a.1.2⟫_ℝ := by
      rw [sum_dArc_eq_sum_outNeighborFinset D (fun a ↦ ⟪u a.1.1, u a.1.1 - u a.1.2⟫_ℝ)]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [inner_sum]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      dsimp only; rw [dite_eq_left (mem_outNeighborFinset.mp hj)]
    have hin :
        ∑ i : V, ⟪u i, ∑ j ∈ inNeighborFinset D i, (u i - u j)⟫_ℝ =
          ∑ a : DArc D, ⟪u a.1.2, u a.1.2 - u a.1.1⟫_ℝ := by
      rw [sum_dArc_eq_sum_inNeighborFinset D (fun a ↦ ⟪u a.1.2, u a.1.2 - u a.1.1⟫_ℝ)]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [inner_sum]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      dsimp only; rw [dite_eq_left (mem_inNeighborFinset.mp hj)]
    simp_rw [inner_add_right, Finset.sum_add_distrib, hout, hin, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    have hswap : u a.1.2 - u a.1.1 = -(u a.1.1 - u a.1.2) := by abel
    rw [hswap, inner_neg_right, ← sub_eq_add_neg, ← inner_sub_left, real_inner_self_eq_norm_sq]
  have hsum0 : ∑ a : DArc D, ‖u a.1.1 - u a.1.2‖ ^ 2 = 0 := by
    rw [← hquad]
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    have h2 : ∑ j ∈ outNeighborFinset D i, (u i - u j) +
        ∑ j ∈ inNeighborFinset D i, (u i - u j) = 0 := by
      have hscaled := congrArg (fun v : EuclideanSpace ℝ ι ↦ (2 : ℝ) • v) (hzero i)
      simpa [smul_smul] using hscaled
    rw [h2, inner_zero_right]
  rw [Finset.sum_eq_zero_iff_of_nonneg (fun _ _ ↦ sq_nonneg _)] at hsum0
  intro a
  exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp (hsum0 a (Finset.mem_univ a))))

/-- **Fixed-point agent feasibility and consensus**: when `D.toSimpleGraphInclusive` is connected
and `curr` arises from `prev` via the distributed dual updates (`μ`, `ν`, `ξ`), having
`distResidual curr prev = 0` forces `curr.z i = curr.w i` for every agent `i` and global consensus
`∃ x₀ w₀ z₀, ∀ i, curr.x i = x₀ ∧ curr.w i = w₀ ∧ curr.z i = z₀` with `w₀ = z₀`. If each agent is
also locally and discretely feasible, `(x₀, w₀)` satisfies `sumConstraintFeasible`. -/
theorem distFixedPoint_feasible_and_consensus {Q : Type*} {D : Digraph V}
    (hD : D.toSimpleGraphInclusive.Connected) (curr prev : DistAdmmState V P E)
    (hres : distResidual curr prev = 0)
    (hμ : ∀ i : V, curr.μ i = prev.μ i + (curr.z i - curr.w i))
    (hν : ∀ i : V, curr.ν i = prev.ν i +
      (1 / 2 : ℝ) • (∑ j ∈ outNeighborFinset D i, (curr.x i - curr.x j) +
        ∑ j ∈ inNeighborFinset D i, (curr.x i - curr.x j)))
    (hξ : ∀ i : V, curr.ξ i = prev.ξ i +
      (1 / 2 : ℝ) • (∑ j ∈ outNeighborFinset D i, (curr.w i - curr.w j) +
        ∑ j ∈ inNeighborFinset D i, (curr.w i - curr.w j))) :
    (∀ i : V, curr.z i = curr.w i) ∧
      ∃ (x₀ : EuclideanSpace ℝ P) (w₀ z₀ : EuclideanSpace ℝ E),
        (∀ i : V, curr.x i = x₀ ∧ curr.w i = w₀ ∧ curr.z i = z₀) ∧ w₀ = z₀ ∧
        ∀ {𝒳 : Set (EuclideanSpace ℝ P)} {g : V → EuclideanSpace ℝ P × EuclideanSpace ℝ E → Q → ℝ}
          {𝒵 : Set (EuclideanSpace ℝ E)},
          (∀ i, (curr.x i, curr.w i) ∈ localSigma 𝒳 (g i)) → (∀ i, curr.z i ∈ 𝒵) →
          (x₀, w₀) ∈ sumConstraintFeasible 𝒳 g ∧ z₀ ∈ 𝒵 := by
  have hne : Nonempty V := hD.nonempty
  have hzero := (@distResidual_eq_zero_iff V P E _ _ _ hne curr prev).mp hres
  have hzw : ∀ i : V, curr.z i = curr.w i := fun i ↦ by
    have hi := (hzero i).1; rw [hμ i, add_eq_left] at hi; exact sub_eq_zero.mp hi
  have hx_arc := arc_eq_of_laplacian_eq_zero D curr.x fun i ↦ by
    have hi := (hzero i).2.1; rw [hν i, add_eq_left] at hi; exact hi
  have hw_arc := arc_eq_of_laplacian_eq_zero D curr.w fun i ↦ by
    have hi := (hzero i).2.2.1; rw [hξ i, add_eq_left] at hi; exact hi
  obtain ⟨x₀, hx₀⟩ := consensus_of_arc_eq hD curr.x hx_arc
  obtain ⟨w₀, hw₀⟩ := consensus_of_arc_eq hD curr.w hw_arc
  refine ⟨hzw, x₀, w₀, w₀, fun i ↦ ⟨hx₀ i, hw₀ i, (hzw i).trans (hw₀ i)⟩, rfl, ?_⟩
  intro 𝒳 g 𝒵 hloc hzZ
  obtain ⟨i₀⟩ := hD.nonempty
  have hsig : ∀ i : V, (x₀, w₀) ∈ localSigma 𝒳 (g i) := fun i ↦ by
    simpa only [hx₀ i, hw₀ i] using hloc i
  exact ⟨@inter_localSigma_subset_sumConstraintFeasible _ _ _ _ _ hne _ _ _ hsig,
    by simpa only [(hzw i₀).trans (hw₀ i₀)] using hzZ i₀⟩

end Residual

end PropositionAndResidual

end Papers.arxiv_2508_11078
