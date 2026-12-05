module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Helen Thomas, Tarun Rambha, "A
   Branch-and-Cut Algorithm for the Optimal Design of Parking Lots with One-way and Two-way
   Lanes", arXiv:2506.09961v3, https://arxiv.org/abs/2506.09961, DOI:
   https://doi.org/10.1016/j.trb.2026.103587. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2506_09961.TwoWayBranchCut

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Two-Way Valid Inequalities, CCC Formulation, and Benders Equivalence

This module formalizes the v3 two-way connectivity cut derivations, strengthened formulation
`F^{CCC}_{2W}`, and Appendix A Benders decomposition equivalence from Thomas and Rambha (2026),
*A Branch-and-Cut Algorithm for the Optimal Design of Parking Lots with One-way and Two-way Lanes*
(`arXiv:2506.09961v3`), proved under standard Lean axioms:

- **Proposition 1 (`prop:2w_aggregate`)**: aggregate connectivity cut `GridLot.TwoWayAggregateCut`
  with boundary adjacency counts `GridLot.twoWaySepAdjCount` derived directly by summing flow
  conservation `(6)` over `V'_{pq}` and bounding outgoing flows via `(9)`
  (`GridLot.proposition1_twoWayAggregateCut`).
- **Proposition 2 (`prop:2w_disaggregate`)**: disaggregate vertex-cut inequalities `(29)` derived
  by contrapositive from Proposition 1 (`GridLot.proposition2_twoWayVertexCut_of_flow`).
- **Formulation `F^{CCC}_{2W}` and Proposition 3 (`prop:2w_strengthened`)**: all strengthened cut
  inequalities (`GridLot.TwoWayAllStrongVertexCuts`), full CCC feasibility predicates
  (`GridLot.TwoWayCCCFeasible`, `GridLot.TwoWayCCCFeasibleLit`), validity from two-way flow
  (`GridLot.proposition3_twoWayStrongVertexCut_of_flow`), and exact equivalence with
  `GridLot.TwoWayVertexCut` (`GridLot.twoWayAllStrongVertexCuts_iff_twoWayVertexCut`).
- **Appendix A Benders Decomposition (`main_v3.tex:1348–1405`)**: inequality subproblem
  (`GridLot.TwoWayBendersSubproblem`) and equivalence with two-way flow connectivity
  (`GridLot.twoWayBendersSubproblem_iff_connectivity`), dual assignment and polyhedral cone
  (`TwoWayDualAssignment`, `GridLot.twoWayDualObj`, `GridLot.TwoWayDualCone`,
  `GridLot.TwoWayDualConeLit`), weak duality (`GridLot.twoWayBenders_weakDuality`), dual ray
  families `E₁, E₂, E₃, E₄`, and induced connectivity `GridLot.TwoWayConnectedOn` (extremality,
  layer-cake characterization, and Theorem 1 `theorem:two_way` follow in
  `Papers.arxiv_2506_09961.BendersTwoWayEquiv`).

## Formalization Notes

In Appendix A (`main_v3.tex:1360`), dual constraint `eq:sp_dual_3` for arcs `(u, entrance)` omits
the tail dual variable `α_{u}`, writing `α_{pq} + β_{u,pq} ≥ 0`. Because `α_{u} ≤ 0`, the literal
inequality is weaker than the true LP dual constraint `α_{u} + α_{pq} + β_{u,pq} ≥ 0` needed for
weak duality and extremality of `E₃` near the entrance. `GridLot.TwoWayDualCone` encodes the exact
LP dual constraint while `GridLot.TwoWayDualConeLit` records the literal source text.
-/

public section

namespace Papers.arxiv_2506_09961

open Finset Relation

/-! ### Dual assignment data structure for the Appendix A Benders subproblem -/

/-- Dual variable assignment `(α, β)` for the two-way Benders subproblem `(eq:sp_dual)`. -/
@[ext]
structure TwoWayDualAssignment (μ ν : ℕ) where
  /-- Dual variable `α_{u}` associated with driving cell `u`. -/
  alpha : Fin μ × Fin ν → ℝ
  /-- Dual variable `β_{u, v}` associated with directed arc `(u, v)`. -/
  beta : (Fin μ × Fin ν) × (Fin μ × Fin ν) → ℝ

namespace TwoWayDualAssignment

variable {μ ν : ℕ}

instance : Zero (TwoWayDualAssignment μ ν) :=
  ⟨⟨fun _ ↦ 0, fun _ ↦ 0⟩⟩

instance : Add (TwoWayDualAssignment μ ν) :=
  ⟨fun d₁ d₂ ↦ ⟨fun u ↦ d₁.alpha u + d₂.alpha u, fun e ↦ d₁.beta e + d₂.beta e⟩⟩

instance : SMul ℝ (TwoWayDualAssignment μ ν) :=
  ⟨fun c d ↦ ⟨fun u ↦ c * d.alpha u, fun e ↦ c * d.beta e⟩⟩

/-- Zero dual assignment has vanishing `alpha` coordinates. -/
@[simp] lemma zero_alpha (u : Fin μ × Fin ν) :
    (0 : TwoWayDualAssignment μ ν).alpha u = 0 := rfl

/-- Zero dual assignment has vanishing `beta` coordinates. -/
@[simp] lemma zero_beta (e : (Fin μ × Fin ν) × (Fin μ × Fin ν)) :
    (0 : TwoWayDualAssignment μ ν).beta e = 0 := rfl

/-- Addition of dual assignments acts pointwise on `alpha`. -/
@[simp] lemma add_alpha (d₁ d₂ : TwoWayDualAssignment μ ν) (u : Fin μ × Fin ν) :
    (d₁ + d₂).alpha u = d₁.alpha u + d₂.alpha u := rfl

/-- Addition of dual assignments acts pointwise on `beta`. -/
@[simp] lemma add_beta (d₁ d₂ : TwoWayDualAssignment μ ν)
    (e : (Fin μ × Fin ν) × (Fin μ × Fin ν)) :
    (d₁ + d₂).beta e = d₁.beta e + d₂.beta e := rfl

/-- Scalar multiplication on dual assignments acts pointwise on `alpha`. -/
@[simp] lemma smul_alpha (c : ℝ) (d : TwoWayDualAssignment μ ν) (u : Fin μ × Fin ν) :
    (c • d).alpha u = c * d.alpha u := rfl

/-- Scalar multiplication on dual assignments acts pointwise on `beta`. -/
@[simp] lemma smul_beta (c : ℝ) (d : TwoWayDualAssignment μ ν)
    (e : (Fin μ × Fin ν) × (Fin μ × Fin ν)) :
    (c • d).beta e = c * d.beta e := rfl

end TwoWayDualAssignment

namespace GridLot

/-! ### 1. Propositions 1–3 and Formulation `F^{CCC}_{2W}` -/

section ValidInequalities

variable {μ ν : ℕ} (L : GridLot μ ν)

/-- Boundary adjacency count `c_{v} = |D⁻¹_{v} ∩ V'_{pq}|` of cells in `V'_{pq}` with an arc into
separator cell `v`. -/
noncomputable def twoWaySepAdjCount (V : Finset (Fin μ × Fin ν)) (v : Fin μ × Fin ν) : ℕ :=
  (L.driveInAdjSet v ∩ L.twoWayPartitionComp V).card

/-- Definitional unfolding of `Papers.arxiv_2506_09961.GridLot.twoWaySepAdjCount`. -/
lemma twoWaySepAdjCount_def (V : Finset (Fin μ × Fin ν)) (v : Fin μ × Fin ν) :
    L.twoWaySepAdjCount V v = (L.driveInAdjSet v ∩ L.twoWayPartitionComp V).card := by
  rfl

/-- Aggregate two-way connectivity cut `(eq:aggregate_two_way)` associated with vertex separator
`V`. -/
noncomputable def TwoWayAggregateCut (vars : LayoutAssignment μ ν) (M : ℝ)
    (V : Finset (Fin μ × Fin ν)) : Prop :=
  ∑ u ∈ L.twoWayPartitionComp V, vars.y u ≤
    ∑ v ∈ V, M * (L.twoWaySepAdjCount V v : ℝ) * vars.y v

/-- Definitional unfolding of `Papers.arxiv_2506_09961.GridLot.TwoWayAggregateCut`. -/
lemma twoWayAggregateCut_def (vars : LayoutAssignment μ ν) (M : ℝ)
    (V : Finset (Fin μ × Fin ν)) :
    L.TwoWayAggregateCut vars M V ↔
      ∑ u ∈ L.twoWayPartitionComp V, vars.y u ≤
        ∑ v ∈ V, M * (L.twoWaySepAdjCount V v : ℝ) * vars.y v := Iff.rfl

/-- Partition inclusion `V'_{pq} ⊆ D \ {(p, q)}` whenever `(p, q) ∉ V`. -/
lemma twoWayPartitionComp_subset_sdiff_entrance {L : GridLot μ ν}
    {V : Finset (Fin μ × Fin ν)} (hentV : L.entrance ∉ V) :
    L.twoWayPartitionComp V ⊆ L.validDrive \ {L.entrance} := by
  intro u hu
  obtain ⟨huD, huSide, _⟩ := mem_twoWayPartitionComp.mp hu
  refine Finset.mem_sdiff.mpr ⟨huD, fun hmem ↦ ?_⟩
  rw [Finset.mem_singleton] at hmem
  subst hmem
  exact huSide (entrance_mem_twoWayPartitionSide huD hentV)

/-- **Proposition 1 (`prop:2w_aggregate`)**: for any vertex separator `V ∈ 𝒱_{pq}`, summing flow
conservation `(6)` over `V'_{pq}`, canceling internal arcs, dropping nonnegative incoming flows,
and bounding outgoing flows via `(9)` yields the aggregate cut `(eq:aggregate_two_way)`. -/
theorem proposition1_twoWayAggregateCut {L : GridLot μ ν} {vars : LayoutAssignment μ ν}
    {f : FlowAssignment μ ν} {M : ℝ} {V : Finset (Fin μ × Fin ν)}
    (hV : L.IsTwoWayVertexSep V) (horig : L.TwoWayFlowOrigin vars f)
    (hhead : L.TwoWayFlowHead vars f M) (hnn : L.FlowNonneg f) :
    L.TwoWayAggregateCut vars M V := by
  rw [twoWayAggregateCut_def]
  obtain ⟨_, hV_ent⟩ := (L.isTwoWayVertexSep_def V).mp hV
  have horig' := (L.twoWayFlowOrigin_def vars f).mp horig
  have hhead' := (L.twoWayFlowHead_def vars f M).mp hhead
  have hnn' := (L.flowNonneg_def f).mp hnn
  let W : Finset (Fin μ × Fin ν) := L.twoWayPartitionComp V
  let edgeFlow : Fin μ × Fin ν → Fin μ × Fin ν → ℝ := fun u v ↦
    if L.driveDigraph.Adj u v then f.flow (u, v) else 0
  have hW_sub : W ⊆ L.validDrive \ {L.entrance} :=
    twoWayPartitionComp_subset_sdiff_entrance hV_ent
  have hdisj : Disjoint W V := by
    rw [Finset.disjoint_left]
    intro u hu
    exact (mem_twoWayPartitionComp.mp hu).2.2
  have hadj_part : ∀ {u v : Fin μ × Fin ν}, u ∈ W → L.driveDigraph.Adj u v →
      v ∈ W ∨ v ∈ V := by
    intro u v hu hadj
    have hvD : v ∈ L.validDrive := (driveDigraph_adj.mp hadj).2.1
    by_cases hvV : v ∈ V
    · exact Or.inr hvV
    · refine Or.inl (mem_twoWayPartitionComp.mpr ⟨hvD, fun hvSide ↦ ?_, hvV⟩)
      exact (no_adj_between_twoWayPartitions hvSide hu).2 hadj
  have hout_split : ∀ u ∈ W,
      ∑ v ∈ L.driveAdjSet u, f.flow (u, v) =
        (∑ v ∈ W, edgeFlow u v) + ∑ v ∈ V, edgeFlow u v := by
    intro u hu
    calc
      ∑ v ∈ L.driveAdjSet u, f.flow (u, v) = ∑ v ∈ L.driveAdjSet u, edgeFlow u v := by
        refine Finset.sum_congr rfl fun v hv ↦ ?_
        dsimp [edgeFlow]; split_ifs with hadj
        · rfl
        · exact absurd (mem_driveAdjSet.mp hv) hadj
      _ = ∑ v : Fin μ × Fin ν, edgeFlow u v := by
        refine Finset.sum_subset (Finset.subset_univ _) fun v _ hv ↦ ?_
        dsimp [edgeFlow]; split_ifs with hadj
        · exact absurd (mem_driveAdjSet.mpr hadj) hv
        · rfl
      _ = ∑ v ∈ W ∪ V, edgeFlow u v := by
        symm
        refine Finset.sum_subset (Finset.subset_univ _) fun v _ hvUV ↦ ?_
        dsimp [edgeFlow]; split_ifs with hadj
        · exact absurd (Finset.mem_union.mpr (hadj_part hu hadj)) hvUV
        · rfl
      _ = (∑ v ∈ W, edgeFlow u v) + ∑ v ∈ V, edgeFlow u v := Finset.sum_union hdisj
  have hin_split : ∀ u ∈ W,
      ∑ v ∈ L.driveInAdjSet u, f.flow (v, u) =
        (∑ v ∈ W, edgeFlow v u) + ∑ v ∈ V, edgeFlow v u := by
    intro u hu
    calc
      ∑ v ∈ L.driveInAdjSet u, f.flow (v, u) = ∑ v ∈ L.driveInAdjSet u, edgeFlow v u := by
        refine Finset.sum_congr rfl fun v hv ↦ ?_
        dsimp [edgeFlow]; split_ifs with hadj
        · rfl
        · exact absurd (mem_driveInAdjSet.mp hv) hadj
      _ = ∑ v : Fin μ × Fin ν, edgeFlow v u := by
        refine Finset.sum_subset (Finset.subset_univ _) fun v _ hv ↦ ?_
        dsimp [edgeFlow]; split_ifs with hadj
        · exact absurd (mem_driveInAdjSet.mpr hadj) hv
        · rfl
      _ = ∑ v ∈ W ∪ V, edgeFlow v u := by
        symm
        refine Finset.sum_subset (Finset.subset_univ _) fun v _ hvUV ↦ ?_
        dsimp [edgeFlow]; split_ifs with hadj
        · exact absurd (Finset.mem_union.mpr (hadj_part hu (L.isSymmetric_driveDigraph hadj))) hvUV
        · rfl
      _ = (∑ v ∈ W, edgeFlow v u) + ∑ v ∈ V, edgeFlow v u := Finset.sum_union hdisj
  have hcancel :
      ∑ u ∈ W, vars.y u =
        (∑ u ∈ W, ∑ v ∈ V, edgeFlow u v) - ∑ u ∈ W, ∑ v ∈ V, edgeFlow v u := by
    calc
      ∑ u ∈ W, vars.y u =
          ∑ u ∈ W, ((∑ v ∈ L.driveAdjSet u, f.flow (u, v)) -
            ∑ v ∈ L.driveInAdjSet u, f.flow (v, u)) :=
        Finset.sum_congr rfl fun u hu ↦ (horig' u (hW_sub hu)).symm
      _ = ∑ u ∈ W, (((∑ v ∈ W, edgeFlow u v) + ∑ v ∈ V, edgeFlow u v) -
            ((∑ v ∈ W, edgeFlow v u) + ∑ v ∈ V, edgeFlow v u)) := by
        refine Finset.sum_congr rfl fun u hu ↦ ?_
        rw [hout_split u hu, hin_split u hu]
      _ = (∑ u ∈ W, ∑ v ∈ W, edgeFlow u v) + (∑ u ∈ W, ∑ v ∈ V, edgeFlow u v) -
            ((∑ u ∈ W, ∑ v ∈ W, edgeFlow v u) + ∑ u ∈ W, ∑ v ∈ V, edgeFlow v u) := by
        simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib]
      _ = (∑ u ∈ W, ∑ v ∈ V, edgeFlow u v) - ∑ u ∈ W, ∑ v ∈ V, edgeFlow v u := by
        have hcomm : ∑ u ∈ W, ∑ v ∈ W, edgeFlow u v = ∑ u ∈ W, ∑ v ∈ W, edgeFlow v u :=
          Finset.sum_comm
        linarith
  have hin_nn : 0 ≤ ∑ u ∈ W, ∑ v ∈ V, edgeFlow v u := by
    refine Finset.sum_nonneg fun u _ ↦ Finset.sum_nonneg fun v _ ↦ ?_
    dsimp [edgeFlow]
    split_ifs with hadj
    · exact hnn' (v, u) (mem_gridArcs.mpr hadj)
    · exact le_rfl
  have hout_le :
      ∑ u ∈ W, ∑ v ∈ V, edgeFlow u v ≤
        ∑ u ∈ W, ∑ v ∈ V, (if L.driveDigraph.Adj u v then M * vars.y v else 0) := by
    refine Finset.sum_le_sum fun u _ ↦ Finset.sum_le_sum fun v _ ↦ ?_
    dsimp [edgeFlow]
    split_ifs with hadj
    · exact hhead' (u, v) (mem_gridArcs.mpr hadj)
    · exact le_rfl
  have hrhs_eq :
      ∑ u ∈ W, ∑ v ∈ V, (if L.driveDigraph.Adj u v then M * vars.y v else 0) =
        ∑ v ∈ V, M * (L.twoWaySepAdjCount V v : ℝ) * vars.y v := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun v _ ↦ ?_
    have hfilt :
        ∑ u ∈ W, (if L.driveDigraph.Adj u v then M * vars.y v else 0) =
          ∑ _u ∈ L.driveInAdjSet v ∩ W, (M * vars.y v) := by
      rw [← Finset.sum_subset (Finset.inter_subset_right : L.driveInAdjSet v ∩ W ⊆ W)]
      · refine Finset.sum_congr rfl fun u hu ↦ ?_
        have hadj : L.driveDigraph.Adj u v :=
          mem_driveInAdjSet.mp (Finset.mem_inter.mp hu).1
        split_ifs
        rfl
      · intro u huW hu_not
        split_ifs with hadj
        · exact absurd (Finset.mem_inter.mpr ⟨mem_driveInAdjSet.mpr hadj, huW⟩) hu_not
        · rfl
    rw [hfilt, Finset.sum_const, nsmul_eq_mul, twoWaySepAdjCount_def]
    ring
  linarith

/-- Corollary of Proposition 1 (`prop:2w_aggregate`) for literal two-way MIP feasible solutions. -/
theorem proposition1_twoWayAggregateCut_of_mipLit {L : GridLot μ ν}
    {vars : LayoutAssignment μ ν} {f : FlowAssignment μ ν} {M : ℝ}
    {V : Finset (Fin μ × Fin ν)} (hV : L.IsTwoWayVertexSep V)
    (hmip : L.TwoWayMIPFeasibleLit vars f M) :
    L.TwoWayAggregateCut vars M V := by
  obtain ⟨_, _, hconn, _, _⟩ := (L.twoWayMIPFeasibleLit_def vars f M).mp hmip
  obtain ⟨horig, _, _, hhead, hnn⟩ := (L.twoWayConnectivity_def vars f M).mp hconn
  exact proposition1_twoWayAggregateCut hV horig hhead hnn

/-- Corollary of Proposition 1 (`prop:2w_aggregate`) for repaired two-way MIP feasible solutions. -/
theorem proposition1_twoWayAggregateCut_of_mip {L : GridLot μ ν}
    {vars : LayoutAssignment μ ν} {f : FlowAssignment μ ν} {M : ℝ}
    {V : Finset (Fin μ × Fin ν)} (hV : L.IsTwoWayVertexSep V)
    (hmip : L.TwoWayMIPFeasible vars f M) :
    L.TwoWayAggregateCut vars M V :=
  proposition1_twoWayAggregateCut_of_mipLit hV hmip.toLit

/-- **Proposition 2 (`prop:2w_disaggregate`)**: every binary layout admitting a flow satisfying
`(6)` and `(9)` satisfies the disaggregated vertex-cut constraints `(29)`, proved by contrapositive
from Proposition 1. -/
theorem proposition2_twoWayVertexCut_of_flow {L : GridLot μ ν} {vars : LayoutAssignment μ ν}
    {f : FlowAssignment μ ν} {M : ℝ} (hb : L.BinaryLayout vars)
    (horig : L.TwoWayFlowOrigin vars f) (hhead : L.TwoWayFlowHead vars f M)
    (hnn : L.FlowNonneg f) : L.TwoWayVertexCut vars := by
  rw [twoWayVertexCut_def]
  intro V hV u hu
  obtain ⟨hV_sub, _⟩ := (L.isTwoWayVertexSep_def V).mp hV
  by_contra hlt
  push Not at hlt
  have hbin := ((L.binaryLayout_def vars).mp hb).2.2
  have hnn_y := ((L.nonnegLayout_def vars).mp hb.nonneg).2.2
  have huD : u ∈ L.validDrive := (mem_twoWayPartitionComp.mp hu).1
  have hsumV_nn : 0 ≤ ∑ v ∈ V, vars.y v :=
    Finset.sum_nonneg fun v hv ↦ hnn_y v (hV_sub hv)
  have hu1 : vars.y u = 1 := by
    rcases hbin u huD with h0 | h1
    · linarith
    · exact h1
  have hv0 : ∀ v ∈ V, vars.y v = 0 := by
    intro v hv
    rcases hbin v (hV_sub hv) with h0 | h1
    · exact h0
    · exfalso
      have hle := Finset.single_le_sum (fun w hw ↦ hnn_y w (hV_sub hw)) hv
      linarith
  have hagg := (L.twoWayAggregateCut_def vars M V).mp
    (proposition1_twoWayAggregateCut hV horig hhead hnn)
  have hrhs0 : ∑ v ∈ V, M * (L.twoWaySepAdjCount V v : ℝ) * vars.y v = 0 :=
    Finset.sum_eq_zero fun v hv ↦ by rw [hv0 v hv, mul_zero]
  have hlhs_ge1 : 1 ≤ ∑ w ∈ L.twoWayPartitionComp V, vars.y w := by
    rw [← hu1]
    exact Finset.single_le_sum
      (fun w hw ↦ hnn_y w (mem_twoWayPartitionComp.mp hw).1) hu
  linarith

/-- All strengthened two-way vertex-cut inequalities `(31)` (`eq:strongcutconstraints`) across
every separator `V ∈ 𝒱_{pq}`, target cell `i ∈ V'_{pq}`, and covering anchor `m ∈ 𝒟_{i}(V'_{pq})`.
-/
def TwoWayAllStrongVertexCuts (vars : LayoutAssignment μ ν) : Prop :=
  ∀ V : Finset (Fin μ × Fin ν), L.IsTwoWayVertexSep V →
    ∀ i ∈ L.twoWayPartitionComp V, ∀ m ∈ L.invDriveCut i (L.twoWayPartitionComp V),
      L.StrongVertexCut vars V i m

/-- Definitional unfolding of `Papers.arxiv_2506_09961.GridLot.TwoWayAllStrongVertexCuts`. -/
lemma twoWayAllStrongVertexCuts_def (vars : LayoutAssignment μ ν) :
    L.TwoWayAllStrongVertexCuts vars ↔
      ∀ V : Finset (Fin μ × Fin ν), L.IsTwoWayVertexSep V →
        ∀ i ∈ L.twoWayPartitionComp V, ∀ m ∈ L.invDriveCut i (L.twoWayPartitionComp V),
          L.StrongVertexCut vars V i m := Iff.rfl

/-- Literal feasibility predicate for formulation `F^{CCC}_{2W}` (`main_v3.tex:750–754`, omitting
`(1)` alongside `(3)`). -/
def TwoWayCCCFeasibleLit (vars : LayoutAssignment μ ν) : Prop :=
  L.SinglePurposeDisagg vars ∧ L.Accessible vars ∧ L.FixedTwoWayDrive vars ∧
    L.BinaryLayout vars ∧ L.TwoWayAllStrongVertexCuts vars

/-- Definitional unfolding of `Papers.arxiv_2506_09961.GridLot.TwoWayCCCFeasibleLit`. -/
lemma twoWayCCCFeasibleLit_def (vars : LayoutAssignment μ ν) :
    L.TwoWayCCCFeasibleLit vars ↔
      L.SinglePurposeDisagg vars ∧ L.Accessible vars ∧ L.FixedTwoWayDrive vars ∧
        L.BinaryLayout vars ∧ L.TwoWayAllStrongVertexCuts vars := Iff.rfl

/-- Repaired feasibility predicate for formulation `F^{CCC}_{2W}` (`(1), (3)–(5), (11)–(14),
(31)`). -/
def TwoWayCCCFeasible (vars : LayoutAssignment μ ν) : Prop :=
  L.SinglePurpose vars ∧ L.Accessible vars ∧ L.FixedTwoWayDrive vars ∧
    L.BinaryLayout vars ∧ L.TwoWayAllStrongVertexCuts vars

/-- Definitional unfolding of `Papers.arxiv_2506_09961.GridLot.TwoWayCCCFeasible`. -/
lemma twoWayCCCFeasible_def (vars : LayoutAssignment μ ν) :
    L.TwoWayCCCFeasible vars ↔
      L.SinglePurpose vars ∧ L.Accessible vars ∧ L.FixedTwoWayDrive vars ∧
        L.BinaryLayout vars ∧ L.TwoWayAllStrongVertexCuts vars := Iff.rfl

/-- Repaired `F^{CCC}_{2W}` feasibility implies literal `F^{CCC}_{2W}` feasibility. -/
lemma TwoWayCCCFeasible.toLit {L : GridLot μ ν} {vars : LayoutAssignment μ ν}
    (h : L.TwoWayCCCFeasible vars) : L.TwoWayCCCFeasibleLit vars :=
  ⟨((L.singlePurpose_def vars).mp h.1).2, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2⟩

/-- **Proposition 3 (`prop:2w_strengthened`)**: every literal two-way MIP feasible solution with
`0 < L.driveWidth` satisfies all strengthened cut inequalities `(31)`. -/
theorem proposition3_twoWayStrongVertexCut_of_flow {L : GridLot μ ν}
    {vars : LayoutAssignment μ ν} {f : FlowAssignment μ ν} {M : ℝ}
    (hw : 0 < L.driveWidth) (hmip : L.TwoWayMIPFeasibleLit vars f M) :
    L.TwoWayAllStrongVertexCuts vars := by
  obtain ⟨hsp, hacc, hconn, _, hb⟩ := (L.twoWayMIPFeasibleLit_def vars f M).mp hmip
  obtain ⟨horig, _, _, hhead, hnn⟩ := (L.twoWayConnectivity_def vars f M).mp hconn
  have hcut : L.TwoWayVertexCut vars :=
    proposition2_twoWayVertexCut_of_flow hb horig hhead hnn
  rw [twoWayAllStrongVertexCuts_def]
  intro V hV i hi m hm
  exact strongVertexCut_valid hw hsp hacc hb hcut hV hi hm

/-- Equivalence between all strengthened cuts `(31)` and vertex-cut connectivity `(29)` under
`(3)–(5), (12)–(14)` and `0 < L.driveWidth`. -/
theorem twoWayAllStrongVertexCuts_iff_twoWayVertexCut {L : GridLot μ ν}
    {vars : LayoutAssignment μ ν} (hw : 0 < L.driveWidth)
    (hsp : L.SinglePurposeDisagg vars) (hacc : L.Accessible vars)
    (hb : L.BinaryLayout vars) :
    L.TwoWayAllStrongVertexCuts vars ↔ L.TwoWayVertexCut vars := by
  constructor
  · intro hstrong
    rw [twoWayAllStrongVertexCuts_def] at hstrong
    rw [twoWayVertexCut_def]
    intro V hV i hi
    have hiD : i ∈ L.validDrive := (mem_twoWayPartitionComp.mp hi).1
    have hi_inv : i ∈ L.invDriveCut i (L.twoWayPartitionComp V) :=
      mem_invDriveCut.mpr ⟨mem_invDrive.mpr
        ⟨hiD, by rw [driveCells_def]; exact self_mem_rectCells hw hw⟩, hi⟩
    have hs := (L.strongVertexCut_def vars V i i).mp (hstrong V hV i hi i hi_inv)
    have hnn := (L.nonnegLayout_def vars).mp hb.nonneg
    have h0_nn : 0 ≤ ∑ k ∈ L.invPark0Cut i (L.twoWayPartitionComp V ∪ V), vars.x0 k :=
      Finset.sum_nonneg fun k hk ↦ hnn.1 k (mem_invPark0.mp (mem_invPark0Cut.mp hk).1).1
    have h90_nn : 0 ≤ ∑ k ∈ L.invPark90Cut i (L.twoWayPartitionComp V ∪ V), vars.x90 k :=
      Finset.sum_nonneg fun k hk ↦ hnn.2.1 k (mem_invPark90.mp (mem_invPark90Cut.mp hk).1).1
    linarith
  · intro hcut
    rw [twoWayAllStrongVertexCuts_def]
    intro V hV i hi m hm
    exact strongVertexCut_valid hw hsp hacc hb hcut hV hi hm

/-- Equivalence between `F^{CCC}_{2W}` and `TwoWayBranchCutFeasible`. -/
theorem twoWayCCCFeasible_iff_branchCutFeasible {L : GridLot μ ν}
    {vars : LayoutAssignment μ ν} (hw : 0 < L.driveWidth) :
    L.TwoWayCCCFeasible vars ↔ L.TwoWayBranchCutFeasible vars := by
  rw [twoWayCCCFeasible_def, twoWayBranchCutFeasible_def]
  constructor
  · rintro ⟨hsp, hacc, hfix, hb, hstrong⟩
    exact ⟨hsp, hacc, hfix, hb,
      (twoWayAllStrongVertexCuts_iff_twoWayVertexCut hw
        ((L.singlePurpose_def vars).mp hsp).2 hacc hb).mp hstrong⟩
  · rintro ⟨hsp, hacc, hfix, hb, hcut⟩
    exact ⟨hsp, hacc, hfix, hb,
      (twoWayAllStrongVertexCuts_iff_twoWayVertexCut hw
        ((L.singlePurpose_def vars).mp hsp).2 hacc hb).mpr hcut⟩

/-- Equivalence between literal `F^{CCC}_{2W}` and `TwoWayBranchCutFeasibleLit`. -/
theorem twoWayCCCFeasibleLit_iff_branchCutFeasibleLit {L : GridLot μ ν}
    {vars : LayoutAssignment μ ν} (hw : 0 < L.driveWidth) :
    L.TwoWayCCCFeasibleLit vars ↔ L.TwoWayBranchCutFeasibleLit vars := by
  rw [twoWayCCCFeasibleLit_def, twoWayBranchCutFeasibleLit_def]
  constructor
  · rintro ⟨hsp, hacc, hfix, hb, hstrong⟩
    exact ⟨hsp, hacc, hfix, hb,
      (twoWayAllStrongVertexCuts_iff_twoWayVertexCut hw hsp hacc hb).mp hstrong⟩
  · rintro ⟨hsp, hacc, hfix, hb, hcut⟩
    exact ⟨hsp, hacc, hfix, hb,
      (twoWayAllStrongVertexCuts_iff_twoWayVertexCut hw hsp hacc hb).mpr hcut⟩

end ValidInequalities

/-! ### 2. Appendix A Benders subproblem, dual cone, rays, and Theorem 1 -/

section Benders

variable {μ ν : ℕ} (L : GridLot μ ν)

/-- Inequality-form Benders subproblem (`eq:floworigin_sp`–`eq:flow var is continuous non
negative_sp`) with redundant tail forcing `(8)` omitted. -/
def TwoWayBendersSubproblem (vars : LayoutAssignment μ ν) (f : FlowAssignment μ ν)
    (M : ℝ := L.defaultBigM) : Prop :=
  (∀ u ∈ L.validDrive \ {L.entrance},
    vars.y u ≤ (∑ v ∈ L.driveAdjSet u, f.flow (u, v)) -
      (∑ v ∈ L.driveInAdjSet u, f.flow (v, u))) ∧
  (∑ u ∈ L.driveInAdjSet L.entrance, f.flow (u, L.entrance) ≤
    (∑ u ∈ L.validDrive, vars.y u) - 1) ∧
  L.TwoWayFlowHead vars f M ∧
  L.FlowNonneg f

/-- Definitional unfolding of `Papers.arxiv_2506_09961.GridLot.TwoWayBendersSubproblem`. -/
lemma twoWayBendersSubproblem_def (vars : LayoutAssignment μ ν) (f : FlowAssignment μ ν)
    (M : ℝ := L.defaultBigM) :
    L.TwoWayBendersSubproblem vars f M ↔
      (∀ u ∈ L.validDrive \ {L.entrance},
        vars.y u ≤ (∑ v ∈ L.driveAdjSet u, f.flow (u, v)) -
          (∑ v ∈ L.driveInAdjSet u, f.flow (v, u))) ∧
      (∑ u ∈ L.driveInAdjSet L.entrance, f.flow (u, L.entrance) ≤
        (∑ u ∈ L.validDrive, vars.y u) - 1) ∧
      L.TwoWayFlowHead vars f M ∧
      L.FlowNonneg f := Iff.rfl

/-- Exact equivalence between the inequality-form Benders subproblem (`1348`–`1351`) and full
two-way flow connectivity `(6)`–`(9), (15)` on binary layouts with `y_{pq} = 1` and `0 ≤ M`. -/
theorem twoWayBendersSubproblem_iff_connectivity {L : GridLot μ ν}
    {vars : LayoutAssignment μ ν} {f : FlowAssignment μ ν} {M : ℝ}
    (hent : L.entrance ∈ L.validDrive) (hb : L.BinaryLayout vars)
    (hfix : L.FixedTwoWayDrive vars) (hM : 0 ≤ M) :
    L.TwoWayBendersSubproblem vars f M ↔ L.TwoWayConnectivity vars f M := by
  constructor
  · intro hsub
    obtain ⟨horig_le, hdest_le, hhead, hnn⟩ := (L.twoWayBendersSubproblem_def vars f M).mp hsub
    have hhead' := (L.twoWayFlowHead_def vars f M).mp hhead
    have hnn' := (L.flowNonneg_def f).mp hnn
    have hy_ent : vars.y L.entrance = 1 :=
      (L.fixedTwoWayDrive_def vars).mp hfix L.entrance
        (Finset.mem_union_right _ (Finset.mem_singleton_self _))
    have hsum_y : ∑ u ∈ L.validDrive \ {L.entrance}, vars.y u =
        (∑ u ∈ L.validDrive, vars.y u) - 1 := by
      have hsdiff : L.validDrive \ {L.entrance} = L.validDrive.erase L.entrance := by
        ext u; simp [Finset.mem_sdiff, Finset.mem_erase, and_comm]
      rw [hsdiff]
      linarith [Finset.add_sum_erase L.validDrive vars.y hent]
    have htele := sum_sdiff_outflow_sub_inflow_eq L f
    have hout_ent_nn : 0 ≤ ∑ v ∈ L.driveAdjSet L.entrance, f.flow (L.entrance, v) :=
      Finset.sum_nonneg fun v hv ↦ hnn' (L.entrance, v) (mem_gridArcs.mpr (mem_driveAdjSet.mp hv))
    have hsum_orig_ge :
        ∑ u ∈ L.validDrive \ {L.entrance}, vars.y u ≤
          ∑ u ∈ L.validDrive \ {L.entrance},
            ((∑ v ∈ L.driveAdjSet u, f.flow (u, v)) -
              ∑ v ∈ L.driveInAdjSet u, f.flow (v, u)) :=
      Finset.sum_le_sum fun u hu ↦ horig_le u hu
    have hsum_orig_eq :
        ∑ u ∈ L.validDrive \ {L.entrance}, vars.y u =
          ∑ u ∈ L.validDrive \ {L.entrance},
            ((∑ v ∈ L.driveAdjSet u, f.flow (u, v)) -
              ∑ v ∈ L.driveInAdjSet u, f.flow (v, u)) := by
      linarith
    have horig : L.TwoWayFlowOrigin vars f := by
      rw [twoWayFlowOrigin_def]
      intro u hu
      have hdiff0 :
          ∑ w ∈ L.validDrive \ {L.entrance},
              (((∑ v ∈ L.driveAdjSet w, f.flow (w, v)) -
                ∑ v ∈ L.driveInAdjSet w, f.flow (v, w)) - vars.y w) = 0 := by
        rw [Finset.sum_sub_distrib]
        linarith
      have hdiff_nn : ∀ w ∈ L.validDrive \ {L.entrance},
          0 ≤ ((∑ v ∈ L.driveAdjSet w, f.flow (w, v)) -
            ∑ v ∈ L.driveInAdjSet w, f.flow (v, w)) - vars.y w :=
        fun w hw ↦ sub_nonneg.mpr (horig_le w hw)
      have hw0 := (Finset.sum_eq_zero_iff_of_nonneg hdiff_nn).mp hdiff0 u hu
      linarith
    have horig' := (L.twoWayFlowOrigin_def vars f).mp horig
    have hdest : L.TwoWayFlowDest vars f := by
      rw [twoWayFlowDest_def]
      linarith
    have htail : L.TwoWayFlowTail vars f M := by
      rw [L.twoWayFlowTail_def vars f M]
      rintro ⟨u, v⟩ huv
      have hadj : L.driveDigraph.Adj u v := mem_gridArcs.mp huv
      have huD : u ∈ L.validDrive := (driveDigraph_adj.mp hadj).1
      have hvD : v ∈ L.validDrive := (driveDigraph_adj.mp hadj).2.1
      have hbin := ((L.binaryLayout_def vars).mp hb).2.2
      rcases hbin u huD with hu0 | hu1
      · have hu_ne : u ≠ L.entrance := fun heq ↦ by linarith [heq ▸ hu0]
        have hu_sdiff : u ∈ L.validDrive \ {L.entrance} :=
          Finset.mem_sdiff.mpr ⟨huD, Finset.notMem_singleton.mpr hu_ne⟩
        have hin0 : ∑ w ∈ L.driveInAdjSet u, f.flow (w, u) = 0 := by
          refine Finset.sum_eq_zero fun w hw ↦ ?_
          have hwu : (w, u) ∈ L.gridArcs := mem_gridArcs.mpr (mem_driveInAdjSet.mp hw)
          have hle := hhead' (w, u) hwu
          have hge := hnn' (w, u) hwu
          rw [hu0, mul_zero] at hle
          exact le_antisymm hle hge
        have hout0 : ∑ w ∈ L.driveAdjSet u, f.flow (u, w) = 0 := by
          linarith [horig' u hu_sdiff, hin0, hu0]
        have hf_nonneg : ∀ w ∈ L.driveAdjSet u, 0 ≤ f.flow (u, w) := fun w hw ↦
          hnn' (u, w) (mem_gridArcs.mpr (mem_driveAdjSet.mp hw))
        have hf0 := (Finset.sum_eq_zero_iff_of_nonneg hf_nonneg).mp hout0 v
          (mem_driveAdjSet.mpr hadj)
        rw [hu0, mul_zero, hf0]
      · have hle := hhead' (u, v) huv
        have hv_le1 : vars.y v ≤ 1 := by
          rcases hbin v hvD with h0 | h1 <;> linarith
        have hM_le : M * vars.y v ≤ M := by
          calc
            M * vars.y v ≤ M * 1 := mul_le_mul_of_nonneg_left hv_le1 hM
            _ = M := mul_one M
        rw [hu1, mul_one]
        exact hle.trans hM_le
    exact (L.twoWayConnectivity_def vars f M).mpr ⟨horig, hdest, htail, hhead, hnn⟩
  · intro hconn
    obtain ⟨horig, hdest, _, hhead, hnn⟩ := (L.twoWayConnectivity_def vars f M).mp hconn
    have horig' := (L.twoWayFlowOrigin_def vars f).mp horig
    have hdest' := (L.twoWayFlowDest_def vars f).mp hdest
    rw [L.twoWayBendersSubproblem_def vars f M]
    exact ⟨fun u hu ↦ (horig' u hu).symm.le, hdest'.le, hhead, hnn⟩

/-- Dual objective `(eq:sp_dual)` for the two-way Benders subproblem. -/
def twoWayDualObj (vars : LayoutAssignment μ ν) (M : ℝ) (d : TwoWayDualAssignment μ ν) : ℝ :=
  (∑ u ∈ L.validDrive \ {L.entrance}, vars.y u * d.alpha u) +
    ((∑ u ∈ L.validDrive, vars.y u) - 1) * d.alpha L.entrance +
    ∑ e ∈ L.gridArcs, M * vars.y e.2 * d.beta e

/-- Definitional unfolding of `Papers.arxiv_2506_09961.GridLot.twoWayDualObj`. -/
lemma twoWayDualObj_def (vars : LayoutAssignment μ ν) (M : ℝ) (d : TwoWayDualAssignment μ ν) :
    L.twoWayDualObj vars M d =
      (∑ u ∈ L.validDrive \ {L.entrance}, vars.y u * d.alpha u) +
        ((∑ u ∈ L.validDrive, vars.y u) - 1) * d.alpha L.entrance +
        ∑ e ∈ L.gridArcs, M * vars.y e.2 * d.beta e := by
  rfl

/-- Repaired dual polyhedral cone `(eq:sp_dual_1)`–`(eq:sp_dual_5)` for the two-way Benders
subproblem, with `d.alpha u + d.alpha L.entrance + d.beta (u, L.entrance) ≥ 0` in
`(eq:sp_dual_3)`. -/
def TwoWayDualCone (d : TwoWayDualAssignment μ ν) : Prop :=
  (∀ e ∈ L.gridArcs, e.1 ≠ L.entrance → e.2 ≠ L.entrance →
    0 ≤ d.alpha e.1 - d.alpha e.2 + d.beta e) ∧
  (∀ v ∈ L.driveAdjSet L.entrance, 0 ≤ -d.alpha v + d.beta (L.entrance, v)) ∧
  (∀ u ∈ L.driveInAdjSet L.entrance,
    0 ≤ d.alpha u + d.alpha L.entrance + d.beta (u, L.entrance)) ∧
  (∀ u ∈ L.validDrive \ {L.entrance}, d.alpha u ≤ 0) ∧
  0 ≤ d.alpha L.entrance ∧
  (∀ e ∈ L.gridArcs, 0 ≤ d.beta e)

/-- Definitional unfolding of `Papers.arxiv_2506_09961.GridLot.TwoWayDualCone`. -/
lemma twoWayDualCone_def (d : TwoWayDualAssignment μ ν) :
    L.TwoWayDualCone d ↔
      (∀ e ∈ L.gridArcs, e.1 ≠ L.entrance → e.2 ≠ L.entrance →
        0 ≤ d.alpha e.1 - d.alpha e.2 + d.beta e) ∧
      (∀ v ∈ L.driveAdjSet L.entrance, 0 ≤ -d.alpha v + d.beta (L.entrance, v)) ∧
      (∀ u ∈ L.driveInAdjSet L.entrance,
        0 ≤ d.alpha u + d.alpha L.entrance + d.beta (u, L.entrance)) ∧
      (∀ u ∈ L.validDrive \ {L.entrance}, d.alpha u ≤ 0) ∧
      0 ≤ d.alpha L.entrance ∧
      (∀ e ∈ L.gridArcs, 0 ≤ d.beta e) := Iff.rfl

/-- Literal dual cone from `main_v3.tex:1358–1363`, omitting `d.alpha u` in `(eq:sp_dual_3)`. -/
def TwoWayDualConeLit (d : TwoWayDualAssignment μ ν) : Prop :=
  (∀ e ∈ L.gridArcs, e.1 ≠ L.entrance → e.2 ≠ L.entrance →
    0 ≤ d.alpha e.1 - d.alpha e.2 + d.beta e) ∧
  (∀ v ∈ L.driveAdjSet L.entrance, 0 ≤ -d.alpha v + d.beta (L.entrance, v)) ∧
  (∀ u ∈ L.driveInAdjSet L.entrance, 0 ≤ d.alpha L.entrance + d.beta (u, L.entrance)) ∧
  (∀ u ∈ L.validDrive \ {L.entrance}, d.alpha u ≤ 0) ∧
  0 ≤ d.alpha L.entrance ∧
  (∀ e ∈ L.gridArcs, 0 ≤ d.beta e)

/-- Definitional unfolding of `Papers.arxiv_2506_09961.GridLot.TwoWayDualConeLit`. -/
lemma twoWayDualConeLit_def (d : TwoWayDualAssignment μ ν) :
    L.TwoWayDualConeLit d ↔
      (∀ e ∈ L.gridArcs, e.1 ≠ L.entrance → e.2 ≠ L.entrance →
        0 ≤ d.alpha e.1 - d.alpha e.2 + d.beta e) ∧
      (∀ v ∈ L.driveAdjSet L.entrance, 0 ≤ -d.alpha v + d.beta (L.entrance, v)) ∧
      (∀ u ∈ L.driveInAdjSet L.entrance, 0 ≤ d.alpha L.entrance + d.beta (u, L.entrance)) ∧
      (∀ u ∈ L.validDrive \ {L.entrance}, d.alpha u ≤ 0) ∧
      0 ≤ d.alpha L.entrance ∧
      (∀ e ∈ L.gridArcs, 0 ≤ d.beta e) := Iff.rfl

/-- Repaired dual cone feasibility implies literal dual cone feasibility. -/
lemma TwoWayDualCone.toLit {L : GridLot μ ν} {d : TwoWayDualAssignment μ ν}
    (hd : L.TwoWayDualCone d) : L.TwoWayDualConeLit d := by
  obtain ⟨hd1, hd2, hd3, hd4, hd45, hd5⟩ := (L.twoWayDualCone_def d).mp hd
  refine (L.twoWayDualConeLit_def d).mpr ⟨hd1, hd2, fun u hu ↦ ?_, hd4, hd45, hd5⟩
  have hadj : L.driveDigraph.Adj u L.entrance := mem_driveInAdjSet.mp hu
  have huD : u ∈ L.validDrive := (driveDigraph_adj.mp hadj).1
  have hu_ne : u ≠ L.entrance := L.isLoopless_driveDigraph.ne_of_adj hadj
  have halpha_le := hd4 u (Finset.mem_sdiff.mpr ⟨huD, Finset.notMem_singleton.mpr hu_ne⟩)
  linarith [hd3 u hu]

private lemma sum_sdiff_driveAdj_mul_eq (L : GridLot μ ν) (f : FlowAssignment μ ν)
    (α : Fin μ × Fin ν → ℝ) :
    ∑ u ∈ L.validDrive \ {L.entrance}, (∑ v ∈ L.driveAdjSet u, f.flow (u, v)) * α u =
      ∑ e ∈ L.gridArcs, if e.1 = L.entrance then 0 else f.flow e * α e.1 := by
  let g : Fin μ × Fin ν → Fin μ × Fin ν → ℝ := fun u v ↦
    if (u, v) ∈ L.gridArcs ∧ u ≠ L.entrance then f.flow (u, v) * α u else 0
  calc
    ∑ u ∈ L.validDrive \ {L.entrance}, (∑ v ∈ L.driveAdjSet u, f.flow (u, v)) * α u =
        ∑ u ∈ L.validDrive \ {L.entrance}, ∑ v ∈ L.driveAdjSet u, g u v := by
      refine Finset.sum_congr rfl fun u hu ↦ ?_
      have hu_ne : u ≠ L.entrance := fun h ↦
        (Finset.mem_sdiff.mp hu).2 (Finset.mem_singleton.mpr h)
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun v hv ↦ ?_
      have huv : (u, v) ∈ L.gridArcs := mem_gridArcs.mpr (mem_driveAdjSet.mp hv)
      dsimp [g]; split_ifs with hcond
      · rfl
      · exact absurd ⟨huv, hu_ne⟩ hcond
    _ = ∑ u ∈ L.validDrive \ {L.entrance}, ∑ v : Fin μ × Fin ν, g u v := by
      refine Finset.sum_congr rfl fun u _ ↦
        Finset.sum_subset (Finset.subset_univ _) fun v _ hv ↦ ?_
      dsimp [g]; split_ifs with hcond
      · exact absurd (mem_driveAdjSet.mpr (mem_gridArcs.mp hcond.1)) hv
      · rfl
    _ = ∑ u : Fin μ × Fin ν, ∑ v : Fin μ × Fin ν, g u v := by
      refine Finset.sum_subset (Finset.subset_univ _) fun u _ hu ↦
        Finset.sum_eq_zero fun v _ ↦ ?_
      dsimp [g]; split_ifs with hcond
      · exact absurd (Finset.mem_sdiff.mpr
          ⟨(driveDigraph_adj.mp (mem_gridArcs.mp hcond.1)).1,
           Finset.notMem_singleton.mpr hcond.2⟩) hu
      · rfl
    _ = ∑ e : (Fin μ × Fin ν) × (Fin μ × Fin ν), g e.1 e.2 :=
      (Fintype.sum_prod_type fun e : (Fin μ × Fin ν) × (Fin μ × Fin ν) ↦ g e.1 e.2).symm
    _ = ∑ e ∈ L.gridArcs, g e.1 e.2 := by
      symm
      refine Finset.sum_subset (Finset.subset_univ _) fun e _ he ↦ ?_
      dsimp [g]; split_ifs with hcond
      · exact absurd hcond.1 he
      · rfl
    _ = ∑ e ∈ L.gridArcs, if e.1 = L.entrance then 0 else f.flow e * α e.1 := by
      refine Finset.sum_congr rfl fun e he ↦ ?_
      have he' : (e.1, e.2) ∈ L.gridArcs := he
      dsimp [g]
      by_cases h1 : e.1 = L.entrance
      · simp only [h1, not_true_eq_false, and_false, ↓reduceIte]
      · simp only [he', h1, not_false_eq_true, and_self, ↓reduceIte]

private lemma sum_driveInAdj_mul_eq (L : GridLot μ ν) (f : FlowAssignment μ ν)
    (α : Fin μ × Fin ν → ℝ) :
    (∑ v ∈ L.validDrive \ {L.entrance}, (∑ u ∈ L.driveInAdjSet v, f.flow (u, v)) * α v) -
        (∑ u ∈ L.driveInAdjSet L.entrance, f.flow (u, L.entrance)) * α L.entrance =
      ∑ e ∈ L.gridArcs,
        if e.2 = L.entrance then - (f.flow e * α L.entrance) else f.flow e * α e.2 := by
  let h : Fin μ × Fin ν → Fin μ × Fin ν → ℝ := fun u v ↦
    if (u, v) ∈ L.gridArcs then
      (if v = L.entrance then - (f.flow (u, v) * α L.entrance) else f.flow (u, v) * α v)
    else 0
  have h1 :
      ∑ v ∈ L.validDrive \ {L.entrance}, (∑ u ∈ L.driveInAdjSet v, f.flow (u, v)) * α v =
        ∑ v ∈ Finset.univ.erase L.entrance, ∑ u : Fin μ × Fin ν, h u v := by
    calc
      ∑ v ∈ L.validDrive \ {L.entrance}, (∑ u ∈ L.driveInAdjSet v, f.flow (u, v)) * α v =
          ∑ v ∈ L.validDrive \ {L.entrance}, ∑ u ∈ L.driveInAdjSet v, h u v := by
        refine Finset.sum_congr rfl fun v hv ↦ ?_
        have hv_ne : v ≠ L.entrance := fun heq ↦
          (Finset.mem_sdiff.mp hv).2 (Finset.mem_singleton.mpr heq)
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun u hu ↦ ?_
        have huv : (u, v) ∈ L.gridArcs := mem_gridArcs.mpr (mem_driveInAdjSet.mp hu)
        dsimp [h]; simp only [huv, hv_ne, ↓reduceIte]
      _ = ∑ v ∈ L.validDrive \ {L.entrance}, ∑ u : Fin μ × Fin ν, h u v := by
        refine Finset.sum_congr rfl fun v _ ↦
          Finset.sum_subset (Finset.subset_univ _) fun u _ hu ↦ ?_
        have huv_not : (u, v) ∉ L.gridArcs := fun hmem ↦
          hu (mem_driveInAdjSet.mpr (mem_gridArcs.mp hmem))
        dsimp [h]; simp only [huv_not, ↓reduceIte]
      _ = ∑ v ∈ Finset.univ.erase L.entrance, ∑ u : Fin μ × Fin ν, h u v := by
        refine Finset.sum_subset ?_ fun v hv_er hv_sdiff ↦ ?_
        · intro v hv
          exact Finset.mem_erase.mpr
            ⟨fun heq ↦ (Finset.mem_sdiff.mp hv).2 (Finset.mem_singleton.mpr heq),
             Finset.mem_univ v⟩
        · refine Finset.sum_eq_zero fun u _ ↦ ?_
          dsimp [h]; split_ifs with huv hv_eq
          · exact absurd hv_eq (Finset.mem_erase.mp hv_er).1
          · exact absurd (Finset.mem_sdiff.mpr
              ⟨(driveDigraph_adj.mp (mem_gridArcs.mp huv)).2.1,
               Finset.notMem_singleton.mpr (Finset.mem_erase.mp hv_er).1⟩) hv_sdiff
          · rfl
  have h2 :
      - ((∑ u ∈ L.driveInAdjSet L.entrance, f.flow (u, L.entrance)) * α L.entrance) =
        ∑ u : Fin μ × Fin ν, h u L.entrance := by
    calc
      - ((∑ u ∈ L.driveInAdjSet L.entrance, f.flow (u, L.entrance)) * α L.entrance) =
          ∑ u ∈ L.driveInAdjSet L.entrance, h u L.entrance := by
        rw [Finset.sum_mul, ← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun u hu ↦ ?_
        have huv : (u, L.entrance) ∈ L.gridArcs := mem_gridArcs.mpr (mem_driveInAdjSet.mp hu)
        dsimp [h]; simp only [huv, ↓reduceIte]
      _ = ∑ u : Fin μ × Fin ν, h u L.entrance := by
        refine Finset.sum_subset (Finset.subset_univ _) fun u _ hu ↦ ?_
        have huv_not : (u, L.entrance) ∉ L.gridArcs := fun hmem ↦
          hu (mem_driveInAdjSet.mpr (mem_gridArcs.mp hmem))
        dsimp [h]; simp only [huv_not, ↓reduceIte]
  have hfull :
      ∑ v : Fin μ × Fin ν, ∑ u : Fin μ × Fin ν, h u v = ∑ e ∈ L.gridArcs, h e.1 e.2 := by
    calc
      ∑ v : Fin μ × Fin ν, ∑ u : Fin μ × Fin ν, h u v =
          ∑ u : Fin μ × Fin ν, ∑ v : Fin μ × Fin ν, h u v := Finset.sum_comm
      _ = ∑ e : (Fin μ × Fin ν) × (Fin μ × Fin ν), h e.1 e.2 :=
        (Fintype.sum_prod_type fun e : (Fin μ × Fin ν) × (Fin μ × Fin ν) ↦ h e.1 e.2).symm
      _ = ∑ e ∈ L.gridArcs, h e.1 e.2 := by
        symm
        refine Finset.sum_subset (Finset.subset_univ _) fun e _ he ↦ ?_
        have he' : (e.1, e.2) ∉ L.gridArcs := he
        dsimp [h]; simp only [he', ↓reduceIte]
  have hsplit := Finset.add_sum_erase (Finset.univ : Finset (Fin μ × Fin ν))
    (fun v ↦ ∑ u : Fin μ × Fin ν, h u v) (Finset.mem_univ L.entrance)
  have hcongr_rhs :
      ∑ e ∈ L.gridArcs, h e.1 e.2 =
        ∑ e ∈ L.gridArcs,
          if e.2 = L.entrance then - (f.flow e * α L.entrance) else f.flow e * α e.2 := by
    refine Finset.sum_congr rfl fun e he ↦ ?_
    have he' : (e.1, e.2) ∈ L.gridArcs := he
    dsimp [h]; simp only [he', ↓reduceIte]
  linarith

/-- Weak duality for the two-way Benders subproblem: any feasible flow and repaired dual cone
point satisfy `0 ≤ L.twoWayDualObj vars M d`. -/
theorem twoWayBenders_weakDuality {L : GridLot μ ν} {vars : LayoutAssignment μ ν}
    {f : FlowAssignment μ ν} {M : ℝ} {d : TwoWayDualAssignment μ ν}
    (hsub : L.TwoWayBendersSubproblem vars f M) (hd : L.TwoWayDualCone d) :
    0 ≤ L.twoWayDualObj vars M d := by
  rw [twoWayDualObj_def]
  obtain ⟨horig, hdest, hhead, hnn⟩ := (L.twoWayBendersSubproblem_def vars f M).mp hsub
  have hhead' := (L.twoWayFlowHead_def vars f M).mp hhead
  have hnn' := (L.flowNonneg_def f).mp hnn
  obtain ⟨hd1, hd2, hd3, hd4, hd45, hd5⟩ := (L.twoWayDualCone_def d).mp hd
  have hterm1 :
      ∑ u ∈ L.validDrive \ {L.entrance},
          ((∑ v ∈ L.driveAdjSet u, f.flow (u, v)) -
            ∑ v ∈ L.driveInAdjSet u, f.flow (v, u)) * d.alpha u ≤
        ∑ u ∈ L.validDrive \ {L.entrance}, vars.y u * d.alpha u :=
    Finset.sum_le_sum fun u hu ↦ mul_le_mul_of_nonpos_right (horig u hu) (hd4 u hu)
  have hterm2 :
      (∑ u ∈ L.driveInAdjSet L.entrance, f.flow (u, L.entrance)) * d.alpha L.entrance ≤
        ((∑ u ∈ L.validDrive, vars.y u) - 1) * d.alpha L.entrance :=
    mul_le_mul_of_nonneg_right hdest hd45
  have hterm3 :
      ∑ e ∈ L.gridArcs, f.flow e * d.beta e ≤
        ∑ e ∈ L.gridArcs, M * vars.y e.2 * d.beta e :=
    Finset.sum_le_sum fun e he ↦ mul_le_mul_of_nonneg_right (hhead' e he) (hd5 e he)
  have hout := sum_sdiff_driveAdj_mul_eq L f d.alpha
  have hin := sum_driveInAdj_mul_eq L f d.alpha
  have hrew :
      (∑ u ∈ L.validDrive \ {L.entrance},
          ((∑ v ∈ L.driveAdjSet u, f.flow (u, v)) -
            ∑ v ∈ L.driveInAdjSet u, f.flow (v, u)) * d.alpha u) +
        (∑ u ∈ L.driveInAdjSet L.entrance, f.flow (u, L.entrance)) * d.alpha L.entrance +
        ∑ e ∈ L.gridArcs, f.flow e * d.beta e =
        ∑ e ∈ L.gridArcs,
          ((if e.1 = L.entrance then 0 else f.flow e * d.alpha e.1) -
            (if e.2 = L.entrance then - (f.flow e * d.alpha L.entrance)
             else f.flow e * d.alpha e.2) + f.flow e * d.beta e) := by
    have hsub_eq :
        ∑ u ∈ L.validDrive \ {L.entrance},
            ((∑ v ∈ L.driveAdjSet u, f.flow (u, v)) -
              ∑ v ∈ L.driveInAdjSet u, f.flow (v, u)) * d.alpha u =
          (∑ u ∈ L.validDrive \ {L.entrance},
              (∑ v ∈ L.driveAdjSet u, f.flow (u, v)) * d.alpha u) -
            ∑ u ∈ L.validDrive \ {L.entrance},
              (∑ v ∈ L.driveInAdjSet u, f.flow (v, u)) * d.alpha u := by
      simp only [sub_mul, Finset.sum_sub_distrib]
    rw [hsub_eq, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← hout, ← hin]
    ring
  have hsum_nonneg :
      0 ≤ ∑ e ∈ L.gridArcs,
          ((if e.1 = L.entrance then 0 else f.flow e * d.alpha e.1) -
            (if e.2 = L.entrance then - (f.flow e * d.alpha L.entrance)
             else f.flow e * d.alpha e.2) + f.flow e * d.beta e) := by
    refine Finset.sum_nonneg fun e he ↦ ?_
    have hf_nn : 0 ≤ f.flow e := hnn' e he
    have hne : e.1 ≠ e.2 := L.ne_of_mem_gridArcs he
    by_cases h1 : e.1 = L.entrance
    · have h2 : e.2 ≠ L.entrance := fun heq ↦ hne (h1.trans heq.symm)
      split_ifs
      have hcoeff : 0 ≤ -d.alpha e.2 + d.beta e := by
        have h' := hd2 e.2 (mem_driveAdjSet.mpr (h1 ▸ mem_gridArcs.mp he))
        have heq : (L.entrance, e.2) = e := Prod.ext h1.symm rfl
        rwa [heq] at h'
      nlinarith
    · by_cases h2 : e.2 = L.entrance
      · split_ifs
        have hcoeff : 0 ≤ d.alpha e.1 + d.alpha L.entrance + d.beta e := by
          have h' := hd3 e.1 (mem_driveInAdjSet.mpr (h2 ▸ mem_gridArcs.mp he))
          have heq : (e.1, L.entrance) = e := Prod.ext rfl h2.symm
          rwa [heq] at h'
        nlinarith
      · split_ifs
        have hcoeff := hd1 e he h1 h2
        nlinarith
  linarith

/-! ### 3. Dual ray families `E₁`–`E₄` and extremality of `E₃` -/

/-- Extreme dual ray `E₁` (`main_v3.tex:1375`): `α_{pq} = 1`, all other coordinates `0`. -/
def twoWayDualRayE1 : TwoWayDualAssignment μ ν where
  alpha u := if u = L.entrance then 1 else 0
  beta _ := 0

/-- Definitional unfolding of `Papers.arxiv_2506_09961.GridLot.twoWayDualRayE1`. -/
lemma twoWayDualRayE1_def :
    L.twoWayDualRayE1 =
      ⟨fun u ↦ if u = L.entrance then 1 else 0, fun _ ↦ 0⟩ := by
  rfl

/-- Evaluation of `alpha` on `twoWayDualRayE1`. -/
@[simp] lemma twoWayDualRayE1_alpha (u : Fin μ × Fin ν) :
    L.twoWayDualRayE1.alpha u = if u = L.entrance then 1 else 0 := by
  rfl

/-- Evaluation of `beta` on `twoWayDualRayE1`. -/
@[simp] lemma twoWayDualRayE1_beta (e : (Fin μ × Fin ν) × (Fin μ × Fin ν)) :
    L.twoWayDualRayE1.beta e = 0 := by
  rfl

/-- `twoWayDualRayE1` lies in `L.TwoWayDualCone`. -/
theorem twoWayDualRayE1_mem_cone : L.TwoWayDualCone L.twoWayDualRayE1 := by
  rw [twoWayDualCone_def]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro e _ h1 h2; simp [h1, h2]
  · intro v hv
    have hne : v ≠ L.entrance := (L.isLoopless_driveDigraph.ne_of_adj (mem_driveAdjSet.mp hv)).symm
    simp [hne]
  · intro u hu
    have hne : u ≠ L.entrance := L.isLoopless_driveDigraph.ne_of_adj (mem_driveInAdjSet.mp hu)
    simp [hne]
  · intro u hu
    have hne : u ≠ L.entrance := fun h ↦ (Finset.mem_sdiff.mp hu).2 (Finset.mem_singleton.mpr h)
    simp [hne]
  · simp
  · intro e _; simp

/-- Extreme dual ray `E₂(e)` (`main_v3.tex:1376`): `β_{e} = 1` on arc `e ∈ A`, `0` elsewhere. -/
def twoWayDualRayE2 (e : (Fin μ × Fin ν) × (Fin μ × Fin ν)) : TwoWayDualAssignment μ ν where
  alpha _ := 0
  beta e' := if e' = e ∧ e' ∈ L.gridArcs then 1 else 0

/-- Definitional unfolding of `Papers.arxiv_2506_09961.GridLot.twoWayDualRayE2`. -/
lemma twoWayDualRayE2_def (e : (Fin μ × Fin ν) × (Fin μ × Fin ν)) :
    L.twoWayDualRayE2 e =
      ⟨fun _ ↦ 0, fun e' ↦ if e' = e ∧ e' ∈ L.gridArcs then 1 else 0⟩ := by
  rfl

/-- Evaluation of `alpha` on `twoWayDualRayE2`. -/
@[simp] lemma twoWayDualRayE2_alpha (e : (Fin μ × Fin ν) × (Fin μ × Fin ν))
    (u : Fin μ × Fin ν) :
    (L.twoWayDualRayE2 e).alpha u = 0 := by
  rfl

/-- Evaluation of `beta` on `twoWayDualRayE2`. -/
@[simp] lemma twoWayDualRayE2_beta (e e' : (Fin μ × Fin ν) × (Fin μ × Fin ν)) :
    (L.twoWayDualRayE2 e).beta e' = if e' = e ∧ e' ∈ L.gridArcs then 1 else 0 := by
  rfl

/-- `twoWayDualRayE2 e` lies in `L.TwoWayDualCone`. -/
theorem twoWayDualRayE2_mem_cone (e : (Fin μ × Fin ν) × (Fin μ × Fin ν)) :
    L.TwoWayDualCone (L.twoWayDualRayE2 e) := by
  rw [twoWayDualCone_def]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> intros <;> simp <;> split_ifs <;> norm_num

/-- Cut dual ray `E₃(S)` (`main_v3.tex:1377`): `α_{u} = -1` on `S` and `β_{u, v} = 1` for arcs
`(u, v) ∈ A` with `u ∈ S` and `v ∈ D \ S`. -/
def twoWayDualRayE3 (S : Finset (Fin μ × Fin ν)) : TwoWayDualAssignment μ ν where
  alpha u := if u ∈ S then -1 else 0
  beta e := if e ∈ L.gridArcs ∧ e.1 ∈ S ∧ e.2 ∈ L.validDrive \ S then 1 else 0

/-- Definitional unfolding of `Papers.arxiv_2506_09961.GridLot.twoWayDualRayE3`. -/
lemma twoWayDualRayE3_def (S : Finset (Fin μ × Fin ν)) :
    L.twoWayDualRayE3 S =
      ⟨fun u ↦ if u ∈ S then -1 else 0,
       fun e ↦ if e ∈ L.gridArcs ∧ e.1 ∈ S ∧ e.2 ∈ L.validDrive \ S then 1 else 0⟩ := by
  rfl

/-- Evaluation of `alpha` on `twoWayDualRayE3`. -/
@[simp] lemma twoWayDualRayE3_alpha (S : Finset (Fin μ × Fin ν)) (u : Fin μ × Fin ν) :
    (L.twoWayDualRayE3 S).alpha u = if u ∈ S then -1 else 0 := by
  rfl

/-- Evaluation of `beta` on `twoWayDualRayE3`. -/
@[simp] lemma twoWayDualRayE3_beta (S : Finset (Fin μ × Fin ν))
    (e : (Fin μ × Fin ν) × (Fin μ × Fin ν)) :
    (L.twoWayDualRayE3 S).beta e =
      if e ∈ L.gridArcs ∧ e.1 ∈ S ∧ e.2 ∈ L.validDrive \ S then 1 else 0 := by
  rfl

/-- `twoWayDualRayE3 S` lies in `L.TwoWayDualCone` whenever `S ⊆ D \ {(p, q)}`. -/
theorem twoWayDualRayE3_mem_cone {L : GridLot μ ν} {S : Finset (Fin μ × Fin ν)}
    (hS : S ⊆ L.validDrive \ {L.entrance}) :
    L.TwoWayDualCone (L.twoWayDualRayE3 S) := by
  have hent_not : L.entrance ∉ S := fun h ↦
    (Finset.mem_sdiff.mp (hS h)).2 (Finset.mem_singleton_self _)
  rw [twoWayDualCone_def]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro e he _ _
    have he2 : e.2 ∈ L.validDrive := (driveDigraph_adj.mp (mem_gridArcs.mp he)).2.1
    simp only [twoWayDualRayE3_alpha, twoWayDualRayE3_beta]
    by_cases h1 : e.1 ∈ S <;> by_cases h2 : e.2 ∈ S <;>
      simp [he, he2, h1, h2]
  · intro v hv
    simp only [twoWayDualRayE3_alpha, twoWayDualRayE3_beta, hent_not, and_false, false_and,
      ↓reduceIte, add_zero, neg_nonneg]
    split_ifs <;> norm_num
  · intro u hu
    have he : (u, L.entrance) ∈ L.gridArcs := mem_gridArcs.mpr (mem_driveInAdjSet.mp hu)
    have hentD : L.entrance ∈ L.validDrive := (driveDigraph_adj.mp (mem_gridArcs.mp he)).2.1
    simp only [twoWayDualRayE3_alpha, twoWayDualRayE3_beta, hent_not, ↓reduceIte, add_zero]
    by_cases huS : u ∈ S <;> simp [he, hentD, hent_not, huS]
  · intro u _
    simp only [twoWayDualRayE3_alpha]
    split_ifs <;> norm_num
  · simp [hent_not]
  · intro e _
    simp only [twoWayDualRayE3_beta]
    split_ifs <;> norm_num

/-- Evaluation of `twoWayDualObj` on `twoWayDualRayE3 S`. -/
lemma twoWayDualObj_twoWayDualRayE3 {L : GridLot μ ν} {vars : LayoutAssignment μ ν} {M : ℝ}
    {S : Finset (Fin μ × Fin ν)} (hS : S ⊆ L.validDrive \ {L.entrance}) :
    L.twoWayDualObj vars M (L.twoWayDualRayE3 S) =
      (∑ e ∈ L.gridArcs.filter (fun e ↦ e.1 ∈ S ∧ e.2 ∈ L.validDrive \ S), M * vars.y e.2) -
        ∑ u ∈ S, vars.y u := by
  have hent_not : L.entrance ∉ S := fun h ↦
    (Finset.mem_sdiff.mp (hS h)).2 (Finset.mem_singleton_self _)
  rw [twoWayDualObj_def]
  have h1 :
      ∑ u ∈ L.validDrive \ {L.entrance}, vars.y u * (L.twoWayDualRayE3 S).alpha u =
        - ∑ u ∈ S, vars.y u := by
    rw [← Finset.sum_subset hS]
    · rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun u hu ↦ by simp [hu]
    · intro u _ hu
      simp [hu]
  have h2 : ((∑ u ∈ L.validDrive, vars.y u) - 1) * (L.twoWayDualRayE3 S).alpha L.entrance = 0 := by
    simp [hent_not]
  have h3 :
      ∑ e ∈ L.gridArcs, M * vars.y e.2 * (L.twoWayDualRayE3 S).beta e =
        ∑ e ∈ L.gridArcs.filter (fun e ↦ e.1 ∈ S ∧ e.2 ∈ L.validDrive \ S), M * vars.y e.2 := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun e he ↦ ?_
    simp only [twoWayDualRayE3_beta, he, true_and]
    split_ifs <;> ring
  linarith

/-- Entrance-lifted dual ray `E₄(S)`: `α_{pq} = 1`, `α_{u} = -1` on `S`, `β_{u, v} = 1` for
arcs `(u, v) ∈ A` with `u ∈ S` and `v ∈ (D \ S) \ {(p, q)}`, and `β_{u, pq} = 0`. -/
def twoWayDualRayE4 (S : Finset (Fin μ × Fin ν)) : TwoWayDualAssignment μ ν where
  alpha u := if u = L.entrance then 1 else if u ∈ S then -1 else 0
  beta e :=
    if e ∈ L.gridArcs ∧ e.1 ∈ S ∧ e.2 ∈ (L.validDrive \ S) \ {L.entrance} then 1 else 0

/-- Definitional unfolding of `Papers.arxiv_2506_09961.GridLot.twoWayDualRayE4`. -/
lemma twoWayDualRayE4_def (S : Finset (Fin μ × Fin ν)) :
    L.twoWayDualRayE4 S =
      ⟨fun u ↦ if u = L.entrance then 1 else if u ∈ S then -1 else 0,
       fun e ↦
         if e ∈ L.gridArcs ∧ e.1 ∈ S ∧ e.2 ∈ (L.validDrive \ S) \ {L.entrance} then 1 else 0⟩ :=
  by rfl

/-- Evaluation of `alpha` on `twoWayDualRayE4`. -/
@[simp] lemma twoWayDualRayE4_alpha (S : Finset (Fin μ × Fin ν)) (u : Fin μ × Fin ν) :
    (L.twoWayDualRayE4 S).alpha u = if u = L.entrance then 1 else if u ∈ S then -1 else 0 := by
  rfl

/-- Evaluation of `beta` on `twoWayDualRayE4`. -/
@[simp] lemma twoWayDualRayE4_beta (S : Finset (Fin μ × Fin ν))
    (e : (Fin μ × Fin ν) × (Fin μ × Fin ν)) :
    (L.twoWayDualRayE4 S).beta e =
      if e ∈ L.gridArcs ∧ e.1 ∈ S ∧ e.2 ∈ (L.validDrive \ S) \ {L.entrance} then 1 else 0 := by
  rfl

/-- `twoWayDualRayE4 S` lies in `L.TwoWayDualCone` for every `S : Finset (Fin μ × Fin ν)`. -/
theorem twoWayDualRayE4_mem_cone {L : GridLot μ ν} {S : Finset (Fin μ × Fin ν)} :
    L.TwoWayDualCone (L.twoWayDualRayE4 S) := by
  rw [twoWayDualCone_def]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro e he h1 h2
    have he2 : e.2 ∈ L.validDrive := (driveDigraph_adj.mp (mem_gridArcs.mp he)).2.1
    simp only [twoWayDualRayE4_alpha, twoWayDualRayE4_beta, h1, ↓reduceIte, h2]
    by_cases hs1 : e.1 ∈ S <;> by_cases hs2 : e.2 ∈ S <;>
      simp [he, he2, hs1, hs2, h2]
  · intro v hv
    have hne : v ≠ L.entrance := (L.isLoopless_driveDigraph.ne_of_adj (mem_driveAdjSet.mp hv)).symm
    simp only [twoWayDualRayE4_alpha, twoWayDualRayE4_beta, hne, ↓reduceIte]
    split_ifs <;> norm_num
  · intro u hu
    have hne : u ≠ L.entrance := L.isLoopless_driveDigraph.ne_of_adj (mem_driveInAdjSet.mp hu)
    simp only [twoWayDualRayE4_alpha, twoWayDualRayE4_beta, hne, ↓reduceIte,
      Finset.mem_sdiff, Finset.mem_singleton, not_true_eq_false, and_false, add_zero]
    split_ifs <;> norm_num
  · intro u hu
    have hne : u ≠ L.entrance := fun h ↦ (Finset.mem_sdiff.mp hu).2 (Finset.mem_singleton.mpr h)
    simp only [twoWayDualRayE4_alpha, hne, ↓reduceIte]
    split_ifs <;> norm_num
  · simp
  · intro e _
    simp only [twoWayDualRayE4_beta]
    split_ifs <;> norm_num

/-- Nonnegativity of `twoWayDualObj` on `twoWayDualRayE4 S` whenever `y_{pq} = 1`, `y ≥ 0`,
`0 ≤ M`, and `S ⊆ D \ {(p, q)}`. -/
lemma twoWayDualObj_twoWayDualRayE4_nonneg {L : GridLot μ ν} {vars : LayoutAssignment μ ν}
    {M : ℝ} (hent : L.entrance ∈ L.validDrive) (hnn : L.NonnegLayout vars)
    (hy_ent : vars.y L.entrance = 1) (hM : 0 ≤ M) {S : Finset (Fin μ × Fin ν)}
    (hS : S ⊆ L.validDrive \ {L.entrance}) :
    0 ≤ L.twoWayDualObj vars M (L.twoWayDualRayE4 S) := by
  have hnn_y := ((L.nonnegLayout_def vars).mp hnn).2.2
  rw [twoWayDualObj_def]
  have h1 :
      ∑ u ∈ L.validDrive \ {L.entrance}, vars.y u * (L.twoWayDualRayE4 S).alpha u =
        - ∑ u ∈ S, vars.y u := by
    have hcongr :
        ∑ u ∈ L.validDrive \ {L.entrance}, vars.y u * (L.twoWayDualRayE4 S).alpha u =
          ∑ u ∈ L.validDrive \ {L.entrance}, if u ∈ S then -vars.y u else 0 := by
      refine Finset.sum_congr rfl fun u hu ↦ ?_
      have hu_ne : u ≠ L.entrance := fun h ↦
        (Finset.mem_sdiff.mp hu).2 (Finset.mem_singleton.mpr h)
      simp only [twoWayDualRayE4_alpha, hu_ne, ↓reduceIte]
      split_ifs <;> ring
    rw [hcongr, ← Finset.sum_subset hS]
    · rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun u hu ↦ by simp [hu]
    · intro u _ hu; simp [hu]
  have h2 :
      ((∑ u ∈ L.validDrive, vars.y u) - 1) * (L.twoWayDualRayE4 S).alpha L.entrance =
        ∑ u ∈ L.validDrive \ {L.entrance}, vars.y u := by
    have hsdiff : L.validDrive \ {L.entrance} = L.validDrive.erase L.entrance := by
      ext u; simp [Finset.mem_sdiff, Finset.mem_erase, and_comm]
    simp only [twoWayDualRayE4_alpha, ↓reduceIte, mul_one, hsdiff]
    linarith [Finset.add_sum_erase L.validDrive vars.y hent]
  have hdiff :
      0 ≤ (∑ u ∈ L.validDrive \ {L.entrance}, vars.y u) - ∑ u ∈ S, vars.y u := by
    rw [← Finset.sum_sdiff hS]
    have hs_nn : 0 ≤ ∑ u ∈ (L.validDrive \ {L.entrance}) \ S, vars.y u :=
      Finset.sum_nonneg fun u hu ↦ hnn_y u (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp hu).1).1
    linarith
  have h3 : 0 ≤ ∑ e ∈ L.gridArcs, M * vars.y e.2 * (L.twoWayDualRayE4 S).beta e := by
    refine Finset.sum_nonneg fun e he ↦ ?_
    have he2D : e.2 ∈ L.validDrive := (driveDigraph_adj.mp (mem_gridArcs.mp he)).2.1
    have hbeta_nn : 0 ≤ (L.twoWayDualRayE4 S).beta e := by
      simp only [twoWayDualRayE4_beta]; split_ifs <;> norm_num
    exact mul_nonneg (mul_nonneg hM (hnn_y e.2 he2D)) hbeta_nn
  linarith

/-- Induced subgraph connectivity on `S` inside `L.driveDigraph`: every pair of vertices in `S`
is connected by a walk remaining inside `S`. -/
def TwoWayConnectedOn (S : Finset (Fin μ × Fin ν)) : Prop :=
  ∀ u ∈ S, ∀ v ∈ S, ReflTransGen (fun a b ↦ a ∈ S ∧ b ∈ S ∧ L.driveDigraph.Adj a b) u v

/-- Definitional unfolding of `Papers.arxiv_2506_09961.GridLot.TwoWayConnectedOn`. -/
lemma twoWayConnectedOn_def (S : Finset (Fin μ × Fin ν)) :
    L.TwoWayConnectedOn S ↔
      ∀ u ∈ S, ∀ v ∈ S,
        ReflTransGen (fun a b ↦ a ∈ S ∧ b ∈ S ∧ L.driveDigraph.Adj a b) u v := Iff.rfl

end Benders

end GridLot

end Papers.arxiv_2506_09961

