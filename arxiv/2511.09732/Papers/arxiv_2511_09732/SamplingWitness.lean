module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Perrin E. Ruth, Maria K. Cameron, "Theory
   and algorithms for clusters of cycles in graphs for material networks", arXiv:2511.09732,
   https://arxiv.org/abs/2511.09732v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2511_09732.RandomSampling

import Mathlib.Algebra.CharP.Two
import Mathlib.Algebra.Field.ZMod
import Mathlib.Data.ZMod.Basic
import Mathlib.FieldTheory.Finiteness
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Triangular Prism Witness and Sampling Transition-Formula Erratum

This module instantiates the basic and `sli`-transversal MCB Markov chains on the 6-vertex
triangular prism graph (`K₃ □ K₂`, `triPrismGraph`, cyclomatic number `ν = 4`) and provides a
formal counterexample disproving the unguarded denominators `|P|` and `∑_{C' ∈ P} 1/|S(C')|` in
`eq:2854` (`L2854`) and `eq:rand_trans_prob` (`L2929`) of Perrin E. Ruth and Maria K. Cameron,
*Theory and algorithms for clusters of cycles in graphs for material networks*
(`arXiv:2511.09732v1`).

## Main declarations

* `triPrismGraph`, `triPrismGraph_connected`, `triPrismGraph_cyclomaticNumber`: the 6-vertex
  triangular prism (`9` edges, `ν = 4`).
* `triT1`, `triT2`, `triS01`, `triS12`, `triS02`, `triM₀`, `triM₁`, `isMCB_triM₀`, `isMCB_triM₁`:
  the two 3-cycles, three 4-cycles, and two MCBs of cost `14`.
* `triPrism_relevantCycles`, `triPrism_sliClass_singleton`, `triPrism_isSliTransversal`: exact
  relevant cycles (`card = 5`) and singleton `sli` classes, yielding an `IsSliTransversal`.
* `erratum_rand_trans_prob_triPrism`: proves `basicMCBChain` and `efficientMCBChain` assign
  transition probability `1 / 3`, whereas the literal `|P|` / `∑_{D ∈ P} 1/|S(D)|` expressions in
  `eq:2854` and `eq:rand_trans_prob` yield `1 / 5 ≠ 1 / 3` and sum to `3 / 5 ≠ 1` over the valid
  equal-length swaps `polyhedronEqFaces triM₀ triS02`.
-/

public section

namespace Papers.arxiv_2511_09732

open SimpleGraph Finset

section TriPrismHelpers

private lemma cycleSpace_edge_val_eq_one_sw {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    [Fintype G.edgeSet] (c : G.cycleSpace) (e : G.edgeFinset) :
    c.1 e = 1 ↔ e.1 ∈ cycleEdges c := by
  rw [mem_cycleEdges_iff]
  exact ⟨fun h ↦ ⟨e.2, h⟩, fun ⟨_, h⟩ ↦ h⟩

private lemma cycleSpace_edge_val_eq_zero_sw {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    [Fintype G.edgeSet] (c : G.cycleSpace) (e : G.edgeFinset) :
    c.1 e = 0 ↔ e.1 ∉ cycleEdges c := by
  rw [← cycleSpace_edge_val_eq_one_sw]
  have hz : c.1 e = 0 ∨ c.1 e = 1 := by
    generalize c.1 e = x
    fin_cases x <;> [exact Or.inl rfl; exact Or.inr rfl]
  rcases hz with h | h <;> simp [h]

private lemma cycleSpace_linearIndependent_of_unique_edge_sw {ι V : Type*} [Finite ι]
    [DecidableEq V] {G : SimpleGraph V} [Fintype G.edgeSet]
    (f : ι → G.cycleSpace) (e : ι → G.edgeFinset)
    (h1 : ∀ i, (f i).1 (e i) = 1) (h0 : ∀ i j, i ≠ j → (f j).1 (e i) = 0) :
    LinearIndependent (ZMod 2) f := by
  let _ : Fintype ι := Fintype.ofFinite ι
  rw [Fintype.linearIndependent_iff]
  intro g hg i
  have hev := congrFun (congrArg Subtype.val hg) (e i)
  simp only [Finset.sum_apply, Submodule.coe_sum, SetLike.val_smul, Pi.smul_apply,
    smul_eq_mul, Submodule.coe_zero, Pi.zero_apply] at hev
  rw [Finset.sum_eq_single i] at hev
  · rwa [h1 i, mul_one] at hev
  · intro j _ hji
    rw [h0 i j hji.symm, mul_zero]
  · intro hi
    exact absurd (Finset.mem_univ i) hi

private lemma isCycleBasis_of_linearIndependent_card_sw {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [Fintype G.edgeSet] {B : Finset G.cycleSpace}
    (hInd : LinearIndependent (ZMod 2) (Subtype.val : B → G.cycleSpace))
    (hcard : B.card = G.cyclomaticNumber) : IsCycleBasis G B := by
  classical
  refine ⟨hInd, ?_⟩
  have hspan : Submodule.span (ZMod 2) (Set.range (Subtype.val : B → G.cycleSpace)) = ⊤ := by
    apply Submodule.eq_top_of_finrank_eq (K := ZMod 2)
    rw [finrank_span_eq_card hInd, Fintype.card_coe, hcard, finrank_cycleSpace]
  simpa [Subtype.range_coe_subtype] using hspan

end TriPrismHelpers

section TriPrismGraph

/-- The 6-vertex triangular prism graph `K₃ □ K₂` on `Fin 6`: two triangles `{0,1,2}` and
`{3,4,5}` joined by rungs `0-3`, `1-4`, `2-5`. -/
@[expose] def triPrismGraph : SimpleGraph (Fin 6) :=
  fromEdgeSet (({s(0, 1), s(1, 2), s(2, 0), s(3, 4), s(4, 5), s(5, 3),
    s(0, 3), s(1, 4), s(2, 5)} : Finset (Sym2 (Fin 6))) : Set (Sym2 (Fin 6)))

lemma triPrismGraph_def :
    triPrismGraph = fromEdgeSet (({s(0, 1), s(1, 2), s(2, 0), s(3, 4), s(4, 5), s(5, 3),
      s(0, 3), s(1, 4), s(2, 5)} : Finset (Sym2 (Fin 6))) : Set (Sym2 (Fin 6))) := rfl

@[simp]
lemma triPrismGraph_adj (u v : Fin 6) :
    triPrismGraph.Adj u v ↔
      s(u, v) ∈ ({s(0, 1), s(1, 2), s(2, 0), s(3, 4), s(4, 5), s(5, 3),
        s(0, 3), s(1, 4), s(2, 5)} : Finset (Sym2 (Fin 6))) ∧ u ≠ v := by
  simp [triPrismGraph_def, fromEdgeSet_adj]

/-- Decidable adjacency instance for `triPrismGraph`. -/
instance instDecidableRelTriPrismGraphAdj : DecidableRel triPrismGraph.Adj :=
  fun u v ↦ decidable_of_iff _ (triPrismGraph_adj u v).symm

lemma triPrismGraph_edgeFinset_eq :
    triPrismGraph.edgeFinset =
      ({s(0, 1), s(1, 2), s(2, 0), s(3, 4), s(4, 5), s(5, 3),
        s(0, 3), s(1, 4), s(2, 5)} : Finset (Sym2 (Fin 6))) := by
  decide

/-- `triPrismGraph` is connected. -/
theorem triPrismGraph_connected : triPrismGraph.Connected := by
  refine ⟨fun u v ↦ ?_⟩
  have h0 : ∀ w : Fin 6, triPrismGraph.Reachable 0 w := by
    intro w
    fin_cases w
    · exact Reachable.refl 0
    · exact Adj.reachable (by decide)
    · exact Adj.reachable (by decide)
    · exact Adj.reachable (by decide)
    · exact (Adj.reachable (by decide : triPrismGraph.Adj 0 1)).trans (Adj.reachable (by decide))
    · exact (Adj.reachable (by decide : triPrismGraph.Adj 0 2)).trans (Adj.reachable (by decide))
  exact (h0 u).symm.trans (h0 v)

/-- `triPrismGraph` has cyclomatic number `ν = 4`. -/
theorem triPrismGraph_cyclomaticNumber : triPrismGraph.cyclomaticNumber = 4 := by
  rw [triPrismGraph_connected.cyclomaticNumber_eq, triPrismGraph_edgeFinset_eq]
  decide

private def triT1Walk : triPrismGraph.Walk 0 0 :=
  Walk.cons (by decide : triPrismGraph.Adj 0 1)
    (Walk.cons (by decide : triPrismGraph.Adj 1 2)
      (Walk.cons (by decide : triPrismGraph.Adj 2 0) Walk.nil))

private lemma triT1Walk_isCycle : triT1Walk.IsCycle := by
  dsimp only [triT1Walk]
  exact (Walk.cons_isCycle_iff _ _).mpr ⟨Walk.IsPath.mk' (by decide), by decide⟩

private def triT2Walk : triPrismGraph.Walk 3 3 :=
  Walk.cons (by decide : triPrismGraph.Adj 3 4)
    (Walk.cons (by decide : triPrismGraph.Adj 4 5)
      (Walk.cons (by decide : triPrismGraph.Adj 5 3) Walk.nil))

private lemma triT2Walk_isCycle : triT2Walk.IsCycle := by
  dsimp only [triT2Walk]
  exact (Walk.cons_isCycle_iff _ _).mpr ⟨Walk.IsPath.mk' (by decide), by decide⟩

private def triS01Walk : triPrismGraph.Walk 0 0 :=
  Walk.cons (by decide : triPrismGraph.Adj 0 1)
    (Walk.cons (by decide : triPrismGraph.Adj 1 4)
      (Walk.cons (by decide : triPrismGraph.Adj 4 3)
        (Walk.cons (by decide : triPrismGraph.Adj 3 0) Walk.nil)))

private lemma triS01Walk_isCycle : triS01Walk.IsCycle := by
  dsimp only [triS01Walk]
  exact (Walk.cons_isCycle_iff _ _).mpr ⟨Walk.IsPath.mk' (by decide), by decide⟩

private def triS12Walk : triPrismGraph.Walk 1 1 :=
  Walk.cons (by decide : triPrismGraph.Adj 1 2)
    (Walk.cons (by decide : triPrismGraph.Adj 2 5)
      (Walk.cons (by decide : triPrismGraph.Adj 5 4)
        (Walk.cons (by decide : triPrismGraph.Adj 4 1) Walk.nil)))

private lemma triS12Walk_isCycle : triS12Walk.IsCycle := by
  dsimp only [triS12Walk]
  exact (Walk.cons_isCycle_iff _ _).mpr ⟨Walk.IsPath.mk' (by decide), by decide⟩

private def triS02Walk : triPrismGraph.Walk 0 0 :=
  Walk.cons (by decide : triPrismGraph.Adj 0 2)
    (Walk.cons (by decide : triPrismGraph.Adj 2 5)
      (Walk.cons (by decide : triPrismGraph.Adj 5 3)
        (Walk.cons (by decide : triPrismGraph.Adj 3 0) Walk.nil)))

private lemma triS02Walk_isCycle : triS02Walk.IsCycle := by
  dsimp only [triS02Walk]
  exact (Walk.cons_isCycle_iff _ _).mpr ⟨Walk.IsPath.mk' (by decide), by decide⟩

/-- Triangle `0-1-2-0` in `triPrismGraph`. -/
def triT1 : triPrismGraph.cycleSpace :=
  (SimpleCycle.ofWalk triT1Walk triT1Walk_isCycle).toCycleSpace

/-- Triangle `3-4-5-3` in `triPrismGraph`. -/
def triT2 : triPrismGraph.cycleSpace :=
  (SimpleCycle.ofWalk triT2Walk triT2Walk_isCycle).toCycleSpace

/-- Square `0-1-4-3-0` in `triPrismGraph`. -/
def triS01 : triPrismGraph.cycleSpace :=
  (SimpleCycle.ofWalk triS01Walk triS01Walk_isCycle).toCycleSpace

/-- Square `1-2-5-4-1` in `triPrismGraph`. -/
def triS12 : triPrismGraph.cycleSpace :=
  (SimpleCycle.ofWalk triS12Walk triS12Walk_isCycle).toCycleSpace

/-- Square `0-2-5-3-0` in `triPrismGraph`. -/
def triS02 : triPrismGraph.cycleSpace :=
  (SimpleCycle.ofWalk triS02Walk triS02Walk_isCycle).toCycleSpace

private lemma cycleEdges_triT1 :
    cycleEdges triT1 = ({s(0, 1), s(1, 2), s(2, 0)} : Finset (Sym2 (Fin 6))) := by
  rw [triT1, cycleEdges_simpleCycle]
  ext e
  simp only [SimpleCycle.mem_edges_ofWalk_iff, triT1Walk, Walk.edges_cons, Walk.edges_nil,
    List.mem_cons, List.not_mem_nil, or_false, Finset.mem_insert, Finset.mem_singleton]

private lemma cycleEdges_triT2 :
    cycleEdges triT2 = ({s(3, 4), s(4, 5), s(5, 3)} : Finset (Sym2 (Fin 6))) := by
  rw [triT2, cycleEdges_simpleCycle]
  ext e
  simp only [SimpleCycle.mem_edges_ofWalk_iff, triT2Walk, Walk.edges_cons, Walk.edges_nil,
    List.mem_cons, List.not_mem_nil, or_false, Finset.mem_insert, Finset.mem_singleton]

private lemma cycleEdges_triS01 :
    cycleEdges triS01 =
      ({s(0, 1), s(1, 4), s(4, 3), s(3, 0)} : Finset (Sym2 (Fin 6))) := by
  rw [triS01, cycleEdges_simpleCycle]
  ext e
  simp only [SimpleCycle.mem_edges_ofWalk_iff, triS01Walk, Walk.edges_cons, Walk.edges_nil,
    List.mem_cons, List.not_mem_nil, or_false, Finset.mem_insert, Finset.mem_singleton]

private lemma cycleEdges_triS12 :
    cycleEdges triS12 =
      ({s(1, 2), s(2, 5), s(5, 4), s(4, 1)} : Finset (Sym2 (Fin 6))) := by
  rw [triS12, cycleEdges_simpleCycle]
  ext e
  simp only [SimpleCycle.mem_edges_ofWalk_iff, triS12Walk, Walk.edges_cons, Walk.edges_nil,
    List.mem_cons, List.not_mem_nil, or_false, Finset.mem_insert, Finset.mem_singleton]

private lemma cycleEdges_triS02 :
    cycleEdges triS02 =
      ({s(0, 2), s(2, 5), s(5, 3), s(3, 0)} : Finset (Sym2 (Fin 6))) := by
  rw [triS02, cycleEdges_simpleCycle]
  ext e
  simp only [SimpleCycle.mem_edges_ofWalk_iff, triS02Walk, Walk.edges_cons, Walk.edges_nil,
    List.mem_cons, List.not_mem_nil, or_false, Finset.mem_insert, Finset.mem_singleton]

lemma cycleLength_triT1 : cycleLength triT1 = 3 := by
  rw [cycleLength_def, cycleEdges_triT1]; decide

lemma cycleLength_triT2 : cycleLength triT2 = 3 := by
  rw [cycleLength_def, cycleEdges_triT2]; decide

lemma cycleLength_triS01 : cycleLength triS01 = 4 := by
  rw [cycleLength_def, cycleEdges_triS01]; decide

lemma cycleLength_triS12 : cycleLength triS12 = 4 := by
  rw [cycleLength_def, cycleEdges_triS12]; decide

lemma cycleLength_triS02 : cycleLength triS02 = 4 := by
  rw [cycleLength_def, cycleEdges_triS02]; decide

lemma triPrism_pairwise_ne :
    triT1 ≠ triT2 ∧ triT1 ≠ triS01 ∧ triT1 ≠ triS12 ∧ triT1 ≠ triS02 ∧
      triT2 ≠ triS01 ∧ triT2 ≠ triS12 ∧ triT2 ≠ triS02 ∧
      triS01 ≠ triS12 ∧ triS01 ≠ triS02 ∧ triS12 ≠ triS02 := by
  simp only [ne_eq, ← cycleEdges_eq_iff, cycleEdges_triT1, cycleEdges_triT2,
    cycleEdges_triS01, cycleEdges_triS12, cycleEdges_triS02]
  decide

/-- The five short faces of `triPrismGraph` sum to `0` (`triS02 = triT1 + triT2 + triS01 + triS12`).
-/
theorem triS02_eq_sum : triS02 = triT1 + triT2 + triS01 + triS12 := by
  rw [← cycleEdges_eq_iff, cycleEdges_add, cycleEdges_add, cycleEdges_add,
    cycleEdges_triT1, cycleEdges_triT2, cycleEdges_triS01, cycleEdges_triS12, cycleEdges_triS02]
  decide

/-- Reference MCB `{triT1, triT2, triS01, triS12}` of `triPrismGraph`. -/
def triM₀ : Finset triPrismGraph.cycleSpace := {triT1, triT2, triS01, triS12}

/-- Adjacent MCB `{triT1, triT2, triS02, triS12}` obtained by exchanging `triS01` for `triS02`. -/
def triM₁ : Finset triPrismGraph.cycleSpace := {triT1, triT2, triS02, triS12}

private lemma isCycleBasis_triM₀ : IsCycleBasis triPrismGraph triM₀ := by
  have hne := triPrism_pairwise_ne
  let f : Fin 4 → triPrismGraph.cycleSpace := ![triT1, triT2, triS01, triS12]
  let e : Fin 4 → triPrismGraph.edgeFinset :=
    ![⟨s(0, 2), by decide⟩, ⟨s(3, 5), by decide⟩, ⟨s(0, 3), by decide⟩, ⟨s(2, 5), by decide⟩]
  have hf1 : ∀ i, (f i).1 (e i) = 1 := by
    intro i; fin_cases i
    · dsimp [f, e]; rw [cycleSpace_edge_val_eq_one_sw, cycleEdges_triT1]; decide
    · dsimp [f, e]; rw [cycleSpace_edge_val_eq_one_sw, cycleEdges_triT2]; decide
    · dsimp [f, e]; rw [cycleSpace_edge_val_eq_one_sw, cycleEdges_triS01]; decide
    · dsimp [f, e]; rw [cycleSpace_edge_val_eq_one_sw, cycleEdges_triS12]; decide
  have hf0 : ∀ i j, i ≠ j → (f j).1 (e i) = 0 := by
    intro i j hij; fin_cases i <;> fin_cases j
    · exact absurd rfl hij
    · dsimp [f, e]; rw [cycleSpace_edge_val_eq_zero_sw, cycleEdges_triT2]; decide
    · dsimp [f, e]; rw [cycleSpace_edge_val_eq_zero_sw, cycleEdges_triS01]; decide
    · dsimp [f, e]; rw [cycleSpace_edge_val_eq_zero_sw, cycleEdges_triS12]; decide
    · dsimp [f, e]; rw [cycleSpace_edge_val_eq_zero_sw, cycleEdges_triT1]; decide
    · exact absurd rfl hij
    · dsimp [f, e]; rw [cycleSpace_edge_val_eq_zero_sw, cycleEdges_triS01]; decide
    · dsimp [f, e]; rw [cycleSpace_edge_val_eq_zero_sw, cycleEdges_triS12]; decide
    · dsimp [f, e]; rw [cycleSpace_edge_val_eq_zero_sw, cycleEdges_triT1]; decide
    · dsimp [f, e]; rw [cycleSpace_edge_val_eq_zero_sw, cycleEdges_triT2]; decide
    · exact absurd rfl hij
    · dsimp [f, e]; rw [cycleSpace_edge_val_eq_zero_sw, cycleEdges_triS12]; decide
    · dsimp [f, e]; rw [cycleSpace_edge_val_eq_zero_sw, cycleEdges_triT1]; decide
    · dsimp [f, e]; rw [cycleSpace_edge_val_eq_zero_sw, cycleEdges_triT2]; decide
    · dsimp [f, e]; rw [cycleSpace_edge_val_eq_zero_sw, cycleEdges_triS01]; decide
    · exact absurd rfl hij
  have hInd_fin := cycleSpace_linearIndependent_of_unique_edge_sw f e hf1 hf0
  let g : triM₀ → Fin 4 := fun x ↦
    if x.1 = triT1 then 0 else if x.1 = triT2 then 1 else if x.1 = triS01 then 2 else 3
  have hcomp : (Subtype.val : triM₀ → triPrismGraph.cycleSpace) = f ∘ g := by
    ext x i; rcases x with ⟨x, hx⟩
    simp only [triM₀, Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl | rfl <;>
      simp [g, f, hne.1.symm, hne.2.1.symm, hne.2.2.1.symm, hne.2.2.2.2.1.symm,
        hne.2.2.2.2.2.1.symm, hne.2.2.2.2.2.2.2.1.symm]
  have hg : Function.Injective g := by
    intro ⟨x, hx⟩ ⟨y, hy⟩ hxy
    simp only [triM₀, Finset.mem_insert, Finset.mem_singleton] at hx hy
    rcases hx with rfl | rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl | rfl <;>
      simp [g, hne.1.symm, hne.2.1.symm, hne.2.2.1.symm, hne.2.2.2.2.1.symm,
        hne.2.2.2.2.2.1.symm, hne.2.2.2.2.2.2.2.1.symm] at hxy ⊢
  have hcard : triM₀.card = 4 := by
    rw [triM₀, Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
      Finset.card_pair hne.2.2.2.2.2.2.2.1]
    · simp [hne.2.2.2.2.1, hne.2.2.2.2.2.1]
    · simp [hne.1, hne.2.1, hne.2.2.1]
  exact isCycleBasis_of_linearIndependent_card_sw (hcomp ▸ hInd_fin.comp g hg)
    (by rw [hcard, triPrismGraph_cyclomaticNumber])

private lemma expand_triM₀_triS02 : expand triM₀ triS02 = triM₀ := by
  have hne := triPrism_pairwise_ne
  refine expand_eq_of_subset_sum_eq isCycleBasis_triM₀ Finset.Subset.rfl ?_
  rw [triM₀, Finset.sum_insert (by simp [hne.1, hne.2.1, hne.2.2.1]),
    Finset.sum_insert (by simp [hne.2.2.2.2.1, hne.2.2.2.2.2.1]),
    Finset.sum_pair hne.2.2.2.2.2.2.2.1, triS02_eq_sum]
  abel

private lemma triPrism_cycle_cases (c : triPrismGraph.cycleSpace) :
    c = 0 ∨ (c = triT1 ∨ c = triT2) ∨ (c = triS01 ∨ c = triS12 ∨ c = triS02) ∨
      5 ≤ cycleLength c := by
  have hne := triPrism_pairwise_ne
  have hsub := expand_subset isCycleBasis_triM₀ c
  have hsum := sum_expand isCycleBasis_triM₀ c
  let E := expand triM₀ c
  have hEeq : E = triM₀.filter (· ∈ E) := by
    ext x; simp only [Finset.mem_filter]; exact ⟨fun hx ↦ ⟨hsub hx, hx⟩, fun h ↦ h.2⟩
  have hsum4 : c = (if triT1 ∈ E then triT1 else 0) + (if triT2 ∈ E then triT2 else 0) +
      (if triS01 ∈ E then triS01 else 0) + (if triS12 ∈ E then triS12 else 0) := by
    rw [← hsum]; change ∑ x ∈ E, x = _
    conv_lhs =>
      rw [hEeq, Finset.sum_filter, triM₀,
        Finset.sum_insert (by simp [hne.1, hne.2.1, hne.2.2.1]),
        Finset.sum_insert (by simp [hne.2.2.2.2.1, hne.2.2.2.2.2.1]),
        Finset.sum_pair hne.2.2.2.2.2.2.2.1]
    abel
  by_cases h1 : triT1 ∈ E <;> by_cases h2 : triT2 ∈ E <;>
    by_cases h3 : triS01 ∈ E <;> by_cases h4 : triS12 ∈ E <;>
    simp only [h1, h2, h3, h4, ↓reduceIte, zero_add, add_zero] at hsum4
  · exact Or.inr (Or.inr (Or.inl (Or.inr (Or.inr (hsum4.trans triS02_eq_sum.symm)))))
  · refine Or.inr (Or.inr (Or.inr ?_))
    rw [hsum4, cycleLength_def, cycleEdges_add, cycleEdges_add, cycleEdges_triT1,
      cycleEdges_triT2, cycleEdges_triS01]
    decide
  · refine Or.inr (Or.inr (Or.inr ?_))
    rw [hsum4, cycleLength_def, cycleEdges_add, cycleEdges_add, cycleEdges_triT1,
      cycleEdges_triT2, cycleEdges_triS12]
    decide
  · refine Or.inr (Or.inr (Or.inr ?_))
    rw [hsum4, cycleLength_def, cycleEdges_add, cycleEdges_triT1, cycleEdges_triT2]
    decide
  · refine Or.inr (Or.inr (Or.inr ?_))
    rw [hsum4, cycleLength_def, cycleEdges_add, cycleEdges_add, cycleEdges_triT1,
      cycleEdges_triS01, cycleEdges_triS12]
    decide
  · refine Or.inr (Or.inr (Or.inr ?_))
    rw [hsum4, cycleLength_def, cycleEdges_add, cycleEdges_triT1, cycleEdges_triS01]
    decide
  · refine Or.inr (Or.inr (Or.inr ?_))
    rw [hsum4, cycleLength_def, cycleEdges_add, cycleEdges_triT1, cycleEdges_triS12]
    decide
  · exact Or.inr (Or.inl (Or.inl hsum4))
  · refine Or.inr (Or.inr (Or.inr ?_))
    rw [hsum4, cycleLength_def, cycleEdges_add, cycleEdges_add, cycleEdges_triT2,
      cycleEdges_triS01, cycleEdges_triS12]
    decide
  · refine Or.inr (Or.inr (Or.inr ?_))
    rw [hsum4, cycleLength_def, cycleEdges_add, cycleEdges_triT2, cycleEdges_triS01]
    decide
  · refine Or.inr (Or.inr (Or.inr ?_))
    rw [hsum4, cycleLength_def, cycleEdges_add, cycleEdges_triT2, cycleEdges_triS12]
    decide
  · exact Or.inr (Or.inl (Or.inr hsum4))
  · refine Or.inr (Or.inr (Or.inr ?_))
    rw [hsum4, cycleLength_def, cycleEdges_add, cycleEdges_triS01, cycleEdges_triS12]
    decide
  · exact Or.inr (Or.inr (Or.inl (Or.inl hsum4)))
  · exact Or.inr (Or.inr (Or.inl (Or.inr (Or.inl hsum4))))
  · exact Or.inl hsum4

private lemma triPrism_le_cost_of_isCycleBasis {B : Finset triPrismGraph.cycleSpace}
    (hB : IsCycleBasis triPrismGraph B) : 14 ≤ cycleSetCost B := by
  let T : Finset triPrismGraph.cycleSpace := {triT1, triT2}
  have hBcard : B.card = 4 := by
    rw [hB.card_eq_cyclomaticNumber, triPrismGraph_cyclomaticNumber]
  have hBT_card : (B ∩ T).card ≤ 2 :=
    (Finset.card_le_card Finset.inter_subset_right).trans
      (Finset.card_pair triPrism_pairwise_ne.1).le
  have hsplit : (B ∩ T).card + (B \ T).card = 4 := by
    rw [Finset.card_inter_add_card_sdiff, hBcard]
  have h_sdiff : ∀ b ∈ B \ T, 4 ≤ cycleLength b := by
    intro b hb
    have hbB : b ∈ B := (Finset.mem_sdiff.mp hb).1
    have hbnT : b ∉ T := (Finset.mem_sdiff.mp hb).2
    have hbnz : b ≠ 0 := hB.1.ne_zero ⟨b, hbB⟩
    rcases triPrism_cycle_cases b with rfl | (rfl | rfl) | (rfl | rfl | rfl) | h5
    · exact absurd rfl hbnz
    · exact absurd (Finset.mem_insert_self _ _) hbnT
    · exact absurd (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)) hbnT
    · rw [cycleLength_triS01]
    · rw [cycleLength_triS12]
    · rw [cycleLength_triS02]
    · omega
  have h_inter : ∀ b ∈ B ∩ T, 3 ≤ cycleLength b := fun b hb ↦ by
    rcases Finset.mem_insert.mp (Finset.mem_inter.mp hb).2 with rfl | hb2
    · rw [cycleLength_triT1]
    · rw [Finset.mem_singleton.mp hb2, cycleLength_triT2]
  have hsum_split : cycleSetCost B =
      (∑ b ∈ B ∩ T, cycleLength b) + ∑ b ∈ B \ T, cycleLength b := by
    rw [cycleSetCost_def, add_comm, ← Finset.sdiff_inter_self_left B T,
      Finset.sum_sdiff Finset.inter_subset_left]
  have h1 : 3 * (B ∩ T).card ≤ ∑ b ∈ B ∩ T, cycleLength b := by
    simpa [Finset.sum_const, smul_eq_mul, mul_comm] using Finset.sum_le_sum h_inter
  have h2 : 4 * (B \ T).card ≤ ∑ b ∈ B \ T, cycleLength b := by
    simpa [Finset.sum_const, smul_eq_mul, mul_comm] using Finset.sum_le_sum h_sdiff
  omega

/-- `triM₀ = {triT1, triT2, triS01, triS12}` is an MCB of `triPrismGraph` with cost `14`. -/
theorem isMCB_triM₀ : IsMCB triPrismGraph triM₀ := by
  refine ⟨isCycleBasis_triM₀, fun B hB ↦ ?_⟩
  have hne := triPrism_pairwise_ne
  have hcost : cycleSetCost triM₀ = 14 := by
    rw [cycleSetCost_def, triM₀,
      Finset.sum_insert (by simp [hne.1, hne.2.1, hne.2.2.1]),
      Finset.sum_insert (by simp [hne.2.2.2.2.1, hne.2.2.2.2.2.1]),
      Finset.sum_pair hne.2.2.2.2.2.2.2.1,
      cycleLength_triT1, cycleLength_triT2, cycleLength_triS01, cycleLength_triS12]
    norm_num
  exact hcost ▸ triPrism_le_cost_of_isCycleBasis hB

/-- `triM₁ = {triT1, triT2, triS02, triS12}` is an MCB of `triPrismGraph` obtained by swapping
`triS01` for `triS02` in `triM₀`. -/
theorem isMCB_triM₁ : IsMCB triPrismGraph triM₁ := by
  have hne := triPrism_pairwise_ne
  have hS01_exp : triS01 ∈ expand triM₀ triS02 := by
    rw [expand_triM₀_triS02, triM₀]; simp
  have hM1_eq : insert triS02 (triM₀.erase triS01) = triM₁ := by
    ext x
    simp only [triM₀, triM₁, Finset.mem_insert, Finset.mem_erase, Finset.mem_singleton, ne_eq]
    constructor
    · rintro (rfl | ⟨hne1, rfl | rfl | rfl | rfl⟩)
      · exact Or.inr (Or.inr (Or.inl rfl))
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
      · exact absurd rfl hne1
      · exact Or.inr (Or.inr (Or.inr rfl))
    · rintro (rfl | rfl | rfl | rfl)
      · exact Or.inr ⟨hne.2.1, Or.inl rfl⟩
      · exact Or.inr ⟨hne.2.2.2.2.1, Or.inr (Or.inl rfl)⟩
      · exact Or.inl rfl
      · exact Or.inr ⟨hne.2.2.2.2.2.2.2.1.symm, Or.inr (Or.inr (Or.inr rfl))⟩
  rw [← hM1_eq]
  exact (relevant_mcb_test isMCB_triM₀ triS02).2.2 triS01 hS01_exp
    (cycleLength_triS01.trans cycleLength_triS02.symm)

/-- The relevant cycles of `triPrismGraph` are `{triT1, triT2, triS01, triS12, triS02}`
(`card = 5`). -/
theorem triPrism_relevantCycles :
    RelevantCycles triPrismGraph = {triT1, triT2, triS01, triS12, triS02} ∧
      (RelevantCycles triPrismGraph).card = 5 := by
  have hne := triPrism_pairwise_ne
  have heq : RelevantCycles triPrismGraph = {triT1, triT2, triS01, triS12, triS02} := by
    ext c
    simp only [Finset.mem_insert, Finset.mem_singleton]
    constructor
    · intro hc
      obtain ⟨b, hbexp, hblen⟩ :=
        (mem_relevantCycles_iff_exists_expand_eq_length isMCB_triM₀ c).mp hc
      have hbM : b ∈ triM₀ := expand_subset isCycleBasis_triM₀ c hbexp
      have hcle : cycleLength c ≤ 4 := by
        rw [← hblen]
        simp only [triM₀, Finset.mem_insert, Finset.mem_singleton] at hbM
        rcases hbM with rfl | rfl | rfl | rfl
        · rw [cycleLength_triT1]; decide
        · rw [cycleLength_triT2]; decide
        · rw [cycleLength_triS01]
        · rw [cycleLength_triS12]
      rcases triPrism_cycle_cases c with rfl | (rfl | rfl) | (rfl | rfl | rfl) | h5
      · exact absurd rfl (RelevantCycles.ne_zero hc)
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr (Or.inl rfl))
      · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
      · exact Or.inr (Or.inr (Or.inr (Or.inr rfl)))
      · omega
    · rintro (rfl | rfl | rfl | rfl | rfl)
      · exact mem_relevantCycles_iff.mpr ⟨triM₀, isMCB_triM₀, by simp [triM₀]⟩
      · exact mem_relevantCycles_iff.mpr ⟨triM₀, isMCB_triM₀, by simp [triM₀]⟩
      · exact mem_relevantCycles_iff.mpr ⟨triM₀, isMCB_triM₀, by simp [triM₀]⟩
      · exact mem_relevantCycles_iff.mpr ⟨triM₀, isMCB_triM₀, by simp [triM₀]⟩
      · exact mem_relevantCycles_iff.mpr ⟨triM₁, isMCB_triM₁, by simp [triM₁]⟩
  have hcard : ({triT1, triT2, triS01, triS12, triS02} :
      Finset triPrismGraph.cycleSpace).card = 5 := by
    rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
      Finset.card_insert_of_notMem, Finset.card_pair hne.2.2.2.2.2.2.2.2.2]
    · simp [hne.2.2.2.2.2.2.2.1, hne.2.2.2.2.2.2.2.2.1]
    · simp [hne.2.2.2.2.1, hne.2.2.2.2.2.1, hne.2.2.2.2.2.2.1]
    · simp [hne.1, hne.2.1, hne.2.2.1, hne.2.2.2.1]
  exact ⟨heq, heq ▸ hcard⟩

private lemma sliClass_eq_singleton_triPrism {c : triPrismGraph.cycleSpace}
    (hc : c ∈ RelevantCycles triPrismGraph) :
    sliClass triPrismGraph c = {c} ∧ (sliClass triPrismGraph c).card = 1 := by
  have heq : sliClass triPrismGraph c = {c} := by
    ext c'
    rw [mem_sliClass_iff, Finset.mem_singleton]
    refine ⟨fun ⟨hc'rel, hsli⟩ ↦ ?_, fun h ↦ by
      subst h; exact ⟨hc, shortLoopInterchangeable_refl hc⟩⟩
    rw [shortLoopInterchangeable_def] at hsli
    rcases hsli with ⟨_, _, _, Y, hYlt, hsum⟩
    have z2 : ∀ x : triPrismGraph.cycleSpace, x + x = 0 := fun x ↦ by
      have h := add_smul (1 : ZMod 2) 1 x
      rw [show (1 : ZMod 2) + 1 = 0 by decide, zero_smul, one_smul] at h
      exact h.symm
    have hc'_eq : c' = c + ∑ y ∈ Y, y := by rw [hsum, add_assoc, z2, add_zero]
    have hcrel := hc
    rw [triPrism_relevantCycles.1] at hcrel
    simp only [Finset.mem_insert, Finset.mem_singleton] at hcrel
    have hc'len : cycleLength c' ≤ 4 := by
      rw [triPrism_relevantCycles.1] at hc'rel
      simp only [Finset.mem_insert, Finset.mem_singleton] at hc'rel
      rcases hc'rel with rfl | rfl | rfl | rfl | rfl <;>
        simp [cycleLength_triT1, cycleLength_triT2, cycleLength_triS01,
          cycleLength_triS12, cycleLength_triS02]
    by_cases hc3 : c = triT1 ∨ c = triT2
    · have hY0 : ∀ y ∈ Y, y = 0 := fun y hy ↦ by
        have hylt := hYlt y hy
        have hc_len : cycleLength c = 3 := by
          rcases hc3 with rfl | rfl <;> [exact cycleLength_triT1; exact cycleLength_triT2]
        rcases triPrism_cycle_cases y with rfl | (rfl | rfl) | (rfl | rfl | rfl) | h5
        · rfl
        · rw [cycleLength_triT1] at hylt; omega
        · rw [cycleLength_triT2] at hylt; omega
        · rw [cycleLength_triS01] at hylt; omega
        · rw [cycleLength_triS12] at hylt; omega
        · rw [cycleLength_triS02] at hylt; omega
        · omega
      rw [Finset.sum_eq_zero hY0, add_zero] at hc'_eq
      exact hc'_eq
    · have hY_sub : Y ⊆ {0, triT1, triT2} := fun y hy ↦ by
        have hylt := hYlt y hy
        have hcle : cycleLength c = 4 := by
          rcases hcrel with rfl | rfl | rfl | rfl | rfl
          · exact absurd (Or.inl rfl) hc3
          · exact absurd (Or.inr rfl) hc3
          · exact cycleLength_triS01
          · exact cycleLength_triS12
          · exact cycleLength_triS02
        rcases triPrism_cycle_cases y with rfl | (rfl | rfl) | (rfl | rfl | rfl) | h5
        · exact Finset.mem_insert_self _ _
        · exact Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
        · exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
        · rw [cycleLength_triS01] at hylt; omega
        · rw [cycleLength_triS12] at hylt; omega
        · rw [cycleLength_triS02] at hylt; omega
        · omega
      have hsum_cases : (∑ y ∈ Y, y) = 0 ∨ (∑ y ∈ Y, y) = triT1 ∨
          (∑ y ∈ Y, y) = triT2 ∨ (∑ y ∈ Y, y) = triT1 + triT2 := by
        have hYf : Y = ({0, triT1, triT2} : Finset _).filter (· ∈ Y) := by
          ext y; simp only [Finset.mem_filter]; exact ⟨fun hy ↦ ⟨hY_sub hy, hy⟩, fun h ↦ h.2⟩
        have h0_not : (0 : triPrismGraph.cycleSpace) ∉ ({triT1, triT2} : Finset _) := by
          intro h; rcases Finset.mem_insert.mp h with h0 | h0
          · exact absurd (congrArg cycleLength h0)
              (by rw [cycleLength_zero, cycleLength_triT1]; omega)
          · exact absurd (congrArg cycleLength (Finset.mem_singleton.mp h0))
              (by rw [cycleLength_zero, cycleLength_triT2]; omega)
        have hsum_eq : (∑ y ∈ Y, y) =
            (if triT1 ∈ Y then triT1 else 0) + (if triT2 ∈ Y then triT2 else 0) := by
          conv_lhs =>
            rw [hYf, Finset.sum_filter, Finset.sum_insert h0_not,
              Finset.sum_pair triPrism_pairwise_ne.1]
          simp only [ite_self, zero_add]
        by_cases h1 : triT1 ∈ Y <;> by_cases h2 : triT2 ∈ Y <;>
          simp only [h1, h2, ↓reduceIte, add_zero, zero_add] at hsum_eq
        · exact Or.inr (Or.inr (Or.inr hsum_eq))
        · exact Or.inr (Or.inl hsum_eq)
        · exact Or.inr (Or.inr (Or.inl hsum_eq))
        · exact Or.inl hsum_eq
      rcases hsum_cases with h0 | hT1 | hT2 | hT12
      · rw [h0, add_zero] at hc'_eq; exact hc'_eq
      · exfalso
        rcases hcrel with rfl | rfl | rfl | rfl | rfl
        · exact absurd (Or.inl rfl) hc3
        · exact absurd (Or.inr rfl) hc3
        · have : cycleLength c' = 5 := by
            rw [hc'_eq, hT1, cycleLength_def, cycleEdges_add, cycleEdges_triS01, cycleEdges_triT1]
            decide
          omega
        · have : cycleLength c' = 5 := by
            rw [hc'_eq, hT1, cycleLength_def, cycleEdges_add, cycleEdges_triS12, cycleEdges_triT1]
            decide
          omega
        · have : cycleLength c' = 5 := by
            rw [hc'_eq, hT1, cycleLength_def, cycleEdges_add, cycleEdges_triS02, cycleEdges_triT1]
            decide
          omega
      · exfalso
        rcases hcrel with rfl | rfl | rfl | rfl | rfl
        · exact absurd (Or.inl rfl) hc3
        · exact absurd (Or.inr rfl) hc3
        · have : cycleLength c' = 5 := by
            rw [hc'_eq, hT2, cycleLength_def, cycleEdges_add, cycleEdges_triS01, cycleEdges_triT2]
            decide
          omega
        · have : cycleLength c' = 5 := by
            rw [hc'_eq, hT2, cycleLength_def, cycleEdges_add, cycleEdges_triS12, cycleEdges_triT2]
            decide
          omega
        · have : cycleLength c' = 5 := by
            rw [hc'_eq, hT2, cycleLength_def, cycleEdges_add, cycleEdges_triS02, cycleEdges_triT2]
            decide
          omega
      · exfalso
        rcases hcrel with rfl | rfl | rfl | rfl | rfl
        · exact absurd (Or.inl rfl) hc3
        · exact absurd (Or.inr rfl) hc3
        · have : cycleLength c' = 6 := by
            rw [hc'_eq, hT12, cycleLength_def, cycleEdges_add, cycleEdges_add,
              cycleEdges_triS01, cycleEdges_triT1, cycleEdges_triT2]
            decide
          omega
        · have : cycleLength c' = 6 := by
            rw [hc'_eq, hT12, cycleLength_def, cycleEdges_add, cycleEdges_add,
              cycleEdges_triS12, cycleEdges_triT1, cycleEdges_triT2]
            decide
          omega
        · have : cycleLength c' = 6 := by
            rw [hc'_eq, hT12, cycleLength_def, cycleEdges_add, cycleEdges_add,
              cycleEdges_triS02, cycleEdges_triT1, cycleEdges_triT2]
            decide
          omega
  exact ⟨heq, by rw [heq, Finset.card_singleton]⟩

/-- The five relevant cycles of `triPrismGraph` form a transversal of singleton `sli` classes. -/
theorem triPrism_isSliTransversal :
    IsSliTransversal triPrismGraph {triT1, triT2, triS01, triS12, triS02} := by
  have hrel : ({triT1, triT2, triS01, triS12, triS02} : Finset triPrismGraph.cycleSpace) =
      relevantCyclesFinset triPrismGraph := by
    rw [relevantCyclesFinset_eq_relevantCycles, triPrism_relevantCycles.1]
  rw [isSliTransversal_def]
  refine ⟨hrel.le, fun C hC ↦ ?_⟩
  have hCmem : C ∈ ({triT1, triT2, triS01, triS12, triS02} : Finset triPrismGraph.cycleSpace) :=
    triPrism_relevantCycles.1 ▸ hC
  refine ⟨C, ⟨hCmem, (sliClass_eq_singleton_triPrism hC).1 ▸ Finset.mem_singleton_self C⟩, ?_⟩
  rintro r ⟨_, hrS⟩
  rw [(sliClass_eq_singleton_triPrism hC).1, Finset.mem_singleton] at hrS
  exact hrS

/-- **Counterexample to unguarded denominators in `eq:2854` (`L2854`) and `eq:rand_trans_prob`
(`L2929`)**: on `triPrismGraph`, swapping `triS01` for `triS02` between the MCBs `triM₀` and
`triM₁` involves the 5-face polyhedron `P = {triT1, triT2, triS01, triS12, triS02}` whose
equal-length faces `polyhedronEqFaces triM₀ triS02 = {triS01, triS12, triS02}` have cardinality `3`.
Consequently both `basicMCBChain` and `efficientMCBChain` assign transition probability `1 / 3`,
whereas the literal `1 / |P|` and `(1 / |S(C)|) / ∑_{D ∈ P} 1 / |S(D)|` formulas evaluate to
`1 / 5 ≠ 1 / 3` and sum to `3 / 5 ≠ 1` over valid equal-length swaps. -/
theorem erratum_rand_trans_prob_triPrism :
    let hR := triPrism_isSliTransversal
    let M₀ : MCBState triPrismGraph := ⟨triM₀, isMCB_triM₀⟩
    let M₁ : MCBState triPrismGraph := ⟨triM₁, isMCB_triM₁⟩
    let R₀ : RepMCBState hR :=
      ⟨triM₀, fun x hx ↦ by
        simp only [triM₀, Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl | rfl | rfl <;> simp,
        isMCB_triM₀⟩
    let R₁ : RepMCBState hR :=
      ⟨triM₁, fun x hx ↦ by
        simp only [triM₁, Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl | rfl | rfl <;> simp,
        isMCB_triM₁⟩
    let P := polyhedronOfCycle triM₀ triS02
    let PEq := polyhedronEqFaces triM₀ triS02
    P.card = 5 ∧ PEq.card = 3 ∧
      basicMCBChain triPrismGraph M₀ M₁ = 1 / 3 ∧
      (1 / ((relevantCyclesFinset triPrismGraph \ triM₀).card : ℝ)) * (1 / (P.card : ℝ)) = 1 / 5 ∧
      (∑ _C ∈ PEq, (1 / ((relevantCyclesFinset triPrismGraph \ triM₀).card : ℝ)) *
        (1 / (P.card : ℝ))) = 3 / 5 ∧
      efficientMCBChain hR R₀ R₁ = 1 / 3 ∧
      (1 / (({triT1, triT2, triS01, triS12, triS02} :
          Finset triPrismGraph.cycleSpace).card - triPrismGraph.cyclomaticNumber : ℕ) : ℝ) *
        ((1 / ((sliClass triPrismGraph triS01).card : ℝ)) /
          (∑ D ∈ P, (1 / ((sliClass triPrismGraph D).card : ℝ)))) = 1 / 5 ∧
      (∑ C ∈ PEq,
        (1 / (({triT1, triT2, triS01, triS12, triS02} :
            Finset triPrismGraph.cycleSpace).card - triPrismGraph.cyclomaticNumber : ℕ) : ℝ) *
          ((1 / ((sliClass triPrismGraph C).card : ℝ)) /
            (∑ D ∈ P, (1 / ((sliClass triPrismGraph D).card : ℝ))))) = 3 / 5 := by
  intro hR M₀ M₁ R₀ R₁ P PEq
  have hne := triPrism_pairwise_ne
  have hP_eq : P = {triT1, triT2, triS01, triS12, triS02} := by
    change polyhedronOfCycle triM₀ triS02 = _
    rw [polyhedronOfCycle_def, expand_triM₀_triS02, triM₀]
    ext x
    simp only [Finset.mem_insert, Finset.mem_singleton]
    tauto
  have hP_card : P.card = 5 := by
    rw [hP_eq, ← triPrism_relevantCycles.1, triPrism_relevantCycles.2]
  have hPEq_eq : PEq = {triS01, triS12, triS02} := by
    change polyhedronEqFaces triM₀ triS02 = _
    ext x
    simp only [mem_polyhedronEqFaces_iff]
    change x ∈ P ∧ cycleLength x = cycleLength triS02 ↔ _
    rw [hP_eq]
    simp only [Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨rfl | rfl | rfl | rfl | rfl, hlen⟩
      · rw [cycleLength_triT1, cycleLength_triS02] at hlen; omega
      · rw [cycleLength_triT2, cycleLength_triS02] at hlen; omega
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr rfl)
    · rintro (rfl | rfl | rfl)
      · exact ⟨Or.inr (Or.inr (Or.inl rfl)), cycleLength_triS01.trans cycleLength_triS02.symm⟩
      · exact ⟨Or.inr (Or.inr (Or.inr (Or.inl rfl))),
          cycleLength_triS12.trans cycleLength_triS02.symm⟩
      · exact ⟨Or.inr (Or.inr (Or.inr (Or.inr rfl))), rfl⟩
  have hPEq_card : PEq.card = 3 := by
    rw [hPEq_eq, Finset.card_insert_of_notMem
        (by simp [hne.2.2.2.2.2.2.2.1, hne.2.2.2.2.2.2.2.2.1]),
      Finset.card_pair hne.2.2.2.2.2.2.2.2.2]
  have hsdiff_eq : relevantCyclesFinset triPrismGraph \ triM₀ = {triS02} := by
    rw [relevantCyclesFinset_eq_relevantCycles, triPrism_relevantCycles.1]
    ext x
    simp only [Finset.mem_sdiff, triM₀, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨rfl | rfl | rfl | rfl | rfl, hnot⟩
      · exact absurd (Or.inl rfl) hnot
      · exact absurd (Or.inr (Or.inl rfl)) hnot
      · exact absurd (Or.inr (Or.inr (Or.inl rfl))) hnot
      · exact absurd (Or.inr (Or.inr (Or.inr rfl))) hnot
      · rfl
    · rintro rfl
      exact ⟨Or.inr (Or.inr (Or.inr (Or.inr rfl))),
        fun h ↦ by rcases h with h | h | h | h <;>
          [exact hne.2.2.2.1 h.symm; exact hne.2.2.2.2.2.2.1 h.symm;
           exact hne.2.2.2.2.2.2.2.2.1 h.symm; exact hne.2.2.2.2.2.2.2.2.2 h.symm]⟩
  have hsdiff_card : (relevantCyclesFinset triPrismGraph \ triM₀).card = 1 := by
    rw [hsdiff_eq, Finset.card_singleton]
  have hS02_rel_sdiff : triS02 ∈ relevantCyclesFinset triPrismGraph \ M₀.1 := by
    rw [show M₀.1 = triM₀ from rfl, hsdiff_eq]; exact Finset.mem_singleton_self _
  have hS01_PEq : triS01 ∈ polyhedronEqFaces M₀.1 triS02 := by
    change triS01 ∈ PEq; rw [hPEq_eq]; exact Finset.mem_insert_self _ _
  have hM1_swap : M₁.1 = insert triS02 (M₀.1.erase triS01) := by
    change triM₁ = insert triS02 (triM₀.erase triS01)
    ext x
    simp only [triM₀, triM₁, Finset.mem_insert, Finset.mem_erase, Finset.mem_singleton, ne_eq]
    constructor
    · rintro (rfl | rfl | rfl | rfl)
      · exact Or.inr ⟨hne.2.1, Or.inl rfl⟩
      · exact Or.inr ⟨hne.2.2.2.2.1, Or.inr (Or.inl rfl)⟩
      · exact Or.inl rfl
      · exact Or.inr ⟨hne.2.2.2.2.2.2.2.1.symm, Or.inr (Or.inr (Or.inr rfl))⟩
    · rintro (rfl | ⟨hne1, rfl | rfl | rfl | rfl⟩)
      · exact Or.inr (Or.inr (Or.inl rfl))
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
      · exact absurd rfl hne1
      · exact Or.inr (Or.inr (Or.inr rfl))
  have hbasic : basicMCBChain triPrismGraph M₀ M₁ = 1 / 3 := by
    rw [basicMCBChain_apply_swap hS02_rel_sdiff hS01_PEq hne.2.2.2.2.2.2.2.2.1 hM1_swap]
    change (1 / ((relevantCyclesFinset triPrismGraph \ triM₀).card : ℝ)) *
      (1 / (PEq.card : ℝ)) = 1 / 3
    rw [hsdiff_card, hPEq_card]; norm_num
  have hRset_card : ({triT1, triT2, triS01, triS12, triS02} :
      Finset triPrismGraph.cycleSpace).card = 5 := by
    rw [← triPrism_relevantCycles.1, triPrism_relevantCycles.2]
  have hsli_card : ∀ D ∈ P, (sliClass triPrismGraph D).card = 1 := fun D hD ↦ by
    have hDrel : D ∈ RelevantCycles triPrismGraph := by
      rw [triPrism_relevantCycles.1]; rwa [← hP_eq]
    exact (sliClass_eq_singleton_triPrism hDrel).2
  have hsum_P : (∑ D ∈ P, (1 / ((sliClass triPrismGraph D).card : ℝ))) = 5 := by
    have hcongr : (∑ D ∈ P, (1 / ((sliClass triPrismGraph D).card : ℝ))) = ∑ _D ∈ P, (1 : ℝ) :=
      Finset.sum_congr rfl fun D hD ↦ by rw [hsli_card D hD]; norm_num
    rw [hcongr, Finset.sum_const, nsmul_eq_mul, hP_card]; norm_num
  have hS01_sli : (sliClass triPrismGraph triS01).card = 1 :=
    hsli_card triS01 (by rw [hP_eq]; simp)
  have hsum_PEq : (∑ D ∈ PEq, (1 / ((sliClass triPrismGraph D).card : ℝ))) = 3 := by
    have hPEq_sub : PEq ⊆ P := fun x hx ↦ (mem_polyhedronEqFaces_iff.mp hx).1
    have hcongr : (∑ D ∈ PEq, (1 / ((sliClass triPrismGraph D).card : ℝ))) =
        ∑ _D ∈ PEq, (1 : ℝ) :=
      Finset.sum_congr rfl fun D hD ↦ by rw [hsli_card D (hPEq_sub hD)]; norm_num
    rw [hcongr, Finset.sum_const, nsmul_eq_mul, hPEq_card]; norm_num
  have hS02_rset_sdiff : triS02 ∈ ({triT1, triT2, triS01, triS12, triS02} :
      Finset triPrismGraph.cycleSpace) \ R₀.1 := by
    rw [relevantCyclesFinset_eq_relevantCycles, triPrism_relevantCycles.1] at hsdiff_eq
    change triS02 ∈ {triT1, triT2, triS01, triS12, triS02} \ triM₀
    rw [hsdiff_eq]; exact Finset.mem_singleton_self _
  have heff : efficientMCBChain hR R₀ R₁ = 1 / 3 := by
    rw [efficientMCBChain_apply_swap hR hS02_rset_sdiff hS01_PEq hne.2.2.2.2.2.2.2.2.1 hM1_swap]
    change (1 / (({triT1, triT2, triS01, triS12, triS02} :
        Finset triPrismGraph.cycleSpace).card - triPrismGraph.cyclomaticNumber : ℕ) : ℝ) *
      ((1 / ((sliClass triPrismGraph triS01).card : ℝ)) /
        (∑ D ∈ PEq, (1 / ((sliClass triPrismGraph D).card : ℝ)))) = 1 / 3
    rw [hRset_card, triPrismGraph_cyclomaticNumber, hS01_sli, hsum_PEq]; norm_num
  have hlit_basic :
      (1 / ((relevantCyclesFinset triPrismGraph \ triM₀).card : ℝ)) * (1 / (P.card : ℝ)) =
        1 / 5 := by
    rw [hsdiff_card, hP_card]; norm_num
  have hlit_basic_sum :
      (∑ _C ∈ PEq, (1 / ((relevantCyclesFinset triPrismGraph \ triM₀).card : ℝ)) *
        (1 / (P.card : ℝ))) = 3 / 5 := by
    rw [Finset.sum_const, nsmul_eq_mul, hPEq_card, hlit_basic]; norm_num
  have hlit_eff :
      (1 / (({triT1, triT2, triS01, triS12, triS02} :
          Finset triPrismGraph.cycleSpace).card - triPrismGraph.cyclomaticNumber : ℕ) : ℝ) *
        ((1 / ((sliClass triPrismGraph triS01).card : ℝ)) /
          (∑ D ∈ P, (1 / ((sliClass triPrismGraph D).card : ℝ)))) = 1 / 5 := by
    rw [hRset_card, triPrismGraph_cyclomaticNumber, hS01_sli, hsum_P]; norm_num
  have hlit_eff_sum :
      (∑ C ∈ PEq,
        (1 / (({triT1, triT2, triS01, triS12, triS02} :
            Finset triPrismGraph.cycleSpace).card - triPrismGraph.cyclomaticNumber : ℕ) : ℝ) *
          ((1 / ((sliClass triPrismGraph C).card : ℝ)) /
            (∑ D ∈ P, (1 / ((sliClass triPrismGraph D).card : ℝ))))) = 3 / 5 := by
    have hPEq_sub : PEq ⊆ P := fun x hx ↦ (mem_polyhedronEqFaces_iff.mp hx).1
    have hcongr :
        (∑ C ∈ PEq,
          (1 / (({triT1, triT2, triS01, triS12, triS02} :
              Finset triPrismGraph.cycleSpace).card - triPrismGraph.cyclomaticNumber : ℕ) : ℝ) *
            ((1 / ((sliClass triPrismGraph C).card : ℝ)) /
              (∑ D ∈ P, (1 / ((sliClass triPrismGraph D).card : ℝ))))) =
          ∑ _C ∈ PEq, (1 / 5 : ℝ) :=
      Finset.sum_congr rfl fun C hC ↦ by
        rw [hRset_card, triPrismGraph_cyclomaticNumber, hsli_card C (hPEq_sub hC), hsum_P]
        norm_num
    rw [hcongr, Finset.sum_const, nsmul_eq_mul, hPEq_card]; norm_num
  exact ⟨hP_card, hPEq_card, hbasic, hlit_basic, hlit_basic_sum, heff, hlit_eff, hlit_eff_sum⟩

end TriPrismGraph

end Papers.arxiv_2511_09732
