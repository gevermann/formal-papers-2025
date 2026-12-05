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

public import PaperLib.Combinatorics.GraphCurvature.SimpleCycle
public import PaperLib.Combinatorics.SimpleGraph.CoTreeBridge
public import PaperLib.Combinatorics.SimpleGraph.CycleSpace
public import PaperLib.Optimization.Combinatorial.SpanningTree
public import Mathlib.Combinatorics.SimpleGraph.Metric

import Mathlib.Algebra.CharP.Two
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.StdBasis
import Mathlib.Tactic.Linarith

/-!
# Cycle Space Bases, Minimum Cycle Bases, and Relevant Cycles

This module formalizes Section 2 of Perrin E. Ruth and Maria K. Cameron,
*Theory and algorithms for clusters of cycles in graphs for material networks*
(`arXiv:2511.09732v1`).

## Main declarations

* `cycleEdges`, `cycleLength`, `cycleVerts`, `cycleSubgraph`,
  `exists_finset_simpleCycle_sum_eq`: edge support, length, vertex support, and edge-disjoint
  simple-cycle decomposition of elements of `G.cycleSpace`.
* `IsCycleBasis`, `expand`, `expand_add`, `IsFCB`, `exists_isFCB`, `exists_isCycleBasis`:
  cycle-space bases, the unique `ZMod 2` basis expansion operator $\mathcal{E}_{\mathcal{B}}$, and
  fundamental cycle bases induced by spanning forests (`def:FCB`).
* `cycleSetCost`, `IsMCB`, `exists_isMCB`, `IsMCB.exists_simpleCycle`, `RelevantCycles`,
  `IsIrreduciblyRelevant`: minimum cycle bases, simple-cycle property of MCB elements, and the two
  definitions of relevant cycles (`def:rel`, `def:rel_2`).
* `basisExchange`, `relevant_mcb_test`, `mem_relevantCycles_iff_isIrreduciblyRelevant`,
  `shortest_path_of_le_half_length`, `mem_relevantCycles_iff_of_add_shorter`,
  `GleissInterchangeable`, `URFPairRelated`: basis exchange (`Lem:Bas_Ex`), relevance criterion
  (`Lem:Relevant_MCB_Test`), equivalence of relevance definitions (`cor:rel_def_eq`), Vismara's
  shortest-path lemma (`lem:shortest_paths`), equal-length relevance invariance, Gleiss's
  interchangeability (`def:intchg`), and Kolodzik's URF-pair-relation (`def:URF_Relation`).

## Source correspondence

Corresponds to `Exchangeable_Cycles_ArXiv.tex`:
* `\label{sub:cyc_space}`, `\label{def:FCB}`: `cycleEdges`, `cycleLength`, `IsCycleBasis`,
  `IsFCB`, `exists_isFCB`.
* `\label{sub:MCB+Vis_Fam}`, `\label{def:rel_2}`: `cycleSetCost`, `IsMCB`,
  `RelevantCycles`, `IsIrreduciblyRelevant`, `shortest_path_of_le_half_length`,
  `isIrreduciblyRelevant_iff_of_add_shorter`.
* `\label{sub:basis_ex}`, `\label{cor:rel_def_eq}`: `expand`, `basisExchange`,
  `relevant_mcb_test`, `mem_relevantCycles_iff_isIrreduciblyRelevant`.
* `\label{def:intchg}`, `\label{def:URF_Relation}`: `GleissInterchangeable`, `URFPairRelated`.

## Formalization Notes

None in Section 2 (`arXiv:2511.09732v1`).
-/

@[expose] public section

namespace Papers.arxiv_2511_09732

open SimpleGraph Finset

section CycleOps

variable {V : Type*} [DecidableEq V] {G : SimpleGraph V} [Fintype G.edgeSet]

private lemma zmod2_add_self {M : Type*} [AddCommGroup M] [Module (ZMod 2) M] (x : M) :
    x + x = 0 := by
  have h := add_smul (1 : ZMod 2) (1 : ZMod 2) x
  have h11 : (1 : ZMod 2) + 1 = 0 := by decide
  rw [h11, zero_smul, one_smul] at h
  exact h.symm

private lemma card_symmDiff_add_two_mul_inter {α : Type*} [DecidableEq α] (A B : Finset α) :
    (symmDiff A B).card + 2 * (A ∩ B).card = A.card + B.card := by
  rw [Finset.symmDiff_def, Finset.card_union_of_disjoint disjoint_sdiff_sdiff]
  have h1 := Finset.card_sdiff_add_card_inter A B
  have h2 := Finset.card_sdiff_add_card_inter B A
  rw [Finset.inter_comm B A] at h2
  omega

/-- Edge finset of a binary cycle `c : G.cycleSpace`. -/
def cycleEdges (c : G.cycleSpace) : Finset (Sym2 V) :=
  (Finset.univ.filter fun e : G.edgeFinset ↦ c.1 e = 1).map
    ⟨Subtype.val, Subtype.val_injective⟩

@[simp]
lemma mem_cycleEdges_iff {c : G.cycleSpace} {e : Sym2 V} :
    e ∈ cycleEdges c ↔ ∃ he : e ∈ G.edgeFinset, c.1 ⟨e, he⟩ = 1 := by
  simp only [cycleEdges, Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
    Function.Embedding.coeFn_mk]
  exact ⟨fun ⟨⟨e', he'⟩, h1, h2⟩ ↦ ⟨h2 ▸ he', by subst h2; exact h1⟩,
    fun ⟨he, h1⟩ ↦ ⟨⟨e, he⟩, h1, rfl⟩⟩

lemma cycleEdges_subset_edgeFinset (c : G.cycleSpace) : cycleEdges c ⊆ G.edgeFinset := by
  intro e he
  exact (mem_cycleEdges_iff.mp he).1

lemma cycleEdges_subset_edgeSet (c : G.cycleSpace) :
    (cycleEdges c : Set (Sym2 V)) ⊆ G.edgeSet := by
  intro e he
  exact G.mem_edgeFinset.mp (cycleEdges_subset_edgeFinset c he)

private lemma zmod2_eq_zero_or_one (x : ZMod 2) : x = 0 ∨ x = 1 := by
  fin_cases x <;> [exact Or.inl rfl; exact Or.inr rfl]

lemma cycleEdges_eq_iff (c₁ c₂ : G.cycleSpace) :
    cycleEdges c₁ = cycleEdges c₂ ↔ c₁ = c₂ := by
  refine ⟨fun h ↦ Subtype.ext (funext fun e ↦ ?_), fun h ↦ h ▸ rfl⟩
  have he : e.1 ∈ cycleEdges c₁ ↔ e.1 ∈ cycleEdges c₂ := by rw [h]
  simp only [mem_cycleEdges_iff] at he
  rcases zmod2_eq_zero_or_one (c₁.1 e) with h1 | h1 <;>
    rcases zmod2_eq_zero_or_one (c₂.1 e) with h2 | h2
  · exact h1.trans h2.symm
  · have hmem : ∃ he' : e.1 ∈ G.edgeFinset, c₁.1 ⟨e.1, he'⟩ = 1 := he.mpr ⟨e.2, h2⟩
    rcases hmem with ⟨_, hc1⟩
    rw [h1] at hc1; exact absurd hc1 zero_ne_one
  · have hmem : ∃ he' : e.1 ∈ G.edgeFinset, c₂.1 ⟨e.1, he'⟩ = 1 := he.mp ⟨e.2, h1⟩
    rcases hmem with ⟨_, hc2⟩
    rw [h2] at hc2; exact absurd hc2 zero_ne_one
  · exact h1.trans h2.symm

@[simp]
lemma cycleEdges_zero : cycleEdges (0 : G.cycleSpace) = ∅ := by
  ext e; simp [mem_cycleEdges_iff]

lemma cycleEdges_eq_empty_iff {c : G.cycleSpace} : cycleEdges c = ∅ ↔ c = 0 := by
  rw [← cycleEdges_zero (G := G), cycleEdges_eq_iff]

lemma cycleEdges_add (c₁ c₂ : G.cycleSpace) :
    cycleEdges (c₁ + c₂) = symmDiff (cycleEdges c₁) (cycleEdges c₂) := by
  ext e
  simp only [mem_symmDiff, mem_cycleEdges_iff, Submodule.coe_add, Pi.add_apply]
  by_cases he : e ∈ G.edgeFinset
  · simp only [he, exists_true_left]
    rcases zmod2_eq_zero_or_one (c₁.1 ⟨e, he⟩) with h1 | h1 <;>
      rcases zmod2_eq_zero_or_one (c₂.1 ⟨e, he⟩) with h2 | h2 <;>
      simp [h1, h2]
  · simp [he]

@[simp]
lemma cycleEdges_simpleCycle (γ : SimpleCycle G) :
    cycleEdges γ.toCycleSpace = γ.edges := by
  ext e
  simp only [mem_cycleEdges_iff, SimpleCycle.toCycleSpace_apply]
  refine ⟨fun ⟨_, h⟩ ↦ ?_, fun h ↦ ?_⟩
  · by_contra hnot
    simp [hnot] at h
  · exact ⟨G.mem_edgeFinset.mpr (γ.edges_subset_edgeSet h), by simp [h]⟩

/-- Length (edge count) of a binary cycle `c : G.cycleSpace`. -/
def cycleLength (c : G.cycleSpace) : ℕ := (cycleEdges c).card

lemma cycleLength_def (c : G.cycleSpace) : cycleLength c = (cycleEdges c).card := rfl

@[simp]
lemma cycleLength_zero : cycleLength (0 : G.cycleSpace) = 0 := by
  simp [cycleLength_def]

@[simp]
lemma cycleLength_eq_zero_iff {c : G.cycleSpace} : cycleLength c = 0 ↔ c = 0 := by
  rw [cycleLength_def, Finset.card_eq_zero, cycleEdges_eq_empty_iff]

@[simp]
lemma cycleLength_simpleCycle (γ : SimpleCycle G) :
    cycleLength γ.toCycleSpace = γ.length := by
  rw [cycleLength_def, cycleEdges_simpleCycle, SimpleCycle.length_def]

lemma cycleLength_add_add_two_mul_inter (c₁ c₂ : G.cycleSpace) :
    cycleLength (c₁ + c₂) + 2 * (cycleEdges c₁ ∩ cycleEdges c₂).card =
      cycleLength c₁ + cycleLength c₂ := by
  rw [cycleLength_def, cycleEdges_add, card_symmDiff_add_two_mul_inter,
    cycleLength_def, cycleLength_def]

lemma cycleLength_add_le (c₁ c₂ : G.cycleSpace) :
    cycleLength (c₁ + c₂) ≤ cycleLength c₁ + cycleLength c₂ := by
  have h := cycleLength_add_add_two_mul_inter c₁ c₂
  omega

lemma cycleLength_sum_le {ι : Type*} (s : Finset ι) (f : ι → G.cycleSpace) :
    cycleLength (∑ i ∈ s, f i) ≤ ∑ i ∈ s, cycleLength (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    exact (cycleLength_add_le _ _).trans (Nat.add_le_add_left ih _)

/-- Vertex finset incident to at least one edge of a cycle `c : G.cycleSpace`. -/
def cycleVerts [Fintype V] (c : G.cycleSpace) : Finset V :=
  Finset.univ.filter fun v ↦ ∃ e ∈ cycleEdges c, v ∈ e

@[simp]
lemma mem_cycleVerts_iff [Fintype V] {c : G.cycleSpace} {v : V} :
    v ∈ cycleVerts c ↔ ∃ e ∈ cycleEdges c, v ∈ e := by
  simp [cycleVerts]

/-- Subgraph of `G` induced by the edges of a cycle `c : G.cycleSpace`. -/
def cycleSubgraph (c : G.cycleSpace) : SimpleGraph V :=
  SimpleGraph.fromEdgeSet (cycleEdges c : Set (Sym2 V))

lemma cycleSubgraph_le (c : G.cycleSpace) : cycleSubgraph c ≤ G :=
  G.fromEdgeSet_le.mpr (Set.sdiff_subset.trans (cycleEdges_subset_edgeSet c))

lemma cycleSubgraph_adj_iff {c : G.cycleSpace} {u v : V} :
    (cycleSubgraph c).Adj u v ↔ s(u, v) ∈ cycleEdges c := by
  rw [cycleSubgraph, fromEdgeSet_adj, Finset.mem_coe, and_iff_left_iff_imp]
  intro h
  exact (G.mem_edgeSet.mp (cycleEdges_subset_edgeSet c h)).ne

private lemma degree_fromEdgeSet_cycleEdges [Fintype V] (c : G.cycleSpace)
    [DecidableRel (cycleSubgraph c).Adj] (v : V) :
    (cycleSubgraph c).degree v =
      (Finset.univ.filter fun e : G.edgeFinset ↦ v ∈ e.1 ∧ c.1 e = 1).card := by
  rw [← card_neighborFinset_eq_degree]
  refine Finset.card_bij (fun w _ ↦ ⟨s(v, w), G.mem_edgeFinset.mpr
    (cycleSubgraph_le c ((mem_neighborFinset _ v w).mp ‹_›))⟩) ?_ ?_ ?_
  · intro w hw
    rw [mem_neighborFinset, cycleSubgraph_adj_iff, mem_cycleEdges_iff] at hw
    obtain ⟨he, h1⟩ := hw
    simpa [Finset.mem_filter, Sym2.mem_iff] using h1
  · intro w₁ hw₁ w₂ hw₂ heq
    have h1 := congrArg Subtype.val heq
    rw [mem_neighborFinset] at hw₁ hw₂
    rcases Sym2.eq_iff.mp h1 with ⟨_, h⟩ | ⟨_, hwv⟩
    · exact h
    · exact absurd hwv.symm ((cycleSubgraph c).ne_of_adj hw₁)
  · intro e he
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at he
    obtain ⟨hve, h1⟩ := he
    obtain ⟨w, hw⟩ := Sym2.mem_iff_exists.mp hve
    refine ⟨w, ?_, Subtype.ext hw.symm⟩
    rw [mem_neighborFinset, cycleSubgraph_adj_iff, mem_cycleEdges_iff]
    exact ⟨hw.symm ▸ e.2, by convert h1 using 2; exact Subtype.ext hw.symm⟩

private lemma exists_simpleCycle_subset_of_ne_zero [Finite V] {c : G.cycleSpace} (hc : c ≠ 0) :
    ∃ γ : SimpleCycle G, γ.edges ⊆ cycleEdges c := by
  classical
  let _ : Fintype V := Fintype.ofFinite V
  let H := cycleSubgraph c
  let _ : DecidableRel H.Adj := fun u v ↦ decidable_of_iff _ cycleSubgraph_adj_iff.symm
  have heven : ∀ v : V, Even (H.degree v) := fun v ↦ by
    rw [degree_fromEdgeSet_cycleEdges c v]
    exact (mem_cycleSpace_iff c.1).mp c.2 v
  have hne : (cycleEdges c).Nonempty := Finset.nonempty_iff_ne_empty.mpr
    (by rwa [ne_eq, cycleEdges_eq_empty_iff])
  obtain ⟨e₀, he₀⟩ := hne
  have hnotAcyc : ¬ H.IsAcyclic := by
    induction e₀ using Sym2.ind with
    | _ a b =>
      have hHab : H.Adj a b := cycleSubgraph_adj_iff.mpr he₀
      intro hAcyc
      let C : Set V := { v | H.Reachable a v }
      have _ : Nonempty C := ⟨⟨a, Reachable.refl a⟩⟩
      have hKConn : (H.induce C).Connected := by
        refine ⟨fun ⟨x, hx⟩ ⟨y, hy⟩ ↦ ?_⟩
        have hxy : H.Reachable x y := hx.symm.trans hy
        obtain ⟨w⟩ := hxy
        exact ⟨w.induce C fun z hz ↦ hx.trans (w.reachable_of_mem_support w.start_mem_support hz)⟩
      have hKAcyc : (H.induce C).IsAcyclic := hAcyc.induce C
      have hKTree : (H.induce C).IsTree := ⟨hKConn, hKAcyc⟩
      let _ : Fintype C := Fintype.ofFinite C
      let _ : DecidableRel (H.induce C).Adj :=
        fun x y ↦ inferInstanceAs (Decidable (H.Adj x.1 y.1))
      have hcard : (H.induce C).edgeFinset.card + 1 = Fintype.card C := hKTree.card_edgeFinset
      have hsum : ∑ x : C, (H.induce C).degree x = 2 * (H.induce C).edgeFinset.card :=
        (H.induce C).sum_degrees_eq_twice_card_edges
      have hdeg_ge2 : ∀ x : C, 2 ≤ (H.induce C).degree x := by
        intro ⟨x, hx⟩
        have hdeg_eq : (H.induce C).degree ⟨x, hx⟩ = H.degree x := by
          rw [← card_neighborFinset_eq_degree, ← card_neighborFinset_eq_degree]
          refine Finset.card_bij (fun y _ ↦ y.1) ?_ (fun _ _ _ _ h ↦ Subtype.ext h) ?_
          · intro y hy; rw [mem_neighborFinset] at hy ⊢; exact hy
          · intro y hy
            rw [mem_neighborFinset] at hy
            have hyC : y ∈ C := hx.trans hy.reachable
            exact ⟨⟨y, hyC⟩, (mem_neighborFinset _ _ _).mpr hy, rfl⟩
        have hne1 : (⟨a, Reachable.refl a⟩ : C) ≠ ⟨b, hHab.reachable⟩ := by
          intro h; exact hHab.ne (congrArg Subtype.val h)
        have hnt : Nontrivial C := ⟨⟨⟨a, Reachable.refl a⟩, ⟨b, hHab.reachable⟩, hne1⟩⟩
        have hpos : 0 < (H.induce C).degree ⟨x, hx⟩ := by
          obtain ⟨y, hy⟩ := exists_ne (⟨x, hx⟩ : C)
          obtain ⟨w⟩ := hKConn ⟨x, hx⟩ y
          cases w with
          | nil => exact absurd rfl hy.symm
          | cons hadj _ =>
            rw [← card_neighborFinset_eq_degree, Finset.card_pos]
            exact ⟨_, (mem_neighborFinset _ _ _).mpr hadj⟩
        rw [hdeg_eq] at hpos ⊢
        obtain ⟨k, hk⟩ := heven x
        omega
      have hsum_ge : 2 * Fintype.card C ≤ ∑ x : C, (H.induce C).degree x := by
        calc 2 * Fintype.card C = ∑ _x : C, 2 := by simp [Finset.sum_const, mul_comm]
          _ ≤ ∑ x : C, (H.induce C).degree x := Finset.sum_le_sum fun x _ ↦ hdeg_ge2 x
      omega
  rw [not_isAcyclic_iff_exists_isCycle] at hnotAcyc
  obtain ⟨u, w, hw⟩ := hnotAcyc
  let wG : G.Walk u u := w.map (Hom.ofLE (cycleSubgraph_le c))
  have hwG : wG.IsCycle := hw.map Function.injective_id
  refine ⟨SimpleCycle.ofWalk wG hwG, fun e he ↦ ?_⟩
  rw [SimpleCycle.mem_edges_ofWalk_iff] at he
  simp only [wG, Walk.edges_map, Hom.coe_ofLE, Sym2.map_id, List.map_id_fun, id_eq] at he
  have hes : e ∈ H.edgeSet := w.edges_subset_edgeSet he
  induction e using Sym2.ind with
  | _ x y => exact (cycleSubgraph_adj_iff (c := c)).mp (H.mem_edgeSet.mp hes)

private lemma cycleEdges_sum_simpleCycle_of_disjoint (Γ : Finset (SimpleCycle G))
    (hdj : ∀ γ₁ ∈ Γ, ∀ γ₂ ∈ Γ, γ₁ ≠ γ₂ → Disjoint γ₁.edges γ₂.edges) :
    cycleEdges (∑ γ ∈ Γ, γ.toCycleSpace) = Γ.biUnion SimpleCycle.edges := by
  classical
  induction Γ using Finset.induction_on with
  | empty => simp
  | @insert α S ha ihS =>
    have hdj_S : ∀ γ₁ ∈ S, Disjoint α.edges γ₁.edges := fun γ₁ h1 ↦
      hdj α (mem_insert_self _ _) γ₁ (mem_insert_of_mem h1) (fun heq ↦ ha (heq ▸ h1))
    have hdj_rest : ∀ γ₁ ∈ S, ∀ γ₂ ∈ S, γ₁ ≠ γ₂ → Disjoint γ₁.edges γ₂.edges :=
      fun g1 hg1 g2 hg2 hne ↦ hdj g1 (mem_insert_of_mem hg1) g2 (mem_insert_of_mem hg2) hne
    rw [Finset.sum_insert ha, cycleEdges_add, cycleEdges_simpleCycle,
      ihS hdj_rest, Finset.biUnion_insert]
    ext x
    simp only [mem_symmDiff, mem_union, mem_biUnion]
    constructor
    · rintro (⟨h1, _⟩ | ⟨h1, _⟩) <;> [exact Or.inl h1; exact Or.inr h1]
    · rintro (h1 | ⟨g, hg, hgx⟩)
      · exact Or.inl ⟨h1, fun ⟨g, hg, hgx⟩ ↦ Finset.disjoint_left.mp (hdj_S g hg) h1 hgx⟩
      · exact Or.inr ⟨⟨g, hg, hgx⟩, fun hα ↦ Finset.disjoint_left.mp (hdj_S g hg) hα hgx⟩

/-- **Simple-cycle decomposition**: every `c : G.cycleSpace` is a sum of pairwise edge-disjoint
unoriented simple cycles whose lengths sum to `cycleLength c`. -/
theorem exists_finset_simpleCycle_sum_eq [Finite V] (c : G.cycleSpace) :
    ∃ Γ : Finset (SimpleCycle G),
      (∀ γ₁ ∈ Γ, ∀ γ₂ ∈ Γ, γ₁ ≠ γ₂ → Disjoint γ₁.edges γ₂.edges) ∧
      (∑ γ ∈ Γ, γ.toCycleSpace) = c ∧
      (∑ γ ∈ Γ, γ.length) = cycleLength c := by
  have haux : ∀ n : ℕ, ∀ c : G.cycleSpace, cycleLength c = n →
      ∃ Γ : Finset (SimpleCycle G),
        (∀ γ₁ ∈ Γ, ∀ γ₂ ∈ Γ, γ₁ ≠ γ₂ → Disjoint γ₁.edges γ₂.edges) ∧
        (∑ γ ∈ Γ, γ.toCycleSpace) = c ∧
        (∑ γ ∈ Γ, γ.length) = cycleLength c := by
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro c hn
      by_cases hc0 : c = 0
      · subst hc0
        exact ⟨∅, by simp, by simp, by simp⟩
      · obtain ⟨γ, hγ⟩ := exists_simpleCycle_subset_of_ne_zero hc0
        let c' : G.cycleSpace := c + γ.toCycleSpace
        have hinter : cycleEdges c ∩ cycleEdges γ.toCycleSpace = γ.edges := by
          rw [cycleEdges_simpleCycle]
          exact Finset.inter_eq_right.mpr hγ
        have hlen_c' : cycleLength c' + γ.length = cycleLength c := by
          have h := cycleLength_add_add_two_mul_inter c γ.toCycleSpace
          rw [hinter, ← SimpleCycle.length_def, cycleLength_simpleCycle] at h
          change cycleLength c' + 2 * γ.length = cycleLength c + γ.length at h
          omega
        have h3 : 3 ≤ γ.length := γ.three_le_length
        have hlt : cycleLength c' < n := by omega
        obtain ⟨Γ', hdj', hsum', hlen'⟩ := ih (cycleLength c') hlt c' rfl
        have hc'edges : cycleEdges c' = cycleEdges c \ γ.edges := by
          rw [cycleEdges_add, cycleEdges_simpleCycle]
          ext e
          simp only [mem_symmDiff, mem_sdiff]
          exact ⟨fun h ↦ h.elim (fun h1 ↦ ⟨h1.1, h1.2⟩) (fun h2 ↦ absurd (hγ h2.1) h2.2),
            fun ⟨h1, h2⟩ ↦ Or.inl ⟨h1, h2⟩⟩
        have hsum_edges : cycleEdges c' = Γ'.biUnion SimpleCycle.edges := by
          rw [← hsum']
          exact cycleEdges_sum_simpleCycle_of_disjoint Γ' hdj'
        have hnot : γ ∉ Γ' := by
          intro hmem
          have hnonempty : γ.edges.Nonempty :=
            Finset.card_pos.mp (by rw [← SimpleCycle.length_def]; omega)
          obtain ⟨e, he⟩ := hnonempty
          have hsub : e ∈ cycleEdges c' := by
            rw [hsum_edges]
            exact Finset.mem_biUnion.mpr ⟨γ, hmem, he⟩
          rw [hc'edges, Finset.mem_sdiff] at hsub
          exact hsub.2 he
        have hΓ'_sub : ∀ δ ∈ Γ', δ.edges ⊆ cycleEdges c' := fun δ hδ e he ↦ by
          rw [hsum_edges]
          exact Finset.mem_biUnion.mpr ⟨δ, hδ, he⟩
        refine ⟨insert γ Γ', ?_, ?_, ?_⟩
        · intro γ₁ h1 γ₂ h2 hne
          rw [Finset.mem_insert] at h1 h2
          rcases h1 with rfl | h1 <;> rcases h2 with rfl | h2
          · exact absurd rfl hne
          · refine Finset.disjoint_left.mpr fun e he1 he2 ↦ ?_
            exact (Finset.mem_sdiff.mp (hc'edges ▸ hΓ'_sub γ₂ h2 he2)).2 he1
          · refine Finset.disjoint_right.mpr fun e he2 he1 ↦ ?_
            exact (Finset.mem_sdiff.mp (hc'edges ▸ hΓ'_sub γ₁ h1 he1)).2 he2
          · exact hdj' γ₁ h1 γ₂ h2 hne
        · rw [Finset.sum_insert hnot, hsum']
          simp only [c']
          rw [add_comm c γ.toCycleSpace, ← add_assoc, zmod2_add_self, zero_add]
        · rw [Finset.sum_insert hnot, hlen']
          omega
  exact haux (cycleLength c) c rfl

end CycleOps

section CycleBasisAndExpand

variable {V : Type*} [DecidableEq V]

/-- A *cycle basis* of `G` is a finite subset `B ⊆ G.cycleSpace` that is linearly independent over
`ZMod 2` and spans `G.cycleSpace`. -/
def IsCycleBasis (G : SimpleGraph V) [Fintype G.edgeSet] (B : Finset G.cycleSpace) : Prop :=
  LinearIndependent (ZMod 2) (Subtype.val : B → G.cycleSpace) ∧
    Submodule.span (ZMod 2) (B : Set G.cycleSpace) = ⊤

lemma isCycleBasis_def {G : SimpleGraph V} [Fintype G.edgeSet] (B : Finset G.cycleSpace) :
    IsCycleBasis G B ↔
      LinearIndependent (ZMod 2) (Subtype.val : B → G.cycleSpace) ∧
        Submodule.span (ZMod 2) (B : Set G.cycleSpace) = ⊤ := Iff.rfl

/-- Every cycle basis of `G` has cardinality equal to the cyclomatic number `ν(G)`. -/
theorem IsCycleBasis.card_eq_cyclomaticNumber [Fintype V] {G : SimpleGraph V} [Fintype G.edgeSet]
    {B : Finset G.cycleSpace} (hB : IsCycleBasis G B) : B.card = G.cyclomaticNumber := by
  let _ : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let b := Module.Basis.mk hB.1 (by simpa [Subtype.range_coe_subtype] using hB.2.ge)
  have hfin := Module.finrank_eq_card_basis b
  rw [Fintype.card_coe, finrank_cycleSpace] at hfin
  exact hfin.symm

lemma sum_symmDiff_zmod2 {α M : Type*} [DecidableEq α] [AddCommGroup M] [Module (ZMod 2) M]
    (s t : Finset α) (f : α → M) :
    (∑ x ∈ symmDiff s t, f x) = (∑ x ∈ s, f x) + (∑ x ∈ t, f x) := by
  have hs : (∑ x ∈ s \ t, f x) + (∑ x ∈ s ∩ t, f x) = ∑ x ∈ s, f x := by
    rw [← Finset.sum_union (Finset.disjoint_sdiff_inter s t), Finset.sdiff_union_inter]
  have ht : (∑ x ∈ t \ s, f x) + (∑ x ∈ t ∩ s, f x) = ∑ x ∈ t, f x := by
    rw [← Finset.sum_union (Finset.disjoint_sdiff_inter t s), Finset.sdiff_union_inter]
  have hinter : s ∩ t = t ∩ s := Finset.inter_comm s t
  rw [Finset.symmDiff_def, Finset.sum_union disjoint_sdiff_sdiff, ← hs, ← ht, hinter]
  calc (∑ x ∈ s \ t, f x) + (∑ x ∈ t \ s, f x)
      = ((∑ x ∈ s \ t, f x) + (∑ x ∈ t \ s, f x)) +
          ((∑ x ∈ t ∩ s, f x) + (∑ x ∈ t ∩ s, f x)) := by rw [zmod2_add_self, add_zero]
    _ = ((∑ x ∈ s \ t, f x) + (∑ x ∈ t ∩ s, f x)) +
          ((∑ x ∈ t \ s, f x) + (∑ x ∈ t ∩ s, f x)) := by abel

lemma isCycleBasis_existsUnique_expand {G : SimpleGraph V} [Fintype G.edgeSet]
    {B : Finset G.cycleSpace} (hB : IsCycleBasis G B) (C : G.cycleSpace) :
    ∃! S : Finset G.cycleSpace, S ⊆ B ∧ (∑ b ∈ S, b) = C := by
  let _ : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have htop : ⊤ ≤ Submodule.span (ZMod 2) (Set.range (Subtype.val : B → G.cycleSpace)) := by
    simpa [Subtype.range_coe_subtype] using hB.2.ge
  let b := Module.Basis.mk hB.1 htop
  let r := b.repr C
  let S : Finset G.cycleSpace :=
    (Finset.univ.filter fun x : B ↦ r x = 1).map ⟨Subtype.val, Subtype.val_injective⟩
  have hS_sub : S ⊆ B := by
    intro x hx
    simp only [S, Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
      Function.Embedding.coeFn_mk] at hx
    rcases hx with ⟨y, _, rfl⟩
    exact y.2
  have hS_sum : (∑ x ∈ S, x) = C := by
    have hrepr : (∑ x : B, r x • (b x : G.cycleSpace)) = C := b.sum_repr C
    have hb_eq : ∀ x : B, b x = x.1 := fun x ↦ Module.Basis.mk_apply hB.1 htop x
    simp_rw [hb_eq] at hrepr
    have hsum_filter : (∑ x : B, r x • x.1) =
        ∑ x ∈ Finset.univ.filter (fun x : B ↦ r x = 1), x.1 := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      rcases zmod2_eq_zero_or_one (r x) with h0 | h1
      · simp [h0]
      · simp [h1]
    rw [hsum_filter] at hrepr
    rw [← hrepr]
    exact Finset.sum_map _ ⟨Subtype.val, Subtype.val_injective⟩ id
  refine ⟨S, ⟨hS_sub, hS_sum⟩, fun T ⟨hT_sub, hT_sum⟩ ↦ ?_⟩
  have hzero : (∑ x ∈ symmDiff S T, x) = 0 := by
    rw [sum_symmDiff_zmod2, hS_sum, hT_sum, zmod2_add_self]
  have hsub_union : symmDiff S T ⊆ B := fun x hx ↦ by
    rcases mem_symmDiff.mp hx with ⟨h1, _⟩ | ⟨h1, _⟩
    · exact hS_sub h1
    · exact hT_sub h1
  let c : B → ZMod 2 := fun x ↦ if x.1 ∈ symmDiff S T then 1 else 0
  have hlin : (∑ x : B, c x • x.1) = 0 := by
    rw [← hzero]
    have : (∑ x : B, c x • x.1) =
        ∑ x ∈ Finset.univ.filter (fun x : B ↦ x.1 ∈ symmDiff S T), x.1 := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      by_cases hx : x.1 ∈ symmDiff S T <;> simp [c, hx]
    rw [this]
    refine Finset.sum_bij (fun x _ ↦ x.1) (fun x hx ↦ (Finset.mem_filter.mp hx).2)
      (fun _ _ _ _ h ↦ Subtype.ext h) (fun x hx ↦ ⟨⟨x, hsub_union hx⟩, by simp [hx], rfl⟩)
      (fun _ _ ↦ rfl)
  have hc0 := linearIndependent_iff'.mp hB.1 Finset.univ (fun x ↦ c x) (by simpa using hlin)
  have hemp : symmDiff S T = ∅ := by
    ext x
    simp only [Finset.notMem_empty, iff_false]
    intro hx
    have hcx := hc0 ⟨x, hsub_union hx⟩ (Finset.mem_univ _)
    simp [c, hx] at hcx
  exact symmDiff_eq_bot.mp hemp |>.symm

/-- The expansion operator $\mathcal{E}_{\mathcal{B}}(C)$ (`def:ex_op`): for a cycle basis
$\mathcal{B}$, returns the unique subset of $\mathcal{B}$ summing to $C$ (or $\emptyset$ if
`¬ IsCycleBasis G B`). -/
noncomputable def expand {G : SimpleGraph V} [Fintype G.edgeSet] (B : Finset G.cycleSpace)
    (C : G.cycleSpace) : Finset G.cycleSpace :=
  by
    classical
    exact if hB : IsCycleBasis G B then Classical.choose (isCycleBasis_existsUnique_expand hB C)
      else ∅

lemma expand_subset {G : SimpleGraph V} [Fintype G.edgeSet] {B : Finset G.cycleSpace}
    (hB : IsCycleBasis G B) (C : G.cycleSpace) : expand B C ⊆ B := by
  classical
  dsimp only [expand]
  simp only [hB, ↓reduceDIte]
  exact (Classical.choose_spec (isCycleBasis_existsUnique_expand hB C)).1.1

lemma sum_expand {G : SimpleGraph V} [Fintype G.edgeSet] {B : Finset G.cycleSpace}
    (hB : IsCycleBasis G B) (C : G.cycleSpace) : (∑ b ∈ expand B C, b) = C := by
  classical
  dsimp only [expand]
  simp only [hB, ↓reduceDIte]
  exact (Classical.choose_spec (isCycleBasis_existsUnique_expand hB C)).1.2

lemma expand_eq_of_subset_sum_eq {G : SimpleGraph V} [Fintype G.edgeSet]
    {B S : Finset G.cycleSpace} (hB : IsCycleBasis G B) {C : G.cycleSpace}
    (hS_sub : S ⊆ B) (hS_sum : (∑ b ∈ S, b) = C) : expand B C = S := by
  classical
  dsimp only [expand]
  simp only [hB, ↓reduceDIte]
  exact ((Classical.choose_spec (isCycleBasis_existsUnique_expand hB C)).2 S
    ⟨hS_sub, hS_sum⟩).symm

@[simp]
lemma expand_zero {G : SimpleGraph V} [Fintype G.edgeSet] {B : Finset G.cycleSpace}
    (hB : IsCycleBasis G B) : expand B 0 = ∅ :=
  expand_eq_of_subset_sum_eq hB (Finset.empty_subset B) Finset.sum_empty

@[simp]
lemma expand_mem {G : SimpleGraph V} [Fintype G.edgeSet] {B : Finset G.cycleSpace}
    (hB : IsCycleBasis G B) {b : G.cycleSpace} (hb : b ∈ B) : expand B b = {b} :=
  expand_eq_of_subset_sum_eq hB (Finset.singleton_subset_iff.mpr hb) (Finset.sum_singleton _ _)

/-- Linearity of the expansion operator (`eq:expand_linear`):
$\mathcal{E}_{\mathcal{B}}(C_1 \oplus C_2) =
\mathcal{E}_{\mathcal{B}}(C_1) \triangle \mathcal{E}_{\mathcal{B}}(C_2)$. -/
theorem expand_add {G : SimpleGraph V} [Fintype G.edgeSet] {B : Finset G.cycleSpace}
    (hB : IsCycleBasis G B) (C₁ C₂ : G.cycleSpace) :
    expand B (C₁ + C₂) = symmDiff (expand B C₁) (expand B C₂) := by
  refine expand_eq_of_subset_sum_eq hB ?_ ?_
  · intro x hx
    rcases mem_symmDiff.mp hx with ⟨h1, _⟩ | ⟨h1, _⟩
    · exact expand_subset hB C₁ h1
    · exact expand_subset hB C₂ h1
  · rw [sum_symmDiff_zmod2, sum_expand hB C₁, sum_expand hB C₂]

lemma expand_sum {ι : Type*} {G : SimpleGraph V} [Fintype G.edgeSet] {B : Finset G.cycleSpace}
    (hB : IsCycleBasis G B) (s : Finset ι) (f : ι → G.cycleSpace) :
    expand B (∑ i ∈ s, f i) = s.fold symmDiff ∅ (fun i ↦ expand B (f i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [expand_zero hB]
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.fold_insert hi, expand_add hB, ih]

lemma mem_expand_sum_mem_biUnion {ι : Type*} {G : SimpleGraph V} [Fintype G.edgeSet]
    {B : Finset G.cycleSpace} (hB : IsCycleBasis G B) (s : Finset ι) (f : ι → G.cycleSpace) :
    expand B (∑ i ∈ s, f i) ⊆ s.biUnion (fun i ↦ expand B (f i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [expand_zero hB]
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi, expand_add hB, Finset.biUnion_insert]
    intro x hx
    rcases mem_symmDiff.mp hx with ⟨h1, _⟩ | ⟨h1, _⟩
    · exact Finset.mem_union_left _ h1
    · exact Finset.mem_union_right _ (ih h1)

end CycleBasisAndExpand

section FundamentalCycleBasis

variable {V : Type*} [DecidableEq V]

/-- The fundamental cycle of a chord `e = s(u, v) ∈ G.edgeFinset \ T` with respect to a spanning
forest `T : Finset (Sym2 V)` of `G`. -/
noncomputable def fcbCycle (G : SimpleGraph V)
    (T : Set (Sym2 V)) (hT : G.IsSpanningForest T) {e : Sym2 V}
    (he : e ∈ G.edgeSet) (heT : e ∉ T) : SimpleCycle G :=
  by
    classical
    let u := e.out.1
    let v := e.out.2
    have hadj : G.Adj u v := by rwa [← mem_edgeSet, Sym2.mk_fst_out_snd_out]
    have hreach : (fromEdgeSet T).Reachable u v := by
      rw [hT.2.2]
      exact hadj.reachable
    let p : (fromEdgeSet T).Walk u v := hreach.some.toPath.1
    have hp : p.IsPath := hreach.some.toPath.2
    have hle : fromEdgeSet T ≤ G := G.fromEdgeSet_le.mpr (Set.sdiff_subset.trans hT.1)
    let pG : G.Walk u v := p.mapLe hle
    have hpG : pG.IsPath := hp.mapLe hle
    have hnotmem : s(v, u) ∉ pG.edges := by
      intro hmem
      have hmem' : s(v, u) ∈ p.edges := by
        simpa only [pG, Walk.edges_mapLe_eq_edges] using hmem
      have hes : s(v, u) ∈ (fromEdgeSet T).edgeSet := p.edges_subset_edgeSet hmem'
      rw [edgeSet_fromEdgeSet] at hes
      have he_eq : s(v, u) = e := by rw [Sym2.eq_swap]; exact Sym2.mk_fst_out_snd_out e
      exact heT (he_eq ▸ hes.1)
    have hcyc : (Walk.cons hadj.symm pG).IsCycle := by
      refine ⟨⟨hpG.isTrail.cons hadj.symm hnotmem, by simp⟩, ?_⟩
      simpa using hpG.support_nodup
    exact SimpleCycle.ofWalk (Walk.cons hadj.symm pG) hcyc

lemma mem_fcbCycle_edges_iff {G : SimpleGraph V}
    (T : Set (Sym2 V)) (hT : G.IsSpanningForest T) {e : Sym2 V}
    (he : e ∈ G.edgeSet) (heT : e ∉ T) {x : Sym2 V} :
    x ∈ (fcbCycle G T hT he heT).edges → x = e ∨ x ∈ T := by
  classical
  dsimp only [fcbCycle]
  rw [SimpleCycle.mem_edges_ofWalk_iff, Walk.edges_cons, List.mem_cons]
  rintro (rfl | hx)
  · left; rw [Sym2.eq_swap]; exact Sym2.mk_fst_out_snd_out e
  · right
    rw [Walk.edges_mapLe_eq_edges] at hx
    have hadj : G.Adj e.out.1 e.out.2 := by rwa [← mem_edgeSet, Sym2.mk_fst_out_snd_out]
    have hreach : (fromEdgeSet T).Reachable e.out.1 e.out.2 := by
      rw [hT.2.2]
      exact hadj.reachable
    have hmem := hreach.some.toPath.1.edges_subset_edgeSet hx
    rw [edgeSet_fromEdgeSet] at hmem
    exact hmem.1

lemma mem_fcbCycle_edges_self {G : SimpleGraph V}
    (T : Set (Sym2 V)) (hT : G.IsSpanningForest T) {e : Sym2 V}
    (he : e ∈ G.edgeSet) (heT : e ∉ T) :
    e ∈ (fcbCycle G T hT he heT).edges := by
  classical
  dsimp only [fcbCycle]
  rw [SimpleCycle.mem_edges_ofWalk_iff, Walk.edges_cons, List.mem_cons]
  left
  rw [Sym2.eq_swap, Sym2.mk_fst_out_snd_out]

/-- The *fundamental cycle basis* (`def:FCB`) induced by a spanning forest `T` of `G`. -/
noncomputable def fcbOfForest (G : SimpleGraph V) [Fintype G.edgeSet]
    (T : Finset (Sym2 V)) (hT : G.IsSpanningForest (T : Set (Sym2 V))) :
    Finset G.cycleSpace :=
  (G.edgeFinset \ T).attach.image fun e ↦
    (fcbCycle G (T : Set (Sym2 V)) hT
      (G.mem_edgeFinset.mp (Finset.mem_sdiff.mp e.2).1)
      (by simpa using (Finset.mem_sdiff.mp e.2).2)).toCycleSpace

/-- Predicate asserting that `F` is a fundamental cycle basis induced by spanning forest `T`
(`def:FCB`). -/
def IsFCB (G : SimpleGraph V) [Fintype G.edgeSet] (T : Finset (Sym2 V))
    (F : Finset G.cycleSpace) : Prop :=
  ∃ hT : G.IsSpanningForest (T : Set (Sym2 V)), F = fcbOfForest G T hT

lemma fcbOfForest_card_eq [Fintype V] {G : SimpleGraph V} [Fintype G.edgeSet]
    (T : Finset (Sym2 V)) (hT : G.IsSpanningForest (T : Set (Sym2 V))) :
    (fcbOfForest G T hT).card = G.cyclomaticNumber := by
  have hinj : Function.Injective fun e : ↥(G.edgeFinset \ T) ↦
      (fcbCycle G (T : Set (Sym2 V)) hT
        (G.mem_edgeFinset.mp (Finset.mem_sdiff.mp e.2).1)
        (by simpa using (Finset.mem_sdiff.mp e.2).2)).toCycleSpace := by
    intro e₁ e₂ heq
    have h1 := mem_fcbCycle_edges_self (T : Set (Sym2 V)) hT
      (G.mem_edgeFinset.mp (Finset.mem_sdiff.mp e₁.2).1)
      (by simpa using (Finset.mem_sdiff.mp e₁.2).2)
    have heq' := congrArg cycleEdges heq
    rw [cycleEdges_simpleCycle, cycleEdges_simpleCycle] at heq'
    have hmem2 : e₁.1 ∈ (fcbCycle G (T : Set (Sym2 V)) hT
      (G.mem_edgeFinset.mp (Finset.mem_sdiff.mp e₂.2).1)
      (by simpa using (Finset.mem_sdiff.mp e₂.2).2)).edges := heq' ▸ h1
    rcases mem_fcbCycle_edges_iff (T : Set (Sym2 V)) hT _ _ hmem2 with h | h
    · exact Subtype.ext h
    · exact absurd (by simpa using h) (Finset.mem_sdiff.mp e₁.2).2
  rw [fcbOfForest, Finset.card_image_of_injective _ hinj, Finset.card_attach]
  have hsub : T ⊆ G.edgeFinset := fun e he ↦ G.mem_edgeFinset.mpr (hT.1 he)
  have hTbase : G.graphicMatroid.IsBase (T : Set (Sym2 V)) :=
    (G.graphicMatroid_isBase_iff_isSpanningForest).mpr hT
  have hcardT : T.card + Nat.card G.ConnectedComponent = Fintype.card V := by
    rw [card_add_card_connectedComponent_of_graphicMatroid_isBase hTbase,
      Nat.card_eq_fintype_card]
  have hcyc := G.cyclomaticNumber_add_card_verts
  rw [Finset.card_sdiff_of_subset hsub]
  omega

/-- Every fundamental cycle basis `fcbOfForest G T hT` is a cycle basis of `G`, and every cycle
`C` expands in `fcbOfForest G T hT` precisely via the chords in `cycleEdges C \ T`. -/
theorem fcbOfForest_isCycleBasis [Finite V] {G : SimpleGraph V} [Fintype G.edgeSet]
    (T : Finset (Sym2 V)) (hT : G.IsSpanningForest (T : Set (Sym2 V))) :
    IsCycleBasis G (fcbOfForest G T hT) := by
  classical
  let _ : Fintype V := Fintype.ofFinite V
  let F := fcbOfForest G T hT
  have hspan_mem : ∀ C : G.cycleSpace,
      ∃ S : Finset G.cycleSpace, S ⊆ F ∧ (∑ b ∈ S, b) = C := by
    intro C
    let cords := (G.edgeFinset \ T).filter fun e ↦ e ∈ cycleEdges C
    let S := cords.attach.image fun e ↦
      (fcbCycle G (T : Set (Sym2 V)) hT
        (G.mem_edgeFinset.mp (Finset.mem_sdiff.mp (Finset.mem_filter.mp e.2).1).1)
        (by simpa using (Finset.mem_sdiff.mp (Finset.mem_filter.mp e.2).1).2)).toCycleSpace
    have hS_sub : S ⊆ F := by
      intro x hx
      simp only [S, Finset.mem_image, Finset.mem_attach, true_and, Subtype.exists] at hx
      rcases hx with ⟨e, he, rfl⟩
      simp only [F, fcbOfForest, Finset.mem_image, Finset.mem_attach, true_and, Subtype.exists]
      exact ⟨e, (Finset.mem_filter.mp he).1, rfl⟩
    have hinj : Function.Injective fun e : ↥cords ↦
        (fcbCycle G (T : Set (Sym2 V)) hT
          (G.mem_edgeFinset.mp (Finset.mem_sdiff.mp (Finset.mem_filter.mp e.2).1).1)
          (by simpa using (Finset.mem_sdiff.mp (Finset.mem_filter.mp e.2).1).2)).toCycleSpace := by
      intro e₁ e₂ heq
      have h1 := mem_fcbCycle_edges_self (T : Set (Sym2 V)) hT
        (G.mem_edgeFinset.mp (Finset.mem_sdiff.mp (Finset.mem_filter.mp e₁.2).1).1)
        (by simpa using (Finset.mem_sdiff.mp (Finset.mem_filter.mp e₁.2).1).2)
      have heq' := congrArg cycleEdges heq
      rw [cycleEdges_simpleCycle, cycleEdges_simpleCycle] at heq'
      have h2 := heq' ▸ h1
      rcases mem_fcbCycle_edges_iff (T : Set (Sym2 V)) hT _ _ h2 with h | h
      · exact Subtype.ext h
      · exact absurd (by simpa using h) (Finset.mem_sdiff.mp (Finset.mem_filter.mp e₁.2).1).2
    let C' := C + ∑ b ∈ S, b
    have hc'_sub_T : (cycleEdges C' : Set (Sym2 V)) ⊆ (T : Set (Sym2 V)) := by
      intro x hx
      have hxG : x ∈ G.edgeFinset := cycleEdges_subset_edgeFinset C' hx
      by_contra hxT
      have hxsdiff : x ∈ G.edgeFinset \ T := Finset.mem_sdiff.mpr ⟨hxG, by simpa using hxT⟩
      have hxS : x ∈ cycleEdges (∑ b ∈ S, b) ↔ x ∈ cycleEdges C := by
        have hs_eq : (∑ b ∈ S, b) = ∑ e ∈ cords.attach,
            (fcbCycle G (T : Set (Sym2 V)) hT
              (G.mem_edgeFinset.mp (Finset.mem_sdiff.mp (Finset.mem_filter.mp e.2).1).1)
              (by simpa using (Finset.mem_sdiff.mp
                (Finset.mem_filter.mp e.2).1).2)).toCycleSpace :=
          Finset.sum_image fun a _ b _ h ↦ hinj h
        have hmem_sum : ∀ {A : Finset ↥cords} {f : ↥cords → G.cycleSpace},
            (∀ y₁ ∈ A, ∀ y₂ ∈ A, y₁ ≠ y₂ → ¬(x ∈ cycleEdges (f y₁) ∧ x ∈ cycleEdges (f y₂))) →
            (x ∈ cycleEdges (∑ y ∈ A, f y) ↔ ∃ y ∈ A, x ∈ cycleEdges (f y)) := by
          intro A f hdisj
          induction A using Finset.induction_on with
          | empty => simp
          | @insert y A hy ih =>
            rw [Finset.sum_insert hy, cycleEdges_add, mem_symmDiff]
            have hdisjA : ∀ y₁ ∈ A, ∀ y₂ ∈ A, y₁ ≠ y₂ →
                ¬(x ∈ cycleEdges (f y₁) ∧ x ∈ cycleEdges (f y₂)) := fun y₁ hy₁ y₂ hy₂ hne ↦
              hdisj y₁ (mem_insert_of_mem hy₁) y₂ (mem_insert_of_mem hy₂) hne
            rw [ih hdisjA]
            constructor
            · rintro (⟨h1, _⟩ | ⟨⟨y', hy', hxy'⟩, _⟩)
              · exact ⟨y, mem_insert_self _ _, h1⟩
              · exact ⟨y', mem_insert_of_mem hy', hxy'⟩
            · rintro ⟨y', hy', hxy'⟩
              rw [Finset.mem_insert] at hy'
              rcases hy' with rfl | hy'
              · refine Or.inl ⟨hxy', fun ⟨y₂, hy₂, hxy₂⟩ ↦ ?_⟩
                exact hdisj y' (mem_insert_self _ _) y₂ (mem_insert_of_mem hy₂)
                  (fun h ↦ hy (h ▸ hy₂)) ⟨hxy', hxy₂⟩
              · refine Or.inr ⟨⟨y', hy', hxy'⟩, fun hxy ↦ ?_⟩
                exact hdisj y (mem_insert_self _ _) y' (mem_insert_of_mem hy')
                  (fun h ↦ hy (h.symm ▸ hy')) ⟨hxy, hxy'⟩
        rw [hs_eq, hmem_sum]
        · constructor
          · rintro ⟨e, _, hxe⟩
            rw [cycleEdges_simpleCycle] at hxe
            rcases mem_fcbCycle_edges_iff (T : Set (Sym2 V)) hT _ _ hxe with rfl | hmemT
            · exact (Finset.mem_filter.mp e.2).2
            · exact absurd hmemT hxT
          · intro hxC
            have he_cords : x ∈ cords := Finset.mem_filter.mpr ⟨hxsdiff, hxC⟩
            refine ⟨⟨x, he_cords⟩, Finset.mem_univ _, ?_⟩
            rw [cycleEdges_simpleCycle]
            exact mem_fcbCycle_edges_self (T : Set (Sym2 V)) hT _ _
        · intro y₁ _ y₂ _ hne ⟨hxy1, hxy2⟩
          rw [cycleEdges_simpleCycle] at hxy1 hxy2
          rcases mem_fcbCycle_edges_iff (T : Set (Sym2 V)) hT _ _ hxy1 with rfl | hmemT
          · rcases mem_fcbCycle_edges_iff (T : Set (Sym2 V)) hT _ _ hxy2 with heq | hmemT2
            · exact hne (Subtype.ext heq)
            · exact hxT hmemT2
          · exact hxT hmemT
      have hx_not_C' : x ∉ cycleEdges C' := by
        rw [cycleEdges_add, mem_symmDiff]
        by_cases hxC : x ∈ cycleEdges C
        · simp [hxC, hxS.mpr hxC]
        · simp [hxC, mt hxS.mp hxC]
      exact hx_not_C' hx
    have hC'_zero : C' = 0 := by
      by_contra hne
      obtain ⟨γ, hγ⟩ := exists_simpleCycle_subset_of_ne_zero hne
      obtain ⟨_, w, hw, hwe⟩ := γ.isSimpleCycleEdgeSet
      have hwT : ∀ e ∈ w.edges, e ∈ (fromEdgeSet (T : Set (Sym2 V))).edgeSet := fun e he ↦ by
        rw [edgeSet_fromEdgeSet]
        have heC' : e ∈ cycleEdges C' := hγ ((hwe e).mpr he)
        exact ⟨hc'_sub_T heC', G.not_isDiag_of_mem_edgeSet (cycleEdges_subset_edgeSet C' heC')⟩
      exact hT.2.1 (w.transfer _ hwT) (hw.transfer hwT)
    have hsum_eq : (∑ b ∈ S, b) = C := by
      have hc'_eq : C + ∑ b ∈ S, b = 0 := hC'_zero
      calc ∑ b ∈ S, b = 0 + ∑ b ∈ S, b := (zero_add _).symm
        _ = (C + C) + ∑ b ∈ S, b := by rw [zmod2_add_self C]
        _ = C + (C + ∑ b ∈ S, b) := add_assoc _ _ _
        _ = C := by rw [hc'_eq, add_zero]
    exact ⟨S, hS_sub, hsum_eq⟩
  have hspan_top : Submodule.span (ZMod 2) (F : Set G.cycleSpace) = ⊤ := by
    rw [Submodule.eq_top_iff']
    intro C
    obtain ⟨S, hS_sub, rfl⟩ := hspan_mem C
    exact Submodule.sum_mem _ fun b hb ↦ Submodule.subset_span (hS_sub hb)
  have hindep : LinearIndependent (ZMod 2) (Subtype.val : F → G.cycleSpace) := by
    let _ : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    have hle : Fintype.card F ≤ Module.finrank (ZMod 2) G.cycleSpace := by
      rw [Fintype.card_coe, fcbOfForest_card_eq T hT, finrank_cycleSpace]
    exact linearIndependent_of_top_le_span_of_card_le_finrank
      (by simpa [Subtype.range_coe_subtype] using hspan_top.ge) hle
  exact ⟨hindep, hspan_top⟩

/-- Expansion of a cycle `C` in a fundamental cycle basis `fcbOfForest G T hT` consists exactly
of the fundamental cycles whose chords lie in `cycleEdges C` (`def:FCB`). -/
theorem expand_fcbOfForest [Finite V] {G : SimpleGraph V} [Fintype G.edgeSet]
    (T : Finset (Sym2 V)) (hT : G.IsSpanningForest (T : Set (Sym2 V))) (C : G.cycleSpace) :
    expand (fcbOfForest G T hT) C =
      ((G.edgeFinset \ T).filter fun e ↦ e ∈ cycleEdges C).attach.image fun e ↦
        (fcbCycle G (T : Set (Sym2 V)) hT
          (G.mem_edgeFinset.mp (Finset.mem_sdiff.mp (Finset.mem_filter.mp e.2).1).1)
          (by simpa using (Finset.mem_sdiff.mp (Finset.mem_filter.mp e.2).1).2)).toCycleSpace := by
  classical
  have hB := fcbOfForest_isCycleBasis T hT
  let cords := (G.edgeFinset \ T).filter fun e ↦ e ∈ cycleEdges C
  let S := cords.attach.image fun e ↦
    (fcbCycle G (T : Set (Sym2 V)) hT
      (G.mem_edgeFinset.mp (Finset.mem_sdiff.mp (Finset.mem_filter.mp e.2).1).1)
      (by simpa using (Finset.mem_sdiff.mp (Finset.mem_filter.mp e.2).1).2)).toCycleSpace
  have hS_sub : S ⊆ fcbOfForest G T hT := by
    intro x hx
    simp only [S, Finset.mem_image, Finset.mem_attach, true_and, Subtype.exists] at hx
    rcases hx with ⟨e, he, rfl⟩
    simp only [fcbOfForest, Finset.mem_image, Finset.mem_attach, true_and, Subtype.exists]
    exact ⟨e, (Finset.mem_filter.mp he).1, rfl⟩
  have hsum_eq : (∑ b ∈ S, b) = C := by
    have hnot : ∀ b ∈ fcbOfForest G T hT, b ∈ expand (fcbOfForest G T hT) C ↔ b ∈ S := by
      intro b hb
      simp only [fcbOfForest, Finset.mem_image, Finset.mem_attach, true_and, Subtype.exists] at hb
      rcases hb with ⟨e, he, rfl⟩
      have he_self : e ∈ (fcbCycle G (T : Set (Sym2 V)) hT
          (G.mem_edgeFinset.mp (Finset.mem_sdiff.mp he).1)
          (by simpa using (Finset.mem_sdiff.mp he).2)).edges :=
        mem_fcbCycle_edges_self (T : Set (Sym2 V)) hT _ _
      have he_only : ∀ b' ∈ fcbOfForest G T hT, e ∈ cycleEdges b' →
          b' = (fcbCycle G (T : Set (Sym2 V)) hT
            (G.mem_edgeFinset.mp (Finset.mem_sdiff.mp he).1)
            (by simpa using (Finset.mem_sdiff.mp he).2)).toCycleSpace := by
        intro b' hb' hmem
        simp only [fcbOfForest, Finset.mem_image, Finset.mem_attach, true_and,
          Subtype.exists] at hb'
        rcases hb' with ⟨e', he', rfl⟩
        rw [cycleEdges_simpleCycle] at hmem
        rcases mem_fcbCycle_edges_iff (T : Set (Sym2 V)) hT _ _ hmem with rfl | hTmem
        · rfl
        · exact absurd (by simpa using hTmem) (Finset.mem_sdiff.mp he).2
      have hC_sum := sum_expand hB C
      have he_in_C : e ∈ cycleEdges C ↔
          (fcbCycle G (T : Set (Sym2 V)) hT
            (G.mem_edgeFinset.mp (Finset.mem_sdiff.mp he).1)
            (by simpa using (Finset.mem_sdiff.mp he).2)).toCycleSpace ∈
              expand (fcbOfForest G T hT) C := by
        have haux : ∀ A : Finset G.cycleSpace, A ⊆ fcbOfForest G T hT →
            (e ∈ cycleEdges (∑ x ∈ A, x) ↔
              (fcbCycle G (T : Set (Sym2 V)) hT
                (G.mem_edgeFinset.mp (Finset.mem_sdiff.mp he).1)
                (by simpa using (Finset.mem_sdiff.mp he).2)).toCycleSpace ∈ A) := by
          intro A hA
          induction A using Finset.induction_on with
          | empty => simp
          | @insert x A hxA ih =>
            have hA' : A ⊆ fcbOfForest G T hT := fun z hz ↦ hA (mem_insert_of_mem hz)
            have hxF : x ∈ fcbOfForest G T hT := hA (mem_insert_self _ _)
            rw [Finset.sum_insert hxA, cycleEdges_add, mem_symmDiff, ih hA', Finset.mem_insert]
            by_cases heq : x = (fcbCycle G (T : Set (Sym2 V)) hT
                (G.mem_edgeFinset.mp (Finset.mem_sdiff.mp he).1)
                (by simpa using (Finset.mem_sdiff.mp he).2)).toCycleSpace
            · subst heq
              rw [cycleEdges_simpleCycle]
              simp [he_self, hxA]
            · have hnex : e ∉ cycleEdges x := fun hmem ↦ heq (he_only x hxF hmem)
              simp [hnex, Ne.symm heq]
        have hres := haux (expand (fcbOfForest G T hT) C) (expand_subset hB C)
        rwa [hC_sum] at hres
      rw [← he_in_C]
      simp only [S, cords, Finset.mem_image, Finset.mem_attach, true_and, Subtype.exists,
        Finset.mem_filter]
      constructor
      · intro hxC; exact ⟨e, ⟨he, hxC⟩, rfl⟩
      · rintro ⟨e', ⟨he', hxC'⟩, heq⟩
        have h1 := mem_fcbCycle_edges_self (T : Set (Sym2 V)) hT
          (G.mem_edgeFinset.mp (Finset.mem_sdiff.mp he').1)
          (by simpa using (Finset.mem_sdiff.mp he').2)
        have heq' := congrArg cycleEdges heq
        rw [cycleEdges_simpleCycle, cycleEdges_simpleCycle] at heq'
        rcases mem_fcbCycle_edges_iff (T : Set (Sym2 V)) hT _ _ (heq' ▸ h1) with rfl | hTmem
        · exact hxC'
        · exact absurd (by simpa using hTmem) (Finset.mem_sdiff.mp he').2
    have hEq : expand (fcbOfForest G T hT) C = S := by
      ext b
      exact ⟨fun hb ↦ (hnot b (expand_subset hB C hb)).mp hb,
        fun hb ↦ (hnot b (hS_sub hb)).mpr hb⟩
    rw [← hEq, sum_expand hB C]
  exact expand_eq_of_subset_sum_eq hB hS_sub hsum_eq

/-- Every finite simple graph `G` admits a spanning forest and fundamental cycle basis. -/
theorem exists_isFCB (G : SimpleGraph V) [Fintype G.edgeSet] :
    ∃ T F, IsFCB G T F := by
  classical
  obtain ⟨B, hB⟩ := G.graphicMatroid.exists_isBase
  rw [G.graphicMatroid_isBase_iff_isSpanningForest] at hB
  have hBfin : B.Finite := Set.Finite.subset G.edgeFinset.finite_toSet
    (fun e he ↦ G.mem_edgeFinset.mpr (hB.1 he))
  let T : Finset (Sym2 V) := hBfin.toFinset
  have hT_coe : (T : Set (Sym2 V)) = B := hBfin.coe_toFinset
  have hT : G.IsSpanningForest (T : Set (Sym2 V)) := hT_coe ▸ hB
  exact ⟨T, fcbOfForest G T hT, hT, rfl⟩

/-- Every finite simple graph `G` admits a cycle basis. -/
theorem exists_isCycleBasis [Finite V] (G : SimpleGraph V) [Fintype G.edgeSet] :
    ∃ B : Finset G.cycleSpace, IsCycleBasis G B := by
  obtain ⟨T, F, hT, rfl⟩ := exists_isFCB G
  exact ⟨fcbOfForest G T hT, fcbOfForest_isCycleBasis T hT⟩

end FundamentalCycleBasis

section MCBAndRelevant

variable {V : Type*} [DecidableEq V]

/-- Total cost (sum of cycle lengths) of a finite collection of cycles. -/
def cycleSetCost {G : SimpleGraph V} [Fintype G.edgeSet] (S : Finset G.cycleSpace) : ℕ :=
  ∑ b ∈ S, cycleLength b

lemma cycleSetCost_def {G : SimpleGraph V} [Fintype G.edgeSet] (S : Finset G.cycleSpace) :
    cycleSetCost S = ∑ b ∈ S, cycleLength b := rfl

lemma cycleSetCost_erase_insert {G : SimpleGraph V} [Fintype G.edgeSet]
    {S : Finset G.cycleSpace} {B C : G.cycleSpace} (hB : B ∈ S) (hC : C ∉ S.erase B) :
    cycleSetCost (insert C (S.erase B)) + cycleLength B = cycleSetCost S + cycleLength C := by
  rw [cycleSetCost_def, cycleSetCost_def, Finset.sum_insert hC]
  have hs := Finset.add_sum_erase S cycleLength hB
  omega

/-- A *minimum cycle basis* (MCB) of `G` is a cycle basis minimizing `cycleSetCost`. -/
def IsMCB (G : SimpleGraph V) [Fintype G.edgeSet] (M : Finset G.cycleSpace) : Prop :=
  IsCycleBasis G M ∧ ∀ B : Finset G.cycleSpace, IsCycleBasis G B → cycleSetCost M ≤ cycleSetCost B

lemma isMCB_def {G : SimpleGraph V} [Fintype G.edgeSet] (M : Finset G.cycleSpace) :
    IsMCB G M ↔
      IsCycleBasis G M ∧ ∀ B : Finset G.cycleSpace, IsCycleBasis G B →
        cycleSetCost M ≤ cycleSetCost B := Iff.rfl

/-- Existence of a minimum cycle basis for any finite simple graph `G`. -/
theorem exists_isMCB [Finite V] (G : SimpleGraph V) [Fintype G.edgeSet] :
    ∃ M : Finset G.cycleSpace, IsMCB G M := by
  classical
  let _ : Fintype V := Fintype.ofFinite V
  let bases : Finset (Finset G.cycleSpace) := Finset.univ.filter (IsCycleBasis G)
  obtain ⟨B₀, hB₀⟩ := exists_isCycleBasis G
  have hne : bases.Nonempty := ⟨B₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hB₀⟩⟩
  obtain ⟨M, hM, hmin⟩ := bases.exists_min_image cycleSetCost hne
  exact ⟨M, (Finset.mem_filter.mp hM).2, fun B hB ↦
    hmin B (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hB⟩)⟩

/-- **Basis Exchange Lemma (`Lem:Bas_Ex`)**: replacing `B ∈ expand B₀ C` with `C` in a cycle
basis `B₀` yields a new cycle basis `(B₀.erase B) ∪ {C}` (i.e. `insert C (B₀.erase B)`). -/
theorem basisExchange [Finite V] {G : SimpleGraph V} [Fintype G.edgeSet]
    {B₀ : Finset G.cycleSpace} (hB₀ : IsCycleBasis G B₀) {C B : G.cycleSpace}
    (hBC : B ∈ expand B₀ C) : IsCycleBasis G (insert C (B₀.erase B)) := by
  let _ : Fintype V := Fintype.ofFinite V
  have hBmem : B ∈ B₀ := expand_subset hB₀ C hBC
  have hC_not_mem : C ∉ B₀.erase B := by
    intro hCmem
    have hExp : expand B₀ C = {C} := expand_mem hB₀ (Finset.mem_of_mem_erase hCmem)
    rw [hExp, Finset.mem_singleton] at hBC
    exact (Finset.mem_erase.mp hCmem).1 hBC.symm
  have hB_span : B ∈ Submodule.span (ZMod 2) ((insert C (B₀.erase B) : Finset G.cycleSpace) :
      Set G.cycleSpace) := by
    have hsumC : (∑ x ∈ expand B₀ C, x) = C := sum_expand hB₀ C
    rw [← Finset.add_sum_erase _ _ hBC] at hsumC
    have hB_eq : B = C + ∑ x ∈ (expand B₀ C).erase B, x := by
      calc B = B + (C + C) := by rw [zmod2_add_self, add_zero]
        _ = B + ((B + ∑ x ∈ (expand B₀ C).erase B, x) + C) := by rw [hsumC, add_comm C]
        _ = (B + B) + (C + ∑ x ∈ (expand B₀ C).erase B, x) := by abel
        _ = C + ∑ x ∈ (expand B₀ C).erase B, x := by rw [zmod2_add_self, zero_add]
    have hmem_span : C + ∑ x ∈ (expand B₀ C).erase B, x ∈
        Submodule.span (ZMod 2) ((insert C (B₀.erase B) : Finset G.cycleSpace) :
          Set G.cycleSpace) := by
      refine Submodule.add_mem _ (Submodule.subset_span (by simp)) ?_
      refine Submodule.sum_mem _ fun x hx ↦ Submodule.subset_span ?_
      rcases Finset.mem_erase.mp hx with ⟨hne, hx_exp⟩
      exact Finset.mem_coe.mpr (Finset.mem_insert_of_mem
        (Finset.mem_erase.mpr ⟨hne, expand_subset hB₀ C hx_exp⟩))
    rwa [← hB_eq] at hmem_span
  have hspan_top : Submodule.span (ZMod 2)
      ((insert C (B₀.erase B) : Finset G.cycleSpace) : Set G.cycleSpace) = ⊤ := by
    rw [Submodule.eq_top_iff']
    intro v
    have hv : v ∈ Submodule.span (ZMod 2) (B₀ : Set G.cycleSpace) := hB₀.2 ▸ Submodule.mem_top
    refine Submodule.span_le.mpr (fun x hx ↦ ?_) hv
    by_cases hxB : x = B
    · exact hxB ▸ hB_span
    · exact Submodule.subset_span (Finset.mem_coe.mpr
        (Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨hxB, hx⟩)))
  let _ : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hcard : (insert C (B₀.erase B)).card = G.cyclomaticNumber := by
    rw [Finset.card_insert_of_notMem hC_not_mem, Finset.card_erase_of_mem hBmem]
    have h1 := hB₀.card_eq_cyclomaticNumber
    have hpos : 0 < B₀.card := Finset.card_pos.mpr ⟨B, hBmem⟩
    omega
  refine ⟨?_, hspan_top⟩
  refine linearIndependent_of_top_le_span_of_card_le_finrank ?_ ?_
  · rw [Subtype.range_coe_subtype]
    exact hspan_top.ge
  · rw [Fintype.card_coe, hcard, finrank_cycleSpace]

/-- The set of *relevant cycles* (`def:rel`): the union of all minimum cycle bases of `G`. -/
noncomputable def RelevantCycles (G : SimpleGraph V) [Finite V] [Fintype G.edgeSet] :
    Finset G.cycleSpace := by
  classical
  let _ : Fintype V := Fintype.ofFinite V
  exact Finset.univ.filter fun C ↦ ∃ M : Finset G.cycleSpace, IsMCB G M ∧ C ∈ M

@[simp]
lemma mem_relevantCycles_iff [Finite V] {G : SimpleGraph V} [Fintype G.edgeSet]
    {C : G.cycleSpace} :
    C ∈ RelevantCycles G ↔ ∃ M : Finset G.cycleSpace, IsMCB G M ∧ C ∈ M := by
  classical
  dsimp only [RelevantCycles]
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]

/-- Every element of a minimum cycle basis is a unoriented simple cycle. -/
theorem IsMCB.exists_simpleCycle [Finite V] {G : SimpleGraph V} [Fintype G.edgeSet]
    {M : Finset G.cycleSpace} (hM : IsMCB G M) {B : G.cycleSpace} (hBM : B ∈ M) :
    ∃ γ : SimpleCycle G, γ.toCycleSpace = B := by
  have hBne : B ≠ 0 := by
    intro h0
    have := hM.1.1.ne_zero ⟨B, hBM⟩
    exact this h0
  obtain ⟨Γ, hdj, hsum, hlen⟩ := exists_finset_simpleCycle_sum_eq B
  have hΓne : Γ.Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    subst hemp
    simp at hsum
    exact hBne hsum.symm
  have hB_mem_one : ∃ γ ∈ Γ, B ∈ expand M γ.toCycleSpace := by
    by_contra hnone
    push Not at hnone
    have hsub : ∀ γ ∈ Γ, expand M γ.toCycleSpace ⊆ M.erase B := fun γ hγ x hx ↦
      Finset.mem_erase.mpr ⟨fun heq ↦ hnone γ hγ (heq ▸ hx), expand_subset hM.1 γ.toCycleSpace hx⟩
    have hB_exp : expand M B ⊆ M.erase B := by
      have h := mem_expand_sum_mem_biUnion hM.1 Γ SimpleCycle.toCycleSpace
      rw [hsum] at h
      exact h.trans (Finset.biUnion_subset.mpr fun γ hγ ↦ hsub γ hγ)
    have hB_in : B ∈ expand M B := by rw [expand_mem hM.1 hBM]; simp
    exact (Finset.mem_erase.mp (hB_exp hB_in)).1 rfl
  obtain ⟨γ, hγΓ, hB_in_γ⟩ := hB_mem_one
  have hlen_le : γ.length ≤ cycleLength B := by
    rw [← hlen]
    exact Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) hγΓ
  have hbasis' : IsCycleBasis G (insert γ.toCycleSpace (M.erase B)) :=
    basisExchange hM.1 hB_in_γ
  have hcost : cycleSetCost M ≤ cycleSetCost (insert γ.toCycleSpace (M.erase B)) :=
    hM.2 _ hbasis'
  by_cases hnot : γ.toCycleSpace ∈ M.erase B
  · have hmem : B ∈ expand M γ.toCycleSpace := hB_in_γ
    rw [expand_mem hM.1 (Finset.mem_of_mem_erase hnot), Finset.mem_singleton] at hmem
    exact absurd hmem.symm (Finset.mem_erase.mp hnot).1
  · have hcost_eq := cycleSetCost_erase_insert hBM hnot
    rw [cycleLength_simpleCycle] at hcost_eq
    have hge : cycleLength B ≤ γ.length := by omega
    have hγlen_eq : γ.length = cycleLength B := le_antisymm hlen_le hge
    have hrest_zero : ∑ δ ∈ Γ.erase γ, δ.length = 0 := by
      rw [← Finset.add_sum_erase _ _ hγΓ] at hlen
      omega
    have hΓ_sub : Γ.erase γ = ∅ := by
      by_contra hne
      obtain ⟨δ, hδ⟩ := Finset.nonempty_iff_ne_empty.mpr hne
      have h3 : 3 ≤ δ.length := δ.three_le_length
      have hle : δ.length ≤ ∑ x ∈ Γ.erase γ, x.length :=
        Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) hδ
      omega
    have hΓ_eq : Γ = {γ} := by
      ext x
      constructor
      · intro hx
        by_contra hxγ
        rw [Finset.mem_singleton] at hxγ
        have : x ∈ Γ.erase γ := Finset.mem_erase.mpr ⟨hxγ, hx⟩
        rw [hΓ_sub] at this
        exact Finset.notMem_empty _ this
      · intro hx
        rw [Finset.mem_singleton.mp hx]
        exact hγΓ
    rw [hΓ_eq, Finset.sum_singleton] at hsum
    exact ⟨γ, hsum⟩

/-- Every relevant cycle is an unoriented simple cycle. -/
theorem RelevantCycles.exists_simpleCycle [Finite V] {G : SimpleGraph V} [Fintype G.edgeSet]
    {C : G.cycleSpace} (hC : C ∈ RelevantCycles G) :
    ∃ γ : SimpleCycle G, γ.toCycleSpace = C := by
  obtain ⟨M, hM, hCM⟩ := mem_relevantCycles_iff.mp hC
  exact hM.exists_simpleCycle hCM

/-- **Relevance Criterion (`Lem:Relevant_MCB_Test`)**: for any cycle `C : G.cycleSpace` and MCB
`M`:
1. Every cycle `B ∈ expand M C` has `cycleLength B ≤ cycleLength C`.
2. For `C ≠ 0`, `C ∈ RelevantCycles G` iff `∃ B ∈ expand M C, cycleLength B = cycleLength C`;
   moreover, replacing any such `B` with `C` in `M` yields another MCB. -/
theorem relevant_mcb_test [Finite V] {G : SimpleGraph V} [Fintype G.edgeSet]
    {M : Finset G.cycleSpace} (hM : IsMCB G M) (C : G.cycleSpace) :
    (∀ B ∈ expand M C, cycleLength B ≤ cycleLength C) ∧
      ((C ≠ 0 → (C ∈ RelevantCycles G ↔ ∃ B ∈ expand M C, cycleLength B = cycleLength C)) ∧
        ∀ B ∈ expand M C, cycleLength B = cycleLength C →
          IsMCB G (insert C (M.erase B))) := by
  have h1 : ∀ B ∈ expand M C, cycleLength B ≤ cycleLength C := by
    intro B hBC
    have hbasis' := basisExchange hM.1 hBC
    have hcost := hM.2 _ hbasis'
    have hnot : C ∉ M.erase B := by
      intro hCmem
      rw [expand_mem hM.1 (Finset.mem_of_mem_erase hCmem), Finset.mem_singleton] at hBC
      exact (Finset.mem_erase.mp hCmem).1 hBC.symm
    have hce := cycleSetCost_erase_insert (expand_subset hM.1 C hBC) hnot
    omega
  have hswap : ∀ B ∈ expand M C, cycleLength B = cycleLength C →
      IsMCB G (insert C (M.erase B)) := by
    intro B hBC hlen
    have hbasis' := basisExchange hM.1 hBC
    have hnot : C ∉ M.erase B := by
      intro hCmem
      rw [expand_mem hM.1 (Finset.mem_of_mem_erase hCmem), Finset.mem_singleton] at hBC
      exact (Finset.mem_erase.mp hCmem).1 hBC.symm
    have hce := cycleSetCost_erase_insert (expand_subset hM.1 C hBC) hnot
    refine ⟨hbasis', fun B' hB' ↦ ?_⟩
    have hle := hM.2 B' hB'
    omega
  refine ⟨h1, ⟨fun hC0 ↦ ?_, hswap⟩⟩
  constructor
  · intro hCrel
    obtain ⟨M', hM', hCM'⟩ := mem_relevantCycles_iff.mp hCrel
    have hExpC : expand M' C = {C} := expand_mem hM'.1 hCM'
    have hC_in_biUnion : C ∈ (expand M C).biUnion (fun B ↦ expand M' B) := by
      have hsub := mem_expand_sum_mem_biUnion hM'.1 (expand M C) id
      simp only [id_eq] at hsub
      rw [sum_expand hM.1 C, hExpC] at hsub
      exact hsub (Finset.mem_singleton_self C)
    obtain ⟨B, hBM, hCB⟩ := Finset.mem_biUnion.mp hC_in_biUnion
    refine ⟨B, hBM, le_antisymm (h1 B hBM) ?_⟩
    by_cases hB_in : B ∈ M'.erase C
    · rw [expand_mem hM'.1 (Finset.mem_of_mem_erase hB_in), Finset.mem_singleton] at hCB
      exact absurd hCB.symm (Finset.mem_erase.mp hB_in).1
    · have hbasis' := basisExchange hM'.1 hCB
      have hcost := hM'.2 _ hbasis'
      have hce := cycleSetCost_erase_insert hCM' hB_in
      omega
  · rintro ⟨B, hBC, hlen⟩
    exact mem_relevantCycles_iff.mpr ⟨insert C (M.erase B), hswap B hBC hlen,
      Finset.mem_insert_self _ _⟩

/-- **Irreducible relevance (`def:rel_2`)**: `C : G.cycleSpace` is not a sum of strictly shorter
cycles. Note that `0` fails this because `0 = ∑ x ∈ ∅, x` where vacuously every `x ∈ ∅` has
`cycleLength x < 0`. -/
def IsIrreduciblyRelevant (G : SimpleGraph V) [Fintype G.edgeSet] (C : G.cycleSpace) : Prop :=
  ¬ ∃ S : Finset G.cycleSpace, (∀ x ∈ S, cycleLength x < cycleLength C) ∧ (∑ x ∈ S, x) = C

lemma isIrreduciblyRelevant_def {G : SimpleGraph V} [Fintype G.edgeSet] (C : G.cycleSpace) :
    IsIrreduciblyRelevant G C ↔
      ¬ ∃ S : Finset G.cycleSpace, (∀ x ∈ S, cycleLength x < cycleLength C) ∧ (∑ x ∈ S, x) = C :=
  Iff.rfl

lemma not_isIrreduciblyRelevant_zero {G : SimpleGraph V} [Fintype G.edgeSet] :
    ¬ IsIrreduciblyRelevant G (0 : G.cycleSpace) := by
  intro h
  exact h ⟨∅, by simp, by simp⟩

lemma RelevantCycles.ne_zero [Finite V] {G : SimpleGraph V} [Fintype G.edgeSet]
    {C : G.cycleSpace} (hC : C ∈ RelevantCycles G) : C ≠ 0 := by
  obtain ⟨γ, rfl⟩ := RelevantCycles.exists_simpleCycle hC
  exact γ.toCycleSpace_ne_zero

/-- **Equivalence of relevance definitions (`cor:rel_def_eq`)**: `def:rel` is equivalent to
`def:rel_2`. -/
theorem mem_relevantCycles_iff_isIrreduciblyRelevant [Finite V] {G : SimpleGraph V}
    [Fintype G.edgeSet] (C : G.cycleSpace) :
    C ∈ RelevantCycles G ↔ IsIrreduciblyRelevant G C := by
  by_cases hC0 : C = 0
  · subst hC0
    exact ⟨fun h ↦ absurd rfl (RelevantCycles.ne_zero h),
      fun h ↦ absurd h not_isIrreduciblyRelevant_zero⟩
  obtain ⟨M, hM⟩ := exists_isMCB G
  have htest := relevant_mcb_test hM C
  constructor
  · intro hCrel ⟨S, hSlt, hSsum⟩
    obtain ⟨B, hBM, hBlen⟩ := (htest.2.1 hC0).mp hCrel
    have hExp_sub : expand M C ⊆ S.biUnion (fun x ↦ expand M x) := by
      rw [← hSsum]
      exact mem_expand_sum_mem_biUnion hM.1 S id
    obtain ⟨x, hxS, hBx⟩ := Finset.mem_biUnion.mp (hExp_sub hBM)
    have hle := (relevant_mcb_test hM x).1 B hBx
    have hlt := hSlt x hxS
    omega
  · intro hIrr
    rw [htest.2.1 hC0]
    by_contra hnone
    push Not at hnone
    exact hIrr ⟨expand M C, fun B hB ↦
      lt_of_le_of_ne (htest.1 B hB) (hnone B hB), sum_expand hM.1 C⟩

/-- Equal-length cycles that differ by a sum of strictly shorter cycles share relevance
(Section 2.2, `lem` at L1037). -/
theorem mem_relevantCycles_iff_of_add_shorter [Finite V] {G : SimpleGraph V} [Fintype G.edgeSet]
    {C₁ C₂ : G.cycleSpace} (hlen : cycleLength C₁ = cycleLength C₂) (S : Finset G.cycleSpace)
    (hSlt : ∀ x ∈ S, cycleLength x < cycleLength C₁) (hEq : C₁ = C₂ + ∑ x ∈ S, x) :
    C₁ ∈ RelevantCycles G ↔ C₂ ∈ RelevantCycles G := by
  rw [mem_relevantCycles_iff_isIrreduciblyRelevant,
    mem_relevantCycles_iff_isIrreduciblyRelevant]
  have hf : ∀ {A B : G.cycleSpace} {T : Finset G.cycleSpace},
      cycleLength A = cycleLength B →
      (∀ x ∈ T, cycleLength x < cycleLength A) →
      A = B + ∑ x ∈ T, x →
      ¬ IsIrreduciblyRelevant G B → ¬ IsIrreduciblyRelevant G A := by
    intro A B T hlenAB hTlt hAB hnotB
    simp only [isIrreduciblyRelevant_def, not_not] at hnotB ⊢
    obtain ⟨U, hUlt, hUsum⟩ := hnotB
    refine ⟨symmDiff T U, fun x hx ↦ ?_, ?_⟩
    · rcases mem_symmDiff.mp hx with ⟨hT, _⟩ | ⟨hU, _⟩
      · exact hTlt x hT
      · exact hlenAB ▸ hUlt x hU
    · rw [sum_symmDiff_zmod2, hUsum, add_comm, ← hAB]
  refine ⟨fun h1 ↦ by_contra fun hnot2 ↦ hf hlen hSlt hEq hnot2 h1,
    fun h2 ↦ by_contra fun hnot1 ↦ hf hlen.symm (fun x hx ↦ hlen ▸ hSlt x hx) ?_ hnot1 h2⟩
  calc C₂ = C₂ + ((∑ x ∈ S, x) + ∑ x ∈ S, x) := by rw [zmod2_add_self, add_zero]
    _ = (C₂ + ∑ x ∈ S, x) + ∑ x ∈ S, x := (add_assoc _ _ _).symm
    _ = C₁ + ∑ x ∈ S, x := by rw [← hEq]

private noncomputable def walkModTwoVec {G : SimpleGraph V} [Fintype G.edgeSet] :
    ∀ {a b : V}, G.Walk a b → (G.edgeFinset → ZMod 2)
  | _, _, .nil => 0
  | a, _, .cons (v := b) h q =>
      Pi.single ⟨s(a, b), G.mem_edgeFinset.mpr h⟩ 1 + walkModTwoVec q

private lemma modTwoBoundary_walkModTwoVec {G : SimpleGraph V} [Fintype G.edgeSet]
    {a b : V} (p : G.Walk a b) :
    G.modTwoBoundary (walkModTwoVec p) = Pi.single a (1 : ZMod 2) + Pi.single b 1 := by
  induction p with
  | nil =>
    ext v
    simp only [walkModTwoVec, map_zero, Pi.zero_apply, Pi.add_apply, Pi.single_apply]
    split_ifs <;> simp [CharTwo.add_self_eq_zero]
  | @cons x y z h q ih =>
    rw [walkModTwoVec, map_add, ih]
    have hsingle : G.modTwoBoundary (Pi.single ⟨s(x, y), G.mem_edgeFinset.mpr h⟩ 1) =
        Pi.single x (1 : ZMod 2) + Pi.single y 1 := by
      ext v
      simp only [modTwoBoundary_apply, Pi.add_apply, Pi.single_apply]
      have hs : (∑ e : G.edgeFinset,
          if v ∈ e.1 then (if e = ⟨s(x, y), G.mem_edgeFinset.mpr h⟩ then (1 : ZMod 2) else 0)
          else 0) = if v ∈ s(x, y) then 1 else 0 := by
        rw [Finset.sum_eq_single ⟨s(x, y), G.mem_edgeFinset.mpr h⟩]
        · simp
        · intro e _ hne; simp [hne]
        · intro hnot; exact absurd (Finset.mem_univ _) hnot
      rw [hs]
      by_cases hvx : v = x <;> by_cases hvy : v = y
      · exact absurd (hvx.symm.trans hvy) h.ne
      · simp [hvx, h.ne, Sym2.mem_iff]
      · simp [hvy, h.ne.symm, Sym2.mem_iff]
      · simp [hvx, hvy, Sym2.mem_iff]
    rw [hsingle]
    ext v
    simp only [Pi.add_apply, Pi.single_apply]
    by_cases hvy : v = y
    · subst hvy
      simp only [↓reduceIte]
      rw [add_assoc (if v = x then (1 : ZMod 2) else 0) 1 _,
        ← add_assoc (1 : ZMod 2) 1 _, CharTwo.add_self_eq_zero, zero_add]
    · simp [hvy]

private lemma walkModTwoVec_apply_of_isTrail {G : SimpleGraph V} [Fintype G.edgeSet]
    {a b : V} {p : G.Walk a b} (hp : p.IsTrail) (e : G.edgeFinset) :
    walkModTwoVec p e = if e.1 ∈ p.edges then 1 else 0 := by
  induction p with
  | nil => simp [walkModTwoVec]
  | @cons x y z h q ih =>
    rcases (Walk.isTrail_cons h q).mp hp with ⟨hq, hnot⟩
    rw [walkModTwoVec, Pi.add_apply, ih hq, Pi.single_apply]
    simp only [Walk.edges_cons, List.mem_cons]
    by_cases he : e = ⟨s(x, y), G.mem_edgeFinset.mpr h⟩
    · subst he
      simp [hnot]
    · have hne : e.1 ≠ s(x, y) := fun hval ↦ he (Subtype.ext hval)
      simp [he, hne]

/-- **Vismara's Shortest-Path Lemma (`lem:shortest_paths`)**: every path `p` contained in a
relevant cycle `γ` of length at most `γ.length / 2` (i.e. `2 * p.length ≤ γ.length`) is a
shortest path in `G`. -/
theorem shortest_path_of_le_half_length [Finite V] {G : SimpleGraph V} [Fintype G.edgeSet]
    {γ : SimpleCycle G} (hγ : γ.toCycleSpace ∈ RelevantCycles G) {u v : V} (p : G.Walk u v)
    (hp : p.IsPath) (hpSub : ∀ e ∈ p.edges, e ∈ γ.edges) (hlen : 2 * p.length ≤ γ.length) :
    p.length = G.dist u v := by
  by_contra hne
  have hle_dist : G.dist u v ≤ p.length := G.dist_le p
  have hlt_dist : G.dist u v < p.length := lt_of_le_of_ne hle_dist (Ne.symm hne)
  obtain ⟨q₀, hq₀len⟩ := p.reachable.exists_walk_length_eq_dist
  let q : G.Walk u v := q₀.toPath.1
  have hqPath : q.IsPath := q₀.toPath.2
  have hqlen : q.length = G.dist u v :=
    le_antisymm ((q₀.length_bypass_le_length).trans_eq hq₀len) (G.dist_le q)
  let vp := walkModTwoVec p
  let vq := walkModTwoVec q
  let ce : G.cycleSpace := ⟨vp + vq, by
    rw [mem_cycleSpace_iff_modTwoBoundary, map_add,
      modTwoBoundary_walkModTwoVec p, modTwoBoundary_walkModTwoVec q]
    exact zmod2_add_self _⟩
  let c' : G.cycleSpace := γ.toCycleSpace + ce
  have hce_sub : cycleEdges ce ⊆ p.edges.toFinset ∪ q.edges.toFinset := by
    intro e he
    obtain ⟨heG, h1⟩ := mem_cycleEdges_iff.mp he
    have hvp := walkModTwoVec_apply_of_isTrail hp.isTrail ⟨e, heG⟩
    have hvq := walkModTwoVec_apply_of_isTrail hqPath.isTrail ⟨e, heG⟩
    change vp ⟨e, heG⟩ + vq ⟨e, heG⟩ = 1 at h1
    dsimp only [vp, vq] at h1
    rw [hvp, hvq] at h1
    simp only [Finset.mem_union, List.mem_toFinset]
    by_cases hep : e ∈ p.edges <;> by_cases heq : e ∈ q.edges
    · simp only [hep, heq, ↓reduceIte] at h1
      exact absurd h1 (by decide)
    · exact Or.inl hep
    · exact Or.inr heq
    · simp [hep, heq] at h1
  have hce_len : cycleLength ce < γ.length := by
    have h1 : cycleLength ce ≤ (p.edges.toFinset ∪ q.edges.toFinset).card :=
      Finset.card_le_card hce_sub
    have h2 : (p.edges.toFinset ∪ q.edges.toFinset).card ≤
        p.edges.toFinset.card + q.edges.toFinset.card := Finset.card_union_le _ _
    have hp_card : p.edges.toFinset.card = p.length := by
      rw [List.toFinset_card_of_nodup hp.isTrail.edges_nodup, Walk.length_edges]
    have hq_card : q.edges.toFinset.card = q.length := by
      rw [List.toFinset_card_of_nodup hqPath.isTrail.edges_nodup, Walk.length_edges]
    omega
  have hc'_sub : cycleEdges c' ⊆ (γ.edges \ p.edges.toFinset) ∪ q.edges.toFinset := by
    intro e he
    obtain ⟨heG, h1⟩ := mem_cycleEdges_iff.mp he
    have hvp := walkModTwoVec_apply_of_isTrail hp.isTrail ⟨e, heG⟩
    have hvq := walkModTwoVec_apply_of_isTrail hqPath.isTrail ⟨e, heG⟩
    change (γ.toCycleSpace : G.edgeFinset → ZMod 2) ⟨e, heG⟩ + (vp ⟨e, heG⟩ + vq ⟨e, heG⟩) = 1
      at h1
    dsimp only [vp, vq] at h1
    rw [SimpleCycle.toCycleSpace_apply, hvp, hvq] at h1
    simp only [Finset.mem_union, Finset.mem_sdiff, List.mem_toFinset]
    by_cases heγ : e ∈ γ.edges <;> by_cases hep : e ∈ p.edges <;> by_cases heq : e ∈ q.edges
    · exact Or.inr heq
    · simp only [heγ, hep, heq, ↓reduceIte, add_zero] at h1
      exact absurd h1 (by decide)
    · exact Or.inr heq
    · exact Or.inl ⟨heγ, hep⟩
    · exact absurd (hpSub e hep) heγ
    · exact absurd (hpSub e hep) heγ
    · exact Or.inr heq
    · simp [heγ, hep, heq] at h1
  have hc'_len : cycleLength c' < γ.length := by
    have h1 : cycleLength c' ≤ ((γ.edges \ p.edges.toFinset) ∪ q.edges.toFinset).card :=
      Finset.card_le_card hc'_sub
    have h2 : ((γ.edges \ p.edges.toFinset) ∪ q.edges.toFinset).card ≤
        (γ.edges \ p.edges.toFinset).card + q.edges.toFinset.card := Finset.card_union_le _ _
    have hp_sub' : p.edges.toFinset ⊆ γ.edges := fun e he ↦ hpSub e (List.mem_toFinset.mp he)
    have hsdiff : (γ.edges \ p.edges.toFinset).card + p.edges.toFinset.card = γ.edges.card :=
      Finset.card_sdiff_add_card_eq_card hp_sub'
    have hp_card : p.edges.toFinset.card = p.length := by
      rw [List.toFinset_card_of_nodup hp.isTrail.edges_nodup, Walk.length_edges]
    have hq_card : q.edges.toFinset.card = q.length := by
      rw [List.toFinset_card_of_nodup hqPath.isTrail.edges_nodup, Walk.length_edges]
    rw [← SimpleCycle.length_def] at hsdiff
    omega
  obtain ⟨Γ₁, _, hsum₁, hlen₁⟩ := exists_finset_simpleCycle_sum_eq ce
  obtain ⟨Γ₂, _, hsum₂, hlen₂⟩ := exists_finset_simpleCycle_sum_eq c'
  let Γ := symmDiff Γ₁ Γ₂
  have hS : (∑ x ∈ Γ.image SimpleCycle.toCycleSpace, x) = γ.toCycleSpace := by
    rw [Finset.sum_image (fun _ _ _ _ h ↦ SimpleCycle.toCycleSpace_injective h),
      sum_symmDiff_zmod2, hsum₁, hsum₂]
    simp only [c']
    rw [add_comm γ.toCycleSpace ce, ← add_assoc, zmod2_add_self, zero_add]
  have hSlt : ∀ x ∈ Γ.image SimpleCycle.toCycleSpace,
      cycleLength x < cycleLength γ.toCycleSpace := by
    intro x hx
    rw [Finset.mem_image] at hx
    rcases hx with ⟨δ, hδ, rfl⟩
    rw [cycleLength_simpleCycle, cycleLength_simpleCycle]
    rcases mem_symmDiff.mp hδ with ⟨h1, _⟩ | ⟨h2, _⟩
    · have hle : δ.length ≤ ∑ a ∈ Γ₁, a.length :=
        Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) h1
      omega
    · have hle : δ.length ≤ ∑ a ∈ Γ₂, a.length :=
        Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) h2
      omega
  have hirr := (mem_relevantCycles_iff_isIrreduciblyRelevant γ.toCycleSpace).mp hγ
  exact hirr ⟨Γ.image SimpleCycle.toCycleSpace, hSlt, hS⟩

end MCBAndRelevant

section BackgroundRelations

variable {V : Type*} [DecidableEq V]

/-- **Gleiss Interchangeability (`def:intchg`, Ref. [gleissInterchangeability2000])**: two
relevant cycles `C₁, C₂ ∈ RelevantCycles G` of equal length are *interchangeable* if there exists
`X ⊆ RelevantCycles G` (`C₁, C₂ ∉ X`) such that `X ∪ {C₂}` is linearly independent,
`C₁ = C₂ + ∑ C' ∈ X, C'`, and `∀ C' ∈ X, cycleLength C' ≤ cycleLength C₁`. -/
def GleissInterchangeable [Finite V] (G : SimpleGraph V) [Fintype G.edgeSet]
    (C₁ C₂ : G.cycleSpace) : Prop :=
  C₁ ∈ RelevantCycles G ∧ C₂ ∈ RelevantCycles G ∧ cycleLength C₁ = cycleLength C₂ ∧
    ∃ X : Finset G.cycleSpace,
      X ⊆ RelevantCycles G ∧ C₁ ∉ X ∧ C₂ ∉ X ∧
      LinearIndependent (ZMod 2)
        (Subtype.val : ↥(insert C₂ X) → G.cycleSpace) ∧
      C₁ = C₂ + ∑ C' ∈ X, C' ∧
      ∀ C' ∈ X, cycleLength C' ≤ cycleLength C₁

lemma gleissInterchangeable_def [Finite V] {G : SimpleGraph V} [Fintype G.edgeSet]
    (C₁ C₂ : G.cycleSpace) :
    GleissInterchangeable G C₁ C₂ ↔
      C₁ ∈ RelevantCycles G ∧ C₂ ∈ RelevantCycles G ∧ cycleLength C₁ = cycleLength C₂ ∧
      ∃ X : Finset G.cycleSpace,
        X ⊆ RelevantCycles G ∧ C₁ ∉ X ∧ C₂ ∉ X ∧
        LinearIndependent (ZMod 2)
          (Subtype.val : ↥(insert C₂ X) → G.cycleSpace) ∧
        C₁ = C₂ + ∑ C' ∈ X, C' ∧
        ∀ C' ∈ X, cycleLength C' ≤ cycleLength C₁ := Iff.rfl

/-- **Kolodzik URF-pair-relation (`def:URF_Relation`, Ref. [kolodzikUnique2012])**: two equal-length
relevant cycles `C₁, C₂ ∈ RelevantCycles G` are *URF-pair-related* if they share at least one
common edge and differ by a sum of strictly shorter cycles. -/
def URFPairRelated [Finite V] (G : SimpleGraph V) [Fintype G.edgeSet]
    (C₁ C₂ : G.cycleSpace) : Prop :=
  C₁ ∈ RelevantCycles G ∧ C₂ ∈ RelevantCycles G ∧ cycleLength C₁ = cycleLength C₂ ∧
    (cycleEdges C₁ ∩ cycleEdges C₂).Nonempty ∧
    ∃ X : Finset G.cycleSpace,
      (∀ C' ∈ X, cycleLength C' < cycleLength C₁) ∧
      C₁ = C₂ + ∑ C' ∈ X, C'

lemma urfPairRelated_def [Finite V] {G : SimpleGraph V} [Fintype G.edgeSet]
    (C₁ C₂ : G.cycleSpace) :
    URFPairRelated G C₁ C₂ ↔
      C₁ ∈ RelevantCycles G ∧ C₂ ∈ RelevantCycles G ∧ cycleLength C₁ = cycleLength C₂ ∧
      (cycleEdges C₁ ∩ cycleEdges C₂).Nonempty ∧
      ∃ X : Finset G.cycleSpace,
        (∀ C' ∈ X, cycleLength C' < cycleLength C₁) ∧
        C₁ = C₂ + ∑ C' ∈ X, C' := Iff.rfl

end BackgroundRelations

end Papers.arxiv_2511_09732
