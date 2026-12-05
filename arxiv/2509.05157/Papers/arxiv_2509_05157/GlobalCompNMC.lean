module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Monika Henzinger, Evangelos Kosinas, Robin
   Münk, Harald Räcke, "Efficient Contractions of Dynamic Graphs -- with Applications",
   arXiv:2509.05157, https://arxiv.org/abs/2509.05157, DOI:
   https://doi.org/10.4230/LIPIcs.ESA.2025.36. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2509_05157.ComponentRestriction
public import Papers.arxiv_2509_05157.VotingSparsifier
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Global Component-Level NMC Sparsifier Queries (`corollary:ccNMC`) and Batch Updates

This module packages `ComponentRestriction.lean` into a single global dynamic graph data structure
supporting component-level NMC sparsifier queries (`corollary:ccNMC`, `main.tex:562–567`) on any
edge-isolated subset `S ⊆ Fin n` with exact worst-case and telescoping amortized potential bounds,
plus batch edge insertion/deletion helpers used in `MaxKEdgeConnected.lean`.

## Main definitions

* `SupportsCompNMCQueryWorstCase`, `SupportsCompNMCQueryAmortized`: component-level NMC query
  capabilities on a shared global `StateTransitionImpl (dynamicGraphSpec n)`.

## Main results

* `dynCompNMC_build_worstCase`, `dynCompNMC_build_amortized`: realizes a global dynamic graph
  structure supporting `corollary:ccNMC` on every edge-isolated component `S` without
  re-initializing DSF/DCS per component.
* `dynamicGraph_insertMany_worstCase`, `dynamicGraph_insertMany_amortized`,
  `dynamicGraph_deleteMany_worstCase`, `dynamicGraph_deleteMany_amortized`: batch edge updates
  with exact worst-case and telescoping amortized cost bounds.
-/

public section

namespace Papers.arxiv_2509_05157

open Finset
open scoped ENNReal
open Cslib.Multigraph Cslib.Probability Cslib.DataStructure

/-! ### Global component-query interface (`corollary:ccNMC` on a shared dynamic graph) -/

section GlobalCompNMC

private theorem toSimpleGraph_adj_iff {m : ℕ} (G : DynamicGraphState m) (u v : Fin m) :
    G.toSimpleGraph.Adj u v ↔ s(u, v) ∈ G.edges := by
  rw [← SimpleGraph.mem_edgeSet, ← SimpleGraph.mem_edgeFinset, G.toSimpleGraph_edgeFinset]

/-- Every finite simple graph `G` on `Fin m` is represented by some `DynamicAdjSampler m`. -/
theorem exists_adjSampler_represents {m : ℕ} (G : SimpleGraph (Fin m)) [DecidableRel G.Adj] :
    ∃ S : DynamicAdjSampler m, S.Represents G := by
  classical
  have hbuild : ∀ (E : Finset (Sym2 (Fin m))) (hloop : ∀ e ∈ E, ¬e.IsDiag),
      ∃ S : DynamicAdjSampler m,
        S.Represents (DynamicGraphState.toSimpleGraph ⟨E, hloop⟩) := by
    intro E
    induction E using Finset.induction with
    | empty =>
      intro hloop
      refine ⟨DynamicAdjSampler.empty m, ?_⟩
      have h0 : DynamicGraphState.toSimpleGraph ⟨∅, hloop⟩ = ⊥ := by
        ext u v
        rw [toSimpleGraph_adj_iff]
        simp
      have h := DynamicAdjSampler.Represents.empty m
      convert h using 1
    | @insert e E' heE' ih =>
      intro hloop
      have hloop' : ∀ g ∈ E', ¬g.IsDiag := fun g hg => hloop g (Finset.mem_insert_of_mem hg)
      obtain ⟨S', hS'⟩ := ih hloop'
      have hnd : ¬e.IsDiag := hloop e (Finset.mem_insert_self e E')
      have huv : (edgeEndpoints e).1 ≠ (edgeEndpoints e).2 :=
        edgeEndpoints_ne_of_not_isDiag hnd
      refine ⟨(S'.insertEdge (edgeEndpoints e).1 (edgeEndpoints e).2).1, ?_⟩
      refine hS'.insertEdge huv fun a b => ?_
      rw [toSimpleGraph_adj_iff, toSimpleGraph_adj_iff]
      change s(a, b) ∈ Insert.insert e E' ↔
        s(a, b) ∈ E' ∨ s(a, b) = s((edgeEndpoints e).1, (edgeEndpoints e).2)
      rw [edgeEndpoints_mk e, Finset.mem_insert, or_comm]
  obtain ⟨S, hS⟩ := hbuild G.edgeFinset (fun e he => G.not_isDiag_of_mem_edgeFinset he)
  have hGeq : DynamicGraphState.toSimpleGraph ⟨G.edgeFinset,
      fun e he => G.not_isDiag_of_mem_edgeFinset he⟩ = G := by
    ext u v
    rw [toSimpleGraph_adj_iff]
    exact SimpleGraph.mem_edgeFinset
  refine ⟨S, ?_⟩
  convert hS using 1
  exact hGeq.symm

/-- Worst-case component-level NMC sparsifier query capability on a single global dynamic graph
structure `R` (`corollary:ccNMC`, `main.tex:562–567`): for any edge-isolated subset `S` of the
current graph `G` with `2 ≤ S.card` and induced minimum degree `δ_S ≥ 1`, and any reliability
parameter `c_comp ≥ 1`, produces an NMC sparsifier of `G[S]` w.h.p. (`≤ 1 / |S|^{c_comp}`) while
restoring `R` to `G` in `≤ sparsifierQueryFactor c_comp |S| * |S| * U_fac` time. -/
def SupportsCompNMCQueryWorstCase {n : ℕ} {C τ : Type}
    {exec : Execution (dynamicGraphSpec n) C τ}
    (R : StateTransitionImpl (dynamicGraphSpec n) exec) (U_fac : ℕ) : Prop :=
  ∀ {G : DynamicGraphState n} {c_cur : C} (S : Finset (Fin n))
    [DecidableRel (inducedGraphOnFin G.toSimpleGraph S).Adj] {δ_S c_comp : ℕ},
    R.rep G c_cur →
    IsEdgeIsolated G.toSimpleGraph S →
    2 ≤ S.card → (hδ : 1 ≤ δ_S) →
    (hδ_eq : (inducedGraphOnFin G.toSimpleGraph S).minDegree = δ_S) →
    1 ≤ c_comp →
    let G_S := inducedGraphOnFin G.toSimpleGraph S
    let hmin : ∀ v : Fin S.card, δ_S ≤ G_S.degree v :=
      fun v => hδ_eq ▸ G_S.minDegree_le_degree v
    (PMF.iid (twoOutPMF G_S hδ hmin) (votingNumSamples S.card c_comp)).toOuterMeasure
        {ω | ¬VotingSparsifierGood G_S δ_S c_comp ω} ≤
      (1 : ℝ≥0∞) / ((S.card ^ c_comp : ℕ) : ℝ≥0∞) ∧
    (∀ ω : Fin (votingNumSamples S.card c_comp) → TwoOutChoice G_S,
      VotingSparsifierGood G_S δ_S c_comp ω →
      ∃ (E_con E_out : Finset (Sym2 (Fin S.card))) (c' : C) (cost : ℕ),
        E_con ⊆ G_S.edgeFinset ∧
        E_out = preservedEdges id G_S.edgeFinset (E_con : Set (Sym2 (Fin S.card))) ∧
        R.rep G c' ∧
        E_out.card ≤ 1024 * (1045 + 2 * c_comp) * S.card ∧
        (∀ [DecidableEq (Quotient (joinsSetoid id (E_con : Set (Sym2 (Fin S.card)))))],
          IsNMCSparsifier (inducedWeight (adjWeight G.toSimpleGraph) S)
            (contractMap id (E_con : Set (Sym2 (Fin S.card))) ∘ (compEquiv S).symm)
            (contractedWeight id G_S.edgeFinset (E_con : Set (Sym2 (Fin S.card))))) ∧
        cost ≤ sparsifierQueryFactor c_comp S.card * S.card * U_fac)

/-- Amortized counterpart of `SupportsCompNMCQueryWorstCase`: component queries telescope cleanly
with the global amortized potential `Φ` shared by edge updates. -/
def SupportsCompNMCQueryAmortized {n : ℕ} {C τ : Type}
    {exec : Execution (dynamicGraphSpec n) C τ}
    (R : StateTransitionImpl (dynamicGraphSpec n) exec)
    (Φ : DynamicGraphState n → C → ℕ) (U_fac : ℕ) : Prop :=
  ∀ {G : DynamicGraphState n} {c_cur : C} (S : Finset (Fin n))
    [DecidableRel (inducedGraphOnFin G.toSimpleGraph S).Adj] {δ_S c_comp : ℕ},
    R.rep G c_cur →
    IsEdgeIsolated G.toSimpleGraph S →
    2 ≤ S.card → (hδ : 1 ≤ δ_S) →
    (hδ_eq : (inducedGraphOnFin G.toSimpleGraph S).minDegree = δ_S) →
    1 ≤ c_comp →
    let G_S := inducedGraphOnFin G.toSimpleGraph S
    let hmin : ∀ v : Fin S.card, δ_S ≤ G_S.degree v :=
      fun v => hδ_eq ▸ G_S.minDegree_le_degree v
    (PMF.iid (twoOutPMF G_S hδ hmin) (votingNumSamples S.card c_comp)).toOuterMeasure
        {ω | ¬VotingSparsifierGood G_S δ_S c_comp ω} ≤
      (1 : ℝ≥0∞) / ((S.card ^ c_comp : ℕ) : ℝ≥0∞) ∧
    (∀ ω : Fin (votingNumSamples S.card c_comp) → TwoOutChoice G_S,
      VotingSparsifierGood G_S δ_S c_comp ω →
      ∃ (E_con E_out : Finset (Sym2 (Fin S.card))) (c' : C) (cost : ℕ),
        E_con ⊆ G_S.edgeFinset ∧
        E_out = preservedEdges id G_S.edgeFinset (E_con : Set (Sym2 (Fin S.card))) ∧
        R.rep G c' ∧
        E_out.card ≤ 1024 * (1045 + 2 * c_comp) * S.card ∧
        (∀ [DecidableEq (Quotient (joinsSetoid id (E_con : Set (Sym2 (Fin S.card)))))],
          IsNMCSparsifier (inducedWeight (adjWeight G.toSimpleGraph) S)
            (contractMap id (E_con : Set (Sym2 (Fin S.card))) ∘ (compEquiv S).symm)
            (contractedWeight id G_S.edgeFinset (E_con : Set (Sym2 (Fin S.card))))) ∧
        cost + Φ G c' ≤ sparsifierQueryFactor c_comp S.card * S.card * U_fac + Φ G c_cur)

/-- Eliminator for `SupportsCompNMCQueryAmortized`. -/
theorem SupportsCompNMCQueryAmortized.query {n : ℕ} {C τ : Type}
    {exec : Execution (dynamicGraphSpec n) C τ}
    {R : StateTransitionImpl (dynamicGraphSpec n) exec}
    {Φ : DynamicGraphState n → C → ℕ} {U_fac : ℕ}
    (h : SupportsCompNMCQueryAmortized R Φ U_fac)
    {G : DynamicGraphState n} {c_cur : C} (S : Finset (Fin n))
    [DecidableRel (inducedGraphOnFin G.toSimpleGraph S).Adj] {δ_S c_comp : ℕ}
    (hr : R.rep G c_cur) (hiso : IsEdgeIsolated G.toSimpleGraph S)
    (hS2 : 2 ≤ S.card) (hδ : 1 ≤ δ_S)
    (hδ_eq : (inducedGraphOnFin G.toSimpleGraph S).minDegree = δ_S) (hc : 1 ≤ c_comp) :
    let G_S := inducedGraphOnFin G.toSimpleGraph S
    let hmin : ∀ v : Fin S.card, δ_S ≤ G_S.degree v :=
      fun v => hδ_eq ▸ G_S.minDegree_le_degree v
    (PMF.iid (twoOutPMF G_S hδ hmin) (votingNumSamples S.card c_comp)).toOuterMeasure
        {ω | ¬VotingSparsifierGood G_S δ_S c_comp ω} ≤
      (1 : ℝ≥0∞) / ((S.card ^ c_comp : ℕ) : ℝ≥0∞) ∧
    (∀ ω : Fin (votingNumSamples S.card c_comp) → TwoOutChoice G_S,
      VotingSparsifierGood G_S δ_S c_comp ω →
      ∃ (E_con E_out : Finset (Sym2 (Fin S.card))) (c' : C) (cost : ℕ),
        E_con ⊆ G_S.edgeFinset ∧
        E_out = preservedEdges id G_S.edgeFinset (E_con : Set (Sym2 (Fin S.card))) ∧
        R.rep G c' ∧
        E_out.card ≤ 1024 * (1045 + 2 * c_comp) * S.card ∧
        (∀ [DecidableEq (Quotient (joinsSetoid id (E_con : Set (Sym2 (Fin S.card)))))],
          IsNMCSparsifier (inducedWeight (adjWeight G.toSimpleGraph) S)
            (contractMap id (E_con : Set (Sym2 (Fin S.card))) ∘ (compEquiv S).symm)
            (contractedWeight id G_S.edgeFinset (E_con : Set (Sym2 (Fin S.card))))) ∧
        cost + Φ G c' ≤ sparsifierQueryFactor c_comp S.card * S.card * U_fac + Φ G c_cur) :=
  h S hr hiso hS2 hδ hδ_eq hc

/-- Any worst-case `SupportsCompNMCQueryWorstCase` is an amortized `SupportsCompNMCQueryAmortized`
with zero potential. -/
theorem SupportsCompNMCQueryWorstCase.toAmortized {n : ℕ} {C τ : Type}
    {exec : Execution (dynamicGraphSpec n) C τ}
    {R : StateTransitionImpl (dynamicGraphSpec n) exec} {U_fac : ℕ}
    (h : SupportsCompNMCQueryWorstCase R U_fac) :
    SupportsCompNMCQueryAmortized R (fun _ _ => 0) U_fac := by
  intro G c_cur S _ δ_S c_comp hr hiso hS2 hδ hδ_eq hc
  simpa using h S hr hiso hS2 hδ hδ_eq hc

/-- Split a global `DSFState n` and empty-forest `DCSState n` whose edges match `G` across any
edge-isolated subset `S`. -/
private theorem split_global_states {n : ℕ} {G : DynamicGraphState n} (S : Finset (Fin n))
    [DecidableRel (inducedGraphOnFin G.toSimpleGraph S).Adj]
    (hiso : IsEdgeIsolated G.toSimpleGraph S)
    (s_SF : DSFState n) (hE_SF : s_SF.edges = G.edges)
    (s_CS : DCSState n) (hE_CS : s_CS.edges = G.edges) (hF_CS : s_CS.forest = ∅) :
    ∃ (E_out F_out : Finset (Sym2 (Fin n)))
      (hout : ∀ e ∈ E_out, ∀ v ∈ e, v ∉ S)
      (hloop_out : ∀ e ∈ E_out, ¬e.IsDiag)
      (hspan_out : IsSpanningForest id E_out F_out)
      (s_SF_loc : DSFState S.card) (s_CS_loc : DCSState S.card),
      s_SF_loc.edges = (inducedGraphOnFin G.toSimpleGraph S).edgeFinset ∧
      s_CS_loc.edges = (inducedGraphOnFin G.toSimpleGraph S).edgeFinset ∧
      s_CS_loc.forest = ∅ ∧
      embedDSF S E_out F_out hout hloop_out hspan_out s_SF_loc = s_SF ∧
      embedDCS S E_out hloop_out s_CS_loc = s_CS := by
  classical
  let G_S := inducedGraphOnFin G.toSimpleGraph S
  let E_out : Finset (Sym2 (Fin n)) := G.edges.filter fun e => ∀ v ∈ e, v ∉ S
  let F_out : Finset (Sym2 (Fin n)) := s_SF.forest.filter fun e => ∀ v ∈ e, v ∉ S
  let F_in : Finset (Sym2 (Fin S.card)) :=
    G_S.edgeFinset.filter fun e => compEdgeEmb S e ∈ s_SF.forest
  have hout : ∀ e ∈ E_out, ∀ v ∈ e, v ∉ S := fun _ he => (Finset.mem_filter.mp he).2
  have hloop_out : ∀ e ∈ E_out, ¬e.IsDiag := fun e he => G.loopless e (Finset.mem_filter.mp he).1
  have hE_split : G.edges = E_out ∪ G_S.edgeFinset.map (compEdgeEmb S) := by
    ext e
    simp only [E_out, Finset.mem_union, Finset.mem_filter, Finset.mem_map]
    induction e using Sym2.ind with
    | _ u v =>
      constructor
      · intro heG
        have hadj : G.toSimpleGraph.Adj u v := (toSimpleGraph_adj_iff G u v).mpr heG
        by_cases hu : u ∈ S
        · have hv : v ∈ S := by
            by_contra hnv; exact (isEdgeIsolated_iff.mp hiso) u hu v hnv hadj
          refine Or.inr ⟨s((compEquiv S).symm ⟨u, hu⟩, (compEquiv S).symm ⟨v, hv⟩), ?_, ?_⟩
          · rw [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet, inducedGraphOnFin_adj_iff]
            have hu1 : (compEquiv S ((compEquiv S).symm ⟨u, hu⟩)).1 = u :=
              congrArg Subtype.val ((compEquiv S).apply_symm_apply ⟨u, hu⟩)
            have hv1 : (compEquiv S ((compEquiv S).symm ⟨v, hv⟩)).1 = v :=
              congrArg Subtype.val ((compEquiv S).apply_symm_apply ⟨v, hv⟩)
            rwa [hu1, hv1]
          · rw [compEdgeEmb_mk, compEmb_apply, compEmb_apply]
            have hu' : (compEquiv S ((compEquiv S).symm ⟨u, hu⟩)).1 = u :=
              congrArg Subtype.val ((compEquiv S).apply_symm_apply ⟨u, hu⟩)
            have hv' : (compEquiv S ((compEquiv S).symm ⟨v, hv⟩)).1 = v :=
              congrArg Subtype.val ((compEquiv S).apply_symm_apply ⟨v, hv⟩)
            rw [hu', hv']
        · have hv : v ∉ S :=
            fun hvS => (isEdgeIsolated_iff.mp hiso) v hvS u hu (G.toSimpleGraph.symm.symm _ _ hadj)
          refine Or.inl ⟨heG, fun x hx => ?_⟩
          rcases Sym2.mem_iff.mp hx with rfl | rfl <;> assumption
      · rintro (⟨heG, _⟩ | ⟨e₀, he₀, hEq⟩)
        · exact heG
        · rw [← hEq]
          induction e₀ using Sym2.ind with
          | _ i j =>
            rw [compEdgeEmb_mk, compEmb_apply, compEmb_apply]
            have hadj : G.toSimpleGraph.Adj (compEquiv S i).1 (compEquiv S j).1 :=
              (inducedGraphOnFin_adj_iff G.toSimpleGraph S i j).mp
                (SimpleGraph.mem_edgeFinset.mp he₀)
            exact (toSimpleGraph_adj_iff G _ _).mp hadj
  have hF_split : s_SF.forest = F_out ∪ F_in.map (compEdgeEmb S) := by
    ext e
    simp only [F_out, F_in, Finset.mem_union, Finset.mem_filter, Finset.mem_map]
    constructor
    · intro heF
      have heG : e ∈ G.edges := hE_SF ▸ s_SF.spanning.subset heF
      rw [hE_split] at heG
      rcases Finset.mem_union.mp heG with heo | hei
      · exact Or.inl ⟨heF, (Finset.mem_filter.mp heo).2⟩
      · obtain ⟨e₀, he₀, rfl⟩ := Finset.mem_map.mp hei
        exact Or.inr ⟨e₀, ⟨he₀, heF⟩, rfl⟩
    · rintro (⟨heF, _⟩ | ⟨e₀, ⟨_, heF⟩, rfl⟩)
      · exact heF
      · exact heF
  have hFout_out : ∀ e ∈ F_out, ∀ v ∈ e, v ∉ S := fun _ he => (Finset.mem_filter.mp he).2
  have hspan_out : IsSpanningForest id E_out F_out := by
    refine ⟨fun e he => Finset.mem_filter.mpr
        ⟨hE_SF ▸ s_SF.spanning.subset (Finset.mem_filter.mp he).1, (Finset.mem_filter.mp he).2⟩,
      s_SF.spanning.isAcyclic.mono (Finset.coe_subset.mpr (Finset.filter_subset _ _)),
      fun e he a b hab => ?_⟩
    change e = s(a, b) at hab
    have hj := s_SF.spanning.joins e (hE_SF.symm ▸ (Finset.mem_filter.mp he).1) a b hab
    rw [hF_split] at hj
    exact (joins_split_iff hFout_out F_in).2.1 a b
      (hout e he a (hab ▸ Sym2.mem_mk_left a b))
      (hout e he b (hab ▸ Sym2.mem_mk_right a b)) |>.mp hj
  have hspan_in : IsSpanningForest id G_S.edgeFinset F_in := by
    refine ⟨Finset.filter_subset _ _, ?_, fun e he a b hab => ?_⟩
    · rw [isAcyclic_iff]
      intro e he a b hab hj
      change e = s(a, b) at hab
      have hgj : Joins id ((s_SF.forest : Set _) \ {compEdgeEmb S e})
          (compEmb S a) (compEmb S b) := by
        have hj1 : Joins id (((F_in.erase e : Finset _) : Set _)) a b := by rwa [Finset.coe_erase]
        have hj2 := (joins_split_iff hFout_out (F_in.erase e)).1 a b |>.mpr hj1
        refine hj2.mono fun x hx => ?_
        rw [Set.mem_sdiff, Finset.mem_coe, Set.mem_singleton_iff]
        rcases Finset.mem_union.mp (Finset.mem_coe.mp hx) with hxo | hxi
        · refine ⟨hF_split ▸ Finset.mem_union_left _ hxo, fun hEq => ?_⟩
          induction e using Sym2.ind with
          | _ i j =>
            have hmemF : s(compEmb S i, compEmb S j) ∈ F_out := by
              rw [← compEdgeEmb_mk, ← hEq]; exact hxo
            have hiS : compEmb S i ∈ S := by rw [compEmb_apply]; exact (compEquiv S i).2
            exact hFout_out _ hmemF (compEmb S i) (Sym2.mem_mk_left _ _) hiS
        · obtain ⟨x₀, hx₀, rfl⟩ := Finset.mem_map.mp hxi
          obtain ⟨hne, hmem⟩ := Finset.mem_erase.mp hx₀
          exact ⟨hF_split ▸ Finset.mem_union_right F_out
              (Finset.mem_map_of_mem (compEdgeEmb S) hmem),
            fun h => hne ((compEdgeEmb S).injective h)⟩
      exact (isAcyclic_iff.mp s_SF.spanning.isAcyclic) (compEdgeEmb S e)
        (hF_split ▸ Finset.mem_union_right F_out (Finset.mem_map_of_mem (compEdgeEmb S) he))
        (compEmb S a) (compEmb S b)
        (by change compEdgeEmb S e = _; rw [hab, compEdgeEmb_mk]) hgj
    · change e = s(a, b) at hab
      have heG : compEdgeEmb S e ∈ s_SF.edges :=
        hE_SF.symm ▸ (hE_split ▸ Finset.mem_union_right E_out
          (Finset.mem_map_of_mem (compEdgeEmb S) he))
      have hj := s_SF.spanning.joins (compEdgeEmb S e) heG (compEmb S a) (compEmb S b)
        (by change compEdgeEmb S e = _; rw [hab, compEdgeEmb_mk])
      rw [hF_split] at hj
      exact (joins_split_iff hFout_out F_in).1 a b |>.mp hj
  let s_SF_loc : DSFState S.card :=
    ⟨G_S.edgeFinset, F_in, fun e he => G_S.not_isDiag_of_mem_edgeFinset he, hspan_in⟩
  let s_CS_loc : DCSState S.card :=
    ⟨G_S.edgeFinset, ∅, fun e he => G_S.not_isDiag_of_mem_edgeFinset he,
      Finset.empty_subset _, isAcyclic_iff.mpr (by simp)⟩
  refine ⟨E_out, F_out, hout, hloop_out, hspan_out, s_SF_loc, s_CS_loc, rfl, rfl, rfl, ?_, ?_⟩
  · exact dsfState_ext (by rw [embedDSF_edges, hE_SF, hE_split])
      (by rw [embedDSF_forest, hF_split])
  · exact dcsState_ext (by rw [embedDCS_edges, hE_CS, hE_split])
      (by rw [embedDCS_forest, hF_CS]; simp [s_CS_loc])

private theorem compNMC_clientRun_call_bind {n : ℕ} {β : Type}
    {st st' : (dynNMCBackendSpec n).State} {o : (dynNMCBackendSpec n).Op}
    {k : (dynNMCBackendSpec n).Result o → (dynNMCBackendSpec n).Client β} {b : β}
    {tr : (dynNMCBackendSpec n).Transcript}
    (h : (dynNMCBackendSpec n).ClientRun st
      ((dynNMCBackendSpec n).call o >>= k) b st' tr) :
    ∃ (a : (dynNMCBackendSpec n).Result o) (st₁ : (dynNMCBackendSpec n).State)
      (tr₁ : (dynNMCBackendSpec n).Transcript),
      (dynNMCBackendSpec n).step st o st₁ a ∧
      (dynNMCBackendSpec n).ClientRun st₁ (k a) b st' tr₁ ∧
      tr = ⟨o, a, st₁⟩ :: tr₁ := by
  obtain ⟨a, st₁, tr₀, tr₁, hcall, hk, rfl⟩ := StateTransitionSpec.clientRun_bind_iff.mp h
  cases hcall with
  | liftBind =>
    rename_i hstep hrest
    cases hrest
    exact ⟨a, st₁, tr₁, hstep, hk, rfl⟩

/-- Local transparent copy of the lockstep `(DSF, DCS, DynamicAdjSampler)` module. -/
private def compNMCModule (n : ℕ) : Module (dynamicGraphSpec n) (dynNMCBackendSpec n) where
  rep G st := st.1.edges = G.edges ∧ st.2.1.edges = G.edges ∧ st.2.1.forest = ∅ ∧ st.2.2 = G
  methods := dynNMCMethods
  valid {G st} o hrep hv := by
    obtain ⟨hSF, hCS, hF, hAdj⟩ := hrep
    cases o with
    | insertEdge e =>
      rw [dynNMCMethods_insertEdge]
      refine .liftBind _ _ (by change ¬e.IsDiag ∧ e ∉ st.1.edges; rw [hSF]; exact hv)
        fun st₁ _ ⟨h1SF, h1R⟩ => ?_
      dsimp only [PFunctor.FreeM.bind]
      refine .liftBind _ _
        (by change ¬e.IsDiag ∧ e ∉ st₁.2.1.edges; rw [h1R, hCS]; exact hv)
        fun st₂ _ ⟨_, h2CS, h2Adj⟩ => ?_
      dsimp only [PFunctor.FreeM.bind]
      refine .liftBind _ _
        (by change ¬e.IsDiag ∧ e ∉ st₂.2.2.edges; rw [h2Adj, h1R, hAdj]; exact hv)
        fun _ _ _ => .pure _ _
    | deleteEdge e =>
      rw [dynNMCMethods_deleteEdge]
      refine .liftBind _ _ (by change e ∈ st.1.edges; rw [hSF]; exact hv)
        fun st₁ _ ⟨h1SF, h1R⟩ => ?_
      dsimp only [PFunctor.FreeM.bind]
      refine .liftBind _ _ (by change e ∈ st₁.2.1.edges; rw [h1R, hCS]; exact hv)
        fun st₂ _ ⟨_, h2CS, h2Adj⟩ => ?_
      dsimp only [PFunctor.FreeM.bind]
      refine .liftBind _ _ (by change e ∈ st₂.2.2.edges; rw [h2Adj, h1R, hAdj]; exact hv)
        fun _ _ _ => .pure _ _
  correct {G st} o {a st' tr} hrep hv hrun := by
    obtain ⟨hSF, hCS, hF, hAdj⟩ := hrep
    cases o with
    | insertEdge e =>
      rw [dynNMCMethods_insertEdge] at hrun
      obtain ⟨_, st₁, tr₁, ⟨h1SF, h1R⟩, hrun₁, rfl⟩ := compNMC_clientRun_call_bind hrun
      obtain ⟨_, st₂, tr₂, ⟨h2SF, h2CS, h2Adj⟩, hrun₂, rfl⟩ := compNMC_clientRun_call_bind hrun₁
      obtain ⟨_, st₃, tr₃, ⟨h3SF, h3CS, h3Adj⟩, hrun₃, rfl⟩ := compNMC_clientRun_call_bind hrun₂
      cases hrun₃
      refine ⟨st'.2.2, ?_, ?_, ?_, ?_, rfl⟩
      · change st'.2.2.edges = Insert.insert e G.edges
        rw [h3Adj, h2Adj, h1R, hAdj]
      · rw [h3SF, h2SF, h1SF.1, hSF, h3Adj, h2Adj, h1R, hAdj]
      · rw [h3CS, h2CS.1, h1R, hCS, h3Adj, h2Adj, h1R, hAdj]
      · rw [h3CS, h2CS.2, h1R, hF]
    | deleteEdge e =>
      rw [dynNMCMethods_deleteEdge] at hrun
      obtain ⟨_, st₁, tr₁, ⟨h1SF, h1R⟩, hrun₁, rfl⟩ := compNMC_clientRun_call_bind hrun
      obtain ⟨_, st₂, tr₂, ⟨h2SF, h2CS, h2Adj⟩, hrun₂, rfl⟩ := compNMC_clientRun_call_bind hrun₁
      obtain ⟨_, st₃, tr₃, ⟨h3SF, h3CS, h3Adj⟩, hrun₃, rfl⟩ := compNMC_clientRun_call_bind hrun₂
      cases hrun₃
      refine ⟨st'.2.2, ?_, ?_, ?_, ?_, rfl⟩
      · change st'.2.2.edges = G.edges.erase e
        rw [h3Adj, h2Adj, h1R, hAdj]
      · rw [h3SF, h2SF, h1SF.1, hSF, h3Adj, h2Adj, h1R, hAdj]
      · rw [h3CS, h2CS.1, h1R, hCS, h3Adj, h2Adj, h1R, hAdj]
      · rw [h3CS, h2CS.2, h1R, hF]; simp

private theorem empty_edges_eq (n : ℕ) : (DynamicGraphState.empty n).edges = ∅ := by
  ext e
  induction e using Sym2.ind with
  | _ u v =>
    rw [← toSimpleGraph_adj_iff, DynamicGraphState.toSimpleGraph_empty]
    simp

/-- Construct a worst-case fully dynamic graph data structure on `Fin n` supporting component-level
NMC sparsifier queries (`SupportsCompNMCQueryWorstCase`) with update time `U_SF + U_CS + 12`. -/
theorem dynCompNMC_build_worstCase {n U_SF U_CS : ℕ}
    {C_SF C_CS τ_SF τ_CS : Type}
    {exec_SF : Execution (dsfSpec n) C_SF τ_SF}
    {exec_CS : Execution (dcsSpec n) C_CS τ_CS}
    (R_SF : StateTransitionImpl (dsfSpec n) exec_SF)
    (R_CS : StateTransitionImpl (dcsSpec n) exec_CS)
    {c₀_SF : C_SF} {c₀_CS : C_CS} {w_SF : τ_SF → ℕ} {w_CS : τ_CS → ℕ}
    (hr₀_SF : R_SF.rep (dsfEmpty n) c₀_SF) (hr₀_CS : R_CS.rep (dcsEmpty n) c₀_CS)
    (B_SF : Bound R_SF w_SF (fun _ _ => U_SF)) (B_CS : Bound R_CS w_CS (fun _ _ => U_CS)) :
    ∃ (C τ : Type) (exec : Execution (dynamicGraphSpec n) C τ)
      (R : StateTransitionImpl (dynamicGraphSpec n) exec) (c₀ : C) (w : τ → ℕ),
      R.rep (DynamicGraphState.empty n) c₀ ∧
      Bound R w (fun _ _ => U_SF + U_CS + 12) ∧
      SupportsCompNMCQueryWorstCase R (U_SF + U_CS + 1) := by
  classical
  let R_b := implProd R_SF (implProd R_CS (adjSamplerImpl n))
  let w_b := sumWeight w_SF (sumWeight w_CS id)
  let R := (compNMCModule n).realize R_b
  let c₀ := (c₀_SF, (c₀_CS, DynamicAdjSampler.empty n))
  have B_b : Bound R_b w_b (sumCharge (fun _ _ => U_SF)
      (sumCharge (fun _ _ => U_CS) (fun _ _ => 12))) :=
    boundProd B_SF (boundProd B_CS (adjSamplerImpl_bound n))
  have B_R : Bound R (total w_b) (fun _ _ => U_SF + U_CS + 12) := by
    intro G c_cur o a c' ts hr hv hm
    obtain ⟨st, hM, hR⟩ := hr
    obtain ⟨st', tr, hrun, _, _, hcost⟩ := B_b.demonic hR ((compNMCModule n).valid o hM hv) hm
    exact hcost.trans (dynNMC_cost_le o hrun)
  have hr₀_b : R_b.rep (dsfEmpty n, (dcsEmpty n, DynamicGraphState.empty n)) c₀ :=
    (implProd_rep_iff _ _ _ _).mpr ⟨hr₀_SF,
      (implProd_rep_iff _ _ _ _).mpr ⟨hr₀_CS, adjSamplerImpl_rep_empty n⟩⟩
  have hM₀ : (compNMCModule n).rep (DynamicGraphState.empty n)
      (dsfEmpty n, (dcsEmpty n, DynamicGraphState.empty n)) :=
    ⟨(dsfEmpty_edges n).trans (empty_edges_eq n).symm,
      (dcsEmpty_edges n).1.trans (empty_edges_eq n).symm, (dcsEmpty_edges n).2, rfl⟩
  refine ⟨_, _, _, R, c₀, total w_b, ⟨_, hM₀, hr₀_b⟩, B_R, ?_⟩
  intro G c_cur S _ δ_S c_comp hr hiso hS2 hδ hδ_eq hc_comp
  obtain ⟨⟨s_SF, s_CS, G_adj⟩, ⟨hE_SF, hE_CS, hF_CS, hG_eq⟩, hr_b⟩ := hr
  have hG_adj : G_adj = G := hG_eq
  obtain ⟨hr_SF, hr_rest⟩ := (implProd_rep_iff _ _ _ _).mp hr_b
  obtain ⟨hr_CS, hr_adj⟩ := (implProd_rep_iff _ _ _ _).mp hr_rest
  have hr_adj' : (adjSamplerImpl n).rep G c_cur.2.2 := hG_adj ▸ hr_adj
  obtain ⟨E_out, F_out, hout, hloop_out, hspan_out, s_SF_loc, s_CS_loc,
    hESF_loc, hECS_loc, hFCS_loc, hemb_SF, hemb_CS⟩ :=
    split_global_states S hiso s_SF hE_SF s_CS hE_CS hF_CS
  obtain ⟨_, R_SF_loc, hrep_SF, hB_SF_lift, _⟩ :=
    restrictDSFImpl_exists S E_out F_out hout hloop_out hspan_out R_SF
  obtain ⟨_, R_CS_loc, hrep_CS, hB_CS_lift, _⟩ :=
    restrictDCSImpl_exists S E_out hout hloop_out R_CS
  obtain ⟨S_adj_loc, hS_adj_loc⟩ :=
    exists_adjSampler_represents (inducedGraphOnFin G.toSimpleGraph S)
  have hcc := corollary_ccNMC G.toSimpleGraph S hS2 hδ hδ_eq hc_comp R_SF_loc R_CS_loc
    (hB_SF_lift B_SF) (hB_CS_lift B_CS)
    ((hrep_SF s_SF_loc c_cur.1).mpr (hemb_SF.symm ▸ hr_SF)) hESF_loc
    ((hrep_CS s_CS_loc c_cur.2.1).mpr (hemb_CS.symm ▸ hr_CS)) hECS_loc hFCS_loc hS_adj_loc
  refine ⟨hcc.1, fun ω hgood => ?_⟩
  obtain ⟨E_con, E_out_c, s_SF_loc', c_SF', s_CS_loc', c_CS', cost,
    hcon, hout_c, hESF', hrSF', hECS', hFCS', hrCS', hcard, _, hnmc, hcost⟩ := hcc.2 ω hgood
  let s_SF' := embedDSF S E_out F_out hout hloop_out hspan_out s_SF_loc'
  let s_CS' := embedDCS S E_out hloop_out s_CS_loc'
  have hE_SF' : s_SF'.edges = G.edges := by
    have : s_SF'.edges = (embedDSF S E_out F_out hout hloop_out hspan_out s_SF_loc).edges := by
      rw [embedDSF_edges, embedDSF_edges, hESF', hESF_loc]
    rw [this, hemb_SF, hE_SF]
  have hE_CS' : s_CS'.edges = G.edges := by
    have : s_CS'.edges = (embedDCS S E_out hloop_out s_CS_loc).edges := by
      rw [embedDCS_edges, embedDCS_edges, hECS', hECS_loc]
    rw [this, hemb_CS, hE_CS]
  have hF_CS' : s_CS'.forest = ∅ := by rw [embedDCS_forest, hFCS']; simp
  have hr_b' : R_b.rep (s_SF', (s_CS', G)) (c_SF', (c_CS', c_cur.2.2)) :=
    (implProd_rep_iff _ _ _ _).mpr ⟨(hrep_SF s_SF_loc' c_SF').mp hrSF',
      (implProd_rep_iff _ _ _ _).mpr ⟨(hrep_CS s_CS_loc' c_CS').mp hrCS', hr_adj'⟩⟩
  have hM' : (compNMCModule n).rep G (s_SF', (s_CS', G)) := ⟨hE_SF', hE_CS', hF_CS', rfl⟩
  exact ⟨E_con, E_out_c, (c_SF', (c_CS', c_cur.2.2)), cost,
    hcon, hout_c, ⟨(s_SF', (s_CS', G)), hM', hr_b'⟩, hcard, hnmc, hcost⟩

/-- Construct an amortized fully dynamic graph data structure on `Fin n` supporting component-level
NMC sparsifier queries (`SupportsCompNMCQueryAmortized`) with amortized update time `U_SF+U_CS+12`
and exact global potential telescoping across updates and component queries. -/
theorem dynCompNMC_build_amortized {n U_SF U_CS : ℕ}
    {C_SF C_CS τ_SF τ_CS : Type}
    {exec_SF : Execution (dsfSpec n) C_SF τ_SF}
    {exec_CS : Execution (dcsSpec n) C_CS τ_CS}
    (R_SF : StateTransitionImpl (dsfSpec n) exec_SF)
    (R_CS : StateTransitionImpl (dcsSpec n) exec_CS)
    {c₀_SF : C_SF} {c₀_CS : C_CS} {w_SF : τ_SF → ℕ} {w_CS : τ_CS → ℕ}
    {Φ_SF : DSFState n → C_SF → ℕ} {Φ_CS : DCSState n → C_CS → ℕ}
    (hr₀_SF : R_SF.rep (dsfEmpty n) c₀_SF) (hΦ₀_SF : Φ_SF (dsfEmpty n) c₀_SF = 0)
    (hr₀_CS : R_CS.rep (dcsEmpty n) c₀_CS) (hΦ₀_CS : Φ_CS (dcsEmpty n) c₀_CS = 0)
    (A_SF : Amortized R_SF w_SF Φ_SF (fun _ _ => U_SF))
    (A_CS : Amortized R_CS w_CS Φ_CS (fun _ _ => U_CS)) :
    ∃ (C τ : Type) (exec : Execution (dynamicGraphSpec n) C τ)
      (R : StateTransitionImpl (dynamicGraphSpec n) exec) (c₀ : C) (w : τ → ℕ)
      (Φ : DynamicGraphState n → C → ℕ),
      R.rep (DynamicGraphState.empty n) c₀ ∧
      Φ (DynamicGraphState.empty n) c₀ = 0 ∧
      Amortized R w Φ (fun _ _ => U_SF + U_CS + 12) ∧
      SupportsCompNMCQueryAmortized R Φ (U_SF + U_CS + 1) := by
  classical
  let R_b := implProd R_SF (implProd R_CS (adjSamplerImpl n))
  let w_b := sumWeight w_SF (sumWeight w_CS id)
  let R := (compNMCModule n).realize R_b
  let c₀ := (c₀_SF, (c₀_CS, DynamicAdjSampler.empty n))
  let A_adj : Amortized (adjSamplerImpl n) id (fun _ _ => 0) (fun _ _ => 12) :=
    { step := fun hr hv he => by
        obtain ⟨s', hst, hr'⟩ := (adjSamplerImpl n).correct hr hv he
        exact ⟨s', hst, hr', by simpa using adjSamplerImpl_bound n hr hv he⟩ }
  let A_b := amortizedProd A_SF (amortizedProd A_CS A_adj)
  let Φ_b : (dynNMCBackendSpec n).State → C_SF × (C_CS × DynamicAdjSampler n) → ℕ :=
    fun st cc => Φ_SF st.1 cc.1 + (Φ_CS st.2.1 cc.2.1 + 0)
  let Φ := liftPotential (compNMCModule n) R_b Φ_b
  have A_R : Amortized R (total w_b) Φ (fun _ _ => U_SF + U_CS + 12) :=
    module_amortized_lift (compNMCModule n) R_b A_b (fun _ _ => U_SF + U_CS + 12)
      fun {_ _} o {_ _ _} _ _ hrun => dynNMC_cost_le o hrun
  have hr₀_b : R_b.rep (dsfEmpty n, (dcsEmpty n, DynamicGraphState.empty n)) c₀ :=
    (implProd_rep_iff _ _ _ _).mpr ⟨hr₀_SF,
      (implProd_rep_iff _ _ _ _).mpr ⟨hr₀_CS, adjSamplerImpl_rep_empty n⟩⟩
  have hM₀ : (compNMCModule n).rep (DynamicGraphState.empty n)
      (dsfEmpty n, (dcsEmpty n, DynamicGraphState.empty n)) :=
    ⟨(dsfEmpty_edges n).trans (empty_edges_eq n).symm,
      (dcsEmpty_edges n).1.trans (empty_edges_eq n).symm, (dcsEmpty_edges n).2, rfl⟩
  have hΦ₀ : Φ (DynamicGraphState.empty n) c₀ = 0 := by
    have hle := liftPotential_le (compNMCModule n) R_b Φ_b hM₀ hr₀_b
    dsimp only [Φ, Φ_b, c₀] at hle ⊢; omega
  refine ⟨_, _, _, R, c₀, total w_b, Φ, ⟨_, hM₀, hr₀_b⟩, hΦ₀, A_R, ?_⟩
  intro G c_cur S _ δ_S c_comp hr hiso hS2 hδ hδ_eq hc_comp
  obtain ⟨⟨s_SF, s_CS, G_adj⟩, ⟨hE_SF, hE_CS, hF_CS, hG_eq⟩, hr_b, hΦ_eq⟩ :=
    liftPotential_exists_witness (compNMCModule n) R_b Φ_b hr
  have hG_adj : G_adj = G := hG_eq
  have hΦ_cur : Φ G c_cur = Φ_SF s_SF c_cur.1 + Φ_CS s_CS c_cur.2.1 := by
    dsimp only [Φ, Φ_b] at hΦ_eq ⊢; omega
  obtain ⟨hr_SF, hr_rest⟩ := (implProd_rep_iff _ _ _ _).mp hr_b
  obtain ⟨hr_CS, hr_adj⟩ := (implProd_rep_iff _ _ _ _).mp hr_rest
  have hr_adj' : (adjSamplerImpl n).rep G c_cur.2.2 := hG_adj ▸ hr_adj
  obtain ⟨E_out, F_out, hout, hloop_out, hspan_out, s_SF_loc, s_CS_loc,
    hESF_loc, hECS_loc, hFCS_loc, hemb_SF, hemb_CS⟩ :=
    split_global_states S hiso s_SF hE_SF s_CS hE_CS hF_CS
  obtain ⟨_, R_SF_loc, hrep_SF, _, hA_SF_lift⟩ :=
    restrictDSFImpl_exists S E_out F_out hout hloop_out hspan_out R_SF
  obtain ⟨_, R_CS_loc, hrep_CS, _, hA_CS_lift⟩ :=
    restrictDCSImpl_exists S E_out hout hloop_out R_CS
  obtain ⟨S_adj_loc, hS_adj_loc⟩ :=
    exists_adjSampler_represents (inducedGraphOnFin G.toSimpleGraph S)
  have hts := theorem_constructing_sparsifier_amortized hS2 hδ hδ_eq hc_comp R_SF_loc R_CS_loc
    (hA_SF_lift A_SF) (hA_CS_lift A_CS)
    ((hrep_SF s_SF_loc c_cur.1).mpr (hemb_SF.symm ▸ hr_SF)) hESF_loc
    ((hrep_CS s_CS_loc c_cur.2.1).mpr (hemb_CS.symm ▸ hr_CS)) hECS_loc hFCS_loc hS_adj_loc
  refine ⟨hts.1, fun ω hgood => ?_⟩
  obtain ⟨E_con, E_out_c, s_SF_loc', c_SF', s_CS_loc', c_CS', cost,
    hcon, hout_c, hESF', hrSF', hECS', hFCS', hrCS', hsp, hcost⟩ := hts.2 ω hgood
  let s_SF' := embedDSF S E_out F_out hout hloop_out hspan_out s_SF_loc'
  let s_CS' := embedDCS S E_out hloop_out s_CS_loc'
  have hE_SF' : s_SF'.edges = G.edges := by
    have : s_SF'.edges = (embedDSF S E_out F_out hout hloop_out hspan_out s_SF_loc).edges := by
      rw [embedDSF_edges, embedDSF_edges, hESF', hESF_loc]
    rw [this, hemb_SF, hE_SF]
  have hE_CS' : s_CS'.edges = G.edges := by
    have : s_CS'.edges = (embedDCS S E_out hloop_out s_CS_loc).edges := by
      rw [embedDCS_edges, embedDCS_edges, hECS', hECS_loc]
    rw [this, hemb_CS, hE_CS]
  have hF_CS' : s_CS'.forest = ∅ := by rw [embedDCS_forest, hFCS']; simp
  have hr_b' : R_b.rep (s_SF', (s_CS', G)) (c_SF', (c_CS', c_cur.2.2)) :=
    (implProd_rep_iff _ _ _ _).mpr ⟨(hrep_SF s_SF_loc' c_SF').mp hrSF',
      (implProd_rep_iff _ _ _ _).mpr ⟨(hrep_CS s_CS_loc' c_CS').mp hrCS', hr_adj'⟩⟩
  have hM' : (compNMCModule n).rep G (s_SF', (s_CS', G)) := ⟨hE_SF', hE_CS', hF_CS', rfl⟩
  have hΦ' : Φ G (c_SF', (c_CS', c_cur.2.2)) ≤ Φ_SF s_SF' c_SF' + Φ_CS s_CS' c_CS' := by
    have hle := liftPotential_le (compNMCModule n) R_b Φ_b hM' hr_b'
    dsimp only [Φ, Φ_b] at hle ⊢; omega
  refine ⟨E_con, E_out_c, (c_SF', (c_CS', c_cur.2.2)), cost,
    hcon, hout_c, ⟨_, hM', hr_b'⟩, hsp.card_edges_le,
    fun [DecidableEq _] => isNMCSparsifier_transport_comp S hsp.isNMCSparsifier, ?_⟩
  rw [hemb_SF, hemb_CS] at hcost
  dsimp only [s_SF', s_CS'] at hΦ'
  omega

end GlobalCompNMC

/-! ### Batch edge insertions and deletions on `dynamicGraphSpec n` -/

section BatchDynamicUpdates

/-- Any worst-case `Bound` on `dynamicGraphSpec n` is an `Amortized` certificate with zero
potential. -/
theorem bound_to_amortized {n U_upd : ℕ} {C τ : Type}
    {exec : Execution (dynamicGraphSpec n) C τ}
    {R : StateTransitionImpl (dynamicGraphSpec n) exec} {w : τ → ℕ}
    (B : Bound R w (fun _ _ => U_upd)) :
    Amortized R w (fun _ _ => 0) (fun _ _ => U_upd) where
  step {s c o a c' t} hr hv he := by
    obtain ⟨s', hst, hr'⟩ := R.correct hr hv he
    exact ⟨s', hst, hr', by simpa using B hr hv he⟩

/-- Batch-insert a disjoint set `E` of non-diagonal edges into an amortized dynamic graph
structure `R`, telescoping potential cleanly with total amortized cost `≤ E.card * U_upd`. -/
theorem dynamicGraph_insertMany_amortized {n U_upd : ℕ} {C τ : Type}
    {exec : Execution (dynamicGraphSpec n) C τ}
    (R : StateTransitionImpl (dynamicGraphSpec n) exec) {w : τ → ℕ}
    {Φ : DynamicGraphState n → C → ℕ}
    (A : Amortized R w Φ (fun _ _ => U_upd))
    {G : DynamicGraphState n} {c : C} (hr : R.rep G c)
    (E : Finset (Sym2 (Fin n))) (hloop : ∀ e ∈ E, ¬e.IsDiag) (hdisj : Disjoint E G.edges) :
    ∃ (G' : DynamicGraphState n) (c' : C) (cost : ℕ),
      G'.edges = G.edges ∪ E ∧ R.rep G' c' ∧ cost + Φ G' c' ≤ E.card * U_upd + Φ G c := by
  classical
  induction E using Finset.induction generalizing G c with
  | empty => exact ⟨G, c, 0, by simp, hr, by simp⟩
  | @insert e E' heE' ih =>
    have hloop' : ∀ g ∈ E', ¬g.IsDiag := fun g hg => hloop g (Finset.mem_insert_of_mem hg)
    have hdisj' : Disjoint E' G.edges := hdisj.mono_left (Finset.subset_insert e E')
    obtain ⟨G₁, c₁, cost₁, hE₁, hr₁, hcost₁⟩ := ih hr hloop' hdisj'
    have hnd : ¬e.IsDiag := hloop e (Finset.mem_insert_self e E')
    have henot : e ∉ G₁.edges := by
      rw [hE₁, Finset.mem_union]
      rintro (heG | he')
      · exact Finset.disjoint_left.mp hdisj (Finset.mem_insert_self e E') heG
      · exact heE' he'
    have hv : (dynamicGraphSpec n).valid G₁ (.insertEdge e) := ⟨hnd, henot⟩
    obtain ⟨_, c₂, t, he⟩ := R.total (.insertEdge e) hr₁ hv
    obtain ⟨G₂, hst, hr₂, hpot⟩ := A.step hr₁ hv he
    refine ⟨G₂, c₂, cost₁ + w t, ?_, hr₂, ?_⟩
    · rw [hst, hE₁]; ext x; simp
    · rw [Finset.card_insert_of_notMem heE']; nlinarith

/-- Batch-delete a subset `E ⊆ G.edges` from an amortized dynamic graph structure `R`, telescoping
potential cleanly with total amortized cost `≤ E.card * U_upd`. -/
theorem dynamicGraph_deleteMany_amortized {n U_upd : ℕ} {C τ : Type}
    {exec : Execution (dynamicGraphSpec n) C τ}
    (R : StateTransitionImpl (dynamicGraphSpec n) exec) {w : τ → ℕ}
    {Φ : DynamicGraphState n → C → ℕ}
    (A : Amortized R w Φ (fun _ _ => U_upd))
    {G : DynamicGraphState n} {c : C} (hr : R.rep G c)
    (E : Finset (Sym2 (Fin n))) (hsub : E ⊆ G.edges) :
    ∃ (G' : DynamicGraphState n) (c' : C) (cost : ℕ),
      G'.edges = G.edges \ E ∧ R.rep G' c' ∧ cost + Φ G' c' ≤ E.card * U_upd + Φ G c := by
  classical
  induction E using Finset.induction generalizing G c with
  | empty => exact ⟨G, c, 0, by simp, hr, by simp⟩
  | @insert e E' heE' ih =>
    have hsub' : E' ⊆ G.edges := (Finset.subset_insert e E').trans hsub
    obtain ⟨G₁, c₁, cost₁, hE₁, hr₁, hcost₁⟩ := ih hr hsub'
    have he_in : e ∈ G₁.edges := by
      rw [hE₁, Finset.mem_sdiff]
      exact ⟨hsub (Finset.mem_insert_self e E'), heE'⟩
    have hv : (dynamicGraphSpec n).valid G₁ (.deleteEdge e) := he_in
    obtain ⟨_, c₂, t, he⟩ := R.total (.deleteEdge e) hr₁ hv
    obtain ⟨G₂, hst, hr₂, hpot⟩ := A.step hr₁ hv he
    refine ⟨G₂, c₂, cost₁ + w t, ?_, hr₂, ?_⟩
    · rw [hst, hE₁]; ext x; simp; tauto
    · rw [Finset.card_insert_of_notMem heE']; nlinarith

end BatchDynamicUpdates

end Papers.arxiv_2509_05157
