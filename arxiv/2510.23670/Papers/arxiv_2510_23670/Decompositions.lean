module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Audace A. V. Dossou-Olory, Eric O.
   Andriantiana, "On the average size of $1$-nearly independent vertex sets in graphs",
   arXiv:2510.23670, https://arxiv.org/abs/2510.23670. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2510_23670.DeleteVerts
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-!
# Vertex-Deletion and Edge-Partition Decompositions for $1$-Nearly Independent Sets

This module formalizes the vertex-deletion recurrences, edge-partition expansions, and
weighted-average representation for $1$-nearly independent vertex sets from Dossou-Olory and
Andriantiana, *On the average size of $1$-nearly independent vertex sets in graphs*
(`arXiv:2510.23670`).

## Main declarations

- `card_nearlyIndepSetsOneEdge_filter_card`, `card_nearlyIndepSetsOneEdge`,
  `sum_card_nearlyIndepSetsOneEdge`, `avgSizeOneEdge_eq_two_add_avgSize_zero`: exact
  description of the fiber $\mathcal{S}_1^e(G)$ and $av_1(G, e)$.
- `sigmaCard_one_eq_sum_edges`, `nearlyIndepPoly_one_eq_sum_edges`,
  `sigma_one_eq_sum_edges`, `sizeSum_one_eq_sum_edges`, `sizeSum_one_eq_sum_edges_avgSize`:
  edge-partition expansions over $E(G)$.
- `sigmaCard_one_eq_delete_vertex`, `nearlyIndepPoly_one_eq_delete_vertex`,
  `sigma_one_eq_delete_vertex`, `sizeSum_one_eq_delete_vertex`: vertex-deletion recurrences
  for $1$-nearly independent vertex sets.
- `avgSize_one_eq_two_add_ratio`, `avgSize_one_eq_two_add_weighted_avg`,
  `avgSize_one_le_two_add_of_forall_edge`, `avgSize_one_lt_two_add_of_forall_le_exists_lt`,
  `two_add_le_avgSize_one_of_forall_edge`, `exists_edge_avgSize_zero_le_avgSize_one_le`:
  weighted-average representation of $av_1(G)$ and edge-extremal bounds.

## Source correspondence

- Section 2 (`\label{Sect:Prelim}`): vertex-deletion count formula (line 221), `\label{lem:g-v}`,
  edge-partition count formula (lines 285--286), `\label{av1Exp}`, `\label{av_1Instance}`.
- Section 3 (`\label{Sect: extr}`): $av_1(G, e)$ identity (lines 866--874).

## Formalization notes

- In Lemma 7 (`\label{av_1Instance}`, line 327 of `nearly_vertex.tex`), the upper bound repeats
  $(v_1, u_1)$ instead of $(v_2, u_2)$; `exists_edge_avgSize_zero_le_avgSize_one_le` proves
  the corrected bound with edges $e_1 = u_1 v_1$ and $e_2 = u_2 v_2$ (a counterexample on $P_4$
  to the literal repeated-index inequality is verified in `ErrataCounterexamples.lean`).
-/

public section

namespace Papers.arxiv_2510_23670

open Finset SimpleGraph Polynomial

section EdgeAndVertexPartition

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

private lemma isNearlyIndepSet_one_iff_unique_edge (S : Finset V) :
    isNearlyIndepSet G 1 S ↔
      ∃! e ∈ G.edgeFinset, (∀ x ∈ e, x ∈ S) ∧
        Disjoint (S \ e.toFinset) (edgeNeighborFinset G e) ∧
        G.IsIndepSet ((S \ e.toFinset : Finset V) : Set V) := by
  classical
  rw [isNearlyIndepSet_def, Finset.card_eq_one]
  constructor
  · rintro ⟨e', he'⟩
    induction e' using Sym2.ind with
    | _ u v =>
      have hadj : G.Adj u.1 v.1 := by
        have hmem : s(u, v) ∈ (G.induce (S : Set V)).edgeFinset := by
          rw [he']
          exact Finset.mem_singleton_self _
        rwa [SimpleGraph.mem_edgeFinset] at hmem
      refine ⟨s(u.1, v.1), ?_, ?_⟩
      · refine ⟨SimpleGraph.mem_edgeFinset.mpr hadj, ?_, ?_, ?_⟩
        · intro x hx
          rw [Sym2.mem_iff] at hx
          rcases hx with rfl | rfl
          · exact u.2
          · exact v.2
        · rw [Finset.disjoint_left]
          intro w hw hwn
          simp only [Finset.mem_sdiff, Sym2.mem_toFinset, Sym2.mem_iff, not_or] at hw
          rw [edgeNeighborFinset_mk, Finset.mem_union, SimpleGraph.mem_neighborFinset,
            SimpleGraph.mem_neighborFinset] at hwn
          rcases hwn with hvw | huw
          · have hmem : s(v, ⟨w, hw.1⟩) ∈ (G.induce (S : Set V)).edgeFinset :=
              SimpleGraph.mem_edgeFinset.mpr hvw
            rw [he', Finset.mem_singleton, Sym2.eq_iff] at hmem
            rcases hmem with ⟨_, h2⟩ | ⟨_, h2⟩
            · exact hw.2.2 (congrArg Subtype.val h2)
            · exact hw.2.1 (congrArg Subtype.val h2)
          · have hmem : s(u, ⟨w, hw.1⟩) ∈ (G.induce (S : Set V)).edgeFinset :=
              SimpleGraph.mem_edgeFinset.mpr huw
            rw [he', Finset.mem_singleton, Sym2.eq_iff] at hmem
            rcases hmem with ⟨_, h2⟩ | ⟨_, h2⟩
            · exact hw.2.2 (congrArg Subtype.val h2)
            · exact hw.2.1 (congrArg Subtype.val h2)
        · rw [SimpleGraph.isIndepSet_iff]
          intro a ha b hb _ hadj_ab
          simp only [Finset.mem_coe, Finset.mem_sdiff, Sym2.mem_toFinset, Sym2.mem_iff,
            not_or] at ha hb
          have hmem : s(⟨a, ha.1⟩, ⟨b, hb.1⟩) ∈ (G.induce (S : Set V)).edgeFinset :=
            SimpleGraph.mem_edgeFinset.mpr hadj_ab
          rw [he', Finset.mem_singleton, Sym2.eq_iff] at hmem
          rcases hmem with ⟨h1, _⟩ | ⟨h1, _⟩
          · exact ha.2.1 (congrArg Subtype.val h1)
          · exact ha.2.2 (congrArg Subtype.val h1)
      · intro e₂ ⟨he₂E, he₂S, _, _⟩
        induction e₂ using Sym2.ind with
        | _ a b =>
          have haS : a ∈ S := he₂S a (Sym2.mem_mk_left a b)
          have hbS : b ∈ S := he₂S b (Sym2.mem_mk_right a b)
          have hadj₂ : G.Adj a b := SimpleGraph.mem_edgeFinset.mp he₂E
          have hmem₂ : s(⟨a, haS⟩, ⟨b, hbS⟩) ∈ (G.induce (S : Set V)).edgeFinset :=
            SimpleGraph.mem_edgeFinset.mpr hadj₂
          rw [he', Finset.mem_singleton] at hmem₂
          exact congrArg (Sym2.map Subtype.val) hmem₂
  · rintro ⟨e, ⟨heE, heS, hdisj, hind⟩, _⟩
    induction e using Sym2.ind with
    | _ u v =>
      have hadj : G.Adj u v := SimpleGraph.mem_edgeFinset.mp heE
      have huS : u ∈ S := heS u (Sym2.mem_mk_left u v)
      have hvS : v ∈ S := heS v (Sym2.mem_mk_right u v)
      refine ⟨s(⟨u, huS⟩, ⟨v, hvS⟩), ?_⟩
      ext e'
      induction e' using Sym2.ind with
      | _ a b =>
        simp only [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet, SimpleGraph.induce_adj,
          Finset.mem_singleton, Sym2.eq_iff, Subtype.ext_iff]
        constructor
        · intro hadj_ab
          have hab : a.1 ≠ b.1 := G.ne_of_adj hadj_ab
          by_cases ha : a.1 ∈ (s(u, v) : Sym2 V).toFinset <;>
            by_cases hb : b.1 ∈ (s(u, v) : Sym2 V).toFinset
          · simp only [Sym2.mem_toFinset, Sym2.mem_iff] at ha hb
            rcases ha with ha | ha <;> rcases hb with hb | hb
            · exact (hab (ha.trans hb.symm)).elim
            · exact Or.inl ⟨ha, hb⟩
            · exact Or.inr ⟨ha, hb⟩
            · exact (hab (ha.trans hb.symm)).elim
          · exfalso
            have hb_sdiff : b.1 ∈ S \ (s(u, v) : Sym2 V).toFinset :=
              Finset.mem_sdiff.mpr ⟨b.2, hb⟩
            have hb_N : b.1 ∈ edgeNeighborFinset G s(u, v) := by
              rw [edgeNeighborFinset_mk, Finset.mem_union, SimpleGraph.mem_neighborFinset,
                SimpleGraph.mem_neighborFinset]
              simp only [Sym2.mem_toFinset, Sym2.mem_iff] at ha
              rcases ha with ha | ha
              · exact Or.inr (ha ▸ hadj_ab)
              · exact Or.inl (ha ▸ hadj_ab)
            exact Finset.disjoint_left.mp hdisj hb_sdiff hb_N
          · exfalso
            have ha_sdiff : a.1 ∈ S \ (s(u, v) : Sym2 V).toFinset :=
              Finset.mem_sdiff.mpr ⟨a.2, ha⟩
            have ha_N : a.1 ∈ edgeNeighborFinset G s(u, v) := by
              rw [edgeNeighborFinset_mk, Finset.mem_union, SimpleGraph.mem_neighborFinset,
                SimpleGraph.mem_neighborFinset]
              simp only [Sym2.mem_toFinset, Sym2.mem_iff] at hb
              rcases hb with hb | hb
              · exact Or.inr (hb ▸ hadj_ab.symm)
              · exact Or.inl (hb ▸ hadj_ab.symm)
            exact Finset.disjoint_left.mp hdisj ha_sdiff ha_N
          · exfalso
            exact hind (Finset.mem_coe.mpr (Finset.mem_sdiff.mpr ⟨a.2, ha⟩))
              (Finset.mem_coe.mpr (Finset.mem_sdiff.mpr ⟨b.2, hb⟩)) hab hadj_ab
        · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
          · rw [h1, h2]; exact hadj
          · rw [h1, h2]; exact hadj.symm

private lemma card_toFinset_of_mem_edgeFinset {e : Sym2 V} (he : e ∈ G.edgeFinset) :
    e.toFinset.card = 2 := by
  induction e using Sym2.ind with
  | _ u v =>
    have huv : u ≠ v := G.ne_of_adj (SimpleGraph.mem_edgeFinset.mp he)
    simp [Sym2.toFinset_mk_eq, Finset.card_pair huv]

private lemma mem_nearlyIndepSetsOneEdge_iff_split {e : Sym2 V} (he : e ∈ G.edgeFinset)
    (S : Finset V) :
    S ∈ nearlyIndepSetsOneEdge G e ↔
      (∀ x ∈ e, x ∈ S) ∧ Disjoint (S \ e.toFinset) (edgeNeighborFinset G e) ∧
        isNearlyIndepSet G 0 (S \ e.toFinset) := by
  rw [mem_nearlyIndepSetsOneEdge, isNearlyIndepSet_zero_iff]
  constructor
  · rintro ⟨h1, heS⟩
    obtain ⟨e', ⟨he'E, he'S, hdisj, hind⟩, _⟩ :=
      (isNearlyIndepSet_one_iff_unique_edge G S).mp h1
    have heq : e = e' := by
      induction e using Sym2.ind with
      | _ u v =>
        have hadj : G.Adj u v := SimpleGraph.mem_edgeFinset.mp he
        have huS : u ∈ S := heS u (Sym2.mem_mk_left u v)
        have hvS : v ∈ S := heS v (Sym2.mem_mk_right u v)
        classical
        rw [isNearlyIndepSet_def, Finset.card_eq_one] at h1
        rcases h1 with ⟨e0, he0⟩
        have hmem_e : s((⟨u, huS⟩ : (S : Set V)), (⟨v, hvS⟩ : (S : Set V))) ∈
            (G.induce (S : Set V)).edgeFinset :=
          SimpleGraph.mem_edgeFinset.mpr hadj
        rw [he0, Finset.mem_singleton] at hmem_e
        induction e' using Sym2.ind with
        | _ a b =>
          have haS : a ∈ S := he'S a (Sym2.mem_mk_left a b)
          have hbS : b ∈ S := he'S b (Sym2.mem_mk_right a b)
          have hadj' : G.Adj a b := SimpleGraph.mem_edgeFinset.mp he'E
          have hmem_e' : s((⟨a, haS⟩ : (S : Set V)), (⟨b, hbS⟩ : (S : Set V))) ∈
              (G.induce (S : Set V)).edgeFinset :=
            SimpleGraph.mem_edgeFinset.mpr hadj'
          rw [he0, Finset.mem_singleton] at hmem_e'
          have hsub : s((⟨u, huS⟩ : (S : Set V)), (⟨v, hvS⟩ : (S : Set V))) =
              s((⟨a, haS⟩ : (S : Set V)), (⟨b, hbS⟩ : (S : Set V))) :=
            hmem_e.trans hmem_e'.symm
          exact congrArg (Sym2.map Subtype.val) hsub
    subst heq
    exact ⟨heS, hdisj, hind⟩
  · rintro ⟨heS, hdisj, hind⟩
    refine ⟨(isNearlyIndepSet_one_iff_unique_edge G S).mpr ⟨e, ⟨he, heS, hdisj, hind⟩, ?_⟩, heS⟩
    intro e₂ ⟨he₂E, he₂S, _, _⟩
    induction e₂ using Sym2.ind with
    | _ a b =>
      have hadj : G.Adj a b := SimpleGraph.mem_edgeFinset.mp he₂E
      have hab : a ≠ b := G.ne_of_adj hadj
      have haS : a ∈ S := he₂S a (Sym2.mem_mk_left a b)
      have hbS : b ∈ S := he₂S b (Sym2.mem_mk_right a b)
      by_cases ha : a ∈ e.toFinset <;> by_cases hb : b ∈ e.toFinset
      · induction e using Sym2.ind with
        | _ u v =>
          simp only [Sym2.mem_toFinset, Sym2.mem_iff] at ha hb
          rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
          · exact (hab rfl).elim
          · rfl
          · exact Sym2.eq_swap
          · exact (hab rfl).elim
      · exfalso
        have hb_sdiff : b ∈ S \ e.toFinset := Finset.mem_sdiff.mpr ⟨hbS, hb⟩
        have hb_N : b ∈ edgeNeighborFinset G e := by
          induction e using Sym2.ind with
          | _ u v =>
            rw [edgeNeighborFinset_mk, Finset.mem_union, SimpleGraph.mem_neighborFinset,
              SimpleGraph.mem_neighborFinset]
            simp only [Sym2.mem_toFinset, Sym2.mem_iff] at ha
            rcases ha with rfl | rfl
            · exact Or.inr hadj
            · exact Or.inl hadj
        exact Finset.disjoint_left.mp hdisj hb_sdiff hb_N
      · exfalso
        have ha_sdiff : a ∈ S \ e.toFinset := Finset.mem_sdiff.mpr ⟨haS, ha⟩
        have ha_N : a ∈ edgeNeighborFinset G e := by
          induction e using Sym2.ind with
          | _ u v =>
            rw [edgeNeighborFinset_mk, Finset.mem_union, SimpleGraph.mem_neighborFinset,
              SimpleGraph.mem_neighborFinset]
            simp only [Sym2.mem_toFinset, Sym2.mem_iff] at hb
            rcases hb with rfl | rfl
            · exact Or.inr hadj.symm
            · exact Or.inl hadj.symm
        exact Finset.disjoint_left.mp hdisj ha_sdiff ha_N
      · exfalso
        exact hind (Finset.mem_coe.mpr (Finset.mem_sdiff.mpr ⟨haS, ha⟩))
          (Finset.mem_coe.mpr (Finset.mem_sdiff.mpr ⟨hbS, hb⟩)) hab hadj

/-- Size-stratified count of $\mathcal{S}_1^e(G)$: for $k \ge 2$,
$|\mathcal{S}_{1, k}^e(G)| = \sigma_0(G - (N(v) \cup N(u)), k - 2)$. -/
theorem card_nearlyIndepSetsOneEdge_filter_card {e : Sym2 V} (he : e ∈ G.edgeFinset)
    {k : ℕ} (hk : 2 ≤ k) :
    ((nearlyIndepSetsOneEdge G e).filter (fun S ↦ S.card = k)).card =
      sigmaCard (deleteVerts G (edgeNeighborFinset G e)) 0 (k - 2) := by
  classical
  rw [sigmaCard_deleteVerts_eq]
  have hecard : e.toFinset.card = 2 := card_toFinset_of_mem_edgeFinset G he
  have hesub : e.toFinset ⊆ edgeNeighborFinset G e := fun x hx ↦
    mem_edgeNeighborFinset_of_mem G he (Sym2.mem_toFinset.mp hx)
  refine Finset.card_bij (fun S _ ↦ S \ e.toFinset) ?_ ?_ ?_
  · intro S hS
    simp only [Finset.mem_filter] at hS ⊢
    obtain ⟨heS, hdisj, hind⟩ := (mem_nearlyIndepSetsOneEdge_iff_split G he S).mp hS.1
    have hsub : e.toFinset ⊆ S := fun x hx ↦ heS x (Sym2.mem_toFinset.mp hx)
    refine ⟨(mem_nearlyIndepSets G).mpr hind, ?_, hdisj⟩
    rw [Finset.card_sdiff_of_subset hsub, hS.2, hecard]
  · intro S₁ hS₁ S₂ hS₂ h
    simp only [Finset.mem_filter] at hS₁ hS₂
    obtain ⟨heS₁, _, _⟩ := (mem_nearlyIndepSetsOneEdge_iff_split G he S₁).mp hS₁.1
    obtain ⟨heS₂, _, _⟩ := (mem_nearlyIndepSetsOneEdge_iff_split G he S₂).mp hS₂.1
    have h1 : e.toFinset ⊆ S₁ := fun x hx ↦ heS₁ x (Sym2.mem_toFinset.mp hx)
    have h2 : e.toFinset ⊆ S₂ := fun x hx ↦ heS₂ x (Sym2.mem_toFinset.mp hx)
    rw [← Finset.sdiff_union_of_subset h1, ← Finset.sdiff_union_of_subset h2, h]
  · intro T hT
    simp only [Finset.mem_filter, mem_nearlyIndepSets] at hT
    have hdisj_e : Disjoint T e.toFinset := Disjoint.mono_right hesub hT.2.2
    refine ⟨T ∪ e.toFinset, ?_, Finset.union_sdiff_cancel_right hdisj_e⟩
    simp only [Finset.mem_filter]
    refine ⟨(mem_nearlyIndepSetsOneEdge_iff_split G he (T ∪ e.toFinset)).mpr ?_, ?_⟩
    · refine ⟨fun x hx ↦ Finset.mem_union_right T (Sym2.mem_toFinset.mpr hx), ?_, ?_⟩
      · rw [Finset.union_sdiff_cancel_right hdisj_e]; exact hT.2.2
      · rw [Finset.union_sdiff_cancel_right hdisj_e]; exact hT.1
    · rw [Finset.card_union_of_disjoint hdisj_e, hT.2.1, hecard]
      omega

/-- Cardinality of $\mathcal{S}_1^e(G)$ equals $\sigma_0(G - (N(v) \cup N(u)))$. -/
theorem card_nearlyIndepSetsOneEdge {e : Sym2 V} (he : e ∈ G.edgeFinset) :
    (nearlyIndepSetsOneEdge G e).card = sigma (deleteVerts G (edgeNeighborFinset G e)) 0 := by
  classical
  rw [sigma_deleteVerts_eq]
  have hesub : e.toFinset ⊆ edgeNeighborFinset G e := fun x hx ↦
    mem_edgeNeighborFinset_of_mem G he (Sym2.mem_toFinset.mp hx)
  refine Finset.card_bij (fun S _ ↦ S \ e.toFinset) ?_ ?_ ?_
  · intro S hS
    obtain ⟨_, hdisj, hind⟩ := (mem_nearlyIndepSetsOneEdge_iff_split G he S).mp hS
    exact Finset.mem_filter.mpr ⟨(mem_nearlyIndepSets G).mpr hind, hdisj⟩
  · intro S₁ hS₁ S₂ hS₂ h
    obtain ⟨heS₁, _, _⟩ := (mem_nearlyIndepSetsOneEdge_iff_split G he S₁).mp hS₁
    obtain ⟨heS₂, _, _⟩ := (mem_nearlyIndepSetsOneEdge_iff_split G he S₂).mp hS₂
    have h1 : e.toFinset ⊆ S₁ := fun x hx ↦ heS₁ x (Sym2.mem_toFinset.mp hx)
    have h2 : e.toFinset ⊆ S₂ := fun x hx ↦ heS₂ x (Sym2.mem_toFinset.mp hx)
    rw [← Finset.sdiff_union_of_subset h1, ← Finset.sdiff_union_of_subset h2, h]
  · intro T hT
    simp only [Finset.mem_filter, mem_nearlyIndepSets] at hT
    have hdisj_e : Disjoint T e.toFinset := Disjoint.mono_right hesub hT.2
    refine ⟨T ∪ e.toFinset, ?_, Finset.union_sdiff_cancel_right hdisj_e⟩
    refine (mem_nearlyIndepSetsOneEdge_iff_split G he (T ∪ e.toFinset)).mpr ?_
    refine ⟨fun x hx ↦ Finset.mem_union_right T (Sym2.mem_toFinset.mpr hx), ?_, ?_⟩
    · rw [Finset.union_sdiff_cancel_right hdisj_e]; exact hT.2
    · rw [Finset.union_sdiff_cancel_right hdisj_e]; exact hT.1

/-- Sum of cardinalities over $\mathcal{S}_1^e(G)$ equals
$2 \sigma_0(G - (N(v) \cup N(u))) + S_0(G - (N(v) \cup N(u)))$. -/
theorem sum_card_nearlyIndepSetsOneEdge {e : Sym2 V} (he : e ∈ G.edgeFinset) :
    ∑ S ∈ nearlyIndepSetsOneEdge G e, S.card =
      2 * sigma (deleteVerts G (edgeNeighborFinset G e)) 0 +
        sizeSum (deleteVerts G (edgeNeighborFinset G e)) 0 := by
  classical
  rw [sigma_deleteVerts_eq, sizeSum_deleteVerts_eq]
  have hecard : e.toFinset.card = 2 := card_toFinset_of_mem_edgeFinset G he
  have hesub : e.toFinset ⊆ edgeNeighborFinset G e := fun x hx ↦
    mem_edgeNeighborFinset_of_mem G he (Sym2.mem_toFinset.mp hx)
  have hsum :
      2 * ((nearlyIndepSets G 0).filter (fun S ↦ Disjoint S (edgeNeighborFinset G e))).card +
        ∑ S ∈ (nearlyIndepSets G 0).filter (fun S ↦ Disjoint S (edgeNeighborFinset G e)), S.card =
      ∑ S ∈ (nearlyIndepSets G 0).filter (fun S ↦ Disjoint S (edgeNeighborFinset G e)),
        (S.card + 2) := by
    rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, mul_comm, add_comm]
  rw [hsum]
  refine Finset.sum_bij (fun S _ ↦ S \ e.toFinset) ?_ ?_ ?_ ?_
  · intro S hS
    obtain ⟨_, hdisj, hind⟩ := (mem_nearlyIndepSetsOneEdge_iff_split G he S).mp hS
    exact Finset.mem_filter.mpr ⟨(mem_nearlyIndepSets G).mpr hind, hdisj⟩
  · intro S₁ hS₁ S₂ hS₂ h
    obtain ⟨heS₁, _, _⟩ := (mem_nearlyIndepSetsOneEdge_iff_split G he S₁).mp hS₁
    obtain ⟨heS₂, _, _⟩ := (mem_nearlyIndepSetsOneEdge_iff_split G he S₂).mp hS₂
    have h1 : e.toFinset ⊆ S₁ := fun x hx ↦ heS₁ x (Sym2.mem_toFinset.mp hx)
    have h2 : e.toFinset ⊆ S₂ := fun x hx ↦ heS₂ x (Sym2.mem_toFinset.mp hx)
    rw [← Finset.sdiff_union_of_subset h1, ← Finset.sdiff_union_of_subset h2, h]
  · intro T hT
    simp only [Finset.mem_filter, mem_nearlyIndepSets] at hT
    have hdisj_e : Disjoint T e.toFinset := Disjoint.mono_right hesub hT.2
    refine ⟨T ∪ e.toFinset, ?_, Finset.union_sdiff_cancel_right hdisj_e⟩
    refine (mem_nearlyIndepSetsOneEdge_iff_split G he (T ∪ e.toFinset)).mpr ?_
    refine ⟨fun x hx ↦ Finset.mem_union_right T (Sym2.mem_toFinset.mpr hx), ?_, ?_⟩
    · rw [Finset.union_sdiff_cancel_right hdisj_e]; exact hT.2
    · rw [Finset.union_sdiff_cancel_right hdisj_e]; exact hT.1
  · intro S hS
    obtain ⟨heS, _, _⟩ := (mem_nearlyIndepSetsOneEdge_iff_split G he S).mp hS
    have hsub : e.toFinset ⊆ S := fun x hx ↦ heS x (Sym2.mem_toFinset.mp hx)
    have hcard := Finset.card_sdiff_add_card_eq_card hsub
    omega

/-- For every edge $e = uv \in E(G)$, $av_1(G, e) = 2 + av_0(G - (N(v) \cup N(u)))$. -/
theorem avgSizeOneEdge_eq_two_add_avgSize_zero {e : Sym2 V} (he : e ∈ G.edgeFinset) :
    avgSizeOneEdge G e = 2 + avgSize (deleteVerts G (edgeNeighborFinset G e)) 0 := by
  have hpos : (sigma (deleteVerts G (edgeNeighborFinset G e)) 0 : ℚ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (sigma_zero_ne_zero _)
  rw [avgSizeOneEdge_def, avgSize_def, ← Nat.cast_sum, sum_card_nearlyIndepSetsOneEdge G he,
    card_nearlyIndepSetsOneEdge G he]
  push_cast
  field_simp

private lemma nearlyIndepSets_one_eq_biUnion_edge :
    nearlyIndepSets G 1 = G.edgeFinset.biUnion (fun e ↦ nearlyIndepSetsOneEdge G e) := by
  ext S
  simp only [Finset.mem_biUnion, mem_nearlyIndepSets, mem_nearlyIndepSetsOneEdge]
  constructor
  · intro hS
    obtain ⟨e, ⟨heE, heS, _, _⟩, _⟩ := (isNearlyIndepSet_one_iff_unique_edge G S).mp hS
    exact ⟨e, heE, hS, heS⟩
  · rintro ⟨_, _, hS, _⟩
    exact hS

private lemma pairwiseDisjoint_nearlyIndepSetsOneEdge {W : Type*} [Fintype W] (H : SimpleGraph W)
    [DecidableRel H.Adj] :
    (H.edgeFinset : Set (Sym2 W)).PairwiseDisjoint (fun e ↦ nearlyIndepSetsOneEdge H e) := by
  classical
  intro e₁ he₁ e₂ he₂ hne
  rw [Function.onFun, Finset.disjoint_left]
  intro S hS₁ hS₂
  have h1 := (mem_nearlyIndepSetsOneEdge_iff_split H he₁ S).mp hS₁
  have h2 := (mem_nearlyIndepSetsOneEdge_iff_split H he₂ S).mp hS₂
  have hS : isNearlyIndepSet H 1 S := ((mem_nearlyIndepSetsOneEdge H).mp hS₁).1
  obtain ⟨e₀, _, huniq⟩ := (isNearlyIndepSet_one_iff_unique_edge H S).mp hS
  have heq₁ : e₁ = e₀ := huniq e₁ ⟨he₁, h1.1, h1.2.1, (isNearlyIndepSet_zero_iff H _).mp h1.2.2⟩
  have heq₂ : e₂ = e₀ := huniq e₂ ⟨he₂, h2.1, h2.2.1, (isNearlyIndepSet_zero_iff H _).mp h2.2.2⟩
  exact hne (heq₁.trans heq₂.symm)

/-- Edge-partition identity for $\sigma_1(G, k)$ with $k \ge 2$:
$\sigma_1(G, k) = \sum_{uv \in E} \sigma_0(G - (N(v) \cup N(u)), k - 2)$. -/
theorem sigmaCard_one_eq_sum_edges {k : ℕ} (hk : 2 ≤ k) :
    sigmaCard G 1 k =
      ∑ e ∈ G.edgeFinset, sigmaCard (deleteVerts G (edgeNeighborFinset G e)) 0 (k - 2) := by
  rw [sigmaCard_def, nearlyIndepSets_one_eq_biUnion_edge G, Finset.filter_biUnion,
    Finset.card_biUnion]
  · refine Finset.sum_congr rfl fun e he ↦ card_nearlyIndepSetsOneEdge_filter_card G he hk
  · intro e₁ he₁ e₂ he₂ hne
    exact Disjoint.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _)
      (pairwiseDisjoint_nearlyIndepSetsOneEdge G he₁ he₂ hne)

/-- Edge-partition polynomial expansion:
$I_1(G; x) = x^2 \sum_{uv \in E} I_0(G - (N(v) \cup N(u)); x)$. -/
theorem nearlyIndepPoly_one_eq_sum_edges :
    nearlyIndepPoly G 1 =
      X ^ 2 * ∑ e ∈ G.edgeFinset, nearlyIndepPoly (deleteVerts G (edgeNeighborFinset G e)) 0 := by
  ext k
  rw [Polynomial.coeff_X_pow_mul']
  have hsum_coeff : ∀ m, (∑ e ∈ G.edgeFinset,
      nearlyIndepPoly (deleteVerts G (edgeNeighborFinset G e)) 0).coeff m =
      ∑ e ∈ G.edgeFinset, (sigmaCard (deleteVerts G (edgeNeighborFinset G e)) 0 m : ℚ) := by
    intro m
    change Polynomial.lcoeff ℚ m _ = _
    rw [map_sum]
    refine Finset.sum_congr rfl fun e _ ↦ coeff_nearlyIndepPoly _ 0 m
  rw [coeff_nearlyIndepPoly, hsum_coeff]
  split_ifs with hk
  · rw [sigmaCard_one_eq_sum_edges G hk, Nat.cast_sum]
  · have hlt : k < 2 := by omega
    simp [sigmaCard_one_of_lt_two G hlt]

/-- Edge-partition count formula:
$\sigma_1(G) = \sum_{uv \in E} \sigma_0(G - (N(v) \cup N(u)))$. -/
theorem sigma_one_eq_sum_edges :
    sigma G 1 = ∑ e ∈ G.edgeFinset, sigma (deleteVerts G (edgeNeighborFinset G e)) 0 := by
  have hev := congrArg (Polynomial.eval 1) (nearlyIndepPoly_one_eq_sum_edges G)
  have hsum : (∑ e ∈ G.edgeFinset,
      nearlyIndepPoly (deleteVerts G (edgeNeighborFinset G e)) 0).eval 1 =
      ∑ e ∈ G.edgeFinset, (sigma (deleteVerts G (edgeNeighborFinset G e)) 0 : ℚ) := by
    change Polynomial.evalRingHom 1 _ = _
    rw [map_sum]
    refine Finset.sum_congr rfl fun e _ ↦ eval_one_nearlyIndepPoly _ 0
  simp only [eval_one_nearlyIndepPoly, Polynomial.eval_mul, Polynomial.eval_pow,
    Polynomial.eval_X, one_pow, one_mul] at hev
  rw [hsum, ← Nat.cast_sum] at hev
  exact_mod_cast hev

/-- Edge-partition size-sum formula:
$S_1(G) = \sum_{uv \in E} (2 \sigma_0(G - (N(v) \cup N(u))) + S_0(G - (N(v) \cup N(u))))$. -/
theorem sizeSum_one_eq_sum_edges :
    sizeSum G 1 =
      ∑ e ∈ G.edgeFinset,
        (2 * sigma (deleteVerts G (edgeNeighborFinset G e)) 0 +
          sizeSum (deleteVerts G (edgeNeighborFinset G e)) 0) := by
  rw [sizeSum_def, nearlyIndepSets_one_eq_biUnion_edge G, Finset.sum_biUnion]
  · refine Finset.sum_congr rfl fun e he ↦ sum_card_nearlyIndepSetsOneEdge G he
  · exact pairwiseDisjoint_nearlyIndepSetsOneEdge G

/-- Weighted edge-partition size-sum formula in $\mathbb{Q}$:
$S_1(G) = \sum_{uv \in E} \sigma_0(G - (N(v) \cup N(u))) (2 + av_0(G - (N(v) \cup N(u))))$. -/
theorem sizeSum_one_eq_sum_edges_avgSize :
    (sizeSum G 1 : ℚ) =
      ∑ e ∈ G.edgeFinset,
        (sigma (deleteVerts G (edgeNeighborFinset G e)) 0 : ℚ) *
          (2 + avgSize (deleteVerts G (edgeNeighborFinset G e)) 0) := by
  rw [sizeSum_one_eq_sum_edges, Nat.cast_sum]
  refine Finset.sum_congr rfl fun e _ ↦ ?_
  have hpos : (sigma (deleteVerts G (edgeNeighborFinset G e)) 0 : ℚ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (sigma_zero_ne_zero _)
  rw [avgSize_def]
  push_cast
  field_simp

omit [DecidableRel G.Adj] in
private lemma isNearlyIndepSet_one_insert_disjoint_iff {S : Finset V} {v : V}
    (hdisj : Disjoint S (G.closedNeighborFinset v)) :
    isNearlyIndepSet G 1 (insert v S) ↔ isNearlyIndepSet G 1 S := by
  classical
  rw [isNearlyIndepSet_def, isNearlyIndepSet_def]
  have hbij :
      (G.induce (S : Set V)).edgeFinset.card =
        (G.induce ((insert v S : Finset V) : Set V)).edgeFinset.card := by
    let emb : (S : Set V) ↪ ((insert v S : Finset V) : Set V) :=
      ⟨fun x ↦ ⟨x.1, by simp⟩,
        fun ⟨_, _⟩ ⟨_, _⟩ h ↦ by cases h; rfl⟩
    refine Finset.card_bij (fun e _ ↦ Sym2.map emb e) ?_ ?_ ?_
    · intro e he
      induction e using Sym2.ind with
      | _ a b =>
        rw [SimpleGraph.mem_edgeFinset] at he ⊢
        exact he
    · intro e₁ _ e₂ _ h
      exact Sym2.map.injective emb.injective h
    · intro e he
      induction e using Sym2.ind with
      | _ a b =>
        rw [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet, SimpleGraph.induce_adj] at he
        have ha : a.1 ∈ S := by
          have ha' : a.1 = v ∨ a.1 ∈ S := by simpa using a.2
          rcases ha' with ha_eq | haS
          · exfalso
            have hb' : b.1 = v ∨ b.1 ∈ S := by simpa using b.2
            rcases hb' with hb_eq | hbS
            · exact G.ne_of_adj he (ha_eq.trans hb_eq.symm)
            · exact Finset.disjoint_left.mp hdisj hbS
                ((SimpleGraph.mem_closedNeighborFinset G v _).mpr
                  (Or.inr (by rw [ha_eq] at he; exact he)))
          · exact haS
        have hb : b.1 ∈ S := by
          have hb' : b.1 = v ∨ b.1 ∈ S := by simpa using b.2
          rcases hb' with hb_eq | hbS
          · exfalso
            exact Finset.disjoint_left.mp hdisj ha
              ((SimpleGraph.mem_closedNeighborFinset G v _).mpr
                (Or.inr (by rw [hb_eq] at he; exact he.symm)))
          · exact hbS
        refine ⟨s(⟨a.1, ha⟩, ⟨b.1, hb⟩), SimpleGraph.mem_edgeFinset.mpr he, rfl⟩
  omega

/-- Vertex-deletion recurrence for $\sigma_1(G, k)$ with $k \ge 2$:
$\sigma_1(G, k) = \sigma_1(G - v, k) + \sigma_1(G - N[v], k - 1)
  + \sum_{u \in N(v)} \sigma_0(G - (N(v) \cup N(u)), k - 2)$. -/
theorem sigmaCard_one_eq_delete_vertex (v : V) {k : ℕ} (hk : 2 ≤ k) :
    sigmaCard G 1 k =
      sigmaCard (deleteVerts G {v}) 1 k +
        sigmaCard (deleteVerts G (G.closedNeighborFinset v)) 1 (k - 1) +
        ∑ u ∈ G.neighborFinset v,
          sigmaCard (deleteVerts G (edgeNeighborFinset G s(v, u))) 0 (k - 2) := by
  classical
  let F := (nearlyIndepSets G 1).filter (fun S ↦ S.card = k)
  let A := F.filter (fun S ↦ v ∉ S)
  let B := F.filter (fun S ↦ v ∈ S ∧ Disjoint (S.erase v) (G.closedNeighborFinset v))
  let C := (G.neighborFinset v).biUnion
    (fun u ↦ (nearlyIndepSetsOneEdge G s(v, u)).filter (fun S ↦ S.card = k))
  have hA : A.card = sigmaCard (deleteVerts G {v}) 1 k := by
    rw [sigmaCard_deleteVerts_eq]
    congr 1
    ext S
    simp [A, F]
    tauto
  have hB : B.card = sigmaCard (deleteVerts G (G.closedNeighborFinset v)) 1 (k - 1) := by
    rw [sigmaCard_deleteVerts_eq]
    refine Finset.card_bij (fun S _ ↦ S.erase v) ?_ ?_ ?_
    · intro S hS
      simp only [B, F, Finset.mem_filter, mem_nearlyIndepSets] at hS ⊢
      have hins : insert v (S.erase v) = S := Finset.insert_erase hS.2.1
      have h1 : isNearlyIndepSet G 1 (insert v (S.erase v)) := by rw [hins]; exact hS.1.1
      refine ⟨(isNearlyIndepSet_one_insert_disjoint_iff G hS.2.2).mp h1, ?_, hS.2.2⟩
      have hcard := Finset.card_erase_add_one hS.2.1
      omega
    · intro S₁ hS₁ S₂ hS₂ h
      simp only [B, Finset.mem_filter] at hS₁ hS₂
      rw [← Finset.insert_erase hS₁.2.1, ← Finset.insert_erase hS₂.2.1, h]
    · intro T hT
      simp only [Finset.mem_filter, mem_nearlyIndepSets] at hT
      have hvT : v ∉ T := fun h ↦ Finset.disjoint_left.mp hT.2.2 h (by simp)
      refine ⟨insert v T, ?_, Finset.erase_insert hvT⟩
      simp only [B, F, Finset.mem_filter, mem_nearlyIndepSets]
      refine ⟨⟨(isNearlyIndepSet_one_insert_disjoint_iff G hT.2.2).mpr hT.1, ?_⟩,
        Finset.mem_insert_self v T, by rw [Finset.erase_insert hvT]; exact hT.2.2⟩
      rw [Finset.card_insert_of_notMem hvT, hT.2.1]
      omega
  have hC : C.card = ∑ u ∈ G.neighborFinset v,
      sigmaCard (deleteVerts G (edgeNeighborFinset G s(v, u))) 0 (k - 2) := by
    rw [Finset.card_biUnion]
    · refine Finset.sum_congr rfl fun u hu ↦ ?_
      have he : s(v, u) ∈ G.edgeFinset :=
        SimpleGraph.mem_edgeFinset.mpr ((SimpleGraph.mem_neighborFinset G v u).mp hu)
      exact card_nearlyIndepSetsOneEdge_filter_card G he hk
    · intro u₁ hu₁ u₂ hu₂ hne
      have he₁ : s(v, u₁) ∈ G.edgeFinset :=
        SimpleGraph.mem_edgeFinset.mpr ((SimpleGraph.mem_neighborFinset G v u₁).mp hu₁)
      have he₂ : s(v, u₂) ∈ G.edgeFinset :=
        SimpleGraph.mem_edgeFinset.mpr ((SimpleGraph.mem_neighborFinset G v u₂).mp hu₂)
      have hene : s(v, u₁) ≠ s(v, u₂) := by
        intro heq
        rw [Sym2.eq_iff] at heq
        rcases heq with ⟨_, h2⟩ | ⟨h1, _⟩
        · exact hne h2
        · exact G.ne_of_adj ((SimpleGraph.mem_neighborFinset G v u₂).mp hu₂) h1
      exact Disjoint.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _)
        (pairwiseDisjoint_nearlyIndepSetsOneEdge G he₁ he₂ hene)
  have hAB : Disjoint A B := by
    rw [Finset.disjoint_left]
    intro S hSA hSB
    simp only [A, B, Finset.mem_filter] at hSA hSB
    exact hSA.2 hSB.2.1
  have hABC : Disjoint (A ∪ B) C := by
    rw [Finset.disjoint_left]
    intro S hSAB hSC
    simp only [C, Finset.mem_biUnion, Finset.mem_filter, mem_nearlyIndepSetsOneEdge] at hSC
    rcases hSC with ⟨u, hu, ⟨_, heS⟩, _⟩
    have hvS : v ∈ S := heS v (Sym2.mem_mk_left v u)
    have huS : u ∈ S := heS u (Sym2.mem_mk_right v u)
    have hadj : G.Adj v u := (SimpleGraph.mem_neighborFinset G v u).mp hu
    have huv : u ≠ v := (G.ne_of_adj hadj).symm
    rcases Finset.mem_union.mp hSAB with hSA | hSB
    · exact (Finset.mem_filter.mp hSA).2 hvS
    · have hdisj := (Finset.mem_filter.mp hSB).2.2
      exact Finset.disjoint_left.mp hdisj (Finset.mem_erase.mpr ⟨huv, huS⟩)
        ((SimpleGraph.mem_closedNeighborFinset G v _).mpr (Or.inr hadj))
  have hF : F = (A ∪ B) ∪ C := by
    ext S
    simp only [Finset.mem_union, A, B, C, F, Finset.mem_biUnion, Finset.mem_filter,
      mem_nearlyIndepSets, mem_nearlyIndepSetsOneEdge]
    constructor
    · rintro ⟨h1, hcard⟩
      by_cases hvS : v ∈ S
      · by_cases hdisj : Disjoint (S.erase v) (G.closedNeighborFinset v)
        · exact Or.inl (Or.inr ⟨⟨h1, hcard⟩, hvS, hdisj⟩)
        · right
          rw [Finset.not_disjoint_iff] at hdisj
          rcases hdisj with ⟨u, huE, huN⟩
          rw [Finset.mem_erase] at huE
          rw [SimpleGraph.mem_closedNeighborFinset] at huN
          have hadj : G.Adj v u := huN.resolve_left huE.1
          refine ⟨u, (SimpleGraph.mem_neighborFinset G v u).mpr hadj, ⟨h1, ?_⟩, hcard⟩
          intro x hx
          rw [Sym2.mem_iff] at hx
          rcases hx with rfl | rfl
          · exact hvS
          · exact huE.2
      · exact Or.inl (Or.inl ⟨⟨h1, hcard⟩, hvS⟩)
    · rintro ((⟨h, _⟩ | ⟨h, _⟩) | ⟨_, _, ⟨h1, _⟩, hcard⟩)
      · exact h
      · exact h
      · exact ⟨h1, hcard⟩
  rw [sigmaCard_def]
  change F.card = _
  rw [hF, Finset.card_union_of_disjoint hABC, Finset.card_union_of_disjoint hAB, hA, hB, hC]

/-- Vertex-deletion polynomial recurrence:
$I_1(G; x) = I_1(G - v; x) + x I_1(G - N[v]; x)
  + x^2 \sum_{u \in N(v)} I_0(G - (N(v) \cup N(u)); x)$. -/
theorem nearlyIndepPoly_one_eq_delete_vertex (v : V) :
    nearlyIndepPoly G 1 =
      nearlyIndepPoly (deleteVerts G {v}) 1 +
        X * nearlyIndepPoly (deleteVerts G (G.closedNeighborFinset v)) 1 +
        X ^ 2 * ∑ u ∈ G.neighborFinset v,
          nearlyIndepPoly (deleteVerts G (edgeNeighborFinset G s(v, u))) 0 := by
  ext k
  have hsum_coeff : ∀ m, (∑ u ∈ G.neighborFinset v,
      nearlyIndepPoly (deleteVerts G (edgeNeighborFinset G s(v, u))) 0).coeff m =
      ∑ u ∈ G.neighborFinset v,
        (sigmaCard (deleteVerts G (edgeNeighborFinset G s(v, u))) 0 m : ℚ) := by
    intro m
    change Polynomial.lcoeff ℚ m _ = _
    rw [map_sum]
    refine Finset.sum_congr rfl fun u _ ↦ coeff_nearlyIndepPoly _ 0 m
  simp only [Polynomial.coeff_add, Polynomial.coeff_X_pow_mul', coeff_nearlyIndepPoly, hsum_coeff]
  cases k with
  | zero =>
    simp [sigmaCard_one_of_lt_two]
  | succ m =>
    cases m with
    | zero =>
      simp [sigmaCard_one_of_lt_two]
    | succ r =>
      have hk : 2 ≤ r + 2 := by omega
      simp only [hk, ↓reduceIte, Polynomial.coeff_X_mul, coeff_nearlyIndepPoly]
      rw [sigmaCard_one_eq_delete_vertex G v hk]
      simp [Nat.cast_add, Nat.cast_sum]

/-- Vertex-deletion count recurrence:
$\sigma_1(G) = \sigma_1(G - v) + \sigma_1(G - N[v])
  + \sum_{u \in N(v)} \sigma_0(G - (N(v) \cup N(u)))$. -/
theorem sigma_one_eq_delete_vertex (v : V) :
    sigma G 1 =
      sigma (deleteVerts G {v}) 1 +
        sigma (deleteVerts G (G.closedNeighborFinset v)) 1 +
        ∑ u ∈ G.neighborFinset v, sigma (deleteVerts G (edgeNeighborFinset G s(v, u))) 0 := by
  have hev := congrArg (Polynomial.eval 1) (nearlyIndepPoly_one_eq_delete_vertex G v)
  have hsum : (∑ u ∈ G.neighborFinset v,
      nearlyIndepPoly (deleteVerts G (edgeNeighborFinset G s(v, u))) 0).eval 1 =
      ∑ u ∈ G.neighborFinset v,
        (sigma (deleteVerts G (edgeNeighborFinset G s(v, u))) 0 : ℚ) := by
    change Polynomial.evalRingHom 1 _ = _
    rw [map_sum]
    refine Finset.sum_congr rfl fun u _ ↦ eval_one_nearlyIndepPoly _ 0
  simp only [eval_one_nearlyIndepPoly, Polynomial.eval_add, Polynomial.eval_mul,
    Polynomial.eval_pow, Polynomial.eval_X, one_pow, one_mul] at hev
  rw [hsum, ← Nat.cast_sum] at hev
  exact_mod_cast hev

/-- Vertex-deletion size-sum recurrence:
$S_1(G) = S_1(G - v) + \sigma_1(G - N[v]) + S_1(G - N[v])
  + \sum_{u \in N(v)} (2 \sigma_0(G - (N(v) \cup N(u))) + S_0(G - (N(v) \cup N(u))))$. -/
theorem sizeSum_one_eq_delete_vertex (v : V) :
    sizeSum G 1 =
      sizeSum (deleteVerts G {v}) 1 +
        sigma (deleteVerts G (G.closedNeighborFinset v)) 1 +
        sizeSum (deleteVerts G (G.closedNeighborFinset v)) 1 +
        ∑ u ∈ G.neighborFinset v,
          (2 * sigma (deleteVerts G (edgeNeighborFinset G s(v, u))) 0 +
            sizeSum (deleteVerts G (edgeNeighborFinset G s(v, u))) 0) := by
  have hderiv := congrArg (fun p : ℚ[X] ↦ (Polynomial.derivative p).eval 1)
    (nearlyIndepPoly_one_eq_delete_vertex G v)
  have hsum_eval : (∑ u ∈ G.neighborFinset v,
      nearlyIndepPoly (deleteVerts G (edgeNeighborFinset G s(v, u))) 0).eval 1 =
      ∑ u ∈ G.neighborFinset v,
        (sigma (deleteVerts G (edgeNeighborFinset G s(v, u))) 0 : ℚ) := by
    change Polynomial.evalRingHom 1 _ = _
    rw [map_sum]
    refine Finset.sum_congr rfl fun u _ ↦ eval_one_nearlyIndepPoly _ 0
  have hsum_deriv : (Polynomial.derivative (∑ u ∈ G.neighborFinset v,
      nearlyIndepPoly (deleteVerts G (edgeNeighborFinset G s(v, u))) 0)).eval 1 =
      ∑ u ∈ G.neighborFinset v,
        (sizeSum (deleteVerts G (edgeNeighborFinset G s(v, u))) 0 : ℚ) := by
    rw [map_sum]
    change Polynomial.evalRingHom 1 _ = _
    rw [map_sum]
    refine Finset.sum_congr rfl fun u _ ↦ eval_one_derivative_nearlyIndepPoly _ 0
  simp only [eval_one_derivative_nearlyIndepPoly, derivative_add, derivative_mul, derivative_X,
    derivative_pow, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow,
    Polynomial.eval_X, Polynomial.eval_C, eval_one_nearlyIndepPoly,
    one_mul, mul_one, one_pow, Nat.cast_ofNat] at hderiv
  rw [hsum_eval, hsum_deriv, Finset.mul_sum, ← Finset.sum_add_distrib] at hderiv
  have hcast :
      (sizeSum G 1 : ℚ) =
        ((sizeSum (deleteVerts G {v}) 1 +
          sigma (deleteVerts G (G.closedNeighborFinset v)) 1 +
          sizeSum (deleteVerts G (G.closedNeighborFinset v)) 1 +
          ∑ u ∈ G.neighborFinset v,
            (2 * sigma (deleteVerts G (edgeNeighborFinset G s(v, u))) 0 +
              sizeSum (deleteVerts G (edgeNeighborFinset G s(v, u))) 0) : ℕ) : ℚ) := by
    rw [hderiv]
    push_cast
    ring
  exact_mod_cast hcast

end EdgeAndVertexPartition

section WeightedAverage

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- Ratio formula for $av_1(G)$ when $G$ is not edgeless:
$av_1(G) = 2 + \bigl(\sum_{uv \in E} S_0(G - (N(v) \cup N(u)))\bigr)
  / \bigl(\sum_{uv \in E} \sigma_0(G - (N(v) \cup N(u)))\bigr)$. -/
theorem avgSize_one_eq_two_add_ratio (hG : G ≠ ⊥) :
    avgSize G 1 =
      2 + (∑ e ∈ G.edgeFinset, (sizeSum (deleteVerts G (edgeNeighborFinset G e)) 0 : ℚ)) /
        (∑ e ∈ G.edgeFinset, (sigma (deleteVerts G (edgeNeighborFinset G e)) 0 : ℚ)) := by
  have hsig : (sigma G 1 : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr ((sigma_one_pos_iff G).mpr hG).ne'
  have hden : (∑ e ∈ G.edgeFinset, (sigma (deleteVerts G (edgeNeighborFinset G e)) 0 : ℚ)) =
      (sigma G 1 : ℚ) := by
    rw [sigma_one_eq_sum_edges, Nat.cast_sum]
  rw [hden, avgSize_def, sizeSum_one_eq_sum_edges, Nat.cast_sum]
  simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Finset.sum_add_distrib, ← Finset.mul_sum,
    hden]
  field_simp

/-- Convex-combination representation of $av_1(G)$ over $E(G)$: there exist positive weights
$\alpha_e > 0$ summing to $1$ such that
$av_1(G) = 2 + \sum_{e \in E(G)} \alpha_e \cdot av_0(G - (N(v) \cup N(u)))$. -/
theorem avgSize_one_eq_two_add_weighted_avg (hG : G ≠ ⊥) :
    let α : Sym2 V → ℚ := fun e ↦
      (sigma (deleteVerts G (edgeNeighborFinset G e)) 0 : ℚ) / (sigma G 1 : ℚ)
    (∀ e ∈ G.edgeFinset, 0 < α e) ∧
      (∑ e ∈ G.edgeFinset, α e = 1) ∧
      avgSize G 1 =
        2 + ∑ e ∈ G.edgeFinset, α e * avgSize (deleteVerts G (edgeNeighborFinset G e)) 0 := by
  intro α
  have hsig_pos : (0 : ℚ) < (sigma G 1 : ℚ) := Nat.cast_pos.mpr ((sigma_one_pos_iff G).mpr hG)
  have hsig_ne : (sigma G 1 : ℚ) ≠ 0 := hsig_pos.ne'
  have hsum_sig : (∑ e ∈ G.edgeFinset, (sigma (deleteVerts G (edgeNeighborFinset G e)) 0 : ℚ)) =
      (sigma G 1 : ℚ) := by
    rw [sigma_one_eq_sum_edges, Nat.cast_sum]
  refine ⟨?_, ?_, ?_⟩
  · intro e _
    exact div_pos (Nat.cast_pos.mpr (sigma_zero_pos _)) hsig_pos
  · simp only [α, div_eq_mul_inv, ← Finset.sum_mul, hsum_sig, mul_inv_cancel₀ hsig_ne]
  · rw [avgSize_one_eq_two_add_ratio G hG, hsum_sig]
    congr 1
    rw [div_eq_mul_inv, Finset.sum_mul]
    refine Finset.sum_congr rfl fun e _ ↦ ?_
    have he_ne : (sigma (deleteVerts G (edgeNeighborFinset G e)) 0 : ℚ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (sigma_zero_ne_zero _)
    simp only [α, avgSize_def]
    field_simp

/-- If $av_0(G - (N(v) \cup N(u))) \le B$ for every edge $e = uv \in E(G)$, then
$av_1(G) \le 2 + B$. -/
theorem avgSize_one_le_two_add_of_forall_edge (hG : G ≠ ⊥) {B : ℚ}
    (hB : ∀ e ∈ G.edgeFinset, avgSize (deleteVerts G (edgeNeighborFinset G e)) 0 ≤ B) :
    avgSize G 1 ≤ 2 + B := by
  obtain ⟨hpos, hsum, heq⟩ := avgSize_one_eq_two_add_weighted_avg G hG
  rw [heq]
  have hle :
      ∑ e ∈ G.edgeFinset,
        ((sigma (deleteVerts G (edgeNeighborFinset G e)) 0 : ℚ) / (sigma G 1 : ℚ)) *
          avgSize (deleteVerts G (edgeNeighborFinset G e)) 0 ≤
      ∑ e ∈ G.edgeFinset,
        ((sigma (deleteVerts G (edgeNeighborFinset G e)) 0 : ℚ) / (sigma G 1 : ℚ)) * B :=
    Finset.sum_le_sum fun e he ↦ mul_le_mul_of_nonneg_left (hB e he) (hpos e he).le
  rw [← Finset.sum_mul, hsum, one_mul] at hle
  linarith

/-- If $av_0(G - (N(v) \cup N(u))) \le B$ for every edge and strict inequality holds for at
least one edge, then $av_1(G) < 2 + B$. -/
theorem avgSize_one_lt_two_add_of_forall_le_exists_lt (hG : G ≠ ⊥) {B : ℚ}
    (hB : ∀ e ∈ G.edgeFinset, avgSize (deleteVerts G (edgeNeighborFinset G e)) 0 ≤ B)
    (hlt : ∃ e ∈ G.edgeFinset, avgSize (deleteVerts G (edgeNeighborFinset G e)) 0 < B) :
    avgSize G 1 < 2 + B := by
  obtain ⟨hpos, hsum, heq⟩ := avgSize_one_eq_two_add_weighted_avg G hG
  obtain ⟨e₀, he₀, hlt₀⟩ := hlt
  rw [heq]
  have hlt_sum :
      ∑ e ∈ G.edgeFinset,
        ((sigma (deleteVerts G (edgeNeighborFinset G e)) 0 : ℚ) / (sigma G 1 : ℚ)) *
          avgSize (deleteVerts G (edgeNeighborFinset G e)) 0 <
      ∑ e ∈ G.edgeFinset,
        ((sigma (deleteVerts G (edgeNeighborFinset G e)) 0 : ℚ) / (sigma G 1 : ℚ)) * B :=
    Finset.sum_lt_sum (fun e he ↦ mul_le_mul_of_nonneg_left (hB e he) (hpos e he).le)
      ⟨e₀, he₀, mul_lt_mul_of_pos_left hlt₀ (hpos e₀ he₀)⟩
  rw [← Finset.sum_mul, hsum, one_mul] at hlt_sum
  linarith

/-- If $B \le av_0(G - (N(v) \cup N(u)))$ for every edge $e = uv \in E(G)$, then
$2 + B \le av_1(G)$. -/
theorem two_add_le_avgSize_one_of_forall_edge (hG : G ≠ ⊥) {B : ℚ}
    (hB : ∀ e ∈ G.edgeFinset, B ≤ avgSize (deleteVerts G (edgeNeighborFinset G e)) 0) :
    2 + B ≤ avgSize G 1 := by
  obtain ⟨hpos, hsum, heq⟩ := avgSize_one_eq_two_add_weighted_avg G hG
  rw [heq]
  have hle :
      ∑ e ∈ G.edgeFinset,
        ((sigma (deleteVerts G (edgeNeighborFinset G e)) 0 : ℚ) / (sigma G 1 : ℚ)) * B ≤
      ∑ e ∈ G.edgeFinset,
        ((sigma (deleteVerts G (edgeNeighborFinset G e)) 0 : ℚ) / (sigma G 1 : ℚ)) *
          avgSize (deleteVerts G (edgeNeighborFinset G e)) 0 :=
    Finset.sum_le_sum fun e he ↦ mul_le_mul_of_nonneg_left (hB e he) (hpos e he).le
  rw [← Finset.sum_mul, hsum, one_mul] at hle
  linarith

/-- For every non-edgeless finite simple graph $G$, there exist edges $e_1 = u_1 v_1$ and
$e_2 = u_2 v_2$ such that
$2 + av_0(G - (N(v_1) \cup N(u_1))) \le av_1(G) \le 2 + av_0(G - (N(v_2) \cup N(u_2)))$. -/
theorem exists_edge_avgSize_zero_le_avgSize_one_le (hG : G ≠ ⊥) :
    ∃ e₁ ∈ G.edgeFinset, ∃ e₂ ∈ G.edgeFinset,
      2 + avgSize (deleteVerts G (edgeNeighborFinset G e₁)) 0 ≤ avgSize G 1 ∧
        avgSize G 1 ≤ 2 + avgSize (deleteVerts G (edgeNeighborFinset G e₂)) 0 := by
  have hne : G.edgeFinset.Nonempty := by
    rwa [Finset.nonempty_iff_ne_empty, ne_eq, SimpleGraph.edgeFinset_eq_empty]
  obtain ⟨e₁, he₁, hmin⟩ :=
    Finset.exists_min_image G.edgeFinset
      (fun e ↦ avgSize (deleteVerts G (edgeNeighborFinset G e)) 0) hne
  obtain ⟨e₂, he₂, hmax⟩ :=
    Finset.exists_max_image G.edgeFinset
      (fun e ↦ avgSize (deleteVerts G (edgeNeighborFinset G e)) 0) hne
  exact ⟨e₁, he₁, e₂, he₂,
    two_add_le_avgSize_one_of_forall_edge G hG hmin,
    avgSize_one_le_two_add_of_forall_edge G hG hmax⟩

end WeightedAverage

end Papers.arxiv_2510_23670
