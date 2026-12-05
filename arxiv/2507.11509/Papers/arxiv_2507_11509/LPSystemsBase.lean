module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vincent Cheval, Florian Horn, Soumyajit
   Paul, Mahsa Shirmohammadi, "On the Complexity of the Optimal Correlated Equilibria in
   Extensive-Form Games", arXiv:2507.11509, https://arxiv.org/abs/2507.11509. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2507_11509.BestDevDP
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Linear-Programming Characterizations for Correlated Equilibria

This module formalizes the five polynomial-size linear-programming characterizations of
Section `sec:efce-upper-bound` and Appendix `app:upper-bound`:

* **Support-size cardinality bounds**: `EFG.card_infoSet_sigma_le`, `EFG.card_action_sigma_le`,
  and polynomial bounds on `relevantEFCE`, `relevantEFCCE`, `relevantNFCCE`, `relevantAFCE`,
  and `relevantAFCCE`.
* **Agent-form indicator identities**: `prop_AFCE_best_deviation_payoff_last` and
  `prop_AFCCE_best_deviation_payoff_last`.
* **The five paper LP theorems**: `th_EFCE` (`th:EFCE`), `th_EFCCE` (`th:EFCCE`),
  `th_NFCCE` (`th:NFCCE`), `th_AFCE` (`th:AFCE`), and `th_AFCCE` (`th:AFCCE`).
* **Eliminated support-list LP equivalences**: `EFGInstance.hasEFCELPList_iff`,
  `EFGInstance.hasEFCCELPList_iff`, `EFGInstance.hasNFCCELPList_iff`,
  `EFGInstance.hasAFCELPList_iff`, and `EFGInstance.hasAFCCELPList_iff`, directly driving
  the polynomial-time `LPFeasibility` verifiers in `CorrelatedUpperBound`.
-/

public section

namespace Papers.arxiv_2507_11509

open Cslib.GameTheory Finset BigOperators

/-! ### 1. Sharp Cardinality Bounds on Information Sets, Actions, and Relevant Histories -/

/-- Every valid extensive-form game has at most `G.nodes.length` total information sets across all
players. -/
theorem EFG.card_infoSet_sigma_le {G : EFG} (_hG : G.Valid) :
    Fintype.card (Σ i : Fin G.numPlayers, G.InfoSet i) ≤ G.nodes.length := by
  classical
  let f : (Σ i : Fin G.numPlayers, G.InfoSet i) → Fin G.nodes.length :=
    fun x => Classical.choose (G.exists_node_in_infoSet x.2)
  have hf : Function.Injective f := by
    intro ⟨i₁, I₁⟩ ⟨i₂, I₂⟩ heq
    have h1 := Classical.choose_spec (G.exists_node_in_infoSet I₁)
    have h2 := Classical.choose_spec (G.exists_node_in_infoSet I₂)
    have hval : (f ⟨i₁, I₁⟩).1 = (f ⟨i₂, I₂⟩).1 := congrArg Fin.val heq
    change G.isDecisionOf (f ⟨i₁, I₁⟩).1 i₁.1 I₁.1 = true at h1
    change G.isDecisionOf (f ⟨i₂, I₂⟩).1 i₂.1 I₂.1 = true at h2
    rw [hval] at h1
    simp only [EFG.isDecisionOf_eq] at h1 h2
    cases hnd : G.nodes[(f ⟨i₂, I₂⟩).1]? with
    | none => rw [hnd] at h1; simp at h1
    | some nd =>
      rw [hnd] at h1 h2
      cases nd with
      | leaf _ => simp at h1
      | chance _ => simp at h1
      | decision p J edges =>
        simp only [decide_eq_true_eq] at h1 h2
        have hi : i₁ = i₂ := Fin.ext (h1.1.symm.trans h2.1)
        subst hi
        have hI : I₁ = I₂ := Subtype.ext (h1.2.symm.trans h2.2)
        subst hI
        rfl
  calc Fintype.card (Σ i : Fin G.numPlayers, G.InfoSet i)
      ≤ Fintype.card (Fin G.nodes.length) := Fintype.card_le_of_injective f hf
    _ = G.nodes.length := Fintype.card_fin _

/-- Every valid extensive-form game has at most `G.nodes.length` total `(player, infoSet, action)`
triples. -/
theorem EFG.card_action_sigma_le {G : EFG} (hG : G.Valid) :
    Fintype.card (Σ i : Fin G.numPlayers, Σ I : G.InfoSet i, G.Actions i I) ≤ G.nodes.length := by
  classical
  have hchild : ∀ x : (Σ i : Fin G.numPlayers, Σ I : G.InfoSet i, G.Actions i I),
      ∃ (u : Fin G.nodes.length) (c : Fin G.nodes.length),
        G.isDecisionOf u.1 x.1.1 x.2.1.1 = true ∧ G.parent? c.1 = some (u.1, x.2.2.1) := by
    rintro ⟨i, I, a⟩
    obtain ⟨u, edges, hu⟩ := (G.mem_infoSetsList_iff i.1 I.1).mp I.2
    have har : G.arity i.1 I.1 = edges.length := G.arity_eq_of_decision hG (v := u) hu
    have ha_ch : a.1 < G.nodes[u].children.length := by
      have : G.nodes[u].children = edges := by
        simp [hu, NodeSpec.children_decision]
      rw [this, ← har]; exact a.2
    let c := G.nodes[u].children[a.1]
    have hc_lt : c < G.nodes.length := (hG.1.2.1 u c (List.getElem_mem ha_ch)).2
    have hpar : G.parent? c = some (u.1, a.1) := G.parent?_eq_of_child hG.1 ha_ch
    refine ⟨u, ⟨c, hc_lt⟩, ?_, hpar⟩
    have hu' : G.nodes[u.1] = .decision i.1 I.1 edges := hu
    simp [EFG.isDecisionOf_eq, u.2, hu']
  let f : (Σ i : Fin G.numPlayers, Σ I : G.InfoSet i, G.Actions i I) → Fin G.nodes.length :=
    fun x => (Classical.choose (Classical.choose_spec (hchild x)))
  have hf : Function.Injective f := by
    intro ⟨i₁, I₁, a₁⟩ ⟨i₂, I₂, a₂⟩ heq
    set u₁ := Classical.choose (hchild ⟨i₁, I₁, a₁⟩)
    set hsp₁ := Classical.choose_spec (Classical.choose_spec (hchild ⟨i₁, I₁, a₁⟩))
    set u₂ := Classical.choose (hchild ⟨i₂, I₂, a₂⟩)
    set hsp₂ := Classical.choose_spec (Classical.choose_spec (hchild ⟨i₂, I₂, a₂⟩))
    have hpar₁ : G.parent? (f ⟨i₁, I₁, a₁⟩).1 = some (u₁.1, a₁.1) := hsp₁.2
    have hpar₂ : G.parent? (f ⟨i₂, I₂, a₂⟩).1 = some (u₂.1, a₂.1) := hsp₂.2
    rw [heq] at hpar₁
    have hpair : (u₁.1, a₁.1) = (u₂.1, a₂.1) := Option.some.inj (hpar₁.symm.trans hpar₂)
    have hu_eq : u₁.1 = u₂.1 := (Prod.mk.inj hpair).1
    have ha_eq : a₁.1 = a₂.1 := (Prod.mk.inj hpair).2
    have h1 : G.isDecisionOf u₁.1 i₁.1 I₁.1 = true := hsp₁.1
    have h2 : G.isDecisionOf u₂.1 i₂.1 I₂.1 = true := hsp₂.1
    rw [hu_eq] at h1
    simp only [EFG.isDecisionOf_eq] at h1 h2
    cases hnd : G.nodes[u₂.1]? with
    | none => rw [hnd] at h1; simp at h1
    | some nd =>
      rw [hnd] at h1 h2
      cases nd with
      | leaf _ => simp at h1
      | chance _ => simp at h1
      | decision p J edges =>
        simp only [decide_eq_true_eq] at h1 h2
        have hi : i₁ = i₂ := Fin.ext (h1.1.symm.trans h2.1)
        subst hi
        have hI : I₁ = I₂ := Subtype.ext (h1.2.symm.trans h2.2)
        subst hI
        have ha : a₁ = a₂ := Fin.ext ha_eq
        subst ha
        rfl
  calc Fintype.card (Σ i : Fin G.numPlayers, Σ I : G.InfoSet i, G.Actions i I)
      ≤ Fintype.card (Fin G.nodes.length) := Fintype.card_le_of_injective f hf
    _ = G.nodes.length := Fintype.card_fin _

/-- The number of leaves of `G` is at most `G.nodes.length`. -/
theorem EFG.leaves_card_le (G : EFG) : G.leaves.card ≤ G.nodes.length := by
  calc G.leaves.card ≤ (univ : Finset (Fin G.nodes.length)).card := Finset.card_filter_le ..
    _ = G.nodes.length := by simp

/-- Honest leaf history tuples `{h(v) | v ∈ L}`. -/
noncomputable def EFG.honestHists (G : EFG) : Finset G.HistoryTuple := by
  classical exact G.leaves.image fun v => G.honestHistTuple v.1

theorem EFG.honestHists_card_le (G : EFG) : G.honestHists.card ≤ G.nodes.length := by
  classical
  exact Finset.card_image_le.trans G.leaves_card_le

/-- Relevant history tuples `H_EFCE` for EFCE (`sec:efce-upper-bound`). -/
noncomputable def EFG.relevantEFCE (G : EFG) : Finset G.HistoryTuple := by
  classical
  exact G.honestHists ∪
    ((univ : Finset ((Σ i : Fin G.numPlayers, Σ I : G.InfoSet i, G.Actions i I) ×
        Fin G.nodes.length)).filter (fun p => p.2 ∈ G.leaves)).image
      fun p => G.efceDevHistTuple p.1.2.1 p.1.2.2 p.2.1

/-- Relevant history tuples `H_EFCCE` for EFCCE (`sec:other-upper-bound`). -/
noncomputable def EFG.relevantEFCCE (G : EFG) : Finset G.HistoryTuple := by
  classical
  exact G.honestHists ∪
    ((univ : Finset ((Σ i : Fin G.numPlayers, G.InfoSet i) ×
        Fin G.nodes.length)).filter (fun p => p.2 ∈ G.leaves)).image
      fun p => G.efcceDevHistTuple p.1.2 p.2.1

/-- Relevant history tuples `H_NFCCE` for NFCCE (`sec:other-upper-bound`). -/
noncomputable def EFG.relevantNFCCE (G : EFG) : Finset G.HistoryTuple := by
  classical
  exact G.honestHists ∪
    ((univ : Finset (Fin G.numPlayers × Fin G.nodes.length)).filter
      (fun p => p.2 ∈ G.leaves)).image
      fun p => G.nfcceDevHistTuple p.1 p.2.1

/-- Relevant history tuples `H_AFCE` for AFCE (`sec:other-upper-bound`). -/
noncomputable def EFG.relevantAFCE (G : EFG) : Finset G.HistoryTuple := by
  classical
  exact G.honestHists ∪
    ((univ : Finset ((Σ i : Fin G.numPlayers, Σ I : G.InfoSet i, G.Actions i I) ×
        Fin G.nodes.length)).filter (fun p => p.2 ∈ G.leaves)).image
      fun p => G.afceDevHistTuple p.1.2.1 p.1.2.2 p.2.1

/-- Relevant history tuples `H_AFCCE` for AFCCE (`sec:other-upper-bound`). -/
noncomputable def EFG.relevantAFCCE (G : EFG) : Finset G.HistoryTuple := by
  classical
  exact G.honestHists ∪
    ((univ : Finset ((Σ i : Fin G.numPlayers, G.InfoSet i) ×
        Fin G.nodes.length)).filter (fun p => p.2 ∈ G.leaves)).image
      fun p => G.afcceDevHistTuple p.1.2 p.2.1

theorem EFG.mem_relevantEFCE_honest {G : EFG} {v : Fin G.nodes.length} (hv : v ∈ G.leaves) :
    G.honestHistTuple v.1 ∈ G.relevantEFCE := by
  classical exact mem_union_left _ (mem_image.mpr ⟨v, hv, rfl⟩)

theorem EFG.mem_relevantEFCE_dev {G : EFG} {i : Fin G.numPlayers} (I : G.InfoSet i)
    (a : G.Actions i I) {v : Fin G.nodes.length} (hv : v ∈ G.leaves) :
    G.efceDevHistTuple I a v.1 ∈ G.relevantEFCE := by
  classical
  exact mem_union_right _ (mem_image.mpr ⟨(⟨i, I, a⟩, v), mem_filter.mpr ⟨mem_univ _, hv⟩, rfl⟩)

theorem EFG.mem_relevantEFCCE_honest {G : EFG} {v : Fin G.nodes.length} (hv : v ∈ G.leaves) :
    G.honestHistTuple v.1 ∈ G.relevantEFCCE := by
  classical exact mem_union_left _ (mem_image.mpr ⟨v, hv, rfl⟩)

theorem EFG.mem_relevantEFCCE_dev {G : EFG} {i : Fin G.numPlayers} (I : G.InfoSet i)
    {v : Fin G.nodes.length} (hv : v ∈ G.leaves) :
    G.efcceDevHistTuple I v.1 ∈ G.relevantEFCCE := by
  classical
  exact mem_union_right _ (mem_image.mpr ⟨(⟨i, I⟩, v), mem_filter.mpr ⟨mem_univ _, hv⟩, rfl⟩)

theorem EFG.mem_relevantNFCCE_honest {G : EFG} {v : Fin G.nodes.length} (hv : v ∈ G.leaves) :
    G.honestHistTuple v.1 ∈ G.relevantNFCCE := by
  classical exact mem_union_left _ (mem_image.mpr ⟨v, hv, rfl⟩)

theorem EFG.mem_relevantNFCCE_dev {G : EFG} (i : Fin G.numPlayers)
    {v : Fin G.nodes.length} (hv : v ∈ G.leaves) :
    G.nfcceDevHistTuple i v.1 ∈ G.relevantNFCCE := by
  classical
  exact mem_union_right _ (mem_image.mpr ⟨(i, v), mem_filter.mpr ⟨mem_univ _, hv⟩, rfl⟩)

theorem EFG.mem_relevantAFCE_honest {G : EFG} {v : Fin G.nodes.length} (hv : v ∈ G.leaves) :
    G.honestHistTuple v.1 ∈ G.relevantAFCE := by
  classical exact mem_union_left _ (mem_image.mpr ⟨v, hv, rfl⟩)

theorem EFG.mem_relevantAFCE_dev {G : EFG} {i : Fin G.numPlayers} (I : G.InfoSet i)
    (a : G.Actions i I) {v : Fin G.nodes.length} (hv : v ∈ G.leaves) :
    G.afceDevHistTuple I a v.1 ∈ G.relevantAFCE := by
  classical
  exact mem_union_right _ (mem_image.mpr ⟨(⟨i, I, a⟩, v), mem_filter.mpr ⟨mem_univ _, hv⟩, rfl⟩)

theorem EFG.mem_relevantAFCCE_honest {G : EFG} {v : Fin G.nodes.length} (hv : v ∈ G.leaves) :
    G.honestHistTuple v.1 ∈ G.relevantAFCCE := by
  classical exact mem_union_left _ (mem_image.mpr ⟨v, hv, rfl⟩)

theorem EFG.mem_relevantAFCCE_dev {G : EFG} {i : Fin G.numPlayers} (I : G.InfoSet i)
    {v : Fin G.nodes.length} (hv : v ∈ G.leaves) :
    G.afcceDevHistTuple I v.1 ∈ G.relevantAFCCE := by
  classical
  exact mem_union_right _ (mem_image.mpr ⟨(⟨i, I⟩, v), mem_filter.mpr ⟨mem_univ _, hv⟩, rfl⟩)

theorem EFG.relevantEFCE_card_le {G : EFG} (hG : G.Valid) :
    G.relevantEFCE.card ≤ G.nodes.length * (G.nodes.length + 1) := by
  classical
  unfold EFG.relevantEFCE
  have h1 := Finset.card_union_le G.honestHists
    (((univ : Finset ((Σ i : Fin G.numPlayers, Σ I : G.InfoSet i, G.Actions i I) ×
      Fin G.nodes.length)).filter (fun p => p.2 ∈ G.leaves)).image
      fun p => G.efceDevHistTuple p.1.2.1 p.1.2.2 p.2.1)
  have h2 : (((univ : Finset ((Σ i : Fin G.numPlayers, Σ I : G.InfoSet i, G.Actions i I) ×
      Fin G.nodes.length)).filter (fun p => p.2 ∈ G.leaves)).image
      (fun p => G.efceDevHistTuple p.1.2.1 p.1.2.2 p.2.1)).card ≤
      G.nodes.length * G.nodes.length := by
    calc _ ≤ ((univ : Finset ((Σ i : Fin G.numPlayers, Σ I : G.InfoSet i, G.Actions i I) ×
          Fin G.nodes.length)).filter (fun p => p.2 ∈ G.leaves)).card := Finset.card_image_le
      _ ≤ (univ : Finset ((Σ i : Fin G.numPlayers, Σ I : G.InfoSet i, G.Actions i I) ×
          Fin G.nodes.length)).card := Finset.card_filter_le ..
      _ = Fintype.card (Σ i : Fin G.numPlayers, Σ I : G.InfoSet i, G.Actions i I) *
          G.nodes.length := by simp [Fintype.card_prod]
      _ ≤ G.nodes.length * G.nodes.length :=
          Nat.mul_le_mul_right _ (G.card_action_sigma_le hG)
  have h3 := G.honestHists_card_le
  nlinarith

theorem EFG.relevantEFCCE_card_le {G : EFG} (hG : G.Valid) :
    G.relevantEFCCE.card ≤ G.nodes.length * (G.nodes.length + 1) := by
  classical
  unfold EFG.relevantEFCCE
  have h1 := Finset.card_union_le G.honestHists
    (((univ : Finset ((Σ i : Fin G.numPlayers, G.InfoSet i) ×
      Fin G.nodes.length)).filter (fun p => p.2 ∈ G.leaves)).image
      fun p => G.efcceDevHistTuple p.1.2 p.2.1)
  have h2 : (((univ : Finset ((Σ i : Fin G.numPlayers, G.InfoSet i) ×
      Fin G.nodes.length)).filter (fun p => p.2 ∈ G.leaves)).image
      (fun p => G.efcceDevHistTuple p.1.2 p.2.1)).card ≤
      G.nodes.length * G.nodes.length := by
    calc _ ≤ ((univ : Finset ((Σ i : Fin G.numPlayers, G.InfoSet i) ×
          Fin G.nodes.length)).filter (fun p => p.2 ∈ G.leaves)).card := Finset.card_image_le
      _ ≤ (univ : Finset ((Σ i : Fin G.numPlayers, G.InfoSet i) ×
          Fin G.nodes.length)).card := Finset.card_filter_le ..
      _ = Fintype.card (Σ i : Fin G.numPlayers, G.InfoSet i) *
          G.nodes.length := by simp [Fintype.card_prod]
      _ ≤ G.nodes.length * G.nodes.length :=
          Nat.mul_le_mul_right _ (G.card_infoSet_sigma_le hG)
  have h3 := G.honestHists_card_le
  nlinarith

theorem EFG.relevantNFCCE_card_le (G : EFG) :
    G.relevantNFCCE.card ≤ G.nodes.length * (G.numPlayers + 1) := by
  classical
  unfold EFG.relevantNFCCE
  have h1 := Finset.card_union_le G.honestHists
    (((univ : Finset (Fin G.numPlayers × Fin G.nodes.length)).filter
      (fun p => p.2 ∈ G.leaves)).image
      fun p => G.nfcceDevHistTuple p.1 p.2.1)
  have h2 : (((univ : Finset (Fin G.numPlayers × Fin G.nodes.length)).filter
      (fun p => p.2 ∈ G.leaves)).image
      (fun p => G.nfcceDevHistTuple p.1 p.2.1)).card ≤
      G.numPlayers * G.nodes.length := by
    calc _ ≤ ((univ : Finset (Fin G.numPlayers × Fin G.nodes.length)).filter
          (fun p => p.2 ∈ G.leaves)).card := Finset.card_image_le
      _ ≤ (univ : Finset (Fin G.numPlayers × Fin G.nodes.length)).card := Finset.card_filter_le ..
      _ = G.numPlayers * G.nodes.length := by simp [Fintype.card_prod]
  have h3 := G.honestHists_card_le
  nlinarith

theorem EFG.relevantAFCE_card_le {G : EFG} (hG : G.Valid) :
    G.relevantAFCE.card ≤ G.nodes.length * (G.nodes.length + 1) := by
  classical
  unfold EFG.relevantAFCE
  have h1 := Finset.card_union_le G.honestHists
    (((univ : Finset ((Σ i : Fin G.numPlayers, Σ I : G.InfoSet i, G.Actions i I) ×
      Fin G.nodes.length)).filter (fun p => p.2 ∈ G.leaves)).image
      fun p => G.afceDevHistTuple p.1.2.1 p.1.2.2 p.2.1)
  have h2 : (((univ : Finset ((Σ i : Fin G.numPlayers, Σ I : G.InfoSet i, G.Actions i I) ×
      Fin G.nodes.length)).filter (fun p => p.2 ∈ G.leaves)).image
      (fun p => G.afceDevHistTuple p.1.2.1 p.1.2.2 p.2.1)).card ≤
      G.nodes.length * G.nodes.length := by
    calc _ ≤ ((univ : Finset ((Σ i : Fin G.numPlayers, Σ I : G.InfoSet i, G.Actions i I) ×
          Fin G.nodes.length)).filter (fun p => p.2 ∈ G.leaves)).card := Finset.card_image_le
      _ ≤ (univ : Finset ((Σ i : Fin G.numPlayers, Σ I : G.InfoSet i, G.Actions i I) ×
          Fin G.nodes.length)).card := Finset.card_filter_le ..
      _ = Fintype.card (Σ i : Fin G.numPlayers, Σ I : G.InfoSet i, G.Actions i I) *
          G.nodes.length := by simp [Fintype.card_prod]
      _ ≤ G.nodes.length * G.nodes.length :=
          Nat.mul_le_mul_right _ (G.card_action_sigma_le hG)
  have h3 := G.honestHists_card_le
  nlinarith

theorem EFG.relevantAFCCE_card_le {G : EFG} (hG : G.Valid) :
    G.relevantAFCCE.card ≤ G.nodes.length * (G.nodes.length + 1) := by
  classical
  unfold EFG.relevantAFCCE
  have h1 := Finset.card_union_le G.honestHists
    (((univ : Finset ((Σ i : Fin G.numPlayers, G.InfoSet i) ×
      Fin G.nodes.length)).filter (fun p => p.2 ∈ G.leaves)).image
      fun p => G.afcceDevHistTuple p.1.2 p.2.1)
  have h2 : (((univ : Finset ((Σ i : Fin G.numPlayers, G.InfoSet i) ×
      Fin G.nodes.length)).filter (fun p => p.2 ∈ G.leaves)).image
      (fun p => G.afcceDevHistTuple p.1.2 p.2.1)).card ≤
      G.nodes.length * G.nodes.length := by
    calc _ ≤ ((univ : Finset ((Σ i : Fin G.numPlayers, G.InfoSet i) ×
          Fin G.nodes.length)).filter (fun p => p.2 ∈ G.leaves)).card := Finset.card_image_le
      _ ≤ (univ : Finset ((Σ i : Fin G.numPlayers, G.InfoSet i) ×
          Fin G.nodes.length)).card := Finset.card_filter_le ..
      _ = Fintype.card (Σ i : Fin G.numPlayers, G.InfoSet i) *
          G.nodes.length := by simp [Fintype.card_prod]
      _ ≤ G.nodes.length * G.nodes.length :=
          Nat.mul_le_mul_right _ (G.card_infoSet_sigma_le hG)
  have h3 := G.honestHists_card_le
  nlinarith

/-! ### 2. Pointwise Indicator Identities for Honest Play, AFCE, and AFCCE -/

private theorem eq_of_mem_of_nodup_fst {l : List (ℕ × ℕ)} (hnd : (l.map Prod.fst).Nodup)
    {k a b : ℕ} (ha : (k, a) ∈ l) (hb : (k, b) ∈ l) : a = b := by
  induction l with
  | nil => cases ha
  | cons x xs ih =>
    simp only [List.map_cons, List.nodup_cons, List.mem_map] at hnd
    rcases List.mem_cons.mp ha with rfl | hax <;>
      rcases List.mem_cons.mp hb with h | hbx
    · exact (Prod.mk.inj h).2.symm
    · exact False.elim (hnd.1 ⟨(k, b), hbx, rfl⟩)
    · exact False.elim (hnd.1 ⟨(k, a), hax, (congrArg Prod.fst h : k = x.1)⟩)
    · exact ih hnd.2 hax hbx

/-- On a leaf `v`, the product `1_σ[v] * 1_σ[I → a] * 1_I[v]` simplifies to
`1_{(I, a) ∈ h_i(v)} * 1_σ[h(v)]`. -/
theorem EFG.indNode_mul_indAction_mul_indInfoSet {G : EFG} (hG : G.Valid)
    {i : Fin G.numPlayers} (I : G.InfoSet i) (a : G.Actions i I)
    (σ : G.PureProfile) {v : Fin G.nodes.length} (hleaf : G.isLeaf v.1 = true) :
    G.indNode σ v.1 * G.indAction σ I a * G.indInfoSet I v.1 =
      (if (I.1, a.1) ∈ G.playerHistory i.1 v.1 then (1 : ℝ) else 0) *
        G.indHistoryTuple σ (G.honestHistTuple v.1) := by
  classical
  rw [G.indHistoryTuple_honestHistTuple, G.indNode_eq_ite]
  simp only [EFG.indAction_eq, EFG.indInfoSet_eq]
  by_cases hdesc : G.descendantOfInfoSet i.1 I.1 v.1 = true
  · obtain ⟨b, hb⟩ := (G.descendantOfInfoSet_iff_mem_playerHistory hleaf).mp hdesc
    have huniq : ∀ c : ℕ, (I.1, c) ∈ G.playerHistory i.1 v.1 → c = b := fun c hc =>
      eq_of_mem_of_nodup_fst (G.playerHistory_nodup_infoSets hG i v.1) hc hb
    by_cases hm : G.matchesNode σ v.1
    · have hσb : (σ i I).1 = b := hm i (I.1, b) hb I.2
      by_cases ha : σ i I = a
      · have hab : a.1 = b := by rw [← ha, hσb]
        simp [hdesc, hm, ha, hab, hb]
      · have hnotmem : (I.1, a.1) ∉ G.playerHistory i.1 v.1 := by
          intro hmem
          have h1 := huniq a.1 hmem
          exact ha (Fin.ext (hσb.trans h1.symm))
        simp [hdesc, hm, ha, hnotmem]
    · simp [hdesc, hm]
  · have hnotmem : (I.1, a.1) ∉ G.playerHistory i.1 v.1 := by
      intro hmem
      exact hdesc ((G.descendantOfInfoSet_iff_mem_playerHistory hleaf).mpr ⟨a.1, hmem⟩)
    simp [hdesc, hnotmem]

/-- Helper: under `singleDev I a'`, matching `v` (a leaf descendant of `I`) is equivalent to
`(I, a') ∈ h_i(v)` together with matching `afcceDevHistTuple I v`. -/
private theorem EFG.matchesNode_singleDev_iff {G : EFG} (hG : G.Valid)
    {i : Fin G.numPlayers} (I : G.InfoSet i) (a' : G.Actions i I)
    (σ : G.PureProfile) {v : Fin G.nodes.length} (hleaf : G.isLeaf v.1 = true)
    (hdesc : G.descendantOfInfoSet i.1 I.1 v.1 = true) :
    G.matchesNode (G.overrideProfile σ (G.singleDev I a')) v.1 ↔
      (I.1, a'.1) ∈ G.playerHistory i.1 v.1 ∧
        G.matchesHistoryTuple σ (G.afcceDevHistTuple I v.1) := by
  obtain ⟨b, hb⟩ := (G.descendantOfInfoSet_iff_mem_playerHistory hleaf).mp hdesc
  have huniq : ∀ c : ℕ, (I.1, c) ∈ G.playerHistory i.1 v.1 → c = b := fun c hc =>
    eq_of_mem_of_nodup_fst (G.playerHistory_nodup_infoSets hG i v.1) hc hb
  constructor
  · intro hm
    have hmi := hm i
    simp only [EFG.matchesNodePlayer_iff, EFG.overrideProfile_eq, Function.update_self] at hmi
    have hb_eq : a'.1 = b := by
      have h1 := hmi (I.1, b) hb I.2
      simpa [EFG.overrideStrategy_eq, EFG.singleDev_eq] using h1
    refine ⟨hb_eq ▸ hb, fun j => ?_⟩
    by_cases hji : j = i
    · subst hji
      intro p hp hJ
      simp only [EFG.afcceDevHistTuple_eq, ↓reduceIte, List.mem_filter, decide_eq_true_eq] at hp
      have h1 := hmi p hp.1 hJ
      have hne : (⟨p.1, hJ⟩ : G.InfoSet j) ≠ I := fun heq => hp.2 (congrArg Subtype.val heq)
      simpa [EFG.overrideStrategy_eq, EFG.singleDev_eq, hne] using h1
    · have hmj := hm j
      simp only [EFG.matchesNodePlayer_iff, EFG.overrideProfile_eq,
        Function.update_of_ne hji] at hmj
      simpa [EFG.afcceDevHistTuple_eq, hji, ↓reduceIte] using hmj
  · rintro ⟨ha'_mem, hm⟩ j
    by_cases hji : j = i
    · subst hji
      intro p hp hJ
      simp only [EFG.overrideProfile_eq, Function.update_self]
      by_cases hpI : p.1 = I.1
      · have hsub : (⟨p.1, hJ⟩ : G.InfoSet j) = I := Subtype.ext hpI
        have hp' : (I.1, p.2) ∈ G.playerHistory j.1 v.1 := by
          rcases p with ⟨p1, p2⟩; dsimp only at hpI ⊢; rwa [← hpI]
        have hp2 : p.2 = b := huniq p.2 hp'
        have ha'b : a'.1 = b := huniq a'.1 ha'_mem
        have hval : ∀ {J : G.InfoSet j} (e : J = I),
            (e.symm ▸ a' : G.Actions j J).1 = a'.1 := fun e => by cases e; rfl
        simp only [EFG.overrideStrategy_eq, EFG.singleDev_eq, hsub, ↓reduceDIte]
        rw [hval hsub]
        exact ha'b.trans hp2.symm
      · have hne : (⟨p.1, hJ⟩ : G.InfoSet j) ≠ I := fun heq => hpI (congrArg Subtype.val heq)
        simp only [EFG.overrideStrategy_eq, EFG.singleDev_eq, hne, ↓reduceDIte]
        have hmi := hm j
        simp only [EFG.afcceDevHistTuple_eq, ↓reduceIte] at hmi
        exact hmi p (List.mem_filter.mpr ⟨hp, by simp [hpI]⟩) hJ
    · have hmj := hm j
      simp only [EFG.afcceDevHistTuple_eq, hji, ↓reduceIte] at hmj
      simpa [EFG.matchesNodePlayer_iff, EFG.overrideProfile_eq, Function.update_of_ne hji] using hmj

/-- **Lemma (`prop:AFCE-best deviation payoff-last`)**: pointwise indicator identity for single-node
AFCE deviations (`singleDev I a'`) in terms of `afceDevHistTuple I a v`. -/
theorem prop_AFCE_best_deviation_payoff_last {G : EFG} (hG : G.Valid)
    {i : Fin G.numPlayers} (I : G.InfoSet i) (a a' : G.Actions i I)
    (σ : G.PureProfile) {v : Fin G.nodes.length} (hleaf : G.isLeaf v.1 = true) :
    G.indNode (G.overrideProfile σ (G.singleDev I a')) v.1 *
        G.indAction σ I a * G.indInfoSet I v.1 =
      (if (I.1, a'.1) ∈ G.playerHistory i.1 v.1 then (1 : ℝ) else 0) *
        G.indHistoryTuple σ (G.afceDevHistTuple I a v.1) := by
  classical
  rw [G.indNode_eq_ite, G.indHistoryTuple_eq_ite]
  simp only [EFG.indAction_eq, EFG.indInfoSet_eq]
  by_cases hdesc : G.descendantOfInfoSet i.1 I.1 v.1 = true
  · obtain ⟨b, hb⟩ := (G.descendantOfInfoSet_iff_mem_playerHistory hleaf).mp hdesc
    have hmatch_afce : (G.matchesHistoryTuple σ (G.afcceDevHistTuple I v.1) ∧ σ i I = a) ↔
        G.matchesHistoryTuple σ (G.afceDevHistTuple I a v.1) := by
      constructor
      · rintro ⟨hm, hσa⟩ j
        by_cases hji : j = i
        · subst hji
          intro p hp hJ
          simp only [EFG.afceDevHistTuple_eq, ↓reduceIte, List.mem_map] at hp
          obtain ⟨q, hq, rfl⟩ := hp
          by_cases hqI : q.1 = I.1
          · have hr : (if q.1 = I.1 then (I.1, a.1) else q) = (I.1, a.1) := by simp [hqI]
            revert hJ; rw [hr]; intro hJ
            have hsub : (⟨I.1, hJ⟩ : G.InfoSet j) = I := Subtype.ext rfl
            rw [hsub, hσa]
          · have hr : (if q.1 = I.1 then (I.1, a.1) else q) = q := by simp [hqI]
            revert hJ; rw [hr]; intro hJ
            have hmi := hm j
            simp only [EFG.afcceDevHistTuple_eq, ↓reduceIte] at hmi
            exact hmi q (List.mem_filter.mpr ⟨hq, by simp [hqI]⟩) hJ
        · have hmj := hm j
          simp only [EFG.afcceDevHistTuple_eq, hji, ↓reduceIte] at hmj
          simpa [EFG.afceDevHistTuple_eq, hji, ↓reduceIte] using hmj
      · intro hm
        refine ⟨fun j => ?_, ?_⟩
        · by_cases hji : j = i
          · subst hji
            intro p hp hJ
            simp only [EFG.afcceDevHistTuple_eq, ↓reduceIte, List.mem_filter,
              decide_eq_true_eq] at hp
            have hmi := hm j
            simp only [EFG.afceDevHistTuple_eq, ↓reduceIte] at hmi
            have hmem : p ∈ (G.playerHistory j.1 v.1).map
                (fun q => if q.1 = I.1 then (I.1, a.1) else q) :=
              List.mem_map.mpr ⟨p, hp.1, by simp [hp.2]⟩
            exact hmi p hmem hJ
          · have hmj := hm j
            simp only [EFG.afceDevHistTuple_eq, hji, ↓reduceIte] at hmj
            simpa [EFG.afcceDevHistTuple_eq, hji, ↓reduceIte] using hmj
        · have hmi := hm i
          simp only [EFG.afceDevHistTuple_eq, ↓reduceIte] at hmi
          have hmem : (I.1, a.1) ∈ (G.playerHistory i.1 v.1).map
              (fun q => if q.1 = I.1 then (I.1, a.1) else q) :=
            List.mem_map.mpr ⟨(I.1, b), hb, by simp⟩
          exact Fin.ext (hmi (I.1, a.1) hmem I.2)
    have hiff := G.matchesNode_singleDev_iff hG I a' σ hleaf hdesc
    by_cases ha' : (I.1, a'.1) ∈ G.playerHistory i.1 v.1
    · by_cases hm : G.matchesHistoryTuple σ (G.afceDevHistTuple I a v.1)
      · obtain ⟨hm1, hσa⟩ := hmatch_afce.mpr hm
        have hnode : G.matchesNode (G.overrideProfile σ (G.singleDev I a')) v.1 :=
          hiff.mpr ⟨ha', hm1⟩
        simp [hdesc, ha', hm, hσa, hnode]
      · by_cases hnode : G.matchesNode (G.overrideProfile σ (G.singleDev I a')) v.1
        · have hσne : σ i I ≠ a := fun hσa =>
            hm (hmatch_afce.mp ⟨(hiff.mp hnode).2, hσa⟩)
          simp [hdesc, ha', hm, hnode, hσne]
        · simp [hdesc, ha', hm, hnode]
    · have hnot : ¬ G.matchesNode (G.overrideProfile σ (G.singleDev I a')) v.1 :=
        fun h => ha' (hiff.mp h).1
      simp [hdesc, ha', hnot]
  · have hnotmem : (I.1, a'.1) ∉ G.playerHistory i.1 v.1 := fun hmem =>
      hdesc ((G.descendantOfInfoSet_iff_mem_playerHistory hleaf).mpr ⟨a'.1, hmem⟩)
    simp [hdesc, hnotmem]

/-- **Lemma (`prop:AFCCE-best deviation payoff-last`)**: pointwise indicator identity for
single-node AFCCE deviations (`singleDev I a'`) in terms of `afcceDevHistTuple I v`. -/
theorem prop_AFCCE_best_deviation_payoff_last {G : EFG} (hG : G.Valid)
    {i : Fin G.numPlayers} (I : G.InfoSet i) (a' : G.Actions i I)
    (σ : G.PureProfile) {v : Fin G.nodes.length} (hleaf : G.isLeaf v.1 = true) :
    G.indNode (G.overrideProfile σ (G.singleDev I a')) v.1 * G.indInfoSet I v.1 =
      (if (I.1, a'.1) ∈ G.playerHistory i.1 v.1 then (1 : ℝ) else 0) *
        G.indHistoryTuple σ (G.afcceDevHistTuple I v.1) := by
  classical
  rw [G.indNode_eq_ite, G.indHistoryTuple_eq_ite]
  simp only [EFG.indInfoSet_eq]
  by_cases hdesc : G.descendantOfInfoSet i.1 I.1 v.1 = true
  · have hiff := G.matchesNode_singleDev_iff hG I a' σ hleaf hdesc
    by_cases ha' : (I.1, a'.1) ∈ G.playerHistory i.1 v.1
    · by_cases hm : G.matchesHistoryTuple σ (G.afcceDevHistTuple I v.1)
      · simp [hdesc, ha', hm, hiff.mpr ⟨ha', hm⟩]
      · have hnot : ¬ G.matchesNode (G.overrideProfile σ (G.singleDev I a')) v.1 :=
          fun h => hm (hiff.mp h).2
        simp [hdesc, ha', hm, hnot]
    · have hnot : ¬ G.matchesNode (G.overrideProfile σ (G.singleDev I a')) v.1 :=
        fun h => ha' (hiff.mp h).1
      simp [hdesc, ha', hnot]
  · have hnotmem : (I.1, a'.1) ∉ G.playerHistory i.1 v.1 := fun hmem =>
      hdesc ((G.descendantOfInfoSet_iff_mem_playerHistory hleaf).mpr ⟨a'.1, hmem⟩)
    simp [hdesc, hnotmem]

/-! ### 3. Shared Helpers Connecting `optHistSet` and `prop_generic_best_deviation` -/

/-- Every history in `G.optHistSet (some I)` is of the form `h_i(I') ++ [(I', a')]` for some
`I' ⪰ I` and `a' ∈ A(I')`. -/
private theorem EFG.optHistSet_some_eq_append {G : EFG} (hG : G.Valid)
    {i : Fin G.numPlayers} {I : G.InfoSet i} {h : List (ℕ × ℕ)}
    (hh : h ∈ G.optHistSet (some I)) :
    ∃ (I' : G.InfoSet i) (a' : G.Actions i I'),
      G.infoSetLe i I I' ∧ h = G.infoSetHistory I' ++ [(I'.1, a'.1)] := by
  classical
  rw [G.mem_optHistSet_some_iff] at hh
  obtain ⟨⟨v, rfl⟩, a₀, ha₀⟩ := hh
  have hne : G.playerHistory i.1 v.1 ≠ [] := by
    intro hnil
    rw [hnil] at ha₀
    obtain ⟨t, ht⟩ := ha₀
    simp at ht
  let init := (G.playerHistory i.1 v.1).dropLast
  let last := (G.playerHistory i.1 v.1).getLast hne
  let J := last.1
  let c := last.2
  have heq : G.playerHistory i.1 v.1 = init ++ [(J, c)] :=
    (List.dropLast_append_getLast hne).symm
  have hmem : (J, c) ∈ G.playerHistory i.1 v.1 := by rw [heq]; simp
  have hJ : J ∈ G.infoSetsList i.1 := G.mem_infoSetsList_of_mem_playerHistory hmem
  have hc : c < G.arity i.1 J := G.action_lt_arity_of_mem_playerHistory hG hmem
  let I' : G.InfoSet i := ⟨J, hJ⟩
  let a' : G.Actions i I' := ⟨c, hc⟩
  obtain ⟨t, ht⟩ := G.infoSetHistory_prefix_of_mem_playerHistory hG (I := I') hmem
  have ht_nil : t = [] := by
    by_contra htn
    have hnd := G.playerHistory_nodup_infoSets hG i v.1
    have hlen_lt : (G.infoSetHistory I' ++ [(J, c)]).length < (G.playerHistory i.1 v.1).length := by
      have h1 : (G.playerHistory i.1 v.1).length =
          (G.infoSetHistory I' ++ [(J, c)]).length + t.length := by
        rw [← ht, List.length_append]
      have : 0 < t.length := List.length_pos_of_ne_nil htn
      omega
    have hmem_init : (J, c) ∈ init := by
      have hlen_le : (G.infoSetHistory I' ++ [(J, c)]).length ≤ init.length := by
        have h2 : (G.playerHistory i.1 v.1).length = init.length + 1 := by
          rw [heq, List.length_append, List.length_singleton]
        omega
      have htake := congrArg (List.take init.length) (ht.trans heq)
      rw [List.take_left' rfl] at htake
      rw [← htake, List.take_append, List.take_of_length_le hlen_le]
      exact List.mem_append_left _ (by simp)
    rw [heq, List.map_append, List.nodup_append] at hnd
    exact hnd.2.2 J (List.mem_map.mpr ⟨(J, c), hmem_init, rfl⟩) J (by simp) rfl
  have hhist_eq : G.playerHistory i.1 v.1 = G.infoSetHistory I' ++ [(I'.1, a'.1)] := by
    rw [← ht, ht_nil, List.append_nil]
  have hle : G.infoSetLe i I I' := by
    by_cases hII' : I = I'
    · rw [hII']; exact G.infoSetLe_refl I'
    · have hmem_a₀ : (I.1, a₀) ∈ G.infoSetHistory I' := by
        have h1 : (I.1, a₀) ∈ G.infoSetHistory I' ++ [(I'.1, a'.1)] := by
          rw [← hhist_eq]; exact ha₀.subset (by simp)
        rcases List.mem_append.mp h1 with h1 | h1
        · exact h1
        · simp only [List.mem_singleton, Prod.mk.injEq] at h1
          exact False.elim (hII' (Subtype.ext h1.1))
      exact (G.infoSetLe_iff_eq_or_mem_infoSetHistory hG).mpr (Or.inr ⟨a₀, hmem_a₀⟩)
  exact ⟨I', a', hle, hhist_eq⟩

/-- Every `IsSubgameDev I β` automatically matches `G.infoSetHistory I` (since `β` is `none` at all
information sets strictly preceding `I`). -/
private theorem EFG.matchesPartial_infoSetHistory_of_isSubgameDev {G : EFG} (hG : G.Valid)
    {i : Fin G.numPlayers} {I : G.InfoSet i} {β : G.PartialStrategy i}
    (hβ : G.IsSubgameDev I β) :
    G.matchesPartial β (G.infoSetHistory I) := by
  intro p hp hJ a ha
  obtain ⟨u, hu⟩ := G.exists_node_in_infoSet I
  rw [G.infoSetHistory_eq_of_isDecisionOf hG hu] at hp
  have hnot := G.not_infoSetLe_of_mem_playerHistory hG hu (J := ⟨p.1, hJ⟩) hp
  exact False.elim (hnot ((hβ ⟨p.1, hJ⟩).mp (by simp [ha])))

/-- For a valid game `G`, the empty history `[]` always lies in `G.optHistSet none`. -/
private theorem EFG.nil_mem_optHistSet_none {G : EFG} (hG : G.Valid)
    (i : Fin G.numPlayers) : ([] : List (ℕ × ℕ)) ∈ G.optHistSet (i := i) none := by
  rw [G.mem_optHistSet_none_iff]
  refine ⟨⟨0, List.length_pos_of_ne_nil hG.1.1⟩, ?_⟩
  simp [EFG.playerHistory_eq, G.rootPath_zero]

/-- Shared `hg_supp` helper: if `overrideProfile σ β` matches leaf `v` descending from `I'`, where
`I₀ ⪯ I'`, `IsOptSubgameDev I₀ β`, and `matchesPartial β (h_i(I') ++ [(I', a')])`, then
`h_i(I') ++ [(I', a')] <+: h_i(v)`. -/
private theorem EFG.prefix_of_matchesNode_override {G : EFG} (hG : G.Valid)
    {i : Fin G.numPlayers} {I₀ : Option (G.InfoSet i)}
    {I' : G.InfoSet i} {a' : G.Actions i I'} {β : G.PartialStrategy i}
    {σ : G.PureProfile} {v : Fin G.nodes.length}
    (hle : G.optInfoSetLe i I₀ I') (hβ_dev : G.IsOptSubgameDev I₀ β)
    (hleaf : G.isLeaf v.1 = true)
    (hβ_ext : G.matchesPartial β (G.infoSetHistory I' ++ [(I'.1, a'.1)]))
    (hdesc : G.descendantOfInfoSet i.1 I'.1 v.1 = true)
    (hm : G.matchesNode (G.overrideProfile σ β) v.1) :
    G.infoSetHistory I' ++ [(I'.1, a'.1)] <+: G.playerHistory i.1 v.1 := by
  obtain ⟨b, hb⟩ := (G.descendantOfInfoSet_iff_mem_playerHistory hleaf).mp hdesc
  obtain ⟨t, ht⟩ := G.infoSetHistory_prefix_of_mem_playerHistory hG (I := I') hb
  obtain ⟨c, hc⟩ := Option.isSome_iff_exists.mp ((hβ_dev I').mpr hle)
  have hca' : c.1 = a'.1 := hβ_ext (I'.1, a'.1) (by simp) I'.2 c hc
  have hcb : c.1 = b := by
    have hmi := hm i (I'.1, b) hb I'.2
    simpa [EFG.overrideProfile_eq, Function.update_self, EFG.overrideStrategy_eq, hc] using hmi
  have hba' : b = a'.1 := hcb.symm.trans hca'
  exact ⟨t, by rwa [hba'] at ht⟩

/-- Correspondence between total `PureStrategy i` and `IsOptSubgameDev none` partial strategies. -/
private def EFG.pureToPartial (G : EFG) {i : Fin G.numPlayers}
    (β : G.PureStrategy i) : G.PartialStrategy i :=
  fun J => some (β J)

private theorem EFG.isOptSubgameDev_none_pureToPartial (G : EFG) {i : Fin G.numPlayers}
    (β : G.PureStrategy i) : G.IsOptSubgameDev none (G.pureToPartial β) := by
  intro J; simp [EFG.pureToPartial, EFG.optInfoSetLe_none]

private theorem EFG.overrideProfile_pureToPartial (G : EFG) {i : Fin G.numPlayers}
    (σ : G.PureProfile) (β : G.PureStrategy i) :
    G.overrideProfile σ (G.pureToPartial β) = G.updateProfile σ β := by
  funext j
  by_cases hji : j = i
  · subst hji
    funext J
    simp [EFG.overrideProfile_eq, EFG.updateProfile_eq, EFG.overrideStrategy_eq, EFG.pureToPartial]
  · simp [EFG.overrideProfile_eq, EFG.updateProfile_eq, Function.update_of_ne hji]

private theorem EFG.exists_pure_of_isOptSubgameDev_none {G : EFG} {i : Fin G.numPlayers}
    {β : G.PartialStrategy i} (hβ : G.IsOptSubgameDev none β) :
    ∃ β' : G.PureStrategy i, β = G.pureToPartial β' := by
  classical
  refine ⟨fun J => Option.get (β J) ((hβ J).mpr trivial), ?_⟩
  funext J
  simp [EFG.pureToPartial]

/-! ### 4. Linear-Programming Predicates (`th:EFCE`–`th:AFCCE`) -/

/-- Exact objective value of a single pure profile `σ` in `inst`. -/
@[expose] noncomputable def EFGInstance.pureObjValue (inst : EFGInstance)
    (σ : inst.game.PureProfile) : ℝ :=
  ∑ i : Fin inst.game.numPlayers,
    (inst.objWeights.getD i.1 0 : ℝ) *
      ∑ v ∈ inst.game.leaves,
        (inst.game.chanceReach v.1 : ℝ) * (inst.game.payoff v.1 i.1 : ℝ) *
          inst.game.indNode σ v.1

/-- `inst.objValue μ` expands as `∑ σ, μ σ * inst.pureObjValue σ`. -/
theorem EFGInstance.objValue_eq_sum_pureObjValue (inst : EFGInstance)
    (μ : inst.game.PureProfile → ℝ) :
    inst.objValue μ = ∑ σ : inst.game.PureProfile, μ σ * inst.pureObjValue σ := by
  unfold EFGInstance.pureObjValue; simp only [EFGInstance.objValue_eq, EFG.expPayoff_eq]
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun σ _ => ?_
  refine Finset.sum_congr rfl fun i _ => ?_
  refine Finset.sum_congr rfl fun v _ => ?_
  ring

/-- `inst.objValue μ` in terms of honest history-tuple variables `Z_{h(v)}`. -/
theorem EFGInstance.objValue_eq_sum_honest (inst : EFGInstance)
    (μ : inst.game.PureProfile → ℝ) :
    inst.objValue μ =
      ∑ i : Fin inst.game.numPlayers,
        (inst.objWeights.getD i.1 0 : ℝ) *
          ∑ v ∈ inst.game.leaves,
            (inst.game.chanceReach v.1 : ℝ) * (inst.game.payoff v.1 i.1 : ℝ) *
              (∑ σ : inst.game.PureProfile,
                μ σ * inst.game.indHistoryTuple σ (inst.game.honestHistTuple v.1)) := by
  simp only [EFGInstance.objValue_eq, EFG.expPayoff_eq]
  refine Finset.sum_congr rfl fun i _ => ?_
  congr 1
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [inst.game.indHistoryTuple_honestHistTuple]
  ring

/-- Paper LP predicate for **EFCE** (`th:EFCE`) with explicit `Z_h`, `θ_h`, `θ_I` variables on
support `S`. -/
@[expose] def EFGInstance.HasEFCELP (inst : EFGInstance)
    (S : Finset inst.game.PureProfile) : Prop :=
  let G := inst.game
  ∃ (μ : G.PureProfile → ℝ) (Z : G.HistoryTuple → ℝ)
    (θ_h : ∀ (i : Fin G.numPlayers) (I : G.InfoSet i), G.Actions i I → List (ℕ × ℕ) → ℝ)
    (θ_I : ∀ (i : Fin G.numPlayers) (I : G.InfoSet i), G.Actions i I → G.InfoSet i → ℝ),
    IsMixedStrategy μ ∧
    (∀ σ, σ ∉ S → μ σ = 0) ∧
    (∀ h ∈ G.relevantEFCE, Z h = ∑ σ ∈ S, μ σ * G.indHistoryTuple σ h) ∧
    (inst.threshold : ℝ) ≤
      ∑ i : Fin G.numPlayers, (inst.objWeights.getD i.1 0 : ℝ) *
        ∑ v ∈ G.leaves, (G.chanceReach v.1 : ℝ) * (G.payoff v.1 i.1 : ℝ) *
          Z (G.honestHistTuple v.1) ∧
    (∀ (i : Fin G.numPlayers) (I : G.InfoSet i) (a : G.Actions i I),
      (∀ h ∈ G.optHistSet (some I),
        θ_h i I a h =
          (∑ v ∈ G.leaves.filter (fun v => G.playerHistory i.1 v.1 = h),
            (G.payoff v.1 i.1 : ℝ) * (G.chanceReach v.1 : ℝ) *
              Z (G.efceDevHistTuple I a v.1)) +
          ∑ J ∈ univ.filter (fun J : G.InfoSet i => G.infoSetHistory J = h),
            θ_I i I a J) ∧
      (∀ I' : G.InfoSet i, G.infoSetLe i I I' → ∀ a' : G.Actions i I',
        θ_I i I a I' ≥ θ_h i I a (G.infoSetHistory I' ++ [(I'.1, a'.1)])) ∧
      θ_I i I a I ≤
        ∑ v ∈ G.leaves.filter (fun v => (I.1, a.1) ∈ G.playerHistory i.1 v.1),
          (G.chanceReach v.1 : ℝ) * (G.payoff v.1 i.1 : ℝ) * Z (G.honestHistTuple v.1))

/-- Paper LP predicate for **EFCCE** (`th:EFCCE`) with explicit `Z_h`, `θ_h`, `θ_I` variables on
support `S`. -/
@[expose] def EFGInstance.HasEFCCELP (inst : EFGInstance)
    (S : Finset inst.game.PureProfile) : Prop :=
  let G := inst.game
  ∃ (μ : G.PureProfile → ℝ) (Z : G.HistoryTuple → ℝ)
    (θ_h : ∀ (i : Fin G.numPlayers), G.InfoSet i → List (ℕ × ℕ) → ℝ)
    (θ_I : ∀ (i : Fin G.numPlayers), G.InfoSet i → G.InfoSet i → ℝ),
    IsMixedStrategy μ ∧
    (∀ σ, σ ∉ S → μ σ = 0) ∧
    (∀ h ∈ G.relevantEFCCE, Z h = ∑ σ ∈ S, μ σ * G.indHistoryTuple σ h) ∧
    (inst.threshold : ℝ) ≤
      ∑ i : Fin G.numPlayers, (inst.objWeights.getD i.1 0 : ℝ) *
        ∑ v ∈ G.leaves, (G.chanceReach v.1 : ℝ) * (G.payoff v.1 i.1 : ℝ) *
          Z (G.honestHistTuple v.1) ∧
    (∀ (i : Fin G.numPlayers) (I : G.InfoSet i),
      (∀ h ∈ G.optHistSet (some I),
        θ_h i I h =
          (∑ v ∈ G.leaves.filter (fun v => G.playerHistory i.1 v.1 = h),
            (G.payoff v.1 i.1 : ℝ) * (G.chanceReach v.1 : ℝ) *
              Z (G.efcceDevHistTuple I v.1)) +
          ∑ J ∈ univ.filter (fun J : G.InfoSet i => G.infoSetHistory J = h),
            θ_I i I J) ∧
      (∀ I' : G.InfoSet i, G.infoSetLe i I I' → ∀ a' : G.Actions i I',
        θ_I i I I' ≥ θ_h i I (G.infoSetHistory I' ++ [(I'.1, a'.1)])) ∧
      θ_I i I I ≤
        ∑ v ∈ G.leaves.filter (fun v => G.descendantOfInfoSet i.1 I.1 v.1 = true),
          (G.chanceReach v.1 : ℝ) * (G.payoff v.1 i.1 : ℝ) * Z (G.honestHistTuple v.1))

/-- Paper LP predicate for **NFCCE** (`th:NFCCE`) with explicit `Z_h`, `θ_h`, `θ_I` variables on
support `S`. -/
@[expose] def EFGInstance.HasNFCCELP (inst : EFGInstance)
    (S : Finset inst.game.PureProfile) : Prop :=
  let G := inst.game
  ∃ (μ : G.PureProfile → ℝ) (Z : G.HistoryTuple → ℝ)
    (θ_h : Fin G.numPlayers → List (ℕ × ℕ) → ℝ)
    (θ_I : ∀ (i : Fin G.numPlayers), G.InfoSet i → ℝ),
    IsMixedStrategy μ ∧
    (∀ σ, σ ∉ S → μ σ = 0) ∧
    (∀ h ∈ G.relevantNFCCE, Z h = ∑ σ ∈ S, μ σ * G.indHistoryTuple σ h) ∧
    (inst.threshold : ℝ) ≤
      ∑ i : Fin G.numPlayers, (inst.objWeights.getD i.1 0 : ℝ) *
        ∑ v ∈ G.leaves, (G.chanceReach v.1 : ℝ) * (G.payoff v.1 i.1 : ℝ) *
          Z (G.honestHistTuple v.1) ∧
    (∀ i : Fin G.numPlayers,
      (∀ h ∈ G.optHistSet (i := i) none,
        θ_h i h =
          (∑ v ∈ G.leaves.filter (fun v => G.playerHistory i.1 v.1 = h),
            (G.payoff v.1 i.1 : ℝ) * (G.chanceReach v.1 : ℝ) *
              Z (G.nfcceDevHistTuple i v.1)) +
          ∑ J ∈ univ.filter (fun J : G.InfoSet i => G.infoSetHistory J = h),
            θ_I i J) ∧
      (∀ (I' : G.InfoSet i) (a' : G.Actions i I'),
        θ_I i I' ≥ θ_h i (G.infoSetHistory I' ++ [(I'.1, a'.1)])) ∧
      θ_h i [] ≤
        ∑ v ∈ G.leaves, (G.chanceReach v.1 : ℝ) * (G.payoff v.1 i.1 : ℝ) *
          Z (G.honestHistTuple v.1))

/-- Paper LP predicate for **AFCE** (`th:AFCE`) with explicit `Z_h` variables on support `S`. -/
@[expose] def EFGInstance.HasAFCELP (inst : EFGInstance)
    (S : Finset inst.game.PureProfile) : Prop :=
  let G := inst.game
  ∃ (μ : G.PureProfile → ℝ) (Z : G.HistoryTuple → ℝ),
    IsMixedStrategy μ ∧
    (∀ σ, σ ∉ S → μ σ = 0) ∧
    (∀ h ∈ G.relevantAFCE, Z h = ∑ σ ∈ S, μ σ * G.indHistoryTuple σ h) ∧
    (inst.threshold : ℝ) ≤
      ∑ i : Fin G.numPlayers, (inst.objWeights.getD i.1 0 : ℝ) *
        ∑ v ∈ G.leaves, (G.chanceReach v.1 : ℝ) * (G.payoff v.1 i.1 : ℝ) *
          Z (G.honestHistTuple v.1) ∧
    (∀ (i : Fin G.numPlayers) (I : G.InfoSet i) (a a' : G.Actions i I),
      (∑ v ∈ G.leaves.filter (fun v => (I.1, a'.1) ∈ G.playerHistory i.1 v.1),
        (G.chanceReach v.1 : ℝ) * (G.payoff v.1 i.1 : ℝ) * Z (G.afceDevHistTuple I a v.1)) ≤
      (∑ v ∈ G.leaves.filter (fun v => (I.1, a.1) ∈ G.playerHistory i.1 v.1),
        (G.chanceReach v.1 : ℝ) * (G.payoff v.1 i.1 : ℝ) * Z (G.honestHistTuple v.1)))

/-- Paper LP predicate for **AFCCE** (`th:AFCCE`) with explicit `Z_h` variables on support `S`. -/
@[expose] def EFGInstance.HasAFCCELP (inst : EFGInstance)
    (S : Finset inst.game.PureProfile) : Prop :=
  let G := inst.game
  ∃ (μ : G.PureProfile → ℝ) (Z : G.HistoryTuple → ℝ),
    IsMixedStrategy μ ∧
    (∀ σ, σ ∉ S → μ σ = 0) ∧
    (∀ h ∈ G.relevantAFCCE, Z h = ∑ σ ∈ S, μ σ * G.indHistoryTuple σ h) ∧
    (inst.threshold : ℝ) ≤
      ∑ i : Fin G.numPlayers, (inst.objWeights.getD i.1 0 : ℝ) *
        ∑ v ∈ G.leaves, (G.chanceReach v.1 : ℝ) * (G.payoff v.1 i.1 : ℝ) *
          Z (G.honestHistTuple v.1) ∧
    (∀ (i : Fin G.numPlayers) (I : G.InfoSet i) (a' : G.Actions i I),
      (∑ v ∈ G.leaves.filter (fun v => (I.1, a'.1) ∈ G.playerHistory i.1 v.1),
        (G.chanceReach v.1 : ℝ) * (G.payoff v.1 i.1 : ℝ) * Z (G.afcceDevHistTuple I v.1)) ≤
      (∑ v ∈ G.leaves.filter (fun v => G.descendantOfInfoSet i.1 I.1 v.1 = true),
        (G.chanceReach v.1 : ℝ) * (G.payoff v.1 i.1 : ℝ) * Z (G.honestHistTuple v.1)))

/-! ### 5. Fixed-`μ` Equivalences Between Equilibrium Conditions and DP Systems -/

private theorem prefix_of_override_sum_ne_zero {G : EFG} (hG : G.Valid)
    {i : Fin G.numPlayers} {I₀ : Option (G.InfoSet i)}
    {I' : G.InfoSet i} {a' : G.Actions i I'} {β : G.PartialStrategy i}
    {v : Fin G.nodes.length} {g : G.PartialStrategy i → Fin G.nodes.length → ℝ}
    (hle : G.optInfoSetLe i I₀ I') (hβ_dev : G.IsOptSubgameDev I₀ β)
    (hv : v ∈ G.leaves) (hβ_ext : G.matchesPartial β (G.infoSetHistory I' ++ [(I'.1, a'.1)]))
    (hdesc : G.descendantOfInfoSet i.1 I'.1 v.1 = true)
    (hzero : (∀ σ : G.PureProfile, G.indNode (G.overrideProfile σ β) v.1 = 0) → g β v = 0)
    (hne : g β v ≠ 0) :
    G.infoSetHistory I' ++ [(I'.1, a'.1)] <+: G.playerHistory i.1 v.1 := by
  have hleaf : G.isLeaf v.1 = true := (mem_filter.mp hv).2
  have hex : ∃ σ : G.PureProfile, G.indNode (G.overrideProfile σ β) v.1 ≠ 0 := by
    by_contra hnone; push Not at hnone; exact hne (hzero hnone)
  obtain ⟨σ, hσ⟩ := hex
  have hm : G.matchesNode (G.overrideProfile σ β) v.1 := by
    by_contra hnot; exact hσ (G.indNode_of_not_matches hnot)
  exact G.prefix_of_matchesNode_override hG hle hβ_dev hleaf hβ_ext hdesc hm

/-- Fixed-plan DP equivalence for EFCE deviations at `(i, I, a)`. -/
theorem EFG.efce_dp_iff {G : EFG} (hG : G.Valid) (μ : G.PureProfile → ℝ)
    (i : Fin G.numPlayers) (I : G.InfoSet i) (a : G.Actions i I) :
    (∀ β : G.PartialStrategy i, G.IsSubgameDev I β →
      (∑ σ : G.PureProfile, ∑ v ∈ G.leaves,
        μ σ * (G.chanceReach v.1 : ℝ) * G.indNode (G.overrideProfile σ β) v.1 *
          G.indAction σ I a * G.indInfoSet I v.1 * (G.payoff v.1 i.1 : ℝ)) ≤
      (∑ σ : G.PureProfile, ∑ v ∈ G.leaves,
        μ σ * (G.chanceReach v.1 : ℝ) * G.indNode σ v.1 *
          G.indAction σ I a * G.indInfoSet I v.1 * (G.payoff v.1 i.1 : ℝ))) ↔
    ∃ (θ_h : List (ℕ × ℕ) → ℝ) (θ_I : G.InfoSet i → ℝ),
      (∀ h ∈ G.optHistSet (some I),
        θ_h h =
          (∑ v ∈ G.leaves.filter (fun v => G.playerHistory i.1 v.1 = h),
            (G.payoff v.1 i.1 : ℝ) * (G.chanceReach v.1 : ℝ) *
              (∑ σ : G.PureProfile, μ σ * G.indHistoryTuple σ (G.efceDevHistTuple I a v.1))) +
          ∑ J ∈ univ.filter (fun J : G.InfoSet i => G.infoSetHistory J = h), θ_I J) ∧
      (∀ I' : G.InfoSet i, G.infoSetLe i I I' → ∀ a' : G.Actions i I',
        θ_I I' ≥ θ_h (G.infoSetHistory I' ++ [(I'.1, a'.1)])) ∧
      θ_I I ≤
        ∑ v ∈ G.leaves.filter (fun v => (I.1, a.1) ∈ G.playerHistory i.1 v.1),
          (G.chanceReach v.1 : ℝ) * (G.payoff v.1 i.1 : ℝ) *
            (∑ σ : G.PureProfile, μ σ * G.indHistoryTuple σ (G.honestHistTuple v.1)) := by
  classical
  let f : Fin G.nodes.length → ℝ := fun v =>
    (G.payoff v.1 i.1 : ℝ) * (G.chanceReach v.1 : ℝ) *
      (∑ σ : G.PureProfile, μ σ * G.indHistoryTuple σ (G.efceDevHistTuple I a v.1))
  let g : G.PartialStrategy i → Fin G.nodes.length → ℝ := fun β v =>
    (G.payoff v.1 i.1 : ℝ) * (G.chanceReach v.1 : ℝ) *
      (∑ σ : G.PureProfile, μ σ * G.indNode (G.overrideProfile σ β) v.1 *
        G.indInfoSet I v.1 * G.indAction σ I a)
  have hfol_eq :
      (∑ σ : G.PureProfile, ∑ v ∈ G.leaves,
        μ σ * (G.chanceReach v.1 : ℝ) * G.indNode σ v.1 *
          G.indAction σ I a * G.indInfoSet I v.1 * (G.payoff v.1 i.1 : ℝ)) =
      ∑ v ∈ G.leaves.filter (fun v => (I.1, a.1) ∈ G.playerHistory i.1 v.1),
        (G.chanceReach v.1 : ℝ) * (G.payoff v.1 i.1 : ℝ) *
          (∑ σ : G.PureProfile, μ σ * G.indHistoryTuple σ (G.honestHistTuple v.1)) := by
    rw [Finset.sum_comm, Finset.sum_filter]
    refine Finset.sum_congr rfl fun v hv => ?_
    have hleaf : G.isLeaf v.1 = true := (mem_filter.mp hv).2
    have hpt : ∀ σ : G.PureProfile,
        μ σ * (G.chanceReach v.1 : ℝ) * G.indNode σ v.1 * G.indAction σ I a *
          G.indInfoSet I v.1 * (G.payoff v.1 i.1 : ℝ) =
        (if (I.1, a.1) ∈ G.playerHistory i.1 v.1 then (1 : ℝ) else 0) *
          ((G.chanceReach v.1 : ℝ) * (G.payoff v.1 i.1 : ℝ) *
            (μ σ * G.indHistoryTuple σ (G.honestHistTuple v.1))) := by
      intro σ
      have h := G.indNode_mul_indAction_mul_indInfoSet hG I a σ hleaf
      calc μ σ * (G.chanceReach v.1 : ℝ) * G.indNode σ v.1 * G.indAction σ I a *
              G.indInfoSet I v.1 * (G.payoff v.1 i.1 : ℝ)
          = μ σ * (G.chanceReach v.1 : ℝ) * (G.payoff v.1 i.1 : ℝ) *
              (G.indNode σ v.1 * G.indAction σ I a * G.indInfoSet I v.1) := by ring
        _ = μ σ * (G.chanceReach v.1 : ℝ) * (G.payoff v.1 i.1 : ℝ) *
              ((if (I.1, a.1) ∈ G.playerHistory i.1 v.1 then (1 : ℝ) else 0) *
                G.indHistoryTuple σ (G.honestHistTuple v.1)) := by rw [h]
        _ = _ := by ring
    simp_rw [hpt, ← Finset.mul_sum]
    split_ifs <;> simp
  have hdev_eq : ∀ β : G.PartialStrategy i,
      (∑ σ : G.PureProfile, ∑ v ∈ G.leaves,
        μ σ * (G.chanceReach v.1 : ℝ) * G.indNode (G.overrideProfile σ β) v.1 *
          G.indAction σ I a * G.indInfoSet I v.1 * (G.payoff v.1 i.1 : ℝ)) =
      ∑ v ∈ G.leaves.filter (fun v => G.descendantOfInfoSet i.1 I.1 v.1 = true), g β v := by
    intro β
    rw [Finset.sum_comm, Finset.sum_filter]
    refine Finset.sum_congr rfl fun v _ => ?_
    by_cases hdesc : G.descendantOfInfoSet i.1 I.1 v.1 = true
    · simp only [hdesc, ↓reduceIte, g, Finset.mul_sum]
      refine Finset.sum_congr rfl fun σ _ => by ring
    · simp only [hdesc]
      apply Finset.sum_eq_zero
      intro σ _
      simp [EFG.indInfoSet_eq, hdesc]
  have hg_local : ∀ (β β' : G.PartialStrategy i) (v : Fin G.nodes.length),
      G.IsOptSubgameDev (some I) β → G.IsOptSubgameDev (some I) β' → v ∈ G.leaves →
      (G.matchesPartial β (G.playerHistory i.1 v.1) ↔
        G.matchesPartial β' (G.playerHistory i.1 v.1)) → g β v = g β' v := by
    intro β β' v hβ hβ' hv hiff
    have hleaf : G.isLeaf v.1 = true := (mem_filter.mp hv).2
    by_cases hdesc : G.descendantOfInfoSet i.1 I.1 v.1 = true
    · dsimp only [g]
      congr 1
      refine Finset.sum_congr rfl fun σ _ => ?_
      have hind : G.indNode (G.overrideProfile σ β) v.1 =
          G.indNode (G.overrideProfile σ β') v.1 := by
        apply G.indNode_congr
        constructor <;> intro hm j
        · by_cases hji : j = i
          · subst hji
            have hmi := hm j
            simp only [EFG.matchesNodePlayer_iff, EFG.overrideProfile_eq,
              Function.update_self] at hmi ⊢
            rw [G.matchesHistory_override_iff_of_descendant hG hβ (σ j) hleaf hdesc] at hmi
            rw [G.matchesHistory_override_iff_of_descendant hG hβ' (σ j) hleaf hdesc]
            exact ⟨hmi.1, hiff.mp hmi.2⟩
          · simpa [EFG.matchesNodePlayer_iff, EFG.overrideProfile_eq,
            Function.update_of_ne hji] using hm j
        · by_cases hji : j = i
          · subst hji
            have hmi := hm j
            simp only [EFG.matchesNodePlayer_iff, EFG.overrideProfile_eq,
              Function.update_self] at hmi ⊢
            rw [G.matchesHistory_override_iff_of_descendant hG hβ' (σ j) hleaf hdesc] at hmi
            rw [G.matchesHistory_override_iff_of_descendant hG hβ (σ j) hleaf hdesc]
            exact ⟨hmi.1, hiff.mpr hmi.2⟩
          · simpa [EFG.matchesNodePlayer_iff, EFG.overrideProfile_eq,
            Function.update_of_ne hji] using hm j
      rw [hind]
    · simp [g, EFG.indInfoSet_eq, hdesc]
  have hfg_eq : ∀ h ∈ G.optHistSet (some I), ∀ (β : G.PartialStrategy i),
      G.IsOptSubgameDev (some I) β → G.matchesPartial β h →
      (∑ v ∈ G.leaves.filter (fun v => G.playerHistory i.1 v.1 = h), f v) =
        ∑ v ∈ G.leaves.filter (fun v => G.playerHistory i.1 v.1 = h), g β v := by
    intro h hh β hβ hβ_h
    obtain ⟨I', a', hle, rfl⟩ := G.optHistSet_some_eq_append hG hh
    have hlast := prop_EFCE_best_deviation_payoff_last hG hle a a' hβ hβ_h μ
    have hL : (∑ v ∈ G.leaves.filter (fun v =>
        G.playerHistory i.1 v.1 = G.infoSetHistory I' ++ [(I'.1, a'.1)]), f v) =
        ∑ σ : G.PureProfile, ∑ v ∈ G.leaves.filter (fun v =>
          G.playerHistory i.1 v.1 = G.infoSetHistory I' ++ [(I'.1, a'.1)]),
          (G.payoff v.1 i.1 : ℝ) * (G.chanceReach v.1 : ℝ) * μ σ *
            G.indHistoryTuple σ (G.efceDevHistTuple I a v.1) := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun v _ => ?_
      simp only [f, Finset.mul_sum]
      refine Finset.sum_congr rfl fun σ _ => by ring
    have hR : (∑ v ∈ G.leaves.filter (fun v =>
        G.playerHistory i.1 v.1 = G.infoSetHistory I' ++ [(I'.1, a'.1)]), g β v) =
        ∑ σ : G.PureProfile, ∑ v ∈ G.leaves.filter (fun v =>
          G.playerHistory i.1 v.1 = G.infoSetHistory I' ++ [(I'.1, a'.1)]),
          (G.payoff v.1 i.1 : ℝ) * (G.chanceReach v.1 : ℝ) * μ σ *
            G.indNode (G.overrideProfile σ β) v.1 * G.indInfoSet I v.1 * G.indAction σ I a := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun v _ => ?_
      simp only [g, Finset.mul_sum]
      refine Finset.sum_congr rfl fun σ _ => by ring
    rw [hL, hR, hlast]
  have hDP := prop_generic_best_deviation hG (some I) f g
    (fun _ _ _ _ hle hβ hv hext hdesc hne =>
      prefix_of_override_sum_ne_zero hG hle hβ hv hext hdesc (fun h0 => by simp [g, h0]) hne)
    hg_local hfg_eq
  have hS_ne : ((univ : Finset (G.PartialStrategy i)).filter
      fun β => G.IsOptSubgameDev (some I) β ∧
        G.matchesPartial β (G.infoSetHistory I)).Nonempty := by
    obtain ⟨u, hu⟩ := G.exists_node_in_infoSet I
    obtain ⟨β, hβ1, hβ2⟩ := G.exists_optSubgameDev_matchesPartial hG (some I) u
    rw [← G.infoSetHistory_eq_of_isDecisionOf hG hu] at hβ2
    exact ⟨β, mem_filter.mpr ⟨mem_univ _, hβ1, hβ2⟩⟩
  have hbest_eq := G.bestDevValI_eq_sup' (some I) g I hS_ne
  constructor
  · intro hdev
    refine ⟨G.bestDevValH (some I) g, G.bestDevValI (some I) g, hDP.1.1, hDP.1.2, ?_⟩
    rw [← hfol_eq, hbest_eq]
    apply Finset.sup'_le
    intro β hβ
    rw [← hdev_eq β]
    exact hdev β (mem_filter.mp hβ).2.1
  · rintro ⟨θ_h, θ_I, hθ_h, hθ_I, hroot⟩ β hβ
    have hdom := (hDP.2 θ_h θ_I hθ_h hθ_I).2 I (G.infoSetLe_refl I)
    have hmem : β ∈ (univ : Finset (G.PartialStrategy i)).filter
        (fun β => G.IsOptSubgameDev (some I) β ∧ G.matchesPartial β (G.infoSetHistory I)) :=
      mem_filter.mpr ⟨mem_univ _, hβ, G.matchesPartial_infoSetHistory_of_isSubgameDev hG hβ⟩
    calc _ = ∑ v ∈ G.leaves.filter (fun v => G.descendantOfInfoSet i.1 I.1 v.1 = true), g β v :=
            hdev_eq β
      _ ≤ G.bestDevValI (some I) g I := by
          rw [hbest_eq]
          exact Finset.le_sup' (f := fun β =>
            ∑ v ∈ G.leaves.filter (fun v => G.descendantOfInfoSet i.1 I.1 v.1 = true), g β v) hmem
      _ ≤ θ_I I := hdom
      _ ≤ _ := by rwa [hfol_eq]

/-- Fixed-plan DP equivalence for EFCCE deviations at `(i, I)`. -/
theorem EFG.efcce_dp_iff {G : EFG} (hG : G.Valid) (μ : G.PureProfile → ℝ)
    (i : Fin G.numPlayers) (I : G.InfoSet i) :
    (∀ β : G.PartialStrategy i, G.IsSubgameDev I β →
      (∑ σ : G.PureProfile, ∑ v ∈ G.leaves,
        μ σ * (G.chanceReach v.1 : ℝ) * G.indNode (G.overrideProfile σ β) v.1 *
          G.indInfoSet I v.1 * (G.payoff v.1 i.1 : ℝ)) ≤
      (∑ σ : G.PureProfile, ∑ v ∈ G.leaves,
        μ σ * (G.chanceReach v.1 : ℝ) * G.indNode σ v.1 *
          G.indInfoSet I v.1 * (G.payoff v.1 i.1 : ℝ))) ↔
    ∃ (θ_h : List (ℕ × ℕ) → ℝ) (θ_I : G.InfoSet i → ℝ),
      (∀ h ∈ G.optHistSet (some I),
        θ_h h =
          (∑ v ∈ G.leaves.filter (fun v => G.playerHistory i.1 v.1 = h),
            (G.payoff v.1 i.1 : ℝ) * (G.chanceReach v.1 : ℝ) *
              (∑ σ : G.PureProfile, μ σ * G.indHistoryTuple σ (G.efcceDevHistTuple I v.1))) +
          ∑ J ∈ univ.filter (fun J : G.InfoSet i => G.infoSetHistory J = h), θ_I J) ∧
      (∀ I' : G.InfoSet i, G.infoSetLe i I I' → ∀ a' : G.Actions i I',
        θ_I I' ≥ θ_h (G.infoSetHistory I' ++ [(I'.1, a'.1)])) ∧
      θ_I I ≤
        ∑ v ∈ G.leaves.filter (fun v => G.descendantOfInfoSet i.1 I.1 v.1 = true),
          (G.chanceReach v.1 : ℝ) * (G.payoff v.1 i.1 : ℝ) *
            (∑ σ : G.PureProfile, μ σ * G.indHistoryTuple σ (G.honestHistTuple v.1)) := by
  classical
  let f : Fin G.nodes.length → ℝ := fun v =>
    (G.payoff v.1 i.1 : ℝ) * (G.chanceReach v.1 : ℝ) *
      (∑ σ : G.PureProfile, μ σ * G.indHistoryTuple σ (G.efcceDevHistTuple I v.1))
  let g : G.PartialStrategy i → Fin G.nodes.length → ℝ := fun β v =>
    (G.payoff v.1 i.1 : ℝ) * (G.chanceReach v.1 : ℝ) *
      (∑ σ : G.PureProfile, μ σ * G.indNode (G.overrideProfile σ β) v.1 * G.indInfoSet I v.1)
  have hfol_eq :
      (∑ σ : G.PureProfile, ∑ v ∈ G.leaves,
        μ σ * (G.chanceReach v.1 : ℝ) * G.indNode σ v.1 *
          G.indInfoSet I v.1 * (G.payoff v.1 i.1 : ℝ)) =
      ∑ v ∈ G.leaves.filter (fun v => G.descendantOfInfoSet i.1 I.1 v.1 = true),
        (G.chanceReach v.1 : ℝ) * (G.payoff v.1 i.1 : ℝ) *
          (∑ σ : G.PureProfile, μ σ * G.indHistoryTuple σ (G.honestHistTuple v.1)) := by
    rw [Finset.sum_comm, Finset.sum_filter]
    refine Finset.sum_congr rfl fun v _ => ?_
    by_cases hdesc : G.descendantOfInfoSet i.1 I.1 v.1 = true
    · simp only [hdesc, ↓reduceIte, Finset.mul_sum]
      refine Finset.sum_congr rfl fun σ _ => ?_
      rw [G.indHistoryTuple_honestHistTuple]
      simp [EFG.indInfoSet_eq, hdesc]
      ring
    · simp only [hdesc]
      apply Finset.sum_eq_zero
      intro σ _; simp [EFG.indInfoSet_eq, hdesc]
  have hdev_eq : ∀ β : G.PartialStrategy i,
      (∑ σ : G.PureProfile, ∑ v ∈ G.leaves,
        μ σ * (G.chanceReach v.1 : ℝ) * G.indNode (G.overrideProfile σ β) v.1 *
          G.indInfoSet I v.1 * (G.payoff v.1 i.1 : ℝ)) =
      ∑ v ∈ G.leaves.filter (fun v => G.descendantOfInfoSet i.1 I.1 v.1 = true), g β v := by
    intro β
    rw [Finset.sum_comm, Finset.sum_filter]
    refine Finset.sum_congr rfl fun v _ => ?_
    by_cases hdesc : G.descendantOfInfoSet i.1 I.1 v.1 = true
    · simp only [hdesc, ↓reduceIte, g, Finset.mul_sum]
      refine Finset.sum_congr rfl fun σ _ => by ring
    · simp only [hdesc]
      apply Finset.sum_eq_zero
      intro σ _; simp [EFG.indInfoSet_eq, hdesc]
  have hg_local : ∀ (β β' : G.PartialStrategy i) (v : Fin G.nodes.length),
      G.IsOptSubgameDev (some I) β → G.IsOptSubgameDev (some I) β' → v ∈ G.leaves →
      (G.matchesPartial β (G.playerHistory i.1 v.1) ↔
        G.matchesPartial β' (G.playerHistory i.1 v.1)) → g β v = g β' v := by
    intro β β' v hβ hβ' hv hiff
    have hleaf : G.isLeaf v.1 = true := (mem_filter.mp hv).2
    by_cases hdesc : G.descendantOfInfoSet i.1 I.1 v.1 = true
    · dsimp only [g]; congr 1
      refine Finset.sum_congr rfl fun σ _ => ?_
      have hind : G.indNode (G.overrideProfile σ β) v.1 =
          G.indNode (G.overrideProfile σ β') v.1 := by
        apply G.indNode_congr
        constructor <;> intro hm j
        · by_cases hji : j = i
          · subst hji; have hmi := hm j
            simp only [EFG.matchesNodePlayer_iff, EFG.overrideProfile_eq,
              Function.update_self] at hmi ⊢
            rw [G.matchesHistory_override_iff_of_descendant hG hβ (σ j) hleaf hdesc] at hmi
            rw [G.matchesHistory_override_iff_of_descendant hG hβ' (σ j) hleaf hdesc]
            exact ⟨hmi.1, hiff.mp hmi.2⟩
          · simpa [EFG.matchesNodePlayer_iff, EFG.overrideProfile_eq,
            Function.update_of_ne hji] using hm j
        · by_cases hji : j = i
          · subst hji; have hmi := hm j
            simp only [EFG.matchesNodePlayer_iff, EFG.overrideProfile_eq,
              Function.update_self] at hmi ⊢
            rw [G.matchesHistory_override_iff_of_descendant hG hβ' (σ j) hleaf hdesc] at hmi
            rw [G.matchesHistory_override_iff_of_descendant hG hβ (σ j) hleaf hdesc]
            exact ⟨hmi.1, hiff.mpr hmi.2⟩
          · simpa [EFG.matchesNodePlayer_iff, EFG.overrideProfile_eq,
            Function.update_of_ne hji] using hm j
      rw [hind]
    · simp [g, EFG.indInfoSet_eq, hdesc]
  have hfg_eq : ∀ h ∈ G.optHistSet (some I), ∀ (β : G.PartialStrategy i),
      G.IsOptSubgameDev (some I) β → G.matchesPartial β h →
      (∑ v ∈ G.leaves.filter (fun v => G.playerHistory i.1 v.1 = h), f v) =
        ∑ v ∈ G.leaves.filter (fun v => G.playerHistory i.1 v.1 = h), g β v := by
    intro h hh β hβ hβ_h
    obtain ⟨I', a', hle, rfl⟩ := G.optHistSet_some_eq_append hG hh
    have hlast := prop_EFCCE_best_deviation_payoff_last hG hle a' hβ hβ_h μ
    have hL : (∑ v ∈ G.leaves.filter (fun v =>
        G.playerHistory i.1 v.1 = G.infoSetHistory I' ++ [(I'.1, a'.1)]), f v) =
        ∑ σ : G.PureProfile, ∑ v ∈ G.leaves.filter (fun v =>
          G.playerHistory i.1 v.1 = G.infoSetHistory I' ++ [(I'.1, a'.1)]),
          (G.payoff v.1 i.1 : ℝ) * (G.chanceReach v.1 : ℝ) * μ σ *
            G.indHistoryTuple σ (G.efcceDevHistTuple I v.1) := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun v _ => ?_
      simp only [f, Finset.mul_sum]; refine Finset.sum_congr rfl fun σ _ => by ring
    have hR : (∑ v ∈ G.leaves.filter (fun v =>
        G.playerHistory i.1 v.1 = G.infoSetHistory I' ++ [(I'.1, a'.1)]), g β v) =
        ∑ σ : G.PureProfile, ∑ v ∈ G.leaves.filter (fun v =>
          G.playerHistory i.1 v.1 = G.infoSetHistory I' ++ [(I'.1, a'.1)]),
          (G.payoff v.1 i.1 : ℝ) * (G.chanceReach v.1 : ℝ) * μ σ *
            G.indNode (G.overrideProfile σ β) v.1 * G.indInfoSet I v.1 := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun v _ => ?_
      simp only [g, Finset.mul_sum]; refine Finset.sum_congr rfl fun σ _ => by ring
    rw [hL, hR, hlast]
  have hDP := prop_generic_best_deviation hG (some I) f g
    (fun _ _ _ _ hle hβ hv hext hdesc hne =>
      prefix_of_override_sum_ne_zero hG hle hβ hv hext hdesc (fun h0 => by simp [g, h0]) hne)
    hg_local hfg_eq
  have hS_ne : ((univ : Finset (G.PartialStrategy i)).filter
      fun β => G.IsOptSubgameDev (some I) β ∧
        G.matchesPartial β (G.infoSetHistory I)).Nonempty := by
    obtain ⟨u, hu⟩ := G.exists_node_in_infoSet I
    obtain ⟨β, hβ1, hβ2⟩ := G.exists_optSubgameDev_matchesPartial hG (some I) u
    rw [← G.infoSetHistory_eq_of_isDecisionOf hG hu] at hβ2
    exact ⟨β, mem_filter.mpr ⟨mem_univ _, hβ1, hβ2⟩⟩
  have hbest_eq := G.bestDevValI_eq_sup' (some I) g I hS_ne
  constructor
  · intro hdev
    refine ⟨G.bestDevValH (some I) g, G.bestDevValI (some I) g, hDP.1.1, hDP.1.2, ?_⟩
    rw [← hfol_eq, hbest_eq]
    apply Finset.sup'_le
    intro β hβ
    rw [← hdev_eq β]
    exact hdev β (mem_filter.mp hβ).2.1
  · rintro ⟨θ_h, θ_I, hθ_h, hθ_I, hroot⟩ β hβ
    have hdom := (hDP.2 θ_h θ_I hθ_h hθ_I).2 I (G.infoSetLe_refl I)
    have hmem : β ∈ (univ : Finset (G.PartialStrategy i)).filter
        (fun β => G.IsOptSubgameDev (some I) β ∧ G.matchesPartial β (G.infoSetHistory I)) :=
      mem_filter.mpr ⟨mem_univ _, hβ, G.matchesPartial_infoSetHistory_of_isSubgameDev hG hβ⟩
    calc _ = ∑ v ∈ G.leaves.filter (fun v => G.descendantOfInfoSet i.1 I.1 v.1 = true), g β v :=
            hdev_eq β
      _ ≤ G.bestDevValI (some I) g I := by
          rw [hbest_eq]
          exact Finset.le_sup' (f := fun β =>
            ∑ v ∈ G.leaves.filter (fun v => G.descendantOfInfoSet i.1 I.1 v.1 = true), g β v) hmem
      _ ≤ θ_I I := hdom
      _ ≤ _ := by rwa [hfol_eq]

/-- Fixed-plan DP equivalence for NFCCE deviations of player `i`. -/
theorem EFG.nfcce_dp_iff {G : EFG} (hG : G.Valid) (μ : G.PureProfile → ℝ)
    (i : Fin G.numPlayers) :
    (∀ β : G.PureStrategy i, G.expPayoffDev μ i β ≤ G.expPayoff μ i) ↔
    ∃ (θ_h : List (ℕ × ℕ) → ℝ) (θ_I : G.InfoSet i → ℝ),
      (∀ h ∈ G.optHistSet (i := i) none,
        θ_h h =
          (∑ v ∈ G.leaves.filter (fun v => G.playerHistory i.1 v.1 = h),
            (G.payoff v.1 i.1 : ℝ) * (G.chanceReach v.1 : ℝ) *
              (∑ σ : G.PureProfile, μ σ * G.indHistoryTuple σ (G.nfcceDevHistTuple i v.1))) +
          ∑ J ∈ univ.filter (fun J : G.InfoSet i => G.infoSetHistory J = h), θ_I J) ∧
      (∀ (I' : G.InfoSet i) (a' : G.Actions i I'),
        θ_I I' ≥ θ_h (G.infoSetHistory I' ++ [(I'.1, a'.1)])) ∧
      θ_h [] ≤
        ∑ v ∈ G.leaves, (G.chanceReach v.1 : ℝ) * (G.payoff v.1 i.1 : ℝ) *
          (∑ σ : G.PureProfile, μ σ * G.indHistoryTuple σ (G.honestHistTuple v.1)) := by
  classical
  let f : Fin G.nodes.length → ℝ := fun v =>
    (G.payoff v.1 i.1 : ℝ) * (G.chanceReach v.1 : ℝ) *
      (∑ σ : G.PureProfile, μ σ * G.indHistoryTuple σ (G.nfcceDevHistTuple i v.1))
  let g : G.PartialStrategy i → Fin G.nodes.length → ℝ := fun β v =>
    (G.payoff v.1 i.1 : ℝ) * (G.chanceReach v.1 : ℝ) *
      (∑ σ : G.PureProfile, μ σ * G.indNode (G.overrideProfile σ β) v.1)
  have hfol_eq : G.expPayoff μ i =
      ∑ v ∈ G.leaves, (G.chanceReach v.1 : ℝ) * (G.payoff v.1 i.1 : ℝ) *
        (∑ σ : G.PureProfile, μ σ * G.indHistoryTuple σ (G.honestHistTuple v.1)) := by
    simp only [EFG.expPayoff_eq]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun σ _ => ?_
    rw [G.indHistoryTuple_honestHistTuple]; ring
  have hdev_eq : ∀ β : G.PureStrategy i,
      G.expPayoffDev μ i β =
        ∑ v ∈ G.leaves.filter (fun v => ([] : List (ℕ × ℕ)) <+: G.playerHistory i.1 v.1),
          g (G.pureToPartial β) v := by
    intro β
    have hfilt : G.leaves.filter (fun v => ([] : List (ℕ × ℕ)) <+: G.playerHistory i.1 v.1) =
        G.leaves := by
      ext v; simp
    rw [hfilt]
    simp only [EFG.expPayoffDev_eq]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun v _ => ?_
    simp only [g, Finset.mul_sum, G.overrideProfile_pureToPartial]
    refine Finset.sum_congr rfl fun σ _ => by ring
  have hg_local : ∀ (β β' : G.PartialStrategy i) (v : Fin G.nodes.length),
      G.IsOptSubgameDev none β → G.IsOptSubgameDev none β' → v ∈ G.leaves →
      (G.matchesPartial β (G.playerHistory i.1 v.1) ↔
        G.matchesPartial β' (G.playerHistory i.1 v.1)) → g β v = g β' v := by
    intro β β' v hβ hβ' _ hiff
    obtain ⟨b1, rfl⟩ := G.exists_pure_of_isOptSubgameDev_none hβ
    obtain ⟨b2, rfl⟩ := G.exists_pure_of_isOptSubgameDev_none hβ'
    dsimp only [g]; congr 1
    refine Finset.sum_congr rfl fun σ _ => ?_
    have hind : G.indNode (G.overrideProfile σ (G.pureToPartial b1)) v.1 =
        G.indNode (G.overrideProfile σ (G.pureToPartial b2)) v.1 := by
      apply G.indNode_congr
      simp only [G.overrideProfile_pureToPartial]
      have hm1 : G.matchesHistory b1 (G.playerHistory i.1 v.1) ↔
          G.matchesPartial (G.pureToPartial b1) (G.playerHistory i.1 v.1) := by
        simp [EFG.matchesHistory_iff, EFG.matchesPartial_iff, EFG.pureToPartial]
      have hm2 : G.matchesHistory b2 (G.playerHistory i.1 v.1) ↔
          G.matchesPartial (G.pureToPartial b2) (G.playerHistory i.1 v.1) := by
        simp [EFG.matchesHistory_iff, EFG.matchesPartial_iff, EFG.pureToPartial]
      constructor <;> intro hm j
      · by_cases hji : j = i
        · subst hji; have hmi := hm j
          simp only [EFG.matchesNodePlayer_iff, EFG.updateProfile_eq,
            Function.update_self] at hmi ⊢
          exact hm2.mpr (hiff.mp (hm1.mp hmi))
        · simpa [EFG.matchesNodePlayer_iff, EFG.updateProfile_eq,
            Function.update_of_ne hji] using hm j
      · by_cases hji : j = i
        · subst hji; have hmi := hm j
          simp only [EFG.matchesNodePlayer_iff, EFG.updateProfile_eq,
            Function.update_self] at hmi ⊢
          exact hm1.mpr (hiff.mpr (hm2.mp hmi))
        · simpa [EFG.matchesNodePlayer_iff, EFG.updateProfile_eq,
            Function.update_of_ne hji] using hm j
    rw [hind]
  have hfg_eq : ∀ h ∈ G.optHistSet (i := i) none, ∀ (β : G.PartialStrategy i),
      G.IsOptSubgameDev none β → G.matchesPartial β h →
      (∑ v ∈ G.leaves.filter (fun v => G.playerHistory i.1 v.1 = h), f v) =
        ∑ v ∈ G.leaves.filter (fun v => G.playerHistory i.1 v.1 = h), g β v := by
    intro h _ β hβ hβ_h
    obtain ⟨b, rfl⟩ := G.exists_pure_of_isOptSubgameDev_none hβ
    have hb_h : G.matchesHistory b h := fun p hp hJ => hβ_h p hp hJ (b ⟨p.1, hJ⟩) rfl
    have hlast := prop_NFCCE_best_deviation_payoff_last h hb_h μ
    have hL : (∑ v ∈ G.leaves.filter (fun v => G.playerHistory i.1 v.1 = h), f v) =
        ∑ σ : G.PureProfile, ∑ v ∈ G.leaves.filter (fun v => G.playerHistory i.1 v.1 = h),
          (G.payoff v.1 i.1 : ℝ) * (G.chanceReach v.1 : ℝ) * μ σ *
            G.indHistoryTuple σ (G.nfcceDevHistTuple i v.1) := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun v _ => ?_
      simp only [f, Finset.mul_sum]; refine Finset.sum_congr rfl fun σ _ => by ring
    have hR : (∑ v ∈ G.leaves.filter (fun v => G.playerHistory i.1 v.1 = h),
        g (G.pureToPartial b) v) =
        ∑ σ : G.PureProfile, ∑ v ∈ G.leaves.filter (fun v => G.playerHistory i.1 v.1 = h),
          (G.payoff v.1 i.1 : ℝ) * (G.chanceReach v.1 : ℝ) * μ σ *
            G.indNode (G.updateProfile σ b) v.1 := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun v _ => ?_
      simp only [g, Finset.mul_sum, G.overrideProfile_pureToPartial]
      refine Finset.sum_congr rfl fun σ _ => by ring
    rw [hL, hR, hlast]
  have hDP := prop_generic_best_deviation hG (i := i) none f g
    (fun _ _ _ _ hle hβ hv hext hdesc hne =>
      prefix_of_override_sum_ne_zero hG hle hβ hv hext hdesc (fun h0 => by simp [g, h0]) hne)
    hg_local hfg_eq
  have hnil : ([] : List (ℕ × ℕ)) ∈ G.optHistSet (i := i) none := G.nil_mem_optHistSet_none hG i
  have hS_ne : ((univ : Finset (G.PartialStrategy i)).filter
      fun β => G.IsOptSubgameDev none β ∧ G.matchesPartial β []).Nonempty := by
    let b0 : G.PureStrategy i := fun J => ⟨0, G.arity_pos_of_infoSet hG J⟩
    exact ⟨G.pureToPartial b0,
      mem_filter.mpr ⟨mem_univ _, G.isOptSubgameDev_none_pureToPartial b0, fun _ hp => by cases hp⟩⟩
  have hbest_eq := G.bestDevValH_eq_sup' (i := i) none g [] hS_ne
  constructor
  · intro hdev
    refine ⟨G.bestDevValH none g, G.bestDevValI none g, hDP.1.1,
      fun I' a' => hDP.1.2 I' trivial a', ?_⟩
    rw [← hfol_eq, hbest_eq]
    apply Finset.sup'_le
    intro β hβ
    obtain ⟨b, rfl⟩ := G.exists_pure_of_isOptSubgameDev_none (mem_filter.mp hβ).2.1
    rw [← hdev_eq b]
    exact hdev b
  · rintro ⟨θ_h, θ_I, hθ_h, hθ_I, hroot⟩ b
    have hdom := (hDP.2 θ_h θ_I hθ_h (fun I' _ a' => hθ_I I' a')).1 [] hnil
    have hmem : G.pureToPartial b ∈ (univ : Finset (G.PartialStrategy i)).filter
        (fun β => G.IsOptSubgameDev none β ∧ G.matchesPartial β []) :=
      mem_filter.mpr ⟨mem_univ _, G.isOptSubgameDev_none_pureToPartial b, fun _ hp => by cases hp⟩
    calc G.expPayoffDev μ i b
        = ∑ v ∈ G.leaves.filter (fun v => ([] : List (ℕ × ℕ)) <+: G.playerHistory i.1 v.1),
            g (G.pureToPartial b) v := hdev_eq b
      _ ≤ G.bestDevValH none g [] := by
          rw [hbest_eq]
          exact Finset.le_sup' (f := fun β =>
            ∑ v ∈ G.leaves.filter (fun v => ([] : List (ℕ × ℕ)) <+: G.playerHistory i.1 v.1),
              g β v) hmem
      _ ≤ θ_h [] := hdom
      _ ≤ G.expPayoff μ i := by rwa [hfol_eq]

/-- Characterization of `EFGInstance.pureObjValue`. -/
theorem EFGInstance.pureObjValue_eq (inst : EFGInstance) (σ : inst.game.PureProfile) :
    inst.pureObjValue σ =
      ∑ i : Fin inst.game.numPlayers,
        (inst.objWeights.getD i.1 0 : ℝ) *
          ∑ v ∈ inst.game.leaves,
            (inst.game.chanceReach v.1 : ℝ) * (inst.game.payoff v.1 i.1 : ℝ) *
              inst.game.indNode σ v.1 := rfl

end Papers.arxiv_2507_11509
