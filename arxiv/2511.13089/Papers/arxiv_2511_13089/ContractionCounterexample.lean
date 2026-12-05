module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gerry Toft, "A new minor-closed class of
   transversal matroids", arXiv:2511.13089 (v1), https://arxiv.org/abs/2511.13089. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (Section 5 of CC BY
   4.0; see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2511_13089.ContractionTheorem

import Mathlib.Tactic.FinCases

/-!
# Repaired Necessity Criteria and Counterexample for Transversal Contraction

Formalization of the sharp repaired bridge-count and bridgeless-cycle necessity criteria for
transversal matroid contraction (replacing Lemma 3.5 of Gerry Toft, *A new minor-closed class of
transversal matroids*, `arXiv:2511.13089v1`), together with a concrete 10-element disproof
of the unrestricted tree-necessity claims (Lemma 3.5 and Theorem 1.1 `→`) under standard Lean
axioms.
-/

public section

namespace Papers.arxiv_2511_13089

open Set Function
open scoped Matroid BigOperators

private lemma deleteEdges_induce_eq_of_not_both {V : Type*} {G : SimpleGraph V} {u v : V}
    {S : Set V} (h : ¬ (u ∈ S ∧ v ∈ S)) : (G.deleteEdges {s(u, v)}).induce S = G.induce S := by
  ext ⟨a, ha⟩ ⟨b, hb⟩
  simp only [SimpleGraph.induce_adj, SimpleGraph.deleteEdges_adj, mem_singleton_iff,
    and_iff_left_iff_imp]
  intro _ heq; rcases Sym2.eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  exacts [h ⟨ha, hb⟩, h ⟨hb, ha⟩]

private lemma deleteEdges_induce_eq_deleteEdges {V : Type*} {G : SimpleGraph V} {u v : V}
    {S : Set V} (hu : u ∈ S) (hv : v ∈ S) :
    (G.deleteEdges {s(u, v)}).induce S = (G.induce S).deleteEdges {s(⟨u, hu⟩, ⟨v, hv⟩)} := by
  ext ⟨a, ha⟩ ⟨b, hb⟩
  simp only [SimpleGraph.induce_adj, SimpleGraph.deleteEdges_adj, mem_singleton_iff]
  rw [show s(a, b) = s(u, v) ↔ s((⟨a, ha⟩ : S), (⟨b, hb⟩ : S)) = s(⟨u, hu⟩, ⟨v, hv⟩) by
    simp [Subtype.ext_iff]]


private lemma ncard_subtype_presentedSubsetsAt {ι α : Type*} {e : α} {A : ι → Set α} {X : Set α} :
    ({u : {i : ι // e ∈ A i} | u.1 ∈ presentedSubsetsAt e A X}).ncard =
      (presentedSubsetsAt e A X).ncard := by
  rw [← ncard_image_of_injective _ Subtype.val_injective]; congr 1; ext i
  exact ⟨fun ⟨_, hm, hj⟩ ↦ hj ▸ hm, fun hm ↦ ⟨⟨i, hm.2⟩, hm, rfl⟩⟩


private lemma isPartialTransversal_range {ι α : Type*} {n : ℕ} {A : ι → Set α}
    (v : Fin n → α) (idx : Fin n → ι) (hi : Injective idx) (hm : ∀ t, v t ∈ A (idx t)) :
    Matroid.IsPartialTransversal A (range v) := by
  classical
  exact ⟨fun x ↦ idx (Classical.choose x.2), fun a b hab ↦ Subtype.ext <| by
    rw [← Classical.choose_spec a.2, ← Classical.choose_spec b.2, hi hab],
    fun x ↦ (Classical.choose_spec x.2) ▸ hm _⟩

private lemma exists_adj_of_reachable_ne {V : Type*} {G : SimpleGraph V} {u v : V}
    (h : G.Reachable u v) (hne : u ≠ v) : ∃ z, G.Adj u z := by
  obtain ⟨w⟩ := h; cases w with
  | nil => exact (hne rfl).elim
  | cons hadj _ => exact ⟨_, hadj⟩


private lemma fig1Ground₁_eq : fig1Ground₁ = {0, 1, 2, 3, 4, 5, 6} := rfl
private lemma fig1Family₁_eq : fig1Family₁ = ![{0, 1, 2}, {0, 3, 4}, {0, 5, 6}] := rfl
private lemma fig1Matroid₁_eq :
    fig1Matroid₁ = Matroid.transversalMatroid fig1Ground₁ fig1Family₁ := rfl
private lemma fig1Equiv₁_apply (i : Fin 3) : (fig1Equiv₁ i).1 = i := rfl

/-! ### 1. Sharp Repaired Necessity Criteria (Replacing Lemma 3.5) -/

section CycleNecessary

private lemma ne_of_not_isBridge_induce {ι α : Type*} {M : Matroid α} {A : ι → Set α} {e : α}
    {G : SimpleGraph {i : ι // e ∈ A i}} (hG : IsPresentingMap M✶ e A G (Equiv.refl _))
    (hmin : IsMinimalPresentingGraph M✶ e A G) {F : Set α}
    {u v : {w : {i : ι // e ∈ A i} | w.1 ∈ presentedSubsetsAt e A (insert e F)}}
    (hadj : G.Adj u.1 v.1) (hnb : ¬ (G.induce {w : {i : ι // e ∈ A i} |
      w.1 ∈ presentedSubsetsAt e A (insert e F)}).IsBridge s(u, v)) :
    deleteElemClosurePair M e A s(u.1, v.1) ≠ F := by
  intro hcl
  let UF : Set {i : ι // e ∈ A i} := {w | w.1 ∈ presentedSubsetsAt e A (insert e F)}
  have hreach_HF : ((G.induce UF).deleteEdges {s(u, v)}).Reachable u v := by
    by_contra hnr; exact hnb (SimpleGraph.isBridge_iff.mpr hnr)
  refine hmin.2 s(u.1, v.1) hadj ⟨Equiv.refl _, fun i₀ j₀ hne ↦ ?_⟩
  let X : Set α := (M✶)✶.closure (A i₀.1 ∪ A j₀.1)
  let S : Set {i : ι // e ∈ A i} := {w | A w.1 ⊆ X}
  have hS_conn : (G.induce S).Connected := hG hne
  change ((G.deleteEdges {s(u.1, v.1)}).induce S).Connected
  by_cases huvS : u.1 ∈ S ∧ v.1 ∈ S
  · have hFX : F ⊆ X := by
      rw [← hcl, deleteElemClosurePair_mk, Matroid.delete_closure_eq]
      have hX_flat : M.IsFlat X := by dsimp [X]; rw [Matroid.dual_dual]; exact M.isFlat_closure _
      exact sdiff_subset.trans ((M.closure_subset_closure
        (sdiff_subset.trans (sdiff_subset.trans (union_subset huvS.1 huvS.2)))).trans_eq
        hX_flat.closure)
    have hUF_S : UF ⊆ S := fun w hw ↦ hw.1.trans (insert_subset (huvS.1 u.1.2) hFX)
    let uS : S := ⟨u.1, huvS.1⟩; let vS : S := ⟨v.1, huvS.2⟩
    let hhom : (G.induce UF).deleteEdges {s(u, v)} →g (G.induce S).deleteEdges {s(uS, vS)} :=
      ⟨fun w ↦ ⟨w.1, hUF_S w.2⟩, fun hab ↦ by
        obtain ⟨h1, h2⟩ := SimpleGraph.deleteEdges_adj.mp hab
        exact SimpleGraph.deleteEdges_adj.mpr ⟨h1, fun heq ↦ h2 <| by
          simpa only [mem_singleton_iff, Sym2.eq_iff, Subtype.ext_iff, uS, vS] using heq⟩⟩
    rw [deleteEdges_induce_eq_deleteEdges huvS.1 huvS.2]; have : Nonempty S := hS_conn.nonempty
    exact hS_conn.preconnected.connected_deleteEdges_of_not_isBridge fun hb ↦
      (SimpleGraph.isBridge_iff.mp hb) (hreach_HF.map hhom)
  · rwa [deleteEdges_induce_eq_of_not_both huvS]

variable {ι α : Type*} [Fintype ι] {M : Matroid α} [M.Finite] {A : ι → Set α}

/-- Sharp cycle-bridge necessity criterion: if `F` is a minimal cyclic flat of `M ＼ {e}` whose
induced graph `H_F` has a cycle and `|bridges(H_F)| + |V(H_F)| ≤ |E(H_F)|`, then `M ＼ {e}` is
not co-transversal. -/
theorem not_isCotransversalMatroid_deleteElem_of_cycle_bridge_lt
    (hA : IsMaximalPresentation M✶ A) (hr : Fintype.card ι = M✶.rank) {e : α} (he : e ∈ M.E)
    {G : SimpleGraph {i : ι // e ∈ A i}} (hG : IsPresentingMap M✶ e A G (Equiv.refl _))
    (hmin : IsMinimalPresentingGraph M✶ e A G) {F : Set α} (hF : (M ＼ {e}).IsCyclicFlat F)
    (hnot_acyc : ¬ (G.induce {u : {i : ι // e ∈ A i} |
      u.1 ∈ presentedSubsetsAt e A (insert e F)}).IsAcyclic)
    (hmin_F : ∀ F', (M ＼ {e}).IsCyclicFlat F' → F' ⊂ F →
      (G.induce {u : {i : ι // e ∈ A i} |
        u.1 ∈ presentedSubsetsAt e A (insert e F')}).IsAcyclic)
    (hbr : {a ∈ (G.induce {u : {i : ι // e ∈ A i} |
        u.1 ∈ presentedSubsetsAt e A (insert e F)}).edgeSet |
        (G.induce {u : {i : ι // e ∈ A i} |
          u.1 ∈ presentedSubsetsAt e A (insert e F)}).IsBridge a}.ncard +
      (presentedSubsetsAt e A (insert e F)).ncard ≤
      (G.induce {u : {i : ι // e ∈ A i} |
        u.1 ∈ presentedSubsetsAt e A (insert e F)}).edgeSet.ncard) :
    ¬ IsCotransversalMatroid (M ＼ {e}) := by
  classical
  intro hcot
  have hA_cf (i) : M.IsCyclicFlat (A i) := Matroid.dual_dual M ▸ hA.isCyclicFlat_dual i
  have hFE : F ⊆ M.E \ {e} := by simpa [Matroid.delete_ground] using hF.subset_ground
  have heF : e ∉ F := fun h ↦ (hFE h).2 rfl
  let UF : Set {i : ι // e ∈ A i} := {u | u.1 ∈ presentedSubsetsAt e A (insert e F)}
  let HF := G.induce UF
  let edgeSetF : Set (Sym2 {i : ι // e ∈ A i}) := Sym2.map Subtype.val '' HF.edgeSet
  have hgt1 : 1 < (presentedSubsetsAt e A (insert e F)).ncard := by
    by_contra hle; push Not at hle
    have : Subsingleton UF := Finite.card_le_one_iff_subsingleton.mp
      (by rwa [Nat.card_coe_set_eq, ncard_subtype_presentedSubsetsAt])
    exact hnot_acyc SimpleGraph.IsAcyclic.of_subsingleton
  have hI0 : {i ∈ presentedSubsets A F | A i = F} = ∅ := eq_empty_of_forall_notMem fun i ⟨_, hi⟩ ↦
    by
      obtain ⟨j, hj⟩ := (ncard_pos (toFinite _)).mp (Nat.zero_lt_of_lt hgt1)
      have he_cl := mem_closure_of_nonempty_presentedSubsetsAt hA.isPresentation hr he
        (hi ▸ hFE) ⟨j, hi ▸ hj.1, hj.2⟩
      exact heF (hi ▸ ((hA_cf i).isFlat.closure ▸ he_cl))
  let hS := finite_setOf_isCyclicFlat_ssubset (M ＼ {e}) F
  have hsum_eq : ∑ W ∈ hS.toFinset, masonAlpha (M ＼ {e}) W =
      (∑ W ∈ hS.toFinset, ({i ∈ presentedSubsets A F | A i = W}.ncard : ℤ)) +
      (∑ W ∈ hS.toFinset, ({b ∈ edgeSetF | deleteElemClosurePair M e A b = W}.ncard : ℤ)) := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun W hW ↦ by
      obtain ⟨hWcf, hWss⟩ := hS.mem_toFinset.mp hW
      exact masonAlpha_deleteElem_eq_fiber_sum hA hr he hG hF.subset_ground hWcf hWss.subset
        (hmin_F W hWcf hWss)
  have hpartI : ((presentedSubsets A F).ncard : ℤ) =
      ∑ W ∈ hS.toFinset, ({i ∈ presentedSubsets A F | A i = W}.ncard : ℤ) := by
    have hP := toFinite (presentedSubsets A F)
    suffices (presentedSubsets A F).ncard =
        ∑ W ∈ hS.toFinset, {i ∈ presentedSubsets A F | A i = W}.ncard by exact_mod_cast this
    rw [ncard_eq_toFinset_card _ hP, Finset.card_eq_sum_card_fiberwise (f := A) (t := hS.toFinset)]
    · exact Finset.sum_congr rfl fun W _ ↦ by rw [← ncard_coe_finset]; congr 1; ext i; simp
    · intro i hi; have hiF : A i ⊆ F := mem_presentedSubsets_iff.mp (hP.mem_toFinset.mp hi)
      exact hS.mem_toFinset.mpr ⟨isCyclicFlat_deleteElem_of_isCyclicFlat (hA_cf i)
        fun h ↦ heF (hiF h), ssubset_iff_subset_ne.mpr ⟨hiF, fun hEq ↦
          (Set.ext_iff.mp hI0 i).mp ⟨hP.mem_toFinset.mp hi, hEq⟩⟩⟩
  let nbEdges : Set (Sym2 UF) := {a ∈ HF.edgeSet | ¬ HF.IsBridge a}
  let brEdges : Set (Sym2 UF) := {a ∈ HF.edgeSet | HF.IsBridge a}
  have hsplit_E : nbEdges.ncard + brEdges.ncard = HF.edgeSet.ncard := by
    have hu : nbEdges ∪ brEdges = HF.edgeSet := by ext a; simp [nbEdges, brEdges]; tauto
    rw [← hu, ncard_union_eq (disjoint_left.mpr fun _ (h1 : _ ∈ nbEdges) (h2 : _ ∈ brEdges) ↦
      h1.2 h2.2) (toFinite _) (toFinite _)]
  have hnb_sub : Sym2.map Subtype.val '' nbEdges ⊆
      {b ∈ edgeSetF | deleteElemClosurePair M e A b ∈ hS.toFinset} := by
    rintro _ ⟨a, ⟨ha, hnb⟩, rfl⟩
    refine ⟨⟨a, ha, rfl⟩, hS.mem_toFinset.mpr ?_⟩
    exact Sym2.ind (fun u v ha hnb ↦ by
      rw [Sym2.map_mk, deleteElemClosurePair_mk]
      have hUV : (A u.1.1 ∪ A v.1.1) \ {e} ⊆ F := fun _ ⟨hx, hxe⟩ ↦
        (hx.elim (u.2.1 ·) (v.2.1 ·)).elim (fun h ↦ (hxe h).elim) id
      exact ⟨isCyclicFlat_deleteElem_closure_union hA.isPresentation hr he
        (fun h ↦ ha.ne (Subtype.ext h)) u.1.2 v.1.2, ssubset_iff_subset_ne.mpr
        ⟨((M ＼ {e}).closure_subset_closure hUV).trans_eq hF.isFlat.closure,
          ne_of_not_isBridge_induce hG hmin ha hnb⟩⟩) a ha hnb
  have hsumE_ge : (nbEdges.ncard : ℤ) ≤
      ∑ W ∈ hS.toFinset, ({b ∈ edgeSetF | deleteElemClosurePair M e A b = W}.ncard : ℤ) := by
    have hP := toFinite {b ∈ edgeSetF | deleteElemClosurePair M e A b ∈ hS.toFinset}
    have hcard_le : nbEdges.ncard ≤
        {b ∈ edgeSetF | deleteElemClosurePair M e A b ∈ hS.toFinset}.ncard := by
      rw [← ncard_image_of_injective nbEdges (Sym2.map.injective Subtype.val_injective)]
      exact ncard_le_ncard hnb_sub hP
    have heq : {b ∈ edgeSetF | deleteElemClosurePair M e A b ∈ hS.toFinset}.ncard =
        ∑ W ∈ hS.toFinset, {b ∈ edgeSetF | deleteElemClosurePair M e A b = W}.ncard := by
      rw [ncard_eq_toFinset_card _ hP, Finset.card_eq_sum_card_fiberwise
        (f := deleteElemClosurePair M e A) (t := hS.toFinset) fun b hb ↦ (hP.mem_toFinset.mp hb).2]
      exact Finset.sum_congr rfl fun W hW ↦ by
        rw [← ncard_coe_finset]; congr 1; ext b
        simp only [Finset.mem_coe, Finset.mem_filter, hP.mem_toFinset, mem_ofPred_eq]
        exact ⟨fun ⟨⟨hb, _⟩, h⟩ ↦ ⟨hb, h⟩, fun ⟨hb, h⟩ ↦ ⟨⟨hb, h ▸ hW⟩, h⟩⟩
    rw [heq] at hcard_le; exact_mod_cast hcard_le
  have hrk := deleteElem_rk_add_presentedSubsets_eq_of_isCyclicFlat hA.isPresentation hr he hF
  have halpha := masonAlpha_eq_sum_toFinset hF.subset_ground hS
  have hnonneg := (isCotransversalMatroid_iff_forall_masonAlpha_nonneg.mp hcot) F hF.subset_ground
  change brEdges.ncard + (presentedSubsetsAt e A (insert e F)).ncard ≤ HF.edgeSet.ncard at hbr
  omega

/-- Bridgeless-cycle criterion (co-transversal form): if a minimal cycle-containing cyclic flat `F`
of `M ＼ {e}` induces a bridgeless subgraph `H_F`, then `M ＼ {e}` is not co-transversal. -/
theorem not_isCotransversalMatroid_deleteElem_of_bridgeless_cycle
    (hA : IsMaximalPresentation M✶ A) (hr : Fintype.card ι = M✶.rank) {e : α} (he : e ∈ M.E)
    {G : SimpleGraph {i : ι // e ∈ A i}} (hG : IsPresentingMap M✶ e A G (Equiv.refl _))
    (hmin : IsMinimalPresentingGraph M✶ e A G) {F : Set α} (hF : (M ＼ {e}).IsCyclicFlat F)
    (hnot_acyc : ¬ (G.induce {u : {i : ι // e ∈ A i} |
      u.1 ∈ presentedSubsetsAt e A (insert e F)}).IsAcyclic)
    (hmin_F : ∀ F', (M ＼ {e}).IsCyclicFlat F' → F' ⊂ F →
      (G.induce {u : {i : ι // e ∈ A i} |
        u.1 ∈ presentedSubsetsAt e A (insert e F')}).IsAcyclic)
    (hbr : ∀ a ∈ (G.induce {u : {i : ι // e ∈ A i} |
        u.1 ∈ presentedSubsetsAt e A (insert e F)}).edgeSet,
      ((G.induce {u : {i : ι // e ∈ A i} |
        u.1 ∈ presentedSubsetsAt e A (insert e F)}).deleteEdges {a}).Connected) :
    ¬ IsCotransversalMatroid (M ＼ {e}) := by
  let UF : Set {i : ι // e ∈ A i} := {u | u.1 ∈ presentedSubsetsAt e A (insert e F)}
  let HF := G.induce UF
  have hgt1 : 1 < (presentedSubsetsAt e A (insert e F)).ncard := by
    by_contra hle; push Not at hle
    have : Subsingleton UF := Finite.card_le_one_iff_subsingleton.mp
      (by rwa [Nat.card_coe_set_eq, ncard_subtype_presentedSubsetsAt])
    exact hnot_acyc SimpleGraph.IsAcyclic.of_subsingleton
  have hconn : HF.Connected := hG.connected_induce_of_isCyclicFlat hA.isPresentation
    (insert_isCyclicFlat_of_deleteElem_isCyclicFlat hA.isPresentation hr he hF
      ((ncard_pos (toFinite _)).mp (Nat.zero_lt_of_lt hgt1))) (mem_insert e F)
  have hbr0 : {a ∈ HF.edgeSet | HF.IsBridge a} = ∅ := eq_empty_of_forall_notMem fun a ⟨ha, hba⟩ ↦
    Sym2.ind (fun u v ha hba ↦ (SimpleGraph.isBridge_iff.mp hba) ((hbr s(u,
      v) ha).preconnected u v))
      a ha hba
  have hcard_le : (presentedSubsetsAt e A (insert e F)).ncard ≤ HF.edgeSet.ncard := by
    have h1 := hconn.card_vert_le_card_edgeSet_add_one
    have hne : Nat.card HF.edgeSet + 1 ≠ Nat.card UF := fun heq ↦
      hnot_acyc ((SimpleGraph.isTree_iff_connected_and_card.mpr ⟨hconn, heq⟩).isAcyclic)
    rw [Nat.card_coe_set_eq, Nat.card_coe_set_eq, ncard_subtype_presentedSubsetsAt] at h1 hne; omega
  refine not_isCotransversalMatroid_deleteElem_of_cycle_bridge_lt hA hr he hG hmin hF hnot_acyc
    hmin_F ?_
  rw [hbr0, ncard_empty, zero_add]; exact hcard_le

/-- Bridgeless-cycle criterion (transversal form): dual of
`not_isCotransversalMatroid_deleteElem_of_bridgeless_cycle`. -/
theorem not_isTransversalMatroid_contractElem_of_bridgeless_cycle
    (hA : IsMaximalPresentation M A) (hr : Fintype.card ι = M.rank) {e : α} (he : e ∈ M.E)
    {G : SimpleGraph {i : ι // e ∈ A i}} (hG : IsPresentingMap M e A G (Equiv.refl _))
    (hmin : IsMinimalPresentingGraph M e A G) {F : Set α} (hF : (M✶ ＼ {e}).IsCyclicFlat F)
    (hnot_acyc : ¬ (G.induce {u : {i : ι // e ∈ A i} |
      u.1 ∈ presentedSubsetsAt e A (insert e F)}).IsAcyclic)
    (hmin_F : ∀ F', (M✶ ＼ {e}).IsCyclicFlat F' → F' ⊂ F →
      (G.induce {u : {i : ι // e ∈ A i} |
        u.1 ∈ presentedSubsetsAt e A (insert e F')}).IsAcyclic)
    (hbr : ∀ a ∈ (G.induce {u : {i : ι // e ∈ A i} |
        u.1 ∈ presentedSubsetsAt e A (insert e F)}).edgeSet,
      ((G.induce {u : {i : ι // e ∈ A i} |
        u.1 ∈ presentedSubsetsAt e A (insert e F)}).deleteEdges {a}).Connected) :
    ¬ IsTransversalMatroid (M ／ {e}) := fun htr ↦
  not_isCotransversalMatroid_deleteElem_of_bridgeless_cycle (M := M✶) (by rwa [Matroid.dual_dual])
    (by rwa [Matroid.dual_dual]) (by simpa using he) (by rwa [Matroid.dual_dual])
    (by rwa [Matroid.dual_dual]) hF hnot_acyc hmin_F hbr
    (by rw [isCotransversalMatroid_def, Matroid.dual_delete_dual]; exact htr)

/-- Non-vacuity application of the bridgeless-cycle criterion: contracting `0` from `fig1Matroid₁`
yields a non-transversal matroid because its minimal presenting graph is `K_3`. -/
theorem fig1a_contract_not_isTransversalMatroid :
    ¬ IsTransversalMatroid (fig1Matroid₁ ／ {0}) := by
  have hAE : ∀ i : Fin 3, fig1Family₁ i ⊆ fig1Matroid₁.E := fun i ↦ by
    fin_cases i <;> intro x hx <;> simp [fig1Matroid₁_eq, fig1Family₁_eq,
      fig1Ground₁_eq] at hx ⊢ <;> omega
  have hpres : IsPresentation fig1Matroid₁ fig1Family₁ := ⟨hAE, rfl⟩
  have hfin : fig1Matroid₁.Finite := ⟨by simp [fig1Matroid₁_eq, fig1Ground₁_eq]⟩
  have hr : Fintype.card (Fin 3) = fig1Matroid₁.rank := by
    symm; rw [← hpres.hasTransversal_iff_rank_eq_card]
    exact ⟨![1, 3, 5], by decide, fun i ↦ by fin_cases i <;> simp [fig1Family₁_eq]⟩
  have hcirc (k : Fin 3) : fig1Matroid₁.IsCircuit {2 * k.1 + 1, 2 * k.1 + 2} := by
    have hm (a : Fin 3) :
        (2 * k.1 + 1 ∈ fig1Family₁ a ↔ a = k) ∧ (2 * k.1 + 2 ∈ fig1Family₁ a ↔ a = k) := by
      fin_cases k <;> fin_cases a <;> simp [fig1Family₁_eq]
    refine Matroid.isCircuit_iff_dep_forall_sdiff_singleton_indep.mpr ⟨⟨fun hind ↦ ?_,
      pair_subset (hAE k ((hm k).1.mpr rfl)) (hAE k ((hm k).2.mpr rfl))⟩, fun z hz ↦ ?_⟩
    · obtain ⟨_, g, hg, hgx⟩ := Matroid.transversalMatroid_indep_iff.mp hind
      have := Subtype.mk.inj (hg (((hm _).1.mp (hgx ⟨2 * k.1 + 1, by simp⟩)).trans
        ((hm _).2.mp (hgx ⟨2 * k.1 + 2, by simp⟩)).symm)); omega
    · rcases hz with rfl | rfl
      · rw [pair_sdiff_left (by omega : 2 * k.1 + 1 ≠ 2 * k.1 + 2)]
        exact Matroid.transversalMatroid_indep_iff.mpr ⟨singleton_subset_iff.mpr
          (hAE k ((hm k).2.mpr rfl)), Matroid.isPartialTransversal_singleton_iff.mpr
          ⟨k, (hm k).2.mpr rfl⟩⟩
      · rw [pair_sdiff_right (by omega : 2 * k.1 + 1 ≠ 2 * k.1 + 2)]
        exact Matroid.transversalMatroid_indep_iff.mpr ⟨singleton_subset_iff.mpr
          (hAE k ((hm k).1.mpr rfl)), Matroid.isPartialTransversal_singleton_iff.mpr
          ⟨k, (hm k).1.mpr rfl⟩⟩
  have hmax : IsMaximalPresentation fig1Matroid₁ fig1Family₁ :=
    (funext fun k ↦ ((Matroid.isFlat_iff_compl_isCyclic_dual (M := fig1Matroid₁✶)).mpr ⟨hAE k, by
      have hEq : fig1Ground₁ \ fig1Family₁ k =
          {2 * ((k + 1 : Fin 3).1) + 1, 2 * ((k + 1 : Fin 3).1) + 2} ∪
          {2 * ((k + 2 : Fin 3).1) + 1, 2 * ((k + 2 : Fin 3).1) + 2} := by
        fin_cases k <;> ext x <;> simp [fig1Ground₁_eq, fig1Family₁_eq] <;> omega
      simpa [Matroid.dual_dual, fig1Matroid₁_eq, hEq] using
        (hcirc (k + 1)).isCyclic.union (hcirc (k + 2)).isCyclic⟩).closure) ▸
      isMaximalPresentation_dual_closure hpres hr
  let G₀ : SimpleGraph {i : Fin 3 // 0 ∈ fig1Family₁ i} := ⊤
  let F : Set ℕ := fig1Ground₁ \ {0}
  have hcover : ∀ x ∈ F, ∃ i : Fin 3, x ∈ fig1Family₁ i := fun x hx ↦ by
    have : x = 1 ∨ x = 2 ∨ x = 3 ∨ x = 4 ∨ x = 5 ∨ x = 6 := by simp [F, fig1Ground₁_eq] at hx; omega
    rcases this with rfl | rfl | rfl | rfl | rfl | rfl
    exacts [⟨0, by simp [fig1Family₁_eq]⟩, ⟨0, by simp [fig1Family₁_eq]⟩, ⟨1,
      by simp [fig1Family₁_eq]⟩,
      ⟨1, by simp [fig1Family₁_eq]⟩, ⟨2, by simp [fig1Family₁_eq]⟩, ⟨2, by simp [fig1Family₁_eq]⟩]
  have hF_cf : (fig1Matroid₁✶ ＼ {0}).IsCyclicFlat F := by
    have hcf (i j : Fin 3) (hij : i ≠ j) := isCyclicFlat_deleteElem_closure_union
      (M := fig1Matroid₁✶) (by rwa [Matroid.dual_dual]) (by rwa [Matroid.dual_dual]) (e := 0)
      (by simp [fig1Matroid₁_eq, fig1Ground₁_eq]) hij (by fin_cases i <;> simp [fig1Family₁_eq])
      (by fin_cases j <;> simp [fig1Family₁_eq])
    have hs (i j : Fin 3) : (fig1Family₁ i ∪ fig1Family₁ j) \ {0} ⊆
        (fig1Matroid₁✶ ＼ {0}).closure ((fig1Family₁ i ∪ fig1Family₁ j) \ {0}) :=
      (fig1Matroid₁✶ ＼ {0}).subset_closure _ (by
        rw [Matroid.delete_ground]; exact sdiff_subset_sdiff_left (union_subset (hAE i) (hAE j)))
    have hF_eq : F = (fig1Matroid₁✶ ＼ {0}).closure ((fig1Family₁ 0 ∪ fig1Family₁ 1) \ {0}) ∪
        (fig1Matroid₁✶ ＼ {0}).closure ((fig1Family₁ 1 ∪ fig1Family₁ 2) \ {0}) :=
      Subset.antisymm (fun x hx ↦ by
        obtain ⟨i, hi⟩ := hcover x hx; fin_cases i
        exacts [Or.inl (hs 0 1 ⟨Or.inl hi, hx.2⟩), Or.inl (hs 0 1 ⟨Or.inr hi, hx.2⟩),
          Or.inr (hs 1 2 ⟨Or.inr hi, hx.2⟩)])
        (union_subset ((fig1Matroid₁✶ ＼ {0}).closure_subset_ground _)
          ((fig1Matroid₁✶ ＼ {0}).closure_subset_ground _))
    exact ⟨by simpa [F, fig1Matroid₁_eq,
      Matroid.delete_ground] using (fig1Matroid₁✶ ＼ {0}).ground_isFlat,
      hF_eq ▸ (hcf 0 1 (by decide)).isCyclic.union (hcf 1 2 (by decide)).isCyclic⟩
  let UF : Set {i : Fin 3 // 0 ∈ fig1Family₁ i} :=
    {u | u.1 ∈ presentedSubsetsAt 0 fig1Family₁ (insert 0 F)}
  have hUF_eq : UF = univ := eq_univ_of_forall fun u ↦ ⟨fun x hx ↦ (eq_or_ne x 0).elim
    (fun h ↦ by simp [h]) fun h ↦ mem_insert_of_mem 0 ⟨hAE u.1 hx, h⟩, u.2⟩
  refine not_isTransversalMatroid_contractElem_of_bridgeless_cycle hmax hr
    (by simp [fig1Matroid₁_eq, fig1Ground₁_eq]) (top_isPresentingMap 0 hAE)
    (fig1a_isMinimalPresentingGraph.iso ⟨fig1Equiv₁,
      fun {_ _} ↦ by simp [fig1Equiv₁.injective.ne_iff]⟩)
    hF_cf (fun hacyc ↦ fig1a_not_isTree ⟨SimpleGraph.connected_top_iff.mpr ⟨0⟩,
      (show (⊤ : SimpleGraph (Fin 3)) ≃g G₀.induce UF from hUF_eq ▸ ⟨fig1Equiv₁.trans
        (Equiv.Set.univ _).symm,
        fun {_ _} ↦ by simp [G₀, Subtype.ext_iff]⟩).isAcyclic_iff.mpr
        hacyc⟩)
    (fun F' _ hF'ss ↦ SimpleGraph.IsAcyclic.of_card_le_two <| by
      rw [ENat.card_coe_set_eq, ← (toFinite _).cast_ncard_eq, ncard_subtype_presentedSubsetsAt]
      have hne3 : (presentedSubsetsAt 0 fig1Family₁ (insert 0 F')).ncard ≠ 3 := fun h3 ↦ by
        have hu : presentedSubsetsAt 0 fig1Family₁ (insert 0 F') = univ :=
          eq_of_subset_of_ncard_le (subset_univ _) (by simp [h3]) (toFinite _)
        refine hF'ss.not_ge fun x hx ↦ ?_; obtain ⟨i, hxi⟩ := hcover x hx
        exact ((hu ▸ trivial : i ∈ presentedSubsetsAt 0 fig1Family₁ (insert 0 F')).1 hxi).elim
          (fun h ↦ (hx.2 h).elim) id
      have hle3 := (ncard_le_ncard (subset_univ (presentedSubsetsAt 0 fig1Family₁ (insert 0 F')))
        (toFinite _)).trans (by simp : (univ : Set (Fin 3)).ncard ≤ 3)
      exact_mod_cast (by omega : (presentedSubsetsAt 0 fig1Family₁ (insert 0 F')).ncard ≤ 2))
    (fun a _ ↦ Sym2.ind (fun u v ↦ by
      have : Nonempty UF := ⟨⟨fig1Equiv₁ 0, hUF_eq ▸ trivial⟩⟩
      refine SimpleGraph.Connected.mk fun x y ↦ ?_
      rcases eq_or_ne x y with rfl | hxy
      · exact .rfl
      · by_cases hp : s(x, y) = s(u, v)
        · obtain ⟨k, hkx, hky⟩ : ∃ k : Fin 3, k ≠ x.1.1 ∧ k ≠ y.1.1 := by
            have hne : x.1.1 ≠ y.1.1 := fun h ↦ hxy (Subtype.ext (Subtype.ext h))
            generalize x.1.1 = a, y.1.1 = b at hne
            fin_cases a <;> fin_cases b <;> first | exact (hne rfl).elim | decide
          let w : UF := ⟨fig1Equiv₁ k, hUF_eq ▸ trivial⟩
          have hwx : w ≠ x :=
            fun h ↦ hkx (by simpa [w, fig1Equiv₁_apply] using congrArg (fun z : UF ↦ z.1.1) h)
          have hwy : w ≠ y :=
            fun h ↦ hky (by simpa [w, fig1Equiv₁_apply] using congrArg (fun z : UF ↦ z.1.1) h)
          exact (SimpleGraph.deleteEdges_adj.mpr ⟨show x.1 ≠
            w.1 from fun h ↦ hwx (Subtype.ext h.symm),
            fun h ↦ by rw [← hp] at h; rcases Sym2.eq_iff.mp h with ⟨_, h1⟩ | ⟨h1, _⟩
                       exacts [hwy h1, hxy h1]⟩).reachable.trans
            (SimpleGraph.deleteEdges_adj.mpr ⟨show w.1 ≠ y.1 from fun h ↦ hwy (Subtype.ext h),
              fun h ↦ by rw [← hp] at h; rcases Sym2.eq_iff.mp h with ⟨h1, _⟩ | ⟨h1, _⟩
                         exacts [hwx h1, hwy h1]⟩).reachable
        · exact (SimpleGraph.deleteEdges_adj.mpr ⟨fun h ↦ hxy (Subtype.ext h), hp⟩).reachable) a)

end CycleNecessary


/-! ### 2. Concrete 10-Element Disproofs (Lemma 3.5 & Theorem 1.1) -/

section Counterexample

private def cexE : Set ℕ := {0, 1, 2, 3, 4, 5, 6, 7, 8, 9}
private def cexA : Fin 4 → Set ℕ := ![{0, 1, 2, 3}, {0, 4, 5, 6}, {0, 7, 8, 9}, cexE]
private def cexM : Matroid ℕ := Matroid.transversalMatroid cexE cexA
private def cexB : Fin 3 → Set ℕ := ![{1, 2, 3, 4, 5, 6}, {4, 5, 6, 7, 8, 9}, {1, 2, 3, 7, 8, 9}]
private def cexBlock (k : Fin 3) : Set ℕ := ![{1, 2, 3}, {4, 5, 6}, {7, 8, 9}] k

private def cexEquiv : Fin 4 ≃ {i : Fin 4 // 0 ∈ cexA i} :=
  ⟨fun i ↦ ⟨i, by fin_cases i <;> simp [cexA, cexE]⟩, Subtype.val, fun _ ↦ rfl, fun _ ↦ rfl⟩

private def cexG : SimpleGraph {i : Fin 4 // 0 ∈ cexA i} where
  Adj u v := u ≠ v ∧ ((u.1 ≠ 3 ∧ v.1 ≠ 3) ∨ (u.1 = 0 ∧ v.1 = 3) ∨ (u.1 = 3 ∧ v.1 = 0))
  symm := ⟨fun _ _ ⟨hne, h⟩ ↦ ⟨hne.symm, by tauto⟩⟩
  loopless := ⟨fun _ ⟨h, _⟩ ↦ h rfl⟩

private lemma cexA_sub_ground (i : Fin 4) : cexA i ⊆ cexE := by
  fin_cases i <;> intro x hx <;> simp [cexA, cexE] at hx ⊢ <;> omega

private lemma cexBlk_of_mem {x : ℕ} (hx : x ∈ cexE \ {0}) : ∃ k : Fin 3, x ∈ cexBlock k := by
  simp only [cexE, mem_sdiff, mem_insert_iff, mem_singleton_iff] at hx
  rcases hx.1 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact (hx.2 rfl).elim
  exacts [⟨0, by simp [cexBlock]⟩, ⟨0, by simp [cexBlock]⟩, ⟨0, by simp [cexBlock]⟩,
    ⟨1, by simp [cexBlock]⟩, ⟨1, by simp [cexBlock]⟩, ⟨1, by simp [cexBlock]⟩,
    ⟨2, by simp [cexBlock]⟩, ⟨2, by simp [cexBlock]⟩, ⟨2, by simp [cexBlock]⟩]

private lemma cexM_indep_range {n : ℕ} (v : Fin n → ℕ) (idx : Fin n → Fin 4)
    (hi : Injective idx) (hm : ∀ t, v t ∈ cexA (idx t)) : cexM.Indep (range v) :=
  Matroid.transversalMatroid_indep_iff.mpr
    ⟨by rintro _ ⟨t, rfl⟩; exact cexA_sub_ground _ (hm t), isPartialTransversal_range v idx hi hm⟩

private lemma cexM_isCircuit_block (k : Fin 3) : cexM.IsCircuit (cexBlock k) := by
  have hsub : cexBlock k ⊆ cexE := by
    fin_cases k <;> intro x hx <;> simp [cexBlock, cexE] at hx ⊢ <;> omega
  have hsub_k : cexBlock k ⊆ cexA k.castSucc := by
    fin_cases k <;> intro x hx <;> simp [cexBlock, cexA] at hx ⊢ <;> omega
  have hmem (x : ℕ) (hx : x ∈ cexBlock k) (j : Fin 4) (hxj : x ∈ cexA j) :
      j = k.castSucc ∨ j = 3 := by
    fin_cases k <;> fin_cases j <;> simp [cexBlock, cexA] at hx hxj ⊢ <;> omega
  have h3 : (cexBlock k).ncard = 3 := by fin_cases k <;> simp [cexBlock]
  have hfin : (cexBlock k).Finite := (show cexE.Finite by simp [cexE]).subset hsub
  refine Matroid.isCircuit_iff_dep_forall_sdiff_singleton_indep.mpr ⟨⟨fun hind ↦ ?_, hsub⟩,
    fun z hz ↦ ?_⟩
  · obtain ⟨_, g, hg, hm⟩ := Matroid.transversalMatroid_indep_iff.mp hind
    have hcard := Nat.card_le_card_of_injective
      (fun x : cexBlock k ↦ (⟨g x, hmem x.1 x.2 (g x) (hm x)⟩ : ({k.castSucc,
        (3 : Fin 4)} : Set _)))
      fun _ _ h ↦ hg (congrArg Subtype.val h)
    rw [Nat.card_coe_set_eq, Nat.card_coe_set_eq,
      ncard_pair (by fin_cases k <;> decide : k.castSucc ≠ 3)] at hcard; omega
  · have h2 : (cexBlock k \ {z}).ncard = 2 := by
      have := ncard_sdiff_singleton_add_one hz hfin; omega
    obtain ⟨a, b, _, hEq⟩ := ncard_eq_two.mp h2
    have ha : a ∈ cexBlock k := (hEq ▸ mem_insert a {b} : a ∈ cexBlock k \ {z}).1
    have hb : b ∈ cexBlock k :=
      (hEq ▸ mem_insert_of_mem a (mem_singleton b) : b ∈ cexBlock k \ {z}).1
    exact (show cexBlock k \ {z} = range ![a, b] by rw [hEq]; ext x; simp; tauto) ▸
      cexM_indep_range ![a, b] ![k.castSucc, 3]
        (fun x y h ↦ by fin_cases k <;> fin_cases x <;> fin_cases y <;> simp at h ⊢)
        fun ⟨t, ht⟩ ↦ match t, ht with | 0, _ => hsub_k ha | 1, _ => hsub hb

private lemma cexM_isCircuit_five : cexM.IsCircuit ({0, 1, 2, 4, 7} : Set ℕ) := by
  refine Matroid.isCircuit_iff_dep_forall_sdiff_singleton_indep.mpr
    ⟨⟨fun hind ↦ ?_, fun x hx ↦ by
      simp only [mem_insert_iff, mem_singleton_iff] at hx
      simp only [cexM, Matroid.transversalMatroid_ground, cexE, mem_insert_iff,
        mem_singleton_iff]; omega⟩, fun z hz ↦ ?_⟩
  · obtain ⟨_, g, hg, _⟩ := Matroid.transversalMatroid_indep_iff.mp hind
    have hle := Nat.card_le_card_of_injective g hg
    rw [Nat.card_coe_set_eq, Nat.card_eq_fintype_card, Fintype.card_fin] at hle
    have h5 : ({0, 1, 2, 4, 7} : Set ℕ).ncard = 5 := by simp
    omega
  · have h4 (v : Fin 4 → ℕ) (hset : ({0, 1, 2, 4, 7} : Set ℕ) \ {z} = range v)
        (hm : ∀ t : Fin 4, v t ∈ cexA t) : cexM.Indep (({0, 1, 2, 4, 7} : Set ℕ) \ {z}) :=
      hset ▸ cexM_indep_range v id injective_id hm
    simp only [mem_insert_iff, mem_singleton_iff] at hz
    rcases hz with rfl | rfl | rfl | rfl | rfl
    · exact h4 ![1, 4, 7, 2] (by ext x; simp; omega) fun t ↦ by fin_cases t <;> simp [cexA, cexE]
    · exact h4 ![0, 4, 7, 2] (by ext x; simp; omega) fun t ↦ by fin_cases t <;> simp [cexA, cexE]
    · exact h4 ![0, 4, 7, 1] (by ext x; simp; omega) fun t ↦ by fin_cases t <;> simp [cexA, cexE]
    · exact h4 ![1, 0, 7, 2] (by ext x; simp; omega) fun t ↦ by fin_cases t <;> simp [cexA, cexE]
    · exact h4 ![1, 4, 0, 2] (by ext x; simp; omega) fun t ↦ by fin_cases t <;> simp [cexA, cexE]

private lemma cexM_properties :
    cexM.Finite ∧ cexM.Nonempty ∧ cexM.Connected ∧ cexM.Loopless ∧ cexM✶.Loopless ∧
      Fintype.card (Fin 4) = cexM.rank ∧ IsMaximalPresentation cexM cexA := by
  have hfin : cexM.Finite := ⟨by simp [cexM, cexE]⟩
  have hpres : IsPresentation cexM cexA := ⟨cexA_sub_ground, rfl⟩
  have hconn : cexM.Connected := by
    have hrel0 (x : ℕ) (hx : x ∈ cexE) : cexM.CircuitRel 0 x := by
      rcases eq_or_ne x 0 with rfl | hx0
      · exact cexM.circuitRel_refl (by simp [cexM, cexE])
      · obtain ⟨k, hk⟩ := cexBlk_of_mem ⟨hx, hx0⟩
        have hrep : 3 * k.1 + 1 ∈ ({0, 1, 2, 4, 7} : Set ℕ) ∧ 3 * k.1 + 1 ∈ cexBlock k := by
          fin_cases k <;> simp [cexBlock]
        exact (cexM_isCircuit_five.circuitRel (by simp) hrep.1).trans
          ((cexM_isCircuit_block k).circuitRel hrep.2 hk)
    exact Matroid.connected_of_forall_circuitRel fun x hx y hy ↦
      (hrel0 x hx).symm.trans (hrel0 y hy)
  have hloop : cexM.Loopless := Matroid.loopless_iff_forall_isNonloop.mpr fun x hx ↦
    Matroid.indep_singleton.mp <| Matroid.transversalMatroid_indep_iff.mpr
      ⟨singleton_subset_iff.mpr hx, Matroid.isPartialTransversal_singleton_iff.mpr ⟨3, hx⟩⟩
  have hr : Fintype.card (Fin 4) = cexM.rank := by
    symm; rw [← hpres.hasTransversal_iff_rank_eq_card]
    exact ⟨![1, 4, 7, 2], by decide, fun i ↦ by fin_cases i <;> simp [cexA, cexE]⟩
  have hbase (v : Fin 4 →
    ℕ) (hv : Injective v) (hm : ∀ t, v t ∈ cexA t) : cexM.IsBase (range v) := by
    obtain ⟨B, hB, hsub⟩ := (cexM_indep_range v id injective_id hm).exists_isBase_superset
    exact (eq_of_subset_of_ncard_le hsub (by rw [hB.ncard_eq_rank, ← hr,
      ncard_range_of_injective hv,
      Nat.card_eq_fintype_card]) (cexM.set_finite B hB.subset_ground)) ▸ hB
  have hcoloop : cexM✶.Loopless := Matroid.loopless_iff_forall_isNonloop.mpr fun x hx ↦ by
    rw [← Matroid.not_isLoop_iff (by simpa using hx), Matroid.dual_isLoop_iff_isColoop]; intro hcol
    obtain ⟨t₁, ht₁⟩ := hcol.mem_of_isBase (hbase ![1, 4, 7, 2] (by decide) fun t ↦ by
      fin_cases t <;> simp [cexA, cexE])
    obtain ⟨t₂, ht₂⟩ := hcol.mem_of_isBase (hbase ![3, 5, 8, 6] (by decide) fun t ↦ by
      fin_cases t <;> simp [cexA, cexE])
    fin_cases t₁ <;> fin_cases t₂ <;> simp at ht₁ ht₂ <;> omega
  have hmax : IsMaximalPresentation cexM cexA :=
    (funext fun i ↦ ((Matroid.isFlat_iff_compl_isCyclic_dual (M :=
      cexM✶)).mpr ⟨cexA_sub_ground i, by
      have hcyc : cexM.IsCyclic (cexE \ cexA i) := Fin.lastCases (by simp [cexA]) (fun k ↦ by
        have hEq : cexE \ cexA k.castSucc = cexBlock (k + 1) ∪ cexBlock (k + 2) := by
          fin_cases k <;> ext x <;> simp [cexE, cexA, cexBlock] <;> omega
        rw [hEq]; exact (cexM_isCircuit_block (k + 1)).isCyclic.union
          (cexM_isCircuit_block (k + 2)).isCyclic) i
      simpa [Matroid.dual_dual,
        cexM] using hcyc⟩).closure) ▸ isMaximalPresentation_dual_closure hpres hr
  exact ⟨hfin, ⟨⟨0, by simp [cexM, cexE]⟩⟩, hconn, hloop, hcoloop, hr, hmax⟩

private lemma cexM_pair_closure_eq {i j k : Fin 3} (hij : i ≠ j) (hki : k ≠ i) (hkj : k ≠ j) :
    {u : Fin 4 | cexA u ⊆ cexM✶.closure (cexA i.castSucc ∪ cexA j.castSucc)} =
      {i.castSucc, j.castSucc} := by
  have hsub : cexA i.castSucc ∪ cexA j.castSucc = cexE \ cexBlock k := by
    fin_cases i <;> fin_cases j <;> fin_cases k <;>
      first | exact (hij rfl).elim | exact (hki rfl).elim | exact (hkj rfl).elim |
      (ext x; simp [cexA, cexE, cexBlock]; omega)
  have hfl : cexM✶.IsFlat (cexE \ cexBlock k) :=
    (Matroid.isFlat_iff_compl_isCyclic_dual (M := cexM✶)).mpr ⟨sdiff_subset, by
      have hbk : cexBlock k ⊆ cexE := by
        fin_cases k <;> intro x hx <;> simp [cexBlock, cexE] at hx ⊢ <;> omega
      simpa [cexM, Matroid.dual_dual, sdiff_sdiff_cancel_left hbk] using
        (cexM_isCircuit_block k).isCyclic⟩
  rw [hsub, hfl.closure]; ext u
  have hmem (u : Fin 4) : cexA u ⊆ cexE \ cexBlock k ↔ u ≠ k.castSucc ∧ u ≠ 3 :=
    ⟨fun hu ↦ ⟨fun h ↦ (hu (h ▸ show 3 * k.1 + 1 ∈ cexA k.castSucc by
        fin_cases k <;> simp [cexA])).2 (by fin_cases k <;> simp [cexBlock]),
      fun h ↦ (hu (h ▸ show 3 * k.1 + 1 ∈ cexA 3 by
        fin_cases k <;> simp [cexA, cexE])).2 (by fin_cases k <;> simp [cexBlock])⟩,
     fun ⟨h1, h2⟩ ↦ by
      fin_cases k <;> fin_cases u <;> simp at h1 h2 <;>
        (intro x hx; simp [cexA, cexE, cexBlock] at hx ⊢; omega)⟩
  simp only [mem_ofPred_eq, hmem, mem_insert_iff, mem_singleton_iff]
  fin_cases i <;> fin_cases j <;> fin_cases k <;>
    first | exact (hij rfl).elim | exact (hki rfl).elim | exact (hkj rfl).elim |
    (fin_cases u <;> decide)

private lemma cexM_presenting_graph_props :
    IsPresentingMap cexM 0 cexA cexG (Equiv.refl _) ∧
      IsMinimalPresentingGraph cexM 0 cexA cexG ∧ ¬ cexG.IsAcyclic ∧ ¬ cexG.IsTree ∧
      (∀ H : SimpleGraph {i : Fin 4 // 0 ∈ cexA i},
        IsPresentingGraph cexM 0 cexA H → ¬ H.IsAcyclic ∧ ¬ H.IsTree) := by
  have htriangle (H : SimpleGraph {i : Fin 4 // 0 ∈ cexA i})
      (φ : {i : Fin 4 // 0 ∈ cexA i} ≃ {i : Fin 4 // 0 ∈ cexA i})
      (hH : IsPresentingMap cexM 0 cexA H φ) (a b : Fin 3) (hab : a ≠ b) :
      H.Adj (φ.symm (cexEquiv a.castSucc)) (φ.symm (cexEquiv b.castSucc)) := by
    obtain ⟨k, hka, hkb⟩ : ∃ k : Fin 3, k ≠ a ∧ k ≠ b := by
      fin_cases a <;> fin_cases b <;> first | exact (hab rfl).elim | decide
    let u := φ.symm (cexEquiv a.castSucc); let v := φ.symm (cexEquiv b.castSucc)
    have huv : u ≠ v := fun h ↦ hab (Fin.castSucc_inj.mp (cexEquiv.injective (φ.symm.injective h)))
    have hS : {w : {i : Fin 4 // 0 ∈ cexA i} |
        cexA (φ w).1 ⊆ cexM✶.closure (cexA (φ u).1 ∪ cexA (φ v).1)} = {u, v} := by
      ext w; have hEq := Set.ext_iff.mp (cexM_pair_closure_eq hab hka hkb) (φ w).1
      have hu : (φ u).1 = a.castSucc := by simp [u, cexEquiv]
      have hv : (φ v).1 = b.castSucc := by simp [v, cexEquiv]
      simp only [mem_ofPred_eq, mem_insert_iff, mem_singleton_iff] at hEq ⊢
      rw [hu, hv, hEq]
      exact ⟨fun h ↦ h.elim (fun hw ↦ Or.inl (φ.injective (Subtype.ext (hw.trans hu.symm))))
        fun hw ↦ Or.inr (φ.injective (Subtype.ext (hw.trans hv.symm))),
        fun h ↦ h.elim (· ▸ Or.inl hu) (· ▸ Or.inr hv)⟩
    obtain ⟨z, hadj⟩ := exists_adj_of_reachable_ne
      ((hS ▸ hH huv).preconnected ⟨u, by simp⟩ ⟨v, by simp⟩) (fun h ↦ huv (Subtype.mk.inj h))
    exact show H.Adj u v from (z.2.elim (fun hzu ↦ (hadj.ne (Subtype.ext hzu.symm)).elim) id) ▸ hadj
  have hnot_acyc_all (H : SimpleGraph {i : Fin 4 // 0 ∈ cexA i})
      (hH : IsPresentingGraph cexM 0 cexA H) : ¬ H.IsAcyclic ∧ ¬ H.IsTree := by
    classical
    obtain ⟨φ, hφ⟩ := hH
    let v0 := φ.symm (cexEquiv (0 : Fin 3).castSucc)
    let v1 := φ.symm (cexEquiv (1 : Fin 3).castSucc)
    let v2 := φ.symm (cexEquiv (2 : Fin 3).castSucc)
    have h01 : H.Adj v0 v1 := htriangle H φ hφ 0 1 (by decide)
    have h12 : H.Adj v1 v2 := htriangle H φ hφ 1 2 (by decide)
    have h20 : H.Adj v2 v0 := htriangle H φ hφ 2 0 (by decide)
    have hna : ¬ H.IsAcyclic := fun ha ↦ ha.cliqueFree_three {v0, v1, v2} ⟨fun x hx y hy hxy ↦ by
      simp only [Finset.coe_insert, Finset.coe_singleton, mem_insert_iff,
        mem_singleton_iff] at hx hy
      rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl
      exacts [(hxy rfl).elim, h01, h20.symm, h01.symm, (hxy rfl).elim, h12,
        h20, h12.symm, (hxy rfl).elim],
      by rw [Finset.card_insert_of_notMem (by simp [h01.ne, h20.ne.symm]),
        Finset.card_insert_of_notMem (by simp [h12.ne]), Finset.card_singleton]⟩
    exact ⟨hna, fun hT ↦ hna hT.isAcyclic⟩
  have hG_map : IsPresentingMap cexM 0 cexA cexG (Equiv.refl _) := fun {u v} huv ↦ by
    by_cases h3 : u.1 = 3 ∨ v.1 = 3
    · have huniv : {w : {i : Fin 4 // 0 ∈ cexA i} |
          cexA w.1 ⊆ cexM✶.closure (cexA u.1 ∪ cexA v.1)} = univ := eq_univ_of_forall fun w ↦
        (cexA_sub_ground w.1).trans <| (show cexA u.1 ∪ cexA v.1 = cexE from h3.elim
          (· ▸ union_eq_left.mpr (cexA_sub_ground v.1))
          (· ▸ union_eq_right.mpr (cexA_sub_ground u.1))) ▸
          cexM✶.subset_closure cexE (by simp [cexM])
      have hG_conn : cexG.Connected := by
        have : Nonempty {i : Fin 4 // 0 ∈ cexA i} := ⟨cexEquiv 0⟩
        have h0 (x : {i : Fin 4 // 0 ∈ cexA i}) : cexG.Reachable (cexEquiv 0) x :=
          (eq_or_ne x.1 0).elim (fun h ↦ (Subtype.ext h : x = cexEquiv 0) ▸ .rfl) fun h ↦
            (show cexG.Adj (cexEquiv 0) x from ⟨fun heq ↦ h (congrArg Subtype.val heq.symm),
              if hx3 : x.1 =
                3 then Or.inr (Or.inl ⟨rfl, hx3⟩) else Or.inl ⟨by decide, hx3⟩⟩).reachable
        exact SimpleGraph.Connected.mk fun a b ↦ (h0 a).symm.trans (h0 b)
      exact huniv ▸ (SimpleGraph.Iso.connected_iff ⟨Equiv.Set.univ _,
        fun {_ _} ↦ Iff.rfl⟩).mpr hG_conn
    · push Not at h3
      obtain ⟨i, hi⟩ := Fin.eq_castSucc_of_ne_last h3.1; obtain ⟨j, hj⟩ :=
        Fin.eq_castSucc_of_ne_last h3.2
      have hij : i ≠ j := fun h ↦ huv (Subtype.ext (hi.symm.trans (by rw [h, hj])))
      obtain ⟨k, hki, hkj⟩ : ∃ k : Fin 3, k ≠ i ∧ k ≠ j := by
        fin_cases i <;> fin_cases j <;> first | exact (hij rfl).elim | decide
      have hS : {w : {i : Fin 4 // 0 ∈ cexA i} |
          cexA w.1 ⊆ cexM✶.closure (cexA u.1 ∪ cexA v.1)} = {u, v} := by
        ext w; have hEq := Set.ext_iff.mp (cexM_pair_closure_eq hij hki hkj) w.1
        simp only [mem_ofPred_eq, mem_insert_iff, mem_singleton_iff, Subtype.ext_iff] at hEq ⊢
        rw [hi, hj] at hEq; exact hEq
      have hadj : (cexG.induce ({u, v} : Set _)).Adj ⟨u, by simp⟩ ⟨v, by simp⟩ := ⟨huv, Or.inl h3⟩
      have : Nonempty ({u, v} : Set {i : Fin 4 // 0 ∈ cexA i}) := ⟨⟨u, by simp⟩⟩
      exact hS ▸ SimpleGraph.Connected.mk fun ⟨_, a⟩ ⟨_, b⟩ ↦ by
        rcases a with rfl | rfl <;> rcases b with rfl | rfl
        exacts [.rfl, hadj.reachable, hadj.symm.reachable, .rfl]
  have hG_min : IsMinimalPresentingGraph cexM 0 cexA cexG :=
    (isMinimalPresentingGraph_iff_fixedMap cexA_sub_ground hG_map).mpr fun a ha hdel ↦
      Sym2.ind (fun u v hadj hdel ↦ by
        by_cases h3 : u.1 = 3 ∨ v.1 = 3
        · have hpair : s(u, v) = s(cexEquiv 0, cexEquiv 3) := by
            rcases hadj.2 with ⟨hu, hv⟩ | ⟨hu, hv⟩ | ⟨hu, hv⟩
            · exact (h3.elim hu hv).elim
            · rw [show u = cexEquiv 0 from Subtype.ext hu, show v = cexEquiv 3 from Subtype.ext hv]
            · rw [show u = cexEquiv 3 from Subtype.ext hu, show v = cexEquiv 0 from Subtype.ext hv,
                Sym2.eq_swap]
          obtain ⟨z, hz⟩ := exists_adj_of_reachable_ne
            (hdel.preconnected cexA_sub_ground (cexEquiv 3) (cexEquiv 0)) (by decide)
          obtain ⟨⟨_, hz_adj⟩, hne_e⟩ := SimpleGraph.deleteEdges_adj.mp hz
          rcases hz_adj with ⟨h3', _⟩ | ⟨h3', _⟩ | ⟨_, hz0⟩
          · exact h3' rfl
          · exact absurd h3' (by decide)
          · exact hne_e (hpair ▸ show s(cexEquiv 3, z) = s(cexEquiv 0, cexEquiv 3) by
              rw [show z = cexEquiv 0 from Subtype.ext hz0, Sym2.eq_swap])
        · push Not at h3
          obtain ⟨i, hi⟩ := Fin.eq_castSucc_of_ne_last h3.1
          obtain ⟨j, hj⟩ := Fin.eq_castSucc_of_ne_last h3.2
          have htri := htriangle _ (Equiv.refl _) hdel i j
            (fun h ↦ (show cexG.Adj u v from hadj).ne (Subtype.ext (hi.symm.trans (by rw [h, hj]))))
          rw [show (Equiv.refl _).symm (cexEquiv i.castSucc) =
            u from Subtype.ext (by simpa [cexEquiv] using hi),
            show (Equiv.refl _).symm (cexEquiv j.castSucc) =
              v from Subtype.ext (by simpa [cexEquiv] using hj)]
            at htri
          exact (SimpleGraph.deleteEdges_adj.mp htri).2 rfl) a ha hdel
  exact ⟨hG_map, hG_min, (hnot_acyc_all cexG hG_min.1).1, (hnot_acyc_all cexG hG_min.1).2,
    hnot_acyc_all⟩

private lemma cexM_contract_isPresentation_cexB : IsPresentation (cexM ／ {0}) cexB := by
  have hBE : ∀ j : Fin 3, cexB j ⊆ (cexM ／ {0}).E := by
    rw [Matroid.contract_ground]
    intro j; fin_cases j <;> intro x hx <;> simp [cexB, cexM, cexE] at hx ⊢ <;> omega
  have h0_ind : cexM.Indep ({0} : Set ℕ) := Matroid.transversalMatroid_indep_iff.mpr
    ⟨by simp [cexE], Matroid.isPartialTransversal_singleton_iff.mpr ⟨0, by simp [cexA]⟩⟩
  refine ⟨hBE, Matroid.ext_indep rfl fun I hIE ↦ ?_⟩
  rw [Matroid.contract_ground] at hIE
  have hIE' : I ⊆ cexE \ {0} := by simpa [cexM] using hIE
  have hIfin : I.Finite := (show (cexE \ {0}).Finite by simp [cexE]).subset hIE'
  have : Finite I := hIfin.to_subtype
  have : Finite (insert 0 I : Set ℕ) := (hIfin.insert 0).to_subtype
  have h0I : 0 ∉ I := fun h ↦ (hIE' h).2 rfl
  rw [h0_ind.contract_indep_iff, Matroid.transversalMatroid_indep_iff,
    and_iff_right (disjoint_singleton_right.mpr h0I), union_singleton]
  change (Matroid.transversalMatroid cexE cexA).Indep (insert 0 I) ↔ _
  rw [Matroid.transversalMatroid_indep_iff, Matroid.contract_ground, and_iff_right hIE,
    and_iff_right (insert_subset (by simp [cexE]) (hIE'.trans sdiff_subset))]
  change HasTransversal (fun x : (insert 0 I : Set ℕ) ↦ {j : Fin 4 | x.1 ∈ cexA j}) ↔
    HasTransversal (fun x : I ↦ {j : Fin 3 | x.1 ∈ cexB j})
  rw [hasTransversal_iff_forall_ncard_biUnion_ge (fun _ ↦ toFinite _),
    hasTransversal_iff_forall_ncard_biUnion_ge (fun _ ↦ toFinite _)]
  have hA_nb {x : ℕ} {k : Fin 3} (hx : x ∈ cexBlock k) : {j : Fin 4 | x ∈ cexA j} =
    {k.castSucc, 3} := by
    ext j; fin_cases k <;> fin_cases j <;> simp [cexBlock, cexA, cexE] at hx ⊢ <;> omega
  have hB_nb {x : ℕ} {k : Fin 3} (hx : x ∈ cexBlock k) : {j : Fin 3 | x ∈ cexB j} = {k, k + 2} := by
    ext j; fin_cases k <;> fin_cases j <;> simp [cexBlock, cexB] at hx ⊢ <;> omega
  let P : Prop := I.ncard ≤ 3 ∧ ∀ k : Fin 3, (I ∩ cexBlock k).ncard ≤ 2
  have hhall_suf {γ β : Type} [Finite β] {f : γ → ℕ} (hf : Injective f) {nb : ℕ → Set β}
      (h2 : ∀ k x, x ∈ cexBlock k → 2 ≤ (nb x).ncard)
      (h3 : ∀ k₀ k₁, k₀ ≠ k₁ → ∀ x ∈ cexBlock k₀, ∀ y ∈ cexBlock k₁, 3 ≤ (nb x ∪ nb y).ncard)
      (hP : P) (J : Set γ) (hJI : f '' J ⊆ I) : J.ncard ≤ (⋃ x ∈ J, nb (f x)).ncard := by
    rcases J.eq_empty_or_nonempty with rfl | ⟨x₀, hx₀⟩
    · simp
    · obtain ⟨k₀, hk₀⟩ := cexBlk_of_mem (hIE' (hJI ⟨x₀, hx₀, rfl⟩))
      by_cases hall : ∀ x ∈ J, f x ∈ cexBlock k₀
      · have hJc : J.ncard ≤ 2 := by
          rw [← ncard_image_of_injective J hf]
          exact (ncard_le_ncard (by rintro _ ⟨x, hx, rfl⟩; exact ⟨hJI ⟨x, hx, rfl⟩, hall x hx⟩)
            (toFinite _)).trans (hP.2 k₀)
        exact hJc.trans ((h2 k₀ _ hk₀).trans (ncard_le_ncard
          (subset_biUnion_of_mem (u := fun x ↦ nb (f x)) hx₀) (toFinite _)))
      · push Not at hall; obtain ⟨x₁, hx₁, hx₁nb⟩ := hall
        obtain ⟨k₁, hk₁⟩ := cexBlk_of_mem (hIE' (hJI ⟨x₁, hx₁, rfl⟩))
        have hJc : J.ncard ≤ 3 := by
          rw [← ncard_image_of_injective J hf]; exact (ncard_le_ncard hJI hIfin).trans hP.1
        exact hJc.trans ((h3 k₀ k₁ (fun h ↦ hx₁nb (h ▸ hk₁)) _ hk₀ _ hk₁).trans (ncard_le_ncard
          (union_subset (subset_biUnion_of_mem (u := fun x ↦ nb (f x)) hx₀)
            (subset_biUnion_of_mem (u := fun x ↦ nb (f x)) hx₁)) (toFinite _)))
  have hA_iff_P : (∀ J : Set (insert 0 I : Set ℕ),
      J.ncard ≤ (⋃ x ∈ J, {j : Fin 4 | x.1 ∈ cexA j}).ncard) ↔ P := by
    refine ⟨fun h ↦ ⟨?_, fun k ↦ ?_⟩, fun hP J ↦ ?_⟩
    · have h1 := h univ; rw [ncard_univ, Nat.card_coe_set_eq,
      ncard_insert_of_notMem h0I hIfin] at h1
      have h2 := h1.trans ((ncard_le_ncard (subset_univ _) (toFinite _)).trans
        (by simp : (univ : Set (Fin 4)).ncard ≤ 4))
      omega
    · let J : Set (insert 0 I : Set ℕ) := {x | x.1 ∈ I ∩ cexBlock k}
      have h1 := h J
      have hJc : J.ncard = (I ∩ cexBlock k).ncard := by
        rw [← ncard_image_of_injective J Subtype.val_injective]; congr 1; ext x
        exact ⟨fun ⟨_, hx, hEq⟩ ↦ hEq ▸ hx, fun hx ↦ ⟨⟨x, mem_insert_of_mem 0 hx.1⟩, hx, rfl⟩⟩
      have hle := (ncard_le_ncard (iUnion₂_subset fun x (hx : x ∈ J) ↦ (hA_nb hx.2).subset)
        (toFinite _)).trans_eq (ncard_pair (by fin_cases k <;> decide : k.castSucc ≠ 3)); omega
    · by_cases h0J : (⟨0, mem_insert 0 I⟩ : (insert 0 I : Set ℕ)) ∈ J
      · have huniv : (⋃ x ∈ J, {j : Fin 4 | x.1 ∈ cexA j}) = univ :=
          eq_univ_of_forall fun j ↦ mem_biUnion h0J (by fin_cases j <;> simp [cexA, cexE])
        have h1 := ncard_le_ncard (subset_univ J) (toFinite _)
        rw [ncard_univ, Nat.card_coe_set_eq, ncard_insert_of_notMem h0I hIfin] at h1
        rw [huniv, ncard_univ, Nat.card_eq_fintype_card, Fintype.card_fin]; omega
      · refine hhall_suf (nb := fun x ↦ {j : Fin 4 | x ∈ cexA j}) Subtype.val_injective
          (fun k x hx ↦ by rw [hA_nb hx, ncard_pair (by fin_cases k <;> decide : k.castSucc ≠ 3)])
          (fun k₀ k₁ hne x hx y hy ↦ by
            rw [hA_nb hx, hA_nb hy, show ({k₀.castSucc, 3} ∪ {k₁.castSucc, 3} : Set (Fin 4)) =
              {k₀.castSucc, k₁.castSucc, 3} by ext; simp; tauto,
              ncard_insert_of_notMem (by simp [Fin.castSucc_inj, hne,
                (by fin_cases k₀ <;> decide : k₀.castSucc ≠ 3)]),
              ncard_pair (by fin_cases k₁ <;> decide : k₁.castSucc ≠ 3)]) hP J ?_
        rintro _ ⟨x, hxJ, rfl⟩
        exact x.2.elim (fun h ↦ (h0J ((Subtype.ext h : x = ⟨0, mem_insert 0 I⟩) ▸ hxJ)).elim) id
  have hB_iff_P : (∀ J : Set I, J.ncard ≤ (⋃ x ∈ J, {j : Fin 3 | x.1 ∈ cexB j}).ncard) ↔ P := by
    refine ⟨fun h ↦ ⟨?_, fun k ↦ ?_⟩, fun hP J ↦ hhall_suf (nb := fun x ↦ {j : Fin 3 | x ∈ cexB j})
      Subtype.val_injective (fun k x hx ↦ by rw [hB_nb hx, ncard_pair (by fin_cases k <;> decide)])
      (fun k₀ k₁ hne x hx y hy ↦ by
        rw [hB_nb hx, hB_nb hy, show ({k₀, k₀ + 2} ∪ {k₁, k₁ + 2} : Set (Fin 3)) = univ by
          ext j; fin_cases k₀ <;> fin_cases k₁ <;>
            first | exact (hne rfl).elim | (fin_cases j <;> simp),
          ncard_univ, Nat.card_eq_fintype_card, Fintype.card_fin])
      hP J (by rintro _ ⟨x, _, rfl⟩; exact x.2)⟩
    · have h1 := h univ; rw [ncard_univ, Nat.card_coe_set_eq] at h1
      have h2 := h1.trans ((ncard_le_ncard (subset_univ _) (toFinite _)).trans
        (by simp : (univ : Set (Fin 3)).ncard ≤ 3))
      omega
    · let J : Set I := {x | x.1 ∈ cexBlock k}
      have h1 := h J
      have hJc : J.ncard = (I ∩ cexBlock k).ncard := by
        rw [← ncard_image_of_injective J Subtype.val_injective]; congr 1; ext x
        exact ⟨fun ⟨w, hx, hEq⟩ ↦ ⟨hEq ▸ w.2, hEq ▸ hx⟩, fun ⟨h1, h2⟩ ↦ ⟨⟨x, h1⟩, h2, rfl⟩⟩
      have hle := (ncard_le_ncard (iUnion₂_subset fun x (hx : x ∈ J) ↦ (hB_nb hx).subset)
        (toFinite _)).trans_eq (ncard_pair (by fin_cases k <;> decide : k ≠ k + 2)); omega
  exact hA_iff_P.trans hB_iff_P.symm

/-- Disproof of the tree-necessity claim in transversal form: there exists a finite, nonempty,
connected, loopless, coloopless transversal matroid `M` on 10 elements with rank-sized maximal
presentation `A` and element `e ∈ M.E` whose minimal `(e, A)`-presenting graph `G` is not a tree
(and no `(e, A)`-presenting graph is acyclic), yet `M ／ {e}` is transversal. -/
theorem disproof_theorem_1_1 :
    ∃ (M : Matroid ℕ) (_ : M.Finite) (_ : M.Nonempty) (_ : M.Connected)
      (_ : M.Loopless) (_ : M✶.Loopless) (A : Fin 4 → Set ℕ) (e : ℕ)
      (G : SimpleGraph {i : Fin 4 // e ∈ A i}),
      e ∈ M.E ∧ Fintype.card (Fin 4) = M.rank ∧ IsMaximalPresentation M A ∧
      IsPresentingMap M e A G (Equiv.refl _) ∧ IsMinimalPresentingGraph M e A G ∧
      ¬ G.IsAcyclic ∧ ¬ G.IsTree ∧
      (∀ H : SimpleGraph {i : Fin 4 // e ∈ A i},
        IsPresentingGraph M e A H → ¬ H.IsAcyclic ∧ ¬ H.IsTree) ∧
      IsTransversalMatroid (M ／ {e}) := by
  obtain ⟨hfin, hne, hconn, hloop, hcoloop, hr, hmax⟩ := cexM_properties
  obtain ⟨hG_map, hG_min, hna, hnt, hall⟩ := cexM_presenting_graph_props
  exact ⟨cexM, hfin, hne, hconn, hloop, hcoloop, cexA, 0, cexG, by simp [cexM, cexE], hr, hmax,
    hG_map, hG_min, hna, hnt, hall,
      isTransversalMatroid_of_isPresentation cexM_contract_isPresentation_cexB⟩

/-- Disproof of the tree-necessity claim in co-transversal form: dual of `disproof_theorem_1_1`. -/
theorem disproof_lemma_3_5 :
    ∃ (M : Matroid ℕ) (_ : M.Finite) (_ : M.Nonempty) (_ : M.Connected)
      (_ : M.Loopless) (_ : M✶.Loopless) (A : Fin 4 → Set ℕ) (e : ℕ)
      (G : SimpleGraph {i : Fin 4 // e ∈ A i}),
      e ∈ M.E ∧ Fintype.card (Fin 4) = M✶.rank ∧ IsMaximalPresentation M✶ A ∧
      IsPresentingMap M✶ e A G (Equiv.refl _) ∧ IsMinimalPresentingGraph M✶ e A G ∧
      ¬ G.IsAcyclic ∧ ¬ G.IsTree ∧
      (∀ H : SimpleGraph {i : Fin 4 // e ∈ A i},
        IsPresentingGraph M✶ e A H → ¬ H.IsAcyclic ∧ ¬ H.IsTree) ∧
      IsCotransversalMatroid (M ＼ {e}) := by
  obtain ⟨M, _, _, hconn, _, hcoloop, A, e, G, he, hr, hmax, hmap, hmin, hna, hnt, hall, htr⟩ :=
    disproof_theorem_1_1
  exact ⟨M✶, inferInstance, inferInstance, hconn.dual, hcoloop, by rwa [Matroid.dual_dual],
    A, e, G, by simpa using he, by rwa [Matroid.dual_dual], by rwa [Matroid.dual_dual],
    by rwa [Matroid.dual_dual], by rwa [Matroid.dual_dual], hna, hnt,
    fun H hH ↦ hall H (by rwa [Matroid.dual_dual] at hH),
    by rw [isCotransversalMatroid_def, Matroid.dual_delete_dual]; exact htr⟩


/-- Non-vacuity witness showing that all standing and local hypotheses of the contraction and
deletion theorems (finite, nonempty, connected, loopless, coloopless, rank-sized maximal
presentation, and minimal presenting graph) are jointly satisfiable. -/
theorem nonvacuity_lemma_3_5_and_theorem_1_1_hypotheses :
    ∃ (M : Matroid ℕ) (_ : M.Finite) (_ : M.Nonempty) (_ : M.Connected)
      (_ : M.Loopless) (_ : M✶.Loopless) (A : Fin 4 → Set ℕ) (e : ℕ)
      (G : SimpleGraph {i : Fin 4 // e ∈ A i}),
      e ∈ M.E ∧ Fintype.card (Fin 4) = M.rank ∧ IsMaximalPresentation M A ∧
      IsPresentingMap M e A G (Equiv.refl _) ∧ IsMinimalPresentingGraph M e A G := by
  obtain ⟨M, hfin, hne, hconn, hloop, hcoloop, A, e, G, he, hr, hmax, hmap, hmin, _⟩ :=
    disproof_theorem_1_1
  exact ⟨M, hfin, hne, hconn, hloop, hcoloop, A, e, G, he, hr, hmax, hmap, hmin⟩

end Counterexample


end Papers.arxiv_2511_13089
