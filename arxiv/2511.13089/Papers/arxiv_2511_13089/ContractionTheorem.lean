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

public import Mathlib.Basic.Finite.Sum
public import Papers.arxiv_2511_13089.PresentingGraph

import Mathlib.Tactic.FinCases

/-!
# Contraction of Transversal Matroids via Presenting Graphs

Formalization of the tree-sufficiency contraction theorems for transversal matroids via minimal
presenting graphs under standard Lean axioms, corresponding to Theorem 1.2, Theorem 1.1 (`⇐`),
and Lemmas 3.4, 3.6, and 3.7 of Gerry Toft, *A new minor-closed class of transversal matroids*
(`arXiv:2511.13089v1`), together with the fixed-map characterization of minimal presenting graphs.
The repaired necessity criteria and the 10-element disproof of Lemma 3.5 / Theorem 1.1 (`→`)
are proved in `ContractionCounterexample.lean`.
-/

public section

namespace Papers.arxiv_2511_13089

open Set Function
open scoped Matroid BigOperators

/-- Scoped finiteness instance on unordered pairs `Sym2 β` for finite `β`. -/
scoped instance instFiniteSym2 {β : Type*} [Finite β] : Finite (Sym2 β) :=
  Finite.of_surjective (fun p : β × β ↦ s(p.1, p.2)) fun a ↦ Sym2.ind (fun u v ↦ ⟨(u, v), rfl⟩) a

private lemma sdiff_singleton_eq_of_notMem {α : Type*} {s : Set α} {x : α} (h : x ∉ s) :
    s \ {x} = s := by
  ext y; exact ⟨fun hy ↦ hy.1, fun hy ↦ ⟨hy, fun hyx ↦ h (hyx ▸ hy)⟩⟩

private lemma ncard_sum_split {α β : Type*} [Finite α] [Finite β]
    {P : α ⊕ β → Prop} : {x | P x}.ncard =
      {a : α | P (.inl a)}.ncard + {b : β | P (.inr b)}.ncard := by
  have hu : {x | P x} = (Sum.inl '' {a : α | P (.inl a)}) ∪ (Sum.inr '' {b : β | P (.inr b)}) := by
    ext (a | b) <;> simp
  rw [hu, ncard_union_eq (disjoint_left.mpr fun _ h1 h2 ↦ by
      rcases h1 with ⟨_, _, rfl⟩; rcases h2 with ⟨_, _, h⟩; cases h) (toFinite _) (toFinite _),
    ncard_image_of_injective _ Sum.inl_injective, ncard_image_of_injective _ Sum.inr_injective]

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

private def comapEdgeEquiv {V W : Type*} (G : SimpleGraph V) (e : V ≃ W) :
    (SimpleGraph.comap e.symm G).edgeSet ≃ G.edgeSet where
  toFun a := ⟨Sym2.map e.symm a.1, Sym2.ind (fun _ _ ha ↦ ha) a.1 a.2⟩
  invFun b := ⟨Sym2.map e b.1, Sym2.ind (fun _ _ hb ↦ by simpa using hb) b.1 b.2⟩
  left_inv a := Subtype.ext (by simp [Sym2.map_map])
  right_inv b := Subtype.ext (by simp [Sym2.map_map])

/-! ### 1. Contracted Presentations -/

section ContractedPresentation

variable {ι α V : Type*}

/-- Presentation of `M ／ {e}` built from `A`, graph `G` on `V`, and `φ : V ≃ {i // e ∈ A i}`. -/
@[expose]
def contractedPresentation (e : α) (A : ι → Set α) (G : SimpleGraph V)
    (φ : V ≃ {i : ι // e ∈ A i}) : G.edgeSet ⊕ {j : ι // e ∉ A j} → Set α
  | .inl a =>
      Sym2.lift ⟨fun u v ↦ (A (φ u).1 ∪ A (φ v).1) \ {e}, fun _ _ ↦ by simp [union_comm]⟩ a.1
  | .inr j => A j.1

/-- Unfolding of `contractedPresentation` on an edge index. -/
@[simp] theorem contractedPresentation_inl (e : α) (A : ι → Set α) (G : SimpleGraph V)
    (φ : V ≃ {i : ι // e ∈ A i}) (a : G.edgeSet) :
    contractedPresentation e A G φ (.inl a) =
      Sym2.lift ⟨fun u v ↦ (A (φ u).1 ∪ A (φ v).1) \ {e}, fun _ _ ↦ by simp [union_comm]⟩ a.1 :=
  rfl

/-- Evaluation of `contractedPresentation` on an explicit edge `⟨s(u, v), h⟩`. -/
@[simp] theorem contractedPresentation_inl_mk (e : α) (A : ι → Set α) (G : SimpleGraph V)
    (φ : V ≃ {i : ι // e ∈ A i}) {u v : V} (h : G.Adj u v) :
    contractedPresentation e A G φ (.inl ⟨s(u, v), h⟩) = (A (φ u).1 ∪ A (φ v).1) \ {e} := rfl

/-- Evaluation of `contractedPresentation` on a non-incident index `j`. -/
@[simp] theorem contractedPresentation_inr (e : α) (A : ι → Set α) (G : SimpleGraph V)
    (φ : V ≃ {i : ι // e ∈ A i}) (j : {j : ι // e ∉ A j}) :
    contractedPresentation e A G φ (.inr j) = A j.1 := rfl

/-- Closure presentation of `(M ＼ {e})✶` built from a maximal presentation `A` of `M✶` and `G`. -/
@[expose]
def contractedClosurePresentation (M : Matroid α) (e : α) (A : ι → Set α)
    (G : SimpleGraph {i : ι // e ∈ A i}) : G.edgeSet ⊕ {j : ι // e ∉ A j} → Set α
  | .inl a => deleteElemClosurePair M e A a.1
  | .inr j => A j.1

/-- Evaluation of `contractedClosurePresentation` on an edge index. -/
@[simp] theorem contractedClosurePresentation_inl (M : Matroid α) (e : α) (A : ι → Set α)
    (G : SimpleGraph {i : ι // e ∈ A i}) (a : G.edgeSet) :
    contractedClosurePresentation M e A G (.inl a) = deleteElemClosurePair M e A a.1 := rfl

/-- Evaluation of `contractedClosurePresentation` on an explicit edge `⟨s(u, v), h⟩`. -/
@[simp] theorem contractedClosurePresentation_inl_mk (M : Matroid α) (e : α) (A : ι → Set α)
    (G : SimpleGraph {i : ι // e ∈ A i}) {u v : {i : ι // e ∈ A i}} (h : G.Adj u v) :
    contractedClosurePresentation M e A G (.inl ⟨s(u, v), h⟩) =
      (M ＼ {e}).closure ((A u.1 ∪ A v.1) \ {e}) := rfl

/-- Evaluation of `contractedClosurePresentation` on a non-incident index `j`. -/
@[simp] theorem contractedClosurePresentation_inr (M : Matroid α) (e : α) (A : ι → Set α)
    (G : SimpleGraph {i : ι // e ∈ A i}) (j : {j : ι // e ∉ A j}) :
    contractedClosurePresentation M e A G (.inr j) = A j.1 := rfl

end ContractedPresentation

/-! ### 2. Sufficiency of a Tree Presenting Graph (Lemma 3.4) -/

private lemma ncard_subtype_presentedSubsetsAt {ι α : Type*} {e : α} {A : ι → Set α} {X : Set α} :
    ({u : {i : ι // e ∈ A i} | u.1 ∈ presentedSubsetsAt e A X}).ncard =
      (presentedSubsetsAt e A X).ncard := by
  rw [← ncard_image_of_injective _ Subtype.val_injective]; congr 1; ext i
  exact ⟨fun ⟨_, hm, hj⟩ ↦ hj ▸ hm, fun hm ↦ ⟨⟨i, hm.2⟩, hm, rfl⟩⟩

private lemma ncard_edgeSet_le_card_sub_one_of_isAcyclic {V : Type*} [Finite V]
    {G : SimpleGraph V} (h : G.IsAcyclic) : G.edgeSet.ncard ≤ Nat.card V - 1 := by
  rcases isEmpty_or_nonempty V with hV | _
  · simp [eq_empty_of_forall_notMem fun a _ ↦ Sym2.ind (fun u _ ↦ hV.false u) a]
  · have := h.ncard_edgeSet_add_one_le_card; omega

private lemma fiberwise_equiv_of_ncard_eq {ι₁ ι₂ β : Type*} [Finite ι₁] [Finite ι₂]
    {f : ι₁ → β} {g : ι₂ → β} (h : ∀ y : β, {x : ι₁ | f x = y}.ncard = {k : ι₂ | g k = y}.ncard) :
    ∃ σ : ι₁ ≃ ι₂, ∀ x, g (σ x) = f x := by
  classical
  cases nonempty_fintype ι₁; cases nonempty_fintype ι₂
  let e (y : β) : {x : ι₁ // f x = y} ≃ {k : ι₂ // g k = y} := Fintype.equivOfCardEq <| by
    have hy := h y
    rw [← Nat.card_coe_set_eq, ← Nat.card_coe_set_eq, Nat.card_eq_fintype_card,
      Nat.card_eq_fintype_card] at hy; exact hy
  exact ⟨(Equiv.sigmaFiberEquiv f).symm.trans
    ((Equiv.sigmaCongrRight e).trans (Equiv.sigmaFiberEquiv g)), fun x ↦ (e (f x) ⟨x, rfl⟩).2⟩

private lemma ncard_induce_edges_closure_eq {ι α : Type*} {M : Matroid α} {e : α} {A : ι → Set α}
    (hAE : ∀ i, A i ⊆ M.E) {G : SimpleGraph {i : ι // e ∈ A i}} {W Z : Set α} (hWZ : W ⊆ Z) :
    {a ∈ (G.induce {u : {i : ι // e ∈ A i} |
        u.1 ∈ presentedSubsetsAt e A (insert e W)}).edgeSet |
        ∃ u v, s(u, v) = a ∧ deleteElemClosurePair M e A s(u.1, v.1) = W}.ncard =
      {b ∈ Sym2.map Subtype.val '' (G.induce {u : {i : ι // e ∈ A i} |
          u.1 ∈ presentedSubsetsAt e A (insert e Z)}).edgeSet |
        deleteElemClosurePair M e A b = W}.ncard := by
  rw [← ncard_image_of_injective _ (Sym2.map.injective Subtype.val_injective)]
  congr 1; ext b; simp only [mem_image, mem_ofPred_eq]
  refine ⟨fun ⟨a, ⟨ha, u, v, h1, hcl⟩, h2⟩ ↦ ?_, ?_⟩
  · subst h1 h2; have hsub := presentedSubsetsAt_mono e A (insert_subset_insert (a := e) hWZ)
    exact ⟨⟨s(⟨u.1, hsub u.2⟩, ⟨v.1, hsub v.2⟩), ha, by simp⟩, by simpa using hcl⟩
  · rintro ⟨⟨a, ha, rfl⟩, hcl⟩; induction a using Sym2.ind with | h u v =>
      rw [Sym2.map_mk, deleteElemClosurePair_mk] at hcl
      have hsubW : (A u.1.1 ∪ A v.1.1) \ {e} ⊆ W := hcl ▸ (M ＼ {e}).subset_closure _ (by
        rw [Matroid.delete_ground]; exact sdiff_subset_sdiff_left (union_subset (hAE _) (hAE _)))
      have hm (w : {i : ι // e ∈ A i}) (hw : A w.1 ⊆ A u.1.1 ∪ A v.1.1) :
          w.1 ∈ presentedSubsetsAt e A (insert e W) := ⟨fun x hx ↦ (eq_or_ne x e).elim
        (fun h ↦ by simp [h]) fun h ↦ mem_insert_of_mem e (hsubW ⟨hw hx, h⟩), w.2⟩
      exact ⟨s(⟨u.1, hm u.1 subset_union_left⟩, ⟨v.1, hm v.1 subset_union_right⟩),
        ⟨ha, _, _, rfl, hcl⟩, by simp⟩

/-- Fiber-sum formula for `masonAlpha (M ＼ {e}) W` when `G` induces an acyclic subgraph on
`presentedSubsetsAt e A (insert e W)`. -/
theorem masonAlpha_deleteElem_eq_fiber_sum {ι α : Type*} [Fintype ι] {M : Matroid α}
    [M.Finite] {A : ι → Set α} (hA : IsMaximalPresentation M✶ A)
    (hr : Fintype.card ι = M✶.rank) {e : α} (he : e ∈ M.E)
    {G : SimpleGraph {i : ι // e ∈ A i}} (hG : IsPresentingMap M✶ e A G (Equiv.refl _))
    {W X : Set α} (hXE : X ⊆ (M ＼ {e}).E) (hW : (M ＼ {e}).IsCyclicFlat W) (hWX : W ⊆ X)
    (hacyc : (G.induce {u | u.1 ∈ presentedSubsetsAt e A (insert e W)}).IsAcyclic) :
    masonAlpha (M ＼ {e}) W =
      (({i ∈ presentedSubsets A X | A i = W}.ncard : ℤ)) +
      (({b ∈ Sym2.map Subtype.val '' (G.induce {u : {i : ι // e ∈ A i} |
          u.1 ∈ presentedSubsetsAt e A (insert e X)}).edgeSet |
        deleteElemClosurePair M e A b = W}.ncard : ℤ)) := by
  have hA_cf : ∀ i, M.IsCyclicFlat (A i) := fun i ↦ Matroid.dual_dual M ▸ hA.isCyclicFlat_dual i
  have hXE' : X ⊆ M.E \ {e} := by simpa [Matroid.delete_ground] using hXE
  have hnc := ncard_induce_edges_closure_eq (fun i ↦ (hA_cf i).subset_ground) (G := G) hWX
  rcases le_or_gt (presentedSubsetsAt e A (insert e W)).ncard 1 with hle | hlt
  · have hno : (G.induce {u | u.1 ∈ presentedSubsetsAt e A (insert e W)}).edgeSet = ∅ :=
      eq_empty_of_forall_notMem fun a ha ↦ Sym2.ind (fun u v ha ↦ by
        have h2 : 2 ≤ (presentedSubsetsAt e A (insert e W)).ncard := (ncard_pair fun h ↦
          ha.ne (Subtype.ext h)).symm ▸ ncard_le_ncard (pair_subset u.2 v.2)
            (toFinite _); omega) a ha
    rw [masonAlpha_deleteElem_eq_ncard_of_le_one hA hr he hG hW hacyc hle, ← hnc, hno]
    have hset : {i | i ∈ presentedSubsets A W ∧ A i = W} = {i ∈ presentedSubsets A X | A i = W} :=
      by ext i; exact ⟨fun h ↦ ⟨mem_presentedSubsets_iff.mpr (h.2.trans_subset hWX), h.2⟩,
        fun h ↦ ⟨mem_presentedSubsets_iff.mpr h.2.subset, h.2⟩⟩
    rw [hset]; simp
  · have hI0 : {i ∈ presentedSubsets A X | A i = W} = ∅ := eq_empty_of_forall_notMem fun i ⟨_, hi⟩ ↦
      by
        obtain ⟨j, hj⟩ := (ncard_pos (toFinite _)).mp (Nat.zero_lt_of_lt hlt)
        have he_cl := mem_closure_of_nonempty_presentedSubsetsAt hA.isPresentation hr he
          ((hi ▸ hWX).trans hXE') ⟨j, hi ▸ hj.1, hj.2⟩
        exact (hXE' (hWX (hi ▸ ((hA_cf i).isFlat.closure ▸ he_cl)))).2 rfl
    rw [masonAlpha_deleteElem_eq_ncard_edges_of_one_lt hA hr he hG hW hacyc hlt, hnc, hI0]; simp

private lemma sum_fiber_ncard_le {α β : Type*} {P : Set α} (hP : P.Finite) (S : Finset β)
    (f : α → β) : (∑ W ∈ S, ({x ∈ P | f x = W}.ncard : ℤ)) ≤ (P.ncard : ℤ) := by
  classical
  suffices ∑ W ∈ S, {x ∈ P | f x = W}.ncard ≤ P.ncard by exact_mod_cast this
  rw [ncard_eq_toFinset_card P hP]
  calc ∑ W ∈ S, {x ∈ P | f x = W}.ncard
      = ∑ W ∈ S, (hP.toFinset.filter fun x ↦ f x = W).card :=
        Finset.sum_congr rfl fun W _ ↦ by
          rw [← ncard_coe_finset]; congr 1; ext x; simp [hP.mem_toFinset]
    _ = (S.biUnion fun W ↦ hP.toFinset.filter fun x ↦ f x = W).card :=
        (Finset.card_biUnion fun _ _ _ _ hne ↦ Finset.disjoint_left.mpr fun _ h1 h2 ↦
          hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)).symm
    _ ≤ hP.toFinset.card := Finset.card_le_card fun _ hx ↦
        (Finset.mem_filter.mp (Finset.mem_biUnion.mp hx).choose_spec.2).1

section TreeSufficient

variable {ι α : Type*} [Fintype ι] {M : Matroid α} [M.Finite] {A : ι → Set α}

/-- If `A` is a rank-sized maximal presentation of `M✶` and a tree `G` is `(e, A)`-presenting,
then `M ＼ {e}` is co-transversal. -/
theorem isCotransversalMatroid_deleteElem_of_isTree (hA : IsMaximalPresentation M✶ A)
    (hr : Fintype.card ι = M✶.rank) {e : α} (he : e ∈ M.E)
    {G : SimpleGraph {i : ι // e ∈ A i}} (hG : IsPresentingMap M✶ e A G (Equiv.refl _))
    (hT : G.IsTree) : IsCotransversalMatroid (M ＼ {e}) := by
  rw [isCotransversalMatroid_iff_forall_masonAlpha_nonneg]; intro X hXE
  let hS := finite_setOf_isCyclicFlat_ssubset (M ＼ {e}) X
  let UX : Set {i : ι // e ∈ A i} := {u | u.1 ∈ presentedSubsetsAt e A (insert e X)}
  let edgeSetX : Set (Sym2 {i : ι // e ∈ A i}) := Sym2.map Subtype.val '' (G.induce UX).edgeSet
  have hsum_eq : ∑ W ∈ hS.toFinset, masonAlpha (M ＼ {e}) W =
      (∑ W ∈ hS.toFinset, ({i ∈ presentedSubsets A X | A i = W}.ncard : ℤ)) +
      (∑ W ∈ hS.toFinset, ({b ∈ edgeSetX | deleteElemClosurePair M e A b = W}.ncard : ℤ)) := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun W hW ↦ by
      obtain ⟨hWcf, hWss⟩ := hS.mem_toFinset.mp hW
      exact masonAlpha_deleteElem_eq_fiber_sum hA hr he hG hXE hWcf hWss.subset
        (hT.isAcyclic.induce _)
  have hI_le := sum_fiber_ncard_le (toFinite (presentedSubsets A X)) hS.toFinset A
  have hE_le := sum_fiber_ncard_le (toFinite edgeSetX) hS.toFinset (deleteElemClosurePair M e A)
  have hEX_le : edgeSetX.ncard ≤ (presentedSubsetsAt e A (insert e X)).ncard - 1 := by
    rw [ncard_image_of_injective _ (Sym2.map.injective Subtype.val_injective),
      ← ncard_subtype_presentedSubsetsAt (e := e) (A := A), ← Nat.card_coe_set_eq]
    exact ncard_edgeSet_le_card_sub_one_of_isAcyclic (hT.isAcyclic.induce _)
  have hrk_le := deleteElem_rk_add_presentedSubsets_le hA.isPresentation hr he hXE
  have halpha := masonAlpha_eq_sum_toFinset hXE hS; omega

/-- If `A` is a rank-sized maximal presentation of `M✶` and a tree `G` is `(e, A)`-presenting,
then `contractedClosurePresentation M e A G` is a presentation of `(M ＼ {e})✶`. -/
theorem isPresentation_contractedClosurePresentation_of_isTree (hA : IsMaximalPresentation M✶ A)
    (hr : Fintype.card ι = M✶.rank) {e : α} (he : e ∈ M.E)
    {G : SimpleGraph {i : ι // e ∈ A i}} (hG : IsPresentingMap M✶ e A G (Equiv.refl _))
    (hT : G.IsTree) :
    IsPresentation (M ＼ {e})✶ (contractedClosurePresentation M e A G) := by
  classical
  obtain ⟨C₀, hC₀⟩ :=
    (isCotransversalMatroid_deleteElem_of_isTree hA hr he hG hT).exists_fin_rank_presentation
  let C : Fin (M ＼ {e})✶.rank → Set α := fun k ↦ ((M ＼ {e})✶)✶.closure (C₀ k)
  have hrC : Fintype.card (Fin (M ＼ {e})✶.rank) = (M ＼ {e})✶.rank := Fintype.card_fin _
  have hC : IsMaximalPresentation (M ＼ {e})✶ C := isMaximalPresentation_dual_closure hC₀ hrC
  have hC_cf (k) : (M ＼ {e}).IsCyclicFlat (C k) :=
    Matroid.dual_dual (M ＼ {e}) ▸ hC.isCyclicFlat_dual k
  have hA_cf (i) : M.IsCyclicFlat (A i) := Matroid.dual_dual M ▸ hA.isCyclicFlat_dual i
  have hB_cf : ∀ x, (M ＼ {e}).IsCyclicFlat (contractedClosurePresentation M e A G x) := by
    rintro (⟨a, ha⟩ | ⟨j, hj⟩)
    · exact Sym2.ind (fun u v ha ↦ isCyclicFlat_deleteElem_closure_union hA.isPresentation hr he
        (fun h ↦ ha.ne (Subtype.ext h)) u.2 v.2) a ha
    · exact isCyclicFlat_deleteElem_of_isCyclicFlat (hA_cf j) hj
  have hfib_eq (F : Set α) :
      {x | contractedClosurePresentation M e A G x = F}.ncard = {k | C k = F}.ncard := by
    by_cases hF : (M ＼ {e}).IsCyclicFlat F
    · have hC_card := ncard_eq_masonAlpha_of_isMaximalPresentation hC hrC hF
      have hFE : F ⊆ M.E \ {e} := by simpa [Matroid.delete_ground] using hF.subset_ground
      have hB_split := ncard_sum_split (P := fun x ↦ contractedClosurePresentation M e A G x = F)
      have hJ_card : {j : {j : ι // e ∉ A j} | A j.1 = F}.ncard =
          {i ∈ presentedSubsets A (M.E \ {e}) | A i = F}.ncard := by
        rw [← ncard_image_of_injective _ Subtype.val_injective]; congr 1; ext i
        simp only [mem_image, mem_ofPred_eq, Subtype.exists, mem_presentedSubsets_iff]
        exact ⟨fun ⟨_, _, hEq, rfl⟩ ↦ ⟨hEq ▸ hFE, hEq⟩,
          fun ⟨_, hEq⟩ ↦ ⟨i, hEq ▸ fun h ↦ (hFE h).2 rfl, hEq, rfl⟩⟩
      have hU_eq : {u : {i : ι // e ∈ A i} | u.1 ∈ presentedSubsetsAt e A (insert e (M.E \ {e}))} =
          univ := eq_univ_of_forall fun u ↦ ⟨fun x hx ↦ (eq_or_ne x e).elim (fun h ↦ by simp [h])
        fun h ↦ mem_insert_of_mem e ⟨(hA_cf u.1).subset_ground hx, h⟩, u.2⟩
      have hE_card : {a : G.edgeSet | deleteElemClosurePair M e A a.1 = F}.ncard =
          {b ∈ Sym2.map Subtype.val '' (G.induce {u : {i : ι // e ∈ A i} |
              u.1 ∈ presentedSubsetsAt e A (insert e (M.E \ {e}))}).edgeSet |
            deleteElemClosurePair M e A b = F}.ncard := by
        rw [hU_eq, ← ncard_image_of_injective _ Subtype.val_injective]; congr 1; ext b
        simp only [mem_image, mem_ofPred_eq, Subtype.exists, exists_and_right, exists_eq_right]
        refine ⟨fun ⟨hb, hcl⟩ ↦ Sym2.ind (fun u v hb hcl ↦
          ⟨⟨s(⟨u, trivial⟩, ⟨v, trivial⟩), hb, by simp⟩, hcl⟩) b hb hcl, ?_⟩
        rintro ⟨⟨a, ha, rfl⟩, hcl⟩; exact Sym2.ind (fun _ _ ha hcl ↦ ⟨ha, hcl⟩) a ha hcl
      have halpha := masonAlpha_deleteElem_eq_fiber_sum hA hr he hG
        (by rw [Matroid.delete_ground] : M.E \ {e} ⊆ (M ＼ {e}).E) hF hFE (hT.isAcyclic.induce _)
      simp only [contractedClosurePresentation_inl, contractedClosurePresentation_inr] at hB_split
      omega
    · rw [show {x | contractedClosurePresentation M e A G x = F} = ∅ from
          eq_empty_of_forall_notMem fun x hx ↦ hF (hx ▸ hB_cf x),
        show {k | C k = F} = ∅ from eq_empty_of_forall_notMem fun k hk ↦ hF (hk ▸ hC_cf k)]
      simp
  obtain ⟨σ, hσ⟩ := fiberwise_equiv_of_ncard_eq hfib_eq
  exact (show contractedClosurePresentation M e A G = C ∘ σ from
    funext fun x ↦ (hσ x).symm) ▸ hC.isPresentation.reindex σ

end TreeSufficient


private lemma exists_adj_of_reachable_ne {V : Type*} {G : SimpleGraph V} {u v : V}
    (h : G.Reachable u v) (hne : u ≠ v) : ∃ z, G.Adj u z := by
  obtain ⟨w⟩ := h; cases w with
  | nil => exact (hne rfl).elim
  | cons hadj _ => exact ⟨_, hadj⟩


/-! ### 3. Fixed-Map Characterization of Minimal Presenting Graphs -/

/-- A graph `G` on `{i : ι // e ∈ A i}` is a minimal `(e, A)`-presenting graph (under all
bijections) if and only if no edge of `G` can be deleted while keeping `Equiv.refl _` presenting. -/
theorem isMinimalPresentingGraph_iff_fixedMap {ι α : Type*} [Finite ι] {M : Matroid α}
    {e : α} {A : ι → Set α} (hAE : ∀ i, A i ⊆ M.E)
    {G : SimpleGraph {i : ι // e ∈ A i}} (hG : IsPresentingMap M e A G (Equiv.refl _)) :
    IsMinimalPresentingGraph M e A G ↔
      ∀ a ∈ G.edgeSet, ¬ IsPresentingMap M e A (G.deleteEdges {a}) (Equiv.refl _) := by
  classical
  refine ⟨fun hmin a ha hmap ↦ hmin.2 a ha ⟨Equiv.refl _, hmap⟩, fun hfix ↦ ⟨⟨Equiv.refl _, hG⟩,
    ?_⟩⟩
  let V := {i : ι // e ∈ A i}
  let cl (S : Set V) : Set V := {u : V | A u.1 ⊆ M✶.closure (⋃ v ∈ S, A v.1)}
  let ℒ : Set (Set V) := {S : Set V | cl S = S ∧ S.Nonempty}
  have hsub_cl (S : Set V) : S ⊆ cl S := fun v hv ↦
    (subset_biUnion_of_mem (u := fun w : V ↦ A w.1) hv).trans
      (M✶.subset_closure _ (iUnion₂_subset fun w _ ↦ by simpa using hAE w.1))
  have hcl_mono : Monotone cl := fun _ _ hST _ hu ↦
    hu.trans (M✶.closure_subset_closure (biUnion_subset_biUnion_left hST))
  have hcl_idem (S : Set V) : cl (cl S) = cl S := Subset.antisymm (fun _ hu ↦ hu.trans <| by
    have h1 : M✶.closure (⋃ v ∈ cl S, A v.1) ⊆ M✶.closure (⋃ v ∈ S, A v.1) := by
      rw [← M✶.closure_closure (⋃ v ∈ S, A v.1)]
      exact M✶.closure_subset_closure (iUnion₂_subset fun _ hv ↦ hv)
    exact h1) (hsub_cl _)
  have hcl_pair (u v : V) : cl {u, v} = {w : V | A w.1 ⊆ M✶.closure (A u.1 ∪ A v.1)} := by
    ext w; simp [cl]
  have hconn_L (H : SimpleGraph V) (hH : IsPresentingMap M e A H (Equiv.refl _))
      (S : Set V) (hS : S ∈ ℒ) : (H.induce S).Connected := by
    have hpre := IsPresentingMap.preconnected_induce_of_isFlat (M := M✶)
      (by rwa [Matroid.dual_dual]) (M✶.isFlat_closure (⋃ v ∈ S, A v.1))
    dsimp only [Equiv.refl_apply] at hpre
    have hEq : {u : V | u.1 ∈ presentedSubsetsAt e A (M✶.closure (⋃ v ∈ S, A v.1))} = S := by
      conv_rhs => rw [← hS.1]
      ext u; exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, u.2⟩⟩
    rw [hEq] at hpre; have : Nonempty S := hS.2.to_subtype; exact ⟨hpre⟩
  let clEdge : Sym2 V → Set V := Sym2.lift ⟨fun u v ↦ cl {u, v}, fun _ _ ↦ by simp [pair_comm]⟩
  have hclEdge_mem (a : Sym2 V) : clEdge a ∈ ℒ :=
    Sym2.ind (fun u _ ↦ ⟨hcl_idem _, ⟨u, hsub_cl _ (by simp)⟩⟩) a
  have hclEdge_sub {u v : V} {S : Set V} (hS : S ∈ ℒ) : clEdge s(u, v) ⊆ S ↔ u ∈ S ∧ v ∈ S :=
    ⟨fun h ↦ ⟨h (hsub_cl _ (by simp)), h (hsub_cl _ (by simp))⟩,
      fun ⟨hu, hv⟩ ↦ (hcl_mono (pair_subset hu hv)).trans_eq hS.1⟩
  let R (S : Set V) (x y : S) : Prop := ∃ T ∈ ℒ, T ⊂ S ∧ x.1 ∈ T ∧ y.1 ∈ T
  let Gq (H : SimpleGraph V) (S : Set V) : SimpleGraph (Quot (R S)) :=
    { Adj := fun p q ↦ p ≠ q ∧ ∃ u v : S, Quot.mk (R S) u = p ∧ Quot.mk (R S) v = q ∧ H.Adj u.1 v.1
      symm := ⟨fun _ _ ⟨hne, u, v, hu, hv, hadj⟩ ↦ ⟨hne.symm, v, u, hv, hu, hadj.symm⟩⟩
      loopless := ⟨fun _ ⟨h, _⟩ ↦ h rfl⟩ }
  have hGq_conn (H : SimpleGraph V) (hH : IsPresentingMap M e A H (Equiv.refl _))
      (S : Set V) (hS : S ∈ ℒ) : (Gq H S).Connected := by
    have : Nonempty (Quot (R S)) := hS.2.elim fun x hx ↦ ⟨Quot.mk (R S) ⟨x, hx⟩⟩
    refine SimpleGraph.Connected.mk fun p q ↦ ?_
    obtain ⟨u, rfl⟩ := Quot.exists_rep p; obtain ⟨v, rfl⟩ := Quot.exists_rep q
    obtain ⟨w⟩ := (hconn_L H hH S hS).preconnected u v
    induction w with
    | nil => exact .rfl
    | @cons a b _ hab _ ih =>
      rcases eq_or_ne (Quot.mk (R S) a) (Quot.mk (R S) b) with heq | hne
      · exact heq ▸ ih
      · exact (show (Gq H S).Adj _ _ from ⟨hne, a, b, rfl, rfl, hab⟩).reachable.trans ih
  have hE_ind_card (H : SimpleGraph V) (S : Set V) (hS : S ∈ ℒ) :
      {b ∈ (H.induce S).edgeSet | clEdge (Sym2.map Subtype.val b) = S}.ncard =
        {a ∈ H.edgeSet | clEdge a = S}.ncard := by
    rw [← ncard_image_of_injective _ (Sym2.map.injective Subtype.val_injective)]
    congr 1; ext a; simp only [mem_image, mem_ofPred_eq]
    exact ⟨fun ⟨b, ⟨hb, hcl⟩, hEq⟩ ↦ ⟨Sym2.ind (fun _ _ hb hEq ↦ hEq ▸ hb) b hb hEq, hEq ▸ hcl⟩,
      fun ⟨ha, hcl⟩ ↦ Sym2.ind (fun u v ha hcl ↦
        have huv := (hclEdge_sub hS).mp hcl.subset
        ⟨s(⟨u, huv.1⟩, ⟨v, huv.2⟩), ⟨ha, hcl⟩, rfl⟩) a ha hcl⟩
  have hGq_edge_sub (H : SimpleGraph V) (S : Set V) (hS : S ∈ ℒ) :
      (Gq H S).edgeSet ⊆ Sym2.map (Quot.mk (R S)) ''
        {b ∈ (H.induce S).edgeSet | clEdge (Sym2.map Subtype.val b) = S} := by
    intro a ha; induction a using Sym2.ind with | h p q =>
      obtain ⟨hne, u, v, rfl, rfl, hadj⟩ := ha
      exact ⟨s(u, v), ⟨hadj, by_contra fun hneS ↦ hne (Quot.sound ⟨clEdge s(u.1, v.1),
        hclEdge_mem _, ssubset_iff_subset_ne.mpr ⟨(hclEdge_sub hS).mpr ⟨u.2, v.2⟩, hneS⟩,
        hsub_cl _ (by simp), hsub_cl _ (by simp)⟩)⟩, rfl⟩
  have hL_fin : ℒ.Finite := toFinite ℒ
  have hpart (H : SimpleGraph V) : H.edgeSet.ncard =
      ∑ S ∈ hL_fin.toFinset, {a ∈ H.edgeSet | clEdge a = S}.ncard := by
    rw [ncard_eq_toFinset_card _ (toFinite H.edgeSet), Finset.card_eq_sum_card_fiberwise
      (f := clEdge) (t := hL_fin.toFinset) fun a _ ↦ hL_fin.mem_toFinset.mpr (hclEdge_mem a)]
    exact Finset.sum_congr rfl fun S _ ↦ by rw [← ncard_coe_finset]; congr 1; ext a; simp
  have hlb (H : SimpleGraph V) (hH : IsPresentingMap M e A H (Equiv.refl _)) :
      ∑ S ∈ hL_fin.toFinset, (Nat.card (Quot (R S)) - 1) ≤ H.edgeSet.ncard := by
    rw [hpart H]; refine Finset.sum_le_sum fun S hSm ↦ ?_
    have hS : S ∈ ℒ := hL_fin.mem_toFinset.mp hSm
    have : Finite (Quot (R S)) := Finite.of_surjective _ Quot.exists_rep
    have h1 := (hGq_conn H hH S hS).card_vert_le_card_edgeSet_add_one
    rw [Nat.card_coe_set_eq] at h1
    have h2 : (Gq H S).edgeSet.ncard ≤ {a ∈ H.edgeSet | clEdge a = S}.ncard := by
      rw [← hE_ind_card H S hS]
      exact (ncard_le_ncard (hGq_edge_sub H S hS) (toFinite _)).trans (ncard_image_le (toFinite _))
    omega
  have hlift {S : Set V} (hS : S ∈ ℒ) {u v : S} (hadj : G.Adj u.1 v.1)
      (hcl : clEdge s(u.1, v.1) = S)
      (hreach : (Gq (G.deleteEdges {s(u.1, v.1)}) S).Reachable
        (Quot.mk (R S) u) (Quot.mk (R S) v)) : False := by
    let G' := G.deleteEdges {s(u.1, v.1)}
    let f : Quot (R S) → (G'.induce S).ConnectedComponent :=
      Quot.lift (G'.induce S).connectedComponentMk fun x y ⟨T, hT, hTss, hxT, hyT⟩ ↦ by
        have hT_conn : (G'.induce T).Connected :=
          deleteEdges_induce_eq_of_not_both (G := G)
            (fun h ↦ hTss.not_ge (hcl ▸ (hclEdge_sub hT).mpr h)) ▸ hconn_L G hG T hT
        let inc : G'.induce T →g G'.induce S := ⟨fun w ↦ ⟨w.1, hTss.subset w.2⟩, fun hw ↦ hw⟩
        exact SimpleGraph.ConnectedComponent.eq.mpr <|
          (hT_conn.preconnected ⟨x.1, hxT⟩ ⟨y.1, hyT⟩).map inc
    have hf_reach : ∀ {p q : Quot (R S)}, (Gq G' S).Reachable p q → f p = f q := by
      intro p q ⟨w⟩; induction w with
      | nil => rfl
      | @cons p q r hpq _ ih =>
        obtain ⟨_, x, y, rfl, rfl, hxy⟩ := hpq
        exact (SimpleGraph.ConnectedComponent.eq.mpr
          (show (G'.induce S).Adj x y from hxy).reachable).trans ih
    have hreachS := SimpleGraph.ConnectedComponent.exact (hf_reach hreach)
    refine hfix s(u.1, v.1) hadj fun v₁ v₂ _ ↦ ?_
    let U := cl {v₁, v₂}; have hU : U ∈ ℒ := ⟨hcl_idem _, ⟨v₁, hsub_cl _ (by simp)⟩⟩
    change (G'.induce {w : V | A w.1 ⊆ M✶.closure (A v₁.1 ∪ A v₂.1)}).Connected; rw [← hcl_pair]
    by_cases huvU : u.1 ∈ U ∧ v.1 ∈ U
    · have hSU : S ⊆ U := hcl ▸ (hclEdge_sub hU).mpr huvU
      have hG'U := deleteEdges_induce_eq_deleteEdges (G := G) huvU.1 huvU.2
      let hhom : G'.induce S →g (G.induce U).deleteEdges {s(⟨u.1, huvU.1⟩, ⟨v.1, huvU.2⟩)} :=
        ⟨fun w ↦ ⟨w.1, hSU w.2⟩, fun hab ↦ hG'U ▸ hab⟩
      have hU_conn := hconn_L G hG U hU; have : Nonempty U := hU_conn.nonempty; rw [hG'U]
      exact hU_conn.preconnected.connected_deleteEdges_of_not_isBridge fun hb ↦
        (SimpleGraph.isBridge_iff.mp hb) (hreachS.map hhom)
    · rw [deleteEdges_induce_eq_of_not_both huvU]; exact hconn_L G hG U hU
  have hub : G.edgeSet.ncard ≤ ∑ S ∈ hL_fin.toFinset, (Nat.card (Quot (R S)) - 1) := by
    rw [hpart G]; refine Finset.sum_le_sum fun S hSm ↦ ?_
    have hS : S ∈ ℒ := hL_fin.mem_toFinset.mp hSm
    have : Finite (Quot (R S)) := Finite.of_surjective _ Quot.exists_rep
    let E_ind := {b ∈ (G.induce S).edgeSet | clEdge (Sym2.map Subtype.val b) = S}
    have himg : Sym2.map (Quot.mk (R S)) '' E_ind = (Gq G S).edgeSet := Subset.antisymm
      (fun _ ⟨b, ⟨hb, hcl⟩, hbEq⟩ ↦ hbEq ▸ Sym2.ind (fun u v hb hcl ↦ ⟨fun heq ↦ hlift hS hb hcl
        (by change Quot.mk (R S) u =
          Quot.mk (R S) v at heq; rw [heq]), u, v, rfl, rfl, hb⟩) b hb hcl)
      (hGq_edge_sub G S hS)
    have hinj : InjOn (Sym2.map (Quot.mk (R S))) E_ind := fun b₁ ⟨hb₁, hcl₁⟩ b₂ ⟨hb₂, _⟩ hEq ↦ by
      by_contra hne; induction b₁ using Sym2.ind with | h u₁ v₁ =>
        induction b₂ using Sym2.ind with | h u₂ v₂ =>
          have hqne : Quot.mk (R S) u₁ ≠ Quot.mk (R S) v₁ := fun h ↦ hlift hS hb₁ hcl₁ (by rw [h])
          have hadj2 : (G.deleteEdges {s(u₁.1, v₁.1)}).Adj u₂.1 v₂.1 :=
            SimpleGraph.deleteEdges_adj.mpr ⟨hb₂,
              fun h ↦ hne (Sym2.map.injective Subtype.val_injective h.symm)⟩
          rcases Sym2.eq_iff.mp hEq with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · exact hlift hS hb₁ hcl₁ (show (Gq _ S).Adj _ _ from ⟨hqne, u₂, v₂, h1.symm, h2.symm,
            hadj2⟩).reachable
          · exact hlift hS hb₁ hcl₁ (show (Gq _ S).Adj _ _ from ⟨hqne, v₂, u₂, h1.symm, h2.symm,
            hadj2.symm⟩).reachable
    have hacyc : (Gq G S).IsAcyclic :=
      SimpleGraph.isAcyclic_iff_forall_adj_isBridge.mpr fun p q hpq ↦ by
      by_contra hnb
      have hreach_q : ((Gq G S).deleteEdges {s(p, q)}).Reachable p q := by
        by_contra hnr; exact hnb (SimpleGraph.isBridge_iff.mpr hnr)
      obtain ⟨b, ⟨hb, hcl⟩, hbEq⟩ := hGq_edge_sub G S hS (show s(p, q) ∈ (Gq G S).edgeSet from hpq)
      exact Sym2.ind (fun u v hb hcl hbEq ↦ by
        have hle : (Gq G S).deleteEdges {s(p, q)} ≤ Gq (G.deleteEdges {s(u.1, v.1)}) S := by
          intro _ _ hrt
          obtain ⟨⟨hrt_ne, x, y, rfl, rfl, hxy⟩, hne_pq⟩ := SimpleGraph.deleteEdges_adj.mp hrt
          refine ⟨hrt_ne, x, y, rfl, rfl, SimpleGraph.deleteEdges_adj.mpr ⟨hxy,
            fun heq ↦ hne_pq ?_⟩⟩
          rw [← hbEq]; rcases Sym2.eq_iff.mp heq with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · simp [Subtype.ext h1, Subtype.ext h2]
          · simp [Subtype.ext h1, Subtype.ext h2, Sym2.eq_swap]
        rcases Sym2.eq_iff.mp hbEq with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact hlift hS hb hcl (h1 ▸ h2 ▸ hreach_q.mono hle)
        · exact hlift hS hb hcl (h1 ▸ h2 ▸ (hreach_q.mono hle).symm)) b hb hcl hbEq
    have hfin := toFinite E_ind
    have hcard_eq : (Sym2.map (Quot.mk (R S)) '' E_ind).ncard = E_ind.ncard := by
      rw [ncard_eq_toFinset_card _ (hfin.image _), ncard_eq_toFinset_card _ hfin,
        show (hfin.image (Sym2.map (Quot.mk (R S)))).toFinset =
          hfin.toFinset.image (Sym2.map (Quot.mk (R S))) by ext x; simp,
        Finset.card_image_of_injOn (by simpa using hinj)]
    rw [← hE_ind_card G S hS, ← hcard_eq, himg]
    exact ncard_edgeSet_le_card_sub_one_of_isAcyclic hacyc
  intro a ha ⟨φ, hφ⟩
  let H : SimpleGraph V := SimpleGraph.comap φ.symm (G.deleteEdges {a})
  let hiso : G.deleteEdges {a} ≃g H := ⟨φ, fun {_ _} ↦ by simp [H]⟩
  have hH_map : IsPresentingMap M e A H (Equiv.refl _) := by
    have h := hφ.iso hiso
    rwa [show hiso.symm.toEquiv.trans φ = Equiv.refl _ from Equiv.symm_trans_self φ] at h
  have hH_card : H.edgeSet.ncard = (G.deleteEdges {a}).edgeSet.ncard := by
    rw [← Nat.card_coe_set_eq, ← Nat.card_coe_set_eq]
    exact Nat.card_congr (comapEdgeEquiv (G.deleteEdges {a}) φ)
  have hlb' := hlb H hH_map
  have hdel : (G.deleteEdges {a}).edgeSet.ncard + 1 = G.edgeSet.ncard := by
    rw [SimpleGraph.edgeSet_deleteEdges]; exact ncard_sdiff_singleton_add_one ha (toFinite _)
  omega


/-! ### 4. Extension of Presentations (Lemma 3.6) -/

section ExtendPresentation

/-- If `e ∈ M.closure (A i)`, then there exists `j ∈ presentedSubsetsAt e A (M.closure (A i))`. -/
theorem exists_mem_presentedSubsetsAt_closure {ι α : Type*} [Fintype ι] {M : Matroid α}
    [M.Finite] {A : ι → Set α} (hA : IsPresentation M✶ A) (hr : Fintype.card ι = M✶.rank)
    {e : α} {i : ι} (he_mem : e ∈ M.closure (A i)) :
    ∃ j : ι, j ∈ presentedSubsetsAt e A (M.closure (A i)) := by
  have hcf : M.IsCyclicFlat (M.closure (A i)) :=
    Matroid.dual_dual M ▸ (isMaximalPresentation_dual_closure hA hr).isCyclicFlat_dual i
  rw [eq_biUnion_presentedSubsets_of_isCyclicFlat hA hcf, mem_iUnion₂] at he_mem
  obtain ⟨j, hj, hej⟩ := he_mem; exact ⟨j, mem_presentedSubsets_iff.mp hj, hej⟩

private lemma isPresentation_update_dual_closure {ι α : Type*} [Finite ι] [DecidableEq ι]
    {M : Matroid α} [M.Finite] {A : ι → Set α} (hA : IsPresentation M✶ A) (i : ι) :
    IsPresentation M✶ (Function.update A i (M.closure (A i))) :=
  hA.update (by simpa using M.closure_subset_ground (A i)) (by simp [Matroid.dual_dual])
    fun _ _ hclB hnot ↦ (hnot ((M.subset_closure (A i) (by simpa using hA.subset_ground i)).trans
      hclB)).elim

private def updateEquivOfNotMem {ι α : Type*} [DecidableEq ι] {M : Matroid α} {A : ι → Set α}
    (hAE : ∀ k, A k ⊆ M.E) {e : α} {i : ι} (hnot : e ∉ M.closure (A i) \ A i) :
    {k : ι // e ∈ A k} ≃ {k : ι // e ∈ Function.update A i (M.closure (A i)) k} where
  toFun u := ⟨u.1, by
    simp only [Function.update_apply]; split_ifs with h
    · exact M.subset_closure (A i) (hAE i) (h ▸ u.2)
    · exact u.2⟩
  invFun u := ⟨u.1, by
    have hu := u.2; simp only [Function.update_apply] at hu; split_ifs at hu with h
    · rw [h]; by_contra hna; exact hnot ⟨hu, hna⟩
    · exact hu⟩
  left_inv _ := rfl
  right_inv _ := rfl

private lemma extendPresentation_isPresentingMap_iff_of_not_mem {ι α V : Type*} [Finite ι]
    [DecidableEq ι] {M : Matroid α} {A : ι → Set α} (hA : IsPresentation M✶ A) {e : α} {i : ι}
    (hnot : e ∉ M.closure (A i) \ A i) (G : SimpleGraph V) (φ : V ≃ {k : ι // e ∈ A k}) :
    IsPresentingMap M✶ e A G φ ↔
      IsPresentingMap M✶ e (Function.update A i (M.closure (A i))) G
        (φ.trans (updateEquivOfNotMem (fun k ↦ by simpa using hA.subset_ground k) hnot)) := by
  let A' := Function.update A i (M.closure (A i))
  let eV := updateEquivOfNotMem (M := M) (fun k ↦ by simpa using hA.subset_ground k) hnot
  have hsubA (k : ι) : A k ⊆ A' k := by
    simp only [A', Function.update_apply]; split_ifs with h
    · subst h; exact M.subset_closure (A k) (by simpa using hA.subset_ground k)
    · exact Subset.rfl
  have hA'_cl (k : ι) : A' k ⊆ M.closure (A k) := by
    simp only [A', Function.update_apply]; split_ifs with h
    · subst h; exact Subset.rfl
    · exact M.subset_closure (A k) (by simpa using hA.subset_ground k)
  have hpair (a b : ι) : M.closure (A' a ∪ A' b) = M.closure (A a ∪ A b) :=
    Subset.antisymm (by
      rw [← M.closure_closure (A a ∪ A b)]
      exact M.closure_subset_closure (union_subset
        ((hA'_cl a).trans (M.closure_subset_closure subset_union_left))
        ((hA'_cl b).trans (M.closure_subset_closure subset_union_right))))
      (M.closure_subset_closure (union_subset_union (hsubA a) (hsubA b)))
  have hset (v₁ v₂ : V) :
      {u : V | A (φ u).1 ⊆ (M✶)✶.closure (A (φ v₁).1 ∪ A (φ v₂).1)} =
      {u : V | A' (eV (φ u)).1 ⊆ (M✶)✶.closure (A' (eV (φ v₁)).1 ∪ A' (eV (φ v₂)).1)} := by
    ext u; simp only [mem_ofPred_eq, Matroid.dual_dual, show (eV (φ u)).1 = (φ u).1 from rfl,
      show (eV (φ v₁)).1 = (φ v₁).1 from rfl, show (eV (φ v₂)).1 = (φ v₂).1 from rfl, hpair]
    exact ⟨fun h ↦ (hA'_cl _).trans ((M.closure_subset_closure h).trans_eq (M.closure_closure _)),
      fun h ↦ (hsubA _).trans h⟩
  exact ⟨fun h v₁ v₂ hne ↦ hset v₁ v₂ ▸ h hne, fun h v₁ v₂ hne ↦ (hset v₁ v₂).symm ▸ h hne⟩

/-- Replacing `A i` with `M.closure (A i)` when `e ∉ M.closure (A i) \ A i` preserves minimal
presenting graphs. -/
theorem extendPresentation_isMinimalPresentingGraph_of_not_mem {ι α V : Type*} [Finite ι]
    [DecidableEq ι] {M : Matroid α} {A : ι → Set α} (hA : IsPresentation M✶ A) {e : α} {i : ι}
    (hnot : e ∉ M.closure (A i) \ A i) {G : SimpleGraph V}
    (hmin : IsMinimalPresentingGraph M✶ e A G) :
    IsMinimalPresentingGraph M✶ e (Function.update A i (M.closure (A i))) G := by
  let eV := updateEquivOfNotMem (M := M) (fun k ↦ by simpa using hA.subset_ground k) hnot
  have hiff (H : SimpleGraph V) :
      IsPresentingGraph M✶ e A H ↔
        IsPresentingGraph M✶ e (Function.update A i (M.closure (A i))) H :=
    ⟨fun ⟨φ, hφ⟩ ↦ ⟨φ.trans eV, (extendPresentation_isPresentingMap_iff_of_not_mem hA hnot H φ).mp
      hφ⟩, fun ⟨φ, hφ⟩ ↦ ⟨φ.trans eV.symm, (extendPresentation_isPresentingMap_iff_of_not_mem hA
        hnot H (φ.trans eV.symm)).mpr (by simpa [Equiv.trans_assoc, eV] using hφ)⟩⟩
  exact ⟨(hiff G).mp hmin.1, fun a ha hdel ↦ hmin.2 a ha ((hiff _).mpr hdel)⟩

/-- Graph obtained from `G` on `{k // e ∈ A k}` by adding vertex `i` with a single edge to `j`. -/
@[expose]
def extendGraph {ι α : Type*} [DecidableEq ι] (M : Matroid α) (e : α) (A : ι → Set α)
    (i j : ι) (G : SimpleGraph {k : ι // e ∈ A k}) :
    SimpleGraph {k : ι // e ∈ Function.update A i (M.closure (A i)) k} where
  Adj u v := u ≠ v ∧
    ((∃ (hu : e ∈ A u.1) (hv : e ∈ A v.1), G.Adj ⟨u.1, hu⟩ ⟨v.1, hv⟩) ∨
      (u.1 = i ∧ v.1 = j) ∨ (u.1 = j ∧ v.1 = i))
  symm := ⟨fun _ _ ⟨hne, h⟩ ↦ ⟨hne.symm, by
    rcases h with ⟨hu, hv, hadj⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
    exacts [Or.inl ⟨hv, hu, hadj.symm⟩, Or.inr (Or.inr ⟨h2, h1⟩), Or.inr (Or.inl ⟨h2, h1⟩)]⟩⟩
  loopless := ⟨fun _ ⟨h, _⟩ ↦ h rfl⟩

private def extendEmb {ι α : Type*} [DecidableEq ι] {M : Matroid α} {e : α} {A : ι → Set α}
    (hAE : ∀ k, A k ⊆ M.E) (i : ι) (u : {k : ι // e ∈ A k}) :
    {k : ι // e ∈ Function.update A i (M.closure (A i)) k} :=
  ⟨u.1, by
    simp only [Function.update_apply]; split_ifs with h
    · exact M.subset_closure (A i) (hAE i) (h ▸ u.2)
    · exact u.2⟩

private def extendRetract {ι α : Type*} [DecidableEq ι] {M : Matroid α} {e : α} {A : ι → Set α}
    {i j : ι} (hej : e ∈ A j) (w : {k : ι // e ∈ Function.update A i (M.closure (A i)) k}) :
    {k : ι // e ∈ A k} :=
  if h : w.1 = i then ⟨j, hej⟩ else ⟨w.1, by have hw := w.2; rwa [Function.update_of_ne h] at hw⟩

private lemma extendGraph_adj_retract {ι α : Type*} [DecidableEq ι] {M : Matroid α} {e : α}
    {A : ι → Set α} {i j : ι} (hni : e ∉ A i) (hej : e ∈ A j)
    {G : SimpleGraph {k : ι // e ∈ A k}}
    {u v : {k : ι // e ∈ Function.update A i (M.closure (A i)) k}}
    (hadj : (extendGraph M e A i j G).Adj u v)
    (hne_r : extendRetract (M := M) (i := i) hej u ≠ extendRetract (M := M) (i := i) hej v) :
    u.1 ≠ i ∧ v.1 ≠ i ∧ G.Adj (extendRetract hej u) (extendRetract hej v) := by
  have hji : j ≠ i := fun h ↦ hni (h ▸ hej)
  rcases hadj.2 with ⟨hu, hv, hGuv⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
  · have hui : u.1 ≠ i := fun h ↦ hni (h ▸ hu); have hvi : v.1 ≠ i := fun h ↦ hni (h ▸ hv)
    exact ⟨hui, hvi, by
      rw [show extendRetract (M := M) (i := i) hej u = ⟨u.1, hu⟩ from
          Subtype.ext (by simp [extendRetract, hui]),
        show extendRetract (M := M) (i := i) hej v = ⟨v.1, hv⟩ from
          Subtype.ext (by simp [extendRetract, hvi])]; exact hGuv⟩
  · exact (hne_r (Subtype.ext (by simp [extendRetract, h1, h2, hji]))).elim
  · exact (hne_r (Subtype.ext (by simp [extendRetract, h1, h2, hji]))).elim

private lemma extendGraph_ne_retract {ι α : Type*} [DecidableEq ι] {M : Matroid α} {e : α}
    {A : ι → Set α} {i j : ι} (hni : e ∉ A i) (hej : e ∈ A j)
    {G : SimpleGraph {k : ι // e ∈ A k}}
    {u v : {k : ι // e ∈ Function.update A i (M.closure (A i)) k}}
    (ha : (extendGraph M e A i j G).Adj u v) (hne : ¬ (u.1 = i ∧ v.1 = j ∨ u.1 = j ∧ v.1 = i)) :
    extendRetract (M := M) (i := i) hej u ≠ extendRetract (M := M) (i := i) hej v := by
  have hji : j ≠ i := fun h ↦ hni (h ▸ hej)
  intro hEq
  by_cases hu : u.1 = i
  · rcases ha.2 with ⟨hi', _, _⟩ | ⟨_, h2⟩ | ⟨h1, _⟩
    exacts [hni (hu ▸ hi'), hne (Or.inl ⟨hu, h2⟩), hji (h1.symm.trans hu)]
  · by_cases hv : v.1 = i
    · rcases ha.2 with ⟨_, hi', _⟩ | ⟨h1, _⟩ | ⟨h1, _⟩
      exacts [hni (hv ▸ hi'), hu h1, hne (Or.inr ⟨h1, hv⟩)]
    · exact ha.ne (Subtype.ext <| by simpa [extendRetract, hu, hv] using congrArg Subtype.val hEq)

/-- When `e ∈ M.closure (A i) \ A i` and `j ∈ presentedSubsetsAt e A (M.closure (A i))`,
extending `G` by vertex `i` and the single edge `{i, j}` yields a minimal `(e, A')`-presenting graph
which is a tree if and only if `G` is a tree. -/
theorem extendPresentation_isMinimalPresentingGraph_of_mem {ι α : Type*} [Finite ι]
    [DecidableEq ι] {M : Matroid α} {A : ι → Set α} (hA : IsPresentation M✶ A)
    {e : α} {i j : ι} (hmem : e ∈ M.closure (A i) \ A i)
    (hj : j ∈ presentedSubsetsAt e A (M.closure (A i)))
    {G : SimpleGraph {k : ι // e ∈ A k}} (hG : IsPresentingMap M✶ e A G (Equiv.refl _))
    (hmin : IsMinimalPresentingGraph M✶ e A G) :
    let A' := Function.update A i (M.closure (A i))
    let G' := extendGraph M e A i j G
    IsPresentingMap M✶ e A' G' (Equiv.refl _) ∧
      IsMinimalPresentingGraph M✶ e A' G' ∧
      (G.IsTree ↔ G'.IsTree) := by
  classical
  intro A' G'
  have hAE (k) : A k ⊆ M.E := by simpa using hA.subset_ground k
  have hji : j ≠ i := fun h ↦ hmem.2 (h ▸ hj.2)
  have hA'E (k) : A' k ⊆ M✶.E := by
    simp only [A', Function.update_apply]; split_ifs
    · simpa using M.closure_subset_ground (A i)
    · exact hA.subset_ground k
  let V := {k : ι // e ∈ A k}; let V' := {k : ι // e ∈ A' k}
  let vi : V' := ⟨i, by simp [A', hmem.1]⟩; let vj : V' := extendEmb hAE i ⟨j, hj.2⟩
  let emb : V → V' := extendEmb hAE i; let ρ : V' → V := extendRetract (M := M) (i := i) hj.2
  have hemb_inj : Injective emb := fun _ _ h ↦ Subtype.ext (Subtype.mk.inj h)
  have hemb_ne_vi (u : V) : emb u ≠ vi := fun h ↦ hmem.2 (Subtype.mk.inj h ▸ u.2)
  have hρ_emb (u : V) : ρ (emb u) = u := Subtype.ext (by
    simp [ρ, extendRetract, emb, extendEmb, show u.1 ≠ i from fun h ↦ hmem.2 (h ▸ u.2)])
  have hemb_ρ {w : V'} (hw : w.1 ≠ i) : emb (ρ w) = w :=
    Subtype.ext (by simp [ρ, extendRetract, emb, extendEmb, hw])
  have hvij_adj : G'.Adj vi vj := ⟨fun h ↦ hji (Subtype.mk.inj h).symm, Or.inr (Or.inl ⟨rfl, rfl⟩)⟩
  let hemb_hom : G →g G' := ⟨emb, fun {a b} hab ↦ ⟨fun h ↦ hab.ne (hemb_inj h),
    Or.inl ⟨a.2, b.2, hab⟩⟩⟩
  have hG'_map : IsPresentingMap M✶ e A' G' (Equiv.refl _) := fun {v₁ v₂} _ ↦ by
    let X : Set α := M.closure (A' v₁.1 ∪ A' v₂.1)
    change (G'.induce {w : V' | A' w.1 ⊆ (M✶)✶.closure (A' v₁.1 ∪ A' v₂.1)}).Connected
    rw [Matroid.dual_dual]
    let S' : Set V' := {w : V' | A' w.1 ⊆ X}; let S : Set V := {u : V | A u.1 ⊆ X}
    have hS_pre : (G.induce S).Preconnected := by
      have h := hG.preconnected_induce_of_isFlat (M.isFlat_closure (A' v₁.1 ∪ A' v₂.1))
      dsimp only [Equiv.refl_apply] at h
      rwa [show {u : V | u.1 ∈ presentedSubsetsAt e A X} = S from
        Set.ext fun u ↦ ⟨fun hu ↦ hu.1, fun hu ↦ ⟨hu, u.2⟩⟩] at h
    have hmem_S {u : V} : emb u ∈ S' ↔ u ∈ S := by
      simp [S', S, emb, extendEmb, A', Function.update_of_ne (fun h ↦ hmem.2 (h ▸ u.2) : u.1 ≠ i)]
    let hS_hom : G.induce S →g G'.induce S' :=
      ⟨fun w : S ↦ ⟨emb w.1, hmem_S.mpr w.2⟩, fun hab ↦ hemb_hom.map_rel hab⟩
    have hreach_ne {a b : S'} (ha : a.1.1 ≠ i) (hb : b.1.1 ≠ i) : (G'.induce S').Reachable a b := by
      have haS : ρ a.1 ∈ S := hmem_S.mp (by rw [hemb_ρ ha]; exact a.2)
      have hbS : ρ b.1 ∈ S := hmem_S.mp (by rw [hemb_ρ hb]; exact b.2)
      have hr := (hS_pre ⟨ρ a.1, haS⟩ ⟨ρ b.1, hbS⟩).map hS_hom
      rwa [show hS_hom ⟨ρ a.1, haS⟩ = a from Subtype.ext (hemb_ρ ha),
        show hS_hom ⟨ρ b.1, hbS⟩ = b from Subtype.ext (hemb_ρ hb)] at hr
    have : Nonempty S' := ⟨⟨v₁, subset_union_left.trans (M.subset_closure _
      (union_subset (by simpa using hA'E v₁.1) (by simpa using hA'E v₂.1)))⟩⟩
    refine SimpleGraph.Connected.mk fun a b ↦ ?_
    by_cases hvi : vi ∈ S'
    · have hvjS' : vj ∈ S' := hmem_S.mpr (hj.1.trans (by simpa [S', vi, A'] using hvi))
      have hto_j (x : S') : (G'.induce S').Reachable x ⟨vj, hvjS'⟩ :=
        if hx : x.1.1 = i then (Subtype.ext (Subtype.ext hx) : x = ⟨vi, hvi⟩) ▸
          (show (G'.induce S').Adj ⟨vi, hvi⟩ ⟨vj, hvjS'⟩ from hvij_adj).reachable
        else hreach_ne hx hji
      exact (hto_j a).trans (hto_j b).symm
    · exact hreach_ne (fun h ↦ hvi ((Subtype.ext h : a.1 = vi) ▸ a.2))
        (fun h ↦ hvi ((Subtype.ext h : b.1 = vi) ▸ b.2))
  have hG'_min : IsMinimalPresentingGraph M✶ e A' G' :=
    (isMinimalPresentingGraph_iff_fixedMap hA'E hG'_map).mpr fun a ha hdel ↦
      Sym2.ind (fun u v hadj hdel ↦ by
        by_cases huv_ij : s(u, v) = s(vi, vj)
        · obtain ⟨z, hz⟩ := exists_adj_of_reachable_ne (hdel.preconnected hA'E vi vj) hvij_adj.ne
          obtain ⟨⟨_, hz_adj⟩, hne_e⟩ := SimpleGraph.deleteEdges_adj.mp hz
          rcases hz_adj with ⟨hi', _, _⟩ | ⟨_, hzj⟩ | ⟨hij, _⟩
          · exact hmem.2 hi'
          · exact hne_e (huv_ij ▸ show s(vi, z) = s(vi, vj) by rw [show z =
            vj from Subtype.ext hzj])
          · exact hji hij.symm
        · have hne_ij : ¬ (u.1 = i ∧ v.1 = j ∨ u.1 = j ∧ v.1 = i) := fun h ↦ huv_ij <| by
            rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
            · rw [show u = vi from Subtype.ext h1, show v = vj from Subtype.ext h2]
            · rw [show u = vj from Subtype.ext h1, show v = vi from Subtype.ext h2, Sym2.eq_swap]
          obtain ⟨hu_ne, hv_ne, ha0⟩ :=
            extendGraph_adj_retract hmem.2 hj.2 hadj
              (extendGraph_ne_retract hmem.2 hj.2 hadj hne_ij)
          refine (isMinimalPresentingGraph_iff_fixedMap (fun k ↦ hA.subset_ground k) hG).mp
            hmin s(ρ u, ρ v) ha0 fun x y hxy ↦ ?_
          have hS'_conn := hdel (v₁ := emb x) (v₂ := emb y) fun h ↦ hxy (hemb_inj h)
          dsimp only [Equiv.refl_apply] at hS'_conn
          let X : Set α := M.closure (A x.1 ∪ A y.1)
          have hX_eq : (M✶)✶.closure (A' (emb x).1 ∪ A' (emb y).1) = X := by
            rw [Matroid.dual_dual]; simp [emb, extendEmb, A', X,
              Function.update_of_ne (fun h ↦ hmem.2 (h ▸ x.2) : x.1 ≠ i),
              Function.update_of_ne (fun h ↦ hmem.2 (h ▸ y.2) : y.1 ≠ i)]
          let S : Set V := {w : V | A w.1 ⊆ X}; let S' : Set V' := {w : V' | A' w.1 ⊆ X}
          have hmem_S {w : V} : emb w ∈ S' ↔ w ∈ S := by
            simp [S', S, emb, extendEmb, A',
              Function.update_of_ne (fun h ↦ hmem.2 (h ▸ w.2) : w.1 ≠ i)]
          have hρ_mem {w : V'} (hw : w ∈ S') : ρ w ∈ S := by
            by_cases hwi : w.1 = i
            · simp only [ρ, extendRetract, hwi, ↓reduceDIte, S, mem_ofPred_eq]
              exact hj.1.trans (by simpa [S', hwi, A'] using hw)
            · exact hmem_S.mp (by rw [hemb_ρ hwi]; exact hw)
          change ((G.deleteEdges {s(ρ u, ρ v)}).induce
            {w : V | A w.1 ⊆ (M✶)✶.closure (A x.1 ∪ A y.1)}).Connected
          rw [Matroid.dual_dual]; change ((G.deleteEdges {s(ρ u, ρ v)}).induce S).Connected
          rw [hX_eq] at hS'_conn
          have : Nonempty S := ⟨⟨x, subset_union_left.trans
            (M.subset_closure _ (union_subset (hAE x.1) (hAE y.1)))⟩⟩
          refine SimpleGraph.Connected.mk fun a b ↦ ?_
          obtain ⟨w⟩ := hS'_conn.preconnected ⟨emb a.1, hmem_S.mpr a.2⟩ ⟨emb b.1, hmem_S.mpr b.2⟩
          have hwalk : ∀ {p q : S'}, ((G'.deleteEdges {s(u, v)}).induce S').Walk p q →
              ((G.deleteEdges {s(ρ u, ρ v)}).induce S).Reachable
                ⟨ρ p.1, hρ_mem p.2⟩ ⟨ρ q.1, hρ_mem q.2⟩ := by
            intro p q wpq; induction wpq with
            | nil => exact .rfl
            | @cons p₁ p₂ _ hp _ ih =>
              obtain ⟨hp_adj, hp_ne⟩ := SimpleGraph.deleteEdges_adj.mp hp
              rcases eq_or_ne (ρ p₁.1) (ρ p₂.1) with heq | hne_ρ
              · exact (Subtype.ext heq : (⟨ρ p₁.1, hρ_mem p₁.2⟩ : S) = ⟨ρ p₂.1, hρ_mem p₂.2⟩) ▸ ih
              · obtain ⟨hp1, hp2, hp12⟩ := extendGraph_adj_retract hmem.2 hj.2 hp_adj hne_ρ
                have hp12_ne : s(ρ p₁.1, ρ p₂.1) ≠ s(ρ u, ρ v) := fun heq ↦ hp_ne <| by
                  dsimp only [Function.Embedding.coe_subtype] at hp1 hp2
                  change s(p₁.1, p₂.1) ∈ ({s(u, v)} : Set _)
                  rw [mem_singleton_iff, ← hemb_ρ hp1, ← hemb_ρ hp2]
                  rcases Sym2.eq_iff.mp heq with ⟨h1, h2⟩ | ⟨h1, h2⟩
                  · rw [h1, h2, hemb_ρ hu_ne, hemb_ρ hv_ne]
                  · rw [h1, h2, hemb_ρ hu_ne, hemb_ρ hv_ne, Sym2.eq_swap]
                exact (show ((G.deleteEdges {s(ρ u, ρ v)}).induce S).Adj
                  ⟨ρ p₁.1, hρ_mem p₁.2⟩ ⟨ρ p₂.1, hρ_mem p₂.2⟩ from
                  SimpleGraph.deleteEdges_adj.mpr ⟨hp12, hp12_ne⟩).reachable.trans ih
          have hres := hwalk w
          rwa [show (⟨ρ (emb a.1), hρ_mem (hmem_S.mpr a.2)⟩ : S) = a from Subtype.ext (hρ_emb a.1),
            show (⟨ρ (emb b.1), hρ_mem (hmem_S.mpr b.2)⟩ : S) = b from Subtype.ext (hρ_emb b.1)]
            at hres) a ha hdel
  have htree_iff : G.IsTree ↔ G'.IsTree := by
    have hV_card : Nat.card V' = Nat.card V + 1 := by
      have huniv : (univ : Set V') = insert vi (range emb) := by
        ext w; simp only [mem_univ, mem_insert_iff, mem_range, true_iff]
        exact (eq_or_ne w.1 i).elim (fun h ↦ Or.inl (Subtype.ext h)) fun h ↦ Or.inr ⟨ρ w, hemb_ρ h⟩
      rw [← ncard_univ, huniv, ncard_insert_of_notMem (by rintro ⟨u, hu⟩; exact hemb_ne_vi u hu)
        (toFinite _), ncard_range_of_injective hemb_inj]
    have hE_card : Nat.card G'.edgeSet = Nat.card G.edgeSet + 1 := by
      have hEq : G'.edgeSet = insert s(vi, vj) (Sym2.map emb '' G.edgeSet) := by
        ext a; exact Sym2.ind (fun u v ↦ ⟨fun ⟨_, hadj⟩ ↦ by
          rcases hadj with ⟨hu, hv, hGuv⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
          · exact Or.inr ⟨s(⟨u.1, hu⟩, ⟨v.1, hv⟩), hGuv, by simp [emb, extendEmb]⟩
          · exact Or.inl (by rw [show u = vi from Subtype.ext h1, show v = vj from Subtype.ext h2])
          · exact Or.inl (by rw [show u = vj from Subtype.ext h1,
              show v = vi from Subtype.ext h2, Sym2.eq_swap]), fun h ↦ by
          rcases h with hEq | ⟨b, hb, hEq⟩
          · rcases Sym2.eq_iff.mp hEq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            exacts [hvij_adj, hvij_adj.symm]
          · exact Sym2.ind (fun x y hb hEq ↦ by
              rcases Sym2.eq_iff.mp hEq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
              exacts [hemb_hom.map_rel hb, (hemb_hom.map_rel hb).symm]) b hb hEq⟩) a
      have hnot_e : s(vi, vj) ∉ Sym2.map emb '' G.edgeSet := fun ⟨b, _, hEq⟩ ↦
        Sym2.ind (fun x y hEq ↦ by rcases Sym2.eq_iff.mp hEq with ⟨h1, _⟩ | ⟨_, h2⟩
                                   exacts [hemb_ne_vi x h1, hemb_ne_vi y h2]) b hEq
      rw [Nat.card_coe_set_eq, Nat.card_coe_set_eq, hEq, ncard_insert_of_notMem hnot_e (toFinite _),
        ncard_image_of_injective _ (Sym2.map.injective hemb_inj)]
    have hconn_iff : G.Connected ↔ G'.Connected := ⟨fun hGc ↦ by
      have : Nonempty V' := ⟨vi⟩
      have hto_j (x : V') : G'.Reachable x vj :=
        if hx : x.1 = i then (Subtype.ext hx : x = vi) ▸ hvij_adj.reachable
        else by have h1 := (hGc.preconnected (ρ x) ⟨j, hj.2⟩).map hemb_hom
                rwa [show hemb_hom (ρ x) = x from hemb_ρ hx] at h1
      exact SimpleGraph.Connected.mk fun a b ↦ (hto_j a).trans (hto_j b).symm, fun hG'c ↦ by
      have : Nonempty V := ⟨⟨j, hj.2⟩⟩
      refine SimpleGraph.Connected.mk fun a b ↦ ?_
      obtain ⟨w⟩ := hG'c.preconnected (emb a) (emb b)
      have hwalk : ∀ {p q : V'}, G'.Walk p q → G.Reachable (ρ p) (ρ q) := by
        intro p q wpq; induction wpq with
        | nil => exact .rfl
        | @cons p₁ p₂ _ hp _ ih =>
          exact (eq_or_ne (ρ p₁) (ρ p₂)).elim (· ▸ ih)
            fun hne_ρ ↦ (extendGraph_adj_retract hmem.2 hj.2 hp hne_ρ).2.2.reachable.trans ih
      simpa [hρ_emb] using hwalk w⟩
    rw [SimpleGraph.isTree_iff_connected_and_card, SimpleGraph.isTree_iff_connected_and_card,
      hconn_iff, hE_card]
    dsimp only [V, V'] at hV_card; rw [hV_card]
    constructor <;> rintro ⟨hc, heq⟩ <;> exact ⟨hc, by omega⟩
  exact ⟨hG'_map, hG'_min, htree_iff⟩

end ExtendPresentation

/-! ### 5. Simplifying a Tree-Induced Presentation (Lemma 3.7) -/

section SimplifyPresentation

/-- Given a tree `G` on `{i // e ∈ A i}`, if `C` agrees with `contractedPresentation` outside `J`
and takes its `(M ＼ {e})`-closure on `J`, then replacing `C m₀` with the unclosed set at any
`m₀ ∈ J` remains a presentation of `(M ＼ {e})✶`. -/
theorem simplifyPresentation_step {ι α : Type*} [Fintype ι] [DecidableEq ι]
    {M : Matroid α} [M.Finite] {A : ι → Set α} (hA : IsPresentation M✶ A)
    (hr : Fintype.card ι = M✶.rank) {e : α} (he : e ∈ M.E)
    {G : SimpleGraph {i : ι // e ∈ A i}} (hT : G.IsTree)
    (J : Set (G.edgeSet ⊕ {j : ι // e ∉ A j}))
    {C : G.edgeSet ⊕ {j : ι // e ∉ A j} → Set α}
    (hC_in : ∀ m ∈ J, C m = (M ＼ {e}).closure (contractedPresentation e A G (Equiv.refl _) m))
    (hC_out : ∀ m ∉ J, C m = contractedPresentation e A G (Equiv.refl _) m)
    (hC : IsPresentation (M ＼ {e})✶ C) {m₀ : G.edgeSet ⊕ {j : ι // e ∉ A j}} (hm₀ : m₀ ∈ J) :
    IsPresentation (M ＼ {e})✶
      (Function.update C m₀ (contractedPresentation e A G (Equiv.refl _) m₀)) := by
  classical
  let B := contractedPresentation e A G (Equiv.refl _)
  have hAE (i) : A i ⊆ M.E := by simpa using hA.subset_ground i
  have hBE : ∀ m, B m ⊆ (M ＼ {e}).E := by
    rintro (⟨a, _⟩ | ⟨j, hj⟩)
    · induction a using Sym2.ind with | h u v =>
        rw [Matroid.delete_ground]; exact sdiff_subset_sdiff_left (union_subset (hAE u.1) (hAE v.1))
    · rw [Matroid.delete_ground]; exact subset_sdiff_singleton (hAE j) hj
  have hB_sub_C (m) : B m ⊆ C m := by
    by_cases hm : m ∈ J
    · rw [hC_in m hm]; exact (M ＼ {e}).subset_closure (B m) (hBE m)
    · rw [hC_out m hm]
  refine hC.update (by simpa using hBE m₀) (by
    rw [Matroid.dual_dual, hC_in m₀ hm₀, Matroid.closure_closure]) fun X hXE hBm₀ hnotC ↦ ?_
  rw [Matroid.dual_dual]
  let CL : Set G.edgeSet := {a : G.edgeSet | C (.inl a) ⊆ X}
  let CR : Set {j : ι // e ∉ A j} := {j | C (.inr j) ⊆ X}
  have hsplit : (presentedSubsets C X).ncard = CL.ncard + CR.ncard := ncard_sum_split
  let UX : Set {i : ι // e ∈ A i} := {u | u.1 ∈ presentedSubsetsAt e A (insert e X)}
  have hmem_ind {a : G.edgeSet} (hsub : B (.inl a) ⊆ X) :
      a.1 ∈ Sym2.map Subtype.val '' (G.induce UX).edgeSet := by
    rcases a with ⟨a, ha⟩
    exact Sym2.ind (fun u v ha hsub ↦ by
      have hUX (w : {i : ι // e ∈ A i}) (hw : A w.1 \ {e} ⊆ X) : w ∈ UX :=
        ⟨fun x hx ↦ (eq_or_ne x e).elim (fun h ↦ by simp [h]) fun h ↦
          mem_insert_of_mem e (hw ⟨hx, h⟩), w.2⟩
      exact ⟨s(⟨u, hUX u (fun _ ⟨hx, h⟩ ↦ hsub ⟨Or.inl hx, h⟩)⟩,
        ⟨v, hUX v (fun _ ⟨hx, h⟩ ↦ hsub ⟨Or.inr hx, h⟩)⟩), ha, rfl⟩) a ha hsub
  have hCL_sub : Subtype.val '' CL ⊆ Sym2.map Subtype.val '' (G.induce UX).edgeSet :=
    fun _ ⟨a, hCa, ha⟩ ↦ ha ▸ hmem_ind ((hB_sub_C (.inl a)).trans hCa)
  have hCR_sub : Subtype.val '' CR ⊆ presentedSubsets A X :=
    fun _ ⟨j, hCj, hj⟩ ↦ hj ▸ (hB_sub_C (.inr j)).trans hCj
  have hE_le : (Sym2.map Subtype.val '' (G.induce UX).edgeSet).ncard ≤
      (presentedSubsetsAt e A (insert e X)).ncard - 1 := by
    rw [ncard_image_of_injective _ (Sym2.map.injective Subtype.val_injective),
      ← ncard_subtype_presentedSubsetsAt (e := e) (A := A), ← Nat.card_coe_set_eq]
    exact ncard_edgeSet_le_card_sub_one_of_isAcyclic (hT.isAcyclic.induce _)
  have hCL_le : CL.ncard ≤ (presentedSubsetsAt e A (insert e X)).ncard - 1 :=
    (ncard_image_of_injective CL Subtype.val_injective) ▸
      (ncard_le_ncard hCL_sub (toFinite _)).trans hE_le
  have hCR_le : CR.ncard ≤ (presentedSubsets A X).ncard :=
    (ncard_image_of_injective CR Subtype.val_injective) ▸ ncard_le_ncard hCR_sub (toFinite _)
  have hrk := deleteElem_rk_add_presentedSubsets_le hA hr he (by simpa using hXE)
  cases m₀ with
  | inl a₀ =>
    have hCL_lt : CL.ncard < (presentedSubsetsAt e A (insert e X)).ncard - 1 := by
      rw [← ncard_image_of_injective CL Subtype.val_injective]
      exact (ncard_lt_ncard (ssubset_iff_subset_ne.mpr ⟨hCL_sub, fun hEq ↦ by
        obtain ⟨a, ha, h⟩ := hEq ▸ hmem_ind hBm₀; exact hnotC ((Subtype.ext h : a = a₀) ▸ ha)⟩)
        (toFinite _)).trans_le hE_le
    omega
  | inr j₀ =>
    have hCR_lt : CR.ncard < (presentedSubsets A X).ncard := by
      rw [← ncard_image_of_injective CR Subtype.val_injective]
      exact ncard_lt_ncard (ssubset_iff_subset_ne.mpr ⟨hCR_sub, fun hEq ↦ by
        obtain ⟨j, hj, h⟩ := hEq ▸ (show j₀.1 ∈ presentedSubsets A X from hBm₀)
        exact hnotC ((Subtype.ext h : j = j₀) ▸ hj)⟩) (toFinite _)
    omega

end SimplifyPresentation

/-! ### 6. Main Contraction Theorems (Theorems 1.1 & 1.2) -/

section MainTheorems

private lemma extendPresentation_tree_step {ι α : Type*} [Fintype ι] [DecidableEq ι]
    {M : Matroid α} [M.Finite] {A A' : ι → Set α} (hA : IsPresentation M✶ A)
    (hr : Fintype.card ι = M✶.rank) {e : α} (he : e ∈ M.E) (i : ι)
    (hEq : A' = Function.update A i (M.closure (A i)))
    {G : SimpleGraph {k : ι // e ∈ A k}} (hG : IsPresentingMap M✶ e A G (Equiv.refl _))
    (hT : G.IsTree) :
    IsPresentation M✶ A' ∧
    ∃ (G' : SimpleGraph {k : ι // e ∈ A' k})
      (ψ : G'.edgeSet ⊕ {j : ι // e ∉ A' j} ≃ G.edgeSet ⊕ {j : ι // e ∉ A j}),
      IsPresentingMap M✶ e A' G' (Equiv.refl _) ∧ G'.IsTree ∧
      ∀ x, (M ＼ {e}).closure (contractedPresentation e A' G' (Equiv.refl _) x) =
        (M ＼ {e}).closure (contractedPresentation e A G (Equiv.refl _) (ψ x)) := by
  classical
  subst hEq
  refine ⟨isPresentation_update_dual_closure hA i, ?_⟩
  let A' := Function.update A i (M.closure (A i))
  have hAE (k) : A k ⊆ M.E := by simpa using hA.subset_ground k
  have hsub (k : ι) : A k ⊆ A' k := by
    simp only [A', Function.update_apply]; split_ifs with h
    · subst h; exact M.subset_closure (A k) (hAE k)
    · exact Subset.rfl
  have hcl (k : ι) : A' k ⊆ M.closure (A k) := by
    simp only [A', Function.update_apply]; split_ifs with h
    · subst h; exact Subset.rfl
    · exact M.subset_closure (A k) (hAE k)
  have hpair_del_cl {u v : ι} (hu : e ∈ A u) (hv : e ∈ A v) :
      (M ＼ {e}).closure ((A' u ∪ A' v) \ {e}) = (M ＼ {e}).closure ((A u ∪ A v) \ {e}) := by
    have he_cl : e ∈ M.closure ((A u ∪ A v) \ {e}) :=
      mem_closure_of_nonempty_presentedSubsetsAt hA hr he
        (sdiff_subset_sdiff_left (union_subset (hAE u) (hAE v)))
        ⟨u, fun x hx ↦ (eq_or_ne x e).elim (fun h ↦ by simp [h]) fun h ↦
          mem_insert_of_mem e ⟨Or.inl hx, h⟩, hu⟩
    have he_cl' := M.closure_subset_closure
      (sdiff_subset_sdiff_left (union_subset_union (hsub u) (hsub v))) he_cl
    have hEq : M.closure ((A u ∪ A v) \ {e}) = M.closure (A u ∪ A v) := by
      rw [← M.closure_insert_eq_of_mem_closure he_cl, insert_sdiff_singleton,
        insert_eq_of_mem (Or.inl hu)]
    have hEq' : M.closure ((A' u ∪ A' v) \ {e}) = M.closure (A' u ∪ A' v) := by
      rw [← M.closure_insert_eq_of_mem_closure he_cl', insert_sdiff_singleton,
        insert_eq_of_mem (Or.inl (hsub u hu))]
    have hcl_uv : M.closure (A' u ∪ A' v) = M.closure (A u ∪ A v) := Subset.antisymm (by
      rw [← M.closure_closure (A u ∪ A v)]
      exact M.closure_subset_closure (union_subset
        ((hcl u).trans (M.closure_subset_closure subset_union_left))
        ((hcl v).trans (M.closure_subset_closure subset_union_right))))
      (M.closure_subset_closure (union_subset_union (hsub u) (hsub v)))
    rw [Matroid.delete_closure_eq, Matroid.delete_closure_eq, sdiff_idem, sdiff_idem, hEq', hEq,
      hcl_uv]
  by_cases hmem : e ∈ M.closure (A i) \ A i
  · obtain ⟨j, hj⟩ := exists_mem_presentedSubsetsAt_closure hA hr hmem.1
    have hji : j ≠ i := fun h ↦ hmem.2 (h ▸ hj.2)
    obtain ⟨hG'_map, _, htree_iff⟩ :=
      extendPresentation_isMinimalPresentingGraph_of_mem hA hmem hj hG
      (IsTree.isMinimalPresentingGraph (fun k ↦ hA.subset_ground k) hT ⟨Equiv.refl _, hG⟩)
    let G' := extendGraph M e A i j G
    let vi : {k : ι // e ∈ A' k} := ⟨i, by simp [A', hmem.1]⟩
    let vj : {k : ι // e ∈ A' k} := extendEmb hAE i ⟨j, hj.2⟩
    let emb := extendEmb (M := M) (e := e) hAE i
    let ρ := extendRetract (M := M) (e := e) (A := A) (i := i) hj.2
    have hρ_emb (u : {k : ι // e ∈ A k}) : ρ (emb u) = u := Subtype.ext (by
      simp [ρ, extendRetract, emb, extendEmb, show u.1 ≠ i from fun h ↦ hmem.2 (h ▸ u.2)])
    have hemb_ρ {w : {k : ι // e ∈ A' k}} (hw : w.1 ≠ i) : emb (ρ w) = w :=
      Subtype.ext (by simp [ρ, extendRetract, emb, extendEmb, hw])
    have hvij : G'.Adj vi vj := ⟨fun h ↦ hji (Subtype.mk.inj h).symm, Or.inr (Or.inl ⟨rfl, rfl⟩)⟩
    have hne_ij {u v : {k : ι // e ∈ A' k}} (hne : s(u, v) ≠ s(vi, vj)) :
        ¬ (u.1 = i ∧ v.1 = j ∨ u.1 = j ∧ v.1 = i) := fun h ↦ hne <| by
      rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · rw [show u = vi from Subtype.ext h1, show v = vj from Subtype.ext h2]
      · rw [show u = vj from Subtype.ext h1, show v = vi from Subtype.ext h2, Sym2.eq_swap]
    have h_other {a : Sym2 {k : ι // e ∈ A' k}} (ha : a ∈ G'.edgeSet) (hne : a ≠ s(vi, vj)) :
        Sym2.map ρ a ∈ G.edgeSet := Sym2.ind (fun _ _ ha hne ↦
      (extendGraph_adj_retract hmem.2 hj.2 ha
        (extendGraph_ne_retract hmem.2 hj.2 ha (hne_ij hne))).2.2) a ha hne
    let ψ : G'.edgeSet ⊕ {k : ι // e ∉ A' k} ≃ G.edgeSet ⊕ {k : ι // e ∉ A k} :=
      { toFun := fun
          | .inl a => if h : a.1 = s(vi, vj) then .inr ⟨i, hmem.2⟩
              else .inl ⟨Sym2.map ρ a.1, h_other a.2 h⟩
          | .inr k => .inr ⟨k.1, fun h ↦ k.2 (hsub k.1 h)⟩
        invFun := fun
          | .inl b => .inl ⟨Sym2.map emb b.1, Sym2.ind (fun u v hb ↦
              ⟨fun h ↦ hb.ne (Subtype.ext (Subtype.mk.inj h)), Or.inl ⟨u.2, v.2, hb⟩⟩) b.1 b.2⟩
          | .inr k => if h : k.1 = i then .inl ⟨s(vi, vj), hvij⟩
              else .inr ⟨k.1, by simp [A', Function.update_of_ne h, k.2]⟩
        left_inv := by
          rintro (⟨a, ha⟩ | ⟨k, hk⟩)
          · by_cases h : a = s(vi, vj)
            · subst h; simp only [↓reduceDIte, Sum.inl.injEq]; rfl
            · simp only [h, ↓reduceDIte, Sum.inl.injEq, Subtype.ext_iff]
              exact Sym2.ind (fun u v ha h ↦ by
                obtain ⟨hu, hv, _⟩ := extendGraph_adj_retract hmem.2 hj.2 ha
                  (extendGraph_ne_retract hmem.2 hj.2 ha (hne_ij h))
                simp [hemb_ρ hu, hemb_ρ hv]) a ha h
          · simp [show k ≠ i from fun h1 ↦ hk (h1 ▸ vi.2)]
        right_inv := by
          rintro (⟨b, hb⟩ | ⟨k, hk⟩)
          · have hne : Sym2.map emb b ≠ s(vi, vj) := Sym2.ind (fun u v hEq ↦ by
              rcases Sym2.eq_iff.mp hEq with ⟨h1, _⟩ | ⟨_, h2⟩
              exacts [hmem.2 (Subtype.mk.inj h1 ▸ u.2), hmem.2 (Subtype.mk.inj h2 ▸ v.2)]) b
            simp only [hne, ↓reduceDIte, Sum.inl.injEq, Subtype.ext_iff]
            exact Sym2.ind (fun _ _ ↦ by simp [hρ_emb]) b
          · by_cases hki : k = i
            · subst hki; simp
            · simp [hki] }
    refine ⟨G', ψ, hG'_map, htree_iff.mp hT, fun x ↦ ?_⟩
    rcases x with ⟨a, ha⟩ | ⟨k, hk⟩
    · by_cases h : a = s(vi, vj)
      · rw [show ψ (.inl ⟨a, ha⟩) = .inr ⟨i, hmem.2⟩ by simp [ψ, h], contractedPresentation_inr]
        have hcp : contractedPresentation e A' G' (Equiv.refl _) (.inl ⟨a, ha⟩) =
            M.closure (A i) \ {e} := by
          subst h; change (A' vi.1 ∪ A' vj.1) \ {e} = M.closure (A i) \ {e}
          simp only [vi, vj, extendEmb, A', Function.update_self, Function.update_of_ne hji]
          rw [union_eq_left.mpr hj.1]
        rw [hcp, Matroid.delete_closure_eq, Matroid.delete_closure_eq, sdiff_idem,
          sdiff_singleton_eq_of_notMem hmem.2, Subset.antisymm
            ((M.closure_subset_closure sdiff_subset).trans_eq (M.closure_closure _))
            (M.closure_subset_closure
              (subset_sdiff_singleton (M.subset_closure (A i) (hAE i)) hmem.2))]
      · rw [show ψ (.inl ⟨a, ha⟩) = .inl ⟨Sym2.map ρ a, h_other ha h⟩ by simp [ψ, h]]
        exact Sym2.ind (fun u v ha h ↦ by
          obtain ⟨hu, hv, _⟩ := extendGraph_adj_retract hmem.2 hj.2 ha
            (extendGraph_ne_retract hmem.2 hj.2 ha (hne_ij h))
          have hρu : (ρ u).1 = u.1 := by simp [ρ, extendRetract, hu]
          have hρv : (ρ v).1 = v.1 := by simp [ρ, extendRetract, hv]
          change (M ＼ {e}).closure ((A' u.1 ∪ A' v.1) \ {e}) =
            (M ＼ {e}).closure ((A (ρ u).1 ∪ A (ρ v).1) \ {e})
          rw [hρu, hρv]; exact hpair_del_cl (hρu ▸ (ρ u).2) (hρv ▸ (ρ v).2)) a ha h
    · simp only [ψ, Equiv.coe_fn_mk, contractedPresentation_inr, A',
        Function.update_of_ne (fun h1 ↦ hk (by subst h1; simp [hmem.1]) : k ≠ i)]
  · let eV := updateEquivOfNotMem (M := M) hAE hmem
    let G' : SimpleGraph {k : ι // e ∈ A' k} := SimpleGraph.comap eV.symm G
    let hiso : G ≃g G' := ⟨eV, fun {_ _} ↦ by simp [G']⟩
    have hG'_map : IsPresentingMap M✶ e A' G' (Equiv.refl _) := by
      have h := ((extendPresentation_isPresentingMap_iff_of_not_mem hA hmem G
        (Equiv.refl _)).mp hG).iso hiso
      rwa [show hiso.symm.toEquiv.trans ((Equiv.refl _).trans eV) = Equiv.refl _ from
        Equiv.symm_trans_self eV] at h
    let ψ : G'.edgeSet ⊕ {k : ι // e ∉ A' k} ≃ G.edgeSet ⊕ {k : ι // e ∉ A k} :=
      Equiv.sumCongr (comapEdgeEquiv G eV)
        (Equiv.subtypeEquivRight fun k ↦
          ⟨fun hk h ↦ hk (hsub k h), fun hk h ↦ hk (eV.symm ⟨k, h⟩).2⟩)
    refine ⟨G', ψ, hG'_map, hiso.isTree_iff.mp hT, fun x ↦ ?_⟩
    rcases x with ⟨a, _⟩ | ⟨k, hk⟩
    · induction a using Sym2.ind with | h u v => exact hpair_del_cl (eV.symm u).2 (eV.symm v).2
    · simp only [ψ, Equiv.sumCongr_apply, Sum.map_inr, Equiv.subtypeEquivRight_apply,
        contractedPresentation_inr, Matroid.delete_closure_eq, A', Function.update_apply]
      split_ifs with hki
      · subst hki; have hne_e : e ∉ M.closure (A k) := fun h ↦ hk (by simp [h])
        rw [sdiff_singleton_eq_of_notMem hne_e, sdiff_singleton_eq_of_notMem
          (fun h ↦ hne_e (M.subset_closure (A k) (hAE k) h)), Matroid.closure_closure]
      · rfl

private lemma isPresentation_contractedPresentation_of_isTree_id {ι α : Type*} [Fintype ι]
    {M : Matroid α} [M.Finite] {A : ι → Set α} (hA : IsPresentation M✶ A)
    (hr : Fintype.card ι = M✶.rank) {e : α} (he : e ∈ M.E)
    {G : SimpleGraph {i : ι // e ∈ A i}} (hG : IsPresentingMap M✶ e A G (Equiv.refl _))
    (hT : G.IsTree) :
    IsPresentation (M ＼ {e})✶ (contractedPresentation e A G (Equiv.refl _)) := by
  classical
  have hcl_ext : ∀ S : Finset ι,
      let A_S : ι → Set α := fun k ↦ if k ∈ S then M.closure (A k) else A k
      IsPresentation M✶ A_S ∧
      ∃ (G_S : SimpleGraph {k : ι // e ∈ A_S k})
        (ψ : G_S.edgeSet ⊕ {j : ι // e ∉ A_S j} ≃ G.edgeSet ⊕ {j : ι // e ∉ A j}),
        IsPresentingMap M✶ e A_S G_S (Equiv.refl _) ∧ G_S.IsTree ∧
        ∀ x, (M ＼ {e}).closure (contractedPresentation e A_S G_S (Equiv.refl _) x) =
          (M ＼ {e}).closure (contractedPresentation e A G (Equiv.refl _) (ψ x)) := by
    intro S; induction S using Finset.induction_on with
    | empty => exact ⟨by simpa using hA, G, Equiv.refl _, hG, hT, fun _ ↦ rfl⟩
    | @insert i S hiS ih =>
      obtain ⟨hA_S, G_S, ψ, hG_S, hT_S, hcl_S⟩ := ih
      obtain ⟨hA', G', ψ', hG', hT', hcl'⟩ := extendPresentation_tree_step
        (A' := fun k ↦ if k ∈ insert i S then M.closure (A k) else A k) hA_S hr he i
        (funext fun k ↦ by by_cases hk : k = i <;> simp [hk, hiS]) hG_S hT_S
      exact ⟨hA', G', ψ'.trans ψ, hG', hT', fun x ↦ (hcl' x).trans (hcl_S (ψ' x))⟩
  obtain ⟨_, G_u, ψ_u, hG_u, hT_u, hcl_u⟩ := hcl_ext Finset.univ
  let A_u : ι → Set α := fun k ↦ if k ∈ (Finset.univ : Finset ι) then M.closure (A k) else A k
  have hmax_u : IsMaximalPresentation M✶ A_u := by
    rw [show A_u = fun k ↦ M.closure (A k) from funext fun _ ↦ by simp [A_u]]
    have hm := isMaximalPresentation_dual_closure hA hr; rwa [Matroid.dual_dual] at hm
  have hpres_u := isPresentation_contractedClosurePresentation_of_isTree hmax_u hr he hG_u hT_u
  have hcl_eq_B : contractedClosurePresentation M e A_u G_u =
      (fun m ↦ (M ＼ {e}).closure (contractedPresentation e A G (Equiv.refl _) m)) ∘ ψ_u := by
    funext x; rw [Function.comp_apply, ← hcl_u x]
    rcases x with ⟨a, _⟩ | ⟨j, hj⟩
    · induction a using Sym2.ind with | h _ _ => rfl
    · simp only [contractedClosurePresentation_inr, contractedPresentation_inr,
        Matroid.delete_closure_eq, A_u, Finset.mem_univ, ↓reduceIte] at hj ⊢
      rw [sdiff_singleton_eq_of_notMem hj, Matroid.closure_closure, sdiff_singleton_eq_of_notMem hj]
  rw [hcl_eq_B] at hpres_u
  have hpres_all : IsPresentation (M ＼ {e})✶
      (fun m ↦ (M ＼ {e}).closure (contractedPresentation e A G (Equiv.refl _) m)) := by
    have h := hpres_u.reindex ψ_u.symm
    rwa [Function.comp_assoc, Equiv.self_comp_symm, Function.comp_id] at h
  have hstep : ∀ K : Finset (G.edgeSet ⊕ {j : ι // e ∉ A j}),
      IsPresentation (M ＼ {e})✶ (fun m ↦ if m ∉ K then
        (M ＼ {e}).closure (contractedPresentation e A G (Equiv.refl _) m)
        else contractedPresentation e A G (Equiv.refl _) m) := by
    intro K; induction K using Finset.induction_on with
    | empty => simpa using hpres_all
    | @insert m₀ K hm₀ ih =>
      have hup := simplifyPresentation_step hA hr he hT {m | m ∉ K}
        (fun m hm ↦ by simp [show m ∉ K from hm])
        (fun m hm ↦ by simp [show m ∈ K by simpa using hm]) ih hm₀
      convert hup using 1; funext m; by_cases hm : m = m₀ <;> simp [hm]
  simpa using hstep Finset.univ

/-- If `A` is a rank-sized presentation of a finite transversal matroid `M` and `G` is a tree
`(e, A)`-presenting graph via `φ`, then `contractedPresentation e A G φ` presents `M ／ {e}`. -/
theorem isPresentation_contractElem_of_isTree {ι α V : Type*} [Fintype ι] [Finite V]
    {M : Matroid α} [M.Finite] {A : ι → Set α} (hA : IsPresentation M A)
    (hr : Fintype.card ι = M.rank) {e : α} (he : e ∈ M.E)
    {G : SimpleGraph V} {φ : V ≃ {i : ι // e ∈ A i}}
    (hG : IsPresentingMap M e A G φ) (hT : G.IsTree) :
    IsPresentation (M ／ {e}) (contractedPresentation e A G φ) := by
  classical
  let G₀ : SimpleGraph {i : ι // e ∈ A i} := SimpleGraph.comap φ.symm G
  let hiso : G ≃g G₀ := ⟨φ, fun {_ _} ↦ by simp [G₀]⟩
  have hG₀ : IsPresentingMap (M✶)✶ e A G₀ (Equiv.refl _) := by
    have h := hG.iso hiso
    rw [show hiso.symm.toEquiv.trans φ = Equiv.refl _ from Equiv.symm_trans_self φ] at h
    rwa [Matroid.dual_dual]
  have hpres₀ := isPresentation_contractedPresentation_of_isTree_id (M := M✶)
    (by rwa [Matroid.dual_dual]) (by rwa [Matroid.dual_dual]) (by simpa using he) hG₀
    (hiso.isTree_iff.mp hT)
  let σ := Equiv.sumCongr (comapEdgeEquiv G φ).symm (Equiv.refl {j : ι // e ∉ A j})
  have hEq : contractedPresentation e A G φ =
      contractedPresentation e A G₀ (Equiv.refl _) ∘ σ := funext fun x ↦ by
    rcases x with ⟨a, _⟩ | _
    · induction a using Sym2.ind with | h _ _ => simp [σ, comapEdgeEquiv]
    · simp [σ]
  rw [hEq, ← Matroid.dual_delete_dual]; exact hpres₀.reindex σ

/-- If a finite transversal matroid `M` with rank-sized presentation `A` admits a tree
`(e, A)`-presenting graph, then `M ／ {e}` is transversal. -/
theorem isTransversalMatroid_contractElem_of_isTree {ι α V : Type*} [Fintype ι] [Finite V]
    {M : Matroid α} [M.Finite] {A : ι → Set α} (hA : IsPresentation M A)
    (hr : Fintype.card ι = M.rank) {e : α} (he : e ∈ M.E)
    {G : SimpleGraph V} (hG : IsPresentingGraph M e A G) (hT : G.IsTree) :
    IsTransversalMatroid (M ／ {e}) :=
  hG.elim fun _ hφ ↦ isTransversalMatroid_of_isPresentation
    (isPresentation_contractElem_of_isTree hA hr he hφ hT)

private lemma fig1Ground₂_eq : fig1Ground₂ = {0, 1, 2, 3, 4, 5, 6, 7, 8} := rfl
private lemma fig1Family₂_eq :
    fig1Family₂ = ![{0, 1, 2, 3, 4}, {0, 3, 4, 5, 6}, {0, 5, 6, 7, 8}] := rfl
private lemma fig1Matroid₂_eq :
    fig1Matroid₂ = Matroid.transversalMatroid fig1Ground₂ fig1Family₂ := rfl

/-- Concrete non-vacuity witness for `isPresentation_contractElem_of_isTree` on `fig1Matroid₂`. -/
theorem fig1b_contract_presentation :
    IsPresentation (fig1Matroid₂ ／ {0})
      (contractedPresentation 0 fig1Family₂ (SimpleGraph.pathGraph 3) fig1Equiv₂) := by
  have hAE (i : Fin 3) : fig1Family₂ i ⊆ fig1Matroid₂.E := by
    fin_cases i <;> intro x hx <;> simp [fig1Matroid₂_eq, fig1Family₂_eq,
      fig1Ground₂_eq] at hx ⊢ <;> omega
  have hpres : IsPresentation fig1Matroid₂ fig1Family₂ := ⟨hAE, rfl⟩
  have hfin : fig1Matroid₂.Finite := ⟨by simp [fig1Matroid₂_eq, fig1Ground₂_eq]⟩
  have hr : Fintype.card (Fin 3) = fig1Matroid₂.rank := by
    symm; rw [← hpres.hasTransversal_iff_rank_eq_card]
    exact ⟨![1, 3, 5], by decide, fun i ↦ by fin_cases i <;> simp [fig1Family₂_eq]⟩
  have hT : (SimpleGraph.pathGraph 3).IsTree := SimpleGraph.isTree_iff_connected_and_card.mpr
    ⟨SimpleGraph.Connected.mk fun a b ↦ by
      have h01 : (SimpleGraph.pathGraph 3).Adj 0 1 := by simp [SimpleGraph.pathGraph_adj]
      have h12 : (SimpleGraph.pathGraph 3).Adj 1 2 := by simp [SimpleGraph.pathGraph_adj]
      fin_cases a <;> fin_cases b
      exacts [.rfl, h01.reachable, h01.reachable.trans h12.reachable, h01.symm.reachable, .rfl,
        h12.reachable, h12.symm.reachable.trans h01.symm.reachable, h12.symm.reachable, .rfl],
     by have hEq : (SimpleGraph.pathGraph 3).edgeSet = {s((0 : Fin 3), 1), s(1, 2)} := by
          ext a; exact Sym2.ind (fun u v ↦ by
            change (SimpleGraph.pathGraph 3).Adj u v ↔ _
            fin_cases u <;> fin_cases v <;> simp [SimpleGraph.pathGraph_adj]) a
        rw [Nat.card_coe_set_eq, hEq, ncard_pair (by decide), Nat.card_eq_fintype_card,
          Fintype.card_fin]⟩
  exact isPresentation_contractElem_of_isTree hpres hr (by simp [fig1Matroid₂_eq, fig1Ground₂_eq])
    fig1b_isPresentingMap hT

end MainTheorems

end Papers.arxiv_2511_13089
