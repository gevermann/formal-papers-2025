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

public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Papers.arxiv_2511_13089.CotransversalMason

import Mathlib.Tactic.FinCases

/-!
# Presenting Graphs, Benchmark Examples, and Single-Element Deletions

Formalization of $(e, \mathcal{A})$-presenting graphs, minimal presenting graphs, Figure 1
examples, and single-element deletions (Sections 1, lines 62–135, and 3, lines 430–518, of
Gerry Toft, *A new minor-closed class of transversal matroids*, `arXiv:2511.13089v1`).

## Main declarations
- `presentedSubsetsAt`, `presentedSubsets_insert_eq_union`, `presentedSubsetsAtGroundEquiv`
- `IsPresentingMap`, `IsPresentingGraph`, `IsMinimalPresentingGraph`,
  `IsPresentingGraph.exists_minimal`, `IsTree.isMinimalPresentingGraph`,
  `IsMinimalPresentingGraph.exists_on_id`
- `fig1a_isMinimalPresentingGraph`, `fig1a_unique`, `fig1b_isMinimalPresentingGraph`,
  `fig1b_eq_pathGraph_of_isMinimal`, `fig1c_isMinimalPresentingGraph_iff`
- `IsPresentingMap.connected_induce_of_isCyclicFlat`,
  `deleteElem_rk_add_presentedSubsets_eq_of_isCyclicFlat`, `isCyclicFlat_deleteElem_closure_union`,
  `deleteElemClosurePair`, `masonAlpha_deleteElem_eq_ncard_of_le_one`,
  `masonAlpha_deleteElem_eq_ncard_edges_of_one_lt`

## Source correspondence
In `transversal2.tex`: Section 1 (lines 62–78, Fig. 1) maps to
`IsPresentingMap`/`IsPresentingGraph`/`IsMinimalPresentingGraph` and `fig1a_*`/`fig1b_*`/`fig1c_*`
(l.74 writes `{w, y, z}` omitting `e`; Fig. 1(a) labels `{e, y, z}`); Section 3 (lines 430–435) to
`presentedSubsetsAt`; Lemmas 3.1–3.3 (`\label{lem: flat connected}`, `\label{lem: flat deletion}`,
`\label{lem: deletion alpha}`) to `IsPresentingMap.connected_induce_of_isCyclicFlat`,
`deleteElem_rk_add_presentedSubsets_*`, and `masonAlpha_deleteElem_eq_*`.

## Formalization notes
None.
-/

@[expose] public section

namespace Papers.arxiv_2511_13089

open Set Function
open scoped Matroid BigOperators

/-! ### 1. Filtered Index Sets `presentedSubsetsAt` -/
section SubsetsAt
variable {ι α : Type*}
/-- Subset of indices `i : ι` with `A i ⊆ X` and `e ∈ A i` ($\mathcal{A}_e(X)$). -/
def presentedSubsetsAt (e : α) (A : ι → Set α) (X : Set α) : Set ι := {i | A i ⊆ X ∧ e ∈ A i}
/-- Unfolding characterization of `presentedSubsetsAt`. -/
theorem presentedSubsetsAt_def (e : α) (A : ι → Set α) (X : Set α) :
    presentedSubsetsAt e A X = {i : ι | A i ⊆ X ∧ e ∈ A i} := rfl
/-- Membership characterization of `presentedSubsetsAt e A X`. -/
@[simp, grind =] theorem mem_presentedSubsetsAt_iff {e : α} {A : ι → Set α} {X : Set α} {i : ι} :
    i ∈ presentedSubsetsAt e A X ↔ A i ⊆ X ∧ e ∈ A i := Iff.rfl
/-- Monotonicity of `presentedSubsetsAt e A` under set inclusion. -/
theorem presentedSubsetsAt_mono (e : α) (A : ι → Set α) : Monotone (presentedSubsetsAt e A) :=
  fun _ _ hXY _ ⟨hi, he⟩ ↦ ⟨hi.trans hXY, he⟩
/-- Inclusion `presentedSubsetsAt e A X ⊆ presentedSubsets A X`. -/
theorem presentedSubsetsAt_subset_presentedSubsets (e : α) (A : ι → Set α) (X : Set α) :
    presentedSubsetsAt e A X ⊆ presentedSubsets A X := fun _ ⟨h, _⟩ ↦ mem_presentedSubsets_iff.mpr h
/-- Partition of `presentedSubsets A (insert e X)`. -/
theorem presentedSubsets_insert_eq_union (e : α) (A : ι → Set α) (X : Set α) :
    presentedSubsets A (insert e X) =
      presentedSubsets A X ∪ presentedSubsetsAt e A (insert e X) := by
  ext i; simp only [mem_presentedSubsets_iff, mem_union, mem_presentedSubsetsAt_iff]
  exact ⟨fun h ↦ by_cases (fun he : e ∈ A i ↦ Or.inr ⟨h, he⟩) fun he ↦ Or.inl fun x hx ↦
    (h hx).elim (fun hxe ↦ (he (hxe ▸ hx)).elim) id,
    fun h ↦ h.elim (fun hX ↦ hX.trans (subset_insert e X)) And.left⟩
/-- Disjointness of `presentedSubsets A X` and `presentedSubsetsAt e A (insert e X)` for `e ∉ X`. -/
theorem disjoint_presentedSubsets_presentedSubsetsAt_insert {e : α} (A : ι → Set α) {X : Set α}
    (heX : e ∉ X) : Disjoint (presentedSubsets A X) (presentedSubsetsAt e A (insert e X)) :=
  disjoint_left.mpr fun _ hiX ⟨_, he⟩ ↦ heX ((mem_presentedSubsets_iff.mp hiX) he)
/-- Cardinality decomposition for `presentedSubsets A (insert e X)` when `e ∉ X`. -/
theorem presentedSubsets_insert_ncard_eq [Finite ι] {e : α} (A : ι → Set α) {X : Set α}
    (heX : e ∉ X) : (presentedSubsets A (insert e X)).ncard =
      (presentedSubsets A X).ncard + (presentedSubsetsAt e A (insert e X)).ncard := by
  rw [presentedSubsets_insert_eq_union, ncard_union_eq
    (disjoint_presentedSubsets_presentedSubsetsAt_insert A heX) (toFinite _) (toFinite _)]
section GroundEquiv
variable {e : α} {A : ι → Set α} {E : Set α}
/-- Index equivalence `{i // e ∈ A i} ≃ {i // i ∈ presentedSubsetsAt e A E}` when `∀ i, A i ⊆ E`. -/
def presentedSubsetsAtGroundEquiv (hAE : ∀ i, A i ⊆ E) :
    {i : ι // e ∈ A i} ≃ {i : ι // i ∈ presentedSubsetsAt e A E} :=
  ⟨fun i ↦ ⟨i.1, hAE i.1, i.2⟩, fun i ↦ ⟨i.1, i.2.2⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩
/-- Underlying index of `presentedSubsetsAtGroundEquiv hAE i`. -/
@[simp] theorem coe_presentedSubsetsAtGroundEquiv_apply (hAE : ∀ i, A i ⊆ E)
    (i : {i : ι // e ∈ A i}) : (presentedSubsetsAtGroundEquiv hAE i : ι) = i.1 := rfl
/-- Underlying index of `(presentedSubsetsAtGroundEquiv hAE).symm i`. -/
@[simp] theorem coe_presentedSubsetsAtGroundEquiv_symm_apply (hAE : ∀ i, A i ⊆ E)
    (i : {i : ι // i ∈ presentedSubsetsAt e A E}) :
    ((presentedSubsetsAtGroundEquiv hAE).symm i : ι) = i.1 := rfl
end GroundEquiv
end SubsetsAt

/-! ### 2. Presenting Graphs and Minimal Presenting Graphs -/
private def induceIsoOfIso {V V' : Type*} {G : SimpleGraph V} {G' : SimpleGraph V'}
    (f : G ≃g G') {S : Set V} {S' : Set V'} (hSS' : ∀ u : V, u ∈ S ↔ f u ∈ S') :
    G.induce S ≃g G'.induce S' :=
  ⟨⟨fun u ↦ ⟨f u.1, (hSS' u.1).mp u.2⟩, fun u' ↦ ⟨f.symm u'.1, (hSS' _).mpr (by simp)⟩,
    fun u ↦ Subtype.ext (f.left_inv u.1), fun u' ↦ Subtype.ext (f.right_inv u'.1)⟩, f.map_rel_iff⟩
private def deleteEdgesIsoOfIso {V V' : Type*} {G : SimpleGraph V} {G' : SimpleGraph V'}
    (f : G ≃g G') (a : Sym2 V) : G.deleteEdges {a} ≃g G'.deleteEdges {a.map f} := ⟨f.toEquiv,
  fun {u v} ↦ by simp only [SimpleGraph.deleteEdges_adj, mem_singleton_iff, RelIso.coe_fn_toEquiv,
    f.map_rel_iff, ← Sym2.map_mk (f : V → V'), (Sym2.map.injective f.injective).eq_iff]⟩
section Presenting
variable {ι α : Type*} (M : Matroid α) (e : α) (A : ι → Set α)
/-- A bijection `φ : V ≃ {i : ι // e ∈ A i}` is an `(e, A)`-*presenting map* of `G` for `M` if
`G.induce {u | A (φ u).1 ⊆ M✶.closure (A (φ v₁).1 ∪ A (φ v₂).1)}` is connected for `v₁ ≠ v₂`. -/
def IsPresentingMap {V : Type*} (G : SimpleGraph V) (φ : V ≃ {i : ι // e ∈ A i}) : Prop :=
  ∀ ⦃v₁ v₂ : V⦄, v₁ ≠ v₂ →
    (G.induce {u : V | A (φ u).1 ⊆ M✶.closure (A (φ v₁).1 ∪ A (φ v₂).1)}).Connected
/-- Unfolding characterization of `IsPresentingMap`. -/
theorem isPresentingMap_def {V : Type*} (G : SimpleGraph V) (φ : V ≃ {i : ι // e ∈ A i}) :
    IsPresentingMap M e A G φ ↔ ∀ ⦃v₁ v₂ : V⦄, v₁ ≠ v₂ →
      (G.induce {u : V | A (φ u).1 ⊆ M✶.closure (A (φ v₁).1 ∪ A (φ v₂).1)}).Connected := Iff.rfl
/-- `G` is an `(e, A)`-*presenting graph* for `M` if it admits an `(e, A)`-presenting map. -/
def IsPresentingGraph {V : Type*} (G : SimpleGraph V) : Prop :=
  ∃ φ : V ≃ {i : ι // e ∈ A i}, IsPresentingMap M e A G φ
/-- Unfolding characterization of `IsPresentingGraph`. -/
theorem isPresentingGraph_def {V : Type*} (G : SimpleGraph V) :
    IsPresentingGraph M e A G ↔ ∃ φ : V ≃ {i : ι // e ∈ A i}, IsPresentingMap M e A G φ := Iff.rfl
/-- `G` is a *minimal* `(e, A)`-presenting graph for `M` if deleting any edge breaks it. -/
def IsMinimalPresentingGraph {V : Type*} (G : SimpleGraph V) : Prop :=
  IsPresentingGraph M e A G ∧ ∀ a ∈ G.edgeSet, ¬ IsPresentingGraph M e A (G.deleteEdges {a})
/-- Unfolding characterization of `IsMinimalPresentingGraph`. -/
theorem isMinimalPresentingGraph_def {V : Type*} (G : SimpleGraph V) :
    IsMinimalPresentingGraph M e A G ↔ IsPresentingGraph M e A G ∧
      ∀ a ∈ G.edgeSet, ¬ IsPresentingGraph M e A (G.deleteEdges {a}) := Iff.rfl
variable {M e A}
/-- Every minimal presenting graph is a presenting graph. -/
theorem IsMinimalPresentingGraph.isPresentingGraph {V : Type*} {G : SimpleGraph V}
    (h : IsMinimalPresentingGraph M e A G) : IsPresentingGraph M e A G := h.1
/-- Deleting any edge from a minimal presenting graph yields a non-presenting graph. -/
theorem IsMinimalPresentingGraph.not_isPresentingGraph_deleteEdges {V : Type*} {G : SimpleGraph V}
    (h : IsMinimalPresentingGraph M e A G) {a : Sym2 V} (ha : a ∈ G.edgeSet) :
    ¬ IsPresentingGraph M e A (G.deleteEdges {a}) := h.2 a ha
/-- Monotonicity of `IsPresentingMap` under edge addition (`G ≤ G'`). -/
theorem IsPresentingMap.mono {V : Type*} {G G' : SimpleGraph V} {φ : V ≃ {i : ι // e ∈ A i}}
    (h : IsPresentingMap M e A G φ) (hle : G ≤ G') : IsPresentingMap M e A G' φ :=
  fun _ _ hne ↦ (h hne).mono fun _ _ hadj ↦ hle hadj
/-- Monotonicity of `IsPresentingGraph` under edge addition (`G ≤ G'`). -/
theorem IsPresentingGraph.mono {V : Type*} {G G' : SimpleGraph V} (h : IsPresentingGraph M e A G)
    (hle : G ≤ G') : IsPresentingGraph M e A G' := let ⟨φ, hφ⟩ := h; ⟨φ, hφ.mono hle⟩
/-- Transporting an `(e, A)`-presenting map across `f : G ≃g G'`. -/
theorem IsPresentingMap.iso {V V' : Type*} {G : SimpleGraph V} {G' : SimpleGraph V'}
    {φ : V ≃ {i : ι // e ∈ A i}} (h : IsPresentingMap M e A G φ) (f : G ≃g G') :
    IsPresentingMap M e A G' (f.symm.toEquiv.trans φ) := fun _ _ hne ↦
  (induceIsoOfIso f fun _ ↦ by simp).connected_iff.mp (h fun h_eq ↦ hne (f.symm.injective h_eq))
/-- Transporting `IsPresentingGraph` across `f : G ≃g G'`. -/
theorem IsPresentingGraph.iso {V V' : Type*} {G : SimpleGraph V} {G' : SimpleGraph V'}
    (h : IsPresentingGraph M e A G) (f : G ≃g G') : IsPresentingGraph M e A G' :=
  let ⟨φ, hφ⟩ := h; ⟨f.symm.toEquiv.trans φ, hφ.iso f⟩
/-- Invariance of `IsPresentingGraph` under graph isomorphism. -/
theorem isPresentingGraph_iso_iff {V V' : Type*} {G : SimpleGraph V} {G' : SimpleGraph V'}
    (f : G ≃g G') : IsPresentingGraph M e A G ↔ IsPresentingGraph M e A G' :=
  ⟨fun h ↦ h.iso f, fun h ↦ h.iso f.symm⟩
/-- Transporting `IsMinimalPresentingGraph` across `f : G ≃g G'`. -/
theorem IsMinimalPresentingGraph.iso {V V' : Type*} {G : SimpleGraph V} {G' : SimpleGraph V'}
    (h : IsMinimalPresentingGraph M e A G) (f : G ≃g G') : IsMinimalPresentingGraph M e A G' :=
  ⟨h.1.iso f, fun a' ha' hpres ↦ h.2 (a'.map f.symm)
    (Sym2.ind (fun _ _ hadj ↦ f.symm.map_rel_iff.mpr hadj) a' ha')
    ((isPresentingGraph_iso_iff (deleteEdgesIsoOfIso f.symm a').symm).mpr hpres)⟩
/-- Invariance of `IsMinimalPresentingGraph` under graph isomorphism. -/
theorem isMinimalPresentingGraph_iso_iff {V V' : Type*} {G : SimpleGraph V} {G' : SimpleGraph V'}
    (f : G ≃g G') : IsMinimalPresentingGraph M e A G ↔ IsMinimalPresentingGraph M e A G' :=
  ⟨fun h ↦ h.iso f, fun h ↦ h.iso f.symm⟩
/-- When `∀ i, A i ⊆ M.E`, every `(e, A)`-presenting map forces `G` to be preconnected. -/
theorem IsPresentingMap.preconnected {V : Type*} {G : SimpleGraph V} {φ : V ≃ {i : ι // e ∈ A i}}
    (hAE : ∀ i, A i ⊆ M.E) (hG : IsPresentingMap M e A G φ) : G.Preconnected := fun v₁ v₂ ↦
  (eq_or_ne v₁ v₂).elim (fun h ↦ h ▸ SimpleGraph.Reachable.rfl) fun hne ↦ ((hG hne).preconnected
    ⟨v₁, subset_union_left.trans (M✶.subset_closure _ (union_subset (hAE _) (hAE _)))⟩
    ⟨v₂, subset_union_right.trans (M✶.subset_closure _ (union_subset (hAE _) (hAE _)))⟩).map
    (SimpleGraph.Hom.comap _ G)
/-- When `∀ i, A i ⊆ M.E`, every `(e, A)`-presenting graph is preconnected. -/
theorem IsPresentingGraph.preconnected {V : Type*} {G : SimpleGraph V} (hAE : ∀ i, A i ⊆ M.E)
    (hG : IsPresentingGraph M e A G) : G.Preconnected := let ⟨_, hφ⟩ := hG; hφ.preconnected hAE
/-- When `∀ i, A i ⊆ M.E`, `⊤` on `{i : ι // e ∈ A i}` has presenting map `Equiv.refl _`. -/
theorem top_isPresentingMap (e : α) (hAE : ∀ i, A i ⊆ M.E) :
    IsPresentingMap M e A (⊤ : SimpleGraph {i : ι // e ∈ A i}) (Equiv.refl _) := fun v₁ _ _ ↦ by
  rw [SimpleGraph.induce_top, SimpleGraph.connected_top_iff]
  exact ⟨⟨v₁, subset_union_left.trans (M✶.subset_closure _ (union_subset (hAE _) (hAE _)))⟩⟩
/-- When `∀ i, A i ⊆ M.E`, `⊤` on `{i : ι // e ∈ A i}` is an `(e, A)`-presenting graph. -/
theorem top_isPresentingGraph (e : α) (hAE : ∀ i, A i ⊆ M.E) :
    IsPresentingGraph M e A (⊤ : SimpleGraph {i : ι // e ∈ A i}) :=
  ⟨Equiv.refl _, top_isPresentingMap e hAE⟩
/-- On finite `V`, every `(e, A)`-presenting graph contains a minimal presenting subgraph. -/
theorem IsPresentingGraph.exists_minimal {V : Type*} [Finite V] {G : SimpleGraph V}
    (hG : IsPresentingGraph M e A G) : ∃ H ≤ G, IsMinimalPresentingGraph M e A H := by
  classical
  suffices ∀ (n : ℕ) (K : SimpleGraph V), K.edgeSet.ncard = n → IsPresentingGraph M e A K →
      ∃ H ≤ K, IsMinimalPresentingGraph M e A H from this G.edgeSet.ncard G rfl hG
  intro n; induction n using Nat.strongRecOn with | ind n ih =>
    intro K _ hK; by_cases hm : ∀ a ∈ K.edgeSet, ¬ IsPresentingGraph M e A (K.deleteEdges {a})
    · exact ⟨K, le_rfl, hK, hm⟩
    · push Not at hm; obtain ⟨a, ha, hKd⟩ := hm
      obtain ⟨H, hHK, hHm⟩ := ih (K.deleteEdges {a}).edgeSet.ncard (by
        have := ncard_sdiff_singleton_add_one ha (toFinite K.edgeSet)
        rw [← SimpleGraph.edgeSet_deleteEdges] at this; omega) _ rfl hKd
      exact ⟨H, hHK.trans (SimpleGraph.deleteEdges_le _), hHm⟩
/-- When `∀ i, A i ⊆ M.E`, every `(e, A)`-presenting tree is minimal presenting. -/
theorem IsTree.isMinimalPresentingGraph {V : Type*} {G : SimpleGraph V} (hAE : ∀ i, A i ⊆ M.E)
    (hT : G.IsTree) (hG : IsPresentingGraph M e A G) : IsMinimalPresentingGraph M e A G :=
  ⟨hG, Sym2.ind fun u v ha hdel ↦ (SimpleGraph.isBridge_iff.mp
    (SimpleGraph.isAcyclic_iff_forall_isBridge.mp hT.isAcyclic ha)) (hdel.preconnected hAE u v)⟩
/-- Every minimal `(e, A)`-presenting graph embeds on `{i // e ∈ A i}` with map `Equiv.refl _`. -/
theorem IsMinimalPresentingGraph.exists_on_id {V : Type*} {G : SimpleGraph V}
    (hG : IsMinimalPresentingGraph M e A G) :
    ∃ H : SimpleGraph {i : ι // e ∈ A i}, Nonempty (G ≃g H) ∧
      IsPresentingMap M e A H (Equiv.refl _) ∧ IsMinimalPresentingGraph M e A H :=
  let ⟨φ, hφ⟩ := hG.1; let f : G ≃g G.comap φ.symm := ⟨φ, fun {_ _} ↦ by simp⟩
  ⟨G.comap φ.symm, ⟨f⟩, Equiv.symm_trans_self φ ▸ hφ.iso f, hG.iso f⟩
end Presenting

/-! ### 3. Benchmark Minimal Presenting Graphs (Figure 1) -/
/-- Ground set `{0, 1, 2, 3, 4, 5, 6}` for the first Figure 1 matroid. -/
def fig1Ground₁ : Set ℕ := {0, 1, 2, 3, 4, 5, 6}
/-- Presentation family `A₁ = ![{0,1,2}, {0,3,4}, {0,5,6}]` (Fig. 1a; text l.74 omits `e`). -/
def fig1Family₁ : Fin 3 → Set ℕ := ![{0, 1, 2}, {0, 3, 4}, {0, 5, 6}]
/-- First Figure 1 transversal matroid. -/
def fig1Matroid₁ : Matroid ℕ := Matroid.transversalMatroid fig1Ground₁ fig1Family₁
/-- Ground set `{0, 1, 2, 3, 4, 5, 6, 7, 8}` for the second Figure 1 matroid. -/
def fig1Ground₂ : Set ℕ := {0, 1, 2, 3, 4, 5, 6, 7, 8}
/-- Presentation family `A₂ = ![{0,1,2,3,4}, {0,3,4,5,6}, {0,5,6,7,8}]` (Subfigure (b)). -/
def fig1Family₂ : Fin 3 → Set ℕ := ![{0, 1, 2, 3, 4}, {0, 3, 4, 5, 6}, {0, 5, 6, 7, 8}]
/-- Second Figure 1 transversal matroid. -/
def fig1Matroid₂ : Matroid ℕ := Matroid.transversalMatroid fig1Ground₂ fig1Family₂
/-- Ground set `{0, 1, 2, 3, 4}` for the third Figure 1 matroid. -/
def fig1Ground₃ : Set ℕ := {0, 1, 2, 3, 4}
/-- Constant presentation family `A₃ = fun _ : Fin 4 ↦ {0, 1, 2, 3, 4}` (Subfigure (c)). -/
def fig1Family₃ : Fin 4 → Set ℕ := fun _ ↦ {0, 1, 2, 3, 4}
/-- Third Figure 1 transversal matroid. -/
def fig1Matroid₃ : Matroid ℕ := Matroid.transversalMatroid fig1Ground₃ fig1Family₃

private lemma fin3_dual_closure_pair_eq {E : Set ℕ} {A : Fin 3 → Set ℕ} (hAE : ∀ m, A m ⊆ E)
    {i j k : Fin 3} (hij : i ≠ j) (hki : k ≠ i) (hkj : k ≠ j) {x y : ℕ} (hxy : x ≠ y)
    (hxy_mem : ∀ a, (x ∈ A a ↔ a = k) ∧ (y ∈ A a ↔ a = k)) :
    {u : Fin 3 | A u ⊆ (Matroid.transversalMatroid E A)✶.closure (A i ∪ A j)} = {i, j} := by
  let M := Matroid.transversalMatroid E A; ext u
  simp only [mem_ofPred_eq, mem_insert_iff, mem_singleton_iff]
  refine ⟨fun hu ↦ ?_, fun h ↦ h.elim
    (fun h ↦ h ▸ subset_union_left.trans (M✶.subset_closure _ (union_subset (hAE _) (hAE _))))
    (fun h ↦ h ▸ subset_union_right.trans (M✶.subset_closure _ (union_subset (hAE _) (hAE _))))⟩
  by_contra hnot; push Not at hnot
  have huk : u = k := by clear hu hxy_mem M; revert i j k u hij hki hkj hnot; decide
  have hxE := hAE k ((hxy_mem k).1.mpr rfl); have hyE := hAE k ((hxy_mem k).2.mpr rfl)
  have hC : M.IsCircuit {x, y} := Matroid.isCircuit_iff_dep_forall_sdiff_singleton_indep.mpr
    ⟨⟨fun hind ↦ let ⟨_, g, hg, hm⟩ := Matroid.transversalMatroid_indep_iff.mp hind
      hxy (Subtype.mk.inj (hg (((hxy_mem _).1.mp (hm ⟨x, by simp⟩)).trans
        ((hxy_mem _).2.mp (hm ⟨y, by simp⟩)).symm))), pair_subset hxE hyE⟩, fun z hz ↦ by
      rcases hz with rfl | rfl
      · exact (pair_sdiff_left hxy).symm ▸ Matroid.transversalMatroid_indep_iff.mpr
          ⟨by simp [hyE], Matroid.isPartialTransversal_singleton_iff.mpr ⟨k, by simp [hxy_mem]⟩⟩
      · exact (pair_sdiff_right hxy).symm ▸ Matroid.transversalMatroid_indep_iff.mpr
          ⟨by simp [hxE], Matroid.isPartialTransversal_singleton_iff.mpr ⟨k, by simp [hxy_mem]⟩⟩⟩
  have hfl := (Matroid.isFlat_iff_compl_isCyclic_dual (F := E \ {x, y}) (M := M✶)).mpr
    ⟨by simp [M], by simpa [M, Matroid.dual_dual, sdiff_sdiff_cancel_left (pair_subset hxE hyE)]
      using hC.isCyclic⟩
  have hsub (m : Fin 3) (hm : m ≠ k) : A m ⊆ E \ {x, y} := fun z hz ↦ ⟨hAE m hz, fun hm' ↦ hm'.elim
    (fun h ↦ hm ((hxy_mem m).1.mp (h ▸ hz))) fun h ↦ hm ((hxy_mem m).2.mp (h ▸ hz))⟩
  exact ((M✶.closure_subset_closure (union_subset (hsub i hki.symm) (hsub j hkj.symm))).trans_eq
    hfl.closure ((huk ▸ hu) ((hxy_mem k).1.mpr rfl))).2 (by simp)
private lemma adj_of_induce_pair_connected {V : Type*} {G : SimpleGraph V} {u v : V}
    (hne : u ≠ v) (hconn : (G.induce ({u, v} : Set V)).Connected) : G.Adj u v := by
  obtain ⟨w⟩ := hconn.preconnected ⟨u, by simp⟩ ⟨v, by simp⟩
  cases w with | nil => exact (hne rfl).elim | @cons _ z _ hadj _ =>
    exact (z.2.elim (fun hzu ↦ (hadj.ne (Subtype.ext hzu.symm)).elim) id) ▸ hadj
private lemma fig1a_sub_ground (i : Fin 3) : fig1Family₁ i ⊆ fig1Ground₁ := by
  fin_cases i <;> intro x hx <;> simp [fig1Family₁, fig1Ground₁] at hx ⊢ <;> omega
private lemma fig1a_set_pair {i j : Fin 3} (hij : i ≠ j) : {u : Fin 3 | fig1Family₁ u ⊆
    fig1Matroid₁✶.closure (fig1Family₁ i ∪ fig1Family₁ j)} = {i, j} := by
  obtain ⟨k, hki, hkj⟩ : ∃ k : Fin 3, k ≠ i ∧ k ≠ j := by
    fin_cases i <;> fin_cases j <;> first | exact (hij rfl).elim | decide
  exact fin3_dual_closure_pair_eq fig1a_sub_ground hij hki hkj (x := 2 * k.1 + 1)
    (y := 2 * k.1 + 2) (by omega) fun a ↦ by fin_cases k <;> fin_cases a <;> simp [fig1Family₁]
/-- Canonical vertex bijection `Fin 3 ≃ {i : Fin 3 // 0 ∈ fig1Family₁ i}`. -/
def fig1Equiv₁ : Fin 3 ≃ {i : Fin 3 // 0 ∈ fig1Family₁ i} :=
  ⟨fun i ↦ ⟨i, by fin_cases i <;> simp [fig1Family₁]⟩, Subtype.val,
    fun _ ↦ rfl, fun _ ↦ Subtype.ext rfl⟩
/-- Every `(0, fig1Family₁)`-presenting graph on `Fin 3` is `⊤`. -/
theorem fig1a_unique (G : SimpleGraph (Fin 3))
    (hG : IsPresentingGraph fig1Matroid₁ 0 fig1Family₁ G) : G = ⊤ := by
  obtain ⟨φ, hφ⟩ := hG; ext u v; simp only [SimpleGraph.top_adj]
  refine ⟨fun hadj ↦ hadj.ne, fun huv ↦ adj_of_induce_pair_connected huv ?_⟩
  have hS : {w : Fin 3 | fig1Family₁ (φ w).1 ⊆
      fig1Matroid₁✶.closure (fig1Family₁ (φ u).1 ∪ fig1Family₁ (φ v).1)} = {u, v} := by
    ext w; simpa [Subtype.coe_inj, φ.injective.eq_iff] using
      Set.ext_iff.mp (fig1a_set_pair fun h ↦ huv (φ.injective (Subtype.ext h))) (φ w).1
  exact hS ▸ hφ huv
/-- `⊤ : SimpleGraph (Fin 3)` is a minimal `(0, fig1Family₁)`-presenting graph. -/
theorem fig1a_isMinimalPresentingGraph :
    IsMinimalPresentingGraph fig1Matroid₁ 0 fig1Family₁ (⊤ : SimpleGraph (Fin 3)) := by
  refine ⟨(top_isPresentingGraph (M := fig1Matroid₁) 0 fig1a_sub_ground).iso ⟨fig1Equiv₁.symm,
    fun {_ _} ↦ by simp [fig1Equiv₁.symm.injective.ne_iff]⟩, fun a ha hdel ↦ ?_⟩
  rw [← fig1a_unique _ hdel, SimpleGraph.edgeSet_deleteEdges] at ha; exact ha.2 rfl
/-- The minimal `(0, fig1Family₁)`-presenting graph `⊤ : SimpleGraph (Fin 3)` is not a tree. -/
theorem fig1a_not_isTree : ¬ (⊤ : SimpleGraph (Fin 3)).IsTree := fun hT ↦ by
  have hcard := hT.card_edgeFinset
  rw [SimpleGraph.card_edgeFinset_top_eq_card_choose_two] at hcard; simp at hcard
/-- Canonical vertex bijection `Fin 3 ≃ {i : Fin 3 // 0 ∈ fig1Family₂ i}`. -/
def fig1Equiv₂ : Fin 3 ≃ {i : Fin 3 // 0 ∈ fig1Family₂ i} :=
  ⟨fun i ↦ ⟨i, by fin_cases i <;> simp [fig1Family₂]⟩, Subtype.val,
    fun _ ↦ rfl, fun _ ↦ Subtype.ext rfl⟩
private lemma fig1b_sub_ground (i : Fin 3) : fig1Family₂ i ⊆ fig1Ground₂ := by
  fin_cases i <;> intro x hx <;> simp [fig1Family₂, fig1Ground₂] at hx ⊢ <;> omega
private lemma fig1b_set_01 : {u : Fin 3 | fig1Family₂ u ⊆
    fig1Matroid₂✶.closure (fig1Family₂ 0 ∪ fig1Family₂ 1)} = {0, 1} :=
  fin3_dual_closure_pair_eq fig1b_sub_ground (k := 2) (by decide) (by decide) (by decide)
    (x := 7) (y := 8) (by omega) fun a ↦ by fin_cases a <;> simp [fig1Family₂]
private lemma fig1b_set_12 : {u : Fin 3 | fig1Family₂ u ⊆
    fig1Matroid₂✶.closure (fig1Family₂ 1 ∪ fig1Family₂ 2)} = {1, 2} :=
  fin3_dual_closure_pair_eq fig1b_sub_ground (k := 0) (by decide) (by decide) (by decide)
    (x := 1) (y := 2) (by omega) fun a ↦ by fin_cases a <;> simp [fig1Family₂]
/-- `SimpleGraph.pathGraph 3` admits `fig1Equiv₂` as a `(0, fig1Family₂)`-presenting map. -/
theorem fig1b_isPresentingMap :
    IsPresentingMap fig1Matroid₂ 0 fig1Family₂ (SimpleGraph.pathGraph 3) fig1Equiv₂ := by
  intro v₁ v₂ hne
  have hadj {u v : Fin 3} (h : (SimpleGraph.pathGraph 3).Adj u v) :
      ((SimpleGraph.pathGraph 3).induce {u, v}).Connected :=
    let h' : ((SimpleGraph.pathGraph 3).induce {u, v}).Adj ⟨u, by simp⟩ ⟨v, by simp⟩ := h
    { preconnected := fun ⟨_, a⟩ ⟨_, b⟩ ↦ by
        rcases a with rfl | rfl <;> rcases b with rfl | rfl
        exacts [.rfl, h'.reachable, h'.symm.reachable, .rfl]
      nonempty := ⟨⟨u, by simp⟩⟩ }
  have h02 : {u : Fin 3 | fig1Family₂ u ⊆
      fig1Matroid₂✶.closure (fig1Family₂ 0 ∪ fig1Family₂ 2)} = univ :=
    eq_univ_of_forall fun k ↦ (fig1b_sub_ground k).trans <| (show fig1Family₂ 0 ∪ fig1Family₂ 2 =
      fig1Ground₂ by ext x; simp [fig1Family₂, fig1Ground₂]; omega) ▸
      fig1Matroid₂✶.subset_closure fig1Ground₂ (by simp [fig1Matroid₂])
  have hU : ((SimpleGraph.pathGraph 3).induce (univ : Set (Fin 3))).Connected :=
    (SimpleGraph.Iso.connected_iff ⟨Equiv.Set.univ _, fun {_ _} ↦ Iff.rfl⟩).mpr
      (SimpleGraph.isTree_pathGraph_add_one 2).connected
  fin_cases v₁ <;> fin_cases v₂
  exacts [(hne rfl).elim, fig1b_set_01 ▸ hadj (by simp [SimpleGraph.pathGraph_adj]), h02 ▸ hU,
    (union_comm _ _ ▸ fig1b_set_01) ▸ hadj (by simp [SimpleGraph.pathGraph_adj]), (hne rfl).elim,
    fig1b_set_12 ▸ hadj (by simp [SimpleGraph.pathGraph_adj]), (union_comm _ _ ▸ h02) ▸ hU,
    (union_comm _ _ ▸ fig1b_set_12) ▸ hadj (by simp [SimpleGraph.pathGraph_adj]), (hne rfl).elim]
/-- `SimpleGraph.pathGraph 3` is a minimal `(0, fig1Family₂)`-presenting graph. -/
theorem fig1b_isMinimalPresentingGraph :
    IsMinimalPresentingGraph fig1Matroid₂ 0 fig1Family₂ (SimpleGraph.pathGraph 3) :=
  IsTree.isMinimalPresentingGraph (fun i ↦ by simpa [fig1Matroid₂] using fig1b_sub_ground i)
    (SimpleGraph.isTree_pathGraph_add_one 2) ⟨fig1Equiv₂, fig1b_isPresentingMap⟩
/-- Every `(0, fig1Family₂)`-presenting graph with `fig1Equiv₂` contains `pathGraph 3`. -/
theorem fig1b_pathGraph_le_of_isPresentingMap (G : SimpleGraph (Fin 3))
    (hG : IsPresentingMap fig1Matroid₂ 0 fig1Family₂ G fig1Equiv₂) :
    SimpleGraph.pathGraph 3 ≤ G := by
  have h01 := adj_of_induce_pair_connected (by decide) (fig1b_set_01 ▸ hG (by decide))
  have h12 := adj_of_induce_pair_connected (by decide) (fig1b_set_12 ▸ hG (by decide))
  intro u v huv; rw [SimpleGraph.pathGraph_adj] at huv
  fin_cases u <;> fin_cases v <;> simp at huv; exacts [h01, h01.symm, h12, h12.symm]
/-- `pathGraph 3` is the unique minimal `(0, fig1Family₂)`-presenting graph for `fig1Equiv₂`. -/
theorem fig1b_eq_pathGraph_of_isMinimal (G : SimpleGraph (Fin 3))
    (hmap : IsPresentingMap fig1Matroid₂ 0 fig1Family₂ G fig1Equiv₂)
    (hmin : IsMinimalPresentingGraph fig1Matroid₂ 0 fig1Family₂ G) :
    G = SimpleGraph.pathGraph 3 := by
  have hle := fig1b_pathGraph_le_of_isPresentingMap G hmap
  refine le_antisymm ?_ hle; by_contra hnot
  obtain ⟨a, haG, haP⟩ := not_subset.mp (mt SimpleGraph.edgeSet_subset_edgeSet.mp hnot)
  exact hmin.2 a haG ⟨fig1Equiv₂, fig1b_isPresentingMap.mono fun u v huv ↦
    SimpleGraph.deleteEdges_adj.mpr ⟨hle huv, fun h_eq ↦ haP (h_eq ▸ huv)⟩⟩
/-- Canonical vertex bijection `Fin 4 ≃ {i : Fin 4 // 0 ∈ fig1Family₃ i}`. -/
def fig1Equiv₃ : Fin 4 ≃ {i : Fin 4 // 0 ∈ fig1Family₃ i} :=
  ⟨fun i ↦ ⟨i, by simp [fig1Family₃]⟩, Subtype.val, fun _ ↦ rfl, fun _ ↦ Subtype.ext rfl⟩
/-- Any graph `T : SimpleGraph (Fin 4)` is `(0, fig1Family₃)`-presenting iff `T` is connected. -/
theorem fig1c_isPresentingGraph_iff (T : SimpleGraph (Fin 4)) :
    IsPresentingGraph fig1Matroid₃ 0 fig1Family₃ T ↔ T.Connected := by
  have huniv (φ : Fin 4 ≃ {i : Fin 4 // 0 ∈ fig1Family₃ i}) (v₁ v₂ : Fin 4) :
      {u : Fin 4 | fig1Family₃ (φ u).1 ⊆
        fig1Matroid₃✶.closure (fig1Family₃ (φ v₁).1 ∪ fig1Family₃ (φ v₂).1)} = univ :=
    eq_univ_of_forall fun _ ↦ by simpa [fig1Family₃] using
      fig1Matroid₃✶.subset_closure _ (by simp [fig1Matroid₃, fig1Ground₃])
  have hiso : T ≃g T.induce (univ : Set (Fin 4)) := ⟨(Equiv.Set.univ _).symm, Iff.rfl⟩
  exact ⟨fun ⟨φ, hφ⟩ ↦ hiso.connected_iff.mpr (huniv φ 0 1 ▸ hφ (show (0 : Fin 4) ≠ 1 by decide)),
    fun hT ↦ ⟨fig1Equiv₃, fun v₁ v₂ _ ↦ huniv fig1Equiv₃ v₁ v₂ ▸ hiso.connected_iff.mp hT⟩⟩
/-- A graph `T : SimpleGraph (Fin 4)` is minimal `(0, fig1Family₃)`-presenting iff `T.IsTree`. -/
theorem fig1c_isMinimalPresentingGraph_iff (T : SimpleGraph (Fin 4)) :
    IsMinimalPresentingGraph fig1Matroid₃ 0 fig1Family₃ T ↔ T.IsTree :=
  ⟨fun ⟨hpres, hdel⟩ ↦ let hc := (fig1c_isPresentingGraph_iff T).mp hpres; ⟨hc,
    SimpleGraph.isAcyclic_iff_forall_isBridge.mpr fun a ha ↦ by_contra fun hnot ↦ hdel a ha
      ((fig1c_isPresentingGraph_iff _).mpr
        (hc.preconnected.connected_deleteEdges_of_not_isBridge hnot))⟩, fun hT ↦
    IsTree.isMinimalPresentingGraph (fun _ ↦ by simp [fig1Matroid₃, fig1Family₃, fig1Ground₃])
      hT ((fig1c_isPresentingGraph_iff T).mpr hT.connected)⟩

/-! ### 4. Section 3 Single-Element Deletion Lemmas -/
/-- Induced-subgraph preconnectedness on flats `F` of `M` for an `(e, A)`-presenting map. -/
theorem IsPresentingMap.preconnected_induce_of_isFlat {V ι α : Type*} {M : Matroid α} {e : α}
    {A : ι → Set α} {G : SimpleGraph V} {φ : V ≃ {i : ι // e ∈ A i}}
    (hG : IsPresentingMap M✶ e A G φ) {F : Set α} (hF : M.IsFlat F) :
    (G.induce {u : V | (φ u).1 ∈ presentedSubsetsAt e A F}).Preconnected := by
  intro u₁ u₂; obtain rfl | hne := eq_or_ne u₁ u₂; · exact SimpleGraph.Reachable.rfl
  have hSub := union_subset (u₁.2.1.trans hF.subset_ground) (u₂.2.1.trans hF.subset_ground)
  have hS₀S : {w : V | A (φ w).1 ⊆ (M✶)✶.closure (A (φ u₁.1).1 ∪ A (φ u₂.1).1)} ⊆
      {u : V | (φ u).1 ∈ presentedSubsetsAt e A F} := fun w hw ↦ ⟨hw.trans <|
    (Matroid.dual_dual M).symm ▸ (M.closure_subset_closure
      (union_subset u₁.2.1 u₂.2.1)).trans_eq hF.closure, (φ w).2⟩
  exact ((hG fun h ↦ hne (Subtype.ext h)).preconnected
    ⟨u₁.1, by simp [Matroid.dual_dual, subset_union_left.trans (M.subset_closure _ hSub)]⟩
    ⟨u₂.1, by simp [Matroid.dual_dual, subset_union_right.trans (M.subset_closure _ hSub)]⟩).map
    ({ toFun := fun w ↦ ⟨w.1, hS₀S w.2⟩, map_rel' := id } : G.induce _ →g G.induce _)
/-- Induced-subgraph connectedness on cyclic flats `F` of `M` containing `e`. -/
theorem IsPresentingMap.connected_induce_of_isCyclicFlat {V ι α : Type*} [Finite ι]
    {M : Matroid α} [M.Finite] {e : α} {A : ι → Set α} {G : SimpleGraph V}
    {φ : V ≃ {i : ι // e ∈ A i}} (hA : IsPresentation M✶ A)
    (hG : IsPresentingMap M✶ e A G φ) {F : Set α} (hF : M.IsCyclicFlat F) (heF : e ∈ F) :
    (G.induce {u : V | (φ u).1 ∈ presentedSubsetsAt e A F}).Connected :=
  let ⟨j, hjF, heAj⟩ :=
    mem_iUnion₂.mp ((eq_biUnion_presentedSubsets_of_isCyclicFlat hA hF) ▸ heF)
  { preconnected := hG.preconnected_induce_of_isFlat hF.isFlat
    nonempty := ⟨⟨φ.symm ⟨j, heAj⟩, by simpa using ⟨mem_presentedSubsets_iff.mp hjF, heAj⟩⟩⟩ }
private lemma deleteElem_isCyclic_of_isCyclic {α : Type*} {M : Matroid α} {e : α} {X : Set α}
    (hX : (M ＼ {e}).IsCyclicFlat X) : M.IsCyclic X := Matroid.isCyclic_iff_subset_cyclicCore.mpr
  ⟨(by simpa [Matroid.delete_ground] using hX.subset_ground : X ⊆ M.E \ {e}).trans sdiff_subset,
    fun _ hxX ↦ let ⟨C, hC, hCX, hxC⟩ :=
      Matroid.mem_cyclicCore_iff.mp (hX.isCyclic.cyclicCore_eq.symm ▸ hxX)
    Matroid.mem_cyclicCore_iff.mpr ⟨C, (Matroid.delete_isCircuit_iff.mp hC).1, hCX, hxC⟩⟩
private lemma deleteElem_closure_sdiff_eq {α : Type*} {M : Matroid α} {e : α} {X : Set α}
    (hX : (M ＼ {e}).IsFlat X) (heX : e ∉ X) : M.closure X \ {e} = X := by
  simpa [Matroid.delete_closure_eq, sdiff_singleton_eq_self heX] using hX.closure
private lemma closure_eq_insert_of_mem_closure {α : Type*} {M : Matroid α} {e : α} {X : Set α}
    (hX : (M ＼ {e}).IsFlat X) (hXE : X ⊆ M.E \ {e}) (hecl : e ∈ M.closure X) :
    M.closure X = insert e X := Subset.antisymm (fun _ hy ↦ (eq_or_ne _ e).imp id fun hye ↦
  (deleteElem_closure_sdiff_eq hX fun h ↦ (hXE h).2 rfl) ▸ ⟨hy, hye⟩)
  (insert_subset hecl (M.subset_closure X (hXE.trans sdiff_subset)))
/-- If `presentedSubsetsAt e A (insert e X) = ∅`, a cyclic flat `X` of `M ＼ {e}` is one of `M`. -/
theorem isCyclicFlat_of_deleteElem_isCyclicFlat_of_empty {ι α : Type*} [Finite ι]
    {M : Matroid α} [M.Finite] {A : ι → Set α} (hA : IsPresentation M✶ A) {e : α}
    {X : Set α} (hX : (M ＼ {e}).IsCyclicFlat X)
    (hempty : presentedSubsetsAt e A (insert e X) = ∅) : M.IsCyclicFlat X := by
  have hXE : X ⊆ M.E \ {e} := by simpa [Matroid.delete_ground] using hX.subset_ground
  have heX : e ∉ X := fun h ↦ (hXE h).2 rfl; have hX_cyc := deleteElem_isCyclic_of_isCyclic hX
  have he_not_cl : e ∉ M.closure X := fun hecl ↦ by
    have hCF : M.IsCyclicFlat (insert e X) :=
      closure_eq_insert_of_mem_closure hX.isFlat hXE hecl ▸ ⟨M.isFlat_closure X, hX_cyc.closure⟩
    obtain ⟨j, hj, heAj⟩ :=
      mem_iUnion₂.mp ((eq_biUnion_presentedSubsets_of_isCyclicFlat hA hCF) ▸ mem_insert e X)
    exact (hempty ▸ ⟨mem_presentedSubsets_iff.mp hj, heAj⟩ : j ∈ (∅ : Set ι))
  exact ⟨Matroid.isFlat_iff_closure_eq.mpr
    (sdiff_singleton_eq_self he_not_cl ▸ deleteElem_closure_sdiff_eq hX.isFlat heX), hX_cyc⟩
/-- Any cyclic flat `Z` of `M` not containing `e` remains a cyclic flat of `M ＼ {e}`. -/
theorem isCyclicFlat_deleteElem_of_isCyclicFlat {α : Type*} {M : Matroid α} {e : α} {Z : Set α}
    (hZ : M.IsCyclicFlat Z) (heZ : e ∉ Z) : (M ＼ {e}).IsCyclicFlat Z :=
  ⟨Matroid.isFlat_iff_closure_eq.mpr (by rw [Matroid.delete_closure_eq,
    sdiff_singleton_eq_self heZ, hZ.isFlat.closure, sdiff_singleton_eq_self heZ]),
    Matroid.isCyclic_iff_subset_cyclicCore.mpr
      ⟨by rw [Matroid.delete_ground]; exact subset_sdiff.mpr ⟨hZ.subset_ground, by simp [heZ]⟩,
      fun _ hxZ ↦ let ⟨C, hC, hCZ, hxC⟩ :=
        Matroid.mem_cyclicCore_iff.mp (hZ.isCyclic.cyclicCore_eq.symm ▸ hxZ)
      Matroid.mem_cyclicCore_iff.mpr ⟨C, Matroid.delete_isCircuit_iff.mpr
        ⟨hC, disjoint_singleton_right.mpr fun h ↦ heZ (hCZ h)⟩, hCZ, hxC⟩⟩⟩
/-- Symmetric edge-closure map `(M ＼ {e}).closure ((A u.1 ∪ A v.1) \ {e})`. -/
def deleteElemClosurePair {ι α : Type*} (M : Matroid α) (e : α) (A : ι → Set α) :
    Sym2 {i : ι // e ∈ A i} → Set α :=
  Sym2.lift ⟨fun u v ↦ (M ＼ {e}).closure ((A u.1 ∪ A v.1) \ {e}), fun _ _ ↦ by simp [union_comm]⟩
/-- Unfolding characterization of `deleteElemClosurePair`. -/
theorem deleteElemClosurePair_def {ι α : Type*} (M : Matroid α) (e : α) (A : ι → Set α)
    (a : Sym2 {i : ι // e ∈ A i}) : deleteElemClosurePair M e A a = Sym2.lift
    ⟨fun u v ↦ (M ＼ {e}).closure ((A u.1 ∪ A v.1) \ {e}), fun _ _ ↦ by simp [union_comm]⟩ a := rfl
/-- Evaluation of `deleteElemClosurePair` on a pair `s(u, v)`. -/
@[simp] theorem deleteElemClosurePair_mk {ι α : Type*} (M : Matroid α) (e : α) (A : ι → Set α)
    (u v : {i : ι // e ∈ A i}) :
    deleteElemClosurePair M e A s(u, v) = (M ＼ {e}).closure ((A u.1 ∪ A v.1) \ {e}) := rfl
private lemma ncard_partition_int {α β : Type*} {P : Set α} (hP : P.Finite) {S : Finset β}
    {Z : β} (hZS : Z ∉ S) {f : α → β} (hf : ∀ x ∈ P, f x = Z ∨ f x ∈ S) : (P.ncard : ℤ) =
    ({x ∈ P | f x = Z}.ncard : ℤ) + ∑ W ∈ S, ({x ∈ P | f x = W}.ncard : ℤ) := by
  classical
  have hfib (W : β) : ((hP.toFinset.filter fun x ↦ f x = W : Finset α) : Set α) =
      {x ∈ P | f x = W} := by ext x; simp [hP.mem_toFinset]
  suffices P.ncard = {x ∈ P | f x = Z}.ncard + ∑ W ∈ S, {x ∈ P | f x = W}.ncard by
    exact_mod_cast this
  rw [ncard_eq_toFinset_card P hP, Finset.card_eq_sum_card_fiberwise (t := insert Z S) fun x hx ↦
    Finset.mem_insert.mpr (hf x (hP.mem_toFinset.mp hx)), Finset.sum_insert hZS]
  simp_rw [← ncard_coe_finset, hfib]
private lemma ncard_edgeSet_closure_eq {ι α : Type*} {M : Matroid α} {e : α} {A : ι → Set α}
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
      have hmem (w : {i : ι // e ∈ A i}) (hw : A w.1 ⊆ A u.1.1 ∪ A v.1.1) :
          w.1 ∈ presentedSubsetsAt e A (insert e W) := ⟨fun x hx ↦ (eq_or_ne x e).elim
        (· ▸ mem_insert e W) fun h ↦ mem_insert_of_mem e (hsubW ⟨hw hx, h⟩), w.2⟩
      exact ⟨s(⟨u.1, hmem u.1 subset_union_left⟩, ⟨v.1, hmem v.1 subset_union_right⟩),
        ⟨ha, _, _, rfl, hcl⟩, by simp⟩
section DeletionLemmas
variable {ι α : Type*} [Fintype ι] {M : Matroid α} [M.Finite] {A : ι → Set α}
/-- If `A` presents `M✶` with `Fintype.card ι = M✶.rank`, `e ∈ M.E`, `X ⊆ M.E \ {e}`, and
`presentedSubsetsAt e A (insert e X)` is nonempty, then `e ∈ M.closure X`. -/
theorem mem_closure_of_nonempty_presentedSubsetsAt (hA : IsPresentation M✶ A)
    (hr : Fintype.card ι = M✶.rank) {e : α} (he : e ∈ M.E) {X : Set α} (hXE : X ⊆ M.E \ {e})
    (hne : (presentedSubsetsAt e A (insert e X)).Nonempty) : e ∈ M.closure X := by
  by_contra heF; let F : Set α := M.closure X; have hF : M.IsFlat F := M.isFlat_closure X
  obtain ⟨i₀, hi₀_sub, hi₀_e⟩ := hne
  have hpres_le : (presentedSubsets A F).ncard + 1 ≤ (presentedSubsets A (insert e F)).ncard :=
    (ncard_insert_of_notMem (fun h ↦ heF ((mem_presentedSubsets_iff.mp h) hi₀_e)) (toFinite _)) ▸
      ncard_le_ncard (insert_subset (mem_presentedSubsets_iff.mpr (hi₀_sub.trans
        (insert_subset_insert (M.subset_closure X (hXE.trans sdiff_subset)))))
        (presentedSubsets_mono A (subset_insert e F))) (toFinite _)
  have heRk := M.eRk_insert_eq_add_one (X := F) (by rw [hF.closure]; exact ⟨he, heF⟩)
  rw [← Matroid.cast_rk_eq (M.isRkFinite_set _), ← Matroid.cast_rk_eq (M.isRkFinite_set _)] at heRk
  have hF_rk : M.rk (insert e F) = M.rk F + 1 := by exact_mod_cast heRk
  have hF_nc : (insert e F).ncard = F.ncard + 1 :=
    ncard_insert_of_notMem heF (M.set_finite F hF.subset_ground)
  have := cotransversal_rk_add_presentedSubsets_eq_of_isFlat hA hr hF
  have := cotransversal_rk_add_presentedSubsets_le hA hr Subset.rfl
    (insert_subset he hF.subset_ground); omega
/-- If `(presentedSubsetsAt e A (insert e X)).Nonempty`, `insert e X` is cyclic flat in `M`. -/
theorem insert_isCyclicFlat_of_deleteElem_isCyclicFlat (hA : IsPresentation M✶ A)
    (hr : Fintype.card ι = M✶.rank) {e : α} (he : e ∈ M.E) {X : Set α}
    (hX : (M ＼ {e}).IsCyclicFlat X) (hne : (presentedSubsetsAt e A (insert e X)).Nonempty) :
    M.IsCyclicFlat (insert e X) :=
  have hXE : X ⊆ M.E \ {e} := by simpa [Matroid.delete_ground] using hX.subset_ground
  closure_eq_insert_of_mem_closure hX.isFlat hXE
      (mem_closure_of_nonempty_presentedSubsetsAt hA hr he hXE hne) ▸
    ⟨M.isFlat_closure X, (deleteElem_isCyclic_of_isCyclic hX).closure⟩
private lemma deleteElem_rk_insert_aux (hA : IsPresentation M✶ A)
    (hr : Fintype.card ι = M✶.rank) {e : α} (he : e ∈ M.E) {X : Set α} (hXE : X ⊆ M.E \ {e})
    (hne : (presentedSubsetsAt e A (insert e X)).Nonempty) :
    M.rk (insert e X) = (M ＼ {e}).rk X ∧ (presentedSubsets A (insert e X)).ncard =
      (presentedSubsets A X).ncard + (presentedSubsetsAt e A (insert e X)).ncard ∧
      (insert e X).ncard = X.ncard + 1 ∧ 0 < (presentedSubsetsAt e A (insert e X)).ncard :=
  have heX : e ∉ X := fun h ↦ (hXE h).2 rfl
  ⟨by rw [← M.rk_closure_eq (insert e X), Matroid.closure_insert_eq_of_mem_closure
      (mem_closure_of_nonempty_presentedSubsetsAt hA hr he hXE hne), M.rk_closure_eq,
      Matroid.delete_rk_eq, sdiff_singleton_eq_self heX], presentedSubsets_insert_ncard_eq A heX,
    ncard_insert_of_notMem heX (M.set_finite X (hXE.trans sdiff_subset)),
    (ncard_pos (toFinite _)).mpr hne⟩
/-- Deletion rank upper bound for a co-transversal matroid under `Fintype.card ι = M✶.rank`. -/
theorem deleteElem_rk_add_presentedSubsets_le (hA : IsPresentation M✶ A)
    (hr : Fintype.card ι = M✶.rank) {e : α} (he : e ∈ M.E) {X : Set α}
    (hXE : X ⊆ (M ＼ {e}).E) : (M ＼ {e}).rk X + (presentedSubsets A X).ncard +
      ((presentedSubsetsAt e A (insert e X)).ncard - 1) ≤ X.ncard := by
  have hXE' : X ⊆ M.E \ {e} := by simpa [Matroid.delete_ground] using hXE
  rcases (presentedSubsetsAt e A (insert e X)).eq_empty_or_nonempty with hempty | hne
  · simpa [hempty, Matroid.delete_rk_eq, sdiff_singleton_eq_self fun h ↦ (hXE' h).2 rfl] using
      cotransversal_rk_add_presentedSubsets_le hA hr Subset.rfl (hXE'.trans sdiff_subset)
  · obtain ⟨_, _, _, _⟩ := deleteElem_rk_insert_aux hA hr he hXE' hne
    have := cotransversal_rk_add_presentedSubsets_le hA hr Subset.rfl
      (insert_subset he (hXE'.trans sdiff_subset)); omega
/-- Exact deletion rank identity on cyclic flats of `M ＼ {e}` when `card ι = M✶.rank`. -/
theorem deleteElem_rk_add_presentedSubsets_eq_of_isCyclicFlat (hA : IsPresentation M✶ A)
    (hr : Fintype.card ι = M✶.rank) {e : α} (he : e ∈ M.E) {X : Set α}
    (hX : (M ＼ {e}).IsCyclicFlat X) : (M ＼ {e}).rk X + (presentedSubsets A X).ncard +
      ((presentedSubsetsAt e A (insert e X)).ncard - 1) = X.ncard := by
  have hXE' : X ⊆ M.E \ {e} := by simpa [Matroid.delete_ground] using hX.subset_ground
  rcases (presentedSubsetsAt e A (insert e X)).eq_empty_or_nonempty with hempty | hne
  · simpa [hempty, Matroid.delete_rk_eq, sdiff_singleton_eq_self fun h ↦ (hXE' h).2 rfl] using
      cotransversal_rk_add_presentedSubsets_eq_of_isFlat hA hr
        (isCyclicFlat_of_deleteElem_isCyclicFlat_of_empty hA hX hempty).isFlat
  · obtain ⟨_, _, _, _⟩ := deleteElem_rk_insert_aux hA hr he hXE' hne
    have := cotransversal_rk_add_presentedSubsets_eq_of_isFlat hA hr
      (insert_isCyclicFlat_of_deleteElem_isCyclicFlat hA hr he hX hne).isFlat; omega
/-- For distinct `i ≠ j` with `e ∈ A i` and `e ∈ A j`, `(M ＼ {e}).closure ((A i ∪ A j) \ {e})`
is a cyclic flat of `M ＼ {e}`. -/
theorem isCyclicFlat_deleteElem_closure_union (hA : IsPresentation M✶ A)
    (hr : Fintype.card ι = M✶.rank) {e : α} (he : e ∈ M.E) {i j : ι} (hij : i ≠ j)
    (hei : e ∈ A i) (hej : e ∈ A j) :
    (M ＼ {e}).IsCyclicFlat ((M ＼ {e}).closure ((A i ∪ A j) \ {e})) := by
  let F' : Set α := (M ＼ {e}).closure ((A i ∪ A j) \ {e})
  have hF'_fl : (M ＼ {e}).IsFlat F' := (M ＼ {e}).isFlat_closure _
  have hF'_sub : F' ⊆ M.E \ {e} := by simpa [Matroid.delete_ground] using hF'_fl.subset_ground
  have heF' : e ∉ F' := fun h ↦ (hF'_sub h).2 rfl
  have hU_sub : (A i ∪ A j) \ {e} ⊆ F' := (M ＼ {e}).subset_closure _ (by
    rw [Matroid.delete_ground]; exact sdiff_subset_sdiff_left
      (union_subset (by simpa using hA.subset_ground i) (by simpa using hA.subset_ground j)))
  have hmem {k : ι} (hk : A k \ {e} ⊆ F') : A k ⊆ insert e F' := fun x hx ↦
    (eq_or_ne x e).elim (· ▸ mem_insert e F') fun h ↦ mem_insert_of_mem e (hk ⟨hx, h⟩)
  have hi_ins := hmem fun _ hx ↦ hU_sub ⟨Or.inl hx.1, hx.2⟩
  have hj_ins := hmem fun _ hx ↦ hU_sub ⟨Or.inr hx.1, hx.2⟩
  have hecl := mem_closure_of_nonempty_presentedSubsetsAt hA hr he hF'_sub ⟨i, hi_ins, hei⟩
  refine ⟨hF'_fl, Matroid.isCyclic_iff_subset_cyclicCore.mpr
    ⟨hF'_fl.subset_ground, fun x hxF' ↦ ?_⟩⟩
  by_contra hx_nc; let F₁ : Set α := F' \ {x}; have heF₁ : e ∉ F₁ := fun h ↦ heF' h.1
  have hF₁_fl : (M ＼ {e}).IsFlat F₁ := Matroid.isFlat_iff_closure_eq.mpr <| Subset.antisymm
    (fun y hycl ↦ ⟨((M ＼ {e}).closure_subset_closure sdiff_subset).trans_eq hF'_fl.closure hycl, by
      rintro rfl; obtain ⟨C, hCs, hC, hyC⟩ := Matroid.exists_isCircuit_of_mem_closure hycl (·.2 rfl)
      exact hx_nc (Matroid.mem_cyclicCore_iff.mpr
        ⟨C, hC, hCs.trans (insert_subset hxF' sdiff_subset), hyC⟩)⟩)
    ((M ＼ {e}).subset_closure _ (sdiff_subset.trans hF'_fl.subset_ground))
  have hx_ij : x ∈ A i ∪ A j := not_not.mp fun hx_not ↦ (((M ＼ {e}).closure_subset_closure
    fun y hy ↦ (⟨hU_sub hy, fun hyx ↦ hx_not (hyx ▸ hy.1)⟩ : y ∈ F₁)).trans_eq
      hF₁_fl.closure hxF').2 rfl
  let K₁ : Set α := M.closure F₁; have hK₁_fl : M.IsFlat K₁ := M.isFlat_closure F₁
  have hF₁_K₁ : F₁ ⊆ K₁ := M.subset_closure F₁ (sdiff_subset.trans (hF'_sub.trans sdiff_subset))
  have hK₁_sub : K₁ ⊆ insert e F₁ := fun y hy ↦ (eq_or_ne y e).elim (fun h ↦ h ▸ mem_insert e F₁)
    fun hye ↦ mem_insert_of_mem e ((deleteElem_closure_sdiff_eq hF₁_fl heF₁) ▸ ⟨hy, hye⟩)
  have hxK₁ : x ∉ K₁ := fun hx ↦ (hK₁_sub hx).elim (fun h ↦ heF' (h ▸ hxF')) fun h ↦ h.2 rfl
  have hrk_eq : M.rk (insert e F') = M.rk K₁ + 1 := by
    have heRk := (M ＼ {e}).eRk_insert_eq_add_one ⟨hF'_fl.subset_ground hxF',
      by rw [hF₁_fl.closure]; exact fun h ↦ h.2 rfl⟩
    rw [insert_sdiff_singleton, insert_eq_of_mem hxF', ← Matroid.cast_rk_eq
      ((M ＼ {e}).isRkFinite_set F'), ← Matroid.cast_rk_eq ((M ＼ {e}).isRkFinite_set F₁),
      Matroid.delete_rk_eq, sdiff_singleton_eq_self heF', Matroid.delete_rk_eq,
      sdiff_singleton_eq_self heF₁, ← M.rk_closure_eq F', ← Matroid.closure_insert_eq_of_mem_closure
      hecl, M.rk_closure_eq, ← M.rk_closure_eq F₁] at heRk; exact_mod_cast heRk
  have hF'fin := M.set_finite F' (hF'_sub.trans sdiff_subset)
  have hK₁_eq := cotransversal_rk_add_presentedSubsets_eq_of_isFlat hA hr hK₁_fl
  have hins_le := cotransversal_rk_add_presentedSubsets_le hA hr Subset.rfl
    (insert_subset he (hF'_sub.trans sdiff_subset))
  have hF'_nc : F'.ncard = F₁.ncard + 1 := (ncard_sdiff_singleton_add_one hxF' hF'fin).symm
  have hins_nc : (insert e F').ncard = F'.ncard + 1 := ncard_insert_of_notMem heF' hF'fin
  have hK₁_ins : K₁ ⊆ insert e F' := hK₁_sub.trans (insert_subset_insert sdiff_subset)
  by_cases heK₁ : e ∈ K₁
  · have hK₁_nc : K₁.ncard = F'.ncard := by rw [Subset.antisymm hK₁_sub
      (insert_subset heK₁ hF₁_K₁), ncard_insert_of_notMem heF₁ hF'fin.sdiff, ← hF'_nc]
    have h1 (k : ι) (hki : A k ⊆ insert e F') (hkx : x ∈ A k) := (ncard_insert_of_notMem
      (fun hk ↦ hxK₁ ((mem_presentedSubsets_iff.mp hk) hkx)) (toFinite _)) ▸ ncard_le_ncard
        (insert_subset (mem_presentedSubsets_iff.mpr hki) (presentedSubsets_mono A hK₁_ins))
        (toFinite _)
    have := hx_ij.elim (h1 i hi_ins) (h1 j hj_ins); omega
  · have hK₁_nc : K₁.ncard = F₁.ncard := congr_arg Set.ncard <| Subset.antisymm
      (fun _ hy ↦ (hK₁_sub hy).elim (fun h ↦ (heK₁ (h ▸ hy)).elim) id) hF₁_K₁
    have h2 := ncard_le_ncard (insert_subset (mem_presentedSubsets_iff.mpr hi_ins) (insert_subset
      (mem_presentedSubsets_iff.mpr hj_ins) (presentedSubsets_mono A hK₁_ins))) (toFinite _)
    rw [ncard_insert_of_notMem (fun h ↦ (mem_insert_iff.mp h).elim hij fun hm ↦
      heK₁ ((mem_presentedSubsets_iff.mp hm) hei)) (toFinite _), ncard_insert_of_notMem
      (fun hm ↦ heK₁ ((mem_presentedSubsets_iff.mp hm) hej)) (toFinite _)] at h2; omega
private lemma masonAlpha_deleteElem_induction (hA : IsMaximalPresentation M✶ A)
    (hr : Fintype.card ι = M✶.rank) {e : α} (he : e ∈ M.E)
    {G : SimpleGraph {i : ι // e ∈ A i}} (hG : IsPresentingMap M✶ e A G (Equiv.refl _)) :
    ∀ (n : ℕ) {F : Set α}, F.ncard = n → (M ＼ {e}).IsCyclicFlat F →
      (G.induce {u | u.1 ∈ presentedSubsetsAt e A (insert e F)}).IsAcyclic →
      ((presentedSubsetsAt e A (insert e F)).ncard ≤ 1 →
        masonAlpha (M ＼ {e}) F = ({i : ι | i ∈ presentedSubsets A F ∧ A i = F}.ncard : ℤ)) ∧
      (1 < (presentedSubsetsAt e A (insert e F)).ncard → masonAlpha (M ＼ {e}) F =
        (({a ∈ (G.induce {u : {i : ι // e ∈ A i} |
          u.1 ∈ presentedSubsetsAt e A (insert e F)}).edgeSet |
          ∃ u v, s(u, v) = a ∧ deleteElemClosurePair M e A s(u.1, v.1) = F}).ncard : ℤ)) := by
  classical
  have hA_cf : ∀ i, M.IsCyclicFlat (A i) := fun i ↦ Matroid.dual_dual M ▸ hA.isCyclicFlat_dual i
  have hAE : ∀ i, A i ⊆ M.E := fun i ↦ (hA_cf i).subset_ground
  have h_no_edge {W : Set α} (hle : (presentedSubsetsAt e A (insert e W)).ncard ≤ 1) :
      (G.induce {u | u.1 ∈ presentedSubsetsAt e A (insert e W)}).edgeSet = ∅ :=
    eq_empty_of_forall_notMem fun a ha ↦ by induction a using Sym2.ind with | h u v =>
      have h2 : 2 ≤ (presentedSubsetsAt e A (insert e W)).ncard := (ncard_pair fun h ↦
        ha.ne (Subtype.ext h)).symm ▸ ncard_le_ncard (pair_subset u.2 v.2) (toFinite _); omega
  intro n; induction n using Nat.strongRecOn with | ind n ih =>
    intro Z hZcard hZ hacyc
    let UZ : Set {i : ι // e ∈ A i} := {u | u.1 ∈ presentedSubsetsAt e A (insert e Z)}
    have hS := finite_setOf_isCyclicFlat_ssubset (M ＼ {e}) Z
    have hZfin : Z.Finite := (M ＼ {e}).set_finite Z hZ.subset_ground
    have hZE : Z ⊆ M.E \ {e} := by simpa [Matroid.delete_ground] using hZ.subset_ground
    have heZ : e ∉ Z := fun h ↦ (hZE h).2 rfl
    have halpha := masonAlpha_eq_sum_toFinset (M := M ＼ {e}) hZ.subset_ground hS
    have hrk_del := deleteElem_rk_add_presentedSubsets_eq_of_isCyclicFlat hA.isPresentation hr he hZ
    have hUZ_card : UZ.ncard = (presentedSubsetsAt e A (insert e Z)).ncard := by
      rw [← ncard_image_of_injective UZ Subtype.val_injective]; congr 1; ext i
      exact ⟨fun ⟨_, hm, hj⟩ ↦ hj ▸ hm, fun hm ↦ ⟨⟨i, hm.2⟩, hm, rfl⟩⟩
    have hI_empty {W} (hWZ : W ⊆ Z) (hlt : 1 < (presentedSubsetsAt e A (insert e W)).ncard) :
        {i ∈ presentedSubsets A Z | A i = W} = ∅ := eq_empty_of_forall_notMem fun i ⟨_, hi⟩ ↦ by
      obtain ⟨j, hj⟩ := (ncard_pos (toFinite _)).mp (Nat.zero_lt_of_lt hlt)
      have he_cl := mem_closure_of_nonempty_presentedSubsetsAt hA.isPresentation hr he
        ((hi ▸ hWZ).trans hZE) ⟨j, hi ▸ hj.1, hj.2⟩
      exact (hZE (hWZ (hi ▸ ((hA_cf i).isFlat.closure ▸ he_cl)))).2 rfl
    let edgeSetZ : Set (Sym2 {i : ι // e ∈ A i}) := Sym2.map Subtype.val '' (G.induce UZ).edgeSet
    have hZS : Z ∉ hS.toFinset := fun h ↦ (hS.mem_toFinset.mp h).2.ne rfl
    have hpartI := ncard_partition_int (toFinite (presentedSubsets A Z)) hZS (f := A) fun i hi ↦
      (eq_or_ssubset_of_subset (mem_presentedSubsets_iff.mp hi)).imp id fun hss ↦
        hS.mem_toFinset.mpr ⟨isCyclicFlat_deleteElem_of_isCyclicFlat (hA_cf i)
          fun heA ↦ heZ (hss.subset heA), hss⟩
    have hpartE := ncard_partition_int (toFinite edgeSetZ) hZS (f := deleteElemClosurePair M e A)
      fun b ⟨a, ha, hab⟩ ↦ by subst hab; induction a using Sym2.ind with | h u v =>
        have hUV : (A u.1.1 ∪ A v.1.1) \ {e} ⊆ Z := fun _ ⟨hx, hxe⟩ ↦
          (hx.elim (u.2.1 ·) (v.2.1 ·)).elim (fun h ↦ (hxe h).elim) id
        rw [Sym2.map_mk, deleteElemClosurePair_mk]
        exact (eq_or_ssubset_of_subset (((M ＼ {e}).closure_subset_closure hUV).trans_eq
          hZ.isFlat.closure)).imp id fun hss ↦ hS.mem_toFinset.mpr
            ⟨isCyclicFlat_deleteElem_closure_union hA.isPresentation hr he
              (fun h_eq ↦ ha.ne (Subtype.ext h_eq)) u.1.2 v.1.2, hss⟩
    have hsum_ih : ∑ W ∈ hS.toFinset, masonAlpha (M ＼ {e}) W =
        (∑ W ∈ hS.toFinset, ({i ∈ presentedSubsets A Z | A i = W}.ncard : ℤ)) +
          ∑ W ∈ hS.toFinset, ({b ∈ edgeSetZ | deleteElemClosurePair M e A b = W}.ncard : ℤ) := by
      rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun W hW ↦ ?_
      obtain ⟨hWcf, hWss⟩ := hS.mem_toFinset.mp hW
      have hih := ih W.ncard (hZcard ▸ ncard_lt_ncard hWss hZfin) rfl hWcf <| hacyc.embedding
        ⟨⟨fun u ↦ ⟨u.1, presentedSubsetsAt_mono e A (insert_subset_insert hWss.subset) u.2⟩,
          fun _ _ h ↦ Subtype.ext (congrArg (Subtype.val : UZ → _) h)⟩, Iff.rfl⟩
      have hnc_W := ncard_edgeSet_closure_eq hAE (G := G) hWss.subset
      rcases le_or_gt (presentedSubsetsAt e A (insert e W)).ncard 1 with hle | hlt
      · rw [hih.1 hle, show {i | i ∈ presentedSubsets A W ∧ A i = W} =
            {i ∈ presentedSubsets A Z | A i = W} by ext i; exact
              ⟨fun h ↦ ⟨mem_presentedSubsets_iff.mpr (h.2.trans_subset hWss.subset), h.2⟩,
                fun h ↦ ⟨mem_presentedSubsets_iff.mpr h.2.subset, h.2⟩⟩, ← hnc_W]
        simp [h_no_edge hle]
      · rw [hih.2 hlt, hnc_W, hI_empty hWss.subset hlt, ncard_empty]; simp [edgeSetZ, UZ]
    have hEZ_nc : (G.induce UZ).edgeSet.ncard = edgeSetZ.ncard :=
      (ncard_image_of_injective _ (Sym2.map.injective Subtype.val_injective)).symm
    refine ⟨fun hle ↦ ?_, fun hlt ↦ ?_⟩
    · have hEZ0 : edgeSetZ = ∅ := by dsimp [edgeSetZ]; rw [h_no_edge hle, image_empty]
      have hsumE0 : ∑ W ∈ hS.toFinset,
          ({b ∈ edgeSetZ | deleteElemClosurePair M e A b = W}.ncard : ℤ) = 0 :=
        Finset.sum_eq_zero fun _ _ ↦ by simp [hEZ0]
      omega
    · have htree_edge : (G.induce UZ).edgeSet.ncard + 1 = Nat.card UZ :=
        SimpleGraph.IsTree.ncard_edgeSet_add_one ⟨hG.connected_induce_of_isCyclicFlat
          hA.isPresentation (insert_isCyclicFlat_of_deleteElem_isCyclicFlat hA.isPresentation hr he
            hZ ((ncard_pos (toFinite _)).mp (Nat.zero_lt_of_lt hlt))) (mem_insert e Z), hacyc⟩
      rw [Nat.card_coe_set_eq, hUZ_card, hEZ_nc] at htree_edge
      have htarget : ({a ∈ (G.induce {u : {i : ι // e ∈ A i} | u.1 ∈ presentedSubsetsAt e A
            (insert e Z)}).edgeSet | ∃ u v, s(u, v) = a ∧ deleteElemClosurePair M e A s(u.1, v.1)
            = Z}).ncard = {b ∈ edgeSetZ | deleteElemClosurePair M e A b = Z}.ncard :=
        ncard_edgeSet_closure_eq hAE Subset.rfl
      have hIZcard : ({i ∈ presentedSubsets A Z | A i = Z}.ncard : ℤ) = 0 := by
        rw [hI_empty Subset.rfl hlt, ncard_empty, Nat.cast_zero]
      omega
/-- Mason's deletion $\alpha$-formula when `(presentedSubsetsAt e A (insert e F)).ncard ≤ 1`. -/
theorem masonAlpha_deleteElem_eq_ncard_of_le_one (hA : IsMaximalPresentation M✶ A)
    (hr : Fintype.card ι = M✶.rank) {e : α} (he : e ∈ M.E)
    {G : SimpleGraph {i : ι // e ∈ A i}} (hG : IsPresentingMap M✶ e A G (Equiv.refl _))
    {F : Set α} (hF : (M ＼ {e}).IsCyclicFlat F)
    (hacyc : (G.induce {u | u.1 ∈ presentedSubsetsAt e A (insert e F)}).IsAcyclic)
    (hle : (presentedSubsetsAt e A (insert e F)).ncard ≤ 1) :
    masonAlpha (M ＼ {e}) F = ({i : ι | i ∈ presentedSubsets A F ∧ A i = F}.ncard : ℤ) :=
  (masonAlpha_deleteElem_induction hA hr he hG F.ncard rfl hF hacyc).1 hle
/-- Mason's deletion $\alpha$-formula when `1 < (presentedSubsetsAt e A (insert e F)).ncard`. -/
theorem masonAlpha_deleteElem_eq_ncard_edges_of_one_lt (hA : IsMaximalPresentation M✶ A)
    (hr : Fintype.card ι = M✶.rank) {e : α} (he : e ∈ M.E)
    {G : SimpleGraph {i : ι // e ∈ A i}} (hG : IsPresentingMap M✶ e A G (Equiv.refl _))
    {F : Set α} (hF : (M ＼ {e}).IsCyclicFlat F)
    (hacyc : (G.induce {u | u.1 ∈ presentedSubsetsAt e A (insert e F)}).IsAcyclic)
    (hlt : 1 < (presentedSubsetsAt e A (insert e F)).ncard) :
    masonAlpha (M ＼ {e}) F = (({a ∈ (G.induce {u : {i : ι // e ∈ A i} |
        u.1 ∈ presentedSubsetsAt e A (insert e F)}).edgeSet |
        ∃ u v, s(u, v) = a ∧ deleteElemClosurePair M e A s(u.1, v.1) = F}).ncard : ℤ) :=
  (masonAlpha_deleteElem_induction hA hr he hG F.ncard rfl hF hacyc).2 hlt
end DeletionLemmas

end Papers.arxiv_2511_13089
