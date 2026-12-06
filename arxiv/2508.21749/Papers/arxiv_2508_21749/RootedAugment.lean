module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mathias Weller, Norbert Zeh, "When Many
   Trees Go to War: On Sets of Phylogenetic Trees With Almost No Common Structure",
   arXiv:2508.21749v3, https://arxiv.org/abs/2508.21749, DOI:
   https://doi.org/10.46298/dmtcs.16446. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2508_21749.RootedDefs
public import Mathlib.Data.Fintype.Sum

/-!
# Augmentation and Trivial Network Construction for Rooted Phylogenetic Networks

This file proves two structural constructions on rooted binary phylogenetic networks:
1. **Reticulation augmentation (`subdivideRoot`, `RootedNetwork.exists_add_retic_displays`,
   `RootedNetwork.exists_le_retic_displays`)**: subdividing the two outgoing arcs of the root
   with a new directed arc adds one reticulation while preserving all displayed trees.
2. **Trivial network displaying `t` trees (`mergeWithTree`, `trivialRootedNetwork_exists`)**:
   any set of at most `t` rooted binary trees on `n ≥ 2` leaves is displayed by a rooted binary
   network with `(t - 1) * n` reticulations.

## Main declarations

- `Papers.arxiv_2508_21749.subdivideRoot`: concrete network with one additional reticulation.
- `Papers.arxiv_2508_21749.RootedNetwork.exists_add_retic_displays`,
  `Papers.arxiv_2508_21749.RootedNetwork.exists_le_retic_displays`:
  reticulation-count monotonicity for displaying a finite set of trees.
- `Papers.arxiv_2508_21749.mergeWithTree`: binary merge of a network and a tree at a common new
  root and `n` leaf-merging reticulations.
- `Papers.arxiv_2508_21749.trivialRootedNetwork_exists`: every set of at most `t ≥ 1` rooted
  trees on `n ≥ 2` leaves is displayed by a network with `(t - 1) * n` reticulations.

## Source correspondence

- `main.tex` (`arXiv:2508.21749v3`):
  - Section 1 (`main.tex:230-239`, `fig:trivial-network` at `314-383`): trivial network with
    `(t - 1)n` reticulations displaying any `t` trees on `n` leaves.
  - Section 3 (`main.tex:903-904`, `thm:r-bound`): upper bound `r ≤ (t - 1)n` and padding
    reticulations upward while preserving all displayed trees.

## Formalization Notes

None.
-/

public section

open Finset Function

namespace Papers.arxiv_2508_21749

/-! ### 1. General Degree, Chain, and Acyclicity Helpers -/

section Helpers

private lemma isAcyclic_of_rank {α : Type*} (D : Digraph α) (rank : α → ℕ)
    (hr : ∀ ⦃u v : α⦄, D.Adj u v → rank u < rank v) : D.IsAcyclic := by
  intro v hv
  have hlt : ∀ ⦃x y : α⦄, Relation.TransGen D.Adj x y → rank x < rank y := by
    intro x y hxy
    induction hxy with
    | single hadj => exact hr hadj
    | tail _ hadj ih => exact ih.trans (hr hadj)
  exact lt_irrefl (rank v) (hlt hv)

private lemma inDegree_eq_one_of {α : Type*} [Fintype α] (D : Digraph α) (v a : α)
    (h : ∀ u, D.Adj u v ↔ u = a) : D.inDegree v = 1 := by
  classical
  rw [Digraph.inDegree_eq_card_filter]
  have hflt : Finset.univ.filter (fun u ↦ D.Adj u v) = {a} := by ext u; simp [h]
  rw [hflt, Finset.card_singleton]

private lemma inDegree_eq_two_of {α : Type*} [Fintype α] (D : Digraph α) (v a b : α)
    (hab : a ≠ b) (h : ∀ u, D.Adj u v ↔ u = a ∨ u = b) : D.inDegree v = 2 := by
  classical
  rw [Digraph.inDegree_eq_card_filter]
  have hflt : Finset.univ.filter (fun u ↦ D.Adj u v) = {a, b} := by ext u; simp [h]
  rw [hflt, Finset.card_pair hab]

private lemma outDegree_eq_one_of {α : Type*} [Fintype α] (D : Digraph α) (v a : α)
    (h : ∀ w, D.Adj v w ↔ w = a) : D.outDegree v = 1 := by
  classical
  rw [Digraph.outDegree_eq_card_filter]
  have hflt : Finset.univ.filter (fun w ↦ D.Adj v w) = {a} := by ext w; simp [h]
  rw [hflt, Finset.card_singleton]

private lemma outDegree_eq_two_of {α : Type*} [Fintype α] (D : Digraph α) (v a b : α)
    (hab : a ≠ b) (h : ∀ w, D.Adj v w ↔ w = a ∨ w = b) : D.outDegree v = 2 := by
  classical
  rw [Digraph.outDegree_eq_card_filter]
  have hflt : Finset.univ.filter (fun w ↦ D.Adj v w) = {a, b} := by ext w; simp [h]
  rw [hflt, Finset.card_pair hab]

private lemma one_lt_card_of_two_le {n : ℕ} {V : Type*} [Fintype V]
    (N : RawRootedNetwork n V) (hn : 2 ≤ n) : 1 < Fintype.card V := by
  have hc := N.card_vertices_eq
  omega

private lemma leafLab_root_eq_zero {n : ℕ} {V : Type*} [Fintype V]
    (N : RawRootedNetwork n V) (hn : 2 ≤ n) : N.leafLab N.root = 0 := by
  have hcard := one_lt_card_of_two_le N hn
  have hout := N.source_outDegree N.root N.root_isSource hcard
  by_contra hne
  have := (N.leaf_iff_outDegree_zero N.root).mp hne
  omega

private lemma leafLab_eq_zero_of_adj {n : ℕ} {V : Type*} [Fintype V]
    (N : RawRootedNetwork n V) {u v : V} (h : N.adj.Adj u v) : N.leafLab u = 0 := by
  have hpos : 0 < N.adj.outDegree u := Digraph.outDegree_pos_iff.mpr ⟨v, h⟩
  by_contra hne
  have := (N.leaf_iff_outDegree_zero u).mp hne
  omega

private lemma adj_eq_of_inDegree_one {α : Type*} [Fintype α] (D : Digraph α)
    {u₁ u₂ v : α} (h1 : D.Adj u₁ v) (h2 : D.Adj u₂ v) (hdeg : D.inDegree v = 1) :
    u₁ = u₂ := by
  rw [Digraph.inDegree_def, Set.ncard_eq_one] at hdeg
  obtain ⟨a, ha⟩ := hdeg
  have ha1 : u₁ ∈ ({a} : Set α) := ha ▸ h1
  have ha2 : u₂ ∈ ({a} : Set α) := ha ▸ h2
  exact (Set.mem_singleton_iff.mp ha1).trans (Set.mem_singleton_iff.mp ha2).symm

private lemma exists_parent_of_leaf {n : ℕ} {V : Type*} [Fintype V]
    (N : RawRootedNetwork n V) (hn : 2 ≤ n) {v : V} (hv : N.leafLab v ≠ 0) :
    ∃! u : V, N.adj.Adj u v := by
  have ho : N.adj.outDegree v = 0 := (N.leaf_iff_outDegree_zero v).mp hv
  have hin : N.adj.inDegree v = 1 := N.leaf_inDegree v ho (one_lt_card_of_two_le N hn)
  obtain ⟨u, hu⟩ := Digraph.inDegree_pos_iff.mp (by omega : 0 < N.adj.inDegree v)
  exact ⟨u, hu, fun u' hu' ↦ adj_eq_of_inDegree_one N.adj hu' hu hin⟩

private lemma isChain_map {α β : Type*} {r : α → α → Prop} {s : β → β → Prop}
    {f : α → β} (hf : ∀ ⦃a b⦄, r a b → s (f a) (f b)) {l : List α} (hl : l.IsChain r) :
    (l.map f).IsChain s := by
  induction l with
  | nil => simp
  | cons a t ih =>
    cases t with
    | nil => simp
    | cons b t' =>
      rw [List.isChain_cons_cons] at hl
      rw [List.map_cons, List.map_cons, List.isChain_cons_cons]
      exact ⟨hf hl.1, ih hl.2⟩

private lemma isChain_append_singleton {α : Type*} {r : α → α → Prop}
    {xs : List α} {x y : α} (h : (xs ++ [x]).IsChain r) (hxy : r x y) :
    (xs ++ [x, y]).IsChain r := by
  induction xs with
  | nil => simpa using hxy
  | cons a t ih =>
    cases t with
    | nil =>
      simp only [List.cons_append, List.nil_append, List.isChain_cons_cons,
        List.isChain_singleton, and_true] at h ⊢
      exact ⟨h, hxy⟩
    | cons b t' =>
      simp only [List.cons_append, List.isChain_cons_cons] at h ⊢
      exact ⟨h.1, ih h.2⟩

private lemma isChain_avoid_source {α : Type*} {r : α → α → Prop} (src : α)
    (hsrc : ∀ x, ¬ r x src) {a : α} {l : List α} (ha : a ≠ src)
    (hl : (a :: l).IsChain r) : (a :: l).IsChain (fun x y ↦ r x y ∧ x ≠ src) := by
  induction l generalizing a with
  | nil => simp
  | cons b t ih =>
    rw [List.isChain_cons_cons] at hl ⊢
    have hb : b ≠ src := fun h ↦ hsrc a (h ▸ hl.1)
    exact ⟨⟨hl.1, ha⟩, ih hb hl.2⟩

private lemma card_filter_sum {α β : Type*} [Fintype α] [Fintype β]
    (P : α ⊕ β → Prop) [DecidablePred P] :
    (Finset.univ.filter P).card =
      (Finset.univ.filter (fun a ↦ P (.inl a))).card +
        (Finset.univ.filter (fun b ↦ P (.inr b))).card := by
  classical
  rw [← Fintype.card_subtype, ← Fintype.card_subtype, ← Fintype.card_subtype, ← Fintype.card_sum]
  exact Fintype.card_congr
    { toFun := fun ⟨x, hx⟩ ↦ match x with | .inl a => .inl ⟨a, hx⟩ | .inr b => .inr ⟨b, hx⟩
      invFun := fun | .inl a => ⟨.inl a.1, a.2⟩ | .inr b => ⟨.inr b.1, b.2⟩
      left_inv := fun ⟨x, _⟩ ↦ by cases x <;> rfl
      right_inv := fun x ↦ by cases x <;> rfl }

end Helpers

/-! ### 2. Root Subdivision and Reticulation Augmentation -/

section SubdivideRoot

private def subdivideRootAdj {n : ℕ} {V : Type*} [Fintype V]
    (N : RawRootedNetwork n V) (c₁ c₂ : V) : Digraph (V ⊕ Bool) where
  Adj x y := match x, y with
    | .inl u, .inl v => N.adj.Adj u v ∧ u ≠ N.root
    | .inl u, .inr _ => u = N.root
    | .inr false, .inl v => v = c₁
    | .inr true, .inl v => v = c₂
    | .inr false, .inr true => True
    | .inr _, .inr _ => False

private lemma subdivideRootAdj_inl_inl {n : ℕ} {V : Type*} [Fintype V]
    (N : RawRootedNetwork n V) (c₁ c₂ u v : V) :
    (subdivideRootAdj N c₁ c₂).Adj (.inl u) (.inl v) ↔ N.adj.Adj u v ∧ u ≠ N.root := .rfl

private lemma subdivideRootAdj_inl_inr {n : ℕ} {V : Type*} [Fintype V]
    (N : RawRootedNetwork n V) (c₁ c₂ u : V) (b : Bool) :
    (subdivideRootAdj N c₁ c₂).Adj (.inl u) (.inr b) ↔ u = N.root := by
  cases b <;> rfl

private lemma subdivideRootAdj_inr_inl {n : ℕ} {V : Type*} [Fintype V]
    (N : RawRootedNetwork n V) (c₁ c₂ : V) (b : Bool) (v : V) :
    (subdivideRootAdj N c₁ c₂).Adj (.inr b) (.inl v) ↔
      (b = false ∧ v = c₁) ∨ (b = true ∧ v = c₂) := by
  cases b <;> simp [subdivideRootAdj]

private lemma subdivideRootAdj_inr_inr {n : ℕ} {V : Type*} [Fintype V]
    (N : RawRootedNetwork n V) (c₁ c₂ : V) (b₁ b₂ : Bool) :
    (subdivideRootAdj N c₁ c₂).Adj (.inr b₁) (.inr b₂) ↔ b₁ = false ∧ b₂ = true := by
  cases b₁ <;> cases b₂ <;> simp [subdivideRootAdj]

private noncomputable def rootChildren {n : ℕ} {V : Type*} [Fintype V]
    (N : RawRootedNetwork n V) (hn : 2 ≤ n) :
    {p : V × V // p.1 ≠ p.2 ∧ N.adj.Adj N.root p.1 ∧ N.adj.Adj N.root p.2 ∧
      ∀ w, N.adj.Adj N.root w → w = p.1 ∨ w = p.2} := by
  classical
  have hcard := one_lt_card_of_two_le N hn
  have hout := N.source_outDegree N.root N.root_isSource hcard
  rw [Digraph.outDegree_eq_card_filter, Finset.card_eq_two] at hout
  let P : V × V → Prop := fun p ↦ p.1 ≠ p.2 ∧ N.adj.Adj N.root p.1 ∧ N.adj.Adj N.root p.2 ∧
    ∀ w, N.adj.Adj N.root w → w = p.1 ∨ w = p.2
  have hex : ∃ p, P p := by
    obtain ⟨c₁, c₂, hne, hflt⟩ := hout
    have hc₁ : N.adj.Adj N.root c₁ := by
      have hm : c₁ ∈ Finset.univ.filter (fun w ↦ N.adj.Adj N.root w) := by rw [hflt]; simp
      exact (Finset.mem_filter.mp hm).2
    have hc₂ : N.adj.Adj N.root c₂ := by
      have hm : c₂ ∈ Finset.univ.filter (fun w ↦ N.adj.Adj N.root w) := by rw [hflt]; simp
      exact (Finset.mem_filter.mp hm).2
    refine ⟨(c₁, c₂), hne, hc₁, hc₂, fun w hw ↦ ?_⟩
    have hm : w ∈ Finset.univ.filter (fun w ↦ N.adj.Adj N.root w) :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ w, hw⟩
    rw [hflt] at hm
    simpa using hm
  exact ⟨Classical.choose hex, Classical.choose_spec hex⟩

private lemma subdivideRoot_inDegree_inl {n : ℕ} {V : Type*} [Fintype V]
    (N : RawRootedNetwork n V) (c₁ c₂ : V) (hc : c₁ ≠ c₂)
    (h1 : N.adj.Adj N.root c₁) (h2 : N.adj.Adj N.root c₂)
    (hout : ∀ w, N.adj.Adj N.root w → w = c₁ ∨ w = c₂) (v : V) :
    (subdivideRootAdj N c₁ c₂).inDegree (.inl v) = N.adj.inDegree v := by
  classical
  rw [Digraph.inDegree_eq_card_filter, Digraph.inDegree_eq_card_filter]
  let f : V ⊕ Bool → V := Sum.elim id (fun _ ↦ N.root)
  refine Finset.card_bij (fun x _ ↦ f x) ?_ ?_ ?_
  · intro x hx
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
    cases x with
    | inl u => exact hx.1
    | inr b =>
      dsimp only [f, Sum.elim_inr]
      rw [subdivideRootAdj_inr_inl] at hx
      rcases hx with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> assumption
  · intro x₁ hx₁ x₂ hx₂ heq
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx₁ hx₂
    cases x₁ with
    | inl u₁ =>
      cases x₂ with
      | inl u₂ => exact congrArg Sum.inl heq
      | inr b₂ => exact (hx₁.2 heq).elim
    | inr b₁ =>
      cases x₂ with
      | inl u₂ => exact (hx₂.2 heq.symm).elim
      | inr b₂ =>
        rw [subdivideRootAdj_inr_inl] at hx₁ hx₂
        rcases hx₁ with ⟨rfl, h₁⟩ | ⟨rfl, h₁⟩ <;> rcases hx₂ with ⟨rfl, h₂⟩ | ⟨rfl, h₂⟩
        · rfl
        · exact (hc (h₁.symm.trans h₂)).elim
        · exact (hc (h₂.symm.trans h₁)).elim
        · rfl
  · intro u hu
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu
    by_cases hur : u = N.root
    · subst hur
      rcases hout v hu with hvc | hvc
      · exact ⟨.inr false, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          (subdivideRootAdj_inr_inl N c₁ c₂ false v).mpr (.inl ⟨rfl, hvc⟩)⟩, rfl⟩
      · exact ⟨.inr true, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          (subdivideRootAdj_inr_inl N c₁ c₂ true v).mpr (.inr ⟨rfl, hvc⟩)⟩, rfl⟩
    · exact ⟨.inl u, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        (subdivideRootAdj_inl_inl N c₁ c₂ u v).mpr ⟨hu, hur⟩⟩, rfl⟩

private lemma subdivideRoot_outDegree_inl {n : ℕ} {V : Type*} [Fintype V]
    (N : RawRootedNetwork n V) (c₁ c₂ : V) (v : V) (hv : v ≠ N.root) :
    (subdivideRootAdj N c₁ c₂).outDegree (.inl v) = N.adj.outDegree v := by
  classical
  rw [Digraph.outDegree_eq_card_filter, Digraph.outDegree_eq_card_filter]
  refine Finset.card_bij
    (fun y _ ↦ match y with | .inl w => w | .inr _ => v)
    (fun y hy ↦ by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy ⊢
      cases y with
      | inl w => exact hy.1
      | inr b => exact (hv ((subdivideRootAdj_inl_inr N c₁ c₂ v b).mp hy)).elim)
    (fun y₁ hy₁ y₂ hy₂ heq ↦ by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy₁ hy₂
      cases y₁ with
      | inl w₁ =>
        cases y₂ with
        | inl w₂ => exact congrArg Sum.inl heq
        | inr b₂ => exact (hv ((subdivideRootAdj_inl_inr N c₁ c₂ v b₂).mp hy₂)).elim
      | inr b₁ => exact (hv ((subdivideRootAdj_inl_inr N c₁ c₂ v b₁).mp hy₁)).elim)
    (fun w hw ↦ by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw
      exact ⟨.inl w, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        (subdivideRootAdj_inl_inl N c₁ c₂ v w).mpr ⟨hw, hv⟩⟩, rfl⟩)

/-- Concrete rooted network obtained from `N` (with `2 ≤ n`) by subdividing the two outgoing
arcs from `N.root` with a tree node `.inr false` and a reticulation `.inr true` linked by
`(.inr false, .inr true)`. -/
noncomputable def subdivideRoot {n : ℕ} {V : Type*} [Fintype V]
    (N : RawRootedNetwork n V) (hn : 2 ≤ n) : RawRootedNetwork n (V ⊕ Bool) :=
  let rc := rootChildren N hn
  let c₁ := rc.1.1
  let c₂ := rc.1.2
  have hc : c₁ ≠ c₂ := rc.2.1
  have h1 : N.adj.Adj N.root c₁ := rc.2.2.1
  have h2 : N.adj.Adj N.root c₂ := rc.2.2.2.1
  have hout : ∀ w, N.adj.Adj N.root w → w = c₁ ∨ w = c₂ := rc.2.2.2.2
  let D := subdivideRootAdj N c₁ c₂
  have hnot1 : c₁ ≠ N.root := (N.acyclic.isLoopless.ne_of_adj h1).symm
  have hnot2 : c₂ ≠ N.root := (N.acyclic.isLoopless.ne_of_adj h2).symm
  have hin_root : D.inDegree (.inl N.root) = 0 := by
    rw [Digraph.inDegree_eq_zero_iff]
    intro x hx
    cases x with
    | inl u => exact N.root_isSource u hx.1
    | inr b =>
      rw [subdivideRootAdj_inr_inl] at hx
      rcases hx with ⟨_, h⟩ | ⟨_, h⟩
      · exact hnot1 h.symm
      · exact hnot2 h.symm
  have hout_root : D.outDegree (.inl N.root) = 2 := by
    refine outDegree_eq_two_of D (.inl N.root) (.inr false) (.inr true) (by simp) fun y ↦ ?_
    cases y with
    | inl _ => simp [D, subdivideRootAdj_inl_inl]
    | inr b => cases b <;> simp [D, subdivideRootAdj_inl_inr]
  have hin_false : D.inDegree (.inr false) = 1 := by
    refine inDegree_eq_one_of D (.inr false) (.inl N.root) fun x ↦ ?_
    cases x <;> simp [D, subdivideRootAdj_inl_inr, subdivideRootAdj_inr_inr]
  have hout_false : D.outDegree (.inr false) = 2 := by
    refine outDegree_eq_two_of D (.inr false) (.inl c₁) (.inr true) (by simp) fun y ↦ ?_
    cases y <;> simp [D, subdivideRootAdj_inr_inl, subdivideRootAdj_inr_inr]
  have hin_true : D.inDegree (.inr true) = 2 := by
    refine inDegree_eq_two_of D (.inr true) (.inl N.root) (.inr false) (by simp) fun x ↦ ?_
    cases x <;> simp [D, subdivideRootAdj_inl_inr, subdivideRootAdj_inr_inr]
  have hout_true : D.outDegree (.inr true) = 1 := by
    refine outDegree_eq_one_of D (.inr true) (.inl c₂) fun y ↦ ?_
    cases y <;> simp [D, subdivideRootAdj_inr_inl, subdivideRootAdj_inr_inr]
  have hsrc_eq : ∀ x : V ⊕ Bool, D.inDegree x = 0 → x = .inl N.root := by
    intro x hx
    cases x with
    | inl v =>
      by_cases hv : v = N.root
      · exact congrArg Sum.inl hv
      · rw [subdivideRoot_inDegree_inl N c₁ c₂ hc h1 h2 hout v] at hx
        exact (hv ((N.isSource_iff_eq_root).mp
          (Digraph.isSource_iff_inDegree_eq_zero.mpr hx))).elim
    | inr b => cases b <;> omega
  { adj := D
    leafLab := Sum.elim N.leafLab (fun _ ↦ 0)
    acyclic := by
      classical
      obtain ⟨σ, hσ⟩ := Digraph.isAcyclic_iff_exists_equiv_fin.mp N.acyclic
      let rank : V ⊕ Bool → ℕ := fun x ↦ match x with
        | .inl v => if v = N.root then 0 else 3 * (σ v).1 + 3
        | .inr false => 1
        | .inr true => 2
      refine isAcyclic_of_rank D rank fun x y hxy ↦ ?_
      cases x with
      | inl u =>
        cases y with
        | inl v =>
          rcases hxy with ⟨huv, hu⟩
          have hv : v ≠ N.root := fun h ↦ N.root_isSource u (h ▸ huv)
          have hlt := hσ huv
          simp only [rank, hu, hv, ↓reduceIte]
          omega
        | inr b =>
          have hu : u = N.root := (subdivideRootAdj_inl_inr N c₁ c₂ u b).mp hxy
          cases b <;> simp [rank, hu]
      | inr b =>
        cases y with
        | inl v =>
          rw [subdivideRootAdj_inr_inl] at hxy
          rcases hxy with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · simp [rank, hnot1]
          · simp [rank, hnot2]
        | inr b' =>
          rw [subdivideRootAdj_inr_inr] at hxy
          rcases hxy with ⟨rfl, rfl⟩
          simp [rank]
    existsUnique_source :=
      ⟨.inl N.root, Digraph.isSource_iff_inDegree_eq_zero.mpr hin_root,
       fun x hx ↦ hsrc_eq x (Digraph.isSource_iff_inDegree_eq_zero.mp hx)⟩
    source_outDegree := fun x hx _ ↦ by
      rw [hsrc_eq x (Digraph.isSource_iff_inDegree_eq_zero.mp hx)]
      exact hout_root
    leaf_iff_outDegree_zero := by
      intro x
      cases x with
      | inl v =>
        by_cases hv : v = N.root
        · subst hv
          simp [leafLab_root_eq_zero N hn, hout_root]
        · dsimp only [Sum.elim_inl]
          rw [subdivideRoot_outDegree_inl N c₁ c₂ v hv]
          exact N.leaf_iff_outDegree_zero v
      | inr b => cases b <;> simp [hout_false, hout_true]
    leaf_inDegree := by
      intro x ho _
      cases x with
      | inl v =>
        by_cases hv : v = N.root
        · subst hv; omega
        · rw [subdivideRoot_outDegree_inl N c₁ c₂ v hv] at ho
          rw [subdivideRoot_inDegree_inl N c₁ c₂ hc h1 h2 hout v]
          exact N.leaf_inDegree v ho (one_lt_card_of_two_le N hn)
      | inr b => cases b <;> omega
    leafLab_le := by
      intro x
      cases x with
      | inl v => exact N.leafLab_le v
      | inr _ => exact Nat.zero_le n
    existsUnique_leafLab := by
      intro k hk1 hkn
      obtain ⟨v, hv, huniq⟩ := N.existsUnique_leafLab k hk1 hkn
      refine ⟨.inl v, hv, fun x hx ↦ ?_⟩
      cases x with
      | inl w => exact congrArg Sum.inl (huniq w hx)
      | inr _ => dsimp at hx; omega
    internal_deg := by
      intro x hns ho
      rw [Digraph.isSource_iff_inDegree_eq_zero] at hns
      cases x with
      | inl v =>
        have hv : v ≠ N.root := fun h ↦ hns (h ▸ hin_root)
        rw [subdivideRoot_outDegree_inl N c₁ c₂ v hv] at ho ⊢
        rw [subdivideRoot_inDegree_inl N c₁ c₂ hc h1 h2 hout v]
        exact N.internal_deg v (fun hs ↦ hv ((N.isSource_iff_eq_root).mp hs)) ho
      | inr b =>
        cases b
        · exact Or.inl ⟨hin_false, by omega⟩
        · exact Or.inr ⟨by omega, hout_true⟩
    binary_in := by
      intro x
      cases x with
      | inl v =>
        by_cases hv : v = N.root
        · subst hv; omega
        · rw [subdivideRoot_inDegree_inl N c₁ c₂ hc h1 h2 hout v]
          exact N.binary_in v
      | inr b => cases b <;> omega
    binary_out := by
      intro x
      cases x with
      | inl v =>
        by_cases hv : v = N.root
        · subst hv; omega
        · rw [subdivideRoot_outDegree_inl N c₁ c₂ v hv]
          exact N.binary_out v
      | inr b => cases b <;> omega }

private lemma subdivideRoot_adj_eq {n : ℕ} {V : Type*} [Fintype V]
    (N : RawRootedNetwork n V) (hn : 2 ≤ n) :
    (subdivideRoot N hn).adj =
      subdivideRootAdj N (rootChildren N hn).1.1 (rootChildren N hn).1.2 := rfl

theorem subdivideRoot_reticCount {n : ℕ} {V : Type*} [Fintype V]
    (N : RawRootedNetwork n V) (hn : 2 ≤ n) :
    (subdivideRoot N hn).reticCount = N.reticCount + 1 := by
  classical
  set rc := rootChildren N hn
  set c₁ := rc.1.1
  set c₂ := rc.1.2
  have hin_false : (subdivideRootAdj N c₁ c₂).inDegree (.inr false) = 1 := by
    refine inDegree_eq_one_of (subdivideRootAdj N c₁ c₂) (.inr false) (.inl N.root) fun x ↦ ?_
    cases x <;> simp [subdivideRootAdj_inl_inr, subdivideRootAdj_inr_inr]
  have hin_true : (subdivideRootAdj N c₁ c₂).inDegree (.inr true) = 2 := by
    refine inDegree_eq_two_of (subdivideRootAdj N c₁ c₂) (.inr true) (.inl N.root) (.inr false)
      (by simp) fun x ↦ ?_
    cases x <;> simp [subdivideRootAdj_inl_inr, subdivideRootAdj_inr_inr]
  rw [RawRootedNetwork.reticCount_def, RawRootedNetwork.reticCount_def, subdivideRoot_adj_eq,
    card_filter_sum]
  have h1 : (Finset.univ.filter fun v : V ↦
      (subdivideRootAdj N c₁ c₂).inDegree (.inl v) = 2).card =
      (Finset.univ.filter fun v : V ↦ N.adj.inDegree v = 2).card := by
    congr 1; ext v
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    rw [subdivideRoot_inDegree_inl N c₁ c₂ rc.2.1 rc.2.2.1 rc.2.2.2.1 rc.2.2.2.2 v]
  have hne : (subdivideRootAdj N c₁ c₂).inDegree (.inr false) ≠ 2 := by omega
  have h2 : (Finset.univ.filter fun b : Bool ↦
      (subdivideRootAdj N c₁ c₂).inDegree (.inr b) = 2) = {true} := by
    ext b; cases b <;> simp [c₁, c₂, rc, hin_true, hne]
  rw [h1, h2, Finset.card_singleton]

theorem subdivideRoot_displays {n : ℕ} {V W : Type*} [Fintype V] [Fintype W]
    (N : RawRootedNetwork n V) (hn : 2 ≤ n) {T : RawRootedNetwork n W}
    (hdisp : N.Displays T) : (subdivideRoot N hn).Displays T := by
  classical
  rcases (RawRootedNetwork.displays_def N T).mp hdisp with
    ⟨ι, mid, hinj, hlab, hch, hmid, hdisj⟩
  set rc := rootChildren N hn
  set c₁ := rc.1.1
  set c₂ := rc.1.2
  have hc := rc.2.1
  have h1 := rc.2.2.1
  have h2 := rc.2.2.2.1
  have hout := rc.2.2.2.2
  let ι' : W → V ⊕ Bool := fun w ↦ .inl (ι w)
  let nextVert : ∀ ⦃u v : W⦄, T.adj.Adj u v → V := fun u v h ↦
    match mid h with
    | [] => ι v
    | a :: _ => a
  let mid' : ∀ ⦃u v : W⦄, T.adj.Adj u v → List (V ⊕ Bool) := fun u v h ↦
    if ι u = N.root then
      (if nextVert h = c₁ then .inr false else .inr true) :: (mid h).map Sum.inl
    else
      (mid h).map Sum.inl
  have hnext_eq : ∀ ⦃u v : W⦄ (h : T.adj.Adj u v), ι u = N.root →
      nextVert h = c₁ ∨ nextVert h = c₂ := by
    intro u v h hu
    have hc_u := hch h
    cases hm : mid h with
    | nil =>
      simp only [hm, List.singleton_append, List.isChain_cons_cons] at hc_u
      have : nextVert h = ι v := by simp [nextVert, hm]
      rw [this]
      exact hout (ι v) (hu ▸ hc_u.1)
    | cons a t =>
      simp only [hm, List.cons_append, List.isChain_cons_cons] at hc_u
      have : nextVert h = a := by simp [nextVert, hm]
      rw [this]
      exact hout a (hu ▸ hc_u.1)
  have hnext_mem : ∀ ⦃u v : W⦄ (h : T.adj.Adj u v),
      nextVert h ∈ mid h ∨ (mid h = [] ∧ nextVert h = ι v) := by
    intro u v h
    cases hm : mid h with
    | nil => exact Or.inr ⟨rfl, by simp [nextVert, hm]⟩
    | cons a t => exact Or.inl (by simp [nextVert, hm])
  have hunique_root_next : ∀ ⦃u₁ v₁ u₂ v₂ : W⦄ (h₁ : T.adj.Adj u₁ v₁) (h₂ : T.adj.Adj u₂ v₂),
      (u₁, v₁) ≠ (u₂, v₂) → ι u₁ = N.root → ι u₂ = N.root → nextVert h₁ ≠ nextVert h₂ := by
    intro u₁ v₁ u₂ v₂ h₁ h₂ hne hu₁ hu₂ heq
    obtain rfl : u₁ = u₂ := hinj (hu₁.trans hu₂.symm)
    rcases hnext_mem h₁ with hm₁ | ⟨hm₁, hn₁⟩ <;> rcases hnext_mem h₂ with hm₂ | ⟨hm₂, hn₂⟩
    · exact List.disjoint_left.mp (hdisj h₁ h₂ hne) hm₁ (heq ▸ hm₂)
    · exact (hmid h₁ (nextVert h₁) hm₁).2 ⟨v₂, hn₂.symm.trans heq.symm⟩
    · exact (hmid h₂ (nextVert h₂) hm₂).2 ⟨v₁, hn₁.symm.trans heq⟩
    · apply hne
      congr 1
      exact hinj (hn₁.symm.trans (heq.trans hn₂))
  rw [RawRootedNetwork.displays_def]
  refine ⟨ι', mid', Sum.inl_injective.comp hinj, fun w ↦ hlab w, ?_, ?_, ?_⟩
  · intro u v h
    rw [subdivideRoot_adj_eq]
    have hc_orig := hch h
    by_cases hu : ι u = N.root
    · have hnext := hnext_eq h hu
      cases hm : mid h with
      | nil =>
        have hn_eq : nextVert h = ι v := by simp [nextVert, hm]
        simp only [mid', hu, ↓reduceIte, hm, List.map_nil]
        split_ifs with hnc
        · have hcv : ι v = c₁ := hn_eq.symm.trans hnc
          simp only [ι', hu, hcv, List.cons_append, List.nil_append, List.isChain_cons_cons,
            List.isChain_singleton, and_true]
          exact ⟨(subdivideRootAdj_inl_inr N c₁ c₂ N.root false).mpr rfl,
            (subdivideRootAdj_inr_inl N c₁ c₂ false c₁).mpr (.inl ⟨rfl, rfl⟩)⟩
        · have hcv : ι v = c₂ := hn_eq.symm.trans (hnext.resolve_left hnc)
          simp only [ι', hu, hcv, List.cons_append, List.nil_append, List.isChain_cons_cons,
            List.isChain_singleton, and_true]
          exact ⟨(subdivideRootAdj_inl_inr N c₁ c₂ N.root true).mpr rfl,
            (subdivideRootAdj_inr_inl N c₁ c₂ true c₂).mpr (.inr ⟨rfl, rfl⟩)⟩
      | cons a t =>
        have hn_eq : nextVert h = a := by simp [nextVert, hm]
        rw [hm, List.cons_append, List.cons_append, List.isChain_cons_cons] at hc_orig
        have ha_ne : a ≠ N.root := fun h0 ↦ N.root_isSource (ι u) (h0 ▸ hc_orig.1)
        have htail : ((a :: t ++ [ι v]).map Sum.inl).IsChain (subdivideRootAdj N c₁ c₂).Adj :=
          isChain_map (fun x y hxy ↦ (subdivideRootAdj_inl_inl N c₁ c₂ x y).mpr hxy)
            (isChain_avoid_source N.root (fun x ↦ N.root_isSource x) ha_ne hc_orig.2)
        simp only [mid', hu, ↓reduceIte, hm, List.map_cons, List.cons_append]
        split_ifs with hnc
        · have hca : a = c₁ := hn_eq.symm.trans hnc
          rw [List.isChain_cons_cons, List.isChain_cons_cons]
          refine ⟨(subdivideRootAdj_inl_inr N c₁ c₂ (ι u) false).mpr hu,
            (subdivideRootAdj_inr_inl N c₁ c₂ false a).mpr (.inl ⟨rfl, hca⟩), ?_⟩
          simpa [ι', List.map_cons, List.map_append] using htail
        · have hca : a = c₂ := hn_eq.symm.trans (hnext.resolve_left hnc)
          rw [List.isChain_cons_cons, List.isChain_cons_cons]
          refine ⟨(subdivideRootAdj_inl_inr N c₁ c₂ (ι u) true).mpr hu,
            (subdivideRootAdj_inr_inl N c₁ c₂ true a).mpr (.inr ⟨rfl, hca⟩), ?_⟩
          simpa [ι', List.map_cons, List.map_append] using htail
    · have hch' := isChain_avoid_source N.root (fun x ↦ N.root_isSource x) hu hc_orig
      have hmp := isChain_map (fun x y hxy ↦ (subdivideRootAdj_inl_inl N c₁ c₂ x y).mpr hxy) hch'
      simpa [ι', mid', hu, List.map_cons, List.map_append] using hmp
  · intro u v h z hz
    by_cases hu : ι u = N.root
    · simp only [mid', hu, ↓reduceIte, List.mem_cons, List.mem_map] at hz
      rcases hz with rfl | ⟨z₀, hz₀, rfl⟩
      · refine ⟨by split_ifs <;> rfl, ?_⟩
        rintro ⟨w, hw⟩; split_ifs at hw
      · refine ⟨(hmid h z₀ hz₀).1, ?_⟩
        rintro ⟨w, hw⟩
        exact (hmid h z₀ hz₀).2 ⟨w, Sum.inl_injective hw⟩
    · simp only [mid', hu, ↓reduceIte, List.mem_map] at hz
      obtain ⟨z₀, hz₀, rfl⟩ := hz
      refine ⟨(hmid h z₀ hz₀).1, ?_⟩
      rintro ⟨w, hw⟩
      exact (hmid h z₀ hz₀).2 ⟨w, Sum.inl_injective hw⟩
  · have hmem_inr : ∀ ⦃u v : W⦄ (h : T.adj.Adj u v) (b : Bool),
        Sum.inr b ∈ mid' h → ∃ hu : ι u = N.root,
          (b = false ∧ nextVert h = c₁) ∨ (b = true ∧ nextVert h ≠ c₁) := by
      intro u v h b hz
      simp only [mid'] at hz
      split_ifs at hz with hu hnc
      · simp only [List.mem_cons, List.mem_map, reduceCtorEq, and_false, exists_false,
          or_false, Sum.inr.injEq] at hz
        exact ⟨hu, Or.inl ⟨hz, hnc⟩⟩
      · simp only [List.mem_cons, List.mem_map, reduceCtorEq, and_false, exists_false,
          or_false, Sum.inr.injEq] at hz
        exact ⟨hu, Or.inr ⟨hz, hnc⟩⟩
      · simp at hz
    intro u₁ v₁ u₂ v₂ h₁ h₂ hne
    refine List.disjoint_left.mpr fun z hz₁ hz₂ ↦ ?_
    cases z with
    | inl z₀ =>
      have hz₁' : z₀ ∈ mid h₁ := by simp only [mid'] at hz₁; split_ifs at hz₁ <;> simpa using hz₁
      have hz₂' : z₀ ∈ mid h₂ := by simp only [mid'] at hz₂; split_ifs at hz₂ <;> simpa using hz₂
      exact List.disjoint_left.mp (hdisj h₁ h₂ hne) hz₁' hz₂'
    | inr b =>
      obtain ⟨hu₁, hb₁⟩ := hmem_inr h₁ b hz₁
      obtain ⟨hu₂, hb₂⟩ := hmem_inr h₂ b hz₂
      have hdiff := hunique_root_next h₁ h₂ hne hu₁ hu₂
      rcases hb₁ with ⟨rfl, hnv₁⟩ | ⟨rfl, hnv₁⟩ <;> rcases hb₂ with ⟨hb, hnv₂⟩ | ⟨hb, hnv₂⟩
      · exact hdiff (hnv₁.trans hnv₂.symm)
      · exact Bool.noConfusion hb
      · exact Bool.noConfusion hb
      · exact hdiff (((hnext_eq h₁ hu₁).resolve_left hnv₁).trans
          ((hnext_eq h₂ hu₂).resolve_left hnv₂).symm)

/-- Any isomorphism-class rooted network on `n ≥ 2` leaves can be augmented by one reticulation
while continuing to display all trees it already displays. -/
theorem RootedNetwork.exists_add_retic_displays {n r : ℕ} (hn : 2 ≤ n)
    (N : RootedNetwork n r) :
    ∃ N' : RootedNetwork n (r + 1), ∀ T : RootedTree n, N.Displays T → N'.Displays T := by
  have hr' : (subdivideRoot N.rep.1 hn).reticCount = r + 1 :=
    (subdivideRoot_reticCount N.rep.1 hn).trans (congrArg (· + 1) N.rep.2)
  refine ⟨RootedNetwork.mk (subdivideRoot N.rep.1 hn) hr', fun T hdisp ↦ ?_⟩
  rw [RootedNetwork.displays_rep_iff] at hdisp
  have hraw := subdivideRoot_displays N.rep.1 hn hdisp
  rw [← RootedNetwork.displays_mk_iff hr' T.rep.2, RootedNetwork.mk_rep T] at hraw
  exact hraw

/-- Any isomorphism-class rooted network on `n ≥ 2` leaves and `r₁ ≤ r₂` reticulations yields a
network with `r₂` reticulations displaying all trees in `S` displayed by `N`. -/
theorem RootedNetwork.exists_le_retic_displays {n r₁ r₂ : ℕ} (hn : 2 ≤ n) (hle : r₁ ≤ r₂)
    (N : RootedNetwork n r₁) (S : Finset (RootedTree n)) (hdisp : ∀ T ∈ S, N.Displays T) :
    ∃ N' : RootedNetwork n r₂, ∀ T ∈ S, N'.Displays T := by
  induction hle with
  | refl => exact ⟨N, hdisp⟩
  | @step m hm ih =>
    obtain ⟨Nm, hNm⟩ := ih
    obtain ⟨Nm', hstep⟩ := RootedNetwork.exists_add_retic_displays hn Nm
    exact ⟨Nm', fun T hT ↦ hstep T (hNm T hT)⟩

end SubdivideRoot

/-! ### 3. Binary Merge of a Network and a Tree -/

section MergeWithTree

/-- Disjoint union of a new root, internal vertices of `N₁`, internal vertices of `N₂`,
`n` leaf-merging reticulations, and `n` labelled leaves. -/
abbrev MergeVertex {n : ℕ} {V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂]
    (N₁ : RawRootedNetwork n V₁) (N₂ : RawRootedNetwork n V₂) : Type _ :=
  Unit ⊕ {v : V₁ // N₁.leafLab v = 0} ⊕ {w : V₂ // N₂.leafLab w = 0} ⊕ Fin n ⊕ Fin n

private abbrev mRoot {n : ℕ} {V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂]
    {N₁ : RawRootedNetwork n V₁} {N₂ : RawRootedNetwork n V₂} : MergeVertex N₁ N₂ :=
  .inl ()

private abbrev mLeft {n : ℕ} {V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂]
    {N₁ : RawRootedNetwork n V₁} {N₂ : RawRootedNetwork n V₂}
    (v : {v : V₁ // N₁.leafLab v = 0}) : MergeVertex N₁ N₂ :=
  .inr (.inl v)

private abbrev mRight {n : ℕ} {V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂]
    {N₁ : RawRootedNetwork n V₁} {N₂ : RawRootedNetwork n V₂}
    (w : {w : V₂ // N₂.leafLab w = 0}) : MergeVertex N₁ N₂ :=
  .inr (.inr (.inl w))

private abbrev mRetic {n : ℕ} {V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂]
    {N₁ : RawRootedNetwork n V₁} {N₂ : RawRootedNetwork n V₂} (k : Fin n) :
    MergeVertex N₁ N₂ :=
  .inr (.inr (.inr (.inl k)))

private abbrev mLeaf {n : ℕ} {V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂]
    {N₁ : RawRootedNetwork n V₁} {N₂ : RawRootedNetwork n V₂} (k : Fin n) :
    MergeVertex N₁ N₂ :=
  .inr (.inr (.inr (.inr k)))

private def mergeAdj {n : ℕ} {V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂]
    (N₁ : RawRootedNetwork n V₁) (N₂ : RawRootedNetwork n V₂) :
    Digraph (MergeVertex N₁ N₂) where
  Adj x y := match x, y with
    | .inl (), .inr (.inl v) => v.1 = N₁.root
    | .inl (), .inr (.inr (.inl w)) => w.1 = N₂.root
    | .inr (.inl u), .inr (.inl v) => N₁.adj.Adj u.1 v.1
    | .inr (.inr (.inl u)), .inr (.inr (.inl v)) => N₂.adj.Adj u.1 v.1
    | .inr (.inl u), .inr (.inr (.inr (.inl k))) =>
        ∃ v : V₁, N₁.leafLab v = k.1 + 1 ∧ N₁.adj.Adj u.1 v
    | .inr (.inr (.inl u)), .inr (.inr (.inr (.inl k))) =>
        ∃ w : V₂, N₂.leafLab w = k.1 + 1 ∧ N₂.adj.Adj u.1 w
    | .inr (.inr (.inr (.inl k))), .inr (.inr (.inr (.inr k'))) => k = k'
    | _, _ => False

private def mergeLeafLab {n : ℕ} {V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂]
    (N₁ : RawRootedNetwork n V₁) (N₂ : RawRootedNetwork n V₂) :
    MergeVertex N₁ N₂ → ℕ
  | .inr (.inr (.inr (.inr k))) => k.1 + 1
  | _ => 0

private def toLeft {n : ℕ} {V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂]
    (N₁ : RawRootedNetwork n V₁) (N₂ : RawRootedNetwork n V₂) (v : V₁) :
    MergeVertex N₁ N₂ :=
  if hv : N₁.leafLab v = 0 then mLeft ⟨v, hv⟩
  else mRetic ⟨N₁.leafLab v - 1, by have := N₁.leafLab_le v; omega⟩

private def toRight {n : ℕ} {V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂]
    (N₁ : RawRootedNetwork n V₁) (N₂ : RawRootedNetwork n V₂) (w : V₂) :
    MergeVertex N₁ N₂ :=
  if hw : N₂.leafLab w = 0 then mRight ⟨w, hw⟩
  else mRetic ⟨N₂.leafLab w - 1, by have := N₂.leafLab_le w; omega⟩

private lemma toLeft_injective {n : ℕ} {V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂]
    (N₁ : RawRootedNetwork n V₁) (N₂ : RawRootedNetwork n V₂) :
    Function.Injective (toLeft N₁ N₂) := by
  intro v₁ v₂ heq
  by_cases h1 : N₁.leafLab v₁ = 0 <;> by_cases h2 : N₁.leafLab v₂ = 0 <;>
    simp only [toLeft, h1, h2, ↓reduceDIte] at heq
  · exact congrArg Subtype.val (Sum.inl.inj (Sum.inr.inj heq))
  · cases heq
  · cases heq
  · have hk := congrArg Fin.val (Sum.inl.inj (Sum.inr.inj (Sum.inr.inj (Sum.inr.inj heq))))
    exact N₁.leaf_eq_of_leafLab_eq h1 (by dsimp only at hk; omega)

private lemma toRight_injective {n : ℕ} {V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂]
    (N₁ : RawRootedNetwork n V₁) (N₂ : RawRootedNetwork n V₂) :
    Function.Injective (toRight N₁ N₂) := by
  intro w₁ w₂ heq
  by_cases h1 : N₂.leafLab w₁ = 0 <;> by_cases h2 : N₂.leafLab w₂ = 0 <;>
    simp only [toRight, h1, h2, ↓reduceDIte] at heq
  · exact congrArg Subtype.val (Sum.inl.inj (Sum.inr.inj (Sum.inr.inj heq)))
  · cases heq
  · cases heq
  · have hk := congrArg Fin.val (Sum.inl.inj (Sum.inr.inj (Sum.inr.inj (Sum.inr.inj heq))))
    exact N₂.leaf_eq_of_leafLab_eq h1 (by dsimp only at hk; omega)

private lemma mergeAdj_mLeft_out_iff {n : ℕ} {V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂]
    (N₁ : RawRootedNetwork n V₁) (N₂ : RawRootedNetwork n V₂)
    (u : {v : V₁ // N₁.leafLab v = 0}) (y : MergeVertex N₁ N₂) :
    (mergeAdj N₁ N₂).Adj (mLeft u) y ↔ ∃ v : V₁, N₁.adj.Adj u.1 v ∧ y = toLeft N₁ N₂ v := by
  refine ⟨fun hy ↦ ?_, fun ⟨v, hadj, hy⟩ ↦ ?_⟩
  · rcases y with ⟨⟩ | v | w | k | k
    · cases hy
    · exact ⟨v.1, hy, by simp [toLeft, v.2]⟩
    · cases hy
    · obtain ⟨v, hlab, hadj⟩ := hy; exact ⟨v, hadj, by simp [toLeft, hlab]⟩
    · cases hy
  · subst hy; by_cases hv : N₁.leafLab v = 0
    · simpa [toLeft, hv, mergeAdj] using hadj
    · simpa [toLeft, hv, mergeAdj] using ⟨v, by omega, hadj⟩

private lemma mergeAdj_mRight_out_iff {n : ℕ} {V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂]
    (N₁ : RawRootedNetwork n V₁) (N₂ : RawRootedNetwork n V₂)
    (u : {w : V₂ // N₂.leafLab w = 0}) (y : MergeVertex N₁ N₂) :
    (mergeAdj N₁ N₂).Adj (mRight u) y ↔ ∃ w : V₂, N₂.adj.Adj u.1 w ∧ y = toRight N₁ N₂ w := by
  refine ⟨fun hy ↦ ?_, fun ⟨w, hadj, hy⟩ ↦ ?_⟩
  · rcases y with ⟨⟩ | v | w | k | k
    · cases hy
    · cases hy
    · exact ⟨w.1, hy, by simp [toRight, w.2]⟩
    · obtain ⟨w, hlab, hadj⟩ := hy; exact ⟨w, hadj, by simp [toRight, hlab]⟩
    · cases hy
  · subst hy; by_cases hw : N₂.leafLab w = 0
    · simpa [toRight, hw, mergeAdj] using hadj
    · simpa [toRight, hw, mergeAdj] using ⟨w, by omega, hadj⟩

private lemma merge_outDegree_mLeft {n : ℕ} {V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂]
    (N₁ : RawRootedNetwork n V₁) (N₂ : RawRootedNetwork n V₂)
    (u : {v : V₁ // N₁.leafLab v = 0}) :
    (mergeAdj N₁ N₂).outDegree (mLeft u) = N₁.adj.outDegree u.1 := by
  classical
  rw [Digraph.outDegree_eq_card_filter, Digraph.outDegree_eq_card_filter]
  refine (Finset.card_bij (fun v _ ↦ toLeft N₁ N₂ v) ?_ ?_ ?_).symm
  · intro v hv
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv ⊢
    exact (mergeAdj_mLeft_out_iff N₁ N₂ u _).mpr ⟨v, hv, rfl⟩
  · intro _ _ _ _ heq
    exact toLeft_injective N₁ N₂ heq
  · intro y hy
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy
    obtain ⟨v, hadj, rfl⟩ := (mergeAdj_mLeft_out_iff N₁ N₂ u y).mp hy
    exact ⟨v, Finset.mem_filter.mpr ⟨Finset.mem_univ v, hadj⟩, rfl⟩

private lemma merge_outDegree_mRight {n : ℕ} {V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂]
    (N₁ : RawRootedNetwork n V₁) (N₂ : RawRootedNetwork n V₂)
    (u : {w : V₂ // N₂.leafLab w = 0}) :
    (mergeAdj N₁ N₂).outDegree (mRight u) = N₂.adj.outDegree u.1 := by
  classical
  rw [Digraph.outDegree_eq_card_filter, Digraph.outDegree_eq_card_filter]
  refine (Finset.card_bij (fun w _ ↦ toRight N₁ N₂ w) ?_ ?_ ?_).symm
  · intro w hw
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw ⊢
    exact (mergeAdj_mRight_out_iff N₁ N₂ u _).mpr ⟨w, hw, rfl⟩
  · intro _ _ _ _ heq
    exact toRight_injective N₁ N₂ heq
  · intro y hy
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy
    obtain ⟨w, hadj, rfl⟩ := (mergeAdj_mRight_out_iff N₁ N₂ u y).mp hy
    exact ⟨w, Finset.mem_filter.mpr ⟨Finset.mem_univ w, hadj⟩, rfl⟩

private lemma merge_inDegree_mLeft_root {n : ℕ} {V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂]
    (N₁ : RawRootedNetwork n V₁) (N₂ : RawRootedNetwork n V₂)
    (v : {v : V₁ // N₁.leafLab v = 0}) (hv : v.1 = N₁.root) :
    (mergeAdj N₁ N₂).inDegree (mLeft v) = 1 := by
  refine inDegree_eq_one_of (mergeAdj N₁ N₂) (mLeft v) mRoot fun x ↦ ?_
  rcases x with ⟨⟩ | u | w | k | k
  · simp [mergeAdj, hv]
  · exact ⟨fun h ↦ (N₁.root_isSource u.1 (hv ▸ h)).elim, fun h ↦ by cases h⟩
  · simp [mergeAdj]
  · simp [mergeAdj]
  · simp [mergeAdj]

private lemma merge_inDegree_mLeft_ne {n : ℕ} {V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂]
    (N₁ : RawRootedNetwork n V₁) (N₂ : RawRootedNetwork n V₂)
    (v : {v : V₁ // N₁.leafLab v = 0}) (hv : v.1 ≠ N₁.root) :
    (mergeAdj N₁ N₂).inDegree (mLeft v) = N₁.adj.inDegree v.1 := by
  classical
  rw [Digraph.inDegree_eq_card_filter, Digraph.inDegree_eq_card_filter]
  refine (Finset.card_bij
    (fun u hu ↦ mLeft ⟨u, leafLab_eq_zero_of_adj N₁ (Finset.mem_filter.mp hu).2⟩) ?_ ?_ ?_).symm
  · intro u hu
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu ⊢
    exact hu
  · intro _ _ _ _ heq
    exact congrArg Subtype.val (Sum.inl.inj (Sum.inr.inj heq))
  · intro x hx
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
    rcases x with ⟨⟩ | u | w | k | k
    · exact (hv hx).elim
    · exact ⟨u.1, Finset.mem_filter.mpr ⟨Finset.mem_univ u.1, hx⟩, rfl⟩
    · cases hx
    · cases hx
    · cases hx

private lemma merge_inDegree_mRight_root {n : ℕ} {V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂]
    (N₁ : RawRootedNetwork n V₁) (N₂ : RawRootedNetwork n V₂)
    (w : {w : V₂ // N₂.leafLab w = 0}) (hw : w.1 = N₂.root) :
    (mergeAdj N₁ N₂).inDegree (mRight w) = 1 := by
  refine inDegree_eq_one_of (mergeAdj N₁ N₂) (mRight w) mRoot fun x ↦ ?_
  rcases x with ⟨⟩ | u | u | k | k
  · simp [mergeAdj, hw]
  · simp [mergeAdj]
  · exact ⟨fun h ↦ (N₂.root_isSource u.1 (hw ▸ h)).elim, fun h ↦ by cases h⟩
  · simp [mergeAdj]
  · simp [mergeAdj]

private lemma merge_inDegree_mRight_ne {n : ℕ} {V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂]
    (N₁ : RawRootedNetwork n V₁) (N₂ : RawRootedNetwork n V₂)
    (w : {w : V₂ // N₂.leafLab w = 0}) (hw : w.1 ≠ N₂.root) :
    (mergeAdj N₁ N₂).inDegree (mRight w) = N₂.adj.inDegree w.1 := by
  classical
  rw [Digraph.inDegree_eq_card_filter, Digraph.inDegree_eq_card_filter]
  refine (Finset.card_bij
    (fun u hu ↦ mRight ⟨u, leafLab_eq_zero_of_adj N₂ (Finset.mem_filter.mp hu).2⟩) ?_ ?_ ?_).symm
  · intro u hu
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu ⊢
    exact hu
  · intro _ _ _ _ heq
    exact congrArg Subtype.val (Sum.inl.inj (Sum.inr.inj (Sum.inr.inj heq)))
  · intro x hx
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
    rcases x with ⟨⟩ | u | u | k | k
    · exact (hw hx).elim
    · cases hx
    · exact ⟨u.1, Finset.mem_filter.mpr ⟨Finset.mem_univ u.1, hx⟩, rfl⟩
    · cases hx
    · cases hx

private lemma merge_inDegree_mRetic {n : ℕ} {V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂]
    (N₁ : RawRootedNetwork n V₁) (N₂ : RawRootedNetwork n V₂) (hn : 2 ≤ n) (k : Fin n) :
    (mergeAdj N₁ N₂).inDegree (mRetic k) = 2 := by
  obtain ⟨v₁, hv₁_lab, hv₁_uniq⟩ := N₁.existsUnique_leafLab (k.1 + 1) (by omega) k.isLt
  obtain ⟨u₁, hu₁_adj, hu₁_uniq⟩ := exists_parent_of_leaf N₁ hn (by omega : N₁.leafLab v₁ ≠ 0)
  obtain ⟨v₂, hv₂_lab, hv₂_uniq⟩ := N₂.existsUnique_leafLab (k.1 + 1) (by omega) k.isLt
  obtain ⟨u₂, hu₂_adj, hu₂_uniq⟩ := exists_parent_of_leaf N₂ hn (by omega : N₂.leafLab v₂ ≠ 0)
  have hu₁_lab : N₁.leafLab u₁ = 0 := leafLab_eq_zero_of_adj N₁ hu₁_adj
  have hu₂_lab : N₂.leafLab u₂ = 0 := leafLab_eq_zero_of_adj N₂ hu₂_adj
  refine inDegree_eq_two_of (mergeAdj N₁ N₂) (mRetic k) (mLeft ⟨u₁, hu₁_lab⟩)
    (mRight ⟨u₂, hu₂_lab⟩) (by simp) fun x ↦ ?_
  rcases x with ⟨⟩ | u | w | k' | k'
  · simp [mergeAdj]
  · constructor
    · rintro ⟨v, hlab, hadj⟩
      obtain rfl : v = v₁ := hv₁_uniq v hlab
      left
      exact congrArg mLeft (Subtype.ext (hu₁_uniq u.1 hadj))
    · rintro (heq | heq)
      · obtain rfl : u = ⟨u₁, hu₁_lab⟩ := Sum.inl.inj (Sum.inr.inj heq)
        exact ⟨v₁, hv₁_lab, hu₁_adj⟩
      · cases heq
  · constructor
    · rintro ⟨w', hlab, hadj⟩
      obtain rfl : w' = v₂ := hv₂_uniq w' hlab
      right
      exact congrArg mRight (Subtype.ext (hu₂_uniq w.1 hadj))
    · rintro (heq | heq)
      · cases heq
      · obtain rfl : w = ⟨u₂, hu₂_lab⟩ := Sum.inl.inj (Sum.inr.inj (Sum.inr.inj heq))
        exact ⟨v₂, hv₂_lab, hu₂_adj⟩
  · simp [mergeAdj]
  · simp [mergeAdj]

/-- Binary merge of a concrete rooted network `N₁` and a concrete rooted network `N₂`
(typically a tree) under a fresh root `mRoot` and `n` leaf-merging reticulations `mRetic k`. -/
noncomputable def mergeWithTree {n : ℕ} {V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂]
    (N₁ : RawRootedNetwork n V₁) (N₂ : RawRootedNetwork n V₂) (hn : 2 ≤ n) :
    RawRootedNetwork n (MergeVertex N₁ N₂) :=
  let D := mergeAdj N₁ N₂
  have hroot₁ : N₁.leafLab N₁.root = 0 := leafLab_root_eq_zero N₁ hn
  have hroot₂ : N₂.leafLab N₂.root = 0 := leafLab_root_eq_zero N₂ hn
  have hin_root : D.inDegree mRoot = 0 := by
    rw [Digraph.inDegree_eq_zero_iff]
    intro x hx
    rcases x with ⟨⟩ | u | w | k | k <;> cases hx
  have hout_root : D.outDegree mRoot = 2 := by
    refine outDegree_eq_two_of D mRoot (mLeft ⟨N₁.root, hroot₁⟩) (mRight ⟨N₂.root, hroot₂⟩)
      (by simp) fun y ↦ ?_
    rcases y with ⟨⟩ | v | w | k | k <;> simp [D, mergeAdj, Subtype.ext_iff]
  have hout_retic : ∀ k : Fin n, D.outDegree (mRetic k) = 1 := fun k ↦ by
    refine outDegree_eq_one_of D (mRetic k) (mLeaf k) fun y ↦ ?_
    rcases y with ⟨⟩ | v | w | k' | k' <;> simp only [D, mergeAdj, mLeaf, Sum.inr.injEq,
      reduceCtorEq]
    exact eq_comm
  have hout_leaf : ∀ k : Fin n, D.outDegree (mLeaf k) = 0 := fun k ↦ by
    rw [Digraph.outDegree_eq_zero_iff]
    intro y hy
    rcases y with ⟨⟩ | v | w | k' | k' <;> cases hy
  have hin_leaf : ∀ k : Fin n, D.inDegree (mLeaf k) = 1 := fun k ↦ by
    refine inDegree_eq_one_of D (mLeaf k) (mRetic k) fun x ↦ ?_
    rcases x with ⟨⟩ | v | w | k' | k' <;> simp [D, mergeAdj]
  have hmRoot_of_in0 : ∀ x : MergeVertex N₁ N₂, D.inDegree x = 0 → x = mRoot := by
    intro x hx
    rcases x with ⟨⟩ | v | w | k | k
    · rfl
    · by_cases hv : v.1 = N₁.root
      · rw [merge_inDegree_mLeft_root N₁ N₂ v hv] at hx; omega
      · rw [merge_inDegree_mLeft_ne N₁ N₂ v hv] at hx
        exact (hv ((N₁.isSource_iff_eq_root).mp
          (Digraph.isSource_iff_inDegree_eq_zero.mpr hx))).elim
    · by_cases hw : w.1 = N₂.root
      · rw [merge_inDegree_mRight_root N₁ N₂ w hw] at hx; omega
      · rw [merge_inDegree_mRight_ne N₁ N₂ w hw] at hx
        exact (hw ((N₂.isSource_iff_eq_root).mp
          (Digraph.isSource_iff_inDegree_eq_zero.mpr hx))).elim
    · have h2 : D.inDegree (mRetic k) = 2 := merge_inDegree_mRetic N₁ N₂ hn k
      rw [h2] at hx; omega
    · rw [hin_leaf k] at hx; omega
  { adj := D
    leafLab := mergeLeafLab N₁ N₂
    acyclic := by
      obtain ⟨σ₁, hσ₁⟩ := Digraph.isAcyclic_iff_exists_equiv_fin.mp N₁.acyclic
      obtain ⟨σ₂, hσ₂⟩ := Digraph.isAcyclic_iff_exists_equiv_fin.mp N₂.acyclic
      let C := Fintype.card V₁ + Fintype.card V₂
      let rank : MergeVertex N₁ N₂ → ℕ := fun x ↦ match x with
        | .inl () => 0
        | .inr (.inl v) => (σ₁ v.1).1 + 1
        | .inr (.inr (.inl w)) => (σ₂ w.1).1 + 1
        | .inr (.inr (.inr (.inl _))) => C + 1
        | .inr (.inr (.inr (.inr _))) => C + 2
      refine isAcyclic_of_rank D rank fun x y hxy ↦ ?_
      rcases x with ⟨⟩ | u | u | k | k <;> rcases y with ⟨⟩ | v | v | k' | k' <;>
        try (exact False.elim hxy)
      · simp [rank]
      · simp [rank]
      · exact Nat.add_lt_add_right (hσ₁ hxy) 1
      · have hlt := (σ₁ u.1).isLt; dsimp only [rank]; omega
      · exact Nat.add_lt_add_right (hσ₂ hxy) 1
      · have hlt := (σ₂ u.1).isLt; dsimp only [rank]; omega
      · dsimp only [rank]; omega
    existsUnique_source := by
      refine ⟨mRoot, Digraph.isSource_iff_inDegree_eq_zero.mpr hin_root, fun x hx ↦ ?_⟩
      exact hmRoot_of_in0 x (Digraph.isSource_iff_inDegree_eq_zero.mp hx)
    source_outDegree := by
      intro x hx _
      rw [hmRoot_of_in0 x (Digraph.isSource_iff_inDegree_eq_zero.mp hx)]
      exact hout_root
    leaf_iff_outDegree_zero := by
      intro x
      rcases x with ⟨⟩ | v | w | k | k
      · simp [mergeLeafLab, hout_root]
      · rw [merge_outDegree_mLeft]
        have ho : N₁.adj.outDegree v.1 ≠ 0 := fun h ↦ ((N₁.leaf_iff_outDegree_zero v.1).mpr h) v.2
        simp [mergeLeafLab, ho]
      · rw [merge_outDegree_mRight]
        have ho : N₂.adj.outDegree w.1 ≠ 0 := fun h ↦ ((N₂.leaf_iff_outDegree_zero w.1).mpr h) w.2
        simp [mergeLeafLab, ho]
      · simp [mergeLeafLab, hout_retic k]
      · simp [mergeLeafLab, hout_leaf k]
    leaf_inDegree := by
      intro x ho _
      rcases x with ⟨⟩ | v | w | k | k
      · rw [hout_root] at ho; omega
      · rw [merge_outDegree_mLeft] at ho
        exact (((N₁.leaf_iff_outDegree_zero v.1).mpr ho) v.2).elim
      · rw [merge_outDegree_mRight] at ho
        exact (((N₂.leaf_iff_outDegree_zero w.1).mpr ho) w.2).elim
      · rw [hout_retic k] at ho; omega
      · exact hin_leaf k
    leafLab_le := by
      intro x
      rcases x with ⟨⟩ | v | w | k | k <;> simp [mergeLeafLab]
    existsUnique_leafLab k hk1 hkn := by
      refine ⟨mLeaf ⟨k - 1, by omega⟩, by simp [mergeLeafLab]; omega, fun x hx ↦ ?_⟩
      rcases x with ⟨⟩ | v | w | k' | k' <;> simp only [mergeLeafLab] at hx <;> try omega
      exact congrArg mLeaf (Fin.ext (show k'.1 = k - 1 by omega))
    internal_deg x hns ho := by
      rw [Digraph.isSource_iff_inDegree_eq_zero] at hns
      rcases x with ⟨⟩ | v | w | k | k
      · exact (hns hin_root).elim
      · rw [merge_outDegree_mLeft] at ho ⊢
        by_cases hv : v.1 = N₁.root
        · rw [merge_inDegree_mLeft_root N₁ N₂ v hv]
          exact Or.inl ⟨rfl, by rw [hv, N₁.source_outDegree N₁.root N₁.root_isSource
            (one_lt_card_of_two_le N₁ hn)]⟩
        · rw [merge_inDegree_mLeft_ne N₁ N₂ v hv]
          exact N₁.internal_deg v.1 (fun hs ↦ hv ((N₁.isSource_iff_eq_root).mp hs)) ho
      · rw [merge_outDegree_mRight] at ho ⊢
        by_cases hw : w.1 = N₂.root
        · rw [merge_inDegree_mRight_root N₁ N₂ w hw]
          exact Or.inl ⟨rfl, by rw [hw, N₂.source_outDegree N₂.root N₂.root_isSource
            (one_lt_card_of_two_le N₂ hn)]⟩
        · rw [merge_inDegree_mRight_ne N₁ N₂ w hw]
          exact N₂.internal_deg w.1 (fun hs ↦ hw ((N₂.isSource_iff_eq_root).mp hs)) ho
      · exact Or.inr ⟨by rw [merge_inDegree_mRetic N₁ N₂ hn k], hout_retic k⟩
      · exact (ho (hout_leaf k)).elim
    binary_in x := by
      rcases x with ⟨⟩ | v | w | k | k
      · rw [hin_root]; omega
      · by_cases hv : v.1 = N₁.root
        · rw [merge_inDegree_mLeft_root N₁ N₂ v hv]; omega
        · rw [merge_inDegree_mLeft_ne N₁ N₂ v hv]; exact N₁.binary_in v.1
      · by_cases hw : w.1 = N₂.root
        · rw [merge_inDegree_mRight_root N₁ N₂ w hw]; omega
        · rw [merge_inDegree_mRight_ne N₁ N₂ w hw]; exact N₂.binary_in w.1
      · rw [merge_inDegree_mRetic N₁ N₂ hn k]
      · rw [hin_leaf k]; omega
    binary_out x := by
      rcases x with ⟨⟩ | v | w | k | k
      · rw [hout_root]
      · rw [merge_outDegree_mLeft]; exact N₁.binary_out v.1
      · rw [merge_outDegree_mRight]; exact N₂.binary_out w.1
      · rw [hout_retic k]; omega
      · rw [hout_leaf k]; omega }

private lemma mergeWithTree_adj_eq {n : ℕ} {V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂]
    (N₁ : RawRootedNetwork n V₁) (N₂ : RawRootedNetwork n V₂) (hn : 2 ≤ n) :
    (mergeWithTree N₁ N₂ hn).adj = mergeAdj N₁ N₂ := rfl

private lemma mergeWithTree_leafLab_eq {n : ℕ} {V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂]
    (N₁ : RawRootedNetwork n V₁) (N₂ : RawRootedNetwork n V₂) (hn : 2 ≤ n) :
    (mergeWithTree N₁ N₂ hn).leafLab = mergeLeafLab N₁ N₂ := rfl

theorem mergeWithTree_reticCount {n : ℕ} {V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂]
    (N₁ : RawRootedNetwork n V₁) (N₂ : RawRootedNetwork n V₂) (hn : 2 ≤ n) :
    (mergeWithTree N₁ N₂ hn).reticCount = N₁.reticCount + N₂.reticCount + n := by
  classical
  have hret_left : ∀ v : V₁, N₁.adj.inDegree v = 2 → N₁.leafLab v = 0 ∧ v ≠ N₁.root := by
    intro v hv
    refine ⟨?_, fun hr ↦ by rw [hr, N₁.inDegree_root] at hv; omega⟩
    by_contra hne
    have := N₁.leaf_inDegree v ((N₁.leaf_iff_outDegree_zero v).mp hne) (one_lt_card_of_two_le N₁ hn)
    omega
  have hret_right : ∀ w : V₂, N₂.adj.inDegree w = 2 → N₂.leafLab w = 0 ∧ w ≠ N₂.root := by
    intro w hw
    refine ⟨?_, fun hr ↦ by rw [hr, N₂.inDegree_root] at hw; omega⟩
    by_contra hne
    have := N₂.leaf_inDegree w ((N₂.leaf_iff_outDegree_zero w).mp hne) (one_lt_card_of_two_le N₂ hn)
    omega
  rw [RawRootedNetwork.reticCount_def, mergeWithTree_adj_eq]
  simp only [MergeVertex]
  rw [card_filter_sum, card_filter_sum, card_filter_sum, card_filter_sum]
  have hc₀ : (Finset.univ.filter fun _ : Unit ↦ (mergeAdj N₁ N₂).inDegree mRoot = 2).card = 0 := by
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro _ _ h
    have h0 : (mergeAdj N₁ N₂).inDegree mRoot = 0 := by
      rw [Digraph.inDegree_eq_zero_iff]; intro y hy
      rcases y with ⟨⟩ | a | b | c | d <;> cases hy
    omega
  have hc₁ : (Finset.univ.filter fun v : {v : V₁ // N₁.leafLab v = 0} ↦
      (mergeAdj N₁ N₂).inDegree (mLeft v) = 2).card = N₁.reticCount := by
    rw [RawRootedNetwork.reticCount_def]
    refine Finset.card_bij (fun v _ ↦ v.1)
      (fun v hv ↦ by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv ⊢
        by_cases hr : v.1 = N₁.root
        · rw [merge_inDegree_mLeft_root N₁ N₂ v hr] at hv; omega
        · rwa [← merge_inDegree_mLeft_ne N₁ N₂ v hr])
      (fun _ _ _ _ h ↦ Subtype.ext h)
      (fun v hv ↦ by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv
        have hl := hret_left v hv
        refine ⟨⟨v, hl.1⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, rfl⟩
        rwa [merge_inDegree_mLeft_ne N₁ N₂ _ hl.2])
  have hc₂ : (Finset.univ.filter fun w : {w : V₂ // N₂.leafLab w = 0} ↦
      (mergeAdj N₁ N₂).inDegree (mRight w) = 2).card = N₂.reticCount := by
    rw [RawRootedNetwork.reticCount_def]
    refine Finset.card_bij (fun w _ ↦ w.1)
      (fun w hw ↦ by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw ⊢
        by_cases hr : w.1 = N₂.root
        · rw [merge_inDegree_mRight_root N₁ N₂ w hr] at hw; omega
        · rwa [← merge_inDegree_mRight_ne N₁ N₂ w hr])
      (fun _ _ _ _ h ↦ Subtype.ext h)
      (fun w hw ↦ by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw
        have hl := hret_right w hw
        refine ⟨⟨w, hl.1⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, rfl⟩
        rwa [merge_inDegree_mRight_ne N₁ N₂ _ hl.2])
  have hc₃ : (Finset.univ.filter fun k : Fin n ↦
      (mergeAdj N₁ N₂).inDegree (mRetic k) = 2).card = n := by
    have hf : (Finset.univ.filter fun k : Fin n ↦
        (mergeAdj N₁ N₂).inDegree (mRetic k) = 2) = Finset.univ := by
      ext k; simp [merge_inDegree_mRetic N₁ N₂ hn k]
    rw [hf, Finset.card_univ, Fintype.card_fin]
  have hc₄ : (Finset.univ.filter fun k : Fin n ↦
      (mergeAdj N₁ N₂).inDegree (mLeaf k) = 2).card = 0 := by
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro k _ h
    have h1 : (mergeAdj N₁ N₂).inDegree (mLeaf k) = 1 := by
      refine inDegree_eq_one_of (mergeAdj N₁ N₂) (mLeaf k) (mRetic k) fun y ↦ ?_
      rcases y with ⟨⟩ | a | b | c | d <;> simp [mergeAdj]
    omega
  dsimp only [mRoot, mLeft, mRight, mRetic, mLeaf] at hc₀ hc₁ hc₂ hc₃ hc₄
  rw [hc₀, hc₁, hc₂, hc₃, hc₄]
  omega

private lemma displays_of_merge_embed {n : ℕ} {V₀ V' W : Type*}
    [Fintype V₀] [Fintype V'] [Fintype W]
    {N₀ : RawRootedNetwork n V₀} {N' : RawRootedNetwork n V'} {T : RawRootedNetwork n W}
    (hn : 2 ≤ n) (toSide : V₀ → V') (toRetic toLeaf : Fin n → V')
    (hinj_side : Function.Injective toSide)
    (hinj_retic : Function.Injective toRetic)
    (hinj_leaf : Function.Injective toLeaf)
    (hzero_ne_retic : ∀ v k, N₀.leafLab v = 0 → toSide v ≠ toRetic k)
    (hzero_ne_leaf : ∀ v k, N₀.leafLab v = 0 → toSide v ≠ toLeaf k)
    (hretic_ne_leaf : ∀ k₁ k₂, toRetic k₁ ≠ toLeaf k₂)
    (hretic_eq : ∀ {v : V₀}, N₀.leafLab v ≠ 0 →
      toSide v = toRetic ⟨N₀.leafLab v - 1, by have := N₀.leafLab_le v; omega⟩)
    (hadj_side : ∀ ⦃u v : V₀⦄, N₀.adj.Adj u v → N'.adj.Adj (toSide u) (toSide v))
    (hadj_retic : ∀ k : Fin n, N'.adj.Adj (toRetic k) (toLeaf k))
    (hlab_zero : ∀ v : V₀, N₀.leafLab v = 0 → N'.leafLab (toSide v) = 0)
    (hlab_retic : ∀ k : Fin n, N'.leafLab (toRetic k) = 0)
    (hlab_leaf : ∀ k : Fin n, N'.leafLab (toLeaf k) = k.1 + 1)
    (hdisp : N₀.Displays T) : N'.Displays T := by
  classical
  rcases (RawRootedNetwork.displays_def N₀ T).mp hdisp with
    ⟨ι, mid, hinj, hlab, hch, hmid, hdisj⟩
  let ι' : W → V' := fun w ↦
    if hw : T.leafLab w = 0 then toSide (ι w)
    else toLeaf ⟨T.leafLab w - 1, by have := T.leafLab_le w; omega⟩
  let mid' : ∀ ⦃u v : W⦄, T.adj.Adj u v → List V' := fun u v h ↦
    if hv : T.leafLab v = 0 then (mid h).map toSide
    else (mid h).map toSide ++ [toRetic ⟨T.leafLab v - 1, by have := T.leafLab_le v; omega⟩]
  rw [RawRootedNetwork.displays_def]
  refine ⟨ι', mid', ?_, ?_, ?_, ?_, ?_⟩
  · intro w₁ w₂ heq
    by_cases h1 : T.leafLab w₁ = 0 <;> by_cases h2 : T.leafLab w₂ = 0
    · simp only [ι', h1, h2, ↓reduceDIte] at heq
      exact hinj (hinj_side heq)
    · simp only [ι', h1, h2, ↓reduceDIte] at heq
      exact (hzero_ne_leaf (ι w₁) _ ((hlab w₁).trans h1) heq).elim
    · simp only [ι', h1, h2, ↓reduceDIte] at heq
      exact (hzero_ne_leaf (ι w₂) _ ((hlab w₂).trans h2) heq.symm).elim
    · simp only [ι', h1, h2, ↓reduceDIte] at heq
      have hk := congrArg Fin.val (hinj_leaf heq)
      dsimp only at hk
      exact T.leaf_eq_of_leafLab_eq h1 (by omega)
  · intro w
    by_cases hw : T.leafLab w = 0
    · simp only [ι', hw, ↓reduceDIte]
      exact hlab_zero (ι w) ((hlab w).trans hw)
    · simp only [ι', hw, ↓reduceDIte, hlab_leaf]
      omega
  · intro u v h
    have hu : T.leafLab u = 0 := leafLab_eq_zero_of_adj T h
    have hmp : ((ι u :: mid h ++ [ι v]).map toSide).IsChain N'.adj.Adj :=
      isChain_map hadj_side (hch h)
    by_cases hv : T.leafLab v = 0
    · simpa [ι', mid', hu, hv, List.map_cons, List.map_append] using hmp
    · let k : Fin n := ⟨T.leafLab v - 1, by have := T.leafLab_le v; omega⟩
      have hiv : N₀.leafLab (ι v) ≠ 0 := by rw [hlab v]; exact hv
      have hr : toSide (ι v) = toRetic k := by simpa [k, hlab v] using hretic_eq hiv
      have hmp' : (((toSide (ι u) :: (mid h).map toSide)) ++ [toRetic k]).IsChain N'.adj.Adj := by
        simpa [hr, List.map_cons, List.map_append] using hmp
      have hc := isChain_append_singleton hmp' (hadj_retic k)
      simpa [ι', mid', hu, hv, k, List.cons_append, List.append_assoc] using hc
  · intro u v h z hz
    have hmem_orig : ∀ z₀ ∈ mid h, N'.leafLab (toSide z₀) = 0 ∧ toSide z₀ ∉ Set.range ι' := by
      intro z₀ hz₀
      refine ⟨hlab_zero z₀ (hmid h z₀ hz₀).1, ?_⟩
      rintro ⟨w, hw⟩
      by_cases hlw : T.leafLab w = 0
      · simp only [ι', hlw, ↓reduceDIte] at hw
        exact (hmid h z₀ hz₀).2 ⟨w, hinj_side hw⟩
      · simp only [ι', hlw, ↓reduceDIte] at hw
        exact hzero_ne_leaf z₀ _ (hmid h z₀ hz₀).1 hw.symm
    by_cases hv : T.leafLab v = 0
    · simp only [mid', hv, ↓reduceDIte, List.mem_map] at hz
      obtain ⟨z₀, hz₀, rfl⟩ := hz
      exact hmem_orig z₀ hz₀
    · simp only [mid', hv, ↓reduceDIte, List.mem_append, List.mem_map, List.mem_singleton] at hz
      rcases hz with ⟨z₀, hz₀, rfl⟩ | rfl
      · exact hmem_orig z₀ hz₀
      · refine ⟨hlab_retic _, ?_⟩
        rintro ⟨w, hw⟩
        by_cases hlw : T.leafLab w = 0
        · simp only [ι', hlw, ↓reduceDIte] at hw
          exact hzero_ne_retic (ι w) _ ((hlab w).trans hlw) hw
        · simp only [ι', hlw, ↓reduceDIte] at hw
          exact hretic_ne_leaf _ _ hw.symm
  · intro u₁ v₁ u₂ v₂ h₁ h₂ hne
    refine List.disjoint_left.mpr fun z hz₁ hz₂ ↦ ?_
    have hsplit : ∀ ⦃u v : W⦄ (h : T.adj.Adj u v), z ∈ mid' h →
        (∃ z₀ ∈ mid h, toSide z₀ = z) ∨
          (∃ hv : T.leafLab v ≠ 0,
            z = toRetic ⟨T.leafLab v - 1, by have := T.leafLab_le v; omega⟩) := by
      intro u v h hz
      by_cases hv : T.leafLab v = 0
      · simp only [mid', hv, ↓reduceDIte, List.mem_map] at hz; exact Or.inl hz
      · simp only [mid', hv, ↓reduceDIte, List.mem_append, List.mem_map, List.mem_singleton] at hz
        exact hz.imp id (fun h2 ↦ ⟨hv, h2⟩)
    rcases hsplit h₁ hz₁ with ⟨z₁, hz₁', rfl⟩ | ⟨hv₁, rfl⟩ <;>
      rcases hsplit h₂ hz₂ with ⟨z₂, hz₂', heq⟩ | ⟨hv₂, heq⟩
    · obtain rfl := hinj_side heq
      exact List.disjoint_left.mp (hdisj h₁ h₂ hne) hz₁' hz₂'
    · exact hzero_ne_retic z₁ _ (hmid h₁ z₁ hz₁').1 heq
    · exact hzero_ne_retic z₂ _ (hmid h₂ z₂ hz₂').1 heq
    · have hk := congrArg Fin.val (hinj_retic heq)
      dsimp only at hk
      have hv_eq : v₁ = v₂ := T.leaf_eq_of_leafLab_eq hv₁ (by omega)
      subst hv_eq
      obtain ⟨p, -, hp⟩ := exists_parent_of_leaf T hn hv₁
      exact hne (congrArg₂ Prod.mk ((hp u₁ h₁).trans (hp u₂ h₂).symm) rfl)

theorem mergeWithTree_displays_left {n : ℕ} {V₁ V₂ W : Type*}
    [Fintype V₁] [Fintype V₂] [Fintype W]
    (N₁ : RawRootedNetwork n V₁) (N₂ : RawRootedNetwork n V₂) (hn : 2 ≤ n)
    {T : RawRootedNetwork n W} (hdisp : N₁.Displays T) :
    (mergeWithTree N₁ N₂ hn).Displays T := by
  refine displays_of_merge_embed hn (toLeft N₁ N₂) mRetic mLeaf
    (toLeft_injective N₁ N₂)
    (fun a b h ↦ Sum.inl.inj (Sum.inr.inj (Sum.inr.inj (Sum.inr.inj h))))
    (fun a b h ↦ Sum.inr.inj (Sum.inr.inj (Sum.inr.inj (Sum.inr.inj h))))
    (fun v k hv h ↦ by simp [toLeft, hv] at h)
    (fun v k hv h ↦ by simp [toLeft, hv] at h)
    (fun k₁ k₂ h ↦ by cases h)
    (fun {v} hv ↦ by simp [toLeft, hv])
    (fun u v hadj ↦ by
      rw [mergeWithTree_adj_eq]
      have hu := leafLab_eq_zero_of_adj N₁ hadj
      simp only [toLeft, hu, ↓reduceDIte]
      exact (mergeAdj_mLeft_out_iff N₁ N₂ ⟨u, hu⟩ _).mpr ⟨v, hadj, rfl⟩)
    (fun k ↦ by rw [mergeWithTree_adj_eq]; simp [mergeAdj])
    (fun v hv ↦ by rw [mergeWithTree_leafLab_eq]; simp [toLeft, hv, mergeLeafLab])
    (fun _ ↦ by rw [mergeWithTree_leafLab_eq]; rfl)
    (fun _ ↦ by rw [mergeWithTree_leafLab_eq]; rfl)
    hdisp

theorem mergeWithTree_displays_right {n : ℕ} {V₁ V₂ W : Type*}
    [Fintype V₁] [Fintype V₂] [Fintype W]
    (N₁ : RawRootedNetwork n V₁) (N₂ : RawRootedNetwork n V₂) (hn : 2 ≤ n)
    {T : RawRootedNetwork n W} (hdisp : N₂.Displays T) :
    (mergeWithTree N₁ N₂ hn).Displays T := by
  refine displays_of_merge_embed hn (toRight N₁ N₂) mRetic mLeaf
    (toRight_injective N₁ N₂)
    (fun a b h ↦ Sum.inl.inj (Sum.inr.inj (Sum.inr.inj (Sum.inr.inj h))))
    (fun a b h ↦ Sum.inr.inj (Sum.inr.inj (Sum.inr.inj (Sum.inr.inj h))))
    (fun w k hw h ↦ by simp [toRight, hw] at h)
    (fun w k hw h ↦ by simp [toRight, hw] at h)
    (fun k₁ k₂ h ↦ by cases h)
    (fun {w} hw ↦ by simp [toRight, hw])
    (fun u v hadj ↦ by
      rw [mergeWithTree_adj_eq]
      have hu := leafLab_eq_zero_of_adj N₂ hadj
      simp only [toRight, hu, ↓reduceDIte]
      exact (mergeAdj_mRight_out_iff N₁ N₂ ⟨u, hu⟩ _).mpr ⟨v, hadj, rfl⟩)
    (fun k ↦ by rw [mergeWithTree_adj_eq]; simp [mergeAdj])
    (fun w hw ↦ by rw [mergeWithTree_leafLab_eq]; simp [toRight, hw, mergeLeafLab])
    (fun _ ↦ by rw [mergeWithTree_leafLab_eq]; rfl)
    (fun _ ↦ by rw [mergeWithTree_leafLab_eq]; rfl)
    hdisp

private lemma rawDisplays_refl {n : ℕ} {V : Type*} [Fintype V] (N : RawRootedNetwork n V) :
    N.Displays N := by
  rw [RawRootedNetwork.displays_def]
  refine ⟨id, fun _ _ _ ↦ [], Function.injective_id, fun _ ↦ rfl, ?_, by simp, by simp⟩
  intro u v h
  simpa using h

end MergeWithTree

/-! ### 4. Comb Tree and Trivial Network Construction -/

section TrivialNetwork

private def combAdj (n : ℕ) : Digraph (Fin (2 * n - 1)) where
  Adj u v := u.1 < n - 1 ∧
    (v.1 = u.1 + (n - 1) ∨ (u.1 + 1 < n - 1 ∧ v.1 = u.1 + 1) ∨
      (u.1 + 1 = n - 1 ∧ v.1 = 2 * n - 2))

private def combLeafLab (n : ℕ) (v : Fin (2 * n - 1)) : ℕ :=
  if v.1 < n - 1 then 0 else v.1 - (n - 1) + 1

private lemma comb_inDegree_zero {n : ℕ} (hn : 2 ≤ n) :
    (combAdj n).inDegree ⟨0, by omega⟩ = 0 := by
  rw [Digraph.inDegree_eq_zero_iff]
  rintro u ⟨_, h | ⟨_, h⟩ | ⟨_, h⟩⟩ <;> dsimp only at h <;> omega

private lemma comb_inDegree_pos {n : ℕ} (hn : 2 ≤ n) (v : Fin (2 * n - 1)) (hv : v.1 ≠ 0) :
    (combAdj n).inDegree v = 1 := by
  by_cases hlt : v.1 < n - 1
  · refine inDegree_eq_one_of (combAdj n) v ⟨v.1 - 1, by omega⟩ fun u ↦ ⟨?_, ?_⟩
    · rintro ⟨_, h | ⟨_, h⟩ | ⟨_, h⟩⟩ <;> exact Fin.ext (by dsimp; omega)
    · rintro rfl; exact ⟨by dsimp; omega, Or.inr (Or.inl ⟨by dsimp; omega, by dsimp; omega⟩)⟩
  · by_cases hlt2 : v.1 < 2 * n - 2
    · refine inDegree_eq_one_of (combAdj n) v ⟨v.1 - (n - 1), by omega⟩ fun u ↦ ⟨?_, ?_⟩
      · rintro ⟨_, h | ⟨_, h⟩ | ⟨_, h⟩⟩ <;> exact Fin.ext (by dsimp; omega)
      · rintro rfl; exact ⟨by dsimp; omega, Or.inl (by dsimp; omega)⟩
    · refine inDegree_eq_one_of (combAdj n) v ⟨n - 2, by omega⟩ fun u ↦ ⟨?_, ?_⟩
      · rintro ⟨_, h | ⟨_, h⟩ | ⟨_, h⟩⟩ <;> exact Fin.ext (by dsimp; omega)
      · rintro rfl; exact ⟨by dsimp; omega, Or.inr (Or.inr ⟨by dsimp; omega, by omega⟩)⟩

private lemma comb_outDegree_lt {n : ℕ} (hn : 2 ≤ n) (u : Fin (2 * n - 1)) (hu : u.1 < n - 1) :
    (combAdj n).outDegree u = 2 := by
  by_cases hu1 : u.1 + 1 < n - 1
  · refine outDegree_eq_two_of (combAdj n) u ⟨u.1 + (n - 1), by omega⟩ ⟨u.1 + 1, by omega⟩
      (Fin.ne_of_val_ne (by dsimp; omega)) fun v ↦ ⟨?_, ?_⟩
    · rintro ⟨_, h | ⟨_, h⟩ | ⟨_, h⟩⟩; exacts [Or.inl (Fin.ext h), Or.inr (Fin.ext h), by omega]
    · rintro (rfl | rfl); exacts [⟨hu, Or.inl rfl⟩, ⟨hu, Or.inr (Or.inl ⟨hu1, rfl⟩)⟩]
  · refine outDegree_eq_two_of (combAdj n) u ⟨u.1 + (n - 1), by omega⟩ ⟨2 * n - 2, by omega⟩
      (Fin.ne_of_val_ne (by dsimp; omega)) fun v ↦ ⟨?_, ?_⟩
    · rintro ⟨_, h | ⟨_, h⟩ | ⟨_, h⟩⟩; exacts [Or.inl (Fin.ext h), by omega, Or.inr (Fin.ext h)]
    · rintro (rfl | rfl); exacts [⟨hu, Or.inl rfl⟩, ⟨hu, Or.inr (Or.inr ⟨by omega, rfl⟩)⟩]

private lemma comb_outDegree_ge {n : ℕ} (u : Fin (2 * n - 1)) (hu : ¬ u.1 < n - 1) :
    (combAdj n).outDegree u = 0 := by
  rw [Digraph.outDegree_eq_zero_iff]
  rintro v ⟨h, _⟩
  exact hu h

private def combRawTree {n : ℕ} (hn : 2 ≤ n) : RawRootedNetwork n (Fin (2 * n - 1)) where
  adj := combAdj n
  leafLab := combLeafLab n
  acyclic := isAcyclic_of_rank (combAdj n) Fin.val fun _ _ huv ↦ by
    rcases huv with ⟨_, h | ⟨_, h⟩ | ⟨_, h⟩⟩ <;> omega
  existsUnique_source := by
    refine ⟨⟨0, by omega⟩, Digraph.isSource_iff_inDegree_eq_zero.mpr (comb_inDegree_zero hn),
      fun x hx ↦ ?_⟩
    dsimp only at hx
    rw [Digraph.isSource_iff_inDegree_eq_zero] at hx
    by_cases hx0 : x.1 = 0
    · exact Fin.ext hx0
    · have := comb_inDegree_pos hn x hx0; omega
  source_outDegree x hx _ := by
    rw [Digraph.isSource_iff_inDegree_eq_zero] at hx
    have hx0 : x.1 = 0 := by_contra fun h ↦ by have := comb_inDegree_pos hn x h; omega
    exact comb_outDegree_lt hn x (by omega)
  leaf_iff_outDegree_zero v := by
    by_cases hv : v.1 < n - 1
    · simp [combLeafLab, hv, comb_outDegree_lt hn v hv]
    · simp [combLeafLab, hv, comb_outDegree_ge v hv]
  leaf_inDegree v ho _ := by
    by_cases hv : v.1 < n - 1
    · have := comb_outDegree_lt hn v hv; omega
    · exact comb_inDegree_pos hn v (by omega)
  leafLab_le v := by dsimp [combLeafLab]; split_ifs <;> omega
  existsUnique_leafLab k hk1 hkn := by
    refine ⟨⟨k - 1 + (n - 1), by omega⟩, by simp only [combLeafLab]; split_ifs <;> omega,
      fun x hx ↦ ?_⟩
    simp only [combLeafLab] at hx
    split_ifs at hx
    · omega
    · exact Fin.ext (by dsimp; omega)
  internal_deg v hns ho := by
    rw [Digraph.isSource_iff_inDegree_eq_zero] at hns
    have hv0 : v.1 ≠ 0 := fun h ↦
      hns (by rw [show v = ⟨0, by omega⟩ from Fin.ext h]; exact comb_inDegree_zero hn)
    have hv_lt : v.1 < n - 1 := by_contra fun h ↦ ho (comb_outDegree_ge v h)
    exact Or.inl ⟨comb_inDegree_pos hn v hv0, by rw [comb_outDegree_lt hn v hv_lt]⟩
  binary_in v := by
    by_cases hv0 : v.1 = 0
    · rw [show v = ⟨0, by omega⟩ from Fin.ext hv0, comb_inDegree_zero hn]; omega
    · rw [comb_inDegree_pos hn v hv0]; omega
  binary_out v := by
    by_cases hv : v.1 < n - 1
    · rw [comb_outDegree_lt hn v hv]
    · rw [comb_outDegree_ge v hv]; omega

private lemma combRawTree_reticCount {n : ℕ} (hn : 2 ≤ n) :
    (combRawTree hn).reticCount = 0 := by
  classical
  rw [RawRootedNetwork.reticCount_def, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro v _ hv
  change (combAdj n).inDegree v = 2 at hv
  by_cases hv0 : v.1 = 0
  · rw [show v = ⟨0, by omega⟩ from Fin.ext hv0, comb_inDegree_zero hn] at hv; omega
  · rw [comb_inDegree_pos hn v hv0] at hv; omega

/-- Every finite set of at most `t ≥ 1` rooted binary trees on `n ≥ 2` leaves is displayed by some
rooted binary network with `(t - 1) * n` reticulations. -/
theorem trivialRootedNetwork_exists {n t : ℕ} (hn : 2 ≤ n) (ht : 1 ≤ t)
    (S : Finset (RootedTree n)) (hcard : S.card ≤ t) :
    ∃ N : RootedNetwork n ((t - 1) * n), ∀ T ∈ S, N.Displays T := by
  classical
  induction t, ht using Nat.le_induction generalizing S with
  | base =>
    rw [Nat.sub_self, zero_mul]
    by_cases hs : S.Nonempty
    · obtain ⟨a, ha⟩ := Finset.card_eq_one.mp (le_antisymm hcard hs.card_pos)
      subst ha
      refine ⟨a, fun T hT ↦ ?_⟩
      rw [Finset.mem_singleton.mp hT, RootedNetwork.displays_rep_iff]
      exact rawDisplays_refl (RootedNetwork.rep a).1
    · rw [Finset.not_nonempty_iff_eq_empty] at hs
      subst hs
      exact ⟨RootedNetwork.mk (combRawTree hn) (combRawTree_reticCount hn),
        fun _ h ↦ (Finset.notMem_empty _ h).elim⟩
  | succ k hk ih =>
    rw [Nat.add_sub_cancel]
    by_cases hlek : S.card ≤ k
    · obtain ⟨N₁, hN₁⟩ := ih S hlek
      exact RootedNetwork.exists_le_retic_displays hn
        (Nat.mul_le_mul_right n (Nat.sub_le k 1)) N₁ S hN₁
    · have hs : S.Nonempty := Finset.card_pos.mp (by omega)
      obtain ⟨a, ha⟩ := hs
      obtain ⟨N₁, hN₁⟩ := ih (S.erase a) (by rw [Finset.card_erase_of_mem ha]; omega)
      let M := mergeWithTree N₁.rep.1 (RootedNetwork.rep a).1 hn
      have hret : M.reticCount = k * n := by
        rw [mergeWithTree_reticCount, N₁.rep.2, (RootedNetwork.rep a).2, add_zero,
          ← Nat.succ_mul, Nat.succ_eq_add_one, Nat.sub_add_cancel hk]
      refine ⟨RootedNetwork.mk M hret, fun T hT ↦ ?_⟩
      by_cases hTa : T = a
      · have hraw := mergeWithTree_displays_right N₁.rep.1 (RootedNetwork.rep a).1 hn
          (rawDisplays_refl (RootedNetwork.rep a).1)
        rw [← RootedNetwork.displays_mk_iff hret (RootedNetwork.rep a).2,
          RootedNetwork.mk_rep a] at hraw
        exact hTa ▸ hraw
      · have hdisp₁ := hN₁ T (Finset.mem_erase.mpr ⟨hTa, hT⟩)
        rw [RootedNetwork.displays_rep_iff] at hdisp₁
        have hraw := mergeWithTree_displays_left N₁.rep.1 (RootedNetwork.rep a).1 hn hdisp₁
        rwa [← RootedNetwork.displays_mk_iff hret (RootedNetwork.rep T).2,
          RootedNetwork.mk_rep T] at hraw

end TrivialNetwork

end Papers.arxiv_2508_21749
