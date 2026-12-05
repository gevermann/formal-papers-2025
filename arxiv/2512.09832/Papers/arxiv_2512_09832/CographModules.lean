/-
Copyright (c) 2026 FormalPapers Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/-
Source paper attribution (adapted work):
  Title: Dichotomy results for classes of countable graphs
  Author(s): Vittorio Cipriani, Ekaterina Fokina, Matthew Harrison-Trainor, Liling Ko,
    Dino Rossegger
  Source: https://arxiv.org/abs/2512.09832 (arXiv:2512.09832v2)
  Copyright (c) 2026 Vittorio Cipriani, Ekaterina Fokina, Matthew Harrison-Trainor, Liling Ko,
    Dino Rossegger (retained under CC BY 4.0)
  Source License: Creative Commons Attribution 4.0 International (CC BY 4.0)
    https://creativecommons.org/licenses/by/4.0/
  Legal Code: https://creativecommons.org/licenses/by/4.0/legalcode
  Warranty Disclaimer: Provided as-is without warranties of any kind (CC BY 4.0 Section 5).
  Modifications: Adapted into a Lean 4 formalization; no endorsement by the authors is implied.
-/

public import Papers.arxiv_2512_09832.Preliminaries
public import Mathlib.ModelTheory.Syntax
public import Mathlib.ModelTheory.Complexity

/-!
# Decomposition Trees (Cotrees), Modules, and Automorphisms of Cographs

This module develops the modular decomposition theory for arbitrary (finite or infinite) cographs
used in Section 4.1 of Cipriani–Fokina–Harrison-Trainor–Ko–Rossegger:

1. **Densely labeled ramified meet-trees (`Cotree`)** and their associated leaf-meet cographs
   (`graphOfCotree`, `isCograph_graphOfCotree`).
2. **Lemma 4.8 (`claim:M`)**: In any cograph `G`, the least module `M(u, v)` containing distinct
   vertices `u, v` is obtained in two steps (`leastModule_eq_twoStep`) and is defined by a
   finitary `∃₁` formula (`leastModuleFormula`).
3. **Lemma 4.9 (`claim:S`)**: The least strong module `S(u, v)` equals
   `{w | w ∈ M(u, v) ∨ (w ≠ u ∧ v ∉ M(u, w))}` (`leastStrongModule_eq_strongCand`), and is defined
   by the disjunction of a finitary `∃₁` and a finitary `∀₁` formula (`leastStrongModuleFormula`).
4. **Courcelle–Delhommé decomposition tree (`decompTree`)**: Robust modules of any cograph form
   a densely labeled ramified meet-tree whose leaf-meet graph is canonically isomorphic to `G`
   (`graphOfCotree_decompTree_iso`, `decompTree_graphOfCotree_iso`).
5. **Automorphism obstruction for Theorem 4.11**: Every cograph admitting an order-3 automorphism
   also admits an order-2 automorphism (`exists_order_two_aut_of_order_three_cograph`), so no
   cograph has automorphism group isomorphic to `ℤ/3ℤ` (`not_autGroup_iso_zmod3_of_isCograph`).
-/

public section

open FirstOrder FirstOrder.Language SimpleGraph Set

namespace Papers.arxiv_2512_09832

/-! ### 1. Densely Labeled Ramified Meet-Trees (`Cotree`) -/

section Cotrees

/-- A densely labeled ramified meet-tree (cotree): a meet-semilattice whose lower sets are
linearly ordered, labeled by `{0, 1, 2}` where `2` marks leaves (maximal elements), every
non-leaf is the meet of two leaves above it (ramification), and between any two comparable
non-leaves of the same label lies a node of the opposite `{0, 1}` label (density). -/
structure Cotree (α : Type*) where
  /-- The underlying meet-semilattice order (root direction is downward, leaves are maximal). -/
  order : SemilatticeInf α
  /-- Node label: `0` (parallel/non-edge), `1` (series/edge), `2` (leaf). -/
  label : α → Fin 3
  /-- Predecessors of any node are linearly ordered. -/
  tree_order : ∀ x y z : α, order.le y x → order.le z x → order.le y z ∨ order.le z y
  /-- Leaves are precisely the maximal elements (equivalently, those with label `2`). -/
  leaf_iff : ∀ x : α, label x = 2 ↔ ∀ y : α, order.le x y → y = x
  /-- Ramification: every non-leaf is the meet of two distinct leaves above it. -/
  ramified : ∀ x : α, label x ≠ 2 →
    ∃ u v : α, label u = 2 ∧ label v = 2 ∧ order.inf u v = x
  /-- Density: between any two strictly comparable non-leaves with the same label lies a node
  with the opposite `{0, 1}` label. -/
  dense : ∀ x y : α, order.lt x y → label x ≠ 2 → label y ≠ 2 → label x = label y →
    ∃ z : α, order.lt x z ∧ order.lt z y ∧ label z ≠ 2 ∧ label z ≠ label x

/-- An isomorphism between two densely labeled ramified meet-trees. -/
structure CotreeIso {α β : Type*} (T₁ : Cotree α) (T₂ : Cotree β) extends α ≃ β where
  /-- Order preservation. -/
  map_le_iff' : ∀ {x y : α}, T₂.order.le (toFun x) (toFun y) ↔ T₁.order.le x y
  /-- Label preservation. -/
  map_label' : ∀ x : α, T₂.label (toFun x) = T₁.label x

/-- The leaf-meet graph associated to a densely labeled ramified meet-tree `T`: vertices are
leaves (`label = 2`), and two distinct leaves are adjacent iff their meet has label `1`. -/
@[expose] def graphOfCotree {α : Type*} (T : Cotree α) : SimpleGraph {x : α // T.label x = 2} where
  Adj u v := u ≠ v ∧ T.label (T.order.inf u.val v.val) = 1
  symm := ⟨fun u v ⟨hne, hl⟩ => by
    let _ : SemilatticeInf α := T.order
    refine ⟨hne.symm, ?_⟩
    change T.label (v.val ⊓ u.val) = 1
    rw [inf_comm]
    exact hl⟩
  loopless := ⟨fun u ⟨hne, _⟩ => hne rfl⟩

theorem graphOfCotree_adj {α : Type*} (T : Cotree α) (u v : {x : α // T.label x = 2}) :
    (graphOfCotree T).Adj u v ↔ u ≠ v ∧ T.label (T.order.inf u.val v.val) = 1 :=
  Iff.rfl

/-- Basic meet property in a tree-order: if `a ⊓ b > m` and `b ⊓ c > m`, then `a ⊓ c > m`. -/
theorem Cotree.lt_inf_trans {α : Type*} (T : Cotree α) {m a b c : α}
    (hab : T.order.lt m (T.order.inf a b)) (hbc : T.order.lt m (T.order.inf b c)) :
    T.order.lt m (T.order.inf a c) := by
  let _ : SemilatticeInf α := T.order
  have hle1 : a ⊓ b ≤ b := inf_le_right
  have hle2 : b ⊓ c ≤ b := inf_le_left
  rcases T.tree_order b (a ⊓ b) (b ⊓ c) hle1 hle2 with h | h
  · exact lt_of_lt_of_le hab (le_inf inf_le_left (h.trans inf_le_right))
  · exact lt_of_lt_of_le hbc (le_inf (h.trans inf_le_left) inf_le_right)

/-- If `a ⊓ b > m` and `m ≤ a ⊓ c` and `¬ (a ⊓ c > m)`, then `a ⊓ c = m`. -/
theorem Cotree.inf_eq_of_not_lt {α : Type*} (T : Cotree α) {m a c : α}
    (hma : T.order.le m a) (hmc : T.order.le m c) (hnot : ¬ T.order.lt m (T.order.inf a c)) :
    T.order.inf a c = m := by
  let _ : SemilatticeInf α := T.order
  have hle : m ≤ a ⊓ c := le_inf hma hmc
  exact (eq_of_le_of_not_lt hle hnot).symm

/-- If `u, v, w` are nodes with `u ⊓ w > u ⊓ v`, then `w ⊓ v = u ⊓ v`. -/
theorem Cotree.inf_eq_of_lt_inf {α : Type*} (T : Cotree α) {u v w : α}
    (h : T.order.lt (T.order.inf u v) (T.order.inf w u)) :
    T.order.inf w v = T.order.inf u v := by
  let _ : SemilatticeInf α := T.order
  have hle : u ⊓ v ≤ w ⊓ v := le_inf (h.le.trans inf_le_left) inf_le_right
  apply le_antisymm _ hle
  rcases T.tree_order w (w ⊓ u) (w ⊓ v) inf_le_left inf_le_left with h1 | h1
  · have h2 : w ⊓ u ≤ u ⊓ v := le_inf inf_le_right (h1.trans inf_le_right)
    exact absurd (lt_of_lt_of_le h h2) (lt_irrefl _)
  · exact le_inf (h1.trans inf_le_right) inf_le_right

/-- Every leaf-meet graph of a cotree is `P₄`-free (a cograph). -/
theorem isCograph_graphOfCotree {α : Type*} (T : Cotree α) :
    IsEmpty (pathGraph 4 ↪g graphOfCotree T) := by
  let _ : SemilatticeInf α := T.order
  refine ⟨fun e => ?_⟩
  let v : Fin 4 → α := fun i => (e i).val
  let m : α := ((v 0 ⊓ v 1) ⊓ v 2) ⊓ v 3
  have hm : ∀ i : Fin 4, m ≤ v i := fun i => by
    fin_cases i
    · exact ((inf_le_left.trans inf_le_left).trans inf_le_left)
    · exact ((inf_le_left.trans inf_le_left).trans inf_le_right)
    · exact inf_le_left.trans inf_le_right
    · exact inf_le_right
  let C : Fin 4 → Prop := fun i => m < v 0 ⊓ v i
  have hC0 : C 0 := by
    change m < v 0 ⊓ v 0
    rw [inf_idem]
    by_contra hnot
    have heq : m = v 0 := eq_of_le_of_not_lt (hm 0) hnot
    have h1 : v 0 ≤ v 1 := heq ▸ hm 1
    have h01 : v 0 = v 1 := ((T.leaf_iff (v 0)).mp (e 0).property (v 1) h1).symm
    exact absurd (Subtype.ext h01) (e.injective.ne (by decide : (0 : Fin 4) ≠ 1))
  have hnotall : ∃ j : Fin 4, ¬ C j := by
    by_contra hall
    push Not at hall
    have h1 : m < v 0 ⊓ v 1 := hall 1
    have h2 : m < v 0 ⊓ v 2 := hall 2
    have h3 : m < v 0 ⊓ v 3 := hall 3
    have h12 : m < (v 0 ⊓ v 1) ⊓ (v 0 ⊓ v 2) := by
      rcases T.tree_order (v 0) (v 0 ⊓ v 1) (v 0 ⊓ v 2) inf_le_left inf_le_left with h | h
      · rwa [inf_eq_left.mpr h]
      · rwa [inf_eq_right.mpr h]
    have h123 : m < ((v 0 ⊓ v 1) ⊓ (v 0 ⊓ v 2)) ⊓ (v 0 ⊓ v 3) := by
      have hleA : (v 0 ⊓ v 1) ⊓ (v 0 ⊓ v 2) ≤ v 0 := inf_le_left.trans inf_le_left
      rcases T.tree_order (v 0) ((v 0 ⊓ v 1) ⊓ (v 0 ⊓ v 2)) (v 0 ⊓ v 3) hleA inf_le_left with h | h
      · rwa [inf_eq_left.mpr h]
      · rwa [inf_eq_right.mpr h]
    have hleM : ((v 0 ⊓ v 1) ⊓ (v 0 ⊓ v 2)) ⊓ (v 0 ⊓ v 3) ≤ m :=
      le_inf
        (le_inf (inf_le_left.trans inf_le_left)
          (inf_le_left.trans (inf_le_right.trans inf_le_right)))
        (inf_le_right.trans inf_le_right)
    exact lt_irrefl m (lt_of_lt_of_le h123 hleM)
  have hcross : ∀ i j : Fin 4, C i → ¬ C j → v i ⊓ v j = m := by
    intro i j hCi hCj
    apply T.inf_eq_of_not_lt (hm i) (hm j)
    intro hlt
    exact hCj (T.lt_inf_trans hCi hlt)
  have hadj_cross : ∀ i j : Fin 4, C i → ¬ C j →
      ((pathGraph 4).Adj i j ↔ T.label m = 1) := by
    intro i j hCi hCj
    rw [← e.map_rel_iff]
    have hne : e i ≠ e j := fun h => hCj (by rwa [← e.injective h])
    change (e i ≠ e j ∧ T.label (v i ⊓ v j) = 1) ↔ T.label m = 1
    rw [hcross i j hCi hCj]
    simp [hne]
  by_cases hlab : T.label m = 1
  · have hsame : ∀ i j : Fin 4, ¬ (pathGraph 4).Adj i j → (C i ↔ C j) := by
      intro i j hna
      constructor
      · intro hCi; by_contra hCj; exact hna ((hadj_cross i j hCi hCj).mpr hlab)
      · intro hCj; by_contra hCi
        exact hna ((hadj_cross j i hCj hCi).mpr hlab).symm
    have h02 : C 2 := (hsame 0 2 (by simp [pathGraph_adj])).mp hC0
    have h03 : C 3 := (hsame 0 3 (by simp [pathGraph_adj])).mp hC0
    have h13 : C 1 := (hsame 1 3 (by simp [pathGraph_adj])).mpr h03
    obtain ⟨j, hj⟩ := hnotall
    fin_cases j <;> contradiction
  · have hsame : ∀ i j : Fin 4, (pathGraph 4).Adj i j → (C i ↔ C j) := by
      intro i j ha
      constructor
      · intro hCi; by_contra hCj; exact hlab ((hadj_cross i j hCi hCj).mp ha)
      · intro hCj; by_contra hCi
        exact hlab ((hadj_cross j i hCj hCi).mp ha.symm)
    have h1 : C 1 := (hsame 0 1 (by simp [pathGraph_adj])).mp hC0
    have h2 : C 2 := (hsame 1 2 (by simp [pathGraph_adj])).mp h1
    have h3 : C 3 := (hsame 2 3 (by simp [pathGraph_adj])).mp h2
    obtain ⟨j, hj⟩ := hnotall
    fin_cases j <;> contradiction

end Cotrees

/-! ### 2. Modules, Strong Modules, Lemma 4.8 (`claim:M`), and Lemma 4.9 (`claim:S`) -/

section Modules

variable {V : Type*}

/-- A subset `M ⊆ V` is a *module* of `G` if every vertex outside `M` has uniform adjacency to all
vertices in `M`. -/
@[expose] def IsModule (G : SimpleGraph V) (M : Set V) : Prop :=
  ∀ x ∈ M, ∀ y ∈ M, ∀ z ∉ M, G.Adj z x ↔ G.Adj z y

/-- A vertex `w` *witnesses that `{u, v}` is not a module* if `w ∉ {u, v}` and `w` is adjacent to
one of `u, v` and non-adjacent to the other. -/
@[expose] def Witnesses (G : SimpleGraph V) (u v w : V) : Prop :=
  w ≠ u ∧ w ≠ v ∧ (G.Adj w u ↔ ¬ G.Adj w v)

/-- The two-step closure candidate for the least module `M(u, v)` from Lemma 4.8 (`claim:M`). -/
@[expose] def TwoStep (G : SimpleGraph V) (u v : V) : Set V :=
  {w | w = u ∨ w = v ∨ Witnesses G u v w ∨
    ∃ w', Witnesses G u v w' ∧ (Witnesses G u w' w ∨ Witnesses G v w' w)}

/-- The least module `M(u, v)` containing `u` and `v`. -/
@[expose] def leastModule (G : SimpleGraph V) (u v : V) : Set V :=
  ⋂₀ {M : Set V | IsModule G M ∧ u ∈ M ∧ v ∈ M}

theorem mem_leastModule_iff {G : SimpleGraph V} {u v w : V} :
    w ∈ leastModule G u v ↔ ∀ M : Set V, IsModule G M → u ∈ M → v ∈ M → w ∈ M := by
  simp [leastModule]

/-- Two sets *overlap* if they intersect and neither is contained in the other. -/
@[expose] def Overlaps (A B : Set V) : Prop :=
  (A ∩ B).Nonempty ∧ ¬ A ⊆ B ∧ ¬ B ⊆ A

/-- A module `S` is *strong* if it does not overlap any module of `G`. -/
@[expose] def IsStrongModule (G : SimpleGraph V) (S : Set V) : Prop :=
  IsModule G S ∧ ∀ M : Set V, IsModule G M → ¬ Overlaps S M

/-- The least strong module `S(u, v)` containing `u` and `v`. -/
@[expose] def leastStrongModule (G : SimpleGraph V) (u v : V) : Set V :=
  ⋂₀ {S : Set V | IsStrongModule G S ∧ u ∈ S ∧ v ∈ S}

/-- The candidate set for `S(u, v)` from Lemma 4.9 (`claim:S`). -/
@[expose] def strongCand (G : SimpleGraph V) (u v : V) : Set V :=
  {w | w ∈ leastModule G u v ∨ (w ≠ u ∧ v ∉ leastModule G u w)}

theorem mem_strongCand_iff {G : SimpleGraph V} {u v w : V} :
    w ∈ strongCand G u v ↔ w ∈ leastModule G u v ∨ (w ≠ u ∧ v ∉ leastModule G u w) :=
  Iff.rfl

theorem isModule_compl_iff {G : SimpleGraph V} {M : Set V} :
    IsModule Gᶜ M ↔ IsModule G M := by
  constructor <;> intro h x hx y hy z hz
  · have hzx : z ≠ x := fun hEq => hz (hEq ▸ hx)
    have hzy : z ≠ y := fun hEq => hz (hEq ▸ hy)
    have := h x hx y hy z hz
    rw [compl_adj, compl_adj] at this
    tauto
  · have hzx : z ≠ x := fun hEq => hz (hEq ▸ hx)
    have hzy : z ≠ y := fun hEq => hz (hEq ▸ hy)
    have := h x hx y hy z hz
    rw [compl_adj, compl_adj]
    tauto

theorem witnesses_compl_iff {G : SimpleGraph V} {u v w : V} :
    Witnesses Gᶜ u v w ↔ Witnesses G u v w := by
  simp only [Witnesses, compl_adj]
  tauto

theorem twoStep_compl {G : SimpleGraph V} {u v : V} :
    TwoStep Gᶜ u v = TwoStep G u v := by
  ext w
  simp only [TwoStep, mem_ofPred_eq, witnesses_compl_iff]

theorem leastModule_compl {G : SimpleGraph V} {u v : V} :
    leastModule Gᶜ u v = leastModule G u v := by
  simp only [leastModule, isModule_compl_iff]

theorem isStrongModule_compl_iff {G : SimpleGraph V} {S : Set V} :
    IsStrongModule Gᶜ S ↔ IsStrongModule G S := by
  simp only [IsStrongModule, isModule_compl_iff]

theorem leastStrongModule_compl {G : SimpleGraph V} {u v : V} :
    leastStrongModule Gᶜ u v = leastStrongModule G u v := by
  simp only [leastStrongModule, isStrongModule_compl_iff]

theorem strongCand_compl {G : SimpleGraph V} {u v : V} :
    strongCand Gᶜ u v = strongCand G u v := by
  simp only [strongCand, leastModule_compl]

theorem isModule_sInter {G : SimpleGraph V} {ℱ : Set (Set V)}
    (hℱ : ∀ M ∈ ℱ, IsModule G M) : IsModule G (⋂₀ ℱ) := by
  intro x hx y hy z hz
  simp only [mem_sInter, not_forall] at hz
  obtain ⟨M, hM, hzM⟩ := hz
  exact hℱ M hM x (hx M hM) y (hy M hM) z hzM

theorem isModule_leastModule (G : SimpleGraph V) (u v : V) : IsModule G (leastModule G u v) :=
  isModule_sInter fun _ h => h.1

theorem mem_leastModule_left (G : SimpleGraph V) (u v : V) : u ∈ leastModule G u v :=
  fun _ h => h.2.1

theorem mem_leastModule_right (G : SimpleGraph V) (u v : V) : v ∈ leastModule G u v :=
  fun _ h => h.2.2

theorem leastModule_subset {G : SimpleGraph V} {M : Set V} {u v : V}
    (hM : IsModule G M) (hu : u ∈ M) (hv : v ∈ M) : leastModule G u v ⊆ M :=
  sInter_subset_of_mem ⟨hM, hu, hv⟩

theorem isStrongModule_sInter {G : SimpleGraph V} {ℱ : Set (Set V)}
    (hℱ : ∀ S ∈ ℱ, IsStrongModule G S) : IsStrongModule G (⋂₀ ℱ) := by
  refine ⟨isModule_sInter fun S hS => (hℱ S hS).1, fun M hM ⟨⟨x, hxI, hxM⟩, hnot1, hnot2⟩ => ?_⟩
  have hnotM : ∃ z ∈ M, z ∉ ⋂₀ ℱ := not_subset.mp hnot2
  obtain ⟨z, hzM, hzI⟩ := hnotM
  simp only [mem_sInter, not_forall] at hzI
  obtain ⟨S, hS, hzS⟩ := hzI
  have hnoOv := (hℱ S hS).2 M hM
  have hsub : S ⊆ M := by
    by_contra hSnotM
    exact hnoOv ⟨⟨x, hxI S hS, hxM⟩, hSnotM, fun hMS => hzS (hMS hzM)⟩
  exact hnot1 ((sInter_subset_of_mem hS).trans hsub)

theorem isStrongModule_leastStrongModule (G : SimpleGraph V) (u v : V) :
    IsStrongModule G (leastStrongModule G u v) :=
  isStrongModule_sInter fun _ h => h.1

theorem isStrongModule_singleton (G : SimpleGraph V) (u : V) : IsStrongModule G {u} := by
  refine ⟨fun x hx y hy _ _ => by simp_all, fun M _ ⟨⟨x, hx1, hxM⟩, hnot1, _⟩ => ?_⟩
  have hxEq : x = u := hx1
  subst hxEq
  exact hnot1 (singleton_subset_iff.mpr hxM)

theorem isStrongModule_univ (G : SimpleGraph V) : IsStrongModule G univ :=
  ⟨fun _ _ _ _ z hz => absurd (mem_univ z) hz, fun _ _ ⟨_, _, h2⟩ => h2 (subset_univ _)⟩

/-- Helper to build an induced `P₄` from 4 vertices `a - b - c - d` with all non-edges verified. -/
theorem pathGraph4_emb_of_four' {G : SimpleGraph V} {a b c d : V}
    (hab : G.Adj a b) (hbc : G.Adj b c) (hcd : G.Adj c d)
    (hac : ¬ G.Adj a c) (had : ¬ G.Adj a d) (hbd : ¬ G.Adj b d) :
    Nonempty (pathGraph 4 ↪g G) := by
  have hne_ab : a ≠ b := hab.ne
  have hne_bc : b ≠ c := hbc.ne
  have hne_cd : c ≠ d := hcd.ne
  have hne_ac : a ≠ c := fun h => had (h ▸ hcd)
  have hne_ad : a ≠ d := fun h => hac (h ▸ hcd.symm)
  have hne_bd : b ≠ d := fun h => had (h ▸ hab)
  let f : Fin 4 → V := ![a, b, c, d]
  have hinj : Function.Injective f := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> dsimp [f] at hij
    all_goals first
      | rfl
      | exact absurd hij hne_ab | exact absurd hij.symm hne_ab
      | exact absurd hij hne_bc | exact absurd hij.symm hne_bc
      | exact absurd hij hne_cd | exact absurd hij.symm hne_cd
      | exact absurd hij hne_ac | exact absurd hij.symm hne_ac
      | exact absurd hij hne_ad | exact absurd hij.symm hne_ad
      | exact absurd hij hne_bd | exact absurd hij.symm hne_bd
  have hac' : ¬ G.Adj c a := fun h => hac h.symm
  have had' : ¬ G.Adj d a := fun h => had h.symm
  have hbd' : ¬ G.Adj d b := fun h => hbd h.symm
  have hirr : ∀ x : V, ¬ G.Adj x x := fun x => G.loopless.irrefl x
  refine ⟨{ toFun := f
            inj' := hinj
            map_rel_iff' := fun {i j} => by
              fin_cases i <;> fin_cases j
              all_goals first
                | exact iff_of_true (by dsimp [f]; exact hab) (by decide)
                | exact iff_of_true (by dsimp [f]; exact hab.symm) (by decide)
                | exact iff_of_true (by dsimp [f]; exact hbc) (by decide)
                | exact iff_of_true (by dsimp [f]; exact hbc.symm) (by decide)
                | exact iff_of_true (by dsimp [f]; exact hcd) (by decide)
                | exact iff_of_true (by dsimp [f]; exact hcd.symm) (by decide)
                | exact iff_of_false (by dsimp [f]; exact hirr _) (by decide)
                | exact iff_of_false (by dsimp [f]; exact hac) (by decide)
                | exact iff_of_false (by dsimp [f]; exact hac') (by decide)
                | exact iff_of_false (by dsimp [f]; exact had) (by decide)
                | exact iff_of_false (by dsimp [f]; exact had') (by decide)
                | exact iff_of_false (by dsimp [f]; exact hbd) (by decide)
                | exact iff_of_false (by dsimp [f]; exact hbd') (by decide) }⟩

/-- The complement of a cograph is a cograph. -/
theorem compl_isEmpty_pathGraph4 {G : SimpleGraph V}
    (hG : IsEmpty (pathGraph 4 ↪g G)) : IsEmpty (pathGraph 4 ↪g Gᶜ) := by
  refine ⟨fun e => hG.false ?_⟩
  let σ : pathGraph 4 ≃g (pathGraph 4)ᶜ :=
    { toFun := ![1, 3, 0, 2]
      invFun := ![2, 0, 3, 1]
      left_inv := fun i => by fin_cases i <;> rfl
      right_inv := fun i => by fin_cases i <;> rfl
      map_rel_iff' := fun {i j} => by
        fin_cases i <;> fin_cases j <;> decide }
  exact
    { toFun := fun i => e (σ i)
      inj' := e.injective.comp σ.injective
      map_rel_iff' := fun {i j} => by
        have h1 := e.map_rel_iff (a := σ i) (b := σ j)
        have h2 := σ.map_rel_iff (a := i) (b := j)
        simp only [compl_adj] at h1 h2
        by_cases hij : i = j
        · subst hij
          exact iff_of_false (G.loopless.irrefl _) ((pathGraph 4).loopless.irrefl _)
        · have hne : e (σ i) ≠ e (σ j) := fun h => hij (σ.injective (e.injective h))
          have hne' : σ i ≠ σ j := fun h => hij (σ.injective h)
          change G.Adj (e (σ i)) (e (σ j)) ↔ (pathGraph 4).Adj i j
          by_cases hGij : G.Adj (e (σ i)) (e (σ j))
          · exact iff_of_true hGij (h2.mp ⟨hne', fun h => (h1.mpr h).2 hGij⟩)
          · exact iff_of_false hGij (fun h => (h2.mpr h).2 (h1.mp ⟨hne, hGij⟩)) }

/-- Every element of `TwoStep G u v` belongs to `leastModule G u v`. -/
theorem twoStep_subset_leastModule (G : SimpleGraph V) (u v : V) :
    TwoStep G u v ⊆ leastModule G u v := by
  intro w hw M ⟨hM, huM, hvM⟩
  have hwit : ∀ a b x, a ∈ M → b ∈ M → Witnesses G a b x → x ∈ M := by
    intro a b x ha hb ⟨_, _, hdiff⟩
    by_contra hxM
    have := hM a ha b hb x hxM
    tauto
  rcases hw with rfl | rfl | hw | ⟨w', hw', hww' | hww'⟩
  · exact huM
  · exact hvM
  · exact hwit u v w huM hvM hw
  · exact hwit u w' w huM (hwit u v w' huM hvM hw') hww'
  · exact hwit v w' w hvM (hwit u v w' huM hvM hw') hww'

private theorem no_adj_to_twoStep_when_not_adj_uv {G : SimpleGraph V}
    (hG : IsEmpty (pathGraph 4 ↪g G)) {u v z : V} (hz : z ∉ TwoStep G u v)
    (hzu : ¬ G.Adj z u) (hzv : ¬ G.Adj z v) :
    ∀ x ∈ TwoStep G u v, ¬ G.Adj z x := by
  intro x hx hzx
  have hzx_ne : z ≠ x := hzx.ne
  have hzu_ne : z ≠ u := fun h => hz (.inl h)
  have hzv_ne : z ≠ v := fun h => hz (.inr (.inl h))
  have hx_not_wit : ¬ Witnesses G u v x := by
    intro hwit
    exact hz (.inr (.inr (.inr ⟨x, hwit, .inl ⟨hzu_ne, hzx_ne, by simp [hzu, hzx]⟩⟩)))
  rcases hx with rfl | rfl | hwx | ⟨w', hw', hxw'⟩
  · exact hzu hzx
  · exact hzv hzx
  · exact hx_not_wit hwx
  · have hzw' : ¬ G.Adj z w' := by
      intro hzw'
      exact hz (.inr (.inr (.inr ⟨w', hw', .inl ⟨hzu_ne, hzw'.ne, by simp [hzu, hzw']⟩⟩)))
    have haux : ∀ a b : V, (a = u ∧ b = v ∨ a = v ∧ b = u) →
        Witnesses G a b w' → Witnesses G a w' x → False := by
      intro a b hab ⟨hw'a, hw'b, hwa_wb⟩ ⟨hxa, hxw'_ne, hxa_xw'⟩
      have hza : ¬ G.Adj z a := by rcases hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption
      have hzb : ¬ G.Adj z b := by rcases hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption
      have hxb_eq : G.Adj x a ↔ G.Adj x b := by
        have h1 : x ≠ u := by
          rcases hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact hxa
          · intro h; subst h; exact hzu hzx
        have h2 : x ≠ v := by
          rcases hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · intro h; subst h; exact hzv hzx
          · exact hxa
        by_contra hne
        have : Witnesses G u v x := ⟨h1, h2, by
          rcases hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> tauto⟩
        exact hx_not_wit this
      by_cases haw' : G.Adj w' a
      · have hbw' : ¬ G.Adj w' b := hwa_wb.mp haw'
        by_cases hax : G.Adj x a
        · have hxw'_na : ¬ G.Adj x w' := hxa_xw'.mp hax
          exact hG.false (pathGraph4_emb_of_four' hzx hax haw'.symm hza hzw' hxw'_na).some
        · have hxw'_a : G.Adj x w' := by tauto
          exact hG.false (pathGraph4_emb_of_four' hzx hxw'_a haw' hzw' hza hax).some
      · have hbw' : G.Adj w' b := by tauto
        by_cases hax : G.Adj x a
        · have hbx : G.Adj x b := hxb_eq.mp hax
          have hxw'_na : ¬ G.Adj x w' := hxa_xw'.mp hax
          exact hG.false (pathGraph4_emb_of_four' hzx hbx hbw'.symm hzb hzw' hxw'_na).some
        · have hbx : ¬ G.Adj x b := fun h => hax (hxb_eq.mpr h)
          have hxw'_a : G.Adj x w' := by tauto
          exact hG.false (pathGraph4_emb_of_four' hzx hxw'_a hbw' hzw' hzb hbx).some
    rcases hxw' with hxw' | hxw'
    · exact haux u v (.inl ⟨rfl, rfl⟩) hw' hxw'
    · exact haux v u (.inr ⟨rfl, rfl⟩) ⟨hw'.2.1, hw'.1, by have := hw'.2.2; tauto⟩ hxw'

/-- **Lemma 4.8 (`claim:M`, 2-step closure)**: In any cograph `G`, `TwoStep G u v` is a module,
hence equals the least module `leastModule G u v`. -/
theorem isModule_twoStep_of_isCograph {G : SimpleGraph V} (hG : IsEmpty (pathGraph 4 ↪g G))
    (u v : V) : IsModule G (TwoStep G u v) := by
  intro x hx y hy z hz
  have hzu_ne : z ≠ u := fun h => hz (.inl h)
  have hzv_ne : z ≠ v := fun h => hz (.inr (.inl h))
  have hzuv : G.Adj z u ↔ G.Adj z v := by
    by_contra hne
    exact hz (.inr (.inr (.inl ⟨hzu_ne, hzv_ne, by tauto⟩)))
  by_cases hzu : G.Adj z u
  · have hzv : G.Adj z v := hzuv.mp hzu
    have hGc := compl_isEmpty_pathGraph4 hG
    have hzc : z ∉ TwoStep Gᶜ u v := by rwa [twoStep_compl]
    have hxc : x ∈ TwoStep Gᶜ u v := by rwa [twoStep_compl]
    have hyc : y ∈ TwoStep Gᶜ u v := by rwa [twoStep_compl]
    have hxna := no_adj_to_twoStep_when_not_adj_uv hGc hzc (by simp [compl_adj, hzu])
      (by simp [compl_adj, hzv]) x hxc
    have hyna := no_adj_to_twoStep_when_not_adj_uv hGc hzc (by simp [compl_adj, hzu])
      (by simp [compl_adj, hzv]) y hyc
    have hzx_ne : z ≠ x := fun h => hz (h ▸ hx)
    have hzy_ne : z ≠ y := fun h => hz (h ▸ hy)
    simp only [compl_adj] at hxna hyna
    exact iff_of_true (by tauto) (by tauto)
  · have hzv : ¬ G.Adj z v := fun h => hzu (hzuv.mpr h)
    have hxna := no_adj_to_twoStep_when_not_adj_uv hG hz hzu hzv x hx
    have hyna := no_adj_to_twoStep_when_not_adj_uv hG hz hzu hzv y hy
    exact iff_of_false hxna hyna

/-- **Lemma 4.8 (`claim:M`, equality)**: In any cograph `G`, `M(u, v) = TwoStep G u v`. -/
theorem leastModule_eq_twoStep {G : SimpleGraph V} (hG : IsEmpty (pathGraph 4 ↪g G)) (u v : V) :
    leastModule G u v = TwoStep G u v :=
  subset_antisymm
    (leastModule_subset (isModule_twoStep_of_isCograph hG u v) (.inl rfl) (.inr (.inl rfl)))
    (twoStep_subset_leastModule G u v)

/-- In a cograph, if `¬ G.Adj u v`, then no vertex in `M(u, v)` is adjacent to both `u` and `v`. -/
theorem not_adj_both_of_mem_leastModule {G : SimpleGraph V} (hG : IsEmpty (pathGraph 4 ↪g G))
    {u v w : V} (huv : ¬ G.Adj u v) (hw : w ∈ leastModule G u v) :
    ¬ (G.Adj w u ∧ G.Adj w v) := by
  rw [leastModule_eq_twoStep hG] at hw
  rintro ⟨hwu, hwv⟩
  rcases hw with rfl | rfl | ⟨_, _, hdiff⟩ | ⟨w', ⟨_, _, hw'diff⟩, hww'⟩
  · exact G.ne_of_adj hwu rfl
  · exact G.ne_of_adj hwv rfl
  · tauto
  · have haux : ∀ a b : V, ¬ G.Adj a b → G.Adj w a → G.Adj w b →
        G.Adj w' a → ¬ G.Adj w' b → (Witnesses G a w' w ∨ Witnesses G b w' w) → False := by
      intro a b hab hwa hwb hw'a hw'b hcase
      have hww'_na : ¬ G.Adj w w' := by
        rcases hcase with ⟨_, _, h⟩ | ⟨_, _, h⟩ <;> tauto
      exact hG.false (pathGraph4_emb_of_four' hw'a hwa.symm hwb (fun h => hww'_na h.symm)
        hw'b hab).some
    by_cases hw'u : G.Adj w' u
    · exact haux u v huv hwu hwv hw'u (hw'diff.mp hw'u) hww'
    · have hw'v : G.Adj w' v := by tauto
      exact haux v u (fun h => huv h.symm) hwv hwu hw'v hw'u hww'.symm

/-- Every element of `strongCand G u v` belongs to `leastStrongModule G u v`. -/
theorem strongCand_subset_leastStrongModule (G : SimpleGraph V) (u v : V) :
    strongCand G u v ⊆ leastStrongModule G u v := by
  intro w hw S ⟨hS, huS, hvS⟩
  rcases hw with hwM | ⟨hwu, hvnot⟩
  · exact leastModule_subset hS.1 huS hvS hwM
  · by_contra hwS
    exact hS.2 (leastModule G u w) (isModule_leastModule G u w)
      ⟨⟨u, huS, mem_leastModule_left G u w⟩,
       fun hsub => hvnot (hsub hvS),
       fun hsub => hwS (hsub (mem_leastModule_right G u w))⟩

/-- Symmetry of `strongCand` in a cograph: `c ∉ strongCand G u v → u ∈ M(v, c)`. -/
private theorem mem_leastModule_of_not_mem_strongCand {G : SimpleGraph V}
    (hG : IsEmpty (pathGraph 4 ↪g G)) {u v c : V} (huv : u ≠ v) (hc : c ∉ strongCand G u v) :
    u ∈ leastModule G v c := by
  have hcM : c ∉ leastModule G u v := fun h => hc (.inl h)
  have hcu : c ≠ u := fun h => hcM (h ▸ mem_leastModule_left G u v)
  have hcv : c ≠ v := fun h => hcM (h ▸ mem_leastModule_right G u v)
  have hvMuc : v ∈ leastModule G u c := by
    by_contra hnot; exact hc (.inr ⟨hcu, hnot⟩)
  by_contra huMvc
  have hAdj_uv_uc : G.Adj u v ↔ G.Adj u c :=
    isModule_leastModule G v c v (mem_leastModule_left G v c) c (mem_leastModule_right G v c)
      u huMvc
  have hAdj_cu_cv : G.Adj c u ↔ G.Adj c v :=
    isModule_leastModule G u v u (mem_leastModule_left G u v) v (mem_leastModule_right G u v)
      c hcM
  have hcore : ∀ {H : SimpleGraph V}, IsEmpty (pathGraph 4 ↪g H) →
      ¬ H.Adj u v → ¬ H.Adj u c → ¬ H.Adj v c →
      v ∈ leastModule H u c → c ∉ leastModule H u v → u ∉ leastModule H v c → False := by
    intro H hH huv_na huc_na hvc_na hvMuc' hcM' huMvc'
    rw [leastModule_eq_twoStep hH] at hvMuc'
    rcases hvMuc' with rfl | rfl | ⟨_, _, hdiff⟩ | ⟨w', hw', hvw'⟩
    · exact huv rfl
    · exact hcv rfl
    · exact absurd (hdiff.mpr hvc_na) (fun h => huv_na h.symm)
    · have hvw'_adj : H.Adj v w' := by
        rcases hvw' with ⟨_, _, h⟩ | ⟨_, _, h⟩
        · exact by_contra fun hna => h.mpr hna |> fun h1 => huv_na h1.symm
        · exact by_contra fun hna => h.mpr hna |> fun h1 => hvc_na h1
      by_cases hw'u : H.Adj w' u
      · have hw'c : ¬ H.Adj w' c := hw'.2.2.mp hw'u
        have h1 : Witnesses H v c w' :=
          ⟨hvw'_adj.ne', hw'.2.1, iff_of_true hvw'_adj.symm hw'c⟩
        have h2 : Witnesses H c w' u :=
          ⟨hcu.symm, hw'u.ne', iff_of_false huc_na (not_not.mpr hw'u.symm)⟩
        exact huMvc' (twoStep_subset_leastModule H v c (.inr (.inr (.inr ⟨w', h1, .inr h2⟩))))
      · have hw'c : H.Adj w' c := by have := hw'.2.2; tauto
        have h1 : Witnesses H u v w' :=
          ⟨hw'.1, hvw'_adj.ne', iff_of_false hw'u (not_not.mpr hvw'_adj.symm)⟩
        have hw'M : w' ∈ leastModule H u v :=
          twoStep_subset_leastModule H u v (.inr (.inr (.inl h1)))
        have := isModule_leastModule H u v u (mem_leastModule_left H u v) w' hw'M c hcM'
        exact absurd (this.mpr hw'c.symm) (fun h => huc_na h.symm)
  by_cases huv_a : G.Adj u v
  · have huc_a : G.Adj u c := hAdj_uv_uc.mp huv_a
    have hvc_a : G.Adj v c := (hAdj_cu_cv.mp huc_a.symm).symm
    exact hcore (compl_isEmpty_pathGraph4 hG) (by simp [compl_adj, huv_a])
      (by simp [compl_adj, huc_a]) (by simp [compl_adj, hvc_a])
      (by rwa [leastModule_compl]) (by rwa [leastModule_compl]) (by rwa [leastModule_compl])
  · have huc_na : ¬ G.Adj u c := fun h => huv_a (hAdj_uv_uc.mpr h)
    have hvc_na : ¬ G.Adj v c := fun h => huc_na ((hAdj_cu_cv.mpr h.symm).symm)
    exact hcore hG huv_a huc_na hvc_na hvMuc hcM huMvc

/-- Core helper: in a cograph with `¬ G.Adj z u` and `z ∉ strongCand G u v`, `z` is non-adjacent
to every vertex of `strongCand G u v`. -/
private theorem no_adj_to_strongCand_when_not_adj_uv {G : SimpleGraph V}
    (hG : IsEmpty (pathGraph 4 ↪g G)) {u v z : V} (huv : u ≠ v) (hz : z ∉ strongCand G u v)
    (hzu : ¬ G.Adj z u) :
    ∀ x ∈ strongCand G u v, ¬ G.Adj z x := by
  have hzM : z ∉ leastModule G u v := fun h => hz (.inl h)
  have hzu_ne : z ≠ u := fun h => hzM (h ▸ mem_leastModule_left G u v)
  have hzv_ne : z ≠ v := fun h => hzM (h ▸ mem_leastModule_right G u v)
  have hzv : ¬ G.Adj z v := fun h =>
    hzu ((isModule_leastModule G u v u (mem_leastModule_left G u v) v
      (mem_leastModule_right G u v) z hzM).mpr h)
  have hvMuz : v ∈ leastModule G u z := by
    by_contra hnot; exact hz (.inr ⟨hzu_ne, hnot⟩)
  intro x hx hzx
  by_cases hxM : x ∈ leastModule G u v
  · exact hzu ((isModule_leastModule G u v u (mem_leastModule_left G u v) x hxM z hzM).mpr hzx)
  · have hxu_ne : x ≠ u := fun h => hxM (h ▸ mem_leastModule_left G u v)
    have hxv_ne : x ≠ v := fun h => hxM (h ▸ mem_leastModule_right G u v)
    have hvnot : v ∉ leastModule G u x := by
      rcases hx with h | ⟨_, h⟩
      · exact absurd h hxM
      · exact h
    have hxuv : G.Adj x u ↔ G.Adj x v :=
      isModule_leastModule G u v u (mem_leastModule_left G u v) v (mem_leastModule_right G u v)
        x hxM
    by_cases huv_a : G.Adj u v
    · by_cases hxu : G.Adj x u
      · have hxv : G.Adj x v := hxuv.mp hxu
        have hz_wit : Witnesses G u x z := ⟨hzu_ne, hzx.ne, iff_of_false hzu (not_not.mpr hzx)⟩
        have hv_wit : Witnesses G u z v := ⟨huv.symm, hzv_ne.symm, iff_of_true huv_a.symm (by
          exact fun h => hzv h.symm)⟩
        exact hvnot (twoStep_subset_leastModule G u x (.inr (.inr (.inr ⟨z, hz_wit, .inl hv_wit⟩))))
      · have hxv : ¬ G.Adj x v := fun h => hxu (hxuv.mpr h)
        have hv_wit : Witnesses G u x v :=
          ⟨huv.symm, hxv_ne.symm, iff_of_true huv_a.symm (fun h => hxv h.symm)⟩
        exact hvnot (twoStep_subset_leastModule G u x (.inr (.inr (.inl hv_wit))))
    · have hxu_na : ¬ G.Adj x u := by
        intro hxu
        have hxv : G.Adj x v := hxuv.mp hxu
        have hv_wit : Witnesses G u x v :=
          ⟨huv.symm, hxv_ne.symm, iff_of_false (fun h => huv_a h.symm) (not_not.mpr hxv.symm)⟩
        exact hvnot (twoStep_subset_leastModule G u x (.inr (.inr (.inl hv_wit))))
      have hxv_na : ¬ G.Adj x v := fun h => hxu_na (hxuv.mpr h)
      rw [leastModule_eq_twoStep hG] at hvMuz
      rcases hvMuz with rfl | rfl | ⟨_, _, hdiff⟩ | ⟨w', hw', hvw'⟩
      · exact huv rfl
      · exact hzv_ne rfl
      · exact absurd (hdiff.mpr (fun h => hzv h.symm)) (fun h => huv_a h.symm)
      · have hvw'_a : G.Adj v w' := by
          rcases hvw' with ⟨_, _, h⟩ | ⟨_, _, h⟩
          · exact by_contra fun hna => huv_a (h.mpr hna).symm
          · exact by_contra fun hna => hzv (h.mpr hna).symm
        by_cases hw'u : G.Adj w' u
        · have hw'z : ¬ G.Adj w' z := hw'.2.2.mp hw'u
          by_cases hw'x : G.Adj w' x
          · exact hG.false (pathGraph4_emb_of_four' hzx hw'x.symm hw'u
              (fun h => hw'z h.symm) hzu hxu_na).some
          · have h1 : Witnesses G u x w' :=
              ⟨hw'.1, fun h => hxu_na (h ▸ hw'u), iff_of_true hw'u hw'x⟩
            have h2 : Witnesses G u w' v :=
              ⟨huv.symm, hvw'_a.ne, iff_of_false (fun h => huv_a h.symm) (not_not.mpr hvw'_a)⟩
            exact hvnot (twoStep_subset_leastModule G u x (.inr (.inr (.inr ⟨w', h1, .inl h2⟩))))
        · have hw'z : G.Adj w' z := by have := hw'.2.2; tauto
          have hw'_wit : Witnesses G u v w' :=
            ⟨hw'.1, hvw'_a.ne', iff_of_false hw'u (not_not.mpr hvw'_a.symm)⟩
          have hw'M : w' ∈ leastModule G u v :=
            twoStep_subset_leastModule G u v (.inr (.inr (.inl hw'_wit)))
          have := isModule_leastModule G u v u (mem_leastModule_left G u v) w' hw'M z hzM
          exact hzu (this.mpr hw'z.symm)

/-- In any cograph, `strongCand G u v` is a module. -/
theorem isModule_strongCand_of_isCograph {G : SimpleGraph V} (hG : IsEmpty (pathGraph 4 ↪g G))
    {u v : V} (huv : u ≠ v) : IsModule G (strongCand G u v) := by
  intro x hx y hy z hz
  by_cases hzu : G.Adj z u
  · have hGc := compl_isEmpty_pathGraph4 hG
    have hzc : z ∉ strongCand Gᶜ u v := by rwa [strongCand_compl]
    have hxc : x ∈ strongCand Gᶜ u v := by rwa [strongCand_compl]
    have hyc : y ∈ strongCand Gᶜ u v := by rwa [strongCand_compl]
    have hxna := no_adj_to_strongCand_when_not_adj_uv hGc huv hzc (by simp [compl_adj, hzu]) x hxc
    have hyna := no_adj_to_strongCand_when_not_adj_uv hGc huv hzc (by simp [compl_adj, hzu]) y hyc
    have hzx_ne : z ≠ x := fun h => hz (h ▸ hx)
    have hzy_ne : z ≠ y := fun h => hz (h ▸ hy)
    simp only [compl_adj] at hxna hyna
    exact iff_of_true (by tauto) (by tauto)
  · have hxna := no_adj_to_strongCand_when_not_adj_uv hG huv hz hzu x hx
    have hyna := no_adj_to_strongCand_when_not_adj_uv hG huv hz hzu y hy
    exact iff_of_false hxna hyna

/-- Helper for `isStrongModule_strongCand_of_isCograph`: if `¬ G.Adj u v`, then no module
containing `u, v` can overlap `strongCand G u v`. -/
private theorem strongCand_no_overlap_both_in {G : SimpleGraph V}
    (hG : IsEmpty (pathGraph 4 ↪g G)) {u v : V} (huv : u ≠ v) (huv_na : ¬ G.Adj u v)
    {N : Set V} (hN : IsModule G N) (huN : u ∈ N) (hvN : v ∈ N)
    {b c : V} (hbS : b ∈ strongCand G u v) (hbN : b ∉ N)
    (hcN : c ∈ N) (hcS : c ∉ strongCand G u v) : False := by
  have hMsub : leastModule G u v ⊆ N := leastModule_subset hN huN hvN
  have hbM : b ∉ leastModule G u v := fun h => hbN (hMsub h)
  have hcM : c ∉ leastModule G u v := fun h => hcS (.inl h)
  have hbu_ne : b ≠ u := fun h => hbN (h ▸ huN)
  have hbv_ne : b ≠ v := fun h => hbN (h ▸ hvN)
  have hcu_ne : c ≠ u := fun h => hcM (h ▸ mem_leastModule_left G u v)
  have hcv_ne : c ≠ v := fun h => hcM (h ▸ mem_leastModule_right G u v)
  have hvnot : v ∉ leastModule G u b := by
    rcases hbS with h | ⟨_, h⟩
    · exact absurd h hbM
    · exact h
  have hvMuc : v ∈ leastModule G u c := by
    by_contra hnot; exact hcS (.inr ⟨hcu_ne, hnot⟩)
  have hbuv : G.Adj b u ↔ G.Adj b v := hN u huN v hvN b hbN
  have hbu_na : ¬ G.Adj b u := by
    intro hbu
    have hbv : G.Adj b v := hbuv.mp hbu
    have hv_wit : Witnesses G u b v :=
      ⟨huv.symm, hbv_ne.symm, iff_of_false (fun h => huv_na h.symm) (not_not.mpr hbv.symm)⟩
    exact hvnot (twoStep_subset_leastModule G u b (.inr (.inr (.inl hv_wit))))
  have hbv_na : ¬ G.Adj b v := fun h => hbu_na (hbuv.mpr h)
  have hbc_na : ¬ G.Adj b c := fun h => hbu_na ((hN u huN c hcN b hbN).mpr h)
  have hcuv : G.Adj c u ↔ G.Adj c v :=
    isModule_leastModule G u v u (mem_leastModule_left G u v) v (mem_leastModule_right G u v) c hcM
  have hcu_na : ¬ G.Adj c u := by
    intro hcu
    have hcv : G.Adj c v := hcuv.mp hcu
    have h1 : Witnesses G u b c :=
      ⟨hcu_ne, fun h => hbN (h ▸ hcN), iff_of_true hcu (fun h => hbc_na h.symm)⟩
    have h2 : Witnesses G u c v :=
      ⟨huv.symm, hcv_ne.symm, iff_of_false (fun h => huv_na h.symm) (not_not.mpr hcv.symm)⟩
    exact hvnot (twoStep_subset_leastModule G u b (.inr (.inr (.inr ⟨c, h1, .inl h2⟩))))
  have hcv_na : ¬ G.Adj c v := fun h => hcu_na (hcuv.mpr h)
  rw [leastModule_eq_twoStep hG] at hvMuc
  rcases hvMuc with rfl | rfl | ⟨_, _, hdiff⟩ | ⟨w', hw', hvw'⟩
  · exact huv rfl
  · exact hcv_ne rfl
  · exact absurd (hdiff.mpr (fun h => hcv_na h.symm)) (fun h => huv_na h.symm)
  · have hvw'_a : G.Adj v w' := by
      rcases hvw' with ⟨_, _, h⟩ | ⟨_, _, h⟩
      · exact by_contra fun hna => huv_na (h.mpr hna).symm
      · exact by_contra fun hna => hcv_na (h.mpr hna).symm
    by_cases hw'N : w' ∈ N
    · have hbw'_na : ¬ G.Adj b w' := fun h => hbu_na ((hN u huN w' hw'N b hbN).mpr h)
      by_cases hw'u : G.Adj w' u
      · have h1 : Witnesses G u b w' :=
          ⟨hw'.1, fun h => hbN (h ▸ hw'N), iff_of_true hw'u (fun h => hbw'_na h.symm)⟩
        have h2 : Witnesses G u w' v :=
          ⟨huv.symm, hvw'_a.ne, iff_of_false (fun h => huv_na h.symm) (not_not.mpr hvw'_a)⟩
        exact hvnot (twoStep_subset_leastModule G u b (.inr (.inr (.inr ⟨w', h1, .inl h2⟩))))
      · have hw'c : G.Adj w' c := by have := hw'.2.2; tauto
        have hw'_wit : Witnesses G u v w' :=
          ⟨hw'.1, hvw'_a.ne', iff_of_false hw'u (not_not.mpr hvw'_a.symm)⟩
        have hw'M : w' ∈ leastModule G u v :=
          twoStep_subset_leastModule G u v (.inr (.inr (.inl hw'_wit)))
        have := isModule_leastModule G u v u (mem_leastModule_left G u v) w' hw'M c hcM
        exact hcu_na (this.mpr hw'c.symm)
    · have := hN u huN c hcN w' hw'N
      exact absurd this (by have := hw'.2.2; tauto)

/-- Helper for `isStrongModule_strongCand_of_isCograph`: if `¬ G.Adj c u`, no module avoiding
`u` and `v` can contain `a ∈ strongCand G u v` and `c ∉ strongCand G u v`. -/
private theorem strongCand_no_overlap_neither_in {G : SimpleGraph V}
    (hG : IsEmpty (pathGraph 4 ↪g G)) {u v : V} (huv : u ≠ v)
    {N : Set V} (hN : IsModule G N) (huN : u ∉ N) (hvN : v ∉ N)
    {a c : V} (haN : a ∈ N) (haS : a ∈ strongCand G u v)
    (hcN : c ∈ N) (hcS : c ∉ strongCand G u v) (hcu : ¬ G.Adj c u) : False := by
  have hcM : c ∉ leastModule G u v := fun h => hcS (.inl h)
  have hcu_ne : c ≠ u := fun h => hcM (h ▸ mem_leastModule_left G u v)
  have hcv_ne : c ≠ v := fun h => hcM (h ▸ mem_leastModule_right G u v)
  have hau_ne : a ≠ u := fun h => huN (h ▸ haN)
  have hav_ne : a ≠ v := fun h => hvN (h ▸ haN)
  have hcv : ¬ G.Adj c v := fun h =>
    hcu ((isModule_leastModule G u v u (mem_leastModule_left G u v) v
      (mem_leastModule_right G u v) c hcM).mpr h)
  have hau : ¬ G.Adj a u := fun h => hcu ((hN a haN c hcN u huN).mp h.symm).symm
  have hav : ¬ G.Adj a v := fun h => hcv ((hN a haN c hcN v hvN).mp h.symm).symm
  have hvMuc : v ∈ leastModule G u c := by
    by_contra hnot; exact hcS (.inr ⟨hcu_ne, hnot⟩)
  have ha_not_M : a ∉ leastModule G u v := by
    intro haM
    rw [leastModule_eq_twoStep hG] at haM
    rcases haM with rfl | rfl | ⟨_, _, hdiff⟩ | ⟨w'', hw'', haw''⟩
    · exact hau_ne rfl
    · exact hav_ne rfl
    · exact absurd (hdiff.mpr hav) hau
    · have haw''_a : G.Adj a w'' := by
        rcases haw'' with ⟨_, _, h⟩ | ⟨_, _, h⟩
        · exact by_contra fun hna => hau (h.mpr hna)
        · exact by_contra fun hna => hav (h.mpr hna)
      have hw''M : w'' ∈ leastModule G u v :=
        twoStep_subset_leastModule G u v (.inr (.inr (.inl hw'')))
      have hcw'' : ¬ G.Adj c w'' := fun h =>
        hcu ((isModule_leastModule G u v u (mem_leastModule_left G u v) w'' hw''M c hcM).mpr h)
      have hw''N : w'' ∈ N := by
        by_contra hnot
        exact hcw'' ((hN a haN c hcN w'' hnot).mp haw''_a.symm).symm
      have huw'' : ¬ G.Adj w'' u := fun h => hcu ((hN w'' hw''N c hcN u huN).mp h.symm).symm
      have hvw'' : ¬ G.Adj w'' v := fun h => hcv ((hN w'' hw''N c hcN v hvN).mp h.symm).symm
      exact absurd (hw''.2.2.mpr hvw'') huw''
  have hvnot : v ∉ leastModule G u a := by
    rcases haS with h | ⟨_, h⟩
    · exact absurd h ha_not_M
    · exact h
  by_cases huv_a : G.Adj u v
  · have hv_wit : Witnesses G u a v :=
      ⟨huv.symm, hav_ne.symm, iff_of_true huv_a.symm (fun h => hav h.symm)⟩
    exact hvnot (twoStep_subset_leastModule G u a (.inr (.inr (.inl hv_wit))))
  · rw [leastModule_eq_twoStep hG] at hvMuc
    rcases hvMuc with rfl | rfl | ⟨_, _, hdiff⟩ | ⟨w', hw', hvw'⟩
    · exact huv rfl
    · exact hcv_ne rfl
    · exact absurd (hdiff.mpr (fun h => hcv h.symm)) (fun h => huv_a h.symm)
    · have hvw'_a : G.Adj v w' := by
        rcases hvw' with ⟨_, _, h⟩ | ⟨_, _, h⟩
        · exact by_contra fun hna => huv_a (h.mpr hna).symm
        · exact by_contra fun hna => hcv (h.mpr hna).symm
      by_cases hw'N : w' ∈ N
      · exact hcv ((hN w' hw'N c hcN v hvN).mp hvw'_a).symm
      · have hw'ac : G.Adj w' a ↔ G.Adj w' c := hN a haN c hcN w' hw'N
        by_cases hw'u : G.Adj w' u
        · have hw'c : ¬ G.Adj w' c := hw'.2.2.mp hw'u
          have hw'a : ¬ G.Adj w' a := fun h => hw'c (hw'ac.mp h)
          have h1 : Witnesses G u a w' :=
            ⟨hw'.1, fun h => hw'N (h ▸ haN), iff_of_true hw'u hw'a⟩
          have h2 : Witnesses G u w' v :=
            ⟨huv.symm, hvw'_a.ne, iff_of_false (fun h => huv_a h.symm) (not_not.mpr hvw'_a)⟩
          exact hvnot (twoStep_subset_leastModule G u a (.inr (.inr (.inr ⟨w', h1, .inl h2⟩))))
        · have hw'c : G.Adj w' c := by have := hw'.2.2; tauto
          have hw'_wit : Witnesses G u v w' :=
            ⟨hw'.1, hvw'_a.ne', iff_of_false hw'u (not_not.mpr hvw'_a.symm)⟩
          have hw'M : w' ∈ leastModule G u v :=
            twoStep_subset_leastModule G u v (.inr (.inr (.inl hw'_wit)))
          have := isModule_leastModule G u v u (mem_leastModule_left G u v) w' hw'M c hcM
          exact hcu (this.mpr hw'c.symm)

/-- **Lemma 4.9 (`claim:S`, strong module property)**: In any cograph `G` and distinct `u, v`,
`strongCand G u v` is a strong module, hence equals `leastStrongModule G u v`. -/
theorem isStrongModule_strongCand_of_isCograph {G : SimpleGraph V}
    (hG : IsEmpty (pathGraph 4 ↪g G)) {u v : V} (huv : u ≠ v) :
    IsStrongModule G (strongCand G u v) := by
  refine ⟨isModule_strongCand_of_isCograph hG huv, fun N hN ⟨⟨a, haS, haN⟩, hnot1, hnot2⟩ => ?_⟩
  obtain ⟨b, hbS, hbN⟩ := not_subset.mp hnot1
  obtain ⟨c, hcN, hcS⟩ := not_subset.mp hnot2
  have hcu_ne : c ≠ u := fun h => hcS (.inl (h ▸ mem_leastModule_left G u v))
  have hvMuc : v ∈ leastModule G u c := by
    by_contra hnot; exact hcS (.inr ⟨hcu_ne, hnot⟩)
  have huMvc : u ∈ leastModule G v c := mem_leastModule_of_not_mem_strongCand hG huv hcS
  by_cases huN : u ∈ N
  · by_cases hvN : v ∈ N
    · by_cases huv_a : G.Adj u v
      · exact strongCand_no_overlap_both_in (compl_isEmpty_pathGraph4 hG) huv
          (by simp [compl_adj, huv_a]) (isModule_compl_iff.mpr hN) huN hvN
          (by rwa [strongCand_compl]) hbN hcN (by rwa [strongCand_compl])
      · exact strongCand_no_overlap_both_in hG huv huv_a hN huN hvN hbS hbN hcN hcS
    · exact hvN (leastModule_subset hN huN hcN hvMuc)
  · by_cases hvN : v ∈ N
    · exact huN (leastModule_subset hN hvN hcN huMvc)
    · by_cases hcu : G.Adj c u
      · exact strongCand_no_overlap_neither_in (compl_isEmpty_pathGraph4 hG) huv
          (isModule_compl_iff.mpr hN) huN hvN haN (by rwa [strongCand_compl])
          hcN (by rwa [strongCand_compl]) (by simp [compl_adj, hcu])
      · exact strongCand_no_overlap_neither_in hG huv hN huN hvN haN haS hcN hcS hcu

/-- **Lemma 4.9 (`claim:S`, equality)**: In any cograph `G` and distinct `u, v`,
`S(u, v) = {w | w ∈ M(u, v) ∨ (w ≠ u ∧ v ∉ M(u, w))}`. -/
theorem leastStrongModule_eq_strongCand {G : SimpleGraph V}
    (hG : IsEmpty (pathGraph 4 ↪g G)) {u v : V} (huv : u ≠ v) :
    leastStrongModule G u v = strongCand G u v :=
  subset_antisymm
    (sInter_subset_of_mem ⟨isStrongModule_strongCand_of_isCograph hG huv,
      .inl (mem_leastModule_left G u v), .inl (mem_leastModule_right G u v)⟩)
    (strongCand_subset_leastStrongModule G u v)

/-! ### 3. Finitary First-Order Formulas for Lemmas 4.8 and 4.9 -/

/-- Quantifier-free formula `witnessesQF(x, y, z)` expressing `Witnesses G x y z` in terms of
3 free variables `0, 1, 2`. -/
@[expose] def witnessesFormula {α : Type*} {n : ℕ} (u v w : Language.graph.Term (α ⊕ Fin n)) :
    Language.graph.BoundedFormula α n :=
  ((w =' u).not ⊓ (w =' v).not) ⊓
    ((Relations.boundedFormula₂ Language.adj w u ⊓
        (Relations.boundedFormula₂ Language.adj w v).not) ⊔
     ((Relations.boundedFormula₂ Language.adj w u).not ⊓
        Relations.boundedFormula₂ Language.adj w v))

private theorem witnessesFormula_isQF {α : Type*} {n : ℕ}
    (u v w : Language.graph.Term (α ⊕ Fin n)) : (witnessesFormula u v w).IsQF := by
  unfold witnessesFormula Relations.boundedFormula₂ Relations.boundedFormula
  refine BoundedFormula.IsQF.inf (BoundedFormula.IsQF.inf ?_ ?_) (BoundedFormula.IsQF.sup ?_ ?_)
  · exact (BoundedFormula.IsAtomic.equal _ _).isQF.not
  · exact (BoundedFormula.IsAtomic.equal _ _).isQF.not
  · exact BoundedFormula.IsQF.inf (BoundedFormula.IsAtomic.rel _ _).isQF
      (BoundedFormula.IsAtomic.rel _ _).isQF.not
  · exact BoundedFormula.IsQF.inf (BoundedFormula.IsAtomic.rel _ _).isQF.not
      (BoundedFormula.IsAtomic.rel _ _).isQF

private theorem witnessesFormula_realize {G : SimpleGraph V} {α : Type*} {n : ℕ}
    (u v w : Language.graph.Term (α ⊕ Fin n)) (val : α → V) (xs : Fin n → V) :
    @BoundedFormula.Realize Language.graph V G.structure α n (witnessesFormula u v w) val xs ↔
      Witnesses G
        (@Term.realize Language.graph V G.structure _ (Sum.elim val xs) u)
        (@Term.realize Language.graph V G.structure _ (Sum.elim val xs) v)
        (@Term.realize Language.graph V G.structure _ (Sum.elim val xs) w) := by
  let _ : Language.graph.Structure V := G.structure
  simp only [witnessesFormula, Relations.boundedFormula₂, Relations.boundedFormula,
    BoundedFormula.realize_inf, BoundedFormula.realize_sup, BoundedFormula.realize_not,
    BoundedFormula.realize_bdEqual, Witnesses]
  change (_ ∧ _) ∧ ((G.Adj _ _ ∧ ¬ G.Adj _ _) ∨ (¬ G.Adj _ _ ∧ G.Adj _ _)) ↔ _
  tauto

/-- **Lemma 4.8 (`claim:M`, definability)**: The finitary `∃₁` formula `leastModuleFormula`
with free variables `(u, v, w)` (indices `0, 1, 2`) defining `w ∈ M(u, v)` in every cograph. -/
@[expose] def leastModuleFormula : Language.graph.Formula (Fin 3) :=
  let u : Language.graph.Term (Fin 3 ⊕ Fin 1) := Term.var (.inl 0)
  let v : Language.graph.Term (Fin 3 ⊕ Fin 1) := Term.var (.inl 1)
  let w : Language.graph.Term (Fin 3 ⊕ Fin 1) := Term.var (.inl 2)
  let w' : Language.graph.Term (Fin 3 ⊕ Fin 1) := Term.var (.inr 0)
  (((w =' u) ⊔ (w =' v)) ⊔ witnessesFormula u v w ⊔
    (witnessesFormula u v w' ⊓ (witnessesFormula u w' w ⊔ witnessesFormula v w' w))).ex

theorem leastModuleFormula_isExistential : leastModuleFormula.IsExistential := by
  unfold leastModuleFormula
  refine BoundedFormula.IsExistential.ex (BoundedFormula.IsQF.isExistential ?_)
  refine BoundedFormula.IsQF.sup (BoundedFormula.IsQF.sup (BoundedFormula.IsQF.sup ?_ ?_) ?_) ?_
  · exact (BoundedFormula.IsAtomic.equal _ _).isQF
  · exact (BoundedFormula.IsAtomic.equal _ _).isQF
  · exact witnessesFormula_isQF _ _ _
  · exact BoundedFormula.IsQF.inf (witnessesFormula_isQF _ _ _)
      (BoundedFormula.IsQF.sup (witnessesFormula_isQF _ _ _) (witnessesFormula_isQF _ _ _))

theorem leastModuleFormula_realize_iff {G : SimpleGraph V} (hG : IsEmpty (pathGraph 4 ↪g G))
    (u v w : V) :
    @Formula.Realize Language.graph V G.structure (Fin 3) leastModuleFormula ![u, v, w] ↔
      w ∈ leastModule G u v := by
  let _ : Language.graph.Structure V := G.structure
  rw [leastModule_eq_twoStep hG]
  unfold Formula.Realize leastModuleFormula
  simp only [BoundedFormula.realize_ex, BoundedFormula.realize_sup, BoundedFormula.realize_inf,
    BoundedFormula.realize_bdEqual, witnessesFormula_realize, Term.realize_var, Sum.elim_inl,
    Sum.elim_inr, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  simp only [TwoStep, mem_ofPred_eq]
  constructor
  · rintro ⟨w', ((rfl | rfl) | h) | ⟨hw', hww'⟩⟩
    · exact .inl rfl
    · exact .inr (.inl rfl)
    · exact .inr (.inr (.inl h))
    · exact .inr (.inr (.inr ⟨w', hw', hww'⟩))
  · rintro (rfl | rfl | h | ⟨w', hw', hww'⟩)
    · exact ⟨w, .inl (.inl (.inl rfl))⟩
    · exact ⟨w, .inl (.inl (.inr rfl))⟩
    · exact ⟨u, .inl (.inr h)⟩
    · exact ⟨w', .inr ⟨hw', hww'⟩⟩

/-- **Lemma 4.9 (`claim:S`, definability)**: The finitary formula `leastStrongModuleFormula`
(a disjunction of an `∃₁` formula and a `∀₁` formula) with free variables `(u, v, w)` defining
`w ∈ S(u, v)` in every cograph for distinct `u, v`. -/
@[expose] def leastStrongModuleFormula : Language.graph.Formula (Fin 3) :=
  leastModuleFormula ⊔
    ((Term.var (.inl 2) =' Term.var (.inl 0)).not ⊓
      (leastModuleFormula.relabel ![0, 2, 1]).not)

theorem leastStrongModuleFormula_realize_iff {G : SimpleGraph V} (hG : IsEmpty (pathGraph 4 ↪g G))
    {u v : V} (huv : u ≠ v) (w : V) :
    @Formula.Realize Language.graph V G.structure (Fin 3) leastStrongModuleFormula ![u, v, w] ↔
      w ∈ leastStrongModule G u v := by
  let _ : Language.graph.Structure V := G.structure
  rw [leastStrongModule_eq_strongCand hG huv]
  have hrel :
      @Formula.Realize Language.graph V G.structure (Fin 3)
        (leastModuleFormula.relabel ![0, 2, 1]) ![u, v, w] ↔
        v ∈ leastModule G u w := by
    rw [Formula.realize_relabel]
    have hvec : (![u, v, w] ∘ (![0, 2, 1] : Fin 3 → Fin 3)) = ![u, w, v] := by
      ext i; fin_cases i <;> rfl
    rw [hvec]
    exact leastModuleFormula_realize_iff hG u w v
  unfold Formula.Realize leastStrongModuleFormula
  simp only [BoundedFormula.realize_sup, BoundedFormula.realize_inf, BoundedFormula.realize_not,
    BoundedFormula.realize_bdEqual, Term.realize_var, Sum.elim_inl,
    Matrix.cons_val_zero, Matrix.cons_val]
  change (Formula.Realize leastModuleFormula ![u, v, w]) ∨
      (w ≠ u ∧ ¬ Formula.Realize (leastModuleFormula.relabel ![0, 2, 1]) ![u, v, w]) ↔ _
  rw [leastModuleFormula_realize_iff hG u v w, hrel]
  rfl

end Modules

end Papers.arxiv_2512_09832
