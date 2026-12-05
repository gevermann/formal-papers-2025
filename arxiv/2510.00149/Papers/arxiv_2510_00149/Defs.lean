module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kumud Singh Porte, RB Sandeep, Kamal
   Santra, "Improved upper bounds on color reversal by local inversions", arXiv:2510.00149
   (v1), https://arxiv.org/abs/2510.00149v1. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by
   the original authors is implied. See README.md.
-/

public import Mathlib.Algebra.Ring.Int.Units
public import Mathlib.Combinatorics.SimpleGraph.Basic
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Combinatorics.SimpleGraph.Maps
public import Mathlib.Data.ENat.Lattice
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Set.SymmDiff

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Tauto

/-!
# Bicolored Graphs, Local Inversions, and Sabidussi Preliminaries

This module formalizes under standard Lean axioms the foundational objects, operations,
locality properties, Sabidussi preliminary propositions, and concrete benchmark examples for
color reversal in bicolored graphs under local inversions (`arXiv:2510.00149v1`, Sections 1–2):

* **Bicolorations and bicolored graphs**: vertex colorings `Bicoloration V := V → ℤˣ` (`{1, -1}`)
  and pairs `BicoloredGraph V` consisting of a `SimpleGraph V` and a `Bicoloration V`.
* **Local complementation**: single-vertex local complementation `localComplement G a` toggling
  adjacency within `N_G(a)`, and iterated local complementation `localComplementSeq G w`.
* **Local inversion and selective color flipping**: single-step neighbor color inversion
  `bicolorationStep`, `BicoloredGraph.localInversion`, `BicoloredGraph.localInversionSeq`, subset
  color-flipping `colorFlipMap`, `BicoloredGraph.colorFlip`, `BicoloredGraph.colorFlipVertex`,
  commutation with local inversions, and independence from the initial bicoloration.
* **Color reversal number**: `colorReversalNumber G : ℕ∞`, uniform-word characterizations of
  finite upper bounds `colorReversalNumber G ≤ k`, and `colorReversalNumber G = ⊤` for graphs with
  an isolated vertex.
* **Edge-closed subset locality**: invariance of edge-closed subsets along internal local
  inversions, commutation with `SimpleGraph.induce`, preservation of outside adjacencies and
  colors, and lifting of induced-subgraph local inversion sequences to the ambient graph.
* **Sabidussi preliminaries**: involutivity `(B.localInversion a).localInversion a = B`, word
  cancellation and reversal laws, 6-move edge color reversal, 7-move triangle vertex color
  reversal, and exact sequences and `colorReversalNumber` bounds on `2` and `3` vertices.
* **TikZ benchmark examples**: formal verification of the 5-vertex local complementation example
  and the 3-vertex 4-step local complementation and local inversion examples from Section 2.

## Main declarations

* `Papers.arxiv_2510_00149.Bicoloration`, `Papers.arxiv_2510_00149.BicoloredGraph`
* `Papers.arxiv_2510_00149.localComplement`, `Papers.arxiv_2510_00149.localComplementSeq`
* `Papers.arxiv_2510_00149.bicolorationStep`,
  `Papers.arxiv_2510_00149.BicoloredGraph.localInversion`,
  `Papers.arxiv_2510_00149.BicoloredGraph.localInversionSeq`
* `Papers.arxiv_2510_00149.colorFlipMap`, `Papers.arxiv_2510_00149.BicoloredGraph.colorFlip`,
  `Papers.arxiv_2510_00149.BicoloredGraph.colorFlipVertex`,
  `Papers.arxiv_2510_00149.localInversionSeq_eq_colorFlip_iff`
* `Papers.arxiv_2510_00149.colorReversalNumber`,
  `Papers.arxiv_2510_00149.colorReversalNumber_le_iff_exists_uniform`,
  `Papers.arxiv_2510_00149.colorReversalNumber_eq_top_of_isolated`
* `Papers.arxiv_2510_00149.localInversionSeq_map_val_eq_of_induce`
* `Papers.arxiv_2510_00149.localInversion_localInversion`,
  `Papers.arxiv_2510_00149.localInversionSeq_edge_reversal`,
  `Papers.arxiv_2510_00149.localInversionSeq_triangle_reversal`,
  `Papers.arxiv_2510_00149.colorReversalNumber_le_two_of_card_eq_two`,
  `Papers.arxiv_2510_00149.colorReversalNumber_le_nine_of_card_eq_three`

## Source correspondence

* `arXiv:2510.00149v1`, Section 1 (line 156) and Section 2 (`\label{Section_2}`, lines 185–318).
* `\label{fig:example4}`: `figExample4_localComplement`.
* `\label{fig:example5}`: `figExample5_steps`, `figExample5_localComplementSeq`.
* `\label{fig:example8}`: `figExample8_steps`, `figExample8_localInversionSeq`.
* `\label{pro:1}`: `localInversion_localInversion`, `localInversionSeq_pair`,
  `localInversionSeq_cancel_dup`, `localInversionSeq_append_reverse`,
  `localInversionSeq_reverse_eq_colorFlip`.
* `\label{edge_reversal_lemma}`: `localInversionSeq_edge_reversal`.
* `\label{triangle_reversal_lemma}`: `localInversionSeq_triangle_reversal`.
* `\label{k2k3p3}`: `localInversionSeq_completeGraph_two`,
  `colorReversalNumber_le_two_of_card_eq_two`, `localInversionSeq_triangle_three`,
  `localInversionSeq_path_three`, `colorReversalNumber_le_nine_of_card_eq_three`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2510_00149

/-! ### 1. Bicolorations and Bicolored Graphs -/

/-- A bicoloration of a vertex type `V`, assigning to each vertex a binary sign in
`ℤˣ = {1, -1}`. -/
abbrev Bicoloration (V : Type*) := V → ℤˣ

/-- A bicolored graph on vertex type `V`, consisting of a simple undirected graph `graph` and a
vertex bicoloration `coloring : V → ℤˣ`. -/
@[ext]
structure BicoloredGraph (V : Type*) where
  /-- The underlying simple graph. -/
  graph : SimpleGraph V
  /-- The `{1, -1}`-valued bicoloration of the vertices. -/
  coloring : Bicoloration V

/-! ### 2. Local Complementation -/

section LocalComplement

variable {V : Type*}

/-- The local complement `G_a` of a simple graph `G` at vertex `a`, obtained by toggling adjacency
between distinct neighbors of `a` while leaving all other pairs unchanged. -/
def localComplement (G : SimpleGraph V) (a : V) : SimpleGraph V where
  Adj x y := x ≠ y ∧ (G.Adj x y ↔ ¬ (G.Adj a x ∧ G.Adj a y))
  symm := ⟨fun x y h ↦ ⟨h.1.symm, by rw [G.adj_comm y x, and_comm]; exact h.2⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

/-- Unfolding characterization of `localComplement`. -/
theorem localComplement_def (G : SimpleGraph V) (a : V) :
    localComplement G a =
      { Adj := fun x y ↦ x ≠ y ∧ (G.Adj x y ↔ ¬ (G.Adj a x ∧ G.Adj a y))
        symm := (localComplement G a).symm
        loopless := (localComplement G a).loopless } := rfl

@[simp, grind =] theorem localComplement_adj (G : SimpleGraph V) (a x y : V) :
    (localComplement G a).Adj x y ↔ x ≠ y ∧ (G.Adj x y ↔ ¬ (G.Adj a x ∧ G.Adj a y)) := Iff.rfl

/-- Two-branch neighborhood case characterization of adjacency in `localComplement G a`: distinct
vertices `x, y` are adjacent in `G_a` iff either they are adjacent in `G` and not both in
`N_G(a)`, or they are non-adjacent in `G` and both belong to `N_G(a)`. -/
theorem localComplement_adj_iff_cases (G : SimpleGraph V) (a x y : V) :
    (localComplement G a).Adj x y ↔
      x ≠ y ∧
        ((G.Adj x y ∧ (x ∉ G.neighborSet a ∨ y ∉ G.neighborSet a)) ∨
          (¬ G.Adj x y ∧ x ∈ G.neighborSet a ∧ y ∈ G.neighborSet a)) := by
  simp only [localComplement_adj, SimpleGraph.mem_neighborSet]; tauto

@[simp high] theorem localComplement_adj_self_left (G : SimpleGraph V) (a y : V) :
    (localComplement G a).Adj a y ↔ G.Adj a y := by
  rw [localComplement_adj]
  exact ⟨fun ⟨_, hiff⟩ ↦ hiff.mpr fun h ↦ G.loopless.irrefl a h.1,
    fun hay ↦ ⟨hay.ne, ⟨fun _ h ↦ G.loopless.irrefl a h.1, fun _ ↦ hay⟩⟩⟩

@[simp high] theorem localComplement_adj_self_right (G : SimpleGraph V) (a x : V) :
    (localComplement G a).Adj x a ↔ G.Adj x a := by
  rw [SimpleGraph.adj_comm, localComplement_adj_self_left, SimpleGraph.adj_comm]

@[simp] theorem localComplement_neighborSet_self (G : SimpleGraph V) (a : V) :
    (localComplement G a).neighborSet a = G.neighborSet a := by
  ext x; simp [SimpleGraph.mem_neighborSet]

@[simp] theorem localComplement_localComplement (G : SimpleGraph V) (a : V) :
    localComplement (localComplement G a) a = G := by
  ext x y
  by_cases hxy : x = y
  · subst hxy; simp
  · rw [localComplement_adj, localComplement_adj_self_left, localComplement_adj_self_left,
      localComplement_adj]
    tauto

/-- Iterated local complementation `G_w` of a simple graph `G` along a finite sequence `w` of
vertices, applied from left to right. -/
def localComplementSeq (G : SimpleGraph V) (w : List V) : SimpleGraph V :=
  w.foldl localComplement G

/-- Unfolding equation for `localComplementSeq`. -/
theorem localComplementSeq_def (G : SimpleGraph V) (w : List V) :
    localComplementSeq G w = w.foldl localComplement G := rfl

@[simp] theorem localComplementSeq_nil (G : SimpleGraph V) : localComplementSeq G [] = G := rfl

@[simp] theorem localComplementSeq_cons (G : SimpleGraph V) (a : V) (w : List V) :
    localComplementSeq G (a :: w) = localComplementSeq (localComplement G a) w := rfl

@[simp] theorem localComplementSeq_append (G : SimpleGraph V) (w₁ w₂ : List V) :
    localComplementSeq G (w₁ ++ w₂) = localComplementSeq (localComplementSeq G w₁) w₂ :=
  List.foldl_append

/-- Inductive right-step characterization `G_{wa} = (G_w)_a` of `localComplementSeq`. -/
theorem localComplementSeq_concat (G : SimpleGraph V) (w : List V) (a : V) :
    localComplementSeq G (w ++ [a]) = localComplement (localComplementSeq G w) a := by simp

end LocalComplement

/-! ### 3. Local Inversion and Color Flipping -/

section LocalInversionAndColorFlip

variable {V : Type*}

/-- The bicoloration `β_a` obtained from `β` with respect to vertex `a` in `G` by negating the
colors of all neighbors of `a` and leaving all other colors unchanged. -/
noncomputable def bicolorationStep (G : SimpleGraph V) (β : Bicoloration V) (a : V) :
    Bicoloration V :=
  fun x ↦ by classical exact if G.Adj a x then -β x else β x

/-- Pointwise unfolding equation for `bicolorationStep`. -/
theorem bicolorationStep_def (G : SimpleGraph V) (β : Bicoloration V) (a x : V) :
    bicolorationStep G β a x = (by classical exact if G.Adj a x then -β x else β x) := rfl

theorem bicolorationStep_of_adj {G : SimpleGraph V} (β : Bicoloration V) {a x : V}
    (h : G.Adj a x) : bicolorationStep G β a x = -β x := by
  rw [bicolorationStep_def]; split_ifs; rfl

theorem bicolorationStep_of_not_adj {G : SimpleGraph V} (β : Bicoloration V) {a x : V}
    (h : ¬ G.Adj a x) : bicolorationStep G β a x = β x := by
  rw [bicolorationStep_def]; split_ifs; rfl

@[simp] theorem bicolorationStep_self (G : SimpleGraph V) (β : Bicoloration V) (a : V) :
    bicolorationStep G β a a = β a :=
  bicolorationStep_of_not_adj β (G.loopless.irrefl a)

/-- The local inversion `B_a = (G_a, β_a)` of a bicolored graph `B = (G, β)` at vertex `a`. -/
noncomputable def BicoloredGraph.localInversion (B : BicoloredGraph V) (a : V) :
    BicoloredGraph V :=
  ⟨localComplement B.graph a, bicolorationStep B.graph B.coloring a⟩

/-- Unfolding equation for `BicoloredGraph.localInversion`. -/
theorem localInversion_def (B : BicoloredGraph V) (a : V) :
    B.localInversion a = ⟨localComplement B.graph a, bicolorationStep B.graph B.coloring a⟩ := rfl

@[simp] theorem localInversion_graph (B : BicoloredGraph V) (a : V) :
    (B.localInversion a).graph = localComplement B.graph a := rfl

@[simp] theorem localInversion_coloring (B : BicoloredGraph V) (a : V) :
    (B.localInversion a).coloring = bicolorationStep B.graph B.coloring a := rfl

/-- Iterated local inversion `B_w` of a bicolored graph `B` along a finite sequence `w` of
vertices, applied from left to right. -/
noncomputable def BicoloredGraph.localInversionSeq (B : BicoloredGraph V) (w : List V) :
    BicoloredGraph V :=
  w.foldl BicoloredGraph.localInversion B

/-- Unfolding equation for `BicoloredGraph.localInversionSeq`. -/
theorem localInversionSeq_def (B : BicoloredGraph V) (w : List V) :
    B.localInversionSeq w = w.foldl BicoloredGraph.localInversion B := rfl

@[simp] theorem localInversionSeq_nil (B : BicoloredGraph V) : B.localInversionSeq [] = B := rfl

@[simp] theorem localInversionSeq_cons (B : BicoloredGraph V) (a : V) (w : List V) :
    B.localInversionSeq (a :: w) = (B.localInversion a).localInversionSeq w := rfl

@[simp] theorem localInversionSeq_append (B : BicoloredGraph V) (w₁ w₂ : List V) :
    B.localInversionSeq (w₁ ++ w₂) = (B.localInversionSeq w₁).localInversionSeq w₂ :=
  List.foldl_append

/-- Inductive right-step characterization `B_{wa} = (B_w)_a` of `BicoloredGraph.localInversionSeq`.
-/
theorem localInversionSeq_concat (B : BicoloredGraph V) (w : List V) (a : V) :
    B.localInversionSeq (w ++ [a]) = (B.localInversionSeq w).localInversion a := by simp

@[simp] theorem localInversionSeq_graph (B : BicoloredGraph V) (w : List V) :
    (B.localInversionSeq w).graph = localComplementSeq B.graph w := by
  induction w generalizing B with
  | nil => rfl
  | cons a w ih => simpa using ih (B.localInversion a)

/-- The selective color-flip operator `h_A(β)` negating the colors of vertices in `A` and leaving
all colors outside `A` unchanged. -/
noncomputable def colorFlipMap (A : Set V) (β : Bicoloration V) : Bicoloration V :=
  fun v ↦ by classical exact if v ∈ A then -β v else β v

/-- Pointwise unfolding equation for `colorFlipMap`. -/
theorem colorFlipMap_def (A : Set V) (β : Bicoloration V) (v : V) :
    colorFlipMap A β v = (by classical exact if v ∈ A then -β v else β v) := rfl

theorem colorFlipMap_of_mem {A : Set V} (β : Bicoloration V) {v : V} (hv : v ∈ A) :
    colorFlipMap A β v = -β v := by
  rw [colorFlipMap_def]; split_ifs; rfl

theorem colorFlipMap_of_not_mem {A : Set V} (β : Bicoloration V) {v : V} (hv : v ∉ A) :
    colorFlipMap A β v = β v := by
  rw [colorFlipMap_def]; split_ifs; rfl

@[simp] theorem colorFlipMap_empty (β : Bicoloration V) : colorFlipMap ∅ β = β :=
  funext fun v ↦ colorFlipMap_of_not_mem β (Set.notMem_empty v)

@[simp] theorem colorFlipMap_univ (β : Bicoloration V) : colorFlipMap Set.univ β = -β :=
  funext fun v ↦ colorFlipMap_of_mem β (Set.mem_univ v)

@[simp] theorem colorFlipMap_colorFlipMap (A₁ A₂ : Set V) (β : Bicoloration V) :
    colorFlipMap A₂ (colorFlipMap A₁ β) = colorFlipMap (symmDiff A₁ A₂) β := by
  classical
  refine funext fun v ↦ ?_
  simp only [colorFlipMap_def, Set.mem_symmDiff]
  by_cases h₁ : v ∈ A₁ <;> by_cases h₂ : v ∈ A₂ <;> simp [h₁, h₂, neg_neg]

/-- The bicolored graph `B^A = (G, h_A(β))` obtained by flipping the colors of all vertices in `A`
while preserving the underlying graph `B.graph`. -/
noncomputable def BicoloredGraph.colorFlip (B : BicoloredGraph V) (A : Set V) : BicoloredGraph V :=
  ⟨B.graph, colorFlipMap A B.coloring⟩

/-- The bicolored graph `B^a = B^{{a}}` obtained by flipping the color of a single vertex `a` while
preserving `B.graph`. -/
noncomputable def BicoloredGraph.colorFlipVertex (B : BicoloredGraph V) (a : V) :
    BicoloredGraph V :=
  B.colorFlip {a}

/-- Unfolding equation for `BicoloredGraph.colorFlip`. -/
theorem colorFlip_def (B : BicoloredGraph V) (A : Set V) :
    B.colorFlip A = ⟨B.graph, colorFlipMap A B.coloring⟩ := rfl

/-- Unfolding equation for `BicoloredGraph.colorFlipVertex`. -/
theorem colorFlipVertex_def (B : BicoloredGraph V) (a : V) :
    B.colorFlipVertex a = B.colorFlip {a} := rfl

@[simp] theorem colorFlip_graph (B : BicoloredGraph V) (A : Set V) :
    (B.colorFlip A).graph = B.graph := rfl

@[simp] theorem colorFlip_coloring (B : BicoloredGraph V) (A : Set V) :
    (B.colorFlip A).coloring = colorFlipMap A B.coloring := rfl

@[simp] theorem colorFlip_empty (B : BicoloredGraph V) : B.colorFlip ∅ = B :=
  BicoloredGraph.ext rfl (by simp)

/-- Global color reversal `B^V` negates the entire bicoloration while keeping `B.graph`. -/
theorem colorFlip_univ (B : BicoloredGraph V) : B.colorFlip Set.univ = ⟨B.graph, -B.coloring⟩ :=
  BicoloredGraph.ext rfl (by simp)

@[simp] theorem colorFlip_colorFlip (B : BicoloredGraph V) (A₁ A₂ : Set V) :
    (B.colorFlip A₁).colorFlip A₂ = B.colorFlip (symmDiff A₁ A₂) :=
  BicoloredGraph.ext rfl (by simp)

theorem colorFlip_colorFlip_self (B : BicoloredGraph V) (A : Set V) :
    (B.colorFlip A).colorFlip A = B := by simp

theorem colorFlip_colorFlip_of_disjoint (B : BicoloredGraph V) {A₁ A₂ : Set V}
    (hd : Disjoint A₁ A₂) :
    (B.colorFlip A₁).colorFlip A₂ = B.colorFlip (A₁ ∪ A₂) := by
  rw [colorFlip_colorFlip, hd.symmDiff_eq_sup]

@[simp] theorem localInversion_colorFlip (B : BicoloredGraph V) (A : Set V) (a : V) :
    (B.colorFlip A).localInversion a = (B.localInversion a).colorFlip A := by
  classical
  refine BicoloredGraph.ext rfl (funext fun x ↦ ?_)
  simp only [localInversion_coloring, colorFlip_coloring, bicolorationStep_def, colorFlipMap_def,
    colorFlip_graph]
  split_ifs <;> rfl

@[simp] theorem localInversionSeq_colorFlip (B : BicoloredGraph V) (A : Set V) (w : List V) :
    (B.colorFlip A).localInversionSeq w = (B.localInversionSeq w).colorFlip A := by
  induction w generalizing B with
  | nil => rfl
  | cons a w ih => rw [localInversionSeq_cons, localInversion_colorFlip, ih, localInversionSeq_cons]

private lemma units_int_eq_or_eq_neg (u v : ℤˣ) : u = v ∨ u = -v := by
  rcases Int.units_eq_one_or u with rfl | rfl <;> rcases Int.units_eq_one_or v with rfl | rfl <;>
    simp

private lemma units_int_one_ne_neg_one : (1 : ℤˣ) ≠ -1 := by decide

private lemma colorFlip_diffSet_eq (G : SimpleGraph V) (β β' : Bicoloration V) :
    (BicoloredGraph.mk G β).colorFlip {v : V | β' v ≠ β v} = BicoloredGraph.mk G β' := by
  refine BicoloredGraph.ext rfl (funext fun x ↦ ?_)
  by_cases h : β' x = β x
  · rw [colorFlip_coloring, colorFlipMap_of_not_mem _ (by simp [h])]; exact h.symm
  · rw [colorFlip_coloring, colorFlipMap_of_mem _ h]
    exact (units_int_eq_or_eq_neg (β' x) (β x)).resolve_left h |>.symm

/-- Whether a vertex word `w` selectively flips a vertex subset `S` while restoring the underlying
graph `G` is independent of the initial bicoloration on `G`. -/
theorem localInversionSeq_eq_colorFlip_iff {G : SimpleGraph V} {w : List V} {S : Set V}
    (β β' : Bicoloration V) :
    (BicoloredGraph.mk G β).localInversionSeq w = (BicoloredGraph.mk G β).colorFlip S ↔
      (BicoloredGraph.mk G β').localInversionSeq w = (BicoloredGraph.mk G β').colorFlip S := by
  suffices ∀ γ γ' : Bicoloration V,
      (BicoloredGraph.mk G γ).localInversionSeq w = (BicoloredGraph.mk G γ).colorFlip S →
        (BicoloredGraph.mk G γ').localInversionSeq w = (BicoloredGraph.mk G γ').colorFlip S by
    exact ⟨this β β', this β' β⟩
  intro γ γ' hγ
  rw [← colorFlip_diffSet_eq G γ γ', localInversionSeq_colorFlip, hγ, colorFlip_colorFlip,
    symmDiff_comm, ← colorFlip_colorFlip]

end LocalInversionAndColorFlip

/-! ### 4. Color Reversal Number -/

section ColorReversalNumber

variable {V : Type*}

/-- The color reversal number `\mathrm{cr}(G) ∈ ℕ∞` of a simple graph `G`: the infimum of all
bounds `ℓ` such that for every initial bicoloration `β`, some vertex word `w` of length at most `ℓ`
satisfies `B_w = B^V`. -/
noncomputable def colorReversalNumber (G : SimpleGraph V) : ℕ∞ :=
  sInf {ℓ : ℕ∞ | ∀ β : Bicoloration V, ∃ w : List V,
    (w.length : ℕ∞) ≤ ℓ ∧
      (BicoloredGraph.mk G β).localInversionSeq w = (BicoloredGraph.mk G β).colorFlip Set.univ}

/-- Unfolding equation for `colorReversalNumber`. -/
theorem colorReversalNumber_def (G : SimpleGraph V) :
    colorReversalNumber G =
      sInf {ℓ : ℕ∞ | ∀ β : Bicoloration V, ∃ w : List V,
        (w.length : ℕ∞) ≤ ℓ ∧
          (BicoloredGraph.mk G β).localInversionSeq w =
            (BicoloredGraph.mk G β).colorFlip Set.univ} := rfl

/-- Finite upper bounds `\mathrm{cr}(G) ≤ k` are equivalent to the existence, for each initial
bicoloration `β`, of a global color-reversing word of length at most `k`. -/
theorem colorReversalNumber_le_iff {G : SimpleGraph V} {k : ℕ} :
    colorReversalNumber G ≤ (k : ℕ) ↔
      ∀ β : Bicoloration V, ∃ w : List V,
        w.length ≤ k ∧
          (BicoloredGraph.mk G β).localInversionSeq w =
            (BicoloredGraph.mk G β).colorFlip Set.univ := by
  rw [colorReversalNumber_def]
  constructor
  · intro hle β
    by_contra hno
    have hgt : ∀ ℓ ∈ {ℓ : ℕ∞ | ∀ β : Bicoloration V, ∃ w : List V,
        (w.length : ℕ∞) ≤ ℓ ∧
          (BicoloredGraph.mk G β).localInversionSeq w =
            (BicoloredGraph.mk G β).colorFlip Set.univ}, ((k + 1 : ℕ) : ℕ∞) ≤ ℓ := by
      intro ℓ hℓ
      rcases ℓ with _ | m
      · exact le_top
      · rcases le_or_gt m k with hmk | hkm
        · rcases hℓ β with ⟨w, hw, heq⟩
          have hwm : w.length ≤ m := Nat.cast_le.mp hw
          exact False.elim (hno ⟨w, hwm.trans hmk, heq⟩)
        · exact Nat.cast_le.mpr hkm
    exact Nat.not_succ_le_self k (Nat.cast_le.mp ((le_sInf hgt).trans hle))
  · intro h
    refine sInf_le fun β ↦ ?_
    rcases h β with ⟨w, hw, heq⟩
    exact ⟨w, Nat.cast_le.mpr hw, heq⟩

/-- By initial-coloring independence, `\mathrm{cr}(G) ≤ k` iff a single uniform word `w` of length
at most `k` globally reverses every bicoloration on `G`. -/
theorem colorReversalNumber_le_iff_exists_uniform {G : SimpleGraph V} {k : ℕ} :
    colorReversalNumber G ≤ (k : ℕ) ↔
      ∃ w : List V, w.length ≤ k ∧
        ∀ β : Bicoloration V,
          (BicoloredGraph.mk G β).localInversionSeq w =
            (BicoloredGraph.mk G β).colorFlip Set.univ := by
  rw [colorReversalNumber_le_iff]
  refine ⟨fun h ↦ ?_, fun ⟨w, hw, h⟩ β ↦ ⟨w, hw, h β⟩⟩
  let β₀ : Bicoloration V := fun _ ↦ 1
  rcases h β₀ with ⟨w, hw, heq⟩
  exact ⟨w, hw, fun β ↦ (localInversionSeq_eq_colorFlip_iff β₀ β).mp heq⟩

private lemma isolated_localInversionSeq {B : BicoloredGraph V} {v : V}
    (hv : ∀ u : V, ¬ B.graph.Adj v u) (w : List V) :
    (∀ u : V, ¬ (B.localInversionSeq w).graph.Adj v u) ∧
      (B.localInversionSeq w).coloring v = B.coloring v := by
  induction w generalizing B with
  | nil => exact ⟨hv, rfl⟩
  | cons a w ih =>
    have hva : ¬ B.graph.Adj a v := fun hav ↦ hv a (B.graph.adj_symm hav)
    have hv' : ∀ u : V, ¬ (B.localInversion a).graph.Adj v u := fun u ↦ by
      simp [hv u, hva]
    rcases ih hv' with ⟨hadj, hcol⟩
    exact ⟨hadj, hcol.trans (bicolorationStep_of_not_adj B.coloring hva)⟩

/-- Any graph `G` containing an isolated vertex `v` cannot be globally color-reversed by any finite
sequence of local inversions, so `colorReversalNumber G = ⊤`. -/
theorem colorReversalNumber_eq_top_of_isolated {G : SimpleGraph V} {v : V}
    (hv : ∀ u : V, ¬ G.Adj v u) : colorReversalNumber G = ⊤ := by
  rw [colorReversalNumber_def]
  suffices {ℓ : ℕ∞ | ∀ β : Bicoloration V, ∃ w : List V,
      (w.length : ℕ∞) ≤ ℓ ∧
        (BicoloredGraph.mk G β).localInversionSeq w =
          (BicoloredGraph.mk G β).colorFlip Set.univ} = ∅ by
    rw [this, sInf_empty]
  ext ℓ
  simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_forall]
  refine ⟨fun _ ↦ 1, fun ⟨w, _, heq⟩ ↦ ?_⟩
  have hcol := (isolated_localInversionSeq (B := BicoloredGraph.mk G fun _ ↦ 1) hv w).2
  have hflip : ((BicoloredGraph.mk G fun _ ↦ 1).localInversionSeq w).coloring v = -1 := by
    rw [heq, colorFlip_coloring, colorFlipMap_univ]; rfl
  exact units_int_one_ne_neg_one (hcol.symm.trans hflip)

end ColorReversalNumber

/-! ### 5. Edge-Closed Subset and Disjoint-Component Locality -/

section Locality

variable {V : Type*}

/-- Local complementation at a vertex `a : S` commutes with inducing on `S`. -/
@[simp]
theorem induce_localComplement (G : SimpleGraph V) (S : Set V) (a : S) :
    (localComplement G a.1).induce S = localComplement (G.induce S) a := by
  ext x y; simp [localComplement_adj, Subtype.ext_iff]

/-- Iterated local complementation along `w.map Subtype.val` for `w : List S` commutes with
inducing on `S`. -/
theorem induce_localComplementSeq_map_val (G : SimpleGraph V) (S : Set V) (w : List S) :
    (localComplementSeq G (w.map Subtype.val)).induce S = localComplementSeq (G.induce S) w := by
  induction w generalizing G with
  | nil => rfl
  | cons a w ih =>
    simp only [List.map_cons, localComplementSeq_cons]
    rw [ih (localComplement G a.1), induce_localComplement]

/-- Inside any vertex subset `S`, the bicoloration produced by `B.localInversionSeq (w.map
Subtype.val)` agrees with the bicoloration produced on the induced bicolored subgraph on `S` along
`w : List S`. -/
theorem localInversionSeq_map_val_coloring_of_mem (B : BicoloredGraph V) (S : Set V)
    (w : List S) {x : V} (hx : x ∈ S) :
    (B.localInversionSeq (w.map Subtype.val)).coloring x =
      ((BicoloredGraph.mk (B.graph.induce S) (fun u : S ↦ B.coloring u.1)).localInversionSeq
        w).coloring ⟨x, hx⟩ := by
  induction w generalizing B with
  | nil => rfl
  | cons a w ih =>
    simp only [List.map_cons, localInversionSeq_cons]
    rw [ih (B.localInversion a.1)]
    congr 2
    refine BicoloredGraph.ext (by simp) (funext fun u ↦ ?_)
    change bicolorationStep B.graph B.coloring a.1 u.1 =
      bicolorationStep (B.graph.induce S) (fun u : S ↦ B.coloring u.1) a u
    by_cases hau : B.graph.Adj a.1 u.1
    · rw [bicolorationStep_of_adj _ hau, bicolorationStep_of_adj _ (by simpa using hau)]
    · rw [bicolorationStep_of_not_adj _ hau, bicolorationStep_of_not_adj _ (by simpa using hau)]

/-- An edge-closed subset `S` of `G` remains edge-closed after local complementation at any vertex
`a ∈ S`. -/
theorem edgeClosed_localComplement {G : SimpleGraph V} {S : Set V}
    (hS : ∀ ⦃x y : V⦄, x ∈ S → G.Adj x y → y ∈ S) {a : V} (ha : a ∈ S) :
    ∀ ⦃x y : V⦄, x ∈ S → (localComplement G a).Adj x y → y ∈ S := by
  intro x y hx hxy
  rw [localComplement_adj] at hxy
  by_cases hG : G.Adj x y
  · exact hS hx hG
  · have hna : ¬ ¬ (G.Adj a x ∧ G.Adj a y) := fun hnot ↦ hG (hxy.2.mpr hnot)
    rw [not_not] at hna
    exact hS ha hna.2

/-- An edge-closed subset `S` of `G` remains edge-closed along any sequence `w : List S` of local
complementations inside `S`. -/
theorem edgeClosed_localComplementSeq_map_val {G : SimpleGraph V} {S : Set V}
    (hS : ∀ ⦃x y : V⦄, x ∈ S → G.Adj x y → y ∈ S) (w : List S) :
    ∀ ⦃x y : V⦄, x ∈ S → (localComplementSeq G (w.map Subtype.val)).Adj x y → y ∈ S := by
  induction w generalizing G with
  | nil => exact hS
  | cons a w ih => exact ih (edgeClosed_localComplement hS a.2)

/-- If `S` is edge-closed in `G` and `w : List S`, any adjacency involving at least one vertex
outside `S` is unchanged in `localComplementSeq G (w.map Subtype.val)`. -/
theorem localComplementSeq_map_val_adj_of_not_mem {G : SimpleGraph V} {S : Set V}
    (hS : ∀ ⦃x y : V⦄, x ∈ S → G.Adj x y → y ∈ S) (w : List S) {x y : V}
    (hxy : x ∉ S ∨ y ∉ S) :
    (localComplementSeq G (w.map Subtype.val)).Adj x y ↔ G.Adj x y := by
  induction w generalizing G with
  | nil => rfl
  | cons a w ih =>
    simp only [List.map_cons, localComplementSeq_cons]
    rw [ih (edgeClosed_localComplement hS a.2), localComplement_adj]
    have hnotboth : ¬ (G.Adj a.1 x ∧ G.Adj a.1 y) := by
      rintro ⟨hax, hay⟩
      exact hxy.elim (fun hx ↦ hx (hS a.2 hax)) (fun hy ↦ hy (hS a.2 hay))
    simp only [hnotboth, not_false_eq_true, iff_true]
    exact ⟨fun h ↦ h.2, fun h ↦ ⟨h.ne, h⟩⟩

/-- If `S` is edge-closed in `B.graph` and `w : List S`, every vertex outside `S` retains its
initial color in `B.localInversionSeq (w.map Subtype.val)`. -/
theorem localInversionSeq_map_val_coloring_of_not_mem {B : BicoloredGraph V} {S : Set V}
    (hS : ∀ ⦃x y : V⦄, x ∈ S → B.graph.Adj x y → y ∈ S) (w : List S) {x : V} (hx : x ∉ S) :
    (B.localInversionSeq (w.map Subtype.val)).coloring x = B.coloring x := by
  induction w generalizing B with
  | nil => rfl
  | cons a w ih =>
    simp only [List.map_cons, localInversionSeq_cons]
    rw [ih (edgeClosed_localComplement hS a.2), localInversion_coloring,
      bicolorationStep_of_not_adj _ fun hax ↦ hx (hS a.2 hax)]

/-- Lifting lemma for edge-closed subsets (such as connected components): if `S` is edge-closed in
`B.graph` and `w : List S` transforms the induced bicolored graph on `S` into `(B.graph.induce S,
β_S)` (preserving the induced graph), then `w.map Subtype.val` preserves the entire ambient graph
`B.graph`, applies `β_S` on `S`, and leaves all colors outside `S` unchanged. -/
theorem localInversionSeq_map_val_eq_of_induce {B : BicoloredGraph V} {S : Set V}
    (hS : ∀ ⦃x y : V⦄, x ∈ S → B.graph.Adj x y → y ∈ S) {w : List S} {β_S : Bicoloration S}
    (hw : (BicoloredGraph.mk (B.graph.induce S) (fun u : S ↦ B.coloring u.1)).localInversionSeq w =
      BicoloredGraph.mk (B.graph.induce S) β_S) :
    (B.localInversionSeq (w.map Subtype.val)).graph = B.graph ∧
      (∀ x (hx : x ∈ S), (B.localInversionSeq (w.map Subtype.val)).coloring x = β_S ⟨x, hx⟩) ∧
      (∀ x, x ∉ S → (B.localInversionSeq (w.map Subtype.val)).coloring x = B.coloring x) := by
  refine ⟨?_, fun x hx ↦ by rw [localInversionSeq_map_val_coloring_of_mem B S w hx, hw],
    fun x hx ↦ localInversionSeq_map_val_coloring_of_not_mem hS w hx⟩
  ext x y
  by_cases hxy : x ∈ S ∧ y ∈ S
  · rcases hxy with ⟨hx, hy⟩
    have hgr := congrArg BicoloredGraph.graph hw
    simp only [localInversionSeq_graph] at hgr
    have hind : ((localComplementSeq B.graph (w.map Subtype.val)).induce S).Adj ⟨x, hx⟩ ⟨y, hy⟩ ↔
        (B.graph.induce S).Adj ⟨x, hx⟩ ⟨y, hy⟩ := by
      rw [induce_localComplementSeq_map_val, hgr]
    simpa [SimpleGraph.induce_adj] using hind
  · rw [not_and_or] at hxy
    rw [localInversionSeq_graph]
    exact localComplementSeq_map_val_adj_of_not_mem hS w hxy

/-- Specialization of `localInversionSeq_map_val_eq_of_induce`: if `S` is edge-closed in `B.graph`
and `w : List S` performs `colorFlip A_S` on the induced bicolored graph on `S`, then `w.map
Subtype.val` performs `B.colorFlip (Subtype.val '' A_S)` on `B`. -/
theorem localInversionSeq_map_val_eq_colorFlip_image {B : BicoloredGraph V} {S : Set V}
    (hS : ∀ ⦃x y : V⦄, x ∈ S → B.graph.Adj x y → y ∈ S) {w : List S} {A_S : Set S}
    (hw : (BicoloredGraph.mk (B.graph.induce S) (fun u : S ↦ B.coloring u.1)).localInversionSeq w =
      (BicoloredGraph.mk (B.graph.induce S) (fun u : S ↦ B.coloring u.1)).colorFlip A_S) :
    B.localInversionSeq (w.map Subtype.val) = B.colorFlip (Subtype.val '' A_S) := by
  rcases localInversionSeq_map_val_eq_of_induce hS hw with ⟨hgr, hin, hout⟩
  refine BicoloredGraph.ext hgr (funext fun x ↦ ?_)
  by_cases hx : x ∈ S
  · rw [hin x hx, colorFlip_coloring]
    by_cases hxA : (⟨x, hx⟩ : S) ∈ A_S
    · have himg : x ∈ Subtype.val '' A_S := ⟨⟨x, hx⟩, hxA, rfl⟩
      rw [colorFlipMap_of_mem _ hxA, colorFlipMap_of_mem _ himg]
    · rw [colorFlipMap_of_not_mem _ hxA, colorFlipMap_of_not_mem]
      rintro ⟨⟨z, hz⟩, hzA, rfl⟩; exact hxA hzA
  · rw [hout x hx, colorFlip_coloring, colorFlipMap_of_not_mem]
    rintro ⟨⟨z, hz⟩, _, rfl⟩; exact hx hz

/-- Specialization of `localInversionSeq_map_val_eq_colorFlip_image` to global reversal on an
edge-closed subset `S`: reversing all colors on `B.graph.induce S` via `w : List S` flips `S` in
`B` while restoring `B.graph`. -/
theorem localInversionSeq_map_val_eq_colorFlip {B : BicoloredGraph V} {S : Set V}
    (hS : ∀ ⦃x y : V⦄, x ∈ S → B.graph.Adj x y → y ∈ S) {w : List S}
    (hw : (BicoloredGraph.mk (B.graph.induce S) (fun u : S ↦ B.coloring u.1)).localInversionSeq w =
      (BicoloredGraph.mk (B.graph.induce S) (fun u : S ↦ B.coloring u.1)).colorFlip Set.univ) :
    B.localInversionSeq (w.map Subtype.val) = B.colorFlip S := by
  simpa [Subtype.coe_image_univ] using localInversionSeq_map_val_eq_colorFlip_image hS hw

end Locality

/-! ### 6. Sabidussi Preliminary Propositions -/

section Sabidussi

variable {V : Type*}

/-- Applying local inversion twice consecutively at the same vertex `a` restores the original
bicolored graph: `(B_a)_a = B`. -/
@[simp]
theorem localInversion_localInversion (B : BicoloredGraph V) (a : V) :
    (B.localInversion a).localInversion a = B := by
  refine BicoloredGraph.ext (by simp) (funext fun x ↦ ?_)
  classical
  simp only [localInversion_coloring, localInversion_graph, bicolorationStep_def,
    localComplement_adj_self_left]
  split_ifs
  · exact neg_neg (B.coloring x)
  · rfl

/-- Applying the 2-letter word `[a, a]` leaves any bicolored graph unchanged. -/
theorem localInversionSeq_pair (B : BicoloredGraph V) (a : V) : B.localInversionSeq [a, a] = B := by
  simp

/-- Adjacent duplicate vertices `[a, a]` inside any local-inversion word cancel without changing
the resulting bicolored graph. -/
theorem localInversionSeq_cancel_dup (B : BicoloredGraph V) (w₁ w₂ : List V) (a : V) :
    B.localInversionSeq (w₁ ++ [a, a] ++ w₂) = B.localInversionSeq (w₁ ++ w₂) := by simp

/-- Following any local-inversion word `w` immediately by its reversal `w.reverse` restores `B`. -/
theorem localInversionSeq_append_reverse (B : BicoloredGraph V) (w : List V) :
    B.localInversionSeq (w ++ w.reverse) = B := by
  induction w generalizing B with
  | nil => rfl
  | cons a w ih =>
    calc
      B.localInversionSeq ((a :: w) ++ (a :: w).reverse)
        = (B.localInversion a).localInversionSeq ((w ++ w.reverse) ++ [a]) := by
          simp [List.append_assoc]
      _ = ((B.localInversion a).localInversionSeq (w ++ w.reverse)).localInversion a := by
          rw [localInversionSeq_concat]
      _ = (B.localInversion a).localInversion a := by rw [ih]
      _ = B := localInversion_localInversion B a

/-- If a word `w` transforms `B` into `B^A`, then its reversal `w.reverse` also transforms `B` into
`B^A`. -/
theorem localInversionSeq_reverse_eq_colorFlip {B : BicoloredGraph V} {w : List V} {A : Set V}
    (hw : B.localInversionSeq w = B.colorFlip A) :
    B.localInversionSeq w.reverse = B.colorFlip A := by
  calc
    B.localInversionSeq w.reverse
      = ((B.colorFlip A).colorFlip A).localInversionSeq w.reverse := by
        rw [colorFlip_colorFlip_self]
    _ = ((B.localInversionSeq w).colorFlip A).localInversionSeq w.reverse := by rw [← hw]
    _ = ((B.localInversionSeq w).localInversionSeq w.reverse).colorFlip A := by
        rw [localInversionSeq_colorFlip]
    _ = (B.localInversionSeq (w ++ w.reverse)).colorFlip A := by rw [← localInversionSeq_append]
    _ = B.colorFlip A := by rw [localInversionSeq_append_reverse]

/-! #### Boolean-slice reflection for bounded-letter Sabidussi words -/

private noncomputable def adjBool (G : SimpleGraph V) (x y : V) : Bool :=
  by classical exact decide (G.Adj x y)

private lemma adjBool_eq_true_iff (G : SimpleGraph V) (x y : V) :
    adjBool G x y = true ↔ G.Adj x y := by classical simp [adjBool]

private lemma adjBool_self (G : SimpleGraph V) (x : V) : adjBool G x x = false := by
  classical simp [adjBool]

private lemma adjBool_comm (G : SimpleGraph V) (x y : V) : adjBool G x y = adjBool G y x := by
  classical simp [adjBool, SimpleGraph.adj_comm]

private lemma adjBool_localComplement_self_left (G : SimpleGraph V) (a y : V) :
    adjBool (localComplement G a) a y = adjBool G a y := by classical simp [adjBool]

private lemma adjBool_localComplement_self_right (G : SimpleGraph V) (a x : V) :
    adjBool (localComplement G a) x a = adjBool G x a := by classical simp [adjBool]

private lemma adjBool_localComplement_of_ne (G : SimpleGraph V) (v : V) {x y : V} (hxy : x ≠ y) :
    adjBool (localComplement G v) x y =
      bne (adjBool G x y) (adjBool G v x && adjBool G v y) := by
  classical
  simp only [adjBool, localComplement_adj, hxy, ne_eq, not_false_eq_true, true_and]
  by_cases h1 : G.Adj x y <;> by_cases h2 : G.Adj v x <;> by_cases h3 : G.Adj v y <;> simp [*]

private lemma adjBool_localComplement_cond (G : SimpleGraph V) (v x y : V) :
    adjBool (localComplement G v) x y =
      cond (by classical exact decide (x ≠ y))
        (bne (adjBool G x y) (adjBool G v x && adjBool G v y)) false := by
  classical
  by_cases hxy : x ≠ y
  · rw [decide_eq_true hxy]; exact adjBool_localComplement_of_ne G v hxy
  · rw [decide_eq_false hxy]; rw [not_ne_iff] at hxy; subst hxy; exact adjBool_self _ x

private noncomputable def flipBool (β₀ β : Bicoloration V) (x : V) : Bool :=
  by classical exact decide (β x = -β₀ x)

private lemma units_int_neg_ne_self (u : ℤˣ) : -u ≠ u := by
  rcases Int.units_eq_one_or u with rfl | rfl <;> decide

private lemma coloring_eq_cond_flipBool (β₀ β : Bicoloration V) (x : V) :
    β x = cond (flipBool β₀ β x) (-β₀ x) (β₀ x) := by
  classical
  rcases units_int_eq_or_eq_neg (β x) (β₀ x) with heq | hneg
  · have hf : flipBool β₀ β x = false := by
      simp [flipBool, heq, (units_int_neg_ne_self (β₀ x)).symm]
    rw [hf]; exact heq
  · have hf : flipBool β₀ β x = true := by simp [flipBool, hneg]
    rw [hf]; exact hneg

private lemma flipBool_self (β₀ : Bicoloration V) (x : V) : flipBool β₀ β₀ x = false := by
  classical simp [flipBool, (units_int_neg_ne_self (β₀ x)).symm]

private lemma flipBool_bicolorationStep (β₀ : Bicoloration V) (G : SimpleGraph V)
    (β : Bicoloration V) (v x : V) :
    flipBool β₀ (bicolorationStep G β v) x = bne (flipBool β₀ β x) (adjBool G v x) := by
  by_cases hadj : G.Adj v x
  · have ha : adjBool G v x = true := (adjBool_eq_true_iff G v x).mpr hadj
    rw [ha, Bool.bne_true]
    rcases units_int_eq_or_eq_neg (β x) (β₀ x) with heq | hneg
    · have hf : flipBool β₀ β x = false := by
        classical simp [flipBool, heq, (units_int_neg_ne_self (β₀ x)).symm]
      have hs : bicolorationStep G β v x = -β₀ x := by
        rw [bicolorationStep_of_adj _ hadj, heq]
      rw [hf]; classical simp [flipBool, hs]
    · have hf : flipBool β₀ β x = true := by classical simp [flipBool, hneg]
      have hs : bicolorationStep G β v x = β₀ x := by
        rw [bicolorationStep_of_adj _ hadj, hneg, neg_neg]
      rw [hf]; classical simp [flipBool, hs, (units_int_neg_ne_self (β₀ x)).symm]
  · have ha : adjBool G v x = false :=
      Bool.eq_false_iff.mpr fun h ↦ hadj ((adjBool_eq_true_iff G v x).mp h)
    rw [ha, Bool.bne_false, flipBool, flipBool]
    congr 1; classical rw [bicolorationStep_of_not_adj _ hadj]

private lemma adj_eq_of_adjBool_eq {G₁ G₂ : SimpleGraph V} {x y : V}
    (h : adjBool G₁ x y = adjBool G₂ x y) : G₁.Adj x y ↔ G₂.Adj x y := by
  rw [← adjBool_eq_true_iff, ← adjBool_eq_true_iff, h]

private structure TriSlice where
  (ab bc ac ax bx cx ay by_ cy xy fa fb fc fx : Bool)

private def triStep (xyNe : Bool) (s : TriSlice) : ℕ → TriSlice
  | 0 => { s with
      bc := bne s.bc (s.ab && s.ac), bx := bne s.bx (s.ab && s.ax), cx := bne s.cx (s.ac && s.ax),
      by_ := bne s.by_ (s.ab && s.ay), cy := bne s.cy (s.ac && s.ay),
      xy := cond xyNe (bne s.xy (s.ax && s.ay)) false,
      fb := bne s.fb s.ab, fc := bne s.fc s.ac, fx := bne s.fx s.ax }
  | 1 => { s with
      ac := bne s.ac (s.ab && s.bc), ax := bne s.ax (s.ab && s.bx), cx := bne s.cx (s.bc && s.bx),
      ay := bne s.ay (s.ab && s.by_), cy := bne s.cy (s.bc && s.by_),
      xy := cond xyNe (bne s.xy (s.bx && s.by_)) false,
      fa := bne s.fa s.ab, fc := bne s.fc s.bc, fx := bne s.fx s.bx }
  | _ => { s with
      ab := bne s.ab (s.ac && s.bc), ax := bne s.ax (s.ac && s.cx), bx := bne s.bx (s.bc && s.cx),
      ay := bne s.ay (s.ac && s.cy), by_ := bne s.by_ (s.bc && s.cy),
      xy := cond xyNe (bne s.xy (s.cx && s.cy)) false,
      fa := bne s.fa s.ac, fb := bne s.fb s.bc, fx := bne s.fx s.cx }

private def triVertex (a b c : V) : ℕ → V
  | 0 => a
  | 1 => b
  | _ => c

private noncomputable def mkTriSlice (β₀ : Bicoloration V) (B : BicoloredGraph V)
    (a b c x y : V) : TriSlice :=
  ⟨adjBool B.graph a b, adjBool B.graph b c, adjBool B.graph a c,
    adjBool B.graph a x, adjBool B.graph b x, adjBool B.graph c x,
    adjBool B.graph a y, adjBool B.graph b y, adjBool B.graph c y, adjBool B.graph x y,
    flipBool β₀ B.coloring a, flipBool β₀ B.coloring b, flipBool β₀ B.coloring c,
    flipBool β₀ B.coloring x⟩

private lemma mkTriSlice_localInversionSeq (β₀ : Bicoloration V) (B : BicoloredGraph V)
    {a b c x y : V} (hab : a ≠ b) (hbc : b ≠ c) (hac : a ≠ c)
    (hxa : x ≠ a) (hxb : x ≠ b) (hxc : x ≠ c)
    (hya : y ≠ a) (hyb : y ≠ b) (hyc : y ≠ c) (w : List ℕ) :
    mkTriSlice β₀ (B.localInversionSeq (w.map (triVertex a b c))) a b c x y =
      w.foldl (triStep (by classical exact decide (x ≠ y))) (mkTriSlice β₀ B a b c x y) := by
  induction w generalizing B with
  | nil => rfl
  | cons i w ih =>
    simp only [List.map_cons, localInversionSeq_cons, List.foldl_cons]
    rw [ih (B.localInversion (triVertex a b c i))]
    congr 1
    match i with
    | 0 =>
      simp only [triVertex, mkTriSlice, triStep, localInversion_graph, localInversion_coloring,
        adjBool_localComplement_self_left, flipBool_bicolorationStep, adjBool_self, Bool.bne_false,
        adjBool_localComplement_of_ne B.graph a hbc,
        adjBool_localComplement_of_ne B.graph a hxb.symm,
        adjBool_localComplement_of_ne B.graph a hxc.symm,
        adjBool_localComplement_of_ne B.graph a hyb.symm,
        adjBool_localComplement_of_ne B.graph a hyc.symm,
        adjBool_localComplement_cond B.graph a x y]
    | 1 =>
      simp only [triVertex, mkTriSlice, triStep, localInversion_graph, localInversion_coloring,
        adjBool_localComplement_self_left, adjBool_localComplement_self_right,
        flipBool_bicolorationStep, adjBool_self, Bool.bne_false,
        adjBool_localComplement_of_ne B.graph b hac,
        adjBool_localComplement_of_ne B.graph b hxa.symm,
        adjBool_localComplement_of_ne B.graph b hxc.symm,
        adjBool_localComplement_of_ne B.graph b hya.symm,
        adjBool_localComplement_of_ne B.graph b hyc.symm,
        adjBool_localComplement_cond B.graph b x y, adjBool_comm B.graph b a]
    | n + 2 =>
      simp only [triVertex, mkTriSlice, triStep, localInversion_graph, localInversion_coloring,
        adjBool_localComplement_self_left, adjBool_localComplement_self_right,
        flipBool_bicolorationStep, adjBool_self, Bool.bne_false,
        adjBool_localComplement_of_ne B.graph c hab,
        adjBool_localComplement_of_ne B.graph c hxa.symm,
        adjBool_localComplement_of_ne B.graph c hxb.symm,
        adjBool_localComplement_of_ne B.graph c hya.symm,
        adjBool_localComplement_of_ne B.graph c hyb.symm,
        adjBool_localComplement_cond B.graph c x y, adjBool_comm B.graph c a,
        adjBool_comm B.graph c b]

private structure CoreSlice where
  (ab bc ac fa fb fc : Bool)

private def coreStep (s : CoreSlice) : ℕ → CoreSlice
  | 0 => { s with bc := bne s.bc (s.ab && s.ac), fb := bne s.fb s.ab, fc := bne s.fc s.ac }
  | 1 => { s with ac := bne s.ac (s.ab && s.bc), fa := bne s.fa s.ab, fc := bne s.fc s.bc }
  | _ => { s with ab := bne s.ab (s.ac && s.bc), fa := bne s.fa s.ac, fb := bne s.fb s.bc }

private noncomputable def mkCoreSlice (β₀ : Bicoloration V) (B : BicoloredGraph V)
    (a b c : V) : CoreSlice :=
  ⟨adjBool B.graph a b, adjBool B.graph b c, adjBool B.graph a c,
    flipBool β₀ B.coloring a, flipBool β₀ B.coloring b, flipBool β₀ B.coloring c⟩

private lemma mkCoreSlice_localInversionSeq (β₀ : Bicoloration V) (B : BicoloredGraph V)
    {a b c : V} (hab : a ≠ b) (hbc : b ≠ c) (hac : a ≠ c) (w : List ℕ) :
    mkCoreSlice β₀ (B.localInversionSeq (w.map (triVertex a b c))) a b c =
      w.foldl coreStep (mkCoreSlice β₀ B a b c) := by
  induction w generalizing B with
  | nil => rfl
  | cons i w ih =>
    simp only [List.map_cons, localInversionSeq_cons, List.foldl_cons]
    rw [ih (B.localInversion (triVertex a b c i))]
    congr 1
    match i with
    | 0 =>
      simp only [triVertex, mkCoreSlice, coreStep, localInversion_graph, localInversion_coloring,
        adjBool_localComplement_self_left, flipBool_bicolorationStep, adjBool_self, Bool.bne_false,
        adjBool_localComplement_of_ne B.graph a hbc]
    | 1 =>
      simp only [triVertex, mkCoreSlice, coreStep, localInversion_graph, localInversion_coloring,
        adjBool_localComplement_self_left, adjBool_localComplement_self_right,
        flipBool_bicolorationStep, adjBool_self, Bool.bne_false,
        adjBool_localComplement_of_ne B.graph b hac, adjBool_comm B.graph b a]
    | n + 2 =>
      simp only [triVertex, mkCoreSlice, coreStep, localInversion_graph, localInversion_coloring,
        adjBool_localComplement_self_right, flipBool_bicolorationStep, adjBool_self,
        Bool.bne_false, adjBool_localComplement_of_ne B.graph c hab, adjBool_comm B.graph c a,
        adjBool_comm B.graph c b]

private structure EdgeSlice where
  (ab ax bx ay by_ xy fa fb fx : Bool)

private def edgeStep (xyNe : Bool) (s : EdgeSlice) : Bool → EdgeSlice
  | false => { s with
      bx := bne s.bx (s.ab && s.ax), by_ := bne s.by_ (s.ab && s.ay),
      xy := cond xyNe (bne s.xy (s.ax && s.ay)) false, fb := bne s.fb s.ab, fx := bne s.fx s.ax }
  | true => { s with
      ax := bne s.ax (s.ab && s.bx), ay := bne s.ay (s.ab && s.by_),
      xy := cond xyNe (bne s.xy (s.bx && s.by_)) false, fa := bne s.fa s.ab, fx := bne s.fx s.bx }

private noncomputable def mkEdgeSlice (β₀ : Bicoloration V) (B : BicoloredGraph V)
    (a b x y : V) : EdgeSlice :=
  ⟨adjBool B.graph a b, adjBool B.graph a x, adjBool B.graph b x,
    adjBool B.graph a y, adjBool B.graph b y, adjBool B.graph x y,
    flipBool β₀ B.coloring a, flipBool β₀ B.coloring b, flipBool β₀ B.coloring x⟩

private lemma mkEdgeSlice_localInversionSeq (β₀ : Bicoloration V) (B : BicoloredGraph V)
    {a b x y : V} (hxa : x ≠ a) (hxb : x ≠ b) (hya : y ≠ a) (hyb : y ≠ b) (w : List Bool) :
    mkEdgeSlice β₀ (B.localInversionSeq (w.map fun t ↦ cond t b a)) a b x y =
      w.foldl (edgeStep (by classical exact decide (x ≠ y))) (mkEdgeSlice β₀ B a b x y) := by
  induction w generalizing B with
  | nil => rfl
  | cons t w ih =>
    cases t <;> simp only [List.map_cons, Bool.cond_false, Bool.cond_true, localInversionSeq_cons,
      List.foldl_cons] <;> rw [ih] <;> congr 1
    · simp only [mkEdgeSlice, edgeStep, localInversion_graph, localInversion_coloring,
        adjBool_localComplement_self_left, flipBool_bicolorationStep, adjBool_self, Bool.bne_false,
        adjBool_localComplement_of_ne B.graph a hxb.symm,
        adjBool_localComplement_of_ne B.graph a hyb.symm,
        adjBool_localComplement_cond B.graph a x y]
    · simp only [mkEdgeSlice, edgeStep, localInversion_graph, localInversion_coloring,
        adjBool_localComplement_self_left, adjBool_localComplement_self_right,
        flipBool_bicolorationStep, adjBool_self, Bool.bne_false,
        adjBool_localComplement_of_ne B.graph b hxa.symm,
        adjBool_localComplement_of_ne B.graph b hya.symm,
        adjBool_localComplement_cond B.graph b x y, adjBool_comm B.graph b a]

private structure EdgeCore where
  (ab fa fb : Bool)

private def edgeCoreStep (s : EdgeCore) : Bool → EdgeCore
  | false => { s with fb := bne s.fb s.ab }
  | true => { s with fa := bne s.fa s.ab }

private noncomputable def mkEdgeCore (β₀ : Bicoloration V) (B : BicoloredGraph V)
    (a b : V) : EdgeCore :=
  ⟨adjBool B.graph a b, flipBool β₀ B.coloring a, flipBool β₀ B.coloring b⟩

private lemma mkEdgeCore_localInversionSeq (β₀ : Bicoloration V) (B : BicoloredGraph V)
    (a b : V) (w : List Bool) :
    mkEdgeCore β₀ (B.localInversionSeq (w.map fun t ↦ cond t b a)) a b =
      w.foldl edgeCoreStep (mkEdgeCore β₀ B a b) := by
  induction w generalizing B with
  | nil => rfl
  | cons t w ih =>
    cases t <;> simp only [List.map_cons, Bool.cond_false, Bool.cond_true, localInversionSeq_cons,
      List.foldl_cons] <;> rw [ih] <;> congr 1
    · simp only [mkEdgeCore, edgeCoreStep, localInversion_graph, localInversion_coloring,
        adjBool_localComplement_self_left, flipBool_bicolorationStep, adjBool_self, Bool.bne_false]
    · simp only [mkEdgeCore, edgeCoreStep, localInversion_graph, localInversion_coloring,
        adjBool_localComplement_self_right, flipBool_bicolorationStep, adjBool_self, Bool.bne_false,
        adjBool_comm B.graph b a]

private lemma edgeSlice_six (xyNe ax bx ay by_ xy : Bool) :
    [false, true, false, true, false, true].foldl (edgeStep xyNe)
      ⟨true, ax, bx, ay, by_, cond xyNe xy false, false, false, false⟩ =
      ⟨true, ax, bx, ay, by_, cond xyNe xy false, true, true, false⟩ := by
  cases xyNe <;> cases ax <;> cases bx <;> cases ay <;> cases by_ <;> cases xy <;> rfl

private lemma cond_decide_adjBool (G : SimpleGraph V) (x y : V) :
    cond (by classical exact decide (x ≠ y)) (adjBool G x y) false = adjBool G x y := by
  classical
  by_cases hxy : x ≠ y
  · rw [decide_eq_true hxy]; rfl
  · rw [decide_eq_false hxy]; rw [not_ne_iff] at hxy; subst hxy; exact (adjBool_self G x).symm

private lemma adj_symm_iff {G₁ G₂ : SimpleGraph V} {u v : V}
    (h : G₁.Adj u v ↔ G₂.Adj u v) : G₁.Adj v u ↔ G₂.Adj v u := by
  rw [SimpleGraph.adj_comm, h, SimpleGraph.adj_comm]

/-- In any bicolored graph `B`, if `a` and `b` are adjacent, the 6-move alternating word
`[a, b, a, b, a, b]` flips the colors of `a` and `b` while leaving all other colors and the
entire underlying graph unchanged: `B_{ababab} = B^{{a, b}}`. -/
theorem localInversionSeq_edge_reversal (B : BicoloredGraph V) {a b : V} (hab : B.graph.Adj a b) :
    B.localInversionSeq [a, b, a, b, a, b] = B.colorFlip {a, b} := by
  let w : List Bool := [false, true, false, true, false, true]
  let wv : List V := w.map fun t ↦ cond t b a
  have hw : wv = [a, b, a, b, a, b] := rfl
  rw [← hw]
  have habB : adjBool B.graph a b = true := (adjBool_eq_true_iff B.graph a b).mpr hab
  have hcore : mkEdgeCore B.coloring (B.localInversionSeq wv) a b = ⟨true, true, true⟩ := by
    rw [mkEdgeCore_localInversionSeq B.coloring B a b w]
    simp only [mkEdgeCore, habB, flipBool_self]; rfl
  have hadj_ab : (B.localInversionSeq wv).graph.Adj a b ↔ B.graph.Adj a b :=
    adj_eq_of_adjBool_eq ((congrArg EdgeCore.ab hcore).trans habB.symm)
  have hslice_of_out : ∀ x y : V, x ≠ a → x ≠ b → y ≠ a → y ≠ b →
      mkEdgeSlice B.coloring (B.localInversionSeq wv) a b x y =
        ⟨true, adjBool B.graph a x, adjBool B.graph b x, adjBool B.graph a y, adjBool B.graph b y,
          adjBool B.graph x y, true, true, false⟩ := by
    intro x y hxa hxb hya hyb
    have hs := mkEdgeSlice_localInversionSeq B.coloring B hxa hxb hya hyb w
    simp only [mkEdgeSlice, habB, flipBool_self] at hs
    rw [← cond_decide_adjBool B.graph x y] at hs
    exact hs.trans ((edgeSlice_six _ _ _ _ _ _).trans (by rw [cond_decide_adjBool]))
  refine BicoloredGraph.ext ?_ (funext fun x ↦ ?_)
  · ext x y
    rw [colorFlip_graph]
    by_cases hxu : x = a ∨ x = b
    · by_cases hyv : y = a ∨ y = b
      · rcases hxu with hxa | hxb <;> rcases hyv with hya | hyb
        · rw [hxa, hya]; simp
        · rw [hxa, hyb]; exact hadj_ab
        · rw [hxb, hya]; exact adj_symm_iff hadj_ab
        · rw [hxb, hyb]; simp
      · push Not at hyv
        have hs := hslice_of_out y y hyv.1 hyv.2 hyv.1 hyv.2
        rcases hxu with hxa | hxb
        · rw [hxa]; exact adj_eq_of_adjBool_eq (congrArg EdgeSlice.ax hs)
        · rw [hxb]; exact adj_eq_of_adjBool_eq (congrArg EdgeSlice.bx hs)
    · push Not at hxu
      by_cases hyv : y = a ∨ y = b
      · have hs := hslice_of_out x x hxu.1 hxu.2 hxu.1 hxu.2
        rcases hyv with hya | hyb
        · rw [hya]; exact adj_symm_iff (adj_eq_of_adjBool_eq (congrArg EdgeSlice.ax hs))
        · rw [hyb]; exact adj_symm_iff (adj_eq_of_adjBool_eq (congrArg EdgeSlice.bx hs))
      · push Not at hyv
        exact adj_eq_of_adjBool_eq (congrArg EdgeSlice.xy
          (hslice_of_out x y hxu.1 hxu.2 hyv.1 hyv.2))
  · rw [coloring_eq_cond_flipBool B.coloring (B.localInversionSeq wv).coloring x,
      colorFlip_coloring]
    by_cases hxa : x = a
    · have hfa : flipBool B.coloring (B.localInversionSeq wv).coloring a = true :=
        congrArg EdgeCore.fa hcore
      rw [hxa, hfa, colorFlipMap_of_mem _ (by simp)]; rfl
    · by_cases hxb : x = b
      · have hfb : flipBool B.coloring (B.localInversionSeq wv).coloring b = true :=
          congrArg EdgeCore.fb hcore
        rw [hxb, hfb, colorFlipMap_of_mem _ (by simp)]; rfl
      · have hfx : flipBool B.coloring (B.localInversionSeq wv).coloring x = false :=
          congrArg EdgeSlice.fx (hslice_of_out x x hxa hxb hxa hxb)
        rw [hfx, colorFlipMap_of_not_mem _ (by simp [hxa, hxb])]; rfl

private lemma triSlice_seven (xyNe ax bx cx ay by_ cy xy : Bool) :
    [0, 1, 0, 2, 1, 0, 2].foldl (triStep xyNe)
      ⟨true, true, true, ax, bx, cx, ay, by_, cy, cond xyNe xy false,
        false, false, false, false⟩ =
      ⟨true, true, true, ax, bx, cx, ay, by_, cy, cond xyNe xy false,
        true, false, false, false⟩ := by
  cases xyNe <;> cases ax <;> cases bx <;> cases cx <;>
    cases ay <;> cases by_ <;> cases cy <;> cases xy <;> rfl

/-- In any bicolored graph `B`, if `a, b, c` form a triangle, the 7-move word `[a, b, a, c, b, a,
c]` flips only the color of `a` while preserving all other colors and the entire underlying graph:
`B_{abacbac} = B^a`. -/
theorem localInversionSeq_triangle_reversal (B : BicoloredGraph V) {a b c : V}
    (hab : B.graph.Adj a b) (hbc : B.graph.Adj b c) (hac : B.graph.Adj a c) :
    B.localInversionSeq [a, b, a, c, b, a, c] = B.colorFlipVertex a := by
  let w : List ℕ := [0, 1, 0, 2, 1, 0, 2]
  let wv : List V := w.map (triVertex a b c)
  have hw : wv = [a, b, a, c, b, a, c] := rfl
  rw [← hw, colorFlipVertex_def]
  have habB : adjBool B.graph a b = true := (adjBool_eq_true_iff B.graph a b).mpr hab
  have hbcB : adjBool B.graph b c = true := (adjBool_eq_true_iff B.graph b c).mpr hbc
  have hacB : adjBool B.graph a c = true := (adjBool_eq_true_iff B.graph a c).mpr hac
  have hcore : mkCoreSlice B.coloring (B.localInversionSeq wv) a b c =
      ⟨true, true, true, true, false, false⟩ := by
    rw [mkCoreSlice_localInversionSeq B.coloring B hab.ne hbc.ne hac.ne w]
    simp only [mkCoreSlice, habB, hbcB, hacB, flipBool_self]; rfl
  have hadj_ab : (B.localInversionSeq wv).graph.Adj a b ↔ B.graph.Adj a b :=
    adj_eq_of_adjBool_eq ((congrArg CoreSlice.ab hcore).trans habB.symm)
  have hadj_bc : (B.localInversionSeq wv).graph.Adj b c ↔ B.graph.Adj b c :=
    adj_eq_of_adjBool_eq ((congrArg CoreSlice.bc hcore).trans hbcB.symm)
  have hadj_ac : (B.localInversionSeq wv).graph.Adj a c ↔ B.graph.Adj a c :=
    adj_eq_of_adjBool_eq ((congrArg CoreSlice.ac hcore).trans hacB.symm)
  have hslice_of_out : ∀ x y : V, x ≠ a → x ≠ b → x ≠ c → y ≠ a → y ≠ b → y ≠ c →
      mkTriSlice B.coloring (B.localInversionSeq wv) a b c x y =
        ⟨true, true, true, adjBool B.graph a x, adjBool B.graph b x, adjBool B.graph c x,
          adjBool B.graph a y, adjBool B.graph b y, adjBool B.graph c y, adjBool B.graph x y,
          true, false, false, false⟩ := by
    intro x y hxa hxb hxc hya hyb hyc
    have hs := mkTriSlice_localInversionSeq B.coloring B hab.ne hbc.ne hac.ne
      hxa hxb hxc hya hyb hyc w
    simp only [mkTriSlice, habB, hbcB, hacB, flipBool_self] at hs
    rw [← cond_decide_adjBool B.graph x y] at hs
    exact hs.trans ((triSlice_seven _ _ _ _ _ _ _ _).trans (by rw [cond_decide_adjBool]))
  refine BicoloredGraph.ext ?_ (funext fun x ↦ ?_)
  · ext x y
    rw [colorFlip_graph]
    by_cases hxu : x = a ∨ x = b ∨ x = c
    · by_cases hyv : y = a ∨ y = b ∨ y = c
      · rcases hxu with hx0 | hx1 | hx2 <;> rcases hyv with hy0 | hy1 | hy2
        · rw [hx0, hy0]; simp
        · rw [hx0, hy1]; exact hadj_ab
        · rw [hx0, hy2]; exact hadj_ac
        · rw [hx1, hy0]; exact adj_symm_iff hadj_ab
        · rw [hx1, hy1]; simp
        · rw [hx1, hy2]; exact hadj_bc
        · rw [hx2, hy0]; exact adj_symm_iff hadj_ac
        · rw [hx2, hy1]; exact adj_symm_iff hadj_bc
        · rw [hx2, hy2]; simp
      · push Not at hyv
        have hs := hslice_of_out y y hyv.1 hyv.2.1 hyv.2.2 hyv.1 hyv.2.1 hyv.2.2
        rcases hxu with hx0 | hx1 | hx2
        · rw [hx0]; exact adj_eq_of_adjBool_eq (congrArg TriSlice.ax hs)
        · rw [hx1]; exact adj_eq_of_adjBool_eq (congrArg TriSlice.bx hs)
        · rw [hx2]; exact adj_eq_of_adjBool_eq (congrArg TriSlice.cx hs)
    · push Not at hxu
      by_cases hyv : y = a ∨ y = b ∨ y = c
      · have hs := hslice_of_out x x hxu.1 hxu.2.1 hxu.2.2 hxu.1 hxu.2.1 hxu.2.2
        rcases hyv with hy0 | hy1 | hy2
        · rw [hy0]; exact adj_symm_iff (adj_eq_of_adjBool_eq (congrArg TriSlice.ax hs))
        · rw [hy1]; exact adj_symm_iff (adj_eq_of_adjBool_eq (congrArg TriSlice.bx hs))
        · rw [hy2]; exact adj_symm_iff (adj_eq_of_adjBool_eq (congrArg TriSlice.cx hs))
      · push Not at hyv
        exact adj_eq_of_adjBool_eq (congrArg TriSlice.xy
          (hslice_of_out x y hxu.1 hxu.2.1 hxu.2.2 hyv.1 hyv.2.1 hyv.2.2))
  · rw [coloring_eq_cond_flipBool B.coloring (B.localInversionSeq wv).coloring x,
      colorFlip_coloring]
    by_cases hxa : x = a
    · have hfa : flipBool B.coloring (B.localInversionSeq wv).coloring a = true :=
        congrArg CoreSlice.fa hcore
      rw [hxa, hfa, colorFlipMap_of_mem _ (Set.mem_singleton a)]; rfl
    · by_cases hxb : x = b
      · have hfb : flipBool B.coloring (B.localInversionSeq wv).coloring b = false :=
          congrArg CoreSlice.fb hcore
        rw [hxb, hfb, colorFlipMap_of_not_mem _ (by simp [hab.ne.symm])]; rfl
      · by_cases hxc : x = c
        · have hfc : flipBool B.coloring (B.localInversionSeq wv).coloring c = false :=
            congrArg CoreSlice.fc hcore
          rw [hxc, hfc, colorFlipMap_of_not_mem _ (by simp [hac.ne.symm])]; rfl
        · have hfx : flipBool B.coloring (B.localInversionSeq wv).coloring x = false :=
            congrArg TriSlice.fx (hslice_of_out x x hxa hxb hxc hxa hxb hxc)
          rw [hfx, colorFlipMap_of_not_mem _ (by simp [hxa])]; rfl

/-! #### Base Cases on 2 and 3 Vertices (`K₂`, `K₃`, `P₃`) -/

private lemma eq_or_eq_of_card_eq_two [Fintype V] (hcard : Fintype.card V = 2) {a b : V}
    (hne : a ≠ b) (u : V) : u = a ∨ u = b := by
  classical
  have huniv : ({a, b} : Finset V) = Finset.univ :=
    Finset.eq_univ_of_card {a, b} ((Finset.card_pair hne).trans hcard.symm)
  simpa using (huniv ▸ Finset.mem_univ u : u ∈ ({a, b} : Finset V))

private lemma eq_or_eq_or_eq_of_card_eq_three [Fintype V] (hcard : Fintype.card V = 3) {a b c : V}
    (hab : a ≠ b) (hbc : b ≠ c) (hac : a ≠ c) (u : V) : u = a ∨ u = b ∨ u = c := by
  classical
  have hnotmem : a ∉ ({b, c} : Finset V) := by simp [hab, hac]
  have hcard3 : ({a, b, c} : Finset V).card = 3 := by
    rw [Finset.card_insert_of_notMem hnotmem, Finset.card_pair hbc]
  have huniv : ({a, b, c} : Finset V) = Finset.univ :=
    Finset.eq_univ_of_card {a, b, c} (hcard3.trans hcard.symm)
  simpa using (huniv ▸ Finset.mem_univ u : u ∈ ({a, b, c} : Finset V))

/-- On a 2-vertex graph `K₂` with edge `ab`, the 2-move word `[a, b]` globally reverses all vertex
colors while preserving the graph. -/
theorem localInversionSeq_completeGraph_two [Fintype V] (hcard : Fintype.card V = 2)
    (B : BicoloredGraph V) {a b : V} (hab : B.graph.Adj a b) :
    B.localInversionSeq [a, b] = B.colorFlip Set.univ := by
  let w : List Bool := [false, true]
  let wv : List V := w.map fun t ↦ cond t b a
  have hw : wv = [a, b] := rfl
  rw [← hw]
  have habB : adjBool B.graph a b = true := (adjBool_eq_true_iff B.graph a b).mpr hab
  have hcore : mkEdgeCore B.coloring (B.localInversionSeq wv) a b = ⟨true, true, true⟩ := by
    rw [mkEdgeCore_localInversionSeq B.coloring B a b w]
    simp only [mkEdgeCore, habB, flipBool_self]; rfl
  have hadj_ab : (B.localInversionSeq wv).graph.Adj a b ↔ B.graph.Adj a b :=
    adj_eq_of_adjBool_eq ((congrArg EdgeCore.ab hcore).trans habB.symm)
  refine BicoloredGraph.ext ?_ (funext fun x ↦ ?_)
  · ext x y
    rw [colorFlip_graph]
    rcases eq_or_eq_of_card_eq_two hcard hab.ne x with hxa | hxb <;>
      rcases eq_or_eq_of_card_eq_two hcard hab.ne y with hya | hyb
    · rw [hxa, hya]; simp
    · rw [hxa, hyb]; exact hadj_ab
    · rw [hxb, hya]; exact adj_symm_iff hadj_ab
    · rw [hxb, hyb]; simp
  · rw [coloring_eq_cond_flipBool B.coloring (B.localInversionSeq wv).coloring x,
      colorFlip_coloring, colorFlipMap_univ]
    rcases eq_or_eq_of_card_eq_two hcard hab.ne x with hxa | hxb
    · have hfa : flipBool B.coloring (B.localInversionSeq wv).coloring a = true :=
        congrArg EdgeCore.fa hcore
      rw [hxa, hfa]; rfl
    · have hfb : flipBool B.coloring (B.localInversionSeq wv).coloring b = true :=
        congrArg EdgeCore.fb hcore
      rw [hxb, hfb]; rfl

/-- Every connected 2-vertex graph has color reversal number at most `2`. -/
theorem colorReversalNumber_le_two_of_card_eq_two [Fintype V] {G : SimpleGraph V}
    (hconn : G.Connected) (hcard : Fintype.card V = 2) :
    colorReversalNumber G ≤ 2 := by
  have hnt : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  rcases exists_pair_ne V with ⟨a, b, hne⟩
  rcases hconn a b with ⟨p⟩
  have hadj : G.Adj a p.snd := p.adj_snd (SimpleGraph.Walk.not_nil_of_ne hne)
  change colorReversalNumber G ≤ ((2 : ℕ) : ℕ∞)
  rw [colorReversalNumber_le_iff_exists_uniform]
  exact ⟨[a, p.snd], le_rfl, fun β ↦
    localInversionSeq_completeGraph_two hcard (BicoloredGraph.mk G β) hadj⟩

private lemma finish_three_vertices [Fintype V] (hcard : Fintype.card V = 3)
    (B : BicoloredGraph V) {a b c : V} (hab : a ≠ b) (hbc : b ≠ c) (hac : a ≠ c)
    (w : List ℕ)
    (hcore : mkCoreSlice B.coloring (B.localInversionSeq (w.map (triVertex a b c))) a b c =
      ⟨adjBool B.graph a b, adjBool B.graph b c, adjBool B.graph a c, true, true, true⟩) :
    B.localInversionSeq (w.map (triVertex a b c)) = B.colorFlip Set.univ := by
  let wv : List V := w.map (triVertex a b c)
  have hadj_ab : (B.localInversionSeq wv).graph.Adj a b ↔ B.graph.Adj a b :=
    adj_eq_of_adjBool_eq (congrArg CoreSlice.ab hcore)
  have hadj_bc : (B.localInversionSeq wv).graph.Adj b c ↔ B.graph.Adj b c :=
    adj_eq_of_adjBool_eq (congrArg CoreSlice.bc hcore)
  have hadj_ac : (B.localInversionSeq wv).graph.Adj a c ↔ B.graph.Adj a c :=
    adj_eq_of_adjBool_eq (congrArg CoreSlice.ac hcore)
  refine BicoloredGraph.ext ?_ (funext fun x ↦ ?_)
  · ext x y
    rw [colorFlip_graph]
    rcases eq_or_eq_or_eq_of_card_eq_three hcard hab hbc hac x with hx0 | hx1 | hx2 <;>
      rcases eq_or_eq_or_eq_of_card_eq_three hcard hab hbc hac y with hy0 | hy1 | hy2
    · rw [hx0, hy0]; simp
    · rw [hx0, hy1]; exact hadj_ab
    · rw [hx0, hy2]; exact hadj_ac
    · rw [hx1, hy0]; exact adj_symm_iff hadj_ab
    · rw [hx1, hy1]; simp
    · rw [hx1, hy2]; exact hadj_bc
    · rw [hx2, hy0]; exact adj_symm_iff hadj_ac
    · rw [hx2, hy1]; exact adj_symm_iff hadj_bc
    · rw [hx2, hy2]; simp
  · rw [coloring_eq_cond_flipBool B.coloring (B.localInversionSeq wv).coloring x,
      colorFlip_coloring, colorFlipMap_univ]
    rcases eq_or_eq_or_eq_of_card_eq_three hcard hab hbc hac x with hx0 | hx1 | hx2
    · have hfa : flipBool B.coloring (B.localInversionSeq wv).coloring a = true :=
        congrArg CoreSlice.fa hcore
      rw [hx0, hfa]; rfl
    · have hfb : flipBool B.coloring (B.localInversionSeq wv).coloring b = true :=
        congrArg CoreSlice.fb hcore
      rw [hx1, hfb]; rfl
    · have hfc : flipBool B.coloring (B.localInversionSeq wv).coloring c = true :=
        congrArg CoreSlice.fc hcore
      rw [hx2, hfc]; rfl

/-- On a 3-vertex triangle `K₃` with vertices `a, b, c`, the 9-move word `[a, b, a, b, a, b, c, a,
c]` globally reverses all vertex colors while preserving the graph. -/
theorem localInversionSeq_triangle_three [Fintype V] (hcard : Fintype.card V = 3)
    (B : BicoloredGraph V) {a b c : V} (hab : B.graph.Adj a b) (hbc : B.graph.Adj b c)
    (hac : B.graph.Adj a c) :
    B.localInversionSeq [a, b, a, b, a, b, c, a, c] = B.colorFlip Set.univ := by
  let w : List ℕ := [0, 1, 0, 1, 0, 1, 2, 0, 2]
  have hw : w.map (triVertex a b c) = [a, b, a, b, a, b, c, a, c] := rfl
  rw [← hw]
  refine finish_three_vertices hcard B hab.ne hbc.ne hac.ne w ?_
  rw [mkCoreSlice_localInversionSeq B.coloring B hab.ne hbc.ne hac.ne w]
  have habB : adjBool B.graph a b = true := (adjBool_eq_true_iff B.graph a b).mpr hab
  have hbcB : adjBool B.graph b c = true := (adjBool_eq_true_iff B.graph b c).mpr hbc
  have hacB : adjBool B.graph a c = true := (adjBool_eq_true_iff B.graph a c).mpr hac
  simp only [mkCoreSlice, habB, hbcB, hacB, flipBool_self]; rfl

/-- Every 3-vertex triangle `K₃` has color reversal number at most `9`. -/
theorem colorReversalNumber_le_nine_of_triangle_three [Fintype V] {G : SimpleGraph V}
    (hcard : Fintype.card V = 3) {a b c : V} (hab : G.Adj a b) (hbc : G.Adj b c)
    (hac : G.Adj a c) :
    colorReversalNumber G ≤ 9 := by
  change colorReversalNumber G ≤ ((9 : ℕ) : ℕ∞)
  rw [colorReversalNumber_le_iff_exists_uniform]
  exact ⟨[a, b, a, b, a, b, c, a, c], le_rfl, fun β ↦
    localInversionSeq_triangle_three hcard (BicoloredGraph.mk G β) hab hbc hac⟩

/-- On a 3-vertex path `P₃` with degree-2 center `b` and non-adjacent endpoints `a ≠ c`, the 9-move
word `[a, b, a, b, a, c, a, c, b]` globally reverses all vertex colors while preserving the graph.
-/
theorem localInversionSeq_path_three [Fintype V] (hcard : Fintype.card V = 3)
    (B : BicoloredGraph V) {a b c : V} (hac_ne : a ≠ c) (hba : B.graph.Adj b a)
    (hbc : B.graph.Adj b c) (hnac : ¬ B.graph.Adj a c) :
    B.localInversionSeq [a, b, a, b, a, c, a, c, b] = B.colorFlip Set.univ := by
  let w : List ℕ := [0, 1, 0, 1, 0, 2, 0, 2, 1]
  have hw : w.map (triVertex a b c) = [a, b, a, b, a, c, a, c, b] := rfl
  rw [← hw]
  have hab : B.graph.Adj a b := B.graph.adj_symm hba
  refine finish_three_vertices hcard B hab.ne hbc.ne hac_ne w ?_
  rw [mkCoreSlice_localInversionSeq B.coloring B hab.ne hbc.ne hac_ne w]
  have habB : adjBool B.graph a b = true := (adjBool_eq_true_iff B.graph a b).mpr hab
  have hbcB : adjBool B.graph b c = true := (adjBool_eq_true_iff B.graph b c).mpr hbc
  have hacB : adjBool B.graph a c = false :=
    Bool.eq_false_iff.mpr fun h ↦ hnac ((adjBool_eq_true_iff B.graph a c).mp h)
  simp only [mkCoreSlice, habB, hbcB, hacB, flipBool_self]; rfl

/-- Every 3-vertex path `P₃` has color reversal number at most `9`. -/
theorem colorReversalNumber_le_nine_of_path_three [Fintype V] {G : SimpleGraph V}
    (hcard : Fintype.card V = 3) {a b c : V} (hac_ne : a ≠ c) (hba : G.Adj b a)
    (hbc : G.Adj b c) (hnac : ¬ G.Adj a c) :
    colorReversalNumber G ≤ 9 := by
  change colorReversalNumber G ≤ ((9 : ℕ) : ℕ∞)
  rw [colorReversalNumber_le_iff_exists_uniform]
  exact ⟨[a, b, a, b, a, c, a, c, b], le_rfl, fun β ↦
    localInversionSeq_path_three hcard (BicoloredGraph.mk G β) hac_ne hba hbc hnac⟩

private lemma no_isolated_three {G : SimpleGraph V} (hconn : G.Connected) {x y z : V}
    (hxy : x ≠ y) (hcov : ∀ w : V, w = x ∨ w = y ∨ w = z)
    (hnxy : ¬ G.Adj x y) (hnxz : ¬ G.Adj x z) : False := by
  rcases hconn x y with ⟨p⟩
  have hadj : G.Adj x p.snd := p.adj_snd (SimpleGraph.Walk.not_nil_of_ne hxy)
  rcases hcov p.snd with h | h | h
  · rw [h] at hadj; exact G.loopless.irrefl x hadj
  · rw [h] at hadj; exact hnxy hadj
  · rw [h] at hadj; exact hnxz hadj

/-- Every connected 3-vertex graph (necessarily isomorphic to either `K₃` or `P₃`) has color
reversal number at most `9`. -/
theorem colorReversalNumber_le_nine_of_card_eq_three [Fintype V] {G : SimpleGraph V}
    (hconn : G.Connected) (hcard : Fintype.card V = 3) :
    colorReversalNumber G ≤ 9 := by
  classical
  let e : Fin 3 ≃ V := (Fintype.equivFinOfCardEq hcard).symm
  let u₀ : V := e 0; let u₁ : V := e 1; let u₂ : V := e 2
  have h01 : u₀ ≠ u₁ := fun h ↦ absurd (e.injective h) (by decide)
  have h12 : u₁ ≠ u₂ := fun h ↦ absurd (e.injective h) (by decide)
  have h02 : u₀ ≠ u₂ := fun h ↦ absurd (e.injective h) (by decide)
  have hcov := eq_or_eq_or_eq_of_card_eq_three hcard h01 h12 h02
  by_cases e01 : G.Adj u₀ u₁ <;> by_cases e12 : G.Adj u₁ u₂ <;> by_cases e02 : G.Adj u₀ u₂
  · exact colorReversalNumber_le_nine_of_triangle_three hcard e01 e12 e02
  · exact colorReversalNumber_le_nine_of_path_three hcard h02 (G.adj_symm e01) e12 e02
  · exact colorReversalNumber_le_nine_of_path_three hcard h12 e01 e02 e12
  · exact False.elim (no_isolated_three hconn h12.symm
      (fun w ↦ by rcases hcov w with rfl | rfl | rfl <;> simp)
      (fun h ↦ e12 (G.adj_symm h)) (fun h ↦ e02 (G.adj_symm h)))
  · exact colorReversalNumber_le_nine_of_path_three hcard h01 (G.adj_symm e02) (G.adj_symm e12) e01
  · exact False.elim (no_isolated_three hconn h01 hcov e01 e02)
  · exact False.elim (no_isolated_three hconn h12
      (fun w ↦ by rcases hcov w with rfl | rfl | rfl <;> simp) e12 (fun h ↦ e01 (G.adj_symm h)))
  · exact False.elim (no_isolated_three hconn h01 hcov e01 e02)

end Sabidussi

/-! ### 7. TikZ Preliminary Benchmark Examples -/

section TikZBenchmarks

/-- Boolean adjacency matrix of the initial 5-vertex graph `G` on `Fin 5` (`0 = a`, `1 = x`,
`2 = x'`, `3 = y`, `4 = y'`). -/
def figExample4BeforeAdj : Fin 5 → Fin 5 → Bool
  | 0, 1 | 1, 0 | 0, 3 | 3, 0 | 0, 4 | 4, 0
  | 1, 2 | 2, 1 | 1, 4 | 4, 1 | 3, 4 | 4, 3 | 2, 4 | 4, 2 => true
  | _, _ => false

/-- Boolean adjacency matrix of the local complement `G_a` on `Fin 5` (`0 = a`, `1 = x`,
`2 = x'`, `3 = y`, `4 = y'`). -/
def figExample4AfterAdj : Fin 5 → Fin 5 → Bool
  | 0, 1 | 1, 0 | 0, 3 | 3, 0 | 0, 4 | 4, 0
  | 1, 2 | 2, 1 | 2, 4 | 4, 2 | 1, 3 | 3, 1 => true
  | _, _ => false

/-- Initial 5-vertex simple graph `G` on `Fin 5` (`0 = a`, `1 = x`, `2 = x'`, `3 = y`, `4 = y'`).
-/
def figExample4Graph : SimpleGraph (Fin 5) :=
  SimpleGraph.fromRel fun u v ↦ figExample4BeforeAdj u v = true

/-- Target 5-vertex simple graph `G_a` on `Fin 5` after local complementation at `0` (`a`). -/
def figExample4TargetGraph : SimpleGraph (Fin 5) :=
  SimpleGraph.fromRel fun u v ↦ figExample4AfterAdj u v = true

/-- Verification of the 5-vertex local complementation benchmark: locally complementing
`figExample4Graph` at vertex `0` (`a`) yields `figExample4TargetGraph`. -/
theorem figExample4_localComplement :
    localComplement figExample4Graph 0 = figExample4TargetGraph := by
  ext u v
  simp only [localComplement_adj, figExample4Graph, figExample4TargetGraph, SimpleGraph.fromRel_adj]
  revert u v; decide

/-- Boolean adjacency matrix of the 3-vertex star centered at `0` (`a`) on `Fin 3` (`0 = a`,
`1 = b`, `2 = c`). -/
def figStarZeroAdj : Fin 3 → Fin 3 → Bool
  | 0, 1 | 1, 0 | 0, 2 | 2, 0 => true
  | _, _ => false

/-- The 3-vertex complete graph `K₃` on `Fin 3` (`0 = a`, `1 = b`, `2 = c`). -/
def figTriangleGraph : SimpleGraph (Fin 3) := ⊤

/-- The 3-vertex star graph centered at `0` (`a`) on `Fin 3` (`0 = a`, `1 = b`, `2 = c`). -/
def figStarZeroGraph : SimpleGraph (Fin 3) :=
  SimpleGraph.fromRel fun u v ↦ figStarZeroAdj u v = true

private lemma figExample5_step_lemmas :
    localComplement figTriangleGraph 0 = figStarZeroGraph ∧
      localComplement figStarZeroGraph 1 = figStarZeroGraph ∧
      localComplement figStarZeroGraph 2 = figStarZeroGraph ∧
      localComplement figStarZeroGraph 0 = figTriangleGraph := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · ext u v; simp only [localComplement_adj, figTriangleGraph, figStarZeroGraph,
      SimpleGraph.top_adj, SimpleGraph.fromRel_adj]; revert u v; decide
  · ext u v; simp only [localComplement_adj, figStarZeroGraph, SimpleGraph.fromRel_adj]
    revert u v; decide
  · ext u v; simp only [localComplement_adj, figStarZeroGraph, SimpleGraph.fromRel_adj]
    revert u v; decide
  · ext u v; simp only [localComplement_adj, figStarZeroGraph, figTriangleGraph,
      SimpleGraph.top_adj, SimpleGraph.fromRel_adj]; revert u v; decide

/-- Step-by-step verification of all intermediate graphs along the word `abca = [0, 1, 2, 0]`
starting from the triangle `figTriangleGraph`: `G_a`, `(G_a)_b`, and `(G_{ab})_c` all equal
`figStarZeroGraph`, and `(G_{abc})_a` returns to `figTriangleGraph`. -/
theorem figExample5_steps :
    localComplementSeq figTriangleGraph [0] = figStarZeroGraph ∧
      localComplementSeq figTriangleGraph [0, 1] = figStarZeroGraph ∧
      localComplementSeq figTriangleGraph [0, 1, 2] = figStarZeroGraph ∧
      localComplementSeq figTriangleGraph [0, 1, 2, 0] = figTriangleGraph := by
  rcases figExample5_step_lemmas with ⟨hg1, hg2, hg3, hg4⟩
  exact ⟨by simpa using hg1, by simp [hg1, hg2], by simp [hg1, hg2, hg3],
    by simp [hg1, hg2, hg3, hg4]⟩

/-- Full-word verification that local complementation of `figTriangleGraph` along `[0, 1, 2, 0]`
restores `figTriangleGraph`. -/
theorem figExample5_localComplementSeq :
    localComplementSeq figTriangleGraph [0, 1, 2, 0] = figTriangleGraph :=
  figExample5_steps.2.2.2

/-- All-white (`+1`) bicoloration on `Fin 3`. -/
def figAllWhiteColoring : Bicoloration (Fin 3) := fun _ ↦ 1

/-- Bicoloration on `Fin 3` with `0` (`a`) colored `+1` (white) and `1, 2` (`b, c`) colored `-1`
(black). -/
def figWhiteBlackBlackColoring : Bicoloration (Fin 3)
  | 0 => 1
  | 1 => -1
  | _ => -1

/-- All-black (`-1`) bicoloration on `Fin 3`. -/
def figAllBlackColoring : Bicoloration (Fin 3) := fun _ ↦ -1

/-- Initial all-white triangle bicolored graph `B = (K₃, (1, 1, 1))` on `Fin 3`. -/
def figExample8Initial : BicoloredGraph (Fin 3) := ⟨figTriangleGraph, figAllWhiteColoring⟩

private lemma bicolorationStep_eq_fun {G : SimpleGraph (Fin 3)} (β β' : Bicoloration (Fin 3))
    (a : Fin 3) (h0 : bicolorationStep G β a 0 = β' 0) (h1 : bicolorationStep G β a 1 = β' 1)
    (h2 : bicolorationStep G β a 2 = β' 2) :
    bicolorationStep G β a = β' := by
  refine funext fun u ↦ ?_; fin_cases u; exacts [h0, h1, h2]

/-- Step-by-step verification of all four local inversions along `abca = [0, 1, 2, 0]` starting
from `figExample8Initial`:
`B_a = (S_a, (1, -1, -1))`, `(B_a)_b = (S_a, (-1, -1, -1))`, `(B_{ab})_c = (S_a, (1, -1, -1))`,
and `(B_{abc})_a = B`. -/
theorem figExample8_steps :
    figExample8Initial.localInversionSeq [0] =
        ⟨figStarZeroGraph, figWhiteBlackBlackColoring⟩ ∧
      figExample8Initial.localInversionSeq [0, 1] =
        ⟨figStarZeroGraph, figAllBlackColoring⟩ ∧
      figExample8Initial.localInversionSeq [0, 1, 2] =
        ⟨figStarZeroGraph, figWhiteBlackBlackColoring⟩ ∧
      figExample8Initial.localInversionSeq [0, 1, 2, 0] = figExample8Initial := by
  rcases figExample5_step_lemmas with ⟨hg1, hg2, hg3, hg4⟩
  have hstar : ∀ u v : Fin 3, figStarZeroGraph.Adj u v ↔ figStarZeroAdj u v = true := by
    intro u v; simp only [figStarZeroGraph, SimpleGraph.fromRel_adj]; revert u v; decide
  have hs1 : figExample8Initial.localInversionSeq [0] =
      ⟨figStarZeroGraph, figWhiteBlackBlackColoring⟩ := by
    refine BicoloredGraph.ext hg1 ?_
    change bicolorationStep figTriangleGraph figAllWhiteColoring 0 = figWhiteBlackBlackColoring
    refine bicolorationStep_eq_fun _ _ 0 (bicolorationStep_self _ _ 0) ?_ ?_
    · rw [bicolorationStep_of_adj _ (by simp [figTriangleGraph] : figTriangleGraph.Adj 0 1)]; rfl
    · rw [bicolorationStep_of_adj _ (by simp [figTriangleGraph] : figTriangleGraph.Adj 0 2)]; rfl
  have hs2 : figExample8Initial.localInversionSeq [0, 1] =
      ⟨figStarZeroGraph, figAllBlackColoring⟩ := by
    rw [show ([0, 1] : List (Fin 3)) = [0] ++ [1] from rfl, localInversionSeq_concat, hs1]
    exact BicoloredGraph.ext hg2 (bicolorationStep_eq_fun _ _ 1
      (bicolorationStep_of_adj _ ((hstar 1 0).mpr rfl)) (bicolorationStep_self _ _ 1)
      (bicolorationStep_of_not_adj _ (by rw [hstar]; decide)))
  have hs3 : figExample8Initial.localInversionSeq [0, 1, 2] =
      ⟨figStarZeroGraph, figWhiteBlackBlackColoring⟩ := by
    rw [show ([0, 1, 2] : List (Fin 3)) = [0, 1] ++ [2] from rfl, localInversionSeq_concat, hs2]
    refine BicoloredGraph.ext hg3 (bicolorationStep_eq_fun _ _ 2 ?_
      (bicolorationStep_of_not_adj _ (by rw [hstar]; decide)) (bicolorationStep_self _ _ 2))
    rw [bicolorationStep_of_adj _ ((hstar 2 0).mpr rfl)]
    simp [figAllBlackColoring, figWhiteBlackBlackColoring]
  have hs4 : figExample8Initial.localInversionSeq [0, 1, 2, 0] = figExample8Initial := by
    rw [show ([0, 1, 2, 0] : List (Fin 3)) = [0, 1, 2] ++ [0] from rfl,
      localInversionSeq_concat, hs3]
    refine BicoloredGraph.ext hg4 ?_
    refine bicolorationStep_eq_fun _ _ 0 (bicolorationStep_self _ _ 0) ?_ ?_
    · rw [bicolorationStep_of_adj _ ((hstar 0 1).mpr rfl)]
      simp [figWhiteBlackBlackColoring, figExample8Initial, figAllWhiteColoring]
    · rw [bicolorationStep_of_adj _ ((hstar 0 2).mpr rfl)]
      simp [figWhiteBlackBlackColoring, figExample8Initial, figAllWhiteColoring]
  exact ⟨hs1, hs2, hs3, hs4⟩

/-- Full-word verification that local inversion of `figExample8Initial` along `[0, 1, 2, 0]`
restores `figExample8Initial`. -/
theorem figExample8_localInversionSeq :
    figExample8Initial.localInversionSeq [0, 1, 2, 0] = figExample8Initial :=
  figExample8_steps.2.2.2

end TikZBenchmarks

end Papers.arxiv_2510_00149
