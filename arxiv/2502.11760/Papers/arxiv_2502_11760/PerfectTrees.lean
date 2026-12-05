module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Arun J Manattu, Aparna Lakshmanan S, "An
   edge labeling of graphs from Rados partition regularity condition", arXiv:2502.11760,
   https://arxiv.org/abs/2502.11760v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.VertexSpan.PerfectBinaryTree
public import Mathlib.Data.Fin.Tuple.Basic
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.Fintype.Sigma
public import Mathlib.Data.Fintype.Sum
public import Papers.arxiv_2502_11760.BasicResults

import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Ring

/-!
# Perfect $t$-ary Trees and Generalized Glued $t$-ary Trees

Formalizes the canonical perfect $t$-ary tree `perfectTree r t` ($T_{r,t}$) and the $n$-copy
generalized glued $t$-ary tree `gluedTree r t n` ($GT_{r,t}^{(n)}$) from Section 6 of Manattu and
Lakshmanan S (`arXiv:2502.11760v1`), together with base-$t$ word indexing, edge bijections, exact
edge counts, vertex degrees, incident-label formulas, graph isomorphisms to
`SimpleGraph.perfectBinaryTree` and `SimpleGraph.completeBipartiteGraph`, and labeling constructors
used across both binary and ternary tree AR-graph proofs.

## Main declarations

- `Papers.arxiv_2502_11760.wordIndex`, `Papers.arxiv_2502_11760.wordIndex_snoc`: Lexicographic
  base-$t$ index of a word `Fin d → Fin t` in `{0, ..., t ^ d - 1}`.
- `Papers.arxiv_2502_11760.TreeVertex`, `Papers.arxiv_2502_11760.perfectTree`: Vertex carrier
  and simple graph of the perfect $t$-ary tree $T_{r,t}$ of depth `r`.
- `Papers.arxiv_2502_11760.perfectTreeTwoIso`: Graph isomorphism
  `perfectTree r 2 ≃g SimpleGraph.perfectBinaryTree r`.
- `Papers.arxiv_2502_11760.TreeEdgeParam`, `Papers.arxiv_2502_11760.treeEdgeEquiv`,
  `Papers.arxiv_2502_11760.card_edgeFinset_perfectTree`: Canonical edge parametrization and edge
  counts of $T_{r,t}$, $T_{r,2}$, and $T_{r,3}$.
- `Papers.arxiv_2502_11760.mkPerfectTreeLabeling`: Edge-labeling constructor on $T_{r,t}$ with
  incident-label formulas at the root, interior vertices, and leaves.
- `Papers.arxiv_2502_11760.GluedTreeVertex`, `Papers.arxiv_2502_11760.embedCopy`,
  `Papers.arxiv_2502_11760.gluedTree`: Vertex carrier, copy embeddings, and simple graph of the
  generalized glued $t$-ary tree $GT_{r,t}^{(n)}$.
- `Papers.arxiv_2502_11760.gluedEdgeEquiv`, `Papers.arxiv_2502_11760.card_edgeFinset_gluedTree`,
  `Papers.arxiv_2502_11760.gluedTreeOneIso`, `Papers.arxiv_2502_11760.gluedTreeDepthOneIso`,
  `Papers.arxiv_2502_11760.mkGluedTreeLabeling`: Edge parametrization, edge count, single-copy
  and depth-$1$ complete-bipartite isomorphisms, and labeling API for $GT_{r,t}^{(n)}$.

## Source correspondence

- `An_Edge_Labeling_arxiv.tex:380-382`: Definitions of $T_{r,t}$, $GT(r,t)$, and $GT_{r,t}^{(n)}$.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2502_11760

open Finset SimpleGraph

/-! ### Zero-Edge Helper and Base-$t$ Word Indexing -/

/-- Any finite simple graph with zero edges is vacuously an AR-graph. -/
theorem isARGraph_of_card_edgeFinset_eq_zero {V : Type*} (G : SimpleGraph V)
    [Fintype G.edgeSet] (h0 : #G.edgeFinset = 0) : IsARGraph G := by
  have hempty : IsEmpty G.edgeSet := by
    rw [edgeFinset, Set.toFinset_card, Fintype.card_eq_zero_iff] at h0
    exact h0
  rw [isARGraph_def]
  refine ⟨fun e ↦ (hempty.false e).elim, isARLabelingWithBound_def.mpr ?_⟩
  refine ⟨isARLabeling_def.mpr ⟨fun e ↦ (hempty.false e).elim, fun v ↦ isARVertex_def.mpr ?_⟩,
    fun e ↦ (hempty.false e).elim⟩
  intro S T _
  have _ : IsEmpty {e : Sym2 V // e ∈ G.incidenceSet v} :=
    ⟨fun e ↦ hempty.false ⟨e.1, G.incidenceSet_subset v e.2⟩⟩
  exact Subsingleton.elim S T

/-- Base-$t$ lexicographic integer value of a word `w : Fin d → Fin t`, ranging in
`{0, ..., t ^ d - 1}` when `1 ≤ t`. -/
def wordIndex {t : ℕ} : {d : ℕ} → (Fin d → Fin t) → ℕ
  | 0, _ => 0
  | d + 1, w => t * wordIndex (Fin.init w) + (w (Fin.last d)).val

@[simp]
lemma wordIndex_zero {t : ℕ} (w : Fin 0 → Fin t) : wordIndex w = 0 := by
  rfl

lemma wordIndex_succ {t d : ℕ} (w : Fin (d + 1) → Fin t) :
    wordIndex w = t * wordIndex (Fin.init w) + (w (Fin.last d)).val := by
  rfl

@[simp]
lemma wordIndex_snoc {t d : ℕ} (u : Fin d → Fin t) (a : Fin t) :
    wordIndex (Fin.snoc (α := fun _ ↦ Fin t) u a) = t * wordIndex u + a.val := by
  rw [wordIndex_succ, Fin.init_snoc, Fin.snoc_last]

/-- Every word `w : Fin d → Fin t` (`1 ≤ t`) has `wordIndex w < t ^ d`. -/
theorem wordIndex_lt {t : ℕ} (ht : 1 ≤ t) :
    ∀ {d : ℕ} (w : Fin d → Fin t), wordIndex w < t ^ d
  | 0, _ => by simp
  | d + 1, w => by
    rw [wordIndex_succ, pow_succ]
    have hih := wordIndex_lt ht (Fin.init w)
    have hlast := (w (Fin.last d)).isLt
    have hle : wordIndex (Fin.init w) + 1 ≤ t ^ d := Nat.succ_le_of_lt hih
    have hmul : t * (wordIndex (Fin.init w) + 1) ≤ t * t ^ d := Nat.mul_le_mul_left t hle
    have hexp : t * (wordIndex (Fin.init w) + 1) = t * wordIndex (Fin.init w) + t := by ring
    have hcomm : t * t ^ d = t ^ d * t := by ring
    omega

/-- The base-$t$ word index `wordIndex` is injective on `Fin d → Fin t`. -/
theorem wordIndex_injective {t : ℕ} :
    ∀ {d : ℕ}, Function.Injective (@wordIndex t d)
  | 0, w₁, w₂, _ => Subsingleton.elim w₁ w₂
  | d + 1, w₁, w₂, h => by
    rcases Nat.eq_zero_or_pos t with rfl | ht
    · exact Fin.elim0 (w₁ (Fin.last d))
    · rw [wordIndex_succ, wordIndex_succ] at h
      have h1 := (w₁ (Fin.last d)).isLt
      have h2 := (w₂ (Fin.last d)).isLt
      have hd1 : (t * wordIndex (Fin.init w₁) + (w₁ (Fin.last d)).val) / t =
          wordIndex (Fin.init w₁) := by
        rw [Nat.mul_add_div ht, Nat.div_eq_zero_iff.mpr (Or.inr h1), add_zero]
      have hd2 : (t * wordIndex (Fin.init w₂) + (w₂ (Fin.last d)).val) / t =
          wordIndex (Fin.init w₂) := by
        rw [Nat.mul_add_div ht, Nat.div_eq_zero_iff.mpr (Or.inr h2), add_zero]
      have hdiv : wordIndex (Fin.init w₁) = wordIndex (Fin.init w₂) := by
        rw [← hd1, ← hd2, h]
      have hinit : Fin.init w₁ = Fin.init w₂ := wordIndex_injective hdiv
      have hlast : w₁ (Fin.last d) = w₂ (Fin.last d) := by
        apply Fin.ext
        rw [hinit] at h
        omega
      rw [← Fin.snoc_init_self w₁, ← Fin.snoc_init_self w₂, hinit, hlast]

/-! ### Perfect $t$-ary Trees $T_{r,t}$ -/

/-- Vertex type of the perfect $t$-ary tree $T_{r,t}$ of depth `r`: pairs `⟨d, w⟩` consisting of a
depth `d : Fin (r + 1)` and a word `w : Fin d.val → Fin t` specifying the root-to-vertex path. -/
abbrev TreeVertex (r t : ℕ) : Type :=
  Σ d : Fin (r + 1), (Fin d.val → Fin t)

/-- Directed parent-to-child relation in `perfectTree r t`: `v` is a child of `u` if `v` has depth
`u.1.val + 1` and its word restricts to `u.2` on the first `u.1.val` coordinates. -/
def IsTreeChild {r t : ℕ} (u v : TreeVertex r t) : Prop :=
  ∃ h : v.1.val = u.1.val + 1,
    ∀ i : Fin u.1.val, v.2 ⟨i.val, Nat.lt_of_lt_of_eq (Nat.lt_succ_of_lt i.isLt) h.symm⟩ = u.2 i

lemma isTreeChild_def {r t : ℕ} (u v : TreeVertex r t) :
    IsTreeChild u v ↔
      ∃ h : v.1.val = u.1.val + 1,
        ∀ i : Fin u.1.val,
          v.2 ⟨i.val, Nat.lt_of_lt_of_eq (Nat.lt_succ_of_lt i.isLt) h.symm⟩ = u.2 i :=
  Iff.rfl

/-- Decidability of the parent-to-child relation `IsTreeChild`. -/
instance instDecidableRelIsTreeChild (r t : ℕ) : DecidableRel (@IsTreeChild r t) :=
  fun u v ↦ decidable_of_iff _ (isTreeChild_def u v).symm

/-- The perfect $t$-ary tree $T_{r,t}$ of depth `r` and branching factor `t`. -/
def perfectTree (r t : ℕ) : SimpleGraph (TreeVertex r t) where
  Adj u v := IsTreeChild u v ∨ IsTreeChild v u
  symm := ⟨fun _ _ h ↦ h.symm⟩
  loopless := ⟨fun _ h ↦ by rcases h with ⟨h, _⟩ | ⟨h, _⟩ <;> omega⟩

@[simp]
lemma perfectTree_adj {r t : ℕ} (u v : TreeVertex r t) :
    (perfectTree r t).Adj u v ↔ IsTreeChild u v ∨ IsTreeChild v u :=
  Iff.rfl

/-- Decidability of adjacency in `perfectTree r t`. -/
instance instDecidableRelPerfectTreeAdj (r t : ℕ) : DecidableRel (perfectTree r t).Adj :=
  fun u v ↦ decidable_of_iff (IsTreeChild u v ∨ IsTreeChild v u) (perfectTree_adj u v).symm

private lemma treeVertex_eq_of_heq {r t : ℕ} {d₁ d₂ : Fin (r + 1)} {w₁ : Fin d₁.val → Fin t}
    {w₂ : Fin d₂.val → Fin t} (hd : d₁.val = d₂.val)
    (hw : ∀ i : Fin d₁.val, w₁ i = w₂ ⟨i.val, hd ▸ i.isLt⟩) :
    (⟨d₁, w₁⟩ : TreeVertex r t) = ⟨d₂, w₂⟩ := by
  have hd' : d₁ = d₂ := Fin.ext hd
  subst hd'
  congr
  funext i
  exact hw i

/-! ### Graph Isomorphism `perfectTree r 2 ≃g SimpleGraph.perfectBinaryTree r` -/

private def toPerfectBinaryTreeVertex :
    ∀ {r : ℕ}, TreeVertex r 2 → PerfectBinaryTreeVertex r
  | 0, _ => .root
  | r + 1, ⟨d, w⟩ =>
    if hd : d.val = 0 then
      .root
    else
      let d' : Fin (r + 1) := ⟨d.val - 1, by have := d.isLt; omega⟩
      let w' : Fin d'.val → Fin 2 :=
        fun i ↦ w ⟨i.val + 1, by have := i.isLt; dsimp [d'] at this; omega⟩
      if (w ⟨0, Nat.pos_of_ne_zero hd⟩).val = 0 then
        .left (toPerfectBinaryTreeVertex ⟨d', w'⟩)
      else
        .right (toPerfectBinaryTreeVertex ⟨d', w'⟩)

private def ofPerfectBinaryTreeVertex :
    ∀ {r : ℕ}, PerfectBinaryTreeVertex r → TreeVertex r 2
  | _, .root => ⟨0, Fin.elim0⟩
  | _, .left u =>
    ⟨(ofPerfectBinaryTreeVertex u).1.succ,
      Fin.cons (α := fun _ ↦ Fin 2) 0 (ofPerfectBinaryTreeVertex u).2⟩
  | _, .right u =>
    ⟨(ofPerfectBinaryTreeVertex u).1.succ,
      Fin.cons (α := fun _ ↦ Fin 2) 1 (ofPerfectBinaryTreeVertex u).2⟩

private lemma toPerfectBinaryTreeVertex_left_inv :
    ∀ {r : ℕ} (v : TreeVertex r 2),
      ofPerfectBinaryTreeVertex (toPerfectBinaryTreeVertex v) = v
  | 0, ⟨d, w⟩ => by
    have hd0 : d.val = 0 := by have := d.isLt; omega
    exact treeVertex_eq_of_heq hd0.symm fun i ↦ Fin.elim0 i
  | r + 1, ⟨d, w⟩ => by
    by_cases hd : d.val = 0
    · simp only [toPerfectBinaryTreeVertex, hd, ↓reduceDIte, ofPerfectBinaryTreeVertex]
      exact treeVertex_eq_of_heq (by simpa using hd.symm) fun i ↦ Fin.elim0 i
    · let d' : Fin (r + 1) := ⟨d.val - 1, by have := d.isLt; omega⟩
      let w' : Fin d'.val → Fin 2 :=
        fun i ↦ w ⟨i.val + 1, by have := i.isLt; dsimp [d'] at this; omega⟩
      have hih := toPerfectBinaryTreeVertex_left_inv ⟨d', w'⟩
      by_cases hw0 : (w ⟨0, Nat.pos_of_ne_zero hd⟩).val = 0
      · simp only [toPerfectBinaryTreeVertex, hd, ↓reduceDIte, hw0, ↓reduceIte,
          ofPerfectBinaryTreeVertex]
        rw [hih]
        refine treeVertex_eq_of_heq (by dsimp [d']; omega) ?_
        refine Fin.cases ?_ (fun j ↦ ?_)
        · simp only [Fin.val_zero, Fin.cons_zero]
          exact Fin.ext hw0.symm
        · simp only [Fin.cons_succ, w']
          rfl
      · have hw1 : (w ⟨0, Nat.pos_of_ne_zero hd⟩).val = 1 := by
          have := (w ⟨0, Nat.pos_of_ne_zero hd⟩).isLt; omega
        simp only [toPerfectBinaryTreeVertex, hd, ↓reduceDIte, hw0, ↓reduceIte,
          ofPerfectBinaryTreeVertex]
        rw [hih]
        refine treeVertex_eq_of_heq (by dsimp [d']; omega) ?_
        refine Fin.cases ?_ (fun j ↦ ?_)
        · simp only [Fin.val_zero, Fin.cons_zero]
          exact Fin.ext hw1.symm
        · simp only [Fin.cons_succ, w']
          rfl

private lemma toPerfectBinaryTreeVertex_right_inv :
    ∀ {r : ℕ} (x : PerfectBinaryTreeVertex r),
      toPerfectBinaryTreeVertex (ofPerfectBinaryTreeVertex x) = x
  | 0, .root => rfl
  | _ + 1, .root => rfl
  | r + 1, .left u => by
    have hih := toPerfectBinaryTreeVertex_right_inv u
    have hsub : (⟨⟨(ofPerfectBinaryTreeVertex u).1.succ.val - 1,
        by have := (ofPerfectBinaryTreeVertex u).1.succ.isLt; omega⟩,
        fun i ↦ Fin.cons (α := fun _ ↦ Fin 2) 0 (ofPerfectBinaryTreeVertex u).2
          ⟨i.val + 1, by have := i.isLt; dsimp at this; omega⟩⟩ : TreeVertex r 2) =
        ofPerfectBinaryTreeVertex u :=
      treeVertex_eq_of_heq (by dsimp) fun i ↦ rfl
    dsimp only [ofPerfectBinaryTreeVertex, toPerfectBinaryTreeVertex]
    split_ifs with hd h0
    · rw [Fin.val_succ] at hd; omega
    · rw [hsub, hih]
    · exfalso; exact h0 rfl
  | r + 1, .right u => by
    have hih := toPerfectBinaryTreeVertex_right_inv u
    have hsub : (⟨⟨(ofPerfectBinaryTreeVertex u).1.succ.val - 1,
        by have := (ofPerfectBinaryTreeVertex u).1.succ.isLt; omega⟩,
        fun i ↦ Fin.cons (α := fun _ ↦ Fin 2) 1 (ofPerfectBinaryTreeVertex u).2
          ⟨i.val + 1, by have := i.isLt; dsimp at this; omega⟩⟩ : TreeVertex r 2) =
        ofPerfectBinaryTreeVertex u :=
      treeVertex_eq_of_heq (by dsimp) fun i ↦ rfl
    dsimp only [ofPerfectBinaryTreeVertex, toPerfectBinaryTreeVertex]
    split_ifs with hd h1
    · rw [Fin.val_succ] at hd; omega
    · change (1 : ℕ) = 0 at h1; omega
    · rw [hsub, hih]

private lemma isTreeChild_cons_iff {r : ℕ} (b : Fin 2) (u v : TreeVertex r 2) :
    IsTreeChild
      (⟨u.1.succ, Fin.cons (α := fun _ ↦ Fin 2) b u.2⟩ : TreeVertex (r + 1) 2)
      (⟨v.1.succ, Fin.cons (α := fun _ ↦ Fin 2) b v.2⟩ : TreeVertex (r + 1) 2) ↔
      IsTreeChild u v := by
  simp only [isTreeChild_def, Fin.val_succ]
  constructor
  · rintro ⟨h, hw⟩
    refine ⟨by omega, fun i ↦ ?_⟩
    have hi := hw i.succ
    have hidx : (⟨(i.succ).val, Nat.lt_of_lt_of_eq (Nat.lt_succ_of_lt i.succ.isLt) h.symm⟩ :
        Fin (v.1.val + 1)) =
        (⟨i.val, by have := i.isLt; omega⟩ : Fin v.1.val).succ := Fin.ext rfl
    rw [hidx, Fin.cons_succ, Fin.cons_succ] at hi
    exact hi
  · rintro ⟨h, hw⟩
    refine ⟨by omega, fun i ↦ ?_⟩
    refine Fin.cases ?_ (fun j ↦ ?_) i
    · rfl
    · have hidx : (⟨(j.succ).val, _⟩ : Fin (v.1.val + 1)) =
          (⟨j.val, Nat.lt_of_lt_of_eq (Nat.lt_succ_of_lt j.isLt) h.symm⟩ : Fin v.1.val).succ :=
        Fin.ext rfl
      rw [hidx, Fin.cons_succ, Fin.cons_succ]
      exact hw j

private lemma ofPerfectBinaryTreeVertex_adj_root_cons {r : ℕ} (b : Fin 2)
    (v : PerfectBinaryTreeVertex r) :
    (perfectTree (r + 1) 2).Adj (ofPerfectBinaryTreeVertex .root)
      ⟨(ofPerfectBinaryTreeVertex v).1.succ,
        Fin.cons (α := fun _ ↦ Fin 2) b (ofPerfectBinaryTreeVertex v).2⟩ ↔
      v = .root := by
  simp only [ofPerfectBinaryTreeVertex, perfectTree_adj, isTreeChild_def, Fin.val_succ,
    Fin.val_zero]
  constructor
  · rintro (⟨h, _⟩ | ⟨h, _⟩)
    · have hd0 : (ofPerfectBinaryTreeVertex v).1.val = 0 := by omega
      have hv0 : ofPerfectBinaryTreeVertex v = ofPerfectBinaryTreeVertex .root := by
        rcases hv : ofPerfectBinaryTreeVertex v with ⟨d, w⟩
        rw [hv] at hd0
        dsimp at hd0
        exact treeVertex_eq_of_heq hd0 fun i ↦ by exfalso; have := i.isLt; omega
      have := congrArg toPerfectBinaryTreeVertex hv0
      rwa [toPerfectBinaryTreeVertex_right_inv, toPerfectBinaryTreeVertex_right_inv] at this
    · omega
  · rintro rfl
    exact Or.inl ⟨rfl, fun i ↦ Fin.elim0 i⟩

private lemma not_ofPerfectBinaryTreeVertex_adj_diff_cons {r : ℕ} (b₁ b₂ : Fin 2)
    (hb : b₁ ≠ b₂) (u v : PerfectBinaryTreeVertex r) :
    ¬ (perfectTree (r + 1) 2).Adj
      ⟨(ofPerfectBinaryTreeVertex u).1.succ,
        Fin.cons (α := fun _ ↦ Fin 2) b₁ (ofPerfectBinaryTreeVertex u).2⟩
      ⟨(ofPerfectBinaryTreeVertex v).1.succ,
        Fin.cons (α := fun _ ↦ Fin 2) b₂ (ofPerfectBinaryTreeVertex v).2⟩ := by
  simp only [perfectTree_adj, isTreeChild_def, Fin.val_succ]
  rintro (⟨h, hw⟩ | ⟨h, hw⟩)
  · exact hb (hw 0).symm
  · exact hb (hw 0)

private lemma ofPerfectBinaryTreeVertex_adj_iff :
    ∀ {r : ℕ} (x y : PerfectBinaryTreeVertex r),
      (perfectTree r 2).Adj (ofPerfectBinaryTreeVertex x) (ofPerfectBinaryTreeVertex y) ↔
        (perfectBinaryTree r).Adj x y
  | 0, .root, .root => by
    simp [ofPerfectBinaryTreeVertex, perfectTree, IsTreeChild]
  | r + 1, .root, .root => by
    simp [ofPerfectBinaryTreeVertex, perfectTree, IsTreeChild]
  | r + 1, .root, .left v => by
    simp only [perfectBinaryTree_adj_root_iff, SimpleGraph.PerfectBinaryTreeVertex.left.injEq,
      reduceCtorEq, or_false]
    exact ofPerfectBinaryTreeVertex_adj_root_cons 0 v
  | r + 1, .root, .right v => by
    simp only [perfectBinaryTree_adj_root_iff, reduceCtorEq,
      SimpleGraph.PerfectBinaryTreeVertex.right.injEq, false_or]
    exact ofPerfectBinaryTreeVertex_adj_root_cons 1 v
  | r + 1, .left u, .root => by
    rw [(perfectTree (r + 1) 2).adj_comm, (perfectBinaryTree (r + 1)).adj_comm,
      perfectBinaryTree_adj_root_iff]
    simp only [SimpleGraph.PerfectBinaryTreeVertex.left.injEq, reduceCtorEq, or_false]
    exact ofPerfectBinaryTreeVertex_adj_root_cons 0 u
  | r + 1, .right u, .root => by
    rw [(perfectTree (r + 1) 2).adj_comm, (perfectBinaryTree (r + 1)).adj_comm,
      perfectBinaryTree_adj_root_iff]
    simp only [reduceCtorEq, SimpleGraph.PerfectBinaryTreeVertex.right.injEq, false_or]
    exact ofPerfectBinaryTreeVertex_adj_root_cons 1 u
  | r + 1, .left u, .left v => by
    rw [perfectBinaryTree_adj_left_left, ← ofPerfectBinaryTreeVertex_adj_iff u v]
    simp only [ofPerfectBinaryTreeVertex, perfectTree_adj, isTreeChild_cons_iff]
  | r + 1, .right u, .right v => by
    rw [perfectBinaryTree_adj_right_right, ← ofPerfectBinaryTreeVertex_adj_iff u v]
    simp only [ofPerfectBinaryTreeVertex, perfectTree_adj, isTreeChild_cons_iff]
  | r + 1, .left u, .right v => by
    simp only [not_perfectBinaryTree_adj_left_right, iff_false]
    exact not_ofPerfectBinaryTreeVertex_adj_diff_cons 0 1 (by decide) u v
  | r + 1, .right u, .left v => by
    simp only [not_perfectBinaryTree_adj_right_left, iff_false]
    exact not_ofPerfectBinaryTreeVertex_adj_diff_cons 1 0 (by decide) u v

/-- Canonical graph isomorphism between `perfectTree r 2` and
`SimpleGraph.perfectBinaryTree r`. -/
def perfectTreeTwoIso (r : ℕ) : perfectTree r 2 ≃g SimpleGraph.perfectBinaryTree r where
  toFun := toPerfectBinaryTreeVertex
  invFun := ofPerfectBinaryTreeVertex
  left_inv := toPerfectBinaryTreeVertex_left_inv
  right_inv := toPerfectBinaryTreeVertex_right_inv
  map_rel_iff' {u v} := by
    have h := ofPerfectBinaryTreeVertex_adj_iff
      (toPerfectBinaryTreeVertex u) (toPerfectBinaryTreeVertex v)
    rw [toPerfectBinaryTreeVertex_left_inv, toPerfectBinaryTreeVertex_left_inv] at h
    exact h.symm

/-! ### Edge Parametrization, Counts, and Vertex Degrees of $T_{r,t}$ -/

/-- Canonical parameter space for edges of `perfectTree r t`: each edge is uniquely indexed by its
parent's depth `d : Fin r` and its child's word `w : Fin (d.val + 1) → Fin t`. -/
abbrev TreeEdgeParam (r t : ℕ) : Type :=
  Σ d : Fin r, (Fin (d.val + 1) → Fin t)

/-- Parent endpoint (at depth `p.1.val`) of the edge indexed by `p : TreeEdgeParam r t`. -/
def treeEdgeParent {r t : ℕ} (p : TreeEdgeParam r t) : TreeVertex r t :=
  ⟨⟨p.1.val, Nat.lt_succ_of_lt p.1.isLt⟩, fun i ↦ p.2 ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩⟩

/-- Child endpoint (at depth `p.1.val + 1`) of the edge indexed by `p : TreeEdgeParam r t`. -/
def treeEdgeChild {r t : ℕ} (p : TreeEdgeParam r t) : TreeVertex r t :=
  ⟨⟨p.1.val + 1, Nat.succ_lt_succ p.1.isLt⟩, p.2⟩

@[simp]
lemma treeEdgeParent_depth {r t : ℕ} (p : TreeEdgeParam r t) :
    (treeEdgeParent p).1.val = p.1.val := by
  rfl

@[simp]
lemma treeEdgeChild_depth {r t : ℕ} (p : TreeEdgeParam r t) :
    (treeEdgeChild p).1.val = p.1.val + 1 := by
  rfl

lemma isTreeChild_treeEdge {r t : ℕ} (p : TreeEdgeParam r t) :
    IsTreeChild (treeEdgeParent p) (treeEdgeChild p) :=
  ⟨rfl, fun _ ↦ rfl⟩

/-- The edge of `perfectTree r t` associated with `p : TreeEdgeParam r t`. -/
def treeEdge {r t : ℕ} (p : TreeEdgeParam r t) : (perfectTree r t).edgeSet :=
  ⟨s(treeEdgeParent p, treeEdgeChild p), Or.inl (isTreeChild_treeEdge p)⟩

@[simp]
lemma treeEdge_val {r t : ℕ} (p : TreeEdgeParam r t) :
    (treeEdge p).1 = s(treeEdgeParent p, treeEdgeChild p) := by
  rfl

private lemma treeEdgeParam_eq_of_heq {r t : ℕ} {d₁ d₂ : Fin r} {w₁ : Fin (d₁.val + 1) → Fin t}
    {w₂ : Fin (d₂.val + 1) → Fin t} (hd : d₁.val = d₂.val)
    (hw : ∀ i : Fin (d₁.val + 1), w₁ i = w₂ ⟨i.val, hd ▸ i.isLt⟩) :
    (⟨d₁, w₁⟩ : TreeEdgeParam r t) = ⟨d₂, w₂⟩ := by
  have hd' : d₁ = d₂ := Fin.ext hd
  subst hd'
  congr
  funext i
  exact hw i

/-- The edge parametrization `treeEdge` is injective. -/
theorem treeEdge_injective (r t : ℕ) : Function.Injective (@treeEdge r t) := by
  intro p₁ p₂ hp
  have hs := Subtype.mk.inj hp
  rcases Sym2.eq_iff.mp hs with ⟨_, hc⟩ | ⟨hpc, hcp⟩
  · have hd : p₁.1.val = p₂.1.val := by
      have := congrArg (fun v : TreeVertex r t ↦ v.1.val) hc
      dsimp [treeEdgeChild] at this
      omega
    refine treeEdgeParam_eq_of_heq hd fun i ↦ ?_
    have hd' : p₁.1 = p₂.1 := Fin.ext hd
    rcases p₁ with ⟨d₁, w₁⟩
    rcases p₂ with ⟨d₂, w₂⟩
    dsimp at hd'
    subst hd'
    have hw : w₁ = w₂ := Sigma.mk.inj_iff.mp hc |>.2 |> eq_of_heq
    rw [hw]
  · have h1 := congrArg (fun v : TreeVertex r t ↦ v.1.val) hpc
    have h2 := congrArg (fun v : TreeVertex r t ↦ v.1.val) hcp
    dsimp [treeEdgeParent, treeEdgeChild] at h1 h2
    omega

/-- The edge parametrization `treeEdge` is surjective onto `(perfectTree r t).edgeSet`. -/
theorem treeEdge_surjective (r t : ℕ) : Function.Surjective (@treeEdge r t) := by
  rintro ⟨e, he⟩
  induction e using Sym2.inductionOn with
  | hf u v =>
    rcases u with ⟨du, wu⟩
    rcases v with ⟨dv, wv⟩
    rcases he with ⟨h, hw⟩ | ⟨h, hw⟩
    · dsimp at h hw
      have hu_lt : du.val < r := by have := dv.isLt; omega
      let p : TreeEdgeParam r t :=
        ⟨⟨du.val, hu_lt⟩, fun i ↦ wv ⟨i.val, by have := i.isLt; dsimp at this; omega⟩⟩
      refine ⟨p, Subtype.ext ?_⟩
      have hpu : treeEdgeParent p = ⟨du, wu⟩ := treeVertex_eq_of_heq rfl fun i ↦ hw i
      have hpv : treeEdgeChild p = ⟨dv, wv⟩ := treeVertex_eq_of_heq h.symm fun _ ↦ rfl
      simp [treeEdge, hpu, hpv]
    · dsimp at h hw
      have hv_lt : dv.val < r := by have := du.isLt; omega
      let p : TreeEdgeParam r t :=
        ⟨⟨dv.val, hv_lt⟩, fun i ↦ wu ⟨i.val, by have := i.isLt; dsimp at this; omega⟩⟩
      refine ⟨p, Subtype.ext ?_⟩
      have hpv : treeEdgeParent p = ⟨dv, wv⟩ := treeVertex_eq_of_heq rfl fun i ↦ hw i
      have hpu : treeEdgeChild p = ⟨du, wu⟩ := treeVertex_eq_of_heq h.symm fun _ ↦ rfl
      simp [treeEdge, hpv, hpu]

/-- Canonical bijection between `TreeEdgeParam r t` and `(perfectTree r t).edgeSet`. -/
noncomputable def treeEdgeEquiv (r t : ℕ) : TreeEdgeParam r t ≃ (perfectTree r t).edgeSet :=
  Equiv.ofBijective treeEdge ⟨treeEdge_injective r t, treeEdge_surjective r t⟩

@[simp]
lemma treeEdgeEquiv_apply {r t : ℕ} (p : TreeEdgeParam r t) :
    treeEdgeEquiv r t p = treeEdge p := by
  rfl

@[simp]
lemma treeEdgeEquiv_symm_treeEdge {r t : ℕ} (p : TreeEdgeParam r t) :
    (treeEdgeEquiv r t).symm (treeEdge p) = p :=
  (treeEdgeEquiv r t).symm_apply_apply p

/-- Number of edges of the perfect $t$-ary tree $T_{r,t}$: $\sum_{i=0}^{r-1} t^{i+1}$. -/
theorem card_edgeFinset_perfectTree (r t : ℕ) :
    #(perfectTree r t).edgeFinset = ∑ i ∈ range r, t ^ (i + 1) := by
  rw [edgeFinset, Set.toFinset_card, ← Fintype.card_congr (treeEdgeEquiv r t)]
  simp only [TreeEdgeParam, Fintype.card_sigma, Fintype.card_fun, Fintype.card_fin]
  exact Fin.sum_univ_eq_sum_range (fun i ↦ t ^ (i + 1)) r

/-- Number of edges of the perfect binary tree $T_{r,2}$: $2^{r+1} - 2$. -/
@[simp]
theorem card_edgeFinset_perfectTree_two (r : ℕ) :
    #(perfectTree r 2).edgeFinset = 2 ^ (r + 1) - 2 := by
  rw [card_edgeFinset_perfectTree]
  induction r with
  | zero => simp
  | succ m ih =>
    rw [sum_range_succ, ih]
    have hge : 2 ≤ 2 ^ (m + 1) := by
      have : 2 ^ 1 ≤ 2 ^ (m + 1) := Nat.pow_le_pow_right (by omega) (by omega)
      simpa using this
    have hpow : 2 ^ (m + 2) = 2 ^ (m + 1) + 2 ^ (m + 1) := by ring
    omega

/-- Number of edges of the perfect ternary tree $T_{r,3}$: $3 (3^r - 1) / 2$. -/
@[simp]
theorem card_edgeFinset_perfectTree_three (r : ℕ) :
    #(perfectTree r 3).edgeFinset = 3 * (3 ^ r - 1) / 2 := by
  rw [card_edgeFinset_perfectTree]
  induction r with
  | zero => simp
  | succ m ih =>
    rw [sum_range_succ, ih]
    have hge : 1 ≤ 3 ^ m := Nat.one_le_pow m 3 (by omega)
    have heven : 2 ∣ 3 ^ m - 1 := by
      clear ih hge
      induction m with
      | zero => simp
      | succ k ihk =>
        have hk : 1 ≤ 3 ^ k := Nat.one_le_pow k 3 (by omega)
        have hpow3 : 3 ^ (k + 1) = 3 * 3 ^ k := by ring
        have h3 : 3 ^ (k + 1) - 1 = 2 * 3 ^ k + (3 ^ k - 1) := by omega
        rw [h3]
        exact dvd_add (dvd_mul_right 2 _) ihk
    rcases heven with ⟨q, hq⟩
    have hpow : 3 ^ (m + 1) = 3 * 3 ^ m := by ring
    omega

/-- Parent-edge parameter of a non-root vertex `⟨d, u⟩` (`0 < d.val`). -/
def parentEdgeParam {r t : ℕ} {d : Fin (r + 1)} (hd : 0 < d.val) (u : Fin d.val → Fin t) :
    TreeEdgeParam r t :=
  ⟨⟨d.val - 1, by have := d.isLt; omega⟩,
    fun i ↦ u ⟨i.val, by have := i.isLt; dsimp at this; omega⟩⟩

/-- Child-edge parameter connecting `⟨d, u⟩` (`d.val < r`) to its `a`-th child (`a : Fin t`). -/
def childEdgeParam {r t : ℕ} {d : Fin (r + 1)} (hd : d.val < r) (u : Fin d.val → Fin t)
    (a : Fin t) : TreeEdgeParam r t :=
  ⟨⟨d.val, hd⟩, Fin.snoc (α := fun _ ↦ Fin t) u a⟩

/-- Pendant-edge parameter of a leaf word `w : Fin r → Fin t` (`1 ≤ r`). -/
def leafEdgeParam {r t : ℕ} (hr : 1 ≤ r) (w : Fin r → Fin t) : TreeEdgeParam r t :=
  ⟨⟨r - 1, by omega⟩, fun i ↦ w ⟨i.val, by have := i.isLt; dsimp at this; omega⟩⟩

@[simp]
lemma treeEdgeChild_parentEdgeParam {r t : ℕ} {d : Fin (r + 1)} (hd : 0 < d.val)
    (u : Fin d.val → Fin t) :
    treeEdgeChild (parentEdgeParam hd u) = ⟨d, u⟩ :=
  treeVertex_eq_of_heq (by dsimp [parentEdgeParam]; omega) fun _ ↦ rfl

@[simp]
lemma treeEdgeParent_childEdgeParam {r t : ℕ} {d : Fin (r + 1)} (hd : d.val < r)
    (u : Fin d.val → Fin t) (a : Fin t) :
    treeEdgeParent (childEdgeParam hd u a) = ⟨d, u⟩ :=
  treeVertex_eq_of_heq rfl fun i ↦ by
    dsimp [treeEdgeParent, childEdgeParam]
    exact Fin.snoc_castSucc (α := fun _ ↦ Fin t) a u i

@[simp]
lemma treeEdgeChild_leafEdgeParam {r t : ℕ} (hr : 1 ≤ r) (w : Fin r → Fin t) :
    treeEdgeChild (leafEdgeParam hr w) = ⟨⟨r, Nat.lt_succ_self r⟩, w⟩ :=
  treeVertex_eq_of_heq (by dsimp [leafEdgeParam]; omega) fun _ ↦ rfl

private lemma perfectTree_adj_iff_param_mk {r t : ℕ} (d : Fin (r + 1)) (u : Fin d.val → Fin t)
    (w : TreeVertex r t) :
    (perfectTree r t).Adj ⟨d, u⟩ w ↔
      (∃ hd : d.val < r, ∃ a : Fin t, w = treeEdgeChild (childEdgeParam hd u a)) ∨
        (∃ hd : 0 < d.val, w = treeEdgeParent (parentEdgeParam hd u)) := by
  rcases w with ⟨dw, uw⟩
  constructor
  · rintro (⟨h, hw⟩ | ⟨h, hw⟩)
    · left
      dsimp at h hw
      have hd_lt : d.val < r := by have := dw.isLt; omega
      refine ⟨hd_lt, uw ⟨d.val, by omega⟩, treeVertex_eq_of_heq h ?_⟩
      intro j
      have hj : j.val ≤ d.val := by have := j.isLt; omega
      rcases eq_or_lt_of_le hj with hjeq | hjlt
      · dsimp [treeEdgeChild, childEdgeParam]
        have hlast : (⟨j.val, Nat.lt_of_lt_of_eq j.isLt h⟩ : Fin (d.val + 1)) = Fin.last d.val :=
          Fin.ext hjeq
        rw [hlast, Fin.snoc_last]
        congr 1
        exact Fin.ext hjeq
      · dsimp [treeEdgeChild, childEdgeParam]
        have hcs : (⟨j.val, Nat.lt_of_lt_of_eq j.isLt h⟩ : Fin (d.val + 1)) =
            (⟨j.val, hjlt⟩ : Fin d.val).castSucc :=
          Fin.ext rfl
        rw [hcs, Fin.snoc_castSucc, ← hw ⟨j.val, hjlt⟩]
    · right
      dsimp at h hw
      have hd_pos : 0 < d.val := by omega
      exact ⟨hd_pos, treeVertex_eq_of_heq (by dsimp [parentEdgeParam]; omega)
        fun i ↦ (hw i).symm⟩
  · rintro (⟨hd, a, heq⟩ | ⟨hd, heq⟩)
    · left
      rw [heq]
      have hp := isTreeChild_treeEdge (childEdgeParam hd u a)
      rwa [treeEdgeParent_childEdgeParam] at hp
    · right
      rw [heq]
      have hc := isTreeChild_treeEdge (parentEdgeParam hd u)
      rwa [treeEdgeChild_parentEdgeParam] at hc

private lemma childEdgeChild_injective {r t : ℕ} {d : Fin (r + 1)} (hd : d.val < r)
    (u : Fin d.val → Fin t) :
    Function.Injective (fun a : Fin t ↦ treeEdgeChild (childEdgeParam hd u a)) := by
  intro a₁ a₂ h
  have hw : Fin.snoc (α := fun _ ↦ Fin t) u a₁ = Fin.snoc (α := fun _ ↦ Fin t) u a₂ := by
    dsimp [treeEdgeChild, childEdgeParam] at h
    exact Sigma.mk.inj_iff.mp h |>.2 |> eq_of_heq
  have hlast := congrFun hw (Fin.last d.val)
  simpa using hlast

/-- Construct an edge labeling of `perfectTree r t` from a function on `TreeEdgeParam r t`. -/
noncomputable def mkPerfectTreeLabeling {r t : ℕ} (φ : TreeEdgeParam r t → ℕ) :
    (perfectTree r t).EdgeLabeling ℕ :=
  φ ∘ (treeEdgeEquiv r t).symm

@[simp]
lemma mkPerfectTreeLabeling_treeEdge {r t : ℕ} (φ : TreeEdgeParam r t → ℕ)
    (p : TreeEdgeParam r t) :
    mkPerfectTreeLabeling φ (treeEdge p) = φ p := by
  simp [mkPerfectTreeLabeling]

lemma mkPerfectTreeLabeling_injective {r t : ℕ} {φ : TreeEdgeParam r t → ℕ} :
    Function.Injective (mkPerfectTreeLabeling φ) ↔ Function.Injective φ :=
  ⟨fun h _ _ hp ↦ treeEdge_injective r t (h (by simpa using hp)),
    fun h ↦ h.comp (treeEdgeEquiv r t).symm.injective⟩

lemma forall_mkPerfectTreeLabeling_iff {r t : ℕ} {φ : TreeEdgeParam r t → ℕ} {P : ℕ → Prop} :
    (∀ e : (perfectTree r t).edgeSet, P (mkPerfectTreeLabeling φ e)) ↔
      ∀ p : TreeEdgeParam r t, P (φ p) := by
  constructor
  · intro h p
    simpa using h (treeEdge p)
  · intro h e
    obtain ⟨p, rfl⟩ := treeEdge_surjective r t e
    simpa using h p

/-- Incident edge labels at the root (`d.val = 0`) of `perfectTree r t` (`1 ≤ r`). -/
theorem incidentLabelFinset_perfectTree_root {r t : ℕ} (hr : 1 ≤ r)
    (φ : TreeEdgeParam r t → ℕ) {d : Fin (r + 1)} (hd : d.val = 0) (u : Fin d.val → Fin t) :
    incidentLabelFinset (perfectTree r t) (mkPerfectTreeLabeling φ) ⟨d, u⟩ =
      univ.image (fun a : Fin t ↦ φ (childEdgeParam (by omega : d.val < r) u a)) := by
  ext x
  simp only [mem_incidentLabelFinset_iff, mem_image, mem_univ, true_and]
  constructor
  · rintro ⟨w, hw, rfl⟩
    rcases (perfectTree_adj_iff_param_mk d u w).mp hw with ⟨hd_lt, a, rfl⟩ | ⟨hd_pos, _⟩
    · refine ⟨a, ?_⟩
      have he : (⟨s(⟨d, u⟩, treeEdgeChild (childEdgeParam hd_lt u a)), hw⟩ :
          (perfectTree r t).edgeSet) = treeEdge (childEdgeParam hd_lt u a) :=
        Subtype.ext (by simp [treeEdge, treeEdgeParent_childEdgeParam])
      rw [he, mkPerfectTreeLabeling_treeEdge]
    · omega
  · rintro ⟨a, rfl⟩
    have hd_lt : d.val < r := by omega
    have hw : (perfectTree r t).Adj ⟨d, u⟩ (treeEdgeChild (childEdgeParam hd_lt u a)) :=
      (perfectTree_adj_iff_param_mk d u _).mpr (Or.inl ⟨hd_lt, a, rfl⟩)
    refine ⟨treeEdgeChild (childEdgeParam hd_lt u a), hw, ?_⟩
    have he : (⟨s(⟨d, u⟩, treeEdgeChild (childEdgeParam hd_lt u a)), hw⟩ :
        (perfectTree r t).edgeSet) = treeEdge (childEdgeParam hd_lt u a) :=
      Subtype.ext (by simp [treeEdge, treeEdgeParent_childEdgeParam])
    rw [he, mkPerfectTreeLabeling_treeEdge]

/-- Incident edge labels at an interior vertex (`0 < d.val` and `d.val < r`) of
`perfectTree r t`. -/
theorem incidentLabelFinset_perfectTree_interior {r t : ℕ} (φ : TreeEdgeParam r t → ℕ)
    {d : Fin (r + 1)} (hd_pos : 0 < d.val) (hd_lt : d.val < r) (u : Fin d.val → Fin t) :
    incidentLabelFinset (perfectTree r t) (mkPerfectTreeLabeling φ) ⟨d, u⟩ =
      insert (φ (parentEdgeParam hd_pos u))
        (univ.image fun a : Fin t ↦ φ (childEdgeParam hd_lt u a)) := by
  ext x
  simp only [mem_incidentLabelFinset_iff, mem_insert, mem_image, mem_univ, true_and]
  constructor
  · rintro ⟨w, hw, rfl⟩
    rcases (perfectTree_adj_iff_param_mk d u w).mp hw with ⟨_, a, rfl⟩ | ⟨_, rfl⟩
    · right
      refine ⟨a, ?_⟩
      have he : (⟨s(⟨d, u⟩, treeEdgeChild (childEdgeParam hd_lt u a)), hw⟩ :
          (perfectTree r t).edgeSet) = treeEdge (childEdgeParam hd_lt u a) :=
        Subtype.ext (by simp [treeEdge, treeEdgeParent_childEdgeParam])
      rw [he, mkPerfectTreeLabeling_treeEdge]
    · left
      have he : (⟨s(⟨d, u⟩, treeEdgeParent (parentEdgeParam hd_pos u)), hw⟩ :
          (perfectTree r t).edgeSet) = treeEdge (parentEdgeParam hd_pos u) :=
        Subtype.ext (by
          rw [treeEdge_val, treeEdgeChild_parentEdgeParam]
          exact Sym2.eq_swap)
      rw [he, mkPerfectTreeLabeling_treeEdge]
  · rintro (rfl | ⟨a, rfl⟩)
    · have hw : (perfectTree r t).Adj ⟨d, u⟩ (treeEdgeParent (parentEdgeParam hd_pos u)) :=
        (perfectTree_adj_iff_param_mk d u _).mpr (Or.inr ⟨hd_pos, rfl⟩)
      refine ⟨treeEdgeParent (parentEdgeParam hd_pos u), hw, ?_⟩
      have he : (⟨s(⟨d, u⟩, treeEdgeParent (parentEdgeParam hd_pos u)), hw⟩ :
          (perfectTree r t).edgeSet) = treeEdge (parentEdgeParam hd_pos u) :=
        Subtype.ext (by
          rw [treeEdge_val, treeEdgeChild_parentEdgeParam]
          exact Sym2.eq_swap)
      rw [he, mkPerfectTreeLabeling_treeEdge]
    · have hw : (perfectTree r t).Adj ⟨d, u⟩ (treeEdgeChild (childEdgeParam hd_lt u a)) :=
        (perfectTree_adj_iff_param_mk d u _).mpr (Or.inl ⟨hd_lt, a, rfl⟩)
      refine ⟨treeEdgeChild (childEdgeParam hd_lt u a), hw, ?_⟩
      have he : (⟨s(⟨d, u⟩, treeEdgeChild (childEdgeParam hd_lt u a)), hw⟩ :
          (perfectTree r t).edgeSet) = treeEdge (childEdgeParam hd_lt u a) :=
        Subtype.ext (by simp [treeEdge, treeEdgeParent_childEdgeParam])
      rw [he, mkPerfectTreeLabeling_treeEdge]

/-- Incident edge label at a leaf (`d.val = r`, `1 ≤ r`) of `perfectTree r t`. -/
theorem incidentLabelFinset_perfectTree_leaf {r t : ℕ} (hr : 1 ≤ r)
    (φ : TreeEdgeParam r t → ℕ) {d : Fin (r + 1)} (hd : d.val = r) (u : Fin d.val → Fin t) :
    incidentLabelFinset (perfectTree r t) (mkPerfectTreeLabeling φ) ⟨d, u⟩ =
      {φ (parentEdgeParam (by omega : 0 < d.val) u)} := by
  ext x
  simp only [mem_incidentLabelFinset_iff, mem_singleton]
  constructor
  · rintro ⟨w, hw, rfl⟩
    rcases (perfectTree_adj_iff_param_mk d u w).mp hw with ⟨hd_lt, _, _⟩ | ⟨hd_pos, rfl⟩
    · omega
    · have he : (⟨s(⟨d, u⟩, treeEdgeParent (parentEdgeParam hd_pos u)), hw⟩ :
          (perfectTree r t).edgeSet) = treeEdge (parentEdgeParam hd_pos u) :=
        Subtype.ext (by
          rw [treeEdge_val, treeEdgeChild_parentEdgeParam]
          exact Sym2.eq_swap)
      rw [he, mkPerfectTreeLabeling_treeEdge]
  · rintro rfl
    have hd_pos : 0 < d.val := by omega
    have hw : (perfectTree r t).Adj ⟨d, u⟩ (treeEdgeParent (parentEdgeParam hd_pos u)) :=
      (perfectTree_adj_iff_param_mk d u _).mpr (Or.inr ⟨hd_pos, rfl⟩)
    refine ⟨treeEdgeParent (parentEdgeParam hd_pos u), hw, ?_⟩
    have he : (⟨s(⟨d, u⟩, treeEdgeParent (parentEdgeParam hd_pos u)), hw⟩ :
        (perfectTree r t).edgeSet) = treeEdge (parentEdgeParam hd_pos u) :=
      Subtype.ext (by
        rw [treeEdge_val, treeEdgeChild_parentEdgeParam]
        exact Sym2.eq_swap)
    rw [he, mkPerfectTreeLabeling_treeEdge]

/-- Degree of the root (`d.val = 0`) in `perfectTree r t` for `1 ≤ r`. -/
theorem degree_perfectTree_root {r t : ℕ} (hr : 1 ≤ r) {d : Fin (r + 1)} (hd : d.val = 0)
    (u : Fin d.val → Fin t) :
    (perfectTree r t).degree ⟨d, u⟩ = t := by
  have hd_lt : d.val < r := by omega
  have hnb : (perfectTree r t).neighborFinset ⟨d, u⟩ =
      univ.image (fun a : Fin t ↦ treeEdgeChild (childEdgeParam hd_lt u a)) := by
    ext w
    rw [mem_neighborFinset, perfectTree_adj_iff_param_mk]
    simp only [mem_image, mem_univ, true_and]
    constructor
    · rintro (⟨_, a, rfl⟩ | ⟨hp, _⟩)
      · exact ⟨a, rfl⟩
      · omega
    · rintro ⟨a, rfl⟩
      exact Or.inl ⟨hd_lt, a, rfl⟩
  rw [← card_neighborFinset_eq_degree, hnb,
    card_image_of_injective _ (childEdgeChild_injective hd_lt u), card_univ, Fintype.card_fin]

/-- Degree of an interior vertex (`0 < d.val` and `d.val < r`) in `perfectTree r t`. -/
theorem degree_perfectTree_interior {r t : ℕ} {d : Fin (r + 1)} (hd_pos : 0 < d.val)
    (hd_lt : d.val < r) (u : Fin d.val → Fin t) :
    (perfectTree r t).degree ⟨d, u⟩ = t + 1 := by
  have hnb : (perfectTree r t).neighborFinset ⟨d, u⟩ =
      insert (treeEdgeParent (parentEdgeParam hd_pos u))
        (univ.image fun a : Fin t ↦ treeEdgeChild (childEdgeParam hd_lt u a)) := by
    ext w
    rw [mem_neighborFinset, perfectTree_adj_iff_param_mk]
    simp only [mem_insert, mem_image, mem_univ, true_and]
    constructor
    · rintro (⟨_, a, rfl⟩ | ⟨_, rfl⟩)
      · exact Or.inr ⟨a, rfl⟩
      · exact Or.inl rfl
    · rintro (rfl | ⟨a, rfl⟩)
      · exact Or.inr ⟨hd_pos, rfl⟩
      · exact Or.inl ⟨hd_lt, a, rfl⟩
  have hnotMem : treeEdgeParent (parentEdgeParam hd_pos u) ∉
      univ.image (fun a : Fin t ↦ treeEdgeChild (childEdgeParam hd_lt u a)) := by
    simp only [mem_image, mem_univ, true_and]
    rintro ⟨a, ha⟩
    have hdep := congrArg (fun v : TreeVertex r t ↦ v.1.val) ha
    dsimp [treeEdgeChild, treeEdgeParent, childEdgeParam, parentEdgeParam] at hdep
    omega
  rw [← card_neighborFinset_eq_degree, hnb, card_insert_of_notMem hnotMem,
    card_image_of_injective _ (childEdgeChild_injective hd_lt u), card_univ, Fintype.card_fin,
    add_comm]

/-- Degree of a leaf (`d.val = r`, `1 ≤ r`) in `perfectTree r t`. -/
theorem degree_perfectTree_leaf {r t : ℕ} (hr : 1 ≤ r) {d : Fin (r + 1)} (hd : d.val = r)
    (u : Fin d.val → Fin t) :
    (perfectTree r t).degree ⟨d, u⟩ = 1 := by
  have hd_pos : 0 < d.val := by omega
  have hnb : (perfectTree r t).neighborFinset ⟨d, u⟩ =
      {treeEdgeParent (parentEdgeParam hd_pos u)} := by
    ext w
    rw [mem_neighborFinset, perfectTree_adj_iff_param_mk, mem_singleton]
    constructor
    · rintro (⟨hlt, _⟩ | ⟨_, rfl⟩)
      · omega
      · rfl
    · rintro rfl
      exact Or.inr ⟨hd_pos, rfl⟩
  rw [← card_neighborFinset_eq_degree, hnb, card_singleton]

/-! ### Generalized Glued $t$-ary Trees $GT_{r,t}^{(n)}$ -/

/-- Vertex type of the generalized glued $t$-ary tree $GT_{r,t}^{(n)}$: `Sum.inl (c, ⟨d, u⟩)`
indexes non-leaf vertices (`d < r`) in copy `c : Fin n`, while `Sum.inr w` (`w : Fin r → Fin t`)
indexes the shared quasi-leaves obtained by identifying the leaves across all `n` copies. -/
abbrev GluedTreeVertex (r t n : ℕ) : Type :=
  (Fin n × (Σ d : Fin r, (Fin d.val → Fin t))) ⊕ (Fin r → Fin t)

/-- Embedding of copy `c : Fin n` of `TreeVertex r t` into `GluedTreeVertex r t n`. -/
def embedCopy {r t n : ℕ} (c : Fin n) (v : TreeVertex r t) : GluedTreeVertex r t n :=
  if h : v.1.val < r then
    Sum.inl (c, ⟨⟨v.1.val, h⟩, v.2⟩)
  else
    Sum.inr fun i ↦ v.2 ⟨i.val, by have := i.isLt; omega⟩

lemma embedCopy_of_lt {r t n : ℕ} (c : Fin n) {d : Fin (r + 1)} (hd : d.val < r)
    (u : Fin d.val → Fin t) :
    embedCopy c ⟨d, u⟩ = Sum.inl (c, ⟨⟨d.val, hd⟩, u⟩) := by
  simp [embedCopy, hd]

@[simp]
lemma embedCopy_leaf {r t n : ℕ} (c : Fin n) (w : Fin r → Fin t) :
    embedCopy c ⟨⟨r, Nat.lt_succ_self r⟩, w⟩ = Sum.inr w := by
  simp [embedCopy]

/-- Each copy embedding `embedCopy c` is injective on `TreeVertex r t`. -/
theorem embedCopy_injective {r t n : ℕ} (c : Fin n) :
    Function.Injective (embedCopy c : TreeVertex r t → GluedTreeVertex r t n) := by
  rintro ⟨d₁, u₁⟩ ⟨d₂, u₂⟩ h
  by_cases h1 : d₁.val < r
  · rw [embedCopy_of_lt c h1 u₁] at h
    by_cases h2 : d₂.val < r
    · rw [embedCopy_of_lt c h2 u₂] at h
      injection h with hprod
      rcases Prod.mk.inj hprod with ⟨_, hsig⟩
      have hd : d₁.val = d₂.val :=
        congrArg (fun x : Σ d : Fin r, (Fin d.val → Fin t) ↦ x.1.val) hsig
      have hd' : d₁ = d₂ := Fin.ext hd
      subst hd'
      have hu : u₁ = u₂ := Sigma.mk.inj_iff.mp hsig |>.2 |> eq_of_heq
      rw [hu]
    · simp [embedCopy, h2] at h
  · by_cases h2 : d₂.val < r
    · rw [embedCopy_of_lt c h2 u₂] at h
      simp [embedCopy, h1] at h
    · have h1r : d₁.val = r := by have := d₁.isLt; omega
      have h2r : d₂.val = r := by have := d₂.isLt; omega
      have hinr : (Sum.inr (fun i : Fin r ↦ u₁ ⟨i.val, by have := i.isLt; omega⟩) :
          GluedTreeVertex r t n) =
          Sum.inr (fun i : Fin r ↦ u₂ ⟨i.val, by have := i.isLt; omega⟩) := by
        simpa [embedCopy, h1, h2] using h
      injection hinr with hfun
      refine treeVertex_eq_of_heq (h1r.trans h2r.symm) fun i ↦ ?_
      have hi := congrFun hfun ⟨i.val, by have := i.isLt; omega⟩
      simpa using hi

/-- The $n$-th generalized glued $t$-ary tree $GT_{r,t}^{(n)}$ of depth `r`, formed from `n` copies
of $T_{r,t}$ by identifying corresponding leaves. -/
def gluedTree (r t n : ℕ) : SimpleGraph (GluedTreeVertex r t n) where
  Adj x y := ∃ c : Fin n, ∃ u v : TreeVertex r t,
    (perfectTree r t).Adj u v ∧ embedCopy c u = x ∧ embedCopy c v = y
  symm := ⟨fun _ _ ⟨c, u, v, huv, hux, hvy⟩ ↦ ⟨c, v, u, huv.symm, hvy, hux⟩⟩
  loopless := ⟨fun _ ⟨c, _, _, huv, hux, hvx⟩ ↦
    (perfectTree r t).ne_of_adj huv (embedCopy_injective c (hux.trans hvx.symm))⟩

@[simp]
lemma gluedTree_adj {r t n : ℕ} (x y : GluedTreeVertex r t n) :
    (gluedTree r t n).Adj x y ↔
      ∃ c : Fin n, ∃ u v : TreeVertex r t,
        (perfectTree r t).Adj u v ∧ embedCopy c u = x ∧ embedCopy c v = y :=
  Iff.rfl

/-- Decidability of adjacency in `gluedTree r t n`. -/
instance instDecidableRelGluedTreeAdj (r t n : ℕ) : DecidableRel (gluedTree r t n).Adj := by
  intro x y
  rw [gluedTree_adj]
  exact @Fintype.decidableExistsFintype (Fin n) _
    (fun c ↦ @Fintype.decidableExistsFintype (TreeVertex r t) _
      (fun u ↦ @Fintype.decidableExistsFintype (TreeVertex r t) _
        (fun _ ↦ instDecidableAnd) inferInstance) inferInstance) inferInstance

/-- Graph homomorphism embedding copy `c : Fin n` of `perfectTree r t` into `gluedTree r t n`. -/
def embedCopyHom {r t n : ℕ} (c : Fin n) : perfectTree r t →g gluedTree r t n where
  toFun := embedCopy c
  map_rel' huv := ⟨c, _, _, huv, rfl, rfl⟩

@[simp]
lemma embedCopyHom_apply {r t n : ℕ} (c : Fin n) (v : TreeVertex r t) :
    embedCopyHom c v = embedCopy c v := by
  rfl

/-- The edge of `gluedTree r t n` in copy `c : Fin n` corresponding to `p : TreeEdgeParam r t`. -/
def gluedEdge {r t n : ℕ} (cp : Fin n × TreeEdgeParam r t) : (gluedTree r t n).edgeSet :=
  ⟨s(embedCopy cp.1 (treeEdgeParent cp.2), embedCopy cp.1 (treeEdgeChild cp.2)),
    ⟨cp.1, treeEdgeParent cp.2, treeEdgeChild cp.2, Or.inl (isTreeChild_treeEdge cp.2), rfl, rfl⟩⟩

@[simp]
lemma gluedEdge_val {r t n : ℕ} (cp : Fin n × TreeEdgeParam r t) :
    (gluedEdge cp).1 =
      s(embedCopy cp.1 (treeEdgeParent cp.2), embedCopy cp.1 (treeEdgeChild cp.2)) := by
  rfl

private lemma embedCopy_treeEdgeParent {r t n : ℕ} (c : Fin n) (p : TreeEdgeParam r t) :
    embedCopy c (treeEdgeParent p) =
      Sum.inl (c, ⟨p.1, fun i ↦ p.2 ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩⟩) := by
  simp [embedCopy, treeEdgeParent, p.1.isLt]

/-- The glued-edge parametrization `gluedEdge` is injective. -/
theorem gluedEdge_injective (r t n : ℕ) : Function.Injective (@gluedEdge r t n) := by
  rintro ⟨c₁, p₁⟩ ⟨c₂, p₂⟩ h
  have hs := Subtype.mk.inj h
  rcases Sym2.eq_iff.mp hs with ⟨hp, hc⟩ | ⟨hpc, hcp⟩
  · have hc_eq : c₁ = c₂ := by
      rw [embedCopy_treeEdgeParent, embedCopy_treeEdgeParent] at hp
      injection hp with hprod
      exact (Prod.mk.inj hprod).1
    subst hc_eq
    have hp_eq : treeEdgeParent p₁ = treeEdgeParent p₂ := embedCopy_injective c₁ hp
    have hc_eq' : treeEdgeChild p₁ = treeEdgeChild p₂ := embedCopy_injective c₁ hc
    have he : treeEdge p₁ = treeEdge p₂ := Subtype.ext (by simp [treeEdge, hp_eq, hc_eq'])
    rw [treeEdge_injective r t he]
  · exfalso
    rw [embedCopy_treeEdgeParent] at hpc hcp
    by_cases hlt₂ : p₂.1.val + 1 < r
    · rw [show embedCopy c₂ (treeEdgeChild p₂) = Sum.inl (c₂, ⟨⟨p₂.1.val + 1, hlt₂⟩, p₂.2⟩) by
        simp [embedCopy, treeEdgeChild, hlt₂]] at hpc
      by_cases hlt₁ : p₁.1.val + 1 < r
      · rw [show embedCopy c₁ (treeEdgeChild p₁) = Sum.inl (c₁, ⟨⟨p₁.1.val + 1, hlt₁⟩, p₁.2⟩) by
          simp [embedCopy, treeEdgeChild, hlt₁]] at hcp
        injection hpc with hp₁
        injection hcp with hp₂
        have hd₁ :=
          congrArg (fun x : Σ d : Fin r, (Fin d.val → Fin t) ↦ x.1.val) (Prod.mk.inj hp₁).2
        have hd₂ :=
          congrArg (fun x : Σ d : Fin r, (Fin d.val → Fin t) ↦ x.1.val) (Prod.mk.inj hp₂).2
        dsimp at hd₁ hd₂
        omega
      · simp [embedCopy, treeEdgeChild, hlt₁] at hcp
    · simp [embedCopy, treeEdgeChild, hlt₂] at hpc

/-- The glued-edge parametrization `gluedEdge` is surjective onto `(gluedTree r t n).edgeSet`. -/
theorem gluedEdge_surjective (r t n : ℕ) : Function.Surjective (@gluedEdge r t n) := by
  rintro ⟨e, he⟩
  induction e using Sym2.inductionOn with
  | hf x y =>
    obtain ⟨c, u, v, huv, hux, hvy⟩ := he
    obtain ⟨p, hp⟩ := treeEdge_surjective r t ⟨s(u, v), huv⟩
    refine ⟨(c, p), Subtype.ext ?_⟩
    have hs : s(treeEdgeParent p, treeEdgeChild p) = s(u, v) := Subtype.mk.inj hp
    have hmap := congrArg (Sym2.map (embedCopy c)) hs
    simpa [gluedEdge, hux, hvy] using hmap

/-- Canonical bijection between `Fin n × TreeEdgeParam r t` and `(gluedTree r t n).edgeSet`. -/
noncomputable def gluedEdgeEquiv (r t n : ℕ) :
    Fin n × TreeEdgeParam r t ≃ (gluedTree r t n).edgeSet :=
  Equiv.ofBijective gluedEdge ⟨gluedEdge_injective r t n, gluedEdge_surjective r t n⟩

@[simp]
lemma gluedEdgeEquiv_apply {r t n : ℕ} (cp : Fin n × TreeEdgeParam r t) :
    gluedEdgeEquiv r t n cp = gluedEdge cp := by
  rfl

@[simp]
lemma gluedEdgeEquiv_symm_gluedEdge {r t n : ℕ} (cp : Fin n × TreeEdgeParam r t) :
    (gluedEdgeEquiv r t n).symm (gluedEdge cp) = cp :=
  (gluedEdgeEquiv r t n).symm_apply_apply cp

/-- Number of edges of $GT_{r,t}^{(n)}$: `n * #(perfectTree r t).edgeFinset`. -/
@[simp]
theorem card_edgeFinset_gluedTree (r t n : ℕ) :
    #(gluedTree r t n).edgeFinset = n * #(perfectTree r t).edgeFinset := by
  simp only [edgeFinset, Set.toFinset_card]
  rw [← Fintype.card_congr (gluedEdgeEquiv r t n), Fintype.card_prod, Fintype.card_fin,
    Fintype.card_congr (treeEdgeEquiv r t)]

/-- When `n = 1`, `gluedTree r t 1` is canonically isomorphic to `perfectTree r t`. -/
def gluedTreeOneIso (r t : ℕ) : gluedTree r t 1 ≃g perfectTree r t where
  toFun
    | Sum.inl (_, ⟨d, u⟩) => ⟨⟨d.val, Nat.lt_succ_of_lt d.isLt⟩, u⟩
    | Sum.inr w => ⟨⟨r, Nat.lt_succ_self r⟩, w⟩
  invFun := embedCopy 0
  left_inv x := by
    rcases x with ⟨c, ⟨d, u⟩⟩ | w
    · rw [Fin.eq_zero c]
      simp [embedCopy, d.isLt]
    · simp
  right_inv v := by
    rcases v with ⟨d, u⟩
    by_cases hd : d.val < r
    · simp [embedCopy, hd]
    · have hdr : d.val = r := by have := d.isLt; omega
      simp only [embedCopy, hd, ↓reduceDIte]
      exact treeVertex_eq_of_heq hdr.symm fun _ ↦ rfl
  map_rel_iff' {x y} := by
    constructor
    · intro hxy
      refine ⟨0, _, _, hxy, ?_, ?_⟩
      · rcases x with ⟨c, ⟨d, u⟩⟩ | w
        · rw [Fin.eq_zero c]; simp [embedCopy, d.isLt]
        · simp
      · rcases y with ⟨c, ⟨d, u⟩⟩ | w
        · rw [Fin.eq_zero c]; simp [embedCopy, d.isLt]
        · simp
    · rintro ⟨c, u, v, huv, rfl, rfl⟩
      rw [Fin.eq_zero c]
      suffices hleft : ∀ z : TreeVertex r t,
          (match embedCopy (0 : Fin 1) z with
          | Sum.inl (_, ⟨d, u⟩) => (⟨⟨d.val, Nat.lt_succ_of_lt d.isLt⟩, u⟩ : TreeVertex r t)
          | Sum.inr w => ⟨⟨r, Nat.lt_succ_self r⟩, w⟩) = z by
        simpa [hleft u, hleft v] using huv
      rintro ⟨d, u⟩
      by_cases hd : d.val < r
      · simp [embedCopy, hd]
      · have hdr : d.val = r := by have := d.isLt; omega
        simp only [embedCopy, hd, ↓reduceDIte]
        exact treeVertex_eq_of_heq hdr.symm fun _ ↦ rfl

private def gluedDepthOneToBip {t n : ℕ} : GluedTreeVertex 1 t n → Fin n ⊕ Fin t
  | Sum.inl (c, _) => Sum.inl c
  | Sum.inr w => Sum.inr (w 0)

private def gluedDepthOneOfBip {t n : ℕ} : Fin n ⊕ Fin t → GluedTreeVertex 1 t n
  | Sum.inl c => Sum.inl (c, ⟨0, Fin.elim0⟩)
  | Sum.inr a => Sum.inr fun _ ↦ a

private lemma gluedDepthOneToBip_adj_iff {t n : ℕ} (x y : GluedTreeVertex 1 t n) :
    (completeBipartiteGraph (Fin n) (Fin t)).Adj (gluedDepthOneToBip x) (gluedDepthOneToBip y) ↔
      (gluedTree 1 t n).Adj x y := by
  rcases x with ⟨c₁, ⟨d₁, u₁⟩⟩ | w₁ <;> rcases y with ⟨c₂, ⟨d₂, u₂⟩⟩ | w₂
  · have hlhs : ¬ (completeBipartiteGraph (Fin n) (Fin t)).Adj
        (gluedDepthOneToBip (Sum.inl (c₁, ⟨d₁, u₁⟩)))
        (gluedDepthOneToBip (Sum.inl (c₂, ⟨d₂, u₂⟩))) := by
      simp [gluedDepthOneToBip]
    refine iff_of_false hlhs ?_
    rw [gluedTree_adj]
    rintro ⟨c, ⟨da, ua⟩, ⟨db, ub⟩, hab, ha, hb⟩
    have hda : da.val = 0 := by
      by_cases hlt : da.val < 1
      · omega
      · simp [embedCopy, hlt] at ha
    have hdb : db.val = 0 := by
      by_cases hlt : db.val < 1
      · omega
      · simp [embedCopy, hlt] at hb
    rcases hab with ⟨h, _⟩ | ⟨h, _⟩ <;> (dsimp at h; omega)
  · have hlhs : (completeBipartiteGraph (Fin n) (Fin t)).Adj
        (gluedDepthOneToBip (Sum.inl (c₁, ⟨d₁, u₁⟩)))
        (gluedDepthOneToBip (Sum.inr w₂)) := by
      simp [gluedDepthOneToBip]
    refine iff_of_true hlhs ?_
    rw [gluedTree_adj]
    have hd₁ : d₁ = 0 := Fin.eq_zero d₁
    subst hd₁
    have hu₁ : u₁ = Fin.elim0 := funext fun i ↦ Fin.elim0 i
    subst hu₁
    refine ⟨c₁, ⟨0, Fin.elim0⟩, ⟨1, w₂⟩, Or.inl ⟨rfl, fun i ↦ Fin.elim0 i⟩, ?_, ?_⟩
    · simp [embedCopy]
    · exact embedCopy_leaf c₁ w₂
  · have hlhs : (completeBipartiteGraph (Fin n) (Fin t)).Adj
        (gluedDepthOneToBip (Sum.inr w₁))
        (gluedDepthOneToBip (Sum.inl (c₂, ⟨d₂, u₂⟩))) := by
      simp [gluedDepthOneToBip]
    refine iff_of_true hlhs ?_
    rw [gluedTree_adj]
    have hd₂ : d₂ = 0 := Fin.eq_zero d₂
    subst hd₂
    have hu₂ : u₂ = Fin.elim0 := funext fun i ↦ Fin.elim0 i
    subst hu₂
    refine ⟨c₂, ⟨1, w₁⟩, ⟨0, Fin.elim0⟩, Or.inr ⟨rfl, fun i ↦ Fin.elim0 i⟩, ?_, ?_⟩
    · exact embedCopy_leaf c₂ w₁
    · simp [embedCopy]
  · have hlhs : ¬ (completeBipartiteGraph (Fin n) (Fin t)).Adj
        (gluedDepthOneToBip (Sum.inr w₁))
        (gluedDepthOneToBip (Sum.inr w₂)) := by
      simp [gluedDepthOneToBip]
    refine iff_of_false hlhs ?_
    rw [gluedTree_adj]
    rintro ⟨c, ⟨da, ua⟩, ⟨db, ub⟩, hab, ha, hb⟩
    have hda : da.val = 1 := by
      by_cases hlt : da.val < 1
      · simp [embedCopy, hlt] at ha
      · have := da.isLt; omega
    have hdb : db.val = 1 := by
      by_cases hlt : db.val < 1
      · simp [embedCopy, hlt] at hb
      · have := db.isLt; omega
    rcases hab with ⟨h, _⟩ | ⟨h, _⟩ <;> (dsimp at h; omega)

/-- At depth `r = 1`, `gluedTree 1 t n` ($GT_{1,t}^{(n)}$) is canonically isomorphic to the
complete bipartite graph `completeBipartiteGraph (Fin n) (Fin t)`. -/
def gluedTreeDepthOneIso (t n : ℕ) :
    gluedTree 1 t n ≃g completeBipartiteGraph (Fin n) (Fin t) where
  toFun := gluedDepthOneToBip
  invFun := gluedDepthOneOfBip
  left_inv x := by
    rcases x with ⟨c, ⟨d, u⟩⟩ | w
    · have hd0 : d = 0 := Fin.eq_zero d
      subst hd0
      have hu : u = Fin.elim0 := funext fun i ↦ Fin.elim0 i
      rw [hu]
      rfl
    · dsimp [gluedDepthOneToBip, gluedDepthOneOfBip]
      congr 1
      funext i
      rw [Fin.eq_zero i]
  right_inv y := by
    rcases y with c | a <;> rfl
  map_rel_iff' {x y} := gluedDepthOneToBip_adj_iff x y

/-- Construct an edge labeling of `gluedTree r t n` from per-copy functions
`ψ : Fin n → TreeEdgeParam r t → ℕ`. -/
noncomputable def mkGluedTreeLabeling {r t n : ℕ} (ψ : Fin n → TreeEdgeParam r t → ℕ) :
    (gluedTree r t n).EdgeLabeling ℕ :=
  (Function.uncurry ψ) ∘ (gluedEdgeEquiv r t n).symm

@[simp]
lemma mkGluedTreeLabeling_gluedEdge {r t n : ℕ} (ψ : Fin n → TreeEdgeParam r t → ℕ)
    (c : Fin n) (p : TreeEdgeParam r t) :
    mkGluedTreeLabeling ψ (gluedEdge (c, p)) = ψ c p := by
  simp [mkGluedTreeLabeling]

lemma mkGluedTreeLabeling_injective {r t n : ℕ} {ψ : Fin n → TreeEdgeParam r t → ℕ} :
    Function.Injective (mkGluedTreeLabeling ψ) ↔ Function.Injective (Function.uncurry ψ) :=
  ⟨fun h cp₁ cp₂ hp ↦ gluedEdge_injective r t n (h (by
      rcases cp₁ with ⟨c₁, p₁⟩; rcases cp₂ with ⟨c₂, p₂⟩; simpa using hp)),
    fun h ↦ h.comp (gluedEdgeEquiv r t n).symm.injective⟩

lemma forall_mkGluedTreeLabeling_iff {r t n : ℕ} {ψ : Fin n → TreeEdgeParam r t → ℕ}
    {P : ℕ → Prop} :
    (∀ e : (gluedTree r t n).edgeSet, P (mkGluedTreeLabeling ψ e)) ↔
      ∀ c : Fin n, ∀ p : TreeEdgeParam r t, P (ψ c p) := by
  constructor
  · intro h c p
    simpa using h (gluedEdge (c, p))
  · intro h e
    obtain ⟨⟨c, p⟩, rfl⟩ := gluedEdge_surjective r t n e
    simpa using h c p

private lemma gluedTree_adj_inl_iff {r t n : ℕ} (c : Fin n) (d : Fin r) (u : Fin d.val → Fin t)
    (y : GluedTreeVertex r t n) :
    (gluedTree r t n).Adj (Sum.inl (c, ⟨d, u⟩)) y ↔
      ∃ v : TreeVertex r t,
        (perfectTree r t).Adj ⟨⟨d.val, Nat.lt_succ_of_lt d.isLt⟩, u⟩ v ∧ embedCopy c v = y := by
  constructor
  · rintro ⟨c', ⟨d₀, w₀⟩, v₀, huv, hu₀, rfl⟩
    by_cases hlt : d₀.val < r
    · rw [embedCopy_of_lt c' hlt w₀] at hu₀
      injection hu₀ with hprod
      rcases Prod.mk.inj hprod with ⟨rfl, hsig⟩
      have hd : d₀.val = d.val :=
        congrArg (fun x : Σ d : Fin r, (Fin d.val → Fin t) ↦ x.1.val) hsig
      have hu_eq : (⟨d₀, w₀⟩ : TreeVertex r t) = ⟨⟨d.val, Nat.lt_succ_of_lt d.isLt⟩, u⟩ := by
        refine treeVertex_eq_of_heq hd ?_
        have hd' : (⟨d₀.val, hlt⟩ : Fin r) = d := Fin.ext hd
        subst hd'
        have hw : w₀ = u := Sigma.mk.inj_iff.mp hsig |>.2 |> eq_of_heq
        intro i
        rw [hw]
      exact ⟨v₀, hu_eq ▸ huv, rfl⟩
    · simp [embedCopy, hlt] at hu₀
  · rintro ⟨v, huv, rfl⟩
    refine ⟨c, ⟨⟨d.val, Nat.lt_succ_of_lt d.isLt⟩, u⟩, v, huv, ?_, rfl⟩
    simpa using embedCopy_of_lt (n := n) c (d := ⟨d.val, Nat.lt_succ_of_lt d.isLt⟩) d.isLt u

/-- Incident edge labels at a non-leaf vertex `Sum.inl (c, ⟨d, u⟩)` in `gluedTree r t n` coincide
with the incident edge labels at `⟨⟨d.val, _⟩, u⟩` in `perfectTree r t` under `ψ c`. -/
theorem incidentLabelFinset_gluedTree_inl {r t n : ℕ} (ψ : Fin n → TreeEdgeParam r t → ℕ)
    (c : Fin n) (d : Fin r) (u : Fin d.val → Fin t) :
    incidentLabelFinset (gluedTree r t n) (mkGluedTreeLabeling ψ) (Sum.inl (c, ⟨d, u⟩)) =
      incidentLabelFinset (perfectTree r t) (mkPerfectTreeLabeling (ψ c))
        ⟨⟨d.val, Nat.lt_succ_of_lt d.isLt⟩, u⟩ := by
  let u₀ : TreeVertex r t := ⟨⟨d.val, Nat.lt_succ_of_lt d.isLt⟩, u⟩
  have hu₀ : embedCopy c u₀ = Sum.inl (c, ⟨d, u⟩) := by
    simpa [u₀] using embedCopy_of_lt (n := n) c (d := ⟨d.val, Nat.lt_succ_of_lt d.isLt⟩) d.isLt u
  ext x
  simp only [mem_incidentLabelFinset_iff]
  constructor
  · rintro ⟨y, hy, rfl⟩
    obtain ⟨v, huv, rfl⟩ := (gluedTree_adj_inl_iff c d u y).mp hy
    obtain ⟨p, hp⟩ := treeEdge_surjective r t ⟨s(u₀, v), huv⟩
    have hs : s(treeEdgeParent p, treeEdgeChild p) = s(u₀, v) := Subtype.mk.inj hp
    refine ⟨v, huv, ?_⟩
    have he₁ : (⟨s(Sum.inl (c, ⟨d, u⟩), embedCopy c v), hy⟩ : (gluedTree r t n).edgeSet) =
        gluedEdge (c, p) :=
      Subtype.ext (by simpa [gluedEdge, hu₀] using (congrArg (Sym2.map (embedCopy c)) hs).symm)
    have he₂ : (⟨s(u₀, v), huv⟩ : (perfectTree r t).edgeSet) = treeEdge p := hp.symm
    rw [he₁, he₂, mkGluedTreeLabeling_gluedEdge, mkPerfectTreeLabeling_treeEdge]
  · rintro ⟨v, huv, rfl⟩
    obtain ⟨p, hp⟩ := treeEdge_surjective r t ⟨s(u₀, v), huv⟩
    have hs : s(treeEdgeParent p, treeEdgeChild p) = s(u₀, v) := Subtype.mk.inj hp
    have hy : (gluedTree r t n).Adj (Sum.inl (c, ⟨d, u⟩)) (embedCopy c v) :=
      (gluedTree_adj_inl_iff c d u _).mpr ⟨v, huv, rfl⟩
    refine ⟨embedCopy c v, hy, ?_⟩
    have he₁ : (⟨s(Sum.inl (c, ⟨d, u⟩), embedCopy c v), hy⟩ : (gluedTree r t n).edgeSet) =
        gluedEdge (c, p) :=
      Subtype.ext (by simpa [gluedEdge, hu₀] using (congrArg (Sym2.map (embedCopy c)) hs).symm)
    have he₂ : (⟨s(u₀, v), huv⟩ : (perfectTree r t).edgeSet) = treeEdge p := hp.symm
    rw [he₁, he₂, mkGluedTreeLabeling_gluedEdge, mkPerfectTreeLabeling_treeEdge]

/-- Degree of a non-leaf vertex `Sum.inl (c, ⟨d, u⟩)` in `gluedTree r t n` equals the degree of
`⟨⟨d.val, _⟩, u⟩` in `perfectTree r t`. -/
theorem degree_gluedTree_inl {r t n : ℕ} (c : Fin n) (d : Fin r) (u : Fin d.val → Fin t) :
    (gluedTree r t n).degree (Sum.inl (c, ⟨d, u⟩)) =
      (perfectTree r t).degree ⟨⟨d.val, Nat.lt_succ_of_lt d.isLt⟩, u⟩ := by
  have hnb : (gluedTree r t n).neighborFinset (Sum.inl (c, ⟨d, u⟩)) =
      ((perfectTree r t).neighborFinset ⟨⟨d.val, Nat.lt_succ_of_lt d.isLt⟩, u⟩).image
        (embedCopy c) := by
    ext y
    rw [mem_neighborFinset, gluedTree_adj_inl_iff]
    simp only [mem_image, mem_neighborFinset]
  rw [← card_neighborFinset_eq_degree, ← card_neighborFinset_eq_degree, hnb,
    card_image_of_injective _ (embedCopy_injective c)]

private lemma gluedTree_adj_inr_iff {r t n : ℕ} (hr : 1 ≤ r) (w : Fin r → Fin t)
    (y : GluedTreeVertex r t n) :
    (gluedTree r t n).Adj (Sum.inr w) y ↔
      ∃ c : Fin n, y = embedCopy c (treeEdgeParent (leafEdgeParam hr w)) := by
  let leafV : TreeVertex r t := ⟨⟨r, Nat.lt_succ_self r⟩, w⟩
  constructor
  · rintro ⟨c, u, v, huv, hu, rfl⟩
    have hu_eq : u = leafV := by
      apply embedCopy_injective c
      simpa [leafV] using hu
    subst hu_eq
    rcases (perfectTree_adj_iff_param_mk ⟨r, Nat.lt_succ_self r⟩ w v).mp huv with
      ⟨hlt, _⟩ | ⟨hd_pos, rfl⟩
    · dsimp at hlt; omega
    · exact ⟨c, rfl⟩
  · rintro ⟨c, rfl⟩
    refine ⟨c, leafV, treeEdgeParent (leafEdgeParam hr w), ?_, embedCopy_leaf c w, rfl⟩
    right
    have hc := isTreeChild_treeEdge (leafEdgeParam hr w)
    rwa [treeEdgeChild_leafEdgeParam hr w] at hc

/-- Incident edge labels at a quasi-leaf `Sum.inr w` (`1 ≤ r`) in `gluedTree r t n`. -/
theorem incidentLabelFinset_gluedTree_inr {r t n : ℕ} (hr : 1 ≤ r)
    (ψ : Fin n → TreeEdgeParam r t → ℕ) (w : Fin r → Fin t) :
    incidentLabelFinset (gluedTree r t n) (mkGluedTreeLabeling ψ) (Sum.inr w) =
      univ.image (fun c : Fin n ↦ ψ c (leafEdgeParam hr w)) := by
  ext x
  simp only [mem_incidentLabelFinset_iff, mem_image, mem_univ, true_and]
  constructor
  · rintro ⟨y, hy, rfl⟩
    obtain ⟨c, rfl⟩ := (gluedTree_adj_inr_iff hr w y).mp hy
    refine ⟨c, ?_⟩
    have he : (⟨s(Sum.inr w, embedCopy c (treeEdgeParent (leafEdgeParam hr w))), hy⟩ :
        (gluedTree r t n).edgeSet) = gluedEdge (c, leafEdgeParam hr w) :=
      Subtype.ext (by
        rw [gluedEdge_val, treeEdgeChild_leafEdgeParam hr w, embedCopy_leaf]
        exact Sym2.eq_swap)
    rw [he, mkGluedTreeLabeling_gluedEdge]
  · rintro ⟨c, rfl⟩
    have hy : (gluedTree r t n).Adj (Sum.inr w)
        (embedCopy c (treeEdgeParent (leafEdgeParam hr w))) :=
      (gluedTree_adj_inr_iff hr w _).mpr ⟨c, rfl⟩
    refine ⟨embedCopy c (treeEdgeParent (leafEdgeParam hr w)), hy, ?_⟩
    have he : (⟨s(Sum.inr w, embedCopy c (treeEdgeParent (leafEdgeParam hr w))), hy⟩ :
        (gluedTree r t n).edgeSet) = gluedEdge (c, leafEdgeParam hr w) :=
      Subtype.ext (by
        rw [gluedEdge_val, treeEdgeChild_leafEdgeParam hr w, embedCopy_leaf]
        exact Sym2.eq_swap)
    rw [he, mkGluedTreeLabeling_gluedEdge]

/-- Degree of a quasi-leaf `Sum.inr w` (`1 ≤ r`) in `gluedTree r t n` is `n`. -/
theorem degree_gluedTree_inr {r t n : ℕ} (hr : 1 ≤ r) (w : Fin r → Fin t) :
    (gluedTree r t n).degree (Sum.inr w) = n := by
  have hinj : Function.Injective
      (fun c : Fin n ↦ embedCopy c (treeEdgeParent (leafEdgeParam hr w))) := by
    intro c₁ c₂ h
    change embedCopy c₁ (treeEdgeParent (leafEdgeParam hr w)) =
      embedCopy c₂ (treeEdgeParent (leafEdgeParam hr w)) at h
    rw [embedCopy_treeEdgeParent, embedCopy_treeEdgeParent] at h
    injection h with hprod
    exact (Prod.mk.inj hprod).1
  have hnb : (gluedTree r t n).neighborFinset (Sum.inr w) =
      univ.image (fun c : Fin n ↦ embedCopy c (treeEdgeParent (leafEdgeParam hr w))) := by
    ext y
    simp only [mem_neighborFinset, gluedTree_adj_inr_iff hr, mem_image, mem_univ, true_and]
    exact ⟨fun ⟨c, hc⟩ ↦ ⟨c, hc.symm⟩, fun ⟨c, hc⟩ ↦ ⟨c, hc.symm⟩⟩
  rw [← card_neighborFinset_eq_degree, hnb, card_image_of_injective _ hinj, card_univ,
    Fintype.card_fin]

end Papers.arxiv_2502_11760
