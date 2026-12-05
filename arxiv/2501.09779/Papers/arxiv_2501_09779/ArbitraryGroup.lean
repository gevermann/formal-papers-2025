module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: John Haslegrave, "Graphs with given
   automorphism group and large clique number", arXiv:2501.09779,
   https://arxiv.org/abs/2501.09779. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Order.Group.End
public import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected

import Mathlib.Tactic.FinCases

/-!
# Arbitrary-Group and Arbitrary-Cardinality Graph Extension

Constructs, for any group `Γ : Type u` (possibly infinite) and any `n : ℕ`, a connected simple
graph `anchorCliqueGraph Γ n` combining a well-ordered Cayley–anchor graph (with anchors and
pendant paths of lengths `1, …, 5`) and an `n`-clique at `.anchor 0` whose vertices carry distinct
pendant paths of lengths `7, …, n + 6`. When `2 ≤ n`, its automorphism group is canonically
isomorphic to `Γ` (`anchorCliqueAutMulEquiv`), yielding connected graphs of arbitrary cardinality
with any prescribed automorphism group `(G ≃g G)`, a `k`-clique (`¬ H.CliqueFree k`), and
chromatic number at least `k`.

## Main declarations

- `Papers.arxiv_2501_09779.AnchorCliqueVert`: vertex type for the augmented Cayley–anchor graph.
- `Papers.arxiv_2501_09779.anchorCliqueGraph`: the connected simple graph with an `n`-clique.
- `Papers.arxiv_2501_09779.anchorCliqueGraph_connected`,
  `Papers.arxiv_2501_09779.isNClique_clique_anchorCliqueGraph`,
  `Papers.arxiv_2501_09779.not_cliqueFree_anchorCliqueGraph`,
  `Papers.arxiv_2501_09779.natCast_le_chromaticNumber_anchorCliqueGraph`: structural properties.
- `Papers.arxiv_2501_09779.anchorCliqueAutMulEquiv`: canonical group isomorphism
  `Γ ≃* (anchorCliqueGraph Γ n ≃g anchorCliqueGraph Γ n)` for `2 ≤ n`.
- `Papers.arxiv_2501_09779.exists_connected_clique_ge_of_group`,
  `Papers.arxiv_2501_09779.exists_connected_clique_ge_and_autEquiv_of_graph`: arbitrary-group
  and arbitrary-cardinality graph realizations (`arXiv:2501.09779`, Corollary 2 infinite extension).

## Source correspondence

Extends `main.tex` Corollary 2 (line 25) and group realization
(line 29) from finite graphs and groups to arbitrary cardinality via the de Groot–Sabidussi
well-ordered Cayley–anchor construction.

## Formalization Notes

None.
-/

public section

universe u

namespace Papers.arxiv_2501_09779

open SimpleGraph

/-! ### 1. Well-Ordered Cayley–Anchor–Clique Graph -/

/-- Vertex type for `anchorCliqueGraph Γ n`: group elements `vert g`, Cayley arc subdivisions
`arcA g s` and `arcB g s`, well-ordered color/step vertices `color s` and `step s`, anchor
`5`-clique `anchor k` with pendant rigidity tails `btail k j` of length `k + 1`, and an `n`-clique
`clique i` at `anchor 0` with pendant rigidity tails `ctail i j` of length `i + 7`. -/
inductive AnchorCliqueVert (Γ : Type u) (n : ℕ) : Type u
  | vert : Γ → AnchorCliqueVert Γ n
  | arcA : Γ → Γ → AnchorCliqueVert Γ n
  | arcB : Γ → Γ → AnchorCliqueVert Γ n
  | color : Γ → AnchorCliqueVert Γ n
  | step : Γ → AnchorCliqueVert Γ n
  | anchor : Fin 5 → AnchorCliqueVert Γ n
  | btail : (k : Fin 5) → Fin (k.val + 1) → AnchorCliqueVert Γ n
  | clique : Fin n → AnchorCliqueVert Γ n
  | ctail : (i : Fin n) → Fin (i.val + 7) → AnchorCliqueVert Γ n

namespace AnchorCliqueVert

/-- Left-multiplication action of `h : Γ` on `AnchorCliqueVert Γ n`, fixing color, step, anchor,
clique, and tail vertices. -/
@[expose] def leftMul {Γ : Type u} [Mul Γ] {n : ℕ} (h : Γ) :
    AnchorCliqueVert Γ n → AnchorCliqueVert Γ n
  | vert g => vert (h * g)
  | arcA g s => arcA (h * g) s
  | arcB g s => arcB (h * g) s
  | color s => color s
  | step s => step s
  | anchor k => anchor k
  | btail k j => btail k j
  | clique i => clique i
  | ctail i j => ctail i j

end AnchorCliqueVert

/-- Reflexive closure of `WellOrderingRel` on `α`, used to make `.step` and `.color` rigid. -/
@[expose] def acLe {α : Type u} (x y : α) : Prop := WellOrderingRel x y ∨ x = y

@[simp, grind =] lemma acLe_iff {α : Type u} (x y : α) :
    acLe x y ↔ WellOrderingRel x y ∨ x = y := Iff.rfl

private lemma acLe_refl {α : Type u} (x : α) : acLe x x := Or.inr rfl

private lemma acLe_antisymm {α : Type u} {x y : α} (hxy : acLe x y) (hyx : acLe y x) :
    x = y :=
  hxy.elim (fun h₁ ↦ hyx.elim (fun h₂ ↦ False.elim (asymm h₁ h₂)) Eq.symm) id

private lemma acLe_trans {α : Type u} {x y z : α} (hxy : acLe x y) (hyz : acLe y z) :
    acLe x z :=
  hxy.elim (fun h₁ ↦ hyz.elim (fun h₂ ↦ Or.inl (_root_.trans h₁ h₂)) (fun h₂ ↦ h₂ ▸ Or.inl h₁))
    (fun h₁ ↦ h₁ ▸ hyz)

private lemma acLe_iff_forall {α : Type u} (x y : α) :
    acLe x y ↔ ∀ t : α, acLe t x → acLe t y :=
  ⟨fun hxy _ htx ↦ acLe_trans htx hxy, fun h ↦ h x (acLe_refl x)⟩

private lemma eq_of_acLe_equiv {α : Type u} (π : α ≃ α)
    (hπ : ∀ x y : α, acLe x y ↔ acLe (π x) (π y)) (x : α) : π x = x := by
  induction x using WellOrderingRel.isWellOrder.wf.induction with
  | h x ih =>
    rcases trichotomous_of WellOrderingRel (π x) x with hlt | heq | hgt
    · exact False.elim (irrefl x (π.injective (ih (π x) hlt) ▸ hlt))
    · exact heq
    · exfalso
      let z := π.symm x
      rcases (hπ z x).mpr ((π.apply_symm_apply x).symm ▸ Or.inl hgt) with hlt' | heq'
      · exact irrefl z (((π.apply_symm_apply x).symm.trans (ih z hlt')) ▸ hlt')
      · exact irrefl x (((π.apply_symm_apply x).symm.trans (congrArg π heq')).symm ▸ hgt)

/-- Directed skeleton relation on `AnchorCliqueVert Γ n` whose symmetrization defines
`anchorCliqueGraph Γ n`. -/
@[expose] def anchorCliqueRel (Γ : Type u) [Mul Γ] (n : ℕ) :
    AnchorCliqueVert Γ n → AnchorCliqueVert Γ n → Prop
  | .anchor k₁, .anchor k₂ => k₁ ≠ k₂
  | .anchor k, .btail k' j => k = k' ∧ j.val = 0
  | .btail k₁ j₁, .btail k₂ j₂ => k₁ = k₂ ∧ j₁.val + 1 = j₂.val
  | .anchor 0, .vert _ | .anchor 1, .arcA _ _ | .anchor 2, .arcB _ _
  | .anchor 3, .color _ | .anchor 4, .step _ => True
  | .vert g, .arcA g' _ => g = g'
  | .arcA g s, .arcB g' s' => g = g' ∧ s = s'
  | .arcB g s, .vert h => g * s = h
  | .arcA _ s, .color s' => s = s'
  | .step s, .color t => acLe t s
  | .anchor 0, .clique _ => True
  | .clique i, .clique i' => i ≠ i'
  | .clique i, .ctail i' j => i = i' ∧ j.val = 0
  | .ctail i₁ j₁, .ctail i₂ j₂ => i₁ = i₂ ∧ j₁.val + 1 = j₂.val
  | _, _ => False

/-- `anchorCliqueRel` has no loops on any vertex `v`. -/
lemma anchorCliqueRel_irrefl (Γ : Type u) [Mul Γ] (n : ℕ)
    (v : AnchorCliqueVert Γ n) : ¬ anchorCliqueRel Γ n v v := by
  cases v with
  | anchor _ => exact fun h ↦ h rfl
  | btail _ _ => rintro ⟨_, hj⟩; omega
  | clique _ => exact fun h ↦ h rfl
  | ctail _ _ => rintro ⟨_, hj⟩; omega
  | vert _ | arcA _ _ | arcB _ _ | color _ | step _ => exact id

/-- Connected simple graph on `AnchorCliqueVert Γ n` with an explicit `n`-clique and
automorphism group isomorphic to `Γ` whenever `2 ≤ n`. -/
@[expose] def anchorCliqueGraph (Γ : Type u) [Group Γ] (n : ℕ) :
    SimpleGraph (AnchorCliqueVert Γ n) where
  Adj u v := anchorCliqueRel Γ n u v ∨ anchorCliqueRel Γ n v u
  symm := ⟨fun _ _ h ↦ Or.symm h⟩
  loopless := ⟨fun v h ↦ h.elim (anchorCliqueRel_irrefl Γ n v) (anchorCliqueRel_irrefl Γ n v)⟩

/-- Definitional unfolding of `anchorCliqueGraph`. -/
lemma anchorCliqueGraph_def (Γ : Type u) [Group Γ] (n : ℕ) :
    anchorCliqueGraph Γ n =
      { Adj := fun u v ↦ anchorCliqueRel Γ n u v ∨ anchorCliqueRel Γ n v u
        symm := ⟨fun _ _ h ↦ Or.symm h⟩
        loopless := ⟨fun v h ↦ h.elim
          (anchorCliqueRel_irrefl Γ n v) (anchorCliqueRel_irrefl Γ n v)⟩ } := rfl

section AnchorCliqueAPI

variable {Γ : Type u} [Group Γ] {n : ℕ}

@[simp, grind =] lemma anchorCliqueGraph_adj_anchor_anchor (k₁ k₂ : Fin 5) :
    (anchorCliqueGraph Γ n).Adj (.anchor k₁) (.anchor k₂) ↔ k₁ ≠ k₂ := by
  simp [anchorCliqueGraph, anchorCliqueRel, ne_comm]

@[simp, grind =] lemma anchorCliqueGraph_adj_anchor_btail (k k' : Fin 5) (j : Fin (k'.val + 1)) :
    (anchorCliqueGraph Γ n).Adj (.anchor k) (.btail k' j) ↔ k = k' ∧ j.val = 0 := by
  simp [anchorCliqueGraph, anchorCliqueRel]

@[simp, grind =] lemma anchorCliqueGraph_adj_btail_anchor (k : Fin 5) (j : Fin (k.val + 1))
    (k' : Fin 5) :
    (anchorCliqueGraph Γ n).Adj (.btail k j) (.anchor k') ↔ k' = k ∧ j.val = 0 := by
  rw [adj_comm, anchorCliqueGraph_adj_anchor_btail]

@[simp, grind =] lemma anchorCliqueGraph_adj_btail_btail (k₁ : Fin 5) (j₁ : Fin (k₁.val + 1))
    (k₂ : Fin 5) (j₂ : Fin (k₂.val + 1)) :
    (anchorCliqueGraph Γ n).Adj (.btail k₁ j₁) (.btail k₂ j₂) ↔
      (k₁ = k₂ ∧ j₁.val + 1 = j₂.val) ∨ (k₂ = k₁ ∧ j₂.val + 1 = j₁.val) := by
  simp [anchorCliqueGraph, anchorCliqueRel]

@[simp, grind =] lemma anchorCliqueGraph_adj_anchor_vert (k : Fin 5) (g : Γ) :
    (anchorCliqueGraph Γ n).Adj (.anchor k) (.vert g) ↔ k = 0 := by
  fin_cases k <;> simp [anchorCliqueGraph, anchorCliqueRel]

@[simp, grind =] lemma anchorCliqueGraph_adj_anchor_arcA (k : Fin 5) (g s : Γ) :
    (anchorCliqueGraph Γ n).Adj (.anchor k) (.arcA g s) ↔ k = 1 := by
  fin_cases k <;> simp [anchorCliqueGraph, anchorCliqueRel]

@[simp, grind =] lemma anchorCliqueGraph_adj_anchor_arcB (k : Fin 5) (g s : Γ) :
    (anchorCliqueGraph Γ n).Adj (.anchor k) (.arcB g s) ↔ k = 2 := by
  fin_cases k <;> simp [anchorCliqueGraph, anchorCliqueRel]

@[simp, grind =] lemma anchorCliqueGraph_adj_anchor_color (k : Fin 5) (s : Γ) :
    (anchorCliqueGraph Γ n).Adj (.anchor k) (.color s) ↔ k = 3 := by
  fin_cases k <;> simp [anchorCliqueGraph, anchorCliqueRel]

@[simp, grind =] lemma anchorCliqueGraph_adj_anchor_step (k : Fin 5) (s : Γ) :
    (anchorCliqueGraph Γ n).Adj (.anchor k) (.step s) ↔ k = 4 := by
  fin_cases k <;> simp [anchorCliqueGraph, anchorCliqueRel]

@[simp, grind =] lemma anchorCliqueGraph_adj_vert_arcA (g g' s : Γ) :
    (anchorCliqueGraph Γ n).Adj (.vert g) (.arcA g' s) ↔ g = g' := by
  simp [anchorCliqueGraph, anchorCliqueRel]

@[simp, grind =] lemma anchorCliqueGraph_adj_arcA_arcB (g s g' s' : Γ) :
    (anchorCliqueGraph Γ n).Adj (.arcA g s) (.arcB g' s') ↔ g = g' ∧ s = s' := by
  simp [anchorCliqueGraph, anchorCliqueRel]

@[simp, grind =] lemma anchorCliqueGraph_adj_arcB_vert (g s h : Γ) :
    (anchorCliqueGraph Γ n).Adj (.arcB g s) (.vert h) ↔ g * s = h := by
  simp [anchorCliqueGraph, anchorCliqueRel]

@[simp, grind =] lemma anchorCliqueGraph_adj_arcA_color (g s s' : Γ) :
    (anchorCliqueGraph Γ n).Adj (.arcA g s) (.color s') ↔ s = s' := by
  simp [anchorCliqueGraph, anchorCliqueRel]

@[simp, grind =] lemma anchorCliqueGraph_adj_clique_clique (i i' : Fin n) :
    (anchorCliqueGraph Γ n).Adj (.clique i) (.clique i') ↔ i ≠ i' := by
  simp [anchorCliqueGraph, anchorCliqueRel, ne_comm]

@[simp, grind =] lemma anchorCliqueGraph_adj_anchor_clique (k : Fin 5) (i : Fin n) :
    (anchorCliqueGraph Γ n).Adj (.anchor k) (.clique i) ↔ k = 0 := by
  fin_cases k <;> simp [anchorCliqueGraph, anchorCliqueRel]

@[simp, grind =] lemma anchorCliqueGraph_adj_clique_anchor (i : Fin n) (k : Fin 5) :
    (anchorCliqueGraph Γ n).Adj (.clique i) (.anchor k) ↔ k = 0 := by
  rw [adj_comm, anchorCliqueGraph_adj_anchor_clique]

@[simp, grind =] lemma anchorCliqueGraph_adj_clique_ctail (i i' : Fin n)
    (j : Fin (i'.val + 7)) :
    (anchorCliqueGraph Γ n).Adj (.clique i) (.ctail i' j) ↔ i = i' ∧ j.val = 0 := by
  simp [anchorCliqueGraph, anchorCliqueRel]

@[simp, grind =] lemma anchorCliqueGraph_adj_ctail_clique (i : Fin n)
    (j : Fin (i.val + 7)) (i' : Fin n) :
    (anchorCliqueGraph Γ n).Adj (.ctail i j) (.clique i') ↔ i' = i ∧ j.val = 0 := by
  rw [adj_comm, anchorCliqueGraph_adj_clique_ctail]

@[simp, grind =] lemma anchorCliqueGraph_adj_ctail_ctail (i₁ : Fin n) (j₁ : Fin (i₁.val + 7))
    (i₂ : Fin n) (j₂ : Fin (i₂.val + 7)) :
    (anchorCliqueGraph Γ n).Adj (.ctail i₁ j₁) (.ctail i₂ j₂) ↔
      (i₁ = i₂ ∧ j₁.val + 1 = j₂.val) ∨ (i₂ = i₁ ∧ j₂.val + 1 = j₁.val) := by
  simp [anchorCliqueGraph, anchorCliqueRel]

private lemma anchorCliqueGraph_adj_step_color (s t : Γ) :
    (anchorCliqueGraph Γ n).Adj (.step s) (.color t) ↔ acLe t s := by
  simp [anchorCliqueGraph, anchorCliqueRel]

private lemma anchorCliqueGraph_adj_btail_iff (k : Fin 5) (j : Fin (k.val + 1))
    (w : AnchorCliqueVert Γ n) :
    (anchorCliqueGraph Γ n).Adj (.btail k j) w ↔
      (w = .anchor k ∧ j.val = 0) ∨
      ∃ j' : Fin (k.val + 1), w = .btail k j' ∧
        (j.val + 1 = j'.val ∨ j'.val + 1 = j.val) := by
  cases w with
  | anchor k' => simp [anchorCliqueGraph_adj_btail_anchor]
  | btail k' j' =>
    simp only [anchorCliqueGraph_adj_btail_btail, reduceCtorEq, false_and, false_or]
    refine ⟨?_, ?_⟩
    · rintro (⟨rfl, h⟩ | ⟨rfl, h⟩)
      · exact ⟨j', rfl, Or.inl h⟩
      · exact ⟨j', rfl, Or.inr h⟩
    · rintro ⟨j'', hj'', h⟩
      injection hj'' with hk hj_eq
      subst hk
      cases eq_of_heq hj_eq
      exact h.elim (fun h1 ↦ Or.inl ⟨rfl, h1⟩) (fun h2 ↦ Or.inr ⟨rfl, h2⟩)
  | vert _ | arcA _ _ | arcB _ _ | color _ | step _ | clique _ | ctail _ _ =>
    simp [anchorCliqueGraph, anchorCliqueRel]

private lemma anchorCliqueGraph_adj_ctail_iff (i : Fin n) (j : Fin (i.val + 7))
    (w : AnchorCliqueVert Γ n) :
    (anchorCliqueGraph Γ n).Adj (.ctail i j) w ↔
      (w = .clique i ∧ j.val = 0) ∨
      ∃ j' : Fin (i.val + 7), w = .ctail i j' ∧
        (j.val + 1 = j'.val ∨ j'.val + 1 = j.val) := by
  cases w with
  | clique i' => simp [anchorCliqueGraph_adj_ctail_clique]
  | ctail i' j' =>
    simp only [anchorCliqueGraph_adj_ctail_ctail, reduceCtorEq, false_and, false_or]
    refine ⟨?_, ?_⟩
    · rintro (⟨rfl, h⟩ | ⟨rfl, h⟩)
      · exact ⟨j', rfl, Or.inl h⟩
      · exact ⟨j', rfl, Or.inr h⟩
    · rintro ⟨j'', hj'', h⟩
      injection hj'' with hi hj_eq
      subst hi
      cases eq_of_heq hj_eq
      exact h.elim (fun h1 ↦ Or.inl ⟨rfl, h1⟩) (fun h2 ↦ Or.inr ⟨rfl, h2⟩)
  | vert _ | arcA _ _ | arcB _ _ | color _ | step _ | anchor _ | btail _ _ =>
    simp [anchorCliqueGraph, anchorCliqueRel]

end AnchorCliqueAPI

/-- `anchorCliqueGraph Γ n` is always connected. -/
theorem anchorCliqueGraph_connected (Γ : Type u) [Group Γ] (n : ℕ) :
    (anchorCliqueGraph Γ n).Connected := by
  refine (connected_iff (anchorCliqueGraph Γ n)).mpr ⟨fun a b ↦ ?_, ⟨.anchor 0⟩⟩
  have hanc : ∀ k : Fin 5, (anchorCliqueGraph Γ n).Reachable (.anchor 0) (.anchor k) := fun k ↦ by
    by_cases hk : (0 : Fin 5) = k
    · subst hk; exact Reachable.refl _
    · exact Adj.reachable ((anchorCliqueGraph_adj_anchor_anchor 0 k).mpr hk)
  have hreach : ∀ x : AnchorCliqueVert Γ n,
      (anchorCliqueGraph Γ n).Reachable (.anchor 0) x := fun x ↦ by
    cases x with
    | vert g => exact Adj.reachable ((anchorCliqueGraph_adj_anchor_vert 0 g).mpr rfl)
    | arcA g s =>
      exact (hanc 1).trans (Adj.reachable ((anchorCliqueGraph_adj_anchor_arcA 1 g s).mpr rfl))
    | arcB g s =>
      exact (hanc 2).trans (Adj.reachable ((anchorCliqueGraph_adj_anchor_arcB 2 g s).mpr rfl))
    | color s =>
      exact (hanc 3).trans (Adj.reachable ((anchorCliqueGraph_adj_anchor_color 3 s).mpr rfl))
    | step s =>
      exact (hanc 4).trans (Adj.reachable ((anchorCliqueGraph_adj_anchor_step 4 s).mpr rfl))
    | anchor k => exact hanc k
    | btail k j =>
      have hbt : ∀ (m : ℕ) (hm : m < k.val + 1),
          (anchorCliqueGraph Γ n).Reachable (.anchor k) (.btail k ⟨m, hm⟩) := by
        intro m
        induction m with
        | zero =>
          intro hm
          exact Adj.reachable ((anchorCliqueGraph_adj_anchor_btail k k ⟨0, hm⟩).mpr ⟨rfl, rfl⟩)
        | succ m ih =>
          intro hm
          exact (ih (by omega)).trans
            (Adj.reachable ((anchorCliqueGraph_adj_btail_btail k ⟨m, by omega⟩ k
              ⟨m + 1, hm⟩).mpr (Or.inl ⟨rfl, rfl⟩)))
      exact (hanc k).trans (hbt j.val j.isLt)
    | clique i =>
      exact Adj.reachable ((anchorCliqueGraph_adj_anchor_clique 0 i).mpr rfl)
    | ctail i j =>
      have h0 : (anchorCliqueGraph Γ n).Reachable (.anchor 0) (.clique i) :=
        Adj.reachable ((anchorCliqueGraph_adj_anchor_clique 0 i).mpr rfl)
      have hct : ∀ (m : ℕ) (hm : m < i.val + 7),
          (anchorCliqueGraph Γ n).Reachable (.clique i) (.ctail i ⟨m, hm⟩) := by
        intro m
        induction m with
        | zero =>
          intro hm
          exact Adj.reachable ((anchorCliqueGraph_adj_clique_ctail i i ⟨0, hm⟩).mpr ⟨rfl, rfl⟩)
        | succ m ih =>
          intro hm
          exact (ih (by omega)).trans
            (Adj.reachable ((anchorCliqueGraph_adj_ctail_ctail i ⟨m, by omega⟩ i
              ⟨m + 1, hm⟩).mpr (Or.inl ⟨rfl, rfl⟩)))
      exact h0.trans (hct j.val j.isLt)
  exact (hreach a).symm.trans (hreach b)

/-- The `Fin n` clique vertices form an `n`-clique in `anchorCliqueGraph Γ n`. -/
theorem isNClique_clique_anchorCliqueGraph (Γ : Type u) [Group Γ] (n : ℕ) :
    (anchorCliqueGraph Γ n).IsNClique n
      (Finset.univ.map ⟨AnchorCliqueVert.clique, fun _ _ h ↦ AnchorCliqueVert.clique.inj h⟩) := by
  refine ⟨?_, by simp⟩
  rintro _ hx _ hy hxy
  rw [Finset.coe_map, Set.mem_image] at hx hy
  obtain ⟨i, _, rfl⟩ := hx
  obtain ⟨j, _, rfl⟩ := hy
  exact (anchorCliqueGraph_adj_clique_clique i j).mpr
    (fun h ↦ hxy (congrArg AnchorCliqueVert.clique h))

/-- `anchorCliqueGraph Γ n` is not `n`-clique-free (`¬ CliqueFree n`). -/
theorem not_cliqueFree_anchorCliqueGraph (Γ : Type u) [Group Γ] (n : ℕ) :
    ¬ (anchorCliqueGraph Γ n).CliqueFree n :=
  fun hcf ↦ hcf _ (isNClique_clique_anchorCliqueGraph Γ n)

/-- `anchorCliqueGraph Γ n` has chromatic number at least `n`. -/
theorem natCast_le_chromaticNumber_anchorCliqueGraph (Γ : Type u) [Group Γ] (n : ℕ) :
    (n : ℕ∞) ≤ (anchorCliqueGraph Γ n).chromaticNumber := by
  have hcard :
      (Finset.univ.map ⟨AnchorCliqueVert.clique (Γ := Γ),
        fun _ _ h ↦ AnchorCliqueVert.clique.inj h⟩ : Finset (AnchorCliqueVert Γ n)).card = n := by
    simp
  have hle := (isNClique_clique_anchorCliqueGraph Γ n).isClique.card_le_chromaticNumber
  rwa [hcard] at hle

/-! ### 2. Left-Multiplication Automorphism and Rigidity Proof -/

section AnchorCliqueRigidity

private lemma leftMul_mul {Γ : Type u} [Semigroup Γ] {n : ℕ} (h₁ h₂ : Γ)
    (v : AnchorCliqueVert Γ n) :
    AnchorCliqueVert.leftMul h₁ (AnchorCliqueVert.leftMul h₂ v) =
      AnchorCliqueVert.leftMul (h₁ * h₂) v := by
  cases v <;> simp [AnchorCliqueVert.leftMul, mul_assoc]

private lemma leftMul_one {Γ : Type u} [MulOneClass Γ] {n : ℕ} (v : AnchorCliqueVert Γ n) :
    AnchorCliqueVert.leftMul (1 : Γ) v = v := by
  cases v <;> simp [AnchorCliqueVert.leftMul]

private lemma leftMul_rel {Γ : Type u} [Semigroup Γ] {n : ℕ} {h : Γ}
    {u v : AnchorCliqueVert Γ n} (huv : anchorCliqueRel Γ n u v) :
    anchorCliqueRel Γ n (AnchorCliqueVert.leftMul h u) (AnchorCliqueVert.leftMul h v) := by
  cases u with
  | vert _ => cases v with | arcA _ _ => exact congrArg (h * ·) huv | _ => exact huv
  | arcA _ _ => cases v with | arcB _ _ => exact ⟨congrArg (h * ·) huv.1, huv.2⟩ | _ => exact huv
  | arcB g s => cases v with
    | vert g' => change h * g * s = h * g'; rw [mul_assoc, huv]
    | _ => exact huv
  | color _ | step _ | btail _ _ | clique _ | ctail _ _ => cases v <;> exact huv
  | anchor k => cases v with
    | anchor _ | btail _ _ | clique _ => exact huv
    | _ => fin_cases k <;> exact huv

/-- Left multiplication on `Γ` acts as a graph automorphism of `anchorCliqueGraph Γ n`. -/
@[expose] def liftAutAnchorClique (Γ : Type u) [Group Γ] (n : ℕ) (h : Γ) :
    anchorCliqueGraph Γ n ≃g anchorCliqueGraph Γ n where
  toFun := AnchorCliqueVert.leftMul h
  invFun := AnchorCliqueVert.leftMul h⁻¹
  left_inv v := by rw [leftMul_mul, inv_mul_cancel, leftMul_one]
  right_inv v := by rw [leftMul_mul, mul_inv_cancel, leftMul_one]
  map_rel_iff' {u v} := by
    change (anchorCliqueRel Γ n (AnchorCliqueVert.leftMul h u) (AnchorCliqueVert.leftMul h v) ∨
        anchorCliqueRel Γ n (AnchorCliqueVert.leftMul h v) (AnchorCliqueVert.leftMul h u)) ↔
      (anchorCliqueRel Γ n u v ∨ anchorCliqueRel Γ n v u)
    refine ⟨fun huv ↦ ?_, fun huv ↦ huv.elim (Or.inl ∘ leftMul_rel) (Or.inr ∘ leftMul_rel)⟩
    simpa only [leftMul_mul, inv_mul_cancel, leftMul_one] using
      huv.elim (Or.inl ∘ leftMul_rel (h := h⁻¹)) (Or.inr ∘ leftMul_rel (h := h⁻¹))

@[simp, grind =] lemma liftAutAnchorClique_vert {Γ : Type u} [Group Γ] {n : ℕ} (h g : Γ) :
    liftAutAnchorClique Γ n h (.vert g) = .vert (h * g) := by rfl

@[simp, grind =] lemma liftAutAnchorClique_arcA {Γ : Type u} [Group Γ] {n : ℕ} (h g s : Γ) :
    liftAutAnchorClique Γ n h (.arcA g s) = .arcA (h * g) s := by rfl

@[simp, grind =] lemma liftAutAnchorClique_arcB {Γ : Type u} [Group Γ] {n : ℕ} (h g s : Γ) :
    liftAutAnchorClique Γ n h (.arcB g s) = .arcB (h * g) s := by rfl

@[simp, grind =] lemma liftAutAnchorClique_color {Γ : Type u} [Group Γ] {n : ℕ} (h s : Γ) :
    liftAutAnchorClique Γ n h (.color s) = .color s := by rfl

@[simp, grind =] lemma liftAutAnchorClique_step {Γ : Type u} [Group Γ] {n : ℕ} (h s : Γ) :
    liftAutAnchorClique Γ n h (.step s) = .step s := by rfl

@[simp, grind =] lemma liftAutAnchorClique_anchor {Γ : Type u} [Group Γ] {n : ℕ} (h : Γ)
    (k : Fin 5) :
    liftAutAnchorClique Γ n h (.anchor k) = .anchor k := by rfl

@[simp, grind =] lemma liftAutAnchorClique_btail {Γ : Type u} [Group Γ] {n : ℕ} (h : Γ)
    (k : Fin 5) (j : Fin (k.val + 1)) :
    liftAutAnchorClique Γ n h (.btail k j) = .btail k j := by rfl

@[simp, grind =] lemma liftAutAnchorClique_clique {Γ : Type u} [Group Γ] {n : ℕ} (h : Γ)
    (i : Fin n) :
    liftAutAnchorClique Γ n h (.clique i) = .clique i := by rfl

@[simp, grind =] lemma liftAutAnchorClique_ctail {Γ : Type u} [Group Γ] {n : ℕ} (h : Γ)
    (i : Fin n) (j : Fin (i.val + 7)) :
    liftAutAnchorClique Γ n h (.ctail i j) = .ctail i j := by rfl

private def degOne {V : Type*} (H : SimpleGraph V) (v : V) : Prop :=
  ∃ w, ∀ u, H.Adj v u ↔ u = w

private def degTwo {V : Type*} (H : SimpleGraph V) (v : V) : Prop :=
  ∃ w₁ w₂, w₁ ≠ w₂ ∧ ∀ u, H.Adj v u ↔ u = w₁ ∨ u = w₂

private lemma degOne_map {V : Type*} {H : SimpleGraph V} (φ : H ≃g H) {v : V} :
    degOne H (φ v) ↔ degOne H v := by
  have himp : ∀ (ψ : H ≃g H) {x : V}, degOne H x → degOne H (ψ x) :=
    fun ψ _ ⟨w, hw⟩ ↦ ⟨ψ w, fun u ↦ by
      conv_lhs => rw [← ψ.apply_symm_apply u, ψ.map_rel_iff]
      rw [hw, RelIso.symm_apply_eq]⟩
  exact ⟨fun h ↦ by simpa using himp φ.symm h, himp φ⟩

private lemma degTwo_map {V : Type*} {H : SimpleGraph V} (φ : H ≃g H) {v : V} :
    degTwo H (φ v) ↔ degTwo H v := by
  have himp : ∀ (ψ : H ≃g H) {x : V}, degTwo H x → degTwo H (ψ x) :=
    fun ψ _ ⟨w₁, w₂, hne, hw⟩ ↦ ⟨ψ w₁, ψ w₂, fun h ↦ hne (ψ.injective h), fun u ↦ by
      conv_lhs => rw [← ψ.apply_symm_apply u, ψ.map_rel_iff]
      rw [hw, RelIso.symm_apply_eq, RelIso.symm_apply_eq]⟩
  exact ⟨fun h ↦ by simpa using himp φ.symm h, himp φ⟩

private lemma not_degOne_of_two {V : Type*} {H : SimpleGraph V} {v w₁ w₂ : V}
    (hne : w₁ ≠ w₂) (h₁ : H.Adj v w₁) (h₂ : H.Adj v w₂) : ¬ degOne H v :=
  fun ⟨_, hw⟩ ↦ hne (((hw w₁).mp h₁).trans ((hw w₂).mp h₂).symm)

private lemma not_degTwo_of_three {V : Type*} {H : SimpleGraph V} {v w₁ w₂ w₃ : V}
    (h12 : w₁ ≠ w₂) (h13 : w₁ ≠ w₃) (h23 : w₂ ≠ w₃)
    (h1 : H.Adj v w₁) (h2 : H.Adj v w₂) (h3 : H.Adj v w₃) : ¬ degTwo H v := by
  rintro ⟨_, _, _, hw⟩
  rcases (hw w₁).mp h1 with rfl | rfl <;>
    rcases (hw w₂).mp h2 with h2' | h2' <;>
    rcases (hw w₃).mp h3 with h3' | h3'
  all_goals first
    | exact h12 h2'.symm
    | exact h13 h3'.symm
    | exact h23 (h2'.trans h3'.symm)

private def bTailTip (Γ : Type u) {n : ℕ} (k : Fin 5) : AnchorCliqueVert Γ n :=
  .btail k ⟨k.val, Nat.lt_succ_self k.val⟩

private def cTailTip (Γ : Type u) {n : ℕ} (i : Fin n) : AnchorCliqueVert Γ n :=
  .ctail i ⟨i.val + 6, by omega⟩

private def bTailChain (Γ : Type u) (n : ℕ) (k : Fin 5) (m : ℕ) : AnchorCliqueVert Γ n :=
  if _ : m ≤ k.val then .btail k ⟨k.val - m, by omega⟩ else .anchor k

private def cTailChain (Γ : Type u) {n : ℕ} (i : Fin n) (m : ℕ) : AnchorCliqueVert Γ n :=
  if _ : m ≤ i.val + 6 then .ctail i ⟨i.val + 6 - m, by omega⟩ else .clique i

private lemma not_degTwo_anchor {Γ : Type u} [Group Γ] {n : ℕ} (k : Fin 5) :
    ¬ degTwo (anchorCliqueGraph Γ n) (.anchor k) := by
  obtain ⟨a, b, c, hab, hac, hbc, hak, hbk, hck⟩ :
      ∃ a b c : Fin 5, a ≠ b ∧ a ≠ c ∧ b ≠ c ∧ a ≠ k ∧ b ≠ k ∧ c ≠ k := by revert k; decide
  refine not_degTwo_of_three
    (fun h ↦ hab (AnchorCliqueVert.anchor.inj h))
    (fun h ↦ hac (AnchorCliqueVert.anchor.inj h))
    (fun h ↦ hbc (AnchorCliqueVert.anchor.inj h)) ?_ ?_ ?_
  · exact (anchorCliqueGraph_adj_anchor_anchor k a).mpr hak.symm
  · exact (anchorCliqueGraph_adj_anchor_anchor k b).mpr hbk.symm
  · exact (anchorCliqueGraph_adj_anchor_anchor k c).mpr hck.symm

private lemma not_degTwo_clique {Γ : Type u} [Group Γ] {n : ℕ} (hn : 2 ≤ n) (i : Fin n) :
    ¬ degTwo (anchorCliqueGraph Γ n) (.clique i) := by
  have _ : Nontrivial (Fin n) := Fin.nontrivial_iff_two_le.mpr hn
  obtain ⟨i', hi'⟩ := exists_ne i
  refine not_degTwo_of_three
    (show (AnchorCliqueVert.anchor 0 : AnchorCliqueVert Γ n) ≠ .ctail i ⟨0, by omega⟩ by simp)
    (show (AnchorCliqueVert.anchor 0 : AnchorCliqueVert Γ n) ≠ .clique i' by simp)
    (show (AnchorCliqueVert.ctail i ⟨0, by omega⟩ : AnchorCliqueVert Γ n) ≠ .clique i' by simp)
    ?_ ?_ ?_
  · exact (anchorCliqueGraph_adj_clique_anchor i 0).mpr rfl
  · exact (anchorCliqueGraph_adj_clique_ctail i i ⟨0, by omega⟩).mpr ⟨rfl, rfl⟩
  · exact (anchorCliqueGraph_adj_clique_clique i i').mpr hi'.symm

private lemma bTail_internal_neighbors {Γ : Type u} [Group Γ] {n : ℕ}
    (k : Fin 5) (j : Fin (k.val + 1)) (hjk : j.val < k.val) :
    let prev : AnchorCliqueVert Γ n :=
      if _ : j.val = 0 then .anchor k else .btail k ⟨j.val - 1, by omega⟩
    let next : AnchorCliqueVert Γ n := .btail k ⟨j.val + 1, by omega⟩
    prev ≠ next ∧ ∀ u, (anchorCliqueGraph Γ n).Adj (.btail k j) u ↔ u = prev ∨ u = next := by
  intro prev next
  refine ⟨?_, fun u ↦ ?_⟩
  · by_cases hj0 : j.val = 0
    · simp [prev, next, hj0]
    · simp only [prev, next, hj0, ↓reduceDIte]
      intro h
      injection h with _ hj_eq
      have hv := congrArg Fin.val hj_eq
      dsimp at hv
      omega
  · rw [anchorCliqueGraph_adj_btail_iff]
    by_cases hj0 : j.val = 0
    · simp only [prev, next, hj0, ↓reduceDIte, and_true, zero_add]
      refine or_congr_right ⟨?_, ?_⟩
      · rintro ⟨j', rfl, h1 | h2⟩
        · congr 1; apply Fin.ext; dsimp; omega
        · omega
      · intro h
        exact h ▸ ⟨⟨1, by omega⟩, rfl, Or.inl rfl⟩
    · simp only [prev, next, hj0, ↓reduceDIte, and_false, false_or]
      refine ⟨?_, ?_⟩
      · rintro ⟨j', rfl, h1 | h2⟩
        · right; congr 1; apply Fin.ext; dsimp; omega
        · left; congr 1; apply Fin.ext; dsimp; omega
      · rintro (rfl | rfl)
        · exact ⟨⟨j.val - 1, by omega⟩, rfl, Or.inr (by dsimp; omega)⟩
        · exact ⟨⟨j.val + 1, by omega⟩, rfl, Or.inl rfl⟩

private lemma cTail_internal_neighbors {Γ : Type u} [Group Γ] {n : ℕ}
    (i : Fin n) (j : Fin (i.val + 7)) (hji : j.val < i.val + 6) :
    let prev : AnchorCliqueVert Γ n :=
      if _ : j.val = 0 then .clique i else .ctail i ⟨j.val - 1, by omega⟩
    let next : AnchorCliqueVert Γ n := .ctail i ⟨j.val + 1, by omega⟩
    prev ≠ next ∧ ∀ u, (anchorCliqueGraph Γ n).Adj (.ctail i j) u ↔ u = prev ∨ u = next := by
  intro prev next
  refine ⟨?_, fun u ↦ ?_⟩
  · by_cases hj0 : j.val = 0
    · simp [prev, next, hj0]
    · simp only [prev, next, hj0, ↓reduceDIte]
      intro h
      injection h with _ hj_eq
      have hv := congrArg Fin.val hj_eq
      dsimp at hv
      omega
  · rw [anchorCliqueGraph_adj_ctail_iff]
    by_cases hj0 : j.val = 0
    · simp only [prev, next, hj0, ↓reduceDIte, and_true, zero_add]
      have hmod : 1 % (i.val + 7) = 1 := Nat.mod_eq_of_lt (by omega)
      refine or_congr_right ⟨?_, ?_⟩
      · rintro ⟨j', rfl, h1 | h2⟩
        · congr 1; apply Fin.ext; dsimp at h1 ⊢; omega
        · omega
      · intro h
        exact h ▸ ⟨⟨1, by omega⟩, rfl, Or.inl (by dsimp; omega)⟩
    · simp only [prev, next, hj0, ↓reduceDIte, and_false, false_or]
      refine ⟨?_, ?_⟩
      · rintro ⟨j', rfl, h1 | h2⟩
        · right; congr 1; apply Fin.ext; dsimp; omega
        · left; congr 1; apply Fin.ext; dsimp; omega
      · rintro (rfl | rfl)
        · exact ⟨⟨j.val - 1, by omega⟩, rfl, Or.inr (by dsimp; omega)⟩
        · exact ⟨⟨j.val + 1, by omega⟩, rfl, Or.inl rfl⟩

private lemma bTailChain_step_one {Γ : Type u} [Group Γ] {n : ℕ} (k : Fin 5)
    (u : AnchorCliqueVert Γ n) :
    (anchorCliqueGraph Γ n).Adj (bTailChain Γ n k 0) u ↔ u = bTailChain Γ n k 1 := by
  have h0 : bTailChain Γ n k 0 = bTailTip Γ k := by simp [bTailChain, bTailTip]
  rw [h0]
  dsimp [bTailTip, bTailChain]
  rw [anchorCliqueGraph_adj_btail_iff]
  by_cases hk0 : k.val = 0
  · simp only [hk0, and_true, show ¬ (1 ≤ 0) by omega, ↓reduceDIte]
    refine ⟨?_, Or.inl⟩
    rintro (h | ⟨j', _, h1 | h2⟩)
    · exact h
    · have := j'.isLt; omega
    · omega
  · simp only [show 1 ≤ k.val by omega, ↓reduceDIte]
    refine ⟨?_, fun h ↦ h ▸ .inr ⟨⟨k.val - 1, by omega⟩, rfl, Or.inr (by dsimp; omega)⟩⟩
    rintro (⟨_, h0⟩ | ⟨j', rfl, h1 | h2⟩)
    · exact (hk0 h0).elim
    · have := j'.isLt; omega
    · congr 1; apply Fin.ext; dsimp; omega

private lemma cTailChain_step_one {Γ : Type u} [Group Γ] {n : ℕ} (i : Fin n)
    (u : AnchorCliqueVert Γ n) :
    (anchorCliqueGraph Γ n).Adj (cTailChain Γ i 0) u ↔ u = cTailChain Γ i 1 := by
  have h0 : cTailChain Γ i 0 = cTailTip Γ i := by simp [cTailChain, cTailTip]
  rw [h0]
  dsimp [cTailTip, cTailChain]
  rw [anchorCliqueGraph_adj_ctail_iff]
  refine ⟨?_, fun h ↦ ?_⟩
  · rintro (⟨_, h0⟩ | ⟨j', rfl, h1 | h2⟩)
    · dsimp at h0; omega
    · have := j'.isLt; dsimp at h1; omega
    · congr 1; apply Fin.ext; dsimp at h2 ⊢; omega
  · subst h
    exact .inr ⟨⟨i.val + 5, by omega⟩, rfl, Or.inr (by dsimp)⟩

private lemma bTailChain_step_succ {Γ : Type u} [Group Γ] {n : ℕ} (k : Fin 5) {m : ℕ}
    (hm0 : 1 ≤ m) (hmk : m ≤ k.val) :
    bTailChain Γ n k (m - 1) ≠ bTailChain Γ n k (m + 1) ∧
    ∀ u, (anchorCliqueGraph Γ n).Adj (bTailChain Γ n k m) u ↔
      u = bTailChain Γ n k (m + 1) ∨ u = bTailChain Γ n k (m - 1) := by
  have hcur : bTailChain Γ n k m = .btail k ⟨k.val - m, by omega⟩ := by simp [bTailChain, hmk]
  have hprev : bTailChain Γ n k (m - 1) = .btail k ⟨k.val - m + 1, by omega⟩ := by
    simp only [bTailChain, show m - 1 ≤ k.val by omega, ↓reduceDIte]
    congr 1; apply Fin.ext; dsimp; omega
  have hnext : bTailChain Γ n k (m + 1) =
      if _ : k.val - m = 0 then .anchor k else .btail k ⟨k.val - m - 1, by omega⟩ := by
    by_cases h0 : k.val - m = 0
    · simp [bTailChain, h0, show ¬ (m + 1 ≤ k.val) by omega]
    · simp only [bTailChain, show m + 1 ≤ k.val by omega, ↓reduceDIte, h0]
      congr 1
  obtain ⟨hne, hiff⟩ := bTail_internal_neighbors (Γ := Γ) (n := n) k ⟨k.val - m, by omega⟩
    (by dsimp; omega)
  dsimp only at hne hiff
  rw [← hnext, ← hprev] at hne hiff
  exact ⟨hne.symm, fun u ↦ by rw [hcur]; exact hiff u⟩

private lemma cTailChain_step_succ {Γ : Type u} [Group Γ] {n : ℕ} (i : Fin n) {m : ℕ}
    (hm0 : 1 ≤ m) (hmi : m ≤ i.val + 6) :
    cTailChain Γ i (m - 1) ≠ cTailChain Γ i (m + 1) ∧
    ∀ u, (anchorCliqueGraph Γ n).Adj (cTailChain Γ i m) u ↔
      u = cTailChain Γ i (m + 1) ∨ u = cTailChain Γ i (m - 1) := by
  have hcur : cTailChain Γ i m = .ctail i ⟨i.val + 6 - m, by omega⟩ := by simp [cTailChain, hmi]
  have hprev : cTailChain Γ i (m - 1) = .ctail i ⟨i.val + 6 - m + 1, by omega⟩ := by
    simp only [cTailChain, show m - 1 ≤ i.val + 6 by omega, ↓reduceDIte]
    congr 1; apply Fin.ext; dsimp; omega
  have hnext : cTailChain Γ i (m + 1) =
      if _ : i.val + 6 - m = 0 then .clique i else .ctail i ⟨i.val + 6 - m - 1, by omega⟩ := by
    by_cases h0 : i.val + 6 - m = 0
    · simp [cTailChain, h0, show ¬ (m + 1 ≤ i.val + 6) by omega]
    · simp only [cTailChain, show m + 1 ≤ i.val + 6 by omega, ↓reduceDIte, h0]
      congr 1
  obtain ⟨hne, hiff⟩ := cTail_internal_neighbors (Γ := Γ) (n := n) i ⟨i.val + 6 - m, by omega⟩
    (by dsimp; omega)
  dsimp only at hne hiff
  rw [← hnext, ← hprev] at hne hiff
  exact ⟨hne.symm, fun u ↦ by rw [hcur]; exact hiff u⟩

private lemma degOne_anchorCliqueGraph_iff {Γ : Type u} [Group Γ] {n : ℕ} (hn : 2 ≤ n)
    (v : AnchorCliqueVert Γ n) :
    degOne (anchorCliqueGraph Γ n) v ↔
      (∃ k : Fin 5, v = bTailTip Γ k) ∨ (∃ i : Fin n, v = cTailTip Γ i) := by
  refine ⟨fun hv ↦ ?_, ?_⟩
  · cases v with
    | vert g =>
      exact False.elim (not_degOne_of_two (by simp)
        ((anchorCliqueGraph_adj_anchor_vert 0 g).mpr rfl).symm
        ((anchorCliqueGraph_adj_vert_arcA g g 1).mpr rfl) hv)
    | arcA g s =>
      exact False.elim (not_degOne_of_two (by simp)
        ((anchorCliqueGraph_adj_anchor_arcA 1 g s).mpr rfl).symm
        ((anchorCliqueGraph_adj_arcA_arcB g s g s).mpr ⟨rfl, rfl⟩) hv)
    | arcB g s =>
      exact False.elim (not_degOne_of_two (by simp)
        ((anchorCliqueGraph_adj_anchor_arcB 2 g s).mpr rfl).symm
        ((anchorCliqueGraph_adj_arcB_vert g s (g * s)).mpr rfl) hv)
    | color s =>
      exact False.elim (not_degOne_of_two (by simp)
        ((anchorCliqueGraph_adj_anchor_color 3 s).mpr rfl).symm
        ((anchorCliqueGraph_adj_arcA_color 1 s s).mpr rfl).symm hv)
    | step s =>
      exact False.elim (not_degOne_of_two (by simp)
        ((anchorCliqueGraph_adj_anchor_step 4 s).mpr rfl).symm
        ((anchorCliqueGraph_adj_step_color s s).mpr (acLe_refl s)) hv)
    | anchor k =>
      obtain ⟨m₁, m₂, hm12, hm1, hm2⟩ :
          ∃ m₁ m₂ : Fin 5, m₁ ≠ m₂ ∧ m₁ ≠ k ∧ m₂ ≠ k := by
        clear hv; revert k; decide
      exact False.elim (not_degOne_of_two
        (fun h ↦ hm12 (AnchorCliqueVert.anchor.inj h))
        ((anchorCliqueGraph_adj_anchor_anchor k m₁).mpr hm1.symm)
        ((anchorCliqueGraph_adj_anchor_anchor k m₂).mpr hm2.symm) hv)
    | btail k j =>
      by_cases hjk : j.val < k.val
      · obtain ⟨hne, hiff⟩ := bTail_internal_neighbors (Γ := Γ) (n := n) k j hjk
        exact False.elim (not_degOne_of_two hne ((hiff _).mpr (Or.inl rfl))
          ((hiff _).mpr (Or.inr rfl)) hv)
      · refine .inl ⟨k, ?_⟩
        dsimp [bTailTip]
        congr 1; apply Fin.ext; dsimp; have := j.isLt; omega
    | clique i =>
      have _ : Nontrivial (Fin n) := Fin.nontrivial_iff_two_le.mpr hn
      obtain ⟨i', hi'⟩ := exists_ne i
      exact False.elim (not_degOne_of_two (by simp)
        ((anchorCliqueGraph_adj_clique_anchor i 0).mpr rfl)
        ((anchorCliqueGraph_adj_clique_clique i i').mpr hi'.symm) hv)
    | ctail i j =>
      by_cases hj : j.val < i.val + 6
      · obtain ⟨hne, hiff⟩ := cTail_internal_neighbors (Γ := Γ) (n := n) i j hj
        exact False.elim (not_degOne_of_two hne ((hiff _).mpr (Or.inl rfl))
          ((hiff _).mpr (Or.inr rfl)) hv)
      · refine .inr ⟨i, ?_⟩
        dsimp [cTailTip]
        congr 1; apply Fin.ext; dsimp; have := j.isLt; omega
  · rintro (⟨k, rfl⟩ | ⟨i, rfl⟩)
    · refine ⟨bTailChain Γ n k 1, fun u ↦ ?_⟩
      simpa [bTailChain, bTailTip] using bTailChain_step_one (Γ := Γ) (n := n) k u
    · refine ⟨cTailChain Γ i 1, fun u ↦ ?_⟩
      simpa [cTailChain, cTailTip] using cTailChain_step_one (Γ := Γ) (n := n) i u

private lemma map_bTailChain_bTail {Γ : Type u} [Group Γ] {n : ℕ}
    (φ : anchorCliqueGraph Γ n ≃g anchorCliqueGraph Γ n) (k k' : Fin 5)
    (h0 : φ (bTailTip Γ k) = bTailTip Γ k') :
    ∀ m ≤ k.val + 1, m ≤ k'.val + 1 → φ (bTailChain Γ n k m) = bTailChain Γ n k' m := by
  intro m
  induction m using Nat.strongRecOn with
  | ind m ih =>
    intro hmk hmk'
    match m with
    | 0 => simpa [bTailChain, bTailTip] using h0
    | 1 =>
      have hadj := φ.map_rel_iff.mpr ((bTailChain_step_one (Γ := Γ) (n := n) k _).mpr rfl)
      rw [ih 0 (by omega) (by omega) (by omega)] at hadj
      exact (bTailChain_step_one k' _).mp hadj
    | m + 2 =>
      have hm1 : 1 ≤ m + 1 := by omega
      have hadj := φ.map_rel_iff.mpr
        (((bTailChain_step_succ (Γ := Γ) (n := n) k hm1 (by omega)).2 _).mpr (Or.inl rfl))
      rw [ih (m + 1) (by omega) (by omega) (by omega)] at hadj
      refine ((bTailChain_step_succ k' hm1 (by omega)).2 _).mp hadj |>.resolve_right fun h ↦ ?_
      have hprev := ih m (by omega) (by omega) (by omega)
      exact (bTailChain_step_succ k hm1 (by omega)).1 (φ.injective (h.trans hprev.symm)).symm

private lemma map_cTailChain_cTail {Γ : Type u} [Group Γ] {n : ℕ}
    (φ : anchorCliqueGraph Γ n ≃g anchorCliqueGraph Γ n) (i i' : Fin n)
    (h0 : φ (cTailTip Γ i) = cTailTip Γ i') :
    ∀ m ≤ i.val + 7, m ≤ i'.val + 7 → φ (cTailChain Γ i m) = cTailChain Γ i' m := by
  intro m
  induction m using Nat.strongRecOn with
  | ind m ih =>
    intro hmi hmi'
    match m with
    | 0 => simpa [cTailChain, cTailTip] using h0
    | 1 =>
      have hadj := φ.map_rel_iff.mpr ((cTailChain_step_one (Γ := Γ) (n := n) i _).mpr rfl)
      rw [ih 0 (by omega) (by omega) (by omega)] at hadj
      exact (cTailChain_step_one i' _).mp hadj
    | m + 2 =>
      have hm1 : 1 ≤ m + 1 := by omega
      have hadj := φ.map_rel_iff.mpr
        (((cTailChain_step_succ (Γ := Γ) (n := n) i hm1 (by omega)).2 _).mpr (Or.inl rfl))
      rw [ih (m + 1) (by omega) (by omega) (by omega)] at hadj
      refine ((cTailChain_step_succ i' hm1 (by omega)).2 _).mp hadj |>.resolve_right fun h ↦ ?_
      have hprev := ih m (by omega) (by omega) (by omega)
      exact (cTailChain_step_succ i hm1 (by omega)).1 (φ.injective (h.trans hprev.symm)).symm

private lemma map_bTailChain_cTail {Γ : Type u} [Group Γ] {n : ℕ}
    (φ : anchorCliqueGraph Γ n ≃g anchorCliqueGraph Γ n) (k : Fin 5) (i' : Fin n)
    (h0 : φ (bTailTip Γ k) = cTailTip Γ i') :
    ∀ m ≤ k.val + 1, φ (bTailChain Γ n k m) = cTailChain Γ i' m := by
  intro m
  induction m using Nat.strongRecOn with
  | ind m ih =>
    intro hmk
    match m with
    | 0 => simpa [bTailChain, bTailTip, cTailChain, cTailTip] using h0
    | 1 =>
      have hadj := φ.map_rel_iff.mpr ((bTailChain_step_one (Γ := Γ) (n := n) k _).mpr rfl)
      rw [ih 0 (by omega) (by omega)] at hadj
      exact (cTailChain_step_one i' _).mp hadj
    | m + 2 =>
      have hm1 : 1 ≤ m + 1 := by omega
      have hadj := φ.map_rel_iff.mpr
        (((bTailChain_step_succ (Γ := Γ) (n := n) k hm1 (by omega)).2 _).mpr (Or.inl rfl))
      rw [ih (m + 1) (by omega) (by omega)] at hadj
      have hmi' : m + 1 ≤ i'.val + 6 := by omega
      refine ((cTailChain_step_succ i' hm1 hmi').2 _).mp hadj |>.resolve_right fun h ↦ ?_
      have hprev := ih m (by omega) (by omega)
      exact (bTailChain_step_succ k hm1 (by omega)).1 (φ.injective (h.trans hprev.symm)).symm

private lemma bTailTip_not_cTailTip {Γ : Type u} [Group Γ] {n : ℕ}
    (φ : anchorCliqueGraph Γ n ≃g anchorCliqueGraph Γ n) (k : Fin 5) (i' : Fin n)
    (h0 : φ (bTailTip Γ k) = cTailTip Γ i') : False := by
  have hmap := map_bTailChain_cTail φ k i' h0 (k.val + 1) le_rfl
  simp only [bTailChain, show ¬ (k.val + 1 ≤ k.val) by omega, ↓reduceDIte] at hmap
  obtain ⟨hne, hiff⟩ := cTail_internal_neighbors (Γ := Γ) (n := n) i'
    ⟨i'.val + 6 - (k.val + 1), by omega⟩ (by dsimp; omega)
  have hd2 : degTwo (anchorCliqueGraph Γ n) (cTailChain Γ i' (k.val + 1)) := by
    simp only [cTailChain, show k.val + 1 ≤ i'.val + 6 by omega, ↓reduceDIte]
    exact ⟨_, _, hne, hiff⟩
  exact not_degTwo_anchor k ((degTwo_map φ).mp (hmap ▸ hd2))

private lemma bTailTip_index_le {Γ : Type u} [Group Γ] {n : ℕ}
    (φ : anchorCliqueGraph Γ n ≃g anchorCliqueGraph Γ n) {k k' : Fin 5}
    (hk' : φ (bTailTip Γ k) = bTailTip Γ k') : k'.val ≤ k.val := by
  by_contra hlt
  push Not at hlt
  have hmap := map_bTailChain_bTail φ k k' hk' (k.val + 1) le_rfl (by omega)
  simp only [bTailChain, show ¬ (k.val + 1 ≤ k.val) by omega, ↓reduceDIte] at hmap
  obtain ⟨hne, hiff⟩ := bTail_internal_neighbors (Γ := Γ) (n := n) k'
    ⟨k'.val - (k.val + 1), by omega⟩ (by dsimp; omega)
  have hd2 : degTwo (anchorCliqueGraph Γ n) (bTailChain Γ n k' (k.val + 1)) := by
    simp only [bTailChain, show k.val + 1 ≤ k'.val by omega, ↓reduceDIte]
    exact ⟨_, _, hne, hiff⟩
  exact not_degTwo_anchor k ((degTwo_map φ).mp (hmap ▸ hd2))

private lemma cTailTip_index_le {Γ : Type u} [Group Γ] {n : ℕ} (hn : 2 ≤ n)
    (φ : anchorCliqueGraph Γ n ≃g anchorCliqueGraph Γ n) {i i' : Fin n}
    (hi' : φ (cTailTip Γ i) = cTailTip Γ i') : i'.val ≤ i.val := by
  by_contra hlt
  push Not at hlt
  have hmap := map_cTailChain_cTail φ i i' hi' (i.val + 7) le_rfl (by omega)
  simp only [cTailChain, show ¬ (i.val + 7 ≤ i.val + 6) by omega, ↓reduceDIte] at hmap
  obtain ⟨hne, hiff⟩ := cTail_internal_neighbors (Γ := Γ) (n := n) i'
    ⟨i'.val + 6 - (i.val + 7), by omega⟩ (by dsimp; omega)
  have hd2 : degTwo (anchorCliqueGraph Γ n) (cTailChain Γ i' (i.val + 7)) := by
    simp only [cTailChain, show i.val + 7 ≤ i'.val + 6 by omega, ↓reduceDIte]
    exact ⟨_, _, hne, hiff⟩
  exact not_degTwo_clique hn i ((degTwo_map φ).mp (hmap ▸ hd2))

private lemma aut_fixes_anchors_tails_clique {Γ : Type u} [Group Γ] {n : ℕ} (hn : 2 ≤ n)
    (φ : anchorCliqueGraph Γ n ≃g anchorCliqueGraph Γ n) :
    (∀ k : Fin 5, φ (.anchor k) = .anchor k) ∧
    (∀ (k : Fin 5) (j : Fin (k.val + 1)), φ (.btail k j) = .btail k j) ∧
    (∀ i : Fin n, φ (.clique i) = .clique i) ∧
    (∀ (i : Fin n) (j : Fin (i.val + 7)), φ (.ctail i j) = .ctail i j) := by
  have hbtip : ∀ k : Fin 5, φ (bTailTip Γ k) = bTailTip Γ k := fun k ↦ by
    rcases (degOne_anchorCliqueGraph_iff hn _).mp
        ((degOne_map φ).mpr ((degOne_anchorCliqueGraph_iff hn _).mpr (.inl ⟨k, rfl⟩))) with
      ⟨k', hk'⟩ | ⟨i', hi'⟩
    · have hsymm : φ.symm (bTailTip Γ k') = bTailTip Γ k := by simp [← hk']
      exact Fin.ext (le_antisymm (bTailTip_index_le φ.symm hsymm) (bTailTip_index_le φ hk')) ▸ hk'
    · exact (bTailTip_not_cTailTip φ k i' hi').elim
  have hctip : ∀ i : Fin n, φ (cTailTip Γ i) = cTailTip Γ i := fun i ↦ by
    rcases (degOne_anchorCliqueGraph_iff hn _).mp
        ((degOne_map φ).mpr ((degOne_anchorCliqueGraph_iff hn _).mpr (.inr ⟨i, rfl⟩))) with
      ⟨k', hk'⟩ | ⟨i', hi'⟩
    · have hsymm : φ.symm (bTailTip Γ k') = cTailTip Γ i := by simp [← hk']
      exact (bTailTip_not_cTailTip φ.symm k' i hsymm).elim
    · have hsymm : φ.symm (cTailTip Γ i') = cTailTip Γ i := by simp [← hi']
      exact Fin.ext
        (le_antisymm (cTailTip_index_le hn φ.symm hsymm) (cTailTip_index_le hn φ hi')) ▸ hi'
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro k
    simpa [bTailChain] using map_bTailChain_bTail φ k k (hbtip k) (k.val + 1) le_rfl le_rfl
  · intro k j
    have h := map_bTailChain_bTail φ k k (hbtip k) (k.val - j.val) (by omega) (by omega)
    have hsub : bTailChain Γ n k (k.val - j.val) = .btail k j := by
      simp only [bTailChain, show k.val - j.val ≤ k.val by omega, ↓reduceDIte]
      congr 1; apply Fin.ext; dsimp; have := j.isLt; omega
    rwa [hsub] at h
  · intro i
    simpa [cTailChain] using map_cTailChain_cTail φ i i (hctip i) (i.val + 7) le_rfl le_rfl
  · intro i j
    have h := map_cTailChain_cTail φ i i (hctip i) (i.val + 6 - j.val) (by omega) (by omega)
    have hsub : cTailChain Γ i (i.val + 6 - j.val) = .ctail i j := by
      simp only [cTailChain, show i.val + 6 - j.val ≤ i.val + 6 by omega, ↓reduceDIte]
      congr 1; apply Fin.ext; dsimp; have := j.isLt; omega
    rwa [hsub] at h

private lemma aut_preserves_class {Γ : Type u} [Group Γ] {n : ℕ}
    {φ : anchorCliqueGraph Γ n ≃g anchorCliqueGraph Γ n}
    (hanc : ∀ k : Fin 5, φ (.anchor k) = .anchor k)
    (hbt : ∀ (k : Fin 5) (j : Fin (k.val + 1)), φ (.btail k j) = .btail k j)
    (hclq : ∀ i : Fin n, φ (.clique i) = .clique i)
    (hct : ∀ (i : Fin n) (j : Fin (i.val + 7)), φ (.ctail i j) = .ctail i j)
    (k : Fin 5) {v : AnchorCliqueVert Γ n}
    (hadj : (anchorCliqueGraph Γ n).Adj (.anchor k) v)
    (hna : ∀ m, v ≠ .anchor m) (hnb : ∀ m j, v ≠ .btail m j)
    (hnc : ∀ i, v ≠ .clique i) (hnd : ∀ i j, v ≠ .ctail i j) :
    (anchorCliqueGraph Γ n).Adj (.anchor k) (φ v) ∧
      (∀ m, φ v ≠ .anchor m) ∧ (∀ m j, φ v ≠ .btail m j) ∧
      (∀ i, φ v ≠ .clique i) ∧ (∀ i j, φ v ≠ .ctail i j) :=
  ⟨by have := φ.map_rel_iff.mpr hadj; rwa [hanc k] at this,
    fun m hm ↦ hna m (φ.injective (hm.trans (hanc m).symm)),
    fun m j hmj ↦ hnb m j (φ.injective (hmj.trans (hbt m j).symm)),
    fun i hi ↦ hnc i (φ.injective (hi.trans (hclq i).symm)),
    fun i j hij ↦ hnd i j (φ.injective (hij.trans (hct i j).symm))⟩

private lemma aut_preserves_classes {Γ : Type u} [Group Γ] {n : ℕ} (hn : 2 ≤ n)
    (φ : anchorCliqueGraph Γ n ≃g anchorCliqueGraph Γ n) :
    (∀ g : Γ, ∃ g' : Γ, φ (.vert g) = .vert g') ∧
    (∀ g s : Γ, ∃ g' s' : Γ, φ (.arcA g s) = .arcA g' s') ∧
    (∀ g s : Γ, ∃ g' s' : Γ, φ (.arcB g s) = .arcB g' s') ∧
    (∀ s : Γ, ∃ s' : Γ, φ (.color s) = .color s') ∧
    (∀ s : Γ, ∃ s' : Γ, φ (.step s) = .step s') := by
  obtain ⟨hanc, hbt, hclq, hct⟩ := aut_fixes_anchors_tails_clique hn φ
  refine ⟨fun g ↦ ?_, fun g s ↦ ?_, fun g s ↦ ?_, fun s ↦ ?_, fun s ↦ ?_⟩
  · obtain ⟨_, hna, hnb, hnc, hnd⟩ := aut_preserves_class hanc hbt hclq hct 0
      ((anchorCliqueGraph_adj_anchor_vert 0 g).mpr rfl)
      (by simp) (by simp) (by simp) (by simp)
    cases hφ : φ (.vert g) with
    | anchor m => exact (hna m hφ).elim
    | btail m j => exact (hnb m j hφ).elim
    | clique i => exact (hnc i hφ).elim
    | ctail i j => exact (hnd i j hφ).elim
    | _ => simp_all
  · obtain ⟨_, hna, hnb, hnc, hnd⟩ := aut_preserves_class hanc hbt hclq hct 1
      ((anchorCliqueGraph_adj_anchor_arcA 1 g s).mpr rfl)
      (by simp) (by simp) (by simp) (by simp)
    cases hφ : φ (.arcA g s) with
    | anchor m => exact (hna m hφ).elim
    | btail m j => exact (hnb m j hφ).elim
    | clique i => exact (hnc i hφ).elim
    | ctail i j => exact (hnd i j hφ).elim
    | _ => simp_all
  · obtain ⟨_, hna, hnb, hnc, hnd⟩ := aut_preserves_class hanc hbt hclq hct 2
      ((anchorCliqueGraph_adj_anchor_arcB 2 g s).mpr rfl)
      (by simp) (by simp) (by simp) (by simp)
    cases hφ : φ (.arcB g s) with
    | anchor m => exact (hna m hφ).elim
    | btail m j => exact (hnb m j hφ).elim
    | clique i => exact (hnc i hφ).elim
    | ctail i j => exact (hnd i j hφ).elim
    | _ => simp_all
  · obtain ⟨_, hna, hnb, hnc, hnd⟩ := aut_preserves_class hanc hbt hclq hct 3
      ((anchorCliqueGraph_adj_anchor_color 3 s).mpr rfl)
      (by simp) (by simp) (by simp) (by simp)
    cases hφ : φ (.color s) with
    | anchor m => exact (hna m hφ).elim
    | btail m j => exact (hnb m j hφ).elim
    | clique i => exact (hnc i hφ).elim
    | ctail i j => exact (hnd i j hφ).elim
    | _ => simp_all
  · obtain ⟨_, hna, hnb, hnc, hnd⟩ := aut_preserves_class hanc hbt hclq hct 4
      ((anchorCliqueGraph_adj_anchor_step 4 s).mpr rfl)
      (by simp) (by simp) (by simp) (by simp)
    cases hφ : φ (.step s) with
    | anchor m => exact (hna m hφ).elim
    | btail m j => exact (hnb m j hφ).elim
    | clique i => exact (hnc i hφ).elim
    | ctail i j => exact (hnd i j hφ).elim
    | _ => simp_all

private noncomputable def liftClassEquiv {Γ : Type u} [Group Γ] {n : ℕ}
    {φ : anchorCliqueGraph Γ n ≃g anchorCliqueGraph Γ n}
    {ι : Γ → AnchorCliqueVert Γ n} (hι : Function.Injective ι)
    (hfwd : ∀ s : Γ, ∃ s' : Γ, φ (ι s) = ι s')
    (hinv : ∀ s : Γ, ∃ s' : Γ, φ.symm (ι s) = ι s') : Γ ≃ Γ where
  toFun s := Classical.choose (hfwd s)
  invFun s := Classical.choose (hinv s)
  left_inv s := hι <| (Classical.choose_spec (hinv _)).symm.trans <| by
    simpa using (congrArg φ.symm (Classical.choose_spec (hfwd s))).symm
  right_inv s := hι <| (Classical.choose_spec (hfwd _)).symm.trans <| by
    simpa using (congrArg φ (Classical.choose_spec (hinv s))).symm

private lemma aut_fixes_step_and_color {Γ : Type u} [Group Γ] {n : ℕ} (hn : 2 ≤ n)
    (φ : anchorCliqueGraph Γ n ≃g anchorCliqueGraph Γ n) :
    (∀ s : Γ, φ (.step s) = .step s) ∧ (∀ s : Γ, φ (.color s) = .color s) := by
  obtain ⟨_, _, _, hcol, hstp⟩ := aut_preserves_classes hn φ
  obtain ⟨_, _, _, hcol_inv, hstp_inv⟩ := aut_preserves_classes hn φ.symm
  let π : Γ ≃ Γ := liftClassEquiv (fun _ _ ↦ AnchorCliqueVert.step.inj) hstp hstp_inv
  have hπ_spec : ∀ s : Γ, φ (.step s) = .step (π s) := fun s ↦ Classical.choose_spec (hstp s)
  let τ : Γ ≃ Γ := liftClassEquiv (fun _ _ ↦ AnchorCliqueVert.color.inj) hcol hcol_inv
  have hτ_spec : ∀ s : Γ, φ (.color s) = .color (τ s) := fun s ↦ Classical.choose_spec (hcol s)
  have hπ_order : ∀ s₁ s₂ : Γ, acLe s₁ s₂ ↔ acLe (π s₁) (π s₂) := fun s₁ s₂ ↦ by
    rw [acLe_iff_forall s₁ s₂, acLe_iff_forall (π s₁) (π s₂)]
    simp_rw [← anchorCliqueGraph_adj_step_color (Γ := Γ) (n := n)]
    refine ⟨fun h t' ht' ↦ ?_, fun h t ht ↦ ?_⟩
    · have ht₂ := h (τ.symm t')
        (by rwa [← φ.map_rel_iff, hπ_spec, hτ_spec, τ.apply_symm_apply])
      rwa [← φ.map_rel_iff, hπ_spec, hτ_spec, τ.apply_symm_apply] at ht₂
    · have ht₂ := h (τ t) (by rwa [← hπ_spec, ← hτ_spec, φ.map_rel_iff])
      rwa [← hπ_spec, ← hτ_spec, φ.map_rel_iff] at ht₂
  have hstp_fix : ∀ s : Γ, φ (.step s) = .step s :=
    fun s ↦ (hπ_spec s).trans (congrArg AnchorCliqueVert.step (eq_of_acLe_equiv π hπ_order s))
  refine ⟨hstp_fix, fun t ↦ ?_⟩
  have hiff : ∀ s : Γ, acLe t s ↔ acLe (τ t) s := fun s ↦ by
    rw [← anchorCliqueGraph_adj_step_color (Γ := Γ) (n := n),
      ← anchorCliqueGraph_adj_step_color (Γ := Γ) (n := n)]
    conv_lhs => rw [← φ.map_rel_iff, hstp_fix, hτ_spec]
  rw [hτ_spec, acLe_antisymm ((hiff t).mp (acLe_refl t))
    ((hiff (τ t)).mpr (acLe_refl (τ t)))]

private lemma aut_anchorClique_eq_lift {Γ : Type u} [Group Γ] {n : ℕ} (hn : 2 ≤ n)
    (φ : anchorCliqueGraph Γ n ≃g anchorCliqueGraph Γ n) :
    ∃ h : Γ, liftAutAnchorClique Γ n h = φ := by
  classical
  obtain ⟨hanc, hbt, hclq, hct⟩ := aut_fixes_anchors_tails_clique hn φ
  obtain ⟨hv, ha, hb, _, _⟩ := aut_preserves_classes hn φ
  obtain ⟨hstp, hcol⟩ := aut_fixes_step_and_color hn φ
  let α : Γ → Γ := fun g ↦ Classical.choose (hv g)
  have hα : ∀ g : Γ, φ (.vert g) = .vert (α g) := fun g ↦ Classical.choose_spec (hv g)
  have hA : ∀ g s : Γ, φ (.arcA g s) = .arcA (α g) s := fun g s ↦ by
    obtain ⟨g', s', hgs⟩ := ha g s
    have hadj_v : (anchorCliqueGraph Γ n).Adj (.vert (α g)) (.arcA g' s') := by
      rw [← hα, ← hgs, φ.map_rel_iff]
      exact (anchorCliqueGraph_adj_vert_arcA g g s).mpr rfl
    have hadj_c : (anchorCliqueGraph Γ n).Adj (.arcA g' s') (.color s) := by
      rw [← hgs, ← hcol s, φ.map_rel_iff]
      exact (anchorCliqueGraph_adj_arcA_color g s s).mpr rfl
    rw [hgs, ← (anchorCliqueGraph_adj_vert_arcA _ _ _).mp hadj_v,
      (anchorCliqueGraph_adj_arcA_color _ _ _).mp hadj_c]
  have hB : ∀ g s : Γ, φ (.arcB g s) = .arcB (α g) s := fun g s ↦ by
    obtain ⟨g', s', hgs⟩ := hb g s
    have hadj_a : (anchorCliqueGraph Γ n).Adj (.arcA (α g) s) (.arcB g' s') := by
      rw [← hA, ← hgs, φ.map_rel_iff]
      exact (anchorCliqueGraph_adj_arcA_arcB g s g s).mpr ⟨rfl, rfl⟩
    obtain ⟨hg', hs'⟩ := (anchorCliqueGraph_adj_arcA_arcB _ _ _ _).mp hadj_a
    rw [hgs, ← hg', ← hs']
  have hmul : ∀ g s : Γ, α (g * s) = α g * s := fun g s ↦ by
    have hadj_bv : (anchorCliqueGraph Γ n).Adj (.arcB (α g) s) (.vert (α (g * s))) := by
      rw [← hB, ← hα, φ.map_rel_iff]
      exact (anchorCliqueGraph_adj_arcB_vert g s (g * s)).mpr rfl
    exact ((anchorCliqueGraph_adj_arcB_vert _ _ _).mp hadj_bv).symm
  refine ⟨α 1, ?_⟩
  have hα_mul : ∀ g : Γ, α g = α 1 * g := fun g ↦ by simpa using hmul 1 g
  apply RelIso.ext
  intro v
  cases v with
  | vert g => rw [liftAutAnchorClique_vert, hα, ← hα_mul]
  | arcA g s => rw [liftAutAnchorClique_arcA, hA, ← hα_mul]
  | arcB g s => rw [liftAutAnchorClique_arcB, hB, ← hα_mul]
  | color s => rw [liftAutAnchorClique_color, hcol]
  | step s => rw [liftAutAnchorClique_step, hstp]
  | anchor k => rw [liftAutAnchorClique_anchor, hanc]
  | btail k j => rw [liftAutAnchorClique_btail, hbt]
  | clique i => rw [liftAutAnchorClique_clique, hclq]
  | ctail i j => rw [liftAutAnchorClique_ctail, hct]

/-- Canonical group isomorphism `Γ ≃* (anchorCliqueGraph Γ n ≃g anchorCliqueGraph Γ n)` for every
`2 ≤ n` and every (possibly infinite) group `Γ : Type u`. -/
@[expose] noncomputable def anchorCliqueAutMulEquiv (Γ : Type u) [Group Γ] {n : ℕ} (hn : 2 ≤ n) :
    Γ ≃* (anchorCliqueGraph Γ n ≃g anchorCliqueGraph Γ n) :=
  MulEquiv.ofBijective
    ({ toFun := liftAutAnchorClique Γ n
       map_one' := RelIso.ext fun v ↦ by
         cases v <;> simp [liftAutAnchorClique, AnchorCliqueVert.leftMul]
       map_mul' := fun h₁ h₂ ↦ RelIso.ext fun v ↦ by
         cases v <;> simp [liftAutAnchorClique, AnchorCliqueVert.leftMul, mul_assoc] } :
      Γ →* (anchorCliqueGraph Γ n ≃g anchorCliqueGraph Γ n))
    ⟨fun h₁ h₂ heq ↦ by
      have h : liftAutAnchorClique Γ n h₁ (.vert 1) = liftAutAnchorClique Γ n h₂ (.vert 1) :=
        DFunLike.congr_fun heq (.vert 1)
      rw [liftAutAnchorClique_vert, liftAutAnchorClique_vert, mul_one, mul_one] at h
      exact AnchorCliqueVert.vert.inj h,
     fun φ ↦ by exact aut_anchorClique_eq_lift hn φ⟩

@[simp, grind =] theorem anchorCliqueAutMulEquiv_apply (Γ : Type u) [Group Γ] {n : ℕ}
    (hn : 2 ≤ n) (h : Γ) :
    anchorCliqueAutMulEquiv Γ hn h = liftAutAnchorClique Γ n h := by rfl

/-- **Arbitrary-Group Extension (`arXiv:2501.09779`, de Groot–Sabidussi + clique-augmentation)**:
for every group `Γ : Type u` (possibly infinite) and every `k : ℕ`, there exists a connected simple
graph `H` (in the same universe `u`) with `Nonempty (Γ ≃* (H ≃g H))`, containing a `k`-clique
(`¬ H.CliqueFree k`), and satisfying `(k : ℕ∞) ≤ H.chromaticNumber`. -/
theorem exists_connected_clique_ge_of_group (Γ : Type u) [Group Γ] (k : ℕ) :
    ∃ (W : Type u) (H : SimpleGraph W),
      H.Connected ∧ ¬ H.CliqueFree k ∧ (k : ℕ∞) ≤ H.chromaticNumber ∧
        Nonempty (Γ ≃* (H ≃g H)) := by
  let n : ℕ := max 2 k
  have hnk : k ≤ n := le_max_right _ _
  have hcf : ¬ (anchorCliqueGraph Γ n).CliqueFree k := fun h ↦
    not_cliqueFree_anchorCliqueGraph Γ n (h.mono hnk)
  have hchrom : (k : ℕ∞) ≤ (anchorCliqueGraph Γ n).chromaticNumber :=
    (Nat.cast_le.mpr hnk).trans (natCast_le_chromaticNumber_anchorCliqueGraph Γ n)
  exact ⟨AnchorCliqueVert Γ n, anchorCliqueGraph Γ n, anchorCliqueGraph_connected Γ n,
    hcf, hchrom, ⟨anchorCliqueAutMulEquiv Γ (le_max_left 2 k)⟩⟩

/-- **Corollary 2 (`arXiv:2501.09779`, line 25, arbitrary-cardinality graph version)**:
for any simple graph `G : SimpleGraph V` (finite or infinite) and any `k : ℕ`, there exists a
connected simple graph `H` (in the same universe `u`) with `(H ≃g H) ≃* (G ≃g G)`, containing a
`k`-clique (`¬ H.CliqueFree k`), and satisfying `(k : ℕ∞) ≤ H.chromaticNumber`. -/
theorem exists_connected_clique_ge_and_autEquiv_of_graph {V : Type u} (G : SimpleGraph V) (k : ℕ) :
    ∃ (W : Type u) (H : SimpleGraph W),
      H.Connected ∧ ¬ H.CliqueFree k ∧ (k : ℕ∞) ≤ H.chromaticNumber ∧
        Nonempty ((H ≃g H) ≃* (G ≃g G)) := by
  obtain ⟨W, H, hconn, hcf, hchrom, ⟨iso⟩⟩ := exists_connected_clique_ge_of_group (G ≃g G) k
  exact ⟨W, H, hconn, hcf, hchrom, ⟨iso.symm⟩⟩

/-- Concrete infinite non-abelian group witness `Equiv.Perm ℕ`, realized as the automorphism group
of a connected simple graph containing a `5`-clique with chromatic number at least `5`. -/
theorem witness_perm_nat_clique_ge :
    ∃ (W : Type) (H : SimpleGraph W),
      H.Connected ∧ ¬ H.CliqueFree 5 ∧ (5 : ℕ∞) ≤ H.chromaticNumber ∧
        Nonempty (Equiv.Perm ℕ ≃* (H ≃g H)) :=
  exists_connected_clique_ge_of_group (Equiv.Perm ℕ) 5

end AnchorCliqueRigidity

end Papers.arxiv_2501_09779
