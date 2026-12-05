module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yisai Xue, "A directed
   Andrásfai-Erdős-Sós theorem and chromatic profiles of oriented cycles", arXiv:2509.07760,
   https://arxiv.org/abs/2509.07760. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2509_07760.Defs

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Pentagon Lower Bounds, Path Homomorphism, and Dense Family Intersection

Formalization of Section 4 (Part 1) of Yisai Xue, *"A directed Andrásfai–Erdős–Sós theorem and
chromatic profiles of oriented cycles"* (`arXiv:2509.07760`), proved under standard Lean axioms:

1. Construction `B_n` (`bGraph n`) and its `C'_5`-freeness, minimum out-degree
   `⌊(n - 2) / 3⌋`, and chromatic number `3` (`n ≥ 3`).
2. Construction `\overrightarrow{C}_3[n_1, n_2, n_3]` (`blowupC3 n`) and its
   `{C''_5, C'''_5}`-freeness, minimum out-degree `⌊n / 3⌋`, and chromatic number `3` (`n ≥ 3`).
3. Homomorphism of every oriented path on `k + 1` vertices (`k ≥ 1`) to a directed path
   `\overrightarrow{P}_t` with `1 ≤ t ≤ k` (`orientedPath_hom_directed`).
4. Dense family intersection lemma (`dense_family_exists_inter`) via double counting and
   pigeonhole.
5. Repaired directed path blow-up embedding (`exists_directedPath_layers_of_minOutDegree` and
   `containsCopy_digraphBlowup_orientedPath_of_minOutDegree`) for sufficiently large `n`.

## Source correspondence

- `main.tex` (`arXiv:2509.07760`, lines 787–865):
  - `\label{cons3}`, `\label{prop:3.2}`: `bGraph`, `bGraph_isLoopless`, `bGraph_c5OneBack_isFree`,
    `bGraph_minOutDegree`, `bGraph_chromaticNumber`.
  - `\label{cons4}`, `\label{prop:3.3}`: `c3Directed`, `blowupC3Sizes`, `blowupC3`,
    `blowupC3_c5TwoBack_isFree`, `blowupC3_c5TwoSinkTwoSource_isFree`, `blowupC3_minOutDegree`,
    `blowupC3_chromaticNumber`.
  - `\label{fact}`: `orientedPath_hom_directed`.
  - `\label{prop:intersection}`: `dense_family_exists_inter`, `dense_family_exists_inter_ncard`.
  - `\label{cor:path-hom}` (repaired): `exists_directedPath_layers_of_minOutDegree`,
    `containsCopy_digraphBlowup_orientedPath_of_minOutDegree`.

## Formalization Notes

See `README.md#formalization-notes` for `cor:path-hom`: the literal statement requiring
`|X_i| ≥ α' n` for every layer `i` fails already for `k = 2` on Walsh–Hadamard / Paley-type
tournaments; the repaired theorem guarantees `|X_i| ≥ s` for all layers, linear size `α' n` on the
final layer `X_{k-1}`, and sufficiently large `n ≥ N₀`.
-/

public section

namespace Papers.arxiv_2509_07760

open Finset Function

/-! ### Construction `B_n` and Proposition 3.2 (`cons3`, `prop:3.2`) -/

section ConstructionB

/-- Construction `B_n`: vertices `{u, v} ∪ X ∪ Y ∪ Z` with `|X| = ⌈(n - 2)/3⌉`,
`|Y| = ⌊(n - 2)/3⌋`, `|Z| = n - 2 - |X| - |Y|`, and arcs `u → v`, `{u, v} → X`, `X → Y`,
and `Y ↔ Z`. -/
def bGraph (n : ℕ) :
    Digraph (Fin 2 ⊕ Fin ((n - 2 + 2) / 3) ⊕ Fin ((n - 2) / 3) ⊕
      Fin (n - 2 - (n - 2 + 2) / 3 - (n - 2) / 3)) where
  Adj a b := match a, b with
    | .inl u, .inl v => u = 0 ∧ v = 1
    | .inl _, .inr (.inl _) => True
    | .inr (.inl _), .inr (.inr (.inl _)) => True
    | .inr (.inr (.inl _)), .inr (.inr (.inr _)) => True
    | .inr (.inr (.inr _)), .inr (.inr (.inl _)) => True
    | _, _ => False

lemma bGraph_def (n : ℕ) :
    bGraph n =
      ⟨fun a b ↦ match a, b with
        | .inl u, .inl v => u = 0 ∧ v = 1
        | .inl _, .inr (.inl _) => True
        | .inr (.inl _), .inr (.inr (.inl _)) => True
        | .inr (.inr (.inl _)), .inr (.inr (.inr _)) => True
        | .inr (.inr (.inr _)), .inr (.inr (.inl _)) => True
        | _, _ => False⟩ := by
  rfl

@[simp, grind =]
theorem bGraph_adj (n : ℕ)
    (a b : Fin 2 ⊕ Fin ((n - 2 + 2) / 3) ⊕ Fin ((n - 2) / 3) ⊕
      Fin (n - 2 - (n - 2 + 2) / 3 - (n - 2) / 3)) :
    (bGraph n).Adj a b ↔
      match a, b with
        | .inl u, .inl v => u = 0 ∧ v = 1
        | .inl _, .inr (.inl _) => True
        | .inr (.inl _), .inr (.inr (.inl _)) => True
        | .inr (.inr (.inl _)), .inr (.inr (.inr _)) => True
        | .inr (.inr (.inr _)), .inr (.inr (.inl _)) => True
        | _, _ => False := by
  rfl

instance instDecidableRelBGraphAdj (n : ℕ) : DecidableRel (bGraph n).Adj := by
  intro a b
  rw [bGraph_adj]
  rcases a with u | x | y | z <;> rcases b with v | x' | y' | z' <;> infer_instance

/-- For `n ≥ 2`, `B_n` has exactly `n` vertices. -/
theorem bGraph_card_vertex (n : ℕ) (hn : 2 ≤ n) :
    Fintype.card (Fin 2 ⊕ Fin ((n - 2 + 2) / 3) ⊕ Fin ((n - 2) / 3) ⊕
      Fin (n - 2 - (n - 2 + 2) / 3 - (n - 2) / 3)) = n := by
  simp only [Fintype.card_sum, Fintype.card_fin]
  omega

/-- `B_n` is loopless for all `n`. -/
theorem bGraph_isLoopless (n : ℕ) : (bGraph n).IsLoopless := by
  intro a ha
  rw [bGraph_adj] at ha
  rcases a with u | x | y | z
  · fin_cases u <;> simp at ha
  all_goals exact ha

private def bGraphModel : Digraph (Fin 5) where
  Adj i j :=
    (i = 0 ∧ j = 1) ∨ ((i = 0 ∨ i = 1) ∧ j = 2) ∨ (i = 2 ∧ j = 3) ∨
      (i = 3 ∧ j = 4) ∨ (i = 4 ∧ j = 3)

private def bGraphToModel (n : ℕ) :
    (bGraph n).Hom bGraphModel where
  toFun
    | .inl u => if u = 0 then 0 else 1
    | .inr (.inl _) => 2
    | .inr (.inr (.inl _)) => 3
    | .inr (.inr (.inr _)) => 4
  map_rel' {a b} hab := by
    rw [bGraph_adj] at hab
    rcases a with u | x | y | z <;> rcases b with v | x' | y' | z' <;> dsimp
    · rcases hab with ⟨rfl, rfl⟩; exact .inl ⟨rfl, rfl⟩
    · fin_cases u <;> exact .inr (.inl ⟨by simp, rfl⟩)
    · exact False.elim hab
    · exact False.elim hab
    · exact False.elim hab
    · exact False.elim hab
    · exact .inr (.inr (.inl ⟨rfl, rfl⟩))
    · exact False.elim hab
    · exact False.elim hab
    · exact False.elim hab
    · exact False.elim hab
    · exact .inr (.inr (.inr (.inl ⟨rfl, rfl⟩)))
    · exact False.elim hab
    · exact False.elim hab
    · exact .inr (.inr (.inr (.inr ⟨rfl, rfl⟩)))
    · exact False.elim hab

private lemma isEmpty_c5OneBack_hom_bGraphModel : IsEmpty (c5OneBack.Hom bGraphModel) := by
  refine ⟨fun φ ↦ ?_⟩
  have h01 : bGraphModel.Adj (φ 0) (φ 1) := φ.map_rel (by
    rw [c5OneBack_def, Digraph.orientedCycle_adj]; exact .inl ⟨rfl, by decide⟩)
  have h12 : bGraphModel.Adj (φ 1) (φ 2) := φ.map_rel (by
    rw [c5OneBack_def, Digraph.orientedCycle_adj]; exact .inl ⟨rfl, by decide⟩)
  have h23 : bGraphModel.Adj (φ 2) (φ 3) := φ.map_rel (by
    rw [c5OneBack_def, Digraph.orientedCycle_adj]; exact .inl ⟨rfl, by decide⟩)
  have h34 : bGraphModel.Adj (φ 3) (φ 4) := φ.map_rel (by
    rw [c5OneBack_def, Digraph.orientedCycle_adj]; exact .inl ⟨rfl, by decide⟩)
  have h04 : bGraphModel.Adj (φ 0) (φ 4) := φ.map_rel (by
    rw [c5OneBack_def, Digraph.orientedCycle_adj]; exact .inr ⟨rfl, by decide⟩)
  dsimp [bGraphModel] at h01 h12 h23 h34 h04
  rcases h01 with ⟨h0, h1⟩ | ⟨h0 | h0, h1⟩ | ⟨h0, h1⟩ | ⟨h0, h1⟩ | ⟨h0, h1⟩
  · rw [h0] at h04; rw [h1] at h12
    rcases h12 with ⟨h1', _⟩ | ⟨h1' | h1', h2⟩ | ⟨h1', _⟩ | ⟨h1', _⟩ | ⟨h1', _⟩ <;>
      try exact absurd h1' (by decide)
    rw [h2] at h23
    rcases h23 with ⟨h2', _⟩ | ⟨h2' | h2', _⟩ | ⟨_, h3⟩ | ⟨h2', _⟩ | ⟨h2', _⟩ <;>
      try exact absurd h2' (by decide)
    rw [h3] at h34
    rcases h34 with ⟨h3', _⟩ | ⟨h3' | h3', _⟩ | ⟨h3', _⟩ | ⟨_, h4⟩ | ⟨h3', _⟩ <;>
      try exact absurd h3' (by decide)
    rw [h4] at h04
    rcases h04 with ⟨_, h4'⟩ | ⟨_, h4'⟩ | ⟨h0', _⟩ | ⟨h0', _⟩ | ⟨h0', _⟩ <;>
      exact absurd (by first | exact h4' | exact h0') (by decide)
  · rw [h0] at h04; rw [h1] at h12
    rcases h12 with ⟨h1', _⟩ | ⟨h1' | h1', _⟩ | ⟨_, h2⟩ | ⟨h1', _⟩ | ⟨h1', _⟩ <;>
      try exact absurd h1' (by decide)
    rw [h2] at h23
    rcases h23 with ⟨h2', _⟩ | ⟨h2' | h2', _⟩ | ⟨h2', _⟩ | ⟨_, h3⟩ | ⟨h2', _⟩ <;>
      try exact absurd h2' (by decide)
    rw [h3] at h34
    rcases h34 with ⟨h3', _⟩ | ⟨h3' | h3', _⟩ | ⟨h3', _⟩ | ⟨h3', _⟩ | ⟨_, h4⟩ <;>
      try exact absurd h3' (by decide)
    rw [h4] at h04
    rcases h04 with ⟨_, h4'⟩ | ⟨_, h4'⟩ | ⟨h0', _⟩ | ⟨h0', _⟩ | ⟨h0', _⟩ <;>
      exact absurd (by first | exact h4' | exact h0') (by decide)
  · rw [h0] at h04; rw [h1] at h12
    rcases h12 with ⟨h1', _⟩ | ⟨h1' | h1', _⟩ | ⟨_, h2⟩ | ⟨h1', _⟩ | ⟨h1', _⟩ <;>
      try exact absurd h1' (by decide)
    rw [h2] at h23
    rcases h23 with ⟨h2', _⟩ | ⟨h2' | h2', _⟩ | ⟨h2', _⟩ | ⟨_, h3⟩ | ⟨h2', _⟩ <;>
      try exact absurd h2' (by decide)
    rw [h3] at h34
    rcases h34 with ⟨h3', _⟩ | ⟨h3' | h3', _⟩ | ⟨h3', _⟩ | ⟨h3', _⟩ | ⟨_, h4⟩ <;>
      try exact absurd h3' (by decide)
    rw [h4] at h04
    rcases h04 with ⟨_, h4'⟩ | ⟨_, h4'⟩ | ⟨h0', _⟩ | ⟨h0', _⟩ | ⟨h0', _⟩ <;>
      exact absurd (by first | exact h4' | exact h0') (by decide)
  · rw [h0] at h04; rw [h1] at h12
    rcases h12 with ⟨h1', _⟩ | ⟨h1' | h1', _⟩ | ⟨h1', _⟩ | ⟨_, h2⟩ | ⟨h1', _⟩ <;>
      try exact absurd h1' (by decide)
    rw [h2] at h23
    rcases h23 with ⟨h2', _⟩ | ⟨h2' | h2', _⟩ | ⟨h2', _⟩ | ⟨h2', _⟩ | ⟨_, h3⟩ <;>
      try exact absurd h2' (by decide)
    rw [h3] at h34
    rcases h34 with ⟨h3', _⟩ | ⟨h3' | h3', _⟩ | ⟨h3', _⟩ | ⟨_, h4⟩ | ⟨h3', _⟩ <;>
      try exact absurd h3' (by decide)
    rw [h4] at h04
    rcases h04 with ⟨h0', _⟩ | ⟨h0' | h0', _⟩ | ⟨_, h4'⟩ | ⟨h0', _⟩ | ⟨h0', _⟩ <;>
      exact absurd (by first | exact h4' | exact h0') (by decide)
  · rw [h0] at h04; rw [h1] at h12
    rcases h12 with ⟨h1', _⟩ | ⟨h1' | h1', _⟩ | ⟨h1', _⟩ | ⟨h1', _⟩ | ⟨_, h2⟩ <;>
      try exact absurd h1' (by decide)
    rw [h2] at h23
    rcases h23 with ⟨h2', _⟩ | ⟨h2' | h2', _⟩ | ⟨h2', _⟩ | ⟨_, h3⟩ | ⟨h2', _⟩ <;>
      try exact absurd h2' (by decide)
    rw [h3] at h34
    rcases h34 with ⟨h3', _⟩ | ⟨h3' | h3', _⟩ | ⟨h3', _⟩ | ⟨h3', _⟩ | ⟨_, h4⟩ <;>
      try exact absurd h3' (by decide)
    rw [h4] at h04
    rcases h04 with ⟨h0', _⟩ | ⟨h0' | h0', _⟩ | ⟨h0', _⟩ | ⟨_, h4'⟩ | ⟨h0', _⟩ <;>
      exact absurd (by first | exact h4' | exact h0') (by decide)
  · rw [h0] at h04; rw [h1] at h12
    rcases h12 with ⟨h1', _⟩ | ⟨h1' | h1', _⟩ | ⟨h1', _⟩ | ⟨_, h2⟩ | ⟨h1', _⟩ <;>
      try exact absurd h1' (by decide)
    rw [h2] at h23
    rcases h23 with ⟨h2', _⟩ | ⟨h2' | h2', _⟩ | ⟨h2', _⟩ | ⟨h2', _⟩ | ⟨_, h3⟩ <;>
      try exact absurd h2' (by decide)
    rw [h3] at h34
    rcases h34 with ⟨h3', _⟩ | ⟨h3' | h3', _⟩ | ⟨h3', _⟩ | ⟨_, h4⟩ | ⟨h3', _⟩ <;>
      try exact absurd h3' (by decide)
    rw [h4] at h04
    rcases h04 with ⟨h0', _⟩ | ⟨h0' | h0', _⟩ | ⟨h0', _⟩ | ⟨h0', _⟩ | ⟨_, h4'⟩ <;>
      exact absurd (by first | exact h4' | exact h0') (by decide)

/-- Proposition 3.2 (`prop:3.2`), part 1: `B_n` is `C'_5`-free for all `n`. -/
theorem bGraph_c5OneBack_isFree (n : ℕ) : c5OneBack.IsFree (bGraph n) := by
  rintro ⟨f⟩
  exact isEmpty_c5OneBack_hom_bGraphModel.false ((bGraphToModel n).comp f.toHom)

private lemma bGraph_outDegree_inl_zero (n : ℕ) :
    (bGraph n).outDegree (.inl 0) = 1 + (n - 2 + 2) / 3 := by
  rw [Digraph.outDegree_eq_card_filter]
  suffices h : (univ.filter fun w ↦ (bGraph n).Adj (.inl 0) w).card =
      (Finset.univ : Finset (Unit ⊕ Fin ((n - 2 + 2) / 3))).card by
    simpa using h
  refine (Finset.card_bij
    (fun p _ ↦ match p with | .inl () => .inl 1 | .inr x => .inr (.inl x))
    (fun p _ ↦ ?_) (fun p₁ _ p₂ _ h ↦ ?_) (fun b hb ↦ ?_)).symm
  · rcases p with ⟨⟩ | x <;> simp
  · rcases p₁ with ⟨⟩ | x₁ <;> rcases p₂ with ⟨⟩ | x₂
    · rfl
    · exact absurd h (by simp)
    · exact absurd h (by simp)
    · exact congrArg Sum.inr (Sum.inl.inj (Sum.inr.inj h))
  · rcases b with v | x | y | z
    · simp only [Finset.mem_filter, Finset.mem_univ, bGraph_adj, true_and] at hb
      rcases hb with ⟨_, rfl⟩
      exact ⟨.inl (), Finset.mem_univ _, rfl⟩
    · exact ⟨.inr x, Finset.mem_univ _, rfl⟩
    all_goals simp at hb

private lemma bGraph_outDegree_inl_one (n : ℕ) :
    (bGraph n).outDegree (.inl 1) = (n - 2 + 2) / 3 := by
  rw [Digraph.outDegree_eq_card_filter]
  suffices h : (univ.filter fun w ↦ (bGraph n).Adj (.inl 1) w).card =
      (Finset.univ : Finset (Fin ((n - 2 + 2) / 3))).card by
    simpa using h
  refine (Finset.card_bij (fun x _ ↦ .inr (.inl x))
    (fun x _ ↦ by simp) (fun x₁ _ x₂ _ h ↦ by simpa using h) (fun b hb ↦ ?_)).symm
  rcases b with v | x | y | z
  · simp only [Finset.mem_filter, Finset.mem_univ, bGraph_adj, true_and] at hb
    exact absurd hb.1 (by decide)
  · exact ⟨x, Finset.mem_univ _, rfl⟩
  all_goals simp at hb

private lemma bGraph_outDegree_inr_inl (n : ℕ) (x : Fin ((n - 2 + 2) / 3)) :
    (bGraph n).outDegree (.inr (.inl x)) = (n - 2) / 3 := by
  rw [Digraph.outDegree_eq_card_filter]
  suffices h : (univ.filter fun w ↦ (bGraph n).Adj (.inr (.inl x)) w).card =
      (Finset.univ : Finset (Fin ((n - 2) / 3))).card by
    simpa using h
  refine (Finset.card_bij (fun y _ ↦ .inr (.inr (.inl y)))
    (fun y _ ↦ by simp) (fun y₁ _ y₂ _ h ↦ by simpa using h) (fun b hb ↦ ?_)).symm
  rcases b with v | x' | y | z
  · simp at hb
  · simp at hb
  · exact ⟨y, Finset.mem_univ _, rfl⟩
  · simp at hb

private lemma bGraph_outDegree_inr_inr_inl (n : ℕ) (y : Fin ((n - 2) / 3)) :
    (bGraph n).outDegree (.inr (.inr (.inl y))) = n - 2 - (n - 2 + 2) / 3 - (n - 2) / 3 := by
  rw [Digraph.outDegree_eq_card_filter]
  suffices h : (univ.filter fun w ↦ (bGraph n).Adj (.inr (.inr (.inl y))) w).card =
      (Finset.univ : Finset (Fin (n - 2 - (n - 2 + 2) / 3 - (n - 2) / 3))).card by
    simpa using h
  refine (Finset.card_bij (fun z _ ↦ .inr (.inr (.inr z)))
    (fun z _ ↦ by simp) (fun z₁ _ z₂ _ h ↦ by simpa using h) (fun b hb ↦ ?_)).symm
  rcases b with v | x' | y' | z
  · simp at hb
  · simp at hb
  · simp at hb
  · exact ⟨z, Finset.mem_univ _, rfl⟩

private lemma bGraph_outDegree_inr_inr_inr (n : ℕ)
    (z : Fin (n - 2 - (n - 2 + 2) / 3 - (n - 2) / 3)) :
    (bGraph n).outDegree (.inr (.inr (.inr z))) = (n - 2) / 3 := by
  rw [Digraph.outDegree_eq_card_filter]
  suffices h : (univ.filter fun w ↦ (bGraph n).Adj (.inr (.inr (.inr z))) w).card =
      (Finset.univ : Finset (Fin ((n - 2) / 3))).card by
    simpa using h
  refine (Finset.card_bij (fun y _ ↦ .inr (.inr (.inl y)))
    (fun y _ ↦ by simp) (fun y₁ _ y₂ _ h ↦ by simpa using h) (fun b hb ↦ ?_)).symm
  rcases b with v | x' | y | z'
  · simp at hb
  · simp at hb
  · exact ⟨y, Finset.mem_univ _, rfl⟩
  · simp at hb

/-- Proposition 3.2 (`prop:3.2`), part 2: for `n ≥ 2`, `δ⁺(B_n) = ⌊(n - 2) / 3⌋`. -/
theorem bGraph_minOutDegree (n : ℕ) (hn : 2 ≤ n) :
    (bGraph n).minOutDegree = (n - 2) / 3 := by
  refine le_antisymm ?_ ?_
  · rcases le_or_gt n 2 with hn2 | hn3
    · have heq : n = 2 := by omega
      subst heq
      exact ((bGraph 2).minOutDegree_le (.inl 1)).trans_eq
        (by rw [bGraph_outDegree_inl_one])
    · have hpos : 0 < (n - 2 + 2) / 3 := by omega
      exact ((bGraph n).minOutDegree_le (.inr (.inl ⟨0, hpos⟩))).trans_eq
        (bGraph_outDegree_inr_inl n _)
  · rw [Digraph.le_minOutDegree_iff]
    intro w
    rcases w with u | x | y | z
    · fin_cases u <;> dsimp
      · rw [bGraph_outDegree_inl_zero]; omega
      · rw [bGraph_outDegree_inl_one]; omega
    · rw [bGraph_outDegree_inr_inl]
    · rw [bGraph_outDegree_inr_inr_inl]; omega
    · rw [bGraph_outDegree_inr_inr_inr]

private def bModelColor : Fin 5 → Fin 3
  | 0 => 0
  | 1 => 1
  | 2 => 2
  | 3 => 0
  | 4 => 1

private lemma bModelColor_valid :
    ∀ i j : Fin 5, bGraphModel.Adj i j → bModelColor i ≠ bModelColor j := by
  intro i j hij
  dsimp [bGraphModel] at hij
  fin_cases i <;> fin_cases j <;> simp at hij <;> decide

/-- Proposition 3.2 (`prop:3.2`), part 3: `B_n` is 3-colorable for all `n`. -/
theorem bGraph_colorable_three (n : ℕ) : (bGraph n).toSimpleGraphInclusive.Colorable 3 := by
  refine ⟨SimpleGraph.Coloring.mk (fun a ↦ bModelColor (bGraphToModel n a)) ?_⟩
  intro a b hab
  rw [Digraph.toSimpleGraphInclusive, SimpleGraph.fromRel_adj] at hab
  rcases hab with ⟨_, hadj | hadj⟩
  · exact bModelColor_valid _ _ ((bGraphToModel n).map_rel hadj)
  · exact (bModelColor_valid _ _ ((bGraphToModel n).map_rel hadj)).symm

/-- Proposition 3.2 (`prop:3.2`), part 4: for `n ≥ 3`, `χ(B_n) = 3`. -/
theorem bGraph_chromaticNumber (n : ℕ) (hn : 3 ≤ n) :
    (bGraph n).toSimpleGraphInclusive.chromaticNumber = 3 := by
  refine le_antisymm (bGraph_colorable_three n).chromaticNumber_le ?_
  have hpos : 0 < (n - 2 + 2) / 3 := by omega
  let x₀ : Fin ((n - 2 + 2) / 3) := ⟨0, hpos⟩
  let f : Fin 3 →
      Fin 2 ⊕ Fin ((n - 2 + 2) / 3) ⊕ Fin ((n - 2) / 3) ⊕
        Fin (n - 2 - (n - 2 + 2) / 3 - (n - 2) / 3)
    | 0 => .inl 0
    | 1 => .inl 1
    | 2 => .inr (.inl x₀)
  refine SimpleGraph.le_chromaticNumber_of_pairwise_adj (by simp) f ?_
  intro i j hij
  rw [Digraph.toSimpleGraphInclusive, SimpleGraph.fromRel_adj]
  fin_cases i <;> fin_cases j <;> try exact absurd rfl hij
  all_goals dsimp [f]; exact ⟨by simp, by simp⟩

end ConstructionB

/-! ### Construction `\overrightarrow{C_3}[n_1, n_2, n_3]` and Proposition 3.3 -/

section ConstructionBlowupC3

/-- The directed 3-cycle `\overrightarrow{C}_3` on `ZMod 3`. -/
def c3Directed : Digraph (ZMod 3) := Digraph.orientedCycle 3 (fun _ ↦ true)

lemma c3Directed_def : c3Directed = Digraph.orientedCycle 3 (fun _ ↦ true) := by rfl

@[simp, grind =]
theorem c3Directed_adj (i j : ZMod 3) : c3Directed.Adj i j ↔ j = i + 1 := by
  rw [c3Directed_def, Digraph.orientedCycle_adj]
  simp

instance instDecidableRelC3DirectedAdj : DecidableRel c3Directed.Adj :=
  fun i j ↦ decidable_of_iff (j = i + 1) (c3Directed_adj i j).symm

/-- `\overrightarrow{C}_3` is loopless. -/
theorem c3Directed_isLoopless : c3Directed.IsLoopless := by
  rw [c3Directed_def]
  exact Digraph.orientedCycle_isLoopless (by omega) _

/-- Part sizes `n₁ = ⌈n/3⌉`, `n₂ = ⌊n/3⌋`, `n₃ = n - n₁ - n₂` for
`\overrightarrow{C_3}[n_1, n_2, n_3]`. -/
def blowupC3Sizes (n : ℕ) (i : ZMod 3) : ℕ :=
  if i = 0 then (n + 2) / 3
  else if i = 1 then n / 3
  else n - (n + 2) / 3 - n / 3

lemma blowupC3Sizes_def (n : ℕ) :
    blowupC3Sizes n = fun i : ZMod 3 ↦
      if i = 0 then (n + 2) / 3
      else if i = 1 then n / 3
      else n - (n + 2) / 3 - n / 3 := by
  rfl

@[simp] theorem blowupC3Sizes_zero (n : ℕ) : blowupC3Sizes n 0 = (n + 2) / 3 := by
  simp [blowupC3Sizes_def]

@[simp] theorem blowupC3Sizes_one (n : ℕ) : blowupC3Sizes n 1 = n / 3 := by
  rw [blowupC3Sizes_def]
  exact (ite_eq_right_iff.mpr fun h ↦ absurd h (by decide)).trans
    (ite_eq_left_iff.mpr fun h ↦ absurd rfl h)

@[simp] theorem blowupC3Sizes_two (n : ℕ) :
    blowupC3Sizes n 2 = n - (n + 2) / 3 - n / 3 := by
  rw [blowupC3Sizes_def]
  exact (ite_eq_right_iff.mpr fun h ↦ absurd h (by decide)).trans
    (ite_eq_right_iff.mpr fun h ↦ absurd h (by decide))

/-- The three part sizes of `\overrightarrow{C}_3[n_1, n_2, n_3]` sum to `n`. -/
theorem blowupC3Sizes_sum (n : ℕ) : ∑ i : ZMod 3, blowupC3Sizes n i = n := by
  have heq : ∑ i : Fin 3, blowupC3Sizes n (ZMod.finEquiv 3 i) =
      ∑ i : ZMod 3, blowupC3Sizes n i :=
    Fintype.sum_equiv (ZMod.finEquiv 3).toEquiv _ _ (fun _ ↦ rfl)
  rw [← heq, Fin.sum_univ_three]
  have h0 : ZMod.finEquiv 3 0 = 0 := by decide
  have h1 : ZMod.finEquiv 3 1 = 1 := by decide
  have h2 : ZMod.finEquiv 3 2 = 2 := by decide
  rw [h0, h1, h2, blowupC3Sizes_zero, blowupC3Sizes_one, blowupC3Sizes_two]
  omega

/-- Balanced blow-up `\overrightarrow{C_3}[n_1, n_2, n_3]` on `n` vertices. -/
def blowupC3 (n : ℕ) : Digraph (Σ i : ZMod 3, Fin (blowupC3Sizes n i)) :=
  c3Directed.weightedBlowup (blowupC3Sizes n)

lemma blowupC3_def (n : ℕ) :
    blowupC3 n = c3Directed.weightedBlowup (blowupC3Sizes n) := by
  rfl

@[simp, grind =]
theorem blowupC3_adj (n : ℕ) (x y : Σ i : ZMod 3, Fin (blowupC3Sizes n i)) :
    (blowupC3 n).Adj x y ↔ y.1 = x.1 + 1 := by
  rw [blowupC3_def, Digraph.weightedBlowup_adj, c3Directed_adj]

instance instDecidableRelBlowupC3Adj (n : ℕ) : DecidableRel (blowupC3 n).Adj :=
  fun x y ↦ decidable_of_iff (y.1 = x.1 + 1) (blowupC3_adj n x y).symm

/-- `\overrightarrow{C_3}[n_1, n_2, n_3]` has `n` vertices. -/
theorem blowupC3_card_vertex (n : ℕ) :
    Fintype.card (Σ i : ZMod 3, Fin (blowupC3Sizes n i)) = n := by
  simp only [Fintype.card_sigma, Fintype.card_fin]
  exact blowupC3Sizes_sum n

/-- `\overrightarrow{C_3}[n_1, n_2, n_3]` is loopless. -/
theorem blowupC3_isLoopless (n : ℕ) : (blowupC3 n).IsLoopless := by
  rw [blowupC3_def]
  exact c3Directed_isLoopless.weightedBlowup _

private def blowupC3Proj (n : ℕ) : (blowupC3 n).Hom c3Directed where
  toFun := Sigma.fst
  map_rel' {x y} hxy := by
    rw [blowupC3_adj] at hxy
    exact (c3Directed_adj x.1 y.1).mpr hxy

private lemma isEmpty_c5TwoBack_hom_c3Directed : IsEmpty (c5TwoBack.Hom c3Directed) := by
  refine ⟨fun φ ↦ ?_⟩
  have h01 : φ 1 = φ 0 + 1 := (c3Directed_adj _ _).mp (φ.map_rel (by
    rw [c5TwoBack_def, Digraph.orientedCycle_adj]; exact .inl ⟨rfl, by decide⟩))
  have h12 : φ 2 = φ 1 + 1 := (c3Directed_adj _ _).mp (φ.map_rel (by
    rw [c5TwoBack_def, Digraph.orientedCycle_adj]; exact .inl ⟨rfl, by decide⟩))
  have h23 : φ 3 = φ 2 + 1 := (c3Directed_adj _ _).mp (φ.map_rel (by
    rw [c5TwoBack_def, Digraph.orientedCycle_adj]; exact .inl ⟨rfl, by decide⟩))
  have h04 : φ 4 = φ 0 + 1 := (c3Directed_adj _ _).mp (φ.map_rel (by
    rw [c5TwoBack_def, Digraph.orientedCycle_adj]; exact .inr ⟨rfl, by decide⟩))
  have h43 : φ 3 = φ 4 + 1 := (c3Directed_adj _ _).mp (φ.map_rel (by
    rw [c5TwoBack_def, Digraph.orientedCycle_adj]; exact .inr ⟨rfl, by decide⟩))
  have h3a : φ 3 = φ 0 + 3 := by rw [h23, h12, h01]; ring
  have h3b : φ 3 = φ 0 + 2 := by rw [h43, h04]; ring
  have hdiff : (3 : ZMod 3) = 2 := by
    have := h3a.symm.trans h3b
    exact add_left_cancel this
  exact absurd hdiff (by decide)

private lemma isEmpty_c5TwoSinkTwoSource_hom_c3Directed :
    IsEmpty (c5TwoSinkTwoSource.Hom c3Directed) := by
  refine ⟨fun φ ↦ ?_⟩
  have h01 : φ 1 = φ 0 + 1 := (c3Directed_adj _ _).mp (φ.map_rel (by
    rw [c5TwoSinkTwoSource_def, Digraph.orientedCycle_adj]; exact .inl ⟨rfl, by decide⟩))
  have h12 : φ 2 = φ 1 + 1 := (c3Directed_adj _ _).mp (φ.map_rel (by
    rw [c5TwoSinkTwoSource_def, Digraph.orientedCycle_adj]; exact .inl ⟨rfl, by decide⟩))
  have h32 : φ 2 = φ 3 + 1 := (c3Directed_adj _ _).mp (φ.map_rel (by
    rw [c5TwoSinkTwoSource_def, Digraph.orientedCycle_adj]; exact .inr ⟨rfl, by decide⟩))
  have h34 : φ 4 = φ 3 + 1 := (c3Directed_adj _ _).mp (φ.map_rel (by
    rw [c5TwoSinkTwoSource_def, Digraph.orientedCycle_adj]; exact .inl ⟨rfl, by decide⟩))
  have h04 : φ 4 = φ 0 + 1 := (c3Directed_adj _ _).mp (φ.map_rel (by
    rw [c5TwoSinkTwoSource_def, Digraph.orientedCycle_adj]; exact .inr ⟨rfl, by decide⟩))
  have h3 : φ 3 = φ 0 + 1 := by
    have : φ 3 + 1 = φ 0 + 1 + 1 := by rw [← h32, h12, h01]
    exact add_right_cancel this
  have hdiff : (2 : ZMod 3) = 1 := by
    have : φ 0 + 2 = φ 0 + 1 := by
      calc φ 0 + 2 = φ 0 + 1 + 1 := by ring
        _ = φ 3 + 1 := by rw [h3]
        _ = φ 4 := h34.symm
        _ = φ 0 + 1 := h04
    exact add_left_cancel this
  exact absurd hdiff (by decide)

/-- Proposition 3.3 (`prop:3.3`), part 1: `\overrightarrow{C_3}[n_1, n_2, n_3]` is
`C''_5`-free. -/
theorem blowupC3_c5TwoBack_isFree (n : ℕ) : c5TwoBack.IsFree (blowupC3 n) := by
  rintro ⟨f⟩
  exact isEmpty_c5TwoBack_hom_c3Directed.false ((blowupC3Proj n).comp f.toHom)

/-- Proposition 3.3 (`prop:3.3`), part 2: `\overrightarrow{C_3}[n_1, n_2, n_3]` is
`C'''_5`-free. -/
theorem blowupC3_c5TwoSinkTwoSource_isFree (n : ℕ) : c5TwoSinkTwoSource.IsFree (blowupC3 n) := by
  rintro ⟨f⟩
  exact isEmpty_c5TwoSinkTwoSource_hom_c3Directed.false ((blowupC3Proj n).comp f.toHom)

private lemma blowupC3_outDegree_eq (n : ℕ) (x : Σ i : ZMod 3, Fin (blowupC3Sizes n i)) :
    (blowupC3 n).outDegree x = blowupC3Sizes n (x.1 + 1) := by
  rw [Digraph.outDegree_eq_card_filter]
  suffices h : (univ.filter fun y ↦ (blowupC3 n).Adj x y).card =
      (Finset.univ : Finset (Fin (blowupC3Sizes n (x.1 + 1)))).card by
    simpa using h
  refine (Finset.card_bij (fun k _ ↦ ⟨x.1 + 1, k⟩)
    (fun k _ ↦ by simp) (fun k₁ _ k₂ _ h ↦ by simpa using h) (fun y hy ↦ ?_)).symm
  simp only [Finset.mem_filter, Finset.mem_univ, blowupC3_adj, true_and] at hy
  rcases y with ⟨i, k⟩
  dsimp at hy
  subst hy
  exact ⟨k, Finset.mem_univ _, rfl⟩

private lemma zmod3_cases (i : ZMod 3) : i = 0 ∨ i = 1 ∨ i = 2 := by
  fin_cases i <;> tauto

/-- Proposition 3.3 (`prop:3.3`), part 3: `δ⁺(\overrightarrow{C_3}[n_1, n_2, n_3]) = ⌊n / 3⌋`. -/
theorem blowupC3_minOutDegree (n : ℕ) : (blowupC3 n).minOutDegree = n / 3 := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have hempty : IsEmpty (Σ i : ZMod 3, Fin (blowupC3Sizes 0 i)) := by
      refine ⟨fun ⟨i, k⟩ ↦ ?_⟩
      have hk := k.isLt
      rcases zmod3_cases i with rfl | rfl | rfl <;> simp at hk
    rw [Digraph.minOutDegree_def, Set.range_eq_empty_iff.mpr hempty, Nat.sInf_empty]
  · have hpos0 : 0 < blowupC3Sizes n 0 := by rw [blowupC3Sizes_zero]; omega
    have hne : Nonempty (Σ i : ZMod 3, Fin (blowupC3Sizes n i)) := ⟨⟨0, ⟨0, hpos0⟩⟩⟩
    refine le_antisymm ?_ ?_
    · exact ((blowupC3 n).minOutDegree_le ⟨0, ⟨0, hpos0⟩⟩).trans_eq
        (by rw [blowupC3_outDegree_eq]; simp)
    · rw [Digraph.le_minOutDegree_iff]
      intro x
      rw [blowupC3_outDegree_eq]
      rcases zmod3_cases (x.1 + 1) with h | h | h <;> rw [h]
      · rw [blowupC3Sizes_zero]; omega
      · rw [blowupC3Sizes_one]
      · rw [blowupC3Sizes_two]; omega

/-- `\overrightarrow{C_3}[n_1, n_2, n_3]` is 3-colorable for all `n`. -/
theorem blowupC3_colorable_three (n : ℕ) :
    (blowupC3 n).toSimpleGraphInclusive.Colorable 3 := by
  refine ⟨SimpleGraph.Coloring.mk
    (fun x ↦ (⟨x.1.val, ZMod.val_lt x.1⟩ : Fin 3)) ?_⟩
  intro x y hxy heq
  rw [Digraph.toSimpleGraphInclusive, SimpleGraph.fromRel_adj] at hxy
  have hval : x.1.val = y.1.val := congrArg Fin.val heq
  have hfst : x.1 = y.1 := ZMod.val_injective 3 hval
  rcases hxy with ⟨_, hadj | hadj⟩ <;> rw [blowupC3_adj] at hadj <;> rw [hfst] at hadj
  · exact absurd (add_left_cancel ((add_zero y.1).trans hadj)) (by decide)
  · exact absurd (add_left_cancel ((add_zero y.1).trans hadj)) (by decide)

/-- Proposition 3.3 (`prop:3.3`), part 4: for `n ≥ 3`,
`χ(\overrightarrow{C_3}[n_1, n_2, n_3]) = 3`. -/
theorem blowupC3_chromaticNumber (n : ℕ) (hn : 3 ≤ n) :
    (blowupC3 n).toSimpleGraphInclusive.chromaticNumber = 3 := by
  refine le_antisymm (blowupC3_colorable_three n).chromaticNumber_le ?_
  have h0 : 0 < blowupC3Sizes n 0 := by rw [blowupC3Sizes_zero]; omega
  have h1 : 0 < blowupC3Sizes n 1 := by rw [blowupC3Sizes_one]; omega
  have h2 : 0 < blowupC3Sizes n 2 := by rw [blowupC3Sizes_two]; omega
  let f : Fin 3 → Σ i : ZMod 3, Fin (blowupC3Sizes n i)
    | 0 => ⟨0, ⟨0, h0⟩⟩
    | 1 => ⟨1, ⟨0, h1⟩⟩
    | 2 => ⟨2, ⟨0, h2⟩⟩
  refine SimpleGraph.le_chromaticNumber_of_pairwise_adj (by simp) f ?_
  intro i j hij
  rw [Digraph.toSimpleGraphInclusive, SimpleGraph.fromRel_adj]
  fin_cases i <;> fin_cases j <;> try exact absurd rfl hij
  · refine ⟨fun h ↦ ?_, .inl ?_⟩
    · have h' := congrArg Sigma.fst h; dsimp [f] at h'; exact absurd h' (by decide)
    · dsimp [f]; rw [blowupC3_adj]; dsimp only; decide
  · refine ⟨fun h ↦ ?_, .inr ?_⟩
    · have h' := congrArg Sigma.fst h; dsimp [f] at h'; exact absurd h' (by decide)
    · dsimp [f]; rw [blowupC3_adj]; dsimp only; decide
  · refine ⟨fun h ↦ ?_, .inr ?_⟩
    · have h' := congrArg Sigma.fst h; dsimp [f] at h'; exact absurd h' (by decide)
    · dsimp [f]; rw [blowupC3_adj]; dsimp only; decide
  · refine ⟨fun h ↦ ?_, .inl ?_⟩
    · have h' := congrArg Sigma.fst h; dsimp [f] at h'; exact absurd h' (by decide)
    · dsimp [f]; rw [blowupC3_adj]; dsimp only; decide
  · refine ⟨fun h ↦ ?_, .inl ?_⟩
    · have h' := congrArg Sigma.fst h; dsimp [f] at h'; exact absurd h' (by decide)
    · dsimp [f]; rw [blowupC3_adj]; dsimp only; decide
  · refine ⟨fun h ↦ ?_, .inr ?_⟩
    · have h' := congrArg Sigma.fst h; dsimp [f] at h'; exact absurd h' (by decide)
    · dsimp [f]; rw [blowupC3_adj]; dsimp only; decide

end ConstructionBlowupC3

/-! ### Oriented Path Homomorphism (`fact`) -/

section PathHomomorphism

private lemma orientedPath_hom_directed_aux (k : ℕ) (dirs : Fin k → Bool) :
    ∃ t : ℕ, min 1 k ≤ t ∧ t ≤ k ∧
      Nonempty ((Digraph.orientedPath k dirs).Hom (Digraph.orientedPath t (fun _ ↦ true))) := by
  induction k with
  | zero =>
    have hdirs : dirs = fun _ ↦ true := funext fun i ↦ i.elim0
    refine ⟨0, by omega, le_rfl, ⟨⟨id, fun {a b} hab ↦ by simp [hdirs] at hab⟩⟩⟩
  | succ k ih =>
    let dirs' : Fin k → Bool := fun j ↦ dirs j.castSucc
    obtain ⟨t', _, ht', ⟨φ'⟩⟩ := ih dirs'
    refine ⟨t' + 1, by omega, Nat.succ_le_succ ht', ⟨?_⟩⟩
    by_cases hlast : dirs (Fin.last k) = true
    · refine ⟨Fin.snoc (fun i ↦ (φ' i).castSucc) (φ' (Fin.last k)).succ, ?_⟩
      intro a b hab
      rw [Digraph.orientedPath_adj] at hab ⊢
      have ha_lt := a.isLt
      have hb_lt := b.isLt
      rcases hab with ⟨ha, hba, hdir⟩ | ⟨hb, hab_val, hdir⟩
      · by_cases hak : a.val < k
        · let a' : Fin (k + 1) := ⟨a.val, by omega⟩
          let b' : Fin (k + 1) := ⟨b.val, by omega⟩
          have hadj' : (Digraph.orientedPath k dirs').Adj a' b' := by
            rw [Digraph.orientedPath_adj]; exact .inl ⟨hak, hba, hdir⟩
          have hmap := φ'.map_rel hadj'
          rw [Digraph.orientedPath_adj] at hmap
          rcases hmap with ⟨_, h2, _⟩ | ⟨_, _, hfalse⟩
          · refine .inl ⟨?_, ?_, rfl⟩
            · rw [show a = a'.castSucc from Fin.ext rfl, Fin.snoc_castSucc, Fin.val_castSucc]
              omega
            · rw [show a = a'.castSucc from Fin.ext rfl,
                show b = b'.castSucc from Fin.ext rfl, Fin.snoc_castSucc, Fin.snoc_castSucc,
                Fin.val_castSucc, Fin.val_castSucc, h2]
          · simp at hfalse
        · rw [show a = (Fin.last k).castSucc from Fin.ext (by simp; omega),
            show b = Fin.last (k + 1) from Fin.ext (by simp; omega),
            Fin.snoc_castSucc, Fin.snoc_last]
          exact .inl ⟨(φ' (Fin.last k)).isLt, by simp, rfl⟩
      · by_cases hbk : b.val < k
        · let a' : Fin (k + 1) := ⟨a.val, by omega⟩
          let b' : Fin (k + 1) := ⟨b.val, by omega⟩
          have hadj' : (Digraph.orientedPath k dirs').Adj a' b' := by
            rw [Digraph.orientedPath_adj]; exact .inr ⟨hbk, hab_val, hdir⟩
          have hmap := φ'.map_rel hadj'
          rw [Digraph.orientedPath_adj] at hmap
          rcases hmap with ⟨_, h2, _⟩ | ⟨_, _, hfalse⟩
          · refine .inl ⟨?_, ?_, rfl⟩
            · rw [show a = a'.castSucc from Fin.ext rfl, Fin.snoc_castSucc, Fin.val_castSucc]
              omega
            · rw [show a = a'.castSucc from Fin.ext rfl,
                show b = b'.castSucc from Fin.ext rfl, Fin.snoc_castSucc, Fin.snoc_castSucc,
                Fin.val_castSucc, Fin.val_castSucc, h2]
          · simp at hfalse
        · have hbk_eq : (⟨b.val, hb⟩ : Fin (k + 1)) = Fin.last k := Fin.ext (by simp; omega)
          rw [hbk_eq] at hdir
          exact absurd hdir (by simp [hlast])
    · have hlast_false : dirs (Fin.last k) = false := Bool.eq_false_iff.mpr hlast
      refine ⟨Fin.snoc (fun i ↦ (φ' i).succ) (φ' (Fin.last k)).castSucc, ?_⟩
      intro a b hab
      rw [Digraph.orientedPath_adj] at hab ⊢
      have ha_lt := a.isLt
      have hb_lt := b.isLt
      rcases hab with ⟨ha, hba, hdir⟩ | ⟨hb, hab_val, hdir⟩
      · by_cases hak : a.val < k
        · let a' : Fin (k + 1) := ⟨a.val, by omega⟩
          let b' : Fin (k + 1) := ⟨b.val, by omega⟩
          have hadj' : (Digraph.orientedPath k dirs').Adj a' b' := by
            rw [Digraph.orientedPath_adj]; exact .inl ⟨hak, hba, hdir⟩
          have hmap := φ'.map_rel hadj'
          rw [Digraph.orientedPath_adj] at hmap
          rcases hmap with ⟨_, h2, _⟩ | ⟨_, _, hfalse⟩
          · have hlt : (φ' a').val < t' := by have := (φ' b').isLt; omega
            refine .inl ⟨?_, ?_, rfl⟩
            · rw [show a = a'.castSucc from Fin.ext rfl, Fin.snoc_castSucc, Fin.val_succ]
              omega
            · rw [show a = a'.castSucc from Fin.ext rfl,
                show b = b'.castSucc from Fin.ext rfl, Fin.snoc_castSucc, Fin.snoc_castSucc,
                Fin.val_succ, Fin.val_succ, h2]
          · simp at hfalse
        · have hak_eq : (⟨a.val, ha⟩ : Fin (k + 1)) = Fin.last k := Fin.ext (by simp; omega)
          rw [hak_eq] at hdir
          exact absurd hdir (by simp [hlast_false])
      · by_cases hbk : b.val < k
        · let a' : Fin (k + 1) := ⟨a.val, by omega⟩
          let b' : Fin (k + 1) := ⟨b.val, by omega⟩
          have hadj' : (Digraph.orientedPath k dirs').Adj a' b' := by
            rw [Digraph.orientedPath_adj]; exact .inr ⟨hbk, hab_val, hdir⟩
          have hmap := φ'.map_rel hadj'
          rw [Digraph.orientedPath_adj] at hmap
          rcases hmap with ⟨_, h2, _⟩ | ⟨_, _, hfalse⟩
          · have hlt : (φ' a').val < t' := by have := (φ' b').isLt; omega
            refine .inl ⟨?_, ?_, rfl⟩
            · rw [show a = a'.castSucc from Fin.ext rfl, Fin.snoc_castSucc, Fin.val_succ]
              omega
            · rw [show a = a'.castSucc from Fin.ext rfl,
                show b = b'.castSucc from Fin.ext rfl, Fin.snoc_castSucc, Fin.snoc_castSucc,
                Fin.val_succ, Fin.val_succ, h2]
          · simp at hfalse
        · rw [show a = Fin.last (k + 1) from Fin.ext (by simp; omega),
            show b = (Fin.last k).castSucc from Fin.ext (by simp; omega),
            Fin.snoc_last, Fin.snoc_castSucc]
          exact .inl ⟨(φ' (Fin.last k)).isLt, by simp, rfl⟩

/-- Lemma (`fact`): every oriented path on `k + 1` vertices (`1 ≤ k`) admits a digraph
homomorphism to a directed path `\overrightarrow{P}_t` with `1 ≤ t ≤ k`. -/
theorem orientedPath_hom_directed (k : ℕ) (hk : 1 ≤ k) (dirs : Fin k → Bool) :
    ∃ t : ℕ, 1 ≤ t ∧ t ≤ k ∧
      Nonempty ((Digraph.orientedPath k dirs).Hom (Digraph.orientedPath t (fun _ ↦ true))) := by
  obtain ⟨t, ht1, htk, hhom⟩ := orientedPath_hom_directed_aux k dirs
  exact ⟨t, by omega, htk, hhom⟩

end PathHomomorphism

/-! ### Dense Family Intersection (`prop:intersection`) -/

section DenseFamilyIntersection

/-- Lemma (`prop:intersection`, Gao–Liu–Wu–Xue): for any `t : ℕ` and `ε ∈ (0, 1)`, there exist
`α > 0` and `m ≥ t` such that any `m` subsets of a finite ground set `V` each of size at least
`ε |V|` contain `t` subsets whose common intersection has size at least `α |V|`. -/
theorem dense_family_exists_inter (t : ℕ) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) :
    ∃ α : ℝ, ∃ m : ℕ, 0 < α ∧ t ≤ m ∧
      ∀ {V : Type*} [Fintype V] [DecidableEq V] (A : Fin m → Finset V),
        (∀ i, ε * (Fintype.card V : ℝ) ≤ ((A i).card : ℝ)) →
        ∃ S : Finset (Fin m), S.card = t ∧
          α * (Fintype.card V : ℝ) ≤ (((univ.filter fun v ↦ ∀ i ∈ S, v ∈ A i)).card : ℝ) := by
  rcases Nat.eq_zero_or_pos t with rfl | ht
  · refine ⟨1, 0, zero_lt_one, le_rfl, fun {V} _ _ A _ ↦ ?_⟩
    refine ⟨∅, Finset.card_empty, ?_⟩
    simp
  · let m : ℕ := Nat.ceil (2 * (t : ℝ) / ε)
    have ht_pos : (0 : ℝ) < (t : ℝ) := Nat.cast_pos.mpr ht
    have hm_ge_real : 2 * (t : ℝ) / ε ≤ (m : ℝ) := Nat.le_ceil _
    have ht_le_m_real : (t : ℝ) ≤ (m : ℝ) := by
      have h1 : (t : ℝ) ≤ 2 * (t : ℝ) / ε := by
        rw [le_div_iff₀ hε0]
        nlinarith
      exact h1.trans hm_ge_real
    have htm : t ≤ m := by exact_mod_cast ht_le_m_real
    have hm_pos : (0 : ℝ) < (m : ℝ) := lt_of_lt_of_le ht_pos ht_le_m_real
    have ht_le_half : (t : ℝ) ≤ (ε / 2) * (m : ℝ) := by
      have h1 : 2 * (t : ℝ) ≤ (m : ℝ) * ε := (div_le_iff₀ hε0).mp hm_ge_real
      linarith
    have hchoose_pos : 0 < m.choose t := Nat.choose_pos htm
    have hchoose_real_pos : (0 : ℝ) < (m.choose t : ℝ) := Nat.cast_pos.mpr hchoose_pos
    let α : ℝ := (ε / 2) / (m.choose t : ℝ)
    have hα_pos : 0 < α := div_pos (half_pos hε0) hchoose_real_pos
    refine ⟨α, m, hα_pos, htm, fun {V} _ _ A hA ↦ ?_⟩
    let d : V → ℕ := fun v ↦ #(univ.filter fun i : Fin m ↦ v ∈ A i)
    let H : Finset V := univ.filter fun v ↦ t ≤ d v
    have hsum_deg : ∑ v : V, d v = ∑ i : Fin m, (A i).card := by
      calc ∑ v : V, d v
          = ∑ v : V, ∑ i : Fin m, (if v ∈ A i then 1 else 0) := by
              refine Finset.sum_congr rfl fun v _ ↦ ?_
              dsimp [d]
              rw [Finset.card_filter]
        _ = ∑ i : Fin m, ∑ v : V, (if v ∈ A i then 1 else 0) := Finset.sum_comm
        _ = ∑ i : Fin m, (A i).card := by
              refine Finset.sum_congr rfl fun i _ ↦ ?_
              rw [← Finset.card_filter]
              congr 1
              ext v
              simp
    have hsum_split : ∑ v : V, (d v : ℝ) =
        ∑ v ∈ univ.filter (fun v ↦ t ≤ d v), (d v : ℝ) +
          ∑ v ∈ univ.filter (fun v ↦ ¬ t ≤ d v), (d v : ℝ) := by
      exact_mod_cast (Finset.sum_filter_add_sum_filter_not univ (fun v ↦ t ≤ d v) d).symm
    have hheavy_ub : ∑ v ∈ H, (d v : ℝ) ≤ (#H : ℝ) * (m : ℝ) := by
      calc ∑ v ∈ H, (d v : ℝ)
          ≤ ∑ _v ∈ H, (m : ℝ) := by
              refine Finset.sum_le_sum fun v _ ↦ ?_
              exact_mod_cast (Finset.card_filter_le (univ : Finset (Fin m)) _).trans_eq
                (by simp)
        _ = (#H : ℝ) * (m : ℝ) := by simp
    have hlight_ub : ∑ v ∈ univ.filter (fun v ↦ ¬ t ≤ d v), (d v : ℝ) ≤
        (Fintype.card V : ℝ) * ((ε / 2) * (m : ℝ)) := by
      have hcard_le : (#(univ.filter (fun v : V ↦ ¬ t ≤ d v)) : ℝ) ≤ (Fintype.card V : ℝ) := by
        exact_mod_cast (Finset.card_filter_le (univ : Finset V) _).trans_eq (by simp)
      calc ∑ v ∈ univ.filter (fun v ↦ ¬ t ≤ d v), (d v : ℝ)
          ≤ ∑ _v ∈ univ.filter (fun v ↦ ¬ t ≤ d v), ((ε / 2) * (m : ℝ)) := by
              refine Finset.sum_le_sum fun v hv ↦ ?_
              have hlt : d v < t := Nat.lt_of_not_le (Finset.mem_filter.mp hv).2
              exact (Nat.cast_le.mpr hlt.le).trans ht_le_half
        _ = (#(univ.filter (fun v ↦ ¬ t ≤ d v)) : ℝ) * ((ε / 2) * (m : ℝ)) := by simp
        _ ≤ (Fintype.card V : ℝ) * ((ε / 2) * (m : ℝ)) :=
              mul_le_mul_of_nonneg_right hcard_le (mul_nonneg (half_pos hε0).le hm_pos.le)
    have hsum_lb : (m : ℝ) * (ε * (Fintype.card V : ℝ)) ≤ ∑ v : V, (d v : ℝ) := by
      have hcast : (∑ v : V, (d v : ℝ)) = ∑ i : Fin m, ((A i).card : ℝ) := by
        exact_mod_cast hsum_deg
      rw [hcast]
      calc (m : ℝ) * (ε * (Fintype.card V : ℝ))
          = ∑ _i : Fin m, (ε * (Fintype.card V : ℝ)) := by simp
        _ ≤ ∑ i : Fin m, ((A i).card : ℝ) := Finset.sum_le_sum fun i _ ↦ hA i
    have hH_lb : (ε / 2) * (Fintype.card V : ℝ) ≤ (#H : ℝ) := by
      have hcomb : (m : ℝ) * (ε * (Fintype.card V : ℝ)) ≤
          (#H : ℝ) * (m : ℝ) + (Fintype.card V : ℝ) * ((ε / 2) * (m : ℝ)) := by
        have h1 : ∑ v : V, (d v : ℝ) ≤
            (#H : ℝ) * (m : ℝ) + (Fintype.card V : ℝ) * ((ε / 2) * (m : ℝ)) := by
          rw [hsum_split]
          exact add_le_add hheavy_ub hlight_ub
        exact hsum_lb.trans h1
      nlinarith
    have hpow_sum :
        ∑ S ∈ (univ : Finset (Fin m)).powersetCard t,
            #(univ.filter fun v : V ↦ ∀ i ∈ S, v ∈ A i) =
          ∑ v : V, (d v).choose t := by
      calc ∑ S ∈ (univ : Finset (Fin m)).powersetCard t,
              #(univ.filter fun v : V ↦ ∀ i ∈ S, v ∈ A i)
          = ∑ S ∈ (univ : Finset (Fin m)).powersetCard t,
              ∑ v : V, (if ∀ i ∈ S, v ∈ A i then 1 else 0) := by
                refine Finset.sum_congr rfl fun S _ ↦ ?_
                rw [Finset.card_filter]
        _ = ∑ v : V, ∑ S ∈ (univ : Finset (Fin m)).powersetCard t,
              (if ∀ i ∈ S, v ∈ A i then 1 else 0) := Finset.sum_comm
        _ = ∑ v : V,
              #(((univ : Finset (Fin m)).powersetCard t).filter fun S ↦ ∀ i ∈ S, v ∈ A i) := by
                refine Finset.sum_congr rfl fun v _ ↦ ?_
                rw [Finset.card_filter]
        _ = ∑ v : V, #((univ.filter fun i : Fin m ↦ v ∈ A i).powersetCard t) := by
                refine Finset.sum_congr rfl fun v _ ↦ ?_
                congr 1
                ext S
                simp only [Finset.mem_filter, Finset.mem_powersetCard, Finset.subset_univ,
                  true_and]
                exact ⟨fun ⟨hcard, hmem⟩ ↦ ⟨fun i hi ↦
                    Finset.mem_filter.mpr ⟨Finset.mem_univ _, hmem i hi⟩, hcard⟩,
                  fun ⟨hsub, hcard⟩ ↦ ⟨hcard, fun i hi ↦
                    (Finset.mem_filter.mp (hsub hi)).2⟩⟩
        _ = ∑ v : V, (d v).choose t := by
                refine Finset.sum_congr rfl fun v _ ↦ ?_
                rw [Finset.card_powersetCard]
    have hchoose_lb : #H ≤ ∑ v : V, (d v).choose t := by
      calc #H = ∑ _v ∈ H, 1 := by simp
        _ ≤ ∑ v ∈ H, (d v).choose t := by
            refine Finset.sum_le_sum fun v hv ↦ ?_
            exact Nat.choose_pos (Finset.mem_filter.mp hv).2
        _ ≤ ∑ v : V, (d v).choose t :=
            Finset.sum_le_sum_of_subset (Finset.subset_univ H)
    have htotal_lb : (ε / 2) * (Fintype.card V : ℝ) ≤
        ∑ S ∈ (univ : Finset (Fin m)).powersetCard t,
          (#(univ.filter fun v : V ↦ ∀ i ∈ S, v ∈ A i) : ℝ) := by
      have hcast : (#H : ℝ) ≤
          ∑ S ∈ (univ : Finset (Fin m)).powersetCard t,
            (#(univ.filter fun v : V ↦ ∀ i ∈ S, v ∈ A i) : ℝ) := by
        exact_mod_cast hchoose_lb.trans hpow_sum.symm.le
      exact hH_lb.trans hcast
    let P := (univ : Finset (Fin m)).powersetCard t
    have hPcard : P.card = m.choose t := by
      simp [P, Finset.card_powersetCard]
    have hPne : P.Nonempty := Finset.card_pos.mp (hPcard.symm ▸ hchoose_pos)
    by_contra hno
    push Not at hno
    have hlt : ∑ S ∈ P, (#(univ.filter fun v : V ↦ ∀ i ∈ S, v ∈ A i) : ℝ) <
        ∑ S ∈ P, (α * (Fintype.card V : ℝ)) := by
      refine Finset.sum_lt_sum_of_nonempty hPne fun S hS ↦ ?_
      have hScard : S.card = t := (Finset.mem_powersetCard.mp hS).2
      exact hno S hScard
    have hsum_eq : ∑ _S ∈ P, (α * (Fintype.card V : ℝ)) = (ε / 2) * (Fintype.card V : ℝ) := by
      rw [Finset.sum_const, nsmul_eq_mul, hPcard]
      dsimp [α]
      field_simp [hchoose_real_pos.ne']
    linarith

/-- `Set.ncard` version of `dense_family_exists_inter` requiring no `[DecidableEq V]`. -/
theorem dense_family_exists_inter_ncard (t : ℕ) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) :
    ∃ α : ℝ, ∃ m : ℕ, 0 < α ∧ t ≤ m ∧
      ∀ {V : Type*} [Fintype V] (A : Fin m → Finset V),
        (∀ i, ε * (Fintype.card V : ℝ) ≤ ((A i).card : ℝ)) →
        ∃ S : Finset (Fin m), S.card = t ∧
          α * (Fintype.card V : ℝ) ≤ (({v : V | ∀ i ∈ S, v ∈ A i} : Set V).ncard : ℝ) := by
  obtain ⟨α, m, hα, htm, hmain⟩ := dense_family_exists_inter t hε0 hε1
  refine ⟨α, m, hα, htm, fun {V} _ A hA ↦ ?_⟩
  classical
  obtain ⟨S, hScard, hSle⟩ := hmain A hA
  refine ⟨S, hScard, ?_⟩
  have heq : ((univ.filter fun v : V ↦ ∀ i ∈ S, v ∈ A i : Finset V) : Set V) =
      {v : V | ∀ i ∈ S, v ∈ A i} := by
    ext v; simp
  rwa [← Set.ncard_coe_finset, heq] at hSle

end DenseFamilyIntersection

/-! ### Repaired Directed Path Blow-Up (`cor:path-hom`) -/

section RepairedPathHom

private theorem exists_chain_layers_aux (m s : ℕ) (hs : 1 ≤ s) {ε : ℝ} (hε : 0 < ε) :
    ∃ N₀ : ℕ, ∃ α' : ℝ, 0 < α' ∧
      ∀ {V : Type*} [Fintype V] (D : Digraph V),
        N₀ ≤ Fintype.card V → D.IsLoopless →
        ε * (Fintype.card V : ℝ) ≤ (D.minOutDegree : ℝ) →
        ∃ X : Fin (m + 1) → Finset V,
          Pairwise (Disjoint on X) ∧
          (∀ i : Fin m, (X i.castSucc).card = s) ∧
          (∀ i : Fin (m + 1), s ≤ (X i).card) ∧
          α' * (Fintype.card V : ℝ) ≤ ((X (Fin.last m)).card : ℝ) ∧
          (∀ i : Fin m, ∀ u ∈ X i.castSucc, ∀ v ∈ X i.succ, D.Adj u v) := by
  induction m with
  | zero =>
    refine ⟨s, 1, zero_lt_one, fun {V} _ D hN _ _ ↦ ?_⟩
    refine ⟨fun _ ↦ univ, ?_, fun i ↦ i.elim0, fun _ ↦ by simpa using hN,
      by simp, fun i ↦ i.elim0⟩
    intro i j hij
    exact absurd (Fin.ext (by omega)) hij
  | succ m ih =>
    obtain ⟨N₁, α₁, hα₁, hIH⟩ := ih
    let ε₀ : ℝ := min (ε / 2) (1 / 2)
    have hε₀0 : 0 < ε₀ := lt_min (half_pos hε) (by norm_num)
    have hε₀1 : ε₀ < 1 := lt_of_le_of_lt (min_le_right _ _) (by norm_num)
    obtain ⟨α_int, m_int, hα_int, hsm, hinter⟩ := dense_family_exists_inter s hε₀0 hε₀1
    have hε₀_le : ε₀ ≤ ε / 2 := min_le_left _ _
    obtain ⟨M₁, hM₁⟩ := exists_nat_ge ((m_int : ℝ) / α₁)
    obtain ⟨M₂, hM₂⟩ := exists_nat_ge ((((m * s + m_int : ℕ) : ℝ)) / (ε / 2))
    obtain ⟨M₃, hM₃⟩ := exists_nat_ge ((s : ℝ) / α_int)
    let N₀ : ℕ := max N₁ (max M₁ (max M₂ M₃))
    refine ⟨N₀, α_int, hα_int, fun {V} _ D hN hloop hdeg ↦ ?_⟩
    classical
    have hN₁ : N₁ ≤ Fintype.card V := (le_max_left _ _).trans hN
    have hM₁' : (m_int : ℝ) / α₁ ≤ (Fintype.card V : ℝ) :=
      hM₁.trans (Nat.cast_le.mpr ((le_max_left _ _).trans ((le_max_right _ _).trans hN)))
    have hM₂' : (((m * s + m_int : ℕ) : ℝ)) / (ε / 2) ≤ (Fintype.card V : ℝ) :=
      hM₂.trans (Nat.cast_le.mpr
        ((le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans hN))))
    have hM₃' : (s : ℝ) / α_int ≤ (Fintype.card V : ℝ) :=
      hM₃.trans (Nat.cast_le.mpr
        ((le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans hN))))
    obtain ⟨X', hdisj', hcard_init', _, hlast_lb', hadj'⟩ := hIH D hN₁ hloop hdeg
    have hm_le_last : m_int ≤ (X' (Fin.last m)).card := by
      have h1 : (m_int : ℝ) ≤ (Fintype.card V : ℝ) * α₁ := (div_le_iff₀ hα₁).mp hM₁'
      rw [mul_comm] at h1
      exact_mod_cast h1.trans hlast_lb'
    obtain ⟨Scand, hScand_sub, hScand_card⟩ := Finset.exists_subset_card_eq hm_le_last
    let e : Fin m_int ≃ Scand :=
      (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, hScand_card])).symm
    let v : Fin m_int → V := fun j ↦ (e j).1
    have hv_inj : Injective v := fun j₁ j₂ hj ↦ e.injective (Subtype.ext hj)
    have hv_mem : ∀ j : Fin m_int, v j ∈ X' (Fin.last m) :=
      fun j ↦ hScand_sub (e j).2
    let UsedInit : Finset V := Finset.univ.biUnion fun i : Fin m ↦ X' i.castSucc
    let Used : Finset V := UsedInit ∪ Scand
    have hUsedInit_card : UsedInit.card ≤ m * s := by
      calc UsedInit.card
          ≤ ∑ i : Fin m, (X' i.castSucc).card := Finset.card_biUnion_le
        _ = ∑ _i : Fin m, s := Finset.sum_congr rfl fun i _ ↦ hcard_init' i
        _ = m * s := by simp
    have hUsed_card : Used.card ≤ m * s + m_int := by
      calc Used.card
          ≤ UsedInit.card + Scand.card := Finset.card_union_le _ _
        _ ≤ m * s + m_int := Nat.add_le_add hUsedInit_card hScand_card.le
    have hUsed_real : (Used.card : ℝ) ≤ (ε / 2) * (Fintype.card V : ℝ) := by
      have h1 : (((m * s + m_int : ℕ) : ℝ)) ≤ (ε / 2) * (Fintype.card V : ℝ) := by
        rw [mul_comm (ε / 2) (Fintype.card V : ℝ)]
        exact (div_le_iff₀ (half_pos hε)).mp hM₂'
      exact (Nat.cast_le.mpr hUsed_card).trans h1
    let A : Fin m_int → Finset V := fun j ↦ (univ.filter fun w ↦ D.Adj (v j) w) \ Used
    have hA_card : ∀ j : Fin m_int, ε₀ * (Fintype.card V : ℝ) ≤ ((A j).card : ℝ) := by
      intro j
      have hout : ε * (Fintype.card V : ℝ) ≤
          ((univ.filter fun w ↦ D.Adj (v j) w).card : ℝ) := by
        rw [← D.outDegree_eq_card_filter (v j)]
        exact hdeg.trans (Nat.cast_le.mpr (D.minOutDegree_le (v j)))
      have hsdiff : (univ.filter fun w ↦ D.Adj (v j) w).card ≤ (A j).card + Used.card :=
        Finset.card_le_card_sdiff_add_card
      have hdiff_real : (ε / 2) * (Fintype.card V : ℝ) ≤ ((A j).card : ℝ) := by
        have hcast : ((univ.filter fun w ↦ D.Adj (v j) w).card : ℝ) ≤
            ((A j).card : ℝ) + (Used.card : ℝ) := by exact_mod_cast hsdiff
        linarith
      exact (mul_le_mul_of_nonneg_right hε₀_le (Nat.cast_nonneg _)).trans hdiff_real
    obtain ⟨S, hS_card, hS_inter⟩ := hinter A hA_card
    let Xpenult : Finset V := S.image v
    let Xlast : Finset V := univ.filter fun w ↦ ∀ j ∈ S, w ∈ A j
    have hXpenult_card : Xpenult.card = s := by
      rw [Finset.card_image_of_injective _ hv_inj, hS_card]
    have hXpenult_sub : Xpenult ⊆ X' (Fin.last m) := by
      intro u hu
      obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hu
      exact hv_mem j
    have hXpenult_used : Xpenult ⊆ Used := by
      intro u hu
      obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hu
      exact Finset.mem_union_right _ (e j).2
    have hS_ne : S.Nonempty := Finset.card_pos.mp (hS_card.symm ▸ hs)
    have hXlast_disj_used : Disjoint Xlast Used := by
      rw [Finset.disjoint_left]
      intro w hwX hwU
      obtain ⟨j₀, hj₀⟩ := hS_ne
      have hwA := (Finset.mem_filter.mp hwX).2 j₀ hj₀
      exact (Finset.mem_sdiff.mp hwA).2 hwU
    have hXlast_card : s ≤ Xlast.card := by
      have h1 : (s : ℝ) ≤ (Fintype.card V : ℝ) * α_int := (div_le_iff₀ hα_int).mp hM₃'
      rw [mul_comm] at h1
      exact_mod_cast h1.trans hS_inter
    let Xmid : Fin (m + 1) → Finset V := Fin.lastCases Xpenult (fun j : Fin m ↦ X' j.castSucc)
    have hXmid_sub : ∀ p : Fin (m + 1), Xmid p ⊆ X' p := by
      intro p
      refine Fin.lastCases ?_ (fun j ↦ ?_) p
      · simpa [Xmid] using hXpenult_sub
      · simp [Xmid]
    have hXmid_used : ∀ p : Fin (m + 1), Xmid p ⊆ Used := by
      intro p
      refine Fin.lastCases ?_ (fun j ↦ ?_) p
      · simpa [Xmid] using hXpenult_used
      · intro w hw
        simp only [Xmid, Fin.lastCases_castSucc] at hw
        exact Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ _, hw⟩)
    let X : Fin (m + 2) → Finset V := Fin.snoc Xmid Xlast
    refine ⟨X, ?_, ?_, ?_, ?_, ?_⟩
    · intro a b hab
      refine Fin.lastCases (fun b hb ↦ ?_) (fun a' b hb ↦ ?_) a b hab
      · refine Fin.lastCases (fun h ↦ absurd rfl h) (fun b' _ ↦ ?_) b hb
        dsimp only [Function.onFun, X]
        rw [Fin.snoc_last, Fin.snoc_castSucc]
        exact Disjoint.mono_right (hXmid_used b') hXlast_disj_used
      · refine Fin.lastCases (fun _ ↦ ?_) (fun b' hab' ↦ ?_) b hb
        · dsimp only [Function.onFun, X]
          rw [Fin.snoc_castSucc, Fin.snoc_last]
          exact (Disjoint.mono_right (hXmid_used a') hXlast_disj_used).symm
        · have hne' : a' ≠ b' := fun h ↦ hab' (congrArg Fin.castSucc h)
          dsimp only [Function.onFun, X]
          rw [Fin.snoc_castSucc, Fin.snoc_castSucc]
          exact (hdisj' hne').mono (hXmid_sub a') (hXmid_sub b')
    · intro i
      dsimp only [X]
      rw [Fin.snoc_castSucc]
      refine Fin.lastCases ?_ (fun j ↦ ?_) i
      · simpa [Xmid] using hXpenult_card
      · simpa [Xmid] using hcard_init' j
    · intro i
      refine Fin.lastCases ?_ (fun j ↦ ?_) i
      · dsimp only [X]; rw [Fin.snoc_last]; exact hXlast_card
      · dsimp only [X]; rw [Fin.snoc_castSucc]
        refine Fin.lastCases ?_ (fun j' ↦ ?_) j
        · simpa [Xmid] using hXpenult_card.ge
        · simpa [Xmid] using (hcard_init' j').ge
    · simpa [X] using hS_inter
    · intro i u hu w hw
      refine Fin.lastCases (fun u hu w hw ↦ ?_) (fun j u hu w hw ↦ ?_) i u hu w hw
      · have hu' : u ∈ Xpenult := by
          simpa [X, Xmid] using hu
        have hw' : w ∈ Xlast := by
          simpa [X] using hw
        obtain ⟨j, hjS, rfl⟩ := Finset.mem_image.mp hu'
        have hwA := (Finset.mem_filter.mp hw').2 j hjS
        exact (Finset.mem_filter.mp (Finset.mem_sdiff.mp hwA).1).2
      · have hu' : u ∈ X' j.castSucc := by
          simpa [X, Xmid] using hu
        have hw' : w ∈ X' j.succ := by
          dsimp only [X] at hw
          rw [← Fin.castSucc_succ, Fin.snoc_castSucc] at hw
          exact hXmid_sub j.succ hw
        exact hadj' j u hu' w hw'

/-- Repaired Corollary (`cor:path-hom`): for `0 < ε`, `1 ≤ k`, `1 ≤ s`, there exist `N₀` and
`α' > 0` such that any loopless digraph `D` on `n ≥ N₀` vertices with `δ⁺(D) ≥ ε n` contains
pairwise disjoint vertex subsets `X : Fin k → Finset V` with `s ≤ |X i|` for all `i`,
`α' n ≤ |X_{k-1}|`, and all arcs directed from `X_i` to `X_{i+1}`. -/
theorem exists_directedPath_layers_of_minOutDegree {ε : ℝ} (hε : 0 < ε) (k s : ℕ)
    (hk : 1 ≤ k) (hs : 1 ≤ s) :
    ∃ N₀ : ℕ, ∃ α' : ℝ, 0 < α' ∧
      ∀ {V : Type*} [Fintype V] (D : Digraph V),
        N₀ ≤ Fintype.card V → D.IsLoopless →
        ε * (Fintype.card V : ℝ) ≤ (D.minOutDegree : ℝ) →
        ∃ X : Fin k → Finset V,
          Pairwise (Disjoint on X) ∧
          (∀ i : Fin k, s ≤ (X i).card) ∧
          α' * (Fintype.card V : ℝ) ≤
            ((X ((Fin.last (k - 1)).cast (Nat.sub_add_cancel hk))).card : ℝ) ∧
          (∀ i : Fin (k - 1),
            ∀ u ∈ X (i.castSucc.cast (Nat.sub_add_cancel hk)),
            ∀ v ∈ X (i.succ.cast (Nat.sub_add_cancel hk)), D.Adj u v) := by
  rcases k with _ | m
  · omega
  · obtain ⟨N₀, α', hα', hmain⟩ := exists_chain_layers_aux m s hs hε
    refine ⟨N₀, α', hα', fun {V} _ D hN hloop hdeg ↦ ?_⟩
    obtain ⟨X, hdisj, _, hcard, hlast, hadj⟩ := hmain D hN hloop hdeg
    exact ⟨X, hdisj, hcard, by simpa using hlast, by simpa using hadj⟩

/-- Blow-up embedding corollary (`cor:path-hom` as used by `cor:cycles`): for `0 < ε`, `1 ≤ k`,
`1 ≤ s`, any loopless digraph `D` on sufficiently many vertices with `δ⁺(D) ≥ ε |V|` contains a
copy of `\overrightarrow{P_{k-1}}[s]`. -/
theorem containsCopy_digraphBlowup_orientedPath_of_minOutDegree {ε : ℝ} (hε : 0 < ε)
    (k s : ℕ) (hk : 1 ≤ k) (hs : 1 ≤ s) :
    ∃ N₀ : ℕ,
      ∀ {V : Type*} [Fintype V] (D : Digraph V),
        N₀ ≤ Fintype.card V → D.IsLoopless →
        ε * (Fintype.card V : ℝ) ≤ (D.minOutDegree : ℝ) →
        ((Digraph.orientedPath (k - 1) (fun _ ↦ true)).lexProd
          (⊥ : Digraph (Fin s))).ContainsCopy D := by
  obtain ⟨N₀, _, _, hlayers⟩ := exists_directedPath_layers_of_minOutDegree hε k s hk hs
  refine ⟨N₀, fun {V} _ D hN hloop hdeg ↦ ?_⟩
  obtain ⟨X, hdisj, hcard, _, hadj⟩ := hlayers D hN hloop hdeg
  have hsub : ∀ i : Fin k, ∃ Y : Finset V, Y ⊆ X i ∧ Y.card = s :=
    fun i ↦ Finset.exists_subset_card_eq (hcard i)
  choose Y hYsub hYcard using hsub
  have he : ∀ i : Fin k, Fin s ≃ Y i :=
    fun i ↦ (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, hYcard i])).symm
  let castK : Fin ((k - 1) + 1) → Fin k := Fin.cast (Nat.sub_add_cancel hk)
  let f : Fin ((k - 1) + 1) × Fin s → V := fun p ↦ (he (castK p.1) p.2).1
  refine ⟨⟨⟨f, ?_⟩, ?_⟩⟩
  · rintro ⟨i₁, j₁⟩ ⟨i₂, j₂⟩ hij
    simp only [Digraph.lexProd_adj, Digraph.bot_adj, and_false, or_false,
      Digraph.orientedPath_adj] at hij
    rcases hij with ⟨hi₁, hi₂, _⟩ | ⟨_, _, hf⟩
    · let p : Fin (k - 1) := ⟨i₁.val, hi₁⟩
      have hp1 : castK i₁ = p.castSucc.cast (Nat.sub_add_cancel hk) := Fin.ext rfl
      have hp2 : castK i₂ = p.succ.cast (Nat.sub_add_cancel hk) := Fin.ext hi₂
      have hu : f (i₁, j₁) ∈ X (p.castSucc.cast (Nat.sub_add_cancel hk)) :=
        hYsub _ (hp1 ▸ (he (castK i₁) j₁).2)
      have hv : f (i₂, j₂) ∈ X (p.succ.cast (Nat.sub_add_cancel hk)) :=
        hYsub _ (hp2 ▸ (he (castK i₂) j₂).2)
      exact hadj p _ hu _ hv
    · simp at hf
  · rintro ⟨i₁, j₁⟩ ⟨i₂, j₂⟩ heq
    change f (i₁, j₁) = f (i₂, j₂) at heq
    have hi_eq : i₁ = i₂ := by
      by_contra hne
      have hne' : castK i₁ ≠ castK i₂ := fun h ↦ hne (Fin.ext (by
        simpa [castK] using congrArg Fin.val h))
      have h1 : f (i₁, j₁) ∈ X (castK i₁) := hYsub _ (he (castK i₁) j₁).2
      have h2 : f (i₂, j₂) ∈ X (castK i₂) := hYsub _ (he (castK i₂) j₂).2
      exact Finset.disjoint_left.mp (hdisj hne') h1 (heq ▸ h2)
    subst hi_eq
    have hj_eq : j₁ = j₂ := (he (castK i₁)).injective (Subtype.ext heq)
    subst hj_eq
    rfl

end RepairedPathHom

/-! ### Non-Vacuity Witnesses -/

section NonVacuity

/-- Non-vacuity witness for `B_n` at `n = 5`. -/
theorem bGraph_five_nonvacuous :
    (∃ a b, (bGraph 5).Adj a b) ∧ (bGraph 5).IsLoopless ∧ c5OneBack.IsFree (bGraph 5) ∧
      (bGraph 5).minOutDegree = 1 ∧ (bGraph 5).toSimpleGraphInclusive.chromaticNumber = 3 :=
  ⟨⟨.inl 0, .inl 1, by simp⟩, bGraph_isLoopless 5, bGraph_c5OneBack_isFree 5,
    bGraph_minOutDegree 5 (by omega), bGraph_chromaticNumber 5 (by omega)⟩

/-- Non-vacuity witness for `\overrightarrow{C_3}[n_1, n_2, n_3]` at `n = 6`. -/
theorem blowupC3_six_nonvacuous :
    (∃ a b, (blowupC3 6).Adj a b) ∧ (blowupC3 6).IsLoopless ∧
      c5TwoBack.IsFree (blowupC3 6) ∧ c5TwoSinkTwoSource.IsFree (blowupC3 6) ∧
      (blowupC3 6).minOutDegree = 2 ∧
      (blowupC3 6).toSimpleGraphInclusive.chromaticNumber = 3 := by
  have h0 : 0 < blowupC3Sizes 6 0 := by rw [blowupC3Sizes_zero]; omega
  have h1 : 0 < blowupC3Sizes 6 1 := by rw [blowupC3Sizes_one]; omega
  refine ⟨⟨⟨0, ⟨0, h0⟩⟩, ⟨1, ⟨0, h1⟩⟩, by simp⟩, blowupC3_isLoopless 6,
    blowupC3_c5TwoBack_isFree 6, blowupC3_c5TwoSinkTwoSource_isFree 6,
    (blowupC3_minOutDegree 6).trans (by norm_num), blowupC3_chromaticNumber 6 (by omega)⟩

/-- Non-vacuity witness for `cor:path-hom`: `(⊤ : Digraph (Fin N)).loopless` satisfies all
hypotheses at `ε = 1 / 2` for large `N`. -/
theorem cor_pathHom_nonvacuous (k s : ℕ) (hk : 1 ≤ k) (hs : 1 ≤ s) :
    ∃ (N : ℕ) (D : Digraph (Fin N)), 1 ≤ N ∧ D.IsLoopless ∧
      (1 / 2 : ℝ) * (N : ℝ) ≤ (D.minOutDegree : ℝ) ∧
      ((Digraph.orientedPath (k - 1) (fun _ ↦ true)).lexProd
        (⊥ : Digraph (Fin s))).ContainsCopy D := by
  obtain ⟨N₀, hmain⟩ := containsCopy_digraphBlowup_orientedPath_of_minOutDegree
    (ε := 1 / 2) (by norm_num) k s hk hs
  let N : ℕ := max N₀ 2
  let D : Digraph (Fin N) := (⊤ : Digraph (Fin N)).loopless
  have hN2 : 2 ≤ N := le_max_right _ _
  have hN0 : N₀ ≤ N := le_max_left _ _
  have hmin : N - 1 ≤ D.minOutDegree := by
    have hne : Nonempty (Fin N) := Fin.pos_iff_nonempty.mp (by omega)
    rw [Digraph.le_minOutDegree_iff]
    intro v
    classical
    rw [Digraph.outDegree_eq_card_filter]
    have hfilt : (univ.filter fun w : Fin N ↦ D.Adj v w) = univ.erase v := by
      ext w
      simp [D, eq_comm]
    rw [hfilt, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
  have hdeg : (1 / 2 : ℝ) * (N : ℝ) ≤ (D.minOutDegree : ℝ) := by
    have h1 : (1 / 2 : ℝ) * (N : ℝ) ≤ ((N - 1 : ℕ) : ℝ) := by
      have h2 : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN2
      rw [Nat.cast_sub (by omega), Nat.cast_one]
      linarith
    exact h1.trans (Nat.cast_le.mpr hmin)
  exact ⟨N, D, by omega, Digraph.isLoopless_loopless _, hdeg,
    hmain D (by simpa using hN0) (Digraph.isLoopless_loopless _) (by simpa using hdeg)⟩

end NonVacuity

end Papers.arxiv_2509_07760
