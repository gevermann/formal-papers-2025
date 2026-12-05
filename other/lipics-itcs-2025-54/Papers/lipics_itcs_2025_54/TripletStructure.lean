module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ludmila Glinskih and Artur Riazanov, "Partial
   Minimum Branching Program Size Problem Is ETH-Hard", lipics-itcs-2025-54, DOI:
   https://doi.org/10.4230/LIPIcs.ITCS.2025.54. Original paper copyright (c) the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.lipics_itcs_2025_54.NeighborStructure
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.FinCases

/-!
# Triplet Block Structure of oaBPs for `gammaPrime`: Lemmas 16 and 12

This module formalizes:
* **Canonical formula soundness** (`computesGammaPrime_or_and_perm`): for any permutation
  `π : Equiv.Perm (Fin n)`, the read-once Boolean function
  `⋁ i, (x_{π i} ∨ y_i) ∧ z_i` computes `gammaPrime n`.
* **Lemma 16** (`lemma16_set_counterexample`, `lemma16_ordered_repaired`): exhibits a concrete
  canonical `n = 2` oaBP computing `gammaPrime 2` whose first 5 labels equal
  `{z_0, y_0, x_0, y_1, z_1}` as an unordered `Finset` (refuting the literal set-equality
  statement), and proves the repaired ordered 5-tuple impossibility
  `(topLabel k, ..., topLabel (k + 4)) ≠ (z_a, y_a, x_b, y_c, z_c)`.
* **Lemma 12** (`lemma12_triplet_blocks`, `TripletDecomposition`, `kappa_unique`): every oaBP
  computing `gammaPrime n` has its `3 * n` query nodes partitioned into `n` consecutive
  `xyz`-triplets `{x_{κ(τ r)}, y_{τ r}, z_{τ r}}` for unique `κ, τ : Equiv.Perm (Fin n)`,
  with `κ` preserving adjacency to `y` and property `(†)` from Lemma 15.
-/

namespace Papers.lipics_itcs_2025_54

open Cslib (BitString)
open Cslib.BranchingPrograms Cslib.Circuits

public section

/-! ### Canonical Permuted Read-Once Function for `gammaPrime` -/

section CanonicalFormula

variable {n : ℕ}

/-- For any permutation `π : Equiv.Perm (Fin n)`, the function
`⋁ i, (x_{π i} ∨ y_i) ∧ z_i` agrees with `gammaPrime n` on all defined inputs. -/
theorem computesGammaPrime_or_and_perm (π : Equiv.Perm (Fin n)) :
    ComputesGammaPrime n (fun w =>
      decide (∃ i : Fin n, (w (xIdx (π i)) = true ∨ w (yIdx i) = true) ∧ w (zIdx i) = true)) := by
  intro w b hb
  rw [gammaPrime_def] at hb
  by_cases hx0 : unpackX' w = zerosVec
  · simp only [hx0, ↓reduceIte] at hb
    cases hb
    refine decide_eq_decide.mpr ⟨?_, ?_⟩
    · rintro ⟨i, hx | hy, hz⟩
      · have h0 : w (xIdx (π i)) = false := by
          simpa using congrFun hx0 (π i)
        rw [h0] at hx; cases hx
      · exact ⟨i, hy, hz⟩
    · rintro ⟨i, hy, hz⟩
      exact ⟨i, .inr hy, hz⟩
  · simp only [hx0, ↓reduceIte] at hb
    by_cases hx1 : unpackX' w = onesVec
    · simp only [hx1, ↓reduceIte] at hb
      cases hb
      refine decide_eq_decide.mpr ⟨?_, ?_⟩
      · rintro ⟨i, _, hz⟩; exact ⟨i, hz⟩
      · rintro ⟨i, hz⟩
        have h1 : w (xIdx (π i)) = true := by
          simpa using congrFun hx1 (π i)
        exact ⟨i, .inl h1, hz⟩
    · simp only [hx1, ↓reduceIte] at hb
      by_cases hz1 : unpackZ' w = onesVec
      · simp only [hz1, ↓reduceIte] at hb
        cases hb
        refine decide_eq_decide.mpr ⟨?_, ?_⟩
        · rintro ⟨i, hx | hy, _⟩
          · exact ⟨π i, .inl hx⟩
          · exact ⟨i, .inr hy⟩
        · rintro ⟨i, hx | hy⟩
          · refine ⟨π.symm i, .inl ?_, ?_⟩
            · simpa using hx
            · simpa using congrFun hz1 (π.symm i)
          · refine ⟨i, .inr ?_, ?_⟩
            · simpa using hy
            · simpa using congrFun hz1 i
      · simp only [hz1, ↓reduceIte] at hb
        by_cases hz0 : unpackZ' w = zerosVec
        · simp only [hz0, ↓reduceIte] at hb
          cases hb
          refine decide_eq_false ?_
          rintro ⟨i, _, hz⟩
          have h0 : w (zIdx i) = false := by
            simpa using congrFun hz0 i
          rw [h0] at hz; cases hz
        · simp only [hz0, ↓reduceIte] at hb
          cases hb

end CanonicalFormula

/-! ### Lemma 16: Set-Equality Counterexample and Ordered Repair -/

section Lemma16

/-- Concrete canonical `n = 2` oaBP computing `((x_0 ∨ y_0) ∧ z_0) ∨ ((x_1 ∨ y_1) ∧ z_1)`
(hence `gammaPrime 2`) in topological order `(z_0, y_0, x_0, z_1, y_1, x_1)`. -/
@[expose] def lemma16CexBP : BranchingProgram (Fin (3 * 2)) Bool :=
  let n0 : BranchingProgram.Nodes (Fin (3 * 2)) Bool 1 := .node .empty (.sink false)
  let n1 : BranchingProgram.Nodes (Fin (3 * 2)) Bool 2 := .node n0 (.sink true)
  -- Node 2: `x_1` (1 → 1-sink `1`, 0 → 0-sink `0`)
  let n2 : BranchingProgram.Nodes (Fin (3 * 2)) Bool 3 :=
    .node n1 (.branch (xIdx 1) fun b => if b then ⟨1, by decide⟩ else ⟨0, by decide⟩)
  -- Node 3: `y_1` (1 → 1-sink `1`, 0 → `x_1` at `2`)
  let n3 : BranchingProgram.Nodes (Fin (3 * 2)) Bool 4 :=
    .node n2 (.branch (yIdx 1) fun b => if b then ⟨1, by decide⟩ else ⟨2, by decide⟩)
  -- Node 4: `z_1` (1 → `y_1` at `3`, 0 → 0-sink `0`)
  let n4 : BranchingProgram.Nodes (Fin (3 * 2)) Bool 5 :=
    .node n3 (.branch (zIdx 1) fun b => if b then ⟨3, by decide⟩ else ⟨0, by decide⟩)
  -- Node 5: `x_0` (1 → 1-sink `1`, 0 → `z_1` at `4`)
  let n5 : BranchingProgram.Nodes (Fin (3 * 2)) Bool 6 :=
    .node n4 (.branch (xIdx 0) fun b => if b then ⟨1, by decide⟩ else ⟨4, by decide⟩)
  -- Node 6: `y_0` (1 → 1-sink `1`, 0 → `x_0` at `5`)
  let n6 : BranchingProgram.Nodes (Fin (3 * 2)) Bool 7 :=
    .node n5 (.branch (yIdx 0) fun b => if b then ⟨1, by decide⟩ else ⟨5, by decide⟩)
  -- Node 7 (start): `z_0` (1 → `y_0` at `6`, 0 → `z_1` at `4`)
  let n7 : BranchingProgram.Nodes (Fin (3 * 2)) Bool 8 :=
    .node n6 (.branch (zIdx 0) fun b => if b then ⟨6, by decide⟩ else ⟨4, by decide⟩)
  { nodes := n7, start := ⟨7, by decide⟩ }

/-- Explicit counterexample showing the literal unordered set statement in Lemma 16 fails even on
the canonical `n = 2` oaBP in topological order `z_0, y_0, x_0, z_1, y_1, x_1`: the first five
labels `{ℓ_0, ..., ℓ_4} = {z_0, y_0, x_0, z_1, y_1}` equal `{z_0, y_0, x_0, y_1, z_1}` as a
`Finset` (with `a = 0, b = 0, c = 1`). -/
theorem lemma16_set_counterexample :
    ∃ (B : BranchingProgram (Fin (3 * 2)) Bool) (hoa : IsOnceAppearance B)
      (hf : ComputesGammaPrime 2 B.eval) (k : ℕ) (hk : k + 4 < 3 * 2) (a b c : Fin 2),
      ({ topLabel B hoa hf ⟨k, by omega⟩,
         topLabel B hoa hf ⟨k + 1, by omega⟩,
         topLabel B hoa hf ⟨k + 2, by omega⟩,
         topLabel B hoa hf ⟨k + 3, by omega⟩,
         topLabel B hoa hf ⟨k + 4, by omega⟩ } : Finset (Fin (3 * 2))) =
        {zIdx a, yIdx a, xIdx b, yIdx c, zIdx c} := by
  let n0 : BranchingProgram.Nodes (Fin (3 * 2)) Bool 1 := .node .empty (.sink false)
  let n1 : BranchingProgram.Nodes (Fin (3 * 2)) Bool 2 := .node n0 (.sink true)
  let n2 : BranchingProgram.Nodes (Fin (3 * 2)) Bool 3 :=
    .node n1 (.branch (xIdx 1) fun b => if b then ⟨1, by decide⟩ else ⟨0, by decide⟩)
  let n3 : BranchingProgram.Nodes (Fin (3 * 2)) Bool 4 :=
    .node n2 (.branch (yIdx 1) fun b => if b then ⟨1, by decide⟩ else ⟨2, by decide⟩)
  let n4 : BranchingProgram.Nodes (Fin (3 * 2)) Bool 5 :=
    .node n3 (.branch (zIdx 1) fun b => if b then ⟨3, by decide⟩ else ⟨0, by decide⟩)
  let n5 : BranchingProgram.Nodes (Fin (3 * 2)) Bool 6 :=
    .node n4 (.branch (xIdx 0) fun b => if b then ⟨1, by decide⟩ else ⟨4, by decide⟩)
  let n6 : BranchingProgram.Nodes (Fin (3 * 2)) Bool 7 :=
    .node n5 (.branch (yIdx 0) fun b => if b then ⟨1, by decide⟩ else ⟨5, by decide⟩)
  let n7 : BranchingProgram.Nodes (Fin (3 * 2)) Bool 8 :=
    .node n6 (.branch (zIdx 0) fun b => if b then ⟨6, by decide⟩ else ⟨4, by decide⟩)
  have hwhich : ∀ (u : Fin lemma16CexBP.size) (i : Fin (3 * 2)),
      QueriesAt lemma16CexBP.nodes u i →
      (u = ⟨2, by decide⟩ ∧ i = xIdx 1) ∨
      (u = ⟨3, by decide⟩ ∧ i = yIdx 1) ∨
      (u = ⟨4, by decide⟩ ∧ i = zIdx 1) ∨
      (u = ⟨5, by decide⟩ ∧ i = xIdx 0) ∨
      (u = ⟨6, by decide⟩ ∧ i = yIdx 0) ∨
      (u = ⟨7, by decide⟩ ∧ i = zIdx 0) := by
    intro u i ⟨next, hqu⟩
    fin_cases u
    · change nodesStepLt n7 ⟨0, by decide⟩ = _ at hqu
      rw [show nodesStepLt n7 ⟨0, by decide⟩ = .sink false from rfl] at hqu; cases hqu
    · change nodesStepLt n7 ⟨1, by decide⟩ = _ at hqu
      rw [show nodesStepLt n7 ⟨1, by decide⟩ = .sink true from rfl] at hqu; cases hqu
    · change nodesStepLt n7 ⟨2, by decide⟩ = _ at hqu
      rw [show nodesStepLt n7 ⟨2, by decide⟩ = .branch (xIdx 1) _ from rfl] at hqu
      cases hqu; exact .inl ⟨rfl, rfl⟩
    · change nodesStepLt n7 ⟨3, by decide⟩ = _ at hqu
      rw [show nodesStepLt n7 ⟨3, by decide⟩ = .branch (yIdx 1) _ from rfl] at hqu
      cases hqu; exact .inr (.inl ⟨rfl, rfl⟩)
    · change nodesStepLt n7 ⟨4, by decide⟩ = _ at hqu
      rw [show nodesStepLt n7 ⟨4, by decide⟩ = .branch (zIdx 1) _ from rfl] at hqu
      cases hqu; exact .inr (.inr (.inl ⟨rfl, rfl⟩))
    · change nodesStepLt n7 ⟨5, by decide⟩ = _ at hqu
      rw [show nodesStepLt n7 ⟨5, by decide⟩ = .branch (xIdx 0) _ from rfl] at hqu
      cases hqu; exact .inr (.inr (.inr (.inl ⟨rfl, rfl⟩)))
    · change nodesStepLt n7 ⟨6, by decide⟩ = _ at hqu
      rw [show nodesStepLt n7 ⟨6, by decide⟩ = .branch (yIdx 0) _ from rfl] at hqu
      cases hqu; exact .inr (.inr (.inr (.inr (.inl ⟨rfl, rfl⟩))))
    · change nodesStepLt n7 ⟨7, by decide⟩ = _ at hqu
      rw [show nodesStepLt n7 ⟨7, by decide⟩ = .branch (zIdx 0) _ from rfl] at hqu
      cases hqu; exact .inr (.inr (.inr (.inr (.inr ⟨rfl, rfl⟩))))
  have hoa : IsOnceAppearance lemma16CexBP := by
    intro u v i hqu hqv
    rcases hwhich u i hqu with h | h | h | h | h | h <;>
      rcases hwhich v _ hqv with g | g | g | g | g | g <;>
      rcases h with ⟨rfl, rfl⟩ <;> rcases g with ⟨rfl, hi⟩ <;>
      first | rfl | exact absurd hi (by decide)
  have hev_formula : ∀ w : BitString (3 * 2),
      lemma16CexBP.eval w =
        decide (∃ i : Fin 2,
          (w (xIdx (Equiv.refl (Fin 2) i)) = true ∨ w (yIdx i) = true) ∧ w (zIdx i) = true) := by
    intro w
    have h2 : n4.eval w ⟨2, by decide⟩ = w (xIdx 1) := by
      change n2.eval w (Fin.last 2) = _
      rw [show n2 = .node n1 (.branch (xIdx 1) fun b => if b then ⟨1, by decide⟩ else ⟨0,
        by decide⟩)
        from rfl, BranchingProgram.Nodes.eval_node_last_branch]
      cases h : w (xIdx 1) <;> rfl
    have h4 : n4.eval w ⟨4, by decide⟩ = ((w (xIdx 1) || w (yIdx 1)) && w (zIdx 1)) := by
      change n4.eval w (Fin.last 4) = _
      rw [show n4 = .node n3 (.branch (zIdx 1) fun b => if b then ⟨3, by decide⟩ else ⟨0,
        by decide⟩)
        from rfl, BranchingProgram.Nodes.eval_node_last_branch]
      cases hz : w (zIdx 1)
      · simp only [Bool.false_eq_true, ↓reduceIte, Bool.and_false]; rfl
      · simp only [↓reduceIte, Bool.and_true]
        change n3.eval w (Fin.last 3) = _
        rw [show n3 = .node n2 (.branch (yIdx 1) fun b => if b then ⟨1, by decide⟩ else ⟨2,
          by decide⟩)
          from rfl, BranchingProgram.Nodes.eval_node_last_branch]
        cases hy : w (yIdx 1)
        · simp only [Bool.false_eq_true, ↓reduceIte, Bool.or_false]
          change n4.eval w ⟨2, by decide⟩ = w (xIdx 1)
          exact h2
        · simp only [↓reduceIte, Bool.or_true]; rfl
    have h5 : n6.eval w ⟨5, by decide⟩ =
        (w (xIdx 0) || ((w (xIdx 1) || w (yIdx 1)) && w (zIdx 1))) := by
      change n5.eval w (Fin.last 5) = _
      rw [show n5 = .node n4 (.branch (xIdx 0) fun b => if b then ⟨1, by decide⟩ else ⟨4,
        by decide⟩)
        from rfl, BranchingProgram.Nodes.eval_node_last_branch]
      cases hx : w (xIdx 0)
      · simpa [hx] using h4
      · simp only [↓reduceIte, Bool.true_or]; rfl
    have hmain : lemma16CexBP.eval w =
        (((w (xIdx 0) || w (yIdx 0)) && w (zIdx 0)) ||
         ((w (xIdx 1) || w (yIdx 1)) && w (zIdx 1))) := by
      change n7.eval w (Fin.last 7) = _
      rw [show n7 = .node n6 (.branch (zIdx 0) fun b => if b then ⟨6, by decide⟩ else ⟨4,
        by decide⟩)
        from rfl, BranchingProgram.Nodes.eval_node_last_branch]
      cases hz0 : w (zIdx 0)
      · simp only [Bool.false_eq_true, ↓reduceIte, Bool.and_false, Bool.false_or]
        exact h4
      · simp only [↓reduceIte, Bool.and_true]
        change n6.eval w (Fin.last 6) = _
        rw [show n6 = .node n5 (.branch (yIdx 0) fun b => if b then ⟨1, by decide⟩ else ⟨5,
          by decide⟩)
          from rfl, BranchingProgram.Nodes.eval_node_last_branch]
        cases hy0 : w (yIdx 0)
        · simp only [Bool.false_eq_true, ↓reduceIte, Bool.or_false]
          exact h5
        · simp only [↓reduceIte, Bool.or_true, Bool.true_or]; rfl
    rw [hmain]
    cases hx0 : w (xIdx 0) <;> cases hy0 : w (yIdx 0) <;> cases hz0 : w (zIdx 0) <;>
      cases hx1 : w (xIdx 1) <;> cases hy1 : w (yIdx 1) <;> cases hz1 : w (zIdx 1) <;>
      simp [Fin.exists_fin_two, hx0, hy0, hz0, hx1, hy1, hz1]
  have hf : ComputesGammaPrime 2 lemma16CexBP.eval := by
    intro w b hb
    rw [hev_formula w]
    exact computesGammaPrime_or_and_perm (Equiv.refl (Fin 2)) w b hb
  -- Identify `qNode` for all 6 variables.
  have hq_z0 : qNode lemma16CexBP hf (zIdx 0) = ⟨7, by decide⟩ :=
    qNode_eq_of_queriesAt hoa hf ⟨_, show nodesStepLt n7 ⟨7, by decide⟩ =
      .branch (zIdx 0) _ from rfl⟩
  have hq_y0 : qNode lemma16CexBP hf (yIdx 0) = ⟨6, by decide⟩ :=
    qNode_eq_of_queriesAt hoa hf ⟨_, show nodesStepLt n7 ⟨6, by decide⟩ =
      .branch (yIdx 0) _ from rfl⟩
  have hq_x0 : qNode lemma16CexBP hf (xIdx 0) = ⟨5, by decide⟩ :=
    qNode_eq_of_queriesAt hoa hf ⟨_, show nodesStepLt n7 ⟨5, by decide⟩ =
      .branch (xIdx 0) _ from rfl⟩
  have hq_z1 : qNode lemma16CexBP hf (zIdx 1) = ⟨4, by decide⟩ :=
    qNode_eq_of_queriesAt hoa hf ⟨_, show nodesStepLt n7 ⟨4, by decide⟩ =
      .branch (zIdx 1) _ from rfl⟩
  have hq_y1 : qNode lemma16CexBP hf (yIdx 1) = ⟨3, by decide⟩ :=
    qNode_eq_of_queriesAt hoa hf ⟨_, show nodesStepLt n7 ⟨3, by decide⟩ =
      .branch (yIdx 1) _ from rfl⟩
  have hq_x1 : qNode lemma16CexBP hf (xIdx 1) = ⟨2, by decide⟩ :=
    qNode_eq_of_queriesAt hoa hf ⟨_, show nodesStepLt n7 ⟨2, by decide⟩ =
      .branch (xIdx 1) _ from rfl⟩
  have hlt1 : (posOf lemma16CexBP hoa hf (zIdx 0)).1 < (posOf lemma16CexBP hoa hf (yIdx 0)).1 :=
    (posOf_lt_iff hoa hf _ _).mpr (by rw [hq_z0, hq_y0]; decide)
  have hlt2 : (posOf lemma16CexBP hoa hf (yIdx 0)).1 < (posOf lemma16CexBP hoa hf (xIdx 0)).1 :=
    (posOf_lt_iff hoa hf _ _).mpr (by rw [hq_y0, hq_x0]; decide)
  have hlt3 : (posOf lemma16CexBP hoa hf (xIdx 0)).1 < (posOf lemma16CexBP hoa hf (zIdx 1)).1 :=
    (posOf_lt_iff hoa hf _ _).mpr (by rw [hq_x0, hq_z1]; decide)
  have hlt4 : (posOf lemma16CexBP hoa hf (zIdx 1)).1 < (posOf lemma16CexBP hoa hf (yIdx 1)).1 :=
    (posOf_lt_iff hoa hf _ _).mpr (by rw [hq_z1, hq_y1]; decide)
  have hlt5 : (posOf lemma16CexBP hoa hf (yIdx 1)).1 < (posOf lemma16CexBP hoa hf (xIdx 1)).1 :=
    (posOf_lt_iff hoa hf _ _).mpr (by rw [hq_y1, hq_x1]; decide)
  have hlt6 : (posOf lemma16CexBP hoa hf (xIdx 1)).1 < 6 :=
    (posOf lemma16CexBP hoa hf (xIdx 1)).isLt
  have hp0 : posOf lemma16CexBP hoa hf (zIdx 0) = ⟨0, by decide⟩ := by
    have hp := (posOf lemma16CexBP hoa hf (zIdx 0)).isLt; exact Fin.ext (by dsimp; omega)
  have hp1 : posOf lemma16CexBP hoa hf (yIdx 0) = ⟨1, by decide⟩ := Fin.ext (by
    have := congrArg Fin.val hp0; dsimp at this ⊢; omega)
  have hp2 : posOf lemma16CexBP hoa hf (xIdx 0) = ⟨2, by decide⟩ := Fin.ext (by
    have := congrArg Fin.val hp1; dsimp at this ⊢; omega)
  have hp3 : posOf lemma16CexBP hoa hf (zIdx 1) = ⟨3, by decide⟩ := Fin.ext (by
    have := congrArg Fin.val hp2; dsimp at this ⊢; omega)
  have hp4 : posOf lemma16CexBP hoa hf (yIdx 1) = ⟨4, by decide⟩ := Fin.ext (by
    have := congrArg Fin.val hp3; dsimp at this ⊢; omega)
  have hl0 : topLabel lemma16CexBP hoa hf ⟨0, by decide⟩ = zIdx 0 := by
    rw [← hp0]; exact Equiv.apply_symm_apply _ _
  have hl1 : topLabel lemma16CexBP hoa hf ⟨1, by decide⟩ = yIdx 0 := by
    rw [← hp1]; exact Equiv.apply_symm_apply _ _
  have hl2 : topLabel lemma16CexBP hoa hf ⟨2, by decide⟩ = xIdx 0 := by
    rw [← hp2]; exact Equiv.apply_symm_apply _ _
  have hl3 : topLabel lemma16CexBP hoa hf ⟨3, by decide⟩ = zIdx 1 := by
    rw [← hp3]; exact Equiv.apply_symm_apply _ _
  have hl4 : topLabel lemma16CexBP hoa hf ⟨4, by decide⟩ = yIdx 1 := by
    rw [← hp4]; exact Equiv.apply_symm_apply _ _
  refine ⟨lemma16CexBP, hoa, hf, 0, by decide, 0, 0, 1, ?_⟩
  rw [hl0, hl1, hl2, hl3, hl4]
  decide

variable {n : ℕ}

/-- **Repaired Lemma 16 (ordered 5-tuple impossibility)**: In any oaBP `B` computing
`gammaPrime n`, no 5 consecutive positions `k, k+1, k+2, k+3, k+4` in the topological order can
carry the ordered sequence of labels `(z_a, y_a, x_b, y_c, z_c)`. -/
theorem lemma16_ordered_repaired {B : BranchingProgram (Fin (3 * n)) Bool}
    (hoa : IsOnceAppearance B) (hf : ComputesGammaPrime n B.eval)
    (k : ℕ) (hk : k + 4 < 3 * n) (a b c : Fin n) :
    ¬ (topLabel B hoa hf ⟨k, by omega⟩ = zIdx a ∧
       topLabel B hoa hf ⟨k + 1, by omega⟩ = yIdx a ∧
       topLabel B hoa hf ⟨k + 2, by omega⟩ = xIdx b ∧
       topLabel B hoa hf ⟨k + 3, by omega⟩ = yIdx c ∧
       topLabel B hoa hf ⟨k + 4, by omega⟩ = zIdx c) := by
  rintro ⟨hl0, hl1, hl2, hl3, hl4⟩
  let B0 := restrictBP B (fixX n false)
  let B1 := restrictBP B (fixX n true)
  let Bz1 := restrictBP B (fixZ n true)
  let uza := qNode B hf (zIdx a)
  let uya := qNode B hf (yIdx a)
  let uxb := qNode B hf (xIdx b)
  let uyc := qNode B hf (yIdx c)
  let uzc := qNode B hf (zIdx c)
  have hp_za : posOf B hoa hf (zIdx a) = ⟨k, by omega⟩ := by
    rw [← hl0]; exact Equiv.symm_apply_apply _ _
  have hp_ya : posOf B hoa hf (yIdx a) = ⟨k + 1, by omega⟩ := by
    rw [← hl1]; exact Equiv.symm_apply_apply _ _
  have hp_xb : posOf B hoa hf (xIdx b) = ⟨k + 2, by omega⟩ := by
    rw [← hl2]; exact Equiv.symm_apply_apply _ _
  have hp_yc : posOf B hoa hf (yIdx c) = ⟨k + 3, by omega⟩ := by
    rw [← hl3]; exact Equiv.symm_apply_apply _ _
  have hp_zc : posOf B hoa hf (zIdx c) = ⟨k + 4, by omega⟩ := by
    rw [← hl4]; exact Equiv.symm_apply_apply _ _
  have ha_ne_c : a ≠ c := by
    intro h; subst h; rw [hp_za] at hp_zc
    have hEq := congrArg Fin.val hp_zc; dsimp at hEq; omega
  -- Immediate predecessor relations in `qNode` order.
  have hsucc01 := (posOf_succ_eq_iff hoa hf (v₁ := zIdx a) (v₂ := yIdx a)).mp
    (by rw [hp_za, hp_ya])
  have hsucc12 := (posOf_succ_eq_iff hoa hf (v₁ := yIdx a) (v₂ := xIdx b)).mp
    (by rw [hp_ya, hp_xb])
  have hsucc23 := (posOf_succ_eq_iff hoa hf (v₁ := xIdx b) (v₂ := yIdx c)).mp
    (by rw [hp_xb, hp_yc])
  have hsucc34 := (posOf_succ_eq_iff hoa hf (v₁ := yIdx c) (v₂ := zIdx c)).mp
    (by rw [hp_yc, hp_zc])
  have hlt_zc_yc : uzc.1 < uyc.1 := hsucc34.1
  have hlt_yc_xb : uyc.1 < uxb.1 := hsucc23.1
  have hlt_xb_ya : uxb.1 < uya.1 := hsucc12.1
  have hlt_ya_za : uya.1 < uza.1 := hsucc01.1
  -- Extract step functions in `B`.
  obtain ⟨next_za, hst_za⟩ := queriesAt_qNode hf (zIdx a)
  obtain ⟨next_ya, hst_ya⟩ := queriesAt_qNode hf (yIdx a)
  obtain ⟨next_xb, hst_xb⟩ := queriesAt_qNode hf (xIdx b)
  obtain ⟨next_yc, hst_yc⟩ := queriesAt_qNode hf (yIdx c)
  let cza1 := (next_za true).castLE (Nat.le_of_lt uza.isLt)
  let cza0 := (next_za false).castLE (Nat.le_of_lt uza.isLt)
  let cya0 := (next_ya false).castLE (Nat.le_of_lt uya.isLt)
  let cxb0 := (next_xb false).castLE (Nat.le_of_lt uxb.isLt)
  let cxb1 := (next_xb true).castLE (Nat.le_of_lt uxb.isLt)
  let cyc0 := (next_yc false).castLE (Nat.le_of_lt uyc.isLt)
  -- Gather Lemma 13 (`B0`), Lemma 14(2) (`B1`), and Lemma 14(3) (`Bz1`).
  obtain ⟨blocks, hnodup, hmem, _, hblocks⟩ := lemma13_restrictX_false hoa hf
  have h14_2 := lemma14_restrictX_true hoa hf
  have h14_3 := lemma14_restrictZ_true hoa hf
  have hspec : ∀ j (hj : j < blocks.length),
      let cur := blocks[j]
      let tail? := if h2 : j + 1 < blocks.length then some blocks[j + 1].2.1 else none
      IsYZBlock B0 cur.1 cur.2.1 cur.2.2 tail? := by
    rcases blocks with _ | ⟨hd, tl⟩
    · intro j hj; simp at hj
    · intro j hj; exact hblocks.2 j hj
  have ⟨hpair, hlt_blk, _, _, _⟩ := blocks_no_yz_between hoa hf hnodup hmem hspec
  -- Locate blocks for `a` and `c` and show `idx_c = idx_a + 1`.
  obtain ⟨idx_a, hia_m, hia_eq⟩ := List.mem_iff_getElem.mp (hmem a)
  obtain ⟨idx_c, hic_m, hic_eq⟩ := List.mem_iff_getElem.mp (hmem c)
  have hia : idx_a < blocks.length := by simpa using hia_m
  have hic : idx_c < blocks.length := by simpa using hic_m
  have hba_i : blocks[idx_a].1 = a := by simpa using hia_eq
  have hbc_i : blocks[idx_c].1 = c := by simpa using hic_eq
  have hba_nodes : blocks[idx_a].2.1 = uza ∧ blocks[idx_a].2.2 = uya := by
    have hp := hpair idx_a hia; dsimp only at hp; rw [hba_i] at hp
    have hlt := (hspec idx_a hia).1
    rcases hp with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [h1, h2] at hlt; omega
    · exact ⟨h1, h2⟩
  have hbc_nodes : blocks[idx_c].2.1 = uyc ∧ blocks[idx_c].2.2 = uzc := by
    have hp := hpair idx_c hic; dsimp only at hp; rw [hbc_i] at hp
    have hlt := (hspec idx_c hic).1
    rcases hp with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact ⟨h1, h2⟩
    · rw [h1, h2] at hlt; omega
  have hidx_succ : idx_a + 1 = idx_c := by
    have hlt_ac : idx_a < idx_c := by
      by_contra hle
      push Not at hle
      rcases eq_or_lt_of_le hle with rfl | hgt
      · exact ha_ne_c (hba_i.symm.trans hbc_i)
      · have h := hlt_blk idx_c idx_a hic hia hgt
        rw [hba_nodes.1, hbc_nodes.2] at h; omega
    by_contra hne
    have hlt_mid : idx_a + 1 < idx_c := by omega
    have hm : idx_a + 1 < blocks.length := by omega
    have h1 := hlt_blk idx_a (idx_a + 1) hia hm (Nat.lt_succ_self _)
    have h2 := hlt_blk (idx_a + 1) idx_c hm hic hlt_mid
    have hba_m := (hspec (idx_a + 1) hm).1
    have hba_22 : blocks[idx_a].2.2 = uya := hba_nodes.2
    have hbc_21 : blocks[idx_c].2.1 = uyc := hbc_nodes.1
    rw [hba_22] at h1
    rw [hbc_21] at h2
    -- `blocks[idx_a + 1].2.1` is a `y`/`z`-node strictly between `uyc` and `uya`!
    have hmid_lt : uyc.1 < blocks[idx_a + 1].2.1.1 ∧ blocks[idx_a + 1].2.1.1 < uya.1 := by omega
    rcases hpair (idx_a + 1) hm with ⟨hm1, _⟩ | ⟨hm1, _⟩
    · rw [hm1] at hmid_lt
      have hp_m := (posOf_lt_iff hoa hf (yIdx a) (yIdx blocks[idx_a + 1].1)).mpr hmid_lt.2
      have hp_m' := (posOf_lt_iff hoa hf (yIdx blocks[idx_a + 1].1) (yIdx c)).mpr hmid_lt.1
      rw [hp_ya] at hp_m; rw [hp_yc] at hp_m'
      have hEq : posOf B hoa hf (yIdx blocks[idx_a + 1].1) = ⟨k + 2, by omega⟩ :=
        Fin.ext (by dsimp at hp_m hp_m' ⊢; omega)
      have hvar : yIdx blocks[idx_a + 1].1 = xIdx b := by
        have := congrArg (topLabel B hoa hf) hEq
        simpa [hl2] using this
      exact (xIdx_ne_yIdx b _).symm hvar
    · rw [hm1] at hmid_lt
      have hp_m := (posOf_lt_iff hoa hf (yIdx a) (zIdx blocks[idx_a + 1].1)).mpr hmid_lt.2
      have hp_m' := (posOf_lt_iff hoa hf (zIdx blocks[idx_a + 1].1) (yIdx c)).mpr hmid_lt.1
      rw [hp_ya] at hp_m; rw [hp_yc] at hp_m'
      have hEq : posOf B hoa hf (zIdx blocks[idx_a + 1].1) = ⟨k + 2, by omega⟩ :=
        Fin.ext (by dsimp at hp_m hp_m' ⊢; omega)
      have hvar : zIdx blocks[idx_a + 1].1 = xIdx b := by
        have := congrArg (topLabel B hoa hf) hEq
        simpa [hl2] using this
      exact (xIdx_ne_zIdx b _).symm hvar
  have hblk_a : IsYZBlock B0 a uza uya (some uyc) := by
    have h := hspec idx_a hia
    have h2 : idx_a + 1 < blocks.length := by omega
    dsimp only at h
    simp only [h2, ↓reduceDIte] at h
    have hnext_eq : blocks[idx_a + 1].2.1 = uyc := by simpa [hidx_succ] using hbc_nodes.1
    rw [hba_i, hba_nodes.1, hba_nodes.2, hnext_eq] at h
    exact h
  have hblk_c : IsYZBlock B0 c uyc uzc
      (if h2 : idx_c + 1 < blocks.length then some blocks[idx_c + 1].2.1 else none) := by
    have h := hspec idx_c hic
    dsimp only at h
    rw [hbc_i, hbc_nodes.1, hbc_nodes.2] at h
    exact h
  -- Step 1: `cza1 = uya` and `cza0 = uyc ∨ cza0 = uxb`.
  have hcza1_eq : cza1 = uya := by
    obtain ⟨_, nextA, hstA, hA1, _⟩ := hblk_a.2.2.1
    obtain ⟨_, hbr⟩ := restrictNodes_branch_next (fixX n false) B.nodes hst_za hstA
    have htgt : (restrictNodes (fixX n false) B.nodes).2 cza1 = uya := by
      rw [← hbr true]; exact hA1
    by_contra hne
    have hne' : (restrictNodes (fixX n false) B.nodes).2 cza1 ≠ cza1 := by
      rw [htgt]; exact Ne.symm hne
    obtain ⟨var_c, _, next_c, hqc, _⟩ := restrictNodes_tgt_ne_imp _ _ hne'
    have hEq := qNode_eq_of_queriesAt hoa hf ⟨next_c, hqc⟩
    have hle : uya.1 ≤ cza1.1 := by rw [← htgt]; exact restrictNodes_tgt_le _ _ cza1
    exact hsucc01.2 var_c
      ⟨by rw [hEq]; exact Nat.lt_of_le_of_ne hle (fun h => hne (Fin.ext h.symm)),
       by rw [hEq]; exact (next_za true).isLt⟩
  have hcza0_cases : cza0 = uyc ∨ cza0 = uxb := by
    obtain ⟨_, nextA, hstA, _, hA0⟩ := hblk_a.2.2.1
    obtain ⟨_, hbr⟩ := restrictNodes_branch_next (fixX n false) B.nodes hst_za hstA
    have htgt : (restrictNodes (fixX n false) B.nodes).2 cza0 = uyc := by
      rw [← hbr false]; exact hA0.2
    by_cases hEq : cza0 = uyc
    · exact .inl hEq
    · right
      have hne' : (restrictNodes (fixX n false) B.nodes).2 cza0 ≠ cza0 := by
        rw [htgt]; exact Ne.symm hEq
      obtain ⟨var_c, _, next_c, hqc, hfix_c⟩ := restrictNodes_tgt_ne_imp _ _ hne'
      obtain ⟨r, rfl⟩ : ∃ r : Fin n, var_c = xIdx r := by
        rcases eq_xIdx_or_yIdx_or_zIdx var_c with ⟨r, rfl⟩ | ⟨r, rfl⟩ | ⟨r, rfl⟩
        · exact ⟨r, rfl⟩
        · simp at hfix_c
        · simp at hfix_c
      have hqEq := qNode_eq_of_queriesAt hoa hf ⟨next_c, hqc⟩
      have hle : uyc.1 ≤ cza0.1 := by rw [← htgt]; exact restrictNodes_tgt_le _ _ cza0
      have hlt1 : uyc.1 < (qNode B hf (xIdx r)).1 := by
        rw [hqEq]; exact Nat.lt_of_le_of_ne hle (fun h => hEq (Fin.ext h.symm))
      have hlt2 : (qNode B hf (xIdx r)).1 < uza.1 := by rw [hqEq]; exact (next_za false).isLt
      have hp1 := (posOf_lt_iff hoa hf (xIdx r) (yIdx c)).mpr hlt1
      have hp2 := (posOf_lt_iff hoa hf (zIdx a) (xIdx r)).mpr hlt2
      rw [hp_yc] at hp1; rw [hp_za] at hp2
      dsimp at hp1 hp2
      have hcases : (posOf B hoa hf (xIdx r)).1 = k + 1 ∨ (posOf B hoa hf (xIdx r)).1 = k + 2 := by
        omega
      rcases hcases with h1 | h2
      · have hpeq : posOf B hoa hf (xIdx r) = ⟨k + 1, by omega⟩ := Fin.ext h1
        have hvar : xIdx r = yIdx a := by
          have := congrArg (topLabel B hoa hf) hpeq; simpa [hl1] using this
        exact absurd hvar (xIdx_ne_yIdx r a)
      · have hpeq : posOf B hoa hf (xIdx r) = ⟨k + 2, by omega⟩ := Fin.ext h2
        have hvar : xIdx r = xIdx b := by
          have := congrArg (topLabel B hoa hf) hpeq; simpa [hl2] using this
        rw [← hqEq, hvar]
  -- Step 2: From `Bz1` (Lemma 14(3)): `cya0 = uxb`, `cxb0 = uyc`, and `tgt_{z=1} cxb1` is `.sink
  -- true`.
  have hcya0_eq : cya0 = uxb := by
    have hq_ya_z1 : QueriesAt Bz1.nodes uya (yIdx a) :=
      (queriesAt_restrictNodes_iff _ _ _ _).mpr ⟨queriesAt_qNode hf (yIdx a), by simp⟩
    have hq_xb_z1 : QueriesAt Bz1.nodes uxb (xIdx b) :=
      (queriesAt_restrictNodes_iff _ _ _ _).mpr ⟨queriesAt_qNode hf (xIdx b), by simp⟩
    obtain ⟨next_ya_z1, hst_ya_z1⟩ := hq_ya_z1
    have h0_z1 : (next_ya_z1 false).castLE (Nat.le_of_lt uya.isLt) = uxb := by
      refine h14_3.2.2.2.1 uya uxb (yIdx a) next_ya_z1 hst_ya_z1 ⟨xIdx b, hq_xb_z1⟩ hlt_xb_ya ?_
      intro w ⟨var_w, hqw⟩ hlt_w
      have hqwB := (queriesAt_restrictNodes _ _ _ _ hqw).1
      have hqEq := qNode_eq_of_queriesAt hoa hf hqwB
      by_contra hgt; push Not at hgt
      exact hsucc12.2 var_w ⟨by rw [hqEq]; exact hgt, by rw [hqEq]; exact hlt_w⟩
    obtain ⟨_, hbr⟩ := restrictNodes_branch_next (fixZ n true) B.nodes hst_ya hst_ya_z1
    have htgt : (restrictNodes (fixZ n true) B.nodes).2 cya0 = uxb := by
      rw [← hbr false]; exact h0_z1
    by_contra hne
    have hne' : (restrictNodes (fixZ n true) B.nodes).2 cya0 ≠ cya0 := by
      rw [htgt]; exact Ne.symm hne
    obtain ⟨var_c, _, next_c, hqc, _⟩ := restrictNodes_tgt_ne_imp _ _ hne'
    have hEq := qNode_eq_of_queriesAt hoa hf ⟨next_c, hqc⟩
    have hle : uxb.1 ≤ cya0.1 := by rw [← htgt]; exact restrictNodes_tgt_le _ _ cya0
    exact hsucc12.2 var_c
      ⟨by rw [hEq]; exact Nat.lt_of_le_of_ne hle (fun h => hne (Fin.ext h.symm)),
       by rw [hEq]; exact (next_ya false).isLt⟩
  have hcxb1_sink : nodesStepLt B.nodes cxb1 = .sink true := by
    have hq_xb_z1 : QueriesAt Bz1.nodes uxb (xIdx b) :=
      (queriesAt_restrictNodes_iff _ _ _ _).mpr ⟨queriesAt_qNode hf (xIdx b), by simp⟩
    obtain ⟨next_xb_z1, hst_xb_z1⟩ := hq_xb_z1
    have h1_z1 : nodesStepLt Bz1.nodes ((next_xb_z1 true).castLE (Nat.le_of_lt uxb.isLt)) =
        .sink true := h14_3.2.2.1 uxb (xIdx b) next_xb_z1 hst_xb_z1
    obtain ⟨_, hbr⟩ := restrictNodes_branch_next (fixZ n true) B.nodes hst_xb hst_xb_z1
    have htgt_sink : nodesStepLt Bz1.nodes ((restrictNodes (fixZ n true) B.nodes).2 cxb1) =
        .sink true := by
      rw [← hbr true]; exact h1_z1
    cases hst_c : nodesStepLt B.nodes cxb1 with
    | sink bv =>
      have hs1 := restrictNodes_tgt_eq_self_of_sink (fixZ n true) B.nodes hst_c
      have hs2 := nodesStepLt_restrictNodes_of_sink (fixZ n true) B.nodes hst_c
      change nodesStepLt (restrictNodes (fixZ n true) B.nodes).1
        ((restrictNodes (fixZ n true) B.nodes).2 cxb1) = .sink true at htgt_sink
      rw [hs1, hs2] at htgt_sink
      cases htgt_sink; rfl
    | branch var_c next_c =>
      exfalso
      have hfix_c : fixZ n true var_c ≠ none := by
        intro hnone
        have hq_z1 : QueriesAt Bz1.nodes cxb1 var_c :=
          (queriesAt_restrictNodes_iff _ _ _ _).mpr ⟨⟨next_c, hst_c⟩, hnone⟩
        have hself := restrictNodes_tgt_eq_self_of_queriesAt (fixZ n true) B.nodes
          ⟨next_c, hst_c⟩ hnone
        rw [hself] at htgt_sink
        obtain ⟨_, hst_z1⟩ := hq_z1
        rw [hst_z1] at htgt_sink; cases htgt_sink
      obtain ⟨r, rfl⟩ : ∃ r : Fin n, var_c = zIdx r := by
        rcases eq_xIdx_or_yIdx_or_zIdx var_c with ⟨r, rfl⟩ | ⟨r, rfl⟩ | ⟨r, rfl⟩
        · simp at hfix_c
        · simp at hfix_c
        · exact ⟨r, rfl⟩
      -- `cxb1 = qNode (zIdx r)` with `cxb1.1 < uxb.1 < uza.1`!
      -- Test `s1 = (1^n, 0^n, e_a)`: reaches `uza → uya → uxb → cxb1`, contradicting Lemma 14(2)!
      let s1 := packXYZ' (onesVec (n := n)) zerosVec (unitVec a)
      have hr_uza : ReachesOn B.nodes s1 B.start uza :=
        reachesOn_onesX_unitZ_zNode hoa hf (i := a) (j := a) le_rfl
      have hr_cxb1 : ReachesOn B.nodes s1 B.start cxb1 := by
        refine reachesOn_trans hr_uza (ReachesOn.step hst_za ?_)
        have hza : s1 (zIdx a) = true := by simp [s1]
        rw [hza]; change ReachesOn B.nodes s1 cza1 cxb1; rw [hcza1_eq]
        refine ReachesOn.step hst_ya ?_
        have hya : s1 (yIdx a) = false := by simp [s1]
        rw [hya]; change ReachesOn B.nodes s1 cya0 cxb1; rw [hcya0_eq]
        refine ReachesOn.step hst_xb ?_
        have hxb : s1 (xIdx b) = true := by simp [s1]
        rw [hxb]; exact ReachesOn.refl _
      have hcons1 : ∀ var bv, fixX n true var = some bv → s1 var = bv := by
        intro var bv hv
        rcases eq_xIdx_or_yIdx_or_zIdx var with ⟨j, rfl⟩ | ⟨j, rfl⟩ | ⟨j, rfl⟩
        · simp only [fixX_xIdx, Option.some.injEq] at hv; subst hv; simp [s1]
        · simp at hv
        · simp at hv
      have hq_r_B1 : QueriesAt B1.nodes cxb1 (zIdx r) :=
        (queriesAt_restrictNodes_iff _ _ _ _).mpr ⟨⟨next_c, hst_c⟩, by simp⟩
      obtain ⟨uzr, hq_uzr, _, huzr_eval⟩ := h14_2.2.2.1 r
      have hEq_r : cxb1 = uzr :=
        isOnceAppearance_restrictBP B (fixX n true) hoa cxb1 uzr (zIdx r) hq_r_B1 hq_uzr
      have hlt_cxb1 : cxb1.1 < uza.1 := ((next_xb true).isLt).trans (hlt_xb_ya.trans hlt_ya_za)
      have hnot_mem : a ∉ remZ B1 cxb1 :=
        h14_2.2.2.2 uza a ((queriesAt_restrictNodes_iff _ _ _ _).mpr
          ⟨queriesAt_qNode hf (zIdx a), by simp⟩) cxb1 hlt_cxb1
      have hev_s1 : B.eval s1 = false := by
        change B.nodes.eval s1 B.start = false
        rw [reachesOn_eval hr_cxb1, ← eval_restrictNodes_tgt (fixX n true) B.nodes hcons1 cxb1,
          restrictNodes_tgt_eq_self_of_queriesAt (fixX n true) B.nodes ⟨next_c, hst_c⟩ (by simp)]
        change B1.nodes.eval s1 cxb1 = false
        rw [hEq_r, huzr_eval s1, ← hEq_r]
        refine decide_eq_false fun ⟨j, hj, hzj⟩ => ?_
        have hja : j = a := by
          simp only [s1, packXYZ'_zIdx, unitVec_apply, decide_eq_true_eq] at hzj; exact hzj
        subst hja; exact hnot_mem hj
      have hg1 := hf s1 true (by simp [s1])
      rw [hev_s1] at hg1; cases hg1
  -- Step 3: Rule out `cza0 = uxb`, leaving `cza0 = uyc`.
  have hcza0_eq : cza0 = uyc := by
    rcases hcza0_cases with h | h
    · exact h
    · exfalso
      let s0 := packXYZ' (onesVec (n := n)) zerosVec zerosVec
      have hr_uza : ReachesOn B.nodes s0 B.start uza := (reachesOn_onesX_zerosYZ_zNode hoa hf a).2
      have hr_cxb1 : ReachesOn B.nodes s0 B.start cxb1 := by
        refine reachesOn_trans hr_uza (ReachesOn.step hst_za ?_)
        have hza : s0 (zIdx a) = false := by simp [s0]
        rw [hza]; change ReachesOn B.nodes s0 cza0 cxb1; rw [h]
        refine ReachesOn.step hst_xb ?_
        have hxb : s0 (xIdx b) = true := by simp [s0]
        rw [hxb]; exact ReachesOn.refl _
      have hev_s0 : B.eval s0 = true := by
        change B.nodes.eval s0 B.start = true
        rw [reachesOn_eval hr_cxb1, eval_eq_nodesStepLt, hcxb1_sink]
      have hg0 := hf s0 false (by simp [s0])
      rw [hev_s0] at hg0; cases hg0
  -- Step 4: Show `cyc0 = uzc`.
  have hcyc0_eq : cyc0 = uzc := by
    let s0 := packXYZ' (onesVec (n := n)) zerosVec zerosVec
    let sc := packXYZ' (onesVec (n := n)) zerosVec (unitVec c)
    have hr_s0_za : ReachesOn B.nodes s0 B.start uza := (reachesOn_onesX_zerosYZ_zNode hoa hf a).2
    have hr_sc_za : ReachesOn B.nodes sc B.start uza :=
      reachesOn_onesX_unitZ_zNode hoa hf
        (Nat.le_of_lt (hlt_zc_yc.trans (hlt_yc_xb.trans (hlt_xb_ya.trans hlt_ya_za))))
    have hr_s0_cyc0 : ReachesOn B.nodes s0 B.start cyc0 := by
      refine reachesOn_trans hr_s0_za (ReachesOn.step hst_za ?_)
      have hza : s0 (zIdx a) = false := by simp [s0]
      rw [hza]; change ReachesOn B.nodes s0 cza0 cyc0; rw [hcza0_eq]
      refine ReachesOn.step hst_yc ?_
      have hyc : s0 (yIdx c) = false := by simp [s0]
      rw [hyc]; exact ReachesOn.refl _
    have hr_sc_cyc0 : ReachesOn B.nodes sc B.start cyc0 := by
      refine reachesOn_trans hr_sc_za (ReachesOn.step hst_za ?_)
      have hza : sc (zIdx a) = false := by simp [sc, ha_ne_c]
      rw [hza]; change ReachesOn B.nodes sc cza0 cyc0; rw [hcza0_eq]
      refine ReachesOn.step hst_yc ?_
      have hyc : sc (yIdx c) = false := by simp [sc]
      rw [hyc]; exact ReachesOn.refl _
    rcases lt_trichotomy cyc0.1 uzc.1 with hlt | hEq | hgt
    · exfalso
      have hcons1 : ∀ var bv, fixX n true var = some bv → s0 var = bv := by
        intro var bv hv
        rcases eq_xIdx_or_yIdx_or_zIdx var with ⟨j, rfl⟩ | ⟨j, rfl⟩ | ⟨j, rfl⟩
        · simp only [fixX_xIdx, Option.some.injEq] at hv; subst hv; simp [s0]
        · simp at hv
        · simp at hv
      have hcons1' : ∀ var bv, fixX n true var = some bv → sc var = bv := by
        intro var bv hv
        rcases eq_xIdx_or_yIdx_or_zIdx var with ⟨j, rfl⟩ | ⟨j, rfl⟩ | ⟨j, rfl⟩
        · simp only [fixX_xIdx, Option.some.injEq] at hv; subst hv; simp [sc]
        · simp at hv
        · simp at hv
      let t1 := (restrictNodes (fixX n true) B.nodes).2 cyc0
      have hr_t1 : ReachesOn B1.nodes s0 B1.start t1 :=
        reachesOn_restrictNodes (fixX n true) B.nodes hcons1 hr_s0_cyc0
      have ht1_eval := h14_2.2.1 t1 ⟨s0, fun j => by simp [s0], hr_t1⟩
      have ht1_lt : t1.1 < uzc.1 := (restrictNodes_tgt_le _ _ cyc0).trans_lt hlt
      have hnot_mem : c ∉ remZ B1 t1 :=
        h14_2.2.2.2 uzc c ((queriesAt_restrictNodes_iff _ _ _ _).mpr
          ⟨queriesAt_qNode hf (zIdx c), by simp⟩) t1 ht1_lt
      have hev_sc : B.eval sc = false := by
        change B.nodes.eval sc B.start = false
        rw [reachesOn_eval hr_sc_cyc0, ← eval_restrictNodes_tgt (fixX n true) B.nodes hcons1' cyc0]
        change B1.nodes.eval sc t1 = false
        rw [ht1_eval sc]
        refine decide_eq_false fun ⟨j, hj, hzj⟩ => ?_
        have hjc : j = c := by
          simp only [sc, packXYZ'_zIdx, unitVec_apply, decide_eq_true_eq] at hzj; exact hzj
        subst hjc; exact hnot_mem hj
      have hg1 := hf sc true (by simp [sc])
      rw [hev_sc] at hg1; cases hg1
    · exact Fin.ext hEq
    · exfalso
      cases hst_c : nodesStepLt B.nodes cyc0 with
      | sink bv =>
        have h0 : B.eval s0 = bv := by
          change B.nodes.eval s0 B.start = bv
          rw [reachesOn_eval hr_s0_cyc0, eval_eq_nodesStepLt, hst_c]
        have h1 : B.eval sc = bv := by
          change B.nodes.eval sc B.start = bv
          rw [reachesOn_eval hr_sc_cyc0, eval_eq_nodesStepLt, hst_c]
        have hg0 := hf s0 false (by simp [s0])
        have hg1 := hf sc true (by simp [sc])
        rw [h0] at hg0; rw [h1] at hg1; rw [hg0] at hg1; cases hg1
      | branch var_c next_c =>
        have hEq := qNode_eq_of_queriesAt hoa hf ⟨next_c, hst_c⟩
        exact hsucc34.2 var_c ⟨by rw [hEq]; exact hgt, by rw [hEq]; exact (next_yc false).isLt⟩
  -- Step 5: Contradiction with `IsYZBlock B0 c uyc uzc tail?`.
  obtain ⟨_, nextA, hstA, _, hA0⟩ := hblk_c.2.2.1
  obtain ⟨_, hbr0⟩ := restrictNodes_branch_next (fixX n false) B.nodes hst_yc hstA
  have h0_tgt : (nextA false).castLE (Nat.le_of_lt uyc.isLt) = uzc := by
    rw [hbr0 false]
    change (restrictNodes (fixX n false) B.nodes).2 cyc0 = uzc
    rw [hcyc0_eq]
    exact restrictNodes_tgt_eq_self_of_queriesAt (fixX n false) B.nodes
      (queriesAt_qNode hf (zIdx c)) (by simp)
  by_cases h2 : idx_c + 1 < blocks.length
  · simp only [h2, ↓reduceDIte] at hA0
    have h1 := hA0.1
    have h2' : ((nextA false).castLE (Nat.le_of_lt uyc.isLt)).1 =
        blocks[idx_c + 1].2.1.1 := congrArg Fin.val hA0.2
    have h3 : ((nextA false).castLE (Nat.le_of_lt uyc.isLt)).1 = uzc.1 :=
      congrArg Fin.val h0_tgt
    omega
  · simp only [h2, ↓reduceDIte] at hA0
    obtain ⟨varB, nextB, hstB, hB1, _⟩ := hblk_c.2.2.2
    let w1 : BitString (3 * n) := fun _ => true
    have hz0 : (qNode B hf (zIdx c) : Fin B0.size) =
        (nextA false).castLE (Nat.le_of_lt uyc.isLt) :=
      Fin.ext (congrArg Fin.val h0_tgt.symm)
    have hfalse : B0.nodes.eval w1 (qNode B hf (zIdx c)) = false := by
      rw [hz0]; exact hA0 w1
    have hev := eval_eq_nodesStepLt B0.nodes w1 (qNode B hf (zIdx c))
    rw [hstB] at hev
    dsimp only at hev
    have hw1 : w1 varB = true := rfl
    rw [hw1, hB1 w1] at hev
    rw [hev] at hfalse
    cases hfalse

end Lemma16

/-! ### Lemma 12: Partition into Consecutive `xyz`-Triplets -/

section Lemma12

variable {n : ℕ}

/-- Full structural decomposition guaranteed by **Lemma 12** for an oaBP `B` computing
`gammaPrime n`:
* `kappa : Equiv.Perm (Fin n)` maps each `y`-index `i` to the `x`-index `kappa i` in its triplet.
* `blockOrder : Equiv.Perm (Fin n)` orders the `n` triplets topologically (`r ↦ τ r`).
* `triplet_eq`: the three variables at positions `3r, 3r + 1, 3r + 2` are
  `{x_{kappa (τ r)}, y_{τ r}, z_{τ r}}`.
* `neighbors`: `x_{kappa i}` is an immediate topological neighbor of `y_i`.
* `dagger`: if `x_{kappa i}` precedes both `y_i` and `z_i`, then its `1`-edge does not evaluate to
  constant `true`. -/
structure TripletDecomposition {B : BranchingProgram (Fin (3 * n)) Bool}
    (hoa : IsOnceAppearance B) (hf : ComputesGammaPrime n B.eval) where
  /-- Permutation `κ` matching each `y_i` block to its companion `x_{κ i}` variable. -/
  kappa : Equiv.Perm (Fin n)
  /-- Topological permutation `τ` ordering the `n` triplets from start to sink. -/
  blockOrder : Equiv.Perm (Fin n)
  triplet_eq : ∀ r : Fin n,
    ({ topLabel B hoa hf ⟨3 * r.1, by omega⟩,
       topLabel B hoa hf ⟨3 * r.1 + 1, by omega⟩,
       topLabel B hoa hf ⟨3 * r.1 + 2, by omega⟩ } : Finset (Fin (3 * n))) =
      {xIdx (kappa (blockOrder r)), yIdx (blockOrder r), zIdx (blockOrder r)}
  neighbors : ∀ i : Fin n, TopNeighbors B hoa hf (xIdx (kappa i)) (yIdx i)
  dagger : ∀ i : Fin n,
    (posOf B hoa hf (xIdx (kappa i))).1 < (posOf B hoa hf (yIdx i)).1 →
    (posOf B hoa hf (xIdx (kappa i))).1 < (posOf B hoa hf (zIdx i)).1 →
    ∀ (next : Bool → Fin (qNode B hf (xIdx (kappa i))).1),
      nodesStepLt B.nodes (qNode B hf (xIdx (kappa i))) = .branch (xIdx (kappa i)) next →
      ¬ (∀ w, B.nodes.eval w ((next true).castLE
        (Nat.le_of_lt (qNode B hf (xIdx (kappa i))).isLt)) = true)

/-- For any `TripletDecomposition`, the `x, y, z` variables of triplet `r` have topological
positions with integer quotient `r.1` modulo `3`. -/
theorem TripletDecomposition.pos_div_three {B : BranchingProgram (Fin (3 * n)) Bool}
    {hoa : IsOnceAppearance B} {hf : ComputesGammaPrime n B.eval}
    (D : TripletDecomposition hoa hf) (r : Fin n) :
    (posOf B hoa hf (xIdx (D.kappa (D.blockOrder r)))).1 / 3 = r.1 ∧
    (posOf B hoa hf (yIdx (D.blockOrder r))).1 / 3 = r.1 ∧
    (posOf B hoa hf (zIdx (D.blockOrder r))).1 / 3 = r.1 := by
  have hmem : ∀ v : Fin (3 * n),
      v ∈ ({xIdx (D.kappa (D.blockOrder r)), yIdx (D.blockOrder r),
            zIdx (D.blockOrder r)} : Finset (Fin (3 * n))) →
      (posOf B hoa hf v).1 / 3 = r.1 := by
    intro v hv
    rw [← D.triplet_eq r] at hv
    simp only [Finset.mem_insert, Finset.mem_singleton] at hv
    rcases hv with rfl | rfl | rfl
    · rw [show posOf B hoa hf (topLabel B hoa hf ⟨3 * r.1, by omega⟩) = ⟨3 * r.1, by omega⟩
        from Equiv.symm_apply_apply _ _]; dsimp; omega
    · rw [show posOf B hoa hf (topLabel B hoa hf ⟨3 * r.1 + 1, by omega⟩) =
        ⟨3 * r.1 + 1, by omega⟩ from Equiv.symm_apply_apply _ _]; dsimp; omega
    · rw [show posOf B hoa hf (topLabel B hoa hf ⟨3 * r.1 + 2, by omega⟩) =
        ⟨3 * r.1 + 2, by omega⟩ from Equiv.symm_apply_apply _ _]; dsimp; omega
  exact ⟨hmem _ (by simp), hmem _ (by simp), hmem _ (by simp)⟩

/-- Uniqueness of `(kappa, blockOrder)` in Lemma 12: any two triplet partitions of the topological
ordering of `B` define the exact same permutations `kappa` and `blockOrder`. -/
theorem kappa_unique {B : BranchingProgram (Fin (3 * n)) Bool}
    {hoa : IsOnceAppearance B} {hf : ComputesGammaPrime n B.eval}
    (D₁ D₂ : TripletDecomposition hoa hf) :
    D₁.kappa = D₂.kappa ∧ D₁.blockOrder = D₂.blockOrder := by
  have hblk : D₁.blockOrder = D₂.blockOrder := by
    ext r
    have h1 := (D₁.pos_div_three r).2.1
    let r' := D₂.blockOrder.symm (D₁.blockOrder r)
    have h2 : (posOf B hoa hf (yIdx (D₁.blockOrder r))).1 / 3 = r'.1 := by
      simpa [r'] using (D₂.pos_div_three r').2.1
    have hr_eq : r = r' := Fin.ext (by omega)
    have hEq := congrArg D₂.blockOrder hr_eq
    have hEq' : D₂.blockOrder r = D₁.blockOrder r := by simpa [r'] using hEq
    exact congrArg Fin.val hEq'.symm
  have hkap : D₁.kappa = D₂.kappa := by
    ext i
    let r := D₁.blockOrder.symm i
    have hi1 : D₁.blockOrder r = i := Equiv.apply_symm_apply _ i
    have hi2 : D₂.blockOrder r = i := by rw [← hblk]; exact hi1
    have hset : ({xIdx (D₁.kappa i), yIdx i, zIdx i} : Finset (Fin (3 * n))) =
        {xIdx (D₂.kappa i), yIdx i, zIdx i} := by
      have h1 := D₁.triplet_eq r
      have h2 := D₂.triplet_eq r
      rw [hi1] at h1; rw [hi2] at h2
      exact h1.symm.trans h2
    have hmem : xIdx (D₁.kappa i) ∈ ({xIdx (D₂.kappa i), yIdx i,
      zIdx i} : Finset (Fin (3 * n))) := by
      rw [← hset]; simp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
    rcases hmem with h | h | h
    · exact congrArg Fin.val (xIdx_injective h)
    · exact absurd h (xIdx_ne_yIdx _ _)
    · exact absurd h (xIdx_ne_zIdx _ _)
  exact ⟨hkap, hblk⟩

/-- **Lemma 12**: Every oaBP `B` computing `gammaPrime n` admits a `TripletDecomposition`
partitioning its `3 * n` query nodes into `n` consecutive `xyz`-triplets
`{x_{κ(τ r)}, y_{τ r}, z_{τ r}}` with `κ` satisfying adjacency to `y` and property `(†)`. -/
theorem lemma12_triplet_blocks {B : BranchingProgram (Fin (3 * n)) Bool}
    (hoa : IsOnceAppearance B) (hf : ComputesGammaPrime n B.eval) :
    Nonempty (TripletDecomposition hoa hf) := by
  classical
  let B0 := restrictBP B (fixX n false)
  obtain ⟨π₀, hπ₀⟩ := lemma15_neighbor_and_dagger hoa hf
  obtain ⟨blocks, hnodup, hmem, hlen, hblocks⟩ := lemma13_restrictX_false hoa hf
  have hspec : ∀ j (hj : j < blocks.length),
      let cur := blocks[j]
      let tail? := if h2 : j + 1 < blocks.length then some blocks[j + 1].2.1 else none
      IsYZBlock B0 cur.1 cur.2.1 cur.2.2 tail? := by
    rcases blocks with _ | ⟨hd, tl⟩
    · intro j hj; simp at hj
    · intro j hj; exact hblocks.2 j hj
  have ⟨hpair, hlt_blk, hno_in, _, _⟩ := blocks_no_yz_between hoa hf hnodup hmem hspec
  -- Build the block-order permutation `τ : Equiv.Perm (Fin n)` from `blocks`.
  let τFun : Fin n → Fin n := fun r => blocks[r.1]'(by omega) |>.1
  have hτ_inj : Function.Injective τFun := by
    intro r₁ r₂ hEq
    have hnd := List.nodup_iff_injective_getElem.mp hnodup
    have h1 : r₁.1 < (blocks.map Prod.fst).length := by simp [hlen]
    have h2 : r₂.1 < (blocks.map Prod.fst).length := by simp [hlen]
    have hget : (blocks.map Prod.fst)[r₁.1]'h1 = (blocks.map Prod.fst)[r₂.1]'h2 := by
      simpa [τFun] using hEq
    exact Fin.ext (by
      have := congrArg Fin.val (@hnd ⟨r₁.1, h1⟩ ⟨r₂.1, h2⟩ hget)
      dsimp at this; exact this)
  let τ : Equiv.Perm (Fin n) := Equiv.ofBijective τFun
    ⟨hτ_inj, Finite.injective_iff_surjective.mp hτ_inj⟩
  -- Position bounds for each block `r`: `posOf (yIdx (τ r))` and `posOf (zIdx (τ r))` strictly
  -- precede those of any later block `r' > r`, and no other `y`/`z`-variable lies between them.
  have hblk_order : ∀ r₁ r₂ : Fin n, r₁.1 < r₂.1 →
      (posOf B hoa hf (yIdx (τ r₁))).1 < (posOf B hoa hf (yIdx (τ r₂))).1 ∧
      (posOf B hoa hf (yIdx (τ r₁))).1 < (posOf B hoa hf (zIdx (τ r₂))).1 ∧
      (posOf B hoa hf (zIdx (τ r₁))).1 < (posOf B hoa hf (yIdx (τ r₂))).1 ∧
      (posOf B hoa hf (zIdx (τ r₁))).1 < (posOf B hoa hf (zIdx (τ r₂))).1 := by
    intro r₁ r₂ hlt
    have hr1 : r₁.1 < blocks.length := by omega
    have hr2 : r₂.1 < blocks.length := by omega
    have hq_lt := hlt_blk r₁.1 r₂.1 hr1 hr2 hlt
    have hba1 := (hspec r₁.1 hr1).1
    have hba2 := (hspec r₂.1 hr2).1
    have hp1 := hpair r₁.1 hr1
    have hp2 := hpair r₂.1 hr2
    dsimp only at hp1 hp2
    have hy1_ge : blocks[r₁.1].2.2.1 ≤ (qNode B hf (yIdx (τ r₁))).1 := by
      rcases hp1 with ⟨h1, _⟩ | ⟨_, h2⟩
      · change blocks[r₁.1].2.1 = qNode B hf (yIdx (τ r₁)) at h1; rw [← h1]; omega
      · change blocks[r₁.1].2.2 = qNode B hf (yIdx (τ r₁)) at h2; rw [← h2]
    have hz1_ge : blocks[r₁.1].2.2.1 ≤ (qNode B hf (zIdx (τ r₁))).1 := by
      rcases hp1 with ⟨_, h2⟩ | ⟨h1, _⟩
      · change blocks[r₁.1].2.2 = qNode B hf (zIdx (τ r₁)) at h2; rw [← h2]
      · change blocks[r₁.1].2.1 = qNode B hf (zIdx (τ r₁)) at h1; rw [← h1]; omega
    have hy2_le : (qNode B hf (yIdx (τ r₂))).1 ≤ blocks[r₂.1].2.1.1 := by
      rcases hp2 with ⟨h1, _⟩ | ⟨_, h2⟩
      · change blocks[r₂.1].2.1 = qNode B hf (yIdx (τ r₂)) at h1; rw [← h1]
      · change blocks[r₂.1].2.2 = qNode B hf (yIdx (τ r₂)) at h2; rw [← h2]; omega
    have hz2_le : (qNode B hf (zIdx (τ r₂))).1 ≤ blocks[r₂.1].2.1.1 := by
      rcases hp2 with ⟨_, h2⟩ | ⟨h1, _⟩
      · change blocks[r₂.1].2.2 = qNode B hf (zIdx (τ r₂)) at h2; rw [← h2]; omega
      · change blocks[r₂.1].2.1 = qNode B hf (zIdx (τ r₂)) at h1; rw [← h1]
    exact ⟨(posOf_lt_iff hoa hf _ _).mpr (by omega),
      (posOf_lt_iff hoa hf _ _).mpr (by omega),
      (posOf_lt_iff hoa hf _ _).mpr (by omega),
      (posOf_lt_iff hoa hf _ _).mpr (by omega)⟩
  -- No `y`/`z`-variable lies strictly between `y_i` and `z_i` in `posOf` order.
  have hno_yz_between_yz : ∀ (i j : Fin n),
      (¬ ((posOf B hoa hf (yIdx i)).1 < (posOf B hoa hf (yIdx j)).1 ∧
          (posOf B hoa hf (yIdx j)).1 < (posOf B hoa hf (zIdx i)).1)) ∧
      (¬ ((posOf B hoa hf (zIdx i)).1 < (posOf B hoa hf (yIdx j)).1 ∧
          (posOf B hoa hf (yIdx j)).1 < (posOf B hoa hf (yIdx i)).1)) ∧
      (¬ ((posOf B hoa hf (yIdx i)).1 < (posOf B hoa hf (zIdx j)).1 ∧
          (posOf B hoa hf (zIdx j)).1 < (posOf B hoa hf (zIdx i)).1)) ∧
      (¬ ((posOf B hoa hf (zIdx i)).1 < (posOf B hoa hf (zIdx j)).1 ∧
          (posOf B hoa hf (zIdx j)).1 < (posOf B hoa hf (yIdx i)).1)) := by
    intro i j
    let r := τ.symm i
    have hr : r.1 < blocks.length := by omega
    have hri : blocks[r.1].1 = i := by
      change τ r = i; exact Equiv.apply_symm_apply τ i
    have hin := hno_in r.1 hr j; dsimp only at hin
    have hp := hpair r.1 hr; dsimp only at hp; rw [hri] at hp
    have hba := (hspec r.1 hr).1
    rcases hp with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [h1, h2] at hin hba
      have hpyz := (posOf_lt_iff hoa hf (yIdx i) (zIdx i)).mpr hba
      refine ⟨?_, fun ⟨a, b⟩ => by omega, ?_, fun ⟨a, b⟩ => by omega⟩
      · rintro ⟨a, b⟩
        exact hin.1 ⟨(posOf_lt_iff hoa hf _ _).mp b, (posOf_lt_iff hoa hf _ _).mp a⟩
      · rintro ⟨a, b⟩
        exact hin.2 ⟨(posOf_lt_iff hoa hf _ _).mp b, (posOf_lt_iff hoa hf _ _).mp a⟩
    · rw [h1, h2] at hin hba
      have hpzy := (posOf_lt_iff hoa hf (zIdx i) (yIdx i)).mpr hba
      refine ⟨fun ⟨a, b⟩ => by omega, ?_, fun ⟨a, b⟩ => by omega, ?_⟩
      · rintro ⟨a, b⟩
        exact hin.1 ⟨(posOf_lt_iff hoa hf _ _).mp b, (posOf_lt_iff hoa hf _ _).mp a⟩
      · rintro ⟨a, b⟩
        exact hin.2 ⟨(posOf_lt_iff hoa hf _ _).mp b, (posOf_lt_iff hoa hf _ _).mp a⟩
  -- Define modified `π' : Fin n → Fin n`: whenever an `x`-neighbor of `y_i` lies strictly
  -- between `y_i` and `z_i`, choose it; otherwise keep `π₀ i`.
  let BetweenYZ (i k : Fin n) : Prop :=
    TopNeighbors B hoa hf (xIdx k) (yIdx i) ∧
    (((posOf B hoa hf (yIdx i)).1 < (posOf B hoa hf (xIdx k)).1 ∧
      (posOf B hoa hf (xIdx k)).1 < (posOf B hoa hf (zIdx i)).1) ∨
     ((posOf B hoa hf (zIdx i)).1 < (posOf B hoa hf (xIdx k)).1 ∧
      (posOf B hoa hf (xIdx k)).1 < (posOf B hoa hf (yIdx i)).1))
  let π' : Fin n → Fin n := fun i =>
    if h : ∃ k, BetweenYZ i k then h.choose else π₀ i
  have hπ'_nb : ∀ i : Fin n, TopNeighbors B hoa hf (xIdx (π' i)) (yIdx i) := by
    intro i; dsimp only [π']
    split_ifs with h
    · exact h.choose_spec.1
    · exact (hπ₀ i).1
  have hπ'_dag : ∀ i : Fin n,
      (posOf B hoa hf (xIdx (π' i))).1 < (posOf B hoa hf (yIdx i)).1 →
      (posOf B hoa hf (xIdx (π' i))).1 < (posOf B hoa hf (zIdx i)).1 →
      ∀ (next : Bool → Fin (qNode B hf (xIdx (π' i))).1),
        nodesStepLt B.nodes (qNode B hf (xIdx (π' i))) = .branch (xIdx (π' i)) next →
        ¬ (∀ w, B.nodes.eval w ((next true).castLE
          (Nat.le_of_lt (qNode B hf (xIdx (π' i))).isLt)) = true) := by
    intro i h1 h2
    by_cases h : ∃ k, BetweenYZ i k
    · exfalso
      have h_eq : π' i = h.choose := by simp [π', h]
      rw [h_eq] at h1 h2
      rcases h.choose_spec.2 with ⟨a, b⟩ | ⟨a, b⟩ <;> omega
    · have h_eq : π' i = π₀ i := by simp [π', h]
      rw [h_eq] at h1 h2 ⊢
      exact (hπ₀ i).2 h1 h2
  -- Key property of `π'`: if `|posOf (y_i) - posOf (z_i)| > 1`, then `x_{π' i}` lies strictly
  -- between `y_i` and `z_i`!
  have hπ'_between_of_gap : ∀ i : Fin n,
      ((posOf B hoa hf (zIdx i)).1 + 1 < (posOf B hoa hf (yIdx i)).1 ∨
       (posOf B hoa hf (yIdx i)).1 + 1 < (posOf B hoa hf (zIdx i)).1) →
      BetweenYZ i (π' i) := by
    intro i hgap
    have hex : ∃ k, BetweenYZ i k := by
      rcases hgap with hzy | hyz
      · let p : Fin (3 * n) := ⟨(posOf B hoa hf (yIdx i)).1 - 1, by omega⟩
        let v := topLabel B hoa hf p
        have hpv : posOf B hoa hf v = p := Equiv.symm_apply_apply _ p
        rcases eq_xIdx_or_yIdx_or_zIdx v with ⟨k, hk⟩ | ⟨j, hj⟩ | ⟨j, hj⟩
        · rw [hk] at hpv
          exact ⟨k, .inl (by rw [hpv]; dsimp [p]; omega),
            .inr ⟨by rw [hpv]; dsimp [p]; omega, by rw [hpv]; dsimp [p]; omega⟩⟩
        · rw [hj] at hpv
          exact absurd ⟨by rw [hpv]; dsimp [p]; omega, by rw [hpv]; dsimp [p]; omega⟩
            (hno_yz_between_yz i j).2.1
        · rw [hj] at hpv
          exact absurd ⟨by rw [hpv]; dsimp [p]; omega, by rw [hpv]; dsimp [p]; omega⟩
            (hno_yz_between_yz i j).2.2.2
      · let p : Fin (3 * n) := ⟨(posOf B hoa hf (yIdx i)).1 + 1, by omega⟩
        let v := topLabel B hoa hf p
        have hpv : posOf B hoa hf v = p := Equiv.symm_apply_apply _ p
        rcases eq_xIdx_or_yIdx_or_zIdx v with ⟨k, hk⟩ | ⟨j, hj⟩ | ⟨j, hj⟩
        · rw [hk] at hpv
          exact ⟨k, .inr (by rw [hpv]),
            .inl ⟨by rw [hpv]; dsimp [p]; omega, by rw [hpv]; dsimp [p]; omega⟩⟩
        · rw [hj] at hpv
          exact absurd ⟨by rw [hpv]; dsimp [p]; omega, by rw [hpv]; dsimp [p]; omega⟩
            (hno_yz_between_yz i j).1
        · rw [hj] at hpv
          exact absurd ⟨by rw [hpv]; dsimp [p]; omega, by rw [hpv]; dsimp [p]; omega⟩
            (hno_yz_between_yz i j).2.2.1
    change BetweenYZ i (if h : ∃ k, BetweenYZ i k then h.choose else π₀ i)
    simp only [hex, ↓reduceDIte]
    exact hex.choose_spec
  -- Prove `π'` is injective using `lemma16_ordered_repaired`!
  have hπ'_inj : Function.Injective π' := by
    suffices hordered : ∀ i j : Fin n, π' i = π' j →
        (posOf B hoa hf (yIdx i)).1 < (posOf B hoa hf (yIdx j)).1 → False by
      intro i j hEq
      by_contra hne
      have hp_ne : (posOf B hoa hf (yIdx i)).1 ≠ (posOf B hoa hf (yIdx j)).1 := fun h =>
        hne (yIdx_injective ((posOf B hoa hf).injective (Fin.ext h)))
      rcases lt_or_gt_of_ne hp_ne with hlt | hgt
      · exact hordered i j hEq hlt
      · exact hordered j i hEq.symm hgt
    intro i j hEq hlt_ij
    set b := π' i with hb_def
    have hnb_i : TopNeighbors B hoa hf (xIdx b) (yIdx i) := hπ'_nb i
    have hnb_j : TopNeighbors B hoa hf (xIdx b) (yIdx j) := by
      simpa [hb_def, ← hEq] using hπ'_nb j
    have hpyi_xb : (posOf B hoa hf (yIdx i)).1 + 1 = (posOf B hoa hf (xIdx b)).1 := by
      rcases hnb_i with h1 | h1 <;> rcases hnb_j with h2 | h2 <;> omega
    have hpxb_yj : (posOf B hoa hf (xIdx b)).1 + 1 = (posOf B hoa hf (yIdx j)).1 := by
      rcases hnb_i with h1 | h1 <;> rcases hnb_j with h2 | h2 <;> omega
    -- Locate `z_i`: must be immediately before `y_i`.
    have hpzi_lt : (posOf B hoa hf (zIdx i)).1 < (posOf B hoa hf (yIdx i)).1 := by
      have hne_z : (posOf B hoa hf (zIdx i)).1 ≠ (posOf B hoa hf (yIdx i)).1 := fun h =>
        yIdx_ne_zIdx i i ((posOf B hoa hf).injective (Fin.ext h)).symm
      have hne_x : (posOf B hoa hf (zIdx i)).1 ≠ (posOf B hoa hf (xIdx b)).1 := fun h =>
        xIdx_ne_zIdx b i ((posOf B hoa hf).injective (Fin.ext h)).symm
      have hne_yj : (posOf B hoa hf (zIdx i)).1 ≠ (posOf B hoa hf (yIdx j)).1 := fun h =>
        yIdx_ne_zIdx j i ((posOf B hoa hf).injective (Fin.ext h)).symm
      by_contra hge; push Not at hge
      have hgt : (posOf B hoa hf (yIdx j)).1 < (posOf B hoa hf (zIdx i)).1 := by omega
      exact (hno_yz_between_yz i j).1 ⟨hlt_ij, hgt⟩
    have hpzi_eq : (posOf B hoa hf (zIdx i)).1 + 1 = (posOf B hoa hf (yIdx i)).1 := by
      by_contra hne
      have hbet := (hπ'_between_of_gap i (.inl (by omega))).2
      change ((posOf B hoa hf (yIdx i)).1 < (posOf B hoa hf (xIdx (π' i))).1 ∧
        (posOf B hoa hf (xIdx (π' i))).1 < (posOf B hoa hf (zIdx i)).1) ∨
        ((posOf B hoa hf (zIdx i)).1 < (posOf B hoa hf (xIdx (π' i))).1 ∧
        (posOf B hoa hf (xIdx (π' i))).1 < (posOf B hoa hf (yIdx i)).1) at hbet
      rw [← hb_def] at hbet
      rcases hbet with ⟨_, _⟩ | ⟨_, _⟩ <;> omega
    -- Locate `z_j`: must be immediately after `y_j`.
    have hpzj_gt : (posOf B hoa hf (yIdx j)).1 < (posOf B hoa hf (zIdx j)).1 := by
      have hne_z : (posOf B hoa hf (zIdx j)).1 ≠ (posOf B hoa hf (yIdx j)).1 := fun h =>
        yIdx_ne_zIdx j j ((posOf B hoa hf).injective (Fin.ext h)).symm
      have hne_x : (posOf B hoa hf (zIdx j)).1 ≠ (posOf B hoa hf (xIdx b)).1 := fun h =>
        xIdx_ne_zIdx b j ((posOf B hoa hf).injective (Fin.ext h)).symm
      have hne_yi : (posOf B hoa hf (zIdx j)).1 ≠ (posOf B hoa hf (yIdx i)).1 := fun h =>
        yIdx_ne_zIdx i j ((posOf B hoa hf).injective (Fin.ext h)).symm
      by_contra hle; push Not at hle
      have hlt : (posOf B hoa hf (zIdx j)).1 < (posOf B hoa hf (yIdx i)).1 := by omega
      exact (hno_yz_between_yz j i).2.1 ⟨hlt, hlt_ij⟩
    have hpzj_eq : (posOf B hoa hf (yIdx j)).1 + 1 = (posOf B hoa hf (zIdx j)).1 := by
      by_contra hne
      have hbet := (hπ'_between_of_gap j (.inr (by omega))).2
      change ((posOf B hoa hf (yIdx j)).1 < (posOf B hoa hf (xIdx (π' j))).1 ∧
        (posOf B hoa hf (xIdx (π' j))).1 < (posOf B hoa hf (zIdx j)).1) ∨
        ((posOf B hoa hf (zIdx j)).1 < (posOf B hoa hf (xIdx (π' j))).1 ∧
        (posOf B hoa hf (xIdx (π' j))).1 < (posOf B hoa hf (yIdx j)).1) at hbet
      rw [← hEq] at hbet
      rcases hbet with ⟨_, _⟩ | ⟨_, _⟩ <;> omega
    let k := (posOf B hoa hf (zIdx i)).1
    have hk : k + 4 < 3 * n := by have := (posOf B hoa hf (zIdx j)).isLt; omega
    refine lemma16_ordered_repaired hoa hf k hk i b j ⟨?_, ?_, ?_, ?_, ?_⟩
    · have hp : posOf B hoa hf (zIdx i) = ⟨k, by omega⟩ := Fin.ext rfl
      rw [← hp]; exact Equiv.apply_symm_apply _ _
    · have hp : posOf B hoa hf (yIdx i) = ⟨k + 1, by omega⟩ := Fin.ext (by dsimp [k]; omega)
      rw [← hp]; exact Equiv.apply_symm_apply _ _
    · have hp : posOf B hoa hf (xIdx b) = ⟨k + 2, by omega⟩ := Fin.ext (by dsimp [k]; omega)
      rw [← hp]; exact Equiv.apply_symm_apply _ _
    · have hp : posOf B hoa hf (yIdx j) = ⟨k + 3, by omega⟩ := Fin.ext (by dsimp [k]; omega)
      rw [← hp]; exact Equiv.apply_symm_apply _ _
    · have hp : posOf B hoa hf (zIdx j) = ⟨k + 4, by omega⟩ := Fin.ext (by dsimp [k]; omega)
      rw [← hp]; exact Equiv.apply_symm_apply _ _
  let κ : Equiv.Perm (Fin n) := Equiv.ofBijective π'
    ⟨hπ'_inj, Finite.injective_iff_surjective.mp hπ'_inj⟩
  -- Inductive proof that the first `3 * r` positions are exactly the first `r` triplets!
  have hprefix : ∀ r : ℕ, r ≤ n →
      ∀ s : Fin n,
        (s.1 < r →
          (posOf B hoa hf (xIdx (κ (τ s)))).1 < 3 * r ∧
          (posOf B hoa hf (yIdx (τ s))).1 < 3 * r ∧
          (posOf B hoa hf (zIdx (τ s))).1 < 3 * r) ∧
        (r ≤ s.1 →
          3 * r ≤ (posOf B hoa hf (xIdx (κ (τ s)))).1 ∧
          3 * r ≤ (posOf B hoa hf (yIdx (τ s))).1 ∧
          3 * r ≤ (posOf B hoa hf (zIdx (τ s))).1) := by
    intro r
    induction r with
    | zero =>
      intro _ s
      exact ⟨fun h => by omega, fun _ => ⟨Nat.zero_le _, Nat.zero_le _, Nat.zero_le _⟩⟩
    | succ r ih =>
      intro hr1
      have hr : r < n := by omega
      have hprev := ih (Nat.le_of_lt hr)
      let rFin : Fin n := ⟨r, hr⟩
      let i := τ rFin
      -- Every variable at position `p ∈ {3r, 3r+1, 3r+2}` comes from a block `s ≥ r`.
      have hge_of_ge : ∀ (p : Fin (3 * n)), 3 * r ≤ p.1 →
          (∀ s : Fin n, s.1 < r →
            topLabel B hoa hf p ≠ xIdx (κ (τ s)) ∧
            topLabel B hoa hf p ≠ yIdx (τ s) ∧
            topLabel B hoa hf p ≠ zIdx (τ s)) := by
        intro p hp s hs
        have hlt := (hprev s).1 hs
        refine ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩
        · have hv := congrArg (fun v => (posOf B hoa hf v).1) h
          have hp_eq : posOf B hoa hf (topLabel B hoa hf p) = p := Equiv.symm_apply_apply _ p
          rw [hp_eq] at hv; omega
        · have hv := congrArg (fun v => (posOf B hoa hf v).1) h
          have hp_eq : posOf B hoa hf (topLabel B hoa hf p) = p := Equiv.symm_apply_apply _ p
          rw [hp_eq] at hv; omega
        · have hv := congrArg (fun v => (posOf B hoa hf v).1) h
          have hp_eq : posOf B hoa hf (topLabel B hoa hf p) = p := Equiv.symm_apply_apply _ p
          rw [hp_eq] at hv; omega
      -- Helper: for any `j`, `3r ≤ posOf (yIdx j) ↔ r ≤ (τ.symm j).1`.
      have hy_ge : ∀ j : Fin n, 3 * r ≤ (posOf B hoa hf (yIdx j)).1 ↔ r ≤ (τ.symm j).1 := by
        intro j
        have h1 := hprev (τ.symm j)
        rw [Equiv.apply_symm_apply] at h1
        constructor
        · intro h; by_contra hlt; push Not at hlt; have := (h1.1 hlt).2.1; omega
        · intro h; exact (h1.2 h).2.1
      have hx_ge : ∀ j : Fin n, 3 * r ≤ (posOf B hoa hf (xIdx (κ j))).1 ↔ r ≤ (τ.symm j).1 := by
        intro j
        have h1 := hprev (τ.symm j)
        rw [Equiv.apply_symm_apply] at h1
        constructor
        · intro h; by_contra hlt; push Not at hlt; have := (h1.1 hlt).1; omega
        · intro h; exact (h1.2 h).1
      -- First show both `yIdx i` and `zIdx i` lie in `{3r, 3r+1, 3r+2}` (i.e., `< 3r + 3`)!
      have hyz_lt : (posOf B hoa hf (yIdx i)).1 < 3 * r + 3 ∧
          (posOf B hoa hf (zIdx i)).1 < 3 * r + 3 := by
        by_contra hnot
        -- At least one of `y_i, z_i` is at position `≥ 3r + 3`.
        -- Then EVERY `y_j` with `j ≠ i` and `posOf (y_j) ≥ 3r` has `posOf (y_j) ≥ 3r + 4`!
        have hother_y : ∀ j : Fin n, r ≤ (τ.symm j).1 → j ≠ i →
            3 * r + 4 ≤ (posOf B hoa hf (yIdx j)).1 := by
          intro j hj hne
          have hgt_r : rFin.1 < (τ.symm j).1 := by
            by_contra hle; push Not at hle
            have hEq : τ.symm j = rFin := Fin.ext (by
              change (τ.symm j).1 ≤ rFin.1 at hle; dsimp [rFin] at hle ⊢; omega)
            exact hne (by simpa [i] using congrArg τ hEq)
          have ho := hblk_order rFin (τ.symm j) hgt_r
          rw [Equiv.apply_symm_apply] at ho
          change (posOf B hoa hf (yIdx i)).1 < (posOf B hoa hf (yIdx j)).1 ∧
            (posOf B hoa hf (yIdx i)).1 < (posOf B hoa hf (zIdx j)).1 ∧
            (posOf B hoa hf (zIdx i)).1 < (posOf B hoa hf (yIdx j)).1 ∧
            (posOf B hoa hf (zIdx i)).1 < (posOf B hoa hf (zIdx j)).1 at ho
          omega
        -- Similarly, EVERY `y_j` and `z_j` with `j ≠ i` and `s ≥ r` is `≥ 3r + 4`,
        -- so in `{3r, 3r+1, 3r+2}`, at most ONE position can be a `y`/`z`-variable (from `{y_i,
        -- z_i}`).
        -- Therefore AT LEAST TWO positions in `{3r, 3r+1, 3r+2}` are `x`-variables!
        let p0 : Fin (3 * n) := ⟨3 * r, by omega⟩
        let p1 : Fin (3 * n) := ⟨3 * r + 1, by omega⟩
        let p2 : Fin (3 * n) := ⟨3 * r + 2, by omega⟩
        have hnot_other_yz : ∀ (p : Fin (3 * n)), 3 * r ≤ p.1 → p.1 < 3 * r + 3 →
            (∃ k : Fin n, topLabel B hoa hf p = xIdx k) ∨
            topLabel B hoa hf p = yIdx i ∨ topLabel B hoa hf p = zIdx i := by
          intro p hp1 hp2
          rcases eq_xIdx_or_yIdx_or_zIdx (topLabel B hoa hf p) with ⟨k, hk⟩ | ⟨j, hj⟩ | ⟨j, hj⟩
          · exact .inl ⟨k, hk⟩
          · by_cases hji : j = i
            · exact .inr (.inl (by rw [hj, hji]))
            · exfalso
              have hpj : posOf B hoa hf (yIdx j) = p := by
                rw [← hj]; exact Equiv.symm_apply_apply _ p
              have hrj : r ≤ (τ.symm j).1 := (hy_ge j).mp (by rw [hpj]; exact hp1)
              have hge4 := hother_y j hrj hji
              rw [hpj] at hge4; omega
          · by_cases hji : j = i
            · exact .inr (.inr (by rw [hj, hji]))
            · exfalso
              have hpj : posOf B hoa hf (zIdx j) = p := by
                rw [← hj]; exact Equiv.symm_apply_apply _ p
              have hlt_r : ¬ (τ.symm j).1 < r := fun hlt =>
                (hge_of_ge p hp1 (τ.symm j) hlt).2.2 (by simpa using hj)
              have hgt_r : rFin.1 < (τ.symm j).1 := by
                by_contra hle; push Not at hle
                have hEq : τ.symm j = rFin := Fin.ext (by
                  change (τ.symm j).1 ≤ rFin.1 at hle; dsimp [rFin] at hle ⊢; omega)
                exact hji (by simpa [i] using congrArg τ hEq)
              have ho := hblk_order rFin (τ.symm j) hgt_r
              rw [Equiv.apply_symm_apply] at ho
              change (posOf B hoa hf (yIdx i)).1 < (posOf B hoa hf (yIdx j)).1 ∧
                (posOf B hoa hf (yIdx i)).1 < (posOf B hoa hf (zIdx j)).1 ∧
                (posOf B hoa hf (zIdx i)).1 < (posOf B hoa hf (yIdx j)).1 ∧
                (posOf B hoa hf (zIdx i)).1 < (posOf B hoa hf (zIdx j)).1 at ho
              rw [hpj] at ho; omega
        have htwo_x : ∃ a b : Fin n, a ≠ b ∧
            3 * r ≤ (posOf B hoa hf (xIdx a)).1 ∧ (posOf B hoa hf (xIdx a)).1 < 3 * r + 3 ∧
            3 * r ≤ (posOf B hoa hf (xIdx b)).1 ∧ (posOf B hoa hf (xIdx b)).1 < 3 * r + 3 := by
          have hc0 := hnot_other_yz p0 (by dsimp [p0]; omega) (by dsimp [p0]; omega)
          have hc1 := hnot_other_yz p1 (by dsimp [p1]; omega) (by dsimp [p1]; omega)
          have hc2 := hnot_other_yz p2 (by dsimp [p2]; omega) (by dsimp [p2]; omega)
          -- Note: `y_i` and `z_i` cannot BOTH occur among `p0, p1, p2` (contradicts `hnot`).
          have hpair_x : ∀ (q₁ q₂ : Fin (3 * n)), q₁.1 ≠ q₂.1 → 3 * r ≤ q₁.1 → q₁.1 < 3 * r + 3 →
              3 * r ≤ q₂.1 → q₂.1 < 3 * r + 3 →
              ∀ {k₁ k₂ : Fin n}, topLabel B hoa hf q₁ = xIdx k₁ → topLabel B hoa hf q₂ = xIdx k₂ →
              ∃ a b : Fin n, a ≠ b ∧
                3 * r ≤ (posOf B hoa hf (xIdx a)).1 ∧ (posOf B hoa hf (xIdx a)).1 < 3 * r + 3 ∧
                3 * r ≤ (posOf B hoa hf (xIdx b)).1 ∧ (posOf B hoa hf (xIdx b)).1 < 3 * r + 3 := by
            intro q₁ q₂ hne hq1a hq1b hq2a hq2b k₁ k₂ hk1 hk2
            have hp1' : posOf B hoa hf (xIdx k₁) = q₁ := by
              rw [← hk1]; exact Equiv.symm_apply_apply _ q₁
            have hp2' : posOf B hoa hf (xIdx k₂) = q₂ := by
              rw [← hk2]; exact Equiv.symm_apply_apply _ q₂
            refine ⟨k₁, k₂, fun h => hne ?_, by rw [hp1']; exact hq1a, by rw [hp1']; exact hq1b,
              by rw [hp2']; exact hq2a, by rw [hp2']; exact hq2b⟩
            exact congrArg Fin.val (hp1'.symm.trans (by rw [h]; exact hp2'))
          have hyz_contra : ∀ (q₁ q₂ : Fin (3 * n)),
              q₁.1 < 3 * r + 3 → q₂.1 < 3 * r + 3 →
              topLabel B hoa hf q₁ = yIdx i → topLabel B hoa hf q₂ = zIdx i →
              ∃ a b : Fin n, a ≠ b ∧
                3 * r ≤ (posOf B hoa hf (xIdx a)).1 ∧ (posOf B hoa hf (xIdx a)).1 < 3 * r + 3 ∧
                3 * r ≤ (posOf B hoa hf (xIdx b)).1 ∧ (posOf B hoa hf (xIdx b)).1 < 3 * r + 3 := by
            intro q₁ q₂ h1 h2 hy hz
            have hp1' : posOf B hoa hf (yIdx i) = q₁ := by
              rw [← hy]; exact Equiv.symm_apply_apply _ q₁
            have hp2' : posOf B hoa hf (zIdx i) = q₂ := by
              rw [← hz]; exact Equiv.symm_apply_apply _ q₂
            exact absurd ⟨by rw [hp1']; exact h1, by rw [hp2']; exact h2⟩ hnot
          rcases hc0 with ⟨k0, hk0⟩ | h0y | h0z
          · rcases hc1 with ⟨k1, hk1⟩ | h1y | h1z
            · exact hpair_x p0 p1 (by dsimp [p0, p1]; omega) (by dsimp [p0]; omega)
                (by dsimp [p0]; omega) (by dsimp [p1]; omega) (by dsimp [p1]; omega) hk0 hk1
            · rcases hc2 with ⟨k2, hk2⟩ | h2y | h2z
              · exact hpair_x p0 p2 (by dsimp [p0, p2]; omega) (by dsimp [p0]; omega)
                  (by dsimp [p0]; omega) (by dsimp [p2]; omega) (by dsimp [p2]; omega) hk0 hk2
              · have hv := congrArg Fin.val ((topLabel B hoa hf).injective (h1y.trans h2y.symm))
                dsimp [p1, p2] at hv; omega
              · exact hyz_contra p1 p2 (by dsimp [p1]; omega) (by dsimp [p2]; omega) h1y h2z
            · rcases hc2 with ⟨k2, hk2⟩ | h2y | h2z
              · exact hpair_x p0 p2 (by dsimp [p0, p2]; omega) (by dsimp [p0]; omega)
                  (by dsimp [p0]; omega) (by dsimp [p2]; omega) (by dsimp [p2]; omega) hk0 hk2
              · exact hyz_contra p2 p1 (by dsimp [p2]; omega) (by dsimp [p1]; omega) h2y h1z
              · have hv := congrArg Fin.val ((topLabel B hoa hf).injective (h1z.trans h2z.symm))
                dsimp [p1, p2] at hv; omega
          · rcases hc1 with ⟨k1, hk1⟩ | h1y | h1z
            · rcases hc2 with ⟨k2, hk2⟩ | h2y | h2z
              · exact hpair_x p1 p2 (by dsimp [p1, p2]; omega) (by dsimp [p1]; omega)
                  (by dsimp [p1]; omega) (by dsimp [p2]; omega) (by dsimp [p2]; omega) hk1 hk2
              · have hv := congrArg Fin.val ((topLabel B hoa hf).injective (h0y.trans h2y.symm))
                dsimp [p0, p2] at hv; omega
              · exact hyz_contra p0 p2 (by dsimp [p0]; omega) (by dsimp [p2]; omega) h0y h2z
            · have hv := congrArg Fin.val ((topLabel B hoa hf).injective (h0y.trans h1y.symm))
              dsimp [p0, p1] at hv; omega
            · exact hyz_contra p0 p1 (by dsimp [p0]; omega) (by dsimp [p1]; omega) h0y h1z
          · rcases hc1 with ⟨k1, hk1⟩ | h1y | h1z
            · rcases hc2 with ⟨k2, hk2⟩ | h2y | h2z
              · exact hpair_x p1 p2 (by dsimp [p1, p2]; omega) (by dsimp [p1]; omega)
                  (by dsimp [p1]; omega) (by dsimp [p2]; omega) (by dsimp [p2]; omega) hk1 hk2
              · exact hyz_contra p2 p0 (by dsimp [p2]; omega) (by dsimp [p0]; omega) h2y h0z
              · have hv := congrArg Fin.val ((topLabel B hoa hf).injective (h0z.trans h2z.symm))
                dsimp [p0, p2] at hv; omega
            · exact hyz_contra p1 p0 (by dsimp [p1]; omega) (by dsimp [p0]; omega) h1y h0z
            · have hv := congrArg Fin.val ((topLabel B hoa hf).injective (h0z.trans h1z.symm))
              dsimp [p0, p1] at hv; omega
        obtain ⟨a, b, hab, ha1, ha2, hb1, hb2⟩ := htwo_x
        let j₁ := κ.symm a
        let j₂ := κ.symm b
        have hj_ne : j₁ ≠ j₂ := fun h => hab (by simpa [j₁, j₂] using congrArg κ h)
        have hxa : κ j₁ = a := Equiv.apply_symm_apply κ a
        have hxb : κ j₂ = b := Equiv.apply_symm_apply κ b
        have hr1 : r ≤ (τ.symm j₁).1 := (hx_ge j₁).mp (by rw [hxa]; exact ha1)
        have hr2 : r ≤ (τ.symm j₂).1 := (hx_ge j₂).mp (by rw [hxb]; exact hb1)
        by_cases hj1 : j₁ = i
        · have hj2 : j₂ ≠ i := fun h => hj_ne (hj1.trans h.symm)
          have hge4 := hother_y j₂ hr2 hj2
          have hnb := hπ'_nb j₂
          change TopNeighbors B hoa hf (xIdx (κ j₂)) (yIdx j₂) at hnb
          rw [hxb] at hnb
          rcases hnb with h | h <;> omega
        · have hge4 := hother_y j₁ hr1 hj1
          have hnb := hπ'_nb j₁
          change TopNeighbors B hoa hf (xIdx (κ j₁)) (yIdx j₁) at hnb
          rw [hxa] at hnb
          rcases hnb with h | h <;> omega
      -- Now both `yIdx i` and `zIdx i` lie in `[3r, 3r + 3)`.
      -- Show `xIdx (κ i)` ALSO lies in `[3r, 3r + 3)`!
      have hx_lt : (posOf B hoa hf (xIdx (κ i))).1 < 3 * r + 3 := by
        have hnb := hπ'_nb i
        change TopNeighbors B hoa hf (xIdx (κ i)) (yIdx i) at hnb
        by_contra hge; push Not at hge
        -- Since `y_i < 3r + 3` and `x_{κ i} ≥ 3r + 3`, `TopNeighbors` forces `y_i = 3r + 2` and
        -- `x_{κ i} = 3r + 3`!
        have hy_eq : (posOf B hoa hf (yIdx i)).1 = 3 * r + 2 := by
          rcases hnb with h | h <;> omega
        have hx_eq : (posOf B hoa hf (xIdx (κ i))).1 = 3 * r + 3 := by
          rcases hnb with h | h <;> omega
        -- Look at the third element in `{3r, 3r + 1, 3r + 2}` besides `y_i` and `z_i`!
        have hz_ge : 3 * r ≤ (posOf B hoa hf (zIdx i)).1 := (hprev rFin).2 le_rfl |>.2.2
        have hz_ne_y : (posOf B hoa hf (zIdx i)).1 ≠ 3 * r + 2 := by
          rw [← hy_eq]
          intro h; exact yIdx_ne_zIdx i i ((posOf B hoa hf).injective (Fin.ext h)).symm
        let q : Fin (3 * n) :=
          if (posOf B hoa hf (zIdx i)).1 = 3 * r then ⟨3 * r + 1, by omega⟩
          else ⟨3 * r, by omega⟩
        have hq_ge : 3 * r ≤ q.1 := by
          by_cases h : (posOf B hoa hf (zIdx i)).1 = 3 * r <;> simp [q, h]
        have hq_lt : q.1 < 3 * r + 2 := by
          by_cases h : (posOf B hoa hf (zIdx i)).1 = 3 * r <;> simp [q, h]
        have hq_ne_z : q.1 ≠ (posOf B hoa hf (zIdx i)).1 := by
          by_cases h : (posOf B hoa hf (zIdx i)).1 = 3 * r
          · simp [q, h]
          · simp only [q, h, ↓reduceIte]; exact Ne.symm h
        -- `topLabel q` cannot be a `y`/`z`-variable (neither `i` nor `< r` nor `> r`)!
        rcases eq_xIdx_or_yIdx_or_zIdx (topLabel B hoa hf q) with ⟨a, ha⟩ | ⟨j, hj⟩ | ⟨j, hj⟩
        · let j := κ.symm a
          have hkj : κ j = a := Equiv.apply_symm_apply κ a
          have hp_a : posOf B hoa hf (xIdx a) = q := by
            rw [← ha]; exact Equiv.symm_apply_apply _ q
          have hrj : r ≤ (τ.symm j).1 := (hx_ge j).mp (by rw [hkj, hp_a]; exact hq_ge)
          have hj_ne_i : j ≠ i := by
            intro hEq
            have hx_eq' : (posOf B hoa hf (xIdx (κ j))).1 = 3 * r + 3 := by rw [hEq]; exact hx_eq
            rw [hkj, hp_a] at hx_eq'; omega
          have hgt_r : rFin.1 < (τ.symm j).1 := by
            by_contra hle; push Not at hle
            have hEq : τ.symm j = rFin := Fin.ext (by
              change (τ.symm j).1 ≤ rFin.1 at hle; dsimp [rFin] at hle ⊢; omega)
            exact hj_ne_i (by simpa [i] using congrArg τ hEq)
          have ho := hblk_order rFin (τ.symm j) hgt_r
          rw [Equiv.apply_symm_apply] at ho
          have hyj_ge : 3 * r + 3 ≤ (posOf B hoa hf (yIdx j)).1 := by
            change (posOf B hoa hf (yIdx i)).1 < (posOf B hoa hf (yIdx j)).1 ∧ _ at ho
            omega
          have hnb_j := hπ'_nb j
          change TopNeighbors B hoa hf (xIdx (κ j)) (yIdx j) at hnb_j
          rw [hkj] at hnb_j
          rw [topNeighbors_iff] at hnb_j
          rw [hp_a] at hnb_j
          rcases hnb_j with h | h <;> omega
        · have hpj : posOf B hoa hf (yIdx j) = q := by
            rw [← hj]; exact Equiv.symm_apply_apply _ q
          have hrj : r ≤ (τ.symm j).1 := (hy_ge j).mp (by rw [hpj]; exact hq_ge)
          by_cases hji : j = i
          · subst hji; rw [hpj] at hy_eq; omega
          · have hgt_r : rFin.1 < (τ.symm j).1 := by
              by_contra hle; push Not at hle
              have hEq : τ.symm j = rFin := Fin.ext (by
                change (τ.symm j).1 ≤ rFin.1 at hle; dsimp [rFin] at hle ⊢; omega)
              exact hji (by simpa [i] using congrArg τ hEq)
            have ho := (hblk_order rFin (τ.symm j) hgt_r).1
            rw [Equiv.apply_symm_apply] at ho
            change (posOf B hoa hf (yIdx i)).1 < (posOf B hoa hf (yIdx j)).1 at ho
            rw [hpj] at ho; omega
        · have hpj : posOf B hoa hf (zIdx j) = q := by
            rw [← hj]; exact Equiv.symm_apply_apply _ q
          have hnot_lt : ¬ (τ.symm j).1 < r := fun hlt =>
            (hge_of_ge q hq_ge (τ.symm j) hlt).2.2 (by simpa using hj)
          by_cases hji : j = i
          · subst hji; rw [hpj] at hq_ne_z; exact hq_ne_z rfl
          · have hgt_r : rFin.1 < (τ.symm j).1 := by
              by_contra hle; push Not at hle
              have hEq : τ.symm j = rFin := Fin.ext (by
                change (τ.symm j).1 ≤ rFin.1 at hle; dsimp [rFin] at hle ⊢; omega)
              exact hji (by simpa [i] using congrArg τ hEq)
            have ho := (hblk_order rFin (τ.symm j) hgt_r).2.1
            rw [Equiv.apply_symm_apply] at ho
            change (posOf B hoa hf (yIdx i)).1 < (posOf B hoa hf (zIdx j)).1 at ho
            rw [hpj] at ho; omega
      have htri_in : (posOf B hoa hf (xIdx (κ i))).1 ∈ ({3 * r, 3 * r + 1, 3 * r + 2} : Finset ℕ) ∧
          (posOf B hoa hf (yIdx i)).1 ∈ ({3 * r, 3 * r + 1, 3 * r + 2} : Finset ℕ) ∧
          (posOf B hoa hf (zIdx i)).1 ∈ ({3 * r, 3 * r + 1, 3 * r + 2} : Finset ℕ) := by
        have hge := (hprev rFin).2 le_rfl
        change 3 * r ≤ (posOf B hoa hf (xIdx (κ i))).1 ∧
          3 * r ≤ (posOf B hoa hf (yIdx i)).1 ∧ 3 * r ≤ (posOf B hoa hf (zIdx i)).1 at hge
        refine ⟨?_, ?_, ?_⟩ <;> simp only [Finset.mem_insert, Finset.mem_singleton] <;> omega
      have hcard_eq : ({ (posOf B hoa hf (xIdx (κ i))).1, (posOf B hoa hf (yIdx i)).1,
          (posOf B hoa hf (zIdx i)).1 } : Finset ℕ) = {3 * r, 3 * r + 1, 3 * r + 2} := by
        refine Finset.eq_of_subset_of_card_le ?_ ?_
        · intro x hx
          simp only [Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with rfl | rfl | rfl <;> simp [htri_in]
        · have hne1 : (posOf B hoa hf (xIdx (κ i))).1 ≠ (posOf B hoa hf (yIdx i)).1 := fun h =>
            xIdx_ne_yIdx _ _ ((posOf B hoa hf).injective (Fin.ext h))
          have hne2 : (posOf B hoa hf (xIdx (κ i))).1 ≠ (posOf B hoa hf (zIdx i)).1 := fun h =>
            xIdx_ne_zIdx _ _ ((posOf B hoa hf).injective (Fin.ext h))
          have hne3 : (posOf B hoa hf (yIdx i)).1 ≠ (posOf B hoa hf (zIdx i)).1 := fun h =>
            yIdx_ne_zIdx _ _ ((posOf B hoa hf).injective (Fin.ext h))
          have hcard3 : ({ (posOf B hoa hf (xIdx (κ i))).1, (posOf B hoa hf (yIdx i)).1,
              (posOf B hoa hf (zIdx i)).1 } : Finset ℕ).card = 3 := by
            rw [Finset.card_insert_of_notMem (by simp [hne1, hne2]),
              Finset.card_insert_of_notMem (by simp [hne3]), Finset.card_singleton]
          rw [hcard3]; exact (Finset.card_insert_le _ _).trans
            (Nat.add_le_add_right ((Finset.card_insert_le _ _).trans (by simp)) 1)
      intro s
      constructor
      · intro hs
        rcases Nat.lt_succ_iff_lt_or_eq.mp hs with hlt | rfl
        · have h := (hprev s).1 hlt; exact ⟨by omega, by omega, by omega⟩
        · have hs_eq : s = rFin := Fin.ext rfl
          rw [hs_eq]; exact ⟨hx_lt, hyz_lt.1, hyz_lt.2⟩
      · intro hs
        have hge := (hprev s).2 (by omega)
        have hs_ne : s ≠ rFin := fun h => by subst h; dsimp [rFin] at hs; omega
        have hnot_in : ∀ v : Fin (3 * n), v ≠ xIdx (κ i) → v ≠ yIdx i → v ≠ zIdx i →
            3 * r ≤ (posOf B hoa hf v).1 → 3 * (r + 1) ≤ (posOf B hoa hf v).1 := by
          intro v h1 h2 h3 hv_ge
          by_contra hlt; push Not at hlt
          have hmem_s : (posOf B hoa hf v).1 ∈ ({3 * r, 3 * r + 1, 3 * r + 2} : Finset ℕ) := by
            simp only [Finset.mem_insert, Finset.mem_singleton]; omega
          rw [← hcard_eq] at hmem_s
          simp only [Finset.mem_insert, Finset.mem_singleton] at hmem_s
          rcases hmem_s with h | h | h
          · exact h1 ((posOf B hoa hf).injective (Fin.ext h))
          · exact h2 ((posOf B hoa hf).injective (Fin.ext h))
          · exact h3 ((posOf B hoa hf).injective (Fin.ext h))
        refine ⟨hnot_in _ ?_ (xIdx_ne_yIdx _ _) (xIdx_ne_zIdx _ _) hge.1,
          hnot_in _ (xIdx_ne_yIdx _ _).symm ?_ (yIdx_ne_zIdx _ _) hge.2.1,
          hnot_in _ (xIdx_ne_zIdx _ _).symm (yIdx_ne_zIdx _ _).symm ?_ hge.2.2⟩
        · intro h; exact hs_ne (τ.injective (κ.injective (xIdx_injective h)))
        · intro h; exact hs_ne (τ.injective (yIdx_injective h))
        · intro h; exact hs_ne (τ.injective (zIdx_injective h))
  refine ⟨{
    kappa := κ
    blockOrder := τ
    triplet_eq := fun r => by
      have hlo := (hprefix r.1 (Nat.le_of_lt r.isLt) r).2 le_rfl
      have hhi := (hprefix (r.1 + 1) (Nat.succ_le_of_lt r.isLt) r).1 (Nat.lt_succ_self _)
      refine Finset.eq_of_subset_of_card_le ?_ ?_
      · intro v hv
        simp only [Finset.mem_insert, Finset.mem_singleton] at hv ⊢
        have hv_range : 3 * r.1 ≤ (posOf B hoa hf v).1 ∧ (posOf B hoa hf v).1 < 3 * r.1 + 3 := by
          rcases hv with rfl | rfl | rfl
          · rw [show posOf B hoa hf (topLabel B hoa hf ⟨3 * r.1, by omega⟩) = ⟨3 * r.1, by omega⟩
              from Equiv.symm_apply_apply _ _]; dsimp; omega
          · rw [show posOf B hoa hf (topLabel B hoa hf ⟨3 * r.1 + 1, by omega⟩) =
              ⟨3 * r.1 + 1, by omega⟩ from Equiv.symm_apply_apply _ _]; dsimp; omega
          · rw [show posOf B hoa hf (topLabel B hoa hf ⟨3 * r.1 + 2, by omega⟩) =
              ⟨3 * r.1 + 2, by omega⟩ from Equiv.symm_apply_apply _ _]; dsimp; omega
        have hs_unique : ∀ s : Fin n,
            (3 * r.1 ≤ (posOf B hoa hf (xIdx (κ (τ s)))).1 ∧
              (posOf B hoa hf (xIdx (κ (τ s)))).1 < 3 * r.1 + 3 ∨
             3 * r.1 ≤ (posOf B hoa hf (yIdx (τ s))).1 ∧
              (posOf B hoa hf (yIdx (τ s))).1 < 3 * r.1 + 3 ∨
             3 * r.1 ≤ (posOf B hoa hf (zIdx (τ s))).1 ∧
              (posOf B hoa hf (zIdx (τ s))).1 < 3 * r.1 + 3) → s = r := by
          intro s hs
          rcases lt_trichotomy s.1 r.1 with hlt | hEq | hgt
          · have := (hprefix r.1 (Nat.le_of_lt r.isLt) s).1 hlt; omega
          · exact Fin.ext hEq
          · have := (hprefix (r.1 + 1) (Nat.succ_le_of_lt r.isLt) s).2 (Nat.succ_le_of_lt hgt)
            omega
        rcases eq_xIdx_or_yIdx_or_zIdx v with ⟨a, rfl⟩ | ⟨j, rfl⟩ | ⟨j, rfl⟩
        · left; congr 1
          have ha_eq : κ (τ (τ.symm (κ.symm a))) = a := by simp
          rw [← hs_unique (τ.symm (κ.symm a)) (.inl (by rw [ha_eq]; exact hv_range)), ha_eq]
        · right; left; congr 1
          have hj_eq : τ (τ.symm j) = j := Equiv.apply_symm_apply τ j
          rw [← hs_unique (τ.symm j) (.inr (.inl (by rw [hj_eq]; exact hv_range))), hj_eq]
        · right; right; congr 1
          have hj_eq : τ (τ.symm j) = j := Equiv.apply_symm_apply τ j
          rw [← hs_unique (τ.symm j) (.inr (.inr (by rw [hj_eq]; exact hv_range))), hj_eq]
      · have hne01 : topLabel B hoa hf ⟨3 * r.1, by omega⟩ ≠
            topLabel B hoa hf ⟨3 * r.1 + 1, by omega⟩ := fun h => by
          have := congrArg Fin.val ((topLabel B hoa hf).injective h); dsimp at this; omega
        have hne02 : topLabel B hoa hf ⟨3 * r.1, by omega⟩ ≠
            topLabel B hoa hf ⟨3 * r.1 + 2, by omega⟩ := fun h => by
          have := congrArg Fin.val ((topLabel B hoa hf).injective h); dsimp at this; omega
        have hne12 : topLabel B hoa hf ⟨3 * r.1 + 1, by omega⟩ ≠
            topLabel B hoa hf ⟨3 * r.1 + 2, by omega⟩ := fun h => by
          have := congrArg Fin.val ((topLabel B hoa hf).injective h); dsimp at this; omega
        have hcard_l : ({ topLabel B hoa hf ⟨3 * r.1, by omega⟩,
            topLabel B hoa hf ⟨3 * r.1 + 1, by omega⟩,
            topLabel B hoa hf ⟨3 * r.1 + 2, by omega⟩ } : Finset (Fin (3 * n))).card = 3 := by
          rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
          · simp [hne12]
          · simp [hne01, hne02]
        rw [hcard_l]
        calc ({xIdx (κ (τ r)), yIdx (τ r), zIdx (τ r)} : Finset (Fin (3 * n))).card
            ≤ ({yIdx (τ r), zIdx (τ r)} : Finset (Fin (3 * n))).card + 1 :=
              Finset.card_insert_le _ _
          _ ≤ 3 := by
              have := Finset.card_insert_le (yIdx (τ r)) ({zIdx (τ r)} : Finset (Fin (3 * n)))
              simp only [Finset.card_singleton] at this
              omega
    neighbors := hπ'_nb
    dagger := hπ'_dag
  }⟩
end Lemma12
end
end Papers.lipics_itcs_2025_54
