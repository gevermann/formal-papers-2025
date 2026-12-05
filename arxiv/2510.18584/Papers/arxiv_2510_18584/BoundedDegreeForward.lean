module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jona Dirks, Nicole Schirrmacher, Sebastian
   Siebertz, Alexandre Vigny, "Weighted Treedepth is NP-complete on Graphs of Bounded Degree",
   arXiv:2510.18584, https://arxiv.org/abs/2510.18584. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2510_18584.DegGadget

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases

/-!
# Section 3 Forward Direction (Lemma 1) and Lemma 3 on `G'`

This module proves the forward direction (**Lemma 1**, `main.tex:824-837`), **Lemma 3** specialized
to the Section 3 graph `degGadgetGraph G` (`main.tex:847-864`), and the concrete counterexample
under all standing hypotheses of Section 3 (`G = K_4`, `d = 2`, `k = 2`) refuting the unqualified
"Furthermore" clause of Lemma 3 (`main.tex:848`) when dangling vertices are adjacent.

## Main definitions

* `Papers.arxiv_2510_18584.degGadgetSwap12`: weight-preserving graph automorphism of
  `degGadgetGraph G` swapping `T_1 ↔ T_2`, `copy1 ↔ copy2`, and `mid 0 ↔ mid 1`.
* `Papers.arxiv_2510_18584.vcForestOrder`: explicit treedepth decomposition of `degGadgetGraph G`
  induced by a vertex cover `S` of `G`.

## Main results

* `Papers.arxiv_2510_18584.lemma_small_vc_small_td_le`,
  `Papers.arxiv_2510_18584.lemma_small_vc_small_td`: **Lemma 1** (`main.tex:824-837`).
* `Papers.arxiv_2510_18584.lemma_tree_dec_of_trees_indep`,
  `Papers.arxiv_2510_18584.lemma_tree_dec_of_trees_adj`: **Lemma 3** on `G'`
  (`main.tex:847-864`).
* `Papers.arxiv_2510_18584.lemma_tree_dec_of_trees_furthermore_counterexample`:
  concrete disproof of the unqualified "Furthermore" clause of Lemma 3 (`main.tex:848`).

## References

* J. Dirks, N. Schirrmacher, S. Siebertz, A. Vigny, *Weighted Treedepth is NP-complete on Graphs of
  Bounded Degree*, arXiv:2510.18584 (2026).
-/

public section

namespace Papers.arxiv_2510_18584

open SimpleGraph

/-! ### Symmetry automorphism `T_1 ↔ T_2` of `degGadgetGraph` -/

/-- Involution on `Fin 3` swapping `0` and `1` while fixing `2`. -/
@[expose] def swapFin3 : Fin 3 → Fin 3
  | ⟨0, _⟩ => ⟨1, by decide⟩
  | ⟨1, _⟩ => ⟨0, by decide⟩
  | ⟨2, _⟩ => ⟨2, by decide⟩

theorem swapFin3_invol (j : Fin 3) : swapFin3 (swapFin3 j) = j := by
  fin_cases j <;> rfl

/-- Weight-preserving graph automorphism of `degGadgetGraph G` swapping `copy1 ↔ copy2`,
`mid 0 ↔ mid 1`, and `tree 0 ↔ tree 1`. -/
@[expose] def degGadgetSwap12 {d : ℕ} (G : SimpleGraph (Fin (2 ^ d))) :
    degGadgetGraph G ≃g degGadgetGraph G where
  toFun
    | .copy1 v => .copy2 v
    | .copy2 v => .copy1 v
    | .mid j v => .mid (swapFin3 j) v
    | .tree j u => .tree (swapFin3 j) u
  invFun
    | .copy1 v => .copy2 v
    | .copy2 v => .copy1 v
    | .mid j v => .mid (swapFin3 j) v
    | .tree j u => .tree (swapFin3 j) u
  left_inv x := by
    cases x with
    | copy1 _ | copy2 _ => rfl
    | mid j _ => simp [swapFin3_invol]
    | tree j _ => simp [swapFin3_invol]
  right_inv x := by
    cases x with
    | copy1 _ | copy2 _ => rfl
    | mid j _ => simp [swapFin3_invol]
    | tree j _ => simp [swapFin3_invol]
  map_rel_iff' {x y} := by
    cases x <;> cases y
    all_goals try rfl
    · rename_i u j w
      fin_cases j <;> simp [degGadgetGraph_adj_copy1_tree, degGadgetGraph_adj_copy2_tree, swapFin3]
    · rename_i u j w
      fin_cases j <;> simp [degGadgetGraph_adj_copy1_tree, degGadgetGraph_adj_copy2_tree, swapFin3]
    · rename_i j u j' w
      fin_cases j <;> fin_cases j' <;> simp [degGadgetGraph_adj_mid_tree, swapFin3]
    · rename_i j w u
      fin_cases j <;> simp [degGadgetGraph_adj_tree_copy1, degGadgetGraph_adj_tree_copy2, swapFin3]
    · rename_i j w u
      fin_cases j <;> simp [degGadgetGraph_adj_tree_copy1, degGadgetGraph_adj_tree_copy2, swapFin3]
    · rename_i j w j' u
      fin_cases j <;> fin_cases j' <;> simp [degGadgetGraph_adj_tree_mid, swapFin3]
    · rename_i j w₁ j' w₂
      fin_cases j <;> fin_cases j' <;> simp [degGadgetGraph_adj_tree_tree, swapFin3]

theorem degGadgetWeight_swap12 {d k : ℕ} (G : SimpleGraph (Fin (2 ^ d)))
    (x : DegGadgetVertex d) :
    degGadgetWeight d k (degGadgetSwap12 G x) = degGadgetWeight d k x := by
  cases x <;> rfl

/-! ### Lemma 1 (`main.tex:824-837`): Vertex cover of size `k` implies `wtd(G', w) ≤ k'` -/

private def inTop {d : ℕ} (S : Finset (Fin (2 ^ d))) : DegGadgetVertex d → Prop
  | .copy1 v => v ∈ S
  | .copy2 v => v ∈ S
  | .mid _ v => v ∉ S
  | .tree _ _ => False

private instance instDecidableInTop {d : ℕ} (S : Finset (Fin (2 ^ d))) :
    DecidablePred (inTop S) := fun x => by
  cases x with
  | copy1 v => exact inferInstanceAs (Decidable (v ∈ S))
  | copy2 v => exact inferInstanceAs (Decidable (v ∈ S))
  | mid _ v => exact inferInstanceAs (Decidable (v ∉ S))
  | tree _ _ => exact inferInstanceAs (Decidable False)

private def rankTop {d : ℕ} : DegGadgetVertex d → ℕ
  | .copy1 v => 5 * v.1
  | .copy2 v => 5 * v.1 + 1
  | .mid j v => 5 * v.1 + 2 + j.1
  | .tree _ _ => 0

private theorem rankTop_inj_on_top {d : ℕ} {S : Finset (Fin (2 ^ d))}
    {x y : DegGadgetVertex d} (hx : inTop S x) (hy : inTop S y)
    (heq : rankTop x = rankTop y) : x = y := by
  cases x with
  | tree _ _ => exact False.elim hx
  | copy1 u =>
    cases y with
    | tree _ _ => exact False.elim hy
    | copy1 v =>
      dsimp only [rankTop] at heq; exact congrArg DegGadgetVertex.copy1 (Fin.ext (by omega))
    | copy2 v => dsimp only [rankTop] at heq; omega
    | mid j v => dsimp only [rankTop] at heq; have := j.2; omega
  | copy2 u =>
    cases y with
    | tree _ _ => exact False.elim hy
    | copy1 v => dsimp only [rankTop] at heq; omega
    | copy2 v =>
      dsimp only [rankTop] at heq; exact congrArg DegGadgetVertex.copy2 (Fin.ext (by omega))
    | mid j v => dsimp only [rankTop] at heq; have := j.2; omega
  | mid j₁ u =>
    cases y with
    | tree _ _ => exact False.elim hy
    | copy1 v => dsimp only [rankTop] at heq; have := j₁.2; omega
    | copy2 v => dsimp only [rankTop] at heq; have := j₁.2; omega
    | mid j₂ v =>
      dsimp only [rankTop] at heq; have := j₁.2; have := j₂.2
      have hv : u = v := Fin.ext (by omega)
      have hj : j₁ = j₂ := Fin.ext (by omega)
      subst hv; subst hj; rfl

private def botLe {d : ℕ} : DegGadgetVertex d → DegGadgetVertex d → Prop
  | .tree j₁ u₁, .tree j₂ u₂ => j₁ = j₂ ∧ binTreeOrderLe u₁ u₂
  | .tree j₁ u₁, .copy1 v => j₁ = 0 ∧ binTreeOrderLe u₁ (binLeaf v)
  | .tree j₁ u₁, .copy2 v => j₁ = 1 ∧ binTreeOrderLe u₁ (binLeaf v)
  | .tree j₁ u₁, .mid j₂ v => j₁ = j₂ ∧ binTreeOrderLe u₁ (binLeaf v)
  | .copy1 v₁, .copy1 v₂ => v₁ = v₂
  | .copy2 v₁, .copy2 v₂ => v₁ = v₂
  | .mid j₁ v₁, .mid j₂ v₂ => j₁ = j₂ ∧ v₁ = v₂
  | _, _ => False

private theorem botLe_refl {d : ℕ} (x : DegGadgetVertex d) : botLe x x := by
  cases x with
  | copy1 _ | copy2 _ => rfl
  | mid _ _ => exact ⟨rfl, rfl⟩
  | tree _ u => exact ⟨rfl, (binTreeForestOrder d).le_refl u⟩

private theorem botLe_trans {d : ℕ} {x y z : DegGadgetVertex d}
    (hxy : botLe x y) (hyz : botLe y z) : botLe x z := by
  cases x with
  | copy1 u =>
    cases y with
    | copy1 v =>
      subst hxy
      cases z with
      | copy1 w => exact hyz
      | copy2 _ | mid _ _ | tree _ _ => exact False.elim hyz
    | copy2 _ | mid _ _ | tree _ _ => exact False.elim hxy
  | copy2 u =>
    cases y with
    | copy2 v =>
      subst hxy
      cases z with
      | copy2 w => exact hyz
      | copy1 _ | mid _ _ | tree _ _ => exact False.elim hyz
    | copy1 _ | mid _ _ | tree _ _ => exact False.elim hxy
  | mid j₁ u =>
    cases y with
    | mid j₂ v =>
      rcases hxy with ⟨rfl, rfl⟩
      cases z with
      | mid j₃ w => exact hyz
      | copy1 _ | copy2 _ | tree _ _ => exact False.elim hyz
    | copy1 _ | copy2 _ | tree _ _ => exact False.elim hxy
  | tree j₁ u₁ =>
    cases y with
    | tree j₂ u₂ =>
      rcases hxy with ⟨rfl, hle1⟩
      cases z with
      | tree j₃ u₃ =>
        rcases hyz with ⟨rfl, hle2⟩
        exact ⟨rfl, (binTreeForestOrder d).le_trans u₁ u₂ u₃ hle1 hle2⟩
      | copy1 v =>
        rcases hyz with ⟨rfl, hle2⟩
        exact ⟨rfl, (binTreeForestOrder d).le_trans u₁ u₂ (binLeaf v) hle1 hle2⟩
      | copy2 v =>
        rcases hyz with ⟨rfl, hle2⟩
        exact ⟨rfl, (binTreeForestOrder d).le_trans u₁ u₂ (binLeaf v) hle1 hle2⟩
      | mid j₃ v =>
        rcases hyz with ⟨rfl, hle2⟩
        exact ⟨rfl, (binTreeForestOrder d).le_trans u₁ u₂ (binLeaf v) hle1 hle2⟩
    | copy1 v =>
      rcases hxy with ⟨rfl, hle1⟩
      cases z with
      | copy1 w => subst hyz; exact ⟨rfl, hle1⟩
      | copy2 _ | mid _ _ | tree _ _ => exact False.elim hyz
    | copy2 v =>
      rcases hxy with ⟨rfl, hle1⟩
      cases z with
      | copy2 w => subst hyz; exact ⟨rfl, hle1⟩
      | copy1 _ | mid _ _ | tree _ _ => exact False.elim hyz
    | mid j₂ v =>
      rcases hxy with ⟨rfl, hle1⟩
      cases z with
      | mid j₃ w => rcases hyz with ⟨rfl, rfl⟩; exact ⟨rfl, hle1⟩
      | copy1 _ | copy2 _ | tree _ _ => exact False.elim hyz

private theorem botLe_antisymm {d : ℕ} {x y : DegGadgetVertex d}
    (hxy : botLe x y) (hyx : botLe y x) : x = y := by
  cases x with
  | copy1 u =>
    cases y with
    | copy1 v => exact congrArg DegGadgetVertex.copy1 hxy
    | copy2 _ | mid _ _ | tree _ _ => exact False.elim hxy
  | copy2 u =>
    cases y with
    | copy2 v => exact congrArg DegGadgetVertex.copy2 hxy
    | copy1 _ | mid _ _ | tree _ _ => exact False.elim hxy
  | mid j₁ u =>
    cases y with
    | mid j₂ v => rcases hxy with ⟨rfl, rfl⟩; rfl
    | copy1 _ | copy2 _ | tree _ _ => exact False.elim hxy
  | tree j₁ u₁ =>
    cases y with
    | tree j₂ u₂ =>
      rcases hxy with ⟨rfl, h1⟩; rcases hyx with ⟨_, h2⟩
      exact congrArg (DegGadgetVertex.tree j₁) ((binTreeForestOrder d).le_antisymm u₁ u₂ h1 h2)
    | copy1 _ | copy2 _ | mid _ _ => exact False.elim hyx

private theorem botLe_total_of_le {d : ℕ} {x y z : DegGadgetVertex d}
    (hxz : botLe x z) (hyz : botLe y z) : botLe x y ∨ botLe y x := by
  cases z with
  | tree j u =>
    cases x with
    | tree j₁ u₁ =>
      cases y with
      | tree j₂ u₂ =>
        rcases hxz with ⟨rfl, h1⟩; rcases hyz with ⟨rfl, h2⟩
        rcases (binTreeForestOrder d).le_total_of_le h1 h2 with h | h
        · exact Or.inl ⟨rfl, h⟩
        · exact Or.inr ⟨rfl, h⟩
      | copy1 _ | copy2 _ | mid _ _ => exact False.elim hyz
    | copy1 _ | copy2 _ | mid _ _ => exact False.elim hxz
  | copy1 v =>
    cases x with
    | copy1 v₁ => subst hxz; exact Or.inr hyz
    | tree j₁ u₁ =>
      cases y with
      | copy1 v₂ => subst hyz; exact Or.inl hxz
      | tree j₂ u₂ =>
        rcases hxz with ⟨rfl, h1⟩; rcases hyz with ⟨rfl, h2⟩
        rcases (binTreeForestOrder d).le_total_of_le h1 h2 with h | h
        · exact Or.inl ⟨rfl, h⟩
        · exact Or.inr ⟨rfl, h⟩
      | copy2 _ | mid _ _ => exact False.elim hyz
    | copy2 _ | mid _ _ => exact False.elim hxz
  | copy2 v =>
    cases x with
    | copy2 v₁ => subst hxz; exact Or.inr hyz
    | tree j₁ u₁ =>
      cases y with
      | copy2 v₂ => subst hyz; exact Or.inl hxz
      | tree j₂ u₂ =>
        rcases hxz with ⟨rfl, h1⟩; rcases hyz with ⟨rfl, h2⟩
        rcases (binTreeForestOrder d).le_total_of_le h1 h2 with h | h
        · exact Or.inl ⟨rfl, h⟩
        · exact Or.inr ⟨rfl, h⟩
      | copy1 _ | mid _ _ => exact False.elim hyz
    | copy1 _ | mid _ _ => exact False.elim hxz
  | mid j v =>
    cases x with
    | mid j₁ v₁ => rcases hxz with ⟨rfl, rfl⟩; exact Or.inr hyz
    | tree j₁ u₁ =>
      cases y with
      | mid j₂ v₂ => rcases hyz with ⟨rfl, rfl⟩; exact Or.inl hxz
      | tree j₂ u₂ =>
        rcases hxz with ⟨rfl, h1⟩; rcases hyz with ⟨rfl, h2⟩
        rcases (binTreeForestOrder d).le_total_of_le h1 h2 with h | h
        · exact Or.inl ⟨rfl, h⟩
        · exact Or.inr ⟨rfl, h⟩
      | copy1 _ | copy2 _ => exact False.elim hyz
    | copy1 _ | copy2 _ => exact False.elim hxz

/-- Explicit treedepth decomposition of `degGadgetGraph G` built from a vertex cover `S` of `G`
(`main.tex:828-837`). -/
def vcForestOrder {d : ℕ} (S : Finset (Fin (2 ^ d))) : ForestOrder (DegGadgetVertex d) where
  le x y :=
    if inTop S x then
      if inTop S y then rankTop x ≤ rankTop y else True
    else
      if inTop S y then False else botLe x y
  lt x y :=
    (if inTop S x then
      if inTop S y then rankTop x ≤ rankTop y else True
    else
      if inTop S y then False else botLe x y) ∧
    ¬(if inTop S y then
      if inTop S x then rankTop y ≤ rankTop x else True
    else
      if inTop S x then False else botLe y x)
  le_refl x := by
    by_cases hx : inTop S x
    · simp [hx]
    · simp [hx, botLe_refl]
  le_trans x y z hxy hyz := by
    by_cases hx : inTop S x <;> by_cases hy : inTop S y <;> by_cases hz : inTop S z <;>
      simp only [hx, hy, hz, ↓reduceIte] at hxy hyz ⊢
    · exact le_trans hxy hyz
    · exact botLe_trans hxy hyz
  lt_iff_le_not_ge _ _ := Iff.rfl
  le_antisymm x y hxy hyx := by
    by_cases hx : inTop S x <;> by_cases hy : inTop S y <;>
      simp only [hx, hy, ↓reduceIte] at hxy hyx
    · exact rankTop_inj_on_top hx hy (le_antisymm hxy hyx)
    · exact botLe_antisymm hxy hyx
  le_total_of_le x y z hxz hyz := by
    by_cases hx : inTop S x <;> by_cases hy : inTop S y <;> by_cases hz : inTop S z <;>
      simp only [hx, hy, hz, ↓reduceIte] at hxz hyz ⊢
    · exact le_total (rankTop x) (rankTop y)
    · exact le_total (rankTop x) (rankTop y)
    · exact Or.inl trivial
    · exact Or.inr trivial
    · exact botLe_total_of_le hxz hyz

private theorem vcForestOrder_le {d : ℕ} (S : Finset (Fin (2 ^ d))) (x y : DegGadgetVertex d) :
    (vcForestOrder S).le x y ↔
      if inTop S x then
        if inTop S y then rankTop x ≤ rankTop y else True
      else
        if inTop S y then False else botLe x y :=
  Iff.rfl

private theorem vcForestOrder_isDecomp {d : ℕ} {G : SimpleGraph (Fin (2 ^ d))}
    {S : Finset (Fin (2 ^ d))} (hS : ∀ u v, G.Adj u v → u ∈ S ∨ v ∈ S) :
    IsTreedepthDecomposition (degGadgetGraph G) (vcForestOrder S) := by
  rw [isTreedepthDecomposition_iff]
  intro x y hadj
  by_cases hx : inTop S x
  · by_cases hy : inTop S y
    · rcases le_total (rankTop x) (rankTop y) with h | h
      · exact Or.inl ((vcForestOrder_le S x y).mpr (by simp [hx, hy, h]))
      · exact Or.inr ((vcForestOrder_le S y x).mpr (by simp [hx, hy, h]))
    · exact Or.inl ((vcForestOrder_le S x y).mpr (by simp [hx, hy]))
  · by_cases hy : inTop S y
    · exact Or.inr ((vcForestOrder_le S y x).mpr (by simp [hx, hy]))
    · have hbot : botLe x y ∨ botLe y x := by
        cases x with
        | copy1 u =>
          cases y with
          | copy1 v =>
            rcases hS u v hadj with hu | hv
            · exact False.elim (hx hu)
            · exact False.elim (hy hv)
          | copy2 v =>
            rcases hS u v hadj with hu | hv
            · exact False.elim (hx hu)
            · exact False.elim (hy hv)
          | mid _ v =>
            rw [degGadgetGraph_adj_copy1_mid] at hadj; subst hadj
            exact False.elim (hy hx)
          | tree j w =>
            rcases hadj with ⟨rfl, rfl⟩
            exact Or.inr ⟨rfl, (binTreeForestOrder d).le_refl _⟩
        | copy2 u =>
          cases y with
          | copy1 v =>
            rcases hS u v hadj with hu | hv
            · exact False.elim (hx hu)
            · exact False.elim (hy hv)
          | copy2 v =>
            rcases hS u v hadj with hu | hv
            · exact False.elim (hx hu)
            · exact False.elim (hy hv)
          | mid _ v =>
            rw [degGadgetGraph_adj_copy2_mid] at hadj; subst hadj
            exact False.elim (hy hx)
          | tree j w =>
            rcases hadj with ⟨rfl, rfl⟩
            exact Or.inr ⟨rfl, (binTreeForestOrder d).le_refl _⟩
        | mid j u =>
          cases y with
          | copy1 v =>
            rw [degGadgetGraph_adj_mid_copy1] at hadj; subst hadj
            exact False.elim (hx hy)
          | copy2 v =>
            rw [degGadgetGraph_adj_mid_copy2] at hadj; subst hadj
            exact False.elim (hx hy)
          | mid _ _ => exact False.elim hadj
          | tree j' w =>
            rcases hadj with ⟨rfl, rfl⟩
            exact Or.inr ⟨rfl, (binTreeForestOrder d).le_refl _⟩
        | tree j w =>
          cases y with
          | copy1 v =>
            rcases hadj with ⟨rfl, rfl⟩
            exact Or.inl ⟨rfl, (binTreeForestOrder d).le_refl _⟩
          | copy2 v =>
            rcases hadj with ⟨rfl, rfl⟩
            exact Or.inl ⟨rfl, (binTreeForestOrder d).le_refl _⟩
          | mid j' v =>
            rcases hadj with ⟨rfl, rfl⟩
            exact Or.inl ⟨rfl, (binTreeForestOrder d).le_refl _⟩
          | tree j' w' =>
            rcases hadj with ⟨rfl, ht⟩
            rcases (isTreedepthDecomposition_iff.mp
              (isTreedepthDecomposition_binTreeForestOrder d)) ht with h | h
            · exact Or.inl ⟨rfl, h⟩
            · exact Or.inr ⟨rfl, h⟩
      rcases hbot with h | h
      · exact Or.inl ((vcForestOrder_le S x y).mpr (by simp [hx, hy, h]))
      · exact Or.inr ((vcForestOrder_le S y x).mpr (by simp [hx, hy, h]))

private theorem sum_inTop_eq {d k : ℕ} (S : Finset (Fin (2 ^ d))) :
    ∑ x ∈ Finset.univ.filter (inTop S), degGadgetWeight d k x = 3 * 2 ^ d + S.card := by
  classical
  have hdisj1 : Disjoint (S.image DegGadgetVertex.copy1) (S.image DegGadgetVertex.copy2) := by
    rw [Finset.disjoint_left]; intro x hx1 hx2
    rcases Finset.mem_image.mp hx1 with ⟨_, _, rfl⟩
    rcases Finset.mem_image.mp hx2 with ⟨_, _, h⟩; cases h
  have hmid_img : ∀ j : Fin 3,
      ((Finset.univ \ S).image (DegGadgetVertex.mid j)).card = 2 ^ d - S.card := by
    intro j
    rw [Finset.card_image_of_injective _ (fun _ _ h => by cases h; rfl),
      Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin]
  have hset : Finset.univ.filter (inTop S) =
      (S.image DegGadgetVertex.copy1 ∪ S.image DegGadgetVertex.copy2) ∪
      (((Finset.univ \ S).image (DegGadgetVertex.mid 0) ∪
        (Finset.univ \ S).image (DegGadgetVertex.mid 1)) ∪
        (Finset.univ \ S).image (DegGadgetVertex.mid 2)) := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union, Finset.mem_image,
      Finset.mem_sdiff]
    cases x with
    | copy1 v =>
      simp only [inTop, DegGadgetVertex.copy1.injEq, reduceCtorEq, and_false, exists_false,
        or_false, exists_eq_right]
    | copy2 v =>
      simp only [inTop, DegGadgetVertex.copy2.injEq, reduceCtorEq, and_false, exists_false,
        or_false, false_or, exists_eq_right]
    | mid j v =>
      fin_cases j <;>
        simp [inTop]
    | tree _ _ => simp [inTop]
  rw [hset]
  have hdisj_cm : Disjoint (S.image DegGadgetVertex.copy1 ∪ S.image DegGadgetVertex.copy2)
      (((Finset.univ \ S).image (DegGadgetVertex.mid 0) ∪
        (Finset.univ \ S).image (DegGadgetVertex.mid 1)) ∪
        (Finset.univ \ S).image (DegGadgetVertex.mid 2)) := by
    rw [Finset.disjoint_left]; intro x hx1 hx2
    simp only [Finset.mem_union, Finset.mem_image] at hx1 hx2
    rcases hx1 with ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ <;>
      rcases hx2 with (⟨_, _, h⟩ | ⟨_, _, h⟩) | ⟨_, _, h⟩ <;> cases h
  have hdisj_m01 : Disjoint ((Finset.univ \ S).image (DegGadgetVertex.mid 0))
      ((Finset.univ \ S).image (DegGadgetVertex.mid 1)) := by
    rw [Finset.disjoint_left]; intro x hx1 hx2
    rcases Finset.mem_image.mp hx1 with ⟨_, _, rfl⟩
    rcases Finset.mem_image.mp hx2 with ⟨_, _, h⟩; cases h
  have hdisj_m012 : Disjoint ((Finset.univ \ S).image (DegGadgetVertex.mid 0) ∪
      (Finset.univ \ S).image (DegGadgetVertex.mid 1))
      ((Finset.univ \ S).image (DegGadgetVertex.mid 2)) := by
    rw [Finset.disjoint_left]; intro x hx1 hx2
    rcases Finset.mem_image.mp hx2 with ⟨_, _, rfl⟩
    rcases Finset.mem_union.mp hx1 with h | h <;>
      rcases Finset.mem_image.mp h with ⟨_, _, he⟩ <;> cases he
  rw [Finset.sum_union hdisj_cm, Finset.sum_union hdisj1, Finset.sum_union hdisj_m012,
    Finset.sum_union hdisj_m01]
  have hs1 : ∑ x ∈ S.image DegGadgetVertex.copy1, degGadgetWeight d k x = 2 * S.card := by
    rw [Finset.sum_image (fun _ _ _ _ h => by cases h; rfl)]
    simp [degGadgetWeight_copy1, Nat.mul_comm]
  have hs2 : ∑ x ∈ S.image DegGadgetVertex.copy2, degGadgetWeight d k x = 2 * S.card := by
    rw [Finset.sum_image (fun _ _ _ _ h => by cases h; rfl)]
    simp [degGadgetWeight_copy2, Nat.mul_comm]
  have hsm : ∀ j : Fin 3,
      ∑ x ∈ (Finset.univ \ S).image (DegGadgetVertex.mid j), degGadgetWeight d k x =
        2 ^ d - S.card := by
    intro j
    rw [Finset.sum_image (fun _ _ _ _ h => by cases h; rfl)]
    simp only [degGadgetWeight_mid, Finset.sum_const, smul_eq_mul, mul_one,
      Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin]
  rw [hs1, hs2, hsm 0, hsm 1, hsm 2]
  have hSc : S.card ≤ 2 ^ d := by
    simpa [Fintype.card_fin] using Finset.card_le_univ S
  omega

private theorem pathWeight_vcForestOrder_le {d k : ℕ} (S : Finset (Fin (2 ^ d)))
    (y : DegGadgetVertex d) :
    pathWeight (vcForestOrder S) (degGadgetWeight d k) y ≤
      3 * 2 ^ d + S.card + degAlpha d k + 2 := by
  classical
  set Top := Finset.univ.filter (inTop S)
  have hTopSum : ∑ x ∈ Top, degGadgetWeight d k x = 3 * 2 ^ d + S.card := sum_inTop_eq S
  by_cases hy : inTop S y
  · have hsub : (vcForestOrder S).closedAncestors y ⊆ Top := by
      intro x hx
      rw [ForestOrder.mem_closedAncestors, vcForestOrder_le] at hx
      by_cases hxT : inTop S x
      · exact Finset.mem_filter.mpr ⟨Finset.mem_univ x, hxT⟩
      · simp [hxT, hy] at hx
    calc pathWeight (vcForestOrder S) (degGadgetWeight d k) y
        ≤ ∑ x ∈ Top, degGadgetWeight d k x := by
          rw [pathWeight_eq_sum]; exact Finset.sum_le_sum_of_subset hsub
      _ = 3 * 2 ^ d + S.card := hTopSum
      _ ≤ 3 * 2 ^ d + S.card + degAlpha d k + 2 := by omega
  · have hTreeSum : ∀ (j : Fin 3) (u : BinNode d),
        ∑ x ∈ ((binTreeForestOrder d).closedAncestors u).image (DegGadgetVertex.tree j),
          degGadgetWeight d k x =
          pathWeight (binTreeForestOrder d) (binWeight (degBeta d k)) u := by
      intro j u
      rw [Finset.sum_image (fun _ _ _ _ h => by cases h; rfl), pathWeight_eq_sum]
      rfl
    have hTreeLe : ∀ u : BinNode d,
        pathWeight (binTreeForestOrder d) (binWeight (degBeta d k)) u ≤ degAlpha d k := by
      intro u
      rw [pathWeight_binTreeForestOrder]
      exact Finset.sum_le_sum_of_subset
        (f := fun i => degBeta d k + 3 * i) (Finset.range_mono (Nat.succ_le_succ (binDepth_le u)))
    have hDisjTree : ∀ (j : Fin 3) (u : BinNode d),
        Disjoint Top (((binTreeForestOrder d).closedAncestors u).image
          (DegGadgetVertex.tree j)) := by
      intro j u
      rw [Finset.disjoint_left]; intro x hx1 hx2
      rcases Finset.mem_image.mp hx2 with ⟨_, _, rfl⟩
      exact (Finset.mem_filter.mp hx1).2
    cases y with
    | tree j u =>
      have hanc : (vcForestOrder S).closedAncestors (.tree j u) =
          Top ∪ ((binTreeForestOrder d).closedAncestors u).image (DegGadgetVertex.tree j) := by
        ext x
        simp only [ForestOrder.mem_closedAncestors, vcForestOrder_le, Finset.mem_union,
          Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, Top]
        by_cases hx : inTop S x
        · simp [hx, hy]
        · simp only [hx, hy, ↓reduceIte, false_or]
          cases x with
          | copy1 _ | copy2 _ | mid _ _ => simp [botLe]
          | tree j' u' =>
            simp only [botLe, DegGadgetVertex.tree.injEq, binTreeForestOrder_le]
            constructor
            · rintro ⟨rfl, hle⟩; exact ⟨u', hle, rfl, rfl⟩
            · rintro ⟨u'', hle, rfl, rfl⟩; exact ⟨rfl, hle⟩
      rw [pathWeight_eq_sum, hanc, Finset.sum_union (hDisjTree j u), hTopSum, hTreeSum]
      have := hTreeLe u; omega
    | copy1 v =>
      have hanc : (vcForestOrder S).closedAncestors (.copy1 v) =
          insert (.copy1 v)
            (Top ∪ ((binTreeForestOrder d).closedAncestors (binLeaf v)).image
              (DegGadgetVertex.tree 0)) := by
        ext x
        simp only [ForestOrder.mem_closedAncestors, vcForestOrder_le, Finset.mem_insert,
          Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, Top]
        by_cases hx : inTop S x
        · simp [hx, hy]
        · simp only [hx, hy, ↓reduceIte, false_or]
          cases x with
          | copy1 v' => simp [botLe]
          | copy2 _ | mid _ _ => simp [botLe]
          | tree j' u' =>
            simp only [botLe, reduceCtorEq, false_or, DegGadgetVertex.tree.injEq,
              binTreeForestOrder_le]
            constructor
            · rintro ⟨rfl, hle⟩; exact ⟨u', hle, rfl, rfl⟩
            · rintro ⟨u'', hle, rfl, rfl⟩; exact ⟨rfl, hle⟩
      have hnotmem : DegGadgetVertex.copy1 v ∉
          Top ∪ ((binTreeForestOrder d).closedAncestors (binLeaf v)).image
            (DegGadgetVertex.tree 0) := by
        simp [Top, hy]
      rw [pathWeight_eq_sum, hanc, Finset.sum_insert hnotmem, Finset.sum_union (hDisjTree 0 _),
        hTopSum, hTreeSum, pathWeight_binTreeForestOrder, binDepth_binLeaf]
      change 2 + (3 * 2 ^ d + S.card + degAlpha d k) ≤ _; omega
    | copy2 v =>
      have hanc : (vcForestOrder S).closedAncestors (.copy2 v) =
          insert (.copy2 v)
            (Top ∪ ((binTreeForestOrder d).closedAncestors (binLeaf v)).image
              (DegGadgetVertex.tree 1)) := by
        ext x
        simp only [ForestOrder.mem_closedAncestors, vcForestOrder_le, Finset.mem_insert,
          Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, Top]
        by_cases hx : inTop S x
        · simp [hx, hy]
        · simp only [hx, hy, ↓reduceIte, false_or]
          cases x with
          | copy2 v' => simp [botLe]
          | copy1 _ | mid _ _ => simp [botLe]
          | tree j' u' =>
            simp only [botLe, reduceCtorEq, false_or, DegGadgetVertex.tree.injEq,
              binTreeForestOrder_le]
            constructor
            · rintro ⟨rfl, hle⟩; exact ⟨u', hle, rfl, rfl⟩
            · rintro ⟨u'', hle, rfl, rfl⟩; exact ⟨rfl, hle⟩
      have hnotmem : DegGadgetVertex.copy2 v ∉
          Top ∪ ((binTreeForestOrder d).closedAncestors (binLeaf v)).image
            (DegGadgetVertex.tree 1) := by
        simp [Top, hy]
      rw [pathWeight_eq_sum, hanc, Finset.sum_insert hnotmem, Finset.sum_union (hDisjTree 1 _),
        hTopSum, hTreeSum, pathWeight_binTreeForestOrder, binDepth_binLeaf]
      change 2 + (3 * 2 ^ d + S.card + degAlpha d k) ≤ _; omega
    | mid j v =>
      have hanc : (vcForestOrder S).closedAncestors (.mid j v) =
          insert (.mid j v)
            (Top ∪ ((binTreeForestOrder d).closedAncestors (binLeaf v)).image
              (DegGadgetVertex.tree j)) := by
        ext x
        simp only [ForestOrder.mem_closedAncestors, vcForestOrder_le, Finset.mem_insert,
          Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, Top]
        by_cases hx : inTop S x
        · simp [hx, hy]
        · simp only [hx, hy, ↓reduceIte, false_or]
          cases x with
          | mid j' v' => simp [botLe]
          | copy1 _ | copy2 _ => simp [botLe]
          | tree j' u' =>
            simp only [botLe, reduceCtorEq, false_or, DegGadgetVertex.tree.injEq,
              binTreeForestOrder_le]
            constructor
            · rintro ⟨rfl, hle⟩; exact ⟨u', hle, rfl, rfl⟩
            · rintro ⟨u'', hle, rfl, rfl⟩; exact ⟨rfl, hle⟩
      have hnotmem : DegGadgetVertex.mid j v ∉
          Top ∪ ((binTreeForestOrder d).closedAncestors (binLeaf v)).image
            (DegGadgetVertex.tree j) := by
        simp [Top, hy]
      rw [pathWeight_eq_sum, hanc, Finset.sum_insert hnotmem, Finset.sum_union (hDisjTree j _),
        hTopSum, hTreeSum, pathWeight_binTreeForestOrder, binDepth_binLeaf]
      change 1 + (3 * 2 ^ d + S.card + degAlpha d k) ≤ _; omega

/-- **Lemma 1 (inequality form, `main.tex:824-837`)**: If `G` admits a vertex cover of size `≤ k`,
then `wtd(degGadgetGraph G, degGadgetWeight d k) ≤ degTarget d k`. -/
theorem lemma_small_vc_small_td_le {d k : ℕ} {G : SimpleGraph (Fin (2 ^ d))}
    (S : Finset (Fin (2 ^ d))) (hS_cov : ∀ u v, G.Adj u v → u ∈ S ∨ v ∈ S)
    (hS_card : S.card ≤ k) :
    weightedTreedepth (degGadgetGraph G) (degGadgetWeight d k) ≤ degTarget d k := by
  refine (weightedTreedepth_le_of_decomp (vcForestOrder_isDecomp hS_cov)).trans ?_
  rw [weightedDepth_le_iff]
  intro y
  exact (pathWeight_vcForestOrder_le S y).trans (by rw [degTarget_eq]; omega)

/-- **Lemma 1 (`main.tex:824-837`)**: If `G` admits a vertex cover of size `k` (with `k < 2 ^ d`),
then `degGadgetGraph G` admits a treedepth decomposition of exact weighted depth
`degTarget d k = 3 * 2^d + k + α + 2`. -/
theorem lemma_small_vc_small_td {d k : ℕ} {G : SimpleGraph (Fin (2 ^ d))}
    (hk : k < 2 ^ d)
    (hvc : ∃ S : Finset (Fin (2 ^ d)), (∀ u v, G.Adj u v → u ∈ S ∨ v ∈ S) ∧ S.card = k) :
    ∃ T : ForestOrder (DegGadgetVertex d),
      IsTreedepthDecomposition (degGadgetGraph G) T ∧
      weightedDepth T (degGadgetWeight d k) = degTarget d k := by
  classical
  obtain ⟨S, hS_cov, hS_card⟩ := hvc
  refine ⟨vcForestOrder S, vcForestOrder_isDecomp hS_cov, le_antisymm ?_ ?_⟩
  · rw [weightedDepth_le_iff]
    intro y
    exact (pathWeight_vcForestOrder_le S y).trans (by rw [degTarget_eq]; omega)
  · have hne : (Finset.univ \ S).Nonempty := by
      rw [← Finset.card_pos, Finset.card_sdiff, Finset.inter_univ, Finset.card_univ,
        Fintype.card_fin, hS_card]
      omega
    obtain ⟨v, hv⟩ := hne
    have hvS : v ∉ S := (Finset.mem_sdiff.mp hv).2
    have hhy : ¬ inTop S (.copy1 v) := hvS
    set Top := Finset.univ.filter (inTop S)
    have hanc : (vcForestOrder S).closedAncestors (.copy1 v) =
        insert (.copy1 v)
          (Top ∪ ((binTreeForestOrder d).closedAncestors (binLeaf v)).image
            (DegGadgetVertex.tree 0)) := by
      ext x
      simp only [ForestOrder.mem_closedAncestors, vcForestOrder_le, Finset.mem_insert,
        Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, Top]
      by_cases hx : inTop S x
      · simp [hx, hhy]
      · simp only [hx, hhy, ↓reduceIte, false_or]
        cases x with
        | copy1 v' => simp [botLe]
        | copy2 _ | mid _ _ => simp [botLe]
        | tree j' u' =>
          simp only [botLe, reduceCtorEq, false_or, DegGadgetVertex.tree.injEq,
            binTreeForestOrder_le]
          constructor
          · rintro ⟨rfl, hle⟩; exact ⟨u', hle, rfl, rfl⟩
          · rintro ⟨u'', hle, rfl, rfl⟩; exact ⟨rfl, hle⟩
    have hdisj : Disjoint Top
        (((binTreeForestOrder d).closedAncestors (binLeaf v)).image (DegGadgetVertex.tree 0)) := by
      rw [Finset.disjoint_left]; intro x hx1 hx2
      rcases Finset.mem_image.mp hx2 with ⟨_, _, rfl⟩
      exact (Finset.mem_filter.mp hx1).2
    have hpw : pathWeight (vcForestOrder S) (degGadgetWeight d k) (.copy1 v) = degTarget d k := by
      rw [pathWeight_eq_sum, hanc, Finset.sum_insert (by simp [Top, hhy]),
        Finset.sum_union hdisj, sum_inTop_eq,
        Finset.sum_image (fun _ _ _ _ h => by cases h; rfl)]
      have hts : ∑ u ∈ (binTreeForestOrder d).closedAncestors (binLeaf v),
          degGadgetWeight d k (.tree 0 u) = degAlpha d k := by
        change ∑ u ∈ (binTreeForestOrder d).closedAncestors (binLeaf v),
          binWeight (degBeta d k) u = alphaSum (degBeta d k) d
        rw [← pathWeight_eq_sum, pathWeight_binTreeForestOrder, binDepth_binLeaf]; rfl
      rw [hts, hS_card, degGadgetWeight_copy1, degTarget_eq]; omega
    exact hpw ▸ pathWeight_le_weightedDepth (vcForestOrder S) (degGadgetWeight d k) (.copy1 v)

/-! ### Lemma 3 specialized to `degGadgetGraph G` (`lem:tree-dec-of-trees`, `main.tex:847-864`) -/

/-- The vertex set of the `j`-th binary tree `T_{j+1}` inside `DegGadgetVertex d`. -/
@[expose] def treeSet {d : ℕ} (j : Fin 3) : Set (DegGadgetVertex d) :=
  {x | ∃ u : BinNode d, x = .tree j u}

/-- Graph isomorphism between `binTreeGraph d` and the induced subgraph on `treeSet j`. -/
@[expose] def treeIso {d : ℕ} (G : SimpleGraph (Fin (2 ^ d))) (j : Fin 3) :
    binTreeGraph d ≃g (degGadgetGraph G).induce (treeSet j) where
  toFun u := ⟨.tree j u, u, rfl⟩
  invFun x := match x.1, x.2 with | .tree _ u, _ => u
  left_inv _ := rfl
  right_inv x := by rcases x with ⟨x, u, rfl⟩; rfl
  map_rel_iff' := by intro u v; change (j = j ∧ (binTreeGraph d).Adj u v) ↔ _; simp

theorem treeSet_connected {d : ℕ} (G : SimpleGraph (Fin (2 ^ d))) (j : Fin 3) :
    ((degGadgetGraph G).induce (treeSet j)).Connected := by
  have hconn := binTreeGraph_connected d
  have : Nonempty (treeSet (d := d) j) := ⟨⟨.tree j .root, .root, rfl⟩⟩
  refine SimpleGraph.Connected.mk fun x y => ?_
  obtain ⟨p⟩ := hconn ((treeIso G j).symm x) ((treeIso G j).symm y)
  exact ⟨(p.map (treeIso G j).toHom).copy (by simp) (by simp)⟩

theorem weightedTreedepth_treeSet {d k : ℕ} (G : SimpleGraph (Fin (2 ^ d))) (j : Fin 3)
    [Fintype (treeSet (d := d) j)] :
    weightedTreedepth ((degGadgetGraph G).induce (treeSet j))
      (degGadgetWeight d k ∘ Subtype.val) = degAlpha d k := by
  have hwt : (degGadgetWeight d k ∘ Subtype.val) ∘ (treeIso G j) = binWeight (degBeta d k) := by
    funext u; rfl
  rw [degAlpha_eq, ← weightedTreedepth_binTreeGraph (degBeta d k) d, ← hwt]
  exact (weightedTreedepth_iso_eq (treeIso G j) (fun _ => rfl)).symm

private def degVertexBase {d : ℕ} : DegGadgetVertex d → Fin (2 ^ d)
  | .copy1 v => v
  | .copy2 v => v
  | .mid _ v => v
  | .tree _ _ => ⟨0, Nat.two_pow_pos d⟩

/-- **Lemma 3 on `G'` (independent dangling set, `lem:tree-dec-of-trees`, `main.tex:847-848`)**:
For any subset `D ⊆ {v_1 | v ∈ V(G)} ∪ {v_{g_1} | v ∈ V(G)}` containing no edges of `G'`, the
induced subgraph `H = G'[T_1 ∪ D]` has weighted treedepth `α + max_{x ∈ D} w(x)`, and in every
optimal treedepth decomposition of `H`, every root-to-leaf path has weight at least `α`. -/
theorem lemma_tree_dec_of_trees_indep {d k : ℕ} (G : SimpleGraph (Fin (2 ^ d)))
    (D : Finset (DegGadgetVertex d))
    [Fintype ↑(treeSet 0 ∪ (D : Set (DegGadgetVertex d)))]
    (hD : ∀ x ∈ D, (∃ v, x = .copy1 v) ∨ (∃ v, x = .mid 0 v))
    (hindep : ∀ x ∈ D, ∀ y ∈ D, ¬ (degGadgetGraph G).Adj x y) :
    let H := (degGadgetGraph G).induce (treeSet 0 ∪ (D : Set (DegGadgetVertex d)))
    let wH : {x : DegGadgetVertex d // x ∈ treeSet 0 ∪ (D : Set (DegGadgetVertex d))} → ℕ :=
      degGadgetWeight d k ∘ Subtype.val
    weightedTreedepth H wH = degAlpha d k + D.sup (degGadgetWeight d k) ∧
      ∀ T : ForestOrder {x // x ∈ treeSet 0 ∪ (D : Set (DegGadgetVertex d))},
        IsTreedepthDecomposition H T →
        weightedDepth T wH = weightedTreedepth H wH →
        ∀ x, (∀ y, T.le x y → y = x) → degAlpha d k ≤ pathWeight T wH x := by
  classical
  intro H wH
  let attach : {x : DegGadgetVertex d // x ∈ D} → Fin (2 ^ d) := fun x => degVertexBase x.1
  let wD : {x : DegGadgetVertex d // x ∈ D} → ℕ := fun x => degGadgetWeight d k x.1
  have hwD : ∀ x : {x // x ∈ D}, wD x ≤ 2 := by
    intro ⟨x, hx⟩
    rcases hD x hx with ⟨v, rfl⟩ | ⟨v, rfl⟩
    · simp [wD, degGadgetWeight_copy1]
    · simp [wD, degGadgetWeight_mid]
  have hD_not_tree : ∀ x ∈ D, x ∉ treeSet 0 := by
    intro x hx ⟨u, hu⟩
    rcases hD x hx with ⟨v, rfl⟩ | ⟨v, rfl⟩ <;> cases hu
  let iso : danglingTreeGraph d attach ⊥ ≃g H :=
    { toFun
        | .inl u => ⟨.tree 0 u, Or.inl ⟨u, rfl⟩⟩
        | .inr x => ⟨x.1, Or.inr x.2⟩
      invFun y :=
        if hy : y.1 ∈ D then .inr ⟨y.1, hy⟩
        else
          match h1 : y.1 with
          | .tree _ u => .inl u
          | .copy1 _ | .copy2 _ | .mid _ _ =>
            False.elim (by
              rcases y.2 with ⟨u, hu⟩ | hd
              · rw [h1] at hu; cases hu
              · exact hy hd)
      left_inv z := by
        cases z with
        | inl u =>
          have hnot : DegGadgetVertex.tree 0 u ∉ D := fun hd => hD_not_tree _ hd ⟨u, rfl⟩
          simp [hnot]
        | inr x => simp [x.2]
      right_inv y := by
        rcases y with ⟨y, hy⟩
        by_cases hmem : y ∈ D
        · simp [hmem]
        · rcases hy with ⟨u, rfl⟩ | hd
          · simp [hmem]
          · exact False.elim (hmem hd)
      map_rel_iff' {a b} := by
        cases a with
        | inl u₁ =>
          cases b with
          | inl u₂ =>
            change ((0 : Fin 3) = 0 ∧ (binTreeGraph d).Adj u₁ u₂) ↔ (binTreeGraph d).Adj u₁ u₂
            simp
          | inr x =>
            change (degGadgetGraph G).Adj (.tree 0 u₁) x.1 ↔ u₁ = binLeaf (attach x)
            rcases hD x.1 x.2 with ⟨v, hv⟩ | ⟨v, hv⟩
            · rw [hv, degGadgetGraph_adj_tree_copy1]; simp [attach, degVertexBase, hv]
            · rw [hv, degGadgetGraph_adj_tree_mid]; simp [attach, degVertexBase, hv]
        | inr x =>
          cases b with
          | inl u₂ =>
            change (degGadgetGraph G).Adj x.1 (.tree 0 u₂) ↔ u₂ = binLeaf (attach x)
            rcases hD x.1 x.2 with ⟨v, hv⟩ | ⟨v, hv⟩
            · rw [hv, degGadgetGraph_adj_copy1_tree]; simp [attach, degVertexBase, hv]
            · rw [hv, degGadgetGraph_adj_mid_tree]; simp [attach, degVertexBase, hv]
          | inr y =>
            change (degGadgetGraph G).Adj x.1 y.1 ↔ False
            simp only [iff_false]
            exact hindep x.1 x.2 y.1 y.2 }
  have hwt : wH ∘ iso = danglingWeight (degBeta d k) wD := by
    funext z; cases z <;> rfl
  have hsup_eq : (Finset.univ : Finset {x // x ∈ D}).sup wD = D.sup (degGadgetWeight d k) := by
    apply le_antisymm
    · exact Finset.sup_le fun x _ => Finset.le_sup (f := degGadgetWeight d k) x.2
    · exact Finset.sup_le fun x hx =>
        Finset.le_sup (f := wD) (Finset.mem_univ (⟨x, hx⟩ : {y // y ∈ D}))
  have hwtd : weightedTreedepth H wH = degAlpha d k + D.sup (degGadgetWeight d k) := by
    rw [← weightedTreedepth_iso_eq iso (fun z => by simpa using congrFun hwt z),
      weightedTreedepth_danglingTree_eq_of_indep (degBeta d k) d attach wD hwD, hsup_eq]
    rfl
  refine ⟨hwtd, fun T hT hopt x hx_leaf => ?_⟩
  let T' : ForestOrder (BinNode d ⊕ {y // y ∈ D}) := T.comap iso.toEquiv.toEmbedding
  have hT' : IsTreedepthDecomposition (danglingTreeGraph d attach ⊥) T' := by
    rw [isTreedepthDecomposition_iff]
    intro a b hab
    simp only [T', ForestOrder.comap_le]
    exact (isTreedepthDecomposition_iff.mp hT) (iso.map_rel_iff.mpr hab)
  have hdep_eq : weightedDepth T' (danglingWeight (degBeta d k) wD) = weightedDepth T wH := by
    have h1 : danglingWeight (degBeta d k) wD = wH ∘ iso.toEquiv := hwt.symm
    rw [h1]; exact weightedDepth_comap_eq T wH iso.toEquiv
  have hsup_le2 : D.sup (degGadgetWeight d k) ≤ 2 := Finset.sup_le fun y hy => hwD ⟨y, hy⟩
  have hlt3 : weightedDepth T' (danglingWeight (degBeta d k) wD) <
      alphaSum (degBeta d k) d + 3 := by
    rw [hdep_eq, hopt, hwtd, degAlpha_eq]; omega
  have hleaf' : ∀ y, T'.le (iso.symm x) y → y = iso.symm x := by
    intro y hy
    have hle : T.le x (iso y) := by simpa [T', ForestOrder.comap_le] using hy
    have heq : iso y = x := hx_leaf (iso y) hle
    exact (iso.symm_apply_eq).mpr heq.symm |>.symm
  have hge := danglingTree_leaf_pathWeight_ge_of_indep d (degBeta d k) attach wD hT' hlt3
    (iso.symm x) hleaf'
  have hpw_eq : pathWeight T' (danglingWeight (degBeta d k) wD) (iso.symm x) =
      pathWeight T wH x := by
    have h1 : danglingWeight (degBeta d k) wD = wH ∘ iso.toEquiv := hwt.symm
    rw [h1, pathWeight_comap_eq T wH iso.toEquiv (iso.symm x)]
    exact congrArg (pathWeight T wH) (iso.apply_symm_apply x)
  rw [degAlpha_eq, ← hpw_eq]; exact hge

/-- **Lemma 3 on `G'` (adjacent dangling vertices, `lem:tree-dec-of-trees`, `main.tex:847-848`)**:
For any subset `D ⊆ {v_1 | v ∈ V(G)} ∪ {v_{g_1} | v ∈ V(G)}` containing an edge of `G'`, the
induced subgraph `H = G'[T_1 ∪ D]` has weighted treedepth at least `α + 3`. -/
theorem lemma_tree_dec_of_trees_adj {d k : ℕ} (G : SimpleGraph (Fin (2 ^ d)))
    (D : Finset (DegGadgetVertex d))
    [Fintype ↑(treeSet 0 ∪ (D : Set (DegGadgetVertex d)))]
    (hD : ∀ x ∈ D, (∃ v, x = .copy1 v) ∨ (∃ v, x = .mid 0 v))
    {x₁ x₂ : DegGadgetVertex d} (hx₁ : x₁ ∈ D) (hx₂ : x₂ ∈ D)
    (hadj : (degGadgetGraph G).Adj x₁ x₂) :
    degAlpha d k + 3 ≤
      weightedTreedepth
        ((degGadgetGraph G).induce (treeSet 0 ∪ (D : Set (DegGadgetVertex d))))
        (degGadgetWeight d k ∘ Subtype.val) := by
  classical
  have hne : x₁ ≠ x₂ := (degGadgetGraph G).ne_of_adj hadj
  have hadj' : (degGadgetGraph G).Adj x₂ x₁ := SimpleGraph.Adj.symm hadj
  have hsum : 3 ≤ degGadgetWeight d k x₁ + degGadgetWeight d k x₂ := by
    rcases hD x₁ hx₁ with ⟨u, rfl⟩ | ⟨u, rfl⟩ <;> rcases hD x₂ hx₂ with ⟨v, rfl⟩ | ⟨v, rfl⟩
    · rw [degGadgetWeight_copy1, degGadgetWeight_copy1]; omega
    · rw [degGadgetWeight_copy1, degGadgetWeight_mid]
    · rw [degGadgetWeight_mid, degGadgetWeight_copy1]
    · exact False.elim hadj
  have hw₁ : degGadgetWeight d k x₁ ≤ 2 := by
    rcases hD x₁ hx₁ with ⟨u, rfl⟩ | ⟨u, rfl⟩
    · rw [degGadgetWeight_copy1]
    · rw [degGadgetWeight_mid]; omega
  have hw₂ : degGadgetWeight d k x₂ ≤ 2 := by
    rcases hD x₂ hx₂ with ⟨u, rfl⟩ | ⟨u, rfl⟩
    · rw [degGadgetWeight_copy1]
    · rw [degGadgetWeight_mid]; omega
  let v₁ : Fin (2 ^ d) := degVertexBase x₁
  let v₂ : Fin (2 ^ d) := degVertexBase x₂
  let emb : danglingTreeGraph d (fun b : Bool => if b then v₁ else v₂) ⊤ ↪g
      (degGadgetGraph G).induce (treeSet 0 ∪ (D : Set (DegGadgetVertex d))) :=
    { toFun
        | .inl u => ⟨.tree 0 u, Or.inl ⟨u, rfl⟩⟩
        | .inr true => ⟨x₁, Or.inr hx₁⟩
        | .inr false => ⟨x₂, Or.inr hx₂⟩
      inj' := fun a b h => by
        have hval := congrArg Subtype.val h
        cases a with
        | inl u₁ =>
          cases b with
          | inl u₂ => exact congrArg Sum.inl (by cases hval; rfl)
          | inr b =>
            cases b
            · change DegGadgetVertex.tree 0 u₁ = x₂ at hval
              rcases hD x₂ hx₂ with ⟨_, h2⟩ | ⟨_, h2⟩ <;> rw [h2] at hval <;> cases hval
            · change DegGadgetVertex.tree 0 u₁ = x₁ at hval
              rcases hD x₁ hx₁ with ⟨_, h1⟩ | ⟨_, h1⟩ <;> rw [h1] at hval <;> cases hval
        | inr b₁ =>
          cases b₁ with
          | false =>
            cases b with
            | inl u₂ =>
              change x₂ = DegGadgetVertex.tree 0 u₂ at hval
              rcases hD x₂ hx₂ with ⟨_, h2⟩ | ⟨_, h2⟩ <;> rw [h2] at hval <;> cases hval
            | inr b₂ =>
              cases b₂
              · rfl
              · exact False.elim (hne hval.symm)
          | true =>
            cases b with
            | inl u₂ =>
              change x₁ = DegGadgetVertex.tree 0 u₂ at hval
              rcases hD x₁ hx₁ with ⟨_, h1⟩ | ⟨_, h1⟩ <;> rw [h1] at hval <;> cases hval
            | inr b₂ =>
              cases b₂
              · exact False.elim (hne hval)
              · rfl
      map_rel_iff' {a b} := by
        cases a with
        | inl u₁ =>
          cases b with
          | inl u₂ =>
            change ((0 : Fin 3) = 0 ∧ (binTreeGraph d).Adj u₁ u₂) ↔ (binTreeGraph d).Adj u₁ u₂
            simp
          | inr b =>
            cases b with
            | false =>
              change (degGadgetGraph G).Adj (.tree 0 u₁) x₂ ↔ u₁ = binLeaf v₂
              rcases hD x₂ hx₂ with ⟨v, hv⟩ | ⟨v, hv⟩
              · rw [hv, degGadgetGraph_adj_tree_copy1]; simp [v₂, degVertexBase, hv]
              · rw [hv, degGadgetGraph_adj_tree_mid]; simp [v₂, degVertexBase, hv]
            | true =>
              change (degGadgetGraph G).Adj (.tree 0 u₁) x₁ ↔ u₁ = binLeaf v₁
              rcases hD x₁ hx₁ with ⟨v, hv⟩ | ⟨v, hv⟩
              · rw [hv, degGadgetGraph_adj_tree_copy1]; simp [v₁, degVertexBase, hv]
              · rw [hv, degGadgetGraph_adj_tree_mid]; simp [v₁, degVertexBase, hv]
        | inr b₁ =>
          cases b₁ with
          | true =>
            cases b with
            | inl u₂ =>
              change (degGadgetGraph G).Adj x₁ (.tree 0 u₂) ↔ u₂ = binLeaf v₁
              rcases hD x₁ hx₁ with ⟨v, hv⟩ | ⟨v, hv⟩
              · rw [hv, degGadgetGraph_adj_copy1_tree]; simp [v₁, degVertexBase, hv]
              · rw [hv, degGadgetGraph_adj_mid_tree]; simp [v₁, degVertexBase, hv]
            | inr b₂ =>
              cases b₂ with
              | true =>
                change (degGadgetGraph G).Adj x₁ x₁ ↔ (true : Bool) ≠ true
                simp
              | false =>
                change (degGadgetGraph G).Adj x₁ x₂ ↔ (true : Bool) ≠ false
                simp [hadj]
          | false =>
            cases b with
            | inl u₂ =>
              change (degGadgetGraph G).Adj x₂ (.tree 0 u₂) ↔ u₂ = binLeaf v₂
              rcases hD x₂ hx₂ with ⟨v, hv⟩ | ⟨v, hv⟩
              · rw [hv, degGadgetGraph_adj_copy1_tree]; simp [v₂, degVertexBase, hv]
              · rw [hv, degGadgetGraph_adj_mid_tree]; simp [v₂, degVertexBase, hv]
            | inr b₂ =>
              cases b₂ with
              | true =>
                change (degGadgetGraph G).Adj x₂ x₁ ↔ (false : Bool) ≠ true
                simp [hadj']
              | false =>
                change (degGadgetGraph G).Adj x₂ x₂ ↔ (false : Bool) ≠ false
                simp }
  have hwt : (degGadgetWeight d k ∘ Subtype.val) ∘ emb =
      danglingWeight (degBeta d k) (fun b : Bool =>
        if b then degGadgetWeight d k x₁ else degGadgetWeight d k x₂) := by
    funext z; cases z with | inl _ => rfl | inr b => cases b <;> rfl
  exact (weightedTreedepth_danglingTree_pair_ge (degBeta d k) d v₁ v₂ hw₁ hw₂ hsum).trans
    (hwt ▸ weightedTreedepth_le_of_embedding emb _)


/-! ### Case-1 Counterexample to the literal "Furthermore" clause of Lemma 3 (`main.tex:848`) -/

/-- **Case-1 Disproof of the literal "Furthermore" clause of Lemma 3 (`main.tex:848`)**:
Under all standing hypotheses of Section 3 (`G = K_4` is 3-regular with `n = 4 = 2^2` vertices and
`k = 2` satisfying `1 < k < n - 1`), the induced subgraph `H = G'[T_1 ∪ {v^{(0)}_1, v^{(0)}_{g_1}}]`
has `weightedTreedepth H w = degAlpha 2 2 + 3 = 63` and admits an **optimal** treedepth
decomposition `T*` containing a root-to-leaf path (ending at `ℓ = tree 0 (.left (.right .root))`)
of weight `43 < 60 = degAlpha 2 2`. -/
theorem lemma_tree_dec_of_trees_furthermore_counterexample :
    let G : SimpleGraph (Fin (2 ^ 2)) := ⊤
    let k : ℕ := 2
    let S : Set (DegGadgetVertex 2) :=
      {x | (∃ u : BinNode 2, x = .tree 0 u) ∨ x = .copy1 0 ∨ x = .mid 0 0}
    let H := (degGadgetGraph G).induce S
    let w : {x : DegGadgetVertex 2 // x ∈ S} → ℕ :=
      degGadgetWeight 2 k ∘ Subtype.val
    (∀ v : Fin (2 ^ 2), G.degree v = 3) ∧
    (1 < k ∧ k < 2 ^ 2 - 1) ∧
    ∃ T : ForestOrder {x : DegGadgetVertex 2 // x ∈ S},
      IsTreedepthDecomposition H T ∧
      weightedDepth T w = weightedTreedepth H w ∧
      ∃ leaf : {x : DegGadgetVertex 2 // x ∈ S},
        (∀ y, T.le leaf y → y = leaf) ∧
        pathWeight T w leaf < degAlpha 2 k := by
  classical
  intro G k S H w
  let cexEquiv : {x : DegGadgetVertex 2 // x ∈ S} ≃ Fin 9 :=
    { toFun := fun x =>
        match x.1 with
        | .tree _ .root => 0
        | .tree _ (.left .root) => 1
        | .tree _ (.right .root) => 2
        | .tree _ (.left (.left .root)) => 3
        | .tree _ (.left (.right .root)) => 4
        | .tree _ (.right (.left .root)) => 5
        | .tree _ (.right (.right .root)) => 6
        | .copy1 _ => 7
        | .mid _ _ => 8
        | .copy2 _ => 0
      invFun
        | 0 => ⟨.tree 0 .root, Or.inl ⟨.root, rfl⟩⟩
        | 1 => ⟨.tree 0 (.left .root), Or.inl ⟨.left .root, rfl⟩⟩
        | 2 => ⟨.tree 0 (.right .root), Or.inl ⟨.right .root, rfl⟩⟩
        | 3 => ⟨.tree 0 (.left (.left .root)), Or.inl ⟨.left (.left .root), rfl⟩⟩
        | 4 => ⟨.tree 0 (.left (.right .root)), Or.inl ⟨.left (.right .root), rfl⟩⟩
        | 5 => ⟨.tree 0 (.right (.left .root)), Or.inl ⟨.right (.left .root), rfl⟩⟩
        | 6 => ⟨.tree 0 (.right (.right .root)), Or.inl ⟨.right (.right .root), rfl⟩⟩
        | 7 => ⟨.copy1 0, Or.inr (Or.inl rfl)⟩
        | 8 => ⟨.mid 0 0, Or.inr (Or.inr rfl)⟩
      left_inv := fun x => by
        rcases x with ⟨x, hx⟩
        rcases hx with ⟨u, rfl⟩ | rfl | rfl
        · cases u with
          | root => rfl
          | left a =>
            cases a with
            | root => rfl
            | left b => cases b; rfl
            | right b => cases b; rfl
          | right a =>
            cases a with
            | root => rfl
            | left b => cases b; rfl
            | right b => cases b; rfl
        · rfl
        · rfl
      right_inv := fun i => by fin_cases i <;> rfl }
  have hcubic : ∀ v : Fin (2 ^ 2), G.degree v = 3 := fun v => by
    simp [G]
  have hk_range : 1 < k ∧ k < 2 ^ 2 - 1 := by decide
  let leFin : Fin 9 → Fin 9 → Bool
    | 1, _ => true
    | 3, 3 | 3, 7 | 3, 8 => true
    | 7, 7 | 7, 8 => true
    | 8, 8 => true
    | 4, 4 => true
    | 2, 2 | 2, 0 | 2, 5 | 2, 6 => true
    | 0, 0 => true
    | 5, 5 => true
    | 6, 6 => true
    | _, _ => false
  have hle_refl : ∀ a : Fin 9, leFin a a = true := by decide
  have hle_trans : ∀ a b c : Fin 9, leFin a b = true → leFin b c = true → leFin a c = true := by
    decide
  have hle_antisymm : ∀ a b : Fin 9, leFin a b = true → leFin b a = true → a = b := by decide
  have hle_tot : ∀ a b c : Fin 9, leFin a c = true → leFin b c = true →
      leFin a b = true ∨ leFin b a = true := by decide
  let T : ForestOrder {x : DegGadgetVertex 2 // x ∈ S} :=
    { le := fun u v => leFin (cexEquiv u) (cexEquiv v) = true
      lt := fun u v => leFin (cexEquiv u) (cexEquiv v) = true ∧
        ¬ (leFin (cexEquiv v) (cexEquiv u) = true)
      le_refl := fun u => hle_refl (cexEquiv u)
      le_trans := fun u v z => hle_trans (cexEquiv u) (cexEquiv v) (cexEquiv z)
      lt_iff_le_not_ge := fun _ _ => Iff.rfl
      le_antisymm := fun u v h1 h2 => cexEquiv.injective (hle_antisymm _ _ h1 h2)
      le_total_of_le := fun u z v => hle_tot (cexEquiv u) (cexEquiv z) (cexEquiv v) }
  have hT : IsTreedepthDecomposition H T := by
    have hleaf0 : binLeaf (0 : Fin (2 ^ 2)) = .left (.left .root) := by
      rw [binLeaf_succ_of_lt (by decide), binLeaf_succ_of_lt (by decide), binLeaf_zero]
    rw [isTreedepthDecomposition_iff]
    rintro ⟨u, hu⟩ ⟨v, hv⟩ hadj
    change leFin (cexEquiv ⟨u, hu⟩) (cexEquiv ⟨v, hv⟩) = true ∨
      leFin (cexEquiv ⟨v, hv⟩) (cexEquiv ⟨u, hu⟩) = true
    rcases hu with ⟨x, rfl⟩ | rfl | rfl <;> rcases hv with ⟨y, rfl⟩ | rfl | rfl
    · change (0 : Fin 3) = 0 ∧ binTreeAdj x y at hadj
      have hxy := hadj.2
      cases x with
      | root =>
        cases y with
        | root => exact False.elim hxy
        | left a => cases a with | root => exact Or.inr rfl | left _ | right _ => cases hxy
        | right a => cases a with | root => exact Or.inr rfl | left _ | right _ => cases hxy
      | left a =>
        cases a with
        | root =>
          cases y with
          | root => exact Or.inl rfl
          | left b =>
            cases b with
            | root => exact False.elim hxy
            | left c => cases c; exact Or.inl rfl
            | right c => cases c; exact Or.inl rfl
          | right _ => exact False.elim hxy
        | left b =>
          cases b
          cases y with
          | root => cases hxy
          | left c =>
            cases c with
            | root => exact Or.inr rfl
            | left d => cases d; exact False.elim hxy
            | right d => cases d; exact False.elim hxy
          | right _ => exact False.elim hxy
        | right b =>
          cases b
          cases y with
          | root => cases hxy
          | left c =>
            cases c with
            | root => exact Or.inr rfl
            | left d => cases d; exact False.elim hxy
            | right d => cases d; exact False.elim hxy
          | right _ => exact False.elim hxy
      | right a =>
        cases a with
        | root =>
          cases y with
          | root => exact Or.inl rfl
          | left _ => exact False.elim hxy
          | right b =>
            cases b with
            | root => exact False.elim hxy
            | left c => cases c; exact Or.inl rfl
            | right c => cases c; exact Or.inl rfl
        | left b =>
          cases b
          cases y with
          | root => cases hxy
          | left _ => exact False.elim hxy
          | right c =>
            cases c with
            | root => exact Or.inr rfl
            | left d => cases d; exact False.elim hxy
            | right d => cases d; exact False.elim hxy
        | right b =>
          cases b
          cases y with
          | root => cases hxy
          | left _ => exact False.elim hxy
          | right c =>
            cases c with
            | root => exact Or.inr rfl
            | left d => cases d; exact False.elim hxy
            | right d => cases d; exact False.elim hxy
    · change (0 : Fin 3) = 0 ∧ x = binLeaf 0 at hadj
      have hx : x = .left (.left .root) := hadj.2.trans hleaf0
      subst hx; exact Or.inl rfl
    · change (0 : Fin 3) = 0 ∧ x = binLeaf 0 at hadj
      have hx : x = .left (.left .root) := hadj.2.trans hleaf0
      subst hx; exact Or.inl rfl
    · change (0 : Fin 3) = 0 ∧ y = binLeaf 0 at hadj
      have hy : y = .left (.left .root) := hadj.2.trans hleaf0
      subst hy; exact Or.inr rfl
    · exact False.elim (G.ne_of_adj hadj rfl)
    · exact Or.inl rfl
    · change (0 : Fin 3) = 0 ∧ y = binLeaf 0 at hadj
      have hy : y = .left (.left .root) := hadj.2.trans hleaf0
      subst hy; exact Or.inr rfl
    · exact Or.inr rfl
    · exact False.elim hadj
  have hw_fin : ∀ i : Fin 9, w (cexEquiv.symm i) =
      match i with
      | 0 => 17 | 1 => 20 | 2 => 20 | 3 => 23 | 4 => 23
      | 5 => 23 | 6 => 23 | 7 => 2 | 8 => 1 := by
    intro i; fin_cases i <;> rfl
  have hpw_fin : ∀ i : Fin 9, pathWeight T w (cexEquiv.symm i) =
      (Finset.univ.filter fun j : Fin 9 => leFin j i = true).sum fun j => w (cexEquiv.symm j) := by
    intro i
    rw [pathWeight_eq_sum]
    refine Finset.sum_bij (fun x _ => cexEquiv x) ?_ ?_ ?_ ?_
    · intro x hx
      rw [ForestOrder.mem_closedAncestors] at hx
      change leFin (cexEquiv x) (cexEquiv (cexEquiv.symm i)) = true at hx
      rw [cexEquiv.apply_symm_apply] at hx
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx⟩
    · intro _ _ _ _ h; exact cexEquiv.injective h
    · intro j hj
      rw [Finset.mem_filter] at hj
      refine ⟨cexEquiv.symm j, ForestOrder.mem_closedAncestors.mpr ?_,
        cexEquiv.apply_symm_apply j⟩
      change leFin (cexEquiv (cexEquiv.symm j)) (cexEquiv (cexEquiv.symm i)) = true
      rw [cexEquiv.apply_symm_apply, cexEquiv.apply_symm_apply]
      exact hj.2
    · intro x _; simp
  have hpw_vals : ∀ i : Fin 9, pathWeight T w (cexEquiv.symm i) ≤ 63 := by
    intro i
    rw [hpw_fin i]
    have hsum : (Finset.univ.filter fun j : Fin 9 => leFin j i = true).sum
        (fun j => w (cexEquiv.symm j)) =
        (Finset.univ.filter fun j : Fin 9 => leFin j i = true).sum
          (fun j : Fin 9 => match j with
            | 0 => 17 | 1 => 20 | 2 => 20 | 3 => 23 | 4 => 23
            | 5 => 23 | 6 => 23 | 7 => 2 | 8 => 1) :=
      Finset.sum_congr rfl fun j _ => hw_fin j
    rw [hsum]
    fin_cases i <;> decide
  have hdep_le : weightedDepth T w ≤ 63 := by
    rw [weightedDepth_le_iff]
    intro x
    rw [← cexEquiv.symm_apply_apply x]
    exact hpw_vals (cexEquiv x)
  -- Lower bound `63 ≤ weightedTreedepth H w` from Lemma 3 (adjacent pair `copy1 0 — mid 0 0`)
  let emb : danglingTreeGraph 2
      (fun b : Bool => if b then (0 : Fin (2 ^ 2)) else (0 : Fin (2 ^ 2))) ⊤ ↪g H :=
    { toFun
        | .inl u => ⟨.tree 0 u, Or.inl ⟨u, rfl⟩⟩
        | .inr true => ⟨.copy1 0, Or.inr (Or.inl rfl)⟩
        | .inr false => ⟨.mid 0 0, Or.inr (Or.inr rfl)⟩
      inj' := fun a b h1 => by
        cases a with
        | inl x => cases b with | inl y => cases h1; rfl | inr d => cases d <;> cases h1
        | inr d =>
          cases d with
          | false =>
            cases b with
            | inl _ => cases h1
            | inr d' => cases d' <;> first | rfl | cases h1
          | true =>
            cases b with
            | inl _ => cases h1
            | inr d' => cases d' <;> first | rfl | cases h1
      map_rel_iff' := fun {a b} => by
        cases a with
        | inl x =>
          cases b with
          | inl y =>
            change ((0 : Fin 3) = 0 ∧ (binTreeGraph 2).Adj x y) ↔ (binTreeGraph 2).Adj x y
            simp
          | inr d =>
            cases d with
            | false =>
              change ((0 : Fin 3) = 0 ∧ x = binLeaf 0) ↔ x = binLeaf 0
              simp
            | true =>
              change ((0 : Fin 3) = 0 ∧ x = binLeaf 0) ↔ x = binLeaf 0
              simp
        | inr d =>
          cases d with
          | false =>
            cases b with
            | inl y =>
              change ((0 : Fin 3) = 0 ∧ y = binLeaf 0) ↔ y = binLeaf 0
              simp
            | inr d' =>
              cases d' with
              | false => change False ↔ (false : Bool) ≠ false; simp
              | true => change ((0 : Fin (2 ^ 2)) = 0) ↔ (false : Bool) ≠ true; simp
          | true =>
            cases b with
            | inl y =>
              change ((0 : Fin 3) = 0 ∧ y = binLeaf 0) ↔ y = binLeaf 0
              simp
            | inr d' =>
              cases d' with
              | false => change ((0 : Fin (2 ^ 2)) = 0) ↔ (true : Bool) ≠ false; simp
              | true => change ((0 : Fin (2 ^ 2)) ≠ 0) ↔ (true : Bool) ≠ true; simp }
  have hwt_emb : w ∘ emb = danglingWeight (degBeta 2 k) (fun b : Bool => if b then 2 else 1) := by
    funext z; cases z with | inl _ => rfl | inr b => cases b <;> rfl
  have hwtd_ge : 63 ≤ weightedTreedepth H w := by
    have hpair := weightedTreedepth_danglingTree_pair_ge (degBeta 2 k) 2
      (0 : Fin (2 ^ 2)) (0 : Fin (2 ^ 2)) (w₁ := 2) (w₂ := 1) (by decide) (by decide) (by decide)
    have hα : alphaSum (degBeta 2 k) 2 + 3 = 63 := by decide
    rw [hα] at hpair
    exact hpair.trans (hwt_emb ▸ weightedTreedepth_le_of_embedding emb w)
  have hopt : weightedDepth T w = weightedTreedepth H w :=
    le_antisymm (hdep_le.trans hwtd_ge) (weightedTreedepth_le_of_decomp hT)
  -- Leaf `cexEquiv.symm 4 = .tree 0 (.left (.right .root))` has weight `43 < 60 = degAlpha 2 2`
  have hleaf4_max : ∀ y, T.le (cexEquiv.symm 4) y → y = cexEquiv.symm 4 := by
    intro y hy
    change leFin (cexEquiv (cexEquiv.symm 4)) (cexEquiv y) = true at hy
    rw [cexEquiv.apply_symm_apply] at hy
    have h4 : ∀ j : Fin 9, leFin 4 j = true → j = 4 := by decide
    exact cexEquiv.injective (by rw [cexEquiv.apply_symm_apply]; exact h4 (cexEquiv y) hy)
  have hleaf4_wt : pathWeight T w (cexEquiv.symm 4) = 43 := by
    rw [hpw_fin 4]
    have hsum : (Finset.univ.filter fun j : Fin 9 => leFin j 4 = true).sum
        (fun j => w (cexEquiv.symm j)) =
        (Finset.univ.filter fun j : Fin 9 => leFin j 4 = true).sum
          (fun j : Fin 9 => match j with
            | 0 => 17 | 1 => 20 | 2 => 20 | 3 => 23 | 4 => 23
            | 5 => 23 | 6 => 23 | 7 => 2 | 8 => 1) :=
      Finset.sum_congr rfl fun j _ => hw_fin j
    rw [hsum]; decide
  have hα60 : degAlpha 2 k = 60 := by decide
  exact ⟨hcubic, hk_range, T, hT, hopt, cexEquiv.symm 4, hleaf4_max, by omega⟩

end Papers.arxiv_2510_18584
