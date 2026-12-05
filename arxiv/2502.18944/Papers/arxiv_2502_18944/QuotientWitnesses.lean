module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Annachiara Korchmaros, "Automorphisms and
   quotients of 2-colored quasi best match graphs", arXiv:2502.18944 (v1),
   https://arxiv.org/abs/2502.18944v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2502_18944.GammaQuotients

import Mathlib.Tactic.FinCases

/-!
# Section 3 Separating Witnesses (Figures 1–3)

This module formalizes the separating examples in Section 3 (Figures 1–3) of Annachiara
Korchmaros, "Automorphisms and quotients of 2-colored quasi best match graphs"
(`arXiv:2502.18944v1`), placed in `namespace Papers.arxiv_2502_18944` (the repaired witnesses for
Figure 3 appear in `QuotientWitnessesRepaired.lean`):

1. **Non-`Γ`-quotients (`fig1Digraph`, `not_isTwoQBMG_fig1Quotient`)**: a 6-vertex 2-qBMG whose
   non-`Γ`-quotient identifying `{4, 5}` is bipartite yet fails `(N2)`.
2. **Converse to quotient heritage (`fig2Digraph`, `fig2Digraph_counterexample`)**: an 8-vertex
   bipartite non-2-qBMG (`|Aut_I| = 3`) whose `Aut_I`-quotient is a 2-qBMG.
3. **Figure 3 (`figura9`) rigidity erratum (`fig3Cls`, `fig3CaptionQuot`, `fig3CaptionDigraph`,
   `fig3Caption_trivial_quotient_aut`)**: verifies that the exact drawn/captioned 8-vertex
   Figure 3 digraph is a 2-qBMG with `|Aut_I| = 36` and orbits `{0}`, `{1,2,3}`, `{4,5,6}`, `{7}`,
   whose `Aut_I`-quotient is isomorphic to `fig3CaptionQuot` and has trivial automorphism group
   (and trivial `colorPreservingAut`), and proves that no connected 4-vertex bipartite 2-qBMG
   separating `o₁ ≠ o₃` and `o₂ ≠ o₄` has a nontrivial color-preserving automorphism.

## Main declarations

- `Papers.arxiv_2502_18944.fig1Digraph`, `Papers.arxiv_2502_18944.isTwoQBMG_fig1Digraph`,
  `Papers.arxiv_2502_18944.not_isTwoQBMG_fig1Quotient`
- `Papers.arxiv_2502_18944.fig2Digraph`, `Papers.arxiv_2502_18944.fig2Digraph_counterexample`
- `Papers.arxiv_2502_18944.fig3Cls`, `Papers.arxiv_2502_18944.fig3CaptionQuot`,
  `Papers.arxiv_2502_18944.fig3CaptionDigraph`,
  `Papers.arxiv_2502_18944.fig3Caption_trivial_quotient_aut`

## Source correspondence (`main_arxiv.tex`)

- `L189-216` (`Figures 1–3`): `fig1Digraph`, `fig2Digraph`, `fig3CaptionDigraph`, `fig3CaptionQuot`.

## Formalization Notes

- Section 3, Figure 2 caption (`L207`, `arXiv:2502.18944v1`): omits the quotient arc `o₄ → o₃`
  induced by `4 → 2`, `5 → 3`, `6 → 1` (`fig2Digraph_counterexample`).
- Section 3, Figure 3 drawing & caption (`L214`, `arXiv:2502.18944v1`): the drawn/captioned
  digraph (`fig3CaptionDigraph`) has quotient `{o₁o₂, o₁o₄, o₃o₂, o₄o₃}` (`fig3CaptionQuot`),
  whose automorphism group (and `Aut_I`) is trivial of order `1` (moreover, no connected
  4-vertex bipartite 2-qBMG separating `o₁ ≠ o₃` and `o₂ ≠ o₄` has a nontrivial color-preserving
  automorphism; see `fig3Caption_trivial_quotient_aut`). Repaired witnesses appear in
  `QuotientWitnessesRepaired.lean`.
-/

@[expose] public section

namespace Papers.arxiv_2502_18944

open Digraph

/-! ### 1. Figure 1: Non-`Γ`-Quotient Failing `(N2)` -/

section Figure1

/-- **Figure 1 (`figura10`, `L189-190`)**: a 6-vertex 2-qBMG (`U = {0,1,2}`, `W = {3,4,5}`)
whose non-`Γ`-quotient identifying `{4, 5}` is bipartite yet fails `(N2)`. -/
def fig1Digraph : Digraph (Fin 6) where
  Adj u v := (u = 3 ∧ v = 0) ∨ (u = 3 ∧ v = 1) ∨ (u = 1 ∧ v = 4) ∨ (u = 5 ∧ v = 2)

@[simp, grind =] theorem fig1Digraph_adj (u v : Fin 6) :
    fig1Digraph.Adj u v ↔
      (u = 3 ∧ v = 0) ∨ (u = 3 ∧ v = 1) ∨ (u = 1 ∧ v = 4) ∨ (u = 5 ∧ v = 2) := .rfl

/-- `fig1Digraph` is a 2-qBMG with color classes `{0, 1, 2}` and `{3, 4, 5}`. -/
theorem isTwoQBMG_fig1Digraph : IsTwoQBMG fig1Digraph {0, 1, 2} {3, 4, 5} := by
  have hbip : fig1Digraph.IsBipartiteWith {0, 1, 2} {3, 4, 5} :=
    { disjoint := Set.disjoint_left.mpr fun v h1 h2 ↦ by fin_cases v <;> simp_all
      union_eq := by ext v; fin_cases v <;> simp
      mem_of_adj := fun u v hadj ↦ by
        rcases hadj with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp }
  refine ⟨hbip, hbip.isLoopless, ?_, ?_, hasN3_iff_adj.mpr ?_⟩
  · intro u v w t hut hvw htw
    rcases htw with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rcases hut with ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩ <;> exact absurd h (by decide)
    · rcases hut with ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩ <;> exact absurd h (by decide)
    · rcases hut with ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩
      · exact absurd h (by decide)
      · rcases hvw with ⟨rfl, h'⟩ | ⟨rfl, h'⟩ | ⟨rfl, h'⟩ | ⟨rfl, h'⟩ <;>
          first | exact absurd h' (by decide) | exact .inl (Or.inr (Or.inl ⟨rfl, rfl⟩))
      · exact absurd h (by decide)
      · exact absurd h (by decide)
    · rcases hut with ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩ <;> exact absurd h (by decide)
  · intro u v w t huv hvw hwt
    rcases hvw with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rcases hwt with ⟨h, rfl⟩ | ⟨h, rfl⟩ | ⟨h, rfl⟩ | ⟨h, rfl⟩ <;> exact absurd h (by decide)
    · rcases huv with ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩ <;> exact absurd h (by decide)
    · rcases hwt with ⟨h, rfl⟩ | ⟨h, rfl⟩ | ⟨h, rfl⟩ | ⟨h, rfl⟩ <;> exact absurd h (by decide)
    · rcases hwt with ⟨h, rfl⟩ | ⟨h, rfl⟩ | ⟨h, rfl⟩ | ⟨h, rfl⟩ <;> exact absurd h (by decide)
  · intro u v w huw hvw
    rcases huw with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      rcases hvw with ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩ <;>
      first | exact absurd h (by decide) | exact .inl fun _ hx ↦ hx

/-- Identifying `{4, 5}` in `fig1Digraph` yields a bipartite quotient digraph that is not a
2-qBMG (it fails `(N2)` along `⟦3⟧ → ⟦1⟧ → ⟦4⟧ → ⟦2⟧`). -/
theorem not_isTwoQBMG_fig1Quotient :
    let r : Fin 6 → Fin 6 → Prop := fun a b ↦ a = b ∨ (a = 4 ∧ b = 5) ∨ (a = 5 ∧ b = 4)
    (fig1Digraph.quotient r).IsBipartiteWith (Quot.mk r '' {0, 1, 2}) (Quot.mk r '' {3, 4, 5}) ∧
      ¬ HasN2 (fig1Digraph.quotient r) := by
  intro r
  have hr_eq : ∀ a b : Fin 6, Quot.mk r a = Quot.mk r b ↔ r a b := fun a b ↦ by
    rw [Quot.eq]; constructor
    · intro h; induction h with
      | rel _ _ h => exact h
      | refl _ => exact .inl rfl
      | symm _ _ _ ih => rcases ih with rfl | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp [r]
      | trans _ _ _ _ _ ih1 ih2 =>
        rcases ih1 with rfl | ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
          rcases ih2 with rfl | ⟨h3, h4⟩ | ⟨h3, h4⟩ <;> simp_all [r]
    · exact Relation.EqvGen.rel _ _
  refine ⟨?_, fun h2 ↦ ?_⟩
  · refine ⟨Set.disjoint_left.mpr ?_, ?_, ?_⟩
    · rintro _ ⟨u, hu, rfl⟩ ⟨w, hw, hEq⟩
      rw [hr_eq] at hEq
      fin_cases u <;> fin_cases w <;> simp_all [r]
    · rw [← Set.image_union]
      have hunion : ({0, 1, 2} ∪ {3, 4, 5} : Set (Fin 6)) = Set.univ := by
        ext v; fin_cases v <;> simp
      rw [hunion, Set.image_univ]
      exact Set.range_eq_univ.mpr Quot.exists_rep
    · rintro A B ⟨u, v, rfl, rfl, huv⟩
      rcases huv with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · right; exact ⟨⟨3, by simp, rfl⟩, ⟨0, by simp, rfl⟩⟩
      · right; exact ⟨⟨3, by simp, rfl⟩, ⟨1, by simp, rfl⟩⟩
      · left; exact ⟨⟨1, by simp, rfl⟩, ⟨4, by simp, rfl⟩⟩
      · right; exact ⟨⟨5, by simp, rfl⟩, ⟨2, by simp, rfl⟩⟩
  · have h31 : (fig1Digraph.quotient r).Adj (Quot.mk r 3) (Quot.mk r 1) :=
      ⟨3, 1, rfl, rfl, by simp⟩
    have h14 : (fig1Digraph.quotient r).Adj (Quot.mk r 1) (Quot.mk r 4) :=
      ⟨1, 4, rfl, rfl, by simp⟩
    have h42 : (fig1Digraph.quotient r).Adj (Quot.mk r 4) (Quot.mk r 2) :=
      ⟨5, 2, Quot.sound (.inr (.inr ⟨rfl, rfl⟩)), rfl, by simp⟩
    rcases h2 h31 h14 h42 with ⟨u, v, hu, hv, huv⟩
    rw [hr_eq] at hu hv
    rcases huv with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp_all [r]

end Figure1

/-! ### 2. Figure 2: Non-2-qBMG Whose `Aut_I`-Quotient Is a 2-qBMG -/

section Figure2

/-- **Figure 2 (`figura11`, `L192`)**: an 8-vertex bipartite digraph on `Fin 8` (`U = {0,1,2,3}`,
`W = {4,5,6,7}`) that is not a 2-qBMG (failing `(N2)` with `¬ Adj 1 5`), whose
`colorPreservingAut`-quotient is a 2-qBMG. -/
def fig2Digraph : Digraph (Fin 8) where
  Adj u v :=
    (u = 0 ∧ (v = 7 ∨ v = 4 ∨ v = 5 ∨ v = 6)) ∨
    (u = 7 ∧ (v = 1 ∨ v = 2 ∨ v = 3)) ∨
    (u = 1 ∧ v = 4) ∨ (u = 4 ∧ v = 2) ∨ (u = 2 ∧ v = 5) ∨
    (u = 5 ∧ v = 3) ∨ (u = 3 ∧ v = 6) ∨ (u = 6 ∧ v = 1)

@[simp, grind =] theorem fig2Digraph_adj (u v : Fin 8) :
    fig2Digraph.Adj u v ↔
      (u = 0 ∧ (v = 7 ∨ v = 4 ∨ v = 5 ∨ v = 6)) ∨
      (u = 7 ∧ (v = 1 ∨ v = 2 ∨ v = 3)) ∨
      (u = 1 ∧ v = 4) ∨ (u = 4 ∧ v = 2) ∨ (u = 2 ∧ v = 5) ∨
      (u = 5 ∧ v = 3) ∨ (u = 3 ∧ v = 6) ∨ (u = 6 ∧ v = 1) := .rfl

private instance : DecidableRel fig2Digraph.Adj := fun u v ↦
  inferInstanceAs (Decidable ((u = 0 ∧ (v = 7 ∨ v = 4 ∨ v = 5 ∨ v = 6)) ∨
    (u = 7 ∧ (v = 1 ∨ v = 2 ∨ v = 3)) ∨
    (u = 1 ∧ v = 4) ∨ (u = 4 ∧ v = 2) ∨ (u = 2 ∧ v = 5) ∨
    (u = 5 ∧ v = 3) ∨ (u = 3 ∧ v = 6) ∨ (u = 6 ∧ v = 1)))

private def fig2Cycle : Equiv.Perm (Fin 8) where
  toFun v := match v with
    | 0 => 0 | 1 => 2 | 2 => 3 | 3 => 1 | 4 => 5 | 5 => 6 | 6 => 4 | 7 => 7
  invFun v := match v with
    | 0 => 0 | 1 => 3 | 2 => 1 | 3 => 2 | 4 => 6 | 5 => 4 | 6 => 5 | 7 => 7
  left_inv v := by fin_cases v <;> rfl
  right_inv v := by fin_cases v <;> rfl

private def fig2Quot : Digraph (Fin 4) where
  Adj a b := (a = 0 ∧ (b = 2 ∨ b = 3)) ∨ (a = 2 ∧ b = 1) ∨ (a = 1 ∧ b = 3) ∨ (a = 3 ∧ b = 1)

@[simp] private theorem fig2Quot_adj (a b : Fin 4) :
    fig2Quot.Adj a b ↔
      (a = 0 ∧ (b = 2 ∨ b = 3)) ∨ (a = 2 ∧ b = 1) ∨ (a = 1 ∧ b = 3) ∨ (a = 3 ∧ b = 1) := .rfl

private instance : DecidableRel fig2Quot.Adj := fun a b ↦
  inferInstanceAs (Decidable (
    (a = 0 ∧ (b = 2 ∨ b = 3)) ∨ (a = 2 ∧ b = 1) ∨ (a = 1 ∧ b = 3) ∨ (a = 3 ∧ b = 1)))

private def fig2Cls : Fin 8 → Fin 4
  | 0 => 0 | 1 => 1 | 2 => 1 | 3 => 1 | 4 => 3 | 5 => 3 | 6 => 3 | 7 => 2

private lemma isTwoQBMG_fig2Quot : IsTwoQBMG fig2Quot {0, 1} {2, 3} := by
  have hbip : fig2Quot.IsBipartiteWith {0, 1} {2, 3} :=
    { disjoint := Set.disjoint_left.mpr fun v h1 h2 ↦ by fin_cases v <;> simp_all
      union_eq := by ext v; fin_cases v <;> simp
      mem_of_adj := fun u v hadj ↦ by
        rcases hadj with ⟨rfl, rfl | rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp }
  refine ⟨hbip, hbip.isLoopless, ?_, ?_, hasN3_iff_adj.mpr ?_⟩
  · intro u v w t hut hvw htw
    rcases hut with ⟨rfl, rfl | rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      rcases htw with ⟨h1, rfl | rfl⟩ | ⟨h1, rfl⟩ | ⟨h1, rfl⟩ | ⟨h1, rfl⟩ <;>
      first | exact absurd h1 (by decide) |
        (rcases hvw with ⟨rfl, h2 | h2⟩ | ⟨rfl, h2⟩ | ⟨rfl, h2⟩ | ⟨rfl, h2⟩ <;>
          first | exact absurd h2 (by decide) | decide)
  · intro u v w t huv hvw hwt
    rcases huv with ⟨rfl, rfl | rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      rcases hvw with ⟨h1, rfl | rfl⟩ | ⟨h1, rfl⟩ | ⟨h1, rfl⟩ | ⟨h1, rfl⟩ <;>
      first | exact absurd h1 (by decide) |
        (rcases hwt with ⟨h2, rfl | rfl⟩ | ⟨h2, rfl⟩ | ⟨h2, rfl⟩ | ⟨h2, rfl⟩ <;>
          first | exact absurd h2 (by decide) | decide)
  · intro u v w huw hvw
    rcases huw with ⟨rfl, rfl | rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      rcases hvw with ⟨rfl, h1 | h1⟩ | ⟨rfl, h1⟩ | ⟨rfl, h1⟩ | ⟨rfl, h1⟩ <;>
      first | exact absurd h1 (by decide) | exact .inl (fun _ h ↦ h) |
        (left; intro x hx; fin_cases x <;> first | exact absurd hx (by decide) | decide) |
        (right; intro x hx; fin_cases x <;> first | exact absurd hx (by decide) | decide)

/-- `fig2Digraph` is bipartite, fails `(N2)` (`¬ Adj 1 5`), has `|Aut_I| = 3`, and its
`Aut_I`-quotient is a 2-qBMG. -/
theorem fig2Digraph_counterexample :
    fig2Digraph.IsBipartiteWith {0, 1, 2, 3} {4, 5, 6, 7} ∧
    ¬ fig2Digraph.Adj 1 5 ∧ ¬ HasN2 fig2Digraph ∧
    Nat.card (fig2Digraph.colorPreservingAut {0, 1, 2, 3}) = 3 ∧
    IsTwoQBMG (fig2Digraph.orbitQuotient (fig2Digraph.colorPreservingAut {0, 1, 2, 3}))
      (fig2Digraph.orbitQuotientHom
        (fig2Digraph.colorPreservingAut {0, 1, 2, 3}) '' {0, 1, 2, 3})
      (fig2Digraph.orbitQuotientHom (fig2Digraph.colorPreservingAut {0, 1, 2, 3}) ''
        {4, 5, 6, 7}) := by
  have hbip : fig2Digraph.IsBipartiteWith {0, 1, 2, 3} {4, 5, 6, 7} :=
    { disjoint := Set.disjoint_left.mpr fun v h1 h2 ↦ by fin_cases v <;> simp_all
      union_eq := by ext v; fin_cases v <;> simp
      mem_of_adj := fun u v hadj ↦ by
        rcases hadj with ⟨rfl, hv⟩ | ⟨rfl, hv⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
          ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · rcases hv with rfl | rfl | rfl | rfl <;> simp
        · rcases hv with rfl | rfl | rfl <;> simp
        all_goals simp }
  let σ : fig2Digraph.colorPreservingAut {0, 1, 2, 3} :=
    ⟨⟨fig2Cycle, fun {u v} ↦ by revert u v; decide⟩, fun v ↦ by fin_cases v <;> decide⟩
  have huniqU : ∀ {u v₁ v₂ : Fin 8}, u ≠ 0 → u ∈ ({0, 1, 2, 3} : Set (Fin 8)) →
      fig2Digraph.Adj u v₁ → fig2Digraph.Adj u v₂ → v₁ = v₂ := fun {u v₁ v₂} hne hu h1 h2 ↦ by
    rcases h1 with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
      ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp_all
  have huniqW : ∀ {w v₁ v₂ : Fin 8}, w ≠ 7 → w ∈ ({4, 5, 6, 7} : Set (Fin 8)) →
      fig2Digraph.Adj w v₁ → fig2Digraph.Adj w v₂ → v₁ = v₂ := fun {w v₁ v₂} hne hw h1 h2 ↦ by
    rcases h1 with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
      ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp_all
  have hg0 : ∀ g : fig2Digraph.colorPreservingAut {0, 1, 2, 3}, g.1 0 = 0 := fun g ↦ by
    by_contra hne
    exact absurd (huniqU hne ((g.2 0).mpr (by simp))
      (g.1.map_rel_iff.mpr (by decide : fig2Digraph.Adj 0 4))
      (g.1.map_rel_iff.mpr (by decide : fig2Digraph.Adj 0 5))) (g.1.injective.ne (by decide))
  have hg7 : ∀ g : fig2Digraph.colorPreservingAut {0, 1, 2, 3}, g.1 7 = 7 := fun g ↦ by
    by_contra hne
    have hmem7 : g.1 7 ∈ ({4, 5, 6, 7} : Set (Fin 8)) :=
      (hbip.mem_colorPreservingAut_iff_right.mp g.2 7).mpr (by simp)
    exact absurd (huniqW hne hmem7
      (g.1.map_rel_iff.mpr (by decide : fig2Digraph.Adj 7 1))
      (g.1.map_rel_iff.mpr (by decide : fig2Digraph.Adj 7 2))) (g.1.injective.ne (by decide))
  have hadj1 : ∀ y : Fin 8, fig2Digraph.Adj 1 y → y = 4 := fun y ↦ by fin_cases y <;> decide
  have hadj4 : ∀ y : Fin 8, fig2Digraph.Adj 4 y → y = 2 := fun y ↦ by fin_cases y <;> decide
  have hadj2 : ∀ y : Fin 8, fig2Digraph.Adj 2 y → y = 5 := fun y ↦ by fin_cases y <;> decide
  have hadj5 : ∀ y : Fin 8, fig2Digraph.Adj 5 y → y = 3 := fun y ↦ by fin_cases y <;> decide
  have hadj3 : ∀ y : Fin 8, fig2Digraph.Adj 3 y → y = 6 := fun y ↦ by fin_cases y <;> decide
  have hfix1 : ∀ g : fig2Digraph.colorPreservingAut {0, 1, 2, 3}, g.1 1 = 1 → g = 1 := by
    intro g hg1
    have hg4 : g.1 4 = 4 := hadj1 _ (by simpa [hg1] using g.1.map_rel_iff.mpr (by decide :
      fig2Digraph.Adj 1 4))
    have hg2 : g.1 2 = 2 := hadj4 _ (by simpa [hg4] using g.1.map_rel_iff.mpr (by decide :
      fig2Digraph.Adj 4 2))
    have hg5 : g.1 5 = 5 := hadj2 _ (by simpa [hg2] using g.1.map_rel_iff.mpr (by decide :
      fig2Digraph.Adj 2 5))
    have hg3 : g.1 3 = 3 := hadj5 _ (by simpa [hg5] using g.1.map_rel_iff.mpr (by decide :
      fig2Digraph.Adj 5 3))
    have hg6 : g.1 6 = 6 := hadj3 _ (by simpa [hg3] using g.1.map_rel_iff.mpr (by decide :
      fig2Digraph.Adj 3 6))
    ext v; fin_cases v <;> simp [hg0 g, hg1, hg2, hg3, hg4, hg5, hg6, hg7 g]
  have hall : ∀ g : fig2Digraph.colorPreservingAut {0, 1, 2, 3}, g = 1 ∨ g = σ ∨ g = σ ^ 2 := by
    intro g
    have hmem1 : g.1 1 ∈ ({0, 1, 2, 3} : Set (Fin 8)) := (g.2 1).mpr (by simp)
    have hne0 : g.1 1 ≠ 0 := fun h ↦ absurd (g.1.injective (h.trans (hg0 g).symm)) (by decide)
    rcases hmem1 with h | h | h | h
    · exact (hne0 h).elim
    · exact .inl (hfix1 g h)
    · right; left
      have hcy : fig2Cycle.symm 2 = 1 := by decide
      have hσ1 : (σ⁻¹ * g).1 1 = 1 := by change σ⁻¹.1 (g.1 1) = 1; rw [h]; exact hcy
      exact (inv_mul_eq_one.mp (hfix1 (σ⁻¹ * g) hσ1)).symm
    · right; right
      have hcy2 : fig2Cycle.symm (fig2Cycle.symm 3) = 1 := by decide
      have hσ2 : ((σ ^ 2)⁻¹ * g).1 1 = 1 := by
        change ((σ ^ 2)⁻¹).1 (g.1 1) = 1
        rw [h, pow_two, mul_inv_rev, Subgroup.coe_mul, RelIso.mul_apply]; exact hcy2
      exact (inv_mul_eq_one.mp (hfix1 ((σ ^ 2)⁻¹ * g) hσ2)).symm
  have hcard3 : Nat.card (fig2Digraph.colorPreservingAut {0, 1, 2, 3}) = 3 := by
    have hpow0 : (σ ^ 0 : fig2Digraph.colorPreservingAut {0, 1, 2, 3}).1 1 = 1 := by decide
    have hpow1 : (σ ^ 1 : fig2Digraph.colorPreservingAut {0, 1, 2, 3}).1 1 = 2 := by decide
    have hpow2 : (σ ^ 2 : fig2Digraph.colorPreservingAut {0, 1, 2, 3}).1 1 = 3 := by decide
    have hbij : Function.Bijective (fun i : Fin 3 ↦ σ ^ i.val) := by
      refine ⟨fun a b h ↦ ?_, fun g ↦ ?_⟩
      · have hv := congrArg (fun x : fig2Digraph.colorPreservingAut {0, 1, 2, 3} ↦ x.1 1) h
        fin_cases a <;> fin_cases b <;> dsimp only at hv <;>
          simp only [hpow0, hpow1, hpow2] at hv <;>
          first | rfl | exact absurd hv (by decide)
      · rcases hall g with rfl | rfl | rfl
        · exact ⟨0, by simp⟩
        · exact ⟨1, by simp⟩
        · exact ⟨2, rfl⟩
    rw [Nat.card_congr (Equiv.ofBijective _ hbij).symm, Nat.card_eq_fintype_card, Fintype.card_fin]
  have hcase : ∀ u v : Fin 8, fig2Cls u = fig2Cls v →
      u = v ∨ fig2Cycle v = u ∨ fig2Cycle (fig2Cycle v) = u := by decide
  have hcls_eq : ∀ u v : Fin 8,
      MulAction.orbitRel (fig2Digraph.colorPreservingAut {0, 1, 2, 3}) (Fin 8) u v ↔
        fig2Cls u = fig2Cls v := fun u v ↦ by
    constructor
    · rintro ⟨g, rfl⟩; rcases hall g with rfl | rfl | rfl <;> fin_cases v <;> rfl
    · intro h; rcases hcase u v h with rfl | rfl | rfl
      · exact ⟨1, rfl⟩
      · exact ⟨σ, rfl⟩
      · exact ⟨σ ^ 2, rfl⟩
  have hquot_adj : ∀ u v : Fin 8,
      fig2Quot.Adj (fig2Cls u) (fig2Cls v) ↔
        fig2Digraph.Adj u v ∨ fig2Digraph.Adj u (fig2Cycle v) ∨
          fig2Digraph.Adj u (fig2Cycle (fig2Cycle v)) := by decide
  let G₂ := fig2Digraph.colorPreservingAut {0, 1, 2, 3}
  let iso : (fig2Digraph.orbitQuotient G₂).Iso fig2Quot :=
    { toFun := Quotient.lift fig2Cls fun u v h ↦ (hcls_eq u v).mp h
      invFun := fun i ↦ match i with | 0 => ⟦0⟧ | 1 => ⟦1⟧ | 2 => ⟦7⟧ | 3 => ⟦4⟧
      left_inv := fun q ↦ Quotient.inductionOn' q fun v ↦ by
        fin_cases v <;> exact Quotient.sound ((hcls_eq _ _).mpr rfl)
      right_inv := fun i ↦ by fin_cases i <;> rfl
      map_rel_iff' := fun {a b} ↦ Quotient.inductionOn₂' a b fun u v ↦ by
        change fig2Quot.Adj (fig2Cls u) (fig2Cls v) ↔
          (fig2Digraph.orbitQuotient G₂).Adj ⟦u⟧ ⟦v⟧
        rw [orbitQuotient_adj_mk, hquot_adj]; constructor
        · rintro (h | h | h)
          · exact ⟨1, by simpa using h⟩
          · exact ⟨σ, by simpa [Subgroup.smul_def, RelIso.smul_def, σ] using h⟩
          · exact ⟨σ ^ 2, by simpa [Subgroup.smul_def, RelIso.smul_def, pow_two, σ] using h⟩
        · rintro ⟨g, hadj⟩
          rcases hall g with rfl | rfl | rfl
          · exact .inl (by simpa using hadj)
          · exact .inr (.inl (by simpa [Subgroup.smul_def, RelIso.smul_def, σ] using hadj))
          · exact .inr (.inr (by simpa [Subgroup.smul_def, RelIso.smul_def, pow_two, σ] using
              hadj)) }
  have himg_U : iso '' (fig2Digraph.orbitQuotientHom G₂ '' {0, 1, 2, 3}) = {0, 1} := by
    ext i; fin_cases i <;> simp [iso, fig2Cls]
  have himg_W : iso '' (fig2Digraph.orbitQuotientHom G₂ '' {4, 5, 6, 7}) = {2, 3} := by
    ext i; fin_cases i <;> simp [iso, fig2Cls]
  have hQ_iso : IsTwoQBMG (fig2Digraph.orbitQuotient G₂)
      (fig2Digraph.orbitQuotientHom G₂ '' {0, 1, 2, 3})
      (fig2Digraph.orbitQuotientHom G₂ '' {4, 5, 6, 7}) :=
    (isTwoQBMG_iff_of_iso iso).mpr (by rw [himg_U, himg_W]; exact isTwoQBMG_fig2Quot)
  refine ⟨hbip, by decide, fun h2 ↦ ?_, hcard3, hQ_iso⟩
  exact absurd (h2 (by decide : fig2Digraph.Adj 1 4) (by decide : fig2Digraph.Adj 4 2)
    (by decide : fig2Digraph.Adj 2 5)) (by decide)

end Figure2

/-! ### 3. Figure 3 Rigidity Erratum (`figura9`) -/

section Figure3

/-- Orbit-projection map `Fin 8 → Fin 4` sending `{0} ↦ 0`, `{1, 2, 3} ↦ 1`, `{7} ↦ 2`, and
`{4, 5, 6} ↦ 3` for the 8-vertex Figure 3 digraph (`L211-214`). -/
def fig3Cls : Fin 8 → Fin 4
  | 0 => 0 | 1 => 1 | 2 => 1 | 3 => 1 | 4 => 3 | 5 => 3 | 6 => 3 | 7 => 2

/-- Quotient digraph literally drawn and specified in Figure 3 (`L214`):
`{o₁o₂, o₁o₄, o₃o₂, o₄o₃}` on `{0, 1}` and `{2, 3}`. -/
def fig3CaptionQuot : Digraph (Fin 4) where
  Adj a b := (a = 0 ∧ b = 2) ∨ (a = 0 ∧ b = 3) ∨ (a = 1 ∧ b = 2) ∨ (a = 3 ∧ b = 1)

private instance : DecidableRel fig3CaptionQuot.Adj := fun a b ↦
  inferInstanceAs (Decidable (
    (a = 0 ∧ b = 2) ∨ (a = 0 ∧ b = 3) ∨ (a = 1 ∧ b = 2) ∨ (a = 3 ∧ b = 1)))

/-- Exact drawn Figure 3 digraph (`figura9`, `L214`): blow-up of `fig3CaptionQuot` with orbits
`{0}`, `{1,2,3}`, `{4,5,6}`, `{7}` (`0 → {4,5,6,7}`, `{1,2,3} → 7`, `{4,5,6} → {1,2,3}`). -/
def fig3CaptionDigraph : Digraph (Fin 8) where
  Adj u v := fig3CaptionQuot.Adj (fig3Cls u) (fig3Cls v)

private instance : DecidableRel fig3CaptionDigraph.Adj := fun u v ↦
  inferInstanceAs (Decidable (fig3CaptionQuot.Adj (fig3Cls u) (fig3Cls v)))

/-- **Erratum witness for Figure 3 (`L214`)**: the exact drawn Figure 3 digraph
`fig3CaptionDigraph` is a 2-qBMG with `|Aut_I| = 36` and exact `Aut_I`-orbits `{0}`, `{1,2,3}`,
`{4,5,6}`, `{7}` whose `Aut_I`-quotient is isomorphic to `fig3CaptionQuot` (`{o₁o₂, o₁o₄,
o₃o₂, o₄o₃}`), yet both `Aut(D / Aut_I(D))` and `Aut_I(D / Aut_I(D))` are trivial (order `1`).
Moreover, no connected `4`-vertex bipartite 2-qBMG separating `0` from `1` and `2` from `3` has
a nontrivial color-preserving automorphism. -/
theorem fig3Caption_trivial_quotient_aut :
    let G₃ := fig3CaptionDigraph.colorPreservingAut {0, 1, 2, 3}
    IsTwoQBMG fig3CaptionQuot {0, 1} {2, 3} ∧
    IsTwoQBMG fig3CaptionDigraph {0, 1, 2, 3} {4, 5, 6, 7} ∧
    Nat.card G₃ = 36 ∧
    (∀ u v : Fin 8, MulAction.orbitRel G₃ (Fin 8) u v ↔ fig3Cls u = fig3Cls v) ∧
    Nonempty ((fig3CaptionDigraph.orbitQuotient G₃).Iso fig3CaptionQuot) ∧
    Subsingleton (fig3CaptionQuot.Iso fig3CaptionQuot) ∧
    Subsingleton (fig3CaptionQuot.colorPreservingAut {0, 1}) ∧
    Subsingleton ((fig3CaptionDigraph.orbitQuotient G₃).Iso
      (fig3CaptionDigraph.orbitQuotient G₃)) ∧
    Subsingleton ((fig3CaptionDigraph.orbitQuotient G₃).colorPreservingAut
      (fig3CaptionDigraph.orbitQuotientHom G₃ '' {0, 1, 2, 3})) ∧
    ∀ Q : Digraph (Fin 4),
      Q.IsBipartiteWith {0, 1} {2, 3} → HasN1 Q → HasN2 Q → HasN3 Q →
        Q.toSimpleGraphInclusive.Connected →
        ¬ Q.SameNeighbor 0 1 → ¬ Q.SameNeighbor 2 3 →
        Subsingleton (Q.colorPreservingAut {0, 1}) := by
  intro G₃
  have hQ : IsTwoQBMG fig3CaptionQuot {0, 1} {2, 3} := by
    refine ⟨⟨Set.disjoint_left.mpr fun v h1 h2 ↦ by revert v h1 h2; decide,
      by ext v; fin_cases v <;> simp, fun u v h ↦ by
        rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp⟩,
      fun v h ↦ by fin_cases v <;> revert h <;> decide,
      fun u v w t hut hvw htw ↦ by revert u v w t hut hvw htw; decide,
      fun u v w t huv hvw hwt ↦ by revert u v w t huv hvw hwt; decide,
      hasN3_iff_adj.mpr fun u v w huw hvw ↦ by
        have h01 : ∀ x : Fin 4, fig3CaptionQuot.Adj 1 x → fig3CaptionQuot.Adj 0 x := by decide
        fin_cases u <;> fin_cases v <;> fin_cases w <;>
          first | exact absurd huw (by decide) | exact absurd hvw (by decide) |
            exact .inl (fun _ h ↦ h) | exact .inr h01 | exact .inl h01⟩
  have hD : IsTwoQBMG fig3CaptionDigraph {0, 1, 2, 3} {4, 5, 6, 7} := by
    have hbip : fig3CaptionDigraph.IsBipartiteWith {0, 1, 2, 3} {4, 5, 6, 7} :=
      ⟨Set.disjoint_left.mpr fun v h1 h2 ↦ by revert v h1 h2; decide,
        by ext v; fin_cases v <;> simp, fun u v hadj ↦ by revert u v hadj; decide⟩
    refine ⟨hbip, hbip.isLoopless, ?_, ?_, hasN3_iff_adj.mpr ?_⟩
    · intro u v w t hut hvw htw
      rcases hQ.hasN1 hut hvw htw with h | h
      · exact .inl h
      · exact .inr h
    · exact fun u v w t huv hvw hwt ↦ hQ.hasN2 huv hvw hwt
    · intro u v w huw hvw
      rcases (hasN3_iff_adj.mp hQ.hasN3) huw hvw with hsub | hsub
      · exact .inl fun x hx ↦ hsub (fig3Cls x) hx
      · exact .inr fun x hx ↦ hsub (fig3Cls x) hx
  have hadj_iff : ∀ u v : Fin 8,
      fig3CaptionDigraph.Adj u v ↔ fig3CaptionQuot.Adj (fig3Cls u) (fig3Cls v) :=
    fun _ _ ↦ .rfl
  have hout123 : ∀ k ∈ ({1, 2, 3} : Set (Fin 8)),
      ∀ y : Fin 8, fig3CaptionDigraph.Adj k y → y = 7 := by
    intro k hk y hy
    rcases hk with rfl | rfl | rfl <;> fin_cases y <;> revert hy <;> decide
  have hfix0 : ∀ g : G₃, g.1 0 = 0 := fun g ↦ by
    rcases (g.2 0).mpr (by simp) with h | h | h | h
    · exact h
    · exact absurd
        ((hout123 1 (by simp) _ (h ▸ g.1.map_rel_iff.mpr (by decide :
            fig3CaptionDigraph.Adj 0 4))).trans
          (hout123 1 (by simp) _ (h ▸ g.1.map_rel_iff.mpr (by decide :
            fig3CaptionDigraph.Adj 0 5))).symm)
        (g.1.injective.ne (by decide))
    · exact absurd
        ((hout123 2 (by simp) _ (h ▸ g.1.map_rel_iff.mpr (by decide :
            fig3CaptionDigraph.Adj 0 4))).trans
          (hout123 2 (by simp) _ (h ▸ g.1.map_rel_iff.mpr (by decide :
            fig3CaptionDigraph.Adj 0 5))).symm)
        (g.1.injective.ne (by decide))
    · exact absurd
        ((hout123 3 (by simp) _ (h ▸ g.1.map_rel_iff.mpr (by decide :
            fig3CaptionDigraph.Adj 0 4))).trans
          (hout123 3 (by simp) _ (h ▸ g.1.map_rel_iff.mpr (by decide :
            fig3CaptionDigraph.Adj 0 5))).symm)
        (g.1.injective.ne (by decide))
  have hfix7 : ∀ g : G₃, g.1 7 = 7 := fun g ↦ by
    have h1mem : g.1 1 ∈ ({1, 2, 3} : Set (Fin 8)) := by
      rcases (g.2 1).mpr (by simp) with h | h | h | h
      · exact absurd (h.trans (hfix0 g).symm) (g.1.injective.ne (by decide))
      · exact .inl h
      · exact .inr (.inl h)
      · exact .inr (.inr h)
    exact hout123 (g.1 1) h1mem (g.1 7)
      (g.1.map_rel_iff.mpr (by decide : fig3CaptionDigraph.Adj 1 7))
  let U₁ : Finset (Fin 8) := {1, 2, 3}
  let W₁ : Finset (Fin 8) := {4, 5, 6}
  have hdisjUW : Disjoint U₁ W₁ := by decide
  have hclsU : ∀ x ∈ U₁, fig3Cls x = 1 := fun x hx ↦ by revert x hx; decide
  have hclsW : ∀ x ∈ W₁, fig3Cls x = 3 := fun x hx ↦ by revert x hx; decide
  let mkFun (a : Equiv.Perm U₁) (b : Equiv.Perm W₁) (x : Fin 8) : Fin 8 :=
    if hxU : x ∈ U₁ then (a ⟨x, hxU⟩).1
    else if hxW : x ∈ W₁ then (b ⟨x, hxW⟩).1 else x
  have mkFun_U (a : Equiv.Perm U₁) (b : Equiv.Perm W₁) {x : Fin 8} (hx : x ∈ U₁) :
      mkFun a b x = (a ⟨x, hx⟩).1 := dite_eq_left_of_eq_true (eq_true hx)
  have mkFun_W' (a : Equiv.Perm U₁) (b : Equiv.Perm W₁) {x : Fin 8} (hx : x ∈ W₁) :
      mkFun a b x = (b ⟨x, hx⟩).1 := by
    have hnotU : x ∉ U₁ := Finset.disjoint_right.mp hdisjUW hx
    simp only [mkFun, hnotU, ↓reduceDIte, hx]
  have mkFun_other (a : Equiv.Perm U₁) (b : Equiv.Perm W₁) {x : Fin 8}
      (hxU : x ∉ U₁) (hxW : x ∉ W₁) : mkFun a b x = x := by
    simp only [mkFun, hxU, hxW, ↓reduceDIte]
  let mkAut (pq : Equiv.Perm U₁ × Equiv.Perm W₁) : G₃ :=
    have hleft (a : Equiv.Perm U₁) (b : Equiv.Perm W₁) (x : Fin 8) :
        mkFun a⁻¹ b⁻¹ (mkFun a b x) = x := by
      by_cases hxU : x ∈ U₁
      · rw [mkFun_U a b hxU, mkFun_U a⁻¹ b⁻¹ (a ⟨x, hxU⟩).2]; simp
      · by_cases hxW : x ∈ W₁
        · rw [mkFun_W' a b hxW, mkFun_W' a⁻¹ b⁻¹ (b ⟨x, hxW⟩).2]; simp
        · rw [mkFun_other a b hxU hxW, mkFun_other a⁻¹ b⁻¹ hxU hxW]
    let f : Equiv.Perm (Fin 8) :=
      { toFun := mkFun pq.1 pq.2, invFun := mkFun pq.1⁻¹ pq.2⁻¹
        left_inv := hleft pq.1 pq.2, right_inv := hleft pq.1⁻¹ pq.2⁻¹ }
    have hcls : ∀ x : Fin 8, fig3Cls (f x) = fig3Cls x := fun x ↦ by
      by_cases hxU : x ∈ U₁
      · change fig3Cls (mkFun pq.1 pq.2 x) = fig3Cls x
        rw [mkFun_U _ _ hxU, hclsU _ (pq.1 ⟨x, hxU⟩).2, hclsU x hxU]
      · by_cases hxW : x ∈ W₁
        · change fig3Cls (mkFun pq.1 pq.2 x) = fig3Cls x
          rw [mkFun_W' _ _ hxW, hclsW _ (pq.2 ⟨x, hxW⟩).2, hclsW x hxW]
        · change fig3Cls (mkFun pq.1 pq.2 x) = fig3Cls x
          rw [mkFun_other _ _ hxU hxW]
    have hmemU : ∀ x ∈ U₁, x ∈ ({0, 1, 2, 3} : Set (Fin 8)) := by decide
    have hmemW : ∀ x ∈ W₁, x ∉ ({0, 1, 2, 3} : Set (Fin 8)) := by decide
    ⟨⟨f, fun {u v} ↦ by rw [hadj_iff, hadj_iff, hcls u, hcls v]⟩, fun v ↦ by
      by_cases hvU : v ∈ U₁
      · change mkFun pq.1 pq.2 v ∈ _ ↔ _
        rw [mkFun_U _ _ hvU]
        exact iff_of_true (hmemU _ (pq.1 ⟨v, hvU⟩).2) (hmemU _ hvU)
      · by_cases hvW : v ∈ W₁
        · change mkFun pq.1 pq.2 v ∈ _ ↔ _
          rw [mkFun_W' _ _ hvW]
          exact iff_of_false (hmemW _ (pq.2 ⟨v, hvW⟩).2) (hmemW _ hvW)
        · change mkFun pq.1 pq.2 v ∈ _ ↔ _
          rw [mkFun_other _ _ hvU hvW]⟩
  have hgU₁ : ∀ (g : G₃) (x : Fin 8), g.1 x ∈ U₁ ↔ x ∈ U₁ := fun g x ↦ by
    have hmem := g.2 x
    have h0 : g.1 x ≠ 0 ↔ x ≠ 0 := not_congr
      ⟨fun hx ↦ g.1.injective (hx.trans (hfix0 g).symm), fun hx ↦ hx ▸ hfix0 g⟩
    have hunion : ({0, 1, 2, 3} : Set (Fin 8)) = insert 0 (U₁ : Set (Fin 8)) := by
      ext y; fin_cases y <;> decide
    have hnot0 : ∀ y ∈ U₁, y ≠ 0 := by decide
    rw [hunion, Set.mem_insert_iff, Set.mem_insert_iff] at hmem
    exact ⟨fun hgx ↦ (hmem.mp (.inr hgx)).resolve_left (h0.mp (hnot0 _ hgx)),
      fun hx ↦ (hmem.mpr (.inr hx)).resolve_left (h0.mpr (hnot0 _ hx))⟩
  have hgW₁ : ∀ (g : G₃) (x : Fin 8), g.1 x ∈ W₁ ↔ x ∈ W₁ := fun g x ↦ by
    have hmem := hD.isBipartiteWith.mem_colorPreservingAut_iff_right.mp g.2 x
    have h7 : g.1 x ≠ 7 ↔ x ≠ 7 := not_congr
      ⟨fun hx ↦ g.1.injective (hx.trans (hfix7 g).symm), fun hx ↦ hx ▸ hfix7 g⟩
    have hunion : ({4, 5, 6, 7} : Set (Fin 8)) = insert 7 (W₁ : Set (Fin 8)) := by
      ext y; fin_cases y <;> decide
    have hnot7 : ∀ y ∈ W₁, y ≠ 7 := by decide
    rw [hunion, Set.mem_insert_iff, Set.mem_insert_iff] at hmem
    exact ⟨fun hgx ↦ (hmem.mp (.inr hgx)).resolve_left (h7.mp (hnot7 _ hgx)),
      fun hx ↦ (hmem.mpr (.inr hx)).resolve_left (h7.mpr (hnot7 _ hx))⟩
  let eqv : G₃ ≃ Equiv.Perm U₁ × Equiv.Perm W₁ :=
    { toFun := fun g ↦
        (Equiv.Perm.subtypePerm g.1.toEquiv (hgU₁ g),
          Equiv.Perm.subtypePerm g.1.toEquiv (hgW₁ g))
      invFun := mkAut
      left_inv := fun g ↦ Subtype.ext (RelIso.ext fun x ↦ by
        let a : Equiv.Perm U₁ := Equiv.Perm.subtypePerm g.1.toEquiv (hgU₁ g)
        let b : Equiv.Perm W₁ := Equiv.Perm.subtypePerm g.1.toEquiv (hgW₁ g)
        change mkFun a b x = g.1 x
        by_cases hxU : x ∈ U₁
        · rw [mkFun_U a b hxU]; rfl
        · by_cases hxW : x ∈ W₁
          · rw [mkFun_W' a b hxW]; rfl
          · have h07 : x = 0 ∨ x = 7 := by revert x hxU hxW; decide
            rw [mkFun_other a b hxU hxW]
            rcases h07 with rfl | rfl
            · exact (hfix0 g).symm
            · exact (hfix7 g).symm)
      right_inv := fun pq ↦ Prod.ext
        (Equiv.ext fun ⟨x, hx⟩ ↦ Subtype.ext (mkFun_U pq.1 pq.2 hx))
        (Equiv.ext fun ⟨x, hx⟩ ↦ Subtype.ext (mkFun_W' pq.1 pq.2 hx)) }
  have hcard36 : Nat.card G₃ = 36 := by
    rw [Nat.card_congr eqv, Nat.card_prod, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card,
      Fintype.card_perm, Fintype.card_perm, (by decide : Fintype.card U₁ = 3),
      (by decide : Fintype.card W₁ = 3)]
    decide
  have hcase3 : ∀ u v : Fin 8, fig3Cls u = fig3Cls v →
      u = v ∨ (u ∈ U₁ ∧ v ∈ U₁) ∨ (u ∈ W₁ ∧ v ∈ W₁) := by decide
  have hcls_eq : ∀ u v : Fin 8, MulAction.orbitRel G₃ (Fin 8) u v ↔ fig3Cls u = fig3Cls v :=
    fun u v ↦ by
    constructor
    · rintro ⟨g, hg⟩; rw [← hg]; fin_cases v
      · change fig3Cls (g.1 0) = fig3Cls 0; rw [hfix0 g]
      · exact hclsU _ ((hgU₁ g 1).mpr (by decide))
      · exact hclsU _ ((hgU₁ g 2).mpr (by decide))
      · exact hclsU _ ((hgU₁ g 3).mpr (by decide))
      · exact hclsW _ ((hgW₁ g 4).mpr (by decide))
      · exact hclsW _ ((hgW₁ g 5).mpr (by decide))
      · exact hclsW _ ((hgW₁ g 6).mpr (by decide))
      · change fig3Cls (g.1 7) = fig3Cls 7; rw [hfix7 g]
    · intro h; rcases hcase3 u v h with rfl | ⟨hu, hv⟩ | ⟨hu, hv⟩
      · exact ⟨1, rfl⟩
      · refine ⟨mkAut (Equiv.swap ⟨v, hv⟩ ⟨u, hu⟩, 1), ?_⟩
        change mkFun _ _ v = u; rw [mkFun_U _ _ hv]; simp
      · refine ⟨mkAut (1, Equiv.swap ⟨v, hv⟩ ⟨u, hu⟩), ?_⟩
        change mkFun _ _ v = u; rw [mkFun_W' _ _ hv]; simp
  let iso : (fig3CaptionDigraph.orbitQuotient G₃).Iso fig3CaptionQuot :=
    { toFun := Quotient.lift fig3Cls fun u v h ↦ (hcls_eq u v).mp h
      invFun := fun i ↦ match i with | 0 => ⟦0⟧ | 1 => ⟦1⟧ | 2 => ⟦7⟧ | 3 => ⟦4⟧
      left_inv := fun q ↦ Quotient.inductionOn' q fun v ↦ by
        fin_cases v <;> exact Quotient.sound ((hcls_eq _ _).mpr rfl)
      right_inv := fun i ↦ by fin_cases i <;> rfl
      map_rel_iff' := fun {a b} ↦ Quotient.inductionOn₂' a b fun u v ↦ by
        change fig3CaptionQuot.Adj (fig3Cls u) (fig3Cls v) ↔
          (fig3CaptionDigraph.orbitQuotient G₃).Adj ⟦u⟧ ⟦v⟧
        rw [orbitQuotient_adj_mk]
        exact ⟨fun h ↦ ⟨1, (hadj_iff u v).mpr h⟩, fun ⟨g, hg⟩ ↦ by
          have hcl := (hcls_eq _ v).mp ⟨g, rfl⟩
          change fig3Cls (g.1 v) = fig3Cls v at hcl
          have hg' : fig3CaptionQuot.Adj (fig3Cls u) (fig3Cls (g.1 v)) := (hadj_iff _ _).mp hg
          rwa [hcl] at hg'⟩ }
  have hsubCapIso : Subsingleton (fig3CaptionQuot.Iso fig3CaptionQuot) := by
    refine ⟨fun a b ↦ RelIso.ext fun x ↦ ?_⟩
    have hfix : ∀ σ : fig3CaptionQuot.Iso fig3CaptionQuot, ∀ v : Fin 4, σ v = v := fun σ v ↦ by
      have hout0 : ∀ a b c : Fin 4, b ≠ c →
          fig3CaptionQuot.Adj a b → fig3CaptionQuot.Adj a c → a = 0 := by decide
      have hin2 : ∀ a b c : Fin 4, a ≠ b →
          fig3CaptionQuot.Adj a c → fig3CaptionQuot.Adj b c → c = 2 := by decide
      have h0 : σ 0 = 0 := hout0 _ _ _ (σ.injective.ne (by decide))
        (σ.map_rel_iff.mpr (by decide : fig3CaptionQuot.Adj 0 2))
        (σ.map_rel_iff.mpr (by decide : fig3CaptionQuot.Adj 0 3))
      have h2 : σ 2 = 2 := hin2 _ _ _ (σ.injective.ne (by decide))
        (σ.map_rel_iff.mpr (by decide : fig3CaptionQuot.Adj 0 2))
        (σ.map_rel_iff.mpr (by decide : fig3CaptionQuot.Adj 1 2))
      have h3 : σ 3 = 3 := by
        have h03 : fig3CaptionQuot.Adj 0 (σ 3) := by
          simpa [h0] using σ.map_rel_iff.mpr (by decide : fig3CaptionQuot.Adj 0 3)
        have hne2 : σ 3 ≠ 2 := h2 ▸ σ.injective.ne (by decide)
        generalize hy : σ 3 = y at h03 hne2
        fin_cases y <;> revert h03 hne2 <;> decide
      have h1 : σ 1 = 1 := by
        have h31 : fig3CaptionQuot.Adj 3 (σ 1) := by
          simpa [h3] using σ.map_rel_iff.mpr (by decide : fig3CaptionQuot.Adj 3 1)
        generalize hy : σ 1 = y at h31
        fin_cases y <;> revert h31 <;> decide
      fin_cases v <;> simp [h0, h1, h2, h3]
    exact (hfix a x).trans (hfix b x).symm
  have hsubCap : Subsingleton (fig3CaptionQuot.colorPreservingAut {0, 1}) :=
    ⟨fun a b ↦ Subtype.ext (Subsingleton.elim a.1 b.1)⟩
  have hsubQuotIso : Subsingleton ((fig3CaptionDigraph.orbitQuotient G₃).Iso
      (fig3CaptionDigraph.orbitQuotient G₃)) := by
    refine ⟨fun a b ↦ ?_⟩
    have hconj : (iso.symm.trans a).trans iso = (iso.symm.trans b).trans iso :=
      Subsingleton.elim _ _
    ext q
    have hq := congrArg (fun f : fig3CaptionQuot.Iso fig3CaptionQuot ↦ iso.symm (f (iso q))) hconj
    simpa [RelIso.trans_apply] using hq
  have hsubQuotCP : Subsingleton ((fig3CaptionDigraph.orbitQuotient G₃).colorPreservingAut
      (fig3CaptionDigraph.orbitQuotientHom G₃ '' {0, 1, 2, 3})) :=
    ⟨fun a b ↦ Subtype.ext (@Subsingleton.elim _ hsubQuotIso a.1 b.1)⟩
  refine ⟨hQ, hD, hcard36, hcls_eq, ⟨iso⟩, hsubCapIso, hsubCap, hsubQuotIso, hsubQuotCP,
    fun Q hbip hn1 hn2 hn3 hconn h01 h23 ↦ ⟨fun a b ↦ ?_⟩⟩
  have hQ_eq_bool : ∀ (g : Q.colorPreservingAut {0, 1}), ∀ x : Fin 4, g.1 x = x := by
    intro g x
    have hg01 : (g.1 0 = 0 ∧ g.1 1 = 1) ∨ (g.1 0 = 1 ∧ g.1 1 = 0) := by
      rcases (g.2 0).mpr (by simp) with h0 | h0 <;> rcases (g.2 1).mpr (by simp) with h1 | h1
      · exact absurd (h1.trans h0.symm) (g.1.injective.ne (by decide))
      · exact .inl ⟨h0, h1⟩
      · exact .inr ⟨h0, h1⟩
      · exact absurd (h1.trans h0.symm) (g.1.injective.ne (by decide))
    have hg23 : (g.1 2 = 2 ∧ g.1 3 = 3) ∨ (g.1 2 = 3 ∧ g.1 3 = 2) := by
      rcases (hbip.mem_colorPreservingAut_iff_right.mp g.2 2).mpr (by simp) with h2 | h2 <;>
        rcases (hbip.mem_colorPreservingAut_iff_right.mp g.2 3).mpr (by simp) with h3 | h3
      · exact absurd (h3.trans h2.symm) (g.1.injective.ne (by decide))
      · exact .inl ⟨h2, h3⟩
      · exact .inr ⟨h2, h3⟩
      · exact absurd (h3.trans h2.symm) (g.1.injective.ne (by decide))
    have hadj_iff : ∀ a b : Fin 4, Q.Adj a b ↔ Q.Adj (g.1 a) (g.1 b) := fun a b ↦
      g.1.map_rel_iff.symm
    rcases hg01 with ⟨h0, h1⟩ | ⟨h0, h1⟩ <;> rcases hg23 with ⟨h2, h3⟩ | ⟨h2, h3⟩
    · fin_cases x <;> simp [h0, h1, h2, h3]
    · exfalso; apply h23
      rw [sameNeighbor_iff, sameOutNeighbor_iff, sameInNeighbor_iff]
      refine ⟨fun w ↦ ?_, fun w ↦ ?_⟩ <;> fin_cases w
      · exact by simpa [h0, h2, h3] using hadj_iff 2 0
      · exact by simpa [h1, h2, h3] using hadj_iff 2 1
      · exact iff_of_false (hbip.not_adj_of_mem_right (by simp) (by simp))
          (hbip.not_adj_of_mem_right (by simp) (by simp))
      · exact iff_of_false (hbip.not_adj_of_mem_right (by simp) (by simp))
          (hbip.not_adj_of_mem_right (by simp) (by simp))
      · exact by simpa [h0, h2, h3] using hadj_iff 0 2
      · exact by simpa [h1, h2, h3] using hadj_iff 1 2
      · exact iff_of_false (hbip.not_adj_of_mem_right (by simp) (by simp))
          (hbip.not_adj_of_mem_right (by simp) (by simp))
      · exact iff_of_false (hbip.not_adj_of_mem_right (by simp) (by simp))
          (hbip.not_adj_of_mem_right (by simp) (by simp))
    · exfalso; apply h01
      rw [sameNeighbor_iff, sameOutNeighbor_iff, sameInNeighbor_iff]
      refine ⟨fun w ↦ ?_, fun w ↦ ?_⟩ <;> fin_cases w
      · exact iff_of_false (hbip.not_adj_of_mem_left (by simp) (by simp))
          (hbip.not_adj_of_mem_left (by simp) (by simp))
      · exact iff_of_false (hbip.not_adj_of_mem_left (by simp) (by simp))
          (hbip.not_adj_of_mem_left (by simp) (by simp))
      · exact by simpa [h0, h1, h2] using hadj_iff 0 2
      · exact by simpa [h0, h1, h3] using hadj_iff 0 3
      · exact iff_of_false (hbip.not_adj_of_mem_left (by simp) (by simp))
          (hbip.not_adj_of_mem_left (by simp) (by simp))
      · exact iff_of_false (hbip.not_adj_of_mem_left (by simp) (by simp))
          (hbip.not_adj_of_mem_left (by simp) (by simp))
      · exact by simpa [h0, h1, h2] using hadj_iff 2 0
      · exact by simpa [h0, h1, h3] using hadj_iff 3 0
    · exfalso
      have heq02 : Q.Adj 0 2 ↔ Q.Adj 1 3 := by simpa [h0, h2] using hadj_iff 0 2
      have heq03 : Q.Adj 0 3 ↔ Q.Adj 1 2 := by simpa [h0, h3] using hadj_iff 0 3
      have heq20 : Q.Adj 2 0 ↔ Q.Adj 3 1 := by simpa [h2, h0] using hadj_iff 2 0
      have heq30 : Q.Adj 3 0 ↔ Q.Adj 2 1 := by simpa [h3, h0] using hadj_iff 3 0
      have hcross : ∀ {S : Set (Fin 4)}, (0 : Fin 4) ∈ S → (1 : Fin 4) ∉ S →
          ∃ u ∈ S, ∃ v ∉ S, Q.Adj u v ∨ Q.Adj v u := fun {S} h0S h1S ↦ by
        obtain ⟨p⟩ := hconn.preconnected 0 1
        have hwalk : ∀ {a b : Fin 4}, Q.toSimpleGraphInclusive.Walk a b →
            a ∈ S → b ∉ S → ∃ u ∈ S, ∃ v ∉ S, Q.Adj u v ∨ Q.Adj v u := by
          intro a b w
          induction w with
          | nil => intro ha hb; exact absurd ha hb
          | @cons u v c huv q ih =>
            intro hu hc
            by_cases hv : v ∈ S
            · exact ih hv hc
            · rcases huv.2 with h | h
              · exact ⟨u, hu, v, hv, .inl h⟩
              · exact ⟨u, hu, v, hv, .inr h⟩
        exact hwalk p h0S h1S
      have h_cross_02 : Q.Adj 0 3 ∨ Q.Adj 3 0 := by
        obtain ⟨u, hu, v, hv, hadj⟩ := hcross (S := {0, 2}) (by simp) (by simp)
        have hu' : u = 0 ∨ u = 2 := by simpa using hu
        have hv' : v = 1 ∨ v = 3 := by revert hv; fin_cases v <;> decide
        rcases hu' with rfl | rfl
        · rcases hv' with rfl | rfl
          · exact absurd hadj (by
              rintro (h | h) <;> exact hbip.not_adj_of_mem_left (by simp) (by simp) h)
          · exact hadj
        · rcases hv' with rfl | rfl
          · exact hadj.elim (fun h ↦ .inr (heq30.mpr h)) (fun h ↦ .inl (heq03.mpr h))
          · exact absurd hadj (by
              rintro (h | h) <;> exact hbip.not_adj_of_mem_right (by simp) (by simp) h)
      have h_cross_03 : Q.Adj 0 2 ∨ Q.Adj 2 0 := by
        obtain ⟨u, hu, v, hv, hadj⟩ := hcross (S := {0, 3}) (by simp) (by simp)
        have hu' : u = 0 ∨ u = 3 := by simpa using hu
        have hv' : v = 1 ∨ v = 2 := by revert hv; fin_cases v <;> decide
        rcases hu' with rfl | rfl
        · rcases hv' with rfl | rfl
          · exact absurd hadj (by
              rintro (h | h) <;> exact hbip.not_adj_of_mem_left (by simp) (by simp) h)
          · exact hadj
        · rcases hv' with rfl | rfl
          · exact hadj.elim (fun h ↦ .inr (heq20.mpr h)) (fun h ↦ .inl (heq02.mpr h))
          · exact absurd hadj (by
              rintro (h | h) <;> exact hbip.not_adj_of_mem_right (by simp) (by simp) h)
      by_cases h02 : Q.Adj 0 2 <;> by_cases h03 : Q.Adj 0 3
      · have h23_eq : Q.Adj 2 0 ↔ Q.Adj 3 0 :=
          ⟨fun h ↦ heq30.mpr (hn2 h h03 (heq20.mp h)),
           fun h ↦ heq20.mpr (hn2 h h02 (heq30.mp h))⟩
        apply h01; rw [sameNeighbor_iff, sameOutNeighbor_iff, sameInNeighbor_iff]
        refine ⟨fun w ↦ ?_, fun w ↦ ?_⟩ <;> fin_cases w <;> dsimp only
        · exact iff_of_false (hbip.not_adj_of_mem_left (by simp) (by simp))
            (hbip.not_adj_of_mem_left (by simp) (by simp))
        · exact iff_of_false (hbip.not_adj_of_mem_left (by simp) (by simp))
            (hbip.not_adj_of_mem_left (by simp) (by simp))
        · exact iff_of_true h02 (heq03.mp h03)
        · exact iff_of_true h03 (heq02.mp h02)
        · exact iff_of_false (hbip.not_adj_of_mem_left (by simp) (by simp))
            (hbip.not_adj_of_mem_left (by simp) (by simp))
        · exact iff_of_false (hbip.not_adj_of_mem_left (by simp) (by simp))
            (hbip.not_adj_of_mem_left (by simp) (by simp))
        · exact h23_eq.trans heq30
        · exact h23_eq.symm.trans heq20
      · have h30 : Q.Adj 3 0 := h_cross_02.resolve_left h03
        exact h03 (hn2 h02 (heq30.mp h30) (heq02.mp h02))
      · have h20 : Q.Adj 2 0 := h_cross_03.resolve_left h02
        exact h02 (hn2 h03 (heq20.mp h20) (heq03.mp h03))
      · have h30 : Q.Adj 3 0 := h_cross_02.resolve_left h03
        have h20 : Q.Adj 2 0 := h_cross_03.resolve_left h02
        apply h23; rw [sameNeighbor_iff, sameOutNeighbor_iff, sameInNeighbor_iff]
        refine ⟨fun w ↦ ?_, fun w ↦ ?_⟩ <;> fin_cases w <;> dsimp only
        · exact iff_of_true h20 h30
        · exact iff_of_true (heq30.mp h30) (heq20.mp h20)
        · exact iff_of_false (hbip.not_adj_of_mem_right (by simp) (by simp))
            (hbip.not_adj_of_mem_right (by simp) (by simp))
        · exact iff_of_false (hbip.not_adj_of_mem_right (by simp) (by simp))
            (hbip.not_adj_of_mem_right (by simp) (by simp))
        · exact iff_of_false h02 h03
        · exact iff_of_false (heq03.not.mp h03) (heq02.not.mp h02)
        · exact iff_of_false (hbip.not_adj_of_mem_right (by simp) (by simp))
            (hbip.not_adj_of_mem_right (by simp) (by simp))
        · exact iff_of_false (hbip.not_adj_of_mem_right (by simp) (by simp))
            (hbip.not_adj_of_mem_right (by simp) (by simp))
  exact Subtype.ext (RelIso.ext fun x ↦ (hQ_eq_bool a x).trans (hQ_eq_bool b x).symm)

end Figure3

end Papers.arxiv_2502_18944
