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

public import PaperLib.Combinatorics.Digraph.Quotient
public import Papers.arxiv_2502_18944.Basic
public import Papers.arxiv_2502_18944.ThinLayered

/-!
# Concrete Layered Examples (`Figures 6–8`) and Section 5.1.1 Errata Witnesses

This module formalizes the concrete two- and three-layer constructions and errata witnesses of
Section 5.1.1 (`L332-587`) of Annachiara Korchmaros, "Automorphisms and quotients of 2-colored
quasi best match graphs" (`arXiv:2502.18944v1`), placed in `namespace Papers.arxiv_2502_18944`
on top of the general `s`-layer theory in `ThinLayered.lean`:

1. **Two-layer family (`Example ex2310204`, `L334-413`) and Figure 7 (`figura7`, `L346-374`)**:
   explicit `ex2310204Digraph` (`s = 2` specialization of `layeredTwoQBMG`), edge characterization
   `(eq23102024C)`, sources `U₁` and sinks `W₂` (correcting the typo `V₂` at `L345`), out-degree
   `2` on `U₁` (refuting the remark `|N^+(v)| ≤ 1` at `L344`, `L566`), full isomorphism
   `Equiv.Perm (Fin m) ≃* Aut_I`, 4 orbits, and Figure 7 (`m = 4`, `|Aut_I| = 24`).
2. **Modified `(N2)`-trivial family (`Example ex2510204`, `L414-457`) and Figure 6 (`figura6`,
   `L425-454`, `fig7.pdf`)**: `ex2510204Digraph`, sources `U₁` and sinks `U₂` (refuting the `L424`
   remark that `W₁, W₂` contain only sinks), non-thinness (`not_isTwinFree_ex2510204Digraph`,
   refuting `L416`, `L452`), wreath-product characterization `Aut_I ≃ Sym_m × (Fin m → Sym_2)`,
   `D.twinAutSubgroup ≃* (Fin m → Sym_2)`, 3 orbits `U₁, U₂, W₁ ∪ W₂`, and Figure 6 (`m = 4`,
   `|Aut_I| = 384`).
3. **Figure 8 (`figura8`, `L492-573`)**: explicit `s = 3, m = 3` table verification and proof that
   `Aut_I(fig8Digraph) ≃* Equiv.Perm (Fin 3)` of order `6` equals `Γ`, refuting the caption claim
   at `L571` that `Γ` is a proper subgroup of `Aut_I`.

## Main declarations

- `Papers.arxiv_2502_18944.ex2310204Digraph`,
  `Papers.arxiv_2502_18944.ex2310204Digraph_adj_iff`,
  `Papers.arxiv_2502_18944.ex2310204Digraph_sources_and_sinks`,
  `Papers.arxiv_2502_18944.ex2310204Digraph_properties`,
  `Papers.arxiv_2502_18944.fig7Digraph`, `Papers.arxiv_2502_18944.fig7Digraph_properties`
- `Papers.arxiv_2502_18944.ex2510204Digraph`,
  `Papers.arxiv_2502_18944.ex2510204PermHom`,
  `Papers.arxiv_2502_18944.ex2510204TwinFlipHom`,
  `Papers.arxiv_2502_18944.ex2510204AutEquiv`,
  `Papers.arxiv_2502_18944.ex2510204TwinAutSubgroupEquiv`,
  `Papers.arxiv_2502_18944.ex2510204Digraph_sources_and_sinks`,
  `Papers.arxiv_2502_18944.isTwoQBMG_ex2510204Digraph`,
  `Papers.arxiv_2502_18944.not_isTwinFree_ex2510204Digraph`,
  `Papers.arxiv_2502_18944.ex2510204_orbitRel_iff`,
  `Papers.arxiv_2502_18944.fig6Digraph`, `Papers.arxiv_2502_18944.fig6Digraph_properties`
- `Papers.arxiv_2502_18944.fig8Digraph`, `Papers.arxiv_2502_18944.fig8Digraph_tables`,
  `Papers.arxiv_2502_18944.layeredTwoQBMGPermHom_range_eq_top`,
  `Papers.arxiv_2502_18944.fig8Digraph_aut_eq_six_and_gamma_eq_top`

## Formalization Notes

- Section 5.1.1 (`Example ex2310204`, `L344-345`, and `Example ex:general_case`, `L566`): the text
  claims `|N^+(v)| ≤ 1` for all `v`, whereas vertices in `U₁` have out-degree `2` when `s = 2`
  (and `s` in general, `ex2310204Digraph_sources_and_sinks`); `L345` also prints `V₂` for `W₂`.
- Section 5.1.1 (`Example ex2510204`, `L416`, `L424`, `L452`, `L432-444`): `L416` and `L452` claim
  the construction is thin (`not_isTwinFree_ex2510204Digraph`); `L424` asserts `W₁` and `W₂`
  contain only sinks whereas every `w ∈ W₁ ∪ W₂` has an out-arc to `U₂`
  (`ex2510204Digraph_sources_and_sinks`); `L432-437` and `L452` mislabel the block indices.
- Section 5.1.1 (`Figure figura8`, `L571`): the caption asserts that `Γ` is a proper subgroup of
  `Aut_I(D)`, whereas `Γ = Aut_I(D) ≃* Sym₃` has order `6`
  (`fig8Digraph_aut_eq_six_and_gamma_eq_top`).
-/

public section

namespace Papers.arxiv_2502_18944

open Digraph Function

/-! ### 1. Two-Layer Construction (`Example ex2310204`) and Figure 7 (`figura7`) -/

section Example2310204

/-- Diagonal bijections for `ex2310204Digraph` (`s = 2`, `(eq23102024C)`, `L488-491`). -/
abbrev ex2310204FDiag {m : ℕ} (α γ : Equiv.Perm (Fin m)) : Fin 2 → Equiv.Perm (Fin m)
  | 0 => α
  | 1 => γ

/-- Step bijection for `ex2310204Digraph` (`s = 2`, `(eq23102024C)`, `L488-491`). -/
abbrev ex2310204GStep {m : ℕ} (β : Equiv.Perm (Fin m)) :
    ∀ j : Fin 2, j.val + 1 < 2 → Equiv.Perm (Fin m)
  | _, _ => β

/-- Two-layer thin proper 2-qBMG on `4m` vertices (`Example ex2310204`, `L334-413`) as the `s = 2`
specialization of `layeredTwoQBMG` (`(eq23102024C)`, `L488-491`). -/
@[expose] def ex2310204Digraph {m : ℕ} (α β γ : Equiv.Perm (Fin m)) :
    Digraph ((Fin 2 × Fin m) ⊕ (Fin 2 × Fin m)) :=
  layeredTwoQBMG (ex2310204FDiag α γ) (ex2310204GStep β)

/-- Explicit 4-case edge characterization of `ex2310204Digraph` (`L344`): `α : U₁ ≃ W₁`,
`β : W₁ ≃ U₂`, `γ : U₂ ≃ W₂`, and `δ = γ ∘ β ∘ α : U₁ ≃ W₂`. -/
theorem ex2310204Digraph_adj_iff {m : ℕ} (α β γ : Equiv.Perm (Fin m))
    (u v : (Fin 2 × Fin m) ⊕ (Fin 2 × Fin m)) :
    (ex2310204Digraph α β γ).Adj u v ↔
      (∃ x y, u = Sum.inl (0, x) ∧ v = Sum.inr (0, y) ∧ α x = y) ∨
      (∃ y x, u = Sum.inr (0, y) ∧ v = Sum.inl (1, x) ∧ β y = x) ∨
      (∃ x y, u = Sum.inl (1, x) ∧ v = Sum.inr (1, y) ∧ γ x = y) ∨
      (∃ x y, u = Sum.inl (0, x) ∧ v = Sum.inr (1, y) ∧ γ (β (α x)) = y) := by
  rcases u with ⟨i, x⟩ | ⟨j, y⟩ <;> rcases v with ⟨i', x'⟩ | ⟨j', y'⟩
  · dsimp only [ex2310204Digraph]; simp
  · fin_cases i <;> fin_cases j'
    · dsimp only [ex2310204Digraph]
      rw [layeredTwoQBMG_adj_inl_inr]
      simp [ex2310204FDiag, eq_comm]
    · dsimp only [ex2310204Digraph]
      rw [layeredTwoQBMG_adj_inl_inr]
      have h01 : fBlock (ex2310204FDiag α γ) (ex2310204GStep β) 0 1 (by decide) (by decide) =
          α.trans (β.trans γ) := by
        rw [fBlock_comp _ _ (le_refl 0) (by decide : 0 < 1) (le_refl 1) (by decide),
          fBlock_self, gBlock_succ, fBlock_self]
      simp [h01, eq_comm]
    · dsimp only [ex2310204Digraph]
      rw [layeredTwoQBMG_adj_inl_inr]
      simp
    · dsimp only [ex2310204Digraph]
      rw [layeredTwoQBMG_adj_inl_inr]
      simp [ex2310204FDiag, eq_comm]
  · fin_cases j <;> fin_cases i'
    · dsimp only [ex2310204Digraph]
      rw [layeredTwoQBMG_adj_inr_inl]
      simp
    · dsimp only [ex2310204Digraph]
      rw [layeredTwoQBMG_adj_inr_inl]
      simp [ex2310204GStep, eq_comm]
    · dsimp only [ex2310204Digraph]
      rw [layeredTwoQBMG_adj_inr_inl]
      simp
    · dsimp only [ex2310204Digraph]
      rw [layeredTwoQBMG_adj_inr_inl]
      simp
  · dsimp only [ex2310204Digraph]; simp

/-- Sources (`U₁`), sinks (`W₂`, correcting the `V₂` typo at `L345`), and out-degree `2` on `U₁`
(refuting `|N^+(v)| ≤ 1` at `L344`, `L566`) for `ex2310204Digraph`. -/
theorem ex2310204Digraph_sources_and_sinks {m : ℕ} (α β γ : Equiv.Perm (Fin m)) :
    (∀ v, (ex2310204Digraph α β γ).IsSource v ↔ ∃ x : Fin m, v = Sum.inl (0, x)) ∧
    (∀ v, (ex2310204Digraph α β γ).IsSink v ↔ ∃ y : Fin m, v = Sum.inr (1, y)) ∧
    (∀ x : Fin m, ((ex2310204Digraph α β γ).outNeighborSet (Sum.inl (0, x))).ncard = 2) := by
  let D := ex2310204Digraph α β γ
  refine ⟨fun v ↦ ?_, fun v ↦ ?_, fun x ↦ ?_⟩
  · rw [isSource_iff]
    rcases v with ⟨i, x⟩ | ⟨j, y⟩
    · fin_cases i
      · refine ⟨fun _ ↦ ⟨x, rfl⟩, fun _ u hu ↦ ?_⟩
        rw [ex2310204Digraph_adj_iff] at hu
        rcases hu with h | ⟨_, _, _, h, _⟩ | h | h <;> simp at h
      · refine ⟨fun h ↦ False.elim (h (Sum.inr (0, β.symm x)) ?_), ?_⟩
        · rw [ex2310204Digraph_adj_iff]
          exact .inr (.inl ⟨β.symm x, x, rfl, rfl, β.apply_symm_apply x⟩)
        · rintro ⟨_, h⟩; simp at h
    · fin_cases j
      · refine ⟨fun h ↦ False.elim (h (Sum.inl (0, α.symm y)) ?_), ?_⟩
        · rw [ex2310204Digraph_adj_iff]
          exact .inl ⟨α.symm y, y, rfl, rfl, α.apply_symm_apply y⟩
        · rintro ⟨_, h⟩; simp at h
      · refine ⟨fun h ↦ False.elim (h (Sum.inl (1, γ.symm y)) ?_), ?_⟩
        · rw [ex2310204Digraph_adj_iff]
          exact .inr (.inr (.inl ⟨γ.symm y, y, rfl, rfl, γ.apply_symm_apply y⟩))
        · rintro ⟨_, h⟩; simp at h
  · constructor
    · intro hs
      rcases v with ⟨i, x⟩ | ⟨j, y⟩
      · fin_cases i
        · exact False.elim (hs (Sum.inr (0, α x))
            ((ex2310204Digraph_adj_iff α β γ _ _).mpr (.inl ⟨x, α x, rfl, rfl, rfl⟩)))
        · exact False.elim (hs (Sum.inr (1, γ x))
            ((ex2310204Digraph_adj_iff α β γ _ _).mpr (.inr (.inr (.inl ⟨x, γ x, rfl, rfl, rfl⟩)))))
      · fin_cases j
        · exact False.elim (hs (Sum.inl (1, β y))
            ((ex2310204Digraph_adj_iff α β γ _ _).mpr (.inr (.inl ⟨y, β y, rfl, rfl, rfl⟩))))
        · exact ⟨y, rfl⟩
    · rintro ⟨y, rfl⟩ w hw
      rw [ex2310204Digraph_adj_iff] at hw
      rcases hw with ⟨_, _, h, _, _⟩ | ⟨_, _, h, _, _⟩ | ⟨_, _, h, _, _⟩ | ⟨_, _, h, _, _⟩ <;>
        simp at h
  · have hset : D.outNeighborSet (Sum.inl (0, x)) =
        {Sum.inr (0, α x), Sum.inr (1, γ (β (α x)))} := by
      ext z
      rw [mem_outNeighborSet_iff, ex2310204Digraph_adj_iff]
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
      constructor
      · rintro (⟨x', y', hx, rfl, hy⟩ | ⟨_, _, hx, _, _⟩ | ⟨_, _, hx, _, _⟩ |
            ⟨x', y', hx, rfl, hy⟩)
        · left; obtain rfl := Prod.mk.inj (Sum.inl.inj hx) |>.2; rw [hy]
        · simp at hx
        · simp at hx
        · right; obtain rfl := Prod.mk.inj (Sum.inl.inj hx) |>.2; rw [hy]
      · rintro (rfl | rfl)
        · exact .inl ⟨x, α x, rfl, rfl, rfl⟩
        · exact .inr (.inr (.inr ⟨x, γ (β (α x)), rfl, rfl, rfl⟩))
    rw [hset, Set.ncard_pair]
    simp

/-- Structural theorem for `Example ex2310204` (`L334-413`): for all `m ≥ 1` and bijections
`α, β, γ`, `ex2310204Digraph α β γ` is a thin proper 2-qBMG with
`Equiv.Perm (Fin m) ≃* Aut_I(D)` and exact `Aut_I`-orbits `U₁, U₂, W₁, W₂`. -/
theorem ex2310204Digraph_properties {m : ℕ} (hm : 1 ≤ m) (α β γ : Equiv.Perm (Fin m)) :
    IsProperTwoQBMG (ex2310204Digraph α β γ) (Set.range Sum.inl) (Set.range Sum.inr) ∧
    (ex2310204Digraph α β γ).IsTwinFree ∧
    Nonempty (Equiv.Perm (Fin m) ≃*
      (ex2310204Digraph α β γ).colorPreservingAut (Set.range Sum.inl)) ∧
    ∀ u v : (Fin 2 × Fin m) ⊕ (Fin 2 × Fin m),
      MulAction.orbitRel
          ((ex2310204Digraph α β γ).colorPreservingAut (Set.range Sum.inl)) _ u v ↔
        (∃ x₁ x₂, u = Sum.inl (0, x₁) ∧ v = Sum.inl (0, x₂)) ∨
        (∃ x₁ x₂, u = Sum.inl (1, x₁) ∧ v = Sum.inl (1, x₂)) ∨
        (∃ y₁ y₂, u = Sum.inr (0, y₁) ∧ v = Sum.inr (0, y₂)) ∨
        (∃ y₁ y₂, u = Sum.inr (1, y₁) ∧ v = Sum.inr (1, y₂)) := by
  refine ⟨isProperTwoQBMG_layeredTwoQBMG (by decide) hm _ _,
    isTwinFree_layeredTwoQBMG _ _,
    ⟨colorPreservingAutLayeredEquiv (by decide) _ _⟩, fun u v ↦ ?_⟩
  have horb := layeredTwoQBMG_orbitRel_iff (ex2310204FDiag α γ) (ex2310204GStep β) u v
  change MulAction.orbitRel
      ((ex2310204Digraph α β γ).colorPreservingAut (Set.range Sum.inl)) _ u v ↔ _ at horb
  rw [horb]
  constructor
  · rintro (⟨i, x₁, x₂, rfl, rfl⟩ | ⟨j, y₁, y₂, rfl, rfl⟩)
    · fin_cases i
      · exact .inl ⟨x₁, x₂, rfl, rfl⟩
      · exact .inr (.inl ⟨x₁, x₂, rfl, rfl⟩)
    · fin_cases j
      · exact .inr (.inr (.inl ⟨y₁, y₂, rfl, rfl⟩))
      · exact .inr (.inr (.inr ⟨y₁, y₂, rfl, rfl⟩))
  · rintro (⟨x₁, x₂, rfl, rfl⟩ | ⟨x₁, x₂, rfl, rfl⟩ |
      ⟨y₁, y₂, rfl, rfl⟩ | ⟨y₁, y₂, rfl, rfl⟩)
    · exact .inl ⟨0, x₁, x₂, rfl, rfl⟩
    · exact .inl ⟨1, x₁, x₂, rfl, rfl⟩
    · exact .inr ⟨0, y₁, y₂, rfl, rfl⟩
    · exact .inr ⟨1, y₁, y₂, rfl, rfl⟩

/-- `α` in Figure 7 (`L347-351`, 0-based `Fin 4`: `0↔1, 2↔3`). -/
@[expose] def fig7Alpha : Equiv.Perm (Fin 4) := Equiv.swap 0 1 * Equiv.swap 2 3

/-- `β` in Figure 7 (`L353-357`, 0-based `Fin 4`: `0↔3`). -/
@[expose] def fig7Beta : Equiv.Perm (Fin 4) := Equiv.swap 0 3

/-- `γ` in Figure 7 (`L360-365`, 0-based `Fin 4`: `0↔1`). -/
@[expose] def fig7Gamma : Equiv.Perm (Fin 4) := Equiv.swap 0 1

/-- **Figure 7 (`figura7`, `L346-374`, `fig6.pdf`)**: `16`-vertex proper thin 2-qBMG
(`s = 2, m = 4`) whose full color-preserving automorphism group is isomorphic to
`Equiv.Perm (Fin 4)` of order `24` with 4 orbits `U₁, U₂, W₁, W₂` (`L411-412`). -/
@[expose] def fig7Digraph : Digraph ((Fin 2 × Fin 4) ⊕ (Fin 2 × Fin 4)) :=
  ex2310204Digraph fig7Alpha fig7Beta fig7Gamma

/-- `fig7Digraph` is a proper thin 2-qBMG on `16` vertices with `Equiv.Perm (Fin 4) ≃* Aut_I`,
`|Aut_I| = 24`, and 4 `Aut_I`-orbits `U₁, U₂, W₁, W₂`. -/
theorem fig7Digraph_properties :
    Fintype.card ((Fin 2 × Fin 4) ⊕ (Fin 2 × Fin 4)) = 16 ∧
    IsProperTwoQBMG fig7Digraph (Set.range Sum.inl) (Set.range Sum.inr) ∧
    fig7Digraph.IsTwinFree ∧
    Nonempty (Equiv.Perm (Fin 4) ≃* fig7Digraph.colorPreservingAut (Set.range Sum.inl)) ∧
    Nat.card (fig7Digraph.colorPreservingAut (Set.range Sum.inl)) = 24 ∧
    ∀ u v : (Fin 2 × Fin 4) ⊕ (Fin 2 × Fin 4),
      MulAction.orbitRel (fig7Digraph.colorPreservingAut (Set.range Sum.inl)) _ u v ↔
        (∃ x₁ x₂, u = Sum.inl (0, x₁) ∧ v = Sum.inl (0, x₂)) ∨
        (∃ x₁ x₂, u = Sum.inl (1, x₁) ∧ v = Sum.inl (1, x₂)) ∨
        (∃ y₁ y₂, u = Sum.inr (0, y₁) ∧ v = Sum.inr (0, y₂)) ∨
        (∃ y₁ y₂, u = Sum.inr (1, y₁) ∧ v = Sum.inr (1, y₂)) := by
  obtain ⟨hprop, hthin, ⟨eqv⟩, horb⟩ :=
    ex2310204Digraph_properties (by decide) fig7Alpha fig7Beta fig7Gamma
  let eqv' : Equiv.Perm (Fin 4) ≃* fig7Digraph.colorPreservingAut (Set.range Sum.inl) := eqv
  have hcard : Nat.card (fig7Digraph.colorPreservingAut (Set.range Sum.inl)) = 24 := by
    rw [← Nat.card_congr eqv'.toEquiv, Nat.card_eq_fintype_card, Fintype.card_perm,
      Fintype.card_fin]
    decide
  exact ⟨by decide, hprop, hthin, ⟨eqv⟩, hcard, horb⟩

end Example2310204

/-! ### 2. Modified `(N2)`-Trivial Construction (`Example ex2510204` & `Figure figura6`) -/

section Example2510204

/-- Modified two-layer bipartite digraph (`Example ex2510204`, `L414-425`) on `4m` vertices
`(Fin 2 × Fin m) ⊕ (Fin 2 × Fin m)` with `α : U₁ ≃ W₁`, `β : W₁ ≃ U₂`, `γ : W₂ ≃ U₂`, and
`δ = γ⁻¹ ∘ β ∘ α : U₁ ≃ W₂`, where `W₂ → U₂` is directed from `W₂` to `U₂`. -/
@[expose] def ex2510204Digraph {m : ℕ} (α β γ : Equiv.Perm (Fin m)) :
    Digraph ((Fin 2 × Fin m) ⊕ (Fin 2 × Fin m)) where
  Adj
    | .inl (i, x), .inr (j, y) =>
        (i.val = 0 ∧ j.val = 0 ∧ α x = y) ∨
        (i.val = 0 ∧ j.val = 1 ∧ (α.trans (β.trans γ.symm)) x = y)
    | .inr (j, y), .inl (i, x) =>
        (j.val = 0 ∧ i.val = 1 ∧ β y = x) ∨
        (j.val = 1 ∧ i.val = 1 ∧ γ y = x)
    | _, _ => False

/-- Canonical reindexing `Fin 2 × Fin m ≃ Fin m × Fin 2` pairing the twin vertices
`(0, α x) ∈ W₁` and `(1, γ⁻¹ (β (α x))) ∈ W₂` for each `x ∈ Fin m`. -/
private def wTwinPairEquiv {m : ℕ} (α β γ : Equiv.Perm (Fin m)) :
    Fin 2 × Fin m ≃ Fin m × Fin 2 where
  toFun
    | (0, y) => (α.symm y, 0)
    | (1, y) => ((α.trans (β.trans γ.symm)).symm y, 1)
  invFun
    | (x, 0) => (0, α x)
    | (x, 1) => (1, (α.trans (β.trans γ.symm)) x)
  left_inv
    | (0, y) => Prod.ext rfl (α.apply_symm_apply y)
    | (1, y) => Prod.ext rfl ((α.trans (β.trans γ.symm)).apply_symm_apply y)
  right_inv
    | (x, 0) => Prod.ext (α.symm_apply_apply x) rfl
    | (x, 1) => Prod.ext ((α.trans (β.trans γ.symm)).symm_apply_apply x) rfl

private lemma wTwinPairEquiv_fst_symm {m : ℕ} (α β γ : Equiv.Perm (Fin m)) (x : Fin m)
    (k : Fin 2) : (wTwinPairEquiv α β γ (wTwinPairEquiv α β γ |>.symm (x, k))).1 = x := by
  rw [Equiv.apply_symm_apply]

private lemma ex2510204Digraph_adj_inl_inl {m : ℕ} (α β γ : Equiv.Perm (Fin m))
    (a b : Fin 2 × Fin m) :
    (ex2510204Digraph α β γ).Adj (Sum.inl a) (Sum.inl b) ↔ False := Iff.rfl

private lemma ex2510204Digraph_adj_inr_inr {m : ℕ} (α β γ : Equiv.Perm (Fin m))
    (a b : Fin 2 × Fin m) :
    (ex2510204Digraph α β γ).Adj (Sum.inr a) (Sum.inr b) ↔ False := Iff.rfl

private lemma ex2510204Digraph_adj_inl_inr_iff {m : ℕ} (α β γ : Equiv.Perm (Fin m))
    (i : Fin 2) (x : Fin m) (w : Fin 2 × Fin m) :
    (ex2510204Digraph α β γ).Adj (Sum.inl (i, x)) (Sum.inr w) ↔
      i.val = 0 ∧ (wTwinPairEquiv α β γ w).1 = x := by
  rcases w with ⟨j, y⟩
  fin_cases i <;> fin_cases j
  · simpa [ex2510204Digraph, wTwinPairEquiv] using
      eq_comm.trans (Equiv.symm_apply_eq α).symm
  · simpa [ex2510204Digraph, wTwinPairEquiv] using
      eq_comm.trans (Equiv.symm_apply_eq (α.trans (β.trans γ.symm))).symm
  · simp [ex2510204Digraph]
  · simp [ex2510204Digraph]

private lemma ex2510204Digraph_adj_inr_inl_iff {m : ℕ} (α β γ : Equiv.Perm (Fin m))
    (w : Fin 2 × Fin m) (i : Fin 2) (x : Fin m) :
    (ex2510204Digraph α β γ).Adj (Sum.inr w) (Sum.inl (i, x)) ↔
      i.val = 1 ∧ β (α (wTwinPairEquiv α β γ w).1) = x := by
  rcases w with ⟨j, y⟩
  fin_cases i <;> fin_cases j <;> simp [ex2510204Digraph, wTwinPairEquiv]

/-- Embedding `Equiv.Perm (Fin m) →* (ex2510204Digraph α β γ).colorPreservingAut U` (`L456`). -/
def ex2510204PermHom {m : ℕ} (α β γ : Equiv.Perm (Fin m)) :
    Equiv.Perm (Fin m) →*
      (ex2510204Digraph α β γ).colorPreservingAut (Set.range Sum.inl) where
  toFun π :=
    ⟨{ toEquiv :=
          Equiv.sumCongr
            (Equiv.prodCongrRight fun i : Fin 2 ↦
              if i.val = 0 then π else (α.trans β).symm.trans (π.trans (α.trans β)))
            (wTwinPairEquiv α β γ |>.trans
              ((Equiv.prodCongrLeft fun _ ↦ π).trans (wTwinPairEquiv α β γ).symm))
       map_rel_iff' := fun {u v} ↦ by
         rcases u with ⟨i, x⟩ | w <;> rcases v with ⟨i', x'⟩ | w'
         · simp [ex2510204Digraph]
         · simp only [Equiv.sumCongr_apply, Sum.map_inl, Sum.map_inr,
             Equiv.prodCongrRight_apply, Equiv.trans_apply,
             ex2510204Digraph_adj_inl_inr_iff, Equiv.apply_symm_apply]
           fin_cases i <;> simp
         · simp only [Equiv.sumCongr_apply, Sum.map_inl, Sum.map_inr,
             Equiv.prodCongrRight_apply, Equiv.trans_apply,
             ex2510204Digraph_adj_inr_inl_iff, Equiv.apply_symm_apply]
           fin_cases i'
           · simp
           · simpa using (Equiv.eq_symm_apply α).trans (Equiv.eq_symm_apply β)
         · simp [ex2510204Digraph] },
     fun v ↦ by rcases v with a | b <;> simp⟩
  map_one' := Subtype.ext (RelIso.ext fun v ↦ by
    rcases v with ⟨i, x⟩ | w
    · fin_cases i <;> simp
    · obtain ⟨⟨x, k⟩, rfl⟩ := (wTwinPairEquiv α β γ).symm.surjective w
      simp [Equiv.prodCongrLeft])
  map_mul' π₁ π₂ := Subtype.ext (RelIso.ext fun v ↦ by
    rcases v with ⟨i, x⟩ | w
    · fin_cases i <;> simp [Equiv.Perm.mul_apply]
    · obtain ⟨⟨x, k⟩, rfl⟩ := (wTwinPairEquiv α β γ).symm.surjective w
      simp [Equiv.prodCongrLeft, Equiv.Perm.mul_apply])

/-- Embedding `(Fin m → Equiv.Perm (Fin 2)) →* (ex2510204Digraph α β γ).colorPreservingAut U`
whose image consists of independent swaps on the twin pairs `{(0, α x), (1, δ x)}`. -/
def ex2510204TwinFlipHom {m : ℕ} (α β γ : Equiv.Perm (Fin m)) :
    (Fin m → Equiv.Perm (Fin 2)) →*
      (ex2510204Digraph α β γ).colorPreservingAut (Set.range Sum.inl) where
  toFun σ :=
    let flipW : Equiv.Perm (Fin m × Fin 2) :=
      { toFun := fun p ↦ (p.1, σ p.1 p.2)
        invFun := fun p ↦ (p.1, (σ p.1).symm p.2)
        left_inv := fun p ↦ Prod.ext rfl ((σ p.1).symm_apply_apply p.2)
        right_inv := fun p ↦ Prod.ext rfl ((σ p.1).apply_symm_apply p.2) }
    ⟨{ toEquiv :=
          Equiv.sumCongr (Equiv.refl _)
            ((wTwinPairEquiv α β γ).trans (flipW.trans (wTwinPairEquiv α β γ).symm))
       map_rel_iff' := fun {u v} ↦ by
         rcases u with ⟨i, x⟩ | w <;> rcases v with ⟨i', x'⟩ | w'
         · simp [ex2510204Digraph]
         · simp [ex2510204Digraph_adj_inl_inr_iff, flipW]
         · simp [ex2510204Digraph_adj_inr_inl_iff, flipW]
         · simp [ex2510204Digraph] },
     fun v ↦ by rcases v with a | b <;> simp⟩
  map_one' := Subtype.ext (RelIso.ext fun v ↦ by
    rcases v with a | w <;> simp)
  map_mul' σ₁ σ₂ := Subtype.ext (RelIso.ext fun v ↦ by
    rcases v with a | w <;> simp [Equiv.Perm.mul_apply])

@[simp] private lemma ex2510204PermHom_apply_inl {m : ℕ} (α β γ : Equiv.Perm (Fin m))
    (π : Equiv.Perm (Fin m)) (i : Fin 2) (x : Fin m) :
    (ex2510204PermHom α β γ π).1 (Sum.inl (i, x)) =
      Sum.inl (i, if i.val = 0 then π x else β (α (π ((α.trans β).symm x)))) := by
  fin_cases i <;> rfl

@[simp] private lemma ex2510204PermHom_apply_inr {m : ℕ} (α β γ : Equiv.Perm (Fin m))
    (π : Equiv.Perm (Fin m)) (x : Fin m) (k : Fin 2) :
    (ex2510204PermHom α β γ π).1 (Sum.inr ((wTwinPairEquiv α β γ).symm (x, k))) =
      Sum.inr ((wTwinPairEquiv α β γ).symm (π x, k)) := by
  simp [ex2510204PermHom]

@[simp] private lemma ex2510204TwinFlipHom_apply_inl {m : ℕ} (α β γ : Equiv.Perm (Fin m))
    (σ : Fin m → Equiv.Perm (Fin 2)) (i : Fin 2) (x : Fin m) :
    (ex2510204TwinFlipHom α β γ σ).1 (Sum.inl (i, x)) = Sum.inl (i, x) := rfl

@[simp] private lemma ex2510204TwinFlipHom_apply_inr {m : ℕ} (α β γ : Equiv.Perm (Fin m))
    (σ : Fin m → Equiv.Perm (Fin 2)) (x : Fin m) (k : Fin 2) :
    (ex2510204TwinFlipHom α β γ σ).1 (Sum.inr ((wTwinPairEquiv α β γ).symm (x, k))) =
      Sum.inr ((wTwinPairEquiv α β γ).symm (x, σ x k)) := by
  simp [ex2510204TwinFlipHom]

/-- Sources (`U₁`), sinks (`U₂`), and absence of sinks in `W₁ ∪ W₂` for `ex2510204Digraph`
(refuting the remark `as W₁ and W₂ contain only sinks` at `L424`). -/
theorem ex2510204Digraph_sources_and_sinks {m : ℕ} (α β γ : Equiv.Perm (Fin m)) :
    (∀ v, (ex2510204Digraph α β γ).IsSource v ↔ ∃ x : Fin m, v = Sum.inl (0, x)) ∧
    (∀ v, (ex2510204Digraph α β γ).IsSink v ↔ ∃ x : Fin m, v = Sum.inl (1, x)) ∧
    (∀ w : Fin 2 × Fin m, ¬ (ex2510204Digraph α β γ).IsSink (Sum.inr w)) := by
  let D := ex2510204Digraph α β γ
  have hsrc : ∀ v, D.IsSource v ↔ ∃ x : Fin m, v = Sum.inl (0, x) := fun v ↦ by
    rw [isSource_iff]
    rcases v with ⟨i, x⟩ | w
    · fin_cases i
      · refine ⟨fun _ ↦ ⟨x, rfl⟩, fun _ u hu ↦ ?_⟩
        rcases u with ⟨i', x'⟩ | w'
        · exact False.elim hu
        · rw [ex2510204Digraph_adj_inr_inl_iff] at hu; exact absurd hu.1 (by decide)
      · refine ⟨fun h ↦ False.elim (h (Sum.inr (0, β.symm x)) ?_), fun ⟨_, h⟩ ↦ by simp at h⟩
        rw [ex2510204Digraph_adj_inr_inl_iff]
        exact ⟨rfl, by simp [wTwinPairEquiv]⟩
    · refine ⟨fun h ↦ False.elim (h (Sum.inl (0, (wTwinPairEquiv α β γ w).1)) ?_),
        fun ⟨_, h⟩ ↦ by simp at h⟩
      rw [ex2510204Digraph_adj_inl_inr_iff]
      exact ⟨rfl, rfl⟩
  have hsnk : ∀ v, D.IsSink v ↔ ∃ x : Fin m, v = Sum.inl (1, x) := fun v ↦ by
    constructor
    · intro hs
      rcases v with ⟨i, x⟩ | w
      · fin_cases i
        · exact False.elim (hs (Sum.inr (0, α x))
            ((ex2510204Digraph_adj_inl_inr_iff α β γ 0 x (0, α x)).mpr
              ⟨rfl, by simp [wTwinPairEquiv]⟩))
        · exact ⟨x, rfl⟩
      · exact False.elim (hs (Sum.inl (1, β (α (wTwinPairEquiv α β γ w).1)))
          ((ex2510204Digraph_adj_inr_inl_iff α β γ w 1 _).mpr ⟨rfl, rfl⟩))
    · rintro ⟨x, rfl⟩ u hu
      rcases u with ⟨i', x'⟩ | w'
      · exact False.elim hu
      · rw [ex2510204Digraph_adj_inl_inr_iff] at hu; exact absurd hu.1 (by decide)
  refine ⟨hsrc, hsnk, fun w h ↦ ?_⟩
  obtain ⟨_, hw⟩ := (hsnk (Sum.inr w)).mp h
  simp at hw

/-- `ex2510204Digraph α β γ` is an `(N2)`-trivial 2-qBMG (neither `(N1)`- nor `(N3)`-trivial for
`m ≥ 1`), and `Equiv.Perm (Fin m)` embeds into its color-preserving automorphism group (`L424`,
`L456`). -/
theorem isTwoQBMG_ex2510204Digraph {m : ℕ} (α β γ : Equiv.Perm (Fin m)) :
    IsTwoQBMG (ex2510204Digraph α β γ) (Set.range Sum.inl) (Set.range Sum.inr) ∧
    IsN2Trivial (ex2510204Digraph α β γ) ∧
    (1 ≤ m → ¬ IsN1Trivial (ex2510204Digraph α β γ)) ∧
    (1 ≤ m → ¬ IsN3Trivial (ex2510204Digraph α β γ)) ∧
    ∃ φ : Equiv.Perm (Fin m) →*
        (ex2510204Digraph α β γ).colorPreservingAut (Set.range Sum.inl),
      Injective φ := by
  let D := ex2510204Digraph α β γ
  let U : Set ((Fin 2 × Fin m) ⊕ (Fin 2 × Fin m)) := Set.range Sum.inl
  let W : Set ((Fin 2 × Fin m) ⊕ (Fin 2 × Fin m)) := Set.range Sum.inr
  have hbip : D.IsBipartiteWith U W := by
    refine ⟨Set.disjoint_left.mpr ?_, ?_, ?_⟩
    · rintro _ ⟨a, rfl⟩ ⟨b, h⟩; exact nomatch h
    · ext v; rcases v with a | b <;> simp [U, W]
    · intro u v hadj
      rcases u with ⟨i, x⟩ | ⟨j, y⟩ <;> rcases v with ⟨i', x'⟩ | ⟨j', y'⟩
      · exact False.elim hadj
      · exact .inl ⟨⟨_, rfl⟩, ⟨_, rfl⟩⟩
      · exact .inr ⟨⟨_, rfl⟩, ⟨_, rfl⟩⟩
      · exact False.elim hadj
  have hn2triv : IsN2Trivial D := by
    rintro ⟨u, v, w, t, huv, hvw, hwt⟩
    rcases u with ⟨i₁, x₁⟩ | w₁ <;> rcases v with ⟨i₂, x₂⟩ | w₂ <;>
      rcases w with ⟨i₃, x₃⟩ | w₃ <;> rcases t with ⟨i₄, x₄⟩ | w₄ <;>
      simp [D, ex2510204Digraph] at huv hvw hwt <;> omega
  have hD : IsTwoQBMG D U W := by
    refine ⟨hbip, hbip.isLoopless, ?_, hn2triv.hasN2, hasN3_iff_adj.mpr ?_⟩
    · intro u v w t hut hvw htw
      rcases u with ⟨i₁, x₁⟩ | w₁ <;> rcases t with ⟨i₂, x₂⟩ | w₂ <;>
        rcases w with ⟨i₃, x₃⟩ | w₃ <;> rcases v with ⟨i₄, x₄⟩ | w₄ <;>
        simp only [D, ex2510204Digraph_adj_inl_inl, ex2510204Digraph_adj_inr_inr,
          ex2510204Digraph_adj_inl_inr_iff, ex2510204Digraph_adj_inr_inl_iff]
          at hut hvw htw ⊢
      · rcases hut, hvw, htw with ⟨⟨hi₁, hw2⟩, ⟨hi₃, hw4⟩, ⟨_, hw2'⟩⟩
        left; refine ⟨hi₁, ?_⟩
        exact (α.injective (β.injective (hw4.trans hw2'.symm))).trans hw2
      · rcases hut, htw with ⟨⟨_, hw1⟩, ⟨hi₂, _⟩⟩
        omega
    · intro u v w huw hvw
      rcases u with ⟨i₁, x₁⟩ | w₁ <;> rcases v with ⟨i₂, x₂⟩ | w₂ <;>
        rcases w with ⟨i, x⟩ | w₀ <;>
        simp only [D, ex2510204Digraph_adj_inl_inl, ex2510204Digraph_adj_inr_inr,
          ex2510204Digraph_adj_inl_inr_iff, ex2510204Digraph_adj_inr_inl_iff]
          at huw hvw
      · rcases huw, hvw with ⟨⟨hi₁, hx₁⟩, ⟨hi₂, hx₂⟩⟩
        have hi : i₁ = i₂ := Fin.ext (hi₁.trans hi₂.symm)
        have hx : x₁ = x₂ := hx₁.symm.trans hx₂
        subst hi hx
        exact .inl fun _ h ↦ h
      · rcases huw, hvw with ⟨⟨_, h1⟩, ⟨_, h2⟩⟩
        have hfst : (wTwinPairEquiv α β γ w₁).1 = (wTwinPairEquiv α β γ w₂).1 :=
          α.injective (β.injective (h1.trans h2.symm))
        exact .inl fun z hz ↦ by
          rcases z with ⟨i', x'⟩ | w'
          · rw [ex2510204Digraph_adj_inr_inl_iff] at hz ⊢; rwa [← hfst]
          · exact hz
  have hinj : Injective (ex2510204PermHom α β γ) := fun π₁ π₂ h ↦ Equiv.ext fun x ↦ by
    have h0 := RelIso.ext_iff.mp (congrArg Subtype.val h) (Sum.inl (0, x))
    simpa [ex2510204PermHom] using h0
  refine ⟨hD, hn2triv, fun hm hn1 ↦ ?_, fun hm hn3 ↦ ?_, ex2510204PermHom α β γ, hinj⟩
  · let x₀ : Fin m := ⟨0, by omega⟩
    let δ := α.trans (β.trans γ.symm)
    have h1 : D.Adj (Sum.inl (0, x₀)) (Sum.inr (0, α x₀)) := by simp [D, ex2510204Digraph]
    have h2 : D.Adj (Sum.inr (0, α x₀)) (Sum.inl (1, β (α x₀))) := by simp [D, ex2510204Digraph]
    have h3 : D.Adj (Sum.inr (1, δ x₀)) (Sum.inl (1, β (α x₀))) := by
      simp [D, ex2510204Digraph, δ]
    exact hn1 ⟨Sum.inl (0, x₀), Sum.inr (1, δ x₀), Sum.inl (1, β (α x₀)), Sum.inr (0, α x₀),
      h1, h3, h2⟩
  · let x₀ : Fin m := ⟨0, by omega⟩
    let δ := α.trans (β.trans γ.symm)
    have h1 : D.Adj (Sum.inr (0, α x₀)) (Sum.inl (1, β (α x₀))) := by simp [D, ex2510204Digraph]
    have h2 : D.Adj (Sum.inr (1, δ x₀)) (Sum.inl (1, β (α x₀))) := by
      simp [D, ex2510204Digraph, δ]
    exact hn3 ⟨Sum.inr (0, α x₀), Sum.inr (1, δ x₀), Sum.inl (1, β (α x₀)),
      fun h ↦ by simp at h, h1, h2⟩

/-- **Erratum witness for Example 5.6 (`ex2510204`, `L416`, `L452`)**: for every `m ≥ 1` and all
bijections `α, β, γ`, the `(N2)`-trivial 2-qBMG `ex2510204Digraph α β γ` is **not** thin: for every
`x : Fin m`, `Sum.inr (0, α x) ∈ W₁` and `Sum.inr (1, γ⁻¹ (β (α x))) ∈ W₂` are distinct twins. -/
theorem not_isTwinFree_ex2510204Digraph {m : ℕ} (hm : 1 ≤ m) (α β γ : Equiv.Perm (Fin m)) :
    ¬ (ex2510204Digraph α β γ).IsTwinFree := by
  intro hthin
  let x₀ : Fin m := ⟨0, by omega⟩
  let w₁ : (Fin 2 × Fin m) ⊕ (Fin 2 × Fin m) := Sum.inr (0, α x₀)
  let w₂ : (Fin 2 × Fin m) ⊕ (Fin 2 × Fin m) := Sum.inr (1, γ.symm (β (α x₀)))
  have hsame : (ex2510204Digraph α β γ).SameNeighbor w₁ w₂ := by
    rw [sameNeighbor_iff, sameOutNeighbor_iff, sameInNeighbor_iff]
    refine ⟨fun z ↦ ?_, fun z ↦ ?_⟩
    · rcases z with ⟨i, x⟩ | c
      · simp [ex2510204Digraph_adj_inr_inl_iff, wTwinPairEquiv, w₁, w₂]
      · simp [ex2510204Digraph, w₁, w₂]
    · rcases z with ⟨i, x⟩ | c
      · simp [ex2510204Digraph_adj_inl_inr_iff, wTwinPairEquiv, w₁, w₂]
      · simp [ex2510204Digraph, w₁, w₂]
  have heq := isTwinFree_iff_sameNeighbor_eq.mp hthin hsame
  exact absurd (congrArg Prod.fst (Sum.inr.inj heq)) (by simp)

/-- Full classification of `Aut_I(ex2510204Digraph α β γ)` as a semidirect-product wreath type
`Equiv.Perm (Fin m) × (Fin m → Equiv.Perm (Fin 2))` via
`(π, σ) ↦ ex2510204PermHom α β γ π * ex2510204TwinFlipHom α β γ σ` (`L456`). -/
noncomputable def ex2510204AutEquiv {m : ℕ} (α β γ : Equiv.Perm (Fin m)) :
    Equiv.Perm (Fin m) × (Fin m → Equiv.Perm (Fin 2)) ≃
      (ex2510204Digraph α β γ).colorPreservingAut (Set.range Sum.inl) := by
  let D := ex2510204Digraph α β γ
  have hdecomp : ∀ g : D.colorPreservingAut (Set.range Sum.inl),
      ∃ p : Equiv.Perm (Fin m) × (Fin m → Equiv.Perm (Fin 2)),
        ex2510204PermHom α β γ p.1 * ex2510204TwinFlipHom α β γ p.2 = g := by
    intro g
    have hbip := (isTwoQBMG_ex2510204Digraph α β γ).1.isBipartiteWith
    have hsnk := (ex2510204Digraph_sources_and_sinks α β γ).2.1
    have hg_u0 : ∀ x : Fin m, ∃ x' : Fin m, g.1 (Sum.inl (0, x)) = Sum.inl (0, x') := by
      intro x
      obtain ⟨⟨i', x'⟩, hx'⟩ := (g.2 (Sum.inl (0, x))).mpr ⟨(0, x), rfl⟩
      fin_cases i'
      · exact ⟨x', hx'.symm⟩
      · exfalso
        have h1 : D.IsSink (Sum.inl (1, x')) := (hsnk _).mpr ⟨x', rfl⟩
        change Sum.inl (1, x') = _ at hx'
        rw [hx'] at h1
        have hadj : D.Adj (Sum.inl (0, x)) (Sum.inr (0, α x)) :=
          (ex2510204Digraph_adj_inl_inr_iff α β γ 0 x (0, α x)).mpr
            ⟨rfl, by simp [wTwinPairEquiv]⟩
        exact h1 (g.1 (Sum.inr (0, α x))) (g.1.map_rel_iff.mpr hadj)
    let fn : Fin m → Fin m := fun x ↦ Classical.choose (hg_u0 x)
    have hfn : ∀ x : Fin m, g.1 (Sum.inl (0, x)) = Sum.inl (0, fn x) :=
      fun x ↦ Classical.choose_spec (hg_u0 x)
    have hfn_inj : Injective fn := fun x₁ x₂ heq ↦ by
      have h' : g.1 (Sum.inl (0, x₁)) = g.1 (Sum.inl (0, x₂)) := by rw [hfn, hfn, heq]
      exact (Prod.mk.inj (Sum.inl.inj (g.1.injective h'))).2
    let π : Equiv.Perm (Fin m) :=
      Equiv.ofBijective fn ((Fintype.bijective_iff_injective_and_card fn).mpr ⟨hfn_inj, rfl⟩)
    let h : D.colorPreservingAut (Set.range Sum.inl) := (ex2510204PermHom α β γ π)⁻¹ * g
    have hh0 : ∀ x : Fin m, h.1 (Sum.inl (0, x)) = Sum.inl (0, x) := fun x ↦ by
      change ((ex2510204PermHom α β γ π)⁻¹).1 (g.1 (Sum.inl (0, x))) = Sum.inl (0, x)
      rw [hfn x]
      apply (ex2510204PermHom α β γ π).1.injective
      change (ex2510204PermHom α β γ π).1 (((ex2510204PermHom α β γ π)⁻¹).1 _) = _
      rw [← RelIso.mul_apply, ← Subgroup.coe_mul, mul_inv_cancel, Subgroup.coe_one,
        RelIso.one_apply, ex2510204PermHom_apply_inl]
      rfl
    have hhw : ∀ x : Fin m, ∀ k : Fin 2, ∃ k' : Fin 2,
        h.1 (Sum.inr ((wTwinPairEquiv α β γ).symm (x, k))) =
          Sum.inr ((wTwinPairEquiv α β γ).symm (x, k')) := by
      intro x k
      obtain ⟨w', hw'⟩ := (hbip.mem_colorPreservingAut_iff_right.mp h.2
        (Sum.inr ((wTwinPairEquiv α β γ).symm (x, k)))).mpr ⟨_, rfl⟩
      have hadj : D.Adj (Sum.inl (0, x)) (Sum.inr ((wTwinPairEquiv α β γ).symm (x, k))) :=
        (ex2510204Digraph_adj_inl_inr_iff α β γ _ _ _).mpr ⟨rfl, wTwinPairEquiv_fst_symm _ _ _ x k⟩
      have hadj' := h.1.map_rel_iff.mpr hadj
      rw [hh0 x, ← hw', ex2510204Digraph_adj_inl_inr_iff] at hadj'
      rcases p : wTwinPairEquiv α β γ w' with ⟨x', k'⟩
      have hx' : x' = x := by rw [← hadj'.2, p]
      subst hx'
      refine ⟨k', ?_⟩
      rw [← hw']
      congr 2
      exact ((Equiv.symm_apply_eq (wTwinPairEquiv α β γ)).mpr p.symm).symm
    have hhu1 : ∀ y : Fin m, h.1 (Sum.inl (1, y)) = Sum.inl (1, y) := fun y ↦ by
      let x : Fin m := (α.trans β).symm y
      have hxy : β (α x) = y := (α.trans β).apply_symm_apply y
      obtain ⟨k', hk'⟩ := hhw x 0
      have hadj : D.Adj (Sum.inr ((wTwinPairEquiv α β γ).symm (x, 0))) (Sum.inl (1, y)) :=
        (ex2510204Digraph_adj_inr_inl_iff α β γ _ _ _).mpr
          ⟨rfl, by rw [wTwinPairEquiv_fst_symm]; exact hxy⟩
      have hadj' := h.1.map_rel_iff.mpr hadj
      rw [hk'] at hadj'
      obtain ⟨⟨i', y'⟩, hy'⟩ := (h.2 (Sum.inl (1, y))).mpr ⟨(1, y), rfl⟩
      rw [← hy', ex2510204Digraph_adj_inr_inl_iff, wTwinPairEquiv_fst_symm] at hadj'
      have hi1 : i' = 1 := Fin.ext (by omega)
      have hy_eq : y' = y := hadj'.2.symm.trans hxy
      rw [← hy', hi1, hy_eq]
    let σfn : Fin m → Fin 2 → Fin 2 := fun x k ↦ Classical.choose (hhw x k)
    have hσ_spec : ∀ x k, h.1 (Sum.inr ((wTwinPairEquiv α β γ).symm (x, k))) =
        Sum.inr ((wTwinPairEquiv α β γ).symm (x, σfn x k)) :=
      fun x k ↦ Classical.choose_spec (hhw x k)
    have hσ_inj : ∀ x, Injective (σfn x) := fun x k₁ k₂ hk ↦ by
      have heq : h.1 (Sum.inr ((wTwinPairEquiv α β γ).symm (x, k₁))) =
          h.1 (Sum.inr ((wTwinPairEquiv α β γ).symm (x, k₂))) := by
        rw [hσ_spec, hσ_spec, hk]
      have heq' := (wTwinPairEquiv α β γ).symm.injective (Sum.inr.inj (h.1.injective heq))
      exact (Prod.mk.inj heq').2
    let σ : Fin m → Equiv.Perm (Fin 2) := fun x ↦
      Equiv.ofBijective (σfn x) ((Fintype.bijective_iff_injective_and_card _).mpr ⟨hσ_inj x, rfl⟩)
    have hh_eq : h = ex2510204TwinFlipHom α β γ σ := Subtype.ext (RelIso.ext fun v ↦ by
      rcases v with ⟨i, x⟩ | w
      · fin_cases i
        · change h.1 (Sum.inl (0, x)) = (ex2510204TwinFlipHom α β γ σ).1 (Sum.inl (0, x))
          rw [hh0 x, ex2510204TwinFlipHom_apply_inl]
        · change h.1 (Sum.inl (1, x)) = (ex2510204TwinFlipHom α β γ σ).1 (Sum.inl (1, x))
          rw [hhu1 x, ex2510204TwinFlipHom_apply_inl]
      · obtain ⟨⟨x, k⟩, rfl⟩ := (wTwinPairEquiv α β γ).symm.surjective w
        rw [hσ_spec x k, ex2510204TwinFlipHom_apply_inr]
        rfl)
    exact ⟨(π, σ), by rw [← hh_eq, mul_inv_cancel_left]⟩
  exact Equiv.ofBijective
    (fun p ↦ ex2510204PermHom α β γ p.1 * ex2510204TwinFlipHom α β γ p.2)
    ⟨fun ⟨π₁, σ₁⟩ ⟨π₂, σ₂⟩ heq ↦ by
        have hπ : π₁ = π₂ := Equiv.ext fun x ↦ by
          have hx := RelIso.ext_iff.mp (congrArg Subtype.val heq) (Sum.inl (0, x))
          simpa only [Subgroup.coe_mul, RelIso.mul_apply, ex2510204TwinFlipHom_apply_inl,
            ex2510204PermHom_apply_inl, Fin.val_zero, ↓reduceIte, Sum.inl.injEq,
            Prod.mk.injEq, true_and] using hx
        subst hπ
        have hσ : σ₁ = σ₂ := funext fun x ↦ Equiv.ext fun k ↦ by
          have hk := mul_left_cancel heq
          have hk' := RelIso.ext_iff.mp (congrArg Subtype.val hk)
            (Sum.inr ((wTwinPairEquiv α β γ).symm (x, k)))
          simp only [ex2510204TwinFlipHom_apply_inr, Sum.inr.injEq] at hk'
          exact (Prod.mk.inj ((wTwinPairEquiv α β γ).symm.injective hk')).2
        exact Prod.ext rfl hσ,
      hdecomp⟩

/-- For `ex2510204Digraph α β γ`, `D.twinAutSubgroup` is isomorphic to `Fin m → Equiv.Perm (Fin 2)`
and embeds into `D.colorPreservingAut U` (`L456`). -/
noncomputable def ex2510204TwinAutSubgroupEquiv {m : ℕ} (α β γ : Equiv.Perm (Fin m)) :
    (Fin m → Equiv.Perm (Fin 2)) ≃* (ex2510204Digraph α β γ).twinAutSubgroup :=
  let D := ex2510204Digraph α β γ
  have hmem : ∀ σ : Fin m → Equiv.Perm (Fin 2),
      (ex2510204TwinFlipHom α β γ σ).1 ∈ D.twinAutSubgroup := fun σ v ↦ by
    rcases v with ⟨i, x⟩ | w
    · rw [ex2510204TwinFlipHom_apply_inl]
    · obtain ⟨⟨x, k⟩, rfl⟩ := (wTwinPairEquiv α β γ).symm.surjective w
      rw [ex2510204TwinFlipHom_apply_inr, sameNeighbor_iff, sameOutNeighbor_iff, sameInNeighbor_iff]
      refine ⟨fun z ↦ ?_, fun z ↦ ?_⟩
      · rcases z with ⟨i', x'⟩ | w'
        · simp [D, ex2510204Digraph_adj_inr_inl_iff]
        · simp [D, ex2510204Digraph]
      · rcases z with ⟨i', x'⟩ | w'
        · simp [D, ex2510204Digraph_adj_inl_inr_iff]
        · simp [D, ex2510204Digraph]
  let hom : (Fin m → Equiv.Perm (Fin 2)) →* D.twinAutSubgroup :=
    { toFun := fun σ ↦ ⟨(ex2510204TwinFlipHom α β γ σ).1, hmem σ⟩
      map_one' := Subtype.ext (congrArg (fun x ↦ (x.1 : D.Iso D))
        (ex2510204TwinFlipHom α β γ).map_one)
      map_mul' := fun σ₁ σ₂ ↦ Subtype.ext (congrArg (fun x ↦ (x.1 : D.Iso D))
        ((ex2510204TwinFlipHom α β γ).map_mul σ₁ σ₂)) }
  have hinj : Injective hom := fun σ₁ σ₂ heq ↦ funext fun x ↦ Equiv.ext fun k ↦ by
    have hk := RelIso.ext_iff.mp (congrArg Subtype.val heq)
      (Sum.inr ((wTwinPairEquiv α β γ).symm (x, k)))
    change (ex2510204TwinFlipHom α β γ σ₁).1 _ = (ex2510204TwinFlipHom α β γ σ₂).1 _ at hk
    simp only [ex2510204TwinFlipHom_apply_inr, Sum.inr.injEq] at hk
    exact (Prod.mk.inj ((wTwinPairEquiv α β γ).symm.injective hk)).2
  have hsurj : Surjective hom := fun g ↦ by
    have hfix0 : ∀ x : Fin m, g.1 (Sum.inl (0, x)) = Sum.inl (0, x) := fun x ↦ by
      have hs := g.2 (Sum.inl (0, x))
      have hadj : D.Adj (Sum.inl (0, x)) (Sum.inr (0, α x)) :=
        (ex2510204Digraph_adj_inl_inr_iff α β γ 0 x (0, α x)).mpr
          ⟨rfl, by simp [wTwinPairEquiv]⟩
      have hadj' := (sameOutNeighbor_iff.mp hs.sameOutNeighbor _).mpr hadj
      rcases hgx : g.1 (Sum.inl (0, x)) with ⟨i', x'⟩ | w'
      · rw [hgx, ex2510204Digraph_adj_inl_inr_iff] at hadj'
        have hi0 : i' = 0 := Fin.ext hadj'.1
        have hx' : x' = x := by simpa [wTwinPairEquiv] using hadj'.2.symm
        rw [hi0, hx']
      · rw [hgx] at hadj'; exact False.elim hadj'
    have hfix1 : ∀ y : Fin m, g.1 (Sum.inl (1, y)) = Sum.inl (1, y) := fun y ↦ by
      have hs := g.2 (Sum.inl (1, y))
      have hadj : D.Adj (Sum.inr (0, β.symm y)) (Sum.inl (1, y)) :=
        (ex2510204Digraph_adj_inr_inl_iff α β γ (0, β.symm y) 1 y).mpr
          ⟨rfl, by simp [wTwinPairEquiv]⟩
      have hadj' := (sameInNeighbor_iff.mp hs.sameInNeighbor _).mpr hadj
      rcases hgy : g.1 (Sum.inl (1, y)) with ⟨i', y'⟩ | w'
      · rw [hgy, ex2510204Digraph_adj_inr_inl_iff] at hadj'
        have hi1 : i' = 1 := Fin.ext hadj'.1
        have hy' : y' = y := by simpa [wTwinPairEquiv] using hadj'.2.symm
        rw [hi1, hy']
      · rw [hgy] at hadj'; exact False.elim hadj'
    have hpair : ∀ x : Fin m, ∀ k : Fin 2, ∃ k' : Fin 2,
        g.1 (Sum.inr ((wTwinPairEquiv α β γ).symm (x, k))) =
          Sum.inr ((wTwinPairEquiv α β γ).symm (x, k')) := fun x k ↦ by
      have hs := g.2 (Sum.inr ((wTwinPairEquiv α β γ).symm (x, k)))
      have hadj : D.Adj (Sum.inl (0, x)) (Sum.inr ((wTwinPairEquiv α β γ).symm (x, k))) :=
        (ex2510204Digraph_adj_inl_inr_iff α β γ _ _ _).mpr ⟨rfl, wTwinPairEquiv_fst_symm _ _ _ x k⟩
      have hadj' := (sameInNeighbor_iff.mp hs.sameInNeighbor _).mpr hadj
      rcases hgw : g.1 (Sum.inr ((wTwinPairEquiv α β γ).symm (x, k))) with a | w'
      · rw [hgw] at hadj'; exact False.elim hadj'
      · rw [hgw, ex2510204Digraph_adj_inl_inr_iff] at hadj'
        rcases p : wTwinPairEquiv α β γ w' with ⟨x', k'⟩
        have hx' : x' = x := by rw [← hadj'.2, p]
        subst hx'
        refine ⟨k', ?_⟩
        congr 2
        exact ((Equiv.symm_apply_eq (wTwinPairEquiv α β γ)).mpr p.symm).symm
    let σfn : Fin m → Fin 2 → Fin 2 := fun x k ↦ Classical.choose (hpair x k)
    have hσ_spec : ∀ x k, g.1 (Sum.inr ((wTwinPairEquiv α β γ).symm (x, k))) =
        Sum.inr ((wTwinPairEquiv α β γ).symm (x, σfn x k)) :=
      fun x k ↦ Classical.choose_spec (hpair x k)
    have hσ_inj : ∀ x, Injective (σfn x) := fun x k₁ k₂ hk ↦ by
      have heq : g.1 (Sum.inr ((wTwinPairEquiv α β γ).symm (x, k₁))) =
          g.1 (Sum.inr ((wTwinPairEquiv α β γ).symm (x, k₂))) := by
        rw [hσ_spec, hσ_spec, hk]
      exact (Prod.mk.inj
        ((wTwinPairEquiv α β γ).symm.injective (Sum.inr.inj (g.1.injective heq)))).2
    let σ : Fin m → Equiv.Perm (Fin 2) := fun x ↦
      Equiv.ofBijective (σfn x) ((Fintype.bijective_iff_injective_and_card _).mpr ⟨hσ_inj x, rfl⟩)
    refine ⟨σ, Subtype.ext (RelIso.ext fun v ↦ ?_)⟩
    rcases v with ⟨i, x⟩ | w
    · fin_cases i
      · change (ex2510204TwinFlipHom α β γ σ).1 (Sum.inl (0, x)) = g.1 (Sum.inl (0, x))
        rw [ex2510204TwinFlipHom_apply_inl, hfix0 x]
      · change (ex2510204TwinFlipHom α β γ σ).1 (Sum.inl (1, x)) = g.1 (Sum.inl (1, x))
        rw [ex2510204TwinFlipHom_apply_inl, hfix1 x]
    · obtain ⟨⟨x, k⟩, rfl⟩ := (wTwinPairEquiv α β γ).symm.surjective w
      change (ex2510204TwinFlipHom α β γ σ).1 (Sum.inr _) = _
      rw [ex2510204TwinFlipHom_apply_inr, hσ_spec x k]
      rfl
  MulEquiv.ofBijective hom ⟨hinj, hsurj⟩

/-- For every `m` and bijections `α, β, γ`, `Aut_I(ex2510204Digraph α β γ)` has 3 orbits:
`U₁`, `U₂`, and `W₁ ∪ W₂` (`L456`). For `m ≥ 1`, `(ex2510204PermHom α β γ).range` is a proper
subgroup of `Aut_I`. -/
theorem ex2510204_orbitRel_iff {m : ℕ} (α β γ : Equiv.Perm (Fin m))
    (u v : (Fin 2 × Fin m) ⊕ (Fin 2 × Fin m)) :
    MulAction.orbitRel
        ((ex2510204Digraph α β γ).colorPreservingAut (Set.range Sum.inl)) _ u v ↔
      (∃ x₁ x₂, u = Sum.inl (0, x₁) ∧ v = Sum.inl (0, x₂)) ∨
      (∃ x₁ x₂, u = Sum.inl (1, x₁) ∧ v = Sum.inl (1, x₂)) ∨
      (∃ w₁ w₂, u = Sum.inr w₁ ∧ v = Sum.inr w₂) := by
  let D := ex2510204Digraph α β γ
  have hsnk := (ex2510204Digraph_sources_and_sinks α β γ).2.1
  constructor
  · rintro ⟨g, hg⟩
    rcases v with ⟨i, x⟩ | w
    · fin_cases i
      · obtain ⟨x', hx'⟩ : ∃ x', g.1 (Sum.inl (0, x)) = Sum.inl (0, x') := by
          obtain ⟨⟨i', x'⟩, hx'⟩ := (g.2 (Sum.inl (0, x))).mpr ⟨(0, x), rfl⟩
          fin_cases i'
          · exact ⟨x', hx'.symm⟩
          · exfalso
            have h1 : D.IsSink (Sum.inl (1, x')) := (hsnk _).mpr ⟨x', rfl⟩
            change Sum.inl (1, x') = _ at hx'
            rw [hx'] at h1
            have hadj : D.Adj (Sum.inl (0, x)) (Sum.inr (0, α x)) :=
              (ex2510204Digraph_adj_inl_inr_iff α β γ 0 x (0, α x)).mpr
                ⟨rfl, by simp [wTwinPairEquiv]⟩
            exact h1 (g.1 (Sum.inr (0, α x))) (g.1.map_rel_iff.mpr hadj)
        exact .inl ⟨x', x, hg ▸ hx', rfl⟩
      · have h1 : D.IsSink (g.1 (Sum.inl (1, x))) := fun w hw ↦ by
          have hw' : D.Adj (Sum.inl (1, x)) (g.1.symm w) := by
            rw [← g.1.map_rel_iff]; simpa using hw
          exact ((hsnk _).mpr ⟨x, rfl⟩) (g.1.symm w) hw'
        obtain ⟨x', hx'⟩ := (hsnk (g.1 (Sum.inl (1, x)))).mp h1
        exact .inr (.inl ⟨x', x, hg ▸ hx', rfl⟩)
    · have hbip := (isTwoQBMG_ex2510204Digraph α β γ).1.isBipartiteWith
      obtain ⟨w', hw'⟩ := (hbip.mem_colorPreservingAut_iff_right.mp g.2 (Sum.inr w)).mpr ⟨w, rfl⟩
      exact .inr (.inr ⟨w', w, hg ▸ hw'.symm, rfl⟩)
  · rintro (⟨x₁, x₂, rfl, rfl⟩ | ⟨x₁, x₂, rfl, rfl⟩ | ⟨w₁, w₂, rfl, rfl⟩)
    · refine ⟨ex2510204PermHom α β γ (Equiv.swap x₁ x₂), ?_⟩
      change (ex2510204PermHom α β γ (Equiv.swap x₁ x₂)).1 (Sum.inl (0, x₂)) = Sum.inl (0, x₁)
      simp
    · let y₁ := (α.trans β).symm x₁
      let y₂ := (α.trans β).symm x₂
      refine ⟨ex2510204PermHom α β γ (Equiv.swap y₁ y₂), ?_⟩
      change (ex2510204PermHom α β γ (Equiv.swap y₁ y₂)).1 (Sum.inl (1, x₂)) = Sum.inl (1, x₁)
      simp [y₁, y₂]
    · obtain ⟨⟨x₁, k₁⟩, rfl⟩ := (wTwinPairEquiv α β γ).symm.surjective w₁
      obtain ⟨⟨x₂, k₂⟩, rfl⟩ := (wTwinPairEquiv α β γ).symm.surjective w₂
      refine ⟨ex2510204PermHom α β γ (Equiv.swap x₁ x₂) *
          ex2510204TwinFlipHom α β γ (fun _ ↦ Equiv.swap k₁ k₂), ?_⟩
      change (ex2510204PermHom α β γ (Equiv.swap x₁ x₂) *
          ex2510204TwinFlipHom α β γ (fun _ ↦ Equiv.swap k₁ k₂)).1 _ = _
      simp [Subgroup.coe_mul, RelIso.mul_apply]

/-- **Figure 6 (`figura6`, `L425-456`, `fig7.pdf`)**: `16`-vertex `(N2)`-trivial non-thin 2-qBMG
(`ex2510204Digraph` with `m = 4`, `α = (1 2)(3 4)`, `β = γ = id` up to block relabeling), whose
`Aut_I` has order `384`, `D.twinAutSubgroup ≃* (Fin 4 → Perm 2)` of order `16`, proper subgroup
`Γ ≃* Sym₄` of order `24`, and `3` `Aut_I`-orbits `U₁, U₂, W₁ ∪ W₂`. -/
@[expose] def fig6Digraph : Digraph ((Fin 2 × Fin 4) ⊕ (Fin 2 × Fin 4)) :=
  ex2510204Digraph (Equiv.swap 0 1 * Equiv.swap 2 3) 1 1

/-- Complete verification of all stated properties and errata for Figure 6 (`L416, L424-456`). -/
theorem fig6Digraph_properties :
    Fintype.card ((Fin 2 × Fin 4) ⊕ (Fin 2 × Fin 4)) = 16 ∧
    IsTwoQBMG fig6Digraph (Set.range Sum.inl) (Set.range Sum.inr) ∧
    IsN2Trivial fig6Digraph ∧
    ¬ IsN1Trivial fig6Digraph ∧
    ¬ IsN3Trivial fig6Digraph ∧
    ¬ fig6Digraph.IsTwinFree ∧
    Nat.card (fig6Digraph.colorPreservingAut (Set.range Sum.inl)) = 384 ∧
    Nonempty (fig6Digraph.twinAutSubgroup ≃* (Fin 4 → Equiv.Perm (Fin 2))) ∧
    (ex2510204PermHom (Equiv.swap (0 : Fin 4) 1 * Equiv.swap 2 3) 1 1).range < ⊤ ∧
    ∀ u v : (Fin 2 × Fin 4) ⊕ (Fin 2 × Fin 4),
      MulAction.orbitRel (fig6Digraph.colorPreservingAut (Set.range Sum.inl)) _ u v ↔
        (∃ x₁ x₂, u = Sum.inl (0, x₁) ∧ v = Sum.inl (0, x₂)) ∨
        (∃ x₁ x₂, u = Sum.inl (1, x₁) ∧ v = Sum.inl (1, x₂)) ∨
        (∃ w₁ w₂, u = Sum.inr w₁ ∧ v = Sum.inr w₂) := by
  let α : Equiv.Perm (Fin 4) := Equiv.swap 0 1 * Equiv.swap 2 3
  obtain ⟨h2q, hn2, hn1, hn3, _⟩ := isTwoQBMG_ex2510204Digraph α 1 1
  let eqv' : (Equiv.Perm (Fin 4) × (Fin 4 → Equiv.Perm (Fin 2))) ≃
      fig6Digraph.colorPreservingAut (Set.range Sum.inl) := ex2510204AutEquiv α 1 1
  have hcard : Nat.card (fig6Digraph.colorPreservingAut (Set.range Sum.inl)) = 384 := by
    rw [← Nat.card_congr eqv', Nat.card_eq_fintype_card,
      Fintype.card_prod, Fintype.card_perm, Fintype.card_pi, Fintype.card_perm,
      Fintype.card_fin]
    decide
  have hlt : (ex2510204PermHom α 1 1).range < ⊤ := by
    refine lt_top_iff_ne_top.mpr fun htop ↦ ?_
    let flip0 := ex2510204TwinFlipHom α 1 1 (fun x ↦ if x = 0 then Equiv.swap 0 1 else 1)
    have hmem : flip0 ∈ (ex2510204PermHom α 1 1).range := htop.symm ▸ Subgroup.mem_top _
    obtain ⟨π, hπ⟩ := hmem
    have h0 := RelIso.ext_iff.mp (congrArg Subtype.val hπ)
      (Sum.inr ((wTwinPairEquiv α 1 1).symm (0, 0)))
    simp only [ex2510204PermHom_apply_inr, ex2510204TwinFlipHom_apply_inr, flip0, ↓reduceIte,
      Equiv.swap_apply_left, Sum.inr.injEq] at h0
    have h1 := (Prod.mk.inj ((wTwinPairEquiv α 1 1).symm.injective h0)).2
    exact absurd h1 (by decide)
  exact ⟨by decide, h2q, hn2, hn1 (by decide), hn3 (by decide),
    not_isTwinFree_ex2510204Digraph (by decide) α 1 1, hcard,
    ⟨(ex2510204TwinAutSubgroupEquiv α 1 1).symm⟩, hlt, ex2510204_orbitRel_iff α 1 1⟩

end Example2510204

/-! ### 3. Figure 8 (`figura8`, `L492-573`) and `L571` Proper-Subgroup Erratum -/

section Figure8

/-- Diagonal bijections `f_{1,1}, f_{2,2}, f_{3,3}` in Figure 8 (`L493-512`, 0-based `Fin 3`). -/
@[expose] def fig8FDiag : Fin 3 → Equiv.Perm (Fin 3)
  | 0 => ⟨![1, 2, 0], ![2, 0, 1], fun x ↦ by fin_cases x <;> rfl, fun x ↦ by fin_cases x <;> rfl⟩
  | 1 => ⟨![0, 2, 1], ![0, 2, 1], fun x ↦ by fin_cases x <;> rfl, fun x ↦ by fin_cases x <;> rfl⟩
  | 2 => ⟨![0, 2, 1], ![0, 2, 1], fun x ↦ by fin_cases x <;> rfl, fun x ↦ by fin_cases x <;> rfl⟩

/-- Step bijections `g_{1,2}, g_{2,3}` in Figure 8 (`L514-525`, 0-based `Fin 3`). -/
@[expose] def fig8GStep : ∀ j : Fin 3, j.val + 1 < 3 → Equiv.Perm (Fin 3)
  | 0, _ => ⟨![0, 2, 1], ![0, 2, 1], fun x ↦ by fin_cases x <;> rfl, fun x ↦ by fin_cases x <;> rfl⟩
  | 1, _ => ⟨![1, 2, 0], ![2, 0, 1], fun x ↦ by fin_cases x <;> rfl, fun x ↦ by fin_cases x <;> rfl⟩

/-- **Figure 8 (`figura8`, `L492-573`)**: `18`-vertex proper thin 2-qBMG (`s = 3, m = 3`). -/
@[expose] def fig8Digraph : Digraph ((Fin 3 × Fin 3) ⊕ (Fin 3 × Fin 3)) :=
  layeredTwoQBMG fig8FDiag fig8GStep

/-- Verification of all composite tables `g_{1,3}, f_{1,2}, f_{2,3}, f_{1,3}` (`L527-554`) and
proper thin 2-qBMG structure (`L566`) for Figure 8. -/
theorem fig8Digraph_tables :
    Fintype.card ((Fin 3 × Fin 3) ⊕ (Fin 3 × Fin 3)) = 18 ∧
    IsProperTwoQBMG fig8Digraph (Set.range Sum.inl) (Set.range Sum.inr) ∧
    fig8Digraph.IsTwinFree ∧
    (∀ x : Fin 3, gBlock fig8FDiag fig8GStep 0 2 (by decide) (by decide) x = ![1, 2, 0] x) ∧
    (∀ x : Fin 3, fBlock fig8FDiag fig8GStep 0 1 (by decide) (by decide) x = ![1, 2, 0] x) ∧
    (∀ x : Fin 3, fBlock fig8FDiag fig8GStep 1 2 (by decide) (by decide) x = ![2, 0, 1] x) ∧
    (∀ x : Fin 3, fBlock fig8FDiag fig8GStep 0 2 (by decide) (by decide) x = ![1, 0, 2] x) :=
  ⟨by decide, isProperTwoQBMG_layeredTwoQBMG (by decide) (by decide) fig8FDiag fig8GStep,
    isTwinFree_layeredTwoQBMG fig8FDiag fig8GStep,
    fun x ↦ by fin_cases x <;> rfl,
    fun x ↦ by fin_cases x <;> rfl,
    fun x ↦ by fin_cases x <;> rfl,
    fun x ↦ by fin_cases x <;> rfl⟩

/-- For every `s ≥ 1` and every `s`-layer choice `fDiag, gStep`, the subgroup `Γ` is the entire
color-preserving automorphism group `Aut_I(D)`. -/
theorem layeredTwoQBMGPermHom_range_eq_top {s m : ℕ} (hs : 1 ≤ s)
    (fDiag : Fin s → Equiv.Perm (Fin m))
    (gStep : ∀ j : Fin s, j.val + 1 < s → Equiv.Perm (Fin m)) :
    (layeredTwoQBMGPermHom fDiag gStep).range = ⊤ :=
  MonoidHom.range_eq_top.mpr (surjective_layeredTwoQBMGPermHom hs fDiag gStep)

/-- **Erratum witness for Figure 8 caption (`L571`)**: `Aut_I(fig8Digraph)` is isomorphic to
`Equiv.Perm (Fin 3)` of order `6`, and `Γ = Aut_I(fig8Digraph)` (not a proper subgroup). -/
theorem fig8Digraph_aut_eq_six_and_gamma_eq_top :
    Nonempty (Equiv.Perm (Fin 3) ≃* fig8Digraph.colorPreservingAut (Set.range Sum.inl)) ∧
    Nat.card (fig8Digraph.colorPreservingAut (Set.range Sum.inl)) = 6 ∧
    (layeredTwoQBMGPermHom fig8FDiag fig8GStep).range = ⊤ ∧
    ¬ (layeredTwoQBMGPermHom fig8FDiag fig8GStep).range < ⊤ := by
  let eqv' : Equiv.Perm (Fin 3) ≃* fig8Digraph.colorPreservingAut (Set.range Sum.inl) :=
    colorPreservingAutLayeredEquiv (by decide) fig8FDiag fig8GStep
  have hcard : Nat.card (fig8Digraph.colorPreservingAut (Set.range Sum.inl)) = 6 := by
    rw [← Nat.card_congr eqv'.toEquiv, Nat.card_eq_fintype_card, Fintype.card_perm,
      Fintype.card_fin]
    decide
  have htop := layeredTwoQBMGPermHom_range_eq_top (by decide) fig8FDiag fig8GStep
  exact ⟨⟨eqv'⟩, hcard, htop, by rw [htop]; exact lt_irrefl ⊤⟩

end Figure8

end Papers.arxiv_2502_18944
