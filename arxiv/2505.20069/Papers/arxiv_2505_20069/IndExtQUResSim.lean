module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Leroy Chew, Tomáš Peitl, "Better Extension
   Variables in DQBF via Independence", arXiv:2505.20069, https://arxiv.org/abs/2505.20069.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2505_20069.IndExtQURes
import Mathlib.Tactic.Linarith

/-!
# NAND Circuit Encoding and Subclause Resolution for `IndExt QU-Res`

This module provides the propositional resolution engine (`ImpliesIn`, `impliesIn_of_small`) and
unconditional NAND circuit encoding (`NandGate`, `NandEnc`, `init_false_const`, `encodeProp`,
`nandEnc_equiv`, `nandEnc_subst_bool`) used to prove **Theorem 3 (`⇒`, `mainlncs.tex:956–964`)**
in `IndExtQUResThm3.lean`.

## Main definitions

- `Papers.arxiv_2505_20069.IndExtQUResGrows`: monotonic growth combinator for `IndExt QU-Res`.
- `Papers.arxiv_2505_20069.ImpliesIn`: tautology-or-subclause membership predicate.
- `Papers.arxiv_2505_20069.NandGate`, `Papers.arxiv_2505_20069.NandEnc`: NAND circuit encoding.

## Main results

- `Papers.arxiv_2505_20069.impliesIn_of_small`: complete small-width propositional resolution.
- `Papers.arxiv_2505_20069.encodeProp`, `Papers.arxiv_2505_20069.nandEnc_equiv`,
  `Papers.arxiv_2505_20069.nandEnc_subst_bool`: NAND encoding and equivalence/substitution.
-/

public section

namespace Papers.arxiv_2505_20069

open Cslib.Logic.PL

variable {V : Type*}

/-! ### 1. Monotonic growth combinator and `ImpliesIn` subclause-resolution engine -/

/-- `(pfx2, π₂)` extends `(pfx1, π₁)` by at most `Δsteps` valid `IndExt QU-Res` steps, introducing
only clauses whose variables lie in `pfx2.allVars`. -/
@[expose] def IndExtQUResGrows [DecidableEq V] (pfx0 : DQBFPrefix V) (φ : CNF V)
    (pfx1 : DQBFPrefix V) (π₁ : List (Clause V))
    (pfx2 : DQBFPrefix V) (π₂ : List (Clause V)) (Δsteps : ℕ) : Prop :=
  pfx1.Extends pfx2 ∧
  (∃ M, π₂ = M ++ π₁ ∧ ∀ C ∈ M, ∀ l ∈ C, l.1 ∈ pfx2.allVars) ∧
  ∀ s, IndExtQUResProof pfx0 φ pfx1 π₁ s →
    ∃ s', s' ≤ s + Δsteps ∧ IndExtQUResProof pfx0 φ pfx2 π₂ s'

namespace IndExtQUResGrows

variable [DecidableEq V] {pfx0 pfx1 pfx2 pfx3 : DQBFPrefix V} {φ : CNF V}
  {π₁ π₂ π₃ : List (Clause V)} {d₁ d₂ : ℕ}

theorem refl : IndExtQUResGrows pfx0 φ pfx1 π₁ pfx1 π₁ 0 :=
  ⟨DQBFPrefix.Extends.refl _, ⟨[], rfl, by simp⟩, fun s hs => ⟨s, le_rfl, hs⟩⟩

theorem mono (h : IndExtQUResGrows pfx0 φ pfx1 π₁ pfx2 π₂ d₁) (hd : d₁ ≤ d₂) :
    IndExtQUResGrows pfx0 φ pfx1 π₁ pfx2 π₂ d₂ :=
  ⟨h.1, h.2.1, fun s hs => by
    obtain ⟨s', hs', hp'⟩ := h.2.2 s hs
    exact ⟨s', hs'.trans (by omega), hp'⟩⟩

theorem trans (h₁ : IndExtQUResGrows pfx0 φ pfx1 π₁ pfx2 π₂ d₁)
    (h₂ : IndExtQUResGrows pfx0 φ pfx2 π₂ pfx3 π₃ d₂) :
    IndExtQUResGrows pfx0 φ pfx1 π₁ pfx3 π₃ (d₁ + d₂) := by
  obtain ⟨he1, ⟨M₁, rfl, hV1⟩, hr1⟩ := h₁
  obtain ⟨he2, ⟨M₂, rfl, hV2⟩, hr2⟩ := h₂
  refine ⟨he1.trans he2, ⟨M₂ ++ M₁, (List.append_assoc M₂ M₁ π₁).symm, fun C hC l hl => ?_⟩,
    fun s hs => ?_⟩
  · rcases List.mem_append.1 hC with h | h
    · exact hV2 C h l hl
    · exact (Finset.union_subset_union he2.1 he2.2.1) (hV1 C h l hl)
  · obtain ⟨s₁, hs₁, hp₁⟩ := hr1 s hs
    obtain ⟨s₂, hs₂, hp₂⟩ := hr2 s₁ hp₁
    exact ⟨s₂, hs₂.trans (by omega), hp₂⟩

theorem subset (h : IndExtQUResGrows pfx0 φ pfx1 π₁ pfx2 π₂ d₁) : π₁ ⊆ π₂ := by
  obtain ⟨_, ⟨M, rfl, _⟩, _⟩ := h
  exact List.subset_append_right M π₁

theorem varsInPrefix (h : IndExtQUResGrows pfx0 φ pfx1 π₁ pfx2 π₂ d₁)
    (hπ₁ : ∀ C ∈ π₁, ∀ l ∈ C, l.1 ∈ pfx1.allVars) :
    ∀ C ∈ π₂, ∀ l ∈ C, l.1 ∈ pfx2.allVars := by
  obtain ⟨he, ⟨M, rfl, hV⟩, _⟩ := h
  intro C hC l hl
  rcases List.mem_append.1 hC with h | h
  · exact hV C h l hl
  · exact (Finset.union_subset_union he.1 he.2.1) (hπ₁ C h l hl)

theorem addAx {C : Clause V} (hC : C ∈ φ) (hCv : ∀ l ∈ C, l.1 ∈ pfx1.allVars) :
    IndExtQUResGrows pfx0 φ pfx1 π₁ pfx1 (C :: π₁) 1 :=
  ⟨DQBFPrefix.Extends.refl _, ⟨[C], rfl, fun D hD => by rw [List.mem_singleton.1 hD]; exact hCv⟩,
    fun s hs => ⟨s + 1, le_rfl, hs.ax hC⟩⟩

theorem addRes {C₁ C₂ : Clause V} {x : V} (h1 : C₁ ∈ π₁) (h2 : C₂ ∈ π₁)
    (hx1 : (x, true) ∈ C₁) (hx2 : (x, false) ∈ C₂)
    (hV1 : ∀ l ∈ C₁, l.1 ∈ pfx1.allVars) (hV2 : ∀ l ∈ C₂, l.1 ∈ pfx1.allVars) :
    IndExtQUResGrows pfx0 φ pfx1 π₁ pfx1 (C₁.resolvent C₂ x :: π₁) 1 := by
  refine ⟨DQBFPrefix.Extends.refl _, ⟨[C₁.resolvent C₂ x], rfl, fun D hD l hl => ?_⟩,
    fun s hs => ⟨s + 1, le_rfl, hs.res h1 h2 hx1 hx2⟩⟩
  rw [List.mem_singleton.1 hD] at hl
  rcases List.mem_append.1 hl with h | h
  · exact hV1 l (List.mem_filter.1 h).1
  · exact hV2 l (List.mem_filter.1 h).1

theorem addRed {C : Clause V} {u : V} (b : Bool) (hC : C ∈ π₁) (hu : u ∈ pfx1.univVars)
    (hnot : (u, !b) ∉ C) (hnd : ∀ l ∈ C, l.1 ∈ pfx1.existVars → u ∉ pfx1.deps l.1)
    (hCv : ∀ l ∈ C, l.1 ∈ pfx1.allVars) :
    IndExtQUResGrows pfx0 φ pfx1 π₁ pfx1 (C.filter (· ≠ (u, b)) :: π₁) 1 :=
  ⟨DQBFPrefix.Extends.refl _,
    ⟨[C.filter (· ≠ (u, b))], rfl, fun D hD l hl => by
      rw [List.mem_singleton.1 hD] at hl
      exact hCv l (List.mem_filter.1 hl).1⟩,
    fun s hs => ⟨s + 1, le_rfl, hs.red hC hu hnot hnd⟩⟩

theorem addWeakenUniv {u : V}
    (hφ : ∀ C ∈ φ, ∀ l ∈ C, l.1 ∈ pfx0.allVars)
    (hπ₁ : ∀ C ∈ π₁, ∀ l ∈ C, l.1 ∈ pfx1.allVars)
    (hext0 : pfx0.Extends pfx1) (hu : u ∉ pfx1.allVars) :
    have huE : u ∉ pfx1.existVars := fun h => hu (Finset.mem_union_right _ h)
    IndExtQUResGrows pfx0 φ pfx1 π₁ (pfx1.addUniv u huE) π₁ 1 := by
  intro huE
  have huU : u ∉ pfx1.univVars := fun h => hu (Finset.mem_union_left _ h)
  have hφu : ∀ C ∈ φ, ∀ l ∈ C, l.1 ≠ u := fun C hC l hl heq =>
    hu ((Finset.union_subset_union hext0.1 hext0.2.1) (heq ▸ hφ C hC l hl))
  have hπu : ∀ C ∈ π₁, ∀ l ∈ C, l.1 ≠ u := fun C hC l hl heq => hu (heq ▸ hπ₁ C hC l hl)
  exact ⟨DQBFPrefix.extends_addUniv pfx1 u huE, ⟨[], rfl, by simp⟩,
    fun s hs => ⟨s + 1, le_rfl, hs.weakenUniv huU huE hφu hπu⟩⟩

theorem addWeakenExist {x : V} {D : Finset V}
    (hφ : ∀ C ∈ φ, ∀ l ∈ C, l.1 ∈ pfx0.allVars)
    (hπ₁ : ∀ C ∈ π₁, ∀ l ∈ C, l.1 ∈ pfx1.allVars)
    (hext0 : pfx0.Extends pfx1) (hx : x ∉ pfx1.allVars) (hD : D ⊆ pfx1.univVars) :
    have hxU : x ∉ pfx1.univVars := fun h => hx (Finset.mem_union_left _ h)
    have hxE : x ∉ pfx1.existVars := fun h => hx (Finset.mem_union_right _ h)
    IndExtQUResGrows pfx0 φ pfx1 π₁ (pfx1.addExist x D hxU hxE hD) π₁ 1 := by
  intro hxU hxE
  have hφx : ∀ C ∈ φ, ∀ l ∈ C, l.1 ≠ x := fun C hC l hl heq =>
    hx ((Finset.union_subset_union hext0.1 hext0.2.1) (heq ▸ hφ C hC l hl))
  have hπx : ∀ C ∈ π₁, ∀ l ∈ C, l.1 ≠ x := fun C hC l hl heq => hx (heq ▸ hπ₁ C hC l hl)
  exact ⟨DQBFPrefix.extends_addExist pfx1 x D hxU hxE hD, ⟨[], rfl, by simp⟩,
    fun s hs => ⟨s + 1, le_rfl, hs.weakenExist hxU hxE hD hφx hπx⟩⟩

theorem addIndExt {α : List (Literal V)} {v : V} {y₁ y₂ : Literal V}
    (hφ : ∀ C ∈ φ, ∀ l ∈ C, l.1 ∈ pfx0.allVars)
    (hπ₁ : ∀ C ∈ π₁, ∀ l ∈ C, l.1 ∈ pfx1.allVars)
    (hext0 : pfx0.Extends pfx1) (hv : v ∉ pfx1.allVars)
    (hα : ∀ l ∈ α, l.1 ∈ pfx1.univVars) (hy₁ : y₁.1 ∈ pfx1.allVars) (hy₂ : y₂.1 ∈ pfx1.allVars) :
    have hvU : v ∉ pfx1.univVars := fun h => hv (Finset.mem_union_left _ h)
    have hvE : v ∉ pfx1.existVars := fun h => hv (Finset.mem_union_right _ h)
    IndExtQUResGrows pfx0 φ pfx1 π₁
      (pfx1.addExist v (indExtDepSet pfx1 α [y₁.negate, y₂.negate]) hvU hvE
        (indExtDepSet_subset_univ pfx1 α [y₁.negate, y₂.negate]))
      (indExtNandClause3 α v y₁ y₂ ::
       indExtNandClause2 α v y₂ ::
       indExtNandClause1 α v y₁ :: π₁) 1 := by
  intro hvU hvE
  have hφv : ∀ C ∈ φ, ∀ l ∈ C, l.1 ≠ v := fun C hC l hl heq =>
    hv ((Finset.union_subset_union hext0.1 hext0.2.1) (heq ▸ hφ C hC l hl))
  have hπv : ∀ C ∈ π₁, ∀ l ∈ C, l.1 ≠ v := fun C hC l hl heq => hv (heq ▸ hπ₁ C hC l hl)
  set pfx2 := pfx1.addExist v (indExtDepSet pfx1 α [y₁.negate, y₂.negate]) hvU hvE
    (indExtDepSet_subset_univ pfx1 α [y₁.negate, y₂.negate])
  have hext12 : pfx1.Extends pfx2 := DQBFPrefix.extends_addExist _ _ _ _ _ _
  have hall12 : pfx1.allVars ⊆ pfx2.allVars := Finset.union_subset_union hext12.1 hext12.2.1
  have hv2 : v ∈ pfx2.allVars := Finset.mem_union_right _ (Finset.mem_insert_self v _)
  refine ⟨hext12, ⟨[indExtNandClause3 α v y₁ y₂, indExtNandClause2 α v y₂,
    indExtNandClause1 α v y₁], rfl, fun C hC l hl => ?_⟩,
    fun s hs => ⟨s + 1, le_rfl, hs.indExt hvU hvE hφv hπv hα hy₁ hy₂⟩⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hC
  rcases hC with rfl | rfl | rfl
  · simp only [indExtNandClause3_eq_append, List.mem_append, List.mem_map, List.mem_cons,
      List.not_mem_nil, or_false] at hl
    rcases hl with ⟨k, hk, rfl⟩ | rfl | rfl | rfl
    · exact hall12 (Finset.mem_union_left _ (by simpa [Std.Sat.Literal.negate] using hα k hk))
    · exact hv2
    · exact hall12 (by simpa [Std.Sat.Literal.negate] using hy₁)
    · exact hall12 (by simpa [Std.Sat.Literal.negate] using hy₂)
  · simp only [indExtNandClause2_eq_append, List.mem_append, List.mem_map, List.mem_cons,
      List.not_mem_nil, or_false] at hl
    rcases hl with ⟨k, hk, rfl⟩ | rfl | rfl
    · exact hall12 (Finset.mem_union_left _ (by simpa [Std.Sat.Literal.negate] using hα k hk))
    · exact hv2
    · exact hall12 hy₂
  · simp only [indExtNandClause1_eq_append, List.mem_append, List.mem_map, List.mem_cons,
      List.not_mem_nil, or_false] at hl
    rcases hl with ⟨k, hk, rfl⟩ | rfl | rfl
    · exact hall12 (Finset.mem_union_left _ (by simpa [Std.Sat.Literal.negate] using hα k hk))
    · exact hv2
    · exact hall12 hy₁

end IndExtQUResGrows

/-- Either `C` is tautological or `π` already contains a subclause `D ⊆ C`. -/
@[expose] def ImpliesIn (π : List (Clause V)) (C : Clause V) : Prop :=
  (∃ l, l ∈ C ∧ l.negate ∈ C) ∨ (∃ D ∈ π, D ⊆ C)

theorem ImpliesIn.mono {π₁ π₂ : List (Clause V)} {C₁ C₂ : Clause V}
    (h : ImpliesIn π₁ C₁) (hπ : π₁ ⊆ π₂) (hC : C₁ ⊆ C₂) : ImpliesIn π₂ C₂ := by
  rcases h with ⟨l, h1, h2⟩ | ⟨D, hD, hsub⟩
  · exact Or.inl ⟨l, hC h1, hC h2⟩
  · exact Or.inr ⟨D, hπ hD, fun x hx => hC (hsub hx)⟩

theorem ImpliesIn.of_mem {π : List (Clause V)} {C : Clause V} (h : C ∈ π) :
    ImpliesIn π C :=
  Or.inr ⟨C, h, fun _ x => x⟩

theorem ImpliesIn.resolve [DecidableEq V] {pfx0 pfx1 : DQBFPrefix V} {φ : CNF V}
    {π₁ : List (Clause V)} {R : Clause V} {x : V}
    (hπ₁ : ∀ C ∈ π₁, ∀ l ∈ C, l.1 ∈ pfx1.allVars)
    (h1 : ImpliesIn π₁ ((x, true) :: R)) (h2 : ImpliesIn π₁ ((x, false) :: R)) :
    ∃ π₂, IndExtQUResGrows pfx0 φ pfx1 π₁ pfx1 π₂ 1 ∧ ImpliesIn π₂ R := by
  have htaut : ∀ b : Bool, (∃ l : Literal V, l ∈ (x, b) :: R ∧ l.negate ∈ (x, b) :: R) →
      (∃ l : Literal V, l ∈ R ∧ l.negate ∈ R) ∨ (x, !b) ∈ R := by
    rintro b ⟨l, hA, hB⟩
    rcases List.mem_cons.1 hA with rfl | hA
    · rcases List.mem_cons.1 hB with hEq | hB
      · cases b <;>
          (dsimp [Std.Sat.Literal.negate] at hEq; exact Bool.noConfusion (congrArg Prod.snd hEq))
      · exact Or.inr hB
    · rcases List.mem_cons.1 hB with hEq | hB
      · have hne : l = (x, !b) := by
          rcases l with ⟨v, c⟩
          simp only [Std.Sat.Literal.negate, Prod.mk.injEq] at hEq
          cases b <;> cases c <;> simp_all
        exact Or.inr (hne ▸ hA)
      · exact Or.inl ⟨l, hA, hB⟩
  rcases h1 with h1t | ⟨D₁, hD₁, hsub1⟩
  · rcases htaut true h1t with hRt | hxf
    · exact ⟨π₁, IndExtQUResGrows.refl.mono (by omega), Or.inl hRt⟩
    · exact ⟨π₁, IndExtQUResGrows.refl.mono (by omega), h2.mono (fun _ x => x) fun l hl => by
        rcases List.mem_cons.1 hl with rfl | hl
        · exact hxf
        · exact hl⟩
  · rcases h2 with h2t | ⟨D₂, hD₂, hsub2⟩
    · rcases htaut false h2t with hRt | hxt
      · exact ⟨π₁, IndExtQUResGrows.refl.mono (by omega), Or.inl hRt⟩
      · exact ⟨π₁, IndExtQUResGrows.refl.mono (by omega),
          ImpliesIn.mono (Or.inr ⟨D₁, hD₁, hsub1⟩) (fun _ x => x) fun l hl => by
            rcases List.mem_cons.1 hl with rfl | hl
            · exact hxt
            · exact hl⟩
    · by_cases hx1 : (x, true) ∈ D₁
      · by_cases hx2 : (x, false) ∈ D₂
        · refine ⟨D₁.resolvent D₂ x :: π₁,
            IndExtQUResGrows.addRes hD₁ hD₂ hx1 hx2 (hπ₁ D₁ hD₁) (hπ₁ D₂ hD₂),
            Or.inr ⟨D₁.resolvent D₂ x, List.mem_cons_self, fun l hl => ?_⟩⟩
          rcases List.mem_append.1 hl with h | h
          · obtain ⟨hl1, hne⟩ := List.mem_filter.1 h
            rcases List.mem_cons.1 (hsub1 hl1) with rfl | hlR
            · simp at hne
            · exact hlR
          · obtain ⟨hl2, hne⟩ := List.mem_filter.1 h
            rcases List.mem_cons.1 (hsub2 hl2) with rfl | hlR
            · simp at hne
            · exact hlR
        · refine ⟨π₁, IndExtQUResGrows.refl.mono (by omega),
            Or.inr ⟨D₂, hD₂, fun l hl => ?_⟩⟩
          rcases List.mem_cons.1 (hsub2 hl) with rfl | hlR
          · exact absurd hl hx2
          · exact hlR
      · refine ⟨π₁, IndExtQUResGrows.refl.mono (by omega),
          Or.inr ⟨D₁, hD₁, fun l hl => ?_⟩⟩
        rcases List.mem_cons.1 (hsub1 hl) with rfl | hlR
        · exact absurd hl hx1
        · exact hlR

/-- Complete propositional resolution over a small variable list `vs`: if `Γ ⊆ π₁` is
unsatisfiable under every valuation satisfying `ρ` and all variables of `Γ` lie in
`vs ∪ ρ.map Prod.fst`, then `ImpliesIn π₂ (ρ.map negate)` is derived in `≤ 2 ^ |vs| - 1` steps. -/
private theorem res_of_unsat [DecidableEq V] {pfx0 pfx1 : DQBFPrefix V} {φ : CNF V}
    {π₁ : List (Clause V)} (Γ : List (Clause V)) (vs : List V) (ρ : List (Literal V))
    (hπ₁ : ∀ C ∈ π₁, ∀ l ∈ C, l.1 ∈ pfx1.allVars)
    (hΓ : ∀ C ∈ Γ, C ∈ π₁)
    (hvars : ∀ C ∈ Γ, ∀ l ∈ C, l.1 ∈ vs ∨ l.1 ∈ ρ.map Prod.fst)
    (hunsat : ∀ τ : V → Bool, (∀ l ∈ ρ, Literal.eval τ l = true) → ∃ C ∈ Γ, C.eval τ = false) :
    ∃ π₂, IndExtQUResGrows pfx0 φ pfx1 π₁ pfx1 π₂ (2 ^ vs.length - 1) ∧
      ImpliesIn π₂ (ρ.map Std.Sat.Literal.negate) := by
  induction vs generalizing ρ π₁ with
  | nil =>
    by_cases hcons : ∃ l ∈ ρ, l.negate ∈ ρ
    · obtain ⟨l, h1, h2⟩ := hcons
      refine ⟨π₁, IndExtQUResGrows.refl.mono (by omega), Or.inl ⟨l.negate,
        List.mem_map_of_mem h1, ?_⟩⟩
      have heq : l.negate.negate = l := by rcases l with ⟨v, b⟩; cases b <;> rfl
      rw [heq]
      exact List.mem_map.2 ⟨l.negate, h2, heq⟩
    · push Not at hcons
      let τ : V → Bool := fun v => decide ((v, true) ∈ ρ)
      have hτ : ∀ l ∈ ρ, Literal.eval τ l = true := fun l hl => by
        rcases l with ⟨v, b⟩
        rw [← eval_litToProp]
        cases b
        · have hnt : (v, true) ∉ ρ := fun h => hcons (v, false) hl h
          rw [litToProp_false, eval_neg, Proposition.eval_atom_bool]
          simp [τ, hnt]
        · rw [litToProp_true, Proposition.eval_atom_bool]
          simp [τ, hl]
      obtain ⟨C, hCΓ, hCfalse⟩ := hunsat τ hτ
      refine ⟨π₁, IndExtQUResGrows.refl.mono (by omega), Or.inr ⟨C, hΓ C hCΓ, fun l hl => ?_⟩⟩
      have hl_mem : l.1 ∈ ρ.map Prod.fst := (hvars C hCΓ l hl).resolve_left List.not_mem_nil
      obtain ⟨l', hl'ρ, hfst⟩ := List.mem_map.1 hl_mem
      have hl_false : Literal.eval τ l = false := by
        simp only [Clause.eval, List.any_eq_false] at hCfalse
        exact Bool.eq_false_iff.2 (hCfalse l hl)
      have hl'_true : Literal.eval τ l' = true := hτ l' hl'ρ
      have hneg : l = Std.Sat.Literal.negate l' := by
        rcases l with ⟨v, b⟩; rcases l' with ⟨v', b'⟩
        dsimp only at hfst; subst hfst
        rw [← eval_litToProp] at hl_false hl'_true
        cases b <;> cases b' <;>
          simp_all [litToProp_true, litToProp_false, Std.Sat.Literal.negate]
      rw [hneg]
      exact List.mem_map_of_mem hl'ρ
  | cons v vs ih =>
    have hvars' : ∀ b : Bool, ∀ C ∈ Γ, ∀ l ∈ C, l.1 ∈ vs ∨ l.1 ∈ ((v, b) :: ρ).map Prod.fst := by
      intro b C hC l hl
      rcases hvars C hC l hl with h | h
      · rcases List.mem_cons.1 h with rfl | h'
        · exact Or.inr List.mem_cons_self
        · exact Or.inl h'
      · exact Or.inr (List.mem_cons_of_mem _ h)
    obtain ⟨π₂, hg₁, himp1⟩ := ih ((v, true) :: ρ) hπ₁ hΓ (hvars' true) fun τ hτ =>
      hunsat τ fun l hl => hτ l (List.mem_cons_of_mem _ hl)
    have hπ₂ : ∀ C ∈ π₂, ∀ l ∈ C, l.1 ∈ pfx1.allVars := hg₁.varsInPrefix hπ₁
    obtain ⟨π₃, hg₂, himp2⟩ := ih ((v, false) :: ρ) hπ₂ (fun C hC => hg₁.subset (hΓ C hC))
      (hvars' false) fun τ hτ => hunsat τ fun l hl => hτ l (List.mem_cons_of_mem _ hl)
    have hπ₃ : ∀ C ∈ π₃, ∀ l ∈ C, l.1 ∈ pfx1.allVars := hg₂.varsInPrefix hπ₂
    have himp1' : ImpliesIn π₃ ((v, false) :: ρ.map Std.Sat.Literal.negate) :=
      himp1.mono hg₂.subset (fun _ x => x)
    have himp2' : ImpliesIn π₃ ((v, true) :: ρ.map Std.Sat.Literal.negate) := himp2
    obtain ⟨π₄, hg₃, himp3⟩ := ImpliesIn.resolve (pfx0 := pfx0) (φ := φ) hπ₃ himp2' himp1'
    refine ⟨π₄, ((hg₁.trans hg₂).trans hg₃).mono ?_, himp3⟩
    simp only [List.length_cons, Nat.pow_succ]
    have hp1 : 1 ≤ 2 ^ vs.length := Nat.one_le_pow _ _ (by omega)
    omega

/-! ### 2. NAND circuit encoding of arbitrary propositional formulas -/

/-- The three unconditional NAND gate clauses encoding `g ↔ ¬(y₁ ∧ y₂)`. -/
@[expose] def NandGate (π : List (Clause V)) (g : V) (y₁ y₂ : Literal V) : Prop :=
  [(g, true), y₁] ∈ π ∧ [(g, true), y₂] ∈ π ∧ [(g, false), y₁.negate, y₂.negate] ∈ π

theorem NandGate.mono {π₁ π₂ : List (Clause V)} {g : V} {y₁ y₂ : Literal V}
    (h : NandGate π₁ g y₁ y₂) (hsub : π₁ ⊆ π₂) : NandGate π₂ g y₁ y₂ :=
  ⟨hsub h.1, hsub h.2.1, hsub h.2.2⟩

theorem NandGate.eval_eq {g : V} {y₁ y₂ : Literal V} {τ : V → Bool}
    (h1 : Clause.eval τ [(g, true), y₁] = true)
    (h2 : Clause.eval τ [(g, true), y₂] = true)
    (h3 : Clause.eval τ [(g, false), y₁.negate, y₂.negate] = true) :
    τ g = !(Literal.eval τ y₁ && Literal.eval τ y₂) := by
  simp only [Clause.eval, List.any_cons, List.any_nil, Bool.or_false, Bool.or_eq_true] at h1 h2 h3
  rw [← eval_litToProp τ (g, true), litToProp_true, Proposition.eval_atom_bool] at h1 h2
  rw [← eval_litToProp τ (g, false), litToProp_false, eval_neg, Proposition.eval_atom_bool] at h3
  have hn : ∀ y : Literal V, Literal.eval τ y.negate = !(Literal.eval τ y) := fun y => by
    rw [← eval_litToProp, ← eval_litToProp]
    rcases y with ⟨u, b⟩; cases b <;> simp [Std.Sat.Literal.negate, litToProp_true, litToProp_false]
  rw [hn, hn] at h3
  cases hg : τ g <;> cases hy1 : Literal.eval τ y₁ <;> cases hy2 : Literal.eval τ y₂ <;> simp_all

/-- Inductive witness that literal `e` encodes formula `A` (under variable renaming `ρ`) via
unconditional NAND gates already present in `π`, with constant-false atom `f`. -/
inductive NandEnc (pfx : DQBFPrefix ℕ) (π : List (Clause ℕ)) (f : ℕ) (ρ : ℕ → ℕ) :
    Proposition ℕ → Literal ℕ → Prop
  | falsum :
      f ∈ pfx.existVars → pfx.deps f = ∅ → [(f, false)] ∈ π →
      NandEnc pfx π f ρ .falsum (f, true)
  | atom (v : ℕ) :
      ρ v ∈ pfx.allVars →
      NandEnc pfx π f ρ (.atom v) (ρ v, true)
  | or {A B : Proposition ℕ} {l₁ l₂ : Literal ℕ} {g : ℕ} :
      NandEnc pfx π f ρ A l₁ → NandEnc pfx π f ρ B l₂ →
      NandGate π g l₁.negate l₂.negate →
      g ∈ pfx.existVars → pfx.deps g = pfx.depSet l₁.1 ∪ pfx.depSet l₂.1 →
      NandEnc pfx π f ρ (.or A B) (g, true)
  | imp {A B : Proposition ℕ} {l₁ l₂ : Literal ℕ} {g : ℕ} :
      NandEnc pfx π f ρ A l₁ → NandEnc pfx π f ρ B l₂ →
      NandGate π g l₁ l₂.negate →
      g ∈ pfx.existVars → pfx.deps g = pfx.depSet l₁.1 ∪ pfx.depSet l₂.1 →
      NandEnc pfx π f ρ (.imp A B) (g, true)
  | and {A B : Proposition ℕ} {l₁ l₂ : Literal ℕ} {g₁ g₂ : ℕ} :
      NandEnc pfx π f ρ A l₁ → NandEnc pfx π f ρ B l₂ →
      NandGate π g₁ l₁ l₂ → NandGate π g₂ (g₁, true) (g₁, true) →
      g₁ ∈ pfx.existVars → g₂ ∈ pfx.existVars →
      pfx.deps g₁ = pfx.depSet l₁.1 ∪ pfx.depSet l₂.1 → pfx.deps g₂ = pfx.depSet g₁ →
      NandEnc pfx π f ρ (.and A B) (g₂, true)

theorem NandEnc.var_in_allVars {pfx : DQBFPrefix ℕ} {π : List (Clause ℕ)} {f : ℕ}
    {ρ : ℕ → ℕ} {A : Proposition ℕ} {e : Literal ℕ} (h : NandEnc pfx π f ρ A e) :
    e.1 ∈ pfx.allVars := by
  cases h with
  | falsum hf _ _ => exact Finset.mem_union_right _ hf
  | atom _ hv => exact hv
  | or _ _ _ hg _ => exact Finset.mem_union_right _ hg
  | imp _ _ _ hg _ => exact Finset.mem_union_right _ hg
  | and _ _ _ _ _ hg₂ _ _ => exact Finset.mem_union_right _ hg₂

theorem NandEnc.mono {pfx1 pfx2 : DQBFPrefix ℕ} {π₁ π₂ : List (Clause ℕ)} {f : ℕ}
    {ρ : ℕ → ℕ} {A : Proposition ℕ} {e : Literal ℕ}
    (h : NandEnc pfx1 π₁ f ρ A e) (hext : pfx1.Extends pfx2) (hπ : π₁ ⊆ π₂) :
    NandEnc pfx2 π₂ f ρ A e := by
  have hall : pfx1.allVars ⊆ pfx2.allVars := Finset.union_subset_union hext.1 hext.2.1
  have hdep : ∀ v ∈ pfx1.allVars, pfx2.depSet v = pfx1.depSet v := fun v hv => by
    rcases Finset.mem_union.1 hv with hU | hE
    · rw [pfx1.depSet_univ hU, pfx2.depSet_univ (hext.1 hU)]
    · rw [pfx1.depSet_exist hE, pfx2.depSet_exist (hext.2.1 hE), hext.2.2 v hE]
  induction h with
  | falsum hf hdf hcl =>
    exact .falsum (hext.2.1 hf) (by rw [hext.2.2 f hf, hdf]) (hπ hcl)
  | atom v hv => exact .atom v (hall hv)
  | or h1 h2 hg hgE hdg ih1 ih2 =>
    refine .or ih1 ih2 (hg.mono hπ) (hext.2.1 hgE) ?_
    rw [hext.2.2 _ hgE, hdg, hdep _ h1.var_in_allVars, hdep _ h2.var_in_allVars]
  | imp h1 h2 hg hgE hdg ih1 ih2 =>
    refine .imp ih1 ih2 (hg.mono hπ) (hext.2.1 hgE) ?_
    rw [hext.2.2 _ hgE, hdg, hdep _ h1.var_in_allVars, hdep _ h2.var_in_allVars]
  | and h1 h2 hg₁ hg₂ hg₁E hg₂E hdg₁ hdg₂ ih1 ih2 =>
    refine .and ih1 ih2 (hg₁.mono hπ) (hg₂.mono hπ) (hext.2.1 hg₁E) (hext.2.1 hg₂E) ?_ ?_
    · rw [hext.2.2 _ hg₁E, hdg₁, hdep _ h1.var_in_allVars, hdep _ h2.var_in_allVars]
    · rw [hext.2.2 _ hg₂E, hdg₂, hdep _ (Finset.mem_union_right _ hg₁E)]

theorem NandEnc.congr_ren {pfx : DQBFPrefix ℕ} {π : List (Clause ℕ)} {f : ℕ}
    {ρ₁ ρ₂ : ℕ → ℕ} {A : Proposition ℕ} {e : Literal ℕ}
    (h : NandEnc pfx π f ρ₁ A e) (hρ : ∀ w ∈ propVars A, ρ₁ w = ρ₂ w) :
    NandEnc pfx π f ρ₂ A e := by
  induction h with
  | falsum hf hdf hcl => exact .falsum hf hdf hcl
  | atom v hv =>
    have heq := hρ v (propVars_atom v ▸ Finset.mem_singleton_self v)
    rw [heq] at hv ⊢; exact .atom v hv
  | or _ _ hg hgE hdg ih1 ih2 =>
    exact .or (ih1 fun w hw => hρ w (by simp [hw])) (ih2 fun w hw => hρ w (by simp [hw]))
      hg hgE hdg
  | imp _ _ hg hgE hdg ih1 ih2 =>
    exact .imp (ih1 fun w hw => hρ w (by simp [hw])) (ih2 fun w hw => hρ w (by simp [hw]))
      hg hgE hdg
  | and _ _ hg₁ hg₂ hg₁E hg₂E hdg₁ hdg₂ ih1 ih2 =>
    exact .and (ih1 fun w hw => hρ w (by simp [hw])) (ih2 fun w hw => hρ w (by simp [hw]))
      hg₁ hg₂ hg₁E hg₂E hdg₁ hdg₂

/-- Exact dependency set of a NAND-encoded formula:
`pfx.depSet e.1 = (propVars A).biUnion (fun w => pfx.depSet (ρ w))`. -/
theorem NandEnc.depSet_eq {pfx : DQBFPrefix ℕ} {π : List (Clause ℕ)} {f : ℕ}
    {ρ : ℕ → ℕ} {A : Proposition ℕ} {e : Literal ℕ} (h : NandEnc pfx π f ρ A e) :
    pfx.depSet e.1 = (propVars A).biUnion (fun w => pfx.depSet (ρ w)) := by
  induction h with
  | falsum hf hdf _ => simp [pfx.depSet_exist hf, hdf]
  | atom v _ => simp [propVars_atom]
  | or _ _ _ hgE hdg ih1 ih2 =>
    rw [pfx.depSet_exist hgE, hdg, ih1, ih2, propVars_or, Finset.union_biUnion]
  | imp _ _ _ hgE hdg ih1 ih2 =>
    rw [pfx.depSet_exist hgE, hdg, ih1, ih2, propVars_imp, Finset.union_biUnion]
  | and _ _ _ _ hg₁E hg₂E hdg₁ hdg₂ ih1 ih2 =>
    rw [pfx.depSet_exist hg₂E, hdg₂, pfx.depSet_exist hg₁E, hdg₁, ih1, ih2,
      propVars_and, Finset.union_biUnion]

/-- Allocate a fresh constant-false existential variable `f` with `D_f = ∅` and `[(f, false)] ∈ π`.
-/
theorem init_false_const {pfx0 : DQBFPrefix ℕ} {φ : CNF ℕ}
    (hφ : ∀ C ∈ φ, ∀ l ∈ C, l.1 ∈ pfx0.allVars) :
    ∃ pfx1 π₁ f, IndExtQUResGrows pfx0 φ pfx0 [] pfx1 π₁ 5 ∧
      f ∈ pfx1.existVars ∧ pfx1.deps f = ∅ ∧ [(f, false)] ∈ π₁ := by
  let z := pfx0.freshVar
  have hz : z ∉ pfx0.allVars := pfx0.freshVar_not_mem
  have hzE : z ∉ pfx0.existVars := fun h => hz (Finset.mem_union_right _ h)
  have hg1 := IndExtQUResGrows.addWeakenUniv (pfx0 := pfx0) (φ := φ) (pfx1 := pfx0) (π₁ := [])
    hφ (fun _ h => absurd h List.not_mem_nil) (DQBFPrefix.Extends.refl _) hz
  set pfx1 := pfx0.addUniv z hzE
  have hzU1 : z ∈ pfx1.univVars := Finset.mem_insert_self z _
  have hzAll1 : z ∈ pfx1.allVars := Finset.mem_union_left _ hzU1
  let t := pfx1.freshVar
  have ht : t ∉ pfx1.allVars := pfx1.freshVar_not_mem
  have htU : t ∉ pfx1.univVars := fun h => ht (Finset.mem_union_left _ h)
  have htE : t ∉ pfx1.existVars := fun h => ht (Finset.mem_union_right _ h)
  have hg2 := IndExtQUResGrows.addIndExt (pfx0 := pfx0) (φ := φ) (pfx1 := pfx1) (π₁ := [])
    (α := [(z, true)]) (v := t) (y₁ := (z, false)) (y₂ := (z, false))
    hφ (fun _ h => absurd h List.not_mem_nil) hg1.1 ht
    (fun l hl => by rw [List.mem_singleton.1 hl]; exact hzU1) hzAll1 hzAll1
  set pfx2 := pfx1.addExist t (indExtDepSet pfx1 [(z, true)] [(z, true), (z, true)]) htU htE
    (indExtDepSet_subset_univ pfx1 [(z, true)] [(z, true), (z, true)])
  have ht_dep : pfx2.deps t = ∅ := by
    have hdt : indExtDepSet pfx1 [(z, true)] [(z, true), (z, true)] = ∅ := by
      ext w
      simp only [indExtDepSet_eq_sdiff, Finset.mem_sdiff, DQBFPrefix.mem_litListDeps, List.mem_cons,
        List.not_mem_nil, or_false, List.map_cons, List.map_nil, List.toFinset_cons,
        List.toFinset_nil, Finset.mem_insert, Finset.notMem_empty, or_false]
      constructor
      · rintro ⟨⟨l, rfl | rfl, hw⟩, hne⟩
        · rw [pfx1.depSet_univ hzU1, Finset.mem_singleton] at hw; exact absurd hw hne
        · rw [pfx1.depSet_univ hzU1, Finset.mem_singleton] at hw; exact absurd hw hne
      · intro h; exact False.elim h
    simp [pfx2, hdt]
  set π₂ := indExtNandClause3 [(z, true)] t (z, false) (z, false) ::
    indExtNandClause2 [(z, true)] t (z, false) ::
    indExtNandClause1 [(z, true)] t (z, false) :: []
  have hπ₂v : ∀ C ∈ π₂, ∀ l ∈ C, l.1 ∈ pfx2.allVars :=
    (hg1.trans hg2).varsInPrefix (fun _ h => absurd h List.not_mem_nil)
  have hc1_mem : [(z, false), (t, true), (z, false)] ∈ π₂ := by
    simp [π₂, indExtNandClause1_eq_append, Std.Sat.Literal.negate]
  have hzU2 : z ∈ pfx2.univVars := hg2.1.1 hzU1
  have hg3 := IndExtQUResGrows.addRed (pfx0 := pfx0) (φ := φ) (pfx1 := pfx2) (π₁ := π₂)
    (C := [(z, false), (t, true), (z, false)]) (u := z) false hc1_mem hzU2
    (by
      intro h
      simp only [Bool.not_false, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq,
        Bool.true_eq_false, and_false, false_or] at h
      exact ht (h.1.symm ▸ hzAll1))
    (fun l hl hlE => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
      rcases hl with rfl | rfl | rfl
      · exact absurd hlE (Finset.disjoint_left.1 pfx2.disjoint hzU2)
      · rw [ht_dep]; exact Finset.notMem_empty _
      · exact absurd hlE (Finset.disjoint_left.1 pfx2.disjoint hzU2))
    (hπ₂v _ hc1_mem)
  have hfilt : ([(z, false), (t, true), (z, false)] : Clause ℕ).filter (· ≠ (z, false)) =
      [(t, true)] := by
    have hne : (t, true) ≠ (z, false) := by simp
    simp [hne]
  rw [hfilt] at hg3
  set π₃ := [(t, true)] :: π₂
  have hπ₃v : ∀ C ∈ π₃, ∀ l ∈ C, l.1 ∈ pfx2.allVars :=
    ((hg1.trans hg2).trans hg3).varsInPrefix (fun _ h => absurd h List.not_mem_nil)
  let f := pfx2.freshVar
  have hf : f ∉ pfx2.allVars := pfx2.freshVar_not_mem
  have hfU : f ∉ pfx2.univVars := fun h => hf (Finset.mem_union_left _ h)
  have hfE : f ∉ pfx2.existVars := fun h => hf (Finset.mem_union_right _ h)
  have htE2 : t ∈ pfx2.existVars := Finset.mem_insert_self t _
  have htAll2 : t ∈ pfx2.allVars := Finset.mem_union_right _ htE2
  have hg4 := IndExtQUResGrows.addIndExt (pfx0 := pfx0) (φ := φ) (pfx1 := pfx2) (π₁ := π₃)
    (α := []) (v := f) (y₁ := (t, true)) (y₂ := (t, true))
    hφ hπ₃v (hg1.trans hg2).1 hf (by simp) htAll2 htAll2
  set pfx3 := pfx2.addExist f (indExtDepSet pfx2 [] [(t, false), (t, false)]) hfU hfE
    (indExtDepSet_subset_univ pfx2 [] [(t, false), (t, false)])
  have hf_dep : pfx3.deps f = ∅ := by
    have hdf : indExtDepSet pfx2 [] [(t, false), (t, false)] = ∅ := by
      ext w
      simp only [indExtDepSet_eq_sdiff, Finset.mem_sdiff, DQBFPrefix.mem_litListDeps, List.mem_cons,
        List.not_mem_nil, or_false]
      constructor
      · rintro ⟨⟨l, rfl | rfl, hw⟩, _⟩ <;>
          rw [pfx2.depSet_exist htE2, ht_dep] at hw <;> exact absurd hw (Finset.notMem_empty _)
      · intro h; exact absurd h (Finset.notMem_empty _)
    simp [pfx3, hdf]
  set π₄ := indExtNandClause3 [] f (t, true) (t, true) ::
    indExtNandClause2 [] f (t, true) :: indExtNandClause1 [] f (t, true) :: π₃
  have hπ₄v : ∀ C ∈ π₄, ∀ l ∈ C, l.1 ∈ pfx3.allVars :=
    (((hg1.trans hg2).trans hg3).trans hg4).varsInPrefix (fun _ h => absurd h List.not_mem_nil)
  have ht_in4 : [(t, true)] ∈ π₄ :=
    List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
  have hf3_in4 : [(f, false), (t, false), (t, false)] ∈ π₄ := by
    simp [π₄, indExtNandClause3_eq_append, Std.Sat.Literal.negate]
  have hg5 := IndExtQUResGrows.addRes (pfx0 := pfx0) (φ := φ) (pfx1 := pfx3) (π₁ := π₄)
    ht_in4 hf3_in4 List.mem_cons_self (List.mem_cons_of_mem _ List.mem_cons_self)
    (hπ₄v _ ht_in4) (hπ₄v _ hf3_in4)
  have hres_eq : Clause.resolvent [(t, true)] [(f, false), (t, false), (t, false)] t =
      [(f, false)] := by
    have hne : f ≠ t := fun h => hf (h ▸ htAll2)
    simp [Clause.resolvent, hne]
  rw [hres_eq] at hg5
  exact ⟨pfx3, [(f, false)] :: π₄, f,
    ((((hg1.trans hg2).trans hg3).trans hg4).trans hg5).mono (by omega),
    Finset.mem_insert_self f _, hf_dep, List.mem_cons_self⟩

/-- Encode any formula `A` (with variables mapped by `ρ` into `pfx1.allVars`) as a NAND circuit
in at most `2 * propSize A` `IndExt QU-Res` steps. -/
theorem encodeProp {pfx0 pfx1 : DQBFPrefix ℕ} {φ : CNF ℕ} {π₁ : List (Clause ℕ)}
    {f : ℕ} {ρ : ℕ → ℕ} (A : Proposition ℕ)
    (hφ : ∀ C ∈ φ, ∀ l ∈ C, l.1 ∈ pfx0.allVars)
    (hπ₁ : ∀ C ∈ π₁, ∀ l ∈ C, l.1 ∈ pfx1.allVars)
    (hext0 : pfx0.Extends pfx1)
    (hfE : f ∈ pfx1.existVars) (hfD : pfx1.deps f = ∅) (hfC : [(f, false)] ∈ π₁)
    (hA : ∀ w ∈ propVars A, ρ w ∈ pfx1.allVars) :
    ∃ pfx2 π₂ e, IndExtQUResGrows pfx0 φ pfx1 π₁ pfx2 π₂ (2 * propSize A) ∧
      NandEnc pfx2 π₂ f ρ A e := by
  induction A generalizing pfx1 π₁ with
  | falsum =>
    exact ⟨pfx1, π₁, (f, true), IndExtQUResGrows.refl.mono (by simp), .falsum hfE hfD hfC⟩
  | atom v =>
    exact ⟨pfx1, π₁, (ρ v, true), IndExtQUResGrows.refl.mono (by simp),
      .atom v (hA v (propVars_atom v ▸ Finset.mem_singleton_self v))⟩
  | or A B ihA ihB =>
    obtain ⟨pfxA, πA, l₁, hgA, heA⟩ := ihA hπ₁ hext0 hfE hfD hfC
      fun w hw => hA w (by simp [hw])
    have hπA := hgA.varsInPrefix hπ₁
    have hextA := hext0.trans hgA.1
    have hallA := Finset.union_subset_union hgA.1.1 hgA.1.2.1
    obtain ⟨pfxB, πB, l₂, hgB, heB⟩ := ihB hπA hextA (hgA.1.2.1 hfE)
      (by rw [hgA.1.2.2 f hfE, hfD]) (hgA.subset hfC)
      fun w hw => hallA (hA w (by simp [hw]))
    have hπB := hgB.varsInPrefix hπA
    have hextB := hextA.trans hgB.1
    have heA' := heA.mono hgB.1 hgB.subset
    let g := pfxB.freshVar
    have hg_not : g ∉ pfxB.allVars := pfxB.freshVar_not_mem
    have hgU : g ∉ pfxB.univVars := fun h => hg_not (Finset.mem_union_left _ h)
    have hgE : g ∉ pfxB.existVars := fun h => hg_not (Finset.mem_union_right _ h)
    have hl1 : l₁.negate.1 ∈ pfxB.allVars := by
      simpa [Std.Sat.Literal.negate] using heA'.var_in_allVars
    have hl2 : l₂.negate.1 ∈ pfxB.allVars := by
      simpa [Std.Sat.Literal.negate] using heB.var_in_allVars
    have hgStep := IndExtQUResGrows.addIndExt (pfx0 := pfx0) (φ := φ) (pfx1 := pfxB) (π₁ := πB)
      (α := []) (v := g) (y₁ := l₁.negate) (y₂ := l₂.negate)
      hφ hπB hextB hg_not (by simp) hl1 hl2
    set pfxC := pfxB.addExist g (indExtDepSet pfxB [] [l₁.negate.negate, l₂.negate.negate])
      hgU hgE (indExtDepSet_subset_univ pfxB [] [l₁.negate.negate, l₂.negate.negate])
    set πC := indExtNandClause3 [] g l₁.negate l₂.negate ::
      indExtNandClause2 [] g l₂.negate :: indExtNandClause1 [] g l₁.negate :: πB
    have hextBC : pfxB.Extends pfxC := hgStep.1
    have hdg : pfxC.deps g = pfxC.depSet l₁.1 ∪ pfxC.depSet l₂.1 := by
      have hdep_eq : ∀ v ∈ pfxB.allVars, pfxC.depSet v = pfxB.depSet v := fun v hv => by
        rcases Finset.mem_union.1 hv with hU | hE
        · rw [pfxB.depSet_univ hU, pfxC.depSet_univ (hextBC.1 hU)]
        · rw [pfxB.depSet_exist hE, pfxC.depSet_exist (hextBC.2.1 hE), hextBC.2.2 v hE]
      rw [hdep_eq _ heA'.var_in_allVars, hdep_eq _ heB.var_in_allVars]
      simp only [pfxC, DQBFPrefix.addExist_deps_eq, Function.update_self]
      ext u
      simp only [indExtDepSet_eq_sdiff, List.map_nil, List.toFinset_nil, Finset.sdiff_empty,
        DQBFPrefix.mem_litListDeps, List.mem_cons, List.not_mem_nil, or_false, Finset.mem_union]
      constructor
      · rintro ⟨l, rfl | rfl, hu⟩
        · exact Or.inl (by simpa [Std.Sat.Literal.negate] using hu)
        · exact Or.inr (by simpa [Std.Sat.Literal.negate] using hu)
      · rintro (hu | hu)
        · exact ⟨l₁.negate.negate, Or.inl rfl, by simpa [Std.Sat.Literal.negate] using hu⟩
        · exact ⟨l₂.negate.negate, Or.inr rfl, by simpa [Std.Sat.Literal.negate] using hu⟩
    have hgate : NandGate πC g l₁.negate l₂.negate :=
      ⟨List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self),
       List.mem_cons_of_mem _ List.mem_cons_self, List.mem_cons_self⟩
    refine ⟨pfxC, πC, (g, true), ((hgA.trans hgB).trans hgStep).mono (by simp; omega),
      .or (heA'.mono hextBC hgStep.subset) (heB.mono hextBC hgStep.subset) hgate
        (Finset.mem_insert_self g _) hdg⟩
  | imp A B ihA ihB =>
    obtain ⟨pfxA, πA, l₁, hgA, heA⟩ := ihA hπ₁ hext0 hfE hfD hfC
      fun w hw => hA w (by simp [hw])
    have hπA := hgA.varsInPrefix hπ₁
    have hextA := hext0.trans hgA.1
    have hallA := Finset.union_subset_union hgA.1.1 hgA.1.2.1
    obtain ⟨pfxB, πB, l₂, hgB, heB⟩ := ihB hπA hextA (hgA.1.2.1 hfE)
      (by rw [hgA.1.2.2 f hfE, hfD]) (hgA.subset hfC)
      fun w hw => hallA (hA w (by simp [hw]))
    have hπB := hgB.varsInPrefix hπA
    have hextB := hextA.trans hgB.1
    have heA' := heA.mono hgB.1 hgB.subset
    let g := pfxB.freshVar
    have hg_not : g ∉ pfxB.allVars := pfxB.freshVar_not_mem
    have hgU : g ∉ pfxB.univVars := fun h => hg_not (Finset.mem_union_left _ h)
    have hgE : g ∉ pfxB.existVars := fun h => hg_not (Finset.mem_union_right _ h)
    have hl2 : l₂.negate.1 ∈ pfxB.allVars := by
      simpa [Std.Sat.Literal.negate] using heB.var_in_allVars
    have hgStep := IndExtQUResGrows.addIndExt (pfx0 := pfx0) (φ := φ) (pfx1 := pfxB) (π₁ := πB)
      (α := []) (v := g) (y₁ := l₁) (y₂ := l₂.negate)
      hφ hπB hextB hg_not (by simp) heA'.var_in_allVars hl2
    set pfxC := pfxB.addExist g (indExtDepSet pfxB [] [l₁.negate, l₂.negate.negate])
      hgU hgE (indExtDepSet_subset_univ pfxB [] [l₁.negate, l₂.negate.negate])
    set πC := indExtNandClause3 [] g l₁ l₂.negate ::
      indExtNandClause2 [] g l₂.negate :: indExtNandClause1 [] g l₁ :: πB
    have hextBC : pfxB.Extends pfxC := hgStep.1
    have hdg : pfxC.deps g = pfxC.depSet l₁.1 ∪ pfxC.depSet l₂.1 := by
      have hdep_eq : ∀ v ∈ pfxB.allVars, pfxC.depSet v = pfxB.depSet v := fun v hv => by
        rcases Finset.mem_union.1 hv with hU | hE
        · rw [pfxB.depSet_univ hU, pfxC.depSet_univ (hextBC.1 hU)]
        · rw [pfxB.depSet_exist hE, pfxC.depSet_exist (hextBC.2.1 hE), hextBC.2.2 v hE]
      rw [hdep_eq _ heA'.var_in_allVars, hdep_eq _ heB.var_in_allVars]
      simp only [pfxC, DQBFPrefix.addExist_deps_eq, Function.update_self]
      ext u
      simp only [indExtDepSet_eq_sdiff, List.map_nil, List.toFinset_nil, Finset.sdiff_empty,
        DQBFPrefix.mem_litListDeps, List.mem_cons, List.not_mem_nil, or_false, Finset.mem_union]
      constructor
      · rintro ⟨l, rfl | rfl, hu⟩
        · exact Or.inl (by simpa [Std.Sat.Literal.negate] using hu)
        · exact Or.inr (by simpa [Std.Sat.Literal.negate] using hu)
      · rintro (hu | hu)
        · exact ⟨l₁.negate, Or.inl rfl, by simpa [Std.Sat.Literal.negate] using hu⟩
        · exact ⟨l₂.negate.negate, Or.inr rfl, by simpa [Std.Sat.Literal.negate] using hu⟩
    have hgate : NandGate πC g l₁ l₂.negate :=
      ⟨List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self),
       List.mem_cons_of_mem _ List.mem_cons_self, List.mem_cons_self⟩
    refine ⟨pfxC, πC, (g, true), ((hgA.trans hgB).trans hgStep).mono (by simp; omega),
      .imp (heA'.mono hextBC hgStep.subset) (heB.mono hextBC hgStep.subset) hgate
        (Finset.mem_insert_self g _) hdg⟩
  | and A B ihA ihB =>
    obtain ⟨pfxA, πA, l₁, hgA, heA⟩ := ihA hπ₁ hext0 hfE hfD hfC
      fun w hw => hA w (by simp [hw])
    have hπA := hgA.varsInPrefix hπ₁
    have hextA := hext0.trans hgA.1
    have hallA := Finset.union_subset_union hgA.1.1 hgA.1.2.1
    obtain ⟨pfxB, πB, l₂, hgB, heB⟩ := ihB hπA hextA (hgA.1.2.1 hfE)
      (by rw [hgA.1.2.2 f hfE, hfD]) (hgA.subset hfC)
      fun w hw => hallA (hA w (by simp [hw]))
    have hπB := hgB.varsInPrefix hπA
    have hextB := hextA.trans hgB.1
    have heA' := heA.mono hgB.1 hgB.subset
    -- Gate 1: `g₁ = NAND(l₁, l₂)`
    let g₁ := pfxB.freshVar
    have hg1_not : g₁ ∉ pfxB.allVars := pfxB.freshVar_not_mem
    have hg1U : g₁ ∉ pfxB.univVars := fun h => hg1_not (Finset.mem_union_left _ h)
    have hg1E : g₁ ∉ pfxB.existVars := fun h => hg1_not (Finset.mem_union_right _ h)
    have hgS1 := IndExtQUResGrows.addIndExt (pfx0 := pfx0) (φ := φ) (pfx1 := pfxB) (π₁ := πB)
      (α := []) (v := g₁) (y₁ := l₁) (y₂ := l₂)
      hφ hπB hextB hg1_not (by simp) heA'.var_in_allVars heB.var_in_allVars
    set pfxC := pfxB.addExist g₁ (indExtDepSet pfxB [] [l₁.negate, l₂.negate])
      hg1U hg1E (indExtDepSet_subset_univ pfxB [] [l₁.negate, l₂.negate])
    set πC := indExtNandClause3 [] g₁ l₁ l₂ ::
      indExtNandClause2 [] g₁ l₂ :: indExtNandClause1 [] g₁ l₁ :: πB
    have hπC := hgS1.varsInPrefix hπB
    have hextC := hextB.trans hgS1.1
    have hg1_inC : g₁ ∈ pfxC.existVars := Finset.mem_insert_self g₁ _
    -- Gate 2: `g₂ = NAND(g₁, g₁)`
    let g₂ := pfxC.freshVar
    have hg2_not : g₂ ∉ pfxC.allVars := pfxC.freshVar_not_mem
    have hg2U : g₂ ∉ pfxC.univVars := fun h => hg2_not (Finset.mem_union_left _ h)
    have hg2E : g₂ ∉ pfxC.existVars := fun h => hg2_not (Finset.mem_union_right _ h)
    have hgS2 := IndExtQUResGrows.addIndExt (pfx0 := pfx0) (φ := φ) (pfx1 := pfxC) (π₁ := πC)
      (α := []) (v := g₂) (y₁ := (g₁, true)) (y₂ := (g₁, true))
      hφ hπC hextC hg2_not (by simp) (Finset.mem_union_right _ hg1_inC)
      (Finset.mem_union_right _ hg1_inC)
    set pfxD := pfxC.addExist g₂ (indExtDepSet pfxC [] [(g₁, false), (g₁, false)])
      hg2U hg2E (indExtDepSet_subset_univ pfxC [] [(g₁, false), (g₁, false)])
    set πD := indExtNandClause3 [] g₂ (g₁, true) (g₁, true) ::
      indExtNandClause2 [] g₂ (g₁, true) :: indExtNandClause1 [] g₂ (g₁, true) :: πC
    have hextBD : pfxB.Extends pfxD := hgS1.1.trans hgS2.1
    have hdepBD : ∀ v ∈ pfxB.allVars, pfxD.depSet v = pfxB.depSet v := fun v hv => by
      rcases Finset.mem_union.1 hv with hU | hE
      · rw [pfxB.depSet_univ hU, pfxD.depSet_univ (hextBD.1 hU)]
      · rw [pfxB.depSet_exist hE, pfxD.depSet_exist (hextBD.2.1 hE), hextBD.2.2 v hE]
    have hdg₁ : pfxD.deps g₁ = pfxD.depSet l₁.1 ∪ pfxD.depSet l₂.1 := by
      have hdep_g1 : pfxD.deps g₁ = pfxC.deps g₁ := hgS2.1.2.2 g₁ hg1_inC
      rw [hdep_g1, hdepBD _ heA'.var_in_allVars, hdepBD _ heB.var_in_allVars]
      simp only [pfxC, DQBFPrefix.addExist_deps_eq, Function.update_self]
      ext u
      simp only [indExtDepSet_eq_sdiff, List.map_nil, List.toFinset_nil, Finset.sdiff_empty,
        DQBFPrefix.mem_litListDeps, List.mem_cons, List.not_mem_nil, or_false, Finset.mem_union]
      constructor
      · rintro ⟨l, rfl | rfl, hu⟩
        · exact Or.inl (by simpa [Std.Sat.Literal.negate] using hu)
        · exact Or.inr (by simpa [Std.Sat.Literal.negate] using hu)
      · rintro (hu | hu)
        · exact ⟨l₁.negate, Or.inl rfl, by simpa [Std.Sat.Literal.negate] using hu⟩
        · exact ⟨l₂.negate, Or.inr rfl, by simpa [Std.Sat.Literal.negate] using hu⟩
    have hdg₂ : pfxD.deps g₂ = pfxD.depSet g₁ := by
      have hdep_g1 : pfxD.deps g₁ = pfxC.deps g₁ := hgS2.1.2.2 g₁ hg1_inC
      rw [pfxD.depSet_exist (hgS2.1.2.1 hg1_inC), hdep_g1]
      simp only [pfxD, DQBFPrefix.addExist_deps_eq, Function.update_self]
      ext u
      simp only [indExtDepSet_eq_sdiff, List.map_nil, List.toFinset_nil, Finset.sdiff_empty,
        DQBFPrefix.mem_litListDeps, List.mem_cons, List.not_mem_nil, or_false]
      constructor
      · rintro ⟨l, rfl | rfl, hu⟩ <;> rw [pfxC.depSet_exist hg1_inC] at hu <;> exact hu
      · intro hu; exact ⟨(g₁, false), Or.inl rfl, by rwa [pfxC.depSet_exist hg1_inC]⟩
    have hgate1 : NandGate πD g₁ l₁ l₂ :=
      NandGate.mono
        ⟨List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self),
         List.mem_cons_of_mem _ List.mem_cons_self, List.mem_cons_self⟩
        hgS2.subset
    have hgate2 : NandGate πD g₂ (g₁, true) (g₁, true) :=
      ⟨List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self),
       List.mem_cons_of_mem _ List.mem_cons_self, List.mem_cons_self⟩
    refine ⟨pfxD, πD, (g₂, true), (((hgA.trans hgB).trans hgS1).trans hgS2).mono (by simp; omega),
      .and (heA'.mono hextBD (List.Subset.trans hgS1.subset hgS2.subset))
        (heB.mono hextBD (List.Subset.trans hgS1.subset hgS2.subset)) hgate1 hgate2
        (hgS2.1.2.1 hg1_inC) (Finset.mem_insert_self g₂ _) hdg₁ hdg₂⟩

/-- Helper: given `ImpliesIn π C`, extract an explicit clause `D ∈ π` with `D ⊆ C` when `C` is
non-tautological, or else immediately resolve tautological premises. More simply, we combine
`ImpliesIn` premises with `res_of_unsat` over a small variable list `vs`. -/
theorem impliesIn_of_small [DecidableEq V] {pfx0 pfx1 : DQBFPrefix V} {φ : CNF V}
    {π₁ : List (Clause V)} (Γ : List (Clause V)) (vs : List V) (C : Clause V)
    (hπ₁ : ∀ D ∈ π₁, ∀ l ∈ D, l.1 ∈ pfx1.allVars)
    (hΓ : ∀ D ∈ Γ, ImpliesIn π₁ D)
    (hvars : ∀ D ∈ Γ, ∀ l ∈ D, l.1 ∈ vs ∨ l.1 ∈ C.map Prod.fst)
    (hsem : ∀ τ : V → Bool, (∀ D ∈ Γ, D.eval τ = true) → C.eval τ = true) :
    ∃ π₂, IndExtQUResGrows pfx0 φ pfx1 π₁ pfx1 π₂ (2 ^ vs.length - 1) ∧ ImpliesIn π₂ C := by
  classical
  -- Keep only non-tautological `D ∈ Γ` and replace each by its subclause `D' ∈ π₁`.
  have hex : ∀ D ∈ Γ, (∃ l, l ∈ D ∧ l.negate ∈ D) ∨ ∃ D' ∈ π₁, D' ⊆ D := hΓ
  let Γ' : List (Clause V) :=
    Γ.filterMap fun D =>
      if h : ∃ D' ∈ π₁, D' ⊆ D then some (Classical.choose h) else none
  have hΓ'_mem : ∀ D' ∈ Γ', D' ∈ π₁ := fun D' hD' => by
    obtain ⟨D, _, hspec⟩ := List.mem_filterMap.1 hD'
    split_ifs at hspec with h
    · cases hspec; exact (Classical.choose_spec h).1
  have hΓ'_vars : ∀ D' ∈ Γ', ∀ l ∈ D',
      l.1 ∈ vs ∨ l.1 ∈ (C.map Std.Sat.Literal.negate).map Prod.fst := by
    intro D' hD' l hl
    obtain ⟨D, hDΓ, hspec⟩ := List.mem_filterMap.1 hD'
    split_ifs at hspec with h
    · cases hspec
      have hlD : l ∈ D := (Classical.choose_spec h).2 hl
      rcases hvars D hDΓ l hlD with hv | hc
      · exact Or.inl hv
      · right
        obtain ⟨k, hk, heq⟩ := List.mem_map.1 hc
        exact List.mem_map.2
          ⟨Std.Sat.Literal.negate k, List.mem_map_of_mem hk, by cases k; exact heq⟩
  have hunsat : ∀ τ : V → Bool,
      (∀ l ∈ C.map Std.Sat.Literal.negate, Literal.eval τ l = true) →
      ∃ D' ∈ Γ', D'.eval τ = false := by
    intro τ hτ
    have hCfalse : C.eval τ = false := by
      simp only [Clause.eval, List.any_eq_false]
      intro l hl
      have h1 := hτ l.negate (List.mem_map_of_mem hl)
      rw [← eval_litToProp] at h1 ⊢
      rcases l with ⟨v, b⟩
      cases b <;> simp_all [Std.Sat.Literal.negate, litToProp_true, litToProp_false]
    by_contra hall
    push Not at hall
    have hΓtrue : ∀ D ∈ Γ, D.eval τ = true := fun D hD => by
      rcases hΓ D hD with ⟨l, hl1, hl2⟩ | hsub
      · simp only [Clause.eval, List.any_eq_true]
        cases hl : Literal.eval τ l
        · refine ⟨l.negate, hl2, ?_⟩
          rw [← eval_litToProp] at hl ⊢
          rcases l with ⟨v, b⟩
          cases b <;> simp_all [Std.Sat.Literal.negate, litToProp_true, litToProp_false]
        · exact ⟨l, hl1, hl⟩
      · have hD'mem : Classical.choose hsub ∈ Γ' :=
          List.mem_filterMap.2 ⟨D, hD, by simp [hsub]⟩
        have hD'true : (Classical.choose hsub).eval τ = true := by
          cases h : (Classical.choose hsub).eval τ
          · exact absurd h (hall _ hD'mem)
          · rfl
        simp only [Clause.eval, List.any_eq_true] at hD'true ⊢
        obtain ⟨l, hl, hlv⟩ := hD'true
        exact ⟨l, (Classical.choose_spec hsub).2 hl, hlv⟩
    have := hsem τ hΓtrue
    simp [hCfalse] at this
  obtain ⟨π₂, hg, himp⟩ := res_of_unsat (pfx0 := pfx0) (φ := φ) Γ' vs
    (C.map Std.Sat.Literal.negate) hπ₁ hΓ'_mem hΓ'_vars hunsat
  have hmap_neg : (C.map Std.Sat.Literal.negate).map Std.Sat.Literal.negate = C := by
    rw [List.map_map]
    exact List.map_id'' (fun l => by rcases l with ⟨v, b⟩; cases b <;> rfl) C
  rw [hmap_neg] at himp
  exact ⟨π₂, hg, himp⟩

/-- Factorized NAND-gate congruence step under any guard clause `G`: given two NAND gates
`g ↔ ¬(a₁ ∧ a₂)` and `g' ↔ ¬(a₁' ∧ a₂')` whose inputs are equivalent modulo `G`, derive both
directions of `(g ↔ g') ∨ G` in at most `30` `IndExt QU-Res` steps. -/
private theorem nandGate_equiv_cond {pfx0 pfx1 : DQBFPrefix ℕ} {φ : CNF ℕ} {π₁ : List (Clause ℕ)}
    {g g' : ℕ} {a₁ a₂ a₁' a₂' : Literal ℕ} (G : Clause ℕ)
    (hπ₁ : ∀ D ∈ π₁, ∀ l ∈ D, l.1 ∈ pfx1.allVars)
    (hg1 : NandGate π₁ g a₁ a₂) (hg2 : NandGate π₁ g' a₁' a₂')
    (h12 : ImpliesIn π₁ (a₁.negate :: (G ++ [a₁'])))
    (h21 : ImpliesIn π₁ (a₁'.negate :: (G ++ [a₁])))
    (k12 : ImpliesIn π₁ (a₂.negate :: (G ++ [a₂'])))
    (k21 : ImpliesIn π₁ (a₂'.negate :: (G ++ [a₂]))) :
    ∃ π₂, IndExtQUResGrows pfx0 φ pfx1 π₁ pfx1 π₂ 30 ∧
      ImpliesIn π₂ ((g, false) :: (G ++ [(g', true)])) ∧
      ImpliesIn π₂ ((g', false) :: (G ++ [(g, true)])) := by
  let Γ : List (Clause ℕ) := [
    [(g, true), a₁], [(g, true), a₂], [(g, false), a₁.negate, a₂.negate],
    [(g', true), a₁'], [(g', true), a₂'], [(g', false), a₁'.negate, a₂'.negate],
    a₁.negate :: (G ++ [a₁']), a₁'.negate :: (G ++ [a₁]),
    a₂.negate :: (G ++ [a₂']), a₂'.negate :: (G ++ [a₂])]
  have hΓ : ∀ D ∈ Γ, ImpliesIn π₁ D := fun D hD => by
    simp only [Γ, List.mem_cons, List.not_mem_nil, or_false] at hD
    rcases hD with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact .of_mem hg1.1
    · exact .of_mem hg1.2.1
    · exact .of_mem hg1.2.2
    · exact .of_mem hg2.1
    · exact .of_mem hg2.2.1
    · exact .of_mem hg2.2.2
    · exact h12
    · exact h21
    · exact k12
    · exact k21
  have hsem : ∀ τ : ℕ → Bool, (∀ D ∈ Γ, D.eval τ = true) →
      G.eval τ = true ∨ τ g = τ g' := fun τ hτ => by
    by_cases hG : G.eval τ = true
    · exact Or.inl hG
    · right
      have hGf : G.eval τ = false := by cases h : G.eval τ <;> simp_all
      have h_eq : ∀ a b : Literal ℕ,
          Clause.eval τ (a.negate :: (G ++ [b])) = true →
          Clause.eval τ (b.negate :: (G ++ [a])) = true →
          Literal.eval τ a = Literal.eval τ b := fun a b h1 h2 => by
        simp only [Clause.eval, List.any_cons, List.any_append, List.any_nil,
          Bool.or_false] at h1 h2
        change Literal.eval τ a.negate || (G.eval τ || Literal.eval τ b) = true at h1
        change Literal.eval τ b.negate || (G.eval τ || Literal.eval τ a) = true at h2
        rw [hGf, Bool.false_or] at h1 h2
        simp only [Bool.or_eq_true] at h1 h2
        rw [← eval_litToProp, ← eval_litToProp] at h1 h2 ⊢
        rcases a with ⟨va, ba⟩; rcases b with ⟨vb, bb⟩
        cases ba <;> cases bb <;>
          simp_all only [Std.Sat.Literal.negate, Bool.not_false, Bool.not_true, litToProp_true,
            litToProp_false, eval_neg, Proposition.eval_atom_bool, Bool.not_eq_true'] <;>
          (cases hva : τ va <;> cases hvb : τ vb <;> simp_all)
      have eg1 := NandGate.eval_eq (g := g) (y₁ := a₁) (y₂ := a₂)
        (hτ _ (by simp [Γ])) (hτ _ (by simp [Γ])) (hτ _ (by simp [Γ]))
      have eg2 := NandGate.eval_eq (g := g') (y₁ := a₁') (y₂ := a₂')
        (hτ _ (by simp [Γ])) (hτ _ (by simp [Γ])) (hτ _ (by simp [Γ]))
      rw [eg1, eg2, h_eq a₁ a₁' (hτ _ (by simp [Γ])) (hτ _ (by simp [Γ])),
        h_eq a₂ a₂' (hτ _ (by simp [Γ])) (hτ _ (by simp [Γ]))]
  let vs : List ℕ := [a₁.1, a₂.1, a₁'.1, a₂'.1]
  have hvars_fn : ∀ C : Clause ℕ, g ∈ C.map Prod.fst → g' ∈ C.map Prod.fst →
      (∀ l ∈ G, l.1 ∈ C.map Prod.fst) →
      ∀ D ∈ Γ, ∀ l ∈ D, l.1 ∈ vs ∨ l.1 ∈ C.map Prod.fst := fun C hgC hg'C hGC D hD l hl => by
    simp only [Γ, List.mem_cons, List.not_mem_nil, or_false] at hD
    rcases hD with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
      rcases hl with rfl | rfl <;> simp [vs, hgC]
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
      rcases hl with rfl | rfl <;> simp [vs, hgC]
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
      rcases hl with rfl | rfl | rfl <;> simp [vs, Std.Sat.Literal.negate, hgC]
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
      rcases hl with rfl | rfl <;> simp [vs, hg'C]
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
      rcases hl with rfl | rfl <;> simp [vs, hg'C]
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
      rcases hl with rfl | rfl | rfl <;> simp [vs, Std.Sat.Literal.negate, hg'C]
    · simp only [List.mem_cons, List.mem_append, List.not_mem_nil, or_false] at hl
      rcases hl with rfl | hlG | rfl
      · simp [vs, Std.Sat.Literal.negate]
      · exact Or.inr (hGC l hlG)
      · simp [vs]
    · simp only [List.mem_cons, List.mem_append, List.not_mem_nil, or_false] at hl
      rcases hl with rfl | hlG | rfl
      · simp [vs, Std.Sat.Literal.negate]
      · exact Or.inr (hGC l hlG)
      · simp [vs]
    · simp only [List.mem_cons, List.mem_append, List.not_mem_nil, or_false] at hl
      rcases hl with rfl | hlG | rfl
      · simp [vs, Std.Sat.Literal.negate]
      · exact Or.inr (hGC l hlG)
      · simp [vs]
    · simp only [List.mem_cons, List.mem_append, List.not_mem_nil, or_false] at hl
      rcases hl with rfl | hlG | rfl
      · simp [vs, Std.Sat.Literal.negate]
      · exact Or.inr (hGC l hlG)
      · simp [vs]
  have hGC1 : ∀ l ∈ G, l.1 ∈ ((g, false) :: (G ++ [(g', true)])).map Prod.fst := fun l hl =>
    List.mem_map_of_mem (List.mem_cons_of_mem _ (List.mem_append_left _ hl))
  have hGC2 : ∀ l ∈ G, l.1 ∈ ((g', false) :: (G ++ [(g, true)])).map Prod.fst := fun l hl =>
    List.mem_map_of_mem (List.mem_cons_of_mem _ (List.mem_append_left _ hl))
  obtain ⟨π₂, hgC1, hOut1⟩ := impliesIn_of_small (pfx0 := pfx0) (φ := φ) Γ vs
    ((g, false) :: (G ++ [(g', true)])) hπ₁ hΓ
    (hvars_fn _ (by simp) (by simp) hGC1) fun τ hτ => by
      simp only [Clause.eval, List.any_cons, List.any_append, List.any_nil, Bool.or_false]
      change Literal.eval τ (g, false) || (G.eval τ || Literal.eval τ (g', true)) = true
      rcases hsem τ hτ with hG | heq
      · simp [hG]
      · rw [← eval_litToProp τ (g, false), ← eval_litToProp τ (g', true), litToProp_false,
          litToProp_true, eval_neg, Proposition.eval_atom_bool, Proposition.eval_atom_bool, heq]
        cases τ g' <;> simp
  have hπ₂ := hgC1.varsInPrefix hπ₁
  obtain ⟨π₃, hgC2, hOut2⟩ := impliesIn_of_small (pfx0 := pfx0) (φ := φ) Γ vs
    ((g', false) :: (G ++ [(g, true)])) hπ₂
    (fun D hD => (hΓ D hD).mono hgC1.subset (fun _ x => x))
    (hvars_fn _ (by simp) (by simp) hGC2) fun τ hτ => by
      simp only [Clause.eval, List.any_cons, List.any_append, List.any_nil, Bool.or_false]
      change Literal.eval τ (g', false) || (G.eval τ || Literal.eval τ (g, true)) = true
      rcases hsem τ hτ with hG | heq
      · simp [hG]
      · rw [← eval_litToProp τ (g', false), ← eval_litToProp τ (g, true), litToProp_false,
          litToProp_true, eval_neg, Proposition.eval_atom_bool, Proposition.eval_atom_bool, heq]
        cases τ g' <;> simp
  refine ⟨π₃, (hgC1.trans hgC2).mono ?_, hOut1.mono hgC2.subset (fun _ x => x), hOut2⟩
  simp only [vs, List.length_cons, List.length_nil]; omega

private theorem impliesIn_neg_flip {π : List (Clause ℕ)} {a b : Literal ℕ} {G : Clause ℕ}
    (h : ImpliesIn π (b.negate :: (G ++ [a]))) :
    ImpliesIn π (a.negate.negate :: (G ++ [b.negate])) := by
  have hnn : a.negate.negate = a := by rcases a with ⟨v, c⟩; cases c <;> rfl
  rw [hnn]
  exact h.mono (fun _ x => x) fun l hl => by
    simp only [List.mem_cons, List.mem_append, List.not_mem_nil, or_false] at hl ⊢
    rcases hl with rfl | hG | rfl
    · exact Or.inr (Or.inr rfl)
    · exact Or.inr (Or.inl hG)
    · exact Or.inl rfl

/-- Any two NAND encodings of the same formula `A` are provably equivalent in `≤ 64 * propSize A`
`IndExt QU-Res` steps. -/
theorem nandEnc_equiv {pfx0 pfx1 : DQBFPrefix ℕ} {φ : CNF ℕ} {π₁ : List (Clause ℕ)}
    {f : ℕ} {ρ : ℕ → ℕ} {A : Proposition ℕ} {e₁ e₂ : Literal ℕ}
    (hπ₁ : ∀ D ∈ π₁, ∀ l ∈ D, l.1 ∈ pfx1.allVars)
    (h1 : NandEnc pfx1 π₁ f ρ A e₁) (h2 : NandEnc pfx1 π₁ f ρ A e₂) :
    ∃ π₂, IndExtQUResGrows pfx0 φ pfx1 π₁ pfx1 π₂ (64 * propSize A) ∧
      ImpliesIn π₂ [e₁.negate, e₂] ∧ ImpliesIn π₂ [e₂.negate, e₁] := by
  induction A generalizing π₁ e₁ e₂ with
  | falsum =>
    cases h1; cases h2
    refine ⟨π₁, IndExtQUResGrows.refl.mono (by simp),
      Or.inl ⟨(f, false), List.mem_cons_self, List.mem_cons_of_mem _ List.mem_cons_self⟩,
      Or.inl ⟨(f, false), List.mem_cons_self, List.mem_cons_of_mem _ List.mem_cons_self⟩⟩
  | atom v =>
    cases h1; cases h2
    refine ⟨π₁, IndExtQUResGrows.refl.mono (by simp),
      Or.inl ⟨(ρ v, false), List.mem_cons_self, List.mem_cons_of_mem _ List.mem_cons_self⟩,
      Or.inl ⟨(ρ v, false), List.mem_cons_self, List.mem_cons_of_mem _ List.mem_cons_self⟩⟩
  | or A B ihA ihB =>
    cases h1 with
    | @or _ _ l₁ l₂ g hA1 hB1 hg1 _ _ =>
      cases h2 with
      | @or _ _ l₁' l₂' g' hA2 hB2 hg2 _ _ =>
        obtain ⟨π₂, hgA, hA12, hA21⟩ := ihA hπ₁ hA1 hA2
        have hπ₂ := hgA.varsInPrefix hπ₁
        obtain ⟨π₃, hgB, hB12, hB21⟩ := ihB hπ₂
          (hB1.mono (DQBFPrefix.Extends.refl _) hgA.subset)
          (hB2.mono (DQBFPrefix.Extends.refl _) hgA.subset)
        have hπ₃ := hgB.varsInPrefix hπ₂
        have hsub13 : π₁ ⊆ π₃ := List.Subset.trans hgA.subset hgB.subset
        obtain ⟨π₄, hgC, h12, h21⟩ := nandGate_equiv_cond (pfx0 := pfx0) (φ := φ) [] hπ₃
          (hg1.mono hsub13) (hg2.mono hsub13)
          (impliesIn_neg_flip (hA21.mono hgB.subset (fun _ x => x)))
          (impliesIn_neg_flip (hA12.mono hgB.subset (fun _ x => x)))
          (impliesIn_neg_flip hB21) (impliesIn_neg_flip hB12)
        refine ⟨π₄, ((hgA.trans hgB).trans hgC).mono (by simp [propSize_or]; omega), h12, h21⟩
  | imp A B ihA ihB =>
    cases h1 with
    | @imp _ _ l₁ l₂ g hA1 hB1 hg1 _ _ =>
      cases h2 with
      | @imp _ _ l₁' l₂' g' hA2 hB2 hg2 _ _ =>
        obtain ⟨π₂, hgA, hA12, hA21⟩ := ihA hπ₁ hA1 hA2
        have hπ₂ := hgA.varsInPrefix hπ₁
        obtain ⟨π₃, hgB, hB12, hB21⟩ := ihB hπ₂
          (hB1.mono (DQBFPrefix.Extends.refl _) hgA.subset)
          (hB2.mono (DQBFPrefix.Extends.refl _) hgA.subset)
        have hπ₃ := hgB.varsInPrefix hπ₂
        have hsub13 : π₁ ⊆ π₃ := List.Subset.trans hgA.subset hgB.subset
        obtain ⟨π₄, hgC, h12, h21⟩ := nandGate_equiv_cond (pfx0 := pfx0) (φ := φ) [] hπ₃
          (hg1.mono hsub13) (hg2.mono hsub13)
          (hA12.mono hgB.subset (fun _ x => x)) (hA21.mono hgB.subset (fun _ x => x))
          (impliesIn_neg_flip hB21) (impliesIn_neg_flip hB12)
        refine ⟨π₄, ((hgA.trans hgB).trans hgC).mono (by simp [propSize_imp]; omega), h12, h21⟩
  | and A B ihA ihB =>
    cases h1 with
    | @and _ _ l₁ l₂ g₁ g₂ hA1 hB1 hg₁1 hg₂1 _ _ _ _ =>
      cases h2 with
      | @and _ _ l₁' l₂' g₁' g₂' hA2 hB2 hg₁2 hg₂2 _ _ _ _ =>
        obtain ⟨π₂, hgA, hA12, hA21⟩ := ihA hπ₁ hA1 hA2
        have hπ₂ := hgA.varsInPrefix hπ₁
        obtain ⟨π₃, hgB, hB12, hB21⟩ := ihB hπ₂
          (hB1.mono (DQBFPrefix.Extends.refl _) hgA.subset)
          (hB2.mono (DQBFPrefix.Extends.refl _) hgA.subset)
        have hπ₃ := hgB.varsInPrefix hπ₂
        have hsub13 : π₁ ⊆ π₃ := List.Subset.trans hgA.subset hgB.subset
        obtain ⟨π₄, hgC1, h12_1, h21_1⟩ := nandGate_equiv_cond (pfx0 := pfx0) (φ := φ) [] hπ₃
          (hg₁1.mono hsub13) (hg₁2.mono hsub13)
          (hA12.mono hgB.subset (fun _ x => x)) (hA21.mono hgB.subset (fun _ x => x)) hB12 hB21
        have hπ₄ := hgC1.varsInPrefix hπ₃
        have hsub14 : π₁ ⊆ π₄ := List.Subset.trans hsub13 hgC1.subset
        obtain ⟨π₅, hgC2, h12_2, h21_2⟩ := nandGate_equiv_cond (pfx0 := pfx0) (φ := φ) [] hπ₄
          (hg₂1.mono hsub14) (hg₂2.mono hsub14) h12_1 h21_1 h12_1 h21_1
        refine ⟨π₅, (((hgA.trans hgB).trans hgC1).trans hgC2).mono (by simp [propSize_and]; omega),
          h12_2, h21_2⟩

/-- Conditional equivalence between `NandEnc A` and `NandEnc (propSubstVar u (boolToProp b) A)`
under `ρ u = b`, derived in `≤ 64 * propSize A` `IndExt QU-Res` steps. -/
theorem nandEnc_subst_bool {pfx0 pfx1 : DQBFPrefix ℕ} {φ : CNF ℕ} {π₁ : List (Clause ℕ)}
    {f : ℕ} {ρ : ℕ → ℕ} {A : Proposition ℕ} {e₁ e₂ : Literal ℕ} (u : ℕ) (b : Bool)
    (hπ₁ : ∀ D ∈ π₁, ∀ l ∈ D, l.1 ∈ pfx1.allVars)
    (h1 : NandEnc pfx1 π₁ f ρ A e₁)
    (h2 : NandEnc pfx1 π₁ f ρ (propSubstVar u (boolToProp b) A) e₂) :
    ∃ π₂, IndExtQUResGrows pfx0 φ pfx1 π₁ pfx1 π₂ (64 * propSize A) ∧
      ImpliesIn π₂ [e₁.negate, (ρ u, !b), e₂] ∧
      ImpliesIn π₂ [e₂.negate, (ρ u, !b), e₁] := by
  induction A generalizing π₁ e₁ e₂ with
  | falsum =>
    simp only [propSubstVar_falsum] at h2
    cases h1; cases h2
    refine ⟨π₁, IndExtQUResGrows.refl.mono (by simp),
      Or.inl ⟨(f, false), List.mem_cons_self,
        List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)⟩,
      Or.inl ⟨(f, false), List.mem_cons_self,
        List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)⟩⟩
  | atom v =>
    cases h1
    by_cases hvu : v = u
    · subst hvu
      cases b
      · simp only [propSubstVar_atom, ↓reduceIte, boolToProp_false] at h2
        cases h2 with
        | falsum _ _ hfc =>
          refine ⟨π₁, IndExtQUResGrows.refl.mono (by simp), ?_, ?_⟩
          · exact Or.inl ⟨(ρ v, false), List.mem_cons_self,
              List.mem_cons_of_mem _ List.mem_cons_self⟩
          · exact Or.inr ⟨[(f, false)], hfc, fun l hl => by
              rw [List.mem_singleton.1 hl]; exact List.mem_cons_self⟩
      · simp only [propSubstVar_atom, ↓reduceIte, boolToProp_true, Proposition.verum] at h2
        cases h2 with
        | @imp _ _ l₁ l₂ g hF1 hF2 hg _ _ =>
          cases hF1; cases hF2
          let Γ : List (Clause ℕ) := [[(g, true), (f, true)], [(f, false)]]
          have hΓ : ∀ D ∈ Γ, ImpliesIn π₁ D := fun D hD => by
            simp only [Γ, List.mem_cons, List.not_mem_nil, or_false] at hD
            rcases hD with rfl | rfl
            · exact .of_mem hg.1
            · exact .of_mem (by assumption)
          obtain ⟨π₂, hgC, hgt⟩ := impliesIn_of_small (pfx0 := pfx0) (φ := φ) Γ [f]
            [(ρ v, false), (ρ v, false), (g, true)] hπ₁ hΓ
            (fun D hD l hl => by
              simp only [Γ, List.mem_cons, List.not_mem_nil, or_false] at hD
              rcases hD with rfl | rfl <;>
                simp only [List.mem_cons, List.not_mem_nil, or_false] at hl <;>
                rcases hl with rfl | rfl <;> simp)
            fun τ hτ => by
              have h1' := hτ [(g, true), (f, true)] (by simp [Γ])
              have h2' := hτ [(f, false)] (by simp [Γ])
              simp only [Clause.eval, List.any_cons, List.any_nil, Bool.or_false,
                Bool.or_eq_true] at h1' h2' ⊢
              rw [← eval_litToProp, ← eval_litToProp, litToProp_true, litToProp_true,
                Proposition.eval_atom_bool, Proposition.eval_atom_bool] at h1'
              rw [← eval_litToProp, litToProp_false, eval_neg, Proposition.eval_atom_bool] at h2'
              right; right
              rw [← eval_litToProp τ (g, true), litToProp_true, Proposition.eval_atom_bool]
              cases htf : τ f <;> cases htg : τ g <;> simp_all
          refine ⟨π₂, hgC.mono (by simp), hgt,
            Or.inl ⟨(ρ v, false), List.mem_cons_of_mem _ List.mem_cons_self,
              List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)⟩⟩
    · simp only [propSubstVar_atom, hvu, ↓reduceIte] at h2
      cases h2
      refine ⟨π₁, IndExtQUResGrows.refl.mono (by simp),
        Or.inl ⟨(ρ v, false), List.mem_cons_self,
          List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)⟩,
        Or.inl ⟨(ρ v, false), List.mem_cons_self,
          List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)⟩⟩
  | or A B ihA ihB =>
    cases h1 with
    | @or _ _ l₁ l₂ g hA1 hB1 hg1 _ _ =>
      simp only [propSubstVar_or] at h2
      cases h2 with
      | @or _ _ l₁' l₂' g' hA2 hB2 hg2 _ _ =>
        obtain ⟨π₂, hgA, hA12, hA21⟩ := ihA hπ₁ hA1 hA2
        have hπ₂ := hgA.varsInPrefix hπ₁
        obtain ⟨π₃, hgB, hB12, hB21⟩ := ihB hπ₂
          (hB1.mono (DQBFPrefix.Extends.refl _) hgA.subset)
          (hB2.mono (DQBFPrefix.Extends.refl _) hgA.subset)
        have hπ₃ := hgB.varsInPrefix hπ₂
        have hsub13 : π₁ ⊆ π₃ := List.Subset.trans hgA.subset hgB.subset
        obtain ⟨π₄, hgC, h12, h21⟩ := nandGate_equiv_cond (pfx0 := pfx0) (φ := φ) [(ρ u, !b)] hπ₃
          (hg1.mono hsub13) (hg2.mono hsub13)
          (impliesIn_neg_flip (hA21.mono hgB.subset (fun _ x => x)))
          (impliesIn_neg_flip (hA12.mono hgB.subset (fun _ x => x)))
          (impliesIn_neg_flip hB21) (impliesIn_neg_flip hB12)
        refine ⟨π₄, ((hgA.trans hgB).trans hgC).mono (by simp [propSize_or]; omega), h12, h21⟩
  | imp A B ihA ihB =>
    cases h1 with
    | @imp _ _ l₁ l₂ g hA1 hB1 hg1 _ _ =>
      simp only [propSubstVar_imp] at h2
      cases h2 with
      | @imp _ _ l₁' l₂' g' hA2 hB2 hg2 _ _ =>
        obtain ⟨π₂, hgA, hA12, hA21⟩ := ihA hπ₁ hA1 hA2
        have hπ₂ := hgA.varsInPrefix hπ₁
        obtain ⟨π₃, hgB, hB12, hB21⟩ := ihB hπ₂
          (hB1.mono (DQBFPrefix.Extends.refl _) hgA.subset)
          (hB2.mono (DQBFPrefix.Extends.refl _) hgA.subset)
        have hπ₃ := hgB.varsInPrefix hπ₂
        have hsub13 : π₁ ⊆ π₃ := List.Subset.trans hgA.subset hgB.subset
        obtain ⟨π₄, hgC, h12, h21⟩ := nandGate_equiv_cond (pfx0 := pfx0) (φ := φ) [(ρ u, !b)] hπ₃
          (hg1.mono hsub13) (hg2.mono hsub13)
          (hA12.mono hgB.subset (fun _ x => x)) (hA21.mono hgB.subset (fun _ x => x))
          (impliesIn_neg_flip hB21) (impliesIn_neg_flip hB12)
        refine ⟨π₄, ((hgA.trans hgB).trans hgC).mono (by simp [propSize_imp]; omega), h12, h21⟩
  | and A B ihA ihB =>
    cases h1 with
    | @and _ _ l₁ l₂ g₁ g₂ hA1 hB1 hg₁1 hg₂1 _ _ _ _ =>
      simp only [propSubstVar_and] at h2
      cases h2 with
      | @and _ _ l₁' l₂' g₁' g₂' hA2 hB2 hg₁2 hg₂2 _ _ _ _ =>
        obtain ⟨π₂, hgA, hA12, hA21⟩ := ihA hπ₁ hA1 hA2
        have hπ₂ := hgA.varsInPrefix hπ₁
        obtain ⟨π₃, hgB, hB12, hB21⟩ := ihB hπ₂
          (hB1.mono (DQBFPrefix.Extends.refl _) hgA.subset)
          (hB2.mono (DQBFPrefix.Extends.refl _) hgA.subset)
        have hπ₃ := hgB.varsInPrefix hπ₂
        have hsub13 : π₁ ⊆ π₃ := List.Subset.trans hgA.subset hgB.subset
        obtain ⟨π₄, hgC1, h12_1, h21_1⟩ := nandGate_equiv_cond (pfx0 := pfx0) (φ := φ) [(ρ u, !b)]
          hπ₃ (hg₁1.mono hsub13) (hg₁2.mono hsub13)
          (hA12.mono hgB.subset (fun _ x => x)) (hA21.mono hgB.subset (fun _ x => x)) hB12 hB21
        have hπ₄ := hgC1.varsInPrefix hπ₃
        have hsub14 : π₁ ⊆ π₄ := List.Subset.trans hsub13 hgC1.subset
        obtain ⟨π₅, hgC2, h12_2, h21_2⟩ := nandGate_equiv_cond (pfx0 := pfx0) (φ := φ) [(ρ u, !b)]
          hπ₄ (hg₂1.mono hsub14) (hg₂2.mono hsub14) h12_1 h21_1 h12_1 h21_1
        refine ⟨π₅, (((hgA.trans hgB).trans hgC1).trans hgC2).mono (by simp [propSize_and]; omega),
          h12_2, h21_2⟩

end Papers.arxiv_2505_20069
