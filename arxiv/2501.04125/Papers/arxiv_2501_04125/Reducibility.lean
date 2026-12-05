module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Vadim K. Weinstein, "$G$-systems and 4E Cognitive Science", arXiv:2501.04125 (2025-01-07, v1),
https://arxiv.org/abs/2501.04125. Original paper copyright (c) 2025 Vadim K. Weinstein, licensed
under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements,
constructions, and proofs translated and formalized in Lean 4; no endorsement by the original
author is implied. See README.md. -/

public import Mathlib.Data.ZMod.Defs
public import Papers.arxiv_2501_04125.Coupling
import Mathlib.Algebra.Group.TypeTags.Basic
import Mathlib.Tactic.FinCases

/-!
# Reducibility, Emergence, and the Decomposition Characterization

This module formalizes Sections 2.2 and 2.4 of Vadim K. Weinstein,
*$G$-systems and 4E Cognitive Science* (`arXiv:2501.04125v1`,
`Coupling.tex`):

1. **Reducibility and emergence laws** (Section 2.2, lines 566–592):
   `GSystem.IsReducible.isEmergent`, `GSystem.IsReducible.comm`,
   `GSystem.IsEmergent.comp`, `GSystem.IsEmergent.iterate`,
   `GSystem.IsReducible.iterate_isEmergent`, and their additive counterparts via
   `@[to_additive]`.
2. **Emergent but not reducible system** (Section 2.2, Theorem 1, lines 594–602):
   explicit 4-state system `thmIrreducibleSys` over `ZMod 2` on `Fin 4` with cover
   `thmIrreducibleX = {0, 1, 2}` and `thmIrreducibleY = {1, 2, 3}`, proving `IsAddReducible`,
   `(iterate 2).IsAddEmergent`, `¬ (iterate 2).IsAddReducible`, and existential packages
   `exists_isAddReducible_not_iterate_two` and `exists_isReducible_not_iterate_two`.
3. **Characterization of reducibility and repaired theorem** (Section 2.4, lines 707–740):
   - `ReducibilityQuadCond`, `ReducibilityEqCond` (condition 2), `ReducibilityDepCond`
     (condition 3), and `ReducibilityRectCond` (rectangle law on `X ∩ Y`).
   - Forward implications `(1) → (2)` (`GSystem.IsAddReducible.reducibilityEqCond`) and
     `(1) → (3)` (`GSystem.IsAddReducible.reducibilityDepCond`).
   - Sharp repaired characterization over `[AddCommGroup G]`:
     `isAddReducible_iff_modelsDep_and_rect`, showing `sys.IsAddReducible X Y hcov` iff
     `sys.ModelsDep X (X \ Y)`, `sys.ModelsDep Y (Y \ X)`, and `ReducibilityRectCond sys X Y`.
   - Compiling counterexamples separating all reverse/cross implications in Section 2.4:
     `reducibility_cond2_not_implies_cond3` (`γ²` on `Fin 4` over `ZMod 2`),
     `reducibility_cond3_not_implies_cond2` (`Fin 3` over `ZMod 2`), and
     `reducibility_cond2_and_cond3_not_implies_reducible` (`Fin 3` over `ℤ`). See
     `README.md#formalization-notes`.

## Main declarations

* `Papers.arxiv_2501_04125.GSystem.IsReducible.isEmergent`,
  `Papers.arxiv_2501_04125.GSystem.IsAddReducible.isAddEmergent`
* `Papers.arxiv_2501_04125.GSystem.IsEmergent.comp`,
  `Papers.arxiv_2501_04125.GSystem.IsAddEmergent.comp`
* `Papers.arxiv_2501_04125.GSystem.IsReducible.iterate_isEmergent`,
  `Papers.arxiv_2501_04125.GSystem.IsAddReducible.iterate_isAddEmergent`
* `Papers.arxiv_2501_04125.thmIrreducibleSys`,
  `Papers.arxiv_2501_04125.thmIrreducibleSys_isAddReducible`,
  `Papers.arxiv_2501_04125.not_thmIrreducibleSys_iterate_two_isAddReducible`,
  `Papers.arxiv_2501_04125.exists_isAddReducible_not_iterate_two`,
  `Papers.arxiv_2501_04125.exists_isReducible_not_iterate_two`
* `Papers.arxiv_2501_04125.ReducibilityQuadCond`, `Papers.arxiv_2501_04125.ReducibilityEqCond`,
  `Papers.arxiv_2501_04125.ReducibilityDepCond`, `Papers.arxiv_2501_04125.ReducibilityRectCond`
* `Papers.arxiv_2501_04125.GSystem.IsAddReducible.reducibilityEqCond`,
  `Papers.arxiv_2501_04125.GSystem.IsAddReducible.reducibilityDepCond`
* `Papers.arxiv_2501_04125.isAddReducible_iff_modelsDep_and_rect`
* `Papers.arxiv_2501_04125.reducibility_cond2_not_implies_cond3`,
  `Papers.arxiv_2501_04125.reducibility_cond3_not_implies_cond2`,
  `Papers.arxiv_2501_04125.reducibility_cond2_and_cond3_not_implies_reducible`

## Source correspondence

* `Coupling.tex` (`arXiv:2501.04125v1`):
  - Section 2.2 (lines 568–592): `GSystem.IsReducible.isEmergent`, `GSystem.IsEmergent.comp`,
    `GSystem.IsReducible.iterate_isEmergent`.
  - Section 2.2, Theorem 1 (Emergent, not reducible, lines 594–602): `thmIrreducibleSys`,
    `thmIrreducibleSys_isAddReducible`, `thmIrreducibleSys_iterate_two_isAddEmergent`,
    `not_thmIrreducibleSys_iterate_two_isAddReducible`, `exists_isAddReducible_not_iterate_two`,
    `exists_isReducible_not_iterate_two`.
  - Section 2.4, Characterization of reducibility (lines 707–740): `ReducibilityQuadCond`,
    `ReducibilityEqCond`, `ReducibilityDepCond`, `ReducibilityRectCond`,
    `GSystem.IsAddReducible.reducibilityEqCond`, `GSystem.IsAddReducible.reducibilityDepCond`,
    `isAddReducible_iff_modelsDep_and_rect`, `reducibility_cond2_not_implies_cond3`,
    `reducibility_cond3_not_implies_cond2`,
    `reducibility_cond2_and_cond3_not_implies_reducible`.
-/

@[expose] public section

namespace Papers.arxiv_2501_04125

/-! ### 1. Reducibility and Emergence Structural Laws -/

section EmergenceLaws

variable {G Z : Type*}

namespace GSystem

/-- Every reducible `$G$-system` is emergent over the same cover `{X, Y}`. -/
@[to_additive IsAddReducible.isAddEmergent
/-- Every additively reducible `$G$-system` is additively emergent over the same cover
`{X, Y}`. -/]
theorem IsReducible.isEmergent [Mul G] {sys : GSystem G Z} {X Y : Set Z}
    {hcov : X ∪ Y = Set.univ} (h : sys.IsReducible X Y hcov) :
    sys.IsEmergent X Y hcov := by
  rw [GSystem.isEmergent_iff]
  refine ⟨[sys], List.cons_ne_nil sys [], ?_, ?_⟩
  · intro γ hγ
    rw [List.mem_singleton.mp hγ]
    exact h
  · simp [Function.comp_id]

/-- Reducibility over a cover `{X, Y}` is symmetric when `G` is commutative. -/
@[to_additive
/-- Additive reducibility over a cover `{X, Y}` is symmetric when `G` is commutative. -/]
theorem IsReducible.comm [CommMagma G] {sys : GSystem G Z} {X Y : Set Z}
    {hcov : X ∪ Y = Set.univ} (hcov' : Y ∪ X = Set.univ)
    (h : sys.IsReducible X Y hcov) :
    sys.IsReducible Y X hcov' := by
  rw [GSystem.isReducible_iff] at h ⊢
  rcases h with ⟨α, β, rfl⟩
  exact ⟨β, α, coupleCover_comm X Y hcov hcov' α β⟩

/-- Composition of two emergent `$G$-systems` over `{X, Y}` is emergent over `{X, Y}`. -/
@[to_additive
/-- Composition of two additively emergent `$G$-systems` over `{X, Y}` is additively emergent
over `{X, Y}`. -/]
theorem IsEmergent.comp [Mul G] {sys sys₁ sys₂ : GSystem G Z} {X Y : Set Z}
    {hcov : X ∪ Y = Set.univ} (h₁ : sys₁.IsEmergent X Y hcov)
    (h₂ : sys₂.IsEmergent X Y hcov) (hcomp : sys.step = sys₁.step ∘ sys₂.step) :
    sys.IsEmergent X Y hcov := by
  rw [GSystem.isEmergent_iff] at h₁ h₂ ⊢
  rcases h₁ with ⟨l₁, hl₁_ne, hl₁_red, hl₁_step⟩
  rcases h₂ with ⟨l₂, hl₂_ne, hl₂_red, hl₂_step⟩
  refine ⟨l₁ ++ l₂, List.append_ne_nil_of_left_ne_nil hl₁_ne l₂, ?_, ?_⟩
  · intro γ hγ
    rcases List.mem_append.mp hγ with hγ₁ | hγ₂
    · exact hl₁_red γ hγ₁
    · exact hl₂_red γ hγ₂
  · rw [List.map_append, List.foldr_append, ← hl₂_step, hcomp]
    have hl : ∀ (l : List (GSystem G Z)) (f : (Z → G) → (Z → G)),
        List.foldr (· ∘ ·) f (l.map GSystem.step) =
          (List.foldr (· ∘ ·) id (l.map GSystem.step)) ∘ f := by
      intro l f
      induction l with
      | nil => rfl
      | cons c cs ihc =>
          simp only [List.map_cons, List.foldr_cons]
          rw [ihc]
          rfl
    rw [hl l₁ _, ← hl₁_step]

/-- Any positive iterate `n ≥ 1` of an emergent `$G$-system` is emergent over `{X, Y}`. -/
@[to_additive
/-- Any positive iterate `n ≥ 1` of an additively emergent `$G$-system` is additively emergent
over `{X, Y}`. -/]
theorem IsEmergent.iterate [Mul G] {sys : GSystem G Z} {X Y : Set Z}
    {hcov : X ∪ Y = Set.univ} (h : sys.IsEmergent X Y hcov) {n : ℕ} (hn : 1 ≤ n) :
    (sys.iterate n).IsEmergent X Y hcov := by
  rcases Nat.exists_eq_add_of_le' hn with ⟨k, rfl⟩
  induction k with
  | zero => simpa using h
  | succ k ih =>
      have hsucc : 1 ≤ k + 1 := Nat.succ_le_succ (Nat.zero_le k)
      exact h.comp (ih hsucc) (sys.iterate_succ (k + 1))

/-- Any positive iterate `n ≥ 1` of a reducible `$G$-system` is emergent over `{X, Y}`. -/
@[to_additive IsAddReducible.iterate_isAddEmergent
/-- Any positive iterate `n ≥ 1` of an additively reducible `$G$-system` is additively emergent
over `{X, Y}`. -/]
theorem IsReducible.iterate_isEmergent [Mul G] {sys : GSystem G Z} {X Y : Set Z}
    {hcov : X ∪ Y = Set.univ} (h : sys.IsReducible X Y hcov) {n : ℕ} (hn : 1 ≤ n) :
    (sys.iterate n).IsEmergent X Y hcov :=
  h.isEmergent.iterate hn

end GSystem

end EmergenceLaws

/-! ### 2. An Emergent System Whose Square Is Not Reducible -/

section IrreducibleTheorem

/-- Maximum operation on `ZMod 2` with `0 < 1`. -/
def maxZMod2 (a b : ZMod 2) : ZMod 2 :=
  if a = 1 ∨ b = 1 then 1 else 0

/-- Agreement of `maxZMod2` with `max` of underlying `ℕ` representatives in `{0, 1}`. -/
theorem maxZMod2_eq_val_sup (a b : ZMod 2) :
    maxZMod2 a b = ((max a.val b.val : ℕ) : ZMod 2) := by
  revert a b
  decide

@[simp]
theorem maxZMod2_zero_left (b : ZMod 2) : maxZMod2 0 b = b := by
  revert b
  decide

@[simp]
theorem maxZMod2_left_zero (a : ZMod 2) : maxZMod2 a 0 = a := by
  revert a
  decide

@[simp]
theorem maxZMod2_one_left (b : ZMod 2) : maxZMod2 1 b = 1 := by
  revert b
  decide

@[simp]
theorem maxZMod2_right_one (a : ZMod 2) : maxZMod2 a 1 = 1 := by
  revert a
  decide

/-- Left cover piece `X = {0, 1, 2}` inside `Fin 4`. -/
def thmIrreducibleX : Set (Fin 4) :=
  {z | z.val ≤ 2}

/-- Right cover piece `Y = {1, 2, 3}` inside `Fin 4`. -/
def thmIrreducibleY : Set (Fin 4) :=
  {z | 1 ≤ z.val}

/-- Definitional unfolding of `thmIrreducibleX`. -/
theorem thmIrreducibleX_def : thmIrreducibleX = {z : Fin 4 | z.val ≤ 2} :=
  rfl

/-- Definitional unfolding of `thmIrreducibleY`. -/
theorem thmIrreducibleY_def : thmIrreducibleY = {z : Fin 4 | 1 ≤ z.val} :=
  rfl

@[simp]
theorem mem_thmIrreducibleX_iff (z : Fin 4) : z ∈ thmIrreducibleX ↔ z.val ≤ 2 :=
  Iff.rfl

@[simp]
theorem mem_thmIrreducibleY_iff (z : Fin 4) : z ∈ thmIrreducibleY ↔ 1 ≤ z.val :=
  Iff.rfl

/-- `{X, Y}` covers `Fin 4`. -/
theorem thmIrreducibleCover : thmIrreducibleX ∪ thmIrreducibleY = Set.univ := by
  ext z
  simp only [Set.mem_union, Set.mem_univ, iff_true, mem_thmIrreducibleX_iff,
    mem_thmIrreducibleY_iff]
  omega

/-- Concrete `ZMod 2`-system `γ(b₀, b₁, b₂, b₃) = (b₀, max {b₀, b₂}, b₃, b₃)` on `Fin 4`. -/
def thmIrreducibleSys : GSystem (ZMod 2) (Fin 4) where
  step b z :=
    match z with
    | 0 => b 0
    | 1 => maxZMod2 (b 0) (b 2)
    | 2 => b 3
    | 3 => b 3

@[simp]
theorem thmIrreducibleSys_step_0 (b : Fin 4 → ZMod 2) :
    thmIrreducibleSys.step b 0 = b 0 :=
  rfl

@[simp]
theorem thmIrreducibleSys_step_1 (b : Fin 4 → ZMod 2) :
    thmIrreducibleSys.step b 1 = maxZMod2 (b 0) (b 2) :=
  rfl

@[simp]
theorem thmIrreducibleSys_step_2 (b : Fin 4 → ZMod 2) :
    thmIrreducibleSys.step b 2 = b 3 :=
  rfl

@[simp]
theorem thmIrreducibleSys_step_3 (b : Fin 4 → ZMod 2) :
    thmIrreducibleSys.step b 3 = b 3 :=
  rfl

/-- Explicit formula for the 2-step iterate `γ²(b₀, b₁, b₂, b₃) = (b₀, max {b₀, b₃}, b₃, b₃)`. -/
theorem thmIrreducibleSys_iterate_two_apply (b : Fin 4 → ZMod 2) :
    (thmIrreducibleSys.iterate 2).step b = fun z ↦
      match z with
      | 0 => b 0
      | 1 => maxZMod2 (b 0) (b 3)
      | 2 => b 3
      | 3 => b 3 := by
  funext z
  rw [GSystem.iterate_step, Function.iterate_succ_apply', Function.iterate_one]
  fin_cases z <;> rfl

/-- `thmIrreducibleSys` is additively reducible to `{X, Y} = {{0, 1, 2}, {1, 2, 3}}`. -/
theorem thmIrreducibleSys_isAddReducible :
    thmIrreducibleSys.IsAddReducible thmIrreducibleX thmIrreducibleY thmIrreducibleCover := by
  rw [GSystem.isAddReducible_iff]
  let α : GSystem (ZMod 2) thmIrreducibleX := ⟨fun g x ↦
    match x.1 with
    | 0 => g ⟨0, by simp⟩
    | 1 => maxZMod2 (g ⟨0, by simp⟩) (g ⟨2, by simp⟩)
    | 2 => 0
    | 3 => 0⟩
  let β : GSystem (ZMod 2) thmIrreducibleY := ⟨fun g y ↦
    match y.1 with
    | 0 => 0
    | 1 => 0
    | 2 => g ⟨3, by simp⟩
    | 3 => g ⟨3, by simp⟩⟩
  refine ⟨α, β, ?_⟩
  apply GSystem.ext_apply
  intro g z
  fin_cases z
  · change thmIrreducibleSys.step g 0 =
        (addCoupleCover thmIrreducibleX thmIrreducibleY thmIrreducibleCover α β).step g 0
    have hz : (0 : Fin 4) ∈ thmIrreducibleX \ thmIrreducibleY := ⟨by simp, by simp⟩
    rw [addCoupleCover_apply_of_mem_sdiff _ _ _ _ _ _ hz]
    rfl
  · change thmIrreducibleSys.step g 1 =
        (addCoupleCover thmIrreducibleX thmIrreducibleY thmIrreducibleCover α β).step g 1
    have hz : (1 : Fin 4) ∈ thmIrreducibleX ∩ thmIrreducibleY := ⟨by simp, by simp⟩
    rw [addCoupleCover_apply_of_mem_inter _ _ _ _ _ _ hz]
    change maxZMod2 (g 0) (g 2) = maxZMod2 (g 0) (g 2) + 0
    rw [add_zero]
  · change thmIrreducibleSys.step g 2 =
        (addCoupleCover thmIrreducibleX thmIrreducibleY thmIrreducibleCover α β).step g 2
    have hz : (2 : Fin 4) ∈ thmIrreducibleX ∩ thmIrreducibleY := ⟨by simp, by simp⟩
    rw [addCoupleCover_apply_of_mem_inter _ _ _ _ _ _ hz]
    change g 3 = 0 + g 3
    rw [zero_add]
  · change thmIrreducibleSys.step g 3 =
        (addCoupleCover thmIrreducibleX thmIrreducibleY thmIrreducibleCover α β).step g 3
    have hz : (3 : Fin 4) ∈ thmIrreducibleY \ thmIrreducibleX := ⟨by simp, by simp⟩
    rw [addCoupleCover_apply_of_mem_sdiff_right _ _ _ _ _ _ hz]
    rfl

/-- `(thmIrreducibleSys.iterate 2)` is additively emergent over `{X, Y}`. -/
theorem thmIrreducibleSys_iterate_two_isAddEmergent :
    (thmIrreducibleSys.iterate 2).IsAddEmergent
      thmIrreducibleX thmIrreducibleY thmIrreducibleCover :=
  thmIrreducibleSys_isAddReducible.iterate_isAddEmergent (by omega)

/-- `(thmIrreducibleSys.iterate 2)` is *not* additively reducible to `{X, Y}`. -/
theorem not_thmIrreducibleSys_iterate_two_isAddReducible :
    ¬ (thmIrreducibleSys.iterate 2).IsAddReducible
      thmIrreducibleX thmIrreducibleY thmIrreducibleCover := by
  rw [GSystem.isAddReducible_iff]
  rintro ⟨α, β, hEq⟩
  let g00 : Fin 4 → ZMod 2 := fun _ ↦ 0
  let g10 : Fin 4 → ZMod 2 := fun z ↦ if z = 0 then 1 else 0
  let g01 : Fin 4 → ZMod 2 := fun z ↦ if z = 3 then 1 else 0
  let g11 : Fin 4 → ZMod 2 := fun z ↦ if z = 0 ∨ z = 3 then 1 else 0
  have hstep : ∀ g : Fin 4 → ZMod 2,
      (thmIrreducibleSys.iterate 2).step g 1 =
        α.step (restrictSet thmIrreducibleX g) ⟨1, by simp⟩ +
          β.step (restrictSet thmIrreducibleY g) ⟨1, by simp⟩ := by
    intro g
    have h1 : (1 : Fin 4) ∈ thmIrreducibleX ∩ thmIrreducibleY := ⟨by simp, by simp⟩
    rw [hEq, addCoupleCover_apply_of_mem_inter _ _ _ _ _ _ h1]
  have hx_ne3 : ∀ x ∈ thmIrreducibleX, x ≠ 3 := by
    intro x hx h
    subst h
    rw [mem_thmIrreducibleX_iff] at hx
    omega
  have hy_ne0 : ∀ y ∈ thmIrreducibleY, y ≠ 0 := by
    intro y hy h
    subst h
    rw [mem_thmIrreducibleY_iff] at hy
    omega
  have hX0 : restrictSet thmIrreducibleX g00 = restrictSet thmIrreducibleX g01 := by
    funext ⟨x, hx⟩
    simp [g00, g01, hx_ne3 x hx]
  have hX1 : restrictSet thmIrreducibleX g10 = restrictSet thmIrreducibleX g11 := by
    funext ⟨x, hx⟩
    simp [g10, g11, hx_ne3 x hx]
  have hY0 : restrictSet thmIrreducibleY g00 = restrictSet thmIrreducibleY g10 := by
    funext ⟨y, hy⟩
    simp [g00, g10, hy_ne0 y hy]
  have hY1 : restrictSet thmIrreducibleY g01 = restrictSet thmIrreducibleY g11 := by
    funext ⟨y, hy⟩
    simp [g01, g11, hy_ne0 y hy]
  have e00 := hstep g00
  have e10 := hstep g10
  have e01 := hstep g01
  have e11 := hstep g11
  rw [thmIrreducibleSys_iterate_two_apply] at e00 e10 e01 e11
  have v00 : (0 : ZMod 2) =
      α.step (restrictSet thmIrreducibleX g00) ⟨1, by simp⟩ +
        β.step (restrictSet thmIrreducibleY g00) ⟨1, by simp⟩ := by
    simpa [g00] using e00
  have v10 : (1 : ZMod 2) =
      α.step (restrictSet thmIrreducibleX g10) ⟨1, by simp⟩ +
        β.step (restrictSet thmIrreducibleY g10) ⟨1, by simp⟩ := by
    simpa [g10] using e10
  have v01 : (1 : ZMod 2) =
      α.step (restrictSet thmIrreducibleX g01) ⟨1, by simp⟩ +
        β.step (restrictSet thmIrreducibleY g01) ⟨1, by simp⟩ := by
    simpa [g01] using e01
  have v11 : (1 : ZMod 2) =
      α.step (restrictSet thmIrreducibleX g11) ⟨1, by simp⟩ +
        β.step (restrictSet thmIrreducibleY g11) ⟨1, by simp⟩ := by
    simpa [g11] using e11
  rw [← hX0, hY1] at v01
  have hsumL : (0 : ZMod 2) + 1 =
      (α.step (restrictSet thmIrreducibleX g00) ⟨1, by simp⟩ +
        α.step (restrictSet thmIrreducibleX g11) ⟨1, by simp⟩) +
      (β.step (restrictSet thmIrreducibleY g00) ⟨1, by simp⟩ +
        β.step (restrictSet thmIrreducibleY g11) ⟨1, by simp⟩) := by
    rw [v00, v11]
    ac_rfl
  have hsumR : (1 : ZMod 2) + 1 =
      (α.step (restrictSet thmIrreducibleX g00) ⟨1, by simp⟩ +
        α.step (restrictSet thmIrreducibleX g11) ⟨1, by simp⟩) +
      (β.step (restrictSet thmIrreducibleY g00) ⟨1, by simp⟩ +
        β.step (restrictSet thmIrreducibleY g11) ⟨1, by simp⟩) := by
    nth_rw 1 [v10]
    rw [v01, hX1, ← hY0]
    ac_rfl
  have hbad : (0 : ZMod 2) + 1 = 1 + 1 := hsumL.trans hsumR.symm
  revert hbad
  decide

/-- Existential additive counterexample to reducibility of iterates: there exist an abelian group
`G`, a `$G$-system` `sys`, and a cover `{X, Y}` such that `sys` is additively reducible to `{X, Y}`
(and hence `sys.iterate 2` is additively emergent), while `sys.iterate 2` is not additively
reducible to `{X, Y}`. -/
theorem exists_isAddReducible_not_iterate_two :
    ∃ (G : Type) (_ : AddCommGroup G) (Z : Type) (sys : GSystem G Z) (X Y : Set Z)
      (hcov : X ∪ Y = Set.univ),
      sys.IsAddReducible X Y hcov ∧ (sys.iterate 2).IsAddEmergent X Y hcov ∧
        ¬ (sys.iterate 2).IsAddReducible X Y hcov :=
  ⟨ZMod 2, inferInstance, Fin 4, thmIrreducibleSys, thmIrreducibleX, thmIrreducibleY,
    thmIrreducibleCover, thmIrreducibleSys_isAddReducible,
    thmIrreducibleSys_iterate_two_isAddEmergent, not_thmIrreducibleSys_iterate_two_isAddReducible⟩

private def toMultiplicativeSys {Z : Type*} (sys : GSystem (ZMod 2) Z) :
    GSystem (Multiplicative (ZMod 2)) Z where
  step g z := Multiplicative.ofAdd (sys.step (fun x ↦ Multiplicative.toAdd (g x)) z)

private def ofMultiplicativeSys {Z : Type*} (sys : GSystem (Multiplicative (ZMod 2)) Z) :
    GSystem (ZMod 2) Z where
  step g z := Multiplicative.toAdd (sys.step (fun x ↦ Multiplicative.ofAdd (g x)) z)

private theorem toMultiplicativeSys_iterate {Z : Type*} (sys : GSystem (ZMod 2) Z) (n : ℕ) :
    (toMultiplicativeSys sys).iterate n = toMultiplicativeSys (sys.iterate n) := by
  have hstep : ∀ g : Z → Multiplicative (ZMod 2),
      (toMultiplicativeSys sys).step^[n] g = (toMultiplicativeSys (sys.iterate n)).step g := by
    induction n with
    | zero =>
        intro g
        rfl
    | succ n ih =>
        intro g
        funext z
        rw [Function.iterate_succ_apply', ih g]
        dsimp only [toMultiplicativeSys]
        rw [GSystem.iterate_step, GSystem.iterate_step, Function.iterate_succ_apply']
        rfl
  apply GSystem.ext_apply
  intro g z
  rw [GSystem.iterate_step, hstep g]

/-- Existential multiplicative counterexample to reducibility of iterates: transporting
`thmIrreducibleSys` to `Multiplicative (ZMod 2)` yields a commutative-group `$G$-system` reducible
to `{X, Y}` whose square is emergent over `{X, Y}` but not reducible to `{X, Y}`. -/
theorem exists_isReducible_not_iterate_two :
    ∃ (G : Type) (_ : CommGroup G) (Z : Type) (sys : GSystem G Z) (X Y : Set Z)
      (hcov : X ∪ Y = Set.univ),
      sys.IsReducible X Y hcov ∧ (sys.iterate 2).IsEmergent X Y hcov ∧
        ¬ (sys.iterate 2).IsReducible X Y hcov := by
  let sysM : GSystem (Multiplicative (ZMod 2)) (Fin 4) := toMultiplicativeSys thmIrreducibleSys
  have hred : sysM.IsReducible thmIrreducibleX thmIrreducibleY thmIrreducibleCover := by
    rcases thmIrreducibleSys_isAddReducible with ⟨α, β, hEq⟩
    rw [GSystem.isReducible_iff]
    refine ⟨toMultiplicativeSys α, toMultiplicativeSys β, ?_⟩
    apply GSystem.ext_apply
    intro g z
    change Multiplicative.ofAdd (thmIrreducibleSys.step (fun x ↦ Multiplicative.toAdd (g x)) z) = _
    rw [hEq]
    have hmem : z ∈ thmIrreducibleX ∪ thmIrreducibleY := by
      rw [thmIrreducibleCover]
      exact Set.mem_univ z
    rcases hmem with hx | hy
    · by_cases hy : z ∈ thmIrreducibleY
      · have hxy : z ∈ thmIrreducibleX ∩ thmIrreducibleY := ⟨hx, hy⟩
        rw [coupleCover_apply_of_mem_inter _ _ _ _ _ _ hxy,
          addCoupleCover_apply_of_mem_inter _ _ _ _ _ _ hxy]
        rfl
      · have hxy : z ∈ thmIrreducibleX \ thmIrreducibleY := ⟨hx, hy⟩
        rw [coupleCover_apply_of_mem_sdiff _ _ _ _ _ _ hxy,
          addCoupleCover_apply_of_mem_sdiff _ _ _ _ _ _ hxy]
        rfl
    · by_cases hx : z ∈ thmIrreducibleX
      · have hxy : z ∈ thmIrreducibleX ∩ thmIrreducibleY := ⟨hx, hy⟩
        rw [coupleCover_apply_of_mem_inter _ _ _ _ _ _ hxy,
          addCoupleCover_apply_of_mem_inter _ _ _ _ _ _ hxy]
        rfl
      · have hyx : z ∈ thmIrreducibleY \ thmIrreducibleX := ⟨hy, hx⟩
        rw [coupleCover_apply_of_mem_sdiff_right _ _ _ _ _ _ hyx,
          addCoupleCover_apply_of_mem_sdiff_right _ _ _ _ _ _ hyx]
        rfl
  refine ⟨Multiplicative (ZMod 2), inferInstance, Fin 4, sysM, thmIrreducibleX,
    thmIrreducibleY, thmIrreducibleCover, hred, hred.iterate_isEmergent (by omega), ?_⟩
  intro hred2
  rw [GSystem.isReducible_iff] at hred2
  rcases hred2 with ⟨αM, βM, hEq⟩
  apply not_thmIrreducibleSys_iterate_two_isAddReducible
  rw [GSystem.isAddReducible_iff]
  refine ⟨ofMultiplicativeSys αM, ofMultiplicativeSys βM, ?_⟩
  apply GSystem.ext_apply
  intro g z
  have hmul : (sysM.iterate 2).step (fun x ↦ Multiplicative.ofAdd (g x)) z =
      (coupleCover thmIrreducibleX thmIrreducibleY thmIrreducibleCover αM βM).step
        (fun x ↦ Multiplicative.ofAdd (g x)) z := by
    rw [← hEq]
  have hLHS : Multiplicative.toAdd ((sysM.iterate 2).step (fun x ↦ Multiplicative.ofAdd (g x)) z) =
      (thmIrreducibleSys.iterate 2).step g z := by
    change Multiplicative.toAdd
      ((toMultiplicativeSys thmIrreducibleSys |>.iterate 2).step
        (fun x ↦ Multiplicative.ofAdd (g x)) z) = _
    rw [toMultiplicativeSys_iterate]
    rfl
  rw [← hLHS, hmul]
  have hmem : z ∈ thmIrreducibleX ∪ thmIrreducibleY := by
    rw [thmIrreducibleCover]
    exact Set.mem_univ z
  rcases hmem with hx | hy
  · by_cases hy : z ∈ thmIrreducibleY
    · have hxy : z ∈ thmIrreducibleX ∩ thmIrreducibleY := ⟨hx, hy⟩
      rw [coupleCover_apply_of_mem_inter _ _ _ _ _ _ hxy,
        addCoupleCover_apply_of_mem_inter _ _ _ _ _ _ hxy]
      rfl
    · have hxy : z ∈ thmIrreducibleX \ thmIrreducibleY := ⟨hx, hy⟩
      rw [coupleCover_apply_of_mem_sdiff _ _ _ _ _ _ hxy,
        addCoupleCover_apply_of_mem_sdiff _ _ _ _ _ _ hxy]
      rfl
  · by_cases hx : z ∈ thmIrreducibleX
    · have hxy : z ∈ thmIrreducibleX ∩ thmIrreducibleY := ⟨hx, hy⟩
      rw [coupleCover_apply_of_mem_inter _ _ _ _ _ _ hxy,
        addCoupleCover_apply_of_mem_inter _ _ _ _ _ _ hxy]
      rfl
    · have hyx : z ∈ thmIrreducibleY \ thmIrreducibleX := ⟨hy, hx⟩
      rw [coupleCover_apply_of_mem_sdiff_right _ _ _ _ _ _ hyx,
        addCoupleCover_apply_of_mem_sdiff_right _ _ _ _ _ _ hyx]
      rfl

end IrreducibleTheorem

/-! ### 3. Characterization of Reducibility -/

section ReducibilityCharacterization

variable {G Z : Type*}

/-- Overlap agreement hypotheses for a quadruple `(g₀, g₁, g₀', g₁')` with respect to `{X, Y}`:
`Y.EqOn g₀ g₀'`, `Y.EqOn g₁ g₁'`, `X.EqOn g₀ g₁`, and `X.EqOn g₀' g₁'`. -/
def ReducibilityQuadCond (X Y : Set Z) (g₀ g₁ g₀' g₁' : Z → G) : Prop :=
  Y.EqOn g₀ g₀' ∧ Y.EqOn g₁ g₁' ∧ X.EqOn g₀ g₁ ∧ X.EqOn g₀' g₁'

/-- Definitional unfolding of `ReducibilityQuadCond`. -/
theorem reducibilityQuadCond_def (X Y : Set Z) (g₀ g₁ g₀' g₁' : Z → G) :
    ReducibilityQuadCond X Y g₀ g₁ g₀' g₁' =
      (Y.EqOn g₀ g₀' ∧ Y.EqOn g₁ g₁' ∧ X.EqOn g₀ g₁ ∧ X.EqOn g₀' g₁') :=
  rfl

/-- Equivalence characterization of `ReducibilityQuadCond`. -/
theorem reducibilityQuadCond_iff (X Y : Set Z) (g₀ g₁ g₀' g₁' : Z → G) :
    ReducibilityQuadCond X Y g₀ g₁ g₀' g₁' ↔
      Y.EqOn g₀ g₀' ∧ Y.EqOn g₁ g₁' ∧ X.EqOn g₀ g₁ ∧ X.EqOn g₀' g₁' :=
  Iff.rfl

/-- Transition-equality transfer condition across quadruples satisfying `ReducibilityQuadCond`. -/
def ReducibilityEqCond (sys : GSystem G Z) (X Y : Set Z) : Prop :=
  ∀ g₀ g₁ g₀' g₁' : Z → G, ReducibilityQuadCond X Y g₀ g₁ g₀' g₁' →
    (sys.step g₀ = sys.step g₁ → sys.step g₀' = sys.step g₁') ∧
    (sys.step g₀ = sys.step g₀' → sys.step g₁ = sys.step g₁')

/-- Definitional unfolding of `ReducibilityEqCond`. -/
theorem reducibilityEqCond_def (sys : GSystem G Z) (X Y : Set Z) :
    ReducibilityEqCond sys X Y =
      (∀ g₀ g₁ g₀' g₁' : Z → G, ReducibilityQuadCond X Y g₀ g₁ g₀' g₁' →
        (sys.step g₀ = sys.step g₁ → sys.step g₀' = sys.step g₁') ∧
        (sys.step g₀ = sys.step g₀' → sys.step g₁ = sys.step g₁')) :=
  rfl

/-- Pairwise dependence transfer condition over `X ∩ Y` across quadruples satisfying
`ReducibilityQuadCond`. -/
def ReducibilityDepCond (sys : GSystem G Z) (X Y : Set Z) : Prop :=
  ∀ g₀ g₁ g₀' g₁' : Z → G, ReducibilityQuadCond X Y g₀ g₁ g₀' g₁' →
    (sys.ModelsDepOn {g₀, g₁} X (X ∩ Y) → sys.ModelsDepOn {g₀', g₁'} X (X ∩ Y)) ∧
    (sys.ModelsDepOn {g₀, g₀'} Y (X ∩ Y) → sys.ModelsDepOn {g₁, g₁'} Y (X ∩ Y))

/-- Definitional unfolding of `ReducibilityDepCond`. -/
theorem reducibilityDepCond_def (sys : GSystem G Z) (X Y : Set Z) :
    ReducibilityDepCond sys X Y =
      (∀ g₀ g₁ g₀' g₁' : Z → G, ReducibilityQuadCond X Y g₀ g₁ g₀' g₁' →
        (sys.ModelsDepOn {g₀, g₁} X (X ∩ Y) → sys.ModelsDepOn {g₀', g₁'} X (X ∩ Y)) ∧
        (sys.ModelsDepOn {g₀, g₀'} Y (X ∩ Y) → sys.ModelsDepOn {g₁, g₁'} Y (X ∩ Y))) :=
  rfl

/-- Rectangle identity on `X ∩ Y` across overlapping quadruples:
`(sys.step g₀ + sys.step g₁')|_{X ∩ Y} = (sys.step g₁ + sys.step g₀')|_{X ∩ Y}`. -/
def ReducibilityRectCond [Add G] (sys : GSystem G Z) (X Y : Set Z) : Prop :=
  ∀ g₀ g₁ g₀' g₁' : Z → G, ReducibilityQuadCond X Y g₀ g₁ g₀' g₁' →
    restrictSet (X ∩ Y) (sys.step g₀) + restrictSet (X ∩ Y) (sys.step g₁') =
      restrictSet (X ∩ Y) (sys.step g₁) + restrictSet (X ∩ Y) (sys.step g₀')

/-- Definitional unfolding of `ReducibilityRectCond`. -/
theorem reducibilityRectCond_def [Add G] (sys : GSystem G Z) (X Y : Set Z) :
    ReducibilityRectCond sys X Y =
      (∀ g₀ g₁ g₀' g₁' : Z → G, ReducibilityQuadCond X Y g₀ g₁ g₀' g₁' →
        restrictSet (X ∩ Y) (sys.step g₀) + restrictSet (X ∩ Y) (sys.step g₁') =
          restrictSet (X ∩ Y) (sys.step g₁) + restrictSet (X ∩ Y) (sys.step g₀')) :=
  rfl

private theorem eqOn_pair_modelsDepOn_iff {sys : GSystem G Z} {S T : Set Z}
    {a b : Z → G} (hab : S.EqOn a b) :
    sys.ModelsDepOn {a, b} S T ↔ T.EqOn (sys.step a) (sys.step b) := by
  rw [GSystem.modelsDepOn_def]
  constructor
  · intro h
    exact h (Set.mem_insert a {b}) (Set.mem_insert_of_mem a (Set.mem_singleton b)) hab
  · intro h g₀ g₁ hg₀ hg₁ _
    rcases Set.mem_insert_iff.mp hg₀ with rfl | hg₀
    · rcases Set.mem_insert_iff.mp hg₁ with rfl | hg₁
      · exact Set.eqOn_refl _ _
      · rw [Set.mem_singleton_iff.mp hg₁]
        exact h
    · rw [Set.mem_singleton_iff.mp hg₀]
      rcases Set.mem_insert_iff.mp hg₁ with rfl | hg₁
      · exact h.symm
      · rw [Set.mem_singleton_iff.mp hg₁]
        exact Set.eqOn_refl _ _

/-- An additively reducible system determines `X \ Y` from `X`. -/
theorem GSystem.IsAddReducible.modelsDep_sdiff_left [Add G] {sys : GSystem G Z} {X Y : Set Z}
    {hcov : X ∪ Y = Set.univ} (h : sys.IsAddReducible X Y hcov) :
    sys.ModelsDep X (X \ Y) := by
  rw [GSystem.isAddReducible_iff] at h
  rcases h with ⟨α, β, rfl⟩
  rw [GSystem.modelsDep_iff]
  intro g₀ g₁ hX z hz
  have hres : restrictSet X g₀ = restrictSet X g₁ := (eqOn_iff_restrictSet_eq X g₀ g₁).mp hX
  rw [addCoupleCover_apply_of_mem_sdiff _ _ _ _ _ _ hz,
    addCoupleCover_apply_of_mem_sdiff _ _ _ _ _ _ hz, hres]

/-- An additively reducible system determines `Y \ X` from `Y`. -/
theorem GSystem.IsAddReducible.modelsDep_sdiff_right [Add G] {sys : GSystem G Z} {X Y : Set Z}
    {hcov : X ∪ Y = Set.univ} (h : sys.IsAddReducible X Y hcov) :
    sys.ModelsDep Y (Y \ X) := by
  rw [GSystem.isAddReducible_iff] at h
  rcases h with ⟨α, β, rfl⟩
  rw [GSystem.modelsDep_iff]
  intro g₀ g₁ hY z hz
  have hres : restrictSet Y g₀ = restrictSet Y g₁ := (eqOn_iff_restrictSet_eq Y g₀ g₁).mp hY
  rw [addCoupleCover_apply_of_mem_sdiff_right _ _ _ _ _ _ hz,
    addCoupleCover_apply_of_mem_sdiff_right _ _ _ _ _ _ hz, hres]

private theorem reducibilityQuad_restrictSet {X Y : Set Z} {g₀ g₁ g₀' g₁' : Z → G}
    (hquad : ReducibilityQuadCond X Y g₀ g₁ g₀' g₁') :
    restrictSet Y g₀ = restrictSet Y g₀' ∧ restrictSet Y g₁ = restrictSet Y g₁' ∧
      restrictSet X g₀ = restrictSet X g₁ ∧ restrictSet X g₀' = restrictSet X g₁' :=
  ⟨(eqOn_iff_restrictSet_eq Y g₀ g₀').mp hquad.1,
    (eqOn_iff_restrictSet_eq Y g₁ g₁').mp hquad.2.1,
    (eqOn_iff_restrictSet_eq X g₀ g₁).mp hquad.2.2.1,
    (eqOn_iff_restrictSet_eq X g₀' g₁').mp hquad.2.2.2⟩

private theorem addCoupleCover_inter_eq_left [Add G] [IsCancelAdd G]
    {X Y : Set Z} (hcov : X ∪ Y = Set.univ) (α : GSystem G X) (β : GSystem G Y)
    {g₀ g₁ g₀' g₁' : Z → G} (hquad : ReducibilityQuadCond X Y g₀ g₁ g₀' g₁')
    {z : Z} (hxy : z ∈ X ∩ Y)
    (hpt : (addCoupleCover X Y hcov α β).step g₀ z = (addCoupleCover X Y hcov α β).step g₁ z) :
    (addCoupleCover X Y hcov α β).step g₀' z = (addCoupleCover X Y hcov α β).step g₁' z := by
  rcases reducibilityQuad_restrictSet hquad with ⟨rY0, rY1, rX01, rX01'⟩
  rw [addCoupleCover_apply_of_mem_inter _ _ _ _ _ _ hxy,
    addCoupleCover_apply_of_mem_inter _ _ _ _ _ _ hxy, rX01] at hpt
  have hβ := add_left_cancel hpt
  rw [addCoupleCover_apply_of_mem_inter _ _ _ _ _ _ hxy,
    addCoupleCover_apply_of_mem_inter _ _ _ _ _ _ hxy, rX01', ← rY0, ← rY1, hβ]

private theorem addCoupleCover_inter_eq_right [Add G] [IsCancelAdd G]
    {X Y : Set Z} (hcov : X ∪ Y = Set.univ) (α : GSystem G X) (β : GSystem G Y)
    {g₀ g₁ g₀' g₁' : Z → G} (hquad : ReducibilityQuadCond X Y g₀ g₁ g₀' g₁')
    {z : Z} (hxy : z ∈ X ∩ Y)
    (hpt : (addCoupleCover X Y hcov α β).step g₀ z = (addCoupleCover X Y hcov α β).step g₀' z) :
    (addCoupleCover X Y hcov α β).step g₁ z = (addCoupleCover X Y hcov α β).step g₁' z := by
  rcases reducibilityQuad_restrictSet hquad with ⟨rY0, rY1, rX01, rX01'⟩
  rw [addCoupleCover_apply_of_mem_inter _ _ _ _ _ _ hxy,
    addCoupleCover_apply_of_mem_inter _ _ _ _ _ _ hxy, rY0] at hpt
  have hα := add_right_cancel hpt
  rw [addCoupleCover_apply_of_mem_inter _ _ _ _ _ _ hxy,
    addCoupleCover_apply_of_mem_inter _ _ _ _ _ _ hxy, ← rX01, ← rX01', rY1, hα]

/-- Every additively reducible `$G$-system` over a cancellative additive magma satisfies the
transition-equality transfer condition `ReducibilityEqCond`. -/
theorem GSystem.IsAddReducible.reducibilityEqCond [Add G] [IsCancelAdd G]
    {sys : GSystem G Z} {X Y : Set Z} {hcov : X ∪ Y = Set.univ}
    (h : sys.IsAddReducible X Y hcov) :
    ReducibilityEqCond sys X Y := by
  rw [GSystem.isAddReducible_iff] at h
  rcases h with ⟨α, β, rfl⟩
  intro g₀ g₁ g₀' g₁' hquad
  rcases reducibilityQuad_restrictSet hquad with ⟨rY0, rY1, rX01, rX01'⟩
  constructor
  · intro heq
    apply funext
    intro z
    have hz : z ∈ X ∪ Y := by
      rw [hcov]
      exact Set.mem_univ z
    rcases hz with hx | hy
    · by_cases hy : z ∈ Y
      · exact addCoupleCover_inter_eq_left hcov α β hquad ⟨hx, hy⟩ (congrFun heq z)
      · have hxy : z ∈ X \ Y := ⟨hx, hy⟩
        rw [addCoupleCover_apply_of_mem_sdiff _ _ _ _ _ _ hxy,
          addCoupleCover_apply_of_mem_sdiff _ _ _ _ _ _ hxy, rX01']
    · by_cases hx : z ∈ X
      · exact addCoupleCover_inter_eq_left hcov α β hquad ⟨hx, hy⟩ (congrFun heq z)
      · have hyx : z ∈ Y \ X := ⟨hy, hx⟩
        have hpt := congrFun heq z
        rw [addCoupleCover_apply_of_mem_sdiff_right _ _ _ _ _ _ hyx,
          addCoupleCover_apply_of_mem_sdiff_right _ _ _ _ _ _ hyx] at hpt
        rw [addCoupleCover_apply_of_mem_sdiff_right _ _ _ _ _ _ hyx,
          addCoupleCover_apply_of_mem_sdiff_right _ _ _ _ _ _ hyx, ← rY0, ← rY1, hpt]
  · intro heq
    apply funext
    intro z
    have hz : z ∈ X ∪ Y := by
      rw [hcov]
      exact Set.mem_univ z
    rcases hz with hx | hy
    · by_cases hy : z ∈ Y
      · exact addCoupleCover_inter_eq_right hcov α β hquad ⟨hx, hy⟩ (congrFun heq z)
      · have hxy : z ∈ X \ Y := ⟨hx, hy⟩
        have hpt := congrFun heq z
        rw [addCoupleCover_apply_of_mem_sdiff _ _ _ _ _ _ hxy,
          addCoupleCover_apply_of_mem_sdiff _ _ _ _ _ _ hxy] at hpt
        rw [addCoupleCover_apply_of_mem_sdiff _ _ _ _ _ _ hxy,
          addCoupleCover_apply_of_mem_sdiff _ _ _ _ _ _ hxy, ← rX01, ← rX01', hpt]
    · by_cases hx : z ∈ X
      · exact addCoupleCover_inter_eq_right hcov α β hquad ⟨hx, hy⟩ (congrFun heq z)
      · have hyx : z ∈ Y \ X := ⟨hy, hx⟩
        rw [addCoupleCover_apply_of_mem_sdiff_right _ _ _ _ _ _ hyx,
          addCoupleCover_apply_of_mem_sdiff_right _ _ _ _ _ _ hyx, rY1]

/-- Every additively reducible `$G$-system` over a cancellative additive magma satisfies the
pairwise dependence transfer condition `ReducibilityDepCond`. -/
theorem GSystem.IsAddReducible.reducibilityDepCond [Add G] [IsCancelAdd G]
    {sys : GSystem G Z} {X Y : Set Z} {hcov : X ∪ Y = Set.univ}
    (h : sys.IsAddReducible X Y hcov) :
    ReducibilityDepCond sys X Y := by
  rw [GSystem.isAddReducible_iff] at h
  rcases h with ⟨α, β, rfl⟩
  intro g₀ g₁ g₀' g₁' hquad
  constructor
  · intro hdep
    rw [eqOn_pair_modelsDepOn_iff hquad.2.2.1] at hdep
    rw [eqOn_pair_modelsDepOn_iff hquad.2.2.2]
    intro z hxy
    exact addCoupleCover_inter_eq_left hcov α β hquad hxy (hdep hxy)
  · intro hdep
    rw [eqOn_pair_modelsDepOn_iff hquad.1] at hdep
    rw [eqOn_pair_modelsDepOn_iff hquad.2.1]
    intro z hxy
    exact addCoupleCover_inter_eq_right hcov α β hquad hxy (hdep hxy)

/-- Every additively reducible `$G$-system` satisfies the rectangle law `ReducibilityRectCond`
when `G` is a commutative additive semigroup. -/
theorem GSystem.IsAddReducible.reducibilityRectCond [AddCommSemigroup G]
    {sys : GSystem G Z} {X Y : Set Z} {hcov : X ∪ Y = Set.univ}
    (h : sys.IsAddReducible X Y hcov) :
    ReducibilityRectCond sys X Y := by
  rw [GSystem.isAddReducible_iff] at h
  rcases h with ⟨α, β, rfl⟩
  intro g₀ g₁ g₀' g₁' hquad
  rcases reducibilityQuad_restrictSet hquad with ⟨rY0, rY1, rX01, rX01'⟩
  funext ⟨z, hz⟩
  simp only [Pi.add_apply, restrictSet_apply, addCoupleCover_apply_of_mem_inter _ _ _ _ _ _ hz]
  rw [rY0, rX01, rY1, rX01']
  ac_rfl

private theorem rect_step_inter [AddCommGroup G] (sys : GSystem G Z) (X Y : Set Z)
    (hrect : ReducibilityRectCond sys X Y) (g : Z → G) {z : Z} (hxy : z ∈ X ∩ Y) :
    sys.step g z =
      sys.step (extendZeroUniv (restrictSet X g)) z +
        (sys.step (extendZeroUniv (restrictSet Y g)) z -
          sys.step (extendZeroUniv (restrictSet (X ∩ Y) g)) z) := by
  let p₀ : Z → G := extendZeroUniv (restrictSet (X ∩ Y) g)
  let p₁ : Z → G := extendZeroUniv (restrictSet Y g)
  let p₀' : Z → G := extendZeroUniv (restrictSet X g)
  have hquad : ReducibilityQuadCond X Y p₀ p₁ p₀' g := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro w hw
      by_cases hwx : w ∈ X
      · have hwxy : w ∈ X ∩ Y := ⟨hwx, hw⟩
        simp [p₀, p₀', hwxy, hwx]
      · simp [p₀, p₀', hwx]
    · intro w hw
      simp [p₁, hw]
    · intro w hw
      by_cases hwy : w ∈ Y
      · have hwxy : w ∈ X ∩ Y := ⟨hw, hwy⟩
        simp [p₀, p₁, hwxy, hwy]
      · simp [p₀, p₁, hwy]
    · intro w hw
      simp [p₀', hw]
  have hrect_pt := congrFun (hrect p₀ p₁ p₀' g hquad) ⟨z, hxy⟩
  simp only [Pi.add_apply, restrictSet_apply] at hrect_pt
  dsimp only [p₀, p₁, p₀'] at hrect_pt ⊢
  rw [← add_sub_assoc, eq_sub_iff_add_eq', hrect_pt, add_comm]

/-- Repaired sharp characterization of additive reducibility over any abelian group `G`:
`sys` is additively reducible to a cover `{X, Y}` iff `X` determines `X \ Y`, `Y` determines
`Y \ X`, and the rectangle law `ReducibilityRectCond` holds on `X ∩ Y`. -/
theorem isAddReducible_iff_modelsDep_and_rect [AddCommGroup G]
    (sys : GSystem G Z) (X Y : Set Z) (hcov : X ∪ Y = Set.univ) :
    sys.IsAddReducible X Y hcov ↔
      sys.ModelsDep X (X \ Y) ∧ sys.ModelsDep Y (Y \ X) ∧ ReducibilityRectCond sys X Y := by
  constructor
  · intro h
    exact ⟨h.modelsDep_sdiff_left, h.modelsDep_sdiff_right, h.reducibilityRectCond⟩
  · rintro ⟨hdepX, hdepY, hrect⟩
    rw [GSystem.isAddReducible_iff]
    let α : GSystem G X := ⟨fun gX x ↦ sys.step (extendZeroUniv gX) x.1⟩
    let β : GSystem G Y := ⟨fun gY y ↦ by
      classical
      exact if y.1 ∈ X then
        sys.step (extendZeroUniv gY) y.1 -
          sys.step (extendZeroUniv (restrictInterRight X Y gY)) y.1
      else
        sys.step (extendZeroUniv gY) y.1⟩
    refine ⟨α, β, ?_⟩
    apply GSystem.ext_apply
    intro g z
    have hz : z ∈ X ∪ Y := by
      rw [hcov]
      exact Set.mem_univ z
    rcases hz with hx | hy
    · by_cases hy : z ∈ Y
      · have hxy : z ∈ X ∩ Y := ⟨hx, hy⟩
        rw [addCoupleCover_apply_of_mem_inter _ _ _ _ _ _ hxy]
        classical
        have hβ : β.step (restrictSet Y g) ⟨z, hy⟩ =
            sys.step (extendZeroUniv (restrictSet Y g)) z -
              sys.step (extendZeroUniv (restrictSet (X ∩ Y) g)) z := by
          change (if z ∈ X then
            sys.step (extendZeroUniv (restrictSet Y g)) z -
              sys.step (extendZeroUniv (restrictInterRight X Y (restrictSet Y g))) z
            else sys.step (extendZeroUniv (restrictSet Y g)) z) = _
          split_ifs
          rw [restrictInterRight_restrictSet]
        rw [hβ]
        exact rect_step_inter sys X Y hrect g hxy
      · have hxy : z ∈ X \ Y := ⟨hx, hy⟩
        rw [addCoupleCover_apply_of_mem_sdiff _ _ _ _ _ _ hxy]
        change sys.step g z = sys.step (extendZeroUniv (restrictSet X g)) z
        have heqX : X.EqOn g (extendZeroUniv (restrictSet X g)) := by
          intro w hw
          simp [hw]
        rw [GSystem.modelsDep_iff] at hdepX
        exact hdepX heqX hxy
    · by_cases hx : z ∈ X
      · have hxy : z ∈ X ∩ Y := ⟨hx, hy⟩
        rw [addCoupleCover_apply_of_mem_inter _ _ _ _ _ _ hxy]
        classical
        have hβ : β.step (restrictSet Y g) ⟨z, hy⟩ =
            sys.step (extendZeroUniv (restrictSet Y g)) z -
              sys.step (extendZeroUniv (restrictSet (X ∩ Y) g)) z := by
          change (if z ∈ X then
            sys.step (extendZeroUniv (restrictSet Y g)) z -
              sys.step (extendZeroUniv (restrictInterRight X Y (restrictSet Y g))) z
            else sys.step (extendZeroUniv (restrictSet Y g)) z) = _
          split_ifs
          rw [restrictInterRight_restrictSet]
        rw [hβ]
        exact rect_step_inter sys X Y hrect g hxy
      · have hyx : z ∈ Y \ X := ⟨hy, hx⟩
        rw [addCoupleCover_apply_of_mem_sdiff_right _ _ _ _ _ _ hyx]
        classical
        change sys.step g z = if z ∈ X then
          sys.step (extendZeroUniv (restrictSet Y g)) z -
            sys.step (extendZeroUniv (restrictInterRight X Y (restrictSet Y g))) z
          else sys.step (extendZeroUniv (restrictSet Y g)) z
        split_ifs
        have heqY : Y.EqOn g (extendZeroUniv (restrictSet Y g)) := by
          intro w hw
          simp [hw]
        rw [GSystem.modelsDep_iff] at hdepY
        exact hdepY heqY hyx

/-- When `X` and `Y` are disjoint, `sys` is additively reducible to `{X, Y}` iff `X`
determines `X` and `Y` determines `Y`. -/
theorem isAddReducible_iff_of_disjoint [AddCommGroup G]
    (sys : GSystem G Z) {X Y : Set Z} (hcov : X ∪ Y = Set.univ) (hdisj : Disjoint X Y) :
    sys.IsAddReducible X Y hcov ↔ sys.ModelsDep X X ∧ sys.ModelsDep Y Y := by
  rw [isAddReducible_iff_modelsDep_and_rect, hdisj.sdiff_eq_left, hdisj.sdiff_eq_right]
  have hrect : ReducibilityRectCond sys X Y := by
    intro g₀ g₁ g₀' g₁' _
    funext ⟨_, hfalse⟩
    rw [hdisj.inter_eq] at hfalse
    exact False.elim hfalse
  simp [hrect]

end ReducibilityCharacterization

/-! ### 4. Section 2.4 Characterization Counterexamples -/

section CharacterizationCounterexamples

private theorem quad_fin4_eq_of_eq_3 {g₀ g₁ : Fin 4 → ZMod 2}
    (hX : thmIrreducibleX.EqOn g₀ g₁) (h3 : g₀ 3 = g₁ 3) : g₀ = g₁ := by
  funext z
  fin_cases z
  · exact hX (by simp)
  · exact hX (by simp)
  · exact hX (by simp)
  · exact h3

private theorem quad_fin4_eq_of_eq_0 {g₀ g₀' : Fin 4 → ZMod 2}
    (hY : thmIrreducibleY.EqOn g₀ g₀') (h0 : g₀ 0 = g₀' 0) : g₀ = g₀' := by
  funext z
  fin_cases z
  · exact h0
  · exact hY (by simp)
  · exact hY (by simp)
  · exact hY (by simp)

/-- The squared system `thmIrreducibleSys.iterate 2` satisfies `ReducibilityEqCond`. -/
theorem thmIrreducibleSys_iterate_two_reducibilityEqCond :
    ReducibilityEqCond (thmIrreducibleSys.iterate 2) thmIrreducibleX thmIrreducibleY := by
  intro g₀ g₁ g₀' g₁' hquad
  rcases hquad with ⟨hY0, hY1, hX01, hX01'⟩
  constructor
  · intro heq
    have h3 : g₀ 3 = g₁ 3 := by
      have h := congrFun heq 3
      rw [thmIrreducibleSys_iterate_two_apply, thmIrreducibleSys_iterate_two_apply] at h
      exact h
    have hg01 : g₀ = g₁ := quad_fin4_eq_of_eq_3 hX01 h3
    have hY' : thmIrreducibleY.EqOn g₀' g₁' := by
      intro y hy
      rw [← hY0 hy, ← hY1 hy, hg01]
    have hg01' : g₀' = g₁' := by
      funext z
      by_cases hz : z ∈ thmIrreducibleX
      · exact hX01' hz
      · have hzy : z ∈ thmIrreducibleY := by
          have hmem : z ∈ thmIrreducibleX ∪ thmIrreducibleY := by
            rw [thmIrreducibleCover]
            exact Set.mem_univ z
          exact hmem.resolve_left hz
        exact hY' hzy
    rw [hg01']
  · intro heq
    have h0 : g₀ 0 = g₀' 0 := by
      have h := congrFun heq 0
      rw [thmIrreducibleSys_iterate_two_apply, thmIrreducibleSys_iterate_two_apply] at h
      exact h
    have hg00' : g₀ = g₀' := quad_fin4_eq_of_eq_0 hY0 h0
    have hX' : thmIrreducibleX.EqOn g₁ g₁' := by
      intro x hx
      rw [← hX01 hx, ← hX01' hx, hg00']
    have hg11' : g₁ = g₁' := by
      funext z
      by_cases hz : z ∈ thmIrreducibleY
      · exact hY1 hz
      · have hzx : z ∈ thmIrreducibleX := by
          have hmem : z ∈ thmIrreducibleX ∪ thmIrreducibleY := by
            rw [thmIrreducibleCover]
            exact Set.mem_univ z
          exact hmem.resolve_right hz
        exact hX' hzx
    rw [hg11']

/-- The squared system `thmIrreducibleSys.iterate 2` violates `ReducibilityDepCond`. -/
theorem not_thmIrreducibleSys_iterate_two_reducibilityDepCond :
    ¬ ReducibilityDepCond (thmIrreducibleSys.iterate 2) thmIrreducibleX thmIrreducibleY := by
  intro hdep
  let g₀ : Fin 4 → ZMod 2 := fun z ↦ if z = 3 then 1 else 0
  let g₀' : Fin 4 → ZMod 2 := fun z ↦ if z = 0 ∨ z = 3 then 1 else 0
  let g₁ : Fin 4 → ZMod 2 := fun _ ↦ 0
  let g₁' : Fin 4 → ZMod 2 := fun z ↦ if z = 0 then 1 else 0
  have hquad : ReducibilityQuadCond thmIrreducibleX thmIrreducibleY g₀ g₁ g₀' g₁' := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro y hy
      fin_cases y <;> simp_all [g₀, g₀']
    · intro y hy
      fin_cases y <;> simp_all [g₁, g₁']
    · intro x hx
      fin_cases x <;> simp_all [g₀, g₁]
    · intro x hx
      fin_cases x <;> simp_all [g₀', g₁']
  have hYdep : (thmIrreducibleSys.iterate 2).ModelsDepOn {g₀, g₀'}
      thmIrreducibleY (thmIrreducibleX ∩ thmIrreducibleY) := by
    rw [eqOn_pair_modelsDepOn_iff hquad.1]
    intro z hz
    rw [thmIrreducibleSys_iterate_two_apply, thmIrreducibleSys_iterate_two_apply]
    fin_cases z <;> simp_all [g₀, g₀']
  have hYdep' := (hdep g₀ g₁ g₀' g₁' hquad).2 hYdep
  rw [eqOn_pair_modelsDepOn_iff hquad.2.1] at hYdep'
  have h1 := hYdep' (⟨by simp, by simp⟩ : (1 : Fin 4) ∈ thmIrreducibleX ∩ thmIrreducibleY)
  rw [thmIrreducibleSys_iterate_two_apply, thmIrreducibleSys_iterate_two_apply] at h1
  have hbad : (0 : ZMod 2) = 1 := by simpa [g₁, g₁'] using h1
  exact absurd hbad (by decide)

/-- Counterexample on `Fin 4` over `ZMod 2` with nonempty overlap, left-only, and right-only
parts showing `ReducibilityEqCond` implies neither `ReducibilityDepCond` nor `IsAddReducible`. -/
theorem reducibility_cond2_not_implies_cond3 :
    ∃ (G : Type) (_ : AddCommGroup G) (Z : Type) (sys : GSystem G Z) (X Y : Set Z)
      (hcov : X ∪ Y = Set.univ),
      (X ∩ Y).Nonempty ∧ (X \ Y).Nonempty ∧ (Y \ X).Nonempty ∧
      ReducibilityEqCond sys X Y ∧ ¬ ReducibilityDepCond sys X Y ∧ ¬ sys.IsAddReducible X Y hcov :=
  ⟨ZMod 2, inferInstance, Fin 4, thmIrreducibleSys.iterate 2, thmIrreducibleX, thmIrreducibleY,
    thmIrreducibleCover, ⟨1, ⟨by simp, by simp⟩⟩, ⟨0, ⟨by simp, by simp⟩⟩,
    ⟨3, ⟨by simp, by simp⟩⟩,
    thmIrreducibleSys_iterate_two_reducibilityEqCond,
    not_thmIrreducibleSys_iterate_two_reducibilityDepCond,
    not_thmIrreducibleSys_iterate_two_isAddReducible⟩

/-- Counterexample on `Fin 3` over `ZMod 2` with nonempty overlap, left-only, and right-only parts
showing `ReducibilityDepCond` implies neither `ReducibilityEqCond` nor `IsAddReducible`. -/
theorem reducibility_cond3_not_implies_cond2 :
    ∃ (G : Type) (_ : AddCommGroup G) (Z : Type) (sys : GSystem G Z) (X Y : Set Z)
      (hcov : X ∪ Y = Set.univ),
      (X ∩ Y).Nonempty ∧ (X \ Y).Nonempty ∧ (Y \ X).Nonempty ∧
      ReducibilityDepCond sys X Y ∧ ¬ ReducibilityEqCond sys X Y ∧
        ¬ sys.IsAddReducible X Y hcov := by
  let X : Set (Fin 3) := {z | z.val ≤ 1}
  let Y : Set (Fin 3) := {z | 1 ≤ z.val}
  have hcov : X ∪ Y = Set.univ := by
    ext z
    simp only [Set.mem_union, Set.mem_ofPred_eq, Set.mem_univ, iff_true, X, Y]
    omega
  let sys : GSystem (ZMod 2) (Fin 3) := ⟨fun g z ↦
    match z with
    | 0 => if g 0 = 0 then 0 else g 2
    | 1 => 0
    | 2 => 0⟩
  refine ⟨ZMod 2, inferInstance, Fin 3, sys, X, Y, hcov,
    ⟨1, by decide⟩, ⟨0, by decide⟩, ⟨2, by decide⟩, ?_, ?_, ?_⟩
  · intro g₀ g₁ g₀' g₁' hquad
    have hzero : ∀ a b : Fin 3 → ZMod 2,
        (X ∩ Y).EqOn (sys.step a) (sys.step b) := by
      intro a b z hz
      have hz1 : z = 1 := by
        fin_cases z <;> simp_all [X, Y]
      subst hz1
      rfl
    constructor
    · intro _
      exact (eqOn_pair_modelsDepOn_iff hquad.2.2.2).mpr (hzero g₀' g₁')
    · intro _
      exact (eqOn_pair_modelsDepOn_iff hquad.2.1).mpr (hzero g₁ g₁')
  · intro heq
    let g₀ : Fin 3 → ZMod 2 := fun _ ↦ 0
    let g₁ : Fin 3 → ZMod 2 := fun z ↦ if z = 2 then 1 else 0
    let g₀' : Fin 3 → ZMod 2 := fun z ↦ if z = 0 then 1 else 0
    let g₁' : Fin 3 → ZMod 2 := fun z ↦ if z = 0 ∨ z = 2 then 1 else 0
    have hquad : ReducibilityQuadCond X Y g₀ g₁ g₀' g₁' := by
      refine ⟨?_, ?_, ?_, ?_⟩
      · intro y hy
        fin_cases y <;> simp_all [Y, g₀, g₀']
      · intro y hy
        fin_cases y <;> simp_all [Y, g₁, g₁']
      · intro x hx
        fin_cases x <;> simp_all [X, g₀, g₁]
      · intro x hx
        fin_cases x <;> simp_all [X, g₀', g₁']
    have hstep01 : sys.step g₀ = sys.step g₁ := by
      funext z
      fin_cases z <;> simp [sys, g₀, g₁]
    have hstep01' := (heq g₀ g₁ g₀' g₁' hquad).1 hstep01
    have h0 := congrFun hstep01' 0
    have hbad : ¬ (1 : ZMod 2) = 0 → (0 : ZMod 2) = 1 := by
      simpa [sys, g₀', g₁'] using h0
    exact absurd (hbad (by decide)) (by decide)
  · intro hred
    have hdepX := hred.modelsDep_sdiff_left
    let g₀' : Fin 3 → ZMod 2 := fun z ↦ if z = 0 then 1 else 0
    let g₁' : Fin 3 → ZMod 2 := fun z ↦ if z = 0 ∨ z = 2 then 1 else 0
    have hX : X.EqOn g₀' g₁' := by
      intro x hx
      fin_cases x <;> simp_all [X, g₀', g₁']
    rw [GSystem.modelsDep_iff] at hdepX
    have h0 := hdepX hX (by decide : (0 : Fin 3) ∈ X \ Y)
    have hbad : ¬ (1 : ZMod 2) = 0 → (0 : ZMod 2) = 1 := by
      simpa [sys, g₀', g₁'] using h0
    exact absurd (hbad (by decide)) (by decide)

/-- Counterexample on `Fin 3` over `ℤ` with nonempty overlap, left-only, and right-only parts
showing `ReducibilityEqCond` and `ReducibilityDepCond` together still do *not* imply
`IsAddReducible`. -/
theorem reducibility_cond2_and_cond3_not_implies_reducible :
    ∃ (G : Type) (_ : AddCommGroup G) (Z : Type) (sys : GSystem G Z) (X Y : Set Z)
      (hcov : X ∪ Y = Set.univ),
      (X ∩ Y).Nonempty ∧ (X \ Y).Nonempty ∧ (Y \ X).Nonempty ∧
      ReducibilityEqCond sys X Y ∧ ReducibilityDepCond sys X Y ∧
        ¬ sys.IsAddReducible X Y hcov := by
  let X : Set (Fin 3) := {z | z.val ≤ 1}
  let Y : Set (Fin 3) := {z | 1 ≤ z.val}
  have hcov : X ∪ Y = Set.univ := by
    ext z
    simp only [Set.mem_union, Set.mem_ofPred_eq, Set.mem_univ, iff_true, X, Y]
    omega
  let phi : ℤ → ℤ → ℤ := fun a b ↦ 2 * a + 2 * b + (if a = 1 ∧ b = 1 then 1 else 0)
  have hphi_inj_r : ∀ a b₁ b₂ : ℤ, phi a b₁ = phi a b₂ → b₁ = b₂ := by
    intro a b₁ b₂ h
    dsimp only [phi] at h
    split_ifs at h <;> omega
  have hphi_inj_l : ∀ a₁ a₂ b : ℤ, phi a₁ b = phi a₂ b → a₁ = a₂ := by
    intro a₁ a₂ b h
    dsimp only [phi] at h
    split_ifs at h <;> omega
  let sys : GSystem ℤ (Fin 3) := ⟨fun g z ↦
    match z with
    | 0 => g 0
    | 1 => phi (g 0) (g 2)
    | 2 => g 2⟩
  refine ⟨ℤ, inferInstance, Fin 3, sys, X, Y, hcov,
    ⟨1, by decide⟩, ⟨0, by decide⟩, ⟨2, by decide⟩, ?_, ?_, ?_⟩
  · intro g₀ g₁ g₀' g₁' hquad
    rcases hquad with ⟨hY0, hY1, hX01, hX01'⟩
    constructor
    · intro heq
      have h2 : g₀ 2 = g₁ 2 := congrFun heq 2
      have hg01 : g₀ = g₁ := by
        funext z
        fin_cases z
        · exact hX01 (by decide)
        · exact hX01 (by decide)
        · exact h2
      have hY' : Y.EqOn g₀' g₁' := fun y hy ↦ (hY0 hy).symm.trans (hg01 ▸ hY1 hy)
      have hg01' : g₀' = g₁' := by
        funext z
        fin_cases z
        · exact hX01' (by decide)
        · exact hX01' (by decide)
        · exact hY' (by decide)
      rw [hg01']
    · intro heq
      have h0 : g₀ 0 = g₀' 0 := congrFun heq 0
      have hg00' : g₀ = g₀' := by
        funext z
        fin_cases z
        · exact h0
        · exact hY0 (by decide)
        · exact hY0 (by decide)
      have hX' : X.EqOn g₁ g₁' := fun x hx ↦ (hX01 hx).symm.trans (hg00' ▸ hX01' hx)
      have hg11' : g₁ = g₁' := by
        funext z
        fin_cases z
        · exact hX' (by decide)
        · exact hX' (by decide)
        · exact hY1 (by decide)
      rw [hg11']
  · intro g₀ g₁ g₀' g₁' hquad
    rcases hquad with ⟨hY0, hY1, hX01, hX01'⟩
    constructor
    · intro hdep
      rw [eqOn_pair_modelsDepOn_iff hX01] at hdep
      rw [eqOn_pair_modelsDepOn_iff hX01']
      have h1 := hdep (by decide : (1 : Fin 3) ∈ X ∩ Y)
      change phi (g₀ 0) (g₀ 2) = phi (g₁ 0) (g₁ 2) at h1
      rw [hX01 (by decide : (0 : Fin 3) ∈ X)] at h1
      have h2 : g₀ 2 = g₁ 2 := hphi_inj_r (g₁ 0) (g₀ 2) (g₁ 2) h1
      have h2' : g₀' 2 = g₁' 2 := (hY0 (by decide)).symm.trans (h2.trans (hY1 (by decide)))
      intro z hz
      have hz1 : z = 1 := by
        fin_cases z <;> simp_all [X, Y]
      subst hz1
      change phi (g₀' 0) (g₀' 2) = phi (g₁' 0) (g₁' 2)
      rw [hX01' (by decide : (0 : Fin 3) ∈ X), h2']
    · intro hdep
      rw [eqOn_pair_modelsDepOn_iff hY0] at hdep
      rw [eqOn_pair_modelsDepOn_iff hY1]
      have h1 := hdep (by decide : (1 : Fin 3) ∈ X ∩ Y)
      change phi (g₀ 0) (g₀ 2) = phi (g₀' 0) (g₀' 2) at h1
      rw [hY0 (by decide : (2 : Fin 3) ∈ Y)] at h1
      have h0 : g₀ 0 = g₀' 0 := hphi_inj_l (g₀ 0) (g₀' 0) (g₀' 2) h1
      have h0' : g₁ 0 = g₁' 0 := (hX01 (by decide)).symm.trans (h0.trans (hX01' (by decide)))
      intro z hz
      have hz1 : z = 1 := by
        fin_cases z <;> simp_all [X, Y]
      subst hz1
      change phi (g₁ 0) (g₁ 2) = phi (g₁' 0) (g₁' 2)
      rw [h0', hY1 (by decide : (2 : Fin 3) ∈ Y)]
  · intro hred
    have hrect := hred.reducibilityRectCond
    let g₀ : Fin 3 → ℤ := fun _ ↦ 0
    let g₁ : Fin 3 → ℤ := fun z ↦ if z = 2 then 1 else 0
    let g₀' : Fin 3 → ℤ := fun z ↦ if z = 0 then 1 else 0
    let g₁' : Fin 3 → ℤ := fun z ↦ if z = 0 ∨ z = 2 then 1 else 0
    have hquad : ReducibilityQuadCond X Y g₀ g₁ g₀' g₁' := by
      refine ⟨?_, ?_, ?_, ?_⟩
      · intro y hy
        fin_cases y <;> simp_all [Y, g₀, g₀']
      · intro y hy
        fin_cases y <;> simp_all [Y, g₁, g₁']
      · intro x hx
        fin_cases x <;> simp_all [X, g₀, g₁]
      · intro x hx
        fin_cases x <;> simp_all [X, g₀', g₁']
    have h1 := congrFun (hrect g₀ g₁ g₀' g₁' hquad) ⟨1, by decide⟩
    change (5 : ℤ) = 4 at h1
    omega

end CharacterizationCounterexamples

end Papers.arxiv_2501_04125
