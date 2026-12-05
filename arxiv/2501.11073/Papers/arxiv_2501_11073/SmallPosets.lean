module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Albin Jaldevik, Jan Snellman, "Poset
   probability in two-row partition posets", arXiv:2501.11073 (v5),
   https://arxiv.org/abs/2501.11073. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Young.SkewDecomposition
public import Mathlib.Basic.Real.Basic
public import Mathlib.Combinatorics.Young.YoungDiagram
public import Mathlib.Order.Defs.PartialOrder
public import Papers.arxiv_2501_11073.Defs
public import TauCeti.Combinatorics.Young.StandardTableau.Basic
public import TauCeti.Combinatorics.Young.StandardTableau.Skew

import PaperLib.Combinatorics.Young.SkewAitken
import PaperLib.Order.Extension.LinearExtension
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Tactic.NormNum
import Papers.arxiv_2501_11073.BlockingIdeals

/-!
# Poset Probability Bounds, Relation Augmentation, and Small Young Diagram Examples

Formalization of Sections 1.2–1.4 of Albin Jaldevik and Jan Snellman, "Poset probability in
two-row partition posets" (`arXiv:2501.11073v5`):

* **Section 1.2** (`blocking_ideals.tex:180-254`, `fig-addrel`): boundary and complementarity
  identities (`posetProb_of_lt`, `posetProb_of_le_symm`, `posetProb_add_symm`), strict
  poset-probability positivity and incomparability characterization
  (`linExtBeforeCount_pos_of_incomparable`, `posetProb_pos_and_lt_one_iff_incomparable`), and
  relation augmentation `AddRel` on `λ = (4, 2, 1)` (`example_addRel_fourTwoOne`).
* **Section 1.3** (`blocking_ideals.tex:278-350`, `eq:conjugate`): conjugate partition identity
  `(4, 2, 1)' = (3, 2, 1, 1)` (`example_conjugate_fourTwoOne`).
* **Section 1.4** (`blocking_ideals.tex:351-463`, `example-SYT`): standard Young tableaux on
  `(3, 1)` (`example_syt_threeOne`) and skew standard Young tableaux on `(3, 2) / (2)`
  (`example_skew_threeTwo_two`).

All declarations live inside `namespace Papers.arxiv_2501_11073` under standard Lean axioms.
-/

namespace Papers.arxiv_2501_11073

open scoped Nat

public section

/-! ### Section 1.2: Poset Probability Bounds and Incomparability -/

/-- Section 1.2 (`blocking_ideals.tex:185`): if `α < β` in a finite partial order `P`, then
`Pr(P; α < β) = 1`. -/
theorem posetProb_of_lt {P : Type*} [PartialOrder P] [Fintype P] {α β : P} (h : α < β) :
    posetProb P α β = 1 := by
  have heq : LinExtBefore P α β ≃ LinExt P :=
    Equiv.subtypeUnivEquiv fun e ↦ e.2.symm_lt_of_lt h
  rw [posetProb_def, linExtBeforeCount_def, Nat.card_congr heq, ← linExtCount_eq_natCard,
    div_self (Nat.cast_ne_zero.mpr (linExtCount_ne_zero P))]

/-- Section 1.2 (`blocking_ideals.tex:185`): if `β ≤ α` in a finite partial order `P`, then
`Pr(P; α < β) = 0`. -/
theorem posetProb_of_le_symm {P : Type*} [PartialOrder P] [Fintype P] {α β : P} (h : β ≤ α) :
    posetProb P α β = 0 := by
  have hemp : IsEmpty (LinExtBefore P α β) :=
    ⟨fun e ↦ not_lt_of_ge (e.1.2.symm_le_of_le h) e.2⟩
  rw [posetProb_def, linExtBeforeCount_def, Nat.card_of_isEmpty, Nat.cast_zero, zero_div]

/-- Section 1.2 (`blocking_ideals.tex:186-189`): for incomparable elements `α, β`,
`Pr(P; α < β) + Pr(P; β < α) = 1`. -/
theorem posetProb_add_symm {P : Type*} [PartialOrder P] [Fintype P] {α β : P}
    (h : Incomparable α β) :
    posetProb P α β + posetProb P β α = 1 := by
  rw [posetProb_def, posetProb_def, ← add_div, ← Nat.cast_add,
    ← linExtCount_eq_add_incomparable h, div_self (Nat.cast_ne_zero.mpr (linExtCount_ne_zero P))]

/-- Section 1.2 (`blocking_ideals.tex:186-189`): if `α` and `β` are incomparable in a finite
partial order `P`, then `0 < e(P; α < β)`. -/
theorem linExtBeforeCount_pos_of_incomparable {P : Type*} [PartialOrder P] [Fintype P]
    {α β : P} (h : Incomparable α β) :
    0 < linExtBeforeCount P α β := by
  rw [linExtBeforeCount_eq_linExtCount_addRel h.not_ge]
  exact @linExtCount_pos (AddRel P α β) (addRelPartialOrder h.not_ge) _

/-- Section 1.2 (`blocking_ideals.tex:189`): `0 < Pr(P; α < β) < 1` if and only if
`α` and `β` are incomparable. -/
theorem posetProb_pos_and_lt_one_iff_incomparable {P : Type*} [PartialOrder P] [Fintype P]
    (α β : P) :
    (0 < posetProb P α β ∧ posetProb P α β < 1) ↔ Incomparable α β := by
  constructor
  · rintro ⟨hpos, hlt⟩
    rw [incomparable_iff]
    refine ⟨fun hαβ ↦ ?_, fun hβα ↦ ?_⟩
    · rcases lt_or_eq_of_le hαβ with hlt' | rfl
      · exact hlt.ne (posetProb_of_lt hlt')
      · exact hpos.ne' (posetProb_of_le_symm le_rfl)
    · exact hpos.ne' (posetProb_of_le_symm hβα)
  · intro h
    have hpos : 0 < posetProb P α β := by
      rw [posetProb_def]
      exact div_pos (Nat.cast_pos.mpr (linExtBeforeCount_pos_of_incomparable h))
        (Nat.cast_pos.mpr (linExtCount_pos P))
    have hpos' : 0 < posetProb P β α := by
      rw [posetProb_def]
      exact div_pos (Nat.cast_pos.mpr (linExtBeforeCount_pos_of_incomparable h.symm))
        (Nat.cast_pos.mpr (linExtCount_pos P))
    have hsum : posetProb P α β + posetProb P β α = 1 := posetProb_add_symm h
    exact ⟨hpos, by rw [← hsum]; exact lt_add_of_pos_right _ hpos'⟩

/-! ### Sections 1.2–1.4: Conjugate Partition, `AddRel`, and SYT / Skew SYT Examples -/

/-- Section 1.3 (`eq:conjugate`, `blocking_ideals.tex:307`): the conjugate partition of
`(4, 2, 1)` is `(3, 2, 1, 1)`. -/
theorem example_conjugate_fourTwoOne :
    (YoungDiagram.ofRowLens [4, 2, 1] (by decide)).transpose =
      YoungDiagram.ofRowLens [3, 2, 1, 1] (by decide) := by
  ext ⟨i, j⟩
  rw [YoungDiagram.mem_cells, YoungDiagram.mem_cells, YoungDiagram.mem_transpose,
    YoungDiagram.mem_ofRowLens, YoungDiagram.mem_ofRowLens]
  rcases i with _ | _ | _ | _ | i <;> rcases j with _ | _ | _ | j <;> simp

/-- Section 1.2 (`fig-addrel`, `blocking_ideals.tex:204-254`): for `λ = (4, 2, 1)`, the cells
`(1, 0)` and `(0, 1)` (paper `(2, 1)` and `(1, 2)`) are incomparable in `P_λ`, linear extensions
placing `(1, 0)` before `(0, 1)` correspond to linear extensions of `AddRel (CellPoset λ) α β`,
and `0 < Pr(P_λ; (1, 0) < (0, 1)) < 1`. -/
theorem example_addRel_fourTwoOne :
    let lam := YoungDiagram.ofRowLens [4, 2, 1] (by decide)
    let α : CellPoset lam := ⟨(1, 0), by decide⟩
    let β : CellPoset lam := ⟨(0, 1), by decide⟩
    Incomparable α β ∧
      linExtBeforeCount (CellPoset lam) α β =
        @linExtCount (AddRel (CellPoset lam) α β)
          (addRelPartialOrder (Incomparable.not_ge (by rw [incomparable_iff]; decide))).toPreorder
          _ ∧
      0 < posetProb (CellPoset lam) α β ∧
      posetProb (CellPoset lam) α β < 1 := by
  intro lam α β
  have hinc : Incomparable α β := by rw [incomparable_iff]; decide
  exact ⟨hinc, linExtBeforeCount_eq_linExtCount_addRel hinc.not_ge,
    (posetProb_pos_and_lt_one_iff_incomparable α β).mpr hinc⟩

private lemma mem_threeOne_cases {c : ℕ × ℕ}
    (hc : c ∈ (twoRowDiagram 3 1 (by omega)).cells) :
    c = (0, 0) ∨ c = (0, 1) ∨ c = (0, 2) ∨ c = (1, 0) := by
  rw [YoungDiagram.mem_cells, mem_twoRowDiagram] at hc
  rcases c with ⟨i, j⟩
  simp only [Prod.mk.injEq]
  rcases hc with ⟨rfl, hj⟩ | ⟨rfl, hj⟩ <;> omega

private lemma card_threeOne : (twoRowDiagram 3 1 (by omega)).card = 4 := by
  rw [card_twoRowDiagram]

private def mkThreeOneSYT (f : ℕ × ℕ → Fin 4) (g : Fin 4 → ℕ × ℕ)
    (hg : ∀ k : Fin 4, g k ∈ (twoRowDiagram 3 1 (by omega)).cells)
    (hl : ∀ c ∈ (twoRowDiagram 3 1 (by omega)).cells, g (f c) = c)
    (hr : ∀ k : Fin 4, f (g k) = k)
    (h01 : f (0, 0) < f (0, 1))
    (h12 : f (0, 1) < f (0, 2))
    (hcol : f (0, 0) < f (1, 0)) :
    TauCeti.StandardYoungTableau (twoRowDiagram 3 1 (by omega)) where
  toTableau :=
    { toFun := fun c ↦ Fin.cast card_threeOne.symm (f c.1)
      invFun := fun k ↦ ⟨g (Fin.cast card_threeOne k), hg _⟩
      left_inv := fun c ↦ Subtype.ext (by simp [hl c.1 c.2])
      right_inv := fun k ↦ Fin.ext (by simp [hr]) }
  row_strict' := fun {i j₁ j₂} hj hcell ↦ by
    have h1 : (i, j₁) ∈ (twoRowDiagram 3 1 (by omega)).cells :=
      (twoRowDiagram 3 1 (by omega)).up_left_mem le_rfl hj.le hcell
    have h2 : (i, j₂) ∈ (twoRowDiagram 3 1 (by omega)).cells := hcell
    rcases mem_threeOne_cases h1 with ha | ha | ha | ha <;>
      rcases mem_threeOne_cases h2 with hb | hb | hb | hb <;>
      rcases Prod.ext_iff.mp ha with ⟨rfl, rfl⟩ <;>
      rcases Prod.ext_iff.mp hb with ⟨hi2, rfl⟩
    all_goals
      simp only [Equiv.coe_fn_mk, Fin.lt_def, Fin.val_cast]
      omega
  col_strict' := fun {i₁ i₂ j} hi hcell ↦ by
    have h1 : (i₁, j) ∈ (twoRowDiagram 3 1 (by omega)).cells :=
      (twoRowDiagram 3 1 (by omega)).up_left_mem hi.le le_rfl hcell
    have h2 : (i₂, j) ∈ (twoRowDiagram 3 1 (by omega)).cells := hcell
    rcases mem_threeOne_cases h1 with ha | ha | ha | ha <;>
      rcases mem_threeOne_cases h2 with hb | hb | hb | hb <;>
      rcases Prod.ext_iff.mp ha with ⟨rfl, rfl⟩ <;>
      rcases Prod.ext_iff.mp hb with ⟨rfl, hj2⟩
    all_goals
      simp only [Equiv.coe_fn_mk, Fin.lt_def, Fin.val_cast]
      omega

/-- Section 1.4 (`example-SYT`, `blocking_ideals.tex:414-438`): for `λ = (3, 1)` and incomparable
cells `α = (0, 1)` (paper `(1, 2)`) and `β = (1, 0)` (paper `(2, 1)`), explicit standard Young
tableaux `[1, 2, 3; 4]` (with `α < β`) and `[1, 3, 4; 2]` (with `β < α`) exist, and
`e(P_{(3, 1)}) = 3`, `e(P_{(3, 1)}; α < β) = 2`, `e(P_{(3, 1)}; β < α) = 1`,
`Pr(P_{(3, 1)}; α < β) = 2 / 3`. -/
theorem example_syt_threeOne :
    let lam := twoRowDiagram 3 1 (by omega)
    let α : CellPoset lam := ⟨(0, 1), by simp [lam]⟩
    let β : CellPoset lam := ⟨(1, 0), by simp [lam]⟩
    (∃ T₁ T₂ : TauCeti.StandardYoungTableau lam,
      T₁ ≠ T₂ ∧
      (T₁ ⟨(0, 0), by simp [lam]⟩).val = 0 ∧
      (T₁ α).val = 1 ∧
      (T₁ ⟨(0, 2), by simp [lam]⟩).val = 2 ∧
      (T₁ β).val = 3 ∧
      (T₂ ⟨(0, 0), by simp [lam]⟩).val = 0 ∧
      (T₂ β).val = 1 ∧
      (T₂ α).val = 2 ∧
      (T₂ ⟨(0, 2), by simp [lam]⟩).val = 3 ∧
      T₁ α < T₁ β ∧
      T₂ β < T₂ α) ∧
      linExtCount (CellPoset lam) = 3 ∧
      linExtBeforeCount (CellPoset lam) α β = 2 ∧
      linExtBeforeCount (CellPoset lam) β α = 1 ∧
      posetProb (CellPoset lam) α β = 2 / 3 := by
  intro lam α β
  let f₁ : ℕ × ℕ → Fin 4
    | (0, 0) => 0
    | (0, 1) => 1
    | (0, 2) => 2
    | _ => 3
  let g₁ : Fin 4 → ℕ × ℕ
    | 0 => (0, 0)
    | 1 => (0, 1)
    | 2 => (0, 2)
    | 3 => (1, 0)
  let f₂ : ℕ × ℕ → Fin 4
    | (0, 0) => 0
    | (1, 0) => 1
    | (0, 1) => 2
    | _ => 3
  let g₂ : Fin 4 → ℕ × ℕ
    | 0 => (0, 0)
    | 1 => (1, 0)
    | 2 => (0, 1)
    | 3 => (0, 2)
  let T₁ : TauCeti.StandardYoungTableau lam :=
    mkThreeOneSYT f₁ g₁
      (fun k ↦ by
        rcases k with ⟨k, hk⟩
        rcases (by omega : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3) with rfl | rfl | rfl | rfl <;>
          simp [g₁])
      (fun c hc ↦ by
        rcases mem_threeOne_cases hc with rfl | rfl | rfl | rfl <;> rfl)
      (fun k ↦ by
        rcases k with ⟨k, hk⟩
        rcases (by omega : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3) with rfl | rfl | rfl | rfl <;>
          rfl)
      (by decide) (by decide) (by decide)
  let T₂ : TauCeti.StandardYoungTableau lam :=
    mkThreeOneSYT f₂ g₂
      (fun k ↦ by
        rcases k with ⟨k, hk⟩
        rcases (by omega : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3) with rfl | rfl | rfl | rfl <;>
          simp [g₂])
      (fun c hc ↦ by
        rcases mem_threeOne_cases hc with rfl | rfl | rfl | rfl <;> rfl)
      (fun k ↦ by
        rcases k with ⟨k, hk⟩
        rcases (by omega : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3) with rfl | rfl | rfl | rfl <;>
          rfl)
      (by decide) (by decide) (by decide)
  have hne : T₁ ≠ T₂ := fun h ↦ by
    have hval := congrArg (fun T : TauCeti.StandardYoungTableau lam ↦ (T α).val) h
    change (1 : ℕ) = 2 at hval
    omega
  have hwit :
      ∃ T₁ T₂ : TauCeti.StandardYoungTableau lam,
        T₁ ≠ T₂ ∧
        (T₁ ⟨(0, 0), by simp [lam]⟩).val = 0 ∧
        (T₁ α).val = 1 ∧
        (T₁ ⟨(0, 2), by simp [lam]⟩).val = 2 ∧
        (T₁ β).val = 3 ∧
        (T₂ ⟨(0, 0), by simp [lam]⟩).val = 0 ∧
        (T₂ β).val = 1 ∧
        (T₂ α).val = 2 ∧
        (T₂ ⟨(0, 2), by simp [lam]⟩).val = 3 ∧
        T₁ α < T₁ β ∧
        T₂ β < T₂ α :=
    ⟨T₁, T₂, hne, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
      Fin.lt_def.mpr (by decide), Fin.lt_def.mpr (by decide)⟩
  have hinc : Incomparable α β := by
    rw [incomparable_iff]
    constructor <;> simp [α, β, Prod.le_def]
  let T₀ := constantIdealLowerSet (CellPoset lam) α
  have hcomp1 : completeIdealLowerSet (CellPoset lam) α β = T₀ := by
    refine SetLike.ext fun ⟨c, hc⟩ ↦ ?_
    rw [mem_completeIdealLowerSet_iff, mem_constantIdealLowerSet_iff]
    rcases mem_threeOne_cases hc with rfl | rfl | rfl | rfl <;>
      simp [α, β, lt_iff_le_not_ge, Prod.le_def]
  have hset1 : (finite_blockingIdeals α β).toFinset = {T₀} := by
    ext T
    rw [Set.Finite.mem_toFinset, mem_blockingIdeals_iff_completeIdeal hinc, hcomp1,
      Finset.mem_singleton]
    exact ⟨fun ⟨h1, h2⟩ ↦ le_antisymm h2 h1, fun h ↦ by rw [h]; exact ⟨le_rfl, le_rfl⟩⟩
  have ht1 : linExtCount ↥(T₀ : Set (CellPoset lam)) = 1 := by
    have : Subsingleton ↥(T₀ : Set (CellPoset lam)) := ⟨fun ⟨⟨cx, hcx⟩, hx⟩ ⟨⟨cy, hcy⟩, hy⟩ ↦ by
      rw [SetLike.mem_coe, mem_constantIdealLowerSet_iff, lt_iff_le_not_ge] at hx hy
      rcases mem_threeOne_cases hcx with rfl | rfl | rfl | rfl <;>
        rcases mem_threeOne_cases hcy with rfl | rfl | rfl | rfl <;>
        simp only [α, Subtype.mk_le_mk, Prod.le_def] at hx hy <;>
        first | rfl | omega⟩
    rw [linExtCount_def, Order.linearExtensionCount_of_subsingleton]
  have hc1 : linExtCount ↥((insert α (T₀ : Set (CellPoset lam)))ᶜ) = 2 := by
    let S₁ := ↥((insert α (T₀ : Set (CellPoset lam)))ᶜ)
    let e1 : S₁ ≃ Fin 2 :=
      { toFun := fun x ↦ if x.1.1 = (0, 2) then 0 else 1
        invFun
          | 0 => ⟨⟨(0, 2), by simp [lam]⟩, by
              simp [T₀, α, lt_iff_le_not_ge, Prod.le_def]⟩
          | 1 => ⟨⟨(1, 0), by simp [lam]⟩, by
              simp [T₀, α, lt_iff_le_not_ge, Prod.le_def]⟩
        left_inv := fun ⟨⟨c, hc⟩, hx⟩ ↦ by
          rw [Set.mem_compl_iff, Set.mem_insert_iff, SetLike.mem_coe,
            mem_constantIdealLowerSet_iff, lt_iff_le_not_ge] at hx
          rcases mem_threeOne_cases hc with rfl | rfl | rfl | rfl
          · exfalso; apply hx; right; simp [α, Prod.le_def]
          · exfalso; apply hx; left; rfl
          · rfl
          · rfl
        right_inv := fun k ↦ by
          rcases k with ⟨k, hk⟩
          rcases (by omega : k = 0 ∨ k = 1) with rfl | rfl <;> rfl }
    have hcard : Nat.card S₁ = 2 := by
      rw [Nat.card_congr e1, Nat.card_eq_fintype_card, Fintype.card_fin]
    have hdisc : ∀ x y : S₁, x ≤ y → x = y := fun ⟨⟨cx, hcx⟩, hx⟩ ⟨⟨cy, hcy⟩, hy⟩ hxy ↦ by
      rw [Set.mem_compl_iff, Set.mem_insert_iff, SetLike.mem_coe,
        mem_constantIdealLowerSet_iff, lt_iff_le_not_ge] at hx hy
      change (cx : ℕ × ℕ) ≤ cy at hxy
      rcases mem_threeOne_cases hcx with rfl | rfl | rfl | rfl <;>
        rcases mem_threeOne_cases hcy with rfl | rfl | rfl | rfl <;>
        simp only [α, Subtype.ext_iff, Subtype.mk_le_mk, Prod.le_def, Prod.mk.injEq]
          at hx hy hxy ⊢ <;>
        first | omega | (exfalso; exact hx (by decide))
    rw [linExtCount_def, (Order.linearExtensionCount_eq_factorial_iff S₁).mpr hdisc, hcard]
    decide
  have heb1 : linExtBeforeCount (CellPoset lam) α β = 2 := by
    rw [cor_refine hinc, hset1, Finset.sum_singleton, ht1, hc1]
  let S₀ := constantIdealLowerSet (CellPoset lam) β
  have hcomp2 : completeIdealLowerSet (CellPoset lam) β α = S₀ := by
    refine SetLike.ext fun ⟨c, hc⟩ ↦ ?_
    rw [mem_completeIdealLowerSet_iff, mem_constantIdealLowerSet_iff]
    rcases mem_threeOne_cases hc with rfl | rfl | rfl | rfl <;>
      simp [α, β, lt_iff_le_not_ge, Prod.le_def]
  have hset2 : (finite_blockingIdeals β α).toFinset = {S₀} := by
    ext S
    rw [Set.Finite.mem_toFinset, mem_blockingIdeals_iff_completeIdeal hinc.symm, hcomp2,
      Finset.mem_singleton]
    exact ⟨fun ⟨h1, h2⟩ ↦ le_antisymm h2 h1, fun h ↦ by rw [h]; exact ⟨le_rfl, le_rfl⟩⟩
  have ht2 : linExtCount ↥(S₀ : Set (CellPoset lam)) = 1 := by
    have : Subsingleton ↥(S₀ : Set (CellPoset lam)) := ⟨fun ⟨⟨cx, hcx⟩, hx⟩ ⟨⟨cy, hcy⟩, hy⟩ ↦ by
      rw [SetLike.mem_coe, mem_constantIdealLowerSet_iff, lt_iff_le_not_ge] at hx hy
      rcases mem_threeOne_cases hcx with rfl | rfl | rfl | rfl <;>
        rcases mem_threeOne_cases hcy with rfl | rfl | rfl | rfl <;>
        simp only [β, Subtype.mk_le_mk, Prod.le_def] at hx hy <;>
        first | rfl | omega⟩
    rw [linExtCount_def, Order.linearExtensionCount_of_subsingleton]
  have hc2 : linExtCount ↥((insert β (S₀ : Set (CellPoset lam)))ᶜ) = 1 := by
    let S₂ := ↥((insert β (S₀ : Set (CellPoset lam)))ᶜ)
    have htot : ∀ x y : S₂, x ≤ y ∨ y ≤ x := fun ⟨⟨cx, hcx⟩, hx⟩ ⟨⟨cy, hcy⟩, hy⟩ ↦ by
      rw [Set.mem_compl_iff, Set.mem_insert_iff, SetLike.mem_coe,
        mem_constantIdealLowerSet_iff, lt_iff_le_not_ge] at hx hy
      change (cx : ℕ × ℕ) ≤ cy ∨ (cy : ℕ × ℕ) ≤ cx
      rcases mem_threeOne_cases hcx with rfl | rfl | rfl | rfl <;>
        rcases mem_threeOne_cases hcy with rfl | rfl | rfl | rfl <;>
        simp [β, Prod.le_def] at hx hy ⊢
    let _ : LinearOrder S₂ := { Subtype.partialOrder _ with
      le_total := htot
      toDecidableLE := Classical.decRel _
      toDecidableLT := Classical.decRel _
      toDecidableEq := Classical.decEq _ }
    rw [linExtCount_def, Order.linearExtensionCount_of_linearOrder S₂]
  have heb2 : linExtBeforeCount (CellPoset lam) β α = 1 := by
    rw [cor_refine hinc.symm, hset2, Finset.sum_singleton, ht2, hc2]
  have he : linExtCount (CellPoset lam) = 3 := by
    rw [linExtCount_eq_add_incomparable hinc, heb1, heb2]
  have hprob : posetProb (CellPoset lam) α β = 2 / 3 := by
    rw [posetProb_def, heb1, he]
    norm_num
  exact ⟨hwit, he, heb1, heb2, hprob⟩

private lemma mem_skewThreeTwo_cases {c : ℕ × ℕ}
    (hc : c ∈ (twoRowDiagram 3 2 (by omega)).cells \ (oneRowDiagram 2).cells) :
    c = (0, 2) ∨ c = (1, 0) ∨ c = (1, 1) := by
  rw [Finset.mem_sdiff, YoungDiagram.mem_cells, YoungDiagram.mem_cells, mem_twoRowDiagram,
    mem_oneRowDiagram] at hc
  rcases c with ⟨i, j⟩
  simp only [Prod.mk.injEq]
  rcases hc.1 with ⟨rfl, hj⟩ | ⟨rfl, hj⟩
  · have hge : 2 ≤ j := by
      by_contra hlt
      exact hc.2 ⟨rfl, Nat.lt_of_not_ge hlt⟩
    omega
  · omega

private lemma card_sdiff_threeTwo_two :
    (twoRowDiagram 3 2 (by omega)).card - (oneRowDiagram 2).card = 3 := by
  rw [card_twoRowDiagram, card_oneRowDiagram]

private def mkThreeTwoSkewSYT (f : ℕ × ℕ → Fin 3) (g : Fin 3 → ℕ × ℕ)
    (hg : ∀ k : Fin 3, g k ∈ (twoRowDiagram 3 2 (by omega)).cells \ (oneRowDiagram 2).cells)
    (hl : ∀ c ∈ (twoRowDiagram 3 2 (by omega)).cells \ (oneRowDiagram 2).cells, g (f c) = c)
    (hr : ∀ k : Fin 3, f (g k) = k)
    (h1011 : f (1, 0) < f (1, 1)) :
    TauCeti.SkewStandardYoungTableau (oneRowDiagram 2) (twoRowDiagram 3 2 (by omega)) where
  le := (oneRowDiagram_le_twoRowDiagram_iff (by omega)).mpr (by decide)
  labeling :=
    { toFun := fun c ↦ Fin.cast card_sdiff_threeTwo_two.symm (f c.1)
      invFun := fun k ↦ ⟨g (Fin.cast card_sdiff_threeTwo_two k), hg _⟩
      left_inv := fun c ↦ Subtype.ext (by simp [hl c.1 c.2])
      right_inv := fun k ↦ Fin.ext (by simp [hr]) }
  row_strict' := fun a b hi hj ↦ by
    rcases mem_skewThreeTwo_cases a.2 with ha | ha | ha <;>
      rcases mem_skewThreeTwo_cases b.2 with hb | hb | hb <;>
      simp only [Equiv.coe_fn_mk, Fin.lt_def, Fin.val_cast, ha, hb] at hi hj ⊢
    all_goals omega
  col_strict' := fun a b hj hi ↦ by
    rcases mem_skewThreeTwo_cases a.2 with ha | ha | ha <;>
      rcases mem_skewThreeTwo_cases b.2 with hb | hb | hb <;>
      simp only [ha, hb] at hj hi
    all_goals omega

/-- Section 1.4 (`blocking_ideals.tex:445-463`): for `μ = (2)` and `λ = (3, 2)`, we have `μ ≤ λ`,
explicit distinct skew standard Young tableaux corresponding to `[_, _, 1; 2, 3]` and
`[_, _, 3; 1, 2]`, and `f^{(3, 2) / (2)} = 3`. -/
theorem example_skew_threeTwo_two :
    let μ := oneRowDiagram 2
    let lam := twoRowDiagram 3 2 (by omega)
    μ ≤ lam ∧
      (∃ T₁ T₂ : TauCeti.SkewStandardYoungTableau μ lam,
        T₁ ≠ T₂ ∧
        (T₁ ⟨(0, 2), by simp [lam, μ]⟩).val = 0 ∧
        (T₁ ⟨(1, 0), by simp [lam, μ]⟩).val = 1 ∧
        (T₁ ⟨(1, 1), by simp [lam, μ]⟩).val = 2 ∧
        (T₂ ⟨(0, 2), by simp [lam, μ]⟩).val = 2 ∧
        (T₂ ⟨(1, 0), by simp [lam, μ]⟩).val = 0 ∧
        (T₂ ⟨(1, 1), by simp [lam, μ]⟩).val = 1) ∧
      μ.skewStandardCount lam = 3 := by
  intro μ lam
  have hμ : μ ≤ lam := (oneRowDiagram_le_twoRowDiagram_iff (by omega)).mpr (by decide)
  let f₁ : ℕ × ℕ → Fin 3
    | (0, 2) => 0
    | (1, 0) => 1
    | _ => 2
  let g₁ : Fin 3 → ℕ × ℕ
    | 0 => (0, 2)
    | 1 => (1, 0)
    | 2 => (1, 1)
  let f₂ : ℕ × ℕ → Fin 3
    | (1, 0) => 0
    | (1, 1) => 1
    | _ => 2
  let g₂ : Fin 3 → ℕ × ℕ
    | 0 => (1, 0)
    | 1 => (1, 1)
    | 2 => (0, 2)
  let T₁ : TauCeti.SkewStandardYoungTableau μ lam :=
    mkThreeTwoSkewSYT f₁ g₁
      (fun k ↦ by
        rcases k with ⟨k, hk⟩
        rcases (by omega : k = 0 ∨ k = 1 ∨ k = 2) with rfl | rfl | rfl <;>
          simp [g₁])
      (fun c hc ↦ by
        rcases mem_skewThreeTwo_cases hc with rfl | rfl | rfl <;> rfl)
      (fun k ↦ by
        rcases k with ⟨k, hk⟩
        rcases (by omega : k = 0 ∨ k = 1 ∨ k = 2) with rfl | rfl | rfl <;> rfl)
      (by decide)
  let T₂ : TauCeti.SkewStandardYoungTableau μ lam :=
    mkThreeTwoSkewSYT f₂ g₂
      (fun k ↦ by
        rcases k with ⟨k, hk⟩
        rcases (by omega : k = 0 ∨ k = 1 ∨ k = 2) with rfl | rfl | rfl <;>
          simp [g₂])
      (fun c hc ↦ by
        rcases mem_skewThreeTwo_cases hc with rfl | rfl | rfl <;> rfl)
      (fun k ↦ by
        rcases k with ⟨k, hk⟩
        rcases (by omega : k = 0 ∨ k = 1 ∨ k = 2) with rfl | rfl | rfl <;> rfl)
      (by decide)
  have hne : T₁ ≠ T₂ := fun h ↦ by
    have hval := congrArg
      (fun T : TauCeti.SkewStandardYoungTableau μ lam ↦ (T ⟨(0, 2), by simp [lam, μ]⟩).val) h
    change (0 : ℕ) = 2 at hval
    omega
  have hwit :
      ∃ T₁ T₂ : TauCeti.SkewStandardYoungTableau μ lam,
        T₁ ≠ T₂ ∧
        (T₁ ⟨(0, 2), by simp [lam, μ]⟩).val = 0 ∧
        (T₁ ⟨(1, 0), by simp [lam, μ]⟩).val = 1 ∧
        (T₁ ⟨(1, 1), by simp [lam, μ]⟩).val = 2 ∧
        (T₂ ⟨(0, 2), by simp [lam, μ]⟩).val = 2 ∧
        (T₂ ⟨(1, 0), by simp [lam, μ]⟩).val = 0 ∧
        (T₂ ⟨(1, 1), by simp [lam, μ]⟩).val = 1 :=
    ⟨T₁, T₂, hne, rfl, rfl, rfl, rfl, rfl, rfl⟩
  have hait : (μ.skewStandardCount lam : ℚ) = 3 := by
    have h := YoungDiagram.skewStandardCount_eq_aitken hμ
      (colLen_twoRowDiagram_zero_le 3 2 (by omega))
    rw [card_twoRowDiagram, card_oneRowDiagram, Matrix.det_fin_two] at h
    simp only [μ, lam, YoungDiagram.aitkenMatrix_apply, Fin.isValue, Fin.val_zero, Fin.val_one,
      rowLen_twoRowDiagram_zero, rowLen_twoRowDiagram_one, rowLen_oneRowDiagram,
      YoungDiagram.aitkenEntry_def] at h
    rw [h]
    norm_num
  have hcount : μ.skewStandardCount lam = 3 := by exact_mod_cast hait
  exact ⟨hμ, hwit, hcount⟩

end

end Papers.arxiv_2501_11073
