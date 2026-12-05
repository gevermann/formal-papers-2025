module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Eoghan McDowell, "An explicit construction
   of the Weyl module as a quotient of symmetric tensors by dual Garnir relations",
   arXiv:2508.14788v1, https://arxiv.org/abs/2508.14788v1. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2508_14788.DualGarnir

import Mathlib.GroupTheory.Index

/-!
# Worked Example and Injective-Tableau Simplification for Dual Garnir Relations

Explicit `(2, 2)` computation illustrating why the index-weighted dual Garnir relation lies in
`ker(wedgeMap)` while the naive left-coset sum does not, together with the simplification of
dual Garnir coefficients for injective tableaux, under standard Lean axioms.

## Main declarations

* `dualGarnirCoeff_eq_one_of_injective`: every tableau in `permOrbit t A B` has trivial row
  stabilizer and dual Garnir coefficient `1` when `t` has distinct entries.
* `exampleShape`, `exampleTableau`, `exampleTableau'`, `exampleA`, `exampleB`: the `(2, 2)`
  example data.
* `example_dualGarnirRel_eq`, `example_wedgeMap_dualGarnirRel`,
  `example_naive_leftCoset_nonzero`: explicit formulas showing `R^⊥ = 2 • rsym(t) + rsym(t')`
  lies in `ker(wedgeMap)` whereas the naive left-coset sum maps to `-3 • [t]`.

## Source correspondence

Formalizes Example 4.6 (`eg:row_Garnir_relations`) and Remark 4.7
(`remark:comparison_with_Specht_module_row_relations`) of `arXiv:2508.14788`.
-/

public section

namespace Papers.arxiv_2508_14788

open Finset Equiv YoungDiagram

/-! ### Worked `(2, 2)` example and simplification for injective tableaux -/

section ExampleAndRemark

/-- If a tableau `t` is injective (all entries distinct), then every tableau `u ∈ permOrbit t A B`
has trivial row stabilizer and dual Garnir coefficient `1`. -/
theorem dualGarnirCoeff_eq_one_of_injective {μ : YoungDiagram} {ι : Type*}
    {t u : Tableau μ ι} (ht : Function.Injective t) {A B : Finset (Cell μ)}
    (hu : u ∈ permOrbit t A B) :
    rstab u = ⊥ ∧ dualGarnirCoeff u A B = 1 := by
  obtain ⟨τ, _, rfl⟩ := mem_permOrbit.mp hu
  have hbot : rstab (placeAct t τ) = ⊥ := by
    ext σ; rw [Subgroup.mem_bot]
    refine ⟨fun h ↦ Equiv.ext fun b ↦ ?_, fun h ↦ by subst h; exact (rstab _).one_mem⟩
    have hact := congrFun (mem_rstab.mp h).1 b
    rw [placeAct_apply, placeAct_apply, placeAct_apply] at hact
    exact τ.injective (ht hact)
  refine ⟨hbot, ?_⟩
  rw [dualGarnirCoeff_def, hbot, bot_inf_eq, Subgroup.relIndex_bot_right]

/-- The `(2, 2)` Young diagram for the worked dual Garnir calculation. -/
def exampleShape : YoungDiagram :=
  YoungDiagram.ofRowLens [2, 2] (by decide)

private def exC00 : Cell exampleShape :=
  ⟨(0, 0), by simp [exampleShape, YoungDiagram.mem_ofRowLens]⟩

private def exC01 : Cell exampleShape :=
  ⟨(0, 1), by simp [exampleShape, YoungDiagram.mem_ofRowLens]⟩

private def exC10 : Cell exampleShape :=
  ⟨(1, 0), by simp [exampleShape, YoungDiagram.mem_ofRowLens]⟩

private def exC11 : Cell exampleShape :=
  ⟨(1, 1), by simp [exampleShape, YoungDiagram.mem_ofRowLens]⟩

private theorem exampleShape_cell_cases (c : Cell exampleShape) :
    c = exC00 ∨ c = exC01 ∨ c = exC10 ∨ c = exC11 := by
  rcases c with ⟨⟨i, j⟩, hc⟩
  obtain ⟨hi, hj⟩ := (YoungDiagram.mem_ofRowLens (w := [2, 2])).mp hc
  rcases i with _ | _ | i
  · rcases j with _ | _ | j
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
    · simp at hj
  · rcases j with _ | _ | j
    · exact Or.inr (Or.inr (Or.inl rfl))
    · exact Or.inr (Or.inr (Or.inr rfl))
    · simp at hj
  · simp at hi

/-- The initial `(2, 2)` tableau `t = [[0, 0], [1, 1]]`. -/
def exampleTableau : Tableau exampleShape (Fin 2) :=
  fun c ↦ if c.1.1 = 0 then 0 else 1

/-- The swapped `(2, 2)` tableau `t' = [[1, 0], [0, 1]]`. -/
def exampleTableau' : Tableau exampleShape (Fin 2) :=
  placeAct exampleTableau (Equiv.swap exC00 exC10)

/-- The upper-row box set `A = {(0, 0), (0, 1)}` on `exampleShape`. -/
def exampleA : Finset (Cell exampleShape) := {exC00, exC01}

/-- The lower-row box set `B = {(1, 0)}` on `exampleShape`. -/
def exampleB : Finset (Cell exampleShape) := {exC10}

private theorem exampleA_subset : exampleA ⊆ rowBoxes exampleShape 0 := by
  intro c hc; simp only [exampleA, Finset.mem_insert, Finset.mem_singleton] at hc
  rcases hc with rfl | rfl <;> simp [exC00, exC01]

private theorem exampleB_subset : exampleB ⊆ rowBoxes exampleShape 1 := by
  intro c hc; simp only [exampleB, Finset.mem_singleton] at hc
  subst hc; simp [exC10]

private theorem example_cell_ne :
    exC00 ≠ exC01 ∧ exC00 ≠ exC10 ∧ exC00 ≠ exC11 ∧
      exC01 ≠ exC10 ∧ exC01 ≠ exC11 ∧ exC10 ≠ exC11 := by
  decide

private theorem example_rpp_cases (σ : Perm (Cell exampleShape)) (hσ : σ ∈ RPP exampleShape) :
    σ = 1 ∨ σ = Equiv.swap exC00 exC01 ∨ σ = Equiv.swap exC10 exC11 ∨
      σ = Equiv.swap exC00 exC01 * Equiv.swap exC10 exC11 := by
  have hσ' := mem_RPP.mp hσ
  have h00 := hσ' exC00; have h01 := hσ' exC01; have h10 := hσ' exC10; have h11 := hσ' exC11
  have hrow0 : ∀ c : Cell exampleShape, c.1.1 = 0 → c = exC00 ∨ c = exC01 := fun c hc ↦ by
    rcases exampleShape_cell_cases c with rfl | rfl | rfl | rfl <;>
      simp_all [exC00, exC01, exC10, exC11]
  have hrow1 : ∀ c : Cell exampleShape, c.1.1 = 1 → c = exC10 ∨ c = exC11 := fun c hc ↦ by
    rcases exampleShape_cell_cases c with rfl | rfl | rfl | rfl <;>
      simp_all [exC00, exC01, exC10, exC11]
  have hne := example_cell_ne
  rcases hrow0 (σ exC00) h00 with h0 | h0 <;> rcases hrow1 (σ exC10) h10 with h1 | h1
  · have h01' : σ exC01 = exC01 := (hrow0 (σ exC01) h01).resolve_left fun h ↦
      hne.1.symm (σ.injective (h.trans h0.symm))
    have h11' : σ exC11 = exC11 := (hrow1 (σ exC11) h11).resolve_left fun h ↦
      hne.2.2.2.2.2.symm (σ.injective (h.trans h1.symm))
    left; refine Equiv.ext fun c ↦ ?_
    rcases exampleShape_cell_cases c with rfl | rfl | rfl | rfl <;> assumption
  · have h01' : σ exC01 = exC01 := (hrow0 (σ exC01) h01).resolve_left fun h ↦
      hne.1.symm (σ.injective (h.trans h0.symm))
    have h11' : σ exC11 = exC10 := (hrow1 (σ exC11) h11).resolve_right fun h ↦
      hne.2.2.2.2.2.symm (σ.injective (h.trans h1.symm))
    right; right; left; refine Equiv.ext fun c ↦ ?_
    rcases exampleShape_cell_cases c with rfl | rfl | rfl | rfl
    · rw [h0, Equiv.swap_apply_of_ne_of_ne hne.2.1 hne.2.2.1]
    · rw [h01', Equiv.swap_apply_of_ne_of_ne hne.2.2.2.1 hne.2.2.2.2.1]
    · rw [h1, Equiv.swap_apply_left]
    · rw [h11', Equiv.swap_apply_right]
  · have h01' : σ exC01 = exC00 := (hrow0 (σ exC01) h01).resolve_right fun h ↦
      hne.1.symm (σ.injective (h.trans h0.symm))
    have h11' : σ exC11 = exC11 := (hrow1 (σ exC11) h11).resolve_left fun h ↦
      hne.2.2.2.2.2.symm (σ.injective (h.trans h1.symm))
    right; left; refine Equiv.ext fun c ↦ ?_
    rcases exampleShape_cell_cases c with rfl | rfl | rfl | rfl
    · rw [h0, Equiv.swap_apply_left]
    · rw [h01', Equiv.swap_apply_right]
    · rw [h1, Equiv.swap_apply_of_ne_of_ne hne.2.1.symm hne.2.2.2.1.symm]
    · rw [h11', Equiv.swap_apply_of_ne_of_ne hne.2.2.1.symm hne.2.2.2.2.1.symm]
  · have h01' : σ exC01 = exC00 := (hrow0 (σ exC01) h01).resolve_right fun h ↦
      hne.1.symm (σ.injective (h.trans h0.symm))
    have h11' : σ exC11 = exC10 := (hrow1 (σ exC11) h11).resolve_right fun h ↦
      hne.2.2.2.2.2.symm (σ.injective (h.trans h1.symm))
    right; right; right; refine Equiv.ext fun c ↦ ?_
    rcases exampleShape_cell_cases c with rfl | rfl | rfl | rfl
    · rw [h0, Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne hne.2.1 hne.2.2.1,
        Equiv.swap_apply_left]
    · rw [h01', Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne hne.2.2.2.1 hne.2.2.2.2.1,
        Equiv.swap_apply_right]
    · rw [h1, Perm.mul_apply, Equiv.swap_apply_left,
        Equiv.swap_apply_of_ne_of_ne hne.2.2.1.symm hne.2.2.2.2.1.symm]
    · rw [h11', Perm.mul_apply, Equiv.swap_apply_right,
        Equiv.swap_apply_of_ne_of_ne hne.2.1.symm hne.2.2.2.1.symm]

private theorem example_rstab_t : rstab exampleTableau = RPP exampleShape := by
  ext σ; rw [mem_rstab_iff]
  refine ⟨fun h ↦ h.2, fun h ↦ ⟨mem_stabTableau.mpr ?_, h⟩⟩
  ext c; simp [placeAct_apply, exampleTableau, mem_RPP.mp h c]

private theorem example_rstab_t' : rstab exampleTableau' = ⊥ := by
  have hne := example_cell_ne
  ext σ; rw [Subgroup.mem_bot]
  refine ⟨fun h ↦ ?_, fun h ↦ by subst h; exact (rstab _).one_mem⟩
  rcases example_rpp_cases σ (rstab_le_RPP _ h) with rfl | rfl | rfl | rfl
  · rfl
  · exfalso; have h0 := congrFun (mem_rstab.mp h).1 exC00
    simp only [placeAct_apply, exampleTableau', Equiv.swap_apply_left,
      Equiv.swap_apply_of_ne_of_ne hne.1.symm hne.2.2.2.1] at h0
    simp [exampleTableau, exC01, exC10] at h0
  · exfalso; have h0 := congrFun (mem_rstab.mp h).1 exC10
    simp only [placeAct_apply, exampleTableau', Equiv.swap_apply_left,
      Equiv.swap_apply_right, Equiv.swap_apply_of_ne_of_ne hne.2.2.1.symm hne.2.2.2.2.2.symm] at h0
    simp [exampleTableau, exC00, exC11] at h0
  · exfalso; have h0 := congrFun (mem_rstab.mp h).1 exC00
    simp only [placeAct_apply, exampleTableau', Perm.mul_apply,
      Equiv.swap_apply_of_ne_of_ne hne.2.1 hne.2.2.1, Equiv.swap_apply_left,
      Equiv.swap_apply_of_ne_of_ne hne.1.symm hne.2.2.2.1] at h0
    simp [exampleTableau, exC01, exC10] at h0

private theorem example_t_ne_t' : exampleTableau ≠ exampleTableau' := fun h ↦ by
  have h0 := congrFun h exC00
  simp only [exampleTableau', placeAct_apply, Equiv.swap_apply_left] at h0
  simp [exampleTableau, exC00, exC10] at h0

private theorem example_coeff_t : dualGarnirCoeff exampleTableau exampleA exampleB = 2 := by
  classical
  let τ₁ : Perm (Cell exampleShape) := Equiv.swap exC00 exC01
  let τ₂ : Perm (Cell exampleShape) := Equiv.swap exC10 exC11
  have hne := example_cell_ne
  have hτ₁_rpp : τ₁ ∈ RPP exampleShape := mem_RPP.mpr fun c ↦ by
    rcases exampleShape_cell_cases c with rfl | rfl | rfl | rfl
    · simp [τ₁, exC00, exC01]
    · simp [τ₁, exC00, exC01]
    · rw [Equiv.swap_apply_of_ne_of_ne hne.2.1.symm hne.2.2.2.1.symm]
    · rw [Equiv.swap_apply_of_ne_of_ne hne.2.2.1.symm hne.2.2.2.2.1.symm]
  have hτ₂_rpp : τ₂ ∈ RPP exampleShape := mem_RPP.mpr fun c ↦ by
    rcases exampleShape_cell_cases c with rfl | rfl | rfl | rfl
    · rw [Equiv.swap_apply_of_ne_of_ne hne.2.1 hne.2.2.1]
    · rw [Equiv.swap_apply_of_ne_of_ne hne.2.2.2.1 hne.2.2.2.2.1]
    · simp [τ₂, exC10, exC11]
    · simp [τ₂, exC10, exC11]
  have hτ₁_mem : τ₁ ∈ prodSupportSubgroup (exampleA ∪ exampleB) (exampleA ∪ exampleB)ᶜ := by
    rw [prodSupportSubgroup_def]
    refine (le_sup_left : supportPermSubgroup (exampleA ∪ exampleB) ≤ _)
      (mem_supportPermSubgroup.mpr fun c hc ↦ ?_)
    rcases exampleShape_cell_cases c with rfl | rfl | rfl | rfl
    · simp [exampleA, exampleB] at hc
    · simp [exampleA, exampleB] at hc
    · simp [exampleA, exampleB] at hc
    · exact Equiv.swap_apply_of_ne_of_ne hne.2.2.1.symm hne.2.2.2.2.1.symm
  have hτ₂_not : τ₂ ∉ prodSupportSubgroup (exampleA ∪ exampleB) (exampleA ∪ exampleB)ᶜ := by
    intro hmem
    have hmaps := ((mem_prodSupportSubgroup_iff_mapsTo disjoint_compl_right).mp hmem).1 exC10
      (by simp [exampleB])
    have hval : τ₂ exC10 = exC11 := Equiv.swap_apply_left _ _
    rw [hval] at hmaps
    simp [exampleA, exampleB, hne.2.2.1.symm, hne.2.2.2.2.1.symm, hne.2.2.2.2.2.symm] at hmaps
  have hτ₁_sq : τ₁ * τ₁ = 1 := Equiv.swap_mul_self exC00 exC01
  have hτ₂_inv : τ₂⁻¹ = τ₂ := Equiv.swap_inv exC10 exC11
  have hT : IsRightTransversalIn
      (rstab exampleTableau ⊓ prodSupportSubgroup (exampleA ∪ exampleB) (exampleA ∪ exampleB)ᶜ)
      (rstab exampleTableau) ({(1 : Perm (Cell exampleShape)), τ₂} : Finset _) := by
    rw [isRightTransversalIn_def, example_rstab_t]
    refine ⟨fun σ hσ ↦ ?_, fun σ hσ ↦ ?_⟩
    · simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
        Set.mem_singleton_iff] at hσ
      rcases hσ with rfl | rfl
      · exact (RPP _).one_mem
      · exact hτ₂_rpp
    · have hτ₂_not_inf : ∀ x ∈ ({1, τ₂} : Finset (Perm (Cell exampleShape))),
          σ = τ₁ * τ₂ → x = 1 →
            σ * x⁻¹ ∉ RPP exampleShape ⊓
              prodSupportSubgroup (exampleA ∪ exampleB) (exampleA ∪ exampleB)ᶜ := by
        rintro x _ rfl rfl hcos
        have hmem2 := (prodSupportSubgroup _ _).mul_mem hτ₁_mem
          (by simpa using (Subgroup.mem_inf.mp hcos).2)
        rw [← mul_assoc, hτ₁_sq, one_mul] at hmem2
        exact hτ₂_not hmem2
      rcases example_rpp_cases σ hσ with rfl | rfl | rfl | rfl
      · refine ⟨1, ⟨by simp, by simp⟩, fun x ⟨hx, hcos⟩ ↦ ?_⟩
        simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
          Set.mem_singleton_iff] at hx
        rcases hx with rfl | rfl
        · rfl
        · exact absurd (by simpa [hτ₂_inv] using (Subgroup.mem_inf.mp hcos).2) hτ₂_not
      · refine ⟨1, ⟨by simp, by simpa using Subgroup.mem_inf.mpr ⟨hτ₁_rpp, hτ₁_mem⟩⟩,
          fun x ⟨hx, hcos⟩ ↦ ?_⟩
        simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
          Set.mem_singleton_iff] at hx
        rcases hx with rfl | rfl
        · rfl
        · exfalso
          have hmem2 := (prodSupportSubgroup _ _).mul_mem hτ₁_mem (Subgroup.mem_inf.mp hcos).2
          rw [← mul_assoc, hτ₁_sq, one_mul, hτ₂_inv] at hmem2
          exact hτ₂_not hmem2
      · refine ⟨τ₂, ⟨by simp, by
            rw [show Equiv.swap exC10 exC11 = τ₂ from rfl, mul_inv_cancel]
            exact one_mem _⟩,
          fun x ⟨hx, hcos⟩ ↦ ?_⟩
        simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
          Set.mem_singleton_iff] at hx
        rcases hx with rfl | rfl
        · exact absurd (by simpa using (Subgroup.mem_inf.mp hcos).2) hτ₂_not
        · rfl
      · refine ⟨τ₂, ⟨by simp, ?_⟩, fun x ⟨hx, hcos⟩ ↦ ?_⟩
        · have hcalc : τ₁ * τ₂ * τ₂⁻¹ = τ₁ := mul_inv_cancel_right τ₁ τ₂
          exact hcalc ▸ Subgroup.mem_inf.mpr ⟨hτ₁_rpp, hτ₁_mem⟩
        · simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
            Set.mem_singleton_iff] at hx
          rcases hx with rfl | rfl
          · exact absurd hcos (hτ₂_not_inf 1 (by simp) rfl rfl)
          · rfl
  rw [dualGarnirCoeff_def, ← hT.card_eq_relIndex]
  have h1_ne : (1 : Perm (Cell exampleShape)) ≠ τ₂ := fun h ↦ by
    have := congrArg (fun p : Perm (Cell exampleShape) ↦ p exC10) h
    simp [τ₂, hne.2.2.2.2.2] at this
  exact Finset.card_pair h1_ne

private theorem example_coeff_t' : dualGarnirCoeff exampleTableau' exampleA exampleB = 1 := by
  rw [dualGarnirCoeff_def, example_rstab_t', bot_inf_eq, Subgroup.relIndex_bot_right]

private theorem example_repSet :
    IsRowEquivRepSet exampleTableau exampleA exampleB {exampleTableau, exampleTableau'} := by
  have hne := example_cell_ne
  let τ : Perm (Cell exampleShape) := Equiv.swap exC00 exC10
  let ω : Perm (Cell exampleShape) := Equiv.swap exC00 exC01
  have hτ_supp : τ ∈ supportPermSubgroup (exampleA ∪ exampleB) :=
    mem_supportPermSubgroup.mpr fun c hc ↦ by
      rcases exampleShape_cell_cases c with rfl | rfl | rfl | rfl
      · simp [exampleA, exampleB] at hc
      · exact Equiv.swap_apply_of_ne_of_ne hne.1.symm hne.2.2.2.1
      · simp [exampleA, exampleB] at hc
      · exact Equiv.swap_apply_of_ne_of_ne hne.2.2.1.symm hne.2.2.2.2.2.symm
  have hω_rpp : ω ∈ RPP exampleShape := mem_RPP.mpr fun c ↦ by
    rcases exampleShape_cell_cases c with rfl | rfl | rfl | rfl
    · simp [ω, exC00, exC01]
    · simp [ω, exC00, exC01]
    · rw [Equiv.swap_apply_of_ne_of_ne hne.2.1.symm hne.2.2.2.1.symm]
    · rw [Equiv.swap_apply_of_ne_of_ne hne.2.2.1.symm hne.2.2.2.2.1.symm]
  have hnot_row : ¬ RowEquiv exampleTableau exampleTableau' := fun h ↦ by
    obtain ⟨σ, hσ, hact⟩ := rowEquiv_iff_exists_RPP.mp h
    rw [← example_rstab_t] at hσ
    exact example_t_ne_t' ((mem_rstab.mp hσ).1.symm.trans hact)
  refine isRowEquivRepSet_def _ _ _ _ |>.mpr ⟨?_, ?_⟩
  · intro u hu
    simp only [Finset.mem_insert, Finset.mem_singleton] at hu
    rcases hu with rfl | rfl
    · exact mem_permOrbit.mpr ⟨1, (supportPermSubgroup _).one_mem, placeAct_one _⟩
    · exact mem_permOrbit.mpr ⟨τ, hτ_supp, rfl⟩
  · intro u hu
    obtain ⟨σ, hσ, rfl⟩ := mem_permOrbit.mp hu
    have hσ11 : σ exC11 = exC11 := mem_supportPermSubgroup.mp hσ exC11 (by
      simp [exampleA, exampleB, hne.2.2.1.symm, hne.2.2.2.2.1.symm, hne.2.2.2.2.2.symm])
    have hσ10_cases : σ exC10 = exC10 ∨ (σ exC10 = exC00 ∨ σ exC10 = exC01) := by
      rcases exampleShape_cell_cases (σ exC10) with h | h | h | h
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr h)
      · exact Or.inl h
      · exact absurd (σ.injective (h.trans hσ11.symm)) hne.2.2.2.2.2
    rcases hσ10_cases with h10 | h10
    · have hσ_rpp : σ ∈ RPP exampleShape := mem_RPP.mpr fun c ↦ by
        rcases exampleShape_cell_cases c with rfl | rfl | rfl | rfl
        · rcases exampleShape_cell_cases (σ exC00) with h | h | h | h
          · rw [h]
          · rw [h]; rfl
          · exact absurd (σ.injective (h.trans h10.symm)) hne.2.1
          · exact absurd (σ.injective (h.trans hσ11.symm)) hne.2.2.1
        · rcases exampleShape_cell_cases (σ exC01) with h | h | h | h
          · rw [h]; rfl
          · rw [h]
          · exact absurd (σ.injective (h.trans h10.symm)) hne.2.2.2.1
          · exact absurd (σ.injective (h.trans hσ11.symm)) hne.2.2.2.2.1
        · rw [h10]
        · rw [hσ11]
      rw [← example_rstab_t] at hσ_rpp
      have hact_eq : placeAct exampleTableau σ = exampleTableau := (mem_rstab.mp hσ_rpp).1
      refine ⟨exampleTableau, ⟨by simp, by rw [hact_eq]; exact rowEquiv_refl _⟩,
        fun v ⟨hv, hrow⟩ ↦ ?_⟩
      simp only [Finset.mem_insert, Finset.mem_singleton] at hv
      rcases hv with rfl | rfl
      · rfl
      · rw [hact_eq] at hrow; exact absurd hrow hnot_row
    · have ht10 : exampleTableau (σ exC10) = 0 := by
        rcases h10 with h | h <;> simp [h, exampleTableau, exC00, exC01]
      have h0_ex : σ exC00 = exC10 ∨ σ exC01 = exC10 := by
        obtain ⟨c, hc⟩ := σ.surjective exC10
        rcases exampleShape_cell_cases c with rfl | rfl | rfl | rfl
        · exact Or.inl hc
        · exact Or.inr hc
        · exfalso; rcases h10 with h | h
          · exact hne.2.1.symm (hc.symm.trans h)
          · exact hne.2.2.2.1.symm (hc.symm.trans h)
        · exact absurd (hc.symm.trans hσ11) hne.2.2.2.2.2
      have hrow_t' : RowEquiv (placeAct exampleTableau σ) exampleTableau' := by
        rcases h0_ex with h00 | h01
        · have hact_eq : placeAct exampleTableau σ = exampleTableau' := funext fun c ↦ by
            rw [placeAct_apply, exampleTableau', placeAct_apply]
            rcases exampleShape_cell_cases c with rfl | rfl | rfl | rfl
            · rw [h00, Equiv.swap_apply_left]
            · rw [Equiv.swap_apply_of_ne_of_ne hne.1.symm hne.2.2.2.1]
              rcases exampleShape_cell_cases (σ exC01) with h | h | h | h
              · rw [h]; rfl
              · rw [h]
              · exact absurd (σ.injective (h.trans h00.symm)) hne.1.symm
              · exact absurd (σ.injective (h.trans hσ11.symm)) hne.2.2.2.2.1
            · rw [Equiv.swap_apply_right, ht10]; rfl
            · rw [hσ11, Equiv.swap_apply_of_ne_of_ne hne.2.2.1.symm hne.2.2.2.2.2.symm]
          rw [hact_eq]; exact rowEquiv_refl _
        · have hact_eq : placeAct exampleTableau σ = placeAct exampleTableau' ω := funext fun c ↦ by
            rw [placeAct_apply, placeAct_apply, exampleTableau', placeAct_apply]
            rcases exampleShape_cell_cases c with rfl | rfl | rfl | rfl
            · rw [Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne hne.1.symm hne.2.2.2.1]
              rcases exampleShape_cell_cases (σ exC00) with h | h | h | h
              · rw [h]; rfl
              · rw [h]
              · exact absurd (σ.injective (h.trans h01.symm)) hne.1
              · exact absurd (σ.injective (h.trans hσ11.symm)) hne.2.2.1
            · rw [h01, Equiv.swap_apply_right, Equiv.swap_apply_left]
            · rw [Equiv.swap_apply_of_ne_of_ne hne.2.1.symm hne.2.2.2.1.symm,
                Equiv.swap_apply_right, ht10]; rfl
            · rw [hσ11, Equiv.swap_apply_of_ne_of_ne hne.2.2.1.symm hne.2.2.2.2.1.symm,
                Equiv.swap_apply_of_ne_of_ne hne.2.2.1.symm hne.2.2.2.2.2.symm]
          rw [hact_eq]; exact rowEquiv_symm (rowEquiv_iff_exists_RPP.mpr ⟨ω, hω_rpp, rfl⟩)
      refine ⟨exampleTableau', ⟨by simp, hrow_t'⟩, fun v ⟨hv, hrow⟩ ↦ ?_⟩
      simp only [Finset.mem_insert, Finset.mem_singleton] at hv
      rcases hv with rfl | rfl
      · exact absurd (rowEquiv_trans (rowEquiv_symm hrow) hrow_t') hnot_row
      · rfl

private theorem example_copolytabloid_t {R : Type} [CommRing R] {V : Type*} [AddCommGroup V]
    [Module R V] (b : Module.Basis (Fin 2) R V) :
    copolytabloid b exampleTableau = colTabloid b exampleTableau := by
  have hT : IsRightTransversalIn (rstab exampleTableau) (RPP exampleShape)
      ({(1 : Perm (Cell exampleShape))} : Finset _) := by
    rw [isRightTransversalIn_def, example_rstab_t]
    refine ⟨fun σ hσ ↦ by
        simp only [Finset.coe_singleton, Set.mem_singleton_iff] at hσ
        subst hσ; exact (RPP _).one_mem,
      fun σ hσ ↦ ⟨1, ⟨by simp, by simpa using (RPP _).inv_mem hσ⟩,
        fun x ⟨hx, _⟩ ↦ by simpa using hx⟩⟩
  rw [copolytabloid_eq_sum_rightTransversal b exampleTableau hT, Finset.sum_singleton,
    placeAct_one]

private theorem example_copolytabloid_t' {R : Type} [CommRing R] {V : Type*} [AddCommGroup V]
    [Module R V] (b : Module.Basis (Fin 2) R V) :
    copolytabloid b exampleTableau' = -(2 : R) • colTabloid b exampleTableau := by
  classical
  let τ₁ : Perm (Cell exampleShape) := Equiv.swap exC00 exC01
  let τ₂ : Perm (Cell exampleShape) := Equiv.swap exC10 exC11
  let τ₃ : Perm (Cell exampleShape) := τ₁ * τ₂
  have hne := example_cell_ne
  have hτ₁_rpp : τ₁ ∈ RPP exampleShape := mem_RPP.mpr fun c ↦ by
    rcases exampleShape_cell_cases c with rfl | rfl | rfl | rfl
    · simp [τ₁, exC00, exC01]
    · simp [τ₁, exC00, exC01]
    · rw [Equiv.swap_apply_of_ne_of_ne hne.2.1.symm hne.2.2.2.1.symm]
    · rw [Equiv.swap_apply_of_ne_of_ne hne.2.2.1.symm hne.2.2.2.2.1.symm]
  have hτ₂_rpp : τ₂ ∈ RPP exampleShape := mem_RPP.mpr fun c ↦ by
    rcases exampleShape_cell_cases c with rfl | rfl | rfl | rfl
    · rw [Equiv.swap_apply_of_ne_of_ne hne.2.1 hne.2.2.1]
    · rw [Equiv.swap_apply_of_ne_of_ne hne.2.2.2.1 hne.2.2.2.2.1]
    · simp [τ₂, exC10, exC11]
    · simp [τ₂, exC10, exC11]
  let T : Finset (Perm (Cell exampleShape)) := {1, τ₁, τ₂, τ₃}
  have hT : IsRightTransversalIn (rstab exampleTableau') (RPP exampleShape) (T : Set _) := by
    rw [isRightTransversalIn_def, example_rstab_t']
    refine ⟨fun σ hσ ↦ ?_, fun σ hσ ↦ ?_⟩
    · simp only [T, Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
        Set.mem_singleton_iff] at hσ
      rcases hσ with rfl | rfl | rfl | rfl
      · exact (RPP _).one_mem
      · exact hτ₁_rpp
      · exact hτ₂_rpp
      · exact (RPP _).mul_mem hτ₁_rpp hτ₂_rpp
    · refine ⟨σ, ⟨?_, by simp⟩, fun x ⟨_, hcos⟩ ↦ ?_⟩
      · simp only [T, Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
          Set.mem_singleton_iff]
        exact example_rpp_cases σ hσ
      · rw [Subgroup.mem_bot] at hcos; exact (eq_of_mul_inv_eq_one hcos).symm
  have h1_ne_τ₁ : (1 : Perm (Cell exampleShape)) ≠ τ₁ := fun h ↦ by
    have := congrArg (fun p : Perm (Cell exampleShape) ↦ p exC00) h
    simp [τ₁, hne.1] at this
  have h1_ne_τ₂ : (1 : Perm (Cell exampleShape)) ≠ τ₂ := fun h ↦ by
    have := congrArg (fun p : Perm (Cell exampleShape) ↦ p exC10) h
    simp [τ₂, hne.2.2.2.2.2] at this
  have h1_ne_τ₃ : (1 : Perm (Cell exampleShape)) ≠ τ₃ := fun h ↦ by
    have h0 := congrArg (fun p : Perm (Cell exampleShape) ↦ p exC00) h
    simp only [Perm.coe_one, id_eq, τ₃, Perm.mul_apply, τ₂,
      Equiv.swap_apply_of_ne_of_ne hne.2.1 hne.2.2.1, τ₁, Equiv.swap_apply_left] at h0
    exact hne.1 h0
  have hτ₁_ne_τ₂ : τ₁ ≠ τ₂ := fun h ↦ by
    have h0 := congrArg (fun p : Perm (Cell exampleShape) ↦ p exC00) h
    simp only [τ₁, τ₂, Equiv.swap_apply_left,
      Equiv.swap_apply_of_ne_of_ne hne.2.1 hne.2.2.1] at h0
    exact hne.1.symm h0
  have hτ₁_ne_τ₃ : τ₁ ≠ τ₃ := fun h ↦ by
    have h0 := congrArg (fun p : Perm (Cell exampleShape) ↦ p exC10) h
    simp only [τ₃, Perm.mul_apply, τ₁, τ₂, Equiv.swap_apply_left,
      Equiv.swap_apply_of_ne_of_ne hne.2.1.symm hne.2.2.2.1.symm,
      Equiv.swap_apply_of_ne_of_ne hne.2.2.1.symm hne.2.2.2.2.1.symm] at h0
    exact hne.2.2.2.2.2 h0
  have hτ₂_ne_τ₃ : τ₂ ≠ τ₃ := fun h ↦ by
    have h0 := congrArg (fun p : Perm (Cell exampleShape) ↦ p exC00) h
    simp only [τ₃, Perm.mul_apply, τ₂,
      Equiv.swap_apply_of_ne_of_ne hne.2.1 hne.2.2.1, τ₁, Equiv.swap_apply_left] at h0
    exact hne.1 h0
  rw [copolytabloid_eq_sum_rightTransversal b exampleTableau' hT]
  have hsum_T : ∑ σ ∈ T, colTabloid b (placeAct exampleTableau' σ) =
      colTabloid b (placeAct exampleTableau' 1) +
        (colTabloid b (placeAct exampleTableau' τ₁) +
          (colTabloid b (placeAct exampleTableau' τ₂) +
            colTabloid b (placeAct exampleTableau' τ₃))) := by
    simp only [T]
    rw [Finset.sum_insert (by simp [h1_ne_τ₁, h1_ne_τ₂, h1_ne_τ₃]),
      Finset.sum_insert (by simp [hτ₁_ne_τ₂, hτ₁_ne_τ₃]), Finset.sum_pair hτ₂_ne_τ₃]
  rw [hsum_T, placeAct_one]
  have hswap0_cpp : Equiv.swap exC00 exC10 ∈ CPP exampleShape := mem_CPP.mpr fun c ↦ by
    rcases exampleShape_cell_cases c with rfl | rfl | rfl | rfl
    · simp [exC00, exC10]
    · rw [Equiv.swap_apply_of_ne_of_ne hne.1.symm hne.2.2.2.1]
    · simp [exC00, exC10]
    · rw [Equiv.swap_apply_of_ne_of_ne hne.2.2.1.symm hne.2.2.2.2.2.symm]
  have hswap1_cpp : Equiv.swap exC01 exC11 ∈ CPP exampleShape := mem_CPP.mpr fun c ↦ by
    rcases exampleShape_cell_cases c with rfl | rfl | rfl | rfl
    · rw [Equiv.swap_apply_of_ne_of_ne hne.1 hne.2.2.1]
    · simp [exC01, exC11]
    · rw [Equiv.swap_apply_of_ne_of_ne hne.2.2.2.1.symm hne.2.2.2.2.2]
    · simp [exC01, exC11]
  have hc1 : colTabloid b exampleTableau' = -colTabloid b exampleTableau := by
    rw [exampleTableau', colTabloid_placeAct_of_mem_CPP b exampleTableau hswap0_cpp,
      Perm.sign_swap hne.2.1, Units.val_neg, Units.val_one, neg_one_zsmul]
  have hc2 : colTabloid b (placeAct exampleTableau' τ₁) = 0 :=
    colTabloid_eq_zero_of_col_eq b _ hne.2.1 rfl (by
      simp only [placeAct_apply, exampleTableau', τ₁, Equiv.swap_apply_left,
        Equiv.swap_apply_of_ne_of_ne hne.1.symm hne.2.2.2.1,
        Equiv.swap_apply_of_ne_of_ne hne.2.1.symm hne.2.2.2.1.symm, Equiv.swap_apply_right]
      simp [exampleTableau, exC00, exC01])
  have hc3 : colTabloid b (placeAct exampleTableau' τ₂) = 0 :=
    colTabloid_eq_zero_of_col_eq b _ hne.2.1 rfl (by
      simp only [placeAct_apply, exampleTableau', τ₂, Equiv.swap_apply_left,
        Equiv.swap_apply_of_ne_of_ne hne.2.1 hne.2.2.1,
        Equiv.swap_apply_of_ne_of_ne hne.2.2.1.symm hne.2.2.2.2.2.symm]
      simp [exampleTableau, exC10, exC11])
  have hτ₃_eq : placeAct exampleTableau' τ₃ = placeAct exampleTableau (Equiv.swap exC01 exC11) := by
    funext c; rcases exampleShape_cell_cases c with rfl | rfl | rfl | rfl
    · simp only [placeAct_apply, exampleTableau', τ₃, Perm.mul_apply, τ₂, τ₁,
        Equiv.swap_apply_of_ne_of_ne hne.2.1 hne.2.2.1, Equiv.swap_apply_left,
        Equiv.swap_apply_of_ne_of_ne hne.1.symm hne.2.2.2.1,
        Equiv.swap_apply_of_ne_of_ne hne.1 hne.2.2.1]
      simp [exampleTableau, exC00, exC01]
    · simp only [placeAct_apply, exampleTableau', τ₃, Perm.mul_apply, τ₂, τ₁,
        Equiv.swap_apply_of_ne_of_ne hne.2.2.2.1 hne.2.2.2.2.1, Equiv.swap_apply_right,
        Equiv.swap_apply_left]
      simp [exampleTableau, exC10, exC11]
    · simp only [placeAct_apply, exampleTableau', τ₃, Perm.mul_apply, τ₂, τ₁,
        Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne hne.2.2.1.symm hne.2.2.2.2.1.symm,
        Equiv.swap_apply_of_ne_of_ne hne.2.2.1.symm hne.2.2.2.2.2.symm,
        Equiv.swap_apply_of_ne_of_ne hne.2.2.2.1.symm hne.2.2.2.2.2]
      simp [exampleTableau, exC10, exC11]
    · simp only [placeAct_apply, exampleTableau', τ₃, Perm.mul_apply, τ₂, τ₁,
        Equiv.swap_apply_right, Equiv.swap_apply_of_ne_of_ne hne.2.1.symm hne.2.2.2.1.symm]
      simp [exampleTableau, exC00, exC01]
  have hc4 : colTabloid b (placeAct exampleTableau' τ₃) = -colTabloid b exampleTableau := by
    rw [hτ₃_eq, colTabloid_placeAct_of_mem_CPP b exampleTableau hswap1_cpp,
      Perm.sign_swap hne.2.2.2.2.1, Units.val_neg, Units.val_one, neg_one_zsmul]
  rw [hc1, hc2, hc3, hc4, zero_add, zero_add]
  rw [neg_smul, show (2 : R) = 1 + 1 from one_add_one_eq_two.symm, add_smul, one_smul, neg_add]

/-- Explicit formula for the `(2, 2)` dual Garnir relation:
`R^⊥_{(t, A, B)} = 2 • rsym(t) + rsym(t')`. -/
theorem example_dualGarnirRel_eq {R : Type} [CommRing R] {V : Type*} [AddCommGroup V]
    [Module R V] (b : Module.Basis (Fin 2) R V) :
    dualGarnirRel b exampleTableau exampleA exampleB =
      (2 : R) • rsym b exampleTableau + rsym b exampleTableau' := by
  rw [dualGarnirRel_eq_sum_of_isRowEquivRepSet b exampleTableau (Nat.zero_lt_one)
      exampleA_subset exampleB_subset example_repSet,
    Finset.sum_pair example_t_ne_t', example_coeff_t, example_coeff_t']
  simp

/-- The `(2, 2)` dual Garnir relation lies in `ker(wedgeMap)`. -/
theorem example_wedgeMap_dualGarnirRel {R : Type} [CommRing R] {V : Type*} [AddCommGroup V]
    [Module R V] (b : Module.Basis (Fin 2) R V) :
    wedgeMap R exampleShape V (dualGarnirRel b exampleTableau exampleA exampleB) = 0 := by
  rw [example_dualGarnirRel_eq, map_add, map_smul, ← copolytabloid_def, ← copolytabloid_def,
    example_copolytabloid_t, example_copolytabloid_t', neg_smul, add_neg_cancel]

/-- On `exampleShape`, the naive unweighted left-coset sum `rsym(t) + 2 • rsym(t')` maps under
`wedgeMap` to `-(3 : R) • colTabloid b t`, which is nonzero whenever `(3 : R) ≠ 0`. -/
theorem example_naive_leftCoset_nonzero {R : Type} [CommRing R] {V : Type*} [AddCommGroup V]
    [Module R V] (b : Module.Basis (Fin 2) R V) :
    wedgeMap R exampleShape V (rsym b exampleTableau + (2 : R) • rsym b exampleTableau') =
      -(3 : R) • colTabloid b exampleTableau ∧
    ((3 : R) ≠ 0 →
      wedgeMap R exampleShape V
        (rsym b exampleTableau + (2 : R) • rsym b exampleTableau') ≠ 0) := by
  have hcalc :
      wedgeMap R exampleShape V (rsym b exampleTableau + (2 : R) • rsym b exampleTableau') =
        -(3 : R) • colTabloid b exampleTableau := by
    rw [map_add, map_smul, ← copolytabloid_def, ← copolytabloid_def,
      example_copolytabloid_t, example_copolytabloid_t', smul_smul]
    calc colTabloid b exampleTableau + ((2 : R) * -(2 : R)) • colTabloid b exampleTableau
        = (1 : R) • colTabloid b exampleTableau + (-(4 : R)) • colTabloid b exampleTableau := by
          rw [one_smul]; congr 1; ring_nf
      _ = ((1 : R) + -(4 : R)) • colTabloid b exampleTableau := (add_smul _ _ _).symm
      _ = -(3 : R) • colTabloid b exampleTableau := by congr 1; ring
  refine ⟨hcalc, fun h3 hzero ↦ ?_⟩
  rw [hcalc] at hzero
  have ht_csyt : IsColStandard exampleTableau := by
    rw [isColStandard_iff]; intro c₁ c₂ hcol hlt
    rcases exampleShape_cell_cases c₁ with rfl | rfl | rfl | rfl <;>
      rcases exampleShape_cell_cases c₂ with rfl | rfl | rfl | rfl <;>
      simp_all [exampleTableau, exC00, exC01, exC10, exC11]
  have hcoord := congrArg
    (fun x ↦ (colTabloidBasis b exampleShape).repr x ⟨exampleTableau, ht_csyt⟩) hzero
  rw [← colTabloidBasis_apply b exampleShape ⟨exampleTableau, ht_csyt⟩, map_smul,
    Module.Basis.repr_self, map_zero, Finsupp.smul_apply, Finsupp.single_eq_same,
    Finsupp.zero_apply, smul_eq_mul, mul_one, neg_eq_zero] at hcoord
  exact h3 hcoord

end ExampleAndRemark

end Papers.arxiv_2508_14788
