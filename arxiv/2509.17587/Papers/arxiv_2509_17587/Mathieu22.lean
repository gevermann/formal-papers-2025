module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Saveliy V. Skresanov, "On finite groups
   with exactly one noncommutator", arXiv:2509.17587 (v1), https://arxiv.org/abs/2509.17587.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.GroupTheory.Perm.List
public import Mathlib.GroupTheory.SpecificGroups.Alternating
public import TauCeti.GroupTheory.Perm.WreathProduct.Basic
public import TauCeti.GroupTheory.SpecificGroups.CFSG.BasicProperties.Sporadic.Mathieu.Eleven

import Mathlib.GroupTheory.GroupAction.Quotient
import Mathlib.GroupTheory.Index

/-!
# The Mathieu group `M₁₁` acting on 22 points and the degree-44 generators

This module builds the concrete permutation representation of `M₁₁` on `Fin 22` (`M22`) and the
four generators `g1Perm`, `g2Perm`, `g3Perm`, `g4Perm` of the degree-44 permutation group
`G_perm44` from Section 2 of Skresanov's paper. It establishes:

* block structure of `g1Perm`–`g4Perm` via `blockEquiv : Fin 22 × Bool ≃ Fin 44` and membership
  in the imprimitive wreath product `Sym(Bool) ≀ Sym(Fin 22)`;
* an explicit isomorphism `m22EquivM11 : M22 ≃* TauCeti.Sporadic.M11`, order `7920`, and
  simplicity of `M22`;
* block projection `proj11Hom : M22 →* Equiv.Perm (Fin 11)` into `alternatingGroup (Fin 11)`;
* transitivity of `M22` on `Fin 22` and `stab0EquivA6`
  (`stabilizer M22 0 ≃* alternatingGroup (Fin 6)`) via a 6-set system `B0`–`B5`;
* sharp 4-transitivity of `M22` on `Fin 11` via `lookupM11`, plus the order-8 element `g8Elem`.
-/

public section

namespace Papers.arxiv_2509_17587

/-! ### Section 2 generators on `Fin 44` and wreath-product block structure -/

/-- First generator of `G_perm44` on `Fin 44`: `(1,2)(43,44)` shifted to 0-based indices. -/
def g1Perm : Equiv.Perm (Fin 44) :=
  List.formPerm [0, 1] * List.formPerm [42, 43]

/-- Unfolding equation for `g1Perm`. -/
theorem g1Perm_def : g1Perm = List.formPerm [0, 1] * List.formPerm [42, 43] := by
  rw [g1Perm]

/-- Second generator of `G_perm44` on `Fin 44`: `(1,2)(21,22)` shifted to 0-based indices. -/
def g2Perm : Equiv.Perm (Fin 44) :=
  List.formPerm [0, 1] * List.formPerm [20, 21]

/-- Unfolding equation for `g2Perm`. -/
theorem g2Perm_def : g2Perm = List.formPerm [0, 1] * List.formPerm [20, 21] := by
  rw [g2Perm]

/-- Third generator of `G_perm44` on `Fin 44`, corresponding to `m3Perm` on `Fin 22`. -/
def g3Perm : Equiv.Perm (Fin 44) :=
  List.formPerm [0, 38, 12, 42, 24] * List.formPerm [1, 39, 13, 43, 25] *
    List.formPerm [2, 36, 14, 40, 26] * List.formPerm [3, 37, 15, 41, 27] *
    List.formPerm [4, 34, 22, 16, 30] * List.formPerm [5, 35, 23, 17, 31] *
    List.formPerm [6, 32, 20, 18, 28] * List.formPerm [7, 33, 21, 19, 29]

/-- Unfolding equation for `g3Perm`. -/
theorem g3Perm_def :
    g3Perm =
      List.formPerm [0, 38, 12, 42, 24] * List.formPerm [1, 39, 13, 43, 25] *
        List.formPerm [2, 36, 14, 40, 26] * List.formPerm [3, 37, 15, 41, 27] *
        List.formPerm [4, 34, 22, 16, 30] * List.formPerm [5, 35, 23, 17, 31] *
        List.formPerm [6, 32, 20, 18, 28] * List.formPerm [7, 33, 21, 19, 29] := by
  rw [g3Perm]

/-- Fourth generator of `G_perm44` on `Fin 44`, corresponding to `m4Perm` on `Fin 22`. -/
def g4Perm : Equiv.Perm (Fin 44) :=
  List.formPerm [0, 22, 26, 10, 40] * List.formPerm [1, 23, 27, 11, 41] *
    List.formPerm [2, 21, 25, 9, 43, 3, 20, 24, 8, 42] *
    List.formPerm [4, 15, 19, 39, 31, 5, 14, 18, 38, 30] *
    List.formPerm [6, 12, 16, 36, 28] * List.formPerm [7, 13, 17, 37, 29]

/-- Unfolding equation for `g4Perm`. -/
theorem g4Perm_def :
    g4Perm =
      List.formPerm [0, 22, 26, 10, 40] * List.formPerm [1, 23, 27, 11, 41] *
        List.formPerm [2, 21, 25, 9, 43, 3, 20, 24, 8, 42] *
        List.formPerm [4, 15, 19, 39, 31, 5, 14, 18, 38, 30] *
        List.formPerm [6, 12, 16, 36, 28] * List.formPerm [7, 13, 17, 37, 29] := by
  rw [g4Perm]

private def g1Table : Equiv.Perm (Fin 44) where
  toFun := ![1, 0, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21,
    22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 43, 42]
  invFun := ![1, 0, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21,
    22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 43, 42]
  left_inv := by decide
  right_inv := by decide

private def g2Table : Equiv.Perm (Fin 44) where
  toFun := ![1, 0, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 21, 20,
    22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43]
  invFun := ![1, 0, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 21, 20,
    22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43]
  left_inv := by decide
  right_inv := by decide

private def g3Table : Equiv.Perm (Fin 44) where
  toFun := ![38, 39, 36, 37, 34, 35, 32, 33, 8, 9, 10, 11, 42, 43, 40, 41, 30, 31, 28, 29,
    18, 19, 16, 17, 0, 1, 2, 3, 6, 7, 4, 5, 20, 21, 22, 23, 14, 15, 12, 13, 26, 27, 24, 25]
  invFun := ![24, 25, 26, 27, 30, 31, 28, 29, 8, 9, 10, 11, 38, 39, 36, 37, 22, 23, 20, 21,
    32, 33, 34, 35, 42, 43, 40, 41, 18, 19, 16, 17, 6, 7, 4, 5, 2, 3, 0, 1, 14, 15, 12, 13]
  left_inv := by decide
  right_inv := by decide

private def g4Table : Equiv.Perm (Fin 44) where
  toFun := ![22, 23, 21, 20, 15, 14, 12, 13, 42, 43, 40, 41, 16, 17, 18, 19, 36, 37, 38, 39,
    24, 25, 26, 27, 8, 9, 10, 11, 6, 7, 4, 5, 32, 33, 34, 35, 28, 29, 30, 31, 0, 1, 2, 3]
  invFun := ![40, 41, 42, 43, 30, 31, 28, 29, 24, 25, 26, 27, 6, 7, 5, 4, 12, 13, 14, 15, 3,
    2, 0, 1, 20, 21, 22, 23, 36, 37, 38, 39, 32, 33, 34, 35, 16, 17, 18, 19, 10, 11, 8, 9]
  left_inv := by decide
  right_inv := by decide

private theorem g1Table_eq : g1Table = g1Perm := by decide +kernel
private theorem g2Table_eq : g2Table = g2Perm := by decide +kernel
private theorem g3Table_eq : g3Table = g3Perm := by decide +kernel
private theorem g4Table_eq : g4Table = g4Perm := by decide +kernel

/-- Block decomposition `Fin 22 × Bool ≃ Fin 44` pairing `{2k, 2k + 1}`. -/
def blockEquiv : Fin 22 × Bool ≃ Fin 44 where
  toFun x := ⟨2 * x.1.1 + x.2.toNat, by cases x.2 <;> simp <;> omega⟩
  invFun i := (⟨i.1 / 2, by omega⟩, i.1 % 2 == 1)
  left_inv x := by
    rcases x with ⟨⟨k, hk⟩, b⟩
    cases b <;> ext <;> simp; omega
  right_inv i := by
    rcases i with ⟨i, hi⟩
    ext
    dsimp only
    rcases Nat.mod_two_eq_zero_or_one i with h | h <;> simp [h] <;> omega

@[simp]
theorem blockEquiv_apply (x : Fin 22 × Bool) :
    blockEquiv x = ⟨2 * x.1.1 + x.2.toNat, by cases x.2 <;> simp <;> omega⟩ := by
  rfl

@[simp]
theorem blockEquiv_symm_apply (i : Fin 44) :
    blockEquiv.symm i = (⟨i.1 / 2, by omega⟩, i.1 % 2 == 1) := by
  rfl

/-- The degree-44 permutation group generated by `g1Perm`, `g2Perm`, `g3Perm`, and `g4Perm`. -/
def G_perm44 : Subgroup (Equiv.Perm (Fin 44)) :=
  Subgroup.closure {g1Perm, g2Perm, g3Perm, g4Perm}

/-- Unfolding equation for `G_perm44`. -/
theorem G_perm44_def :
    G_perm44 = Subgroup.closure {g1Perm, g2Perm, g3Perm, g4Perm} := by
  rw [G_perm44]

theorem g1Perm_mem_G_perm44 : g1Perm ∈ G_perm44 :=
  Subgroup.subset_closure (by simp)

theorem g2Perm_mem_G_perm44 : g2Perm ∈ G_perm44 :=
  Subgroup.subset_closure (by simp)

theorem g3Perm_mem_G_perm44 : g3Perm ∈ G_perm44 :=
  Subgroup.subset_closure (by simp)

theorem g4Perm_mem_G_perm44 : g4Perm ∈ G_perm44 :=
  Subgroup.subset_closure (by simp)

/-- Conjugating `g1Perm` by `blockEquiv` lands in the imprimitive wreath product. -/
theorem g1Perm_mem_range_imprimitiveToPerm :
    blockEquiv.symm.permCongr g1Perm ∈
      (TauCeti.WreathProduct.imprimitiveToPerm (Equiv.Perm Bool) (Fin 22) Bool).range := by
  rw [TauCeti.WreathProduct.mem_range_imprimitiveToPerm_bool_iff, ← g1Table_eq]
  intro x
  simp only [Equiv.permCongr_apply, Equiv.symm_symm]
  revert x
  decide +kernel

/-- Conjugating `g2Perm` by `blockEquiv` lands in the imprimitive wreath product. -/
theorem g2Perm_mem_range_imprimitiveToPerm :
    blockEquiv.symm.permCongr g2Perm ∈
      (TauCeti.WreathProduct.imprimitiveToPerm (Equiv.Perm Bool) (Fin 22) Bool).range := by
  rw [TauCeti.WreathProduct.mem_range_imprimitiveToPerm_bool_iff, ← g2Table_eq]
  intro x
  simp only [Equiv.permCongr_apply, Equiv.symm_symm]
  revert x
  decide +kernel

/-- Conjugating `g3Perm` by `blockEquiv` lands in the imprimitive wreath product. -/
theorem g3Perm_mem_range_imprimitiveToPerm :
    blockEquiv.symm.permCongr g3Perm ∈
      (TauCeti.WreathProduct.imprimitiveToPerm (Equiv.Perm Bool) (Fin 22) Bool).range := by
  rw [TauCeti.WreathProduct.mem_range_imprimitiveToPerm_bool_iff, ← g3Table_eq]
  intro x
  simp only [Equiv.permCongr_apply, Equiv.symm_symm]
  revert x
  decide +kernel

/-- Conjugating `g4Perm` by `blockEquiv` lands in the imprimitive wreath product. -/
theorem g4Perm_mem_range_imprimitiveToPerm :
    blockEquiv.symm.permCongr g4Perm ∈
      (TauCeti.WreathProduct.imprimitiveToPerm (Equiv.Perm Bool) (Fin 22) Bool).range := by
  rw [TauCeti.WreathProduct.mem_range_imprimitiveToPerm_bool_iff, ← g4Table_eq]
  intro x
  simp only [Equiv.permCongr_apply, Equiv.symm_symm]
  revert x
  decide +kernel

/-- Every element of `G_perm44` preserves the 22 two-element blocks `{2k, 2k + 1}`. -/
theorem mem_range_imprimitiveToPerm_of_mem_G_perm44 {g : Equiv.Perm (Fin 44)}
    (hg : g ∈ G_perm44) :
    blockEquiv.symm.permCongr g ∈
      (TauCeti.WreathProduct.imprimitiveToPerm (Equiv.Perm Bool) (Fin 22) Bool).range := by
  have hle :
      G_perm44 ≤
        (TauCeti.WreathProduct.imprimitiveToPerm (Equiv.Perm Bool) (Fin 22) Bool).range.comap
          blockEquiv.symm.permCongrHom.toMonoidHom := by
    rw [G_perm44_def, Subgroup.closure_le]
    rintro σ (rfl | rfl | rfl | rfl)
    · exact g1Perm_mem_range_imprimitiveToPerm
    · exact g2Perm_mem_range_imprimitiveToPerm
    · exact g3Perm_mem_range_imprimitiveToPerm
    · exact g4Perm_mem_range_imprimitiveToPerm
  exact hle hg

/-! ### Action of `M₁₁` on `Fin 22` (`M22`) and `Fin 11` (`proj11Hom`) -/

/-- The permutation `m3Perm` on `Fin 22` induced by `g3Perm` on the 22 two-element blocks. -/
def m3Perm : Equiv.Perm (Fin 22) where
  toFun := ![19, 18, 17, 16, 4, 5, 21, 20, 15, 14, 9, 8, 0, 1, 3, 2, 10, 11, 7, 6, 13, 12]
  invFun := ![12, 13, 15, 14, 4, 5, 19, 18, 11, 10, 16, 17, 21, 20, 9, 8, 3, 2, 1, 0, 7, 6]
  left_inv := by decide
  right_inv := by decide

/-- Unfolding equation for `m3Perm`. -/
theorem m3Perm_def :
    m3Perm =
      ⟨![19, 18, 17, 16, 4, 5, 21, 20, 15, 14, 9, 8, 0, 1, 3, 2, 10, 11, 7, 6, 13, 12],
       ![12, 13, 15, 14, 4, 5, 19, 18, 11, 10, 16, 17, 21, 20, 9, 8, 3, 2, 1, 0, 7, 6],
       by decide, by decide⟩ := by
  rfl

/-- The permutation `m4Perm` on `Fin 22` induced by `g4Perm` on the 22 two-element blocks. -/
def m4Perm : Equiv.Perm (Fin 22) where
  toFun := ![11, 10, 7, 6, 21, 20, 8, 9, 18, 19, 12, 13, 4, 5, 3, 2, 16, 17, 14, 15, 0, 1]
  invFun := ![20, 21, 15, 14, 12, 13, 3, 2, 6, 7, 1, 0, 10, 11, 18, 19, 16, 17, 8, 9, 5, 4]
  left_inv := by decide
  right_inv := by decide

/-- Unfolding equation for `m4Perm`. -/
theorem m4Perm_def :
    m4Perm =
      ⟨![11, 10, 7, 6, 21, 20, 8, 9, 18, 19, 12, 13, 4, 5, 3, 2, 16, 17, 14, 15, 0, 1],
       ![20, 21, 15, 14, 12, 13, 3, 2, 6, 7, 1, 0, 10, 11, 18, 19, 16, 17, 8, 9, 5, 4],
       by decide, by decide⟩ := by
  rfl

@[simp]
theorem m3Perm_apply (k : Fin 22) :
    m3Perm k =
      ![19, 18, 17, 16, 4, 5, 21, 20, 15, 14, 9, 8, 0, 1, 3, 2, 10, 11, 7, 6, 13, 12] k := by
  rfl

@[simp]
theorem m4Perm_apply (k : Fin 22) :
    m4Perm k =
      ![11, 10, 7, 6, 21, 20, 8, 9, 18, 19, 12, 13, 4, 5, 3, 2, 16, 17, 14, 15, 0, 1] k := by
  rfl

theorem blockEquiv_symm_g1Perm_fst (x : Fin 22 × Bool) :
    (blockEquiv.symm (g1Perm (blockEquiv x))).1 = x.1 := by
  rw [← g1Table_eq]
  revert x
  decide +kernel

theorem blockEquiv_symm_g2Perm_fst (x : Fin 22 × Bool) :
    (blockEquiv.symm (g2Perm (blockEquiv x))).1 = x.1 := by
  rw [← g2Table_eq]
  revert x
  decide +kernel

theorem blockEquiv_symm_g3Perm_fst (x : Fin 22 × Bool) :
    (blockEquiv.symm (g3Perm (blockEquiv x))).1 = m3Perm x.1 := by
  rw [← g3Table_eq]
  revert x
  decide +kernel

theorem blockEquiv_symm_g4Perm_fst (x : Fin 22 × Bool) :
    (blockEquiv.symm (g4Perm (blockEquiv x))).1 = m4Perm x.1 := by
  rw [← g4Table_eq]
  revert x
  decide +kernel

theorem blockEquiv_symm_g1Perm_snd (x : Fin 22 × Bool) :
    (blockEquiv.symm (g1Perm (blockEquiv x))).2 =
      if x.1 = 0 ∨ x.1 = 21 then !x.2 else x.2 := by
  rw [← g1Table_eq]
  revert x
  decide +kernel

theorem blockEquiv_symm_g2Perm_snd (x : Fin 22 × Bool) :
    (blockEquiv.symm (g2Perm (blockEquiv x))).2 =
      if x.1 = 0 ∨ x.1 = 10 then !x.2 else x.2 := by
  rw [← g2Table_eq]
  revert x
  decide +kernel

theorem blockEquiv_symm_g3Perm_snd (x : Fin 22 × Bool) :
    (blockEquiv.symm (g3Perm (blockEquiv x))).2 = x.2 := by
  rw [← g3Table_eq]
  revert x
  decide +kernel

theorem blockEquiv_symm_g4Perm_snd (x : Fin 22 × Bool) :
    (blockEquiv.symm (g4Perm (blockEquiv x))).2 =
      if x.1 = 1 ∨ x.1 = 2 then !x.2 else x.2 := by
  rw [← g4Table_eq]
  revert x
  decide +kernel

/-- The Mathieu group `M₁₁` acting transitively on 22 points (`Fin 22`). -/
def M22 : Subgroup (Equiv.Perm (Fin 22)) :=
  Subgroup.closure {m3Perm, m4Perm}

/-- Unfolding equation for `M22`. -/
theorem M22_def : M22 = Subgroup.closure {m3Perm, m4Perm} := by
  rw [M22]

/-- The first generator `m3Perm` viewed in `M22`. -/
def m3Elem : M22 := ⟨m3Perm, Subgroup.subset_closure (by simp)⟩

/-- The second generator `m4Perm` viewed in `M22`. -/
def m4Elem : M22 := ⟨m4Perm, Subgroup.subset_closure (by simp)⟩

@[simp]
theorem coe_m3Elem : (m3Elem : Equiv.Perm (Fin 22)) = m3Perm := by
  rfl

@[simp]
theorem coe_m4Elem : (m4Elem : Equiv.Perm (Fin 22)) = m4Perm := by
  rfl

theorem m3Perm_mem_M22 : m3Perm ∈ M22 := m3Elem.2

theorem m4Perm_mem_M22 : m4Perm ∈ M22 := m4Elem.2

theorem m3Elem_def : m3Elem = ⟨m3Perm, m3Perm_mem_M22⟩ := by rfl

theorem m4Elem_def : m4Elem = ⟨m4Perm, m4Perm_mem_M22⟩ := by rfl

/-- The elements `m3Elem` and `m4Elem` generate `M22`. -/
theorem closure_m3Elem_m4Elem_eq_top : Subgroup.closure {m3Elem, m4Elem} = ⊤ := by
  refine eq_top_iff.mpr ((Subgroup.closure_closure_coe_preimage (k := {m3Perm, m4Perm})).ge.trans
    ((Subgroup.closure_le _).mpr ?_))
  rintro ⟨x, hx⟩ (rfl | rfl : x = m3Perm ∨ x = m4Perm)
  · exact Subgroup.subset_closure (Or.inl (Subtype.ext rfl))
  · exact Subgroup.subset_closure (Or.inr (Subtype.ext rfl))

private def charToM22 : Char → M22
  | 'a' => m3Elem
  | 'A' => m3Elem⁻¹
  | 'b' => m4Elem
  | 'B' => m4Elem⁻¹
  | _ => 1

/-- Evaluate a word over `{a, A, b, B}` left-to-right in `M22`, where `A = a⁻¹`, `B = b⁻¹`. -/
def wordToM22 (w : String) : M22 :=
  (w.toList.map charToM22).prod

theorem wordToM22_def (w : String) :
    wordToM22 w = (w.toList.map fun c ↦ match c with
      | 'a' => m3Elem
      | 'A' => m3Elem⁻¹
      | 'b' => m4Elem
      | 'B' => m4Elem⁻¹
      | _ => 1).prod := by
  rfl

@[simp]
theorem wordToM22_empty : wordToM22 "" = 1 := by
  simp [wordToM22]

theorem wordToM22_append (u v : String) :
    wordToM22 (u ++ v) = wordToM22 u * wordToM22 v := by
  simp [wordToM22, String.toList_append, List.map_append, List.prod_append]

/-- Every element of `M22` preserves the partition of `Fin 22` into 11 pairs `{2k, 2k + 1}`. -/
theorem mem_M22_block_div_two_iff (m : M22) {x y : Fin 22} (hxy : x.1 / 2 = y.1 / 2) :
    (m.1 x).1 / 2 = (m.1 y).1 / 2 := by
  let P (p : Equiv.Perm (Fin 22)) : Prop :=
    ∀ a b : Fin 22, a.1 / 2 = b.1 / 2 → (p a).1 / 2 = (p b).1 / 2
  have hP : P m.1 := by
    refine Subgroup.closure_induction (k := {m3Perm, m4Perm}) (p := fun p _ ↦ P p)
      ?_ ?_ ?_ ?_ m.2
    · rintro p (rfl | rfl)
      · decide +kernel
      · decide +kernel
    · intro a b hab
      exact hab
    · intro p q _ _ hp hq a b hab
      exact hp _ _ (hq _ _ hab)
    · intro p _ hp a b hab
      by_cases hax : a = b
      · subst hax; rfl
      have hf : Function.Injective (fun k : Fin 11 ↦ (⟨(p ⟨2 * k.1, by omega⟩).1 / 2,
          by omega⟩ : Fin 11)) := by
        intro k₁ k₂ hk
        by_contra hne
        have h1 : (p ⟨2 * k₁.1, by omega⟩).1 / 2 = (p ⟨2 * k₂.1, by omega⟩).1 / 2 :=
          congrArg Fin.val hk
        have h2 : (p ⟨2 * k₁.1 + 1, by omega⟩).1 / 2 = (p ⟨2 * k₁.1, by omega⟩).1 / 2 :=
          hp _ _ (by simp; omega)
        have ha : (p ⟨2 * k₁.1, by omega⟩).1 = (p ⟨2 * k₁.1 + 1, by omega⟩).1 ∨
            (p ⟨2 * k₁.1, by omega⟩).1 = (p ⟨2 * k₂.1, by omega⟩).1 ∨
            (p ⟨2 * k₁.1 + 1, by omega⟩).1 = (p ⟨2 * k₂.1, by omega⟩).1 := by
          omega
        rcases ha with h | h | h
        · have := p.injective (Fin.ext h); simp at this
        · have := p.injective (Fin.ext h); simp at this; apply hne; exact Fin.ext (by omega)
        · have := p.injective (Fin.ext h); simp at this; apply hne; exact Fin.ext (by omega)
      have hbij := (Finite.injective_iff_bijective.mp hf).2
      obtain ⟨k, hk⟩ := hbij ⟨a.1 / 2, by omega⟩
      have hka : (p ⟨2 * k.1, by omega⟩).1 / 2 = a.1 / 2 := congrArg Fin.val hk
      have hkb : (p ⟨2 * k.1 + 1, by omega⟩).1 / 2 = a.1 / 2 := by
        rw [hp ⟨2 * k.1 + 1, by omega⟩ ⟨2 * k.1, by omega⟩ (by simp; omega), hka]
      have hmem (z : Fin 22) (hz : z.1 / 2 = a.1 / 2) : z = a ∨ z = b := by
        have : a.1 ≠ b.1 := fun heq ↦ hax (Fin.ext heq)
        rcases eq_or_ne z a with rfl | _
        · exact Or.inl rfl
        · exact Or.inr (Fin.ext (by omega))
      have h0 : p ⟨2 * k.1, by omega⟩ = a ∨ p ⟨2 * k.1, by omega⟩ = b :=
        hmem _ hka
      have h1 : p ⟨2 * k.1 + 1, by omega⟩ = a ∨ p ⟨2 * k.1 + 1, by omega⟩ = b :=
        hmem _ hkb
      have hne01 : p ⟨2 * k.1, by omega⟩ ≠ p ⟨2 * k.1 + 1, by omega⟩ := by
        intro heq; have := p.injective heq; simp at this
      have hpinv : (p⁻¹ a = ⟨2 * k.1, by omega⟩ ∨ p⁻¹ a = ⟨2 * k.1 + 1, by omega⟩) ∧
          (p⁻¹ b = ⟨2 * k.1, by omega⟩ ∨ p⁻¹ b = ⟨2 * k.1 + 1, by omega⟩) := by
        constructor
        · rcases h0 with h0a | h0b <;> rcases h1 with h1a | h1b
          · exact False.elim (hne01 (h0a.trans h1a.symm))
          · left; exact Equiv.Perm.inv_eq_iff_eq.mpr h0a.symm
          · right; exact Equiv.Perm.inv_eq_iff_eq.mpr h1a.symm
          · exact False.elim (hne01 (h0b.trans h1b.symm))
        · rcases h0 with h0a | h0b <;> rcases h1 with h1a | h1b
          · exact False.elim (hne01 (h0a.trans h1a.symm))
          · right; exact Equiv.Perm.inv_eq_iff_eq.mpr h1b.symm
          · left; exact Equiv.Perm.inv_eq_iff_eq.mpr h0b.symm
          · exact False.elim (hne01 (h0b.trans h1b.symm))
      rcases hpinv.1 with ha' | ha' <;> rcases hpinv.2 with hb' | hb' <;>
        simp [ha', hb']
      · omega
      · omega
  exact hP x y hxy

theorem mem_M22_block_div_two (m : M22) (k : Fin 11) (b : Bool) :
    (m.1 ⟨2 * k.1 + b.toNat, by cases b <;> simp <;> omega⟩).1 / 2 =
      (m.1 ⟨2 * k.1, by omega⟩).1 / 2 :=
  mem_M22_block_div_two_iff m (by cases b <;> simp; omega)

/-- Block projection `M22 →* Equiv.Perm (Fin 11)` onto the 11 two-element blocks `{2k, 2k+1}`. -/
def proj11Hom : M22 →* Equiv.Perm (Fin 11) where
  toFun m :=
    { toFun := fun k ↦ ⟨(m.1 ⟨2 * k.1, by omega⟩).1 / 2, by omega⟩
      invFun := fun k ↦ ⟨(m⁻¹.1 ⟨2 * k.1, by omega⟩).1 / 2, by omega⟩
      left_inv := fun k ↦ by
        ext
        dsimp only
        have h := mem_M22_block_div_two_iff m⁻¹
          (x := ⟨2 * ((m.1 ⟨2 * k.1, by omega⟩).1 / 2), by omega⟩)
          (y := m.1 ⟨2 * k.1, by omega⟩) (by simp)
        have hm : (m⁻¹).1 (m.1 ⟨2 * k.1, by omega⟩) = ⟨2 * k.1, by omega⟩ := by
          change (m⁻¹ * m).1 ⟨2 * k.1, by omega⟩ = ⟨2 * k.1, by omega⟩
          simp
        rw [hm] at h
        rw [h]
        simp
      right_inv := fun k ↦ by
        ext
        dsimp only
        have h := mem_M22_block_div_two_iff m
          (x := ⟨2 * ((m⁻¹.1 ⟨2 * k.1, by omega⟩).1 / 2), by omega⟩)
          (y := m⁻¹.1 ⟨2 * k.1, by omega⟩) (by simp)
        have hm : m.1 ((m⁻¹).1 ⟨2 * k.1, by omega⟩) = ⟨2 * k.1, by omega⟩ := by
          change (m * m⁻¹).1 ⟨2 * k.1, by omega⟩ = ⟨2 * k.1, by omega⟩
          simp
        rw [hm] at h
        rw [h]
        simp }
  map_one' := by
    ext k
    simp
  map_mul' m₁ m₂ := by
    ext k
    simp only [Subgroup.coe_mul, Equiv.Perm.mul_apply, Equiv.coe_fn_mk]
    exact mem_M22_block_div_two_iff m₁ (x := m₂.1 ⟨2 * k.1, by omega⟩)
      (y := ⟨2 * ((m₂.1 ⟨2 * k.1, by omega⟩).1 / 2), by omega⟩) (by simp)

@[simp]
theorem proj11Hom_apply (m : M22) (k : Fin 11) :
    proj11Hom m k = ⟨(m.1 ⟨2 * k.1, by omega⟩).1 / 2, by omega⟩ := by
  rfl

/-- First generator image of `TauCeti.Sporadic.m11Presentation` in `M22` (`"aab"`). -/
def paElem : M22 := m3Elem ^ 2 * m4Elem

/-- Second generator image of `TauCeti.Sporadic.m11Presentation` in `M22` (`"ABAABA"`). -/
def pbElem : M22 := m3Elem⁻¹ * m4Elem⁻¹ * m3Elem⁻¹ ^ 2 * m4Elem⁻¹ * m3Elem⁻¹

theorem paElem_def : paElem = m3Elem ^ 2 * m4Elem := by
  rw [paElem]

theorem pbElem_def :
    pbElem = m3Elem⁻¹ * m4Elem⁻¹ * m3Elem⁻¹ ^ 2 * m4Elem⁻¹ * m3Elem⁻¹ := by
  rw [pbElem]

theorem paElem_eq_wordToM22 : paElem = wordToM22 "aab" := by
  decide +kernel

theorem pbElem_eq_wordToM22 : pbElem = wordToM22 "ABAABA" := by
  decide +kernel

private def m11GenMap (i : Fin TauCeti.SporadicName.M11.presentation.generatorCount) : M22 :=
  if (i : ℕ) = 0 then paElem else pbElem

private theorem lift_m11GenMap_eq_one :
    ∀ t ∈ TauCeti.SporadicName.M11.presentation.transcribed,
      FreeGroup.lift m11GenMap t.toFreeGroup = 1 := by
  suffices key : ∀ P : TauCeti.GroupPresentation, P = TauCeti.Sporadic.m11Presentation →
      ∀ t ∈ P.transcribed,
        FreeGroup.lift (fun i : Fin P.generatorCount ↦ if (i : ℕ) = 0 then paElem else pbElem)
          t.toFreeGroup = 1 from
    key _ TauCeti.SporadicName.presentation_M11
  rintro P rfl
  simp only [TauCeti.Sporadic.m11Presentation_transcribed, List.mem_cons, List.not_mem_nil,
    or_false, forall_eq_or_imp, forall_eq, TauCeti.Relator.lift_toFreeGroup,
    TauCeti.Relator.eval_mul, TauCeti.Relator.eval_pow, TauCeti.Relator.eval_inv,
    TauCeti.Relator.eval_gen, one_ne_zero, ↓reduceIte]
  constructor <;> apply Subtype.ext <;> decide +kernel

private noncomputable def m11GroupToM22 : TauCeti.SporadicName.M11.Group →* M22 :=
  TauCeti.SporadicName.M11.presentation.homEquiv.symm ⟨m11GenMap, lift_m11GenMap_eq_one⟩

private theorem m3Elem_eq_papb :
    m3Elem = pbElem⁻¹ * paElem * pbElem⁻¹ * paElem * pbElem * paElem⁻¹ ^ 2 := by
  apply Subtype.ext
  decide +kernel

private theorem m4Elem_eq_papb :
    m4Elem = paElem⁻¹ ^ 2 * pbElem * paElem ^ 3 * pbElem⁻¹ * paElem⁻¹ := by
  apply Subtype.ext
  decide +kernel

private theorem m11GroupToM22_surjective : Function.Surjective m11GroupToM22 := by
  rw [← MonoidHom.range_eq_top, m11GroupToM22, TauCeti.GroupPresentation.range_homEquiv_symm]
  have hpa : paElem ∈ Subgroup.closure (Set.range m11GenMap) :=
    Subgroup.subset_closure ⟨⟨0, by simp⟩, rfl⟩
  have hpb : pbElem ∈ Subgroup.closure (Set.range m11GenMap) :=
    Subgroup.subset_closure ⟨⟨1, by simp⟩, rfl⟩
  have hm3 : m3Elem ∈ Subgroup.closure (Set.range m11GenMap) := by
    rw [m3Elem_eq_papb]
    exact mul_mem (mul_mem (mul_mem (mul_mem (mul_mem (inv_mem hpb) hpa) (inv_mem hpb)) hpa)
      hpb) (pow_mem (inv_mem hpa) 2)
  have hm4 : m4Elem ∈ Subgroup.closure (Set.range m11GenMap) := by
    rw [m4Elem_eq_papb]
    exact mul_mem (mul_mem (mul_mem (mul_mem (pow_mem (inv_mem hpa) 2) hpb) (pow_mem hpa 3))
      (inv_mem hpb)) (inv_mem hpa)
  refine eq_top_iff.mpr
    (closure_m3Elem_m4Elem_eq_top.symm.le.trans ((Subgroup.closure_le _).mpr ?_))
  rintro x (rfl | rfl)
  exacts [hm3, hm4]

private theorem m11GroupToM22_injective : Function.Injective m11GroupToM22 := by
  rw [← MonoidHom.ker_eq_bot_iff]
  rcases IsSimpleGroup.eq_bot_or_eq_top_of_normal m11GroupToM22.ker
      (G := TauCeti.SporadicName.M11.Group) with hbot | htop
  · exact hbot
  · have h0 : PresentedGroup.of (⟨0, by simp⟩ :
        Fin TauCeti.SporadicName.M11.presentation.generatorCount) ∈ m11GroupToM22.ker := by
      rw [htop]
      trivial
    rw [MonoidHom.mem_ker, m11GroupToM22, TauCeti.GroupPresentation.homEquiv_symm_apply_of] at h0
    have hne : paElem ≠ 1 := by decide +kernel
    exact (hne h0).elim

/-- Explicit isomorphism between `M22` and `TauCeti.Sporadic.M11`. -/
noncomputable def m22EquivM11 : M22 ≃* TauCeti.Sporadic.M11 :=
  (MulEquiv.ofBijective m11GroupToM22
    ⟨m11GroupToM22_injective, m11GroupToM22_surjective⟩).symm.trans
    TauCeti.Sporadic.M11.presentationEquiv

/-- The group `M22` has order `7920`. -/
theorem natCard_M22 : Nat.card M22 = 7920 :=
  (Nat.card_congr m22EquivM11.toEquiv).trans TauCeti.Sporadic.card_M11

/-- `M22` is finite. -/
instance instFiniteM22 : Finite M22 :=
  Equiv.finite_iff m22EquivM11.toEquiv |>.mpr inferInstance

/-- `M22` is a simple group. -/
instance instIsSimpleGroupM22 : IsSimpleGroup M22 :=
  m22EquivM11.isSimpleGroup

/-- The 11-block projection `proj11Hom` is injective. -/
theorem proj11Hom_injective : Function.Injective proj11Hom := by
  rw [← MonoidHom.ker_eq_bot_iff]
  rcases IsSimpleGroup.eq_bot_or_eq_top_of_normal proj11Hom.ker with hbot | htop
  · exact hbot
  · have hmem : m3Elem ∈ proj11Hom.ker := by rw [htop]; trivial
    rw [MonoidHom.mem_ker] at hmem
    have hne : proj11Hom m3Elem ≠ 1 := by decide +kernel
    exact (hne hmem).elim

/-- Every permutation in the image of `proj11Hom` is even (`∈ alternatingGroup (Fin 11)`). -/
theorem proj11Hom_mem_alternatingGroup (g : M22) :
    proj11Hom g ∈ alternatingGroup (Fin 11) := by
  have hm3_pow : m3Elem ^ 5 = 1 := by decide +kernel
  have hm4_pow : m4Elem ^ 5 = 1 := by decide +kernel
  have hsign5 (x : M22) (hx : x ^ 5 = 1) : proj11Hom x ∈ alternatingGroup (Fin 11) := by
    rw [Equiv.Perm.mem_alternatingGroup]
    have h1 : (Equiv.Perm.sign (proj11Hom x)) ^ 5 = 1 := by
      rw [← map_pow, ← map_pow, hx, map_one, map_one]
    rcases Int.units_eq_one_or (Equiv.Perm.sign (proj11Hom x)) with hs | hs
    · exact hs
    · rw [hs] at h1
      exfalso
      revert h1
      decide
  have hle : (⊤ : Subgroup M22) ≤ (alternatingGroup (Fin 11)).comap proj11Hom := by
    rw [← closure_m3Elem_m4Elem_eq_top, Subgroup.closure_le]
    rintro x (rfl | rfl)
    · exact hsign5 m3Elem hm3_pow
    · exact hsign5 m4Elem hm4_pow
  exact hle (by trivial)

/-! ### Transitivity on `Fin 22` and `Stab(0) ≃* alternatingGroup (Fin 6)` -/

private def coset22Word (i : Fin 22) : M22 :=
  match i.1 with
  | 0 => 1
  | 1 => wordToM22 "aaB"
  | 2 => wordToM22 "aba"
  | 3 => wordToM22 "Baa"
  | 4 => wordToM22 "bA"
  | 5 => wordToM22 "BB"
  | 6 => wordToM22 "aa"
  | 7 => wordToM22 "AB"
  | 8 => wordToM22 "ab"
  | 9 => wordToM22 "Ba"
  | 10 => wordToM22 "BA"
  | 11 => wordToM22 "b"
  | 12 => wordToM22 "A"
  | 13 => wordToM22 "aB"
  | 14 => wordToM22 "aBa"
  | 15 => wordToM22 "ba"
  | 16 => wordToM22 "ABA"
  | 17 => wordToM22 "Ab"
  | 18 => wordToM22 "AAB"
  | 19 => wordToM22 "a"
  | 20 => wordToM22 "B"
  | _ => wordToM22 "AA"

private theorem coset22Word_zero : coset22Word 0 = 1 := rfl

private theorem coset22Word_apply_zero (i : Fin 22) : (coset22Word i).1 0 = i := by
  revert i
  decide +kernel

/-- `M22` acts transitively on `Fin 22`. -/
instance instIsPretransitiveM22Fin22 : MulAction.IsPretransitive M22 (Fin 22) := by
  refine MulAction.IsPretransitive.of_orbit (x₀ := 0) fun i ↦ ?_
  exact ⟨coset22Word i, coset22Word_apply_zero i⟩

/-- First 10-element block preserved as a set by `MulAction.stabilizer M22 (0 : Fin 22)`. -/
def B0 : Finset (Fin 22) := {2, 4, 7, 8, 10, 12, 14, 16, 19, 20}

/-- Second 10-element block preserved as a set by `MulAction.stabilizer M22 (0 : Fin 22)`. -/
def B1 : Finset (Fin 22) := {2, 5, 6, 8, 11, 12, 15, 17, 19, 21}

/-- Third 10-element block preserved as a set by `MulAction.stabilizer M22 (0 : Fin 22)`. -/
def B2 : Finset (Fin 22) := {2, 5, 7, 9, 10, 13, 14, 17, 18, 21}

/-- Fourth 10-element block preserved as a set by `MulAction.stabilizer M22 (0 : Fin 22)`. -/
def B3 : Finset (Fin 22) := {3, 4, 6, 9, 10, 13, 15, 17, 19, 20}

/-- Fifth 10-element block preserved as a set by `MulAction.stabilizer M22 (0 : Fin 22)`. -/
def B4 : Finset (Fin 22) := {3, 4, 7, 9, 11, 12, 15, 16, 18, 21}

/-- Sixth 10-element block preserved as a set by `MulAction.stabilizer M22 (0 : Fin 22)`. -/
def B5 : Finset (Fin 22) := {3, 5, 6, 8, 11, 13, 14, 16, 18, 20}

theorem B0_def : B0 = {2, 4, 7, 8, 10, 12, 14, 16, 19, 20} := by rw [B0]
theorem B1_def : B1 = {2, 5, 6, 8, 11, 12, 15, 17, 19, 21} := by rw [B1]
theorem B2_def : B2 = {2, 5, 7, 9, 10, 13, 14, 17, 18, 21} := by rw [B2]
theorem B3_def : B3 = {3, 4, 6, 9, 10, 13, 15, 17, 19, 20} := by rw [B3]
theorem B4_def : B4 = {3, 4, 7, 9, 11, 12, 15, 16, 18, 21} := by rw [B4]
theorem B5_def : B5 = {3, 5, 6, 8, 11, 13, 14, 16, 18, 20} := by rw [B5]

/-- Indexed family of the 6 ten-element blocks `B0`–`B5` permuted by `Stab(0)`. -/
def BSet (j : Fin 6) : Finset (Fin 22) :=
  match j.1 with
  | 0 => B0
  | 1 => B1
  | 2 => B2
  | 3 => B3
  | 4 => B4
  | _ => B5

theorem BSet_def (j : Fin 6) :
    BSet j = match j.1 with | 0 => B0 | 1 => B1 | 2 => B2 | 3 => B3 | 4 => B4 | _ => B5 := by
  rfl

private theorem BSet_injective : Function.Injective BSet := by
  decide +kernel

/-- Any element of `M22` stabilizing `0` also fixes `1`. -/
theorem fix_one_of_mem_stabilizer_zero {h : M22}
    (hh : h ∈ MulAction.stabilizer M22 (0 : Fin 22)) : h • (1 : Fin 22) = 1 := by
  have h0 : h.1 0 = 0 := hh
  have hblock := mem_M22_block_div_two h 0 true
  have h1' : (⟨2 * (0 : Fin 11).1 + (true : Bool).toNat, by simp⟩ : Fin 22) = 1 := rfl
  have h0' : (⟨2 * (0 : Fin 11).1, by omega⟩ : Fin 22) = 0 := rfl
  rw [h1', h0', h0] at hblock
  have hlt : (h.1 1).1 < 2 := by simp at hblock; omega
  have hne : h.1 1 ≠ 0 := by
    rw [← h0]
    exact h.1.injective.ne (by decide)
  exact Fin.ext (by
    have hval : (h.1 1).1 ≠ 0 := fun heq ↦ hne (Fin.ext heq)
    change (h.1 1).1 = 1
    omega)

private def preservesBSetsCheck (p : Equiv.Perm (Fin 22)) : Bool :=
  (List.finRange 6).all fun j ↦
    (List.finRange 6).any fun k ↦
      decide ((BSet j).image p = BSet k)

private lemma preservesBSets_of_check {p : Equiv.Perm (Fin 22)}
    (hc : preservesBSetsCheck p = true) (j : Fin 6) :
    ∃ k : Fin 6, (BSet j).image p = BSet k := by
  simp only [preservesBSetsCheck, List.all_eq_true, List.any_eq_true, List.mem_finRange,
    decide_eq_true_eq, forall_true_left] at hc
  obtain ⟨k, -, hk⟩ := hc j
  exact ⟨k, hk⟩

private def stab0GoodSubgroup : Subgroup M22 where
  carrier :=
    { h : M22 | h • (0 : Fin 22) = 0 ∧ ∀ j : Fin 6, ∃ k : Fin 6, (BSet j).image h.1 = BSet k }
  one_mem' := ⟨one_smul M22 0, fun j ↦ ⟨j, by simp⟩⟩
  mul_mem' {a b} ha hb := by
    refine ⟨by rw [mul_smul, hb.1, ha.1], fun j ↦ ?_⟩
    obtain ⟨k₁, hk₁⟩ := hb.2 j
    obtain ⟨k₂, hk₂⟩ := ha.2 k₁
    refine ⟨k₂, ?_⟩
    rw [Subgroup.coe_mul, Equiv.Perm.coe_mul, ← Finset.image_image, hk₁, hk₂]
  inv_mem' {a} ha := by
    refine ⟨inv_smul_eq_iff.mpr ha.1.symm, fun k ↦ ?_⟩
    choose f hf using ha.2
    have hfinj : Function.Injective f := fun j₁ j₂ hjj ↦ by
      apply BSet_injective
      exact Finset.image_injective a.1.injective (by rw [hf j₁, hjj, ← hf j₂])
    have hfsurj := (Finite.injective_iff_bijective.mp hfinj).2
    obtain ⟨j, hj⟩ := hfsurj k
    refine ⟨j, ?_⟩
    rw [← hj, ← hf j, Finset.image_image]
    ext x
    simp

private theorem schreier_m3_preserves :
    ∀ i : Fin 22,
      preservesBSetsCheck ((coset22Word (m3Elem • i))⁻¹ * m3Elem * coset22Word i).1 = true := by
  decide +kernel

private theorem schreier_m4_preserves :
    ∀ i : Fin 22,
      preservesBSetsCheck ((coset22Word (m4Elem • i))⁻¹ * m4Elem * coset22Word i).1 = true := by
  decide +kernel

private theorem mem_stab0GoodSubgroup_of_mem_stabilizer {h : M22}
    (hh : h ∈ MulAction.stabilizer M22 (0 : Fin 22)) :
    h ∈ stab0GoodSubgroup := by
  let T : Subgroup M22 :=
    { carrier :=
        { g : M22 |
          ∀ i : Fin 22, (coset22Word (g • i))⁻¹ * g * coset22Word i ∈ stab0GoodSubgroup }
      one_mem' := fun i ↦ by
        simp only [one_smul, mul_one, inv_mul_cancel]
        exact stab0GoodSubgroup.one_mem
      mul_mem' := fun {a b} ha hb i ↦ by
        have h1 : (coset22Word ((a * b) • i))⁻¹ * (a * b) * coset22Word i =
            ((coset22Word (a • (b • i)))⁻¹ * a * coset22Word (b • i)) *
              ((coset22Word (b • i))⁻¹ * b * coset22Word i) := by
          rw [mul_smul]
          group
        rw [h1]
        exact stab0GoodSubgroup.mul_mem (ha (b • i)) (hb i)
      inv_mem' := fun {a} ha i ↦ by
        let j := a⁻¹ • i
        have hij : a • j = i := by simp [j]
        have h1 : (coset22Word (a⁻¹ • i))⁻¹ * a⁻¹ * coset22Word i =
            ((coset22Word (a • j))⁻¹ * a * coset22Word j)⁻¹ := by
          simp only [j, hij, mul_inv_rev, inv_inv, mul_assoc]
        rw [h1]
        exact stab0GoodSubgroup.inv_mem (ha j) }
  have hT : (⊤ : Subgroup M22) ≤ T := by
    rw [← closure_m3Elem_m4Elem_eq_top, Subgroup.closure_le]
    rintro g (rfl | rfl) i
    · refine ⟨?_, preservesBSets_of_check (schreier_m3_preserves i)⟩
      change ((coset22Word (m3Elem • i))⁻¹ * m3Elem * coset22Word i).1 0 = 0
      simp only [Subgroup.coe_mul, Subgroup.coe_inv, Equiv.Perm.mul_apply,
        Subgroup.smul_def, Equiv.Perm.smul_def]
      rw [coset22Word_apply_zero i]
      have hcm := coset22Word_apply_zero (m3Elem.1 i)
      conv_lhs => arg 2; rw [← hcm]
      exact (coset22Word (m3Elem.1 i)).1.symm_apply_apply 0
    · refine ⟨?_, preservesBSets_of_check (schreier_m4_preserves i)⟩
      change ((coset22Word (m4Elem • i))⁻¹ * m4Elem * coset22Word i).1 0 = 0
      simp only [Subgroup.coe_mul, Subgroup.coe_inv, Equiv.Perm.mul_apply,
        Subgroup.smul_def, Equiv.Perm.smul_def]
      rw [coset22Word_apply_zero i]
      have hcm := coset22Word_apply_zero (m4Elem.1 i)
      conv_lhs => arg 2; rw [← hcm]
      exact (coset22Word (m4Elem.1 i)).1.symm_apply_apply 0
  have h0 : (coset22Word (h • 0))⁻¹ * h * coset22Word 0 ∈ stab0GoodSubgroup := hT (by trivial) 0
  have hh0 : h • (0 : Fin 22) = 0 := hh
  simpa [hh0, coset22Word_zero] using h0

private noncomputable def stab0ToPerm6Fun (h : MulAction.stabilizer M22 (0 : Fin 22)) :
    Equiv.Perm (Fin 6) :=
  Equiv.ofBijective
    (fun j ↦ Classical.choose ((mem_stab0GoodSubgroup_of_mem_stabilizer h.2).2 j))
    (by
      have hinj : Function.Injective
          (fun j ↦ Classical.choose ((mem_stab0GoodSubgroup_of_mem_stabilizer h.2).2 j)) := by
        intro j₁ j₂ heq
        dsimp only at heq
        apply BSet_injective
        have h1 := Classical.choose_spec ((mem_stab0GoodSubgroup_of_mem_stabilizer h.2).2 j₁)
        have h2 := Classical.choose_spec ((mem_stab0GoodSubgroup_of_mem_stabilizer h.2).2 j₂)
        exact Finset.image_injective h.1.1.injective (by rw [h1, heq, ← h2])
      exact Finite.injective_iff_bijective.mp hinj)

private lemma BSet_image_stab0ToPerm6Fun (h : MulAction.stabilizer M22 (0 : Fin 22)) (j : Fin 6) :
    (BSet j).image h.1.1 = BSet (stab0ToPerm6Fun h j) :=
  Classical.choose_spec ((mem_stab0GoodSubgroup_of_mem_stabilizer h.2).2 j)

private noncomputable def stab0ToPerm6Hom :
    MulAction.stabilizer M22 (0 : Fin 22) →* Equiv.Perm (Fin 6) where
  toFun := stab0ToPerm6Fun
  map_one' := Equiv.Perm.ext fun j ↦ BSet_injective <| by
    simpa using (BSet_image_stab0ToPerm6Fun 1 j).symm
  map_mul' a b := Equiv.Perm.ext fun j ↦ BSet_injective <| by
    have h1 := BSet_image_stab0ToPerm6Fun (a * b) j
    have h2 := BSet_image_stab0ToPerm6Fun b j
    have h3 := BSet_image_stab0ToPerm6Fun a (stab0ToPerm6Fun b j)
    rw [Equiv.Perm.mul_apply, ← h1, ← h3, ← h2, Finset.image_image]
    rfl

private theorem BSet_separates :
    ∀ x y : Fin 22, 2 ≤ x.1 → 2 ≤ y.1 → (∀ j : Fin 6, x ∈ BSet j ↔ y ∈ BSet j) → x = y := by
  decide +kernel

private theorem stab0ToPerm6Hom_injective : Function.Injective stab0ToPerm6Hom := by
  rw [← MonoidHom.ker_eq_bot_iff, eq_bot_iff]
  rintro h hh
  rw [MonoidHom.mem_ker] at hh
  apply Subgroup.mem_bot.mpr
  apply Subtype.ext
  apply Subtype.ext
  refine Equiv.Perm.ext fun x ↦ ?_
  change h.1.1 x = x
  by_cases hx0 : x = 0
  · subst hx0; exact h.2
  · by_cases hx1 : x = 1
    · subst hx1; exact fix_one_of_mem_stabilizer_zero h.2
    · have h0 : h.1.1 0 = 0 := h.2
      have h1 : h.1.1 1 = 1 := fix_one_of_mem_stabilizer_zero h.2
      have hx_ge : 2 ≤ x.1 := by
        have hx0' : x.1 ≠ 0 := fun e ↦ hx0 (Fin.ext e)
        have hx1' : x.1 ≠ 1 := fun e ↦ hx1 (Fin.ext e)
        omega
      have hy_ge : 2 ≤ (h.1.1 x).1 := by
        have hy0 : h.1.1 x ≠ 0 := fun e ↦ hx0 (h.1.1.injective (e.trans h0.symm))
        have hy1 : h.1.1 x ≠ 1 := fun e ↦ hx1 (h.1.1.injective (e.trans h1.symm))
        have hy0' : (h.1.1 x).1 ≠ 0 := fun e ↦ hy0 (Fin.ext e)
        have hy1' : (h.1.1 x).1 ≠ 1 := fun e ↦ hy1 (Fin.ext e)
        omega
      have hmem : ∀ j : Fin 6, h.1.1 x ∈ BSet j ↔ x ∈ BSet j := fun j ↦ by
        have himg : (BSet j).image h.1.1 = BSet j := by
          have h' := BSet_image_stab0ToPerm6Fun h j
          change (BSet j).image h.1.1 = BSet (stab0ToPerm6Hom h j) at h'
          simpa [hh] using h'
        constructor
        · intro hx
          rw [← himg, Finset.mem_image] at hx
          obtain ⟨y, hy, hyx⟩ := hx
          rwa [← h.1.1.injective hyx]
        · intro hx
          rw [← himg]
          exact Finset.mem_image_of_mem _ hx
      exact BSet_separates _ _ hy_ge hx_ge hmem

/-- Order of `MulAction.stabilizer M22 (0 : Fin 22)` is `360`. -/
theorem natCard_stabilizer_zero :
    Nat.card (MulAction.stabilizer M22 (0 : Fin 22)) = 360 := by
  have horb : Nat.card (MulAction.orbit M22 (0 : Fin 22)) = 22 := by
    rw [MulAction.orbit_eq_univ, Nat.card_coe_set_eq, Set.ncard_univ, Nat.card_fin]
  have hmul : Nat.card (MulAction.orbit M22 (0 : Fin 22)) *
      Nat.card (MulAction.stabilizer M22 (0 : Fin 22)) = Nat.card M22 := by
    rw [Nat.card_congr (MulAction.orbitEquivQuotientStabilizer M22 (0 : Fin 22)),
      ← Subgroup.index_eq_card, mul_comm, Subgroup.card_mul_index]
  rw [horb, natCard_M22] at hmul
  exact Nat.eq_of_mul_eq_mul_left (by decide : 0 < 22) (hmul.trans (by decide))

private theorem range_stab0ToPerm6Hom :
    stab0ToPerm6Hom.range = alternatingGroup (Fin 6) := by
  apply Equiv.Perm.eq_alternatingGroup_of_index_eq_two
  have e : MulAction.stabilizer M22 (0 : Fin 22) ≃* stab0ToPerm6Hom.range :=
    MulEquiv.ofBijective stab0ToPerm6Hom.rangeRestrict
      ⟨fun a b h ↦ stab0ToPerm6Hom_injective (congrArg Subtype.val h),
       stab0ToPerm6Hom.rangeRestrict_surjective⟩
  have hcard : Nat.card stab0ToPerm6Hom.range = 360 := by
    rw [← Nat.card_congr e.toEquiv, natCard_stabilizer_zero]
  have hidx := stab0ToPerm6Hom.range.card_mul_index
  rw [hcard, Nat.card_perm, Nat.card_fin] at hidx
  exact Nat.eq_of_mul_eq_mul_left (by decide : 0 < 360) (hidx.trans (by decide))

/-- Homomorphism from `MulAction.stabilizer M22 (0 : Fin 22)` onto `alternatingGroup (Fin 6)`. -/
noncomputable def stab0ToA6Hom :
    MulAction.stabilizer M22 (0 : Fin 22) →* alternatingGroup (Fin 6) :=
  (MulEquiv.subgroupCongr range_stab0ToPerm6Hom).toMonoidHom.comp stab0ToPerm6Hom.rangeRestrict

theorem stab0ToA6Hom_injective : Function.Injective stab0ToA6Hom := by
  intro a b hab
  apply stab0ToPerm6Hom_injective
  have := congrArg Subtype.val hab
  simpa [stab0ToA6Hom] using this

/-- The action of `stab0ToA6Hom h` on `Fin 6` tracks the induced permutation of `B0`–`B5`. -/
theorem stab0ToA6Hom_image_BSet (h : MulAction.stabilizer M22 (0 : Fin 22)) (j : Fin 6) :
    (BSet j).image h.1.1 = BSet ((stab0ToA6Hom h).1 j) :=
  BSet_image_stab0ToPerm6Fun h j

/-- Explicit isomorphism `MulAction.stabilizer M22 (0 : Fin 22) ≃* alternatingGroup (Fin 6)`. -/
noncomputable def stab0EquivA6 :
    MulAction.stabilizer M22 (0 : Fin 22) ≃* alternatingGroup (Fin 6) := by
  refine MulEquiv.ofBijective stab0ToA6Hom
    (stab0ToA6Hom_injective.bijective_of_nat_card_le ?_)
  rw [natCard_stabilizer_zero, nat_card_alternatingGroup, Nat.card_fin]
  decide

/-- Explicit isomorphism `MulAction.stabilizer M22 i ≃* alternatingGroup (Fin 6)` for any point
`i : Fin 22`, obtained by conjugating `stab0EquivA6` along a transitive witness `c • 0 = i`. -/
noncomputable def stabilizerEquivA6 (i : Fin 22) :
    MulAction.stabilizer M22 i ≃* alternatingGroup (Fin 6) :=
  let hc : i = (MulAction.exists_smul_eq M22 (0 : Fin 22) i).choose • (0 : Fin 22) :=
    (MulAction.exists_smul_eq M22 (0 : Fin 22) i).choose_spec.symm
  (MulAction.stabilizerEquivStabilizer hc).symm.trans stab0EquivA6

/-! ### Sharp 4-transitivity on `Fin 11` and the order-8 element `g8Elem` -/

/-- Order-8 element `wordToM22 "aaB"` in `M22`, with unique 2-cycle `{0, 1}` on `Fin 22`. -/
def g8Elem : M22 := wordToM22 "aaB"

theorem g8Elem_def : g8Elem = wordToM22 "aaB" := by
  rw [g8Elem]

theorem proj11Hom_g8Elem (k : Fin 11) :
    proj11Hom g8Elem k = ![0, 8, 9, 5, 6, 3, 7, 10, 4, 1, 2] k := by
  revert k
  decide +kernel

theorem orderOf_g8Elem : orderOf g8Elem = 8 := by
  refine orderOf_eq_prime_pow (p := 2) (n := 2) (by decide +kernel) (by decide +kernel)

theorem g8Elem_sq_fix_iff (i : Fin 22) :
    (g8Elem.1 ^ 2) i = i ↔ i = 0 ∨ i = 1 := by
  revert i
  decide +kernel

theorem g8Elem_apply_zero : g8Elem.1 0 = 1 := by decide +kernel

theorem g8Elem_apply_one : g8Elem.1 1 = 0 := by decide +kernel

/-- Standard base `(0, 3, 1, 8)` for the sharp 4-transitive action of `M22` on `Fin 11`. -/
def base4 : Fin 11 × Fin 11 × Fin 11 × Fin 11 := (0, 3, 1, 8)

theorem base4_def : base4 = (0, 3, 1, 8) := by
  rw [base4]

private def layer0Word (y : Fin 11) : M22 :=
  match y.1 with
  | 0 => 1
  | 1 => wordToM22 "aba"
  | 2 => wordToM22 "bA"
  | 3 => wordToM22 "aa"
  | 4 => wordToM22 "ab"
  | 5 => wordToM22 "b"
  | 6 => wordToM22 "A"
  | 7 => wordToM22 "ba"
  | 8 => wordToM22 "Ab"
  | 9 => wordToM22 "a"
  | _ => wordToM22 "B"

private def layer1Word (y : Fin 11) : M22 :=
  match y.1 with
  | 1 => wordToM22 "aBabA"
  | 2 => wordToM22 "aBBAA"
  | 3 => 1
  | 4 => wordToM22 "ABaab"
  | 5 => wordToM22 "aaB"
  | 6 => wordToM22 "BABa"
  | 7 => wordToM22 "Abab"
  | 8 => wordToM22 "BBaB"
  | 9 => wordToM22 "AbbAB"
  | 10 => wordToM22 "aBAbA"
  | _ => 1

private def layer2Word (y : Fin 11) : M22 :=
  match y.1 with
  | 1 => 1
  | 2 => wordToM22 "Abbaa"
  | 4 => wordToM22 "BBA"
  | 5 => wordToM22 "ABABAB"
  | 6 => wordToM22 "aBAAbaB"
  | 7 => wordToM22 "abb"
  | 8 => wordToM22 "AABBaBBA"
  | 9 => wordToM22 "abbAbbaa"
  | 10 => wordToM22 "abbabb"
  | _ => 1

private def layer3Word (y : Fin 11) : M22 :=
  match y.1 with
  | 2 => wordToM22 "BBaaBBa"
  | 4 => wordToM22 "aBBAAbaBBa"
  | 5 => wordToM22 "baBABBabab"
  | 6 => wordToM22 "aaBaBaabA"
  | 7 => wordToM22 "ababbabaab"
  | 8 => 1
  | 9 => wordToM22 "AbbAAbb"
  | 10 => wordToM22 "aBAAbAbAA"
  | _ => 1

private theorem layer0Word_spec (y : Fin 11) :
    proj11Hom (layer0Word y) 0 = y := by
  revert y; decide +kernel

private theorem layer1Word_spec (y : Fin 11) (hy0 : y ≠ 0) :
    proj11Hom (layer1Word y) 0 = 0 ∧ proj11Hom (layer1Word y) 3 = y := by
  revert y; decide +kernel

private theorem layer2Word_spec (y : Fin 11) (hy0 : y ≠ 0) (hy3 : y ≠ 3) :
    proj11Hom (layer2Word y) 0 = 0 ∧ proj11Hom (layer2Word y) 3 = 3 ∧
      proj11Hom (layer2Word y) 1 = y := by
  revert y; decide +kernel

private theorem layer3Word_spec (y : Fin 11) (hy0 : y ≠ 0) (hy3 : y ≠ 3) (hy1 : y ≠ 1) :
    proj11Hom (layer3Word y) 0 = 0 ∧ proj11Hom (layer3Word y) 3 = 3 ∧
      proj11Hom (layer3Word y) 1 = 1 ∧ proj11Hom (layer3Word y) 8 = y := by
  revert y; decide +kernel

/-- Explicit witness in `M22` mapping `(0, 3, 1, 8)` to `(y₀, y₁, y₂, y₃)` under `proj11Hom`. -/
def lookupM11 (y₀ y₁ y₂ y₃ : Fin 11) : M22 :=
  let t₀ := layer0Word y₀
  let t₁ := layer1Word ((proj11Hom t₀)⁻¹ y₁)
  let t₂ := layer2Word ((proj11Hom (t₀ * t₁))⁻¹ y₂)
  let t₃ := layer3Word ((proj11Hom (t₀ * t₁ * t₂))⁻¹ y₃)
  t₀ * t₁ * t₂ * t₃

/-- `lookupM11` sends `(0, 3, 1, 8)` to `(y₀, y₁, y₂, y₃)` when the four targets are distinct. -/
theorem proj11_lookupM11 {y₀ y₁ y₂ y₃ : Fin 11}
    (h01 : y₀ ≠ y₁) (h02 : y₀ ≠ y₂) (h03 : y₀ ≠ y₃)
    (h12 : y₁ ≠ y₂) (h13 : y₁ ≠ y₃) (h23 : y₂ ≠ y₃) :
    proj11Hom (lookupM11 y₀ y₁ y₂ y₃) 0 = y₀ ∧
      proj11Hom (lookupM11 y₀ y₁ y₂ y₃) 3 = y₁ ∧
      proj11Hom (lookupM11 y₀ y₁ y₂ y₃) 1 = y₂ ∧
      proj11Hom (lookupM11 y₀ y₁ y₂ y₃) 8 = y₃ := by
  dsimp only [lookupM11]
  set t₀ := layer0Word y₀
  have h00 : proj11Hom t₀ 0 = y₀ := layer0Word_spec y₀
  set z₁ := (proj11Hom t₀)⁻¹ y₁
  have hz₁0 : z₁ ≠ 0 := by
    intro h
    apply h01
    rw [← h00, ← h]
    simp [z₁]
  set t₁ := layer1Word z₁
  obtain ⟨ht1_0, ht1_3⟩ := layer1Word_spec z₁ hz₁0
  have h01_0 : proj11Hom (t₀ * t₁) 0 = y₀ := by
    rw [map_mul, Equiv.Perm.mul_apply, ht1_0, h00]
  have h01_3 : proj11Hom (t₀ * t₁) 3 = y₁ := by
    rw [map_mul, Equiv.Perm.mul_apply, ht1_3]
    simp [z₁]
  set z₂ := (proj11Hom (t₀ * t₁))⁻¹ y₂
  have hz₂0 : z₂ ≠ 0 := by
    intro h; apply h02; rw [← h01_0, ← h]; simp [z₂]
  have hz₂3 : z₂ ≠ 3 := by
    intro h; apply h12; rw [← h01_3, ← h]; simp [z₂]
  set t₂ := layer2Word z₂
  obtain ⟨ht2_0, ht2_3, ht2_1⟩ := layer2Word_spec z₂ hz₂0 hz₂3
  have h012_0 : proj11Hom (t₀ * t₁ * t₂) 0 = y₀ := by
    rw [map_mul, Equiv.Perm.mul_apply, ht2_0, h01_0]
  have h012_3 : proj11Hom (t₀ * t₁ * t₂) 3 = y₁ := by
    rw [map_mul, Equiv.Perm.mul_apply, ht2_3, h01_3]
  have h012_1 : proj11Hom (t₀ * t₁ * t₂) 1 = y₂ := by
    rw [map_mul, Equiv.Perm.mul_apply, ht2_1]
    simp [z₂]
  set z₃ := (proj11Hom (t₀ * t₁ * t₂))⁻¹ y₃
  have hz₃0 : z₃ ≠ 0 := by
    intro h; apply h03; rw [← h012_0, ← h]; simp [z₃]
  have hz₃3 : z₃ ≠ 3 := by
    intro h; apply h13; rw [← h012_3, ← h]; simp [z₃]
  have hz₃1 : z₃ ≠ 1 := by
    intro h; apply h23; rw [← h012_1, ← h]; simp [z₃]
  set t₃ := layer3Word z₃
  obtain ⟨ht3_0, ht3_3, ht3_1, ht3_8⟩ := layer3Word_spec z₃ hz₃0 hz₃3 hz₃1
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [map_mul, Equiv.Perm.mul_apply, ht3_0, h012_0]
  · rw [map_mul, Equiv.Perm.mul_apply, ht3_3, h012_3]
  · rw [map_mul, Equiv.Perm.mul_apply, ht3_1, h012_1]
  · rw [map_mul, Equiv.Perm.mul_apply, ht3_8]
    simp [z₃]

/-- `M22` acts 4-transitively on `Fin 11` via `proj11Hom`. -/
theorem exists_proj11_map_base4 {y₀ y₁ y₂ y₃ : Fin 11}
    (h01 : y₀ ≠ y₁) (h02 : y₀ ≠ y₂) (h03 : y₀ ≠ y₃)
    (h12 : y₁ ≠ y₂) (h13 : y₁ ≠ y₃) (h23 : y₂ ≠ y₃) :
    ∃ g : M22, proj11Hom g 0 = y₀ ∧ proj11Hom g 3 = y₁ ∧
      proj11Hom g 1 = y₂ ∧ proj11Hom g 8 = y₃ :=
  ⟨lookupM11 y₀ y₁ y₂ y₃, proj11_lookupM11 h01 h02 h03 h12 h13 h23⟩

private lemma card_stabilizer_mul_orbit {G X : Type*} [Group G] [MulAction G X] (b : X) :
    Nat.card (MulAction.orbit G b) * Nat.card (MulAction.stabilizer G b) = Nat.card G := by
  rw [Nat.card_congr (MulAction.orbitEquivQuotientStabilizer G b), ← Subgroup.index_eq_card,
    mul_comm, Subgroup.card_mul_index]

/-- Only the identity of `M22` fixes the base `0, 3, 1, 8` under `proj11Hom`. -/
theorem eq_one_of_proj11_fix_base4 {g : M22}
    (h0 : proj11Hom g 0 = 0) (h3 : proj11Hom g 3 = 3)
    (h1 : proj11Hom g 1 = 1) (h8 : proj11Hom g 8 = 8) : g = 1 := by
  let H0 : Subgroup (Equiv.Perm (Fin 11)) := proj11Hom.range
  have e0 : M22 ≃* H0 :=
    MulEquiv.ofBijective proj11Hom.rangeRestrict
      ⟨fun _ _ h ↦ proj11Hom_injective (congrArg Subtype.val h),
       proj11Hom.rangeRestrict_surjective⟩
  have hH0_card : Nat.card H0 = 7920 := by
    rw [← Nat.card_congr e0.toEquiv, natCard_M22]
  let H1 := MulAction.stabilizer H0 (0 : Fin 11)
  have horb1 : MulAction.orbit H0 (0 : Fin 11) = Set.univ := by
    rw [Set.eq_univ_iff_forall]
    intro y
    exact ⟨⟨proj11Hom (layer0Word y), ⟨layer0Word y, rfl⟩⟩, layer0Word_spec y⟩
  have hH1_card : Nat.card H1 = 720 := by
    have hm := card_stabilizer_mul_orbit (G := H0) (0 : Fin 11)
    rw [horb1, Nat.card_coe_set_eq, Set.ncard_univ, Nat.card_fin, hH0_card] at hm
    exact Nat.eq_of_mul_eq_mul_left (by decide : 0 < 11) (hm.trans (by decide))
  let H2 := MulAction.stabilizer H1 (3 : Fin 11)
  have horb2 : MulAction.orbit H1 (3 : Fin 11) = ({0} : Set (Fin 11))ᶜ := by
    ext y
    constructor
    · rintro ⟨⟨⟨σ, hσ⟩, hσ0⟩, rfl⟩ hy0
      change σ 3 ∈ ({0} : Set (Fin 11)) at hy0
      apply (by decide : (3 : Fin 11) ≠ 0)
      exact σ.injective ((Set.mem_singleton_iff.mp hy0).trans hσ0.symm)
    · intro hy0
      have hy0' : y ≠ 0 := by simpa using hy0
      obtain ⟨hl0, hl3⟩ := layer1Word_spec y hy0'
      exact ⟨⟨⟨proj11Hom (layer1Word y), ⟨layer1Word y, rfl⟩⟩, hl0⟩, hl3⟩
  have hH2_card : Nat.card H2 = 72 := by
    have hm := card_stabilizer_mul_orbit (G := H1) (3 : Fin 11)
    have hnc : Nat.card (MulAction.orbit H1 (3 : Fin 11)) = 10 := by
      rw [horb2, Nat.card_coe_set_eq, ← Finset.coe_singleton 0, ← Finset.coe_compl,
        Set.ncard_coe_finset]
      decide
    rw [hnc, hH1_card] at hm
    exact Nat.eq_of_mul_eq_mul_left (by decide : 0 < 10) (hm.trans (by decide))
  let H3 := MulAction.stabilizer H2 (1 : Fin 11)
  have horb3 : MulAction.orbit H2 (1 : Fin 11) = ({0, 3} : Set (Fin 11))ᶜ := by
    ext y
    constructor
    · rintro ⟨⟨⟨⟨σ, hσ⟩, hσ0⟩, hσ3⟩, rfl⟩ hy
      change σ 1 ∈ ({0, 3} : Set (Fin 11)) at hy
      rcases hy with hy0 | hy3
      · apply (by decide : (1 : Fin 11) ≠ 0)
        exact σ.injective (hy0.trans hσ0.symm)
      · apply (by decide : (1 : Fin 11) ≠ 3)
        exact σ.injective (hy3.trans hσ3.symm)
    · intro hy
      have hy0 : y ≠ 0 := fun e ↦ hy (by simp [e])
      have hy3 : y ≠ 3 := fun e ↦ hy (by simp [e])
      obtain ⟨hl0, hl3, hl1⟩ := layer2Word_spec y hy0 hy3
      exact ⟨⟨⟨⟨proj11Hom (layer2Word y), ⟨layer2Word y, rfl⟩⟩, hl0⟩, hl3⟩, hl1⟩
  have hH3_card : Nat.card H3 = 8 := by
    have hm := card_stabilizer_mul_orbit (G := H2) (1 : Fin 11)
    have hnc : Nat.card (MulAction.orbit H2 (1 : Fin 11)) = 9 := by
      rw [horb3, Nat.card_coe_set_eq,
        show ({0, 3} : Set (Fin 11)) = (({0, 3} : Finset (Fin 11)) : Set (Fin 11)) by simp,
        ← Finset.coe_compl, Set.ncard_coe_finset]
      decide
    rw [hnc, hH2_card] at hm
    exact Nat.eq_of_mul_eq_mul_left (by decide : 0 < 9) (hm.trans (by decide))
  let H4 := MulAction.stabilizer H3 (8 : Fin 11)
  have horb4 : MulAction.orbit H3 (8 : Fin 11) = ({0, 3, 1} : Set (Fin 11))ᶜ := by
    ext y
    constructor
    · rintro ⟨⟨⟨⟨⟨σ, hσ⟩, hσ0⟩, hσ3⟩, hσ1⟩, rfl⟩ hy
      change σ 8 ∈ ({0, 3, 1} : Set (Fin 11)) at hy
      rcases hy with hy0 | hy3 | hy1
      · apply (by decide : (8 : Fin 11) ≠ 0)
        exact σ.injective (hy0.trans hσ0.symm)
      · apply (by decide : (8 : Fin 11) ≠ 3)
        exact σ.injective (hy3.trans hσ3.symm)
      · apply (by decide : (8 : Fin 11) ≠ 1)
        exact σ.injective (hy1.trans hσ1.symm)
    · intro hy
      have hy0 : y ≠ 0 := fun e ↦ hy (by simp [e])
      have hy3 : y ≠ 3 := fun e ↦ hy (by simp [e])
      have hy1 : y ≠ 1 := fun e ↦ hy (by simp [e])
      obtain ⟨hl0, hl3, hl1, hl8⟩ := layer3Word_spec y hy0 hy3 hy1
      exact ⟨⟨⟨⟨⟨proj11Hom (layer3Word y), ⟨layer3Word y, rfl⟩⟩, hl0⟩, hl3⟩, hl1⟩, hl8⟩
  have hH4_card : Nat.card H4 = 1 := by
    have hm := card_stabilizer_mul_orbit (G := H3) (8 : Fin 11)
    have hnc : Nat.card (MulAction.orbit H3 (8 : Fin 11)) = 8 := by
      rw [horb4, Nat.card_coe_set_eq,
        show ({0, 3, 1} : Set (Fin 11)) = (({0, 3, 1} : Finset (Fin 11)) : Set (Fin 11)) by simp,
        ← Finset.coe_compl, Set.ncard_coe_finset]
      decide
    rw [hnc, hH3_card] at hm
    exact Nat.eq_of_mul_eq_mul_left (by decide : 0 < 8) (hm.trans (by decide))
  have hsub : Subsingleton H4 := Finite.card_le_one_iff_subsingleton.mp (by omega)
  let x : H4 := ⟨⟨⟨⟨⟨proj11Hom g, ⟨g, rfl⟩⟩, h0⟩, h3⟩, h1⟩, h8⟩
  have hx1 : x = 1 := Subsingleton.elim x 1
  apply proj11Hom_injective
  have hxval := congrArg (fun z : H4 ↦ z.1.1.1.1.1) hx1
  simpa [x] using hxval

/-- Any `g : M22` is uniquely recovered by `lookupM11` from the images of `(0, 3, 1, 8)`. -/
theorem eq_lookupM11_of_proj11_eq {g : M22} {y₀ y₁ y₂ y₃ : Fin 11}
    (h01 : y₀ ≠ y₁) (h02 : y₀ ≠ y₂) (h03 : y₀ ≠ y₃)
    (h12 : y₁ ≠ y₂) (h13 : y₁ ≠ y₃) (h23 : y₂ ≠ y₃)
    (hg0 : proj11Hom g 0 = y₀) (hg3 : proj11Hom g 3 = y₁)
    (hg1 : proj11Hom g 1 = y₂) (hg8 : proj11Hom g 8 = y₃) :
    g = lookupM11 y₀ y₁ y₂ y₃ := by
  obtain ⟨hl0, hl3, hl1, hl8⟩ := proj11_lookupM11 h01 h02 h03 h12 h13 h23
  have hfix : (lookupM11 y₀ y₁ y₂ y₃)⁻¹ * g = 1 := by
    refine eq_one_of_proj11_fix_base4 ?_ ?_ ?_ ?_
    · rw [map_mul, map_inv, Equiv.Perm.mul_apply, hg0]
      conv_lhs => arg 2; rw [← hl0]
      exact (proj11Hom (lookupM11 y₀ y₁ y₂ y₃)).symm_apply_apply 0
    · rw [map_mul, map_inv, Equiv.Perm.mul_apply, hg3]
      conv_lhs => arg 2; rw [← hl3]
      exact (proj11Hom (lookupM11 y₀ y₁ y₂ y₃)).symm_apply_apply 3
    · rw [map_mul, map_inv, Equiv.Perm.mul_apply, hg1]
      conv_lhs => arg 2; rw [← hl1]
      exact (proj11Hom (lookupM11 y₀ y₁ y₂ y₃)).symm_apply_apply 1
    · rw [map_mul, map_inv, Equiv.Perm.mul_apply, hg8]
      conv_lhs => arg 2; rw [← hl8]
      exact (proj11Hom (lookupM11 y₀ y₁ y₂ y₃)).symm_apply_apply 8
  exact (inv_mul_eq_one.mp hfix).symm

/-- Any `g : M22` is uniquely equal to `lookupM11` evaluated at its own base images. -/
theorem eq_lookupM11_self (g : M22) :
    g = lookupM11 (proj11Hom g 0) (proj11Hom g 3) (proj11Hom g 1) (proj11Hom g 8) := by
  have hinj := (proj11Hom g).injective
  exact eq_lookupM11_of_proj11_eq
    (hinj.ne (by decide)) (hinj.ne (by decide)) (hinj.ne (by decide))
    (hinj.ne (by decide)) (hinj.ne (by decide)) (hinj.ne (by decide))
    rfl rfl rfl rfl

/-- Any `g : M22` fixing `0` under `proj11Hom` equals `lookupM11` on `0` and `(3, 1, 8)`. -/
theorem eq_lookupM11_of_fix0 {g : M22} (hg0 : proj11Hom g 0 = 0) :
    g = lookupM11 0 (proj11Hom g 3) (proj11Hom g 1) (proj11Hom g 8) := by
  rw [← hg0]
  exact eq_lookupM11_self g

end Papers.arxiv_2509_17587
