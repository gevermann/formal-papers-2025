module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Victor Petrogradsky, "Dice periodic
   groups", arXiv:2504.00838, https://arxiv.org/abs/2504.00838. Original paper copyright (c)
   2025 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.GroupTheory.GroupAction.BranchGroup.Stabilizers
public import PaperLib.GroupTheory.GroupAction.RootedTree.Basic
public import PaperLib.GroupTheory.GroupAction.RootedTree.SelfSimilar
public import Mathlib.Data.ZMod.Basic

import Mathlib.Tactic.FinCases

/-!
# Tetrahedron Group: Definitions and Basic Structure

This module defines the tetrahedron group $G = \langle w, a, b, c \rangle \le \mathrm{Aut}(T)$
acting on the regular 8-ary rooted tree $T = X^*$, where $X = \mathrm{Fin}\,8$ is identified with
the vertices of the 3-dimensional cube via binary coordinates $k = k_0 + 2 k_1 + 4 k_2$.

## Main declarations

* `Papers.arxiv_2504_00838.cubeXor`, `aPerm`, `bPerm`, `cPerm`: bitwise XOR on `Fin 8` and the
  three axis reflections of the 3-cube.
* `Papers.arxiv_2504_00838.tetraAutomaton`, `tetraA`, `tetraB`, `tetraC`, `tetraW`: the 5-state
  Mealy automaton and the four involutive generators in `TreeAut (Fin 8)`.
* `Papers.arxiv_2504_00838.cubeGroupH`, `kleinSubgroup`, `redTetra`, `blackTetra`, `sameTetra`,
  `tetraGroup`: the reflection subgroup $H \cong C_2^3$, the Klein subgroup $\bar H \cong C_2^2$
  preserving the red tetrahedron, and the self-similar tetrahedron group $G$.
* `Papers.arxiv_2504_00838.hElem`, `wConj`: the bijection $H \leftrightarrow X$ (`h_k`) and the
  conjugates $w_k = h_k^{-1} w h_k$ with their first-level section decompositions.

## Source correspondence

Formalizes Section 2 (`dice-3.tex`, arXiv:2504.00838,
equations `\eqref{z23}`, `\eqref{www}`, `\eqref{involution}`, `\eqref{tetrapac}`), under standard
Lean axioms.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2504_00838

open TreeAut

/-! ### Bitwise XOR and Cube Reflections on `Fin 8` -/

/-- Bitwise XOR on `Fin 8`, matching addition in `Fin 3 → ZMod 2` under binary coordinates. -/
def cubeXor (k s : Fin 8) : Fin 8 :=
  ⟨k.val ^^^ s.val, Nat.xor_lt_two_pow (n := 3) k.isLt s.isLt⟩

@[simp] theorem cubeXor_val (k s : Fin 8) : (cubeXor k s).val = k.val ^^^ s.val := by rfl
theorem cubeXor_comm (k s : Fin 8) : cubeXor k s = cubeXor s k :=
  Fin.ext (Nat.xor_comm k.val s.val)
theorem cubeXor_assoc (k s t : Fin 8) : cubeXor (cubeXor k s) t = cubeXor k (cubeXor s t) :=
  Fin.ext (Nat.xor_assoc k.val s.val t.val)
@[simp] theorem cubeXor_self (k : Fin 8) : cubeXor k k = 0 := Fin.ext (Nat.xor_self k.val)
@[simp] theorem cubeXor_zero_left (k : Fin 8) : cubeXor 0 k = k := Fin.ext (Nat.zero_xor k.val)
@[simp] theorem cubeXor_zero_right (k : Fin 8) : cubeXor k 0 = k := Fin.ext (Nat.xor_zero k.val)

@[simp]
theorem cubeXor_cancel_left (k s : Fin 8) : cubeXor k (cubeXor k s) = s := by
  rw [← cubeXor_assoc, cubeXor_self, cubeXor_zero_left]

@[simp]
theorem cubeXor_cancel_right (k s : Fin 8) : cubeXor (cubeXor k s) s = k := by
  rw [cubeXor_assoc, cubeXor_self, cubeXor_zero_right]

theorem cubeXor_left_injective (k : Fin 8) : Function.Injective (cubeXor k) := by
  intro x y h
  have := congrArg (cubeXor k) h
  simpa using this

private lemma zmod2_eq_zero_or_one (x : ZMod 2) : x = 0 ∨ x = 1 := by
  fin_cases x
  · left; rfl
  · right; rfl

/-- Binary coordinate equivalence identifying `Fin 8` with `Fin 3 → ZMod 2`. -/
def cubeToVec : Fin 8 ≃ (Fin 3 → ZMod 2) where
  toFun k i := match i with
    | 0 => (k.val % 2 : ℕ)
    | 1 => ((k.val / 2) % 2 : ℕ)
    | 2 => ((k.val / 4) % 2 : ℕ)
  invFun v :=
    ⟨(v 0).val + 2 * (v 1).val + 4 * (v 2).val, by
      have := ZMod.val_lt (v 0); have := ZMod.val_lt (v 1); have := ZMod.val_lt (v 2); omega⟩
  left_inv k := by fin_cases k <;> decide
  right_inv v := by
    ext i
    have h0 := ZMod.val_lt (v 0)
    have h1 := ZMod.val_lt (v 1)
    have h2 := ZMod.val_lt (v 2)
    fin_cases i
    · change (((((v 0).val + 2 * (v 1).val + 4 * (v 2).val) % 2 : ℕ) : ZMod 2) = v 0)
      have hm : ((v 0).val + 2 * (v 1).val + 4 * (v 2).val) % 2 = (v 0).val := by omega
      rw [hm, ZMod.natCast_zmod_val]
    · change (((((v 0).val + 2 * (v 1).val + 4 * (v 2).val) / 2 % 2 : ℕ) : ZMod 2) = v 1)
      have hm : ((v 0).val + 2 * (v 1).val + 4 * (v 2).val) / 2 % 2 = (v 1).val := by omega
      rw [hm, ZMod.natCast_zmod_val]
    · change (((((v 0).val + 2 * (v 1).val + 4 * (v 2).val) / 4 % 2 : ℕ) : ZMod 2) = v 2)
      have hm : ((v 0).val + 2 * (v 1).val + 4 * (v 2).val) / 4 % 2 = (v 2).val := by omega
      rw [hm, ZMod.natCast_zmod_val]

theorem cubeToVec_cubeXor (k s : Fin 8) :
    cubeToVec (cubeXor k s) = cubeToVec k + cubeToVec s := by
  fin_cases k <;> fin_cases s <;> decide

/-- Left translation by `k` under bitwise XOR as an involutive permutation of `Fin 8`. -/
def cubeXorPerm (k : Fin 8) : Equiv.Perm (Fin 8) where
  toFun := cubeXor k
  invFun := cubeXor k
  left_inv := cubeXor_cancel_left k
  right_inv := cubeXor_cancel_left k

@[simp] theorem cubeXorPerm_apply (k x : Fin 8) : cubeXorPerm k x = cubeXor k x := by rfl

@[simp]
theorem cubeXorPerm_zero : cubeXorPerm 0 = 1 := by
  ext x; simp

@[simp]
theorem cubeXorPerm_mul (k s : Fin 8) :
    cubeXorPerm k * cubeXorPerm s = cubeXorPerm (cubeXor k s) := by
  ext x; simp [cubeXor_assoc]

@[simp]
theorem cubeXorPerm_sq (k : Fin 8) : cubeXorPerm k ^ 2 = 1 := by
  rw [sq, cubeXorPerm_mul, cubeXor_self, cubeXorPerm_zero]

@[simp]
theorem cubeXorPerm_inv (k : Fin 8) : (cubeXorPerm k)⁻¹ = cubeXorPerm k :=
  inv_eq_of_mul_eq_one_right (by rw [cubeXorPerm_mul, cubeXor_self, cubeXorPerm_zero])

/-- First-axis reflection of the 3-cube: XOR with `1`, swapping `(0,1), (2,3), (4,5), (6,7)`. -/
def aPerm : Equiv.Perm (Fin 8) := cubeXorPerm 1

/-- Second-axis reflection of the 3-cube: XOR with `2`, swapping `(0,2), (1,3), (4,6), (5,7)`. -/
def bPerm : Equiv.Perm (Fin 8) := cubeXorPerm 2

/-- Third-axis reflection of the 3-cube: XOR with `4`, swapping `(0,4), (1,5), (2,6), (3,7)`. -/
def cPerm : Equiv.Perm (Fin 8) := cubeXorPerm 4

theorem aPerm_def : aPerm = cubeXorPerm 1 := by rfl
theorem bPerm_def : bPerm = cubeXorPerm 2 := by rfl
theorem cPerm_def : cPerm = cubeXorPerm 4 := by rfl
@[simp] theorem aPerm_apply (x : Fin 8) : aPerm x = cubeXor 1 x := by rfl
@[simp] theorem bPerm_apply (x : Fin 8) : bPerm x = cubeXor 2 x := by rfl
@[simp] theorem cPerm_apply (x : Fin 8) : cPerm x = cubeXor 4 x := by rfl
@[simp] theorem aPerm_sq : aPerm ^ 2 = 1 := by rw [aPerm_def]; exact cubeXorPerm_sq 1
@[simp] theorem bPerm_sq : bPerm ^ 2 = 1 := by rw [bPerm_def]; exact cubeXorPerm_sq 2
@[simp] theorem cPerm_sq : cPerm ^ 2 = 1 := by rw [cPerm_def]; exact cubeXorPerm_sq 4
@[simp] theorem aPerm_inv : aPerm⁻¹ = aPerm := by rw [aPerm_def]; exact cubeXorPerm_inv 1
@[simp] theorem bPerm_inv : bPerm⁻¹ = bPerm := by rw [bPerm_def]; exact cubeXorPerm_inv 2
@[simp] theorem cPerm_inv : cPerm⁻¹ = cPerm := by rw [cPerm_def]; exact cubeXorPerm_inv 4

theorem commute_aPerm_bPerm : Commute aPerm bPerm := by
  ext x; simp [aPerm_def, bPerm_def, cubeXor_comm]

theorem commute_aPerm_cPerm : Commute aPerm cPerm := by
  ext x; simp [aPerm_def, cPerm_def, cubeXor_comm]

theorem commute_bPerm_cPerm : Commute bPerm cPerm := by
  ext x; simp [bPerm_def, cPerm_def, cubeXor_comm]

theorem aPerm_ne_one : aPerm ≠ 1 := fun h ↦ by have := DFunLike.congr_fun h 0; simp at this
theorem bPerm_ne_one : bPerm ≠ 1 := fun h ↦ by have := DFunLike.congr_fun h 0; simp at this
theorem cPerm_ne_one : cPerm ≠ 1 := fun h ↦ by have := DFunLike.congr_fun h 0; simp at this

/-! ### First-Level Extensionality and Mealy Automaton Generators -/

/-- Two automorphisms of the 8-ary rooted tree coincide if they have the same first-level
permutation and the same first-level sections at every letter. -/
theorem treeAut_ext_level1 {g h : TreeAut (Fin 8)}
    (h1 : g.firstLevelPerm = h.firstLevelPerm)
    (h2 : ∀ x : Fin 8, g.restrictLetter x = h.restrictLetter x) : g = h := by
  rw [← wreathMk_firstLevelPerm_restrictLetter g, ← wreathMk_firstLevelPerm_restrictLetter h, h1]
  congr 1; funext x; exact h2 x

/-- The 5-state Mealy automaton defining the tetrahedron group on the 8-ary rooted tree:
state `0` is the identity, states `1, 2, 3` are the rooted reflections `a, b, c`, and state `4`
is the directed automorphism `w = (w|_0, a|_3, b|_5, c|_6)`. -/
def tetraAutomaton : TreeAut.MealyAutomaton (Fin 5) (Fin 8) where
  output
    | 0 => 1
    | 1 => aPerm
    | 2 => bPerm
    | 3 => cPerm
    | 4 => 1
  step
    | 4, 0 => 4
    | 4, 3 => 1
    | 4, 5 => 2
    | 4, 6 => 3
    | _, _ => 0

/-- The rooted automorphism `a ∈ TreeAut (Fin 8)` acting on the first letter by `aPerm`. -/
def tetraA : TreeAut (Fin 8) := tetraAutomaton.toTreeAut 1

/-- The rooted automorphism `b ∈ TreeAut (Fin 8)` acting on the first letter by `bPerm`. -/
def tetraB : TreeAut (Fin 8) := tetraAutomaton.toTreeAut 2

/-- The rooted automorphism `c ∈ TreeAut (Fin 8)` acting on the first letter by `cPerm`. -/
def tetraC : TreeAut (Fin 8) := tetraAutomaton.toTreeAut 3

/-- The directed automorphism `w ∈ TreeAut (Fin 8)` satisfying `w = (w|_0, a|_3, b|_5, c|_6)`. -/
def tetraW : TreeAut (Fin 8) := tetraAutomaton.toTreeAut 4

theorem tetraA_def : tetraA = tetraAutomaton.toTreeAut 1 := by rfl
theorem tetraB_def : tetraB = tetraAutomaton.toTreeAut 2 := by rfl
theorem tetraC_def : tetraC = tetraAutomaton.toTreeAut 3 := by rfl
theorem tetraW_def : tetraW = tetraAutomaton.toTreeAut 4 := by rfl

@[simp]
theorem tetraAutomaton_toTreeAut_zero : tetraAutomaton.toTreeAut 0 = 1 := by
  apply TreeAut.ext
  intro v
  induction v with
  | nil => simp
  | cons x w ih =>
    rw [TreeAut.MealyAutomaton.toTreeAut_cons, TreeAut.one_apply]
    change (1 : Equiv.Perm (Fin 8)) x :: tetraAutomaton.toTreeAut 0 w = x :: w
    rw [Equiv.Perm.one_apply, ih, TreeAut.one_apply]

@[simp]
theorem firstLevelPerm_tetraA : tetraA.firstLevelPerm = aPerm := by
  rw [tetraA_def, TreeAut.MealyAutomaton.firstLevelPerm_toTreeAut]; rfl

@[simp]
theorem firstLevelPerm_tetraB : tetraB.firstLevelPerm = bPerm := by
  rw [tetraB_def, TreeAut.MealyAutomaton.firstLevelPerm_toTreeAut]; rfl

@[simp]
theorem firstLevelPerm_tetraC : tetraC.firstLevelPerm = cPerm := by
  rw [tetraC_def, TreeAut.MealyAutomaton.firstLevelPerm_toTreeAut]; rfl

@[simp]
theorem firstLevelPerm_tetraW : tetraW.firstLevelPerm = 1 := by
  rw [tetraW_def, TreeAut.MealyAutomaton.firstLevelPerm_toTreeAut]; rfl

@[simp]
theorem restrictLetter_tetraA (x : Fin 8) : tetraA.restrictLetter x = 1 := by
  rw [tetraA_def, TreeAut.MealyAutomaton.restrictLetter_toTreeAut]
  change tetraAutomaton.toTreeAut 0 = 1; exact tetraAutomaton_toTreeAut_zero

@[simp]
theorem restrictLetter_tetraB (x : Fin 8) : tetraB.restrictLetter x = 1 := by
  rw [tetraB_def, TreeAut.MealyAutomaton.restrictLetter_toTreeAut]
  change tetraAutomaton.toTreeAut 0 = 1; exact tetraAutomaton_toTreeAut_zero

@[simp]
theorem restrictLetter_tetraC (x : Fin 8) : tetraC.restrictLetter x = 1 := by
  rw [tetraC_def, TreeAut.MealyAutomaton.restrictLetter_toTreeAut]
  change tetraAutomaton.toTreeAut 0 = 1; exact tetraAutomaton_toTreeAut_zero

@[simp]
theorem restrictLetter_tetraW_zero : tetraW.restrictLetter 0 = tetraW := by
  rw [tetraW_def, TreeAut.MealyAutomaton.restrictLetter_toTreeAut]; rfl

@[simp]
theorem restrictLetter_tetraW_one : tetraW.restrictLetter 1 = 1 := by
  rw [tetraW_def, TreeAut.MealyAutomaton.restrictLetter_toTreeAut]
  exact tetraAutomaton_toTreeAut_zero

@[simp]
theorem restrictLetter_tetraW_two : tetraW.restrictLetter 2 = 1 := by
  rw [tetraW_def, TreeAut.MealyAutomaton.restrictLetter_toTreeAut]
  exact tetraAutomaton_toTreeAut_zero

@[simp]
theorem restrictLetter_tetraW_three : tetraW.restrictLetter 3 = tetraA := by
  rw [tetraW_def, TreeAut.MealyAutomaton.restrictLetter_toTreeAut]; rfl

@[simp]
theorem restrictLetter_tetraW_four : tetraW.restrictLetter 4 = 1 := by
  rw [tetraW_def, TreeAut.MealyAutomaton.restrictLetter_toTreeAut]
  exact tetraAutomaton_toTreeAut_zero

@[simp]
theorem restrictLetter_tetraW_five : tetraW.restrictLetter 5 = tetraB := by
  rw [tetraW_def, TreeAut.MealyAutomaton.restrictLetter_toTreeAut]; rfl

@[simp]
theorem restrictLetter_tetraW_six : tetraW.restrictLetter 6 = tetraC := by
  rw [tetraW_def, TreeAut.MealyAutomaton.restrictLetter_toTreeAut]; rfl

@[simp]
theorem restrictLetter_tetraW_seven : tetraW.restrictLetter 7 = 1 := by
  rw [tetraW_def, TreeAut.MealyAutomaton.restrictLetter_toTreeAut]
  exact tetraAutomaton_toTreeAut_zero

@[simp]
theorem tetraA_sq : tetraA ^ 2 = 1 := by
  rw [sq]; apply treeAut_ext_level1
  · rw [firstLevelPerm_mul, firstLevelPerm_tetraA, ← sq, aPerm_sq, firstLevelPerm_one]
  · intro x; simp [restrictLetter_mul]

@[simp]
theorem tetraB_sq : tetraB ^ 2 = 1 := by
  rw [sq]; apply treeAut_ext_level1
  · rw [firstLevelPerm_mul, firstLevelPerm_tetraB, ← sq, bPerm_sq, firstLevelPerm_one]
  · intro x; simp [restrictLetter_mul]

@[simp]
theorem tetraC_sq : tetraC ^ 2 = 1 := by
  rw [sq]; apply treeAut_ext_level1
  · rw [firstLevelPerm_mul, firstLevelPerm_tetraC, ← sq, cPerm_sq, firstLevelPerm_one]
  · intro x; simp [restrictLetter_mul]

@[simp]
theorem tetraW_sq : tetraW ^ 2 = 1 := by
  rw [sq]
  apply TreeAut.ext
  intro v
  induction v with
  | nil => simp
  | cons x w ih =>
    rw [TreeAut.apply_cons, TreeAut.one_apply, firstLevelPerm_mul, firstLevelPerm_tetraW,
      mul_one, Equiv.Perm.one_apply, restrictLetter_mul, firstLevelPerm_tetraW,
      Equiv.Perm.one_apply]
    congr 1
    fin_cases x
    · simpa using ih
    · simp
    · simp
    · simp [← sq]
    · simp
    · simp [← sq]
    · simp [← sq]
    · simp

@[simp] theorem tetraA_inv : tetraA⁻¹ = tetraA :=
  inv_eq_of_mul_eq_one_right (by rw [← sq]; exact tetraA_sq)
@[simp] theorem tetraB_inv : tetraB⁻¹ = tetraB :=
  inv_eq_of_mul_eq_one_right (by rw [← sq]; exact tetraB_sq)
@[simp] theorem tetraC_inv : tetraC⁻¹ = tetraC :=
  inv_eq_of_mul_eq_one_right (by rw [← sq]; exact tetraC_sq)
@[simp] theorem tetraW_inv : tetraW⁻¹ = tetraW :=
  inv_eq_of_mul_eq_one_right (by rw [← sq]; exact tetraW_sq)

theorem commute_tetraA_tetraB : Commute tetraA tetraB := by
  apply treeAut_ext_level1
  · simpa [firstLevelPerm_mul] using commute_aPerm_bPerm.eq
  · intro x; simp [restrictLetter_mul]

theorem commute_tetraA_tetraC : Commute tetraA tetraC := by
  apply treeAut_ext_level1
  · simpa [firstLevelPerm_mul] using commute_aPerm_cPerm.eq
  · intro x; simp [restrictLetter_mul]

theorem commute_tetraB_tetraC : Commute tetraB tetraC := by
  apply treeAut_ext_level1
  · simpa [firstLevelPerm_mul] using commute_bPerm_cPerm.eq
  · intro x; simp [restrictLetter_mul]

theorem tetraA_ne_one : tetraA ≠ 1 := fun h ↦ by
  have := congrArg TreeAut.firstLevelPerm h; simp [aPerm_ne_one] at this
theorem tetraB_ne_one : tetraB ≠ 1 := fun h ↦ by
  have := congrArg TreeAut.firstLevelPerm h; simp [bPerm_ne_one] at this
theorem tetraC_ne_one : tetraC ≠ 1 := fun h ↦ by
  have := congrArg TreeAut.firstLevelPerm h; simp [cPerm_ne_one] at this
theorem tetraW_ne_one : tetraW ≠ 1 := fun h ↦ by
  have := congrArg (fun g : TreeAut (Fin 8) ↦ g.restrictLetter 3) h; simp [tetraA_ne_one] at this

/-! ### Reflection Subgroup `H`, Bijection `hElem`, and Tetrahedrons -/

/-- The reflection subgroup `H = ⟨a, b, c⟩ ≤ TreeAut (Fin 8)`. -/
def cubeGroupH : Subgroup (TreeAut (Fin 8)) :=
  Subgroup.closure {tetraA, tetraB, tetraC}

theorem cubeGroupH_def : cubeGroupH = Subgroup.closure {tetraA, tetraB, tetraC} := by rfl
theorem tetraA_mem_cubeGroupH : tetraA ∈ cubeGroupH := Subgroup.subset_closure (by simp)
theorem tetraB_mem_cubeGroupH : tetraB ∈ cubeGroupH := Subgroup.subset_closure (by simp)
theorem tetraC_mem_cubeGroupH : tetraC ∈ cubeGroupH := Subgroup.subset_closure (by simp)

/-- The canonical bijection `k ↦ h_k` from `Fin 8` to `H = ⟨a, b, c⟩`, with `h_k(0) = k`. -/
def hElem : Fin 8 → TreeAut (Fin 8)
  | 0 => 1
  | 1 => tetraA
  | 2 => tetraB
  | 3 => tetraA * tetraB
  | 4 => tetraC
  | 5 => tetraA * tetraC
  | 6 => tetraB * tetraC
  | 7 => tetraA * tetraB * tetraC

@[simp] theorem hElem_zero : hElem 0 = 1 := by rfl
@[simp] theorem hElem_one : hElem 1 = tetraA := by rfl
@[simp] theorem hElem_two : hElem 2 = tetraB := by rfl
@[simp] theorem hElem_three : hElem 3 = tetraA * tetraB := by rfl
@[simp] theorem hElem_four : hElem 4 = tetraC := by rfl
@[simp] theorem hElem_five : hElem 5 = tetraA * tetraC := by rfl
@[simp] theorem hElem_six : hElem 6 = tetraB * tetraC := by rfl
@[simp] theorem hElem_seven : hElem 7 = tetraA * tetraB * tetraC := by rfl

theorem hElem_mem_cubeGroupH (k : Fin 8) : hElem k ∈ cubeGroupH := by
  fin_cases k
  · exact cubeGroupH.one_mem
  · exact tetraA_mem_cubeGroupH
  · exact tetraB_mem_cubeGroupH
  · exact cubeGroupH.mul_mem tetraA_mem_cubeGroupH tetraB_mem_cubeGroupH
  · exact tetraC_mem_cubeGroupH
  · exact cubeGroupH.mul_mem tetraA_mem_cubeGroupH tetraC_mem_cubeGroupH
  · exact cubeGroupH.mul_mem tetraB_mem_cubeGroupH tetraC_mem_cubeGroupH
  · exact cubeGroupH.mul_mem
      (cubeGroupH.mul_mem tetraA_mem_cubeGroupH tetraB_mem_cubeGroupH) tetraC_mem_cubeGroupH

@[simp]
theorem firstLevelPerm_hElem (k x : Fin 8) : (hElem k).firstLevelPerm x = cubeXor k x := by
  have h12 : cubeXor 1 2 = 3 := Fin.ext (by decide)
  have h14 : cubeXor 1 4 = 5 := Fin.ext (by decide)
  have h24 : cubeXor 2 4 = 6 := Fin.ext (by decide)
  have h34 : cubeXor 3 4 = 7 := Fin.ext (by decide)
  fin_cases k
  · simp
  · simp
  · simp
  · simp [firstLevelPerm_mul, ← cubeXor_assoc, h12]
  · simp
  · simp [firstLevelPerm_mul, ← cubeXor_assoc, h14]
  · simp [firstLevelPerm_mul, ← cubeXor_assoc, h24]
  · simp [firstLevelPerm_mul, ← cubeXor_assoc, h12, h34]

theorem hElem_firstLevelPerm_zero (k : Fin 8) : (hElem k).firstLevelPerm 0 = k := by simp

@[simp]
theorem restrictLetter_hElem (k x : Fin 8) : (hElem k).restrictLetter x = 1 := by
  fin_cases k <;> simp [restrictLetter_mul]

@[simp]
theorem hElem_mul (k s : Fin 8) : hElem k * hElem s = hElem (cubeXor k s) := by
  apply treeAut_ext_level1
  · ext x; simp [firstLevelPerm_mul, cubeXor_assoc]
  · intro x; simp [restrictLetter_mul]

@[simp]
theorem hElem_sq (k : Fin 8) : hElem k ^ 2 = 1 := by
  rw [sq, hElem_mul, cubeXor_self, hElem_zero]

@[simp]
theorem hElem_inv (k : Fin 8) : (hElem k)⁻¹ = hElem k :=
  inv_eq_of_mul_eq_one_right (by rw [← sq]; exact hElem_sq k)

theorem commute_hElem (k s : Fin 8) : Commute (hElem k) (hElem s) := by
  change hElem k * hElem s = hElem s * hElem k
  rw [hElem_mul, hElem_mul, cubeXor_comm]

theorem hElem_injective : Function.Injective hElem := by
  intro k s h
  have := congrArg (fun g : TreeAut (Fin 8) ↦ g.firstLevelPerm 0) h
  simpa using this

theorem mem_cubeGroupH_iff_exists_hElem {h : TreeAut (Fin 8)} :
    h ∈ cubeGroupH ↔ ∃ k : Fin 8, h = hElem k := by
  constructor
  · intro hh
    refine Subgroup.closure_induction (p := fun g _ ↦ ∃ k : Fin 8, g = hElem k) ?_ ?_ ?_ ?_ hh
    · intro g hg
      rcases hg with rfl | rfl | rfl
      · exact ⟨1, rfl⟩
      · exact ⟨2, rfl⟩
      · exact ⟨4, rfl⟩
    · exact ⟨0, rfl⟩
    · rintro _ _ _ _ ⟨k, rfl⟩ ⟨s, rfl⟩; exact ⟨cubeXor k s, hElem_mul k s⟩
    · rintro _ _ ⟨k, rfl⟩; exact ⟨k, hElem_inv k⟩
  · rintro ⟨k, rfl⟩; exact hElem_mem_cubeGroupH k

theorem cubeGroupH_sq : ∀ h ∈ cubeGroupH, h ^ 2 = 1 := by
  intro h hh; rcases mem_cubeGroupH_iff_exists_hElem.mp hh with ⟨k, rfl⟩; exact hElem_sq k

theorem cubeGroupH_comm : ∀ h₁ ∈ cubeGroupH, ∀ h₂ ∈ cubeGroupH, Commute h₁ h₂ := by
  intro h₁ hh₁ h₂ hh₂
  rcases mem_cubeGroupH_iff_exists_hElem.mp hh₁ with ⟨k₁, rfl⟩
  rcases mem_cubeGroupH_iff_exists_hElem.mp hh₂ with ⟨k₂, rfl⟩
  exact commute_hElem k₁ k₂

/-- Explicit group isomorphism `H ≃* C_2^3` sending `h_k` to the binary vector of `k`. -/
def cubeGroupH_mulEquiv : cubeGroupH ≃* Multiplicative (Fin 3 → ZMod 2) where
  toFun h := Multiplicative.ofAdd (cubeToVec (h.1.firstLevelPerm 0))
  invFun v := ⟨hElem (cubeToVec.symm (Multiplicative.toAdd v)), hElem_mem_cubeGroupH _⟩
  left_inv := by
    rintro ⟨h, hh⟩
    rcases mem_cubeGroupH_iff_exists_hElem.mp hh with ⟨k, rfl⟩
    ext1; simp
  right_inv v := by
    change Multiplicative.ofAdd
      (cubeToVec ((hElem (cubeToVec.symm (Multiplicative.toAdd v))).firstLevelPerm 0)) = v
    simp
  map_mul' := by
    rintro ⟨h₁, hh₁⟩ ⟨h₂, hh₂⟩
    rcases mem_cubeGroupH_iff_exists_hElem.mp hh₁ with ⟨k₁, rfl⟩
    rcases mem_cubeGroupH_iff_exists_hElem.mp hh₂ with ⟨k₂, rfl⟩
    change Multiplicative.ofAdd (cubeToVec ((hElem k₁ * hElem k₂).firstLevelPerm 0)) =
      Multiplicative.ofAdd (cubeToVec ((hElem k₁).firstLevelPerm 0)) *
      Multiplicative.ofAdd (cubeToVec ((hElem k₂).firstLevelPerm 0))
    simp [cubeToVec_cubeXor, ofAdd_add]

theorem cubeGroupH_card : Nat.card cubeGroupH = 8 := by
  rw [Nat.card_congr
    (cubeGroupH_mulEquiv.toEquiv.trans (Multiplicative.toAdd.trans cubeToVec.symm))]
  simp

/-- The vertices `{0, 3, 5, 6}` of the red tetrahedron inscribed in the 3-cube. -/
def redTetra : Set (Fin 8) := {0, 3, 5, 6}

/-- The vertices `{1, 2, 4, 7}` of the black tetrahedron inscribed in the 3-cube. -/
def blackTetra : Set (Fin 8) := {1, 2, 4, 7}

/-- Relation asserting that two cube vertices lie in the same tetrahedron. -/
def sameTetra (k s : Fin 8) : Prop := k ∈ redTetra ↔ s ∈ redTetra

theorem redTetra_def : redTetra = {0, 3, 5, 6} := by rfl
theorem blackTetra_def : blackTetra = {1, 2, 4, 7} := by rfl
theorem sameTetra_def (k s : Fin 8) : sameTetra k s = (k ∈ redTetra ↔ s ∈ redTetra) := by rfl
@[simp] theorem sameTetra_iff (k s : Fin 8) : sameTetra k s ↔ (k ∈ redTetra ↔ s ∈ redTetra) := by
  rfl
theorem mem_redTetra_iff (k : Fin 8) : k ∈ redTetra ↔ k = 0 ∨ k = 3 ∨ k = 5 ∨ k = 6 := by rfl
theorem mem_blackTetra_iff (k : Fin 8) : k ∈ blackTetra ↔ k = 1 ∨ k = 2 ∨ k = 4 ∨ k = 7 := by rfl

theorem not_mem_redTetra_iff_mem_blackTetra (k : Fin 8) : k ∉ redTetra ↔ k ∈ blackTetra := by
  fin_cases k <;> simp [mem_redTetra_iff, mem_blackTetra_iff]

theorem sameTetra_iff_cubeXor_mem_redTetra (k s : Fin 8) :
    sameTetra k s ↔ cubeXor k s ∈ redTetra := by
  fin_cases k <;> fin_cases s <;>
    simp [sameTetra_iff, mem_redTetra_iff, Fin.ext_iff, cubeXor_val]

theorem restrictLetter_tetraW_eq_one_of_not_mem_redTetra {x : Fin 8} (hx : x ∉ redTetra) :
    tetraW.restrictLetter x = 1 := by
  fin_cases x
  · exact absurd (by simp [mem_redTetra_iff]) hx
  · exact restrictLetter_tetraW_one
  · exact restrictLetter_tetraW_two
  · exact absurd (by simp [mem_redTetra_iff]) hx
  · exact restrictLetter_tetraW_four
  · exact absurd (by simp [mem_redTetra_iff]) hx
  · exact absurd (by simp [mem_redTetra_iff]) hx
  · exact restrictLetter_tetraW_seven

/-- The Klein four-subgroup `\bar H = ⟨ab, ac, bc⟩ ≤ H` preserving the red tetrahedron. -/
def kleinSubgroup : Subgroup (TreeAut (Fin 8)) :=
  Subgroup.closure {tetraA * tetraB, tetraA * tetraC, tetraB * tetraC}

theorem kleinSubgroup_def :
    kleinSubgroup = Subgroup.closure {tetraA * tetraB, tetraA * tetraC, tetraB * tetraC} := by rfl

theorem mem_kleinSubgroup_iff_exists_hElem {h : TreeAut (Fin 8)} :
    h ∈ kleinSubgroup ↔ ∃ k ∈ redTetra, h = hElem k := by
  constructor
  · intro hh
    refine Subgroup.closure_induction
      (p := fun g _ ↦ ∃ k ∈ redTetra, g = hElem k) ?_ ?_ ?_ ?_ hh
    · intro g hg
      rcases hg with rfl | rfl | rfl
      · exact ⟨3, by simp [mem_redTetra_iff], rfl⟩
      · exact ⟨5, by simp [mem_redTetra_iff], rfl⟩
      · exact ⟨6, by simp [mem_redTetra_iff], rfl⟩
    · exact ⟨0, by simp [mem_redTetra_iff], rfl⟩
    · rintro _ _ _ _ ⟨k, hk, rfl⟩ ⟨s, hs, rfl⟩
      refine ⟨cubeXor k s, ?_, hElem_mul k s⟩
      exact (sameTetra_iff_cubeXor_mem_redTetra k s).mp (iff_of_true hk hs)
    · rintro _ _ ⟨k, hk, rfl⟩; exact ⟨k, hk, hElem_inv k⟩
  · rintro ⟨k, hk, rfl⟩
    rw [mem_redTetra_iff] at hk
    rcases hk with rfl | rfl | rfl | rfl
    · exact kleinSubgroup.one_mem
    · exact Subgroup.subset_closure (by simp)
    · exact Subgroup.subset_closure (by simp)
    · exact Subgroup.subset_closure (by simp)

theorem kleinSubgroup_le_cubeGroupH : kleinSubgroup ≤ cubeGroupH := by
  intro h hh; rcases mem_kleinSubgroup_iff_exists_hElem.mp hh with ⟨k, _, rfl⟩
  exact hElem_mem_cubeGroupH k

theorem kleinSubgroup_redTetra_invariant :
    ∀ h ∈ kleinSubgroup, ∀ x ∈ redTetra, h.firstLevelPerm x ∈ redTetra := by
  intro h hh x hx
  rcases mem_kleinSubgroup_iff_exists_hElem.mp hh with ⟨k, hk, rfl⟩
  rw [firstLevelPerm_hElem]
  exact (sameTetra_iff_cubeXor_mem_redTetra k x).mp (iff_of_true hk hx)

private def kleinVecToFin (w : Fin 2 → ZMod 2) : Fin 8 :=
  cubeToVec.symm fun i ↦ match i with
    | 0 => w 0 + w 1
    | 1 => w 0
    | 2 => w 1

private lemma kleinVecToFin_mem_redTetra (w : Fin 2 → ZMod 2) : kleinVecToFin w ∈ redTetra := by
  rw [mem_redTetra_iff]
  have hv1 : ZMod.val (1 : ZMod 2) = 1 := rfl
  rcases zmod2_eq_zero_or_one (w 0) with h0 | h0 <;>
    rcases zmod2_eq_zero_or_one (w 1) with h1 | h1
  · left; apply Fin.ext; simp [kleinVecToFin, cubeToVec, h0, h1]
  · right; right; left; apply Fin.ext; simp [kleinVecToFin, cubeToVec, h0, h1, hv1]
  · right; left; apply Fin.ext; simp [kleinVecToFin, cubeToVec, h0, h1, hv1]
  · right; right; right; apply Fin.ext
    have h11 : (1 : ZMod 2) + 1 = 0 := by decide
    simp [kleinVecToFin, cubeToVec, h0, h1, h11, hv1]

/-- Explicit group isomorphism `\bar H ≃* C_2^2`. -/
def kleinSubgroup_mulEquiv : kleinSubgroup ≃* Multiplicative (Fin 2 → ZMod 2) where
  toFun h := Multiplicative.ofAdd fun i ↦ match i with
    | 0 => cubeToVec (h.1.firstLevelPerm 0) 1
    | 1 => cubeToVec (h.1.firstLevelPerm 0) 2
  invFun v :=
    ⟨hElem (kleinVecToFin (Multiplicative.toAdd v)),
      mem_kleinSubgroup_iff_exists_hElem.mpr
        ⟨kleinVecToFin (Multiplicative.toAdd v), kleinVecToFin_mem_redTetra _, rfl⟩⟩
  left_inv := by
    rintro ⟨h, hh⟩
    rcases mem_kleinSubgroup_iff_exists_hElem.mp hh with ⟨k, hk, rfl⟩
    ext1
    change hElem (kleinVecToFin _) = hElem k
    rw [mem_redTetra_iff] at hk
    congr 1
    rcases hk with rfl | rfl | rfl | rfl <;>
      simp only [hElem_firstLevelPerm_zero] <;> decide
  right_inv v := by
    change Multiplicative.ofAdd _ = v
    rw [← ofAdd_toAdd v]
    congr 1; ext i
    simp only [hElem_firstLevelPerm_zero, kleinVecToFin, Equiv.apply_symm_apply]
    fin_cases i <;> rfl
  map_mul' := by
    rintro ⟨h₁, hh₁⟩ ⟨h₂, hh₂⟩
    rcases mem_kleinSubgroup_iff_exists_hElem.mp hh₁ with ⟨k₁, _, rfl⟩
    rcases mem_kleinSubgroup_iff_exists_hElem.mp hh₂ with ⟨k₂, _, rfl⟩
    rw [← ofAdd_add]; congr 1; ext i
    fin_cases i <;> simp [cubeToVec_cubeXor]

theorem kleinSubgroup_card : Nat.card kleinSubgroup = 4 := by
  rw [Nat.card_congr (kleinSubgroup_mulEquiv.toEquiv.trans Multiplicative.toAdd)]
  simp

/-! ### The Tetrahedron Group `G` and Conjugates `w_k` -/

/-- The tetrahedron group `G = ⟨w, a, b, c⟩ ≤ TreeAut (Fin 8)`. -/
def tetraGroup : Subgroup (TreeAut (Fin 8)) :=
  Subgroup.closure {tetraW, tetraA, tetraB, tetraC}

theorem tetraGroup_def : tetraGroup = Subgroup.closure {tetraW, tetraA, tetraB, tetraC} := by rfl
theorem tetraW_mem_tetraGroup : tetraW ∈ tetraGroup := Subgroup.subset_closure (by simp)
theorem tetraA_mem_tetraGroup : tetraA ∈ tetraGroup := Subgroup.subset_closure (by simp)
theorem tetraB_mem_tetraGroup : tetraB ∈ tetraGroup := Subgroup.subset_closure (by simp)
theorem tetraC_mem_tetraGroup : tetraC ∈ tetraGroup := Subgroup.subset_closure (by simp)

theorem cubeGroupH_le_tetraGroup : cubeGroupH ≤ tetraGroup := by
  rw [cubeGroupH_def, Subgroup.closure_le]
  intro g hg
  rcases hg with rfl | rfl | rfl
  · exact tetraA_mem_tetraGroup
  · exact tetraB_mem_tetraGroup
  · exact tetraC_mem_tetraGroup

theorem hElem_mem_tetraGroup (k : Fin 8) : hElem k ∈ tetraGroup :=
  cubeGroupH_le_tetraGroup (hElem_mem_cubeGroupH k)

/-- The tetrahedron group `tetraGroup` coincides with the automaton group of `tetraAutomaton`. -/
theorem tetraGroup_eq_automatonGroup : tetraGroup = tetraAutomaton.automatonGroup := by
  rw [tetraGroup_def, TreeAut.MealyAutomaton.automatonGroup_def]
  apply le_antisymm
  · rw [Subgroup.closure_le]
    intro g hg
    rcases hg with rfl | rfl | rfl | rfl
    · exact Subgroup.subset_closure ⟨4, rfl⟩
    · exact Subgroup.subset_closure ⟨1, rfl⟩
    · exact Subgroup.subset_closure ⟨2, rfl⟩
    · exact Subgroup.subset_closure ⟨3, rfl⟩
  · rw [Subgroup.closure_le]
    rintro g ⟨q, rfl⟩
    fin_cases q
    · simp
    · exact tetraA_mem_tetraGroup
    · exact tetraB_mem_tetraGroup
    · exact tetraC_mem_tetraGroup
    · exact tetraW_mem_tetraGroup

/-- The tetrahedron group `tetraGroup` is a self-similar subgroup of `TreeAut (Fin 8)`. -/
theorem isSelfSimilar_tetraGroup : TreeAut.IsSelfSimilar tetraGroup := by
  rw [tetraGroup_eq_automatonGroup]
  exact tetraAutomaton.isSelfSimilar_automatonGroup

/-- The conjugate `w_k = h_k⁻¹ * w * h_k` of `w` by `h_k ∈ H`, placing the section `w` at vertex
`k ∈ Fin 8`. -/
def wConj (k : Fin 8) : TreeAut (Fin 8) :=
  (hElem k)⁻¹ * tetraW * hElem k

theorem wConj_def (k : Fin 8) : wConj k = (hElem k)⁻¹ * tetraW * hElem k := by rfl

@[simp]
theorem wConj_zero : wConj 0 = tetraW := by simp [wConj_def]

theorem wConj_mem_tetraGroup (k : Fin 8) : wConj k ∈ tetraGroup := by
  rw [wConj_def]
  exact tetraGroup.mul_mem
    (tetraGroup.mul_mem (tetraGroup.inv_mem (hElem_mem_tetraGroup k)) tetraW_mem_tetraGroup)
    (hElem_mem_tetraGroup k)

@[simp]
theorem wConj_sq (k : Fin 8) : wConj k ^ 2 = 1 := by
  rw [wConj_def, hElem_inv, sq]
  have h1 : hElem k * tetraW * hElem k * (hElem k * tetraW * hElem k) =
      hElem k * (tetraW * ((hElem k * hElem k) * tetraW)) * hElem k := by simp only [mul_assoc]
  rw [h1, hElem_mul, cubeXor_self, hElem_zero, one_mul, ← sq, tetraW_sq, mul_one,
    hElem_mul, cubeXor_self, hElem_zero]

@[simp]
theorem wConj_inv (k : Fin 8) : (wConj k)⁻¹ = wConj k :=
  inv_eq_of_mul_eq_one_right (by rw [← sq]; exact wConj_sq k)

@[simp]
theorem firstLevelPerm_wConj (k : Fin 8) : (wConj k).firstLevelPerm = 1 := by
  rw [wConj_def, firstLevelPerm_mul, firstLevelPerm_mul, firstLevelPerm_tetraW, mul_one,
    firstLevelPerm_inv, inv_mul_cancel]

theorem wConj_mem_levelStabilizer_one (k : Fin 8) :
    wConj k ∈ TreeAut.levelStabilizer tetraGroup 1 := by
  rw [TreeAut.mem_levelStabilizer_one_iff]
  exact ⟨wConj_mem_tetraGroup k, firstLevelPerm_wConj k⟩

/-- The first-level section of `wConj k` at vertex `x` equals the section of `tetraW` at
`cubeXor k x`. -/
@[simp]
theorem restrictLetter_wConj (k x : Fin 8) :
    (wConj k).restrictLetter x = tetraW.restrictLetter (cubeXor k x) := by
  rw [wConj_def, hElem_inv, restrictLetter_mul, restrictLetter_mul]
  simp

theorem restrictLetter_wConj_self (k : Fin 8) : (wConj k).restrictLetter k = tetraW := by simp

theorem restrictLetter_wConj_xor_three (k : Fin 8) :
    (wConj k).restrictLetter (cubeXor k 3) = tetraA := by simp

theorem restrictLetter_wConj_xor_five (k : Fin 8) :
    (wConj k).restrictLetter (cubeXor k 5) = tetraB := by simp

theorem restrictLetter_wConj_xor_six (k : Fin 8) :
    (wConj k).restrictLetter (cubeXor k 6) = tetraC := by simp

theorem restrictLetter_wConj_eq_one_of_not_sameTetra {k x : Fin 8} (h : ¬ sameTetra k x) :
    (wConj k).restrictLetter x = 1 := by
  rw [restrictLetter_wConj]
  exact restrictLetter_tetraW_eq_one_of_not_mem_redTetra
    (mt (sameTetra_iff_cubeXor_mem_redTetra k x).mpr h)

theorem wConj_conj_hElem (s k : Fin 8) :
    (hElem s)⁻¹ * wConj k * hElem s = wConj (cubeXor s k) := by
  rw [wConj_def, wConj_def, hElem_inv, hElem_inv, hElem_inv]
  have h1 : hElem s * (hElem k * tetraW * hElem k) * hElem s =
      (hElem s * hElem k) * tetraW * (hElem k * hElem s) := by simp only [mul_assoc]
  rw [h1, hElem_mul, hElem_mul, cubeXor_comm k s]

theorem wConj_ne_one (k : Fin 8) : wConj k ≠ 1 := by
  intro h
  have := congrArg (fun g : TreeAut (Fin 8) ↦ g.restrictLetter k) h
  exact tetraW_ne_one (by simpa [restrictLetter_wConj_self] using this)

end Papers.arxiv_2504_00838
