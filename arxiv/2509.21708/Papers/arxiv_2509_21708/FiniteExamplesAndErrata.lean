module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chengming Bai, Li Guo, Yunhe Sheng, You
   Wang, "Braided dynamical groups, the dynamical Yang-Baxter equation and related structures",
   arXiv:2509.21708 (v1), https://arxiv.org/abs/2509.21708v1. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2509_21708.BraidedGroupoids
public import Papers.arxiv_2509_21708.SkewBraces
public import Mathlib.Data.ZMod.Basic

/-!
# Finite `ZMod 3` Examples and Counterexamples for Source Discrepancies

This module formalizes the finite `ZMod 3` family of non-constant dynamical structures from Bai,
Guo, Sheng, and Wang (`arXiv:2509.21708v1`)—Examples 2.9 (`ex-d-group`), 2.29, 4.3
(`ex-d-post-group`), and 5.9—together with joint non-vacuity witnesses for the main theorems on
this non-constant example, and compiling Lean counterexamples for Errata 2, 3, 4, and 5.

## Main declarations

- `exZ3Phi`, `exZ3Rhd`, `exZ3RhdPerm`, `exZ3CircMul`, `exZ3CircInv`, `exZ3DynGroup`,
  `exZ3DynGroup_not_isConstant`: Example 2.9 (`ex-d-group`), including explicit 27-entry
  multiplication-table verifications (`exZ3CircMul_table_zero`, `exZ3CircMul_table_one`,
  `exZ3CircMul_table_two`).
- `exZ3Groupoid`, `exZ3Phi_existsUnique`, `exZ3Groupoid_inv_arrows`: Example 2.29, showing that
  `Q(G)` has 3 objects and 9 arrows (one unique arrow between every ordered pair) and verifying all
  9 arrows and their inverses.
- `exZ3DynPostGroup`, `exZ3DynPostGroup_subAdj_eq`, `exZ3DynPostGroup_isPreGroup`: Example 4.3
  (`ex-d-post-group`).
- `exZ3DynSkewBrace`, `exZ3DynPostGroup_toDynSkewBrace_eq`, `exZ3DynSkewBrace_toDynPostGroup_eq`,
  `exZ3DynSkewBrace_isBrace`: Example 5.9.
- `exZ3BraidedDynGroup`, `exZ3_nonconstant_isLeftNondegenerateDYBE`,
  `exZ3_nonconstant_isNondegenerateQuiverYBE`, `exZ3_square_comm`: joint non-vacuity and
  commutative-square verification on the non-constant `ZMod 3` braided dynamical group.
- `erratumProp222F`, `erratumProp222R`, `erratum_prop222_weightZero`, `erratum_prop222_compat1`,
  `erratum_prop222_compat2`, `erratum_prop222_compat3`, `erratum_prop222_dybe_fails`,
  `zmod2DynGroup`, `erratumProp222NonBijR`, `erratum_prop222_nonbij_not_bijective`,
  `erratum_prop222_nonbij_not_solution`: counterexamples for Proposition 2.22 (`com-solution`).
- `erratum_thm225_right_collision`, `erratum_thm225_not_nondegenerate`,
  `erratum_cor510_not_nondegenerate`: counterexamples for full non-degeneracy in Theorem 2.25
  (`braided-solution`) and Corollary 5.10 (`d-skew-brace-solution`).
- `erratum_prop227_printed_inv_source_ne_target`: counterexample for the printed inverse source in
  Proposition 2.27 (line 929).
- `erratumPrintedPullbackMul`, `erratum_pullback_printed_morphism_fails`,
  `erratum_pullback_printed_assoc_fails`, `erratum_pullback_printed_not_dynGroup`,
  `erratum_pullback_unit_depends_on_lambda`: counterexamples for the printed pullback product and
  unit formula before Theorem 3.7 (`rRBO-fac`, lines 1278–1296).

## Source correspondence

- `DynGpYBE-final.tex` (`arXiv:2509.21708v1`): Example 2.9 (`ex-d-group`, lines 584–639),
  Proposition 2.22 (`com-solution`, lines 764–831), Theorem 2.25 (`braided-solution`, lines
  858–891), Proposition 2.27 (lines 924–931), Example 2.29 (lines 948–1021), pullback dynamical
  group and Theorem 3.7 (`rRBO-fac`, lines 1278–1330), Example 4.3 (`ex-d-post-group`, lines
  1386–1444), Example 5.9 (lines 1930–1932), and Corollary 5.10 (`d-skew-brace-solution`, lines
  1936–1942).
-/

@[expose] public section

namespace Papers.arxiv_2509_21708

open CategoryTheory

/-! ### The `ZMod 3` / `Fin 3` family (Examples 2.9, 2.29, 4.3, and 5.9) -/

/-- The dynamical structure map `φ : Fin 3 → ZMod 3 → Fin 3` of Examples 2.9, 2.29, 4.3, and 5.9
(`DynGpYBE-final.tex` lines 590–595 and 1393–1398), where `0, 1, 2 : Fin 3` represent
`λ₁, λ₂, λ₃`. -/
def exZ3Phi (l : Fin 3) (a : ZMod 3) : Fin 3 :=
  match l.val, a.val with
  | 0, 0 => 0
  | 0, 1 => 2
  | 0, _ => 1
  | 1, 0 => 1
  | 1, 1 => 2
  | 1, _ => 0
  | _, 0 => 2
  | _, 1 => 0
  | _, _ => 1

/-- The post-group binary operation `▷_λ : ZMod 3 × ZMod 3 → ZMod 3` of Example 4.3
(`DynGpYBE-final.tex` lines 1408–1440). -/
def exZ3Rhd (l : Fin 3) (a b : ZMod 3) : ZMod 3 :=
  match l.val, a.val with
  | 0, 0 => b
  | 0, _ => -b
  | 1, 0 => b
  | 1, 1 => b
  | 1, _ => -b
  | _, 0 => b
  | _, 1 => -b
  | _, _ => b

/-- The permutation `L^{▷_λ}_a : Equiv.Perm (ZMod 3)` for Example 4.3 (every `exZ3Rhd l a` is an
involution, either `id` or `Neg.neg`). -/
def exZ3RhdPerm (l : Fin 3) (a : ZMod 3) : Equiv.Perm (ZMod 3) where
  toFun := exZ3Rhd l a
  invFun := exZ3Rhd l a
  left_inv := by
    revert l a
    decide
  right_inv := by
    revert l a
    decide

/-- The dynamical group product `a ∘_λ b = a + (a ▷_λ b)` on `ZMod 3` of Example 2.9
(`DynGpYBE-final.tex` lines 605–635). -/
def exZ3CircMul (l : Fin 3) (a b : ZMod 3) : ZMod 3 :=
  a + exZ3Rhd l a b

/-- Verification of all 9 entries of the `∘_{λ₁}` multiplication table in Example 2.9
(`DynGpYBE-final.tex` lines 605–610). -/
theorem exZ3CircMul_table_zero :
    exZ3CircMul 0 0 0 = 0 ∧ exZ3CircMul 0 0 1 = 1 ∧ exZ3CircMul 0 0 2 = 2 ∧
    exZ3CircMul 0 1 0 = 1 ∧ exZ3CircMul 0 1 1 = 0 ∧ exZ3CircMul 0 1 2 = 2 ∧
    exZ3CircMul 0 2 0 = 2 ∧ exZ3CircMul 0 2 1 = 1 ∧ exZ3CircMul 0 2 2 = 0 := by
  decide

/-- Verification of all 9 entries of the `∘_{λ₂}` multiplication table in Example 2.9
(`DynGpYBE-final.tex` lines 617–622). -/
theorem exZ3CircMul_table_one :
    exZ3CircMul 1 0 0 = 0 ∧ exZ3CircMul 1 0 1 = 1 ∧ exZ3CircMul 1 0 2 = 2 ∧
    exZ3CircMul 1 1 0 = 1 ∧ exZ3CircMul 1 1 1 = 2 ∧ exZ3CircMul 1 1 2 = 0 ∧
    exZ3CircMul 1 2 0 = 2 ∧ exZ3CircMul 1 2 1 = 1 ∧ exZ3CircMul 1 2 2 = 0 := by
  decide

/-- Verification of all 9 entries of the `∘_{λ₃}` multiplication table in Example 2.9
(`DynGpYBE-final.tex` lines 629–634). -/
theorem exZ3CircMul_table_two :
    exZ3CircMul 2 0 0 = 0 ∧ exZ3CircMul 2 0 1 = 1 ∧ exZ3CircMul 2 0 2 = 2 ∧
    exZ3CircMul 2 1 0 = 1 ∧ exZ3CircMul 2 1 1 = 0 ∧ exZ3CircMul 2 1 2 = 2 ∧
    exZ3CircMul 2 2 0 = 2 ∧ exZ3CircMul 2 2 1 = 0 ∧ exZ3CircMul 2 2 2 = 1 := by
  decide

/-- Exact dynamical inverse table `ā^λ` for `exZ3CircMul` on `ZMod 3`. -/
def exZ3CircInv (l : Fin 3) (a : ZMod 3) : ZMod 3 :=
  match l.val, a.val with
  | 0, 0 => 0
  | 0, 1 => 1
  | 0, _ => 2
  | 1, 0 => 0
  | 1, 1 => 2
  | 1, _ => 2
  | _, 0 => 0
  | _, 1 => 1
  | _, _ => 1

/-- Example 2.9 (`ex-d-group`, `DynGpYBE-final.tex` lines 584–639): the non-constant 3-element
dynamical group `(ZMod 3, Fin 3, exZ3Phi, exZ3CircMul)`. -/
def exZ3DynGroup : DynGroup (Fin 3) where
  carrier := ZMod 3
  phi := exZ3Phi
  mul := exZ3CircMul
  phi_mul := by decide
  mul_assoc := by decide
  one := 0
  one_mul := by decide
  mul_one := by decide
  phi_one := by decide
  inv := exZ3CircInv
  mul_inv := by decide
  inv_mul := by decide

/-- The dynamical group `exZ3DynGroup` of Example 2.9 is not constant (`φ(λ₁, 1) = λ₃ ≠ λ₁`). -/
theorem exZ3DynGroup_not_isConstant : ¬ exZ3DynGroup.IsConstant := by
  intro h
  have h01 : exZ3Phi 0 1 = 0 := h 0 (1 : ZMod 3)
  revert h01
  decide

/-! ### Example 2.29: the 3-object, 9-arrow groupoid `Q(exZ3DynGroup)` -/

/-- Example 2.29 (`DynGpYBE-final.tex` lines 948–1021): the groupoid `Q(G)` associated to the
dynamical group `exZ3DynGroup` of Example 2.9. -/
@[instance_reducible]
def exZ3Groupoid : CategoryTheory.Groupoid (Fin 3) :=
  dynGroupToGroupoid exZ3DynGroup

/-- For every ordered pair `(i, j)` of objects in `Fin 3`, there is a unique element `a : ZMod 3`
with `exZ3Phi i a = j`; hence `exZ3Groupoid` has 3 objects and 9 arrows (one unique arrow between
each ordered pair of objects). -/
theorem exZ3Phi_existsUnique (i j : Fin 3) : ∃! a : ZMod 3, exZ3Phi i a = j := by
  unfold ExistsUnique
  revert i j
  decide

/-- Explicit arrow and inverse verification for all 9 arrows of `exZ3Groupoid` (Example 2.29):
the three identity loops `(i, 0) : i ⟶ i` and the three mutually inverse pairs
`(0, 1) : 0 ⟶ 2 ↔ (2, 1) : 2 ⟶ 0`, `(0, 2) : 0 ⟶ 1 ↔ (1, 2) : 1 ⟶ 0`, and
`(1, 1) : 1 ⟶ 2 ↔ (2, 2) : 2 ⟶ 1`. -/
theorem exZ3Groupoid_inv_arrows :
    exZ3Groupoid.inv (⟨(0 : ZMod 3), rfl⟩ : exZ3Groupoid.toCategory.Hom 0 0) =
      ⟨(0 : ZMod 3), rfl⟩ ∧
    exZ3Groupoid.inv (⟨(0 : ZMod 3), rfl⟩ : exZ3Groupoid.toCategory.Hom 1 1) =
      ⟨(0 : ZMod 3), rfl⟩ ∧
    exZ3Groupoid.inv (⟨(0 : ZMod 3), rfl⟩ : exZ3Groupoid.toCategory.Hom 2 2) =
      ⟨(0 : ZMod 3), rfl⟩ ∧
    exZ3Groupoid.inv (⟨(1 : ZMod 3), rfl⟩ : exZ3Groupoid.toCategory.Hom 0 2) =
      ⟨(1 : ZMod 3), rfl⟩ ∧
    exZ3Groupoid.inv (⟨(1 : ZMod 3), rfl⟩ : exZ3Groupoid.toCategory.Hom 2 0) =
      ⟨(1 : ZMod 3), rfl⟩ ∧
    exZ3Groupoid.inv (⟨(2 : ZMod 3), rfl⟩ : exZ3Groupoid.toCategory.Hom 0 1) =
      ⟨(2 : ZMod 3), rfl⟩ ∧
    exZ3Groupoid.inv (⟨(2 : ZMod 3), rfl⟩ : exZ3Groupoid.toCategory.Hom 1 0) =
      ⟨(2 : ZMod 3), rfl⟩ ∧
    exZ3Groupoid.inv (⟨(1 : ZMod 3), rfl⟩ : exZ3Groupoid.toCategory.Hom 1 2) =
      ⟨(2 : ZMod 3), rfl⟩ ∧
    exZ3Groupoid.inv (⟨(2 : ZMod 3), rfl⟩ : exZ3Groupoid.toCategory.Hom 2 1) =
      ⟨(1 : ZMod 3), rfl⟩ := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> rfl

/-! ### Examples 4.3 and 5.9: the `ZMod 3` dynamical post-group and dynamical skew brace -/

/-- Example 4.3 (`ex-d-post-group`, `DynGpYBE-final.tex` lines 1386–1444): the dynamical post-group
on `(ZMod 3, +)` with structure map `exZ3Phi` and post-group action `exZ3RhdPerm`. -/
def exZ3DynPostGroup : DynPostGroup (Fin 3) where
  carrier := ZMod 3
  phi := exZ3Phi
  dotMul _ a b := a + b
  dotMul_assoc _ a b c := (add_assoc a b c).symm
  one := 0
  one_dotMul _ := zero_add
  dotMul_one _ := add_zero
  dotInv _ a := -a
  dotMul_dotInv _ := add_neg_cancel
  dotInv_dotMul _ := neg_add_cancel
  rhdPerm := exZ3RhdPerm
  phi_one := by decide
  phi_subAdj := by decide
  rhd_dotMul := by decide
  subAdj_rhd := by decide

/-- The sub-adjacent dynamical group of Example 4.3 coincides strictly with Example 2.9. -/
theorem exZ3DynPostGroup_subAdj_eq : exZ3DynPostGroup.subAdjDynGroup = exZ3DynGroup := by
  refine DynGroup.ext rfl HEq.rfl HEq.rfl HEq.rfl ?_
  refine heq_of_eq (funext fun l ↦ funext fun (a : ZMod 3) ↦ ?_)
  change exZ3Rhd l a (-a) = exZ3CircInv l a
  revert l a
  decide

/-- Example 4.3 is a dynamical pre-group because `(ZMod 3, +)` is abelian. -/
theorem exZ3DynPostGroup_isPreGroup : exZ3DynPostGroup.IsPreGroup :=
  fun _ (a b : ZMod 3) ↦ add_comm a b

/-- Example 5.9 (`DynGpYBE-final.tex` lines 1930–1932): the dynamical skew brace on `ZMod 3` with
constant additive operation `(· + ·)` and dynamical multiplication `exZ3CircMul`. -/
def exZ3DynSkewBrace : DynSkewBrace (Fin 3) where
  carrier := ZMod 3
  phi := exZ3Phi
  dotMul _ a b := a + b
  dotMul_assoc _ a b c := (add_assoc a b c).symm
  one := 0
  one_dotMul _ := zero_add
  dotMul_one _ := add_zero
  dotInv _ a := -a
  dotMul_dotInv _ := add_neg_cancel
  dotInv_dotMul _ := neg_add_cancel
  circMul := exZ3CircMul
  phi_circMul := by decide
  circMul_assoc := by decide
  one_circMul := by decide
  circMul_one := by decide
  phi_one := by decide
  circInv := exZ3CircInv
  circMul_circInv := by decide
  circInv_circMul := by decide
  skew_compat := by decide

/-- Under the isomorphism `DPG ≅ DSB`, Example 4.3 maps strictly to Example 5.9. -/
theorem exZ3DynPostGroup_toDynSkewBrace_eq :
    exZ3DynPostGroup.toDynSkewBrace = exZ3DynSkewBrace :=
  DynSkewBrace.ext_fields rfl HEq.rfl HEq.rfl HEq.rfl HEq.rfl

/-- Under the inverse functor `DSB ≅ DPG`, Example 5.9 maps strictly to Example 4.3. -/
theorem exZ3DynSkewBrace_toDynPostGroup_eq :
    exZ3DynSkewBrace.toDynPostGroup = exZ3DynPostGroup := by
  refine DynPostGroup.ext_fields rfl HEq.rfl HEq.rfl HEq.rfl HEq.rfl ?_
  exact heq_of_eq (funext fun l ↦ funext fun (a : ZMod 3) ↦ funext fun (b : ZMod 3) ↦
    neg_add_cancel_left a (exZ3Rhd l a b))

/-- Example 5.9 is a dynamical brace because `(ZMod 3, +)` is abelian. -/
theorem exZ3DynSkewBrace_isBrace : exZ3DynSkewBrace.IsBrace :=
  fun _ (a b : ZMod 3) ↦ add_comm a b

/-! ### Joint intended-domain non-vacuity check on the non-constant `exZ3` object -/

/-- The non-constant braided dynamical group on `ZMod 3` induced by Example 4.3 via Theorem
`DPG-BDG`. -/
def exZ3BraidedDynGroup : BraidedDynGroup (Fin 3) :=
  exZ3DynPostGroup.toBraidedDynGroup

/-- On the non-constant dynamical post-group `exZ3DynPostGroup`, `RG` is a left non-degenerate
isomorphism solution of the dynamical Yang-Baxter equation. -/
theorem exZ3_nonconstant_isLeftNondegenerateDYBE :
    IsLeftNondegenerateDYBE exZ3DynPostGroup.toDynSet exZ3DynPostGroup.RG :=
  exZ3DynPostGroup.isLeftNondegenerateDYBE_RG

/-- Even though right DYBE non-degeneracy fails on the non-constant `exZ3BraidedDynGroup`
(`erratum_thm225_not_nondegenerate`), the induced quiver-theoretical Yang-Baxter solution on
`Q(exZ3BraidedDynGroup)` is fully non-degenerate. -/
theorem exZ3_nonconstant_isNondegenerateQuiverYBE :
    IsNondegenerateQuiverYBE
      (braidedDynGroupToBraidedGroupoid exZ3BraidedDynGroup).toQuivOver
      (braidedDynGroupToBraidedGroupoid exZ3BraidedDynGroup).sigma :=
  (braidedDynGroupToBraidedGroupoid exZ3BraidedDynGroup).isNondegenerateQuiverYBE

/-- Commutativity of the braided-dynamical-group / braided-groupoid / braided-quiver square
(Corollary 2.39) on the non-constant object `exZ3BraidedDynGroup`. -/
theorem exZ3_square_comm :
    (braidedDynGroupToBraidedGroupoid exZ3BraidedDynGroup).toBraidedQuiver =
      functorBrQ.obj exZ3BraidedDynGroup.toBraidedDynSet :=
  braidedDynGroup_toBraidedQuiver_comm exZ3BraidedDynGroup

/-! ### Erratum 2: Counterexamples to Proposition 2.22 (`com-solution`, lines 764–831) -/

/-- Left-component table `φ^λ_a(b)` on `exZ3DynGroup` for the Proposition 2.22 counterexample. -/
def erratumProp222F (l : Fin 3) (a b : ZMod 3) : ZMod 3 :=
  match l.val, a.val, b.val with
  | 0, 0, 0 => 0
  | 0, 0, 1 => 0
  | 0, 0, _ => 2
  | 0, 1, 0 => 2
  | 0, 1, 1 => 0
  | 0, 1, _ => 2
  | 0, _, 0 => 2
  | 0, _, 1 => 0
  | 0, _, _ => 0
  | 1, 0, 0 => 0
  | 1, 0, 1 => 2
  | 1, 0, _ => 2
  | 1, 1, 0 => 0
  | 1, 1, 1 => 2
  | 1, 1, _ => 0
  | 1, _, 0 => 2
  | 1, _, 1 => 2
  | 1, _, _ => 0
  | _, 0, 0 => 2
  | _, 0, 1 => 1
  | _, 0, _ => 2
  | _, 1, 0 => 1
  | _, 1, 1 => 1
  | _, 1, _ => 2
  | _, _, 0 => 2
  | _, _, 1 => 1
  | _, _, _ => 1

/-- Dynamical set morphism `R : Fin 3 → ZMod 3 × ZMod 3 → ZMod 3 × ZMod 3` on `exZ3DynGroup`
defined from `erratumProp222F` so that `compatible-action-3` holds by construction. -/
def erratumProp222R (l : Fin 3) (p : ZMod 3 × ZMod 3) : ZMod 3 × ZMod 3 :=
  let d := erratumProp222F l p.1 p.2
  (d, exZ3DynGroup.mul (exZ3DynGroup.phi l d) (exZ3DynGroup.inv l d)
    (exZ3DynGroup.mul l p.1 p.2))

/-- `erratumProp222R` satisfies the weight-zero (morphism of dynamical sets) condition on
`exZ3DynGroup`. -/
theorem erratum_prop222_weightZero :
    WeightZero exZ3DynGroup.toDynSet erratumProp222R := by
  change ∀ (l : Fin 3) (a b : ZMod 3),
    exZ3Phi (exZ3Phi l (erratumProp222R l (a, b)).1) (erratumProp222R l (a, b)).2 =
      exZ3Phi (exZ3Phi l a) b
  decide

/-- `erratumProp222R` satisfies `compatible-action-1` (`DynGpYBE-final.tex` line 767) on
`exZ3DynGroup`. -/
theorem erratum_prop222_compat1 :
    ∀ (l : Fin 3) (a b c : ZMod 3),
      dybeLeft erratumProp222R l (exZ3DynGroup.mul l a b) c =
        dybeLeft erratumProp222R l a
          (dybeLeft erratumProp222R (exZ3DynGroup.phi l a) b c) := by
  decide

/-- `erratumProp222R` satisfies `compatible-action-2` (`DynGpYBE-final.tex` lines 768–769) on
`exZ3DynGroup`. -/
theorem erratum_prop222_compat2 :
    ∀ (l : Fin 3) (a b c : ZMod 3),
      dybeRight erratumProp222R l (exZ3DynGroup.mul (exZ3DynGroup.phi l a) b c) a =
        dybeRight erratumProp222R (exZ3DynGroup.phi l (dybeLeft erratumProp222R l a b)) c
          (dybeRight erratumProp222R l b a) := by
  decide

/-- `erratumProp222R` satisfies `compatible-action-3` (`DynGpYBE-final.tex` lines 770–771) on
`exZ3DynGroup`. -/
theorem erratum_prop222_compat3 :
    ∀ (l : Fin 3) (a b : ZMod 3),
      exZ3DynGroup.mul l (dybeLeft erratumProp222R l a b) (dybeRight erratumProp222R l b a) =
        exZ3DynGroup.mul l a b := by
  change ∀ (l : Fin 3) (a b : ZMod 3),
    exZ3CircMul l (dybeLeft erratumProp222R l a b) (dybeRight erratumProp222R l b a) =
      exZ3CircMul l a b
  decide

/-- Erratum 2(a): although `erratumProp222R` satisfies `WeightZero` and all three
compatible-action equations on `exZ3DynGroup`, it violates the DYBE at `l = 0, a = 0, b = 1, c = 0`,
where LHS is `(2, 0, 1)` and RHS is `(2, 2, 1)`. -/
theorem erratum_prop222_dybe_fails :
    ¬ SatisfiesDYBE exZ3DynGroup.toDynSet erratumProp222R := by
  intro h
  have h0 :
      ((2 : ZMod 3), (0 : ZMod 3), (1 : ZMod 3)) =
        ((2 : ZMod 3), (2 : ZMod 3), (1 : ZMod 3)) :=
    h 0 (0 : ZMod 3) (1 : ZMod 3) (0 : ZMod 3)
  revert h0
  decide

/-- The trivial/constant dynamical group on `(ZMod 2, +)` over `PUnit`, used for Erratum 2(b). -/
def zmod2DynGroup : DynGroup PUnit.{1} where
  carrier := ZMod 2
  phi l _ := l
  mul _ a b := a + b
  phi_mul _ _ _ := rfl
  mul_assoc _ a b c := (add_assoc a b c).symm
  one := 0
  one_mul _ := zero_add
  mul_one _ := add_zero
  phi_one _ := rfl
  inv _ a := -a
  mul_inv _ := add_neg_cancel
  inv_mul _ := neg_add_cancel

/-- `zmod2DynGroup` is a constant dynamical group. -/
theorem zmod2DynGroup_isConstant : zmod2DynGroup.IsConstant :=
  fun _ _ ↦ rfl

/-- The non-bijective compatible-action map `R((), (a, b)) = (0, a + b)` on `zmod2DynGroup`. -/
def erratumProp222NonBijR (_ : PUnit.{1}) (p : ZMod 2 × ZMod 2) : ZMod 2 × ZMod 2 :=
  (0, p.1 + p.2)

/-- `erratumProp222NonBijR` satisfies `WeightZero` on `zmod2DynGroup`. -/
theorem erratum_prop222_nonbij_weightZero :
    WeightZero zmod2DynGroup.toDynSet erratumProp222NonBijR :=
  fun _ _ _ ↦ rfl

/-- `erratumProp222NonBijR` satisfies `compatible-action-1` on `zmod2DynGroup`. -/
theorem erratum_prop222_nonbij_compat1 :
    ∀ (l : PUnit.{1}) (a b c : ZMod 2),
      dybeLeft erratumProp222NonBijR l (zmod2DynGroup.mul l a b) c =
        dybeLeft erratumProp222NonBijR l a
          (dybeLeft erratumProp222NonBijR (zmod2DynGroup.phi l a) b c) :=
  fun _ _ _ _ ↦ rfl

/-- `erratumProp222NonBijR` satisfies `compatible-action-2` on `zmod2DynGroup`. -/
theorem erratum_prop222_nonbij_compat2 :
    ∀ (l : PUnit.{1}) (a b c : ZMod 2),
      dybeRight erratumProp222NonBijR l (zmod2DynGroup.mul (zmod2DynGroup.phi l a) b c) a =
        dybeRight erratumProp222NonBijR
          (zmod2DynGroup.phi l (dybeLeft erratumProp222NonBijR l a b)) c
          (dybeRight erratumProp222NonBijR l b a) :=
  fun _ a b c ↦ (add_assoc a b c).symm

/-- `erratumProp222NonBijR` satisfies `compatible-action-3` on `zmod2DynGroup`. -/
theorem erratum_prop222_nonbij_compat3 :
    ∀ (l : PUnit.{1}) (a b : ZMod 2),
      zmod2DynGroup.mul l (dybeLeft erratumProp222NonBijR l a b)
          (dybeRight erratumProp222NonBijR l b a) =
        zmod2DynGroup.mul l a b :=
  fun _ a b ↦ zero_add (a + b)

/-- `erratumProp222NonBijR` satisfies the DYBE on `zmod2DynGroup`. -/
theorem erratum_prop222_nonbij_satisfiesDYBE :
    SatisfiesDYBE zmod2DynGroup.toDynSet erratumProp222NonBijR :=
  satisfiesDYBE_of_compatibleActions_const zmod2DynGroup zmod2DynGroup_isConstant
    erratumProp222NonBijR erratum_prop222_nonbij_compat1 erratum_prop222_nonbij_compat2
    erratum_prop222_nonbij_compat3

/-- Erratum 2(b): `erratumProp222NonBijR ()` fails to be bijective (`(0, 0)` and `(1, 1)` both map
to `(0, 0)`). -/
theorem erratum_prop222_nonbij_not_bijective :
    ¬ Function.Bijective (erratumProp222NonBijR ()) := by
  intro hbij
  have heq : erratumProp222NonBijR () (0, 0) = erratumProp222NonBijR () (1, 1) := by decide
  have h01 : ((0 : ZMod 2), (0 : ZMod 2)) = (1, 1) := hbij.1 heq
  revert h01
  decide

/-- Erratum 2(b): consequently, `erratumProp222NonBijR` is not an isomorphism solution of the DYBE
in the sense of Definition `defi:dYBE`, even on the constant dynamical group `zmod2DynGroup`. -/
theorem erratum_prop222_nonbij_not_solution :
    ¬ IsDYBESolution zmod2DynGroup.toDynSet erratumProp222NonBijR :=
  fun h ↦ erratum_prop222_nonbij_not_bijective (h.2.1 ())

/-! ### Erratum 3: Counterexample to Theorem 2.25 and Corollary 5.10 (lines 858–891, 1936–1942) -/

/-- On `exZ3BraidedDynGroup`, the right DYBE component `ψ^{λ₂}_1` collides on `1` and `2` (both map
to `1 : ZMod 3`). -/
theorem erratum_thm225_right_collision :
    dybeRight exZ3BraidedDynGroup.sigma 1 (1 : ZMod 3) (1 : ZMod 3) =
      dybeRight exZ3BraidedDynGroup.sigma 1 (1 : ZMod 3) (2 : ZMod 3) := by
  rfl

/-- Erratum 3 (Theorem 2.25 `braided-solution`, lines 858–891): the braiding `sigma` of the
non-constant braided dynamical group `exZ3BraidedDynGroup` is not fully non-degenerate. -/
theorem erratum_thm225_not_nondegenerate :
    ¬ IsNondegenerateDYBE exZ3BraidedDynGroup.toDynSet exZ3BraidedDynGroup.sigma := by
  intro h
  have h12 : (1 : ZMod 3) = 2 := (h.2.2 1 (1 : ZMod 3)).1 erratum_thm225_right_collision
  revert h12
  decide

/-- Erratum 3 (Corollary 5.10 `d-skew-brace-solution`, lines 1936–1942): the DYBE solution `RG` of
the non-constant dynamical skew brace `exZ3DynSkewBrace` is not fully non-degenerate. -/
theorem erratum_cor510_not_nondegenerate :
    ¬ IsNondegenerateDYBE exZ3DynSkewBrace.toDynSet exZ3DynSkewBrace.RG := by
  intro h
  have hcoll :
      dybeRight exZ3DynSkewBrace.RG 1 (1 : ZMod 3) (1 : ZMod 3) =
        dybeRight exZ3DynSkewBrace.RG 1 (1 : ZMod 3) (2 : ZMod 3) := rfl
  have h12 : (1 : ZMod 3) = 2 := (h.2.2 1 (1 : ZMod 3)).1 hcoll
  revert h12
  decide

/-! ### Erratum 4: Counterexample to Proposition 2.27 printed inverse formula (line 929) -/

/-- Erratum 4 (Proposition 2.27, `DynGpYBE-final.tex` line 929): on `exZ3DynGroup`, the arrow
`(λ₁, 1)` has target `φ(λ₁, 1) = λ₃ ≠ λ₁`, so the printed inverse `(λ₁, 1⁻^{λ₁})` has source
`λ₁ ≠ λ₃` and cannot be composed with `(λ₁, 1)` in `Q(G)`. -/
theorem erratum_prop227_printed_inv_source_ne_target :
    (0 : Fin 3) ≠ exZ3DynGroup.phi 0 (1 : ZMod 3) := by
  decide

/-! ### Erratum 5: Counterexamples to the printed pullback product and unit (lines 1278–1330) -/

/-- The pullback multiplication printed in `DynGpYBE-final.tex` line 1281, using `ξ^λ_B(y, b)`
rather than `ξ^{φ̃_B(λ, x, a)}_B(y, b)`, instantiated on the relative Rota-Baxter operator
`B = id` (`exZ3DynPostGroup.idRelRotaBaxterOp`) of Example 4.3. -/
def erratumPrintedPullbackMul (l : Fin 3) (p q : ZMod 3 × ZMod 3) : ZMod 3 × ZMod 3 :=
  (xiEquiv exZ3DynPostGroup.subAdjDynGroup exZ3DynPostGroup.toConstDynGroup id l).symm
    ((semidirectDynGroup exZ3DynPostGroup.subAdjAction).mul l
      (xiEquiv exZ3DynPostGroup.subAdjDynGroup exZ3DynPostGroup.toConstDynGroup id l p)
      (xiEquiv exZ3DynPostGroup.subAdjDynGroup exZ3DynPostGroup.toConstDynGroup id l q))

/-- Erratum 5(a): the printed pullback product violates the dynamical-set morphism condition
`φ̃_B(λ, p * q) = φ̃_B(φ̃_B(λ, p), q)` at `l = 0, p = (0, 1), q = (2, 1)` (`0 ≠ 2`), even though
`B = id` is a relative Rota-Baxter operator. -/
theorem erratum_pullback_printed_morphism_fails :
    pullbackPhi exZ3DynPostGroup.subAdjDynGroup exZ3DynPostGroup.toConstDynGroup id 0
        (erratumPrintedPullbackMul 0 ((0 : ZMod 3), (1 : ZMod 3)) ((2 : ZMod 3), (1 : ZMod 3))) ≠
      pullbackPhi exZ3DynPostGroup.subAdjDynGroup exZ3DynPostGroup.toConstDynGroup id
        (pullbackPhi exZ3DynPostGroup.subAdjDynGroup exZ3DynPostGroup.toConstDynGroup id 0
          ((0 : ZMod 3), (1 : ZMod 3)))
        ((2 : ZMod 3), (1 : ZMod 3)) := by
  decide

/-- Erratum 5(b): the printed pullback product violates dynamical associativity at
`l = 0, p = (0, 1), q = (0, 1), r = (1, 0)` (`(1, 1) ≠ (1, 0)`). -/
theorem erratum_pullback_printed_assoc_fails :
    erratumPrintedPullbackMul 0 ((0 : ZMod 3), (1 : ZMod 3))
        (erratumPrintedPullbackMul
          (pullbackPhi exZ3DynPostGroup.subAdjDynGroup exZ3DynPostGroup.toConstDynGroup id 0
            ((0 : ZMod 3), (1 : ZMod 3)))
          ((0 : ZMod 3), (1 : ZMod 3)) ((1 : ZMod 3), (0 : ZMod 3))) ≠
      erratumPrintedPullbackMul 0
        (erratumPrintedPullbackMul 0 ((0 : ZMod 3), (1 : ZMod 3)) ((0 : ZMod 3), (1 : ZMod 3)))
        ((1 : ZMod 3), (0 : ZMod 3)) := by
  decide

/-- Erratum 5(c): consequently, the printed pullback formula does not define a dynamical group
structure on `ZMod 3 × ZMod 3` with structure map `pullbackPhi` and unit `(0, 0)`. -/
theorem erratum_pullback_printed_not_dynGroup :
    ¬ IsDynGroupOps
      (pullbackPhi exZ3DynPostGroup.subAdjDynGroup exZ3DynPostGroup.toConstDynGroup id)
      erratumPrintedPullbackMul ((0 : ZMod 3), (0 : ZMod 3)) :=
  fun h ↦ erratum_pullback_printed_morphism_fails
    (h.1 0 ((0 : ZMod 3), (1 : ZMod 3)) ((2 : ZMod 3), (1 : ZMod 3)))

/-- Erratum 5(d): for the constant map `B _ := 1` on `exZ3DynGroup` (which fails `B(e_H) = e_G`),
the second coordinate `B(e_H)⁻^λ` of the printed unit `(e_H, B(e_H)⁻^λ)` in `DynGpYBE-final.tex`
line 1291 depends on `λ` (`1 ≠ 2` for `λ = 0` vs `λ = 1`). -/
theorem erratum_pullback_unit_depends_on_lambda :
    exZ3DynGroup.inv 0 ((fun _ : ZMod 3 ↦ (1 : ZMod 3)) 0) ≠
      exZ3DynGroup.inv 1 ((fun _ : ZMod 3 ↦ (1 : ZMod 3)) 0) := by
  change exZ3CircInv 0 1 ≠ exZ3CircInv 1 1
  decide

end Papers.arxiv_2509_21708
