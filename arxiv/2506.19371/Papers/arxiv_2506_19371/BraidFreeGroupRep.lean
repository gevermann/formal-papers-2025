module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexis Marin, "$SL(2, \mathbb{Z})$, les
   tresses à trois brins, le tore modulaire et $Aut^{+}(F_{2})$", arXiv:2506.19371 (v1),
   https://arxiv.org/abs/2506.19371v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.GroupTheory.Automorphism.Outer
public import PaperLib.GroupTheory.Braid.BraidCenter
public import Mathlib.GroupTheory.Abelianization.Defs
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Basic
public import Papers.arxiv_2506_19371.AmalgamatedSemidirect
public import Papers.arxiv_2506_19371.BraidArtinPresentation

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Group
import Mathlib.Tactic.Ring

/-!
# Appendix B (Part 1): Braid Representation `Ψ : B₃ →* Aut(F₂)` and Abelianization

This module formalizes the first half of Appendix B (*Les théorèmes de Nielsen de structure et
caractérisation de $Aut^{+}(F_{2})$*) of Alexis Marin, *"$SL(2, \mathbb{Z})$, les tresses à trois
brins, le tore modulaire et $Aut^{+}(F_{2})$"* (`arXiv:2506.19371v1`):

1. **Free group `F₂ = FreeGroup (Fin 2)` and inner automorphisms `Int(F₂)`** (lines 801–825):
   defines the canonical generators `genU` (`u = t₁`) and `genV` (`v = t₂`), the Bourbaki
   commutator `commUV = [u, v] = u⁻¹ v⁻¹ u v`, proves that `commUV` has infinite order, and
   constructs the inner-automorphism isomorphism `innerAutEquiv : F₂ ≃* MulAut.innerAut F₂`.
2. **Appendix B Proposition — Braid representation `Ψ : B₃ →* Aut(F₂)`** (lines 827–848 &
   881–935): constructs the automorphisms `alphaAut` (`(u, v) ↦ (u, u⁻¹ v)`) and `betaAut`
   (`(u, v) ↦ (v u, v)`), proves the braid relation `alphaAut * betaAut * alphaAut =
   betaAut * alphaAut * betaAut =: sAut`, establishes the generator formulas for `sAut`, `sAut ^ 2`,
   and `sAut ^ 4 = MulAut.conj commUV`, defines `braid3ToAutF2 : BraidGroup 3 →* MulAut F₂`, and
   proves its injectivity (`braid3ToAutF2_injective`).
3. **Abelianization `ρ : Aut(F₂) →* GL(2, ℤ)` and subgroup `Aut⁺(F₂)`** (lines 250–258 &
   1099–1113): constructs `abelianizationFreeGroupEquiv` identifying `Abelianization (FreeGroup
   (Fin n))` with `Fin n → ℤ`, defines the induced matrix representation `endAbelianMat` and
   `autAbelianHom : MulAut (FreeGroup (Fin n)) →* GL(n, ℤ)`, defines `IsDirectEnd` and
   `AutPlusF2 = ρ⁻¹(SL(2, ℤ))`, proves `autAbelianHom (braid3ToAutF2 b) = toGL (braid3ToSL2Z b)`,
   and shows that both `MulAut.innerAut F₂` and `braid3ToAutF2.range` lie in `AutPlusF2`.
4. **Subgroup `H = Int(F₂) · Ψ(B₃)`, amalgamated semidirect product, and Remarks (2)–(3)**
   (lines 856–879 & 1202–1266): defines `nielsenSubgroupH = Int(F₂) ⊔ Ψ(B₃) ≤ AutPlusF2`, proves
   `Int(F₂) ⊓ Ψ(B₃) = ⟨MulAut.conj commUV⟩`, constructs the amalgamated semidirect product
   isomorphism `amalgamatedSemidirectEquivNielsenH`, proves Remark (2) (`remarkTwoAut3` in
   `ker(ρ₃) \ Int(F₃)`), and proves Remark (3) (commutator conditions `(Cw)` on `H` and `(C₁)` on
   `Ψ(B₃)`).

## Main declarations

- `genU`, `genV`, `commUV`, `orderOf_commUV`, `innerAutEquiv`: free group `F₂`, commutator `[u, v]`,
  and isomorphism `F₂ ≃* MulAut.innerAut F₂`.
- `alphaAut`, `betaAut`, `alphaAut_braid_betaAut`, `sAut`, `sAut_genU`, `sAut_genV`,
  `sAut_sq_genU`, `sAut_sq_genV`, `sAut_pow_four`, `braid3ToAutF2`, `braid3ToAutF2_halfTwist`,
  `braid3ToAutF2_fullTwist`, `braid3ToAutF2_fullTwist_sq`, `braid3ToAutF2_injective`:
  faithful braid representation `Ψ : B₃ →* Aut(F₂)` (Appendix B Proposition).
- `abelianizationFreeGroupMulEquiv`, `abelianizationFreeGroupEquiv`, `endAbelianMat`,
  `endAbelianMat_comp`, `autAbelianHom`, `IsDirectEnd`, `AutPlusF2`,
  `autAbelianHom_braid3ToAutF2`, `braid3ToAutF2_range_le_autPlusF2`,
  `innerAut_le_ker_autAbelianHom`, `innerAut_le_autPlusF2`: abelianization representation `ρ`
  and direct automorphism subgroup `Aut⁺(F₂)`.
- `nielsenSubgroupH`, `nielsenSubgroupH_le_autPlusF2`, `innerAut_inf_braid3ToAutF2_range`,
  `braid3ConjInnerAutHom`, `amalgCenterHomBraid3`, `amalgCenterHomInnerAut`,
  `amalgamatedSemidirectEquivNielsenH`: amalgamated semidirect product decomposition of `H`.
- `remarkTwoAut3`, `remarkTwoAut3_mem_ker_autAbelianHom`, `remarkTwoAut3_notMem_innerAut`,
  `PreservesCommConj`, `FixesComm`, `preservesCommConj_of_mem_nielsenSubgroupH`,
  `fixesComm_of_mem_braid3Range`: Appendix B *Remarques* (2) and (3).

## Source correspondence

- `Artin-Cerf-Nielsen_pour_92_de_Po-latex.tex`
  (`arXiv:2506.19371v1`, French original):
  - Lines 250–258 & 1099–1113 (Appendix B *Définition*): `abelianizationFreeGroupEquiv`,
    `endAbelianMat`, `autAbelianHom`, `IsDirectEnd`, `AutPlusF2`.
  - Lines 801–825: `genU`, `genV`, `commUV`, `innerAutEquiv`.
  - Lines 827–848 & 881–935: Appendix B *Proposition* (`alphaAut`, `betaAut`,
    `alphaAut_braid_betaAut`, `sAut`, `sAut_genU`, `sAut_genV`, `sAut_sq_genU`, `sAut_sq_genV`,
    `sAut_pow_four`, `braid3ToAutF2`, `braid3ToAutF2_injective`).
  - Lines 856–879 & 1145: `nielsenSubgroupH`, `nielsenSubgroupH_le_autPlusF2`,
    `innerAut_inf_braid3ToAutF2_range`, `amalgamatedSemidirectEquivNielsenH`.
  - Lines 1202–1234: Appendix B *Remarque* (2) (`remarkTwoAut3`,
    `remarkTwoAut3_mem_ker_autAbelianHom`, `remarkTwoAut3_notMem_innerAut`).
  - Lines 1237–1266: Appendix B *Remarque* (3) (`PreservesCommConj`, `FixesComm`,
    `preservesCommConj_of_mem_nielsenSubgroupH`, `fixesComm_of_mem_braid3Range`).

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2506_19371

open TauCeti TauCeti.BraidGroup
open scoped MatrixGroups

/-! ### 1. Free Group `F₂ = FreeGroup (Fin 2)` and Inner Automorphisms `Int(F₂)` -/

section FreeGroupTwoAndInnerAut

/-- The first standard generator `u = t₁` of `F₂ = FreeGroup (Fin 2)`. -/
def genU : FreeGroup (Fin 2) :=
  FreeGroup.of 0

/-- Definitional unfolding of `genU`. -/
theorem genU_def : genU = FreeGroup.of 0 := rfl

/-- The second standard generator `v = t₂` of `F₂ = FreeGroup (Fin 2)`. -/
def genV : FreeGroup (Fin 2) :=
  FreeGroup.of 1

/-- Definitional unfolding of `genV`. -/
theorem genV_def : genV = FreeGroup.of 1 := rfl

/-- The Bourbaki commutator `[u, v] = u⁻¹ * v⁻¹ * u * v` in `F₂ = FreeGroup (Fin 2)`. -/
def commUV : FreeGroup (Fin 2) :=
  genU⁻¹ * genV⁻¹ * genU * genV

/-- Definitional unfolding of `commUV`. -/
theorem commUV_def : commUV = genU⁻¹ * genV⁻¹ * genU * genV := rfl

/-- Extensionality for group homomorphisms out of `FreeGroup (Fin 2)` on `genU` and `genV`. -/
theorem freeGroup2_hom_ext {G : Type*} [Group G] {f g : FreeGroup (Fin 2) →* G}
    (hu : f genU = g genU) (hv : f genV = g genV) : f = g := by
  refine FreeGroup.ext_hom f g fun i ↦ ?_
  fin_cases i
  · exact hu
  · exact hv

/-- Extensionality for automorphisms of `FreeGroup (Fin 2)` on `genU` and `genV`. -/
theorem freeGroup2_mulAut_ext {f g : MulAut (FreeGroup (Fin 2))}
    (hu : f genU = g genU) (hv : f genV = g genV) : f = g :=
  MulEquiv.toMonoidHom_injective (freeGroup2_hom_ext hu hv)

private def affineTestU : GL (Fin 2) ℤ where
  val := !![1, 1; 0, 1]
  inv := !![1, -1; 0, 1]
  val_inv := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
  inv_val := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]

private def affineTestV : GL (Fin 2) ℤ where
  val := !![-1, 0; 0, 1]
  inv := !![-1, 0; 0, 1]
  val_inv := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
  inv_val := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]

private def affineTestHom : FreeGroup (Fin 2) →* GL (Fin 2) ℤ :=
  FreeGroup.lift fun i : Fin 2 ↦ if i = 0 then affineTestU else affineTestV

private lemma affineTestHom_commUV :
    (affineTestHom commUV : Matrix (Fin 2) (Fin 2) ℤ) = !![1, -2; 0, 1] := by
  have hu : affineTestHom genU = affineTestU := by simp [affineTestHom, genU]
  have hv : affineTestHom genV = affineTestV := by simp [affineTestHom, genV]
  rw [commUV_def, map_mul, map_mul, map_mul, map_inv, map_inv, hu, hv]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [affineTestU, affineTestV, Matrix.mul_apply, Fin.sum_univ_two]

private lemma affineTestHom_commUV_pow (n : ℕ) :
    (affineTestHom (commUV ^ n) : Matrix (Fin 2) (Fin 2) ℤ) = !![1, -2 * (n : ℤ); 0, 1] := by
  induction n with
  | zero =>
    simp only [pow_zero, map_one, Units.val_one, Nat.cast_zero, mul_zero]
    ext i j
    fin_cases i <;> fin_cases j <;> simp
  | succ k ih =>
    rw [pow_succ, map_mul, Units.val_mul, ih, affineTestHom_commUV]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two]; ring

/-- The commutator `commUV = [u, v]` has infinite order in `FreeGroup (Fin 2)`. -/
theorem orderOf_commUV : orderOf commUV = 0 := by
  refine orderOf_eq_zero_iff'.mpr fun n hn hpow ↦ ?_
  have hmat :=
    congrArg (fun x : FreeGroup (Fin 2) ↦ (affineTestHom x : Matrix (Fin 2) (Fin 2) ℤ) 0 1) hpow
  rw [affineTestHom_commUV_pow] at hmat
  simp at hmat
  omega

/-- Any nonzero integer power of `commUV` is nontrivial. -/
theorem commUV_zpow_ne_one {k : ℤ} (hk : k ≠ 0) : commUV ^ k ≠ 1 := by
  intro h
  have hnat : commUV ^ k.natAbs = 1 := by
    rcases Int.natAbs_eq k with hpos | hneg
    · have hk' : (k.natAbs : ℤ) = k := hpos.symm
      rw [← zpow_natCast, hk', h]
    · have hk' : ((k.natAbs : ℤ)) = -k := by omega
      rw [← zpow_natCast, hk', zpow_neg, h, inv_one]
  have h0 : k.natAbs = 0 := by
    by_contra hne
    exact orderOf_eq_zero_iff'.mp orderOf_commUV k.natAbs (Nat.pos_of_ne_zero hne) hnat
  exact hk (Int.natAbs_eq_zero.mp h0)

/-- The canonical isomorphism `φ : F₂ ≃* Int(F₂)` sending `x` to inner conjugation
`y ↦ x * y * x⁻¹`. -/
noncomputable def innerAutEquiv : FreeGroup (Fin 2) ≃* MulAut.innerAut (FreeGroup (Fin 2)) :=
  MulEquiv.ofBijective
    ({ toFun := fun x ↦ ⟨MulAut.conj x, x, rfl⟩
       map_one' := Subtype.ext (map_one MulAut.conj)
       map_mul' := fun x y ↦ Subtype.ext (map_mul MulAut.conj x y) } :
      FreeGroup (Fin 2) →* MulAut.innerAut (FreeGroup (Fin 2)))
    ⟨fun x y hxy ↦ by
      have hxy' : MulAut.conj x = MulAut.conj y := congrArg Subtype.val hxy
      have hconj : MulAut.conj (x⁻¹ * y) = 1 := by
        rw [map_mul, map_inv, hxy', inv_mul_cancel]
      exact inv_mul_eq_one.mp (eq_one_of_mulAut_conj_eq_one_freeGroup le_rfl hconj),
    fun ⟨_, x, rfl⟩ ↦ ⟨x, rfl⟩⟩

/-- Definitional unfolding of `innerAutEquiv`. -/
theorem innerAutEquiv_def (x : FreeGroup (Fin 2)) :
    innerAutEquiv x = ⟨MulAut.conj x, x, rfl⟩ := rfl

/-- Coercing `innerAutEquiv x` to `MulAut (FreeGroup (Fin 2))` yields `MulAut.conj x`. -/
@[simp, grind =]
theorem innerAutEquiv_apply_coe (x : FreeGroup (Fin 2)) :
    (innerAutEquiv x : MulAut (FreeGroup (Fin 2))) = MulAut.conj x := rfl

end FreeGroupTwoAndInnerAut

/-! ### 2. Appendix B Proposition: Braid Representation `Ψ : B₃ →* Aut(F₂)` -/

section BraidRepresentation

/-- The automorphism `α ∈ Aut(F₂)` sending `(u, v) ↦ (u, u⁻¹ * v)`. -/
def alphaAut : MulAut (FreeGroup (Fin 2)) :=
  MonoidHom.toMulEquiv
    (FreeGroup.lift fun i : Fin 2 ↦ if i = 0 then genU else genU⁻¹ * genV)
    (FreeGroup.lift fun i : Fin 2 ↦ if i = 0 then genU else genU * genV)
    (freeGroup2_hom_ext (by simp [genU]) (by simp [genU, genV]))
    (freeGroup2_hom_ext (by simp [genU]) (by simp [genU, genV]))

/-- Definitional unfolding of `alphaAut`. -/
theorem alphaAut_def :
    alphaAut =
      MonoidHom.toMulEquiv
        (FreeGroup.lift fun i : Fin 2 ↦ if i = 0 then genU else genU⁻¹ * genV)
        (FreeGroup.lift fun i : Fin 2 ↦ if i = 0 then genU else genU * genV)
        (freeGroup2_hom_ext (by simp [genU]) (by simp [genU, genV]))
        (freeGroup2_hom_ext (by simp [genU]) (by simp [genU, genV])) := rfl

/-- `alphaAut` fixes `genU`. -/
@[simp, grind =]
theorem alphaAut_genU : alphaAut genU = genU := by
  simp [alphaAut, genU]

/-- `alphaAut` maps `genV` to `genU⁻¹ * genV`. -/
@[simp, grind =]
theorem alphaAut_genV : alphaAut genV = genU⁻¹ * genV := by
  simp [alphaAut, genU, genV]

/-- `alphaAut.symm` fixes `genU`. -/
@[simp, grind =]
theorem alphaAut_symm_genU : alphaAut.symm genU = genU := by
  simp [alphaAut, genU]

/-- `alphaAut.symm` maps `genV` to `genU * genV`. -/
@[simp, grind =]
theorem alphaAut_symm_genV : alphaAut.symm genV = genU * genV := by
  simp [alphaAut, genU, genV]

/-- `alphaAut` fixes `FreeGroup.of 0`. -/
@[simp, grind =]
theorem alphaAut_of_zero : alphaAut (FreeGroup.of (0 : Fin 2)) = genU :=
  alphaAut_genU

/-- `alphaAut` maps `FreeGroup.of 1` to `genU⁻¹ * genV`. -/
@[simp, grind =]
theorem alphaAut_of_one : alphaAut (FreeGroup.of (1 : Fin 2)) = genU⁻¹ * genV :=
  alphaAut_genV

/-- The automorphism `β ∈ Aut(F₂)` sending `(u, v) ↦ (v * u, v)`. -/
def betaAut : MulAut (FreeGroup (Fin 2)) :=
  MonoidHom.toMulEquiv
    (FreeGroup.lift fun i : Fin 2 ↦ if i = 0 then genV * genU else genV)
    (FreeGroup.lift fun i : Fin 2 ↦ if i = 0 then genV⁻¹ * genU else genV)
    (freeGroup2_hom_ext (by simp [genU, genV]) (by simp [genV]))
    (freeGroup2_hom_ext (by simp [genU, genV]) (by simp [genV]))

/-- Definitional unfolding of `betaAut`. -/
theorem betaAut_def :
    betaAut =
      MonoidHom.toMulEquiv
        (FreeGroup.lift fun i : Fin 2 ↦ if i = 0 then genV * genU else genV)
        (FreeGroup.lift fun i : Fin 2 ↦ if i = 0 then genV⁻¹ * genU else genV)
        (freeGroup2_hom_ext (by simp [genU, genV]) (by simp [genV]))
        (freeGroup2_hom_ext (by simp [genU, genV]) (by simp [genV])) := rfl

/-- `betaAut` maps `genU` to `genV * genU`. -/
@[simp, grind =]
theorem betaAut_genU : betaAut genU = genV * genU := by
  simp [betaAut, genU, genV]

/-- `betaAut` fixes `genV`. -/
@[simp, grind =]
theorem betaAut_genV : betaAut genV = genV := by
  simp [betaAut, genV]

/-- `betaAut.symm` maps `genU` to `genV⁻¹ * genU`. -/
@[simp, grind =]
theorem betaAut_symm_genU : betaAut.symm genU = genV⁻¹ * genU := by
  simp [betaAut, genU, genV]

/-- `betaAut.symm` fixes `genV`. -/
@[simp, grind =]
theorem betaAut_symm_genV : betaAut.symm genV = genV := by
  simp [betaAut, genV]

/-- `betaAut` maps `FreeGroup.of 0` to `genV * genU`. -/
@[simp, grind =]
theorem betaAut_of_zero : betaAut (FreeGroup.of (0 : Fin 2)) = genV * genU :=
  betaAut_genU

/-- `betaAut` fixes `FreeGroup.of 1`. -/
@[simp, grind =]
theorem betaAut_of_one : betaAut (FreeGroup.of (1 : Fin 2)) = genV :=
  betaAut_genV

/-- The automorphisms `alphaAut` and `betaAut` satisfy the Artin braid relation. -/
theorem alphaAut_braid_betaAut :
    alphaAut * betaAut * alphaAut = betaAut * alphaAut * betaAut := by
  refine freeGroup2_mulAut_ext ?_ ?_
  · change alphaAut (betaAut (alphaAut genU)) = betaAut (alphaAut (betaAut genU))
    simp only [map_mul, map_inv, alphaAut_genU, alphaAut_genV, betaAut_genU, betaAut_genV]
    group
  · change alphaAut (betaAut (alphaAut genV)) = betaAut (alphaAut (betaAut genV))
    simp only [map_mul, map_inv, alphaAut_genU, alphaAut_genV, betaAut_genU, betaAut_genV]
    group

/-- The half-twist automorphism `s = α * β * α ∈ Aut(F₂)`. -/
def sAut : MulAut (FreeGroup (Fin 2)) :=
  alphaAut * betaAut * alphaAut

/-- Definitional unfolding of `sAut`. -/
theorem sAut_def : sAut = alphaAut * betaAut * alphaAut := rfl

/-- `sAut` maps `genU` to `genU⁻¹ * genV * genU` (`v^u`). -/
@[simp, grind =]
theorem sAut_genU : sAut genU = genU⁻¹ * genV * genU := by
  change alphaAut (betaAut (alphaAut genU)) = genU⁻¹ * genV * genU
  simp only [map_mul, alphaAut_genU, alphaAut_genV, betaAut_genU]

/-- `sAut` maps `genV` to `genU⁻¹`. -/
@[simp, grind =]
theorem sAut_genV : sAut genV = genU⁻¹ := by
  change alphaAut (betaAut (alphaAut genV)) = genU⁻¹
  simp only [map_mul, map_inv, alphaAut_genU, alphaAut_genV, betaAut_genU, betaAut_genV]
  group

/-- `sAut ^ 2` maps `genU` to `(genV * genU)⁻¹ * genU⁻¹ * (genV * genU)`. -/
@[simp, grind =]
theorem sAut_sq_genU : (sAut ^ 2) genU = (genV * genU)⁻¹ * genU⁻¹ * (genV * genU) := by
  change sAut (sAut genU) = (genV * genU)⁻¹ * genU⁻¹ * (genV * genU)
  simp only [map_mul, map_inv, sAut_genU, sAut_genV]
  group

/-- `sAut ^ 2` maps `genV` to `(genV * genU)⁻¹ * genV⁻¹ * (genV * genU)`. -/
@[simp, grind =]
theorem sAut_sq_genV : (sAut ^ 2) genV = (genV * genU)⁻¹ * genV⁻¹ * (genV * genU) := by
  change sAut (sAut genV) = (genV * genU)⁻¹ * genV⁻¹ * (genV * genU)
  simp only [map_inv, sAut_genU, sAut_genV]
  group

/-- `sAut ^ 4` equals the inner automorphism `MulAut.conj commUV` (`φ_{[u, v]}`). -/
theorem sAut_pow_four : sAut ^ 4 = MulAut.conj commUV := by
  have h4 (x : FreeGroup (Fin 2)) : (sAut ^ 4) x = sAut (sAut (sAut (sAut x))) := rfl
  refine freeGroup2_mulAut_ext ?_ ?_
  · rw [h4, MulAut.conj_apply, commUV_def]
    simp only [map_mul, map_inv, sAut_genU, sAut_genV]
    group
  · rw [h4, MulAut.conj_apply, commUV_def]
    simp only [map_mul, map_inv, sAut_genU, sAut_genV]
    group

/-- The braid representation `Ψ : B₃ →* Aut(F₂)` sending `sigma 0 ↦ alphaAut` and
`sigma 1 ↦ betaAut`. -/
def braid3ToAutF2 : BraidGroup 3 →* MulAut (FreeGroup (Fin 2)) :=
  liftBraid3 alphaAut betaAut alphaAut_braid_betaAut

/-- Definitional unfolding of `braid3ToAutF2`. -/
theorem braid3ToAutF2_def :
    braid3ToAutF2 = liftBraid3 alphaAut betaAut alphaAut_braid_betaAut := rfl

/-- `braid3ToAutF2` maps `sigma 0` to `alphaAut`. -/
@[simp, grind =]
theorem braid3ToAutF2_sigma_zero :
    braid3ToAutF2 (sigma (0 : Fin (3 - 1))) = alphaAut :=
  liftBraid3_sigma_zero ..

/-- `braid3ToAutF2` maps `sigma 1` to `betaAut`. -/
@[simp, grind =]
theorem braid3ToAutF2_sigma_one :
    braid3ToAutF2 (sigma (1 : Fin (3 - 1))) = betaAut :=
  liftBraid3_sigma_one ..

/-- `braid3ToAutF2` maps the Garside half-twist `halfTwist 3` to `sAut`. -/
@[simp, grind =]
theorem braid3ToAutF2_halfTwist :
    braid3ToAutF2 (halfTwist 3) = sAut := by
  rw [halfTwist_three, map_mul, map_mul, braid3ToAutF2_sigma_zero, braid3ToAutF2_sigma_one,
    sAut_def]

/-- `braid3ToAutF2` maps the Garside full twist `fullTwist 3` to `sAut ^ 2`. -/
@[simp, grind =]
theorem braid3ToAutF2_fullTwist :
    braid3ToAutF2 (fullTwist 3) = sAut ^ 2 := by
  rw [fullTwist_def, map_pow, braid3ToAutF2_halfTwist]

/-- `braid3ToAutF2` maps `fullTwist 3 ^ 2` (`s⁴`) to `MulAut.conj commUV`. -/
@[grind =]
theorem braid3ToAutF2_fullTwist_sq :
    braid3ToAutF2 (fullTwist 3 ^ 2) = MulAut.conj commUV := by
  rw [map_pow, braid3ToAutF2_fullTwist, ← pow_mul, sAut_pow_four]

end BraidRepresentation

/-! ### 3. Abelianization `ρ : Aut(F₂) →* GL(2, ℤ)` and Subgroup `Aut⁺(F₂)` -/

section AbelianizationRepresentation

/-- Multiplicative abelianization isomorphism
`Abelianization (FreeGroup (Fin n)) ≃* Multiplicative (Fin n → ℤ)` sending
`Abelianization.of (FreeGroup.of i)` to `Multiplicative.ofAdd (Pi.single i 1)`. -/
def abelianizationFreeGroupMulEquiv {n : ℕ} :
    Group.Abelianization (FreeGroup (Fin n)) ≃* Multiplicative (Fin n → ℤ) where
  toFun := Group.Abelianization.lift
    (FreeGroup.lift fun i : Fin n ↦ Multiplicative.ofAdd (Pi.single i (1 : ℤ)))
  invFun v := ∏ i : Fin n, (Group.Abelianization.of (FreeGroup.of i)) ^ (Multiplicative.toAdd v i)
  left_inv := by
    have hcomp :
        (MonoidHom.mk'
          (fun v : Multiplicative (Fin n → ℤ) ↦
            ∏ i : Fin n, (Group.Abelianization.of (FreeGroup.of i)) ^ (Multiplicative.toAdd v i))
          (fun u v ↦ by
            simp only [toAdd_mul, Pi.add_apply, zpow_add, Finset.prod_mul_distrib])).comp
          (Group.Abelianization.lift
            (FreeGroup.lift fun i : Fin n ↦ Multiplicative.ofAdd (Pi.single i (1 : ℤ)))) =
        MonoidHom.id (Group.Abelianization (FreeGroup (Fin n))) := by
      refine Group.Abelianization.hom_ext _ _ (FreeGroup.ext_hom _ _ fun i ↦ ?_)
      simp only [MonoidHom.comp_apply, MonoidHom.id_apply, Group.Abelianization.lift_apply_of,
        FreeGroup.lift_apply_of, MonoidHom.mk'_apply, toAdd_ofAdd]
      rw [Finset.prod_eq_single i]
      · simp
      · intro j _ hji
        simp [Pi.single_eq_of_ne hji]
      · intro hi
        exact absurd (Finset.mem_univ i) hi
    exact DFunLike.congr_fun hcomp
  right_inv v := by
    simp only [map_prod, map_zpow, Group.Abelianization.lift_apply_of, FreeGroup.lift_apply_of]
    apply Multiplicative.toAdd.injective
    ext j
    simp only [toAdd_prod, toAdd_zpow, toAdd_ofAdd, smul_eq_mul, Finset.sum_apply,
      Pi.smul_apply, Pi.single_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq,
      Finset.mem_univ, ↓reduceIte]
  map_mul' := map_mul _

/-- Additive abelianization isomorphism
`Additive (Abelianization (FreeGroup (Fin n))) ≃+ (Fin n → ℤ)` sending
`Additive.ofMul (Abelianization.of (FreeGroup.of i))` to `Pi.single i 1`. -/
def abelianizationFreeGroupEquiv {n : ℕ} :
    Additive (Group.Abelianization (FreeGroup (Fin n))) ≃+ (Fin n → ℤ) where
  toFun x := Multiplicative.toAdd (abelianizationFreeGroupMulEquiv (Additive.toMul x))
  invFun v := Additive.ofMul (abelianizationFreeGroupMulEquiv.symm (Multiplicative.ofAdd v))
  left_inv x := by simp
  right_inv v := by simp
  map_add' x y := by simp

/-- Definitional unfolding of `abelianizationFreeGroupEquiv`. -/
theorem abelianizationFreeGroupEquiv_def {n : ℕ}
    (x : Additive (Group.Abelianization (FreeGroup (Fin n)))) :
    abelianizationFreeGroupEquiv x =
      Multiplicative.toAdd (abelianizationFreeGroupMulEquiv (Additive.toMul x)) := rfl

/-- `abelianizationFreeGroupEquiv` maps `Additive.ofMul (Abelianization.of (FreeGroup.of i))` to
`Pi.single i 1`. -/
@[simp, grind =]
theorem abelianizationFreeGroupEquiv_of {n : ℕ} (i : Fin n) :
    abelianizationFreeGroupEquiv (Additive.ofMul (Group.Abelianization.of (FreeGroup.of i))) =
      Pi.single i 1 := by
  simp [abelianizationFreeGroupEquiv, abelianizationFreeGroupMulEquiv]

/-- The `n × n` integer matrix induced on the abelianization `ℤⁿ` by an endomorphism
`f : FreeGroup (Fin n) →* FreeGroup (Fin n)`, whose `j`-th column is `ab(f(x_j))`. -/
def endAbelianMat {n : ℕ} (f : FreeGroup (Fin n) →* FreeGroup (Fin n)) :
    Matrix (Fin n) (Fin n) ℤ :=
  Matrix.of fun i j ↦
    abelianizationFreeGroupEquiv (Additive.ofMul (Group.Abelianization.of (f (FreeGroup.of j)))) i

/-- Definitional unfolding of `endAbelianMat`. -/
theorem endAbelianMat_def {n : ℕ} (f : FreeGroup (Fin n) →* FreeGroup (Fin n)) :
    endAbelianMat f =
      Matrix.of fun i j ↦
        abelianizationFreeGroupEquiv
          (Additive.ofMul (Group.Abelianization.of (f (FreeGroup.of j)))) i := rfl

/-- `endAbelianMat` intertwines `f` with matrix-vector multiplication on `ℤⁿ`. -/
theorem abelianizationFreeGroupEquiv_map {n : ℕ} (f : FreeGroup (Fin n) →* FreeGroup (Fin n))
    (w : FreeGroup (Fin n)) :
    abelianizationFreeGroupEquiv (Additive.ofMul (Group.Abelianization.of (f w))) =
      (endAbelianMat f).mulVec
        (abelianizationFreeGroupEquiv (Additive.ofMul (Group.Abelianization.of w))) := by
  let lhs : FreeGroup (Fin n) →* Multiplicative (Fin n → ℤ) :=
    { toFun := fun x ↦
        Multiplicative.ofAdd
          (abelianizationFreeGroupEquiv (Additive.ofMul (Group.Abelianization.of (f x))))
      map_one' := by simp
      map_mul' := fun x y ↦ by simp [ofMul_mul, ofAdd_add] }
  let rhs : FreeGroup (Fin n) →* Multiplicative (Fin n → ℤ) :=
    { toFun := fun x ↦
        Multiplicative.ofAdd
          ((endAbelianMat f).mulVec
            (abelianizationFreeGroupEquiv (Additive.ofMul (Group.Abelianization.of x))))
      map_one' := by simp
      map_mul' := fun x y ↦ by simp [ofMul_mul, Matrix.mulVec_add, ofAdd_add] }
  have heq : lhs = rhs := by
    refine FreeGroup.ext_hom lhs rhs fun j ↦ ?_
    apply Multiplicative.toAdd.injective
    ext i
    simp [lhs, rhs, endAbelianMat]
  exact congrArg Multiplicative.toAdd (DFunLike.congr_fun heq w)

/-- `endAbelianMat` maps the identity endomorphism to the identity matrix `1`. -/
@[simp, grind =]
theorem endAbelianMat_id (n : ℕ) :
    endAbelianMat (MonoidHom.id (FreeGroup (Fin n))) = 1 := by
  ext i j
  simp [endAbelianMat, Matrix.one_apply, Pi.single_apply]

/-- `endAbelianMat` is multiplicative under composition of endomorphisms. -/
theorem endAbelianMat_comp {n : ℕ} (g f : FreeGroup (Fin n) →* FreeGroup (Fin n)) :
    endAbelianMat (g.comp f) = endAbelianMat g * endAbelianMat f := by
  ext i j
  simp only [endAbelianMat, Matrix.of_apply, MonoidHom.comp_apply,
    abelianizationFreeGroupEquiv_map g (f (FreeGroup.of j)), Matrix.mulVec, dotProduct,
    Matrix.mul_apply]

/-- The abelianization representation `ρₙ : Aut(Fₙ) →* GL(n, ℤ)`. -/
def autAbelianHom {n : ℕ} : MulAut (FreeGroup (Fin n)) →* GL (Fin n) ℤ where
  toFun φ :=
    { val := endAbelianMat φ.toMonoidHom
      inv := endAbelianMat φ.symm.toMonoidHom
      val_inv := by
        have hid : φ.toMonoidHom.comp φ.symm.toMonoidHom = MonoidHom.id _ :=
          MonoidHom.ext fun x ↦ φ.apply_symm_apply x
        rw [← endAbelianMat_comp, hid, endAbelianMat_id]
      inv_val := by
        have hid : φ.symm.toMonoidHom.comp φ.toMonoidHom = MonoidHom.id _ :=
          MonoidHom.ext fun x ↦ φ.symm_apply_apply x
        rw [← endAbelianMat_comp, hid, endAbelianMat_id] }
  map_one' := Units.ext (endAbelianMat_id n)
  map_mul' φ ψ := Units.ext (endAbelianMat_comp φ.toMonoidHom ψ.toMonoidHom)

/-- Underlying matrix of `autAbelianHom φ`. -/
@[simp, grind =]
theorem coe_autAbelianHom {n : ℕ} (φ : MulAut (FreeGroup (Fin n))) :
    (autAbelianHom φ : Matrix (Fin n) (Fin n) ℤ) = endAbelianMat φ.toMonoidHom := rfl

/-- An endomorphism `f : F₂ →* F₂` is *direct* if `det(ab(f)) > 0` (Appendix B Definition). -/
def IsDirectEnd (f : FreeGroup (Fin 2) →* FreeGroup (Fin 2)) : Prop :=
  0 < (endAbelianMat f).det

/-- Definitional equivalence for `IsDirectEnd`. -/
theorem isDirectEnd_def (f : FreeGroup (Fin 2) →* FreeGroup (Fin 2)) :
    IsDirectEnd f ↔ 0 < (endAbelianMat f).det := Iff.rfl

/-- The direct automorphism subgroup `Aut⁺(F₂) = ρ⁻¹(SL(2, ℤ)) ≤ Aut(F₂)`. -/
def AutPlusF2 : Subgroup (MulAut (FreeGroup (Fin 2))) :=
  Subgroup.comap (autAbelianHom (n := 2))
    (Matrix.SpecialLinearGroup.toGL (n := Fin 2) (R := ℤ)).range

/-- Definitional unfolding of `AutPlusF2`. -/
theorem autPlusF2_def :
    AutPlusF2 =
      Subgroup.comap (autAbelianHom (n := 2))
        (Matrix.SpecialLinearGroup.toGL (n := Fin 2) (R := ℤ)).range := rfl

/-- Membership in `AutPlusF2` is equivalent to having abelianization determinant `1`. -/
theorem mem_autPlusF2_iff (φ : MulAut (FreeGroup (Fin 2))) :
    φ ∈ AutPlusF2 ↔ (autAbelianHom φ : Matrix (Fin 2) (Fin 2) ℤ).det = 1 := by
  constructor
  · rintro ⟨M, hM⟩
    rw [← hM]
    exact M.prop
  · intro hdet
    refine ⟨⟨(autAbelianHom φ : Matrix (Fin 2) (Fin 2) ℤ), hdet⟩, ?_⟩
    ext i j
    rfl

/-- `endAbelianMat ↑alphaAut` equals the upper parabolic matrix `matA`. -/
@[simp, grind =]
theorem endAbelianMat_alphaAut :
    endAbelianMat (alphaAut : FreeGroup (Fin 2) →* FreeGroup (Fin 2)) =
      (matA : Matrix (Fin 2) (Fin 2) ℤ) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [endAbelianMat, genU_def, genV_def, ofMul_mul]

/-- `endAbelianMat ↑betaAut` equals the lower parabolic matrix `matB`. -/
@[simp, grind =]
theorem endAbelianMat_betaAut :
    endAbelianMat (betaAut : FreeGroup (Fin 2) →* FreeGroup (Fin 2)) =
      (matB : Matrix (Fin 2) (Fin 2) ℤ) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [endAbelianMat, genU_def, genV_def, ofMul_mul]

/-- The abelianization representation `ρ` intertwines `Ψ : B₃ →* Aut(F₂)` with the Artin
representation `braid3ToSL2Z : B₃ →* SL(2, ℤ)`. -/
theorem autAbelianHom_braid3ToAutF2 (b : BraidGroup 3) :
    autAbelianHom (braid3ToAutF2 b) = Matrix.SpecialLinearGroup.toGL (braid3ToSL2Z b) := by
  let lhs : BraidGroup 3 →* GL (Fin 2) ℤ := autAbelianHom.comp braid3ToAutF2
  let rhs : BraidGroup 3 →* GL (Fin 2) ℤ :=
    (Matrix.SpecialLinearGroup.toGL (n := Fin 2) (R := ℤ)).comp braid3ToSL2Z
  have heq : lhs = rhs := by
    refine BraidGroup.hom_ext fun i ↦ ?_
    fin_cases i
    · change autAbelianHom (braid3ToAutF2 (sigma (0 : Fin (3 - 1)))) =
        Matrix.SpecialLinearGroup.toGL (braid3ToSL2Z (sigma (0 : Fin (3 - 1))))
      rw [braid3ToAutF2_sigma_zero, braid3ToSL2Z_sigma_zero]
      apply Units.ext
      simp only [coe_autAbelianHom, MulEquiv.toMonoidHom_eq_coe, endAbelianMat_alphaAut,
        Matrix.SpecialLinearGroup.coe_GL_coe_matrix]
    · change autAbelianHom (braid3ToAutF2 (sigma (1 : Fin (3 - 1)))) =
        Matrix.SpecialLinearGroup.toGL (braid3ToSL2Z (sigma (1 : Fin (3 - 1))))
      rw [braid3ToAutF2_sigma_one, braid3ToSL2Z_sigma_one]
      apply Units.ext
      simp only [coe_autAbelianHom, MulEquiv.toMonoidHom_eq_coe, endAbelianMat_betaAut,
        Matrix.SpecialLinearGroup.coe_GL_coe_matrix]
  exact DFunLike.congr_fun heq b

/-- **Appendix B Proposition (injectivity)**: the braid representation `Ψ : B₃ →* Aut(F₂)` is
injective. -/
theorem braid3ToAutF2_injective : Function.Injective braid3ToAutF2 := by
  rw [← MonoidHom.ker_eq_bot_iff, Subgroup.eq_bot_iff_forall]
  intro b hb
  rw [MonoidHom.mem_ker] at hb
  have hgl : Matrix.SpecialLinearGroup.toGL (braid3ToSL2Z b) = 1 := by
    rw [← autAbelianHom_braid3ToAutF2 b, hb, map_one]
  have hsl : braid3ToSL2Z b = 1 := by
    apply Subtype.ext
    exact congrArg Units.val hgl
  have hmem : b ∈ Subgroup.zpowers (fullTwist 3 ^ 2) := by
    rw [← ker_braid3ToSL2Z_eq_zpowers_fullTwist_sq, MonoidHom.mem_ker]
    exact hsl
  obtain ⟨k, rfl⟩ := Subgroup.mem_zpowers_iff.mp hmem
  rw [map_zpow, braid3ToAutF2_fullTwist_sq, ← map_zpow] at hb
  have hcomm_one : commUV ^ k = 1 :=
    eq_one_of_mulAut_conj_eq_one_freeGroup le_rfl hb
  have hk0 : k = 0 := by
    by_contra hk
    exact commUV_zpow_ne_one hk hcomm_one
  rw [hk0, zpow_zero]

/-- The image `Ψ(B₃)` is contained in `Aut⁺(F₂)`. -/
theorem braid3ToAutF2_range_le_autPlusF2 : braid3ToAutF2.range ≤ AutPlusF2 := by
  rintro _ ⟨b, rfl⟩
  rw [AutPlusF2, Subgroup.mem_comap]
  exact ⟨braid3ToSL2Z b, (autAbelianHom_braid3ToAutF2 b).symm⟩

/-- Inner automorphisms of `FreeGroup (Fin n)` act trivially on the abelianization. -/
theorem innerAut_le_ker_autAbelianHom (n : ℕ) :
    MulAut.innerAut (FreeGroup (Fin n)) ≤ (autAbelianHom (n := n)).ker := by
  rintro _ ⟨g, rfl⟩
  rw [MonoidHom.mem_ker]
  apply Units.ext
  ext i j
  simp only [coe_autAbelianHom, endAbelianMat, Matrix.of_apply, MulEquiv.coe_toMonoidHom,
    MulAut.conj_apply, Group.Abelianization.of.map_mul, Group.Abelianization.of.map_inv,
    mul_inv_cancel_comm, Units.val_one]
  simp [Matrix.one_apply, Pi.single_apply]

/-- Inner automorphisms `Int(F₂)` are contained in `Aut⁺(F₂)`. -/
theorem innerAut_le_autPlusF2 : MulAut.innerAut (FreeGroup (Fin 2)) ≤ AutPlusF2 := by
  intro φ hφ
  have hker : autAbelianHom φ = 1 := innerAut_le_ker_autAbelianHom 2 hφ
  rw [AutPlusF2, Subgroup.mem_comap]
  exact ⟨1, by rw [map_one, hker]⟩

end AbelianizationRepresentation

/-! ### 4. Subgroup `H = Int(F₂) · Ψ(B₃)`, Amalgamated Semidirect Product, and Remarks (2)–(3) -/

section NielsenSubgroupAndRemarks

/-- The subgroup `H = Int(F₂) · Ψ(B₃) ≤ Aut(F₂)` generated by inner automorphisms and `Ψ(B₃)`. -/
def nielsenSubgroupH : Subgroup (MulAut (FreeGroup (Fin 2))) :=
  MulAut.innerAut (FreeGroup (Fin 2)) ⊔ braid3ToAutF2.range

/-- Definitional unfolding of `nielsenSubgroupH`. -/
theorem nielsenSubgroupH_def :
    nielsenSubgroupH = MulAut.innerAut (FreeGroup (Fin 2)) ⊔ braid3ToAutF2.range := rfl

/-- The subgroup `H = Int(F₂) · Ψ(B₃)` lies inside `Aut⁺(F₂)`. -/
theorem nielsenSubgroupH_le_autPlusF2 : nielsenSubgroupH ≤ AutPlusF2 :=
  sup_le innerAut_le_autPlusF2 braid3ToAutF2_range_le_autPlusF2

/-- `Int(F₂) ⊓ Ψ(B₃)` is the infinite cyclic subgroup generated by `MulAut.conj commUV`. -/
theorem innerAut_inf_braid3ToAutF2_range :
    MulAut.innerAut (FreeGroup (Fin 2)) ⊓ braid3ToAutF2.range =
      Subgroup.zpowers (MulAut.conj commUV) := by
  refine le_antisymm ?_ (Subgroup.zpowers_le.mpr ?_)
  · rintro φ ⟨hinn, b, rfl⟩
    have hker : autAbelianHom (braid3ToAutF2 b) = 1 :=
      innerAut_le_ker_autAbelianHom 2 hinn
    have hsl : braid3ToSL2Z b = 1 := by
      apply Subtype.ext
      have hgl := (autAbelianHom_braid3ToAutF2 b).symm.trans hker
      exact congrArg Units.val hgl
    have hb : b ∈ Subgroup.zpowers (fullTwist 3 ^ 2) := by
      rw [← ker_braid3ToSL2Z_eq_zpowers_fullTwist_sq, MonoidHom.mem_ker]
      exact hsl
    obtain ⟨k, rfl⟩ := Subgroup.mem_zpowers_iff.mp hb
    exact ⟨k, by rw [map_zpow, braid3ToAutF2_fullTwist_sq]⟩
  · exact ⟨⟨commUV, rfl⟩, fullTwist 3 ^ 2, braid3ToAutF2_fullTwist_sq⟩

/-- Conjugation action `ψ : B₃ →* Aut(Int(F₂))` of `B₃` on `Int(F₂)` via `Ψ`. -/
def braid3ConjInnerAutHom :
    BraidGroup 3 →* MulAut (MulAut.innerAut (FreeGroup (Fin 2))) where
  toFun b :=
    { toFun := fun φ ↦
        ⟨braid3ToAutF2 b * (φ : MulAut (FreeGroup (Fin 2))) * (braid3ToAutF2 b)⁻¹,
          (MulAut.instNormalInnerAut _).conj_mem _ φ.2 (braid3ToAutF2 b)⟩
      invFun := fun φ ↦
        ⟨(braid3ToAutF2 b)⁻¹ * (φ : MulAut (FreeGroup (Fin 2))) * braid3ToAutF2 b,
          (MulAut.instNormalInnerAut _).conj_mem _ φ.2 (braid3ToAutF2 b)⁻¹⟩
      left_inv := fun φ ↦ Subtype.ext (by dsimp only; group)
      right_inv := fun φ ↦ Subtype.ext (by dsimp only; group)
      map_mul' := fun φ₁ φ₂ ↦ Subtype.ext (by
        simp only [Subgroup.coe_mul]
        group) }
  map_one' := MulEquiv.ext fun φ ↦ Subtype.ext (by simp)
  map_mul' b₁ b₂ := MulEquiv.ext fun φ ↦ Subtype.ext (by
    change braid3ToAutF2 (b₁ * b₂) * (φ : MulAut (FreeGroup (Fin 2))) *
        (braid3ToAutF2 (b₁ * b₂))⁻¹ =
      braid3ToAutF2 b₁ *
        (braid3ToAutF2 b₂ * (φ : MulAut (FreeGroup (Fin 2))) * (braid3ToAutF2 b₂)⁻¹) *
        (braid3ToAutF2 b₁)⁻¹
    rw [map_mul, mul_inv_rev]
    group)

/-- Underlying automorphism of `braid3ConjInnerAutHom b φ`. -/
@[simp, grind =]
theorem braid3ConjInnerAutHom_apply_coe (b : BraidGroup 3)
    (φ : MulAut.innerAut (FreeGroup (Fin 2))) :
    ((braid3ConjInnerAutHom b φ : MulAut.innerAut (FreeGroup (Fin 2))) :
      MulAut (FreeGroup (Fin 2))) =
      braid3ToAutF2 b * (φ : MulAut (FreeGroup (Fin 2))) * (braid3ToAutF2 b)⁻¹ := rfl

/-- Amalgamating embedding `Multiplicative ℤ →* B₃` sending `k ↦ (fullTwist 3 ^ 2) ^ k`. -/
def amalgCenterHomBraid3 : Multiplicative ℤ →* BraidGroup 3 where
  toFun k := (fullTwist 3 ^ 2) ^ Multiplicative.toAdd k
  map_one' := by simp
  map_mul' a b := by simp [toAdd_mul, zpow_add]

/-- Definitional unfolding of `amalgCenterHomBraid3`. -/
theorem amalgCenterHomBraid3_def (k : Multiplicative ℤ) :
    amalgCenterHomBraid3 k = (fullTwist 3 ^ 2) ^ Multiplicative.toAdd k := rfl

/-- Amalgamating embedding `Multiplicative ℤ →* Int(F₂)` sending `k ↦ MulAut.conj (commUV ^ k)`. -/
noncomputable def amalgCenterHomInnerAut :
    Multiplicative ℤ →* MulAut.innerAut (FreeGroup (Fin 2)) :=
  innerAutEquiv.toMonoidHom.comp
    { toFun := fun k : Multiplicative ℤ ↦ commUV ^ Multiplicative.toAdd k
      map_one' := by simp
      map_mul' := fun a b ↦ by simp [toAdd_mul, zpow_add] }

/-- Underlying automorphism of `amalgCenterHomInnerAut k`. -/
@[simp, grind =]
theorem amalgCenterHomInnerAut_apply_coe (k : Multiplicative ℤ) :
    ((amalgCenterHomInnerAut k : MulAut.innerAut (FreeGroup (Fin 2))) :
      MulAut (FreeGroup (Fin 2))) =
      MulAut.conj (commUV ^ Multiplicative.toAdd k) := rfl

/-- Compatibility between `braid3ConjInnerAutHom`, `amalgCenterHomBraid3`, and
`amalgCenterHomInnerAut`. -/
theorem braid3ConjInnerAutHom_inner (m : Multiplicative ℤ)
    (φ : MulAut.innerAut (FreeGroup (Fin 2))) :
    braid3ConjInnerAutHom (amalgCenterHomBraid3 m) φ =
      amalgCenterHomInnerAut m * φ * (amalgCenterHomInnerAut m)⁻¹ := by
  apply Subtype.ext
  rw [braid3ConjInnerAutHom_apply_coe, amalgCenterHomBraid3_def, map_zpow,
    braid3ToAutF2_fullTwist_sq, Subgroup.coe_mul, Subgroup.coe_mul, Subgroup.coe_inv,
    amalgCenterHomInnerAut_apply_coe, map_zpow]

private lemma braid3ConjInnerAutHom_equiv (b : BraidGroup 3) (m m' : Multiplicative ℤ)
    (hm' : amalgCenterHomBraid3 m' = b * amalgCenterHomBraid3 m * b⁻¹) :
    braid3ConjInnerAutHom b (amalgCenterHomInnerAut m) = amalgCenterHomInnerAut m' := by
  have hcent : amalgCenterHomBraid3 m ∈ Subgroup.center (BraidGroup 3) :=
    Subgroup.zpow_mem _ (Subgroup.pow_mem _ (fullTwist_mem_center 3) 2) _
  have hconj_eq : b * amalgCenterHomBraid3 m * b⁻¹ = amalgCenterHomBraid3 m := by
    rw [Subgroup.mem_center_iff.mp hcent b, mul_inv_cancel_right]
  have hm_eq : m' = m := by
    have hinj : Function.Injective amalgCenterHomBraid3 := by
      intro x y hxy
      have hbraid : braid3ToAutF2 (amalgCenterHomBraid3 x) =
          braid3ToAutF2 (amalgCenterHomBraid3 y) := congrArg braid3ToAutF2 hxy
      simp only [amalgCenterHomBraid3_def, map_zpow, braid3ToAutF2_fullTwist_sq] at hbraid
      rw [← map_zpow, ← map_zpow] at hbraid
      have h1 : MulAut.conj (commUV ^ (Multiplicative.toAdd y - Multiplicative.toAdd x)) = 1 := by
        rw [sub_eq_add_neg, zpow_add, zpow_neg, map_mul, map_inv, hbraid, mul_inv_cancel]
      have hcomm1 := eq_one_of_mulAut_conj_eq_one_freeGroup le_rfl h1
      have hsub0 : Multiplicative.toAdd y - Multiplicative.toAdd x = 0 := by
        by_contra hne
        exact commUV_zpow_ne_one hne hcomm1
      exact Multiplicative.toAdd.injective (sub_eq_zero.mp hsub0).symm
    exact hinj (hm'.trans hconj_eq)
  rw [hm_eq]
  apply Subtype.ext
  simp only [braid3ConjInnerAutHom_apply_coe, amalgCenterHomInnerAut_apply_coe, map_zpow,
    ← braid3ToAutF2_fullTwist_sq]
  have hcomm_ft : Commute b (fullTwist 3 ^ 2) :=
    Subgroup.mem_center_iff.mp (Subgroup.pow_mem _ (fullTwist_mem_center 3) 2) b
  have hcomm_aut :
      braid3ToAutF2 b * braid3ToAutF2 (fullTwist 3 ^ 2) ^ Multiplicative.toAdd m =
        braid3ToAutF2 (fullTwist 3 ^ 2) ^ Multiplicative.toAdd m * braid3ToAutF2 b :=
    ((hcomm_ft.map braid3ToAutF2).zpow_right _).eq
  rw [hcomm_aut, mul_inv_cancel_right]

private lemma amalgCenterHomBraid3_range_normal :
    amalgCenterHomBraid3.range.Normal := by
  have hrange : amalgCenterHomBraid3.range = Subgroup.zpowers (fullTwist 3 ^ 2) := by
    ext x
    simp only [MonoidHom.mem_range, amalgCenterHomBraid3_def, Subgroup.mem_zpowers_iff]
    exact ⟨fun ⟨k, hk⟩ ↦ ⟨Multiplicative.toAdd k, hk⟩,
      fun ⟨k, hk⟩ ↦ ⟨Multiplicative.ofAdd k, hk⟩⟩
  rw [hrange]
  exact Subgroup.normal_of_le_center
    (Subgroup.zpowers_le.mpr (Subgroup.pow_mem _ (fullTwist_mem_center 3) 2))

/-- Normal subgroup instance for the amalgamating anti-diagonal image in
`Int(F₂) ⋊[braid3ConjInnerAutHom] B₃`. -/
instance instNormalAmalgNielsenH :
    (amalgAntiDiagHom braid3ConjInnerAutHom amalgCenterHomInnerAut amalgCenterHomBraid3
      braid3ConjInnerAutHom_inner).range.Normal :=
  amalgAntiDiagHom_range_normal amalgCenterHomBraid3_range_normal
    braid3ConjInnerAutHom_equiv braid3ConjInnerAutHom_inner

/-- `Ψ(B₃)` lies in the normalizer of `Int(F₂)`. -/
theorem braid3ToAutF2_range_le_normalizer_innerAut :
    braid3ToAutF2.range ≤
      Subgroup.normalizer
        (MulAut.innerAut (FreeGroup (Fin 2)) : Set (MulAut (FreeGroup (Fin 2)))) := by
  intro φ _
  rw [Subgroup.mem_normalizer_iff]
  intro ψ
  exact ⟨fun h ↦ (MulAut.instNormalInnerAut _).conj_mem _ h φ,
    fun h ↦ by
      have h' := (MulAut.instNormalInnerAut _).conj_mem _ h φ⁻¹
      simpa [mul_assoc] using h'⟩

/-- Normal subgroup instance for the internal amalgamated product of `Int(F₂)` and `Ψ(B₃)`. -/
instance instNormalAmalgInternalH :
    (amalgAntiDiagHom
      (conjActionHom (MulAut.innerAut (FreeGroup (Fin 2))) braid3ToAutF2.range
        braid3ToAutF2_range_le_normalizer_innerAut)
      (Subgroup.inclusion
        (inf_le_left : MulAut.innerAut (FreeGroup (Fin 2)) ⊓ braid3ToAutF2.range ≤
          MulAut.innerAut (FreeGroup (Fin 2))))
      (Subgroup.inclusion
        (inf_le_right : MulAut.innerAut (FreeGroup (Fin 2)) ⊓ braid3ToAutF2.range ≤
          braid3ToAutF2.range))
      (conjActionHom_inf_inner (MulAut.innerAut (FreeGroup (Fin 2))) braid3ToAutF2.range
        braid3ToAutF2_range_le_normalizer_innerAut)).range.Normal :=
  amalgAntiDiagHom_range_normal
    (inf_range_inclusion_right_normal (MulAut.innerAut (FreeGroup (Fin 2))) braid3ToAutF2.range
      braid3ToAutF2_range_le_normalizer_innerAut)
    (conjActionHom_inf_equiv (MulAut.innerAut (FreeGroup (Fin 2))) braid3ToAutF2.range
      braid3ToAutF2_range_le_normalizer_innerAut)
    (conjActionHom_inf_inner (MulAut.innerAut (FreeGroup (Fin 2))) braid3ToAutF2.range
      braid3ToAutF2_range_le_normalizer_innerAut)

/-- Transport of the external amalgamated semidirect product `Int(F₂) ⋊_{ψ, Y} B₃` to the
internal subgroup-intersection amalgamated semidirect product `Int(F₂) ⋊ Ψ(B₃)`. -/
noncomputable def amalgNielsenCongr :
    AmalgamatedSemidirectProduct braid3ConjInnerAutHom amalgCenterHomInnerAut
      amalgCenterHomBraid3 braid3ConjInnerAutHom_inner ≃*
    AmalgamatedSemidirectProduct
      (conjActionHom (MulAut.innerAut (FreeGroup (Fin 2))) braid3ToAutF2.range
        braid3ToAutF2_range_le_normalizer_innerAut)
      (Subgroup.inclusion
        (inf_le_left : MulAut.innerAut (FreeGroup (Fin 2)) ⊓ braid3ToAutF2.range ≤
          MulAut.innerAut (FreeGroup (Fin 2))))
      (Subgroup.inclusion
        (inf_le_right : MulAut.innerAut (FreeGroup (Fin 2)) ⊓ braid3ToAutF2.range ≤
          braid3ToAutF2.range))
      (conjActionHom_inf_inner (MulAut.innerAut (FreeGroup (Fin 2))) braid3ToAutF2.range
        braid3ToAutF2_range_le_normalizer_innerAut) := by
  let K := MulAut.innerAut (FreeGroup (Fin 2))
  let L := braid3ToAutF2.range
  let braidEquivRange : BraidGroup 3 ≃* L :=
    MulEquiv.ofBijective
      braid3ToAutF2.rangeRestrict
      ⟨fun a b hab ↦ braid3ToAutF2_injective (congrArg Subtype.val hab),
        braid3ToAutF2.rangeRestrict_surjective⟩
  let toInternal :
      AmalgamatedSemidirectProduct braid3ConjInnerAutHom amalgCenterHomInnerAut
        amalgCenterHomBraid3 braid3ConjInnerAutHom_inner →*
      AmalgamatedSemidirectProduct
        (conjActionHom K L braid3ToAutF2_range_le_normalizer_innerAut)
        (Subgroup.inclusion (inf_le_left : K ⊓ L ≤ K))
        (Subgroup.inclusion (inf_le_right : K ⊓ L ≤ L))
        (conjActionHom_inf_inner K L braid3ToAutF2_range_le_normalizer_innerAut) :=
    amalgLift
      (amalgInl (h_inner := conjActionHom_inf_inner K L braid3ToAutF2_range_le_normalizer_innerAut))
      ((amalgInr (h_inner := conjActionHom_inf_inner K L
        braid3ToAutF2_range_le_normalizer_innerAut)).comp braidEquivRange.toMonoidHom)
      (fun b φ ↦ by
        have hconj :
            conjActionHom K L braid3ToAutF2_range_le_normalizer_innerAut (braidEquivRange b) φ =
              braid3ConjInnerAutHom b φ := by
          apply Subtype.ext
          rw [conjActionHom_apply_coe, braid3ConjInnerAutHom_apply_coe]
          rfl
        rw [← hconj, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom,
          ← amalgInr_conj_amalgInl
            (h_inner := conjActionHom_inf_inner K L braid3ToAutF2_range_le_normalizer_innerAut)])
      (fun m ↦ by
        have hm_mem :
            MulAut.conj (commUV ^ Multiplicative.toAdd m) ∈ K ⊓ L := by
          rw [innerAut_inf_braid3ToAutF2_range, Subgroup.mem_zpowers_iff]
          exact ⟨Multiplicative.toAdd m, (map_zpow _ _ _).symm⟩
        let m' : (K ⊓ L : Subgroup (MulAut (FreeGroup (Fin 2)))) :=
          ⟨MulAut.conj (commUV ^ Multiplicative.toAdd m), hm_mem⟩
        have hleft :
            amalgCenterHomInnerAut m =
              Subgroup.inclusion (inf_le_left : K ⊓ L ≤ K) m' := by
          apply Subtype.ext
          rfl
        have hright :
            braidEquivRange (amalgCenterHomBraid3 m) =
              Subgroup.inclusion (inf_le_right : K ⊓ L ≤ L) m' := by
          apply Subtype.ext
          change braid3ToAutF2 ((fullTwist 3 ^ 2) ^ Multiplicative.toAdd m) =
            MulAut.conj (commUV ^ Multiplicative.toAdd m)
          rw [map_zpow, braid3ToAutF2_fullTwist_sq, map_zpow]
        rw [hleft, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, hright]
        exact amalgInl_kappa_eq_amalgInr_lambda
          (h_inner := conjActionHom_inf_inner K L braid3ToAutF2_range_le_normalizer_innerAut) m')
  let fromInternal :
      AmalgamatedSemidirectProduct
        (conjActionHom K L braid3ToAutF2_range_le_normalizer_innerAut)
        (Subgroup.inclusion (inf_le_left : K ⊓ L ≤ K))
        (Subgroup.inclusion (inf_le_right : K ⊓ L ≤ L))
        (conjActionHom_inf_inner K L braid3ToAutF2_range_le_normalizer_innerAut) →*
      AmalgamatedSemidirectProduct braid3ConjInnerAutHom amalgCenterHomInnerAut
        amalgCenterHomBraid3 braid3ConjInnerAutHom_inner :=
    amalgLift
      (amalgInl (h_inner := braid3ConjInnerAutHom_inner))
      ((amalgInr (h_inner := braid3ConjInnerAutHom_inner)).comp braidEquivRange.symm.toMonoidHom)
      (fun l φ ↦ by
        have hbl : braid3ToAutF2 (braidEquivRange.symm l) = (l : MulAut (FreeGroup (Fin 2))) :=
          congrArg Subtype.val (braidEquivRange.apply_symm_apply l)
        have hconj :
            braid3ConjInnerAutHom (braidEquivRange.symm l) φ =
              conjActionHom K L braid3ToAutF2_range_le_normalizer_innerAut l φ := by
          apply Subtype.ext
          simp only [braid3ConjInnerAutHom_apply_coe, hbl, conjActionHom_apply_coe]
        rw [← hconj, ← amalgInr_conj_amalgInl (h_inner := braid3ConjInnerAutHom_inner)]
        rfl)
      (fun m ↦ by
        have hm : (m : MulAut (FreeGroup (Fin 2))) ∈ Subgroup.zpowers (MulAut.conj commUV) := by
          rw [← innerAut_inf_braid3ToAutF2_range]
          exact m.2
        obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.mp hm
        have hleft :
            Subgroup.inclusion (inf_le_left : K ⊓ L ≤ K) m =
              amalgCenterHomInnerAut (Multiplicative.ofAdd k) := by
          apply Subtype.ext
          simp only [Subgroup.coe_inclusion, ← hk, amalgCenterHomInnerAut_apply_coe, toAdd_ofAdd,
            map_zpow]
        have hright :
            braidEquivRange.symm (Subgroup.inclusion (inf_le_right : K ⊓ L ≤ L) m) =
              amalgCenterHomBraid3 (Multiplicative.ofAdd k) := by
          apply braidEquivRange.injective
          apply Subtype.ext
          simp only [MulEquiv.apply_symm_apply, Subgroup.coe_inclusion, ← hk,
            amalgCenterHomBraid3_def, toAdd_ofAdd, map_zpow, Subgroup.coe_zpow]
          change MulAut.conj commUV ^ k = braid3ToAutF2 (fullTwist 3 ^ 2) ^ k
          rw [braid3ToAutF2_fullTwist_sq]
        rw [hleft, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, hright]
        exact amalgInl_kappa_eq_amalgInr_lambda (h_inner := braid3ConjInnerAutHom_inner)
          (Multiplicative.ofAdd k))
  exact MonoidHom.toMulEquiv toInternal fromInternal
    (amalgHom_ext (h_inner := braid3ConjInnerAutHom_inner)
      (MonoidHom.ext fun φ ↦ by simp [toInternal, fromInternal])
      (MonoidHom.ext fun b ↦ by simp [toInternal, fromInternal]))
    (amalgHom_ext
      (h_inner := conjActionHom_inf_inner K L braid3ToAutF2_range_le_normalizer_innerAut)
      (MonoidHom.ext fun φ ↦ by simp [toInternal, fromInternal])
      (MonoidHom.ext fun l ↦ by simp [toInternal, fromInternal]))

/-- Evaluation of `amalgNielsenCongr` on the left embedding `amalgInl`. -/
theorem amalgNielsenCongr_amalgInl (φ : MulAut.innerAut (FreeGroup (Fin 2))) :
    amalgNielsenCongr (amalgInl (h_inner := braid3ConjInnerAutHom_inner) φ) =
      amalgInl (h_inner := conjActionHom_inf_inner
        (MulAut.innerAut (FreeGroup (Fin 2))) braid3ToAutF2.range
        braid3ToAutF2_range_le_normalizer_innerAut) φ := by
  simp [amalgNielsenCongr]

/-- Evaluation of `amalgNielsenCongr` on the right embedding `amalgInr`. -/
theorem amalgNielsenCongr_amalgInr (b : BraidGroup 3) :
    amalgNielsenCongr (amalgInr (h_inner := braid3ConjInnerAutHom_inner) b) =
      amalgInr (h_inner := conjActionHom_inf_inner
        (MulAut.innerAut (FreeGroup (Fin 2))) braid3ToAutF2.range
        braid3ToAutF2_range_le_normalizer_innerAut) ⟨braid3ToAutF2 b, ⟨b, rfl⟩⟩ := by
  simp [amalgNielsenCongr]
  rfl

/-- **Appendix B Amalgamation**: `Int(F₂) ⋊_{ψ, Y} B₃` is canonically isomorphic to
`H = Int(F₂) · Ψ(B₃)`. -/
noncomputable def amalgamatedSemidirectEquivNielsenH :
    AmalgamatedSemidirectProduct braid3ConjInnerAutHom amalgCenterHomInnerAut
      amalgCenterHomBraid3 braid3ConjInnerAutHom_inner ≃* nielsenSubgroupH :=
  amalgNielsenCongr.trans
    (amalgamatedSemidirectMulEquivSup
      (MulAut.innerAut (FreeGroup (Fin 2))) braid3ToAutF2.range
      braid3ToAutF2_range_le_normalizer_innerAut)

/-- Evaluation of `amalgamatedSemidirectEquivNielsenH` on `amalgInl φ`. -/
@[simp, grind =]
theorem amalgamatedSemidirectEquivNielsenH_amalgInl_coe
    (φ : MulAut.innerAut (FreeGroup (Fin 2))) :
    ((amalgamatedSemidirectEquivNielsenH
      (amalgInl (h_inner := braid3ConjInnerAutHom_inner) φ) : nielsenSubgroupH) :
      MulAut (FreeGroup (Fin 2))) = (φ : MulAut (FreeGroup (Fin 2))) := by
  change ((amalgamatedSemidirectMulEquivSup
    (MulAut.innerAut (FreeGroup (Fin 2))) braid3ToAutF2.range
    braid3ToAutF2_range_le_normalizer_innerAut
    (amalgNielsenCongr (amalgInl (h_inner := braid3ConjInnerAutHom_inner) φ)) :
      nielsenSubgroupH) : MulAut (FreeGroup (Fin 2))) = (φ : MulAut (FreeGroup (Fin 2)))
  rw [amalgNielsenCongr_amalgInl, amalgamatedSemidirectMulEquivSup_amalgInl_coe]

/-- Evaluation of `amalgamatedSemidirectEquivNielsenH` on `amalgInr b`. -/
@[simp, grind =]
theorem amalgamatedSemidirectEquivNielsenH_amalgInr_coe (b : BraidGroup 3) :
    ((amalgamatedSemidirectEquivNielsenH
      (amalgInr (h_inner := braid3ConjInnerAutHom_inner) b) : nielsenSubgroupH) :
      MulAut (FreeGroup (Fin 2))) = braid3ToAutF2 b := by
  change ((amalgamatedSemidirectMulEquivSup
    (MulAut.innerAut (FreeGroup (Fin 2))) braid3ToAutF2.range
    braid3ToAutF2_range_le_normalizer_innerAut
    (amalgNielsenCongr (amalgInr (h_inner := braid3ConjInnerAutHom_inner) b)) :
      nielsenSubgroupH) : MulAut (FreeGroup (Fin 2))) = braid3ToAutF2 b
  rw [amalgNielsenCongr_amalgInr, amalgamatedSemidirectMulEquivSup_amalgInr_coe]

/-! ##### Remark (2): `ker(ρ₃) ≠ Int(F₃)` for `n = 3` -/

/-- The automorphism `ψ ∈ Aut(F₃)` of Remark (2) sending
`(t₁, t₂, t₃) ↦ (t₂⁻¹ * t₁ * t₂, t₂, t₃)`. -/
def remarkTwoAut3 : MulAut (FreeGroup (Fin 3)) :=
  MonoidHom.toMulEquiv
    (FreeGroup.lift fun i : Fin 3 ↦
      if i = 0 then (FreeGroup.of 1)⁻¹ * FreeGroup.of 0 * FreeGroup.of 1 else FreeGroup.of i)
    (FreeGroup.lift fun i : Fin 3 ↦
      if i = 0 then FreeGroup.of 1 * FreeGroup.of 0 * (FreeGroup.of 1)⁻¹ else FreeGroup.of i)
    (FreeGroup.ext_hom _ _ fun i ↦ by fin_cases i <;> simp; group)
    (FreeGroup.ext_hom _ _ fun i ↦ by fin_cases i <;> simp; group)

/-- Definitional unfolding of `remarkTwoAut3`. -/
theorem remarkTwoAut3_def :
    remarkTwoAut3 =
      MonoidHom.toMulEquiv
        (FreeGroup.lift fun i : Fin 3 ↦
          if i = 0 then (FreeGroup.of 1)⁻¹ * FreeGroup.of 0 * FreeGroup.of 1 else FreeGroup.of i)
        (FreeGroup.lift fun i : Fin 3 ↦
          if i = 0 then FreeGroup.of 1 * FreeGroup.of 0 * (FreeGroup.of 1)⁻¹ else FreeGroup.of i)
        (FreeGroup.ext_hom _ _ fun i ↦ by fin_cases i <;> simp; group)
        (FreeGroup.ext_hom _ _ fun i ↦ by fin_cases i <;> simp; group) := rfl

/-- `remarkTwoAut3` sends `FreeGroup.of 0` to
`(FreeGroup.of 1)⁻¹ * FreeGroup.of 0 * FreeGroup.of 1`. -/
@[simp, grind =]
theorem remarkTwoAut3_of_zero :
    remarkTwoAut3 (FreeGroup.of (0 : Fin 3)) =
      (FreeGroup.of 1)⁻¹ * FreeGroup.of 0 * FreeGroup.of 1 := by
  simp [remarkTwoAut3]

/-- `remarkTwoAut3` fixes `FreeGroup.of 1`. -/
@[simp, grind =]
theorem remarkTwoAut3_of_one :
    remarkTwoAut3 (FreeGroup.of (1 : Fin 3)) = FreeGroup.of 1 := by
  simp [remarkTwoAut3]

/-- `remarkTwoAut3` fixes `FreeGroup.of 2`. -/
@[simp, grind =]
theorem remarkTwoAut3_of_two :
    remarkTwoAut3 (FreeGroup.of (2 : Fin 3)) = FreeGroup.of 2 := by
  simp [remarkTwoAut3]

/-- **Appendix B Remark (2), part 1**: `remarkTwoAut3` lies in `ker(ρ₃)`. -/
theorem remarkTwoAut3_mem_ker_autAbelianHom :
    remarkTwoAut3 ∈ (autAbelianHom (n := 3)).ker := by
  rw [MonoidHom.mem_ker]
  apply Units.ext
  ext i j
  fin_cases i <;> fin_cases j <;> simp [endAbelianMat]

/-- **Appendix B Remark (2), part 2**: `remarkTwoAut3` is not an inner automorphism of `F₃`. -/
theorem remarkTwoAut3_notMem_innerAut :
    remarkTwoAut3 ∉ MulAut.innerAut (FreeGroup (Fin 3)) := by
  rintro ⟨w, hw⟩
  have h0 : w * FreeGroup.of (0 : Fin 3) * w⁻¹ =
      (FreeGroup.of 1)⁻¹ * FreeGroup.of 0 * FreeGroup.of 1 := by
    simpa [MulAut.conj_apply] using MulEquiv.congr_fun hw (FreeGroup.of (0 : Fin 3))
  have h1 : w * FreeGroup.of (1 : Fin 3) * w⁻¹ = FreeGroup.of 1 := by
    simpa [MulAut.conj_apply] using MulEquiv.congr_fun hw (FreeGroup.of (1 : Fin 3))
  have h2 : w * FreeGroup.of (2 : Fin 3) * w⁻¹ = FreeGroup.of 2 := by
    simpa [MulAut.conj_apply] using MulEquiv.congr_fun hw (FreeGroup.of (2 : Fin 3))
  let proj : FreeGroup (Fin 3) →* FreeGroup (Fin 2) :=
    FreeGroup.lift fun i : Fin 3 ↦ if i = 1 then genV else genU
  have hp0 := congrArg proj h0
  have hp1 := congrArg proj h1
  have hp2 := congrArg proj h2
  simp only [proj, map_mul, map_inv, FreeGroup.lift_apply_of, ↓reduceIte, Fin.isValue,
    Fin.reduceEq] at hp0 hp1 hp2
  have hconj_pw : MulAut.conj (proj w) = 1 := by
    refine freeGroup2_mulAut_ext ?_ ?_
    · simpa [MulAut.conj_apply] using hp2
    · simpa [MulAut.conj_apply] using hp1
  have hpw_one : proj w = 1 :=
    eq_one_of_mulAut_conj_eq_one_freeGroup le_rfl hconj_pw
  rw [hpw_one, one_mul, inv_one, mul_one] at hp0
  have hconj_v : MulAut.conj genV = 1 := by
    refine freeGroup2_mulAut_ext ?_ ?_
    · change genV * genU * genV⁻¹ = genU
      calc
        genV * genU * genV⁻¹ = genV * (genV⁻¹ * genU * genV) * genV⁻¹ := by rw [← hp0]
        _ = genU := by group
    · simp [MulAut.conj_apply]
  have hv_one : genV = 1 :=
    eq_one_of_mulAut_conj_eq_one_freeGroup le_rfl hconj_v
  have hab := congrArg (fun x : FreeGroup (Fin 2) ↦
    abelianizationFreeGroupEquiv (Additive.ofMul (Group.Abelianization.of x)) 1) hv_one
  simp [genV_def] at hab

/-! ##### Remark (3): Commutator Conditions `(Cw)` on `H` and `(C₁)` on `Ψ(B₃)` -/

/-- Condition `(Cw)` for an endomorphism `f : F₂ →* F₂`:
`[f(u), f(v)] = w⁻¹ * [u, v] * w` for some `w : F₂`. -/
def PreservesCommConj (f : FreeGroup (Fin 2) →* FreeGroup (Fin 2)) : Prop :=
  ∃ w : FreeGroup (Fin 2), (f genU)⁻¹ * (f genV)⁻¹ * f genU * f genV = w⁻¹ * commUV * w

/-- Definitional unfolding of `PreservesCommConj`. -/
theorem preservesCommConj_def (f : FreeGroup (Fin 2) →* FreeGroup (Fin 2)) :
    PreservesCommConj f ↔
      ∃ w : FreeGroup (Fin 2), (f genU)⁻¹ * (f genV)⁻¹ * f genU * f genV = w⁻¹ * commUV * w :=
  Iff.rfl

/-- Condition `(C₁)` for an endomorphism `f : F₂ →* F₂`:
`[f(u), f(v)] = [u, v]`. -/
def FixesComm (f : FreeGroup (Fin 2) →* FreeGroup (Fin 2)) : Prop :=
  (f genU)⁻¹ * (f genV)⁻¹ * f genU * f genV = commUV

/-- Definitional unfolding of `FixesComm`. -/
theorem fixesComm_def (f : FreeGroup (Fin 2) →* FreeGroup (Fin 2)) :
    FixesComm f ↔ (f genU)⁻¹ * (f genV)⁻¹ * f genU * f genV = commUV :=
  Iff.rfl

/-- Every endomorphism fixing `[u, v]` (`(C₁)`) preserves `[u, v]` up to conjugacy (`(Cw)`). -/
theorem FixesComm.preservesCommConj {f : FreeGroup (Fin 2) →* FreeGroup (Fin 2)}
    (hf : FixesComm f) : PreservesCommConj f :=
  ⟨1, by simpa [FixesComm] using hf⟩

private lemma fixesComm_iff_map_commUV (f : FreeGroup (Fin 2) →* FreeGroup (Fin 2)) :
    FixesComm f ↔ f commUV = commUV := by
  simp only [FixesComm, commUV_def, map_mul, map_inv]

/-- `alphaAut` fixes `[u, v]` (`(C₁)`). -/
theorem fixesComm_alphaAut : FixesComm alphaAut.toMonoidHom := by
  simp only [FixesComm, MulEquiv.coe_toMonoidHom, alphaAut_genU, alphaAut_genV, commUV_def]
  group

/-- `betaAut` fixes `[u, v]` (`(C₁)`). -/
theorem fixesComm_betaAut : FixesComm betaAut.toMonoidHom := by
  simp only [FixesComm, MulEquiv.coe_toMonoidHom, betaAut_genU, betaAut_genV, commUV_def]
  group

/-- **Appendix B Remark (3), part 1**: every automorphism in `Ψ(B₃)` fixes `[u, v]` (`(C₁)`). -/
theorem fixesComm_of_mem_braid3Range {φ : MulAut (FreeGroup (Fin 2))}
    (hφ : φ ∈ braid3ToAutF2.range) :
    FixesComm φ.toMonoidHom := by
  obtain ⟨b, rfl⟩ := hφ
  rw [fixesComm_iff_map_commUV]
  induction b using sigma_induction_on with
  | sigma i =>
    fin_cases i
    · change braid3ToAutF2 (sigma 0) commUV = commUV
      rw [braid3ToAutF2_sigma_zero]
      exact (fixesComm_iff_map_commUV alphaAut.toMonoidHom).mp fixesComm_alphaAut
    · change braid3ToAutF2 (sigma 1) commUV = commUV
      rw [braid3ToAutF2_sigma_one]
      exact (fixesComm_iff_map_commUV betaAut.toMonoidHom).mp fixesComm_betaAut
  | one => simp
  | mul x y hx hy =>
    have hx' : braid3ToAutF2 x commUV = commUV := hx
    have hy' : braid3ToAutF2 y commUV = commUV := hy
    rw [map_mul]
    change braid3ToAutF2 x (braid3ToAutF2 y commUV) = commUV
    rw [hy', hx']
  | inv x hx =>
    simp only [map_inv]
    exact (MulEquiv.symm_apply_eq (braid3ToAutF2 x)).mpr hx.symm

/-- **Appendix B Remark (3), part 2**: every automorphism in `H = Int(F₂) · Ψ(B₃)` preserves
`[u, v]` up to conjugacy (`(Cw)`). -/
theorem preservesCommConj_of_mem_nielsenSubgroupH {h : MulAut (FreeGroup (Fin 2))}
    (hh : h ∈ nielsenSubgroupH) :
    PreservesCommConj h.toMonoidHom := by
  obtain ⟨k, ⟨x, rfl⟩, ψ, hψ, rfl⟩ :=
    (mem_sup_iff_exists_mul braid3ToAutF2_range_le_normalizer_innerAut h).mp hh
  have hψ_comm : ψ commUV = commUV :=
    (fixesComm_iff_map_commUV ψ.toMonoidHom).mp (fixesComm_of_mem_braid3Range hψ)
  refine ⟨x⁻¹, ?_⟩
  have hcomm :
      ((MulAut.conj x * ψ).toMonoidHom genU)⁻¹ * ((MulAut.conj x * ψ).toMonoidHom genV)⁻¹ *
        (MulAut.conj x * ψ).toMonoidHom genU * (MulAut.conj x * ψ).toMonoidHom genV =
      (MulAut.conj x * ψ) commUV := by
    simp only [commUV_def, map_mul, map_inv]
    rfl
  rw [hcomm]
  change MulAut.conj x (ψ commUV) = x⁻¹⁻¹ * commUV * x⁻¹
  rw [hψ_comm, MulAut.conj_apply, inv_inv]

end NielsenSubgroupAndRemarks

end Papers.arxiv_2506_19371
