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

public import Mathlib.GroupTheory.PresentedGroup
public import Papers.arxiv_2506_19371.BraidNormalForm
public import Papers.arxiv_2506_19371.NielsenTheorem

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Group
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Appendix C (Part 2): Torsion Conjugacy Classes in `Aut⁺(F₂)`

This module formalizes the second part of Appendix C (*Forme normale dans $B_{3}$ et classes de
conjugaison de torsion*) of Alexis Marin, *"$SL(2, \mathbb{Z})$, les tresses à trois brins, le
tore modulaire et $Aut^{+}(F_{2})$"* (`arXiv:2506.19371v1`), proved unconditionally on `AutPlusF2`
under standard Lean axioms via `NielsenTheorem`:

1. **Semidirect Formulas and Torsion Elements `σ, ι, ζ` in `Aut⁺(F₂)`** (lines 2326–2455): proves
   the three semidirect conjugation/product identities (`mulAut_mul_conj_eq`,
   `mulAut_conj_mul_semidirect`, `mulAut_conj_semidirect_conj`), defines the torsion automorphisms
   `sigmaAut` (order `2`, image `-1`), `iotaAut` (order `4`, image `matS`), and `zetaAut` (order
   `3`, image `(matB * matA) ^ 2`), proves their membership in `nielsenSubgroupH` and `AutPlusF2`,
   computes their `autAbelianHom` and `autPlusToSL2Z` images, and proves the conjugation relations
   `sigmaAut_inv_mul_zetaAut_mul_sigmaAut` and `zetaAut_mul_sigmaAut_mul_zetaAut_inv`.
2. **Symmetric Presentation `F₂ = ⟨ℤ/3ℤ | (i - 1)i(i + 1)⟩` and Appendix C Affirmation**
   (lines 2670–2778): constructs the symmetric three-generator presentation isomorphism
   `symmFreeGroupEquiv : PresentedGroup symmRelSet ≃* FreeGroup (Fin 2)` intertwining `zetaAut`
   with the cyclic shift `i ↦ i + 1` (`zetaAut_symmFreeGroupEquiv_of`), constructs the reduced
   positive word representation `symmReducedWord` via van der Waerden's permutation action
   `symmAction` and proves its uniqueness (`symmReducedWord_unique`), defines the positive word
   length `symmPosLen`, and proves `appendixC_affirmation`.
3. **Appendix C Co-Corollary (ii) on `Aut⁺(F₂)`** (lines 2474–2499 & 2506–2881): proves that
   finite-order kernel elements of `autAbelianHom` are trivial
   (`eq_one_of_autAbelianHom_eq_one_of_isOfFinOrder`), that `autPlusToSL2Z` preserves finite
   multiplicative orders (`orderOf_autPlusToSL2Z_eq_of_isOfFinOrder`), that `AutPlusF2` has no
   element of order `6` (`appendixC_cocorollary_autPlusF2_no_order_six`), that every nontrivial
   finite-order element of `AutPlusF2` is conjugate in `AutPlusF2` to one of the five pairwise
   non-conjugate representatives `sigmaAut`, `iotaAut`, `iotaAut⁻¹`, `zetaAut`, or `zetaAut⁻¹`
   (`appendixC_cocorollary_autPlusF2_isConj`, `autPlusF2_five_torsion_reps_pairwise_not_isConj`),
   that torsion orders in `AutPlusF2` lie in `{1, 2, 3, 4}`
   (`appendixC_cocorollary_autPlusF2_orderOf_mem`), and establishes Marin's equal-order lift
   formulation (`appendixC_cocorollary_autPlusF2_lift_by_order`).

## Main declarations

- `Papers.arxiv_2506_19371.mulAut_mul_conj_eq`,
  `Papers.arxiv_2506_19371.mulAut_conj_mul_semidirect`,
  `Papers.arxiv_2506_19371.mulAut_conj_semidirect_conj`.
- `Papers.arxiv_2506_19371.sigmaAut`, `Papers.arxiv_2506_19371.orderOf_sigmaAut`,
  `Papers.arxiv_2506_19371.sigmaAut_mem_autPlusF2`, `Papers.arxiv_2506_19371.iotaAut`,
  `Papers.arxiv_2506_19371.orderOf_iotaAut`, `Papers.arxiv_2506_19371.iotaAut_mem_autPlusF2`,
  `Papers.arxiv_2506_19371.zetaAut`, `Papers.arxiv_2506_19371.orderOf_zetaAut`,
  `Papers.arxiv_2506_19371.zetaAut_mem_autPlusF2`,
  `Papers.arxiv_2506_19371.sigmaAut_inv_mul_zetaAut_mul_sigmaAut`,
  `Papers.arxiv_2506_19371.zetaAut_mul_sigmaAut_mul_zetaAut_inv`.
- `Papers.arxiv_2506_19371.symmRelSet`, `Papers.arxiv_2506_19371.symmRelSubgroup`,
  `Papers.arxiv_2506_19371.symmGenVal`, `Papers.arxiv_2506_19371.symmFreeGroupEquiv`,
  `Papers.arxiv_2506_19371.IsReducedSymmWord`, `Papers.arxiv_2506_19371.RedSymmWord`,
  `Papers.arxiv_2506_19371.symmAction`, `Papers.arxiv_2506_19371.symmReducedWord`,
  `Papers.arxiv_2506_19371.symmReducedWord_unique`, `Papers.arxiv_2506_19371.symmPosLen`,
  `Papers.arxiv_2506_19371.appendixC_affirmation`.
- `Papers.arxiv_2506_19371.eq_one_of_autAbelianHom_eq_one_of_isOfFinOrder`,
  `Papers.arxiv_2506_19371.orderOf_autPlusToSL2Z_eq_of_isOfFinOrder`,
  `Papers.arxiv_2506_19371.appendixC_cocorollary_autPlusF2_no_order_six`,
  `Papers.arxiv_2506_19371.appendixC_cocorollary_autPlusF2_isConj`,
  `Papers.arxiv_2506_19371.appendixC_cocorollary_autPlusF2_orderOf_mem`,
  `Papers.arxiv_2506_19371.autPlusF2_five_torsion_reps_pairwise_not_isConj`,
  `Papers.arxiv_2506_19371.appendixC_cocorollary_autPlusF2_lift_by_order`.

## Source correspondence

- `Artin-Cerf-Nielsen_pour_92_de_Po-latex.tex`
  (`arXiv:2506.19371v1`):
  - Lines 2326–2371 (Semidirect Formulas (i)–(iii)): `mulAut_mul_conj_eq`,
    `mulAut_conj_mul_semidirect`, `mulAut_conj_semidirect_conj`.
  - Lines 2373–2455 (Appendix C Remark on `σ, ι, ζ`): `sigmaAut`, `orderOf_sigmaAut`,
    `sigmaAut_mem_autPlusF2`, `autPlusToSL2Z_sigmaAut`, `iotaAut`, `orderOf_iotaAut`,
    `iotaAut_mem_autPlusF2`, `autPlusToSL2Z_iotaAut`, `zetaAut`, `orderOf_zetaAut`,
    `zetaAut_mem_autPlusF2`, `autPlusToSL2Z_zetaAut`, `autPlusToSL2Z_zetaAut_inv`,
    `sigmaAut_inv_mul_zetaAut_mul_sigmaAut`, `zetaAut_mul_sigmaAut_mul_zetaAut_inv`.
  - Lines 2670–2778 (Symmetric presentation and Affirmation): `symmRelSet`, `symmRelSubgroup`,
    `symmGenVal`, `symmFreeGroupEquiv`, `zetaAut_symmFreeGroupEquiv_of`, `IsReducedSymmWord`,
    `RedSymmWord`, `symmAction`, `symmReducedWord`, `symmReducedWord_unique`, `symmPosLen`,
    `appendixC_affirmation`.
  - Lines 2474–2499, 2506–2662, & 2780–2881 (Appendix C Co-Corollary (ii)):
    `eq_one_of_autAbelianHom_eq_one_of_isOfFinOrder`, `orderOf_autPlusToSL2Z_eq_of_isOfFinOrder`,
    `appendixC_cocorollary_autPlusF2_no_order_six`, `appendixC_cocorollary_autPlusF2_isConj`,
    `appendixC_cocorollary_autPlusF2_orderOf_mem`,
    `autPlusF2_five_torsion_reps_pairwise_not_isConj`,
    `appendixC_cocorollary_autPlusF2_lift_by_order`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2506_19371

open TauCeti TauCeti.BraidGroup
open scoped MatrixGroups

/-! ### 1. Semidirect Formulas and Torsion Elements `σ, ι, ζ` in `Aut⁺(F₂)` -/

section SemidirectAndTorsionElements

/-- Semidirect conjugation identity `σ * φ_x = φ_{σ(x)} * σ` in `MulAut (FreeGroup (Fin 2))`. -/
theorem mulAut_mul_conj_eq (σ : MulAut (FreeGroup (Fin 2))) (x : FreeGroup (Fin 2)) :
    σ * MulAut.conj x = MulAut.conj (σ x) * σ := by ext t; simp

/-- Semidirect product multiplication `(φ_x * σ) * (φ_y * τ) = φ_{x * σ(y)} * (σ * τ)` in
`MulAut (FreeGroup (Fin 2))`. -/
theorem mulAut_conj_mul_semidirect (x y : FreeGroup (Fin 2))
    (σ τ : MulAut (FreeGroup (Fin 2))) :
    (MulAut.conj x * σ) * (MulAut.conj y * τ) = MulAut.conj (x * σ y) * (σ * τ) := by
  ext t; simp [mul_assoc]

/-- Semidirect conjugation `(φ_y * τ)⁻¹ * (φ_x * σ) * (φ_y * τ) =
φ_{τ⁻¹(y⁻¹ * x * σ(y))} * (τ⁻¹ * σ * τ)` in `MulAut (FreeGroup (Fin 2))`. -/
theorem mulAut_conj_semidirect_conj (x y : FreeGroup (Fin 2))
    (σ τ : MulAut (FreeGroup (Fin 2))) :
    (MulAut.conj y * τ)⁻¹ * (MulAut.conj x * σ) * (MulAut.conj y * τ) =
      MulAut.conj (τ.symm (y⁻¹ * x * σ y)) * (τ⁻¹ * σ * τ) := by
  ext t; simp [mul_assoc]

private abbrev matEntry (M : SL(2, ℤ)) (i j : Fin 2) : ℤ := (M : Matrix (Fin 2) (Fin 2) ℤ) i j

private noncomputable def abVec (z : FreeGroup (Fin 2)) : Fin 2 → ℤ :=
  abelianizationFreeGroupEquiv (Additive.ofMul (Group.Abelianization.of z))

@[simp] private lemma abVec_one : abVec 1 = 0 := by simp [abVec]

@[simp] private lemma abVec_mul (x y : FreeGroup (Fin 2)) : abVec (x * y) = abVec x + abVec y := by
  simp [abVec, map_mul Group.Abelianization.of, ofMul_mul]

@[simp] private lemma abVec_inv (x : FreeGroup (Fin 2)) : abVec x⁻¹ = -abVec x := by
  simp [abVec, map_inv Group.Abelianization.of, ofMul_inv]

private lemma abVec_map (φ : MulAut (FreeGroup (Fin 2))) (x : FreeGroup (Fin 2)) :
    abVec (φ x) = (endAbelianMat φ.toMonoidHom).mulVec (abVec x) :=
  abelianizationFreeGroupEquiv_map φ.toMonoidHom x

private lemma abFree_genU : abVec genU = ![1, 0] := by ext i; fin_cases i <;> simp [abVec, genU_def]
private lemma abFree_genV : abVec genV = ![0, 1] := by ext i; fin_cases i <;> simp [abVec, genV_def]

private lemma autAbelianHom_eq_toGL_of_entries (φ : MulAut (FreeGroup (Fin 2))) (M : SL(2, ℤ))
    (hu : abVec (φ genU) = ![matEntry M 0 0, matEntry M 1 0])
    (hv : abVec (φ genV) = ![matEntry M 0 1, matEntry M 1 1]) :
    autAbelianHom φ = Matrix.SpecialLinearGroup.toGL M := by
  apply Units.ext; ext i j; rw [coe_autAbelianHom, endAbelianMat_def, Matrix.of_apply]
  fin_cases j <;> fin_cases i
  exacts [by simpa [abVec, ← genU_def, matEntry] using congrFun hu 0,
    by simpa [abVec, ← genU_def, matEntry] using congrFun hu 1,
    by simpa [abVec, ← genV_def, matEntry] using congrFun hv 0,
    by simpa [abVec, ← genV_def, matEntry] using congrFun hv 1]

/-- The order-`2` involution `σ = φ_{vu} * s²` of `FreeGroup (Fin 2)` sending
`(u, v) ↦ (u⁻¹, v⁻¹)`. -/
def sigmaAut : MulAut (FreeGroup (Fin 2)) :=
  MulAut.conj (genV * genU) * sAut ^ 2

theorem sigmaAut_def : sigmaAut = MulAut.conj (genV * genU) * sAut ^ 2 := by rfl

@[simp, grind =]
theorem sigmaAut_genU : sigmaAut genU = genU⁻¹ := by
  rw [sigmaAut_def, MulAut.mul_apply, sAut_sq_genU, MulAut.conj_apply]; group

@[simp, grind =]
theorem sigmaAut_genV : sigmaAut genV = genV⁻¹ := by
  rw [sigmaAut_def, MulAut.mul_apply, sAut_sq_genV, MulAut.conj_apply]; group

/-- `sigmaAut` is an involution (`sigmaAut ^ 2 = 1`). -/
theorem sigmaAut_sq : sigmaAut ^ 2 = 1 :=
  freeGroup2_mulAut_ext (by simp [sq, MulAut.mul_apply]) (by simp [sq, MulAut.mul_apply])

/-- `sigmaAut` has multiplicative order `2` in `MulAut (FreeGroup (Fin 2))`. -/
theorem orderOf_sigmaAut : orderOf sigmaAut = 2 :=
  orderOf_eq_prime sigmaAut_sq fun h1 ↦ by
    have hu := congrArg (fun φ : MulAut (FreeGroup (Fin 2)) ↦ abVec (φ genU) 0) h1
    simp [abFree_genU] at hu

/-- `sigmaAut` belongs to `nielsenSubgroupH`. -/
theorem sigmaAut_mem_nielsenSubgroupH : sigmaAut ∈ nielsenSubgroupH := by
  rw [sigmaAut_def, nielsenSubgroupH_def]; refine Subgroup.mul_mem_sup ⟨genV * genU, rfl⟩ ?_
  rw [← braid3ToAutF2_fullTwist, fullTwist_def]; exact ⟨halfTwist 3 ^ 2, rfl⟩

/-- `sigmaAut` belongs to `AutPlusF2`. -/
theorem sigmaAut_mem_autPlusF2 : sigmaAut ∈ AutPlusF2 :=
  autPlusF2_eq_nielsenSubgroupH.symm ▸ sigmaAut_mem_nielsenSubgroupH

/-- The image of `sigmaAut` under `autAbelianHom` in `GL(2, ℤ)` is `-1`. -/
theorem autAbelianHom_sigmaAut : autAbelianHom sigmaAut = -1 := by
  rw [show (-1 : GL (Fin 2) ℤ) = Matrix.SpecialLinearGroup.toGL (-1 : SL(2, ℤ)) from
    Units.ext rfl]
  refine autAbelianHom_eq_toGL_of_entries sigmaAut (-1) ?_ ?_ <;>
    (ext i; fin_cases i <;> simp [abFree_genU, abFree_genV, matEntry])

/-- The image of `sigmaAut` under `autPlusToSL2Z` in `SL(2, ℤ)` is `-1`. -/
@[simp, grind =]
theorem autPlusToSL2Z_sigmaAut :
    autPlusToSL2Z ⟨sigmaAut, sigmaAut_mem_autPlusF2⟩ = -1 := by
  apply Subtype.ext
  simpa [coe_autAbelianHom] using congrArg Units.val autAbelianHom_sigmaAut

/-- The order-`4` automorphism `ι = φ_u * s` of `FreeGroup (Fin 2)` sending
`(u, v) ↦ (v, u⁻¹)`. -/
def iotaAut : MulAut (FreeGroup (Fin 2)) :=
  MulAut.conj genU * sAut

theorem iotaAut_def : iotaAut = MulAut.conj genU * sAut := by rfl

@[simp, grind =]
theorem iotaAut_genU : iotaAut genU = genV := by
  rw [iotaAut_def, MulAut.mul_apply, sAut_genU, MulAut.conj_apply]; group

@[simp, grind =]
theorem iotaAut_genV : iotaAut genV = genU⁻¹ := by
  rw [iotaAut_def, MulAut.mul_apply, sAut_genV, MulAut.conj_apply]; group

@[simp, grind =]
theorem iotaAut_symm_genU : iotaAut.symm genU = genV⁻¹ :=
  iotaAut.injective (by simp)

@[simp, grind =]
theorem iotaAut_symm_genV : iotaAut.symm genV = genU :=
  iotaAut.injective (by simp)

/-- The square of `iotaAut` is `sigmaAut`. -/
theorem iotaAut_sq : iotaAut ^ 2 = sigmaAut :=
  freeGroup2_mulAut_ext (by simp [sq, MulAut.mul_apply]) (by simp [sq, MulAut.mul_apply])

/-- The fourth power of `iotaAut` is `1`. -/
theorem iotaAut_pow_four : iotaAut ^ 4 = 1 := by
  rw [show (4 : ℕ) = 2 * 2 from rfl, pow_mul, iotaAut_sq, sigmaAut_sq]

/-- `iotaAut` has multiplicative order `4` in `MulAut (FreeGroup (Fin 2))`. -/
theorem orderOf_iotaAut : orderOf iotaAut = 4 := by
  refine orderOf_eq_of_pow_and_pow_div_prime iotaAut_pow_four fun p hp hdiv ↦ ?_
  have := Nat.le_of_dvd (by decide) hdiv; have := hp.two_le
  interval_cases p
  · rw [show 4 / 2 = 2 from rfl, iotaAut_sq]; intro h1
    have ho := orderOf_sigmaAut; rw [h1, orderOf_one] at ho; omega
  · exact absurd hdiv (by decide)
  · exact absurd hp (by decide)

/-- `iotaAut` belongs to `nielsenSubgroupH`. -/
theorem iotaAut_mem_nielsenSubgroupH : iotaAut ∈ nielsenSubgroupH := by
  rw [iotaAut_def, nielsenSubgroupH_def]
  exact Subgroup.mul_mem_sup ⟨genU, rfl⟩ ⟨halfTwist 3, braid3ToAutF2_halfTwist⟩

/-- `iotaAut` belongs to `AutPlusF2`. -/
theorem iotaAut_mem_autPlusF2 : iotaAut ∈ AutPlusF2 :=
  autPlusF2_eq_nielsenSubgroupH.symm ▸ iotaAut_mem_nielsenSubgroupH

/-- The image of `iotaAut` under `autAbelianHom` is `toGL matS`. -/
theorem autAbelianHom_iotaAut :
    autAbelianHom iotaAut = Matrix.SpecialLinearGroup.toGL matS := by
  refine autAbelianHom_eq_toGL_of_entries iotaAut matS ?_ ?_ <;>
    (ext i; fin_cases i <;> simp [abFree_genU, abFree_genV, matEntry])

/-- The image of `iotaAut` under `autPlusToSL2Z` in `SL(2, ℤ)` is `matS`. -/
@[simp, grind =]
theorem autPlusToSL2Z_iotaAut :
    autPlusToSL2Z ⟨iotaAut, iotaAut_mem_autPlusF2⟩ = matS := by
  apply Subtype.ext
  simpa [coe_autAbelianHom] using congrArg Units.val autAbelianHom_iotaAut

/-- The order-`3` cyclic automorphism `ζ = φ_u * β * s` of `FreeGroup (Fin 2)` sending
`(u, v) ↦ (v, v⁻¹ * u⁻¹)`. -/
def zetaAut : MulAut (FreeGroup (Fin 2)) :=
  MulAut.conj genU * betaAut * sAut

theorem zetaAut_def : zetaAut = MulAut.conj genU * betaAut * sAut := by rfl

@[simp, grind =]
theorem zetaAut_genU : zetaAut genU = genV := by
  rw [zetaAut_def, MulAut.mul_apply, MulAut.mul_apply, sAut_genU]
  simp only [map_mul, map_inv, betaAut_genU, betaAut_genV, MulAut.conj_apply]; group

@[simp, grind =]
theorem zetaAut_genV : zetaAut genV = genV⁻¹ * genU⁻¹ := by
  rw [zetaAut_def, MulAut.mul_apply, MulAut.mul_apply, sAut_genV]
  simp only [map_inv, betaAut_genU, MulAut.conj_apply]; group

@[simp, grind =]
theorem zetaAut_symm_genU : zetaAut.symm genU = genV⁻¹ * genU⁻¹ :=
  zetaAut.injective (by
    simp only [MulEquiv.apply_symm_apply, map_mul, map_inv, zetaAut_genU, zetaAut_genV,
      mul_inv_rev, inv_inv]
    group)

@[simp, grind =]
theorem zetaAut_symm_genV : zetaAut.symm genV = genU :=
  zetaAut.injective (by simp)

/-- The third power of `zetaAut` is `1`. -/
theorem zetaAut_pow_three : zetaAut ^ 3 = 1 := by
  refine freeGroup2_mulAut_ext ?_ ?_ <;> {
    rw [pow_three, ← mul_assoc, MulAut.mul_apply, MulAut.mul_apply]
    simp only [MulAut.one_apply, map_mul, map_inv, zetaAut_genU, zetaAut_genV, mul_inv_rev,
      inv_inv]
    group }

/-- `zetaAut` has multiplicative order `3` in `MulAut (FreeGroup (Fin 2))`. -/
theorem orderOf_zetaAut : orderOf zetaAut = 3 :=
  orderOf_eq_prime zetaAut_pow_three fun h1 ↦ by
    have hu := congrArg (fun φ : MulAut (FreeGroup (Fin 2)) ↦ abVec (φ genU) 0) h1
    simp [abFree_genU, abFree_genV] at hu

/-- `zetaAut` belongs to `nielsenSubgroupH`. -/
theorem zetaAut_mem_nielsenSubgroupH : zetaAut ∈ nielsenSubgroupH := by
  rw [zetaAut_def, mul_assoc, nielsenSubgroupH_def]
  exact Subgroup.mul_mem_sup ⟨genU, rfl⟩ ⟨sigma (1 : Fin (3 - 1)) * halfTwist 3, by simp⟩

/-- `zetaAut` belongs to `AutPlusF2`. -/
theorem zetaAut_mem_autPlusF2 : zetaAut ∈ AutPlusF2 :=
  autPlusF2_eq_nielsenSubgroupH.symm ▸ zetaAut_mem_nielsenSubgroupH

/-- The image of `zetaAut` under `autAbelianHom` is `toGL ((matB * matA) ^ 2)`. -/
theorem autAbelianHom_zetaAut :
    autAbelianHom zetaAut = Matrix.SpecialLinearGroup.toGL ((matB * matA) ^ 2) := by
  refine autAbelianHom_eq_toGL_of_entries zetaAut ((matB * matA) ^ 2) ?_ ?_ <;> {
    ext i; fin_cases i <;>
      simp [abFree_genU, abFree_genV, matEntry, sq, Matrix.mul_apply, Fin.sum_univ_two] }

/-- The image of `zetaAut⁻¹` under `autAbelianHom` is `toGL ((matB * matA) ^ (-2 : ℤ))`. -/
theorem autAbelianHom_zetaAut_inv :
    autAbelianHom zetaAut⁻¹ = Matrix.SpecialLinearGroup.toGL ((matB * matA) ^ (-2 : ℤ)) := by
  rw [show (-2 : ℤ) = -(2 : ℕ) from rfl, zpow_neg, zpow_natCast, map_inv, autAbelianHom_zetaAut,
    map_inv]

/-- The image of `zetaAut` under `autPlusToSL2Z` in `SL(2, ℤ)` is `(matB * matA) ^ 2`. -/
@[simp, grind =]
theorem autPlusToSL2Z_zetaAut :
    autPlusToSL2Z ⟨zetaAut, zetaAut_mem_autPlusF2⟩ = (matB * matA) ^ 2 := by
  apply Subtype.ext
  simpa [coe_autAbelianHom] using congrArg Units.val autAbelianHom_zetaAut

/-- The image of `zetaAut⁻¹` under `autPlusToSL2Z` in `SL(2, ℤ)` is `(matB * matA) ^ (-2 : ℤ)`. -/
theorem autPlusToSL2Z_zetaAut_inv :
    autPlusToSL2Z ⟨zetaAut⁻¹, AutPlusF2.inv_mem zetaAut_mem_autPlusF2⟩ =
      (matB * matA) ^ (-2 : ℤ) := by
  change autPlusToSL2Z (⟨zetaAut, zetaAut_mem_autPlusF2⟩ : AutPlusF2)⁻¹ =
    (matB * matA) ^ (-2 : ℤ)
  rw [map_inv, autPlusToSL2Z_zetaAut, show (-2 : ℤ) = -(2 : ℕ) from rfl, zpow_neg, zpow_natCast]

/-- Conjugation relation `σ⁻¹ * ζ * σ = φ_v * ζ` in `MulAut (FreeGroup (Fin 2))`. -/
theorem sigmaAut_inv_mul_zetaAut_mul_sigmaAut :
    sigmaAut⁻¹ * zetaAut * sigmaAut = MulAut.conj genV * zetaAut := by
  have hsig : sigmaAut⁻¹ = sigmaAut := inv_eq_of_mul_eq_one_left (by rw [← sq, sigmaAut_sq])
  rw [hsig]; refine freeGroup2_mulAut_ext ?_ ?_ <;> {
    simp only [MulAut.mul_apply, MulAut.conj_apply, map_mul, map_inv, sigmaAut_genU,
      sigmaAut_genV, zetaAut_genU, zetaAut_genV, mul_inv_rev, inv_inv]
    group }

/-- Conjugation relation `ζ * σ * ζ⁻¹ = φ_{v⁻¹} * σ` in `MulAut (FreeGroup (Fin 2))`. -/
theorem zetaAut_mul_sigmaAut_mul_zetaAut_inv :
    zetaAut * sigmaAut * zetaAut⁻¹ = MulAut.conj genV⁻¹ * sigmaAut := by
  refine freeGroup2_mulAut_ext ?_ ?_ <;>
    rw [MulAut.mul_apply, MulAut.mul_apply, MulAut.mul_apply, MulAut.inv_apply, MulAut.conj_apply]
  · simp only [map_mul, map_inv, sigmaAut_genU, sigmaAut_genV, zetaAut_genU, zetaAut_genV,
      zetaAut_symm_genU, inv_inv]
  · simp only [map_inv, sigmaAut_genU, sigmaAut_genV, zetaAut_genU, zetaAut_symm_genV, inv_inv]
    group

end SemidirectAndTorsionElements

/-! ### 2. Symmetric Presentation `F₂ = ⟨ℤ/3ℤ | (i - 1)i(i + 1)⟩` and Affirmation -/

section SymmetricPresentationAndAffirmation

private lemma zmod3_cases (i : ZMod 3) : i = 0 ∨ i = 1 ∨ i = 2 := by revert i; decide

/-- Relator set `{(i - 1) * i * (i + 1) | i : ZMod 3}` for the symmetric three-generator
presentation `⟨u, v, w | uvw⟩` of `FreeGroup (Fin 2)`. -/
def symmRelSet : Set (FreeGroup (ZMod 3)) :=
  Set.range fun i : ZMod 3 ↦ FreeGroup.of (i - 1) * FreeGroup.of i * FreeGroup.of (i + 1)

theorem symmRelSet_def :
    symmRelSet =
      Set.range fun i : ZMod 3 ↦ FreeGroup.of (i - 1) * FreeGroup.of i * FreeGroup.of (i + 1) := by
  rfl

/-- Normal closure subgroup of `symmRelSet` in `FreeGroup (ZMod 3)`. -/
def symmRelSubgroup : Subgroup (FreeGroup (ZMod 3)) :=
  Subgroup.normalClosure symmRelSet

theorem symmRelSubgroup_def : symmRelSubgroup = Subgroup.normalClosure symmRelSet := by rfl

/-- Generator map `ZMod 3 → FreeGroup (Fin 2)` sending `0 ↦ u`, `1 ↦ v`, and `2 ↦ (u * v)⁻¹`. -/
def symmGenVal (i : ZMod 3) : FreeGroup (Fin 2) :=
  if i = 0 then genU else if i = 1 then genV else (genU * genV)⁻¹

theorem symmGenVal_def (i : ZMod 3) :
    symmGenVal i = if i = 0 then genU else if i = 1 then genV else (genU * genV)⁻¹ := by rfl

@[simp, grind =]
theorem symmGenVal_zero : symmGenVal 0 = genU := by rfl

@[simp, grind =]
theorem symmGenVal_one : symmGenVal 1 = genV := by rfl

@[simp, grind =]
theorem symmGenVal_two : symmGenVal 2 = (genU * genV)⁻¹ := by rfl

private lemma symmRel_proof : ∀ r ∈ symmRelSet, FreeGroup.lift symmGenVal r = 1 := by
  rintro _ ⟨i, rfl⟩; dsimp only; rcases zmod3_cases i with rfl | rfl | rfl <;>
    simp [show (0 : ZMod 3) - 1 = 2 by decide, show (2 : ZMod 3) + 1 = 0 by decide,
      show (1 : ZMod 3) + 1 = 2 by decide, show (2 : ZMod 3) - 1 = 1 by decide]

private lemma symmRel_of_two :
    @PresentedGroup.of (ZMod 3) symmRelSet 2 =
      (@PresentedGroup.of (ZMod 3) symmRelSet 0 * @PresentedGroup.of (ZMod 3) symmRelSet 1)⁻¹ := by
  have hm := PresentedGroup.one_of_mem (rels := symmRelSet) ⟨(1 : ZMod 3), rfl⟩; dsimp only at hm
  rw [show (1 : ZMod 3) - 1 = 0 by decide, show (1 : ZMod 3) + 1 = 2 by decide] at hm
  exact eq_inv_of_mul_eq_one_right (by simpa [PresentedGroup.of, map_mul, mul_assoc] using hm)

/-- Canonical isomorphism `PresentedGroup symmRelSet ≃* FreeGroup (Fin 2)` identifying the
symmetric presentation `⟨ℤ/3ℤ | (i - 1)i(i + 1)⟩` with `FreeGroup (Fin 2)`. -/
noncomputable def symmFreeGroupEquiv : PresentedGroup symmRelSet ≃* FreeGroup (Fin 2) :=
  MonoidHom.toMulEquiv (PresentedGroup.toGroup symmRel_proof)
    (FreeGroup.lift fun j : Fin 2 ↦
      if j = 0 then PresentedGroup.of (0 : ZMod 3) else PresentedGroup.of (1 : ZMod 3))
    (by
      refine PresentedGroup.ext fun i ↦ ?_; rcases zmod3_cases i with rfl | rfl | rfl <;>
        simp [PresentedGroup.toGroup.of, genU_def, genV_def, symmRel_of_two])
    (freeGroup2_hom_ext (by simp [PresentedGroup.toGroup.of, genU_def])
      (by simp [PresentedGroup.toGroup.of, genV_def]))

@[simp, grind =]
theorem symmFreeGroupEquiv_of_zero :
    symmFreeGroupEquiv (PresentedGroup.of (0 : ZMod 3)) = genU := by rfl

@[simp, grind =]
theorem symmFreeGroupEquiv_of_one :
    symmFreeGroupEquiv (PresentedGroup.of (1 : ZMod 3)) = genV := by rfl

@[simp, grind =]
theorem symmFreeGroupEquiv_of_two :
    symmFreeGroupEquiv (PresentedGroup.of (2 : ZMod 3)) = (genU * genV)⁻¹ := by rfl

/-- Under `symmFreeGroupEquiv`, `zetaAut` acts on the symmetric generators `i : ZMod 3` by the
cyclic shift `i ↦ i + 1`. -/
theorem zetaAut_symmFreeGroupEquiv_of (i : ZMod 3) :
    zetaAut (symmFreeGroupEquiv (PresentedGroup.of i)) =
      symmFreeGroupEquiv (PresentedGroup.of (i + 1)) := by
  rcases zmod3_cases i with rfl | rfl | rfl
  · simp
  · rw [show (1 + 1 : ZMod 3) = 2 by decide]; simp
  · rw [show (2 + 1 : ZMod 3) = 0 by decide]
    simp only [symmFreeGroupEquiv_of_two, symmFreeGroupEquiv_of_zero, map_inv, map_mul,
      zetaAut_genU, zetaAut_genV]
    group

/-- Predicate asserting that a positive word in `ZMod 3` contains no consecutive cyclic triple
`[a, a + 1, a + 2]`. -/
def IsReducedSymmWord : List (ZMod 3) → Prop
  | [] | [_] | [_, _] => True
  | a :: b :: c :: rest => ¬(b = a + 1 ∧ c = a + 2) ∧ IsReducedSymmWord (b :: c :: rest)

@[simp]
theorem isReducedSymmWord_nil : IsReducedSymmWord [] := by trivial

@[simp]
theorem isReducedSymmWord_singleton (a : ZMod 3) : IsReducedSymmWord [a] := by trivial

@[simp]
theorem isReducedSymmWord_pair (a b : ZMod 3) : IsReducedSymmWord [a, b] := by trivial

@[simp, grind =]
theorem isReducedSymmWord_cons_cons_cons (a b c : ZMod 3) (rest : List (ZMod 3)) :
    IsReducedSymmWord (a :: b :: c :: rest) ↔
      ¬(b = a + 1 ∧ c = a + 2) ∧ IsReducedSymmWord (b :: c :: rest) := by rfl

/-- Subtype of reduced positive words in `ZMod 3`. -/
abbrev RedSymmWord := { w : List (ZMod 3) // IsReducedSymmWord w }

private def symmWordEval (w : List (ZMod 3)) : PresentedGroup symmRelSet :=
  (w.map PresentedGroup.of).prod

@[simp]
private lemma symmWordEval_nil : symmWordEval [] = 1 := rfl

@[simp]
private lemma symmWordEval_cons (a : ZMod 3) (w : List (ZMod 3)) :
    symmWordEval (a :: w) = PresentedGroup.of a * symmWordEval w := rfl

@[simp]
private lemma symmWordEval_append (w₁ w₂ : List (ZMod 3)) :
    symmWordEval (w₁ ++ w₂) = symmWordEval w₁ * symmWordEval w₂ := by
  simp [symmWordEval, List.map_append, List.prod_append]

private def consRedSymm (a : ZMod 3) : List (ZMod 3) → List (ZMod 3)
  | b :: c :: rest => if b = a + 1 ∧ c = a + 2 then rest else a :: b :: c :: rest
  | l => a :: l

private lemma consRedSymm_cons_cons (a b c : ZMod 3) (rest : List (ZMod 3)) :
    consRedSymm a (b :: c :: rest) =
      if b = a + 1 ∧ c = a + 2 then rest else a :: b :: c :: rest := rfl

private lemma isReducedSymmWord_tail {a : ZMod 3} {w : List (ZMod 3)}
    (hw : IsReducedSymmWord (a :: w)) : IsReducedSymmWord w := by
  rcases w with _ | ⟨_, _ | ⟨_, _⟩⟩ <;> simp only [IsReducedSymmWord] at hw ⊢
  exact hw.2

private lemma isReducedSymmWord_consRedSymm (a : ZMod 3) {w : List (ZMod 3)}
    (hw : IsReducedSymmWord w) : IsReducedSymmWord (consRedSymm a w) := by
  rcases w with _ | ⟨b, _ | ⟨c, rest⟩⟩
  · simp [consRedSymm]
  · simp [consRedSymm]
  · rw [consRedSymm_cons_cons]; split_ifs with h
    · exact isReducedSymmWord_tail (isReducedSymmWord_tail hw)
    · exact ⟨h, hw⟩

private lemma consRedSymm_of_isReduced {a : ZMod 3} {w : List (ZMod 3)}
    (hw : IsReducedSymmWord (a :: w)) : consRedSymm a w = a :: w := by
  rcases w with _ | ⟨_, _ | ⟨_, _⟩⟩ <;> simp only [consRedSymm, IsReducedSymmWord] at hw ⊢
  exact ite_eq_right_iff.mpr fun h ↦ absurd h hw.1

private lemma consRedSymm_three (a : ZMod 3) :
    ∀ {w : List (ZMod 3)}, IsReducedSymmWord w →
      consRedSymm (a - 1) (consRedSymm a (consRedSymm (a + 1) w)) = w
  | [], _ => by revert a; decide
  | [x], hw => by clear hw; revert a x; decide
  | [x, y], hw => by clear hw; revert a x y; decide
  | [x, y, z], hw => by
    simp only [isReducedSymmWord_cons_cons_cons, isReducedSymmWord_pair, and_true] at hw
    revert a x y z hw; decide
  | x :: y :: z :: u :: rest, hw => by
    obtain ⟨h1, h2, h3⟩ := hw; clear h3
    rw [consRedSymm_cons_cons]
    split_ifs with hc1
    · have hza : ¬(z = a + 1 ∧ u = a + 2) := fun hzu ↦
        h2 (by clear h1 h2; revert a x y z u hc1 hzu; decide)
      rw [consRedSymm_cons_cons, ite_eq_right_iff.mpr fun h ↦ absurd h hza]
      have hza' : ¬(a = a - 1 + 1 ∧ z = a - 1 + 2) := fun haz ↦
        h1 (by clear h1 h2 hza; revert a x y z hc1 haz; decide)
      rw [consRedSymm_cons_cons, ite_eq_right_iff.mpr fun h ↦ absurd h hza']
      have hxy : a - 1 = x ∧ a = y := by clear h1 h2 hza hza'; revert a x y hc1; decide
      rw [hxy.1, hxy.2]
    · rw [consRedSymm_cons_cons]
      split_ifs with hc2
      · have hyz : ¬(y = a - 1 + 1 ∧ z = a - 1 + 2) := fun hyz' ↦
          hc1 (by clear h1 h2 hc1; revert a x y z hc2 hyz'; decide)
        rw [consRedSymm_cons_cons, ite_eq_right_iff.mpr fun h ↦ absurd h hyz]
        have hx : a - 1 = x := by clear h1 h2 hc1 hyz; revert a x hc2; decide
        rw [hx]
      · rw [consRedSymm_cons_cons, ite_eq_left_iff.mpr]
        intro hnot; exfalso; apply hnot; clear hnot h1 h2 hc1 hc2; revert a; decide

private noncomputable def consRedSymmPerm (a : ZMod 3) : Equiv.Perm RedSymmWord where
  toFun w := ⟨consRedSymm a w.1, isReducedSymmWord_consRedSymm a w.2⟩
  invFun w := ⟨consRedSymm (a + 1) (consRedSymm (a - 1) w.1),
    isReducedSymmWord_consRedSymm _ (isReducedSymmWord_consRedSymm _ w.2)⟩
  left_inv w := Subtype.ext (by
    have ha : a - 1 - 1 = a + 1 := by revert a; decide
    have h := consRedSymm_three (a - 1) w.2; rwa [ha, sub_add_cancel] at h)
  right_inv w := Subtype.ext (by
    have ha : a + 1 + 1 = a - 1 := by revert a; decide
    have h := consRedSymm_three (a + 1) w.2; rwa [add_sub_cancel_right, ha] at h)

private lemma symmAction_rel : ∀ r ∈ symmRelSet, FreeGroup.lift consRedSymmPerm r = 1 := by
  rintro _ ⟨i, rfl⟩; refine Equiv.ext fun w ↦ Subtype.ext ?_
  simp only [map_mul, FreeGroup.lift_apply_of]; exact consRedSymm_three i w.2

/-- Left multiplication action of `PresentedGroup symmRelSet` on reduced positive words
`RedSymmWord`. -/
noncomputable def symmAction : PresentedGroup symmRelSet →* Equiv.Perm RedSymmWord :=
  PresentedGroup.toGroup symmAction_rel

/-- Unique reduced positive word in `ZMod 3` representing `x : FreeGroup (Fin 2)`. -/
noncomputable def symmReducedWord (x : FreeGroup (Fin 2)) : List (ZMod 3) :=
  (symmAction (symmFreeGroupEquiv.symm x) ⟨[], isReducedSymmWord_nil⟩).1

theorem symmReducedWord_def (x : FreeGroup (Fin 2)) :
    symmReducedWord x =
      (symmAction (symmFreeGroupEquiv.symm x) ⟨[], isReducedSymmWord_nil⟩).1 := by rfl

/-- `symmReducedWord x` is reduced (`IsReducedSymmWord`). -/
theorem isReducedSymmWord_symmReducedWord (x : FreeGroup (Fin 2)) :
    IsReducedSymmWord (symmReducedWord x) :=
  (symmAction (symmFreeGroupEquiv.symm x) ⟨[], isReducedSymmWord_nil⟩).2

/-- Positive word length `l⁺(x)` of `x : FreeGroup (Fin 2)` in the symmetric presentation. -/
noncomputable def symmPosLen (x : FreeGroup (Fin 2)) : ℕ :=
  (symmReducedWord x).length

theorem symmPosLen_def (x : FreeGroup (Fin 2)) :
    symmPosLen x = (symmReducedWord x).length := by rfl

private lemma symmAction_of (a : ZMod 3) (w : RedSymmWord) :
    (symmAction (PresentedGroup.of a) w).1 = consRedSymm a w.1 := rfl

private lemma symmAction_symmWordEval {w : List (ZMod 3)} (hw : IsReducedSymmWord w) :
    (symmAction (symmWordEval w) ⟨[], isReducedSymmWord_nil⟩).1 = w := by
  induction w with
  | nil => simp [symmAction]
  | cons a t ih =>
    rw [symmWordEval_cons, map_mul, Equiv.Perm.mul_apply, symmAction_of,
      ih (isReducedSymmWord_tail hw), consRedSymm_of_isReduced hw]

private lemma symmWordEval_consRedSymm (a : ZMod 3) (w : List (ZMod 3)) :
    symmWordEval (consRedSymm a w) = PresentedGroup.of a * symmWordEval w := by
  rcases w with _ | ⟨b, _ | ⟨c, rest⟩⟩
  · simp [consRedSymm]
  · simp [consRedSymm]
  · rw [consRedSymm_cons_cons]; split_ifs with h
    · rcases h with ⟨rfl, rfl⟩
      have h1 := PresentedGroup.one_of_mem (rels := symmRelSet) ⟨a + 1, rfl⟩
      dsimp only at h1; rw [show a + 1 - 1 = a by ring, show a + 1 + 1 = a + 2 by ring] at h1
      have hrel : PresentedGroup.of a * PresentedGroup.of (a + 1) *
          @PresentedGroup.of (ZMod 3) symmRelSet (a + 2) = 1 := by
        simpa [PresentedGroup.of, map_mul, mul_assoc] using h1
      simp only [symmWordEval_cons]
      rw [← mul_assoc (PresentedGroup.of a),
        ← mul_assoc (PresentedGroup.of a * PresentedGroup.of (a + 1)), hrel, one_mul]
    · simp

private lemma symmWordEval_symmAction (g : PresentedGroup symmRelSet) :
    symmWordEval (symmAction g ⟨[], isReducedSymmWord_nil⟩).1 = g := by
  let H : Subgroup (PresentedGroup symmRelSet) :=
    { carrier := { k | ∀ g₂, symmWordEval (symmAction (k * g₂) ⟨[], isReducedSymmWord_nil⟩).1 =
        k * symmWordEval (symmAction g₂ ⟨[], isReducedSymmWord_nil⟩).1 }
      one_mem' := fun _ ↦ by simp
      mul_mem' := fun hx hy g₂ ↦ by
        simp only [Set.mem_ofPred_eq] at hx hy ⊢; rw [mul_assoc, hx, mul_assoc, hy]
      inv_mem' := fun {x} hx g₂ ↦ by
        simp only [Set.mem_ofPred_eq] at hx ⊢
        have h1 := hx (x⁻¹ * g₂); rw [mul_inv_cancel_left] at h1
        exact eq_inv_mul_of_mul_eq h1.symm }
  simpa using PresentedGroup.generated_by symmRelSet H (fun i g₂ ↦ by
    rw [map_mul, Equiv.Perm.mul_apply, symmAction_of]; exact symmWordEval_consRedSymm i _) g 1

/-- Every `x : FreeGroup (Fin 2)` has a unique reduced positive word `w : List (ZMod 3)` whose
product in `PresentedGroup symmRelSet` maps to `x` under `symmFreeGroupEquiv`, namely
`symmReducedWord x`. -/
theorem symmReducedWord_unique (x : FreeGroup (Fin 2)) (w : List (ZMod 3)) :
    (IsReducedSymmWord w ∧ symmFreeGroupEquiv ((w.map PresentedGroup.of).prod) = x) ↔
      w = symmReducedWord x := by
  constructor
  · rintro ⟨hw, rfl⟩
    rw [symmReducedWord_def, MulEquiv.symm_apply_apply]
    exact (symmAction_symmWordEval hw).symm
  · rintro rfl
    refine ⟨isReducedSymmWord_symmReducedWord x, ?_⟩
    change symmFreeGroupEquiv (symmWordEval (symmReducedWord x)) = x
    rw [symmReducedWord_def, symmWordEval_symmAction, MulEquiv.apply_symm_apply]

private lemma symmPosLen_le_of_eq {x : FreeGroup (Fin 2)} {w : List (ZMod 3)}
    (h : x = symmFreeGroupEquiv (symmWordEval w)) : symmPosLen x ≤ w.length := by
  have hsx : symmFreeGroupEquiv.symm x = symmWordEval w :=
    symmFreeGroupEquiv.injective (by rw [MulEquiv.apply_symm_apply, h])
  rw [symmPosLen_def, symmReducedWord_def, hsx]; clear h hsx; induction w with
  | nil => simp [symmAction]
  | cons a t ih =>
    rw [symmWordEval_cons, map_mul, Equiv.Perm.mul_apply, symmAction_of]
    have hstep (s : List (ZMod 3)) : (consRedSymm a s).length ≤ s.length + 1 := by
      rcases s with _ | ⟨_, _ | ⟨_, _⟩⟩
      · simp [consRedSymm]
      · simp [consRedSymm]
      · rw [consRedSymm_cons_cons]; split_ifs <;> simp only [List.length_cons] <;> omega
    exact (hstep _).trans (Nat.succ_le_succ ih)

private lemma zetaAut_symmFreeGroupEquiv_symmWordEval (w : List (ZMod 3)) :
    zetaAut (symmFreeGroupEquiv (symmWordEval w)) =
      symmFreeGroupEquiv (symmWordEval (w.map (· + 1))) := by
  induction w with
  | nil => simp
  | cons a t ih =>
    simp only [symmWordEval_cons, List.map_cons, map_mul, zetaAut_symmFreeGroupEquiv_of, ih]

private lemma isReducedSymmWord_map_add_one :
    ∀ {w : List (ZMod 3)}, IsReducedSymmWord w → IsReducedSymmWord (w.map (· + 1))
  | [], _ | [_], _ | [_, _], _ => trivial
  | a :: b :: c :: rest, hw =>
    ⟨fun ⟨h1, h2⟩ ↦ by
      dsimp only at h1 h2
      exact hw.1 ⟨add_right_cancel h1, add_right_cancel (b := (1 : ZMod 3)) (by rw [h2]; ring)⟩,
      isReducedSymmWord_map_add_one hw.2⟩

private lemma isReducedSymmWord_suffix :
    ∀ {l₁ l₂ : List (ZMod 3)}, IsReducedSymmWord (l₁ ++ l₂) → IsReducedSymmWord l₂
  | [], _, h => h
  | _ :: _, _, h => isReducedSymmWord_suffix (isReducedSymmWord_tail h)

private lemma list_cons_append_last {α : Type*} : ∀ (l : List α), 2 ≤ l.length →
    ∃ (a z : α) (mid : List α), l = a :: (mid ++ [z]) ∧ mid.length + 2 = l.length
  | [], h | [_], h => by simp at h
  | [a, z], _ => ⟨a, z, [], rfl, rfl⟩
  | a :: b :: c :: t, _ => by
    obtain ⟨_, z, mid, hrec, hlen⟩ := list_cons_append_last (b :: c :: t) (by simp)
    rcases List.cons.inj hrec with ⟨rfl, htail⟩
    exact ⟨a, z, b :: mid, by rw [htail]; rfl, by simp at hlen ⊢; omega⟩

private lemma list_append_singleton_inj {α : Type*} :
    ∀ {l₁ l₂ : List α} {a b : α}, l₁ ++ [a] = l₂ ++ [b] → l₁ = l₂ ∧ a = b
  | [], [], _, _, h => ⟨rfl, (List.cons.inj h).1⟩
  | [], _ :: _, _, _, h | _ :: _, [], _, _, h => by simp at h
  | _ :: _, _ :: _, _, _, h => by
    rcases List.cons.inj h with ⟨rfl, h'⟩
    obtain ⟨rfl, rfl⟩ := list_append_singleton_inj h'; exact ⟨rfl, rfl⟩

private lemma isReducedSymmWord_append_ends :
    ∀ {p₁ p₂ : List (ZMod 3)} {a b : ZMod 3},
      IsReducedSymmWord (p₁ ++ [a]) → IsReducedSymmWord (b :: p₂) →
      (∀ q c, p₁ = q ++ [c] → ¬(a = c + 1 ∧ b = c + 2)) →
      (∀ d q, p₂ = d :: q → ¬(b = a + 1 ∧ d = a + 2)) →
      IsReducedSymmWord ((p₁ ++ [a]) ++ (b :: p₂))
  | [], [], _, _, _, _, _, _ => trivial
  | [], d :: q, _, _, _, hw₂, _, hright => ⟨hright d q rfl, hw₂⟩
  | [x], _, _, _, _, hw₂, hleft, hright =>
    ⟨hleft [] x rfl,
      isReducedSymmWord_append_ends (p₁ := []) trivial hw₂ (fun _ _ h ↦ by simp at h) hright⟩
  | [x, y], _, _, _, hw₁, hw₂, hleft, hright =>
    ⟨hw₁.1, isReducedSymmWord_append_ends (p₁ := [y]) trivial hw₂
      (fun q c hq ↦ hleft (x :: q) c (by rw [hq]; rfl)) hright⟩
  | x :: y :: z :: t', _, _, _, hw₁, hw₂, hleft, hright =>
    ⟨hw₁.1, isReducedSymmWord_append_ends (p₁ := y :: z :: t') hw₁.2 hw₂
      (fun q c hq ↦ hleft (x :: q) c (by rw [hq]; rfl)) hright⟩

private lemma list_three_decompose : ∀ (l : List (ZMod 3)), 3 ≤ l.length →
    ∃ (i₁ i₂ in1 in0 : ZMod 3) (mid₁ mid₂ : List (ZMod 3)),
      l = i₁ :: i₂ :: (mid₁ ++ [in0]) ∧ l = (i₁ :: mid₂) ++ [in1, in0]
  | [], h | [_], h | [_, _], h => by simp at h
  | [i₁, i₂, in0], _ => ⟨i₁, i₂, i₂, in0, [], [], rfl, rfl⟩
  | i₁ :: i₂ :: c :: d :: t, _ => by
    obtain ⟨_, _, in1, in0, mid₁', mid₂', h1, h2⟩ :=
      list_three_decompose (i₂ :: c :: d :: t) (by simp)
    rcases List.cons.inj h1 with ⟨rfl, h1a⟩; rcases List.cons.inj h1a with ⟨rfl, h1'⟩
    exact ⟨i₁, i₂, in1, in0, c :: mid₁', i₂ :: mid₂', by rw [h1']; rfl,
      by rw [(List.cons.inj h2).2]; rfl⟩

private lemma not_isReducedSymmWord_self_append_add_one {w : List (ZMod 3)} (hlen : 2 ≤ w.length)
    (hw_red : IsReducedSymmWord w)
    (hcocycle : symmFreeGroupEquiv (symmWordEval w) *
      zetaAut (symmFreeGroupEquiv (symmWordEval w)) *
      (zetaAut ^ 2) (symmFreeGroupEquiv (symmWordEval w)) = 1) :
    ¬IsReducedSymmWord (w ++ w.map (· + 1)) := by
  intro hred12
  have hmap2 : w.map (· + 2) = (w.map (· + 1)).map (· + 1) := by
    rw [List.map_map]; congr 1; ext i; revert i; decide
  have hred23 : IsReducedSymmWord (w.map (· + 1) ++ w.map (· + 2)) := by
    rw [hmap2, ← List.map_append]; exact isReducedSymmWord_map_add_one hred12
  obtain ⟨a, z, mid, hw_end, _⟩ := list_cons_append_last w hlen
  have hw_end' : w = (a :: mid) ++ [z] := by rw [hw_end]; rfl
  have hmap1' : w.map (· + 1) = (a + 1) :: (mid ++ [z]).map (· + 1) := by rw [hw_end]; rfl
  have hred123 : IsReducedSymmWord (w ++ w.map (· + 1) ++ w.map (· + 2)) := by
    have hw1 : IsReducedSymmWord ((a :: mid) ++ [z]) := by rwa [← hw_end']
    have hw23 : IsReducedSymmWord ((a + 1) :: ((mid ++ [z]).map (· + 1) ++ w.map (· + 2))) := by
      rwa [hmap1', List.cons_append] at hred23
    have h12' : IsReducedSymmWord
        (((a :: mid) ++ [z]) ++ ((a + 1) :: (mid ++ [z]).map (· + 1))) := by
      rwa [← hw_end', ← hmap1']
    have hdone := isReducedSymmWord_append_ends hw1 hw23 (fun q c hq ↦ ?_) (fun d q hd ↦ ?_)
    · rwa [← List.cons_append, ← hmap1', ← hw_end', ← List.append_assoc] at hdone
    · rw [hq, List.append_assoc, List.singleton_append, List.append_assoc] at h12'
      exact (isReducedSymmWord_suffix h12').1
    · obtain ⟨b, mid', hbm⟩ : ∃ b mid', (mid ++ [z]).map (· + 1) = b :: mid' := by
        rcases mid with _ | ⟨_, _⟩ <;> exact ⟨_, _, rfl⟩
      rw [hbm, List.cons_append] at hd; rcases List.cons.inj hd with ⟨rfl, _⟩
      rw [hbm, List.append_assoc, List.singleton_append] at h12'
      exact (isReducedSymmWord_suffix h12').1
  have heval3 : symmWordEval (w ++ w.map (· + 1) ++ w.map (· + 2)) = 1 := by
    apply symmFreeGroupEquiv.injective
    rw [map_one, symmWordEval_append, symmWordEval_append, map_mul, map_mul, hmap2,
      ← zetaAut_symmFreeGroupEquiv_symmWordEval (w.map (· + 1)),
      ← zetaAut_symmFreeGroupEquiv_symmWordEval]
    simpa [sq] using hcocycle
  have hact := congrArg (fun g ↦ (symmAction g ⟨[], isReducedSymmWord_nil⟩).1) heval3
  rw [symmAction_symmWordEval hred123, map_one, Equiv.Perm.one_apply] at hact
  have hlen0 := congrArg List.length hact
  simp only [List.length_append, List.length_nil] at hlen0; omega

/-- If `x : FreeGroup (Fin 2)` satisfies the order-`3` cocycle identity
`x * zetaAut x * (zetaAut ^ 2) x = 1` and minimizes `symmPosLen` along its twisted conjugation
orbit `{u⁻¹ * x * zetaAut u | u : FreeGroup (Fin 2)}`, then `symmPosLen x ≤ 1`. -/
theorem appendixC_affirmation {x : FreeGroup (Fin 2)}
    (hcocycle : x * zetaAut x * (zetaAut ^ 2) x = 1)
    (hmin : ∀ u : FreeGroup (Fin 2), symmPosLen x ≤ symmPosLen (u⁻¹ * x * zetaAut u)) :
    symmPosLen x ≤ 1 := by
  by_contra hgt; have hge2 : 2 ≤ symmPosLen x := by omega
  let w : List (ZMod 3) := symmReducedWord x
  have hw_red : IsReducedSymmWord w := isReducedSymmWord_symmReducedWord x
  have hx_eq : x = symmFreeGroupEquiv (symmWordEval w) := by
    dsimp only [w]; rw [symmReducedWord_def, symmWordEval_symmAction, MulEquiv.apply_symm_apply]
  have hw_len : w.length = symmPosLen x := (symmPosLen_def x).symm
  have hnot_red12 : ¬IsReducedSymmWord (w ++ w.map (· + 1)) :=
    not_isReducedSymmWord_self_append_add_one (hw_len ▸ hge2) hw_red (hx_eq ▸ hcocycle)
  have hge3 : 3 ≤ w.length := by
    by_contra hlt3
    obtain ⟨a, z, mid, hw_end, hmid_len⟩ := list_cons_append_last w (by omega)
    have hmid0 : mid = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst hmid0; rw [hw_end] at hnot_red12
    exact hnot_red12 (by
      clear hnot_red12 hw_end
      simp only [IsReducedSymmWord, List.map_cons, List.map_nil, List.cons_append, List.nil_append]
      revert a z; decide)
  obtain ⟨i₁, i₂, in1, in0, mid₁, mid₂, hw_form1, hw_form2⟩ := list_three_decompose w hge3
  have htriple : (in0 = i₁ ∧ i₂ = i₁ + 1) ∨ (in1 = i₁ - 1 ∧ in0 = i₁) := by
    by_contra hno; apply hnot_red12
    have hw1' : w = (i₁ :: i₂ :: mid₁) ++ [in0] := by rw [hw_form1]; rfl
    have hw2_map : w.map (· + 1) = (i₁ + 1) :: (i₂ + 1) :: (mid₁ ++ [in0]).map (· + 1) := by
      rw [hw_form1]; rfl
    have hw1_red : IsReducedSymmWord ((i₁ :: i₂ :: mid₁) ++ [in0]) := by rwa [← hw1']
    have hw2_red : IsReducedSymmWord ((i₁ + 1) :: (i₂ + 1) :: (mid₁ ++ [in0]).map (· + 1)) := by
      rw [← hw2_map]; exact isReducedSymmWord_map_add_one hw_red
    change IsReducedSymmWord (w ++ w.map (· + 1)); rw [hw2_map, hw1']
    refine isReducedSymmWord_append_ends hw1_red hw2_red (fun q c hq ↦ ?_) (fun d q hd ↦ ?_)
    · have hq' : (q ++ [c]) ++ [in0] = (i₁ :: mid₂ ++ [in1]) ++ [in0] := by
        calc (q ++ [c]) ++ [in0] = (i₁ :: i₂ :: mid₁) ++ [in0] := by rw [← hq]
          _ = w := hw1'.symm
          _ = (i₁ :: mid₂ ++ [in1]) ++ [in0] := by
              rw [hw_form2]; simp [List.cons_append, List.append_assoc]
      have hc : c = in1 := (list_append_singleton_inj (list_append_singleton_inj hq').1).2
      rintro ⟨hac, hbc⟩; rw [hc] at hac hbc; apply hno; right
      clear hno hw_form1 hw_form2 hw1' hw2_map hw1_red hw2_red hq hq' hc
      revert i₁ in1 in0 hac hbc; decide
    · rcases List.cons.inj hd with ⟨rfl, hq_eq⟩
      rintro ⟨hba, hda⟩; apply hno; left
      clear hno hw_form1 hw_form2 hw1' hw2_map hw1_red hw2_red hd hq_eq
      revert i₁ i₂ in0 hba hda; decide
  have hrel' : symmFreeGroupEquiv (PresentedGroup.of (in0 - 1)) *
      symmFreeGroupEquiv (PresentedGroup.of in0) *
      symmFreeGroupEquiv (PresentedGroup.of (in0 + 1)) = 1 := by
    rw [← map_mul, ← map_mul]; convert map_one symmFreeGroupEquiv
    simpa [PresentedGroup.of, map_mul] using
      PresentedGroup.one_of_mem (rels := symmRelSet) ⟨in0, rfl⟩
  have hw_l1 := congrArg List.length hw_form1; have hw_l2 := congrArg List.length hw_form2
  simp only [List.length_cons, List.length_append, List.length_nil] at hw_l1 hw_l2
  have hstep (u : FreeGroup (Fin 2)) (m : List (ZMod 3))
      (horb : u⁻¹ * x * zetaAut u = symmFreeGroupEquiv (symmWordEval m))
      (hml : m.length + 3 = w.length) : False := by
    have hml' : m.length + 3 = symmPosLen x := hml
    have := (hmin u).trans (symmPosLen_le_of_eq horb); omega
  rcases htriple with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · refine hstep (symmFreeGroupEquiv (PresentedGroup.of (in0 - 1)))⁻¹ mid₁ ?_ (by omega)
    rw [hx_eq, hw_form1, map_inv, zetaAut_symmFreeGroupEquiv_of, sub_add_cancel]
    simp only [inv_inv, symmWordEval_cons, symmWordEval_append, symmWordEval_nil, mul_one, map_mul]
    calc _ = (symmFreeGroupEquiv (PresentedGroup.of (in0 - 1)) *
            symmFreeGroupEquiv (PresentedGroup.of in0) *
            symmFreeGroupEquiv (PresentedGroup.of (in0 + 1))) *
            symmFreeGroupEquiv (symmWordEval mid₁) *
            (symmFreeGroupEquiv (PresentedGroup.of in0) *
              (symmFreeGroupEquiv (PresentedGroup.of in0))⁻¹) := by group
      _ = symmFreeGroupEquiv (symmWordEval mid₁) := by
          rw [hrel', one_mul, mul_inv_cancel, mul_one]
  · refine hstep (symmFreeGroupEquiv (PresentedGroup.of in0)) mid₂ ?_ (by omega)
    rw [hx_eq, hw_form2, zetaAut_symmFreeGroupEquiv_of]
    simp only [symmWordEval_cons, symmWordEval_append, symmWordEval_nil, mul_one, map_mul]
    calc _ = symmFreeGroupEquiv (symmWordEval mid₂) *
          (symmFreeGroupEquiv (PresentedGroup.of (in0 - 1)) *
            symmFreeGroupEquiv (PresentedGroup.of in0) *
            symmFreeGroupEquiv (PresentedGroup.of (in0 + 1))) := by group
      _ = symmFreeGroupEquiv (symmWordEval mid₂) := by rw [hrel', mul_one]

end SymmetricPresentationAndAffirmation

/-! ### 3. Appendix C Co-Corollary (ii): Torsion Conjugacy Classes in `Aut⁺(F₂)` -/

section AppendixCCoCorollaryAutPlusF2

private lemma isConj_orderOf_eq {G : Type*} [Group G] {a b : G} (h : IsConj a b) :
    orderOf a = orderOf b := by
  obtain ⟨c, rfl⟩ := isConj_iff.mp h
  exact (orderOf_injective (MulAut.conj c).toMonoidHom (MulAut.conj c).injective a).symm

private lemma isConj_map {G H : Type*} [Group G] [Group H] (f : G →* H) {a b : G}
    (h : IsConj a b) : IsConj (f a) (f b) := by
  obtain ⟨c, rfl⟩ := isConj_iff.mp h; exact isConj_iff.mpr ⟨f c, by simp [map_mul, map_inv]⟩

private lemma isConj_inv {G : Type*} [Group G] {a b : G} (h : IsConj a b) : IsConj a⁻¹ b⁻¹ := by
  obtain ⟨c, rfl⟩ := isConj_iff.mp h; exact isConj_iff.mpr ⟨c, by simp [mul_inv_rev, mul_assoc]⟩

/-- Any finite-order automorphism of `FreeGroup (Fin 2)` acting trivially on the abelianization
is the identity automorphism. -/
theorem eq_one_of_autAbelianHom_eq_one_of_isOfFinOrder
    {u : MulAut (FreeGroup (Fin 2))} (hab : autAbelianHom u = 1) (hfin : IsOfFinOrder u) :
    u = 1 := by
  have hmem : u ∈ MulAut.innerAut (FreeGroup (Fin 2)) := by
    rw [← ker_autAbelianHom_fin2_eq_innerAut, MonoidHom.mem_ker]; exact hab
  obtain ⟨x, rfl⟩ := hmem
  obtain ⟨k, hk, huk⟩ := isOfFinOrder_iff_pow_eq_one.mp hfin
  have hx1 : x = 1 := pow_left_injective hk.ne'
    ((eq_one_of_mulAut_conj_eq_one_freeGroup le_rfl (by rw [map_pow, huk])).trans (one_pow k).symm)
  rw [hx1, map_one]

private lemma toGL_autPlusToSL2Z (φ : AutPlusF2) :
    Matrix.SpecialLinearGroup.toGL (autPlusToSL2Z φ) = autAbelianHom φ.1 :=
  Units.ext (by simp [coe_autPlusToSL2Z, coe_autAbelianHom, MulEquiv.toMonoidHom_eq_coe])

/-- The restricted abelianization `autPlusToSL2Z : AutPlusF2 →* SL(2, ℤ)` preserves the
multiplicative order of every finite-order element of `AutPlusF2`. -/
theorem orderOf_autPlusToSL2Z_eq_of_isOfFinOrder {γ : AutPlusF2}
    (hfin : IsOfFinOrder (γ : MulAut (FreeGroup (Fin 2)))) :
    orderOf (autPlusToSL2Z γ) = orderOf (γ : MulAut (FreeGroup (Fin 2))) := by
  rw [Subgroup.orderOf_coe γ]
  refine Nat.dvd_antisymm
    (orderOf_dvd_of_pow_eq_one (by rw [← map_pow, pow_orderOf_eq_one, map_one]))
    (orderOf_dvd_of_pow_eq_one (Subtype.ext ?_))
  refine eq_one_of_autAbelianHom_eq_one_of_isOfFinOrder ?_ hfin.pow
  rw [← toGL_autPlusToSL2Z, map_pow, pow_orderOf_eq_one, map_one]

private lemma mulAut_conj_mem_autPlusF2 (x : FreeGroup (Fin 2)) :
    MulAut.conj x ∈ AutPlusF2 :=
  innerAut_le_autPlusF2 ⟨x, rfl⟩

private abbrev autPlusConjMul (x : FreeGroup (Fin 2)) {τ : MulAut (FreeGroup (Fin 2))}
    (hτ : τ ∈ AutPlusF2) : AutPlusF2 :=
  ⟨MulAut.conj x * τ, AutPlusF2.mul_mem (mulAut_conj_mem_autPlusF2 x) hτ⟩

private lemma exists_mulAut_conj_mul_of_autPlusToSL2Z_eq {γ γ₀ : MulAut (FreeGroup (Fin 2))}
    (hγ : γ ∈ AutPlusF2) (hγ₀ : γ₀ ∈ AutPlusF2)
    (hab : autPlusToSL2Z ⟨γ, hγ⟩ = autPlusToSL2Z ⟨γ₀, hγ₀⟩) :
    ∃ x : FreeGroup (Fin 2), γ = MulAut.conj x * γ₀ := by
  have hgl : autAbelianHom γ = autAbelianHom γ₀ := by
    simpa only [toGL_autPlusToSL2Z] using congrArg Matrix.SpecialLinearGroup.toGL hab
  have hker : γ * γ₀⁻¹ ∈ (autAbelianHom (n := 2)).ker := by
    rw [MonoidHom.mem_ker, map_mul, map_inv, hgl, mul_inv_cancel]
  rw [ker_autAbelianHom_fin2_eq_innerAut] at hker
  obtain ⟨x, hx⟩ := hker; exact ⟨x, mul_inv_eq_iff_eq_mul.mp hx.symm⟩

private lemma isConj_autPlusF2_of_sl2z_isConj {γ : MulAut (FreeGroup (Fin 2))}
    (hγ : γ ∈ AutPlusF2) {R : SL(2, ℤ)} (hMR : IsConj (autPlusToSL2Z ⟨γ, hγ⟩) R) :
    ∃ (γ' : MulAut (FreeGroup (Fin 2))) (hγ' : γ' ∈ AutPlusF2),
      IsConj (⟨γ, hγ⟩ : AutPlusF2) ⟨γ', hγ'⟩ ∧ autPlusToSL2Z ⟨γ', hγ'⟩ = R := by
  obtain ⟨c, hc⟩ := isConj_iff.mp hMR
  obtain ⟨u, rfl⟩ := autPlusToSL2Z_surjective c
  let γ' : AutPlusF2 := u * ⟨γ, hγ⟩ * u⁻¹
  refine ⟨γ'.1, γ'.2, isConj_iff.mpr ⟨u, rfl⟩, ?_⟩
  change autPlusToSL2Z (u * ⟨γ, hγ⟩ * u⁻¹) = R
  rw [map_mul, map_mul, map_inv]; exact hc

private lemma isConj_autPlusF2_inv {a b : MulAut (FreeGroup (Fin 2))}
    {ha : a ∈ AutPlusF2} {hb : b ∈ AutPlusF2}
    (hc : IsConj (⟨a⁻¹, AutPlusF2.inv_mem ha⟩ : AutPlusF2) ⟨b, hb⟩) :
    IsConj (⟨a, ha⟩ : AutPlusF2) ⟨b⁻¹, AutPlusF2.inv_mem hb⟩ := by
  obtain ⟨c, hc'⟩ := isConj_iff.mp hc; refine isConj_iff.mpr ⟨c, Subtype.ext ?_⟩
  have hval : c.1 * a⁻¹ * c.1⁻¹ = b := congrArg Subtype.val hc'
  calc c.1 * a * c.1⁻¹ = (c.1 * a⁻¹ * c.1⁻¹)⁻¹ := by group
    _ = b⁻¹ := by rw [hval]

private lemma cocycle_of_conj_pow_eq_one {γ γ' : MulAut (FreeGroup (Fin 2))}
    {hγ : γ ∈ AutPlusF2} {hγ' : γ' ∈ AutPlusF2}
    (hc : IsConj (⟨γ, hγ⟩ : AutPlusF2) ⟨γ', hγ'⟩)
    {k d : ℕ} (hk : 0 < k) (hγk : γ ^ k = 1) {c : FreeGroup (Fin 2)}
    (hd : γ' ^ d = MulAut.conj c) : c = 1 := by
  obtain ⟨u, hu⟩ := isConj_iff.mp hc
  have hval : u.1 * γ * u.1⁻¹ = γ' := congrArg Subtype.val hu
  have hpow : γ' ^ k = 1 := by rw [← hval, conj_pow, hγk]; group
  have h1 : MulAut.conj (c ^ k) = 1 := by
    rw [map_pow, ← hd, ← pow_mul, mul_comm d k, pow_mul, hpow, one_pow]
  exact pow_left_injective hk.ne'
    ((eq_one_of_mulAut_conj_eq_one_freeGroup le_rfl h1).trans (one_pow k).symm)

private lemma isConj_autPlusF2_orbit {τ : MulAut (FreeGroup (Fin 2))}
    (hτ : τ ∈ AutPlusF2) (x w : FreeGroup (Fin 2)) :
    IsConj (autPlusConjMul x hτ) (autPlusConjMul (w⁻¹ * x * τ w) hτ) :=
  isConj_iff.mpr ⟨⟨MulAut.conj w⁻¹, mulAut_conj_mem_autPlusF2 w⁻¹⟩,
    Subtype.ext (by ext t; simp [mul_assoc])⟩

private lemma freeGroup_mk_singleton (p : Fin 2 × Bool) :
    FreeGroup.mk [p] = match p.1, p.2 with
      | 0, true => genU | 0, false => genU⁻¹ | 1, true => genV | 1, false => genV⁻¹ := by
  rcases p with ⟨i, b⟩; fin_cases i <;> cases b <;> simp [genU_def, genV_def] <;> rfl

private lemma freeGroup_isReduced_append_ends {L M : List (Fin 2 × Bool)} {b c : Fin 2 × Bool}
    (hrL : FreeGroup.IsReduced L) (hrM : FreeGroup.IsReduced M)
    (hL : ∃ p, L = p ++ [b]) (hM : ∃ q, M = c :: q) (hbc : c ≠ (b.1, !b.2)) :
    FreeGroup.IsReduced (L ++ M) := by
  obtain ⟨p, rfl⟩ := hL; obtain ⟨q, rfl⟩ := hM; induction p with
  | nil =>
    rw [List.nil_append, List.singleton_append, FreeGroup.isReduced_cons_cons]
    refine ⟨fun hi ↦ ?_, hrM⟩; by_contra hne; apply hbc
    exact Prod.ext hi.symm (by cases hb2 : b.2 <;> cases hc2 : c.2 <;> simp_all)
  | cons x t ih =>
    rcases t with _ | ⟨y, t'⟩
    · change FreeGroup.IsReduced (x :: b :: c :: q); rw [FreeGroup.isReduced_cons_cons]
      rw [List.cons_append, List.nil_append, FreeGroup.isReduced_cons_cons] at hrL
      exact ⟨hrL.1, ih hrL.2⟩
    · change FreeGroup.IsReduced (x :: y :: (t' ++ [b] ++ c :: q))
      rw [FreeGroup.isReduced_cons_cons]
      rw [List.cons_append, List.cons_append, FreeGroup.isReduced_cons_cons] at hrL
      exact ⟨hrL.1, ih hrL.2⟩

private lemma isReduced_map_letterMap {f : Fin 2 × Bool → Fin 2 × Bool}
    (hf_inj : Function.Injective f) (hf_inv : ∀ p, f (p.1, !p.2) = ((f p).1, !(f p).2))
    {L : List (Fin 2 × Bool)} (h : FreeGroup.IsReduced L) : FreeGroup.IsReduced (L.map f) := by
  induction L with
  | nil => simp
  | cons a t ih =>
    rcases t with _ | ⟨b, rest⟩
    · simp
    · simp only [List.map_cons, FreeGroup.isReduced_cons_cons] at h ⊢
      refine ⟨fun hi ↦ ?_, ih h.2⟩; by_contra hne
      have hfb : f b = f (a.1, !a.2) := by
        rw [hf_inv]; exact Prod.ext hi.symm
          (by cases ha2 : (f a).2 <;> cases hb2 : (f b).2 <;> simp_all)
      rcases Prod.mk.inj (hf_inj hfb) with ⟨h1, h2⟩
      have ha2 := h.1 h1.symm; rw [ha2] at h2; cases hb2 : b.2 <;> simp [hb2] at h2

private lemma mulAut_toWord_of_letterMap (φ : MulAut (FreeGroup (Fin 2)))
    {f : Fin 2 × Bool → Fin 2 × Bool} (hf_gen : ∀ p, φ (FreeGroup.mk [p]) = FreeGroup.mk [f p])
    (hf_inj : Function.Injective f) (hf_inv : ∀ p, f (p.1, !p.2) = ((f p).1, !(f p).2))
    (x : FreeGroup (Fin 2)) : (φ x).toWord = x.toWord.map f := by
  have hr := isReduced_map_letterMap hf_inj hf_inv (FreeGroup.isReduced_toWord (x := x))
  have heq : φ x = FreeGroup.mk (x.toWord.map f) := by
    conv_lhs => rw [← FreeGroup.mk_toWord (x := x)]
    induction x.toWord with
    | nil => rw [← FreeGroup.one_eq_mk, map_one]; rfl
    | cons p t ih =>
      rw [← List.singleton_append, ← FreeGroup.mul_mk, map_mul, ih, hf_gen,
        FreeGroup.mul_mk, List.singleton_append, List.singleton_append, List.map_cons]
  rw [heq, FreeGroup.toWord_mk, FreeGroup.isReduced_iff_reduce_eq.mp hr]

private lemma letterMap_min_norm_le_one {τ : MulAut (FreeGroup (Fin 2))}
    {f : Fin 2 × Bool → Fin 2 × Bool} (hf_gen : ∀ p, τ (FreeGroup.mk [p]) = FreeGroup.mk [f p])
    {x : FreeGroup (Fin 2)} (hmin : ∀ w, x.norm ≤ (w⁻¹ * x * τ w).norm)
    (hno_nc : ∀ a mid z, x.toWord = a :: (mid ++ [z]) → f a ≠ (z.1, !z.2) → False) :
    x.norm ≤ 1 := by
  by_contra hgt; have hge2 : 2 ≤ x.toWord.length := by rw [← FreeGroup.norm]; omega
  obtain ⟨a, z, mid, hword, _⟩ := list_cons_append_last x.toWord hge2
  have hcancel : f a = (z.1, !z.2) := by_contra fun hnc ↦ hno_nc a mid z hword hnc
  have hx_eq : x = FreeGroup.mk [a] * FreeGroup.mk mid * FreeGroup.mk [z] := by
    rw [← FreeGroup.mk_toWord (x := x), hword, ← List.singleton_append, ← List.append_assoc,
      ← FreeGroup.mul_mk, ← FreeGroup.mul_mk]
  have hinv_z : FreeGroup.mk [(z.1, !z.2)] = (FreeGroup.mk [z])⁻¹ := by
    simp [FreeGroup.inv_mk, FreeGroup.invRev]
  have hu_eq : (FreeGroup.mk [a])⁻¹ * x * τ (FreeGroup.mk [a]) = FreeGroup.mk mid := by
    rw [hx_eq, hf_gen, hcancel, hinv_z]; group
  have hle : x.norm ≤ mid.length := (hmin (FreeGroup.mk [a])).trans (hu_eq ▸ FreeGroup.norm_mk_le)
  rw [FreeGroup.norm, hword] at hle; simp at hle

private lemma mulAut_conj_orbit_pow (τ : MulAut (FreeGroup (Fin 2))) (x w : FreeGroup (Fin 2))
    (d : ℕ) : (MulAut.conj (w⁻¹ * x * τ w) * τ) ^ d =
      (MulAut.conj w)⁻¹ * (MulAut.conj x * τ) ^ d * MulAut.conj w := by
  have h1 : MulAut.conj (w⁻¹ * x * τ w) * τ =
      (MulAut.conj w)⁻¹ * (MulAut.conj x * τ) * MulAut.conj w := by ext t; simp [mul_assoc]
  rw [h1]; simpa using conj_pow (a := (MulAut.conj w)⁻¹) (b := MulAut.conj x * τ) (i := d)

private lemma sigmaAut_conj_sq (x : FreeGroup (Fin 2)) :
    (MulAut.conj x * sigmaAut) ^ 2 = MulAut.conj (x * sigmaAut x) := by
  rw [sq, mulAut_conj_mul_semidirect, ← sq, sigmaAut_sq, mul_one]

private lemma zetaAut_conj_pow_three (x : FreeGroup (Fin 2)) :
    (MulAut.conj x * zetaAut) ^ 3 = MulAut.conj (x * zetaAut x * (zetaAut ^ 2) x) := by
  rw [pow_three, ← mul_assoc, mulAut_conj_mul_semidirect, ← sq, mulAut_conj_mul_semidirect,
    ← pow_succ, zetaAut_pow_three, mul_one]

private lemma iotaAut_conj_pow_four (x : FreeGroup (Fin 2)) :
    (MulAut.conj x * iotaAut) ^ 4 =
      MulAut.conj (x * iotaAut x * (iotaAut ^ 2) x * (iotaAut ^ 3) x) := by
  rw [show (4 : ℕ) = 2 + 2 from rfl, pow_add, sq, mulAut_conj_mul_semidirect,
    mulAut_conj_mul_semidirect, ← sq, map_mul (iotaAut ^ 2), ← MulAut.mul_apply, ← pow_succ,
    ← pow_add, iotaAut_pow_four, mul_one, ← mul_assoc]

private lemma exists_min_orbit_len (len : FreeGroup (Fin 2) → ℕ)
    (τ : MulAut (FreeGroup (Fin 2))) (x : FreeGroup (Fin 2)) :
    ∃ w : FreeGroup (Fin 2), ∀ v : FreeGroup (Fin 2),
      len (w⁻¹ * x * τ w) ≤ len (v⁻¹ * (w⁻¹ * x * τ w) * τ v) := by
  let S : Set ℕ := {k | ∃ w : FreeGroup (Fin 2), len (w⁻¹ * x * τ w) = k}
  obtain ⟨w, hw⟩ := WellFounded.min_mem Nat.lt_wfRel.wf S ⟨len x, 1, by simp⟩
  refine ⟨w, fun v ↦ ?_⟩
  have hv : v⁻¹ * (w⁻¹ * x * τ w) * τ v = (w * v)⁻¹ * x * τ (w * v) := by
    simp only [mul_inv_rev, map_mul]; group
  rw [hv]; exact hw ▸ Nat.le_of_not_lt (WellFounded.not_lt_min Nat.lt_wfRel.wf S ⟨w * v, rfl⟩)

private lemma orbit_cocycle_eq_one {τ : MulAut (FreeGroup (Fin 2))}
    {coc : FreeGroup (Fin 2) → FreeGroup (Fin 2)} {d : ℕ}
    (hd : ∀ u, (MulAut.conj u * τ) ^ d = MulAut.conj (coc u))
    {x : FreeGroup (Fin 2)} (hx : coc x = 1) (w : FreeGroup (Fin 2)) :
    coc (w⁻¹ * x * τ w) = 1 :=
  eq_one_of_mulAut_conj_eq_one_freeGroup le_rfl (by
    rw [← hd, mulAut_conj_orbit_pow, hd, hx, map_one MulAut.conj]; simp)

private lemma orbit_cocycle_reduce_cases {τ : MulAut (FreeGroup (Fin 2))}
    (hτ : τ ∈ AutPlusF2) {len : FreeGroup (Fin 2) → ℕ} (h0 : ∀ u, len u = 0 → u = 1)
    {coc : FreeGroup (Fin 2) → FreeGroup (Fin 2)} {d : ℕ}
    (hd : ∀ u, (MulAut.conj u * τ) ^ d = MulAut.conj (coc u))
    (hlen_bound : ∀ u, coc u = 1 → (∀ v, len u ≤ len (v⁻¹ * u * τ v)) → len u ≤ 1)
    {x : FreeGroup (Fin 2)} (hx : coc x = 1)
    (h1 : ∀ u, coc u = 1 → len u = 1 → IsConj (autPlusConjMul u hτ) ⟨τ, hτ⟩) :
    IsConj (autPlusConjMul x hτ) ⟨τ, hτ⟩ := by
  obtain ⟨w, hw⟩ := exists_min_orbit_len len τ x
  let x₁ := w⁻¹ * x * τ w
  have hcoc₁ := orbit_cocycle_eq_one hd hx w
  have hle1 := hlen_bound x₁ hcoc₁ hw
  refine (isConj_autPlusF2_orbit hτ x w).trans ?_
  rcases Nat.eq_zero_or_pos (len x₁) with hlen0 | hlen_pos
  · rw [show autPlusConjMul x₁ hτ = ⟨τ, hτ⟩ by ext; simp [h0 x₁ hlen0, map_one MulAut.conj]]
  · exact h1 x₁ hcoc₁ (by omega)

private lemma freeGroup_eq_one_of_norm_eq_zero (u : FreeGroup (Fin 2)) (h : u.norm = 0) :
    u = 1 :=
  FreeGroup.toWord_eq_nil_iff.mp (List.eq_nil_of_length_eq_zero h)

private lemma sigmaAut_cocycle_conj_sigmaAut {x : FreeGroup (Fin 2)}
    (hcocycle : x * sigmaAut x = 1) :
    IsConj (autPlusConjMul x sigmaAut_mem_autPlusF2) ⟨sigmaAut, sigmaAut_mem_autPlusF2⟩ := by
  let f : Fin 2 × Bool → Fin 2 × Bool := fun p ↦ (p.1, !p.2)
  have hf_gen : ∀ p, sigmaAut (FreeGroup.mk [p]) = FreeGroup.mk [f p] := fun ⟨i, b⟩ ↦ by
    fin_cases i <;> cases b <;>
      simp only [freeGroup_mk_singleton, Fin.zero_eta, Fin.mk_one, f] <;> simp
  have hf_inj : Function.Injective f := fun ⟨i₁, b₁⟩ ⟨i₂, b₂⟩ h ↦ by
    fin_cases i₁ <;> fin_cases i₂ <;> cases b₁ <;> cases b₂ <;> revert h <;> decide
  refine orbit_cocycle_reduce_cases sigmaAut_mem_autPlusF2 freeGroup_eq_one_of_norm_eq_zero
    sigmaAut_conj_sq
    (fun u hcoc hw ↦ letterMap_min_norm_le_one hf_gen hw fun a mid z hword hnc ↦ by
      have hr01 := freeGroup_isReduced_append_ends FreeGroup.isReduced_toWord
        (isReduced_map_letterMap hf_inj (fun _ ↦ rfl) FreeGroup.isReduced_toWord)
        ⟨a :: mid, by rw [hword]; rfl⟩ ⟨(mid ++ [z]).map f, by rw [hword]; rfl⟩ hnc
      have htw := congrArg FreeGroup.toWord (show FreeGroup.mk (u.toWord ++ u.toWord.map f) = 1 by
        rw [← FreeGroup.mul_mk, ← mulAut_toWord_of_letterMap sigmaAut hf_gen hf_inj (fun _ ↦ rfl),
          FreeGroup.mk_toWord, FreeGroup.mk_toWord]; exact hcoc)
      rw [FreeGroup.toWord_mk, FreeGroup.isReduced_iff_reduce_eq.mp hr01,
        FreeGroup.toWord_one] at htw; simp [hword] at htw) hcocycle fun u _ hlen1 ↦ ?_
  obtain ⟨⟨i, b⟩, hword⟩ := List.length_eq_one_iff.mp hlen1
  have hu_gen : u = FreeGroup.mk [(i, b)] := by rw [← FreeGroup.mk_toWord (x := u), hword]
  have hconj_v_inv : IsConj (autPlusConjMul genV⁻¹ sigmaAut_mem_autPlusF2)
      ⟨sigmaAut, sigmaAut_mem_autPlusF2⟩ :=
    IsConj.symm (isConj_iff.mpr
      ⟨⟨zetaAut, zetaAut_mem_autPlusF2⟩, Subtype.ext zetaAut_mul_sigmaAut_mul_zetaAut_inv⟩)
  have hstep (t : FreeGroup (Fin 2)) :
      IsConj (autPlusConjMul t sigmaAut_mem_autPlusF2)
        (autPlusConjMul (iotaAut.symm t) sigmaAut_mem_autPlusF2) := by
    refine isConj_iff.mpr
      ⟨⟨iotaAut⁻¹, AutPlusF2.inv_mem iotaAut_mem_autPlusF2⟩, Subtype.ext ?_⟩
    have hiota_sig : iotaAut⁻¹ * sigmaAut * iotaAut = sigmaAut := by rw [← iotaAut_sq]; group
    have h1 := mulAut_conj_semidirect_conj t 1 sigmaAut iotaAut
    rw [hiota_sig] at h1; simpa using h1
  have h1 := hstep genV; simp only [iotaAut_symm_genV] at h1
  have h2 := hstep genU; simp only [iotaAut_symm_genU] at h2
  have h3 := hstep genV⁻¹; simp only [map_inv, iotaAut_symm_genV] at h3
  rw [hu_gen]; fin_cases i <;> cases b
  exacts [(IsConj.symm h3).trans hconj_v_inv, h2.trans hconj_v_inv,
    hconj_v_inv, h1.trans (h2.trans hconj_v_inv)]

private def iotaLetter (p : Fin 2 × Bool) : Fin 2 × Bool :=
  (p.1 + 1, if p.1 = 0 then p.2 else !p.2)

private lemma iotaLetter_inv (p : Fin 2 × Bool) :
    iotaLetter (p.1, !p.2) = ((iotaLetter p).1, !(iotaLetter p).2) := by
  rcases p with ⟨i, b⟩; fin_cases i <;> cases b <;> decide

private lemma iotaLetter_injective : Function.Injective iotaLetter := by
  rintro ⟨i₁, b₁⟩ ⟨i₂, b₂⟩ h
  fin_cases i₁ <;> fin_cases i₂ <;> cases b₁ <;> cases b₂ <;> revert h <;> decide

private lemma iotaAut_cocycle_conj_iotaAut {x : FreeGroup (Fin 2)}
    (hcocycle : x * iotaAut x * (iotaAut ^ 2) x * (iotaAut ^ 3) x = 1) :
    IsConj (autPlusConjMul x iotaAut_mem_autPlusF2) ⟨iotaAut, iotaAut_mem_autPlusF2⟩ := by
  have hf_gen : ∀ p, iotaAut (FreeGroup.mk [p]) = FreeGroup.mk [iotaLetter p] := fun ⟨i, b⟩ ↦ by
    fin_cases i <;> cases b <;>
      simp only [freeGroup_mk_singleton, Fin.zero_eta, Fin.mk_one, iotaLetter] <;> simp
  have htw_iota := mulAut_toWord_of_letterMap iotaAut hf_gen iotaLetter_injective iotaLetter_inv
  refine orbit_cocycle_reduce_cases iotaAut_mem_autPlusF2 freeGroup_eq_one_of_norm_eq_zero
    iotaAut_conj_pow_four
    (fun u hcoc hw ↦ letterMap_min_norm_le_one hf_gen hw fun a mid z hword hnc ↦ by
      let f2 := iotaLetter ∘ iotaLetter
      have hf2_inj : Function.Injective f2 := iotaLetter_injective.comp iotaLetter_injective
      have hf2_inv (p : Fin 2 × Bool) : f2 (p.1, !p.2) = ((f2 p).1, !(f2 p).2) := by
        simp [f2, iotaLetter_inv]
      have hnc1 : f2 a ≠ ((iotaLetter z).1, !(iotaLetter z).2) := fun h1 ↦
        hnc (iotaLetter_injective (by rwa [← iotaLetter_inv] at h1))
      have hr01 := freeGroup_isReduced_append_ends FreeGroup.isReduced_toWord
        (isReduced_map_letterMap iotaLetter_injective iotaLetter_inv FreeGroup.isReduced_toWord)
        ⟨a :: mid, by rw [hword]; rfl⟩ ⟨(mid ++ [z]).map iotaLetter, by rw [hword]; rfl⟩ hnc
      have hr0123 := freeGroup_isReduced_append_ends hr01
        (isReduced_map_letterMap hf2_inj hf2_inv hr01)
        ⟨a :: (mid ++ [z] ++ (a :: mid).map iotaLetter), by rw [hword]; simp [List.append_assoc]⟩
        ⟨((mid ++ [z]) ++ (iotaLetter a :: (mid ++ [z]).map iotaLetter)).map f2,
          by rw [hword]; simp [List.append_assoc]⟩ hnc1
      let W := u.toWord ++ u.toWord.map iotaLetter
      have hW : FreeGroup.mk W = u * iotaAut u := by
        rw [← FreeGroup.mul_mk, ← htw_iota u, FreeGroup.mk_toWord, FreeGroup.mk_toWord]
      have hW_tw : W = (u * iotaAut u).toWord := by
        rw [← hW, FreeGroup.toWord_mk, FreeGroup.isReduced_iff_reduce_eq.mp hr01]
      have hW2 : W.map f2 = (iotaAut (iotaAut (u * iotaAut u))).toWord := by
        rw [show f2 = iotaLetter ∘ iotaLetter from rfl, ← List.map_map, hW_tw, ← htw_iota,
          ← htw_iota]
      have hprod : FreeGroup.mk (W ++ W.map f2) = 1 := by
        rw [← FreeGroup.mul_mk, hW, hW2, FreeGroup.mk_toWord]
        simpa only [map_mul, sq, pow_three, mul_assoc, MulAut.mul_apply] using hcoc
      have htw := congrArg FreeGroup.toWord hprod
      rw [FreeGroup.toWord_mk, FreeGroup.isReduced_iff_reduce_eq.mp hr0123,
        FreeGroup.toWord_one] at htw; simp [hword] at htw) hcocycle fun u hcoc hlen1 ↦ by
    obtain ⟨⟨i, b⟩, hword⟩ := List.length_eq_one_iff.mp hlen1
    have hu_gen : u = FreeGroup.mk [(i, b)] := by rw [← FreeGroup.mk_toWord (x := u), hword]
    rw [iotaAut_sq, show (3 : ℕ) = 2 + 1 from rfl, pow_add, pow_one, iotaAut_sq,
      MulAut.mul_apply, hu_gen] at hcoc
    fin_cases i <;> cases b <;> {
      simp only [freeGroup_mk_singleton, Fin.zero_eta, Fin.mk_one, map_inv,
        iotaAut_genU, iotaAut_genV, sigmaAut_genU, sigmaAut_genV, inv_inv] at hcoc
      simp only [genU_def, genV_def, FreeGroup.of, FreeGroup.inv_mk, FreeGroup.invRev,
        FreeGroup.mul_mk, List.map_singleton, List.reverse_singleton, List.cons_append] at hcoc
      have htw := congrArg FreeGroup.toWord hcoc; simp at htw }

private lemma zetaAut_cocycle_conj_zetaAut {x : FreeGroup (Fin 2)}
    (hcocycle : x * zetaAut x * (zetaAut ^ 2) x = 1) :
    IsConj (autPlusConjMul x zetaAut_mem_autPlusF2) ⟨zetaAut, zetaAut_mem_autPlusF2⟩ := by
  refine orbit_cocycle_reduce_cases zetaAut_mem_autPlusF2
    (fun u h0 ↦ by
      have hu : u = symmFreeGroupEquiv (symmWordEval (symmReducedWord u)) := by
        rw [symmReducedWord_def, symmWordEval_symmAction, MulEquiv.apply_symm_apply]
      rw [hu, List.eq_nil_of_length_eq_zero h0]; simp)
    zetaAut_conj_pow_three (fun u ↦ @appendixC_affirmation u) hcocycle fun u _ hlen1 ↦ ?_
  obtain ⟨i, hred⟩ := List.length_eq_one_iff.mp hlen1
  have hu_of : u = symmFreeGroupEquiv (PresentedGroup.of i) := by
    have hu : u = symmFreeGroupEquiv (symmWordEval (symmReducedWord u)) := by
      rw [symmReducedWord_def, symmWordEval_symmAction, MulEquiv.apply_symm_apply]
    rw [hu, hred]; simp [symmWordEval]
  have hconj1 : IsConj (autPlusConjMul (symmFreeGroupEquiv (PresentedGroup.of (1 : ZMod 3)))
      zetaAut_mem_autPlusF2) ⟨zetaAut, zetaAut_mem_autPlusF2⟩ := by
    have hsig : sigmaAut⁻¹ = sigmaAut := inv_eq_of_mul_eq_one_left (by rw [← sq, sigmaAut_sq])
    have h := sigmaAut_inv_mul_zetaAut_mul_sigmaAut; rw [hsig] at h
    refine IsConj.symm
      (isConj_iff.mpr ⟨⟨sigmaAut, sigmaAut_mem_autPlusF2⟩, Subtype.ext ?_⟩)
    change sigmaAut * zetaAut * sigmaAut⁻¹ = MulAut.conj genV * zetaAut; rw [hsig]; exact h
  have hstep (k : ZMod 3) :
      IsConj (autPlusConjMul (symmFreeGroupEquiv (PresentedGroup.of (k + 1)))
        zetaAut_mem_autPlusF2)
        (autPlusConjMul (symmFreeGroupEquiv (PresentedGroup.of k)) zetaAut_mem_autPlusF2) := by
    refine isConj_iff.mpr
      ⟨⟨zetaAut⁻¹, AutPlusF2.inv_mem zetaAut_mem_autPlusF2⟩, Subtype.ext ?_⟩
    have h1 := mulAut_conj_semidirect_conj (symmFreeGroupEquiv (PresentedGroup.of (k + 1))) 1
      zetaAut zetaAut
    have hsymm : zetaAut.symm (symmFreeGroupEquiv (PresentedGroup.of (k + 1))) =
        symmFreeGroupEquiv (PresentedGroup.of k) := by
      rw [← zetaAut_symmFreeGroupEquiv_of k, MulEquiv.symm_apply_apply]
    simp only [inv_one, one_mul, map_one, mul_one, hsymm] at h1; simpa [mul_assoc] using h1
  rw [hu_of]; rcases zmod3_cases i with rfl | rfl | rfl
  exacts [IsConj.trans (hstep 2) (IsConj.trans (hstep 1) hconj1),
    hconj1, IsConj.trans (hstep 1) hconj1]

private lemma autPlusF2_conj_of_cocycle {γ τ : MulAut (FreeGroup (Fin 2))}
    (hγ : γ ∈ AutPlusF2) (hτ : τ ∈ AutPlusF2)
    {R : SL(2, ℤ)} (hτ_ab : autPlusToSL2Z ⟨τ, hτ⟩ = R)
    (hR : IsConj (autPlusToSL2Z ⟨γ, hγ⟩) R)
    {k d : ℕ} (hk : 0 < k) (hγk : γ ^ k = 1) {coc : FreeGroup (Fin 2) → FreeGroup (Fin 2)}
    (hd : ∀ x, (MulAut.conj x * τ) ^ d = MulAut.conj (coc x))
    (hstep : ∀ x, coc x = 1 → IsConj (autPlusConjMul x hτ) ⟨τ, hτ⟩) :
    IsConj (⟨γ, hγ⟩ : AutPlusF2) ⟨τ, hτ⟩ := by
  obtain ⟨γ', hγ', hconj, hM'⟩ := isConj_autPlusF2_of_sl2z_isConj hγ hR
  obtain ⟨x, rfl⟩ := exists_mulAut_conj_mul_of_autPlusToSL2Z_eq hγ' hτ (hM'.trans hτ_ab.symm)
  exact hconj.trans (hstep x (cocycle_of_conj_pow_eq_one hconj hk hγk (hd x)))

/-- There is no element of multiplicative order `6` in `AutPlusF2`. -/
theorem appendixC_cocorollary_autPlusF2_no_order_six (ω : MulAut (FreeGroup (Fin 2)))
    (hω : ω ∈ AutPlusF2) : orderOf ω ≠ 6 := by
  intro hord6
  have hfin : IsOfFinOrder ω := orderOf_pos_iff.mp (by omega)
  have hM_ord6 : orderOf (autPlusToSL2Z ⟨ω, hω⟩) = 6 :=
    (orderOf_autPlusToSL2Z_eq_of_isOfFinOrder hfin).trans hord6
  have hconjM : IsConj (autPlusToSL2Z ⟨ω, hω⟩) (matB * matA) ∨
      IsConj (autPlusToSL2Z ⟨ω, hω⟩) (matB * matA)⁻¹ :=
    (appendixC_cocorollary_sl2z_isConj_by_orderOf (autPlusToSL2Z ⟨ω, hω⟩)).2.2.2.mp hM_ord6
  obtain ⟨ω₁, hω₁, hordω₁, hMω₁⟩ : ∃ (ω₁ : MulAut (FreeGroup (Fin 2)))
      (hω₁ : ω₁ ∈ AutPlusF2), orderOf ω₁ = 6 ∧ autPlusToSL2Z ⟨ω₁, hω₁⟩ = matB * matA := by
    have hlift {γ' : MulAut (FreeGroup (Fin 2))} {hγ' : γ' ∈ AutPlusF2} {b : AutPlusF2}
        (hc : IsConj (⟨γ', hγ'⟩ : AutPlusF2) b)
        (hb : orderOf (b : MulAut (FreeGroup (Fin 2))) = 6) : orderOf γ' = 6 :=
      (isConj_orderOf_eq (isConj_map (Subgroup.subtype AutPlusF2) hc)).trans hb
    rcases hconjM with h | h
    · obtain ⟨ω₁, hω₁, hc, hM₁⟩ := isConj_autPlusF2_of_sl2z_isConj hω h
      exact ⟨ω₁, hω₁, hlift hc.symm hord6, hM₁⟩
    · have hinv : IsConj (autPlusToSL2Z ⟨ω⁻¹, AutPlusF2.inv_mem hω⟩) (matB * matA) := by
        change IsConj (autPlusToSL2Z (⟨ω, hω⟩ : AutPlusF2)⁻¹) (matB * matA)
        rw [map_inv]; exact inv_inv (matB * matA) ▸ isConj_inv h
      obtain ⟨ω₁, hω₁, hc, hM₁⟩ := isConj_autPlusF2_of_sl2z_isConj (AutPlusF2.inv_mem hω) hinv
      exact ⟨ω₁, hω₁, hlift hc.symm (by rw [orderOf_inv, hord6]), hM₁⟩
  have hsq_ord : orderOf (ω₁ ^ 2) = 3 := by
    rw [orderOf_pow_of_dvd (n := 2) (by decide) (by rw [hordω₁]; decide), hordω₁]
  have hsq_ab : IsConj (autPlusToSL2Z ⟨ω₁ ^ 2, AutPlusF2.pow_mem hω₁ 2⟩) ((matB * matA) ^ 2) := by
    change IsConj (autPlusToSL2Z ((⟨ω₁, hω₁⟩ : AutPlusF2) ^ 2)) ((matB * matA) ^ 2)
    rw [map_pow, hMω₁]
  obtain ⟨c, hc⟩ := isConj_iff.mp (autPlusF2_conj_of_cocycle (AutPlusF2.pow_mem hω₁ 2)
    zetaAut_mem_autPlusF2 autPlusToSL2Z_zetaAut hsq_ab (by decide : 0 < 3)
    (by rw [← hsq_ord, pow_orderOf_eq_one]) zetaAut_conj_pow_three
    fun _ h ↦ zetaAut_cocycle_conj_zetaAut h)
  let ω₂ := c.1 * ω₁ * c.1⁻¹
  have hω₂_mem : ω₂ ∈ AutPlusF2 :=
    AutPlusF2.mul_mem (AutPlusF2.mul_mem c.2 hω₁) (AutPlusF2.inv_mem c.2)
  have hω₂_sq : ω₂ ^ 2 = zetaAut := conj_pow.trans (congrArg Subtype.val hc)
  let N := autPlusToSL2Z ⟨ω₂, hω₂_mem⟩
  have hN_sq : N ^ 2 = (matB * matA) ^ 2 := by
    change (autPlusToSL2Z ⟨ω₂, hω₂_mem⟩) ^ 2 = (matB * matA) ^ 2
    rw [← map_pow]; change autPlusToSL2Z ⟨ω₂ ^ 2, _⟩ = (matB * matA) ^ 2
    simp [hω₂_sq]
  have hN_eq : N = matB * matA := by
    have hconjN : IsConj N (matB * matA) := isConj_iff.mpr ⟨(autPlusToSL2Z c)⁻¹, by
      have h1 : (⟨ω₂, hω₂_mem⟩ : AutPlusF2) = c * ⟨ω₁, hω₁⟩ * c⁻¹ := rfl
      dsimp only [N]; rw [h1, map_mul, map_mul, map_inv, hMω₁]; group⟩
    obtain ⟨u, hu⟩ := isConj_iff.mp hconjN
    have hu3 : u * N ^ 3 * u⁻¹ = (matB * matA) ^ 3 := by rw [← hu, conj_pow]
    rw [matB_mul_matA_pow_three] at hu3
    have hN3 : N ^ 3 = -1 := by
      calc N ^ 3 = u⁻¹ * (u * N ^ 3 * u⁻¹) * u := by group
        _ = -1 := by rw [hu3]; simp [mul_neg]
    calc N = N ^ 3 * (N ^ 2)⁻¹ := by group
      _ = (matB * matA) ^ 3 * ((matB * matA) ^ 2)⁻¹ := by rw [hN3, matB_mul_matA_pow_three, hN_sq]
      _ = matB * matA := by group
  have hba_eq : braid3ToAutF2 (sigma (1 : Fin (3 - 1)) * sigma (0 : Fin (3 - 1))) =
      betaAut * alphaAut := by simp
  have hba_mem : betaAut * alphaAut ∈ AutPlusF2 :=
    hba_eq ▸ braid3ToAutF2_range_le_autPlusF2 ⟨_, rfl⟩
  have hab_ba : autPlusToSL2Z ⟨ω₂, hω₂_mem⟩ = autPlusToSL2Z ⟨betaAut * alphaAut, hba_mem⟩ := by
    rw [show autPlusToSL2Z ⟨ω₂, hω₂_mem⟩ = matB * matA from hN_eq]
    apply Subtype.ext
    have hgl := autAbelianHom_braid3ToAutF2 (sigma (1 : Fin (3 - 1)) * sigma (0 : Fin (3 - 1)))
    rw [hba_eq, map_mul braid3ToSL2Z, braid3ToSL2Z_sigma_one, braid3ToSL2Z_sigma_zero] at hgl
    rw [coe_autPlusToSL2Z, ← coe_autAbelianHom]
    exact (congrArg Units.val hgl).symm
  obtain ⟨x, hx⟩ := exists_mulAut_conj_mul_of_autPlusToSL2Z_eq hω₂_mem hba_mem hab_ba
  have hba_sq : (betaAut * alphaAut) ^ 2 = MulAut.conj genU⁻¹ * zetaAut := by
    rw [sq, zetaAut_def, sAut_def]; ext t; simp [mul_assoc]
  have hconj_eq : MulAut.conj (x * (betaAut * alphaAut) x * genU⁻¹) * zetaAut = zetaAut := by
    calc MulAut.conj (x * (betaAut * alphaAut) x * genU⁻¹) * zetaAut
        = MulAut.conj (x * (betaAut * alphaAut) x) *
            (MulAut.conj genU⁻¹ * zetaAut) := by rw [map_mul, mul_assoc]
      _ = (MulAut.conj x * (betaAut * alphaAut)) * (MulAut.conj x * (betaAut * alphaAut)) := by
          rw [← hba_sq, sq, mulAut_conj_mul_semidirect]
      _ = zetaAut := by rw [← sq, ← hx, hω₂_sq]
  have hab_ba_vec : abVec ((betaAut * alphaAut) x) =
      ((matB * matA : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ).mulVec (abVec x) := by
    rw [abVec_map]; congr 1
    change endAbelianMat (betaAut.toMonoidHom.comp alphaAut.toMonoidHom) = _
    rw [endAbelianMat_comp]; simp [MulEquiv.toMonoidHom_eq_coe]
  have hab_x := congrArg abVec (eq_one_of_mulAut_conj_eq_one_freeGroup le_rfl
    (mul_right_cancel (hconj_eq.trans (one_mul _).symm)))
  rw [abVec_mul, abVec_mul, abVec_inv, hab_ba_vec, abFree_genU, abVec_one] at hab_x
  have h0 := congrFun hab_x 0; have h1 := congrFun hab_x 1
  simp only [Pi.add_apply, Pi.neg_apply, Pi.zero_apply, Matrix.SpecialLinearGroup.coe_mul,
    Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.mul_apply, matB_zero_zero, matB_zero_one, matB_one_zero, matB_one_one,
    matA_zero_zero, matA_zero_one, matA_one_zero, matA_one_one] at h0 h1
  generalize abVec x 0 = v0, abVec x 1 = v1 at h0 h1; omega

/-- Every nontrivial finite-order element `γ ∈ AutPlusF2` is conjugate in `AutPlusF2` to one of
`sigmaAut`, `iotaAut`, `iotaAut⁻¹`, `zetaAut`, or `zetaAut⁻¹`. -/
theorem appendixC_cocorollary_autPlusF2_isConj {γ : MulAut (FreeGroup (Fin 2))}
    (hγ : γ ∈ AutPlusF2) (hfin : IsOfFinOrder γ) (hγ1 : γ ≠ 1) :
    IsConj (⟨γ, hγ⟩ : AutPlusF2) ⟨sigmaAut, sigmaAut_mem_autPlusF2⟩ ∨
      IsConj (⟨γ, hγ⟩ : AutPlusF2) ⟨iotaAut, iotaAut_mem_autPlusF2⟩ ∨
      IsConj (⟨γ, hγ⟩ : AutPlusF2) ⟨iotaAut⁻¹, AutPlusF2.inv_mem iotaAut_mem_autPlusF2⟩ ∨
      IsConj (⟨γ, hγ⟩ : AutPlusF2) ⟨zetaAut, zetaAut_mem_autPlusF2⟩ ∨
      IsConj (⟨γ, hγ⟩ : AutPlusF2) ⟨zetaAut⁻¹, AutPlusF2.inv_mem zetaAut_mem_autPlusF2⟩ := by
  let M := autPlusToSL2Z ⟨γ, hγ⟩
  obtain ⟨k, hk_pos, hγk⟩ := isOfFinOrder_iff_pow_eq_one.mp hfin
  have hM_ord : orderOf M = orderOf γ := orderOf_autPlusToSL2Z_eq_of_isOfFinOrder hfin
  have hM_fin : IsOfFinOrder M := orderOf_pos_iff.mp (hM_ord.symm ▸ hfin.orderOf_pos)
  have hM1 : M ≠ 1 := fun h1 ↦ by
    have ho : orderOf γ = 1 := hM_ord.symm.trans (by simp [h1])
    exact hγ1 (orderOf_eq_one_iff.mp ho)
  have hnot6 (hord6 : orderOf M = 6) : False :=
    appendixC_cocorollary_autPlusF2_no_order_six γ hγ (hM_ord.symm.trans hord6)
  have hiota {γ' : MulAut (FreeGroup (Fin 2))} (hγ' : γ' ∈ AutPlusF2) (hk' : γ' ^ k = 1)
      (hR' : IsConj (autPlusToSL2Z ⟨γ', hγ'⟩) matS) :=
    autPlusF2_conj_of_cocycle hγ' iotaAut_mem_autPlusF2 autPlusToSL2Z_iotaAut hR' hk_pos hk'
      iotaAut_conj_pow_four fun _ h ↦ iotaAut_cocycle_conj_iotaAut h
  have hzeta {γ' : MulAut (FreeGroup (Fin 2))} (hγ' : γ' ∈ AutPlusF2) (hk' : γ' ^ k = 1)
      (hR' : IsConj (autPlusToSL2Z ⟨γ', hγ'⟩) ((matB * matA) ^ 2)) :=
    autPlusF2_conj_of_cocycle hγ' zetaAut_mem_autPlusF2 autPlusToSL2Z_zetaAut hR' hk_pos hk'
      zetaAut_conj_pow_three fun _ h ↦ zetaAut_cocycle_conj_zetaAut h
  rcases appendixC_cocorollary_sl2z_isConj hM_fin hM1 with hR | hR | hR | hR | hR | hR | hR
  · exact Or.inl (autPlusF2_conj_of_cocycle hγ sigmaAut_mem_autPlusF2 autPlusToSL2Z_sigmaAut hR
      hk_pos hγk sigmaAut_conj_sq fun _ ↦ sigmaAut_cocycle_conj_sigmaAut)
  · exact Or.inr (Or.inl (hiota hγ hγk hR))
  · have hinv : IsConj (autPlusToSL2Z ⟨γ⁻¹, AutPlusF2.inv_mem hγ⟩) matS := by
      change IsConj (autPlusToSL2Z (⟨γ, hγ⟩ : AutPlusF2)⁻¹) matS
      rw [map_inv]; exact inv_inv matS ▸ isConj_inv hR
    exact Or.inr (Or.inr (Or.inl (isConj_autPlusF2_inv
      (hiota (AutPlusF2.inv_mem hγ) (by rw [inv_pow, hγk, inv_one]) hinv))))
  · exact absurd ((isConj_orderOf_eq hR).trans orderOf_matB_mul_matA) hnot6
  · exact absurd ((isConj_orderOf_eq hR).trans (by rw [orderOf_inv, orderOf_matB_mul_matA])) hnot6
  · exact Or.inr (Or.inr (Or.inr (Or.inl (hzeta hγ hγk hR))))
  · have hinv : IsConj (autPlusToSL2Z ⟨γ⁻¹, AutPlusF2.inv_mem hγ⟩) ((matB * matA) ^ 2) := by
      change IsConj (autPlusToSL2Z (⟨γ, hγ⟩ : AutPlusF2)⁻¹) ((matB * matA) ^ 2)
      rw [map_inv]; have h := isConj_inv hR; rwa [zpow_neg, inv_inv] at h
    exact Or.inr (Or.inr (Or.inr (Or.inr (isConj_autPlusF2_inv
      (hzeta (AutPlusF2.inv_mem hγ) (by rw [inv_pow, hγk, inv_one]) hinv)))))

/-- Every finite-order element `γ ∈ AutPlusF2` has multiplicative order belonging to
`{1, 2, 3, 4}`. -/
theorem appendixC_cocorollary_autPlusF2_orderOf_mem {γ : MulAut (FreeGroup (Fin 2))}
    (hγ : γ ∈ AutPlusF2) (hfin : IsOfFinOrder γ) :
    orderOf γ ∈ ({1, 2, 3, 4} : Finset ℕ) := by
  by_cases hγ1 : γ = 1
  · simp [hγ1]
  · have hcoe {a : MulAut (FreeGroup (Fin 2))} (ha : a ∈ AutPlusF2) :
        orderOf (⟨a, ha⟩ : AutPlusF2) = orderOf a := (Subgroup.orderOf_coe ⟨a, ha⟩).symm
    rcases appendixC_cocorollary_autPlusF2_isConj hγ hfin hγ1 with hc | hc | hc | hc | hc <;> {
      have h1 := isConj_orderOf_eq hc
      simp only [hcoe, orderOf_inv, orderOf_sigmaAut, orderOf_iotaAut, orderOf_zetaAut] at h1
      rw [h1]; decide }

/-- The five nontrivial torsion representatives `sigmaAut`, `iotaAut`, `iotaAut⁻¹`, `zetaAut`,
and `zetaAut⁻¹` in `AutPlusF2` are pairwise non-conjugate in `AutPlusF2`. -/
theorem autPlusF2_five_torsion_reps_pairwise_not_isConj :
    let reps : List AutPlusF2 :=
      [⟨sigmaAut, sigmaAut_mem_autPlusF2⟩, ⟨iotaAut, iotaAut_mem_autPlusF2⟩,
       ⟨iotaAut⁻¹, AutPlusF2.inv_mem iotaAut_mem_autPlusF2⟩, ⟨zetaAut, zetaAut_mem_autPlusF2⟩,
       ⟨zetaAut⁻¹, AutPlusF2.inv_mem zetaAut_mem_autPlusF2⟩]
    reps.Pairwise fun g h ↦ ¬IsConj g h := by
  have himg :
      [⟨sigmaAut, sigmaAut_mem_autPlusF2⟩, ⟨iotaAut, iotaAut_mem_autPlusF2⟩,
       ⟨iotaAut⁻¹, AutPlusF2.inv_mem iotaAut_mem_autPlusF2⟩, ⟨zetaAut, zetaAut_mem_autPlusF2⟩,
       ⟨zetaAut⁻¹, AutPlusF2.inv_mem zetaAut_mem_autPlusF2⟩].map autPlusToSL2Z =
      [-1, matS, matS⁻¹, (matB * matA) ^ 2, (matB * matA) ^ (-2 : ℤ)] := by
    have hiota_inv :
        autPlusToSL2Z ⟨iotaAut⁻¹, AutPlusF2.inv_mem iotaAut_mem_autPlusF2⟩ = matS⁻¹ := by
      change autPlusToSL2Z (⟨iotaAut, iotaAut_mem_autPlusF2⟩ : AutPlusF2)⁻¹ = matS⁻¹
      rw [map_inv, autPlusToSL2Z_iotaAut]
    simp [hiota_inv, autPlusToSL2Z_zetaAut_inv]
  have hsub :
      [-1, matS, matS⁻¹, (matB * matA) ^ 2, (matB * matA) ^ (-2 : ℤ)].Sublist
        [-1, matS, matS⁻¹, matB * matA, (matB * matA)⁻¹, (matB * matA) ^ 2,
          (matB * matA) ^ (-2 : ℤ)] :=
    List.Sublist.cons_cons _ (List.Sublist.cons_cons _ (List.Sublist.cons_cons _
      (List.Sublist.cons _ (List.Sublist.cons _ (List.Sublist.refl _)))))
  have hpw := sl2z_seven_torsion_reps_pairwise_not_isConj.sublist hsub
  rw [← himg] at hpw
  exact (List.pairwise_map.mp hpw).imp fun hnot hc ↦ hnot (isConj_map autPlusToSL2Z hc)

/-- Equal-order lift classification of torsion in `AutPlusF2`: any lift `γ : AutPlusF2` having
the same multiplicative order as its `SL(2, ℤ)` image `M = autPlusToSL2Z γ` of order `2`, `4`, or
`3` is conjugate in `AutPlusF2` to `sigmaAut`, to `iotaAut` or `iotaAut⁻¹`, or to `zetaAut` or
`zetaAut⁻¹`, respectively. -/
theorem appendixC_cocorollary_autPlusF2_lift_by_order (γ : AutPlusF2)
    (hord : orderOf (γ : MulAut (FreeGroup (Fin 2))) = orderOf (autPlusToSL2Z γ)) :
    (orderOf (autPlusToSL2Z γ) = 2 → IsConj γ ⟨sigmaAut, sigmaAut_mem_autPlusF2⟩) ∧
      (orderOf (autPlusToSL2Z γ) = 4 →
        IsConj γ ⟨iotaAut, iotaAut_mem_autPlusF2⟩ ∨
          IsConj γ ⟨iotaAut⁻¹, AutPlusF2.inv_mem iotaAut_mem_autPlusF2⟩) ∧
      (orderOf (autPlusToSL2Z γ) = 3 →
        IsConj γ ⟨zetaAut, zetaAut_mem_autPlusF2⟩ ∨
          IsConj γ ⟨zetaAut⁻¹, AutPlusF2.inv_mem zetaAut_mem_autPlusF2⟩) := by
  have hcoe {a : MulAut (FreeGroup (Fin 2))} (ha : a ∈ AutPlusF2) :
      orderOf (⟨a, ha⟩ : AutPlusF2) = orderOf a := (Subgroup.orderOf_coe ⟨a, ha⟩).symm
  have hfin {k : ℕ} (hk : 0 < k) (hM : orderOf (autPlusToSL2Z γ) = k) :
      IsOfFinOrder (γ : MulAut (FreeGroup (Fin 2))) :=
    orderOf_pos_iff.mp ((hord.trans hM) ▸ hk)
  have hne1 {k : ℕ} (hk : k ≠ 1) (hM : orderOf (autPlusToSL2Z γ) = k) :
      (γ : MulAut (FreeGroup (Fin 2))) ≠ 1 :=
    fun h1 ↦ hk (by simpa [h1] using (hord.trans hM).symm)
  have hbad {r : AutPlusF2} {k : ℕ} (hc : IsConj γ r) (hr : orderOf r ≠ k)
      (hM : orderOf (autPlusToSL2Z γ) = k) : False :=
    hr ((isConj_orderOf_eq hc).symm.trans ((hcoe γ.2).trans (hord.trans hM)))
  refine ⟨fun h2 ↦ ?_, fun h4 ↦ ?_, fun h3 ↦ ?_⟩
  · rcases appendixC_cocorollary_autPlusF2_isConj γ.2 (hfin (by decide) h2) (hne1 (by decide) h2)
      with hc | hc | hc | hc | hc
    exacts [hc,
      absurd h2 (hbad hc (by rw [hcoe, orderOf_iotaAut]; decide)),
      absurd h2 (hbad hc (by rw [hcoe, orderOf_inv, orderOf_iotaAut]; decide)),
      absurd h2 (hbad hc (by rw [hcoe, orderOf_zetaAut]; decide)),
      absurd h2 (hbad hc (by rw [hcoe, orderOf_inv, orderOf_zetaAut]; decide))]
  · rcases appendixC_cocorollary_autPlusF2_isConj γ.2 (hfin (by decide) h4) (hne1 (by decide) h4)
      with hc | hc | hc | hc | hc
    exacts [absurd h4 (hbad hc (by rw [hcoe, orderOf_sigmaAut]; decide)),
      Or.inl hc, Or.inr hc,
      absurd h4 (hbad hc (by rw [hcoe, orderOf_zetaAut]; decide)),
      absurd h4 (hbad hc (by rw [hcoe, orderOf_inv, orderOf_zetaAut]; decide))]
  · rcases appendixC_cocorollary_autPlusF2_isConj γ.2 (hfin (by decide) h3) (hne1 (by decide) h3)
      with hc | hc | hc | hc | hc
    exacts [absurd h3 (hbad hc (by rw [hcoe, orderOf_sigmaAut]; decide)),
      absurd h3 (hbad hc (by rw [hcoe, orderOf_iotaAut]; decide)),
      absurd h3 (hbad hc (by rw [hcoe, orderOf_inv, orderOf_iotaAut]; decide)),
      Or.inl hc, Or.inr hc]

end AppendixCCoCorollaryAutPlusF2

end Papers.arxiv_2506_19371
