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

public import PaperLib.GroupTheory.Braid.ModularQuotient
public import Mathlib.GroupTheory.Abelianization.Defs
public import Mathlib.GroupTheory.PresentedGroup
public import TauCeti.LinearAlgebra.Matrix.SpecialLinearGroup.ModularGroup

/-!
# Artin Presentation of `SL(2, ℤ)` and Cyclic Abelianizations of `SL(2, ℤ)` and `PSL(2, ℤ)`

This module formalizes the algebraic presentation, center, and abelianization results of the
Introduction and Section 1 (*Le morphisme $SL(2, \mathbb{Z}) \to B_3 / Z$ et la présentation
parabolique de $SL(2, \mathbb{Z})$*) of Alexis Marin, *"$SL(2, \mathbb{Z})$, les tresses à trois
brins, le tore modulaire et $Aut^{+}(F_{2})$"* (`arXiv:2506.19371v1`, French original):

1. **Parabolic and order-4 matrices in `SL(2, ℤ)`**: defines the upper and lower parabolic
   matrices `matA = [[1, -1], [0, 1]]`, `matB = [[1, 0], [1, 1]]`, and `matS = [[0, -1], [1, 0]]`,
   identifies them with `ModularGroup.T⁻¹`, `TauCeti.ModularGroup.tPrime`, and `ModularGroup.S`,
   and proves the braid relation `matA * matB * matA = matS = matB * matA * matB`, `matS ^ 2 = -1`,
   `matS ^ 2 ≠ 1`, `matS ^ 4 = 1`, and `(matA * matB * matA * matB * matA * matB) ^ 2 = 1`.
2. **Artin braid homomorphism `B₃ →* SL(2, ℤ)`, Presentation `(𝔄)`, and center `Z(B₃) = ⟨s²⟩`**:
   constructs the surjective Artin homomorphism `braid3ToSL2Z : TauCeti.BraidGroup 3 →* SL(2, ℤ)`
   sending `sigma 0 ↦ matA`, `sigma 1 ↦ matB`, `halfTwist 3 ↦ matS`, `fullTwist 3 ↦ -1`, and
   `fullTwist 3 ^ 2 ↦ 1`, proves that its kernel is `Subgroup.zpowers (fullTwist 3 ^ 2)`,
   establishes the Artin presentation isomorphism `B₃ ⧸ ⟨s⁴⟩ ≃* SL(2, ℤ)`
   (`quotientFullTwistSqEquivSL2Z`), deduces the modular quotient isomorphism
   `B₃ ⧸ ⟨s²⟩ ≃* PSL(2, ℤ)` (`quotientFullTwistEquivPSL2Z_marin`), proves that `PSL(2, ℤ)` is
   centerless (`center_psl2z_eq_bot`), and deduces Marin's Introduction Footnote 1 remark that
   `Subgroup.center (BraidGroup 3) = Subgroup.zpowers (fullTwist 3)`
   (`center_braidGroup3_eq_zpowers_fullTwist`).
3. **Finitely presented presentations and cyclic abelianizations**: constructs explicit 2-generator
   group presentation isomorphisms `presentedSL2ZEquiv : PresentedGroup relsSL2Z ≃* SL(2, ℤ)` and
   `presentedPSL2ZEquiv : PresentedGroup relsPSL2Z ≃* PSL(2, ℤ)`, and proves that the
   abelianizations of `SL(2, ℤ)` and `PSL(2, ℤ)` are cyclic of orders `12` and `6` respectively
   (`abelianizationSL2ZEquiv`, `abelianizationPSL2ZEquiv`, `card_abelianization_SL2Z`,
   `card_abelianization_PSL2Z`).

## Main declarations

- `Papers.arxiv_2506_19371.matA`, `Papers.arxiv_2506_19371.matB`,
  `Papers.arxiv_2506_19371.matS`,
  `Papers.arxiv_2506_19371.matA_eq_T_inv`,
  `Papers.arxiv_2506_19371.matB_eq_tPrime`,
  `Papers.arxiv_2506_19371.matS_eq_S`,
  `Papers.arxiv_2506_19371.matA_mul_matB_mul_matA`,
  `Papers.arxiv_2506_19371.matB_mul_matA_mul_matB`,
  `Papers.arxiv_2506_19371.matA_braid_matB`, `Papers.arxiv_2506_19371.matS_sq`,
  `Papers.arxiv_2506_19371.matS_sq_ne_one`, `Papers.arxiv_2506_19371.matS_pow_four`,
  `Papers.arxiv_2506_19371.matA_mul_matB_pow_six`.
- `Papers.arxiv_2506_19371.braid3ToSL2Z`, `Papers.arxiv_2506_19371.braid3ToSL2Z_surjective`,
  `Papers.arxiv_2506_19371.ker_braid3ToSL2Z_eq_zpowers_fullTwist_sq`,
  `Papers.arxiv_2506_19371.quotientFullTwistSqEquivSL2Z`,
  `Papers.arxiv_2506_19371.quotientFullTwistEquivPSL2Z_marin`,
  `Papers.arxiv_2506_19371.center_psl2z_eq_bot`,
  `Papers.arxiv_2506_19371.center_braidGroup3_eq_zpowers_fullTwist`.
- `Papers.arxiv_2506_19371.relsSL2Z`, `Papers.arxiv_2506_19371.relsPSL2Z`,
  `Papers.arxiv_2506_19371.presentedSL2ZEquiv`,
  `Papers.arxiv_2506_19371.presentedPSL2ZEquiv`,
  `Papers.arxiv_2506_19371.abelianizationSL2ZEquiv`,
  `Papers.arxiv_2506_19371.abelianizationPSL2ZEquiv`,
  `Papers.arxiv_2506_19371.card_abelianization_SL2Z`,
  `Papers.arxiv_2506_19371.card_abelianization_PSL2Z`.

## Source correspondence

- `Artin-Cerf-Nielsen_pour_92_de_Po-latex.tex`
  (`arXiv:2506.19371v1`, French original):
  - Lines 219–240, 284–285 & 508 (Introduction Footnote 1, Presentation `(𝔄)`,
    `PSL(2, ℤ) = B₃ / ⟨s²⟩`, and `Z(B₃) = ⟨s²⟩`): `quotientFullTwistSqEquivSL2Z`,
    `quotientFullTwistEquivPSL2Z_marin`, `center_psl2z_eq_bot`,
    `center_braidGroup3_eq_zpowers_fullTwist`.
  - Lines 483–491 (Parabolic generators `A`, `B` and `S` in `SL(2, ℤ)`):
    `matA`, `matB`, `matS`, `matA_eq_T_inv`, `matB_eq_tPrime`, `matS_eq_S`,
    `matA_mul_matB_mul_matA`, `matB_mul_matA_mul_matB`, `matA_braid_matB`, `matS_sq`,
    `matS_sq_ne_one`, `matS_pow_four`, `matA_mul_matB_pow_six`.
  - Lines 492–530 (Artin braid homomorphism `σ : B₃ → SL(2, ℤ)` and kernel `⟨s⁴⟩`):
    `braid3ToSL2Z`, `braid3ToSL2Z_sigma_zero`, `braid3ToSL2Z_sigma_one`,
    `braid3ToSL2Z_halfTwist`, `braid3ToSL2Z_fullTwist`, `braid3ToSL2Z_fullTwist_sq`,
    `braid3ToSL2Z_surjective`, `ker_braid3ToSL2Z_eq_zpowers_fullTwist_sq`.
  - Lines 532–542 (2-generator presentations and cyclic abelianizations of orders 12 and 6):
    `relsSL2Z`, `relsPSL2Z`, `presentedSL2ZEquiv`, `presentedPSL2ZEquiv`,
    `abelianizationSL2ZEquiv`, `abelianizationPSL2ZEquiv`, `card_abelianization_SL2Z`,
    `card_abelianization_PSL2Z`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2506_19371

open ModularGroup TauCeti TauCeti.BraidGroup TauCeti.ModularGroup
open scoped MatrixGroups

/-! ### 1. Parabolic and Order-4 Matrices in `SL(2, ℤ)` -/

section ParabolicGenerators

/-- The upper-triangular parabolic matrix `A = [[1, -1], [0, 1]]` in `SL(2, ℤ)`. -/
def matA : SL(2, ℤ) :=
  ⟨Matrix.of fun i j : Fin 2 ↦
    if i = 0 then (if j = 0 then 1 else -1) else (if j = 0 then 0 else 1), by
    rw [Matrix.det_fin_two]; simp⟩

/-- Definitional unfolding of `matA`. -/
theorem matA_def :
    matA =
      ⟨Matrix.of fun i j : Fin 2 ↦
        if i = 0 then (if j = 0 then 1 else -1) else (if j = 0 then 0 else 1), by
        rw [Matrix.det_fin_two]; simp⟩ := rfl

/-- The `(0, 0)` entry of `matA` is `1`. -/
@[simp, grind =] theorem matA_zero_zero : (matA : Matrix (Fin 2) (Fin 2) ℤ) 0 0 = 1 := rfl
/-- The `(0, 1)` entry of `matA` is `-1`. -/
@[simp, grind =] theorem matA_zero_one : (matA : Matrix (Fin 2) (Fin 2) ℤ) 0 1 = -1 := rfl
/-- The `(1, 0)` entry of `matA` is `0`. -/
@[simp, grind =] theorem matA_one_zero : (matA : Matrix (Fin 2) (Fin 2) ℤ) 1 0 = 0 := rfl
/-- The `(1, 1)` entry of `matA` is `1`. -/
@[simp, grind =] theorem matA_one_one : (matA : Matrix (Fin 2) (Fin 2) ℤ) 1 1 = 1 := rfl

/-- The lower-triangular parabolic matrix `B = [[1, 0], [1, 1]]` in `SL(2, ℤ)`. -/
def matB : SL(2, ℤ) :=
  ⟨Matrix.of fun i j : Fin 2 ↦
    if i = 0 then (if j = 0 then 1 else 0) else (if j = 0 then 1 else 1), by
    rw [Matrix.det_fin_two]; simp⟩

/-- Definitional unfolding of `matB`. -/
theorem matB_def :
    matB =
      ⟨Matrix.of fun i j : Fin 2 ↦
        if i = 0 then (if j = 0 then 1 else 0) else (if j = 0 then 1 else 1), by
        rw [Matrix.det_fin_two]; simp⟩ := rfl

/-- The `(0, 0)` entry of `matB` is `1`. -/
@[simp, grind =] theorem matB_zero_zero : (matB : Matrix (Fin 2) (Fin 2) ℤ) 0 0 = 1 := rfl
/-- The `(0, 1)` entry of `matB` is `0`. -/
@[simp, grind =] theorem matB_zero_one : (matB : Matrix (Fin 2) (Fin 2) ℤ) 0 1 = 0 := rfl
/-- The `(1, 0)` entry of `matB` is `1`. -/
@[simp, grind =] theorem matB_one_zero : (matB : Matrix (Fin 2) (Fin 2) ℤ) 1 0 = 1 := rfl
/-- The `(1, 1)` entry of `matB` is `1`. -/
@[simp, grind =] theorem matB_one_one : (matB : Matrix (Fin 2) (Fin 2) ℤ) 1 1 = 1 := rfl

/-- The order-4 Weyl matrix `S = [[0, -1], [1, 0]]` in `SL(2, ℤ)`. -/
def matS : SL(2, ℤ) :=
  ⟨Matrix.of fun i j : Fin 2 ↦
    if i = 0 then (if j = 0 then 0 else -1) else (if j = 0 then 1 else 0), by
    rw [Matrix.det_fin_two]; simp⟩

/-- Definitional unfolding of `matS`. -/
theorem matS_def :
    matS =
      ⟨Matrix.of fun i j : Fin 2 ↦
        if i = 0 then (if j = 0 then 0 else -1) else (if j = 0 then 1 else 0), by
        rw [Matrix.det_fin_two]; simp⟩ := rfl

/-- The `(0, 0)` entry of `matS` is `0`. -/
@[simp, grind =] theorem matS_zero_zero : (matS : Matrix (Fin 2) (Fin 2) ℤ) 0 0 = 0 := rfl
/-- The `(0, 1)` entry of `matS` is `-1`. -/
@[simp, grind =] theorem matS_zero_one : (matS : Matrix (Fin 2) (Fin 2) ℤ) 0 1 = -1 := rfl
/-- The `(1, 0)` entry of `matS` is `1`. -/
@[simp, grind =] theorem matS_one_zero : (matS : Matrix (Fin 2) (Fin 2) ℤ) 1 0 = 1 := rfl
/-- The `(1, 1)` entry of `matS` is `0`. -/
@[simp, grind =] theorem matS_one_one : (matS : Matrix (Fin 2) (Fin 2) ℤ) 1 1 = 0 := rfl

/-- `matS` coincides with `ModularGroup.S`. -/
theorem matS_eq_S : matS = ModularGroup.S := by
  apply Subtype.ext
  ext i j
  fin_cases i <;> fin_cases j <;> simp [ModularGroup.coe_S]

/-- `matA` equals the inverse `ModularGroup.T⁻¹` of the standard upper translation. -/
theorem matA_eq_T_inv : matA = ModularGroup.T⁻¹ := by
  apply eq_inv_of_mul_eq_one_left
  apply Subtype.ext
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two, ModularGroup.coe_T]

/-- `matB` coincides with `TauCeti.ModularGroup.tPrime`. -/
theorem matB_eq_tPrime : matB = TauCeti.ModularGroup.tPrime := by
  apply Subtype.ext
  ext i j
  fin_cases i <;> fin_cases j <;> simp [TauCeti.ModularGroup.coe_tPrime]

/-- The triple product `matA * matB * matA` equals `matS`. -/
theorem matA_mul_matB_mul_matA : matA * matB * matA = matS := by
  apply Subtype.ext
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]

/-- The triple product `matB * matA * matB` equals `matS`. -/
theorem matB_mul_matA_mul_matB : matB * matA * matB = matS := by
  apply Subtype.ext
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]

/-- The parabolic generators `matA` and `matB` satisfy the Artin braid relation. -/
theorem matA_braid_matB : matA * matB * matA = matB * matA * matB :=
  matA_mul_matB_mul_matA.trans matB_mul_matA_mul_matB.symm

/-- `matS ^ 2 = -1` in `SL(2, ℤ)`. -/
theorem matS_sq : matS ^ 2 = (-1 : SL(2, ℤ)) := by
  rw [matS_eq_S, TauCeti.ModularGroup.S_sq]

/-- `matS ^ 2 ≠ 1` in `SL(2, ℤ)`. -/
theorem matS_sq_ne_one : matS ^ 2 ≠ (1 : SL(2, ℤ)) := by
  rw [matS_sq]
  intro h
  have h00 := congrArg (fun g : SL(2, ℤ) ↦ (g : Matrix (Fin 2) (Fin 2) ℤ) 0 0) h
  simp at h00

/-- `matS ^ 4 = 1` in `SL(2, ℤ)`. -/
theorem matS_pow_four : matS ^ 4 = (1 : SL(2, ℤ)) := by
  rw [show (4 : ℕ) = 2 * 2 from rfl, pow_mul, matS_sq, neg_one_sq]

private lemma matA_mul_matB_six_eq_neg_one :
    matA * matB * matA * matB * matA * matB = (-1 : SL(2, ℤ)) := by
  calc
    matA * matB * matA * matB * matA * matB
      = (matA * matB * matA) * (matB * matA * matB) := by simp only [mul_assoc]
    _ = matS * matS := by rw [matA_mul_matB_mul_matA, matB_mul_matA_mul_matB]
    _ = matS ^ 2 := (sq matS).symm
    _ = (-1 : SL(2, ℤ)) := matS_sq

/-- `(matA * matB * matA * matB * matA * matB) ^ 2 = 1` in `SL(2, ℤ)`. -/
theorem matA_mul_matB_pow_six :
    (matA * matB * matA * matB * matA * matB) ^ 2 = (1 : SL(2, ℤ)) := by
  rw [matA_mul_matB_six_eq_neg_one, neg_one_sq]

end ParabolicGenerators

/-! ### 2. Artin Braid Homomorphism `B₃ →* SL(2, ℤ)` and Presentation `(𝔄)` -/

section ArtinBraidPresentation

/-- The canonical Artin homomorphism `σ : B₃ →* SL(2, ℤ)` mapping the Artin generators
`sigma 0` and `sigma 1` to the parabolic matrices `matA` and `matB`. -/
def braid3ToSL2Z : BraidGroup 3 →* SL(2, ℤ) :=
  liftBraid3 matA matB matA_braid_matB

/-- Definitional unfolding of `braid3ToSL2Z`. -/
theorem braid3ToSL2Z_def :
    braid3ToSL2Z = liftBraid3 matA matB matA_braid_matB := rfl

/-- `braid3ToSL2Z` maps `sigma 0` to `matA`. -/
@[simp, grind =] theorem braid3ToSL2Z_sigma_zero :
    braid3ToSL2Z (sigma (0 : Fin (3 - 1))) = matA :=
  liftBraid3_sigma_zero ..

/-- `braid3ToSL2Z` maps `sigma 1` to `matB`. -/
@[simp, grind =] theorem braid3ToSL2Z_sigma_one :
    braid3ToSL2Z (sigma (1 : Fin (3 - 1))) = matB :=
  liftBraid3_sigma_one ..

/-- `braid3ToSL2Z` maps the Garside half-twist `halfTwist 3` to `matS`. -/
@[simp, grind =] theorem braid3ToSL2Z_halfTwist :
    braid3ToSL2Z (halfTwist 3) = matS := by
  rw [halfTwist_three, map_mul, map_mul, braid3ToSL2Z_sigma_zero, braid3ToSL2Z_sigma_one,
    matA_mul_matB_mul_matA]

/-- `braid3ToSL2Z` maps the Garside full twist `fullTwist 3` to `-1`. -/
@[simp, grind =] theorem braid3ToSL2Z_fullTwist :
    braid3ToSL2Z (fullTwist 3) = (-1 : SL(2, ℤ)) := by
  rw [fullTwist_def, map_pow, braid3ToSL2Z_halfTwist, matS_sq]

/-- `braid3ToSL2Z` kills `fullTwist 3 ^ 2`. -/
@[grind =] theorem braid3ToSL2Z_fullTwist_sq :
    braid3ToSL2Z (fullTwist 3 ^ 2) = 1 := by
  rw [map_pow, braid3ToSL2Z_fullTwist, neg_one_sq]

/-- The Artin homomorphism `braid3ToSL2Z : B₃ →* SL(2, ℤ)` is surjective. -/
theorem braid3ToSL2Z_surjective : Function.Surjective braid3ToSL2Z := by
  rw [← MonoidHom.range_eq_top, eq_top_iff,
    ← TauCeti.Matrix.SpecialLinearGroup.closure_S_T_mul_S, Subgroup.closure_le]
  refine Set.pair_subset ?_ ?_
  · exact ⟨halfTwist 3, braid3ToSL2Z_halfTwist.trans matS_eq_S⟩
  · refine ⟨(sigma (0 : Fin (3 - 1)))⁻¹ * halfTwist 3, ?_⟩
    rw [map_mul, map_inv, braid3ToSL2Z_sigma_zero, braid3ToSL2Z_halfTwist, matA_eq_T_inv, inv_inv,
      matS_eq_S]

private lemma invSwapBraid3_rel :
    (sigma (1 : Fin (3 - 1)))⁻¹ * (sigma (0 : Fin (3 - 1)))⁻¹ * (sigma (1 : Fin (3 - 1)))⁻¹ =
      (sigma (0 : Fin (3 - 1)))⁻¹ * (sigma (1 : Fin (3 - 1)))⁻¹ *
        (sigma (0 : Fin (3 - 1)))⁻¹ := by
  have hbraid : sigma (0 : Fin (3 - 1)) * sigma 1 * sigma 0 = sigma 1 * sigma 0 * sigma 1 :=
    sigma_braid (Or.inl rfl)
  calc
    (sigma (1 : Fin (3 - 1)))⁻¹ * (sigma (0 : Fin (3 - 1)))⁻¹ * (sigma (1 : Fin (3 - 1)))⁻¹
      = (sigma 1 * sigma 0 * sigma 1)⁻¹ := by simp only [mul_inv_rev, mul_assoc]
    _ = (sigma 0 * sigma 1 * sigma 0)⁻¹ := by rw [← hbraid]
    _ = (sigma (0 : Fin (3 - 1)))⁻¹ * (sigma (1 : Fin (3 - 1)))⁻¹ *
          (sigma (0 : Fin (3 - 1)))⁻¹ := by
      simp only [mul_inv_rev, mul_assoc]

private def invSwapBraid3 : BraidGroup 3 →* BraidGroup 3 :=
  liftBraid3 (sigma (1 : Fin (3 - 1)))⁻¹ (sigma (0 : Fin (3 - 1)))⁻¹ invSwapBraid3_rel

private lemma invSwapBraid3_sigma_zero :
    invSwapBraid3 (sigma (0 : Fin (3 - 1))) = (sigma (1 : Fin (3 - 1)))⁻¹ :=
  liftBraid3_sigma_zero ..

private lemma invSwapBraid3_sigma_one :
    invSwapBraid3 (sigma (1 : Fin (3 - 1))) = (sigma (0 : Fin (3 - 1)))⁻¹ :=
  liftBraid3_sigma_one ..

private lemma invSwapBraid3_involutive (b : BraidGroup 3) :
    invSwapBraid3 (invSwapBraid3 b) = b := by
  have hcomp : invSwapBraid3.comp invSwapBraid3 = MonoidHom.id (BraidGroup 3) := by
    refine BraidGroup.hom_ext fun i ↦ ?_
    fin_cases i
    · change invSwapBraid3 (invSwapBraid3 (sigma (0 : Fin (3 - 1)))) = sigma (0 : Fin (3 - 1))
      rw [invSwapBraid3_sigma_zero, map_inv, invSwapBraid3_sigma_one, inv_inv]
    · change invSwapBraid3 (invSwapBraid3 (sigma (1 : Fin (3 - 1)))) = sigma (1 : Fin (3 - 1))
      rw [invSwapBraid3_sigma_one, map_inv, invSwapBraid3_sigma_zero, inv_inv]
  exact DFunLike.congr_fun hcomp b

private lemma invSwapBraid3_fullTwist :
    invSwapBraid3 (fullTwist 3) = (fullTwist 3)⁻¹ := by
  rw [← torusBraid_pow_eq_fullTwist 3, map_pow, torusBraid_three, map_mul,
    invSwapBraid3_sigma_zero, invSwapBraid3_sigma_one, ← mul_inv_rev, inv_pow]

private lemma coe_braid3ToSL2Z_eq_conj_toPSL2Z (b : BraidGroup 3) :
    (braid3ToSL2Z b : PSL(2, ℤ)) =
      (S : PSL(2, ℤ)) * toPSL2Z (invSwapBraid3 b) * (S : PSL(2, ℤ))⁻¹ := by
  let lhs : BraidGroup 3 →* PSL(2, ℤ) :=
    (QuotientGroup.mk' (Subgroup.center SL(2, ℤ))).comp braid3ToSL2Z
  let rhs : BraidGroup 3 →* PSL(2, ℤ) :=
    (MulAut.conj (S : PSL(2, ℤ))).toMonoidHom.comp (toPSL2Z.comp invSwapBraid3)
  have heq : lhs = rhs := by
    refine BraidGroup.hom_ext fun i ↦ ?_
    fin_cases i
    · change (braid3ToSL2Z (sigma (0 : Fin (3 - 1))) : PSL(2, ℤ)) =
        (S : PSL(2, ℤ)) * toPSL2Z (invSwapBraid3 (sigma (0 : Fin (3 - 1)))) * (S : PSL(2, ℤ))⁻¹
      rw [braid3ToSL2Z_sigma_zero, matA_eq_T_inv, QuotientGroup.mk_inv, invSwapBraid3_sigma_zero,
        map_inv, toPSL2Z_sigma_one, inv_inv, rademacherR_def, coe_S_inv]
      simp only [← mul_assoc]
      rw [← sq, coe_S_sq, one_mul, mul_assoc, ← sq, coe_S_sq, mul_one]
    · change (braid3ToSL2Z (sigma (1 : Fin (3 - 1))) : PSL(2, ℤ)) =
        (S : PSL(2, ℤ)) * toPSL2Z (invSwapBraid3 (sigma (1 : Fin (3 - 1)))) * (S : PSL(2, ℤ))⁻¹
      rw [braid3ToSL2Z_sigma_one, matB_eq_tPrime, ← rademacherR_eq_coe_tPrime,
        invSwapBraid3_sigma_one, map_inv, toPSL2Z_sigma_zero, rademacherL_def, rademacherR_def,
        coe_S_inv]
  exact DFunLike.congr_fun heq b

private lemma neg_one_zpow_eq_one_iff (k : ℤ) :
    ((-1 : SL(2, ℤ)) ^ k = 1) ↔ Even k := by
  constructor
  · intro hk
    rcases Int.even_or_odd k with he | ⟨m, rfl⟩
    · exact he
    · exfalso
      rw [zpow_add, zpow_mul, show ((-1 : SL(2, ℤ)) ^ (2 : ℤ)) = 1 by decide, one_zpow,
        one_mul, zpow_one] at hk
      have h00 := congrArg (fun g : SL(2, ℤ) ↦ (g : Matrix (Fin 2) (Fin 2) ℤ) 0 0) hk
      simp at h00
  · rintro ⟨m, rfl⟩
    rw [← two_mul, zpow_mul, show ((-1 : SL(2, ℤ)) ^ (2 : ℤ)) = 1 by decide, one_zpow]

/-- The kernel of `braid3ToSL2Z` is the cyclic subgroup generated by `fullTwist 3 ^ 2`. -/
theorem ker_braid3ToSL2Z_eq_zpowers_fullTwist_sq :
    braid3ToSL2Z.ker = Subgroup.zpowers (fullTwist 3 ^ 2) := by
  refine le_antisymm ?_ (Subgroup.zpowers_le.mpr braid3ToSL2Z_fullTwist_sq)
  intro b hb
  rw [MonoidHom.mem_ker] at hb
  have hpsl : (braid3ToSL2Z b : PSL(2, ℤ)) = 1 := by rw [hb, QuotientGroup.mk_one]
  rw [coe_braid3ToSL2Z_eq_conj_toPSL2Z] at hpsl
  have hconj : MulAut.conj (S : PSL(2, ℤ)) (toPSL2Z (invSwapBraid3 b)) = 1 := hpsl
  have htoPSL : toPSL2Z (invSwapBraid3 b) = 1 :=
    (MulEquiv.map_eq_one_iff (MulAut.conj (S : PSL(2, ℤ)))).mp hconj
  have hmem : invSwapBraid3 b ∈ Subgroup.zpowers (fullTwist 3) := by
    rw [← ker_toPSL2Z_eq_zpowers_fullTwist, MonoidHom.mem_ker]
    exact htoPSL
  obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.mp hmem
  have hb_eq : b = fullTwist 3 ^ (-k) := by
    calc
      b = invSwapBraid3 (invSwapBraid3 b) := (invSwapBraid3_involutive b).symm
      _ = invSwapBraid3 (fullTwist 3 ^ k) := by rw [hk]
      _ = (invSwapBraid3 (fullTwist 3)) ^ k := map_zpow _ _ _
      _ = (fullTwist 3)⁻¹ ^ k := by rw [invSwapBraid3_fullTwist]
      _ = fullTwist 3 ^ (-k) := by rw [inv_zpow, zpow_neg]
  rw [hb_eq, map_zpow, braid3ToSL2Z_fullTwist, neg_one_zpow_eq_one_iff, even_neg] at hb
  obtain ⟨m, rfl⟩ := hb
  rw [Subgroup.mem_zpowers_iff]
  refine ⟨-m, ?_⟩
  rw [hb_eq, ← two_mul, ← zpow_natCast, ← zpow_mul, Nat.cast_ofNat, mul_neg]

/-- `Subgroup.zpowers (fullTwist 3 ^ 2)` is normal in `BraidGroup 3`. -/
instance instNormalZpowersFullTwistSq :
    (Subgroup.zpowers (fullTwist 3 ^ 2)).Normal :=
  Subgroup.normal_of_le_center <|
    Subgroup.zpowers_le.mpr (Subgroup.pow_mem _ (fullTwist_mem_center 3) 2)

/-- Artin's presentation isomorphism `(𝔄)`:
`BraidGroup 3 ⧸ Subgroup.zpowers (fullTwist 3 ^ 2) ≃* SL(2, ℤ)`. -/
noncomputable def quotientFullTwistSqEquivSL2Z :
    BraidGroup 3 ⧸ Subgroup.zpowers (fullTwist 3 ^ 2) ≃* SL(2, ℤ) :=
  (QuotientGroup.quotientMulEquivOfEq ker_braid3ToSL2Z_eq_zpowers_fullTwist_sq.symm).trans
    (QuotientGroup.quotientKerEquivOfSurjective braid3ToSL2Z braid3ToSL2Z_surjective)

/-- Definitional unfolding of `quotientFullTwistSqEquivSL2Z`. -/
theorem quotientFullTwistSqEquivSL2Z_def :
    quotientFullTwistSqEquivSL2Z =
      (QuotientGroup.quotientMulEquivOfEq ker_braid3ToSL2Z_eq_zpowers_fullTwist_sq.symm).trans
        (QuotientGroup.quotientKerEquivOfSurjective braid3ToSL2Z braid3ToSL2Z_surjective) := rfl

/-- Evaluation of `quotientFullTwistSqEquivSL2Z` on `QuotientGroup.mk b`. -/
@[simp, grind =] theorem quotientFullTwistSqEquivSL2Z_mk (b : BraidGroup 3) :
    quotientFullTwistSqEquivSL2Z (QuotientGroup.mk b) = braid3ToSL2Z b := rfl

/-- `quotientFullTwistSqEquivSL2Z.symm` sends `matA` to `[sigma 0]`. -/
@[simp, grind =] theorem quotientFullTwistSqEquivSL2Z_symm_matA :
    quotientFullTwistSqEquivSL2Z.symm matA = QuotientGroup.mk (sigma (0 : Fin (3 - 1))) :=
  quotientFullTwistSqEquivSL2Z.injective (by simp)

/-- `quotientFullTwistSqEquivSL2Z.symm` sends `matB` to `[sigma 1]`. -/
@[simp, grind =] theorem quotientFullTwistSqEquivSL2Z_symm_matB :
    quotientFullTwistSqEquivSL2Z.symm matB = QuotientGroup.mk (sigma (1 : Fin (3 - 1))) :=
  quotientFullTwistSqEquivSL2Z.injective (by simp)

/-- `quotientFullTwistSqEquivSL2Z.symm` sends `matS` to `[halfTwist 3]`. -/
@[simp, grind =] theorem quotientFullTwistSqEquivSL2Z_symm_matS :
    quotientFullTwistSqEquivSL2Z.symm matS = QuotientGroup.mk (halfTwist 3) :=
  quotientFullTwistSqEquivSL2Z.injective (by simp)

private lemma eq_one_or_neg_one_of_comm_matA_matB {g : SL(2, ℤ)}
    (hA : matA * g = g * matA) (hB : matB * g = g * matB) : g = 1 ∨ g = -1 := by
  have hA00 := congrArg (fun x : SL(2, ℤ) ↦ (x : Matrix (Fin 2) (Fin 2) ℤ) 0 0) hA
  have hA01 := congrArg (fun x : SL(2, ℤ) ↦ (x : Matrix (Fin 2) (Fin 2) ℤ) 0 1) hA
  have hB00 := congrArg (fun x : SL(2, ℤ) ↦ (x : Matrix (Fin 2) (Fin 2) ℤ) 0 0) hB
  simp only [Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two,
    matA_zero_zero, matA_zero_one, matA_one_zero, matA_one_one,
    matB_zero_zero, matB_zero_one, matB_one_zero] at hA00 hA01 hB00
  have hg10 : (g : Matrix (Fin 2) (Fin 2) ℤ) 1 0 = 0 := by omega
  have hg01 : (g : Matrix (Fin 2) (Fin 2) ℤ) 0 1 = 0 := by omega
  have hg11 : (g : Matrix (Fin 2) (Fin 2) ℤ) 1 1 = (g : Matrix (Fin 2) (Fin 2) ℤ) 0 0 := by omega
  have hdet := g.prop
  rw [Matrix.det_fin_two, hg10, hg01, hg11] at hdet
  have hsq : (g : Matrix (Fin 2) (Fin 2) ℤ) 0 0 * (g : Matrix (Fin 2) (Fin 2) ℤ) 0 0 = 1 := by
    omega
  rcases mul_self_eq_one_iff.mp hsq with h1 | hm1
  · left
    apply Subtype.ext; ext i j; fin_cases i <;> fin_cases j <;> simp [hg01, hg10, hg11, h1]
  · right
    apply Subtype.ext; ext i j; fin_cases i <;> fin_cases j <;> simp [hg01, hg10, hg11, hm1]

private lemma mem_center_SL2Z_iff (g : SL(2, ℤ)) :
    g ∈ Subgroup.center SL(2, ℤ) ↔ g = 1 ∨ g = -1 := by
  refine ⟨fun hg ↦ eq_one_or_neg_one_of_comm_matA_matB
    (Subgroup.mem_center_iff.mp hg matA) (Subgroup.mem_center_iff.mp hg matB), ?_⟩
  rintro (rfl | rfl)
  · exact Subgroup.one_mem _
  · exact Subgroup.mem_center_iff.mpr fun _ ↦ (mul_neg_one _).trans (neg_one_mul _).symm

/-- The kernel of `braid3ToSL2Z` composed with `SL(2, ℤ) →* PSL(2, ℤ)` is
`Subgroup.zpowers (fullTwist 3)`. -/
theorem ker_proj_braid3ToSL2Z_eq_zpowers_fullTwist :
    ((QuotientGroup.mk' (Subgroup.center SL(2, ℤ))).comp braid3ToSL2Z).ker =
      Subgroup.zpowers (fullTwist 3) := by
  ext b
  rw [MonoidHom.mem_ker]
  change (braid3ToSL2Z b : PSL(2, ℤ)) = 1 ↔ b ∈ Subgroup.zpowers (fullTwist 3)
  rw [QuotientGroup.eq_one_iff, mem_center_SL2Z_iff]
  constructor
  · rintro (h1 | hneg)
    · have hb : b ∈ Subgroup.zpowers (fullTwist 3 ^ 2) := by
        rw [← ker_braid3ToSL2Z_eq_zpowers_fullTwist_sq, MonoidHom.mem_ker]
        exact h1
      obtain ⟨m, rfl⟩ := Subgroup.mem_zpowers_iff.mp hb
      exact Subgroup.mem_zpowers_iff.mpr ⟨2 * m, by rw [zpow_mul]; rfl⟩
    · have hb : b * (fullTwist 3)⁻¹ ∈ Subgroup.zpowers (fullTwist 3 ^ 2) := by
        rw [← ker_braid3ToSL2Z_eq_zpowers_fullTwist_sq, MonoidHom.mem_ker, map_mul, map_inv,
          hneg, braid3ToSL2Z_fullTwist, inv_neg, inv_one, mul_neg, mul_one, neg_neg]
      obtain ⟨m, hm⟩ := Subgroup.mem_zpowers_iff.mp hb
      refine Subgroup.mem_zpowers_iff.mpr ⟨2 * m + 1, ?_⟩
      calc
        fullTwist 3 ^ (2 * m + 1)
          = (fullTwist 3 ^ 2) ^ m * fullTwist 3 := by
              rw [zpow_add, zpow_one, zpow_mul]; rfl
        _ = b * (fullTwist 3)⁻¹ * fullTwist 3 := by rw [hm]
        _ = b := inv_mul_cancel_right b (fullTwist 3)
  · rintro ⟨k, rfl⟩
    rw [map_zpow, braid3ToSL2Z_fullTwist]
    rcases Int.even_or_odd k with he | ⟨m, rfl⟩
    · left
      exact (neg_one_zpow_eq_one_iff k).mpr he
    · right
      rw [zpow_add, zpow_mul, show ((-1 : SL(2, ℤ)) ^ (2 : ℤ)) = 1 by decide, one_zpow,
        one_mul, zpow_one]

/-- Projective quotient isomorphism `BraidGroup 3 ⧸ Subgroup.zpowers (fullTwist 3) ≃* PSL(2, ℤ)`
induced by `braid3ToSL2Z` modulo `{±I}`. -/
noncomputable def quotientFullTwistEquivPSL2Z_marin :
    BraidGroup 3 ⧸ Subgroup.zpowers (fullTwist 3) ≃* PSL(2, ℤ) :=
  (QuotientGroup.quotientMulEquivOfEq ker_proj_braid3ToSL2Z_eq_zpowers_fullTwist.symm).trans
    (QuotientGroup.quotientKerEquivOfSurjective
      ((QuotientGroup.mk' (Subgroup.center SL(2, ℤ))).comp braid3ToSL2Z)
      ((QuotientGroup.mk'_surjective _).comp braid3ToSL2Z_surjective))

/-- Definitional unfolding of `quotientFullTwistEquivPSL2Z_marin`. -/
theorem quotientFullTwistEquivPSL2Z_marin_def :
    quotientFullTwistEquivPSL2Z_marin =
      (QuotientGroup.quotientMulEquivOfEq ker_proj_braid3ToSL2Z_eq_zpowers_fullTwist.symm).trans
        (QuotientGroup.quotientKerEquivOfSurjective
          ((QuotientGroup.mk' (Subgroup.center SL(2, ℤ))).comp braid3ToSL2Z)
          ((QuotientGroup.mk'_surjective _).comp braid3ToSL2Z_surjective)) := rfl

/-- Evaluation of `quotientFullTwistEquivPSL2Z_marin` on `QuotientGroup.mk b`. -/
@[simp, grind =] theorem quotientFullTwistEquivPSL2Z_marin_mk (b : BraidGroup 3) :
    quotientFullTwistEquivPSL2Z_marin (QuotientGroup.mk b) = (braid3ToSL2Z b : PSL(2, ℤ)) := rfl

/-- The center of `PSL(2, ℤ)` is trivial (Introduction Footnote 1). -/
theorem center_psl2z_eq_bot : Subgroup.center PSL(2, ℤ) = ⊥ := by
  rw [eq_bot_iff]
  intro x hx
  obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective x
  have hA_psl : ((matA * g : SL(2, ℤ)) : PSL(2, ℤ)) = ((g * matA : SL(2, ℤ)) : PSL(2, ℤ)) := by
    simpa [QuotientGroup.mk_mul] using Subgroup.mem_center_iff.mp hx (matA : PSL(2, ℤ))
  have hB_psl : ((matB * g : SL(2, ℤ)) : PSL(2, ℤ)) = ((g * matB : SL(2, ℤ)) : PSL(2, ℤ)) := by
    simpa [QuotientGroup.mk_mul] using Subgroup.mem_center_iff.mp hx (matB : PSL(2, ℤ))
  have hA : matA * g = g * matA := by
    rcases (mem_center_SL2Z_iff _).mp (QuotientGroup.eq.mp hA_psl) with h1 | hm1
    · exact inv_mul_eq_one.mp h1
    · exfalso
      have hneg : g * matA = -(matA * g) := by
        calc g * matA = (matA * g) * ((matA * g)⁻¹ * (g * matA)) := (mul_inv_cancel_left _ _).symm
          _ = -(matA * g) := by rw [hm1, mul_neg_one]
      have h10 := congrArg (fun m : SL(2, ℤ) ↦ (m : Matrix (Fin 2) (Fin 2) ℤ) 1 0) hneg
      have h00 := congrArg (fun m : SL(2, ℤ) ↦ (m : Matrix (Fin 2) (Fin 2) ℤ) 0 0) hneg
      simp [Matrix.mul_apply, Fin.sum_univ_two] at h10 h00
      have hg10 : (g : Matrix (Fin 2) (Fin 2) ℤ) 1 0 = 0 := by omega
      have hg00 : (g : Matrix (Fin 2) (Fin 2) ℤ) 0 0 = 0 := by omega
      have hdet := g.prop
      rw [Matrix.det_fin_two, hg00, hg10] at hdet
      omega
  have hB : matB * g = g * matB := by
    rcases (mem_center_SL2Z_iff _).mp (QuotientGroup.eq.mp hB_psl) with h1 | hm1
    · exact inv_mul_eq_one.mp h1
    · exfalso
      have hneg : g * matB = -(matB * g) := by
        calc g * matB = (matB * g) * ((matB * g)⁻¹ * (g * matB)) := (mul_inv_cancel_left _ _).symm
          _ = -(matB * g) := by rw [hm1, mul_neg_one]
      have h01 := congrArg (fun m : SL(2, ℤ) ↦ (m : Matrix (Fin 2) (Fin 2) ℤ) 0 1) hneg
      have h00 := congrArg (fun m : SL(2, ℤ) ↦ (m : Matrix (Fin 2) (Fin 2) ℤ) 0 0) hneg
      simp [Matrix.mul_apply, Fin.sum_univ_two] at h01 h00
      have hg01 : (g : Matrix (Fin 2) (Fin 2) ℤ) 0 1 = 0 := by omega
      have hg00 : (g : Matrix (Fin 2) (Fin 2) ℤ) 0 0 = 0 := by omega
      have hdet := g.prop
      rw [Matrix.det_fin_two, hg00, hg01] at hdet
      omega
  exact Subgroup.mem_bot.mpr
    ((QuotientGroup.eq_one_iff g).mpr ((mem_center_SL2Z_iff g).mpr
      (eq_one_or_neg_one_of_comm_matA_matB hA hB)))

/-- **Introduction Footnote 1**: deduced from `B₃ ⧸ ⟨s²⟩ ≃* PSL(2, ℤ)` and triviality of
`Z(PSL(2, ℤ))`, the center of `BraidGroup 3` is generated by `s² = fullTwist 3`. -/
theorem center_braidGroup3_eq_zpowers_fullTwist :
    Subgroup.center (BraidGroup 3) = Subgroup.zpowers (fullTwist 3) := by
  refine le_antisymm ?_ (Subgroup.zpowers_le.mpr (fullTwist_mem_center 3))
  intro b hb
  let q : BraidGroup 3 →* PSL(2, ℤ) :=
    quotientFullTwistEquivPSL2Z_marin.toMonoidHom.comp
      (QuotientGroup.mk' (Subgroup.zpowers (fullTwist 3)))
  have hsurj : Function.Surjective q :=
    quotientFullTwistEquivPSL2Z_marin.surjective.comp (QuotientGroup.mk'_surjective _)
  have hqb_center : q b ∈ Subgroup.center PSL(2, ℤ) := by
    rw [Subgroup.mem_center_iff]
    intro y
    obtain ⟨x, rfl⟩ := hsurj y
    rw [← map_mul, Subgroup.mem_center_iff.mp hb x, map_mul]
  rw [center_psl2z_eq_bot, Subgroup.mem_bot] at hqb_center
  have hmk : QuotientGroup.mk' (Subgroup.zpowers (fullTwist 3)) b = 1 :=
    quotientFullTwistEquivPSL2Z_marin.injective (hqb_center.trans (map_one _).symm)
  exact (QuotientGroup.eq_one_iff b).mp hmk

/-- The explicit homomorphism `π₀ : SL(2, ℤ) →* B₃ / Z(B₃)` from Section 1's title
(*Le morphisme $SL(2, \mathbb{Z}) \to B_3 / Z$*), obtained by composing the inverse Artin
presentation isomorphism `SL(2, ℤ) ≃* B₃ ⧸ ⟨s⁴⟩` with the canonical projection
`B₃ ⧸ ⟨s⁴⟩ →* B₃ ⧸ Z(B₃)`. -/
noncomputable def sl2zToBraid3ModCenter :
    SL(2, ℤ) →* BraidGroup 3 ⧸ Subgroup.center (BraidGroup 3) :=
  (QuotientGroup.map (Subgroup.zpowers (fullTwist 3 ^ 2)) (Subgroup.center (BraidGroup 3))
      (MonoidHom.id (BraidGroup 3))
      (Subgroup.zpowers_le.mpr (Subgroup.pow_mem _ (fullTwist_mem_center 3) 2))).comp
    quotientFullTwistSqEquivSL2Z.symm.toMonoidHom

/-- Definitional unfolding of `sl2zToBraid3ModCenter`. -/
theorem sl2zToBraid3ModCenter_def :
    sl2zToBraid3ModCenter =
      (QuotientGroup.map (Subgroup.zpowers (fullTwist 3 ^ 2)) (Subgroup.center (BraidGroup 3))
          (MonoidHom.id (BraidGroup 3))
          (Subgroup.zpowers_le.mpr (Subgroup.pow_mem _ (fullTwist_mem_center 3) 2))).comp
        quotientFullTwistSqEquivSL2Z.symm.toMonoidHom := rfl

/-- `sl2zToBraid3ModCenter` sends `matA` to `[sigma 0]`. -/
@[simp, grind =] theorem sl2zToBraid3ModCenter_matA :
    sl2zToBraid3ModCenter matA = QuotientGroup.mk (sigma (0 : Fin (3 - 1))) := by
  simp [sl2zToBraid3ModCenter]

/-- `sl2zToBraid3ModCenter` sends `matB` to `[sigma 1]`. -/
@[simp, grind =] theorem sl2zToBraid3ModCenter_matB :
    sl2zToBraid3ModCenter matB = QuotientGroup.mk (sigma (1 : Fin (3 - 1))) := by
  simp [sl2zToBraid3ModCenter]

/-- `sl2zToBraid3ModCenter` sends `matS` to `[halfTwist 3]`. -/
@[simp, grind =] theorem sl2zToBraid3ModCenter_matS :
    sl2zToBraid3ModCenter matS = QuotientGroup.mk (halfTwist 3) := by
  simp [sl2zToBraid3ModCenter]

/-- `sl2zToBraid3ModCenter` sends `-1` to `1` since `fullTwist 3 ∈ Z(B₃)`. -/
@[simp, grind =] theorem sl2zToBraid3ModCenter_neg_one :
    sl2zToBraid3ModCenter (-1 : SL(2, ℤ)) = 1 := by
  have hneg : quotientFullTwistSqEquivSL2Z.symm (-1 : SL(2, ℤ)) = QuotientGroup.mk (fullTwist 3) :=
    quotientFullTwistSqEquivSL2Z.injective (by simp)
  simp [sl2zToBraid3ModCenter, hneg, QuotientGroup.eq_one_iff, fullTwist_mem_center]

/-- The homomorphism `sl2zToBraid3ModCenter : SL(2, ℤ) →* B₃ / Z(B₃)` is surjective. -/
theorem sl2zToBraid3ModCenter_surjective : Function.Surjective sl2zToBraid3ModCenter := by
  intro x
  obtain ⟨b, rfl⟩ := QuotientGroup.mk_surjective x
  refine ⟨braid3ToSL2Z b, ?_⟩
  have hsymm : quotientFullTwistSqEquivSL2Z.symm (braid3ToSL2Z b) = QuotientGroup.mk b :=
    quotientFullTwistSqEquivSL2Z.injective (by simp)
  simp [sl2zToBraid3ModCenter, hsymm]

/-- The kernel of `sl2zToBraid3ModCenter : SL(2, ℤ) →* B₃ / Z(B₃)` is the center `{±I}` of
`SL(2, ℤ)`. -/
theorem ker_sl2zToBraid3ModCenter : sl2zToBraid3ModCenter.ker = Subgroup.center SL(2, ℤ) := by
  ext g
  obtain ⟨b, rfl⟩ := braid3ToSL2Z_surjective g
  have hsymm : quotientFullTwistSqEquivSL2Z.symm (braid3ToSL2Z b) = QuotientGroup.mk b :=
    quotientFullTwistSqEquivSL2Z.injective (by simp)
  have heval : sl2zToBraid3ModCenter (braid3ToSL2Z b) = QuotientGroup.mk b := by
    simp [sl2zToBraid3ModCenter, hsymm]
  rw [MonoidHom.mem_ker, heval, QuotientGroup.eq_one_iff, center_braidGroup3_eq_zpowers_fullTwist,
    ← ker_proj_braid3ToSL2Z_eq_zpowers_fullTwist, MonoidHom.mem_ker]
  exact QuotientGroup.eq_one_iff _

/-- Induced isomorphism `PSL(2, ℤ) ≃* B₃ / Z(B₃)` from the first isomorphism theorem applied to
`sl2zToBraid3ModCenter`. -/
noncomputable def psl2zEquivBraid3ModCenter :
    PSL(2, ℤ) ≃* BraidGroup 3 ⧸ Subgroup.center (BraidGroup 3) :=
  (QuotientGroup.quotientMulEquivOfEq ker_sl2zToBraid3ModCenter.symm).trans
    (QuotientGroup.quotientKerEquivOfSurjective sl2zToBraid3ModCenter
      sl2zToBraid3ModCenter_surjective)

/-- Definitional unfolding of `psl2zEquivBraid3ModCenter`. -/
theorem psl2zEquivBraid3ModCenter_def :
    psl2zEquivBraid3ModCenter =
      (QuotientGroup.quotientMulEquivOfEq ker_sl2zToBraid3ModCenter.symm).trans
        (QuotientGroup.quotientKerEquivOfSurjective sl2zToBraid3ModCenter
          sl2zToBraid3ModCenter_surjective) := rfl

/-- Evaluation of `psl2zEquivBraid3ModCenter` on `QuotientGroup.mk g`. -/
@[simp, grind =] theorem psl2zEquivBraid3ModCenter_mk (g : SL(2, ℤ)) :
    psl2zEquivBraid3ModCenter (g : PSL(2, ℤ)) = sl2zToBraid3ModCenter g := rfl

end ArtinBraidPresentation

/-! ### 3. Finitely Presented Presentations and Cyclic Abelianizations -/

section PresentationsAndAbelianization

/-- The 2-generator defining relators `{a * b * a * (b * a * b)⁻¹, (a * b * a * b * a * b) ^ 2}` of
`SL(2, ℤ)`. -/
def relsSL2Z : Set (FreeGroup (Fin 2)) :=
  let a : FreeGroup (Fin 2) := FreeGroup.of 0
  let b : FreeGroup (Fin 2) := FreeGroup.of 1
  {a * b * a * (b * a * b)⁻¹, (a * b * a * b * a * b) ^ 2}

/-- Definitional unfolding of `relsSL2Z`. -/
theorem relsSL2Z_def :
    relsSL2Z =
      let a : FreeGroup (Fin 2) := FreeGroup.of 0
      let b : FreeGroup (Fin 2) := FreeGroup.of 1
      {a * b * a * (b * a * b)⁻¹, (a * b * a * b * a * b) ^ 2} := rfl

/-- The 2-generator defining relators `{a * b * a * (b * a * b)⁻¹, a * b * a * b * a * b}` of
`PSL(2, ℤ)`. -/
def relsPSL2Z : Set (FreeGroup (Fin 2)) :=
  let a : FreeGroup (Fin 2) := FreeGroup.of 0
  let b : FreeGroup (Fin 2) := FreeGroup.of 1
  {a * b * a * (b * a * b)⁻¹, a * b * a * b * a * b}

/-- Definitional unfolding of `relsPSL2Z`. -/
theorem relsPSL2Z_def :
    relsPSL2Z =
      let a : FreeGroup (Fin 2) := FreeGroup.of 0
      let b : FreeGroup (Fin 2) := FreeGroup.of 1
      {a * b * a * (b * a * b)⁻¹, a * b * a * b * a * b} := rfl

private lemma fullTwist_three_eq_word :
    fullTwist 3 =
      sigma (0 : Fin (3 - 1)) * sigma 1 * sigma 0 * sigma 1 * sigma 0 * sigma 1 := by
  rw [fullTwist_def, sq, halfTwist_three]
  have hbraid : sigma (0 : Fin (3 - 1)) * sigma 1 * sigma 0 = sigma 1 * sigma 0 * sigma 1 :=
    sigma_braid (Or.inl rfl)
  calc
    sigma (0 : Fin (3 - 1)) * sigma 1 * sigma 0 * (sigma 0 * sigma 1 * sigma 0)
      = sigma (0 : Fin (3 - 1)) * sigma 1 * sigma 0 * (sigma 1 * sigma 0 * sigma 1) := by
          rw [hbraid]
    _ = sigma (0 : Fin (3 - 1)) * sigma 1 * sigma 0 * sigma 1 * sigma 0 * sigma 1 := by
          simp only [mul_assoc]

/-- In any 2-generator `PresentedGroup` containing the braid relator, `of 0 * of 1 * of 0 =
of 1 * of 0 * of 1`. -/
theorem presentedGroup_braid_rel (rels : Set (FreeGroup (Fin 2)))
    (hmem : FreeGroup.of (0 : Fin 2) * FreeGroup.of 1 * FreeGroup.of 0 *
      (FreeGroup.of 1 * FreeGroup.of 0 * FreeGroup.of 1)⁻¹ ∈ rels) :
    @PresentedGroup.of (Fin 2) rels 0 * @PresentedGroup.of (Fin 2) rels 1 *
        @PresentedGroup.of (Fin 2) rels 0 =
      @PresentedGroup.of (Fin 2) rels 1 * @PresentedGroup.of (Fin 2) rels 0 *
        @PresentedGroup.of (Fin 2) rels 1 := by
  apply eq_of_mul_inv_eq_one
  have h1 := PresentedGroup.one_of_mem hmem
  simpa [PresentedGroup.of, map_mul, map_inv] using h1

/-- The generators `matA` and `matB` satisfy the defining relators `relsSL2Z`. -/
theorem presentedSL2Z_rel_proof :
    ∀ r ∈ relsSL2Z, FreeGroup.lift (fun i : Fin 2 ↦ if i = 0 then matA else matB) r = 1 := by
  rintro r (rfl | rfl)
  · simp only [map_mul, map_inv, FreeGroup.lift_apply_of, ↓reduceIte, Fin.one_eq_zero_iff,
      Nat.succ_ne_self]
    rw [matA_braid_matB, mul_inv_cancel]
  · simp only [map_pow, map_mul, FreeGroup.lift_apply_of, ↓reduceIte, Fin.one_eq_zero_iff,
      Nat.succ_ne_self]
    exact matA_mul_matB_pow_six

/-- Group isomorphism `PresentedGroup relsSL2Z ≃* SL(2, ℤ)` presenting `SL(2, ℤ)` on generators
`A, B` with relations `A B A (B A B)⁻¹ = 1` and `(A B A B A B) ^ 2 = 1`. -/
noncomputable def presentedSL2ZEquiv : PresentedGroup relsSL2Z ≃* SL(2, ℤ) :=
  MonoidHom.toMulEquiv
    (PresentedGroup.toGroup
      (f := fun i : Fin 2 ↦ if i = 0 then matA else matB) presentedSL2Z_rel_proof)
    ((QuotientGroup.lift (Subgroup.zpowers (fullTwist 3 ^ 2))
      (liftBraid3 (@PresentedGroup.of (Fin 2) relsSL2Z 0) (@PresentedGroup.of (Fin 2) relsSL2Z 1)
        (presentedGroup_braid_rel relsSL2Z (Or.inl rfl)))
      (by
        rw [Subgroup.zpowers_le, MonoidHom.mem_ker, map_pow, fullTwist_three_eq_word]
        simp only [map_mul, liftBraid3_sigma_zero, liftBraid3_sigma_one]
        have h2 := PresentedGroup.one_of_mem (rels := relsSL2Z) (Or.inr rfl)
        simpa [PresentedGroup.of, map_pow, map_mul] using h2)).comp
      quotientFullTwistSqEquivSL2Z.symm.toMonoidHom)
    (by
      refine PresentedGroup.ext fun i ↦ ?_
      fin_cases i <;> simp [PresentedGroup.toGroup.of])
    (by
      refine MonoidHom.ext fun g ↦ ?_
      let φ : SL(2, ℤ) →* SL(2, ℤ) :=
        (PresentedGroup.toGroup
          (f := fun i : Fin 2 ↦ if i = 0 then matA else matB) presentedSL2Z_rel_proof).comp
          ((QuotientGroup.lift (Subgroup.zpowers (fullTwist 3 ^ 2))
            (liftBraid3 (@PresentedGroup.of (Fin 2) relsSL2Z 0)
              (@PresentedGroup.of (Fin 2) relsSL2Z 1)
              (presentedGroup_braid_rel relsSL2Z (Or.inl rfl)))
            (by
              rw [Subgroup.zpowers_le, MonoidHom.mem_ker, map_pow, fullTwist_three_eq_word]
              simp only [map_mul, liftBraid3_sigma_zero, liftBraid3_sigma_one]
              have h2 := PresentedGroup.one_of_mem (rels := relsSL2Z) (Or.inr rfl)
              simpa [PresentedGroup.of, map_pow, map_mul] using h2)).comp
            quotientFullTwistSqEquivSL2Z.symm.toMonoidHom)
      obtain ⟨q, rfl⟩ := quotientFullTwistSqEquivSL2Z.surjective g
      obtain ⟨b, rfl⟩ := QuotientGroup.mk_surjective q
      change φ (quotientFullTwistSqEquivSL2Z (QuotientGroup.mk b)) =
        quotientFullTwistSqEquivSL2Z (QuotientGroup.mk b)
      induction b using sigma_induction_on with
      | sigma i =>
        fin_cases i <;> simp [φ, PresentedGroup.toGroup.of]
      | one => simp
      | mul x y hx hy =>
        rw [QuotientGroup.mk_mul, map_mul, map_mul, hx, hy]
      | inv x hx =>
        rw [QuotientGroup.mk_inv, map_inv, map_inv, hx])

/-- Definitional unfolding of `presentedSL2ZEquiv.toMonoidHom`. -/
theorem presentedSL2ZEquiv_def :
    presentedSL2ZEquiv.toMonoidHom =
      PresentedGroup.toGroup
        (f := fun i : Fin 2 ↦ if i = 0 then matA else matB) presentedSL2Z_rel_proof := rfl

/-- `presentedSL2ZEquiv` sends the first generator to `matA`. -/
@[simp, grind =] theorem presentedSL2ZEquiv_of_zero :
    presentedSL2ZEquiv (PresentedGroup.of (0 : Fin 2)) = matA := by
  simp [presentedSL2ZEquiv, PresentedGroup.toGroup.of]

/-- `presentedSL2ZEquiv` sends the second generator to `matB`. -/
@[simp, grind =] theorem presentedSL2ZEquiv_of_one :
    presentedSL2ZEquiv (PresentedGroup.of (1 : Fin 2)) = matB := by
  simp [presentedSL2ZEquiv, PresentedGroup.toGroup.of]

/-- `presentedSL2ZEquiv.symm` sends `matA` to the first generator. -/
@[simp, grind =] theorem presentedSL2ZEquiv_symm_matA :
    presentedSL2ZEquiv.symm matA = PresentedGroup.of (0 : Fin 2) :=
  presentedSL2ZEquiv.injective (by simp)

/-- `presentedSL2ZEquiv.symm` sends `matB` to the second generator. -/
@[simp, grind =] theorem presentedSL2ZEquiv_symm_matB :
    presentedSL2ZEquiv.symm matB = PresentedGroup.of (1 : Fin 2) :=
  presentedSL2ZEquiv.injective (by simp)

/-- The projective generators `(matA : PSL(2, ℤ))` and `(matB : PSL(2, ℤ))` satisfy the
defining relators `relsPSL2Z`. -/
theorem presentedPSL2Z_rel_proof :
    ∀ r ∈ relsPSL2Z,
      FreeGroup.lift (fun i : Fin 2 ↦ if i = 0 then (matA : PSL(2, ℤ)) else matB) r = 1 := by
  rintro r (rfl | rfl)
  · simp only [map_mul, map_inv, FreeGroup.lift_apply_of, ↓reduceIte, Fin.one_eq_zero_iff,
      Nat.succ_ne_self]
    rw [← QuotientGroup.mk_mul, ← QuotientGroup.mk_mul, ← QuotientGroup.mk_mul,
      ← QuotientGroup.mk_mul, matA_braid_matB, mul_inv_cancel]
  · simp only [map_mul, FreeGroup.lift_apply_of, ↓reduceIte, Fin.one_eq_zero_iff,
      Nat.succ_ne_self]
    rw [← QuotientGroup.mk_mul, ← QuotientGroup.mk_mul, ← QuotientGroup.mk_mul,
      ← QuotientGroup.mk_mul, ← QuotientGroup.mk_mul, matA_mul_matB_six_eq_neg_one,
      QuotientGroup.eq_one_iff, mem_center_SL2Z_iff]
    exact Or.inr rfl

/-- Group isomorphism `PresentedGroup relsPSL2Z ≃* PSL(2, ℤ)` presenting `PSL(2, ℤ)` on generators
`A, B` with relations `A B A (B A B)⁻¹ = 1` and `A B A B A B = 1`. -/
noncomputable def presentedPSL2ZEquiv : PresentedGroup relsPSL2Z ≃* PSL(2, ℤ) :=
  MonoidHom.toMulEquiv
    (PresentedGroup.toGroup
      (f := fun i : Fin 2 ↦ if i = 0 then (matA : PSL(2, ℤ)) else matB)
      presentedPSL2Z_rel_proof)
    ((QuotientGroup.lift (Subgroup.zpowers (fullTwist 3))
      (liftBraid3 (@PresentedGroup.of (Fin 2) relsPSL2Z 0) (@PresentedGroup.of (Fin 2) relsPSL2Z 1)
        (presentedGroup_braid_rel relsPSL2Z (Or.inl rfl)))
      (by
        rw [Subgroup.zpowers_le, MonoidHom.mem_ker, fullTwist_three_eq_word]
        simp only [map_mul, liftBraid3_sigma_zero, liftBraid3_sigma_one]
        have h2 := PresentedGroup.one_of_mem (rels := relsPSL2Z) (Or.inr rfl)
        simpa [PresentedGroup.of, map_mul] using h2)).comp
      quotientFullTwistEquivPSL2Z_marin.symm.toMonoidHom)
    (by
      refine PresentedGroup.ext fun i ↦ ?_
      fin_cases i
      · have hsymm : quotientFullTwistEquivPSL2Z_marin.symm (matA : PSL(2, ℤ)) =
            QuotientGroup.mk (sigma (0 : Fin (3 - 1))) :=
          quotientFullTwistEquivPSL2Z_marin.injective (by simp)
        simp [PresentedGroup.toGroup.of, hsymm]
      · have hsymm : quotientFullTwistEquivPSL2Z_marin.symm (matB : PSL(2, ℤ)) =
            QuotientGroup.mk (sigma (1 : Fin (3 - 1))) :=
          quotientFullTwistEquivPSL2Z_marin.injective (by simp)
        simp [PresentedGroup.toGroup.of, hsymm])
    (by
      refine MonoidHom.ext fun γ ↦ ?_
      have h0 : quotientFullTwistEquivPSL2Z_marin.symm (matA : PSL(2, ℤ)) =
          QuotientGroup.mk (sigma (0 : Fin (3 - 1))) :=
        quotientFullTwistEquivPSL2Z_marin.injective (by simp)
      have h1 : quotientFullTwistEquivPSL2Z_marin.symm (matB : PSL(2, ℤ)) =
          QuotientGroup.mk (sigma (1 : Fin (3 - 1))) :=
        quotientFullTwistEquivPSL2Z_marin.injective (by simp)
      let φ : PSL(2, ℤ) →* PSL(2, ℤ) :=
        (PresentedGroup.toGroup
          (f := fun i : Fin 2 ↦ if i = 0 then (matA : PSL(2, ℤ)) else matB)
          presentedPSL2Z_rel_proof).comp
          ((QuotientGroup.lift (Subgroup.zpowers (fullTwist 3))
            (liftBraid3 (@PresentedGroup.of (Fin 2) relsPSL2Z 0)
              (@PresentedGroup.of (Fin 2) relsPSL2Z 1)
              (presentedGroup_braid_rel relsPSL2Z (Or.inl rfl)))
            (by
              rw [Subgroup.zpowers_le, MonoidHom.mem_ker, fullTwist_three_eq_word]
              simp only [map_mul, liftBraid3_sigma_zero, liftBraid3_sigma_one]
              have h2 := PresentedGroup.one_of_mem (rels := relsPSL2Z) (Or.inr rfl)
              simpa [PresentedGroup.of, map_mul] using h2)).comp
            quotientFullTwistEquivPSL2Z_marin.symm.toMonoidHom)
      obtain ⟨q, rfl⟩ := quotientFullTwistEquivPSL2Z_marin.surjective γ
      obtain ⟨b, rfl⟩ := QuotientGroup.mk_surjective q
      change φ (quotientFullTwistEquivPSL2Z_marin (QuotientGroup.mk b)) =
        quotientFullTwistEquivPSL2Z_marin (QuotientGroup.mk b)
      induction b using sigma_induction_on with
      | sigma i =>
        fin_cases i
        · simp [φ, PresentedGroup.toGroup.of, h0]
        · simp [φ, PresentedGroup.toGroup.of, h1]
      | one => simp
      | mul x y hx hy =>
        rw [QuotientGroup.mk_mul, map_mul, map_mul, hx, hy]
      | inv x hx =>
        rw [QuotientGroup.mk_inv, map_inv, map_inv, hx])

/-- Definitional unfolding of `presentedPSL2ZEquiv.toMonoidHom`. -/
theorem presentedPSL2ZEquiv_def :
    presentedPSL2ZEquiv.toMonoidHom =
      PresentedGroup.toGroup
        (f := fun i : Fin 2 ↦ if i = 0 then (matA : PSL(2, ℤ)) else matB)
        presentedPSL2Z_rel_proof := rfl

/-- `presentedPSL2ZEquiv` sends the first generator to `(matA : PSL(2, ℤ))`. -/
@[simp, grind =] theorem presentedPSL2ZEquiv_of_zero :
    presentedPSL2ZEquiv (PresentedGroup.of (0 : Fin 2)) = (matA : PSL(2, ℤ)) := by
  simp [presentedPSL2ZEquiv, PresentedGroup.toGroup.of]

/-- `presentedPSL2ZEquiv` sends the second generator to `(matB : PSL(2, ℤ))`. -/
@[simp, grind =] theorem presentedPSL2ZEquiv_of_one :
    presentedPSL2ZEquiv (PresentedGroup.of (1 : Fin 2)) = (matB : PSL(2, ℤ)) := by
  simp [presentedPSL2ZEquiv, PresentedGroup.toGroup.of]

/-- `presentedPSL2ZEquiv.symm` sends `(matA : PSL(2, ℤ))` to the first generator. -/
@[simp, grind =] theorem presentedPSL2ZEquiv_symm_matA :
    presentedPSL2ZEquiv.symm (matA : PSL(2, ℤ)) = PresentedGroup.of (0 : Fin 2) :=
  presentedPSL2ZEquiv.injective (by simp)

/-- `presentedPSL2ZEquiv.symm` sends `(matB : PSL(2, ℤ))` to the second generator. -/
@[simp, grind =] theorem presentedPSL2ZEquiv_symm_matB :
    presentedPSL2ZEquiv.symm (matB : PSL(2, ℤ)) = PresentedGroup.of (1 : Fin 2) :=
  presentedPSL2ZEquiv.injective (by simp)

/-- In `Abelianization SL(2, ℤ)`, the classes of `matA` and `matB` coincide. -/
theorem abel_of_matA_eq_of_matB :
    Group.Abelianization.of matA = Group.Abelianization.of matB := by
  have h := congrArg Group.Abelianization.of matA_braid_matB
  simp only [map_mul] at h
  have hL :
      Group.Abelianization.of matA * Group.Abelianization.of matB *
          Group.Abelianization.of matA =
        Group.Abelianization.of matA *
          (Group.Abelianization.of matA * Group.Abelianization.of matB) := by
    rw [mul_assoc (Group.Abelianization.of matA), mul_comm (Group.Abelianization.of matB),
      ← mul_assoc]
  have hR :
      Group.Abelianization.of matB * Group.Abelianization.of matA *
          Group.Abelianization.of matB =
        Group.Abelianization.of matA *
          (Group.Abelianization.of matB * Group.Abelianization.of matB) := by
    rw [mul_comm (Group.Abelianization.of matB) (Group.Abelianization.of matA), mul_assoc]
  rw [hL, hR] at h
  exact mul_right_cancel (mul_left_cancel h)

private lemma pow_six_eq {G : Type*} [Monoid G] (x : G) :
    x ^ 6 = x * x * x * x * x * x := by
  rw [pow_succ, pow_succ, pow_succ, pow_succ, pow_succ, pow_one]

private lemma pow_twelve_eq {G : Type*} [Monoid G] (x : G) :
    x ^ 12 = (x * x * x * x * x * x) ^ 2 := by
  have h12 : (12 : ℕ) = 6 * 2 := rfl
  rw [h12, pow_mul, pow_six_eq]

/-- In `Abelianization SL(2, ℤ)`, the class of `matA` satisfies `[matA] ^ 12 = 1`. -/
theorem abel_of_matA_pow_twelve :
    (Group.Abelianization.of matA) ^ 12 = 1 := by
  have h := congrArg Group.Abelianization.of matA_mul_matB_pow_six
  simp only [map_pow, map_mul, map_one, ← abel_of_matA_eq_of_matB] at h
  exact (pow_twelve_eq _).trans h

/-- Cyclic homomorphism `Multiplicative (ZMod n) →* H` generated by an element `x` with
`x ^ n = 1`. -/
def zmodCyclicHom {n : ℕ} [NeZero n] {H : Type*} [Group H]
    (x : H) (hxn : x ^ n = 1) : Multiplicative (ZMod n) →* H where
  toFun k := x ^ (Multiplicative.toAdd k).val
  map_one' := by simp
  map_mul' a b := by
    simp only [toAdd_mul, ZMod.val_add]
    have hmod : ∀ m : ℕ, x ^ (m % n) = x ^ m := fun m ↦ by
      conv_rhs => rw [← Nat.mod_add_div m n]
      rw [pow_add, pow_mul, hxn, one_pow, mul_one]
    rw [hmod, pow_add]

/-- Sending both generators to `Multiplicative.ofAdd (1 : ZMod 12)` kills `relsSL2Z`. -/
theorem abelSL2Z_rel_proof :
    ∀ r ∈ relsSL2Z, FreeGroup.lift (fun _ : Fin 2 ↦ Multiplicative.ofAdd (1 : ZMod 12)) r = 1 := by
  rintro r (rfl | rfl)
  · simp
  · simp only [map_pow, map_mul, FreeGroup.lift_apply_of]
    decide

/-- Group isomorphism `Abelianization SL(2, ℤ) ≃* Multiplicative (ZMod 12)` sending
`Abelianization.of matA` and `Abelianization.of matB` to `Multiplicative.ofAdd 1`. -/
noncomputable def abelianizationSL2ZEquiv :
    Group.Abelianization SL(2, ℤ) ≃* Multiplicative (ZMod 12) :=
  MonoidHom.toMulEquiv
    (Group.Abelianization.lift <|
      (PresentedGroup.toGroup (f := fun _ : Fin 2 ↦ Multiplicative.ofAdd (1 : ZMod 12))
        abelSL2Z_rel_proof).comp presentedSL2ZEquiv.symm.toMonoidHom)
    (zmodCyclicHom (Group.Abelianization.of matA) abel_of_matA_pow_twelve)
    (by
      have hA :
          (PresentedGroup.toGroup (f := fun _ : Fin 2 ↦ Multiplicative.ofAdd (1 : ZMod 12))
            abelSL2Z_rel_proof).comp presentedSL2ZEquiv.symm.toMonoidHom matA =
          Multiplicative.ofAdd (1 : ZMod 12) := by
        rw [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, presentedSL2ZEquiv_symm_matA,
          PresentedGroup.toGroup.of]
      have hB :
          (PresentedGroup.toGroup (f := fun _ : Fin 2 ↦ Multiplicative.ofAdd (1 : ZMod 12))
            abelSL2Z_rel_proof).comp presentedSL2ZEquiv.symm.toMonoidHom matB =
          Multiplicative.ofAdd (1 : ZMod 12) := by
        rw [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, presentedSL2ZEquiv_symm_matB,
          PresentedGroup.toGroup.of]
      have hval : (1 : ZMod 12).val = 1 := rfl
      refine Group.Abelianization.hom_ext _ _ (MonoidHom.ext fun g ↦ ?_)
      obtain ⟨x, rfl⟩ := presentedSL2ZEquiv.surjective g
      let H : Subgroup (PresentedGroup relsSL2Z) :=
        MonoidHom.eqLocus
          ((zmodCyclicHom (Group.Abelianization.of matA) abel_of_matA_pow_twelve).comp
            ((Group.Abelianization.lift <|
              (PresentedGroup.toGroup (f := fun _ : Fin 2 ↦ Multiplicative.ofAdd (1 : ZMod 12))
                abelSL2Z_rel_proof).comp presentedSL2ZEquiv.symm.toMonoidHom).comp
              (Group.Abelianization.of.comp presentedSL2ZEquiv.toMonoidHom)))
          (Group.Abelianization.of.comp presentedSL2ZEquiv.toMonoidHom)
      suffices x ∈ H from this
      refine PresentedGroup.generated_by relsSL2Z H (fun i ↦ ?_) x
      fin_cases i
      · change zmodCyclicHom (Group.Abelianization.of matA) abel_of_matA_pow_twelve
            (Group.Abelianization.lift _
              (Group.Abelianization.of (presentedSL2ZEquiv (PresentedGroup.of 0)))) =
          Group.Abelianization.of (presentedSL2ZEquiv (PresentedGroup.of 0))
        rw [presentedSL2ZEquiv_of_zero, Group.Abelianization.lift_apply_of, hA]
        simp [zmodCyclicHom, hval]
      · change zmodCyclicHom (Group.Abelianization.of matA) abel_of_matA_pow_twelve
            (Group.Abelianization.lift _
              (Group.Abelianization.of (presentedSL2ZEquiv (PresentedGroup.of 1)))) =
          Group.Abelianization.of (presentedSL2ZEquiv (PresentedGroup.of 1))
        rw [presentedSL2ZEquiv_of_one, Group.Abelianization.lift_apply_of, hB]
        simp [zmodCyclicHom, hval, abel_of_matA_eq_of_matB])
    (by
      ext k
      have hA :
          (PresentedGroup.toGroup (f := fun _ : Fin 2 ↦ Multiplicative.ofAdd (1 : ZMod 12))
            abelSL2Z_rel_proof).comp presentedSL2ZEquiv.symm.toMonoidHom matA =
          Multiplicative.ofAdd (1 : ZMod 12) := by
        rw [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, presentedSL2ZEquiv_symm_matA,
          PresentedGroup.toGroup.of]
      have hk : (((Multiplicative.toAdd k).val : ℕ) : ZMod 12) = Multiplicative.toAdd k :=
        ZMod.natCast_zmod_val (Multiplicative.toAdd k)
      change Group.Abelianization.lift
        ((PresentedGroup.toGroup (f := fun _ : Fin 2 ↦ Multiplicative.ofAdd (1 : ZMod 12))
          abelSL2Z_rel_proof).comp presentedSL2ZEquiv.symm.toMonoidHom)
        ((Group.Abelianization.of matA) ^ (Multiplicative.toAdd k).val) = k
      rw [map_pow, Group.Abelianization.lift_apply_of, hA, ← ofAdd_nsmul, nsmul_eq_mul, mul_one, hk]
      rfl)

/-- Definitional unfolding of `abelianizationSL2ZEquiv.toMonoidHom`. -/
theorem abelianizationSL2ZEquiv_def :
    abelianizationSL2ZEquiv.toMonoidHom =
      Group.Abelianization.lift
        ((PresentedGroup.toGroup (f := fun _ : Fin 2 ↦ Multiplicative.ofAdd (1 : ZMod 12))
          abelSL2Z_rel_proof).comp presentedSL2ZEquiv.symm.toMonoidHom) := rfl

/-- `abelianizationSL2ZEquiv` maps `[matA]` to `Multiplicative.ofAdd 1`. -/
@[simp, grind =] theorem abelianizationSL2ZEquiv_of_matA :
    abelianizationSL2ZEquiv (Group.Abelianization.of matA) =
      Multiplicative.ofAdd (1 : ZMod 12) := by
  simp [abelianizationSL2ZEquiv, PresentedGroup.toGroup.of]

/-- `abelianizationSL2ZEquiv` maps `[matB]` to `Multiplicative.ofAdd 1`. -/
@[simp, grind =] theorem abelianizationSL2ZEquiv_of_matB :
    abelianizationSL2ZEquiv (Group.Abelianization.of matB) =
      Multiplicative.ofAdd (1 : ZMod 12) := by
  simp [abelianizationSL2ZEquiv, PresentedGroup.toGroup.of]

/-- `abelianizationSL2ZEquiv.symm` maps `Multiplicative.ofAdd k` to `[matA] ^ k.val`. -/
@[simp, grind =] theorem abelianizationSL2ZEquiv_symm_ofAdd (k : ZMod 12) :
    abelianizationSL2ZEquiv.symm (Multiplicative.ofAdd k) =
      (Group.Abelianization.of matA) ^ k.val := by
  simp [abelianizationSL2ZEquiv, zmodCyclicHom]

/-- The abelianization of `SL(2, ℤ)` has cardinality `12`. -/
theorem card_abelianization_SL2Z : Nat.card (Group.Abelianization SL(2, ℤ)) = 12 :=
  (Nat.card_congr abelianizationSL2ZEquiv.toEquiv).trans (by simp)

/-- In `Abelianization PSL(2, ℤ)`, the classes of `(matA : PSL(2, ℤ))` and `(matB : PSL(2, ℤ))`
coincide. -/
theorem abel_of_coe_matA_eq_of_coe_matB :
    Group.Abelianization.of (matA : PSL(2, ℤ)) = Group.Abelianization.of (matB : PSL(2, ℤ)) := by
  have hbraid : (matA : PSL(2, ℤ)) * matB * matA = matB * matA * matB := by
    rw [← QuotientGroup.mk_mul, ← QuotientGroup.mk_mul, ← QuotientGroup.mk_mul,
      ← QuotientGroup.mk_mul, matA_braid_matB]
  have h := congrArg Group.Abelianization.of hbraid
  simp only [map_mul] at h
  have hL : Group.Abelianization.of (matA : PSL(2, ℤ)) * Group.Abelianization.of (matB : PSL(2,
    ℤ)) *
        Group.Abelianization.of (matA : PSL(2, ℤ)) =
      Group.Abelianization.of (matA : PSL(2, ℤ)) *
        (Group.Abelianization.of (matA : PSL(2, ℤ)) * Group.Abelianization.of (matB : PSL(2,
          ℤ))) := by
    rw [mul_assoc (Group.Abelianization.of (matA : PSL(2, ℤ))),
      mul_comm (Group.Abelianization.of (matB : PSL(2, ℤ))), ← mul_assoc]
  have hR : Group.Abelianization.of (matB : PSL(2, ℤ)) * Group.Abelianization.of (matA : PSL(2,
    ℤ)) *
        Group.Abelianization.of (matB : PSL(2, ℤ)) =
      Group.Abelianization.of (matA : PSL(2, ℤ)) *
        (Group.Abelianization.of (matB : PSL(2, ℤ)) * Group.Abelianization.of (matB : PSL(2,
          ℤ))) := by
    rw [mul_comm (Group.Abelianization.of (matB : PSL(2,
      ℤ))) (Group.Abelianization.of (matA : PSL(2, ℤ))),
      mul_assoc]
  rw [hL, hR] at h
  exact mul_right_cancel (mul_left_cancel h)

/-- In `Abelianization PSL(2, ℤ)`, the class of `(matA : PSL(2, ℤ))` satisfies
`[matA] ^ 6 = 1`. -/
theorem abel_of_coe_matA_pow_six :
    (Group.Abelianization.of (matA : PSL(2, ℤ))) ^ 6 = 1 := by
  have hsix : (matA : PSL(2, ℤ)) * matB * matA * matB * matA * matB = 1 := by
    rw [← QuotientGroup.mk_mul, ← QuotientGroup.mk_mul, ← QuotientGroup.mk_mul,
      ← QuotientGroup.mk_mul, ← QuotientGroup.mk_mul, matA_mul_matB_six_eq_neg_one,
      QuotientGroup.eq_one_iff, mem_center_SL2Z_iff]
    exact Or.inr rfl
  have h := congrArg Group.Abelianization.of hsix
  simp only [map_mul, map_one, ← abel_of_coe_matA_eq_of_coe_matB] at h
  exact (pow_six_eq _).trans h

/-- Sending both generators to `Multiplicative.ofAdd (1 : ZMod 6)` kills `relsPSL2Z`. -/
theorem abelPSL2Z_rel_proof :
    ∀ r ∈ relsPSL2Z, FreeGroup.lift (fun _ : Fin 2 ↦ Multiplicative.ofAdd (1 : ZMod 6)) r = 1 := by
  rintro r (rfl | rfl)
  · simp
  · simp only [map_mul, FreeGroup.lift_apply_of]
    decide

/-- Group isomorphism `Abelianization PSL(2, ℤ) ≃* Multiplicative (ZMod 6)` sending
`Abelianization.of (matA : PSL(2, ℤ))` and `Abelianization.of (matB : PSL(2, ℤ))` to
`Multiplicative.ofAdd 1`. -/
noncomputable def abelianizationPSL2ZEquiv :
    Group.Abelianization PSL(2, ℤ) ≃* Multiplicative (ZMod 6) :=
  MonoidHom.toMulEquiv
    (Group.Abelianization.lift <|
      (PresentedGroup.toGroup (f := fun _ : Fin 2 ↦ Multiplicative.ofAdd (1 : ZMod 6))
        abelPSL2Z_rel_proof).comp presentedPSL2ZEquiv.symm.toMonoidHom)
    (zmodCyclicHom (Group.Abelianization.of (matA : PSL(2, ℤ))) abel_of_coe_matA_pow_six)
    (by
      have hA :
          (PresentedGroup.toGroup (f := fun _ : Fin 2 ↦ Multiplicative.ofAdd (1 : ZMod 6))
            abelPSL2Z_rel_proof).comp presentedPSL2ZEquiv.symm.toMonoidHom (matA : PSL(2, ℤ)) =
          Multiplicative.ofAdd (1 : ZMod 6) := by
        rw [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, presentedPSL2ZEquiv_symm_matA,
          PresentedGroup.toGroup.of]
      have hB :
          (PresentedGroup.toGroup (f := fun _ : Fin 2 ↦ Multiplicative.ofAdd (1 : ZMod 6))
            abelPSL2Z_rel_proof).comp presentedPSL2ZEquiv.symm.toMonoidHom (matB : PSL(2, ℤ)) =
          Multiplicative.ofAdd (1 : ZMod 6) := by
        rw [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, presentedPSL2ZEquiv_symm_matB,
          PresentedGroup.toGroup.of]
      have hval : (1 : ZMod 6).val = 1 := rfl
      refine Group.Abelianization.hom_ext _ _ (MonoidHom.ext fun γ ↦ ?_)
      obtain ⟨x, rfl⟩ := presentedPSL2ZEquiv.surjective γ
      let H : Subgroup (PresentedGroup relsPSL2Z) :=
        MonoidHom.eqLocus
          ((zmodCyclicHom (Group.Abelianization.of (matA : PSL(2,
            ℤ))) abel_of_coe_matA_pow_six).comp
            ((Group.Abelianization.lift <|
              (PresentedGroup.toGroup (f := fun _ : Fin 2 ↦ Multiplicative.ofAdd (1 : ZMod 6))
                abelPSL2Z_rel_proof).comp presentedPSL2ZEquiv.symm.toMonoidHom).comp
              (Group.Abelianization.of.comp presentedPSL2ZEquiv.toMonoidHom)))
          (Group.Abelianization.of.comp presentedPSL2ZEquiv.toMonoidHom)
      suffices x ∈ H from this
      refine PresentedGroup.generated_by relsPSL2Z H (fun i ↦ ?_) x
      fin_cases i
      · change zmodCyclicHom (Group.Abelianization.of (matA : PSL(2, ℤ)))
            abel_of_coe_matA_pow_six
            (Group.Abelianization.lift _
              (Group.Abelianization.of (presentedPSL2ZEquiv (PresentedGroup.of 0)))) =
          Group.Abelianization.of (presentedPSL2ZEquiv (PresentedGroup.of 0))
        rw [presentedPSL2ZEquiv_of_zero, Group.Abelianization.lift_apply_of, hA]
        simp [zmodCyclicHom, hval]
      · change zmodCyclicHom (Group.Abelianization.of (matA : PSL(2, ℤ)))
            abel_of_coe_matA_pow_six
            (Group.Abelianization.lift _
              (Group.Abelianization.of (presentedPSL2ZEquiv (PresentedGroup.of 1)))) =
          Group.Abelianization.of (presentedPSL2ZEquiv (PresentedGroup.of 1))
        rw [presentedPSL2ZEquiv_of_one, Group.Abelianization.lift_apply_of, hB]
        simp [zmodCyclicHom, hval, abel_of_coe_matA_eq_of_coe_matB])
    (by
      ext k
      have hA :
          (PresentedGroup.toGroup (f := fun _ : Fin 2 ↦ Multiplicative.ofAdd (1 : ZMod 6))
            abelPSL2Z_rel_proof).comp presentedPSL2ZEquiv.symm.toMonoidHom (matA : PSL(2, ℤ)) =
          Multiplicative.ofAdd (1 : ZMod 6) := by
        rw [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, presentedPSL2ZEquiv_symm_matA,
          PresentedGroup.toGroup.of]
      have hk : (((Multiplicative.toAdd k).val : ℕ) : ZMod 6) = Multiplicative.toAdd k :=
        ZMod.natCast_zmod_val (Multiplicative.toAdd k)
      change Group.Abelianization.lift
        ((PresentedGroup.toGroup (f := fun _ : Fin 2 ↦ Multiplicative.ofAdd (1 : ZMod 6))
          abelPSL2Z_rel_proof).comp presentedPSL2ZEquiv.symm.toMonoidHom)
        ((Group.Abelianization.of (matA : PSL(2, ℤ))) ^ (Multiplicative.toAdd k).val) = k
      rw [map_pow, Group.Abelianization.lift_apply_of, hA, ← ofAdd_nsmul, nsmul_eq_mul, mul_one, hk]
      rfl)

/-- Definitional unfolding of `abelianizationPSL2ZEquiv.toMonoidHom`. -/
theorem abelianizationPSL2ZEquiv_def :
    abelianizationPSL2ZEquiv.toMonoidHom =
      Group.Abelianization.lift
        ((PresentedGroup.toGroup (f := fun _ : Fin 2 ↦ Multiplicative.ofAdd (1 : ZMod 6))
          abelPSL2Z_rel_proof).comp presentedPSL2ZEquiv.symm.toMonoidHom) := rfl

/-- `abelianizationPSL2ZEquiv` maps `[matA]` to `Multiplicative.ofAdd 1`. -/
@[simp, grind =] theorem abelianizationPSL2ZEquiv_of_matA :
    abelianizationPSL2ZEquiv (Group.Abelianization.of (matA : PSL(2, ℤ))) =
      Multiplicative.ofAdd (1 : ZMod 6) := by
  simp [abelianizationPSL2ZEquiv, PresentedGroup.toGroup.of]

/-- `abelianizationPSL2ZEquiv` maps `[matB]` to `Multiplicative.ofAdd 1`. -/
@[simp, grind =] theorem abelianizationPSL2ZEquiv_of_matB :
    abelianizationPSL2ZEquiv (Group.Abelianization.of (matB : PSL(2, ℤ))) =
      Multiplicative.ofAdd (1 : ZMod 6) := by
  simp [abelianizationPSL2ZEquiv, PresentedGroup.toGroup.of]

/-- `abelianizationPSL2ZEquiv.symm` maps `Multiplicative.ofAdd k` to `[matA] ^ k.val`. -/
@[simp, grind =] theorem abelianizationPSL2ZEquiv_symm_ofAdd (k : ZMod 6) :
    abelianizationPSL2ZEquiv.symm (Multiplicative.ofAdd k) =
      (Group.Abelianization.of (matA : PSL(2, ℤ))) ^ k.val := by
  simp [abelianizationPSL2ZEquiv, zmodCyclicHom]

/-- The abelianization of `PSL(2, ℤ)` has cardinality `6`. -/
theorem card_abelianization_PSL2Z : Nat.card (Group.Abelianization PSL(2, ℤ)) = 6 :=
  (Nat.card_congr abelianizationPSL2ZEquiv.toEquiv).trans (by simp)

end PresentationsAndAbelianization

end Papers.arxiv_2506_19371
