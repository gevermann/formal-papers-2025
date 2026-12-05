module

/- Source paper attribution (adapted work):
   Adapted from: Mustafa Topkara and A. Muhammed Uludağ,
   "Equivariant Modular Functions and Quantizations of Continued Fractions",
   arXiv:2509.06036 (v1), https://arxiv.org/abs/2509.06036.
   Copyright (c) 2025 Mustafa Topkara and A. Muhammed Uludağ, licensed under
   CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/,
   https://creativecommons.org/licenses/by/4.0/legalcode), provided without
   warranties (CC BY 4.0 Section 5). Modifications: AI-generated Lean 4
   formalization adapted from the preprint; no endorsement by the original
   authors is implied.
-/

public import Papers.arxiv_2509_06036.QuantizationAlgebra

/-!
# Quantization Representations of `PSL(2, ℤ)` and `PGL(2, ℤ)`

Construction and algebraic properties of the Morier-Genoud–Ovsienko quantization representation
`Ψ` and the Topkara–Uludağ conjugate quantization representations `Ψ^±` of `PSL(2, ℤ)` and
`PGL(2, ℤ)` in `PGL(2, RatFunc ℂ)`, together with their rational (`RatFunc ℚ`) and
Laurent-polynomial (`LaurentPolynomial ℤ` and `LaurentPolynomial Complex.eisensteinSubring`) lifts
and explicit upper-triangular inner conjugators (`arXiv:2509.06036v1`, Sections 2 & 3.2).

## Main declarations

* `ModularGroup.quantT`, `ModularGroup.quantS`, `ModularGroup.quantL`, `ModularGroup.quantV`,
  `ModularGroup.quantU`, `ModularGroup.quantK`: Morier-Genoud–Ovsienko quantized generators in
  `PGL(2, RatFunc ℂ)`, their group relations, and Möbius actions on `OnePoint (RatFunc ℂ)`.
* `ModularGroup.mgoPSLRep`, `ModularGroup.mgoPGLRep`, `ModularGroup.mgoPSLRepRat`,
  `ModularGroup.mgoPGLRepRat`, `ModularGroup.mgoPSLRepLaurent`: Morier-Genoud–Ovsienko
  representations over `RatFunc ℂ`, `RatFunc ℚ`, and `LaurentPolynomial ℤ`, with scalar-extension
  compatibilities `ModularGroup.map_mgoPSLRepRat`, `ModularGroup.map_mgoPGLRepRat`,
  `ModularGroup.map_mgoPSLRepLaurent_rat`, and `ModularGroup.map_mgoPSLRepLaurent`.
* `ModularGroup.quantSPlus`, `ModularGroup.quantSMinus`, `ModularGroup.quantLPlus`,
  `ModularGroup.quantLMinus`, `ModularGroup.quantVPlus`, `ModularGroup.quantVMinus`,
  `ModularGroup.quantUPlus`, `ModularGroup.quantUMinus`, `ModularGroup.quantKPlus`,
  `ModularGroup.quantKMinus`: sixth-root-of-unity conjugate quantized generators in
  `PGL(2, RatFunc ℂ)`, including the factored form `ModularGroup.quantUPlus_eq_mkFinTwo_factored`,
  sign-typo disproof `ModularGroup.quantUPlus_ne_mkFinTwo_sub`, and cleared-denominator form
  `ModularGroup.quantKPlus_eq_mkFinTwo_cleared`.
* `ModularGroup.conjPSLRepPlus`, `ModularGroup.conjPSLRepMinus`, `ModularGroup.conjPGLRepPlus`,
  `ModularGroup.conjPGLRepMinus`, `ModularGroup.conjPSLRepPlusLaurent`,
  `ModularGroup.conjPSLRepMinusLaurent`: conjugate representations over `RatFunc ℂ` and
  `LaurentPolynomial Complex.eisensteinSubring`, intertwined with `mgoPGLRep` and `mgoPSLRep` by
  `ModularGroup.conjNPlus` and `ModularGroup.conjNMinus`.

## Source correspondence

* `arXiv:2509.06036v1`, Section 2 (lines 218–642, 652–761): quantized generators, Morier-Genoud–
  Ovsienko representation `Ψ`, conjugate representations `Ψ^±`, Laurent-polynomial lifts over
  `ℤ[q, 1/q]` and `ℤ[ω][q, 1/q]`, and Table 1 matrix formulas.
* `arXiv:2509.06036v1`, Section 3.2, Eq. (`\label{topkarapgl}`, lines 1099–1102): factored `(1, 0)`
  entry of `quantUPlus`/`quantUMinus` and cleared-denominator form of `quantKPlus`/`quantKMinus`.
-/

public section

open OnePoint
open Matrix.ProjectiveSpecialLinearGroup (toPGL)
open scoped MatrixGroups

namespace Papers.arxiv_2509_06036

open Papers.arxiv_2509_06036.Matrix.ProjGenLinGroup (mkFinTwo mkFinTwo_mul
  mkFinTwo_eq_mkFinTwo_iff map_mkFinTwo)
open ModularGroup.QuantAux

namespace ModularGroup

/-! ### 1. Morier-Genoud–Ovsienko quantized generators in `PGL(2, RatFunc ℂ)` -/

/-- Quantized translation generator `𝒯 = [[q, 1], [0, 1]]` in `PGL(2, RatFunc ℂ)`
(`x ↦ 1 + q x`). -/
noncomputable def quantT : PGL(2, RatFunc ℂ) :=
  mkFinTwo (RatFunc.X : RatFunc ℂ) 1 0 1 (by simpa using RatFunc.X_ne_zero.isUnit)
/-- Explicit definition of `ModularGroup.quantT`. -/
theorem quantT_def :
    quantT = mkFinTwo (RatFunc.X : RatFunc ℂ) 1 0 1
      (by simpa using RatFunc.X_ne_zero.isUnit) := by rfl

/-- Quantized inversion generator `𝒮 = [[0, -1], [q, 0]]` in `PGL(2, RatFunc ℂ)`
(`x ↦ -1 / (q x)`). -/
noncomputable def quantS : PGL(2, RatFunc ℂ) :=
  mkFinTwo 0 (-1) (RatFunc.X : RatFunc ℂ) 0 (by simpa using RatFunc.X_ne_zero.isUnit)
/-- Explicit definition of `ModularGroup.quantS`. -/
theorem quantS_def :
    quantS = mkFinTwo 0 (-1) (RatFunc.X : RatFunc ℂ) 0
      (by simpa using RatFunc.X_ne_zero.isUnit) := by rfl

/-- Quantized order-three element `ℒ = [[1, -1], [1, 0]]` in `PGL(2, RatFunc ℂ)`
(`x ↦ 1 - 1 / x`). -/
noncomputable def quantL : PGL(2, RatFunc ℂ) :=
  mkFinTwo (1 : RatFunc ℂ) (-1) 1 0 (by norm_num)
/-- Explicit definition of `ModularGroup.quantL`. -/
theorem quantL_def : quantL = mkFinTwo (1 : RatFunc ℂ) (-1) 1 0 (by norm_num) := by rfl

/-- Quantized sign involution `𝒱 = [[q, 1 - q], [q - q², -q]]` in `PGL(2, RatFunc ℂ)`. -/
noncomputable def quantV : PGL(2, RatFunc ℂ) :=
  mkFinTwo (RatFunc.X : RatFunc ℂ) (1 - RatFunc.X) (RatFunc.X - RatFunc.X ^ 2) (-RatFunc.X)
    (isUnit_det_mgoV RatFunc.X_ne_zero (ratFunc_X_sq_sub_X_add_one_ne_zero ℂ))
/-- Explicit definition of `ModularGroup.quantV`. -/
theorem quantV_def :
    quantV = mkFinTwo (RatFunc.X : RatFunc ℂ) (1 - RatFunc.X)
      (RatFunc.X - RatFunc.X ^ 2) (-RatFunc.X)
      (isUnit_det_mgoV RatFunc.X_ne_zero (ratFunc_X_sq_sub_X_add_one_ne_zero ℂ)) := by rfl

/-- Projective equality of `quantV` with `[[1, (1 - q) / q], [1 - q, -1]]`. -/
theorem quantV_eq_mkFinTwo_div :
    quantV = mkFinTwo 1 ((1 - (RatFunc.X : RatFunc ℂ)) / RatFunc.X) (1 - RatFunc.X) (-1) (by
      have hdet : 1 * (-1) - (1 - (RatFunc.X : RatFunc ℂ)) / RatFunc.X * (1 - RatFunc.X) =
          -(RatFunc.X ^ 2 - RatFunc.X + 1) / RatFunc.X := by
        field_simp [RatFunc.X_ne_zero]; ring
      rw [hdet]
      exact (div_ne_zero (neg_ne_zero.mpr (ratFunc_X_sq_sub_X_add_one_ne_zero ℂ))
        RatFunc.X_ne_zero).isUnit) :=
  mgoVAux_eq_div RatFunc.X_ne_zero (ratFunc_X_sq_sub_X_add_one_ne_zero ℂ)

/-- Quantized reciprocal involution `𝒰 = [[q - 1, 1], [q, 1 - q]]` in `PGL(2, RatFunc ℂ)`. -/
noncomputable def quantU : PGL(2, RatFunc ℂ) :=
  mkFinTwo ((RatFunc.X : RatFunc ℂ) - 1) 1 RatFunc.X (1 - RatFunc.X)
    (isUnit_det_mgoU (ratFunc_X_sq_sub_X_add_one_ne_zero ℂ))
/-- Explicit definition of `ModularGroup.quantU`. -/
theorem quantU_def :
    quantU = mkFinTwo ((RatFunc.X : RatFunc ℂ) - 1) 1 RatFunc.X (1 - RatFunc.X)
      (isUnit_det_mgoU (ratFunc_X_sq_sub_X_add_one_ne_zero ℂ)) := by rfl

/-- Quantized reflection involution `𝒦 = [[1, -q], [1 - q, -1]]` in `PGL(2, RatFunc ℂ)`. -/
noncomputable def quantK : PGL(2, RatFunc ℂ) :=
  mkFinTwo 1 (-(RatFunc.X : RatFunc ℂ)) (1 - RatFunc.X) (-1)
    (isUnit_det_mgoK (ratFunc_X_sq_sub_X_add_one_ne_zero ℂ))
/-- Explicit definition of `ModularGroup.quantK`. -/
theorem quantK_def :
    quantK = mkFinTwo 1 (-(RatFunc.X : RatFunc ℂ)) (1 - RatFunc.X) (-1)
      (isUnit_det_mgoK (ratFunc_X_sq_sub_X_add_one_ne_zero ℂ)) := by rfl

@[simp, grind =] theorem quantS_sq : quantS ^ 2 = 1 := mgoSAux_sq RatFunc.X_ne_zero
/-- Product relation `𝒯 * 𝒮 = ℒ` in `PGL(2, RatFunc ℂ)`. -/
theorem quantT_mul_quantS : quantT * quantS = quantL := mgoTAux_mul_mgoSAux RatFunc.X_ne_zero
@[simp, grind =] theorem quantL_pow_three : quantL ^ 3 = 1 := mgoLAux_pow_three
@[simp, grind =] theorem quantV_sq : quantV ^ 2 = 1 :=
  mgoVAux_sq RatFunc.X_ne_zero (ratFunc_X_sq_sub_X_add_one_ne_zero ℂ)
/-- Product relation `𝒯 * 𝒱 = 𝒦` in `PGL(2, RatFunc ℂ)`. -/
theorem quantT_mul_quantV : quantT * quantV = quantK :=
  mgoTAux_mul_mgoVAux RatFunc.X_ne_zero (ratFunc_X_sq_sub_X_add_one_ne_zero ℂ)
/-- Product relation `𝒮 * 𝒱 = 𝒰` in `PGL(2, RatFunc ℂ)`. -/
theorem quantS_mul_quantV : quantS * quantV = quantU :=
  mgoSAux_mul_mgoVAux RatFunc.X_ne_zero (ratFunc_X_sq_sub_X_add_one_ne_zero ℂ)
/-- Product relation `𝒱 * 𝒮 = 𝒰` in `PGL(2, RatFunc ℂ)`. -/
theorem quantV_mul_quantS : quantV * quantS = quantU :=
  mgoVAux_mul_mgoSAux RatFunc.X_ne_zero (ratFunc_X_sq_sub_X_add_one_ne_zero ℂ)
@[simp, grind =] theorem quantU_sq : quantU ^ 2 = 1 :=
  mgoUAux_sq (ratFunc_X_sq_sub_X_add_one_ne_zero ℂ)
@[simp, grind =] theorem quantK_sq : quantK ^ 2 = 1 :=
  mgoKAux_sq (ratFunc_X_sq_sub_X_add_one_ne_zero ℂ)
/-- Extension relation `(𝒯 * 𝒱) ^ 2 = 1` in `PGL(2, RatFunc ℂ)`. -/
theorem quantT_mul_quantV_sq : (quantT * quantV) ^ 2 = 1 := by rw [quantT_mul_quantV, quantK_sq]
/-- Extension relation `(𝒮 * 𝒱) ^ 2 = 1` in `PGL(2, RatFunc ℂ)`. -/
theorem quantS_mul_quantV_sq : (quantS * quantV) ^ 2 = 1 := by rw [quantS_mul_quantV, quantU_sq]
/-- Product relation `𝒦 * 𝒰 = ℒ` in `PGL(2, RatFunc ℂ)`. -/
theorem quantK_mul_quantU : quantK * quantU = quantL :=
  mgoKAux_mul_mgoUAux RatFunc.X_ne_zero (ratFunc_X_sq_sub_X_add_one_ne_zero ℂ)

section QuantMobius
variable [DecidableEq (RatFunc ℂ)]

@[simp, grind =] theorem quantT_smul_coe (x : RatFunc ℂ) :
    quantT • (x : OnePoint (RatFunc ℂ)) =
      ((1 + RatFunc.X * x : RatFunc ℂ) : OnePoint (RatFunc ℂ)) :=
  mgoTAux_smul_coe RatFunc.X_ne_zero x
@[simp, grind =] theorem quantT_smul_infty : quantT • (∞ : OnePoint (RatFunc ℂ)) = ∞ :=
  mgoTAux_smul_infty RatFunc.X_ne_zero
@[simp, grind =] theorem quantS_smul_coe {x : RatFunc ℂ} (hx : x ≠ 0) :
    quantS • (x : OnePoint (RatFunc ℂ)) =
      ((-1 / (RatFunc.X * x) : RatFunc ℂ) : OnePoint (RatFunc ℂ)) :=
  mgoSAux_smul_coe RatFunc.X_ne_zero hx
@[simp, grind =] theorem quantS_smul_zero :
    quantS • ((0 : RatFunc ℂ) : OnePoint (RatFunc ℂ)) = ∞ :=
  mgoSAux_smul_zero RatFunc.X_ne_zero
@[simp, grind =] theorem quantS_smul_infty :
    quantS • (∞ : OnePoint (RatFunc ℂ)) = ((0 : RatFunc ℂ) : OnePoint (RatFunc ℂ)) :=
  mgoSAux_smul_infty RatFunc.X_ne_zero
@[simp, grind =] theorem quantL_smul_coe {x : RatFunc ℂ} (hx : x ≠ 0) :
    quantL • (x : OnePoint (RatFunc ℂ)) = ((1 - 1 / x : RatFunc ℂ) : OnePoint (RatFunc ℂ)) :=
  mgoLAux_smul_coe hx
@[simp, grind =] theorem quantL_smul_zero :
    quantL • ((0 : RatFunc ℂ) : OnePoint (RatFunc ℂ)) = ∞ := mgoLAux_smul_zero
@[simp, grind =] theorem quantL_smul_infty :
    quantL • (∞ : OnePoint (RatFunc ℂ)) = ((1 : RatFunc ℂ) : OnePoint (RatFunc ℂ)) :=
  mgoLAux_smul_infty

/-- Affine Möbius action of `quantU` away from `q x + (1 - q) = 0`. -/
theorem quantU_smul_coe {x : RatFunc ℂ} (hx : RatFunc.X * x + (1 - RatFunc.X) ≠ 0) :
    quantU • (x : OnePoint (RatFunc ℂ)) =
      ((((RatFunc.X - 1) * x + 1) / (RatFunc.X * x + (1 - RatFunc.X)) : RatFunc ℂ) :
        OnePoint (RatFunc ℂ)) :=
  mgoUAux_smul_coe (ratFunc_X_sq_sub_X_add_one_ne_zero ℂ) hx

/-- Affine Möbius action of `quantV` away from `(q - q ^ 2) x - q = 0`. -/
theorem quantV_smul_coe {x : RatFunc ℂ} (hx : (RatFunc.X - RatFunc.X ^ 2) * x - RatFunc.X ≠ 0) :
    quantV • (x : OnePoint (RatFunc ℂ)) =
      (((RatFunc.X * x + (1 - RatFunc.X)) / ((RatFunc.X - RatFunc.X ^ 2) * x - RatFunc.X) :
        RatFunc ℂ) : OnePoint (RatFunc ℂ)) :=
  mgoVAux_smul_coe RatFunc.X_ne_zero (ratFunc_X_sq_sub_X_add_one_ne_zero ℂ) hx

/-- Affine Möbius action of `quantK` away from `(1 - q) x - 1 = 0`. -/
theorem quantK_smul_coe {x : RatFunc ℂ} (hx : (1 - RatFunc.X) * x - 1 ≠ 0) :
    quantK • (x : OnePoint (RatFunc ℂ)) =
      (((x - RatFunc.X) / ((1 - RatFunc.X) * x - 1) : RatFunc ℂ) : OnePoint (RatFunc ℂ)) :=
  mgoKAux_smul_coe (ratFunc_X_sq_sub_X_add_one_ne_zero ℂ) hx

end QuantMobius

/-! ### 2. Morier-Genoud–Ovsienko representations and rational / Laurent lifts -/

/-- Morier-Genoud–Ovsienko quantization representation `Ψ : PSL(2, ℤ) →* PGL(2, RatFunc ℂ)`. -/
noncomputable def mgoPSLRep : PSL(2, ℤ) →* PGL(2, RatFunc ℂ) :=
  psl2zLiftST quantS quantT quantS_sq (by rw [quantT_mul_quantS, quantL_pow_three])
/-- Explicit definition of `ModularGroup.mgoPSLRep`. -/
theorem mgoPSLRep_def :
    mgoPSLRep =
      psl2zLiftST quantS quantT quantS_sq (by rw [quantT_mul_quantS, quantL_pow_three]) := by rfl

@[simp, grind =] theorem mgoPSLRep_pslS : mgoPSLRep pslS = quantS := by
  rw [mgoPSLRep_def, psl2zLiftST_pslS]
@[simp, grind =] theorem mgoPSLRep_pslT : mgoPSLRep pslT = quantT := by
  rw [mgoPSLRep_def, psl2zLiftST_pslT]
@[simp, grind =] theorem mgoPSLRep_pslL : mgoPSLRep pslL = quantL := by
  rw [mgoPSLRep_def, psl2zLiftST_pslL, quantT_mul_quantS]

/-- Extended Morier-Genoud–Ovsienko representation `Ψ : PGL(2, ℤ) →* PGL(2, RatFunc ℂ)`. -/
noncomputable def mgoPGLRep : PGL(2, ℤ) →* PGL(2, RatFunc ℂ) :=
  pgl2zExtend mgoPSLRep quantV quantV_sq
    (by rw [mgoPSLRep_pslT]; exact quantT_mul_quantV_sq)
    (by rw [mgoPSLRep_pslS]; exact quantS_mul_quantV_sq)
/-- Explicit definition of `ModularGroup.mgoPGLRep`. -/
theorem mgoPGLRep_def :
    mgoPGLRep =
      pgl2zExtend mgoPSLRep quantV quantV_sq
        (by rw [mgoPSLRep_pslT]; exact quantT_mul_quantV_sq)
        (by rw [mgoPSLRep_pslS]; exact quantS_mul_quantV_sq) := by rfl

@[simp, grind =] theorem mgoPGLRep_toPGL (x : PSL(2, ℤ)) : mgoPGLRep (toPGL x) = mgoPSLRep x := by
  rw [mgoPGLRep_def, pgl2zExtend_toPGL]
/-- Restricting `mgoPGLRep` along `toPGL : PSL(2, ℤ) →* PGL(2, ℤ)` recovers `mgoPSLRep`. -/
@[simp] theorem mgoPGLRep_comp_toPGL : mgoPGLRep.comp toPGL = mgoPSLRep := by
  rw [mgoPGLRep_def, pgl2zExtend_comp_toPGL]
@[simp, grind =] theorem mgoPGLRep_pglV : mgoPGLRep pglV = quantV := by
  rw [mgoPGLRep_def, pgl2zExtend_pglV]
@[simp, grind =] theorem mgoPGLRep_pglS : mgoPGLRep pglS = quantS := by
  rw [mgoPGLRep_def, pgl2zExtend_pglS, mgoPSLRep_pslS]
@[simp, grind =] theorem mgoPGLRep_pglT : mgoPGLRep pglT = quantT := by
  rw [mgoPGLRep_def, pgl2zExtend_pglT, mgoPSLRep_pslT]
@[simp, grind =] theorem mgoPGLRep_pglL : mgoPGLRep pglL = quantL := by
  rw [mgoPGLRep_def, pgl2zExtend_pglL, mgoPSLRep_pslL]
@[simp, grind =] theorem mgoPGLRep_pglU : mgoPGLRep pglU = quantU := by
  rw [mgoPGLRep_def, pgl2zExtend_pglU, mgoPSLRep_pslS, quantS_mul_quantV]
@[simp, grind =] theorem mgoPGLRep_pglK : mgoPGLRep pglK = quantK := by
  rw [mgoPGLRep_def, pgl2zExtend_pglK, mgoPSLRep_pslT, quantT_mul_quantV]

/-- Quantized translation generator `[[q, 1], [0, 1]]` in `PGL(2, RatFunc ℚ)`. -/
noncomputable def quantTRat : PGL(2, RatFunc ℚ) :=
  mkFinTwo (RatFunc.X : RatFunc ℚ) 1 0 1 (by simpa using RatFunc.X_ne_zero.isUnit)
/-- Explicit definition of `ModularGroup.quantTRat`. -/
theorem quantTRat_def :
    quantTRat = mkFinTwo (RatFunc.X : RatFunc ℚ) 1 0 1
      (by simpa using RatFunc.X_ne_zero.isUnit) := by rfl

/-- Quantized inversion generator `[[0, -1], [q, 0]]` in `PGL(2, RatFunc ℚ)`. -/
noncomputable def quantSRat : PGL(2, RatFunc ℚ) :=
  mkFinTwo 0 (-1) (RatFunc.X : RatFunc ℚ) 0 (by simpa using RatFunc.X_ne_zero.isUnit)
/-- Explicit definition of `ModularGroup.quantSRat`. -/
theorem quantSRat_def :
    quantSRat = mkFinTwo 0 (-1) (RatFunc.X : RatFunc ℚ) 0
      (by simpa using RatFunc.X_ne_zero.isUnit) := by rfl

/-- Quantized order-three element `[[1, -1], [1, 0]]` in `PGL(2, RatFunc ℚ)`. -/
noncomputable def quantLRat : PGL(2, RatFunc ℚ) :=
  mkFinTwo (1 : RatFunc ℚ) (-1) 1 0 (by norm_num)
/-- Explicit definition of `ModularGroup.quantLRat`. -/
theorem quantLRat_def : quantLRat = mkFinTwo (1 : RatFunc ℚ) (-1) 1 0 (by norm_num) := by rfl

/-- Quantized sign involution `[[q, 1 - q], [q - q², -q]]` in `PGL(2, RatFunc ℚ)`. -/
noncomputable def quantVRat : PGL(2, RatFunc ℚ) :=
  mkFinTwo (RatFunc.X : RatFunc ℚ) (1 - RatFunc.X) (RatFunc.X - RatFunc.X ^ 2) (-RatFunc.X)
    (isUnit_det_mgoV RatFunc.X_ne_zero (ratFunc_X_sq_sub_X_add_one_ne_zero ℚ))
/-- Explicit definition of `ModularGroup.quantVRat`. -/
theorem quantVRat_def :
    quantVRat = mkFinTwo (RatFunc.X : RatFunc ℚ) (1 - RatFunc.X)
      (RatFunc.X - RatFunc.X ^ 2) (-RatFunc.X)
      (isUnit_det_mgoV RatFunc.X_ne_zero (ratFunc_X_sq_sub_X_add_one_ne_zero ℚ)) := by rfl

/-- Quantized reciprocal involution `[[q - 1, 1], [q, 1 - q]]` in `PGL(2, RatFunc ℚ)`. -/
noncomputable def quantURat : PGL(2, RatFunc ℚ) :=
  mkFinTwo ((RatFunc.X : RatFunc ℚ) - 1) 1 RatFunc.X (1 - RatFunc.X)
    (isUnit_det_mgoU (ratFunc_X_sq_sub_X_add_one_ne_zero ℚ))
/-- Explicit definition of `ModularGroup.quantURat`. -/
theorem quantURat_def :
    quantURat = mkFinTwo ((RatFunc.X : RatFunc ℚ) - 1) 1 RatFunc.X (1 - RatFunc.X)
      (isUnit_det_mgoU (ratFunc_X_sq_sub_X_add_one_ne_zero ℚ)) := by rfl

/-- Quantized reflection involution `[[1, -q], [1 - q, -1]]` in `PGL(2, RatFunc ℚ)`. -/
noncomputable def quantKRat : PGL(2, RatFunc ℚ) :=
  mkFinTwo 1 (-(RatFunc.X : RatFunc ℚ)) (1 - RatFunc.X) (-1)
    (isUnit_det_mgoK (ratFunc_X_sq_sub_X_add_one_ne_zero ℚ))
/-- Explicit definition of `ModularGroup.quantKRat`. -/
theorem quantKRat_def :
    quantKRat = mkFinTwo 1 (-(RatFunc.X : RatFunc ℚ)) (1 - RatFunc.X) (-1)
      (isUnit_det_mgoK (ratFunc_X_sq_sub_X_add_one_ne_zero ℚ)) := by rfl

@[simp, grind =] theorem quantSRat_sq : quantSRat ^ 2 = 1 := mgoSAux_sq RatFunc.X_ne_zero
/-- Product relation `quantTRat * quantSRat = quantLRat` in `PGL(2, RatFunc ℚ)`. -/
theorem quantTRat_mul_quantSRat : quantTRat * quantSRat = quantLRat :=
  mgoTAux_mul_mgoSAux RatFunc.X_ne_zero
@[simp, grind =] theorem quantLRat_pow_three : quantLRat ^ 3 = 1 := mgoLAux_pow_three
@[simp, grind =] theorem quantVRat_sq : quantVRat ^ 2 = 1 :=
  mgoVAux_sq RatFunc.X_ne_zero (ratFunc_X_sq_sub_X_add_one_ne_zero ℚ)
/-- Product relation `quantTRat * quantVRat = quantKRat` in `PGL(2, RatFunc ℚ)`. -/
theorem quantTRat_mul_quantVRat : quantTRat * quantVRat = quantKRat :=
  mgoTAux_mul_mgoVAux RatFunc.X_ne_zero (ratFunc_X_sq_sub_X_add_one_ne_zero ℚ)
/-- Product relation `quantSRat * quantVRat = quantURat` in `PGL(2, RatFunc ℚ)`. -/
theorem quantSRat_mul_quantVRat : quantSRat * quantVRat = quantURat :=
  mgoSAux_mul_mgoVAux RatFunc.X_ne_zero (ratFunc_X_sq_sub_X_add_one_ne_zero ℚ)
@[simp, grind =] theorem quantURat_sq : quantURat ^ 2 = 1 :=
  mgoUAux_sq (ratFunc_X_sq_sub_X_add_one_ne_zero ℚ)
@[simp, grind =] theorem quantKRat_sq : quantKRat ^ 2 = 1 :=
  mgoKAux_sq (ratFunc_X_sq_sub_X_add_one_ne_zero ℚ)

/-- Rational-coefficient Morier-Genoud–Ovsienko representation `PSL(2, ℤ) →* PGL(2, RatFunc ℚ)`. -/
noncomputable def mgoPSLRepRat : PSL(2, ℤ) →* PGL(2, RatFunc ℚ) :=
  psl2zLiftST quantSRat quantTRat quantSRat_sq
    (by rw [quantTRat_mul_quantSRat, quantLRat_pow_three])
/-- Explicit definition of `ModularGroup.mgoPSLRepRat`. -/
theorem mgoPSLRepRat_def :
    mgoPSLRepRat =
      psl2zLiftST quantSRat quantTRat quantSRat_sq
        (by rw [quantTRat_mul_quantSRat, quantLRat_pow_three]) := by rfl

@[simp, grind =] theorem mgoPSLRepRat_pslS : mgoPSLRepRat pslS = quantSRat := by
  rw [mgoPSLRepRat_def, psl2zLiftST_pslS]
@[simp, grind =] theorem mgoPSLRepRat_pslT : mgoPSLRepRat pslT = quantTRat := by
  rw [mgoPSLRepRat_def, psl2zLiftST_pslT]
@[simp, grind =] theorem mgoPSLRepRat_pslL : mgoPSLRepRat pslL = quantLRat := by
  rw [mgoPSLRepRat_def, psl2zLiftST_pslL, quantTRat_mul_quantSRat]

/-- Rational-coefficient extended Morier-Genoud–Ovsienko representation
`PGL(2, ℤ) →* PGL(2, RatFunc ℚ)`. -/
noncomputable def mgoPGLRepRat : PGL(2, ℤ) →* PGL(2, RatFunc ℚ) :=
  pgl2zExtend mgoPSLRepRat quantVRat quantVRat_sq
    (by rw [mgoPSLRepRat_pslT, quantTRat_mul_quantVRat, quantKRat_sq])
    (by rw [mgoPSLRepRat_pslS, quantSRat_mul_quantVRat, quantURat_sq])
/-- Explicit definition of `ModularGroup.mgoPGLRepRat`. -/
theorem mgoPGLRepRat_def :
    mgoPGLRepRat =
      pgl2zExtend mgoPSLRepRat quantVRat quantVRat_sq
        (by rw [mgoPSLRepRat_pslT, quantTRat_mul_quantVRat, quantKRat_sq])
        (by rw [mgoPSLRepRat_pslS, quantSRat_mul_quantVRat, quantURat_sq]) := by rfl

/-- Evaluating `mgoPGLRepRat` on `toPGL x` equals `mgoPSLRepRat x`. -/
@[simp, grind =]
theorem mgoPGLRepRat_toPGL (x : PSL(2, ℤ)) : mgoPGLRepRat (toPGL x) = mgoPSLRepRat x := by
  rw [mgoPGLRepRat_def, pgl2zExtend_toPGL]
/-- Restricting `mgoPGLRepRat` along `toPGL` recovers `mgoPSLRepRat`. -/
@[simp] theorem mgoPGLRepRat_comp_toPGL : mgoPGLRepRat.comp toPGL = mgoPSLRepRat := by
  rw [mgoPGLRepRat_def, pgl2zExtend_comp_toPGL]
@[simp, grind =] theorem mgoPGLRepRat_pglV : mgoPGLRepRat pglV = quantVRat := by
  rw [mgoPGLRepRat_def, pgl2zExtend_pglV]
@[simp, grind =] theorem mgoPGLRepRat_pglS : mgoPGLRepRat pglS = quantSRat := by
  rw [mgoPGLRepRat_def, pgl2zExtend_pglS, mgoPSLRepRat_pslS]
@[simp, grind =] theorem mgoPGLRepRat_pglT : mgoPGLRepRat pglT = quantTRat := by
  rw [mgoPGLRepRat_def, pgl2zExtend_pglT, mgoPSLRepRat_pslT]
@[simp, grind =] theorem mgoPGLRepRat_pglL : mgoPGLRepRat pglL = quantLRat := by
  rw [mgoPGLRepRat_def, pgl2zExtend_pglL, mgoPSLRepRat_pslL]
@[simp, grind =] theorem mgoPGLRepRat_pglU : mgoPGLRepRat pglU = quantURat := by
  rw [mgoPGLRepRat_def, pgl2zExtend_pglU, mgoPSLRepRat_pslS, quantSRat_mul_quantVRat]
@[simp, grind =] theorem mgoPGLRepRat_pglK : mgoPGLRepRat pglK = quantKRat := by
  rw [mgoPGLRepRat_def, pgl2zExtend_pglK, mgoPSLRepRat_pslT, quantTRat_mul_quantVRat]

/-- Canonical scalar-extension ring homomorphism `RatFunc ℚ →+* RatFunc ℂ` induced by
`algebraMap ℚ ℂ` via `RatFunc.mapRingHom`. -/
noncomputable def ratFuncRatToComplex : RatFunc ℚ →+* RatFunc ℂ :=
  RatFunc.mapRingHom (Polynomial.mapRingHom (algebraMap ℚ ℂ))
    (nonZeroDivisors_le_comap_nonZeroDivisors_of_injective _
      (by simpa [Polynomial.coe_mapRingHom] using
        Polynomial.map_injective (algebraMap ℚ ℂ) (algebraMap ℚ ℂ).injective))
/-- Explicit definition of `ModularGroup.ratFuncRatToComplex`. -/
theorem ratFuncRatToComplex_def :
    ratFuncRatToComplex =
      RatFunc.mapRingHom (Polynomial.mapRingHom (algebraMap ℚ ℂ))
        (nonZeroDivisors_le_comap_nonZeroDivisors_of_injective _
          (by simpa [Polynomial.coe_mapRingHom] using
            Polynomial.map_injective (algebraMap ℚ ℂ) (algebraMap ℚ ℂ).injective)) := by rfl

/-- Action of `ratFuncRatToComplex` on embedded polynomials `Polynomial ℚ → RatFunc ℚ`. -/
@[simp, grind =]
theorem ratFuncRatToComplex_algebraMap (p : Polynomial ℚ) :
    ratFuncRatToComplex (algebraMap (Polynomial ℚ) (RatFunc ℚ) p) =
      algebraMap (Polynomial ℂ) (RatFunc ℂ) (p.map (algebraMap ℚ ℂ)) := by
  have h1 : (algebraMap (Polynomial ℚ) (RatFunc ℚ) p : RatFunc ℚ) =
      algebraMap (Polynomial ℚ) (RatFunc ℚ) p / algebraMap (Polynomial ℚ) (RatFunc ℚ) 1 := by simp
  rw [h1, ratFuncRatToComplex_def]
  change (RatFunc.mapRingHom (Polynomial.mapRingHom (algebraMap ℚ ℂ)) _ : RatFunc ℚ → RatFunc ℂ)
    (algebraMap (Polynomial ℚ) (RatFunc ℚ) p / algebraMap (Polynomial ℚ) (RatFunc ℚ) 1) = _
  rw [RatFunc.coe_mapRingHom_eq_coe_map, RatFunc.map_apply_div]; simp [Polynomial.coe_mapRingHom]

@[simp, grind =] theorem ratFuncRatToComplex_X : ratFuncRatToComplex RatFunc.X = RatFunc.X := by
  rw [← RatFunc.algebraMap_X, ratFuncRatToComplex_algebraMap, Polynomial.map_X,
    RatFunc.algebraMap_X]
/-- Evaluation of `ratFuncRatToComplex` on constant rational functions. -/
@[grind =] theorem ratFuncRatToComplex_C (c : ℚ) :
    ratFuncRatToComplex (RatFunc.C c) = RatFunc.C (algebraMap ℚ ℂ c) := by
  rw [← RatFunc.algebraMap_C, ratFuncRatToComplex_algebraMap, Polynomial.map_C,
    RatFunc.algebraMap_C]

/-- Scalar-extension compatibility of `mgoPSLRepRat` with `mgoPSLRep` along
`ratFuncRatToComplex`. -/
@[simp] theorem map_mgoPSLRepRat (g : PSL(2, ℤ)) :
    Matrix.ProjGenLinGroup.map ratFuncRatToComplex (mgoPSLRepRat g) = mgoPSLRep g := by
  suffices (Matrix.ProjGenLinGroup.map (n := Fin 2) ratFuncRatToComplex).comp mgoPSLRepRat =
      mgoPSLRep from DFunLike.congr_fun this g
  refine MonoidHom.eq_of_eqOn_dense TauCeti.ModularGroup.closure_coe_S_coe_T ?_
  rintro _ (rfl | rfl)
  · rw [MonoidHom.comp_apply, ← pslS_def]; simp [quantSRat_def, quantS_def]
  · rw [MonoidHom.comp_apply, ← pslT_def]; simp [quantTRat_def, quantT_def]

/-- Scalar-extension compatibility of `mgoPGLRepRat` with `mgoPGLRep` along
`ratFuncRatToComplex`. -/
@[simp] theorem map_mgoPGLRepRat (g : PGL(2, ℤ)) :
    Matrix.ProjGenLinGroup.map ratFuncRatToComplex (mgoPGLRepRat g) = mgoPGLRep g := by
  suffices (Matrix.ProjGenLinGroup.map (n := Fin 2) ratFuncRatToComplex).comp mgoPGLRepRat =
      mgoPGLRep from DFunLike.congr_fun this g
  refine MonoidHom.eq_of_eqOn_dense closure_pglU_pglV_pglK ?_
  rintro _ (rfl | rfl | rfl)
  · simp [quantURat_def, quantU_def]
  · simp [quantVRat_def, quantV_def]
  · simp [quantKRat_def, quantK_def]

/-- Quantized translation generator `[[q, 1], [0, 1]]` in `PGL(2, LaurentPolynomial ℤ)`
(`q = LaurentPolynomial.T 1`). -/
noncomputable def quantTLaurent : PGL(2, LaurentPolynomial ℤ) :=
  mkFinTwo (LaurentPolynomial.T 1) 1 0 1 (by simpa using LaurentPolynomial.isUnit_T 1)
/-- Explicit definition of `ModularGroup.quantTLaurent`. -/
theorem quantTLaurent_def :
    quantTLaurent = mkFinTwo (LaurentPolynomial.T 1) 1 0 1
      (by simpa using LaurentPolynomial.isUnit_T 1) := by rfl

/-- Quantized inversion generator `[[0, -1], [q, 0]]` in `PGL(2, LaurentPolynomial ℤ)`. -/
noncomputable def quantSLaurent : PGL(2, LaurentPolynomial ℤ) :=
  mkFinTwo 0 (-1) (LaurentPolynomial.T 1) 0 (by simpa using LaurentPolynomial.isUnit_T 1)
/-- Explicit definition of `ModularGroup.quantSLaurent`. -/
theorem quantSLaurent_def :
    quantSLaurent = mkFinTwo 0 (-1) (LaurentPolynomial.T 1) 0
      (by simpa using LaurentPolynomial.isUnit_T 1) := by rfl

/-- Quantized order-three element `[[1, -1], [1, 0]]` in `PGL(2, LaurentPolynomial ℤ)`. -/
noncomputable def quantLLaurent : PGL(2, LaurentPolynomial ℤ) := mkFinTwo 1 (-1) 1 0 (by simp)
/-- Explicit definition of `ModularGroup.quantLLaurent`. -/
theorem quantLLaurent_def : quantLLaurent = mkFinTwo 1 (-1) 1 0 (by simp) := by rfl

@[simp, grind =] theorem quantSLaurent_sq : quantSLaurent ^ 2 = 1 := by
  rw [quantSLaurent_def, sq, mkFinTwo_mul]
  exact mkFinTwo_eq_one_of_diag _ (by ring) (by ring) (by ring)

/-- Product relation `quantTLaurent * quantSLaurent = quantLLaurent` in
`PGL(2, LaurentPolynomial ℤ)`. -/
theorem quantTLaurent_mul_quantSLaurent : quantTLaurent * quantSLaurent = quantLLaurent := by
  rw [quantTLaurent_def, quantSLaurent_def, quantLLaurent_def, mkFinTwo_mul,
    mkFinTwo_eq_mkFinTwo_iff]
  have h1 : (LaurentPolynomial.T 1 : LaurentPolynomial ℤ) * LaurentPolynomial.T (-1) = 1 := by
    rw [← LaurentPolynomial.T_add, add_neg_cancel, LaurentPolynomial.T_zero]
  have h2 : (LaurentPolynomial.T (-1) : LaurentPolynomial ℤ) * LaurentPolynomial.T 1 = 1 := by
    rw [← LaurentPolynomial.T_add, neg_add_cancel, LaurentPolynomial.T_zero]
  refine ⟨⟨LaurentPolynomial.T (-1), LaurentPolynomial.T 1, h2, h1⟩, ?_, ?_, ?_, by simp⟩
  · simp only [mul_zero, one_mul, zero_add]; exact h1
  · simp only [mul_neg, mul_one, mul_zero, add_zero, neg_mul]; exact congrArg Neg.neg h1
  · simp only [zero_mul, one_mul, zero_add]; exact h1

@[simp, grind =] theorem quantLLaurent_pow_three : quantLLaurent ^ 3 = 1 := by
  rw [quantLLaurent_def, show (3 : ℕ) = 2 + 1 from rfl, pow_add, pow_one, sq,
    mkFinTwo_mul, mkFinTwo_mul]
  exact mkFinTwo_eq_one_of_diag _ (by ring) (by ring) (by ring)

/-- Morier-Genoud–Ovsienko Laurent-polynomial lift
`PSL(2, ℤ) →* PGL(2, LaurentPolynomial ℤ)`. -/
noncomputable def mgoPSLRepLaurent : PSL(2, ℤ) →* PGL(2, LaurentPolynomial ℤ) :=
  psl2zLiftST quantSLaurent quantTLaurent quantSLaurent_sq
    (by rw [quantTLaurent_mul_quantSLaurent, quantLLaurent_pow_three])
/-- Explicit definition of `ModularGroup.mgoPSLRepLaurent`. -/
theorem mgoPSLRepLaurent_def :
    mgoPSLRepLaurent =
      psl2zLiftST quantSLaurent quantTLaurent quantSLaurent_sq
        (by rw [quantTLaurent_mul_quantSLaurent, quantLLaurent_pow_three]) := by rfl

@[simp, grind =] theorem mgoPSLRepLaurent_pslS : mgoPSLRepLaurent pslS = quantSLaurent := by
  rw [mgoPSLRepLaurent_def, psl2zLiftST_pslS]
@[simp, grind =] theorem mgoPSLRepLaurent_pslT : mgoPSLRepLaurent pslT = quantTLaurent := by
  rw [mgoPSLRepLaurent_def, psl2zLiftST_pslT]
@[simp, grind =] theorem mgoPSLRepLaurent_pslL : mgoPSLRepLaurent pslL = quantLLaurent := by
  rw [mgoPSLRepLaurent_def, psl2zLiftST_pslL, quantTLaurent_mul_quantSLaurent]

/-- Canonical ring homomorphism `LaurentPolynomial ℤ →+* RatFunc ℚ` sending `T 1 ↦ RatFunc.X`. -/
noncomputable def laurentIntToRatFunc : LaurentPolynomial ℤ →+* RatFunc ℚ :=
  LaurentPolynomial.eval₂ (Int.castRingHom (RatFunc ℚ))
    (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero)
/-- Explicit definition of `ModularGroup.laurentIntToRatFunc`. -/
theorem laurentIntToRatFunc_def :
    laurentIntToRatFunc =
      LaurentPolynomial.eval₂ (Int.castRingHom (RatFunc ℚ))
        (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero) := by rfl

/-- Evaluation of `laurentIntToRatFunc` on integer constants. -/
@[grind =] theorem laurentIntToRatFunc_C (n : ℤ) :
    laurentIntToRatFunc (LaurentPolynomial.C n) = (n : RatFunc ℚ) := by
  rw [laurentIntToRatFunc_def, LaurentPolynomial.eval₂_C]; rfl
@[simp, grind =] theorem laurentIntToRatFunc_T (n : ℤ) :
    laurentIntToRatFunc (LaurentPolynomial.T n) = (RatFunc.X : RatFunc ℚ) ^ n := by
  rw [laurentIntToRatFunc_def, LaurentPolynomial.eval₂_T, Units.val_zpow_eq_zpow_val, Units.val_mk0]

/-- Canonical ring homomorphism `LaurentPolynomial ℤ →+* RatFunc ℂ` sending `T 1 ↦ RatFunc.X`. -/
noncomputable def laurentIntToRatFuncComplex : LaurentPolynomial ℤ →+* RatFunc ℂ :=
  LaurentPolynomial.eval₂ (Int.castRingHom (RatFunc ℂ))
    (Units.mk0 (RatFunc.X : RatFunc ℂ) RatFunc.X_ne_zero)
/-- Explicit definition of `ModularGroup.laurentIntToRatFuncComplex`. -/
theorem laurentIntToRatFuncComplex_def :
    laurentIntToRatFuncComplex =
      LaurentPolynomial.eval₂ (Int.castRingHom (RatFunc ℂ))
        (Units.mk0 (RatFunc.X : RatFunc ℂ) RatFunc.X_ne_zero) := by rfl

/-- Evaluation of `laurentIntToRatFuncComplex` on integer constants. -/
@[grind =] theorem laurentIntToRatFuncComplex_C (n : ℤ) :
    laurentIntToRatFuncComplex (LaurentPolynomial.C n) = (n : RatFunc ℂ) := by
  rw [laurentIntToRatFuncComplex_def, LaurentPolynomial.eval₂_C]; rfl
@[simp, grind =] theorem laurentIntToRatFuncComplex_T (n : ℤ) :
    laurentIntToRatFuncComplex (LaurentPolynomial.T n) = (RatFunc.X : RatFunc ℂ) ^ n := by
  rw [laurentIntToRatFuncComplex_def, LaurentPolynomial.eval₂_T, Units.val_zpow_eq_zpow_val,
    Units.val_mk0]

/-- Factorization `ratFuncRatToComplex ∘ laurentIntToRatFunc = laurentIntToRatFuncComplex`. -/
theorem ratFuncRatToComplex_comp_laurentIntToRatFunc :
    ratFuncRatToComplex.comp laurentIntToRatFunc = laurentIntToRatFuncComplex := by
  refine RingHom.ext fun p ↦ ?_
  induction p using LaurentPolynomial.induction_on' with
  | add p q hp hq => simp only [map_add, hp, hq]
  | C_mul_T n a => simp

/-- Compatibility of `mgoPSLRepLaurent` with `mgoPSLRepRat` along `laurentIntToRatFunc`. -/
@[simp] theorem map_mgoPSLRepLaurent_rat (g : PSL(2, ℤ)) :
    Matrix.ProjGenLinGroup.map laurentIntToRatFunc (mgoPSLRepLaurent g) = mgoPSLRepRat g := by
  suffices (Matrix.ProjGenLinGroup.map (n := Fin 2) laurentIntToRatFunc).comp mgoPSLRepLaurent =
      mgoPSLRepRat from DFunLike.congr_fun this g
  refine MonoidHom.eq_of_eqOn_dense TauCeti.ModularGroup.closure_coe_S_coe_T ?_
  rintro _ (rfl | rfl)
  · rw [MonoidHom.comp_apply, ← pslS_def]; simp [quantSLaurent_def, quantSRat_def]
  · rw [MonoidHom.comp_apply, ← pslT_def]; simp [quantTLaurent_def, quantTRat_def]

/-- Compatibility of `mgoPSLRepLaurent` with `mgoPSLRep` along `laurentIntToRatFuncComplex`. -/
@[simp] theorem map_mgoPSLRepLaurent (g : PSL(2, ℤ)) :
    Matrix.ProjGenLinGroup.map laurentIntToRatFuncComplex (mgoPSLRepLaurent g) = mgoPSLRep g := by
  rw [← ratFuncRatToComplex_comp_laurentIntToRatFunc, Matrix.ProjGenLinGroup.map_comp,
    MonoidHom.comp_apply, map_mgoPSLRepLaurent_rat, map_mgoPSLRepRat]

/-! ### 3. Conjugate quantization elements, representations, Laurent lifts, and conjugators -/

/-- Conjugate quantized inversion `𝒮⁺ = [[1, q⁻¹], [-q + ω, -1]]` in `PGL(2, RatFunc ℂ)`. -/
noncomputable def quantSPlus : PGL(2, RatFunc ℂ) :=
  mkFinTwo 1 (RatFunc.X : RatFunc ℂ)⁻¹ (-RatFunc.X + RatFunc.C Complex.sixthRootOmega) (-1)
    (isUnit_det_conjS RatFunc.X_ne_zero ratFunc_C_sixthRootOmega_sq_sub_add_one)
/-- Explicit definition of `ModularGroup.quantSPlus`. -/
theorem quantSPlus_def :
    quantSPlus = mkFinTwo 1 (RatFunc.X : RatFunc ℂ)⁻¹
      (-RatFunc.X + RatFunc.C Complex.sixthRootOmega) (-1)
      (isUnit_det_conjS RatFunc.X_ne_zero ratFunc_C_sixthRootOmega_sq_sub_add_one) := by rfl

/-- Conjugate quantized inversion `𝒮⁻ = [[1, q⁻¹], [-q + ω⁻¹, -1]]` in `PGL(2, RatFunc ℂ)`. -/
noncomputable def quantSMinus : PGL(2, RatFunc ℂ) :=
  mkFinTwo 1 (RatFunc.X : RatFunc ℂ)⁻¹ (-RatFunc.X + RatFunc.C Complex.sixthRootOmega⁻¹) (-1)
    (isUnit_det_conjS RatFunc.X_ne_zero ratFunc_C_sixthRootOmega_inv_sq_sub_add_one)
/-- Explicit definition of `ModularGroup.quantSMinus`. -/
theorem quantSMinus_def :
    quantSMinus = mkFinTwo 1 (RatFunc.X : RatFunc ℂ)⁻¹
      (-RatFunc.X + RatFunc.C Complex.sixthRootOmega⁻¹) (-1)
      (isUnit_det_conjS RatFunc.X_ne_zero ratFunc_C_sixthRootOmega_inv_sq_sub_add_one) := by rfl

/-- Conjugate quantized order-three element `ℒ⁺ = [[ω, 0], [-q + ω, -1]]` in
`PGL(2, RatFunc ℂ)`. -/
noncomputable def quantLPlus : PGL(2, RatFunc ℂ) :=
  mkFinTwo (RatFunc.C Complex.sixthRootOmega) 0
    (-RatFunc.X + RatFunc.C Complex.sixthRootOmega) (-1)
    (isUnit_det_conjL ratFunc_C_sixthRootOmega_sq_sub_add_one)
/-- Explicit definition of `ModularGroup.quantLPlus`. -/
theorem quantLPlus_def :
    quantLPlus = mkFinTwo (RatFunc.C Complex.sixthRootOmega) 0
      (-RatFunc.X + RatFunc.C Complex.sixthRootOmega) (-1)
      (isUnit_det_conjL ratFunc_C_sixthRootOmega_sq_sub_add_one) := by rfl

/-- Conjugate quantized order-three element `ℒ⁻ = [[ω⁻¹, 0], [-q + ω⁻¹, -1]]` in
`PGL(2, RatFunc ℂ)`. -/
noncomputable def quantLMinus : PGL(2, RatFunc ℂ) :=
  mkFinTwo (RatFunc.C Complex.sixthRootOmega⁻¹) 0
    (-RatFunc.X + RatFunc.C Complex.sixthRootOmega⁻¹) (-1)
    (isUnit_det_conjL ratFunc_C_sixthRootOmega_inv_sq_sub_add_one)
/-- Explicit definition of `ModularGroup.quantLMinus`. -/
theorem quantLMinus_def :
    quantLMinus = mkFinTwo (RatFunc.C Complex.sixthRootOmega⁻¹) 0
      (-RatFunc.X + RatFunc.C Complex.sixthRootOmega⁻¹) (-1)
      (isUnit_det_conjL ratFunc_C_sixthRootOmega_inv_sq_sub_add_one) := by rfl

/-- Conjugate quantized sign involution `𝒱⁺ = [[1, (1 + q⁻¹) / (q - ω)], [1 - q, -1]]` in
`PGL(2, RatFunc ℂ)`. -/
noncomputable def quantVPlus : PGL(2, RatFunc ℂ) :=
  mkFinTwo 1 ((1 + (RatFunc.X : RatFunc ℂ)⁻¹) / (RatFunc.X - RatFunc.C Complex.sixthRootOmega))
    (1 - RatFunc.X) (-1)
    (isUnit_det_conjV RatFunc.X_ne_zero (ratFunc_X_sq_sub_X_add_one_ne_zero ℂ)
      ratFunc_C_sixthRootOmega_sq_sub_add_one)
/-- Explicit definition of `ModularGroup.quantVPlus`. -/
theorem quantVPlus_def :
    quantVPlus = mkFinTwo 1
      ((1 + (RatFunc.X : RatFunc ℂ)⁻¹) / (RatFunc.X - RatFunc.C Complex.sixthRootOmega))
      (1 - RatFunc.X) (-1)
      (isUnit_det_conjV RatFunc.X_ne_zero (ratFunc_X_sq_sub_X_add_one_ne_zero ℂ)
        ratFunc_C_sixthRootOmega_sq_sub_add_one) := by rfl

/-- Conjugate quantized sign involution `𝒱⁻ = [[1, (1 + q⁻¹) / (q - ω⁻¹)], [1 - q, -1]]` in
`PGL(2, RatFunc ℂ)`. -/
noncomputable def quantVMinus : PGL(2, RatFunc ℂ) :=
  mkFinTwo 1 ((1 + (RatFunc.X : RatFunc ℂ)⁻¹) / (RatFunc.X - RatFunc.C Complex.sixthRootOmega⁻¹))
    (1 - RatFunc.X) (-1)
    (isUnit_det_conjV RatFunc.X_ne_zero (ratFunc_X_sq_sub_X_add_one_ne_zero ℂ)
      ratFunc_C_sixthRootOmega_inv_sq_sub_add_one)
/-- Explicit definition of `ModularGroup.quantVMinus`. -/
theorem quantVMinus_def :
    quantVMinus = mkFinTwo 1
      ((1 + (RatFunc.X : RatFunc ℂ)⁻¹) / (RatFunc.X - RatFunc.C Complex.sixthRootOmega⁻¹))
      (1 - RatFunc.X) (-1)
      (isUnit_det_conjV RatFunc.X_ne_zero (ratFunc_X_sq_sub_X_add_one_ne_zero ℂ)
        ratFunc_C_sixthRootOmega_inv_sq_sub_add_one) := by rfl

/-- Conjugate quantized reciprocal involution `𝒰⁺ = [[q - ω, ω + 1], [q² ω² + q, -q + ω]]` in
`PGL(2, RatFunc ℂ)`. -/
noncomputable def quantUPlus : PGL(2, RatFunc ℂ) :=
  mkFinTwo ((RatFunc.X : RatFunc ℂ) - RatFunc.C Complex.sixthRootOmega)
    (RatFunc.C Complex.sixthRootOmega + 1)
    (RatFunc.X ^ 2 * RatFunc.C (Complex.sixthRootOmega ^ 2) + RatFunc.X)
    (-RatFunc.X + RatFunc.C Complex.sixthRootOmega) (by
      rw [map_pow]
      exact isUnit_det_conjU (ratFunc_X_sq_sub_X_add_one_ne_zero ℂ)
        ratFunc_C_sixthRootOmega_sq_sub_add_one)
/-- Explicit definition of `ModularGroup.quantUPlus`. -/
theorem quantUPlus_def :
    quantUPlus = mkFinTwo ((RatFunc.X : RatFunc ℂ) - RatFunc.C Complex.sixthRootOmega)
      (RatFunc.C Complex.sixthRootOmega + 1)
      (RatFunc.X ^ 2 * RatFunc.C (Complex.sixthRootOmega ^ 2) + RatFunc.X)
      (-RatFunc.X + RatFunc.C Complex.sixthRootOmega) (by
        rw [map_pow]
        exact isUnit_det_conjU (ratFunc_X_sq_sub_X_add_one_ne_zero ℂ)
          ratFunc_C_sixthRootOmega_sq_sub_add_one) := by rfl

/-- Conjugate quantized reciprocal involution `𝒰⁻ = [[q - ω⁻¹, ω⁻¹ + 1], [q² ω⁻² + q, -q + ω⁻¹]]`
in `PGL(2, RatFunc ℂ)`. -/
noncomputable def quantUMinus : PGL(2, RatFunc ℂ) :=
  mkFinTwo ((RatFunc.X : RatFunc ℂ) - RatFunc.C Complex.sixthRootOmega⁻¹)
    (RatFunc.C Complex.sixthRootOmega⁻¹ + 1)
    (RatFunc.X ^ 2 * RatFunc.C ((Complex.sixthRootOmega⁻¹) ^ 2) + RatFunc.X)
    (-RatFunc.X + RatFunc.C Complex.sixthRootOmega⁻¹) (by
      rw [map_pow]
      exact isUnit_det_conjU (ratFunc_X_sq_sub_X_add_one_ne_zero ℂ)
        ratFunc_C_sixthRootOmega_inv_sq_sub_add_one)
/-- Explicit definition of `ModularGroup.quantUMinus`. -/
theorem quantUMinus_def :
    quantUMinus = mkFinTwo ((RatFunc.X : RatFunc ℂ) - RatFunc.C Complex.sixthRootOmega⁻¹)
      (RatFunc.C Complex.sixthRootOmega⁻¹ + 1)
      (RatFunc.X ^ 2 * RatFunc.C ((Complex.sixthRootOmega⁻¹) ^ 2) + RatFunc.X)
      (-RatFunc.X + RatFunc.C Complex.sixthRootOmega⁻¹) (by
        rw [map_pow]
        exact isUnit_det_conjU (ratFunc_X_sq_sub_X_add_one_ne_zero ℂ)
          ratFunc_C_sixthRootOmega_inv_sq_sub_add_one) := by rfl

/-- Conjugate quantized reflection involution
`𝒦⁺ = [[1, -1 + q (1 + 1 / q) / (q - ω)], [1 - q, -1]]` in `PGL(2, RatFunc ℂ)`. -/
noncomputable def quantKPlus : PGL(2, RatFunc ℂ) :=
  mkFinTwo 1 (-1 + (RatFunc.X : RatFunc ℂ) * (1 + 1 / RatFunc.X) /
      (RatFunc.X - RatFunc.C Complex.sixthRootOmega))
    (1 - RatFunc.X) (-1)
    (isUnit_det_conjK RatFunc.X_ne_zero (ratFunc_X_sq_sub_X_add_one_ne_zero ℂ)
      ratFunc_C_sixthRootOmega_sq_sub_add_one)
/-- Explicit definition of `ModularGroup.quantKPlus`. -/
theorem quantKPlus_def :
    quantKPlus = mkFinTwo 1 (-1 + (RatFunc.X : RatFunc ℂ) * (1 + 1 / RatFunc.X) /
        (RatFunc.X - RatFunc.C Complex.sixthRootOmega))
      (1 - RatFunc.X) (-1)
      (isUnit_det_conjK RatFunc.X_ne_zero (ratFunc_X_sq_sub_X_add_one_ne_zero ℂ)
        ratFunc_C_sixthRootOmega_sq_sub_add_one) := by rfl

/-- Conjugate quantized reflection involution
`𝒦⁻ = [[1, -1 + q (1 + 1 / q) / (q - ω⁻¹)], [1 - q, -1]]` in `PGL(2, RatFunc ℂ)`. -/
noncomputable def quantKMinus : PGL(2, RatFunc ℂ) :=
  mkFinTwo 1 (-1 + (RatFunc.X : RatFunc ℂ) * (1 + 1 / RatFunc.X) /
      (RatFunc.X - RatFunc.C Complex.sixthRootOmega⁻¹))
    (1 - RatFunc.X) (-1)
    (isUnit_det_conjK RatFunc.X_ne_zero (ratFunc_X_sq_sub_X_add_one_ne_zero ℂ)
      ratFunc_C_sixthRootOmega_inv_sq_sub_add_one)
/-- Explicit definition of `ModularGroup.quantKMinus`. -/
theorem quantKMinus_def :
    quantKMinus = mkFinTwo 1 (-1 + (RatFunc.X : RatFunc ℂ) * (1 + 1 / RatFunc.X) /
        (RatFunc.X - RatFunc.C Complex.sixthRootOmega⁻¹))
      (1 - RatFunc.X) (-1)
      (isUnit_det_conjK RatFunc.X_ne_zero (ratFunc_X_sq_sub_X_add_one_ne_zero ℂ)
        ratFunc_C_sixthRootOmega_inv_sq_sub_add_one) := by rfl

private lemma quantUPlus_eq_conjUAux :
    quantUPlus = conjUAux (RatFunc.X : RatFunc ℂ) (RatFunc.C Complex.sixthRootOmega)
      (ratFunc_X_sq_sub_X_add_one_ne_zero ℂ) ratFunc_C_sixthRootOmega_sq_sub_add_one := by
  rw [quantUPlus_def, conjUAux_def]
  exact mkFinTwo_eq_of_scale _ _ one_ne_zero (by ring) (by ring) (by rw [map_pow]; ring) (by ring)

private lemma quantUMinus_eq_conjUAux :
    quantUMinus = conjUAux (RatFunc.X : RatFunc ℂ) (RatFunc.C Complex.sixthRootOmega⁻¹)
      (ratFunc_X_sq_sub_X_add_one_ne_zero ℂ) ratFunc_C_sixthRootOmega_inv_sq_sub_add_one := by
  rw [quantUMinus_def, conjUAux_def]
  exact mkFinTwo_eq_of_scale _ _ one_ne_zero (by ring) (by ring) (by rw [map_pow]; ring) (by ring)

@[simp, grind =] theorem quantSPlus_sq : quantSPlus ^ 2 = 1 :=
  conjSAux_sq RatFunc.X_ne_zero ratFunc_C_sixthRootOmega_sq_sub_add_one
@[simp, grind =] theorem quantSMinus_sq : quantSMinus ^ 2 = 1 :=
  conjSAux_sq RatFunc.X_ne_zero ratFunc_C_sixthRootOmega_inv_sq_sub_add_one
/-- Product relation `𝒯 * 𝒮⁺ = ℒ⁺` in `PGL(2, RatFunc ℂ)`. -/
theorem quantT_mul_quantSPlus : quantT * quantSPlus = quantLPlus :=
  mgoTAux_mul_conjSAux RatFunc.X_ne_zero ratFunc_C_sixthRootOmega_sq_sub_add_one
/-- Product relation `𝒯 * 𝒮⁻ = ℒ⁻` in `PGL(2, RatFunc ℂ)`. -/
theorem quantT_mul_quantSMinus : quantT * quantSMinus = quantLMinus :=
  mgoTAux_mul_conjSAux RatFunc.X_ne_zero ratFunc_C_sixthRootOmega_inv_sq_sub_add_one
@[simp, grind =] theorem quantLPlus_pow_three : quantLPlus ^ 3 = 1 :=
  conjLAux_pow_three ratFunc_C_sixthRootOmega_sq_sub_add_one
@[simp, grind =] theorem quantLMinus_pow_three : quantLMinus ^ 3 = 1 :=
  conjLAux_pow_three ratFunc_C_sixthRootOmega_inv_sq_sub_add_one
@[simp, grind =] theorem quantVPlus_sq : quantVPlus ^ 2 = 1 :=
  conjVAux_sq RatFunc.X_ne_zero (ratFunc_X_sq_sub_X_add_one_ne_zero ℂ)
    ratFunc_C_sixthRootOmega_sq_sub_add_one
@[simp, grind =] theorem quantVMinus_sq : quantVMinus ^ 2 = 1 :=
  conjVAux_sq RatFunc.X_ne_zero (ratFunc_X_sq_sub_X_add_one_ne_zero ℂ)
    ratFunc_C_sixthRootOmega_inv_sq_sub_add_one
/-- Product relation `𝒱⁺ * 𝒮⁺ = 𝒰⁺` in `PGL(2, RatFunc ℂ)`. -/
theorem quantVPlus_mul_quantSPlus : quantVPlus * quantSPlus = quantUPlus := by
  rw [quantUPlus_eq_conjUAux]; exact conjVAux_mul_conjSAux RatFunc.X_ne_zero
    (ratFunc_X_sq_sub_X_add_one_ne_zero ℂ) ratFunc_C_sixthRootOmega_sq_sub_add_one
/-- Product relation `𝒱⁻ * 𝒮⁻ = 𝒰⁻` in `PGL(2, RatFunc ℂ)`. -/
theorem quantVMinus_mul_quantSMinus : quantVMinus * quantSMinus = quantUMinus := by
  rw [quantUMinus_eq_conjUAux]; exact conjVAux_mul_conjSAux RatFunc.X_ne_zero
    (ratFunc_X_sq_sub_X_add_one_ne_zero ℂ) ratFunc_C_sixthRootOmega_inv_sq_sub_add_one
/-- Product relation `𝒮⁺ * 𝒱⁺ = 𝒰⁺` in `PGL(2, RatFunc ℂ)`. -/
theorem quantSPlus_mul_quantVPlus : quantSPlus * quantVPlus = quantUPlus := by
  rw [quantUPlus_eq_conjUAux]; exact conjSAux_mul_conjVAux RatFunc.X_ne_zero
    (ratFunc_X_sq_sub_X_add_one_ne_zero ℂ) ratFunc_C_sixthRootOmega_sq_sub_add_one
/-- Product relation `𝒮⁻ * 𝒱⁻ = 𝒰⁻` in `PGL(2, RatFunc ℂ)`. -/
theorem quantSMinus_mul_quantVMinus : quantSMinus * quantVMinus = quantUMinus := by
  rw [quantUMinus_eq_conjUAux]; exact conjSAux_mul_conjVAux RatFunc.X_ne_zero
    (ratFunc_X_sq_sub_X_add_one_ne_zero ℂ) ratFunc_C_sixthRootOmega_inv_sq_sub_add_one
/-- Product relation `𝒯 * 𝒱⁺ = 𝒦⁺` in `PGL(2, RatFunc ℂ)`. -/
theorem quantT_mul_quantVPlus : quantT * quantVPlus = quantKPlus :=
  mgoTAux_mul_conjVAux RatFunc.X_ne_zero (ratFunc_X_sq_sub_X_add_one_ne_zero ℂ)
    ratFunc_C_sixthRootOmega_sq_sub_add_one
/-- Product relation `𝒯 * 𝒱⁻ = 𝒦⁻` in `PGL(2, RatFunc ℂ)`. -/
theorem quantT_mul_quantVMinus : quantT * quantVMinus = quantKMinus :=
  mgoTAux_mul_conjVAux RatFunc.X_ne_zero (ratFunc_X_sq_sub_X_add_one_ne_zero ℂ)
    ratFunc_C_sixthRootOmega_inv_sq_sub_add_one
@[simp, grind =] theorem quantUPlus_sq : quantUPlus ^ 2 = 1 := by
  rw [quantUPlus_eq_conjUAux]; exact conjUAux_sq RatFunc.X_ne_zero
    (ratFunc_X_sq_sub_X_add_one_ne_zero ℂ) ratFunc_C_sixthRootOmega_sq_sub_add_one
@[simp, grind =] theorem quantUMinus_sq : quantUMinus ^ 2 = 1 := by
  rw [quantUMinus_eq_conjUAux]; exact conjUAux_sq RatFunc.X_ne_zero
    (ratFunc_X_sq_sub_X_add_one_ne_zero ℂ) ratFunc_C_sixthRootOmega_inv_sq_sub_add_one
@[simp, grind =] theorem quantKPlus_sq : quantKPlus ^ 2 = 1 :=
  conjKAux_sq RatFunc.X_ne_zero (ratFunc_X_sq_sub_X_add_one_ne_zero ℂ)
    ratFunc_C_sixthRootOmega_sq_sub_add_one
@[simp, grind =] theorem quantKMinus_sq : quantKMinus ^ 2 = 1 :=
  conjKAux_sq RatFunc.X_ne_zero (ratFunc_X_sq_sub_X_add_one_ne_zero ℂ)
    ratFunc_C_sixthRootOmega_inv_sq_sub_add_one
/-- Product relation `𝒦⁺ * 𝒰⁺ = ℒ⁺` in `PGL(2, RatFunc ℂ)`. -/
theorem quantKPlus_mul_quantUPlus : quantKPlus * quantUPlus = quantLPlus := by
  rw [quantUPlus_eq_conjUAux]; exact conjKAux_mul_conjUAux RatFunc.X_ne_zero
    (ratFunc_X_sq_sub_X_add_one_ne_zero ℂ) ratFunc_C_sixthRootOmega_sq_sub_add_one
/-- Product relation `𝒦⁻ * 𝒰⁻ = ℒ⁻` in `PGL(2, RatFunc ℂ)`. -/
theorem quantKMinus_mul_quantUMinus : quantKMinus * quantUMinus = quantLMinus := by
  rw [quantUMinus_eq_conjUAux]; exact conjKAux_mul_conjUAux RatFunc.X_ne_zero
    (ratFunc_X_sq_sub_X_add_one_ne_zero ℂ) ratFunc_C_sixthRootOmega_inv_sq_sub_add_one

/-- Factored `(1, 0)` form of `quantUPlus`: `[[q - ω, ω + 1], [q (ω - 1) (q - ω), -q + ω]]`. -/
theorem quantUPlus_eq_mkFinTwo_factored :
    quantUPlus = mkFinTwo ((RatFunc.X : RatFunc ℂ) - RatFunc.C Complex.sixthRootOmega)
      (RatFunc.C Complex.sixthRootOmega + 1)
      (RatFunc.X * (RatFunc.C Complex.sixthRootOmega - 1) *
        (RatFunc.X - RatFunc.C Complex.sixthRootOmega))
      (-RatFunc.X + RatFunc.C Complex.sixthRootOmega) (by
        rw [← conjUAux_c_factored ratFunc_C_sixthRootOmega_sq_sub_add_one]
        exact isUnit_det_conjU (ratFunc_X_sq_sub_X_add_one_ne_zero ℂ)
          ratFunc_C_sixthRootOmega_sq_sub_add_one) := by
  rw [quantUPlus_eq_conjUAux, conjUAux_def]
  exact mkFinTwo_eq_of_scale _ _ one_ne_zero (by ring) (by ring)
    (by rw [conjUAux_c_factored ratFunc_C_sixthRootOmega_sq_sub_add_one]; ring) (by ring)

/-- Factored `(1, 0)` form of `quantUMinus`:
`[[q - ω⁻¹, ω⁻¹ + 1], [q (ω⁻¹ - 1) (q - ω⁻¹), -q + ω⁻¹]]`. -/
theorem quantUMinus_eq_mkFinTwo_factored :
    quantUMinus = mkFinTwo ((RatFunc.X : RatFunc ℂ) - RatFunc.C Complex.sixthRootOmega⁻¹)
      (RatFunc.C Complex.sixthRootOmega⁻¹ + 1)
      (RatFunc.X * (RatFunc.C Complex.sixthRootOmega⁻¹ - 1) *
        (RatFunc.X - RatFunc.C Complex.sixthRootOmega⁻¹))
      (-RatFunc.X + RatFunc.C Complex.sixthRootOmega⁻¹) (by
        rw [← conjUAux_c_factored ratFunc_C_sixthRootOmega_inv_sq_sub_add_one]
        exact isUnit_det_conjU (ratFunc_X_sq_sub_X_add_one_ne_zero ℂ)
          ratFunc_C_sixthRootOmega_inv_sq_sub_add_one) := by
  rw [quantUMinus_eq_conjUAux, conjUAux_def]
  exact mkFinTwo_eq_of_scale _ _ one_ne_zero (by ring) (by ring)
    (by rw [conjUAux_c_factored ratFunc_C_sixthRootOmega_inv_sq_sub_add_one]; ring) (by ring)

/-- Disproof of the sign typo `q² ω² - q` in the `(1, 0)` entry of `U⁺`: the matrix
`[[q - ω, ω + 1], [q² ω² - q, -q + ω]]` is distinct from `quantUPlus = quantVPlus * quantSPlus` in
`PGL(2, RatFunc ℂ)`. -/
theorem quantUPlus_ne_mkFinTwo_sub (hdet : IsUnit
    (((RatFunc.X : RatFunc ℂ) - RatFunc.C Complex.sixthRootOmega) *
      (-RatFunc.X + RatFunc.C Complex.sixthRootOmega) -
      (RatFunc.C Complex.sixthRootOmega + 1) *
        (RatFunc.X ^ 2 * RatFunc.C (Complex.sixthRootOmega ^ 2) - RatFunc.X))) :
    quantUPlus ≠ mkFinTwo ((RatFunc.X : RatFunc ℂ) - RatFunc.C Complex.sixthRootOmega)
      (RatFunc.C Complex.sixthRootOmega + 1)
      (RatFunc.X ^ 2 * RatFunc.C (Complex.sixthRootOmega ^ 2) - RatFunc.X)
      (-RatFunc.X + RatFunc.C Complex.sixthRootOmega) hdet := by
  rw [quantUPlus_def, ne_eq, mkFinTwo_eq_mkFinTwo_iff]
  rintro ⟨u, ha, _, hc, _⟩
  have hqz := cyc_sub_ne_zero (ratFunc_X_sq_sub_X_add_one_ne_zero ℂ)
    ratFunc_C_sixthRootOmega_sq_sub_add_one
  have hu1 : (u : RatFunc ℂ) = 1 := mul_left_cancel₀ hqz (ha.trans (mul_one _).symm)
  rw [hu1, mul_one] at hc
  have h2X : (2 : RatFunc ℂ) * RatFunc.X = 0 := by linear_combination hc
  have h0 : (RatFunc.X : RatFunc ℂ) = 0 := (mul_eq_zero.mp h2X).resolve_left two_ne_zero
  exact RatFunc.X_ne_zero h0

/-- Cleared-denominator representative `[[q - ω, 1 + ω], [(q - ω) (1 - q), -q + ω]]` of
`quantKPlus`. -/
theorem quantKPlus_eq_mkFinTwo_cleared :
    quantKPlus = mkFinTwo ((RatFunc.X : RatFunc ℂ) - RatFunc.C Complex.sixthRootOmega)
      (1 + RatFunc.C Complex.sixthRootOmega)
      ((RatFunc.X - RatFunc.C Complex.sixthRootOmega) * (1 - RatFunc.X))
      (-RatFunc.X + RatFunc.C Complex.sixthRootOmega) (by
        have hqz := cyc_sub_ne_zero (ratFunc_X_sq_sub_X_add_one_ne_zero ℂ)
          ratFunc_C_sixthRootOmega_sq_sub_add_one
        rw [show ((RatFunc.X : RatFunc ℂ) - RatFunc.C Complex.sixthRootOmega) *
            (-RatFunc.X + RatFunc.C Complex.sixthRootOmega) -
            (1 + RatFunc.C Complex.sixthRootOmega) *
              ((RatFunc.X - RatFunc.C Complex.sixthRootOmega) * (1 - RatFunc.X)) =
            (RatFunc.X - RatFunc.C Complex.sixthRootOmega) *
              (RatFunc.C Complex.sixthRootOmega * RatFunc.X - 1) by ring]
        exact (mul_ne_zero hqz (cyc_mul_sub_one_ne_zero (ratFunc_X_sq_sub_X_add_one_ne_zero ℂ)
          ratFunc_C_sixthRootOmega_sq_sub_add_one)).isUnit) :=
  conjKAux_eq_cleared RatFunc.X_ne_zero (ratFunc_X_sq_sub_X_add_one_ne_zero ℂ)
    ratFunc_C_sixthRootOmega_sq_sub_add_one

/-- Cleared-denominator representative `[[q - ω⁻¹, 1 + ω⁻¹], [(q - ω⁻¹) (1 - q), -q + ω⁻¹]]` of
`quantKMinus`. -/
theorem quantKMinus_eq_mkFinTwo_cleared :
    quantKMinus = mkFinTwo ((RatFunc.X : RatFunc ℂ) - RatFunc.C Complex.sixthRootOmega⁻¹)
      (1 + RatFunc.C Complex.sixthRootOmega⁻¹)
      ((RatFunc.X - RatFunc.C Complex.sixthRootOmega⁻¹) * (1 - RatFunc.X))
      (-RatFunc.X + RatFunc.C Complex.sixthRootOmega⁻¹) (by
        have hqz := cyc_sub_ne_zero (ratFunc_X_sq_sub_X_add_one_ne_zero ℂ)
          ratFunc_C_sixthRootOmega_inv_sq_sub_add_one
        rw [show ((RatFunc.X : RatFunc ℂ) - RatFunc.C Complex.sixthRootOmega⁻¹) *
            (-RatFunc.X + RatFunc.C Complex.sixthRootOmega⁻¹) -
            (1 + RatFunc.C Complex.sixthRootOmega⁻¹) *
              ((RatFunc.X - RatFunc.C Complex.sixthRootOmega⁻¹) * (1 - RatFunc.X)) =
            (RatFunc.X - RatFunc.C Complex.sixthRootOmega⁻¹) *
              (RatFunc.C Complex.sixthRootOmega⁻¹ * RatFunc.X - 1) by ring]
        exact (mul_ne_zero hqz (cyc_mul_sub_one_ne_zero (ratFunc_X_sq_sub_X_add_one_ne_zero ℂ)
          ratFunc_C_sixthRootOmega_inv_sq_sub_add_one)).isUnit) :=
  conjKAux_eq_cleared RatFunc.X_ne_zero (ratFunc_X_sq_sub_X_add_one_ne_zero ℂ)
    ratFunc_C_sixthRootOmega_inv_sq_sub_add_one

/-- Positive sixth-root conjugate quantization representation
`Ψ⁺ : PSL(2, ℤ) →* PGL(2, RatFunc ℂ)`. -/
noncomputable def conjPSLRepPlus : PSL(2, ℤ) →* PGL(2, RatFunc ℂ) :=
  psl2zLiftST quantSPlus quantT quantSPlus_sq (by rw [quantT_mul_quantSPlus, quantLPlus_pow_three])
/-- Explicit definition of `ModularGroup.conjPSLRepPlus`. -/
theorem conjPSLRepPlus_def :
    conjPSLRepPlus = psl2zLiftST quantSPlus quantT quantSPlus_sq
      (by rw [quantT_mul_quantSPlus, quantLPlus_pow_three]) := by rfl

/-- Negative sixth-root conjugate quantization representation
`Ψ⁻ : PSL(2, ℤ) →* PGL(2, RatFunc ℂ)`. -/
noncomputable def conjPSLRepMinus : PSL(2, ℤ) →* PGL(2, RatFunc ℂ) :=
  psl2zLiftST quantSMinus quantT quantSMinus_sq
    (by rw [quantT_mul_quantSMinus, quantLMinus_pow_three])
/-- Explicit definition of `ModularGroup.conjPSLRepMinus`. -/
theorem conjPSLRepMinus_def :
    conjPSLRepMinus = psl2zLiftST quantSMinus quantT quantSMinus_sq
      (by rw [quantT_mul_quantSMinus, quantLMinus_pow_three]) := by rfl

@[simp, grind =] theorem conjPSLRepPlus_pslS : conjPSLRepPlus pslS = quantSPlus := by
  rw [conjPSLRepPlus_def, psl2zLiftST_pslS]
@[simp, grind =] theorem conjPSLRepPlus_pslT : conjPSLRepPlus pslT = quantT := by
  rw [conjPSLRepPlus_def, psl2zLiftST_pslT]
@[simp, grind =] theorem conjPSLRepPlus_pslL : conjPSLRepPlus pslL = quantLPlus := by
  rw [conjPSLRepPlus_def, psl2zLiftST_pslL, quantT_mul_quantSPlus]
@[simp, grind =] theorem conjPSLRepMinus_pslS : conjPSLRepMinus pslS = quantSMinus := by
  rw [conjPSLRepMinus_def, psl2zLiftST_pslS]
@[simp, grind =] theorem conjPSLRepMinus_pslT : conjPSLRepMinus pslT = quantT := by
  rw [conjPSLRepMinus_def, psl2zLiftST_pslT]
@[simp, grind =] theorem conjPSLRepMinus_pslL : conjPSLRepMinus pslL = quantLMinus := by
  rw [conjPSLRepMinus_def, psl2zLiftST_pslL, quantT_mul_quantSMinus]

/-- Extended positive conjugate quantization representation
`Ψ⁺ : PGL(2, ℤ) →* PGL(2, RatFunc ℂ)`. -/
noncomputable def conjPGLRepPlus : PGL(2, ℤ) →* PGL(2, RatFunc ℂ) :=
  pgl2zExtend conjPSLRepPlus quantVPlus quantVPlus_sq
    (by rw [conjPSLRepPlus_pslT, quantT_mul_quantVPlus, quantKPlus_sq])
    (by rw [conjPSLRepPlus_pslS, quantSPlus_mul_quantVPlus, quantUPlus_sq])
/-- Explicit definition of `ModularGroup.conjPGLRepPlus`. -/
theorem conjPGLRepPlus_def :
    conjPGLRepPlus = pgl2zExtend conjPSLRepPlus quantVPlus quantVPlus_sq
      (by rw [conjPSLRepPlus_pslT, quantT_mul_quantVPlus, quantKPlus_sq])
      (by rw [conjPSLRepPlus_pslS, quantSPlus_mul_quantVPlus, quantUPlus_sq]) := by rfl

/-- Extended negative conjugate quantization representation
`Ψ⁻ : PGL(2, ℤ) →* PGL(2, RatFunc ℂ)`. -/
noncomputable def conjPGLRepMinus : PGL(2, ℤ) →* PGL(2, RatFunc ℂ) :=
  pgl2zExtend conjPSLRepMinus quantVMinus quantVMinus_sq
    (by rw [conjPSLRepMinus_pslT, quantT_mul_quantVMinus, quantKMinus_sq])
    (by rw [conjPSLRepMinus_pslS, quantSMinus_mul_quantVMinus, quantUMinus_sq])
/-- Explicit definition of `ModularGroup.conjPGLRepMinus`. -/
theorem conjPGLRepMinus_def :
    conjPGLRepMinus = pgl2zExtend conjPSLRepMinus quantVMinus quantVMinus_sq
      (by rw [conjPSLRepMinus_pslT, quantT_mul_quantVMinus, quantKMinus_sq])
      (by rw [conjPSLRepMinus_pslS, quantSMinus_mul_quantVMinus, quantUMinus_sq]) := by rfl

/-- Evaluating `conjPGLRepPlus` on `toPGL x` equals `conjPSLRepPlus x`. -/
@[simp, grind =]
theorem conjPGLRepPlus_toPGL (x : PSL(2, ℤ)) : conjPGLRepPlus (toPGL x) = conjPSLRepPlus x := by
  rw [conjPGLRepPlus_def, pgl2zExtend_toPGL]
/-- Restricting `conjPGLRepPlus` along `toPGL` recovers `conjPSLRepPlus`. -/
@[simp] theorem conjPGLRepPlus_comp_toPGL : conjPGLRepPlus.comp toPGL = conjPSLRepPlus := by
  rw [conjPGLRepPlus_def, pgl2zExtend_comp_toPGL]
@[simp, grind =] theorem conjPGLRepPlus_pglV : conjPGLRepPlus pglV = quantVPlus := by
  rw [conjPGLRepPlus_def, pgl2zExtend_pglV]
@[simp, grind =] theorem conjPGLRepPlus_pglS : conjPGLRepPlus pglS = quantSPlus := by
  rw [conjPGLRepPlus_def, pgl2zExtend_pglS, conjPSLRepPlus_pslS]
@[simp, grind =] theorem conjPGLRepPlus_pglT : conjPGLRepPlus pglT = quantT := by
  rw [conjPGLRepPlus_def, pgl2zExtend_pglT, conjPSLRepPlus_pslT]
@[simp, grind =] theorem conjPGLRepPlus_pglL : conjPGLRepPlus pglL = quantLPlus := by
  rw [conjPGLRepPlus_def, pgl2zExtend_pglL, conjPSLRepPlus_pslL]
@[simp, grind =] theorem conjPGLRepPlus_pglU : conjPGLRepPlus pglU = quantUPlus := by
  rw [conjPGLRepPlus_def, pgl2zExtend_pglU, conjPSLRepPlus_pslS, quantSPlus_mul_quantVPlus]
@[simp, grind =] theorem conjPGLRepPlus_pglK : conjPGLRepPlus pglK = quantKPlus := by
  rw [conjPGLRepPlus_def, pgl2zExtend_pglK, conjPSLRepPlus_pslT, quantT_mul_quantVPlus]

/-- Evaluating `conjPGLRepMinus` on `toPGL x` equals `conjPSLRepMinus x`. -/
@[simp, grind =]
theorem conjPGLRepMinus_toPGL (x : PSL(2, ℤ)) : conjPGLRepMinus (toPGL x) = conjPSLRepMinus x := by
  rw [conjPGLRepMinus_def, pgl2zExtend_toPGL]
/-- Restricting `conjPGLRepMinus` along `toPGL` recovers `conjPSLRepMinus`. -/
@[simp] theorem conjPGLRepMinus_comp_toPGL : conjPGLRepMinus.comp toPGL = conjPSLRepMinus := by
  rw [conjPGLRepMinus_def, pgl2zExtend_comp_toPGL]
@[simp, grind =] theorem conjPGLRepMinus_pglV : conjPGLRepMinus pglV = quantVMinus := by
  rw [conjPGLRepMinus_def, pgl2zExtend_pglV]
@[simp, grind =] theorem conjPGLRepMinus_pglS : conjPGLRepMinus pglS = quantSMinus := by
  rw [conjPGLRepMinus_def, pgl2zExtend_pglS, conjPSLRepMinus_pslS]
@[simp, grind =] theorem conjPGLRepMinus_pglT : conjPGLRepMinus pglT = quantT := by
  rw [conjPGLRepMinus_def, pgl2zExtend_pglT, conjPSLRepMinus_pslT]
@[simp, grind =] theorem conjPGLRepMinus_pglL : conjPGLRepMinus pglL = quantLMinus := by
  rw [conjPGLRepMinus_def, pgl2zExtend_pglL, conjPSLRepMinus_pslL]
@[simp, grind =] theorem conjPGLRepMinus_pglU : conjPGLRepMinus pglU = quantUMinus := by
  rw [conjPGLRepMinus_def, pgl2zExtend_pglU, conjPSLRepMinus_pslS, quantSMinus_mul_quantVMinus]
@[simp, grind =] theorem conjPGLRepMinus_pglK : conjPGLRepMinus pglK = quantKMinus := by
  rw [conjPGLRepMinus_def, pgl2zExtend_pglK, conjPSLRepMinus_pslT, quantT_mul_quantVMinus]

/-- Upper-triangular conjugator `[[q - ω, 1], [0, 1 - ω]]` in `PGL(2, RatFunc ℂ)` intertwining
`conjPGLRepPlus` with `mgoPGLRep`. -/
noncomputable def conjNPlus : PGL(2, RatFunc ℂ) :=
  mkFinTwo ((RatFunc.X : RatFunc ℂ) - RatFunc.C Complex.sixthRootOmega) 1 0
    (1 - RatFunc.C Complex.sixthRootOmega)
    (isUnit_det_conjN (ratFunc_X_ne_C ℂ _) ratFunc_C_sixthRootOmega_sq_sub_add_one)
/-- Explicit definition of `ModularGroup.conjNPlus`. -/
theorem conjNPlus_def :
    conjNPlus = mkFinTwo ((RatFunc.X : RatFunc ℂ) - RatFunc.C Complex.sixthRootOmega) 1 0
      (1 - RatFunc.C Complex.sixthRootOmega)
      (isUnit_det_conjN (ratFunc_X_ne_C ℂ _) ratFunc_C_sixthRootOmega_sq_sub_add_one) := by rfl

/-- Upper-triangular conjugator `[[q - ω⁻¹, 1], [0, 1 - ω⁻¹]]` in `PGL(2, RatFunc ℂ)` intertwining
`conjPGLRepMinus` with `mgoPGLRep`. -/
noncomputable def conjNMinus : PGL(2, RatFunc ℂ) :=
  mkFinTwo ((RatFunc.X : RatFunc ℂ) - RatFunc.C Complex.sixthRootOmega⁻¹) 1 0
    (1 - RatFunc.C Complex.sixthRootOmega⁻¹)
    (isUnit_det_conjN (ratFunc_X_ne_C ℂ _) ratFunc_C_sixthRootOmega_inv_sq_sub_add_one)
/-- Explicit definition of `ModularGroup.conjNMinus`. -/
theorem conjNMinus_def :
    conjNMinus = mkFinTwo ((RatFunc.X : RatFunc ℂ) - RatFunc.C Complex.sixthRootOmega⁻¹) 1 0
      (1 - RatFunc.C Complex.sixthRootOmega⁻¹)
      (isUnit_det_conjN (ratFunc_X_ne_C ℂ _) ratFunc_C_sixthRootOmega_inv_sq_sub_add_one) := by rfl

/-- Conjugating `conjPGLRepPlus` by `conjNPlus` yields `mgoPGLRep`. -/
@[simp] theorem conj_conjNPlus_comp_conjPGLRepPlus :
    (MulAut.conj conjNPlus : PGL(2, RatFunc ℂ) →* PGL(2, RatFunc ℂ)).comp conjPGLRepPlus =
      mgoPGLRep := by
  refine MonoidHom.eq_of_eqOn_dense closure_pglU_pglV_pglK ?_
  rintro _ (rfl | rfl | rfl)
  · rw [MonoidHom.comp_apply, MonoidHom.coe_ofClass, conjPGLRepPlus_pglU, mgoPGLRep_pglU,
      quantUPlus_eq_conjUAux]
    exact conj_conjNAux_conjUAux RatFunc.X_ne_zero (ratFunc_X_sq_sub_X_add_one_ne_zero ℂ)
      (ratFunc_X_ne_C ℂ _) ratFunc_C_sixthRootOmega_sq_sub_add_one
  · rw [MonoidHom.comp_apply, MonoidHom.coe_ofClass, conjPGLRepPlus_pglV, mgoPGLRep_pglV]
    exact conj_conjNAux_conjVAux RatFunc.X_ne_zero (ratFunc_X_sq_sub_X_add_one_ne_zero ℂ)
      (ratFunc_X_ne_C ℂ _) ratFunc_C_sixthRootOmega_sq_sub_add_one
  · rw [MonoidHom.comp_apply, MonoidHom.coe_ofClass, conjPGLRepPlus_pglK, mgoPGLRep_pglK]
    exact conj_conjNAux_conjKAux RatFunc.X_ne_zero (ratFunc_X_sq_sub_X_add_one_ne_zero ℂ)
      (ratFunc_X_ne_C ℂ _) ratFunc_C_sixthRootOmega_sq_sub_add_one

/-- Conjugating `conjPGLRepMinus` by `conjNMinus` yields `mgoPGLRep`. -/
@[simp] theorem conj_conjNMinus_comp_conjPGLRepMinus :
    (MulAut.conj conjNMinus : PGL(2, RatFunc ℂ) →* PGL(2, RatFunc ℂ)).comp conjPGLRepMinus =
      mgoPGLRep := by
  refine MonoidHom.eq_of_eqOn_dense closure_pglU_pglV_pglK ?_
  rintro _ (rfl | rfl | rfl)
  · rw [MonoidHom.comp_apply, MonoidHom.coe_ofClass, conjPGLRepMinus_pglU, mgoPGLRep_pglU,
      quantUMinus_eq_conjUAux]
    exact conj_conjNAux_conjUAux RatFunc.X_ne_zero (ratFunc_X_sq_sub_X_add_one_ne_zero ℂ)
      (ratFunc_X_ne_C ℂ _) ratFunc_C_sixthRootOmega_inv_sq_sub_add_one
  · rw [MonoidHom.comp_apply, MonoidHom.coe_ofClass, conjPGLRepMinus_pglV, mgoPGLRep_pglV]
    exact conj_conjNAux_conjVAux RatFunc.X_ne_zero (ratFunc_X_sq_sub_X_add_one_ne_zero ℂ)
      (ratFunc_X_ne_C ℂ _) ratFunc_C_sixthRootOmega_inv_sq_sub_add_one
  · rw [MonoidHom.comp_apply, MonoidHom.coe_ofClass, conjPGLRepMinus_pglK, mgoPGLRep_pglK]
    exact conj_conjNAux_conjKAux RatFunc.X_ne_zero (ratFunc_X_sq_sub_X_add_one_ne_zero ℂ)
      (ratFunc_X_ne_C ℂ _) ratFunc_C_sixthRootOmega_inv_sq_sub_add_one

/-- Pointwise conjugation `conjNPlus * conjPGLRepPlus g * conjNPlus⁻¹ = mgoPGLRep g`. -/
theorem conj_conjNPlus_conjPGLRepPlus (g : PGL(2, ℤ)) :
    MulAut.conj conjNPlus (conjPGLRepPlus g) = mgoPGLRep g :=
  DFunLike.congr_fun conj_conjNPlus_comp_conjPGLRepPlus g

/-- Pointwise conjugation `conjNMinus * conjPGLRepMinus g * conjNMinus⁻¹ = mgoPGLRep g`. -/
theorem conj_conjNMinus_conjPGLRepMinus (g : PGL(2, ℤ)) :
    MulAut.conj conjNMinus (conjPGLRepMinus g) = mgoPGLRep g :=
  DFunLike.congr_fun conj_conjNMinus_comp_conjPGLRepMinus g

/-- Conjugating `conjPSLRepPlus` by `conjNPlus` yields `mgoPSLRep`. -/
@[simp] theorem conj_conjNPlus_comp_conjPSLRepPlus :
    (MulAut.conj conjNPlus : PGL(2, RatFunc ℂ) →* PGL(2, RatFunc ℂ)).comp conjPSLRepPlus =
      mgoPSLRep := by
  rw [← conjPGLRepPlus_comp_toPGL, ← MonoidHom.comp_assoc, conj_conjNPlus_comp_conjPGLRepPlus,
    mgoPGLRep_comp_toPGL]

/-- Conjugating `conjPSLRepMinus` by `conjNMinus` yields `mgoPSLRep`. -/
@[simp] theorem conj_conjNMinus_comp_conjPSLRepMinus :
    (MulAut.conj conjNMinus : PGL(2, RatFunc ℂ) →* PGL(2, RatFunc ℂ)).comp conjPSLRepMinus =
      mgoPSLRep := by
  rw [← conjPGLRepMinus_comp_toPGL, ← MonoidHom.comp_assoc, conj_conjNMinus_comp_conjPGLRepMinus,
    mgoPGLRep_comp_toPGL]

/-- Pointwise conjugation `conjNPlus * conjPSLRepPlus g * conjNPlus⁻¹ = mgoPSLRep g`. -/
theorem conj_conjNPlus_conjPSLRepPlus (g : PSL(2, ℤ)) :
    MulAut.conj conjNPlus (conjPSLRepPlus g) = mgoPSLRep g :=
  DFunLike.congr_fun conj_conjNPlus_comp_conjPSLRepPlus g

/-- Pointwise conjugation `conjNMinus * conjPSLRepMinus g * conjNMinus⁻¹ = mgoPSLRep g`. -/
theorem conj_conjNMinus_conjPSLRepMinus (g : PSL(2, ℤ)) :
    MulAut.conj conjNMinus (conjPSLRepMinus g) = mgoPSLRep g :=
  DFunLike.congr_fun conj_conjNMinus_comp_conjPSLRepMinus g

@[simp, grind =] theorem conjNPlus_smul_infty [DecidableEq (RatFunc ℂ)] :
    conjNPlus • (∞ : OnePoint (RatFunc ℂ)) = ∞ :=
  conjNAux_smul_infty (ratFunc_X_ne_C ℂ _) ratFunc_C_sixthRootOmega_sq_sub_add_one

@[simp, grind =] theorem conjNMinus_smul_infty [DecidableEq (RatFunc ℂ)] :
    conjNMinus • (∞ : OnePoint (RatFunc ℂ)) = ∞ :=
  conjNAux_smul_infty (ratFunc_X_ne_C ℂ _) ratFunc_C_sixthRootOmega_inv_sq_sub_add_one

section EisensteinLaurent

private noncomputable def omegaEis : Complex.eisensteinSubring :=
  ⟨Complex.sixthRootOmega, Complex.sixthRootOmega_mem_eisensteinSubring⟩
private noncomputable def omegaInvEis : Complex.eisensteinSubring :=
  ⟨Complex.sixthRootOmega⁻¹, Complex.sixthRootOmega_inv_mem_eisensteinSubring⟩

private lemma omegaEis_sq_sub_add_one : omegaEis ^ 2 - omegaEis + 1 = 0 :=
  Subtype.ext (by simpa [omegaEis] using Complex.sixthRootOmega_sq_sub_add_one)
private lemma omegaInvEis_sq_sub_add_one : omegaInvEis ^ 2 - omegaInvEis + 1 = 0 :=
  Subtype.ext (by simpa [omegaInvEis] using Complex.sixthRootOmega_inv_sq_sub_add_one)

private lemma isUnit_omegaEis : IsUnit omegaEis :=
  ⟨⟨omegaEis, omegaInvEis, Subtype.ext (mul_inv_cancel₀ Complex.sixthRootOmega_ne_zero),
    Subtype.ext (inv_mul_cancel₀ Complex.sixthRootOmega_ne_zero)⟩, rfl⟩
private lemma isUnit_omegaInvEis : IsUnit omegaInvEis :=
  ⟨⟨omegaInvEis, omegaEis, Subtype.ext (inv_mul_cancel₀ Complex.sixthRootOmega_ne_zero),
    Subtype.ext (mul_inv_cancel₀ Complex.sixthRootOmega_ne_zero)⟩, rfl⟩

private lemma laurent_T_one_mul_neg_one {R : Type*} [CommRing R] :
    (LaurentPolynomial.T 1 : LaurentPolynomial R) * LaurentPolynomial.T (-1) = 1 := by
  rw [← LaurentPolynomial.T_add, add_neg_cancel, LaurentPolynomial.T_zero]

private lemma laurent_T_neg_one_mul_one {R : Type*} [CommRing R] :
    (LaurentPolynomial.T (-1) : LaurentPolynomial R) * LaurentPolynomial.T 1 = 1 := by
  rw [← LaurentPolynomial.T_add, neg_add_cancel, LaurentPolynomial.T_zero]

private lemma isUnit_det_conjSEisLaurent (ζ : Complex.eisensteinSubring) (hζ : IsUnit ζ) :
    IsUnit (1 * (-1) - (LaurentPolynomial.T (-1) : LaurentPolynomial Complex.eisensteinSubring) *
      (-LaurentPolynomial.T 1 + LaurentPolynomial.C ζ)) := by
  have hd : 1 * (-1) - (LaurentPolynomial.T (-1) : LaurentPolynomial Complex.eisensteinSubring) *
      (-LaurentPolynomial.T 1 + LaurentPolynomial.C ζ) =
      -LaurentPolynomial.C ζ * LaurentPolynomial.T (-1) := by
    calc
      1 * (-1) - LaurentPolynomial.T (-1) * (-LaurentPolynomial.T 1 + LaurentPolynomial.C ζ)
          = -1 + LaurentPolynomial.T (-1) * LaurentPolynomial.T 1 -
            LaurentPolynomial.T (-1) * LaurentPolynomial.C ζ := by ring
      _ = -LaurentPolynomial.C ζ * LaurentPolynomial.T (-1) := by
          rw [laurent_T_neg_one_mul_one]; ring
  rw [hd]; exact (hζ.map LaurentPolynomial.C).neg.mul (LaurentPolynomial.isUnit_T (-1))

private noncomputable def quantTEisLaurent : PGL(2, LaurentPolynomial Complex.eisensteinSubring) :=
  mkFinTwo (LaurentPolynomial.T 1) 1 0 1 (by simpa using LaurentPolynomial.isUnit_T 1)

private noncomputable def conjSEisLaurentAux (ζ : Complex.eisensteinSubring) (hζ : IsUnit ζ) :
    PGL(2, LaurentPolynomial Complex.eisensteinSubring) :=
  mkFinTwo 1 (LaurentPolynomial.T (-1)) (-LaurentPolynomial.T 1 + LaurentPolynomial.C ζ) (-1)
    (isUnit_det_conjSEisLaurent ζ hζ)

private noncomputable def conjLEisLaurentAux (ζ : Complex.eisensteinSubring) (hζ : IsUnit ζ) :
    PGL(2, LaurentPolynomial Complex.eisensteinSubring) :=
  mkFinTwo (LaurentPolynomial.C ζ) 0 (-LaurentPolynomial.T 1 + LaurentPolynomial.C ζ) (-1) (by
    rw [show (LaurentPolynomial.C ζ : LaurentPolynomial Complex.eisensteinSubring) * (-1) -
      0 * (-LaurentPolynomial.T 1 + LaurentPolynomial.C ζ) = -LaurentPolynomial.C ζ by ring]
    exact (hζ.map LaurentPolynomial.C).neg)

private lemma conjSEisLaurentAux_sq (ζ : Complex.eisensteinSubring) (hζ : IsUnit ζ) :
    conjSEisLaurentAux ζ hζ ^ 2 = 1 := by
  rw [conjSEisLaurentAux, sq, mkFinTwo_mul]
  exact mkFinTwo_eq_one_of_diag _ (by ring) (by ring) (by ring)

private lemma quantTEisLaurent_mul_conjSEisLaurentAux (ζ : Complex.eisensteinSubring)
    (hζ : IsUnit ζ) : quantTEisLaurent * conjSEisLaurentAux ζ hζ = conjLEisLaurentAux ζ hζ := by
  rw [quantTEisLaurent, conjSEisLaurentAux, conjLEisLaurentAux, mkFinTwo_mul,
    mkFinTwo_eq_mkFinTwo_iff]
  refine ⟨1, ?_, ?_, ?_, ?_⟩
  · simp only [Units.val_one, mul_one]; ring
  · simp only [Units.val_one, mul_one]
    rw [show LaurentPolynomial.T 1 * LaurentPolynomial.T (-1) + 1 * (-1) =
      (LaurentPolynomial.T 1 : LaurentPolynomial Complex.eisensteinSubring) *
        LaurentPolynomial.T (-1) - 1 by ring, laurent_T_one_mul_neg_one, sub_self]
  · simp only [Units.val_one, mul_one]; ring
  · simp only [Units.val_one, mul_one]; ring

private lemma conjLEisLaurentAux_pow_three (ζ : Complex.eisensteinSubring) (hζ : IsUnit ζ)
    (hcyc : ζ ^ 2 - ζ + 1 = 0) : conjLEisLaurentAux ζ hζ ^ 3 = 1 := by
  have hC : (LaurentPolynomial.C ζ : LaurentPolynomial Complex.eisensteinSubring) ^ 2 -
      LaurentPolynomial.C ζ + 1 = 0 := by
    rw [← map_pow, ← map_sub, ← map_one LaurentPolynomial.C, ← map_add, hcyc, map_zero]
  rw [conjLEisLaurentAux, show (3 : ℕ) = 2 + 1 from rfl, pow_add, pow_one, sq,
    mkFinTwo_mul, mkFinTwo_mul]
  exact mkFinTwo_eq_one_of_diag _ (by ring)
    (by linear_combination (-LaurentPolynomial.T 1 + LaurentPolynomial.C ζ) * hC)
    (by linear_combination (LaurentPolynomial.C ζ + 1) * hC)

/-- Positive sixth-root conjugate representation lifted to `PGL(2, ℤ[ω][q, 1/q])`. -/
noncomputable def conjPSLRepPlusLaurent :
    PSL(2, ℤ) →* PGL(2, LaurentPolynomial Complex.eisensteinSubring) :=
  psl2zLiftST (conjSEisLaurentAux omegaEis isUnit_omegaEis) quantTEisLaurent
    (conjSEisLaurentAux_sq omegaEis isUnit_omegaEis)
    (by rw [quantTEisLaurent_mul_conjSEisLaurentAux,
        conjLEisLaurentAux_pow_three omegaEis isUnit_omegaEis omegaEis_sq_sub_add_one])

/-- Negative sixth-root conjugate representation lifted to `PGL(2, ℤ[ω][q, 1/q])`. -/
noncomputable def conjPSLRepMinusLaurent :
    PSL(2, ℤ) →* PGL(2, LaurentPolynomial Complex.eisensteinSubring) :=
  psl2zLiftST (conjSEisLaurentAux omegaInvEis isUnit_omegaInvEis) quantTEisLaurent
    (conjSEisLaurentAux_sq omegaInvEis isUnit_omegaInvEis)
    (by rw [quantTEisLaurent_mul_conjSEisLaurentAux,
        conjLEisLaurentAux_pow_three omegaInvEis isUnit_omegaInvEis omegaInvEis_sq_sub_add_one])

@[simp, grind =] theorem conjPSLRepPlusLaurent_pslS :
    conjPSLRepPlusLaurent pslS =
      mkFinTwo 1 (LaurentPolynomial.T (-1))
        (-LaurentPolynomial.T 1 + LaurentPolynomial.C ⟨Complex.sixthRootOmega,
          Complex.sixthRootOmega_mem_eisensteinSubring⟩) (-1) (by
            have h1 := laurent_T_neg_one_mul_one (R := Complex.eisensteinSubring)
            have hd : 1 * (-1) -
                (LaurentPolynomial.T (-1) : LaurentPolynomial Complex.eisensteinSubring) *
                  (-LaurentPolynomial.T 1 + LaurentPolynomial.C ⟨Complex.sixthRootOmega,
                    Complex.sixthRootOmega_mem_eisensteinSubring⟩) =
                -LaurentPolynomial.C omegaEis * LaurentPolynomial.T (-1) := by
              calc
                1 * (-1) - LaurentPolynomial.T (-1) *
                    (-LaurentPolynomial.T 1 + LaurentPolynomial.C omegaEis)
                    = -1 + LaurentPolynomial.T (-1) * LaurentPolynomial.T 1 -
                      LaurentPolynomial.T (-1) * LaurentPolynomial.C omegaEis := by ring
                _ = -LaurentPolynomial.C omegaEis * LaurentPolynomial.T (-1) := by
                    rw [h1]; ring
            rw [hd]
            exact (isUnit_omegaEis.map LaurentPolynomial.C).neg.mul
              (LaurentPolynomial.isUnit_T (-1))) := by
  rw [conjPSLRepPlusLaurent, psl2zLiftST_pslS, conjSEisLaurentAux]; rfl

@[simp, grind =] theorem conjPSLRepPlusLaurent_pslT :
    conjPSLRepPlusLaurent pslT =
      mkFinTwo (LaurentPolynomial.T 1) 1 0 1 (by simpa using LaurentPolynomial.isUnit_T 1) := by
  rw [conjPSLRepPlusLaurent, psl2zLiftST_pslT, quantTEisLaurent]

@[simp, grind =] theorem conjPSLRepMinusLaurent_pslS :
    conjPSLRepMinusLaurent pslS =
      mkFinTwo 1 (LaurentPolynomial.T (-1))
        (-LaurentPolynomial.T 1 + LaurentPolynomial.C ⟨Complex.sixthRootOmega⁻¹,
          Complex.sixthRootOmega_inv_mem_eisensteinSubring⟩) (-1) (by
            have h1 := laurent_T_neg_one_mul_one (R := Complex.eisensteinSubring)
            have hd : 1 * (-1) -
                (LaurentPolynomial.T (-1) : LaurentPolynomial Complex.eisensteinSubring) *
                  (-LaurentPolynomial.T 1 + LaurentPolynomial.C ⟨Complex.sixthRootOmega⁻¹,
                    Complex.sixthRootOmega_inv_mem_eisensteinSubring⟩) =
                -LaurentPolynomial.C omegaInvEis * LaurentPolynomial.T (-1) := by
              calc
                1 * (-1) - LaurentPolynomial.T (-1) *
                    (-LaurentPolynomial.T 1 + LaurentPolynomial.C omegaInvEis)
                    = -1 + LaurentPolynomial.T (-1) * LaurentPolynomial.T 1 -
                      LaurentPolynomial.T (-1) * LaurentPolynomial.C omegaInvEis := by ring
                _ = -LaurentPolynomial.C omegaInvEis * LaurentPolynomial.T (-1) := by
                    rw [h1]; ring
            rw [hd]
            exact (isUnit_omegaInvEis.map LaurentPolynomial.C).neg.mul
              (LaurentPolynomial.isUnit_T (-1))) := by
  rw [conjPSLRepMinusLaurent, psl2zLiftST_pslS, conjSEisLaurentAux]; rfl

@[simp, grind =] theorem conjPSLRepMinusLaurent_pslT :
    conjPSLRepMinusLaurent pslT =
      mkFinTwo (LaurentPolynomial.T 1) 1 0 1 (by simpa using LaurentPolynomial.isUnit_T 1) := by
  rw [conjPSLRepMinusLaurent, psl2zLiftST_pslT, quantTEisLaurent]

/-- Canonical ring homomorphism `LaurentPolynomial Complex.eisensteinSubring →+* RatFunc ℂ`
sending constants in `ℤ[ω]` via `RatFunc.C` and `T 1 ↦ RatFunc.X`. -/
noncomputable def laurentEisensteinToRatFunc :
    LaurentPolynomial Complex.eisensteinSubring →+* RatFunc ℂ :=
  LaurentPolynomial.eval₂ (RatFunc.C.comp Complex.eisensteinSubring.subtype)
    (Units.mk0 (RatFunc.X : RatFunc ℂ) RatFunc.X_ne_zero)
/-- Explicit definition of `ModularGroup.laurentEisensteinToRatFunc`. -/
theorem laurentEisensteinToRatFunc_def :
    laurentEisensteinToRatFunc =
      LaurentPolynomial.eval₂ (RatFunc.C.comp Complex.eisensteinSubring.subtype)
        (Units.mk0 (RatFunc.X : RatFunc ℂ) RatFunc.X_ne_zero) := by rfl

@[simp, grind =] theorem laurentEisensteinToRatFunc_C (a : Complex.eisensteinSubring) :
    laurentEisensteinToRatFunc (LaurentPolynomial.C a) = RatFunc.C (a : ℂ) := by
  rw [laurentEisensteinToRatFunc_def, LaurentPolynomial.eval₂_C]; rfl

@[simp, grind =] theorem laurentEisensteinToRatFunc_T (n : ℤ) :
    laurentEisensteinToRatFunc (LaurentPolynomial.T n) = (RatFunc.X : RatFunc ℂ) ^ n := by
  rw [laurentEisensteinToRatFunc_def, LaurentPolynomial.eval₂_T, Units.val_zpow_eq_zpow_val,
    Units.val_mk0]

/-- Compatibility of `conjPSLRepPlusLaurent` with `conjPSLRepPlus` along
`laurentEisensteinToRatFunc`. -/
@[simp] theorem map_conjPSLRepPlusLaurent (g : PSL(2, ℤ)) :
    Matrix.ProjGenLinGroup.map laurentEisensteinToRatFunc (conjPSLRepPlusLaurent g) =
      conjPSLRepPlus g := by
  suffices (Matrix.ProjGenLinGroup.map (n := Fin 2) laurentEisensteinToRatFunc).comp
      conjPSLRepPlusLaurent = conjPSLRepPlus from DFunLike.congr_fun this g
  refine MonoidHom.eq_of_eqOn_dense TauCeti.ModularGroup.closure_coe_S_coe_T ?_
  rintro _ (rfl | rfl)
  · rw [MonoidHom.comp_apply, ← pslS_def, conjPSLRepPlusLaurent_pslS, conjPSLRepPlus_pslS,
      quantSPlus_def]
    simp
  · rw [MonoidHom.comp_apply, ← pslT_def, conjPSLRepPlusLaurent_pslT, conjPSLRepPlus_pslT,
      quantT_def]
    simp

/-- Compatibility of `conjPSLRepMinusLaurent` with `conjPSLRepMinus` along
`laurentEisensteinToRatFunc`. -/
@[simp] theorem map_conjPSLRepMinusLaurent (g : PSL(2, ℤ)) :
    Matrix.ProjGenLinGroup.map laurentEisensteinToRatFunc (conjPSLRepMinusLaurent g) =
      conjPSLRepMinus g := by
  suffices (Matrix.ProjGenLinGroup.map (n := Fin 2) laurentEisensteinToRatFunc).comp
      conjPSLRepMinusLaurent = conjPSLRepMinus from DFunLike.congr_fun this g
  refine MonoidHom.eq_of_eqOn_dense TauCeti.ModularGroup.closure_coe_S_coe_T ?_
  rintro _ (rfl | rfl)
  · rw [MonoidHom.comp_apply, ← pslS_def, conjPSLRepMinusLaurent_pslS, conjPSLRepMinus_pslS,
      quantSMinus_def]
    simp
  · rw [MonoidHom.comp_apply, ← pslT_def, conjPSLRepMinusLaurent_pslT, conjPSLRepMinus_pslT,
      quantT_def]
    simp

end EisensteinLaurent

end ModularGroup

end Papers.arxiv_2509_06036
