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
# Complex and Real Parameter Specializations of Quantization Representations

Specializations at `q = r` of the Morier-Genoud–Ovsienko quantization representation `Ψ` and the
Topkara–Uludağ conjugate representations `Ψ^±` to `PGL(2, ℂ)` (for `r : ℂ`, `r ≠ 0` on
`PSL(2, ℤ)` and additionally `r ^ 2 - r + 1 ≠ 0` on `PGL(2, ℤ)`) and `PGL(2, ℝ)` (for `r : ℝ`,
`r ≠ 0` on `PSL(2, ℤ)`), together with specialized inner conjugators and Möbius actions
(`arXiv:2509.06036v1`, Sections 2, 4 & 5.2).

## Main declarations

* `ModularGroup.specT`, `ModularGroup.specS`, `ModularGroup.specL`, `ModularGroup.specSPlus`,
  `ModularGroup.specSMinus`, `ModularGroup.specLPlus`, `ModularGroup.specLMinus`: specialized
  complex `PSL(2, ℤ)` quantization generators and their Möbius actions on `OnePoint ℂ`.
* `ModularGroup.mgoSpecPSLRep`, `ModularGroup.conjSpecPSLRepPlus`,
  `ModularGroup.conjSpecPSLRepMinus`: specialized complex `PSL(2, ℤ)` representations `Ψ_r`,
  `Ψ_r^+`, `Ψ_r^-` (`r ≠ 0`), intertwined by `ModularGroup.specNPlus` (`r ≠ ω`) and
  `ModularGroup.specNMinus` (`r ≠ ω⁻¹`).
* `ModularGroup.specU`, `ModularGroup.specV`, `ModularGroup.specK`, `ModularGroup.specVPlus`,
  `ModularGroup.specVMinus`, `ModularGroup.specUPlus`, `ModularGroup.specUMinus`,
  `ModularGroup.specKPlus`, `ModularGroup.specKMinus`, `ModularGroup.mgoSpecPGLRep`,
  `ModularGroup.conjSpecPGLRepPlus`, `ModularGroup.conjSpecPGLRepMinus`: specialized complex
  `PGL(2, ℤ)` generators and representations (`r ≠ 0`, `r ^ 2 - r + 1 ≠ 0`).
* `ModularGroup.specTReal`, `ModularGroup.specSReal`, `ModularGroup.specLReal`,
  `ModularGroup.mgoSpecPSLRepReal`: specialized real `PSL(2, ℤ)` representation `PSL(2, ℤ) →*
  PGL(2, ℝ)`, compatible with `mgoSpecPSLRep` via `ModularGroup.map_mgoSpecPSLRepReal`.

## Source correspondence

* `arXiv:2509.06036v1`, Section 2 (Remark, lines 647–648): parameter constraints `r ≠ 0` and
  `r ^ 2 - r + 1 ≠ 0` for extending `Ψ_r` and `Ψ_r^±` to `PGL(2, ℤ)`.
* `arXiv:2509.06036v1`, Section 4 (lines 1158–1180) and Section 5.2: specialized generators and
  homomorphisms `Ψ_r`, `Ψ_r^±` over `ℂ` and `ℝ`.
-/

public section

open OnePoint
open Matrix.ProjectiveSpecialLinearGroup (toPGL)
open scoped MatrixGroups

namespace Papers.arxiv_2509_06036

open Papers.arxiv_2509_06036.Matrix.ProjGenLinGroup (mkFinTwo)
open ModularGroup.QuantAux

namespace ModularGroup

/-! ### 1. Complex `PSL(2, ℤ)` specializations (`r : ℂ`, `r ≠ 0`) -/

/-- Specialized translation generator `T_r = [[r, 1], [0, 1]]` in `PGL(2, ℂ)` (`x ↦ 1 + r x`). -/
noncomputable def specT (r : ℂ) (hr : r ≠ 0) : PGL(2, ℂ) :=
  mkFinTwo r 1 0 1 (by simpa using hr.isUnit)
/-- Explicit definition of `ModularGroup.specT`. -/
theorem specT_def (r : ℂ) (hr : r ≠ 0) :
    specT r hr = mkFinTwo r 1 0 1 (by simpa using hr.isUnit) := by rfl

/-- Specialized inversion generator `S_r = [[0, -1], [r, 0]]` in `PGL(2, ℂ)` (`x ↦ -1 / (r x)`). -/
noncomputable def specS (r : ℂ) (hr : r ≠ 0) : PGL(2, ℂ) :=
  mkFinTwo 0 (-1) r 0 (by simpa using hr.isUnit)
/-- Explicit definition of `ModularGroup.specS`. -/
theorem specS_def (r : ℂ) (hr : r ≠ 0) :
    specS r hr = mkFinTwo 0 (-1) r 0 (by simpa using hr.isUnit) := by rfl

/-- Specialized order-three generator `L = [[1, -1], [1, 0]]` in `PGL(2, ℂ)` (`x ↦ 1 - 1 / x`). -/
noncomputable def specL : PGL(2, ℂ) := mkFinTwo (1 : ℂ) (-1) 1 0 (by norm_num)
/-- Explicit definition of `ModularGroup.specL`. -/
theorem specL_def : specL = mkFinTwo (1 : ℂ) (-1) 1 0 (by norm_num) := by rfl

/-- Specialized positive conjugate inversion `S_r^+ = [[1, r⁻¹], [-r + ω, -1]]` in `PGL(2, ℂ)`. -/
noncomputable def specSPlus (r : ℂ) (hr : r ≠ 0) : PGL(2, ℂ) :=
  mkFinTwo 1 r⁻¹ (-r + Complex.sixthRootOmega) (-1)
    (isUnit_det_conjS hr Complex.sixthRootOmega_sq_sub_add_one)
/-- Explicit definition of `ModularGroup.specSPlus`. -/
theorem specSPlus_def (r : ℂ) (hr : r ≠ 0) :
    specSPlus r hr = mkFinTwo 1 r⁻¹ (-r + Complex.sixthRootOmega) (-1)
      (isUnit_det_conjS hr Complex.sixthRootOmega_sq_sub_add_one) := by rfl

/-- Specialized negative conjugate inversion `S_r^- = [[1, r⁻¹], [-r + ω⁻¹, -1]]` in `PGL(2, ℂ)`. -/
noncomputable def specSMinus (r : ℂ) (hr : r ≠ 0) : PGL(2, ℂ) :=
  mkFinTwo 1 r⁻¹ (-r + Complex.sixthRootOmega⁻¹) (-1)
    (isUnit_det_conjS hr Complex.sixthRootOmega_inv_sq_sub_add_one)
/-- Explicit definition of `ModularGroup.specSMinus`. -/
theorem specSMinus_def (r : ℂ) (hr : r ≠ 0) :
    specSMinus r hr = mkFinTwo 1 r⁻¹ (-r + Complex.sixthRootOmega⁻¹) (-1)
      (isUnit_det_conjS hr Complex.sixthRootOmega_inv_sq_sub_add_one) := by rfl

/-- Specialized positive conjugate order-three element `L_r^+ = [[ω, 0], [-r + ω, -1]]` in
`PGL(2, ℂ)`. -/
noncomputable def specLPlus (r : ℂ) : PGL(2, ℂ) :=
  mkFinTwo Complex.sixthRootOmega 0 (-r + Complex.sixthRootOmega) (-1)
    (isUnit_det_conjL Complex.sixthRootOmega_sq_sub_add_one)
/-- Explicit definition of `ModularGroup.specLPlus`. -/
theorem specLPlus_def (r : ℂ) :
    specLPlus r = mkFinTwo Complex.sixthRootOmega 0 (-r + Complex.sixthRootOmega) (-1)
      (isUnit_det_conjL Complex.sixthRootOmega_sq_sub_add_one) := by rfl

/-- Specialized negative conjugate order-three element `L_r^- = [[ω⁻¹, 0], [-r + ω⁻¹, -1]]` in
`PGL(2, ℂ)`. -/
noncomputable def specLMinus (r : ℂ) : PGL(2, ℂ) :=
  mkFinTwo Complex.sixthRootOmega⁻¹ 0 (-r + Complex.sixthRootOmega⁻¹) (-1)
    (isUnit_det_conjL Complex.sixthRootOmega_inv_sq_sub_add_one)
/-- Explicit definition of `ModularGroup.specLMinus`. -/
theorem specLMinus_def (r : ℂ) :
    specLMinus r = mkFinTwo Complex.sixthRootOmega⁻¹ 0 (-r + Complex.sixthRootOmega⁻¹) (-1)
      (isUnit_det_conjL Complex.sixthRootOmega_inv_sq_sub_add_one) := by rfl

@[simp, grind =] theorem specS_sq {r : ℂ} (hr : r ≠ 0) : specS r hr ^ 2 = 1 := mgoSAux_sq hr
/-- Product relation `specT r hr * specS r hr = specL` in `PGL(2, ℂ)`. -/
theorem specT_mul_specS {r : ℂ} (hr : r ≠ 0) : specT r hr * specS r hr = specL :=
  mgoTAux_mul_mgoSAux hr
@[simp, grind =] theorem specL_pow_three : specL ^ 3 = 1 := mgoLAux_pow_three
@[simp, grind =] theorem specSPlus_sq {r : ℂ} (hr : r ≠ 0) : specSPlus r hr ^ 2 = 1 :=
  conjSAux_sq hr Complex.sixthRootOmega_sq_sub_add_one
@[simp, grind =] theorem specSMinus_sq {r : ℂ} (hr : r ≠ 0) : specSMinus r hr ^ 2 = 1 :=
  conjSAux_sq hr Complex.sixthRootOmega_inv_sq_sub_add_one
/-- Product relation `specT r hr * specSPlus r hr = specLPlus r` in `PGL(2, ℂ)`. -/
theorem specT_mul_specSPlus {r : ℂ} (hr : r ≠ 0) : specT r hr * specSPlus r hr = specLPlus r :=
  mgoTAux_mul_conjSAux hr Complex.sixthRootOmega_sq_sub_add_one
/-- Product relation `specT r hr * specSMinus r hr = specLMinus r` in `PGL(2, ℂ)`. -/
theorem specT_mul_specSMinus {r : ℂ} (hr : r ≠ 0) : specT r hr * specSMinus r hr = specLMinus r :=
  mgoTAux_mul_conjSAux hr Complex.sixthRootOmega_inv_sq_sub_add_one
@[simp, grind =] theorem specLPlus_pow_three (r : ℂ) : specLPlus r ^ 3 = 1 :=
  conjLAux_pow_three Complex.sixthRootOmega_sq_sub_add_one
@[simp, grind =] theorem specLMinus_pow_three (r : ℂ) : specLMinus r ^ 3 = 1 :=
  conjLAux_pow_three Complex.sixthRootOmega_inv_sq_sub_add_one

/-- Specialized Morier-Genoud–Ovsienko representation `Ψ_r : PSL(2, ℤ) →* PGL(2, ℂ)` (`r ≠ 0`). -/
noncomputable def mgoSpecPSLRep (r : ℂ) (hr : r ≠ 0) : PSL(2, ℤ) →* PGL(2, ℂ) :=
  psl2zLiftST (specS r hr) (specT r hr) (specS_sq hr) (by rw [specT_mul_specS, specL_pow_three])
/-- Explicit definition of `ModularGroup.mgoSpecPSLRep`. -/
theorem mgoSpecPSLRep_def (r : ℂ) (hr : r ≠ 0) :
    mgoSpecPSLRep r hr = psl2zLiftST (specS r hr) (specT r hr) (specS_sq hr)
      (by rw [specT_mul_specS, specL_pow_three]) := by rfl

/-- Specialized positive conjugate representation `Ψ_r^+ : PSL(2, ℤ) →* PGL(2, ℂ)` (`r ≠ 0`). -/
noncomputable def conjSpecPSLRepPlus (r : ℂ) (hr : r ≠ 0) : PSL(2, ℤ) →* PGL(2, ℂ) :=
  psl2zLiftST (specSPlus r hr) (specT r hr) (specSPlus_sq hr)
    (by rw [specT_mul_specSPlus, specLPlus_pow_three])
/-- Explicit definition of `ModularGroup.conjSpecPSLRepPlus`. -/
theorem conjSpecPSLRepPlus_def (r : ℂ) (hr : r ≠ 0) :
    conjSpecPSLRepPlus r hr = psl2zLiftST (specSPlus r hr) (specT r hr) (specSPlus_sq hr)
      (by rw [specT_mul_specSPlus, specLPlus_pow_three]) := by rfl

/-- Specialized negative conjugate representation `Ψ_r^- : PSL(2, ℤ) →* PGL(2, ℂ)` (`r ≠ 0`). -/
noncomputable def conjSpecPSLRepMinus (r : ℂ) (hr : r ≠ 0) : PSL(2, ℤ) →* PGL(2, ℂ) :=
  psl2zLiftST (specSMinus r hr) (specT r hr) (specSMinus_sq hr)
    (by rw [specT_mul_specSMinus, specLMinus_pow_three])
/-- Explicit definition of `ModularGroup.conjSpecPSLRepMinus`. -/
theorem conjSpecPSLRepMinus_def (r : ℂ) (hr : r ≠ 0) :
    conjSpecPSLRepMinus r hr = psl2zLiftST (specSMinus r hr) (specT r hr) (specSMinus_sq hr)
      (by rw [specT_mul_specSMinus, specLMinus_pow_three]) := by rfl

@[simp, grind =] theorem mgoSpecPSLRep_pslS {r : ℂ} (hr : r ≠ 0) :
    mgoSpecPSLRep r hr pslS = specS r hr := by rw [mgoSpecPSLRep_def, psl2zLiftST_pslS]
@[simp, grind =] theorem mgoSpecPSLRep_pslT {r : ℂ} (hr : r ≠ 0) :
    mgoSpecPSLRep r hr pslT = specT r hr := by rw [mgoSpecPSLRep_def, psl2zLiftST_pslT]
@[simp, grind =] theorem mgoSpecPSLRep_pslL {r : ℂ} (hr : r ≠ 0) :
    mgoSpecPSLRep r hr pslL = specL := by rw [mgoSpecPSLRep_def, psl2zLiftST_pslL, specT_mul_specS]
@[simp, grind =] theorem conjSpecPSLRepPlus_pslS {r : ℂ} (hr : r ≠ 0) :
    conjSpecPSLRepPlus r hr pslS = specSPlus r hr := by
  rw [conjSpecPSLRepPlus_def, psl2zLiftST_pslS]
@[simp, grind =] theorem conjSpecPSLRepPlus_pslT {r : ℂ} (hr : r ≠ 0) :
    conjSpecPSLRepPlus r hr pslT = specT r hr := by rw [conjSpecPSLRepPlus_def, psl2zLiftST_pslT]
@[simp, grind =] theorem conjSpecPSLRepPlus_pslL {r : ℂ} (hr : r ≠ 0) :
    conjSpecPSLRepPlus r hr pslL = specLPlus r := by
  rw [conjSpecPSLRepPlus_def, psl2zLiftST_pslL, specT_mul_specSPlus]
@[simp, grind =] theorem conjSpecPSLRepMinus_pslS {r : ℂ} (hr : r ≠ 0) :
    conjSpecPSLRepMinus r hr pslS = specSMinus r hr := by
  rw [conjSpecPSLRepMinus_def, psl2zLiftST_pslS]
@[simp, grind =] theorem conjSpecPSLRepMinus_pslT {r : ℂ} (hr : r ≠ 0) :
    conjSpecPSLRepMinus r hr pslT = specT r hr := by rw [conjSpecPSLRepMinus_def, psl2zLiftST_pslT]
@[simp, grind =] theorem conjSpecPSLRepMinus_pslL {r : ℂ} (hr : r ≠ 0) :
    conjSpecPSLRepMinus r hr pslL = specLMinus r := by
  rw [conjSpecPSLRepMinus_def, psl2zLiftST_pslL, specT_mul_specSMinus]

section SpecMobius
variable [DecidableEq ℂ]

@[simp, grind =] theorem specT_smul_coe {r : ℂ} (hr : r ≠ 0) (x : ℂ) :
    specT r hr • (x : OnePoint ℂ) = ((1 + r * x : ℂ) : OnePoint ℂ) := mgoTAux_smul_coe hr x
@[simp, grind =] theorem specT_smul_infty {r : ℂ} (hr : r ≠ 0) :
    specT r hr • (∞ : OnePoint ℂ) = ∞ := mgoTAux_smul_infty hr
@[simp, grind =] theorem specS_smul_coe {r x : ℂ} (hr : r ≠ 0) (hx : x ≠ 0) :
    specS r hr • (x : OnePoint ℂ) = ((-1 / (r * x) : ℂ) : OnePoint ℂ) := mgoSAux_smul_coe hr hx
@[simp, grind =] theorem specS_smul_zero {r : ℂ} (hr : r ≠ 0) :
    specS r hr • ((0 : ℂ) : OnePoint ℂ) = ∞ := mgoSAux_smul_zero hr
@[simp, grind =] theorem specS_smul_infty {r : ℂ} (hr : r ≠ 0) :
    specS r hr • (∞ : OnePoint ℂ) = ((0 : ℂ) : OnePoint ℂ) := mgoSAux_smul_infty hr
@[simp, grind =] theorem specL_smul_coe {x : ℂ} (hx : x ≠ 0) :
    specL • (x : OnePoint ℂ) = ((1 - 1 / x : ℂ) : OnePoint ℂ) := mgoLAux_smul_coe hx
@[simp, grind =] theorem specL_smul_zero : specL • ((0 : ℂ) : OnePoint ℂ) = ∞ := mgoLAux_smul_zero
@[simp, grind =] theorem specL_smul_infty : specL • (∞ : OnePoint ℂ) = ((1 : ℂ) : OnePoint ℂ) :=
  mgoLAux_smul_infty

/-- Affine Möbius action of `specSPlus r hr` away from `(-r + ω) x - 1 = 0`. -/
theorem specSPlus_smul_coe {r x : ℂ} (hr : r ≠ 0)
    (hx : (-r + Complex.sixthRootOmega) * x - 1 ≠ 0) :
    specSPlus r hr • (x : OnePoint ℂ) =
      (((x + r⁻¹) / ((-r + Complex.sixthRootOmega) * x - 1) : ℂ) : OnePoint ℂ) :=
  conjSAux_smul_coe hr Complex.sixthRootOmega_sq_sub_add_one hx

/-- Action of `specSPlus r hr` at `∞` when `r ≠ ω`. -/
theorem specSPlus_smul_infty {r : ℂ} (hr : r ≠ 0) (hrω : r ≠ Complex.sixthRootOmega) :
    specSPlus r hr • (∞ : OnePoint ℂ) =
      ((1 / (-r + Complex.sixthRootOmega) : ℂ) : OnePoint ℂ) :=
  conjSAux_smul_infty hr Complex.sixthRootOmega_sq_sub_add_one hrω

/-- Affine Möbius action of `specSMinus r hr` away from `(-r + ω⁻¹) x - 1 = 0`. -/
theorem specSMinus_smul_coe {r x : ℂ} (hr : r ≠ 0)
    (hx : (-r + Complex.sixthRootOmega⁻¹) * x - 1 ≠ 0) :
    specSMinus r hr • (x : OnePoint ℂ) =
      (((x + r⁻¹) / ((-r + Complex.sixthRootOmega⁻¹) * x - 1) : ℂ) : OnePoint ℂ) :=
  conjSAux_smul_coe hr Complex.sixthRootOmega_inv_sq_sub_add_one hx

/-- Action of `specSMinus r hr` at `∞` when `r ≠ ω⁻¹`. -/
theorem specSMinus_smul_infty {r : ℂ} (hr : r ≠ 0) (hrωi : r ≠ Complex.sixthRootOmega⁻¹) :
    specSMinus r hr • (∞ : OnePoint ℂ) =
      ((1 / (-r + Complex.sixthRootOmega⁻¹) : ℂ) : OnePoint ℂ) :=
  conjSAux_smul_infty hr Complex.sixthRootOmega_inv_sq_sub_add_one hrωi

/-- Affine Möbius action of `specLPlus r` away from `(-r + ω) x - 1 = 0`. -/
theorem specLPlus_smul_coe {r x : ℂ} (hx : (-r + Complex.sixthRootOmega) * x - 1 ≠ 0) :
    specLPlus r • (x : OnePoint ℂ) =
      (((Complex.sixthRootOmega * x) / ((-r + Complex.sixthRootOmega) * x - 1) : ℂ) :
        OnePoint ℂ) :=
  conjLAux_smul_coe Complex.sixthRootOmega_sq_sub_add_one hx

/-- Action of `specLPlus r` at `∞` when `r ≠ ω`. -/
theorem specLPlus_smul_infty {r : ℂ} (hrω : r ≠ Complex.sixthRootOmega) :
    specLPlus r • (∞ : OnePoint ℂ) =
      ((Complex.sixthRootOmega / (-r + Complex.sixthRootOmega) : ℂ) : OnePoint ℂ) :=
  conjLAux_smul_infty Complex.sixthRootOmega_sq_sub_add_one hrω

/-- Affine Möbius action of `specLMinus r` away from `(-r + ω⁻¹) x - 1 = 0`. -/
theorem specLMinus_smul_coe {r x : ℂ} (hx : (-r + Complex.sixthRootOmega⁻¹) * x - 1 ≠ 0) :
    specLMinus r • (x : OnePoint ℂ) =
      (((Complex.sixthRootOmega⁻¹ * x) / ((-r + Complex.sixthRootOmega⁻¹) * x - 1) : ℂ) :
        OnePoint ℂ) :=
  conjLAux_smul_coe Complex.sixthRootOmega_inv_sq_sub_add_one hx

/-- Action of `specLMinus r` at `∞` when `r ≠ ω⁻¹`. -/
theorem specLMinus_smul_infty {r : ℂ} (hrωi : r ≠ Complex.sixthRootOmega⁻¹) :
    specLMinus r • (∞ : OnePoint ℂ) =
      ((Complex.sixthRootOmega⁻¹ / (-r + Complex.sixthRootOmega⁻¹) : ℂ) : OnePoint ℂ) :=
  conjLAux_smul_infty Complex.sixthRootOmega_inv_sq_sub_add_one hrωi

end SpecMobius

/-- Specialized upper-triangular conjugator `[[r - ω, 1], [0, 1 - ω]]` in `PGL(2, ℂ)` (`r ≠ ω`). -/
noncomputable def specNPlus (r : ℂ) (hrω : r ≠ Complex.sixthRootOmega) : PGL(2, ℂ) :=
  mkFinTwo (r - Complex.sixthRootOmega) 1 0 (1 - Complex.sixthRootOmega)
    (isUnit_det_conjN hrω Complex.sixthRootOmega_sq_sub_add_one)
/-- Explicit definition of `ModularGroup.specNPlus`. -/
theorem specNPlus_def (r : ℂ) (hrω : r ≠ Complex.sixthRootOmega) :
    specNPlus r hrω = mkFinTwo (r - Complex.sixthRootOmega) 1 0 (1 - Complex.sixthRootOmega)
      (isUnit_det_conjN hrω Complex.sixthRootOmega_sq_sub_add_one) := by rfl

/-- Specialized upper-triangular conjugator `[[r - ω⁻¹, 1], [0, 1 - ω⁻¹]]` in `PGL(2, ℂ)`
(`r ≠ ω⁻¹`). -/
noncomputable def specNMinus (r : ℂ) (hrωi : r ≠ Complex.sixthRootOmega⁻¹) : PGL(2, ℂ) :=
  mkFinTwo (r - Complex.sixthRootOmega⁻¹) 1 0 (1 - Complex.sixthRootOmega⁻¹)
    (isUnit_det_conjN hrωi Complex.sixthRootOmega_inv_sq_sub_add_one)
/-- Explicit definition of `ModularGroup.specNMinus`. -/
theorem specNMinus_def (r : ℂ) (hrωi : r ≠ Complex.sixthRootOmega⁻¹) :
    specNMinus r hrωi = mkFinTwo (r - Complex.sixthRootOmega⁻¹) 1 0 (1 - Complex.sixthRootOmega⁻¹)
      (isUnit_det_conjN hrωi Complex.sixthRootOmega_inv_sq_sub_add_one) := by rfl

@[simp, grind =] theorem specNPlus_smul_infty [DecidableEq ℂ] {r : ℂ}
    (hrω : r ≠ Complex.sixthRootOmega) : specNPlus r hrω • (∞ : OnePoint ℂ) = ∞ :=
  conjNAux_smul_infty hrω Complex.sixthRootOmega_sq_sub_add_one

@[simp, grind =] theorem specNMinus_smul_infty [DecidableEq ℂ] {r : ℂ}
    (hrωi : r ≠ Complex.sixthRootOmega⁻¹) : specNMinus r hrωi • (∞ : OnePoint ℂ) = ∞ :=
  conjNAux_smul_infty hrωi Complex.sixthRootOmega_inv_sq_sub_add_one

/-- Conjugating `conjSpecPSLRepPlus r hr` by `specNPlus r hrω` yields `mgoSpecPSLRep r hr`. -/
@[simp] theorem conj_specNPlus_comp_conjSpecPSLRepPlus {r : ℂ} (hr : r ≠ 0)
    (hrω : r ≠ Complex.sixthRootOmega) :
    (MulAut.conj (specNPlus r hrω) : PGL(2, ℂ) →* PGL(2, ℂ)).comp (conjSpecPSLRepPlus r hr) =
      mgoSpecPSLRep r hr := by
  refine MonoidHom.eq_of_eqOn_dense TauCeti.ModularGroup.closure_coe_S_coe_T ?_
  rintro _ (rfl | rfl)
  · rw [MonoidHom.comp_apply, MonoidHom.coe_ofClass, ← pslS_def, conjSpecPSLRepPlus_pslS,
      mgoSpecPSLRep_pslS]
    exact conj_conjNAux_conjSAux hr hrω Complex.sixthRootOmega_sq_sub_add_one
  · rw [MonoidHom.comp_apply, MonoidHom.coe_ofClass, ← pslT_def, conjSpecPSLRepPlus_pslT,
      mgoSpecPSLRep_pslT]
    exact conj_conjNAux_mgoTAux hr hrω Complex.sixthRootOmega_sq_sub_add_one

/-- Conjugating `conjSpecPSLRepMinus r hr` by `specNMinus r hrωi` yields `mgoSpecPSLRep r hr`. -/
@[simp] theorem conj_specNMinus_comp_conjSpecPSLRepMinus {r : ℂ} (hr : r ≠ 0)
    (hrωi : r ≠ Complex.sixthRootOmega⁻¹) :
    (MulAut.conj (specNMinus r hrωi) : PGL(2, ℂ) →* PGL(2, ℂ)).comp (conjSpecPSLRepMinus r hr) =
      mgoSpecPSLRep r hr := by
  refine MonoidHom.eq_of_eqOn_dense TauCeti.ModularGroup.closure_coe_S_coe_T ?_
  rintro _ (rfl | rfl)
  · rw [MonoidHom.comp_apply, MonoidHom.coe_ofClass, ← pslS_def, conjSpecPSLRepMinus_pslS,
      mgoSpecPSLRep_pslS]
    exact conj_conjNAux_conjSAux hr hrωi Complex.sixthRootOmega_inv_sq_sub_add_one
  · rw [MonoidHom.comp_apply, MonoidHom.coe_ofClass, ← pslT_def, conjSpecPSLRepMinus_pslT,
      mgoSpecPSLRep_pslT]
    exact conj_conjNAux_mgoTAux hr hrωi Complex.sixthRootOmega_inv_sq_sub_add_one

/-- Pointwise conjugation of `conjSpecPSLRepPlus` by `specNPlus`. -/
theorem conj_specNPlus_conjSpecPSLRepPlus {r : ℂ} (hr : r ≠ 0)
    (hrω : r ≠ Complex.sixthRootOmega) (g : PSL(2, ℤ)) :
    MulAut.conj (specNPlus r hrω) (conjSpecPSLRepPlus r hr g) = mgoSpecPSLRep r hr g :=
  DFunLike.congr_fun (conj_specNPlus_comp_conjSpecPSLRepPlus hr hrω) g

/-- Pointwise conjugation of `conjSpecPSLRepMinus` by `specNMinus`. -/
theorem conj_specNMinus_conjSpecPSLRepMinus {r : ℂ} (hr : r ≠ 0)
    (hrωi : r ≠ Complex.sixthRootOmega⁻¹) (g : PSL(2, ℤ)) :
    MulAut.conj (specNMinus r hrωi) (conjSpecPSLRepMinus r hr g) = mgoSpecPSLRep r hr g :=
  DFunLike.congr_fun (conj_specNMinus_comp_conjSpecPSLRepMinus hr hrωi) g

/-! ### 2. Complex `PGL(2, ℤ)` specializations (`r : ℂ`, `r ≠ 0`, `r ^ 2 - r + 1 ≠ 0`) -/

/-- Specialized reciprocal involution `U_r = [[r - 1, 1], [r, 1 - r]]` in `PGL(2, ℂ)`. -/
noncomputable def specU (r : ℂ) (hcyc : r ^ 2 - r + 1 ≠ 0) : PGL(2, ℂ) :=
  mkFinTwo (r - 1) 1 r (1 - r) (isUnit_det_mgoU hcyc)
/-- Explicit definition of `ModularGroup.specU`. -/
theorem specU_def (r : ℂ) (hcyc : r ^ 2 - r + 1 ≠ 0) :
    specU r hcyc = mkFinTwo (r - 1) 1 r (1 - r) (isUnit_det_mgoU hcyc) := by rfl

/-- Specialized sign involution `V_r = [[r, 1 - r], [r - r², -r]]` in `PGL(2, ℂ)`. -/
noncomputable def specV (r : ℂ) (hr : r ≠ 0) (hcyc : r ^ 2 - r + 1 ≠ 0) : PGL(2, ℂ) :=
  mkFinTwo r (1 - r) (r - r ^ 2) (-r) (isUnit_det_mgoV hr hcyc)
/-- Explicit definition of `ModularGroup.specV`. -/
theorem specV_def (r : ℂ) (hr : r ≠ 0) (hcyc : r ^ 2 - r + 1 ≠ 0) :
    specV r hr hcyc = mkFinTwo r (1 - r) (r - r ^ 2) (-r) (isUnit_det_mgoV hr hcyc) := by rfl

/-- Specialized reflection involution `K_r = [[1, -r], [1 - r, -1]]` in `PGL(2, ℂ)`. -/
noncomputable def specK (r : ℂ) (hcyc : r ^ 2 - r + 1 ≠ 0) : PGL(2, ℂ) :=
  mkFinTwo 1 (-r) (1 - r) (-1) (isUnit_det_mgoK hcyc)
/-- Explicit definition of `ModularGroup.specK`. -/
theorem specK_def (r : ℂ) (hcyc : r ^ 2 - r + 1 ≠ 0) :
    specK r hcyc = mkFinTwo 1 (-r) (1 - r) (-1) (isUnit_det_mgoK hcyc) := by rfl

/-- Specialized positive conjugate sign involution
`V_r^+ = [[1, (1 + r⁻¹) / (r - ω)], [1 - r, -1]]` in `PGL(2, ℂ)`. -/
noncomputable def specVPlus (r : ℂ) (hr : r ≠ 0) (hcyc : r ^ 2 - r + 1 ≠ 0) : PGL(2, ℂ) :=
  mkFinTwo 1 ((1 + r⁻¹) / (r - Complex.sixthRootOmega)) (1 - r) (-1)
    (isUnit_det_conjV hr hcyc Complex.sixthRootOmega_sq_sub_add_one)
/-- Explicit definition of `ModularGroup.specVPlus`. -/
theorem specVPlus_def (r : ℂ) (hr : r ≠ 0) (hcyc : r ^ 2 - r + 1 ≠ 0) :
    specVPlus r hr hcyc = mkFinTwo 1 ((1 + r⁻¹) / (r - Complex.sixthRootOmega)) (1 - r) (-1)
      (isUnit_det_conjV hr hcyc Complex.sixthRootOmega_sq_sub_add_one) := by rfl

/-- Specialized negative conjugate sign involution
`V_r^- = [[1, (1 + r⁻¹) / (r - ω⁻¹)], [1 - r, -1]]` in `PGL(2, ℂ)`. -/
noncomputable def specVMinus (r : ℂ) (hr : r ≠ 0) (hcyc : r ^ 2 - r + 1 ≠ 0) : PGL(2, ℂ) :=
  mkFinTwo 1 ((1 + r⁻¹) / (r - Complex.sixthRootOmega⁻¹)) (1 - r) (-1)
    (isUnit_det_conjV hr hcyc Complex.sixthRootOmega_inv_sq_sub_add_one)
/-- Explicit definition of `ModularGroup.specVMinus`. -/
theorem specVMinus_def (r : ℂ) (hr : r ≠ 0) (hcyc : r ^ 2 - r + 1 ≠ 0) :
    specVMinus r hr hcyc = mkFinTwo 1 ((1 + r⁻¹) / (r - Complex.sixthRootOmega⁻¹)) (1 - r) (-1)
      (isUnit_det_conjV hr hcyc Complex.sixthRootOmega_inv_sq_sub_add_one) := by rfl

/-- Specialized positive conjugate reciprocal involution
`U_r^+ = S_r^+ * V_r^+` (`[[r - ω, ω + 1], [r² ω² + r, -r + ω]]`) in `PGL(2, ℂ)`. -/
noncomputable def specUPlus (r : ℂ) (hr : r ≠ 0) (hcyc : r ^ 2 - r + 1 ≠ 0) : PGL(2, ℂ) :=
  specSPlus r hr * specVPlus r hr hcyc
/-- Explicit definition of `ModularGroup.specUPlus`. -/
theorem specUPlus_def (r : ℂ) (hr : r ≠ 0) (hcyc : r ^ 2 - r + 1 ≠ 0) :
    specUPlus r hr hcyc = specSPlus r hr * specVPlus r hr hcyc := by rfl

/-- Matrix form `[[r - ω, ω + 1], [r² ω² + r, -r + ω]]` of `ModularGroup.specUPlus`. -/
theorem specUPlus_eq_mkFinTwo (r : ℂ) (hr : r ≠ 0) (hcyc : r ^ 2 - r + 1 ≠ 0) :
    specUPlus r hr hcyc = mkFinTwo (r - Complex.sixthRootOmega) (Complex.sixthRootOmega + 1)
      (r ^ 2 * Complex.sixthRootOmega ^ 2 + r) (-r + Complex.sixthRootOmega)
      (isUnit_det_conjU hcyc Complex.sixthRootOmega_sq_sub_add_one) := by
  rw [specUPlus_def, specSPlus_def, specVPlus_def]
  exact conjSAux_mul_conjVAux hr hcyc Complex.sixthRootOmega_sq_sub_add_one

/-- Specialized negative conjugate reciprocal involution
`U_r^- = S_r^- * V_r^-` (`[[r - ω⁻¹, ω⁻¹ + 1], [r² ω⁻² + r, -r + ω⁻¹]]`) in `PGL(2, ℂ)`. -/
noncomputable def specUMinus (r : ℂ) (hr : r ≠ 0) (hcyc : r ^ 2 - r + 1 ≠ 0) : PGL(2, ℂ) :=
  specSMinus r hr * specVMinus r hr hcyc
/-- Explicit definition of `ModularGroup.specUMinus`. -/
theorem specUMinus_def (r : ℂ) (hr : r ≠ 0) (hcyc : r ^ 2 - r + 1 ≠ 0) :
    specUMinus r hr hcyc = specSMinus r hr * specVMinus r hr hcyc := by rfl

/-- Matrix form `[[r - ω⁻¹, ω⁻¹ + 1], [r² ω⁻² + r, -r + ω⁻¹]]` of `ModularGroup.specUMinus`. -/
theorem specUMinus_eq_mkFinTwo (r : ℂ) (hr : r ≠ 0) (hcyc : r ^ 2 - r + 1 ≠ 0) :
    specUMinus r hr hcyc = mkFinTwo (r - Complex.sixthRootOmega⁻¹) (Complex.sixthRootOmega⁻¹ + 1)
      (r ^ 2 * (Complex.sixthRootOmega⁻¹) ^ 2 + r) (-r + Complex.sixthRootOmega⁻¹)
      (isUnit_det_conjU hcyc Complex.sixthRootOmega_inv_sq_sub_add_one) := by
  rw [specUMinus_def, specSMinus_def, specVMinus_def]
  exact conjSAux_mul_conjVAux hr hcyc Complex.sixthRootOmega_inv_sq_sub_add_one

/-- Specialized positive conjugate reflection involution
`K_r^+ = [[1, -1 + r (1 + 1 / r) / (r - ω)], [1 - r, -1]]` in `PGL(2, ℂ)`. -/
noncomputable def specKPlus (r : ℂ) (hr : r ≠ 0) (hcyc : r ^ 2 - r + 1 ≠ 0) : PGL(2, ℂ) :=
  mkFinTwo 1 (-1 + r * (1 + 1 / r) / (r - Complex.sixthRootOmega)) (1 - r) (-1)
    (isUnit_det_conjK hr hcyc Complex.sixthRootOmega_sq_sub_add_one)
/-- Explicit definition of `ModularGroup.specKPlus`. -/
theorem specKPlus_def (r : ℂ) (hr : r ≠ 0) (hcyc : r ^ 2 - r + 1 ≠ 0) :
    specKPlus r hr hcyc = mkFinTwo 1 (-1 + r * (1 + 1 / r) / (r - Complex.sixthRootOmega))
      (1 - r) (-1) (isUnit_det_conjK hr hcyc Complex.sixthRootOmega_sq_sub_add_one) := by rfl

/-- Specialized negative conjugate reflection involution
`K_r^- = [[1, -1 + r (1 + 1 / r) / (r - ω⁻¹)], [1 - r, -1]]` in `PGL(2, ℂ)`. -/
noncomputable def specKMinus (r : ℂ) (hr : r ≠ 0) (hcyc : r ^ 2 - r + 1 ≠ 0) : PGL(2, ℂ) :=
  mkFinTwo 1 (-1 + r * (1 + 1 / r) / (r - Complex.sixthRootOmega⁻¹)) (1 - r) (-1)
    (isUnit_det_conjK hr hcyc Complex.sixthRootOmega_inv_sq_sub_add_one)
/-- Explicit definition of `ModularGroup.specKMinus`. -/
theorem specKMinus_def (r : ℂ) (hr : r ≠ 0) (hcyc : r ^ 2 - r + 1 ≠ 0) :
    specKMinus r hr hcyc = mkFinTwo 1 (-1 + r * (1 + 1 / r) / (r - Complex.sixthRootOmega⁻¹))
      (1 - r) (-1) (isUnit_det_conjK hr hcyc Complex.sixthRootOmega_inv_sq_sub_add_one) := by rfl

@[simp, grind =] theorem specU_sq {r : ℂ} (hcyc : r ^ 2 - r + 1 ≠ 0) : specU r hcyc ^ 2 = 1 :=
  mgoUAux_sq hcyc
@[simp, grind =] theorem specV_sq {r : ℂ} (hr : r ≠ 0) (hcyc : r ^ 2 - r + 1 ≠ 0) :
    specV r hr hcyc ^ 2 = 1 := mgoVAux_sq hr hcyc
@[simp, grind =] theorem specK_sq {r : ℂ} (hcyc : r ^ 2 - r + 1 ≠ 0) : specK r hcyc ^ 2 = 1 :=
  mgoKAux_sq hcyc
/-- Product relation `specT r hr * specV r hr hcyc = specK r hcyc` in `PGL(2, ℂ)`. -/
theorem specT_mul_specV {r : ℂ} (hr : r ≠ 0) (hcyc : r ^ 2 - r + 1 ≠ 0) :
    specT r hr * specV r hr hcyc = specK r hcyc := mgoTAux_mul_mgoVAux hr hcyc
/-- Product relation `specS r hr * specV r hr hcyc = specU r hcyc` in `PGL(2, ℂ)`. -/
theorem specS_mul_specV {r : ℂ} (hr : r ≠ 0) (hcyc : r ^ 2 - r + 1 ≠ 0) :
    specS r hr * specV r hr hcyc = specU r hcyc := mgoSAux_mul_mgoVAux hr hcyc
@[simp, grind =] theorem specVPlus_sq {r : ℂ} (hr : r ≠ 0) (hcyc : r ^ 2 - r + 1 ≠ 0) :
    specVPlus r hr hcyc ^ 2 = 1 := conjVAux_sq hr hcyc Complex.sixthRootOmega_sq_sub_add_one
@[simp, grind =] theorem specVMinus_sq {r : ℂ} (hr : r ≠ 0) (hcyc : r ^ 2 - r + 1 ≠ 0) :
    specVMinus r hr hcyc ^ 2 = 1 := conjVAux_sq hr hcyc Complex.sixthRootOmega_inv_sq_sub_add_one
/-- Product relation `specT r hr * specVPlus r hr hcyc = specKPlus r hr hcyc` in `PGL(2, ℂ)`. -/
theorem specT_mul_specVPlus {r : ℂ} (hr : r ≠ 0) (hcyc : r ^ 2 - r + 1 ≠ 0) :
    specT r hr * specVPlus r hr hcyc = specKPlus r hr hcyc :=
  mgoTAux_mul_conjVAux hr hcyc Complex.sixthRootOmega_sq_sub_add_one
/-- Product relation `specT r hr * specVMinus r hr hcyc = specKMinus r hr hcyc` in `PGL(2, ℂ)`. -/
theorem specT_mul_specVMinus {r : ℂ} (hr : r ≠ 0) (hcyc : r ^ 2 - r + 1 ≠ 0) :
    specT r hr * specVMinus r hr hcyc = specKMinus r hr hcyc :=
  mgoTAux_mul_conjVAux hr hcyc Complex.sixthRootOmega_inv_sq_sub_add_one
/-- Product relation `specSPlus r hr * specVPlus r hr hcyc = specUPlus r hr hcyc` in `PGL(2, ℂ)`. -/
theorem specSPlus_mul_specVPlus {r : ℂ} (hr : r ≠ 0) (hcyc : r ^ 2 - r + 1 ≠ 0) :
    specSPlus r hr * specVPlus r hr hcyc = specUPlus r hr hcyc := by rw [specUPlus_def]
/-- Product relation `specSMinus r hr * specVMinus r hr hcyc = specUMinus r hr hcyc` in
`PGL(2, ℂ)`. -/
theorem specSMinus_mul_specVMinus {r : ℂ} (hr : r ≠ 0) (hcyc : r ^ 2 - r + 1 ≠ 0) :
    specSMinus r hr * specVMinus r hr hcyc = specUMinus r hr hcyc := by rw [specUMinus_def]
@[simp, grind =] theorem specUPlus_sq {r : ℂ} (hr : r ≠ 0) (hcyc : r ^ 2 - r + 1 ≠ 0) :
    specUPlus r hr hcyc ^ 2 = 1 := by
  rw [specUPlus_def, specSPlus_def, specVPlus_def]
  exact conjSAux_mul_conjVAux_sq hr hcyc Complex.sixthRootOmega_sq_sub_add_one
@[simp, grind =] theorem specUMinus_sq {r : ℂ} (hr : r ≠ 0) (hcyc : r ^ 2 - r + 1 ≠ 0) :
    specUMinus r hr hcyc ^ 2 = 1 := by
  rw [specUMinus_def, specSMinus_def, specVMinus_def]
  exact conjSAux_mul_conjVAux_sq hr hcyc Complex.sixthRootOmega_inv_sq_sub_add_one
@[simp, grind =] theorem specKPlus_sq {r : ℂ} (hr : r ≠ 0) (hcyc : r ^ 2 - r + 1 ≠ 0) :
    specKPlus r hr hcyc ^ 2 = 1 := conjKAux_sq hr hcyc Complex.sixthRootOmega_sq_sub_add_one
@[simp, grind =] theorem specKMinus_sq {r : ℂ} (hr : r ≠ 0) (hcyc : r ^ 2 - r + 1 ≠ 0) :
    specKMinus r hr hcyc ^ 2 = 1 := conjKAux_sq hr hcyc Complex.sixthRootOmega_inv_sq_sub_add_one

/-- Specialized extended Morier-Genoud–Ovsienko representation `Ψ_r : PGL(2, ℤ) →* PGL(2, ℂ)`. -/
noncomputable def mgoSpecPGLRep (r : ℂ) (hr : r ≠ 0) (hcyc : r ^ 2 - r + 1 ≠ 0) :
    PGL(2, ℤ) →* PGL(2, ℂ) :=
  pgl2zExtend (mgoSpecPSLRep r hr) (specV r hr hcyc) (specV_sq hr hcyc)
    (by rw [mgoSpecPSLRep_pslT, specT_mul_specV, specK_sq])
    (by rw [mgoSpecPSLRep_pslS, specS_mul_specV, specU_sq])
/-- Explicit definition of `ModularGroup.mgoSpecPGLRep`. -/
theorem mgoSpecPGLRep_def (r : ℂ) (hr : r ≠ 0) (hcyc : r ^ 2 - r + 1 ≠ 0) :
    mgoSpecPGLRep r hr hcyc =
      pgl2zExtend (mgoSpecPSLRep r hr) (specV r hr hcyc) (specV_sq hr hcyc)
        (by rw [mgoSpecPSLRep_pslT, specT_mul_specV, specK_sq])
        (by rw [mgoSpecPSLRep_pslS, specS_mul_specV, specU_sq]) := by rfl

/-- Specialized extended positive conjugate representation `Ψ_r^+ : PGL(2, ℤ) →* PGL(2, ℂ)`. -/
noncomputable def conjSpecPGLRepPlus (r : ℂ) (hr : r ≠ 0) (hcyc : r ^ 2 - r + 1 ≠ 0) :
    PGL(2, ℤ) →* PGL(2, ℂ) :=
  pgl2zExtend (conjSpecPSLRepPlus r hr) (specVPlus r hr hcyc) (specVPlus_sq hr hcyc)
    (by rw [conjSpecPSLRepPlus_pslT, specT_mul_specVPlus, specKPlus_sq])
    (by rw [conjSpecPSLRepPlus_pslS, specSPlus_mul_specVPlus, specUPlus_sq])
/-- Explicit definition of `ModularGroup.conjSpecPGLRepPlus`. -/
theorem conjSpecPGLRepPlus_def (r : ℂ) (hr : r ≠ 0) (hcyc : r ^ 2 - r + 1 ≠ 0) :
    conjSpecPGLRepPlus r hr hcyc =
      pgl2zExtend (conjSpecPSLRepPlus r hr) (specVPlus r hr hcyc) (specVPlus_sq hr hcyc)
        (by rw [conjSpecPSLRepPlus_pslT, specT_mul_specVPlus, specKPlus_sq])
        (by rw [conjSpecPSLRepPlus_pslS, specSPlus_mul_specVPlus, specUPlus_sq]) := by rfl

/-- Specialized extended negative conjugate representation `Ψ_r^- : PGL(2, ℤ) →* PGL(2, ℂ)`. -/
noncomputable def conjSpecPGLRepMinus (r : ℂ) (hr : r ≠ 0) (hcyc : r ^ 2 - r + 1 ≠ 0) :
    PGL(2, ℤ) →* PGL(2, ℂ) :=
  pgl2zExtend (conjSpecPSLRepMinus r hr) (specVMinus r hr hcyc) (specVMinus_sq hr hcyc)
    (by rw [conjSpecPSLRepMinus_pslT, specT_mul_specVMinus, specKMinus_sq])
    (by rw [conjSpecPSLRepMinus_pslS, specSMinus_mul_specVMinus, specUMinus_sq])
/-- Explicit definition of `ModularGroup.conjSpecPGLRepMinus`. -/
theorem conjSpecPGLRepMinus_def (r : ℂ) (hr : r ≠ 0) (hcyc : r ^ 2 - r + 1 ≠ 0) :
    conjSpecPGLRepMinus r hr hcyc =
      pgl2zExtend (conjSpecPSLRepMinus r hr) (specVMinus r hr hcyc) (specVMinus_sq hr hcyc)
        (by rw [conjSpecPSLRepMinus_pslT, specT_mul_specVMinus, specKMinus_sq])
        (by rw [conjSpecPSLRepMinus_pslS, specSMinus_mul_specVMinus, specUMinus_sq]) := by rfl

/-- Evaluating `mgoSpecPGLRep` on `toPGL x` equals `mgoSpecPSLRep r hr x`. -/
@[simp, grind =]
theorem mgoSpecPGLRep_toPGL {r : ℂ} (hr : r ≠ 0) (hcyc : r ^ 2 - r + 1 ≠ 0) (x : PSL(2, ℤ)) :
    mgoSpecPGLRep r hr hcyc (toPGL x) = mgoSpecPSLRep r hr x := by
  rw [mgoSpecPGLRep_def, pgl2zExtend_toPGL]
/-- Restricting `mgoSpecPGLRep` along `toPGL` recovers `mgoSpecPSLRep`. -/
@[simp] theorem mgoSpecPGLRep_comp_toPGL {r : ℂ} (hr : r ≠ 0) (hcyc : r ^ 2 - r + 1 ≠ 0) :
    (mgoSpecPGLRep r hr hcyc).comp toPGL = mgoSpecPSLRep r hr := by
  rw [mgoSpecPGLRep_def, pgl2zExtend_comp_toPGL]
@[simp, grind =] theorem mgoSpecPGLRep_pglV {r : ℂ} (hr : r ≠ 0) (hcyc : r ^ 2 - r + 1 ≠ 0) :
    mgoSpecPGLRep r hr hcyc pglV = specV r hr hcyc := by rw [mgoSpecPGLRep_def, pgl2zExtend_pglV]
@[simp, grind =] theorem mgoSpecPGLRep_pglS {r : ℂ} (hr : r ≠ 0) (hcyc : r ^ 2 - r + 1 ≠ 0) :
    mgoSpecPGLRep r hr hcyc pglS = specS r hr := by
  rw [mgoSpecPGLRep_def, pgl2zExtend_pglS, mgoSpecPSLRep_pslS]
@[simp, grind =] theorem mgoSpecPGLRep_pglT {r : ℂ} (hr : r ≠ 0) (hcyc : r ^ 2 - r + 1 ≠ 0) :
    mgoSpecPGLRep r hr hcyc pglT = specT r hr := by
  rw [mgoSpecPGLRep_def, pgl2zExtend_pglT, mgoSpecPSLRep_pslT]
@[simp, grind =] theorem mgoSpecPGLRep_pglL {r : ℂ} (hr : r ≠ 0) (hcyc : r ^ 2 - r + 1 ≠ 0) :
    mgoSpecPGLRep r hr hcyc pglL = specL := by
  rw [mgoSpecPGLRep_def, pgl2zExtend_pglL, mgoSpecPSLRep_pslL]
@[simp, grind =] theorem mgoSpecPGLRep_pglU {r : ℂ} (hr : r ≠ 0) (hcyc : r ^ 2 - r + 1 ≠ 0) :
    mgoSpecPGLRep r hr hcyc pglU = specU r hcyc := by
  rw [mgoSpecPGLRep_def, pgl2zExtend_pglU, mgoSpecPSLRep_pslS, specS_mul_specV]
@[simp, grind =] theorem mgoSpecPGLRep_pglK {r : ℂ} (hr : r ≠ 0) (hcyc : r ^ 2 - r + 1 ≠ 0) :
    mgoSpecPGLRep r hr hcyc pglK = specK r hcyc := by
  rw [mgoSpecPGLRep_def, pgl2zExtend_pglK, mgoSpecPSLRep_pslT, specT_mul_specV]

/-- Evaluating `conjSpecPGLRepPlus` on `toPGL x` equals `conjSpecPSLRepPlus r hr x`. -/
@[simp, grind =]
theorem conjSpecPGLRepPlus_toPGL {r : ℂ} (hr : r ≠ 0) (hcyc : r ^ 2 - r + 1 ≠ 0) (x : PSL(2, ℤ)) :
    conjSpecPGLRepPlus r hr hcyc (toPGL x) = conjSpecPSLRepPlus r hr x := by
  rw [conjSpecPGLRepPlus_def, pgl2zExtend_toPGL]
/-- Restricting `conjSpecPGLRepPlus` along `toPGL` recovers `conjSpecPSLRepPlus`. -/
@[simp] theorem conjSpecPGLRepPlus_comp_toPGL {r : ℂ} (hr : r ≠ 0) (hcyc : r ^ 2 - r + 1 ≠ 0) :
    (conjSpecPGLRepPlus r hr hcyc).comp toPGL = conjSpecPSLRepPlus r hr := by
  rw [conjSpecPGLRepPlus_def, pgl2zExtend_comp_toPGL]
@[simp, grind =] theorem conjSpecPGLRepPlus_pglV {r : ℂ} (hr : r ≠ 0) (hcyc : r ^ 2 - r + 1 ≠ 0) :
    conjSpecPGLRepPlus r hr hcyc pglV = specVPlus r hr hcyc := by
  rw [conjSpecPGLRepPlus_def, pgl2zExtend_pglV]
@[simp, grind =] theorem conjSpecPGLRepPlus_pglS {r : ℂ} (hr : r ≠ 0) (hcyc : r ^ 2 - r + 1 ≠ 0) :
    conjSpecPGLRepPlus r hr hcyc pglS = specSPlus r hr := by
  rw [conjSpecPGLRepPlus_def, pgl2zExtend_pglS, conjSpecPSLRepPlus_pslS]
@[simp, grind =] theorem conjSpecPGLRepPlus_pglT {r : ℂ} (hr : r ≠ 0) (hcyc : r ^ 2 - r + 1 ≠ 0) :
    conjSpecPGLRepPlus r hr hcyc pglT = specT r hr := by
  rw [conjSpecPGLRepPlus_def, pgl2zExtend_pglT, conjSpecPSLRepPlus_pslT]
@[simp, grind =] theorem conjSpecPGLRepPlus_pglL {r : ℂ} (hr : r ≠ 0) (hcyc : r ^ 2 - r + 1 ≠ 0) :
    conjSpecPGLRepPlus r hr hcyc pglL = specLPlus r := by
  rw [conjSpecPGLRepPlus_def, pgl2zExtend_pglL, conjSpecPSLRepPlus_pslL]
@[simp, grind =] theorem conjSpecPGLRepPlus_pglU {r : ℂ} (hr : r ≠ 0) (hcyc : r ^ 2 - r + 1 ≠ 0) :
    conjSpecPGLRepPlus r hr hcyc pglU = specUPlus r hr hcyc := by
  rw [conjSpecPGLRepPlus_def, pgl2zExtend_pglU, conjSpecPSLRepPlus_pslS, specSPlus_mul_specVPlus]
@[simp, grind =] theorem conjSpecPGLRepPlus_pglK {r : ℂ} (hr : r ≠ 0) (hcyc : r ^ 2 - r + 1 ≠ 0) :
    conjSpecPGLRepPlus r hr hcyc pglK = specKPlus r hr hcyc := by
  rw [conjSpecPGLRepPlus_def, pgl2zExtend_pglK, conjSpecPSLRepPlus_pslT, specT_mul_specVPlus]

/-- Evaluating `conjSpecPGLRepMinus` on `toPGL x` equals `conjSpecPSLRepMinus r hr x`. -/
@[simp, grind =]
theorem conjSpecPGLRepMinus_toPGL {r : ℂ} (hr : r ≠ 0) (hcyc : r ^ 2 - r + 1 ≠ 0)
    (x : PSL(2, ℤ)) : conjSpecPGLRepMinus r hr hcyc (toPGL x) = conjSpecPSLRepMinus r hr x := by
  rw [conjSpecPGLRepMinus_def, pgl2zExtend_toPGL]
/-- Restricting `conjSpecPGLRepMinus` along `toPGL` recovers `conjSpecPSLRepMinus`. -/
@[simp] theorem conjSpecPGLRepMinus_comp_toPGL {r : ℂ} (hr : r ≠ 0) (hcyc : r ^ 2 - r + 1 ≠ 0) :
    (conjSpecPGLRepMinus r hr hcyc).comp toPGL = conjSpecPSLRepMinus r hr := by
  rw [conjSpecPGLRepMinus_def, pgl2zExtend_comp_toPGL]
@[simp, grind =] theorem conjSpecPGLRepMinus_pglV {r : ℂ} (hr : r ≠ 0) (hcyc : r ^ 2 - r + 1 ≠ 0) :
    conjSpecPGLRepMinus r hr hcyc pglV = specVMinus r hr hcyc := by
  rw [conjSpecPGLRepMinus_def, pgl2zExtend_pglV]
@[simp, grind =] theorem conjSpecPGLRepMinus_pglS {r : ℂ} (hr : r ≠ 0) (hcyc : r ^ 2 - r + 1 ≠ 0) :
    conjSpecPGLRepMinus r hr hcyc pglS = specSMinus r hr := by
  rw [conjSpecPGLRepMinus_def, pgl2zExtend_pglS, conjSpecPSLRepMinus_pslS]
@[simp, grind =] theorem conjSpecPGLRepMinus_pglT {r : ℂ} (hr : r ≠ 0) (hcyc : r ^ 2 - r + 1 ≠ 0) :
    conjSpecPGLRepMinus r hr hcyc pglT = specT r hr := by
  rw [conjSpecPGLRepMinus_def, pgl2zExtend_pglT, conjSpecPSLRepMinus_pslT]
@[simp, grind =] theorem conjSpecPGLRepMinus_pglL {r : ℂ} (hr : r ≠ 0) (hcyc : r ^ 2 - r + 1 ≠ 0) :
    conjSpecPGLRepMinus r hr hcyc pglL = specLMinus r := by
  rw [conjSpecPGLRepMinus_def, pgl2zExtend_pglL, conjSpecPSLRepMinus_pslL]
@[simp, grind =] theorem conjSpecPGLRepMinus_pglU {r : ℂ} (hr : r ≠ 0) (hcyc : r ^ 2 - r + 1 ≠ 0) :
    conjSpecPGLRepMinus r hr hcyc pglU = specUMinus r hr hcyc := by
  rw [conjSpecPGLRepMinus_def, pgl2zExtend_pglU, conjSpecPSLRepMinus_pslS,
    specSMinus_mul_specVMinus]
@[simp, grind =] theorem conjSpecPGLRepMinus_pglK {r : ℂ} (hr : r ≠ 0) (hcyc : r ^ 2 - r + 1 ≠ 0) :
    conjSpecPGLRepMinus r hr hcyc pglK = specKMinus r hr hcyc := by
  rw [conjSpecPGLRepMinus_def, pgl2zExtend_pglK, conjSpecPSLRepMinus_pslT, specT_mul_specVMinus]

/-- Conjugating `conjSpecPGLRepPlus r hr hcyc` by `specNPlus r hrω` yields
`mgoSpecPGLRep r hr hcyc`. -/
@[simp] theorem conj_specNPlus_comp_conjSpecPGLRepPlus {r : ℂ} (hr : r ≠ 0)
    (hcyc : r ^ 2 - r + 1 ≠ 0)
    (hrω : r ≠ Complex.sixthRootOmega :=
      fun h ↦ hcyc (Complex.sq_sub_add_one_eq_zero_iff.mpr (Or.inl h))) :
    (MulAut.conj (specNPlus r hrω) : PGL(2, ℂ) →* PGL(2, ℂ)).comp (conjSpecPGLRepPlus r hr hcyc) =
      mgoSpecPGLRep r hr hcyc := by
  refine MonoidHom.eq_of_eqOn_dense closure_pglU_pglV_pglK ?_
  rintro _ (rfl | rfl | rfl)
  · rw [MonoidHom.comp_apply, MonoidHom.coe_ofClass, conjSpecPGLRepPlus_pglU,
      mgoSpecPGLRep_pglU, specUPlus_eq_mkFinTwo]
    exact conj_conjNAux_conjUAux hr hcyc hrω Complex.sixthRootOmega_sq_sub_add_one
  · rw [MonoidHom.comp_apply, MonoidHom.coe_ofClass, conjSpecPGLRepPlus_pglV,
      mgoSpecPGLRep_pglV]
    exact conj_conjNAux_conjVAux hr hcyc hrω Complex.sixthRootOmega_sq_sub_add_one
  · rw [MonoidHom.comp_apply, MonoidHom.coe_ofClass, conjSpecPGLRepPlus_pglK,
      mgoSpecPGLRep_pglK]
    exact conj_conjNAux_conjKAux hr hcyc hrω Complex.sixthRootOmega_sq_sub_add_one

/-- Conjugating `conjSpecPGLRepMinus r hr hcyc` by `specNMinus r hrωi` yields
`mgoSpecPGLRep r hr hcyc`. -/
@[simp] theorem conj_specNMinus_comp_conjSpecPGLRepMinus {r : ℂ} (hr : r ≠ 0)
    (hcyc : r ^ 2 - r + 1 ≠ 0)
    (hrωi : r ≠ Complex.sixthRootOmega⁻¹ :=
      fun h ↦ hcyc (Complex.sq_sub_add_one_eq_zero_iff.mpr (Or.inr h))) :
    (MulAut.conj (specNMinus r hrωi) : PGL(2, ℂ) →* PGL(2, ℂ)).comp
        (conjSpecPGLRepMinus r hr hcyc) =
      mgoSpecPGLRep r hr hcyc := by
  refine MonoidHom.eq_of_eqOn_dense closure_pglU_pglV_pglK ?_
  rintro _ (rfl | rfl | rfl)
  · rw [MonoidHom.comp_apply, MonoidHom.coe_ofClass, conjSpecPGLRepMinus_pglU,
      mgoSpecPGLRep_pglU, specUMinus_eq_mkFinTwo]
    exact conj_conjNAux_conjUAux hr hcyc hrωi Complex.sixthRootOmega_inv_sq_sub_add_one
  · rw [MonoidHom.comp_apply, MonoidHom.coe_ofClass, conjSpecPGLRepMinus_pglV,
      mgoSpecPGLRep_pglV]
    exact conj_conjNAux_conjVAux hr hcyc hrωi Complex.sixthRootOmega_inv_sq_sub_add_one
  · rw [MonoidHom.comp_apply, MonoidHom.coe_ofClass, conjSpecPGLRepMinus_pglK,
      mgoSpecPGLRep_pglK]
    exact conj_conjNAux_conjKAux hr hcyc hrωi Complex.sixthRootOmega_inv_sq_sub_add_one

/-- Pointwise conjugation of `conjSpecPGLRepPlus` by `specNPlus`. -/
theorem conj_specNPlus_conjSpecPGLRepPlus {r : ℂ} (hr : r ≠ 0) (hcyc : r ^ 2 - r + 1 ≠ 0)
    (hrω : r ≠ Complex.sixthRootOmega :=
      fun h ↦ hcyc (Complex.sq_sub_add_one_eq_zero_iff.mpr (Or.inl h)))
    (g : PGL(2, ℤ)) :
    MulAut.conj (specNPlus r hrω) (conjSpecPGLRepPlus r hr hcyc g) =
      mgoSpecPGLRep r hr hcyc g :=
  DFunLike.congr_fun (conj_specNPlus_comp_conjSpecPGLRepPlus hr hcyc hrω) g

/-- Pointwise conjugation of `conjSpecPGLRepMinus` by `specNMinus`. -/
theorem conj_specNMinus_conjSpecPGLRepMinus {r : ℂ} (hr : r ≠ 0) (hcyc : r ^ 2 - r + 1 ≠ 0)
    (hrωi : r ≠ Complex.sixthRootOmega⁻¹ :=
      fun h ↦ hcyc (Complex.sq_sub_add_one_eq_zero_iff.mpr (Or.inr h)))
    (g : PGL(2, ℤ)) :
    MulAut.conj (specNMinus r hrωi) (conjSpecPGLRepMinus r hr hcyc g) =
      mgoSpecPGLRep r hr hcyc g :=
  DFunLike.congr_fun (conj_specNMinus_comp_conjSpecPGLRepMinus hr hcyc hrωi) g

/-! ### 3. Real `PSL(2, ℤ)` specializations (`r : ℝ`, `r ≠ 0`) -/

/-- Real specialized translation generator `T_r = [[r, 1], [0, 1]]` in `PGL(2, ℝ)` (`r ≠ 0`). -/
noncomputable def specTReal (r : ℝ) (hr : r ≠ 0) : PGL(2, ℝ) :=
  mkFinTwo r 1 0 1 (by simpa using hr.isUnit)
/-- Explicit definition of `ModularGroup.specTReal`. -/
theorem specTReal_def (r : ℝ) (hr : r ≠ 0) :
    specTReal r hr = mkFinTwo r 1 0 1 (by simpa using hr.isUnit) := by rfl

/-- Real specialized inversion generator `S_r = [[0, -1], [r, 0]]` in `PGL(2, ℝ)` (`r ≠ 0`). -/
noncomputable def specSReal (r : ℝ) (hr : r ≠ 0) : PGL(2, ℝ) :=
  mkFinTwo 0 (-1) r 0 (by simpa using hr.isUnit)
/-- Explicit definition of `ModularGroup.specSReal`. -/
theorem specSReal_def (r : ℝ) (hr : r ≠ 0) :
    specSReal r hr = mkFinTwo 0 (-1) r 0 (by simpa using hr.isUnit) := by rfl

/-- Real specialized order-three generator `L = [[1, -1], [1, 0]]` in `PGL(2, ℝ)`. -/
noncomputable def specLReal : PGL(2, ℝ) := mkFinTwo (1 : ℝ) (-1) 1 0 (by norm_num)
/-- Explicit definition of `ModularGroup.specLReal`. -/
theorem specLReal_def : specLReal = mkFinTwo (1 : ℝ) (-1) 1 0 (by norm_num) := by rfl

@[simp, grind =] theorem specSReal_sq {r : ℝ} (hr : r ≠ 0) : specSReal r hr ^ 2 = 1 := mgoSAux_sq hr
/-- Product relation `specTReal r hr * specSReal r hr = specLReal` in `PGL(2, ℝ)`. -/
theorem specTReal_mul_specSReal {r : ℝ} (hr : r ≠ 0) :
    specTReal r hr * specSReal r hr = specLReal := mgoTAux_mul_mgoSAux hr
@[simp, grind =] theorem specLReal_pow_three : specLReal ^ 3 = 1 := mgoLAux_pow_three

/-- Real specialized Morier-Genoud–Ovsienko representation `PSL(2, ℤ) →* PGL(2, ℝ)` (`r ≠ 0`). -/
noncomputable def mgoSpecPSLRepReal (r : ℝ) (hr : r ≠ 0) : PSL(2, ℤ) →* PGL(2, ℝ) :=
  psl2zLiftST (specSReal r hr) (specTReal r hr) (specSReal_sq hr)
    (by rw [specTReal_mul_specSReal, specLReal_pow_three])
/-- Explicit definition of `ModularGroup.mgoSpecPSLRepReal`. -/
theorem mgoSpecPSLRepReal_def (r : ℝ) (hr : r ≠ 0) :
    mgoSpecPSLRepReal r hr = psl2zLiftST (specSReal r hr) (specTReal r hr) (specSReal_sq hr)
      (by rw [specTReal_mul_specSReal, specLReal_pow_three]) := by rfl

@[simp, grind =] theorem mgoSpecPSLRepReal_pslS {r : ℝ} (hr : r ≠ 0) :
    mgoSpecPSLRepReal r hr pslS = specSReal r hr := by rw [mgoSpecPSLRepReal_def, psl2zLiftST_pslS]
@[simp, grind =] theorem mgoSpecPSLRepReal_pslT {r : ℝ} (hr : r ≠ 0) :
    mgoSpecPSLRepReal r hr pslT = specTReal r hr := by rw [mgoSpecPSLRepReal_def, psl2zLiftST_pslT]
@[simp, grind =] theorem mgoSpecPSLRepReal_pslL {r : ℝ} (hr : r ≠ 0) :
    mgoSpecPSLRepReal r hr pslL = specLReal := by
  rw [mgoSpecPSLRepReal_def, psl2zLiftST_pslL, specTReal_mul_specSReal]

section SpecRealMobius
variable [DecidableEq ℝ]

@[simp, grind =] theorem specTReal_smul_coe {r : ℝ} (hr : r ≠ 0) (x : ℝ) :
    specTReal r hr • (x : OnePoint ℝ) = ((1 + r * x : ℝ) : OnePoint ℝ) := mgoTAux_smul_coe hr x
@[simp, grind =] theorem specTReal_smul_infty {r : ℝ} (hr : r ≠ 0) :
    specTReal r hr • (∞ : OnePoint ℝ) = ∞ := mgoTAux_smul_infty hr
@[simp, grind =] theorem specSReal_smul_coe {r x : ℝ} (hr : r ≠ 0) (hx : x ≠ 0) :
    specSReal r hr • (x : OnePoint ℝ) = ((-1 / (r * x) : ℝ) : OnePoint ℝ) :=
  mgoSAux_smul_coe hr hx
@[simp, grind =] theorem specSReal_smul_zero {r : ℝ} (hr : r ≠ 0) :
    specSReal r hr • ((0 : ℝ) : OnePoint ℝ) = ∞ := mgoSAux_smul_zero hr
@[simp, grind =] theorem specSReal_smul_infty {r : ℝ} (hr : r ≠ 0) :
    specSReal r hr • (∞ : OnePoint ℝ) = ((0 : ℝ) : OnePoint ℝ) := mgoSAux_smul_infty hr
@[simp, grind =] theorem specLReal_smul_coe {x : ℝ} (hx : x ≠ 0) :
    specLReal • (x : OnePoint ℝ) = ((1 - 1 / x : ℝ) : OnePoint ℝ) := mgoLAux_smul_coe hx
@[simp, grind =] theorem specLReal_smul_zero : specLReal • ((0 : ℝ) : OnePoint ℝ) = ∞ :=
  mgoLAux_smul_zero
@[simp, grind =] theorem specLReal_smul_infty :
    specLReal • (∞ : OnePoint ℝ) = ((1 : ℝ) : OnePoint ℝ) := mgoLAux_smul_infty

end SpecRealMobius

/-- Scalar-extension compatibility of `mgoSpecPSLRepReal` with `mgoSpecPSLRep` along
`Complex.ofRealHom`. -/
@[simp] theorem map_mgoSpecPSLRepReal {r : ℝ} (hr : r ≠ 0) (g : PSL(2, ℤ)) :
    Matrix.ProjGenLinGroup.map Complex.ofRealHom (mgoSpecPSLRepReal r hr g) =
      mgoSpecPSLRep (r : ℂ) (Complex.ofReal_ne_zero.mpr hr) g := by
  suffices (Matrix.ProjGenLinGroup.map (n := Fin 2) Complex.ofRealHom).comp
      (mgoSpecPSLRepReal r hr) =
      mgoSpecPSLRep (r : ℂ) (Complex.ofReal_ne_zero.mpr hr) from DFunLike.congr_fun this g
  refine MonoidHom.eq_of_eqOn_dense TauCeti.ModularGroup.closure_coe_S_coe_T ?_
  rintro _ (rfl | rfl)
  · rw [MonoidHom.comp_apply, ← pslS_def, mgoSpecPSLRepReal_pslS, mgoSpecPSLRep_pslS,
      specSReal_def, specS_def]; simp [Complex.ofRealHom_eq_coe]
  · rw [MonoidHom.comp_apply, ← pslT_def, mgoSpecPSLRepReal_pslT, mgoSpecPSLRep_pslT,
      specTReal_def, specT_def]; simp [Complex.ofRealHom_eq_coe]

end ModularGroup

end Papers.arxiv_2509_06036
