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

public import Papers.arxiv_2509_06036.DyerJimm
public import Papers.arxiv_2509_06036.QuantizationSpecializations

import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.CenterFinTwo
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.ProjGenLinGroup.Determinant
import TauCeti.LinearAlgebra.Matrix.Trace.FinTwo

/-!
# Golden-Ratio Specializations, Conjugacies, and Real Exact Sequences

Formalization of the golden-ratio conjugacy classification (`r = -φ²` and `r = -φ̄²`), the
intertwining of specialized quantization maps with the complex Jimm maps `J_♯` and `J_♭`, the
repaired conjugators for `Ψ_r^±`, and the real projective determinant exact sequences and
`SL(2, ℝ)` generators (`arXiv:2509.06036v1`, Section 5.2, Theorem 5.3 and lines 1448–1612).

## Main declarations

* `ModularGroup.goldenConjSharp`, `ModularGroup.goldenConjFlat`,
  `ModularGroup.slGoldenConjSharp`, `ModularGroup.slGoldenConjFlat`: the two golden conjugating
  elements in `PGL(2, ℂ)`, their `SL(2, ℝ)` lifts, and their fixed points `{ω, ω⁻¹}`.
* `ModularGroup.conj_mgoSpecPGLRep_eq_dyerPGLRep_generators_iff`,
  `ModularGroup.exists_conj_mgoSpecPGLRep_eq_dyerPGLRep_iff`,
  `ModularGroup.goldenConjSharp_smul_eq_jimmSharpComplex`,
  `ModularGroup.goldenConjFlat_smul_eq_jimmFlatComplex`: Theorem 5.3 Part 1, classifying
  conjugacies between `Ψ_r` and Dyer's outer automorphism `α` and intertwining with `J_♯` and `J_♭`.
* `ModularGroup.conj_conjSpecPGLRepPlus_eq_dyerPGLRep_generators_iff`,
  `ModularGroup.conj_conjSpecPGLRepMinus_eq_dyerPGLRep_generators_iff`,
  `ModularGroup.exists_conj_conjSpecPGLRepPlus_eq_dyerPGLRep_iff`,
  `ModularGroup.exists_conj_conjSpecPGLRepMinus_eq_dyerPGLRep_iff`,
  `ModularGroup.paperErratumConjPlusSharp_not_conj_specUPlus`,
  `ModularGroup.paperErratumConjPlusFlat_not_conj_specUPlus`,
  `ModularGroup.paperErratumConjMinusSharp_not_conj_specUMinus`,
  `ModularGroup.paperErratumConjMinusFlat_not_conj_specUMinus`: Theorem 5.3 Parts 2 & 3,
  disproving the four displayed conjugators in the source and establishing the sharp repaired
  conjugators `goldenConjSharp * specNPlus` / `goldenConjFlat * specNPlus` (and `specNMinus`)
  together with `J_♯`/`J_♭` intertwining.
* `ModularGroup.mgoSpecPSLRepReal_mem_ker_detClass_iff`,
  `ModularGroup.mgoSpecPSLRepReal_mem_range_toPGL_iff`,
  `ModularGroup.quotientRangeMgoSpecPSLRepRealEquivUnits`,
  `ModularGroup.map_dyerSubgroup_mgoSpecPSLRepReal_neg_goldenPhi_sq`,
  `ModularGroup.map_dyerSubgroup_mgoSpecPSLRepReal_neg_goldenPhiConj_sq`,
  `ModularGroup.mkFinTwo_one_neg_one_zero_one_notMem_range_mgoSpecPSLRepReal`: projective
  determinant exact sequence `1 → Ψ_r(Γ) → Ψ_r(PSL(2, ℤ)) → ℤˣ → 1` for `r < 0`, explicit
  `SL(2, ℝ)` generators at `r = -φ²` and `r = -φ̄²`, and disproof of `[[1, -1], [0, 1]]`
  membership in `Ψ_{-φ²}(PSL(2, ℤ))`.

## Source correspondence

* `arXiv:2509.06036v1`, Section 5.2, Theorem 5.3 Part 1 (lines 1450–1467, 1518–1572):
  `ModularGroup.goldenConjSharp`, `ModularGroup.goldenConjFlat`,
  `ModularGroup.conj_mgoSpecPGLRep_eq_dyerPGLRep_generators_iff`,
  `ModularGroup.exists_conj_mgoSpecPGLRep_eq_dyerPGLRep_iff`,
  `ModularGroup.goldenConjSharp_smul_eq_jimmSharpComplex`,
  `ModularGroup.goldenConjFlat_smul_eq_jimmFlatComplex`,
  `ModularGroup.map_toPGL_slGoldenConjSharp`, `ModularGroup.map_toPGL_slGoldenConjFlat`.
* `arXiv:2509.06036v1`, Section 5.2, Theorem 5.3 Parts 2 & 3 (lines 1468–1512):
  `ModularGroup.conj_conjSpecPGLRepPlus_eq_dyerPGLRep_generators_iff`,
  `ModularGroup.conj_conjSpecPGLRepMinus_eq_dyerPGLRep_generators_iff`,
  `ModularGroup.exists_conj_conjSpecPGLRepPlus_eq_dyerPGLRep_iff`,
  `ModularGroup.exists_conj_conjSpecPGLRepMinus_eq_dyerPGLRep_iff`, and `J_♯`/`J_♭` intertwining.
* `arXiv:2509.06036v1`, Section 5.2, real specializations (lines 1580–1612):
  `ModularGroup.mgoSpecPSLRepReal_mem_ker_detClass_iff`,
  `ModularGroup.quotientRangeMgoSpecPSLRepRealEquivUnits`,
  `ModularGroup.map_dyerSubgroup_mgoSpecPSLRepReal_neg_goldenPhi_sq`,
  `ModularGroup.map_dyerSubgroup_mgoSpecPSLRepReal_neg_goldenPhiConj_sq`.
-/

public section

open OnePoint MulAction
open Matrix.ProjectiveSpecialLinearGroup (toPGL toPGL_mk toPGL_injective)
open scoped MatrixGroups

namespace Papers.arxiv_2509_06036

open Papers.arxiv_2509_06036.MulAction
open Papers.arxiv_2509_06036.Matrix.ProjGenLinGroup (mkFinTwo mkFinTwo_def mkFinTwo_mul
  mkFinTwo_inv mkFinTwo_eq_mkFinTwo_iff mkFinTwo_smul_coe mkFinTwo_smul_infty
  traceSqDivDet traceSqDivDet_mkFinTwo traceSqDivDet_conj eq_one_of_commute_U_K_S)
open ModularGroup.QuantAux
open scoped Papers.arxiv_2509_06036.OnePoint Papers.arxiv_2509_06036.ModularGroup

namespace ModularGroup

/-! ### 1. Golden conjugating matrices `goldenConjSharp` and `goldenConjFlat` -/

lemma isUnit_det_goldenConj {α : ℂ} (hα : α ≠ 0) :
    IsUnit ((1 : ℂ) * (α ^ 2) - α * (-α)) := by
  rw [show (1 : ℂ) * (α ^ 2) - α * (-α) = 2 * α ^ 2 by ring]
  exact (mul_ne_zero (by norm_num) (pow_ne_zero 2 hα)).isUnit

/-- The golden conjugator `M_♯ = [[1, φ], [-φ, φ²]]` in `PGL(2, ℂ)` (`x ↦ (x + φ) / (-φ x + φ²)`),
conjugating `Ψ_{-φ̄²}` to Dyer's outer automorphism `α`. -/
noncomputable def goldenConjSharp : PGL(2, ℂ) :=
  mkFinTwo 1 (Real.goldenPhi : ℂ) (-(Real.goldenPhi : ℂ)) ((Real.goldenPhi : ℂ) ^ 2)
    (isUnit_det_goldenConj (mod_cast Real.goldenPhi_ne_zero))

/-- Explicit definition of `ModularGroup.goldenConjSharp`. -/
theorem goldenConjSharp_def :
    goldenConjSharp =
      mkFinTwo 1 (Real.goldenPhi : ℂ) (-(Real.goldenPhi : ℂ)) ((Real.goldenPhi : ℂ) ^ 2)
        (isUnit_det_goldenConj (mod_cast Real.goldenPhi_ne_zero)) := by rfl

/-- The conjugate golden conjugator `M_♭ = [[1, φ̄], [-φ̄, φ̄²]]` in `PGL(2, ℂ)`
(`x ↦ (x + φ̄) / (-φ̄ x + φ̄²)`), conjugating `Ψ_{-φ²}` to Dyer's outer automorphism `α`. -/
noncomputable def goldenConjFlat : PGL(2, ℂ) :=
  mkFinTwo 1 (Real.goldenPhiConj : ℂ) (-(Real.goldenPhiConj : ℂ)) ((Real.goldenPhiConj : ℂ) ^ 2)
    (isUnit_det_goldenConj (mod_cast Real.goldenPhiConj_ne_zero))

/-- Explicit definition of `ModularGroup.goldenConjFlat`. -/
theorem goldenConjFlat_def :
    goldenConjFlat =
      mkFinTwo 1 (Real.goldenPhiConj : ℂ) (-(Real.goldenPhiConj : ℂ))
        ((Real.goldenPhiConj : ℂ) ^ 2)
        (isUnit_det_goldenConj (mod_cast Real.goldenPhiConj_ne_zero)) := by rfl

private lemma goldenPhi_complex_sq :
    (Real.goldenPhi : ℂ) ^ 2 = (Real.goldenPhi : ℂ) + 1 := by
  exact_mod_cast Real.goldenPhi_sq

private lemma goldenPhiConj_complex_sq :
    (Real.goldenPhiConj : ℂ) ^ 2 = (Real.goldenPhiConj : ℂ) + 1 := by
  exact_mod_cast Real.goldenPhiConj_sq

private lemma goldenPhi_complex_add_conj :
    (Real.goldenPhi : ℂ) + (Real.goldenPhiConj : ℂ) = 1 := by
  exact_mod_cast Real.goldenPhi_add_conj

private lemma mulAut_conj_mul {G : Type*} [Group G] (a b x : G) :
    MulAut.conj (a * b) x = MulAut.conj a (MulAut.conj b x) := by
  simp only [MulAut.conj_apply, mul_inv_rev, mul_assoc]

private lemma coe_mulAut_conj_mul {G : Type*} [Group G] (a b x : G) :
    (MulAut.conj (a * b) : G →* G) x = MulAut.conj a (MulAut.conj b x) :=
  mulAut_conj_mul a b x

private lemma goldenMat_smul_one {α : ℂ} (hα : α ^ 2 = α + 1) (hα0 : α ≠ 0) :
    mkFinTwo 1 α (-α) (α ^ 2) (isUnit_det_goldenConj hα0) • ((1 : ℂ) : OnePoint ℂ) =
      ((α ^ 2 : ℂ) : OnePoint ℂ) := by
  classical
  rw [mkFinTwo_smul_coe]
  have hden : -α * 1 + α ^ 2 = 1 := by linear_combination hα
  rw [hden]
  simp [hα, add_comm]

private lemma goldenMat_smul_neg_sub_one_sq {α : ℂ} (hα : α ^ 2 = α + 1) (hα0 : α ≠ 0) :
    mkFinTwo 1 α (-α) (α ^ 2) (isUnit_det_goldenConj hα0) •
        ((-((α - 1) ^ 2) : ℂ) : OnePoint ℂ) =
      (((α - 1) ^ 2 : ℂ) : OnePoint ℂ) := by
  classical
  rw [mkFinTwo_smul_coe]
  have hden : -α * -((α - 1) ^ 2) + α ^ 2 = 2 * α := by
    calc
      -α * -((α - 1) ^ 2) + α ^ 2 = α ^ 3 - α ^ 2 + α := by ring
      _ = α * (α ^ 2) - α ^ 2 + α := by ring
      _ = α * (α + 1) - (α + 1) + α := by rw [hα]
      _ = α ^ 2 + α - 1 := by ring
      _ = (α + 1) + α - 1 := by rw [hα]
      _ = 2 * α := by ring
  have hnum : 1 * -((α - 1) ^ 2) + α = 2 * α * (α - 1) ^ 2 := by
    calc
      1 * -((α - 1) ^ 2) + α = -(α ^ 2) + 3 * α - 1 := by ring
      _ = -(α + 1) + 3 * α - 1 := by rw [hα]
      _ = 2 * α - 2 := by ring
      _ = -2 * (α + 1) + 4 * α := by ring
      _ = -2 * (α ^ 2) + 4 * α := by rw [← hα]
      _ = 2 * α * ((α + 1) - 2 * α + 1) := by ring
      _ = 2 * α * (α ^ 2 - 2 * α + 1) := by rw [← hα]
      _ = 2 * α * (α - 1) ^ 2 := by ring
  have hden0 : -α * -((α - 1) ^ 2) + α ^ 2 ≠ 0 := by
    rw [hden]; exact mul_ne_zero (by norm_num) hα0
  rw [ite_eq_right hden0, OnePoint.coe_eq_coe, div_eq_iff hden0, hnum, hden]
  ring

private lemma goldenMat_smul_cyc {α ζ : ℂ} (hα : α ^ 2 = α + 1) (hα0 : α ≠ 0)
    (hζ : ζ ^ 2 - ζ + 1 = 0) :
    mkFinTwo 1 α (-α) (α ^ 2) (isUnit_det_goldenConj hα0) • (ζ : OnePoint ℂ) =
      (ζ : OnePoint ℂ) := by
  classical
  rw [mkFinTwo_smul_coe]
  have hden0 : -α * ζ + α ^ 2 ≠ 0 := by
    intro h0
    have h1 : α * (1 - ζ) = -1 := by linear_combination h0 - hα
    have hsq : (α * (1 - ζ)) ^ 2 = (-1 : ℂ) ^ 2 := congrArg (· ^ 2) h1
    have h1z : (1 - ζ) ^ 2 = -ζ := by linear_combination hζ
    have h2 : (α + 1) * (-ζ) = 1 := by
      calc
        (α + 1) * (-ζ) = α ^ 2 * (1 - ζ) ^ 2 := by rw [← hα, ← h1z]
        _ = (α * (1 - ζ)) ^ 2 := by ring
        _ = 1 := by rw [hsq]; norm_num
    have hζ_eq : ζ = -2 - α := by linear_combination h1 - h2
    have hα_lin : 6 * α + 8 = 0 := by
      have hsub : (-2 - α) ^ 2 - (-2 - α) + 1 = 0 := by rw [← hζ_eq]; exact hζ
      linear_combination hsub - hα
    have hα_val : α = -4 / 3 := by linear_combination (1 / 6 : ℂ) * hα_lin
    have hquad_false : (-4 / 3 : ℂ) ^ 2 = (-4 / 3 : ℂ) + 1 := by rw [← hα_val]; exact hα
    norm_num at hquad_false
  rw [ite_eq_right hden0, OnePoint.coe_eq_coe, div_eq_iff hden0]
  linear_combination -ζ * hα + α * hζ

/-- `goldenConjSharp` sends `1` to `(Real.goldenPhi : ℂ) ^ 2`. -/
@[simp] theorem goldenConjSharp_smul_one :
    goldenConjSharp • ((1 : ℂ) : OnePoint ℂ) = (((Real.goldenPhi : ℂ) ^ 2 : ℂ) : OnePoint ℂ) :=
  goldenMat_smul_one goldenPhi_complex_sq (mod_cast Real.goldenPhi_ne_zero)

/-- `goldenConjFlat` sends `1` to `(Real.goldenPhiConj : ℂ) ^ 2`. -/
@[simp] theorem goldenConjFlat_smul_one :
    goldenConjFlat • ((1 : ℂ) : OnePoint ℂ) =
      (((Real.goldenPhiConj : ℂ) ^ 2 : ℂ) : OnePoint ℂ) :=
  goldenMat_smul_one goldenPhiConj_complex_sq (mod_cast Real.goldenPhiConj_ne_zero)

/-- `goldenConjSharp` sends `-φ̄²` to `φ̄²`. -/
@[simp] theorem goldenConjSharp_smul_neg_goldenPhiConj_sq :
    goldenConjSharp • ((-((Real.goldenPhiConj : ℂ) ^ 2) : ℂ) : OnePoint ℂ) =
      (((Real.goldenPhiConj : ℂ) ^ 2 : ℂ) : OnePoint ℂ) := by
  have hrel : (Real.goldenPhiConj : ℂ) = 1 - (Real.goldenPhi : ℂ) := by
    linear_combination goldenPhi_complex_add_conj
  have hrel_rhs : (Real.goldenPhiConj : ℂ) ^ 2 = ((Real.goldenPhi : ℂ) - 1) ^ 2 := by
    rw [hrel]; ring
  have hrel_sq : -((Real.goldenPhiConj : ℂ) ^ 2) = -(((Real.goldenPhi : ℂ) - 1) ^ 2) := by
    rw [hrel_rhs]
  rw [goldenConjSharp_def, hrel_sq, hrel_rhs]
  exact goldenMat_smul_neg_sub_one_sq goldenPhi_complex_sq (mod_cast Real.goldenPhi_ne_zero)

/-- `goldenConjFlat` sends `-φ²` to `φ²`. -/
@[simp] theorem goldenConjFlat_smul_neg_goldenPhi_sq :
    goldenConjFlat • ((-((Real.goldenPhi : ℂ) ^ 2) : ℂ) : OnePoint ℂ) =
      (((Real.goldenPhi : ℂ) ^ 2 : ℂ) : OnePoint ℂ) := by
  have hrel : (Real.goldenPhi : ℂ) = 1 - (Real.goldenPhiConj : ℂ) := by
    linear_combination goldenPhi_complex_add_conj
  have hrel_rhs : (Real.goldenPhi : ℂ) ^ 2 = ((Real.goldenPhiConj : ℂ) - 1) ^ 2 := by
    rw [hrel]; ring
  have hrel_sq : -((Real.goldenPhi : ℂ) ^ 2) = -(((Real.goldenPhiConj : ℂ) - 1) ^ 2) := by
    rw [hrel_rhs]
  rw [goldenConjFlat_def, hrel_sq, hrel_rhs]
  exact goldenMat_smul_neg_sub_one_sq goldenPhiConj_complex_sq (mod_cast Real.goldenPhiConj_ne_zero)

/-- `goldenConjSharp` fixes `Complex.sixthRootOmega`. -/
@[simp] theorem goldenConjSharp_smul_sixthRootOmega :
    goldenConjSharp • (Complex.sixthRootOmega : OnePoint ℂ) =
      (Complex.sixthRootOmega : OnePoint ℂ) :=
  goldenMat_smul_cyc goldenPhi_complex_sq (mod_cast Real.goldenPhi_ne_zero)
    Complex.sixthRootOmega_sq_sub_add_one

/-- `goldenConjSharp` fixes `Complex.sixthRootOmega⁻¹`. -/
@[simp] theorem goldenConjSharp_smul_sixthRootOmega_inv :
    goldenConjSharp • ((Complex.sixthRootOmega⁻¹ : ℂ) : OnePoint ℂ) =
      ((Complex.sixthRootOmega⁻¹ : ℂ) : OnePoint ℂ) :=
  goldenMat_smul_cyc goldenPhi_complex_sq (mod_cast Real.goldenPhi_ne_zero)
    Complex.sixthRootOmega_inv_sq_sub_add_one

/-- `goldenConjFlat` fixes `Complex.sixthRootOmega`. -/
@[simp] theorem goldenConjFlat_smul_sixthRootOmega :
    goldenConjFlat • (Complex.sixthRootOmega : OnePoint ℂ) =
      (Complex.sixthRootOmega : OnePoint ℂ) :=
  goldenMat_smul_cyc goldenPhiConj_complex_sq (mod_cast Real.goldenPhiConj_ne_zero)
    Complex.sixthRootOmega_sq_sub_add_one

/-- `goldenConjFlat` fixes `Complex.sixthRootOmega⁻¹`. -/
@[simp] theorem goldenConjFlat_smul_sixthRootOmega_inv :
    goldenConjFlat • ((Complex.sixthRootOmega⁻¹ : ℂ) : OnePoint ℂ) =
      ((Complex.sixthRootOmega⁻¹ : ℂ) : OnePoint ℂ) :=
  goldenMat_smul_cyc goldenPhiConj_complex_sq (mod_cast Real.goldenPhiConj_ne_zero)
    Complex.sixthRootOmega_inv_sq_sub_add_one

lemma det_slGoldenConjAux {α : ℝ} (hα0 : α ≠ 0) :
    (Matrix.of ![![1 / (Real.sqrt 2 * α), 1 / Real.sqrt 2],
      ![-(1 / Real.sqrt 2), α / Real.sqrt 2]]).det = 1 := by
  have hs2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hs20 : Real.sqrt 2 ≠ 0 := by positivity
  rw [Matrix.det_fin_two]
  simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
  field_simp [hs20, hα0]
  linarith

/-- Normalized `SL(2, ℝ)` lift `[[1 / (√2 φ), 1 / √2], [-1 / √2, φ / √2]]` of
`goldenConjSharp`. -/
noncomputable def slGoldenConjSharp : SL(2, ℝ) :=
  ⟨Matrix.of ![![1 / (Real.sqrt 2 * Real.goldenPhi), 1 / Real.sqrt 2],
    ![-(1 / Real.sqrt 2), Real.goldenPhi / Real.sqrt 2]],
    det_slGoldenConjAux Real.goldenPhi_ne_zero⟩

/-- Explicit definition of `ModularGroup.slGoldenConjSharp`. -/
theorem slGoldenConjSharp_def :
    slGoldenConjSharp =
      ⟨Matrix.of ![![1 / (Real.sqrt 2 * Real.goldenPhi), 1 / Real.sqrt 2],
        ![-(1 / Real.sqrt 2), Real.goldenPhi / Real.sqrt 2]],
        det_slGoldenConjAux Real.goldenPhi_ne_zero⟩ := by rfl

/-- Normalized `SL(2, ℝ)` lift `[[1 / (√2 φ̄), 1 / √2], [-1 / √2, φ̄ / √2]]` of
`goldenConjFlat`. -/
noncomputable def slGoldenConjFlat : SL(2, ℝ) :=
  ⟨Matrix.of ![![1 / (Real.sqrt 2 * Real.goldenPhiConj), 1 / Real.sqrt 2],
    ![-(1 / Real.sqrt 2), Real.goldenPhiConj / Real.sqrt 2]],
    det_slGoldenConjAux Real.goldenPhiConj_ne_zero⟩

/-- Explicit definition of `ModularGroup.slGoldenConjFlat`. -/
theorem slGoldenConjFlat_def :
    slGoldenConjFlat =
      ⟨Matrix.of ![![1 / (Real.sqrt 2 * Real.goldenPhiConj), 1 / Real.sqrt 2],
        ![-(1 / Real.sqrt 2), Real.goldenPhiConj / Real.sqrt 2]],
        det_slGoldenConjAux Real.goldenPhiConj_ne_zero⟩ := by rfl

private lemma map_toPGL_slGoldenConj_aux {α : ℝ} (hα0 : α ≠ 0)
    (hdet : (Matrix.of ![![1 / (Real.sqrt 2 * α), 1 / Real.sqrt 2],
      ![-(1 / Real.sqrt 2), α / Real.sqrt 2]]).det = 1) :
    Matrix.ProjGenLinGroup.map Complex.ofRealHom
        (toPGL (QuotientGroup.mk (⟨Matrix.of ![![1 / (Real.sqrt 2 * α), 1 / Real.sqrt 2],
          ![-(1 / Real.sqrt 2), α / Real.sqrt 2]], hdet⟩ : SL(2, ℝ)) : PSL(2, ℝ))) =
      mkFinTwo 1 (α : ℂ) (-(α : ℂ)) ((α : ℂ) ^ 2)
        (isUnit_det_goldenConj (mod_cast hα0)) := by
  have hs20 : (Real.sqrt 2 : ℂ) ≠ 0 := mod_cast (by positivity : Real.sqrt 2 ≠ 0)
  have hαC : (α : ℂ) ≠ 0 := mod_cast hα0
  have hu : (Real.sqrt 2 : ℂ) * (α : ℂ) ≠ 0 := mul_ne_zero hs20 hαC
  let g : SL(2, ℝ) := ⟨Matrix.of ![![1 / (Real.sqrt 2 * α), 1 / Real.sqrt 2],
    ![-(1 / Real.sqrt 2), α / Real.sqrt 2]], hdet⟩
  change Matrix.ProjGenLinGroup.map Complex.ofRealHom (toPGL (QuotientGroup.mk g)) = _
  rw [toPGL_mk, Matrix.ProjGenLinGroup.mk_eq_mkFinTwo (Matrix.SpecialLinearGroup.toGL g),
    Matrix.ProjGenLinGroup.map_mkFinTwo]
  simp only [Complex.ofRealHom_eq_coe]
  refine mkFinTwo_eq_of_scale _ _ hu ?_ ?_ ?_ ?_
  · change ((1 / (Real.sqrt 2 * α) : ℝ) : ℂ) * ((Real.sqrt 2 : ℂ) * α) = 1
    push_cast; field_simp [hs20, hαC]
  · change ((1 / Real.sqrt 2 : ℝ) : ℂ) * ((Real.sqrt 2 : ℂ) * α) = α
    push_cast; field_simp [hs20]
  · change ((-(1 / Real.sqrt 2) : ℝ) : ℂ) * ((Real.sqrt 2 : ℂ) * α) = -α
    push_cast; field_simp [hs20]
  · change ((α / Real.sqrt 2 : ℝ) : ℂ) * ((Real.sqrt 2 : ℂ) * α) = α ^ 2
    push_cast; field_simp [hs20]

/-- `goldenConjSharp` lies in the image of `SL(2, ℝ) →* PGL(2, ℂ)`. -/
theorem map_toPGL_slGoldenConjSharp :
    Matrix.ProjGenLinGroup.map Complex.ofRealHom
        (toPGL (slGoldenConjSharp : PSL(2, ℝ))) =
      goldenConjSharp :=
  map_toPGL_slGoldenConj_aux Real.goldenPhi_ne_zero _

/-- `goldenConjFlat` lies in the image of `SL(2, ℝ) →* PGL(2, ℂ)`. -/
theorem map_toPGL_slGoldenConjFlat :
    Matrix.ProjGenLinGroup.map Complex.ofRealHom
        (toPGL (slGoldenConjFlat : PSL(2, ℝ))) =
      goldenConjFlat :=
  map_toPGL_slGoldenConj_aux Real.goldenPhiConj_ne_zero _

/-! ### 2. Theorem 5.3 Part 1: Conjugacy of `mgoSpecPGLRep` and `J_♯`/`J_♭` intertwining -/

private lemma conj_goldenMat_generators {α r : ℂ} (hα : α ^ 2 = α + 1) (hα0 : α ≠ 0)
    (hr_eq : r = -((α - 1) ^ 2)) (hr : r ≠ 0) (hcyc : r ^ 2 - r + 1 ≠ 0) :
    let M := mkFinTwo 1 α (-α) (α ^ 2) (isUnit_det_goldenConj hα0)
    MulAut.conj M (specU r hcyc) = pgl2zToPGL2 ℂ pglU ∧
      MulAut.conj M (specK r hcyc) = pgl2zToPGL2 ℂ pglK ∧
      MulAut.conj M (specV r hr hcyc) = pgl2zToPGL2 ℂ (pglU * pglV) := by
  intro M
  have hr_lin : r = α - 2 := by
    calc
      r = -(α ^ 2 - 2 * α + 1) := by rw [hr_eq]; ring
      _ = -((α + 1) - 2 * α + 1) := by rw [hα]
      _ = α - 2 := by ring
  have ha3 : α ^ 3 = 2 * α + 1 := by linear_combination (α + 1) * hα
  have ha4 : α ^ 4 = 3 * α + 2 := by linear_combination (α ^ 2 + α + 2) * hα
  have ha5 : α ^ 5 = 5 * α + 3 := by linear_combination (α ^ 3 + α ^ 2 + 2 * α + 3) * hα
  have ha6 : α ^ 6 = 8 * α + 5 := by
    linear_combination (α ^ 4 + α ^ 3 + 2 * α ^ 2 + 3 * α + 5) * hα
  refine ⟨?_, ?_, ?_⟩
  · rw [MulAut.conj_apply, mul_inv_eq_iff_eq_mul, specU_def, pgl2zToPGL2_pglU,
      mkFinTwo_mul, mkFinTwo_mul]
    refine mkFinTwo_eq_of_scale _ _ (div_ne_zero hα0 (by norm_num : (2 : ℂ) ≠ 0)) ?_ ?_ ?_ ?_
    · rw [hr_lin]; ring_nf; simp only [ha3, hα]; ring
    · rw [hr_lin]; ring_nf; simp only [ha3, hα]; ring
    · rw [hr_lin]; ring_nf; simp only [ha4, ha3, hα]; ring
    · rw [hr_lin]; ring_nf; simp only [ha4, ha3, hα]; ring
  · rw [MulAut.conj_apply, mul_inv_eq_iff_eq_mul, specK_def, pgl2zToPGL2_pglK,
      mkFinTwo_mul, mkFinTwo_mul]
    refine mkFinTwo_eq_of_scale _ _
        (div_ne_zero (neg_ne_zero.mpr hα0) (by norm_num : (2 : ℂ) ≠ 0)) ?_ ?_ ?_ ?_
    · rw [hr_lin]; ring_nf; simp only [ha3, hα]; ring
    · rw [hr_lin]; ring_nf
    · rw [hr_lin]; ring_nf; simp only [ha4, ha3, hα]; ring
    · rw [hr_lin]; ring_nf
  · rw [MulAut.conj_apply, mul_inv_eq_iff_eq_mul, specV_def, map_mul, pgl2zToPGL2_pglU,
      pgl2zToPGL2_pglV, mkFinTwo_mul, mkFinTwo_mul, mkFinTwo_mul]
    refine mkFinTwo_eq_of_scale _ _
        (div_ne_zero (pow_ne_zero 2 hα0) (by norm_num : (2 : ℂ) ≠ 0)) ?_ ?_ ?_ ?_
    · rw [hr_lin]; ring_nf; simp only [ha5, ha4, ha3, hα]; ring
    · rw [hr_lin]; ring_nf; simp only [ha4, ha3, hα]; ring
    · rw [hr_lin]; ring_nf; simp only [ha6, ha5, ha4, ha3]; ring
    · rw [hr_lin]; ring_nf; simp only [ha5, ha4, ha3]; ring

private lemma neg_goldenPhiConj_sq_eq_sub_one_sq :
    -((Real.goldenPhiConj : ℂ) ^ 2) = -(((Real.goldenPhi : ℂ) - 1) ^ 2) := by
  have hrel : (Real.goldenPhiConj : ℂ) = 1 - (Real.goldenPhi : ℂ) := by
    linear_combination goldenPhi_complex_add_conj
  rw [hrel]; ring

private lemma neg_goldenPhi_sq_eq_sub_one_sq :
    -((Real.goldenPhi : ℂ) ^ 2) = -(((Real.goldenPhiConj : ℂ) - 1) ^ 2) := by
  have hrel : (Real.goldenPhi : ℂ) = 1 - (Real.goldenPhiConj : ℂ) := by
    linear_combination goldenPhi_complex_add_conj
  rw [hrel]; ring

/-- Conjugating `mgoSpecPGLRep` at `r = -φ̄²` by `goldenConjSharp` yields `dyerPGLRep ℂ`. -/
theorem conj_goldenConjSharp_mgoSpecPGLRep (g : PGL(2, ℤ)) :
    MulAut.conj goldenConjSharp
        (mgoSpecPGLRep (-((Real.goldenPhiConj : ℂ) ^ 2)) Complex.neg_goldenPhiConj_sq_ne_zero
          Complex.neg_goldenPhiConj_sq_sq_sub_add_one_ne_zero g) =
      dyerPGLRep ℂ g := by
  obtain ⟨hU, hK, hV⟩ := conj_goldenMat_generators goldenPhi_complex_sq
    (mod_cast Real.goldenPhi_ne_zero) neg_goldenPhiConj_sq_eq_sub_one_sq
    Complex.neg_goldenPhiConj_sq_ne_zero Complex.neg_goldenPhiConj_sq_sq_sub_add_one_ne_zero
  suffices hhom :
      (MulAut.conj goldenConjSharp : PGL(2, ℂ) →* PGL(2, ℂ)).comp
        (mgoSpecPGLRep (-((Real.goldenPhiConj : ℂ) ^ 2)) Complex.neg_goldenPhiConj_sq_ne_zero
          Complex.neg_goldenPhiConj_sq_sq_sub_add_one_ne_zero) =
      dyerPGLRep ℂ from DFunLike.congr_fun hhom g
  refine MonoidHom.eq_of_eqOn_dense closure_pglU_pglV_pglK ?_
  rintro _ (rfl | rfl | rfl)
  · simpa [goldenConjSharp_def] using hU
  · simpa [goldenConjSharp_def, pglS_eq_pglU_mul_pglV] using hV
  · simpa [goldenConjSharp_def] using hK

/-- Conjugating `mgoSpecPGLRep` at `r = -φ²` by `goldenConjFlat` yields `dyerPGLRep ℂ`. -/
theorem conj_goldenConjFlat_mgoSpecPGLRep (g : PGL(2, ℤ)) :
    MulAut.conj goldenConjFlat
        (mgoSpecPGLRep (-((Real.goldenPhi : ℂ) ^ 2)) Complex.neg_goldenPhi_sq_ne_zero
          Complex.neg_goldenPhi_sq_sq_sub_add_one_ne_zero g) =
      dyerPGLRep ℂ g := by
  obtain ⟨hU, hK, hV⟩ := conj_goldenMat_generators goldenPhiConj_complex_sq
    (mod_cast Real.goldenPhiConj_ne_zero) neg_goldenPhi_sq_eq_sub_one_sq
    Complex.neg_goldenPhi_sq_ne_zero Complex.neg_goldenPhi_sq_sq_sub_add_one_ne_zero
  suffices hhom :
      (MulAut.conj goldenConjFlat : PGL(2, ℂ) →* PGL(2, ℂ)).comp
        (mgoSpecPGLRep (-((Real.goldenPhi : ℂ) ^ 2)) Complex.neg_goldenPhi_sq_ne_zero
          Complex.neg_goldenPhi_sq_sq_sub_add_one_ne_zero) =
      dyerPGLRep ℂ from DFunLike.congr_fun hhom g
  refine MonoidHom.eq_of_eqOn_dense closure_pglU_pglV_pglK ?_
  rintro _ (rfl | rfl | rfl)
  · simpa [goldenConjFlat_def] using hU
  · simpa [goldenConjFlat_def, pglS_eq_pglU_mul_pglV] using hV
  · simpa [goldenConjFlat_def] using hK

private lemma eq_of_conj_mgo_generators {r : ℂ} (hr : r ≠ 0) (hcyc : r ^ 2 - r + 1 ≠ 0)
    {M₁ M₂ : PGL(2, ℂ)}
    (hU₁ : MulAut.conj M₁ (specU r hcyc) = pgl2zToPGL2 ℂ pglU)
    (hK₁ : MulAut.conj M₁ (specK r hcyc) = pgl2zToPGL2 ℂ pglK)
    (hV₁ : MulAut.conj M₁ (specV r hr hcyc) = pgl2zToPGL2 ℂ (pglU * pglV))
    (hU₂ : MulAut.conj M₂ (specU r hcyc) = pgl2zToPGL2 ℂ pglU)
    (hK₂ : MulAut.conj M₂ (specK r hcyc) = pgl2zToPGL2 ℂ pglK)
    (hV₂ : MulAut.conj M₂ (specV r hr hcyc) = pgl2zToPGL2 ℂ (pglU * pglV)) :
    M₁ = M₂ := by
  have hcomm {x y : PGL(2, ℂ)} (h₁ : MulAut.conj M₁ x = y) (h₂ : MulAut.conj M₂ x = y) :
      Commute (M₁ * M₂⁻¹) y := by
    rw [Commute, SemiconjBy]
    conv_lhs => rw [← h₂]
    rw [← h₁, MulAut.conj_apply, MulAut.conj_apply]; group
  have hU : Commute (M₁ * M₂⁻¹) (mkFinTwo (0 : ℂ) 1 1 0 (by norm_num)) := by
    simpa [pgl2zToPGL2_pglU] using hcomm hU₁ hU₂
  have hK : Commute (M₁ * M₂⁻¹) (mkFinTwo (-1 : ℂ) 1 0 1 (by norm_num)) := by
    simpa [pgl2zToPGL2_pglK] using hcomm hK₁ hK₂
  have hS : Commute (M₁ * M₂⁻¹) (mkFinTwo (0 : ℂ) (-1) 1 0 (by norm_num)) := by
    simpa [← pglS_eq_pglU_mul_pglV, pgl2zToPGL2_pglS] using hcomm hV₁ hV₂
  exact mul_inv_eq_one.mp (eq_one_of_commute_U_K_S hU hK hS)

private lemma eq_neg_goldenPhi_sq_of_conj_K_V {r : ℂ} (hr : r ≠ 0) (hcyc : r ^ 2 - r + 1 ≠ 0)
    {M : PGL(2, ℂ)}
    (hK : MulAut.conj M (specK r hcyc) = pgl2zToPGL2 ℂ pglK)
    (hV : MulAut.conj M (specV r hr hcyc) = pgl2zToPGL2 ℂ (pglU * pglV)) :
    r = -((Real.goldenPhiConj : ℂ) ^ 2) ∨ r = -((Real.goldenPhi : ℂ) ^ 2) := by
  have hT_eq : specT r hr = specK r hcyc * specV r hr hcyc := by
    rw [← specT_mul_specV hr hcyc, mul_assoc, ← sq, specV_sq hr hcyc, mul_one]
  have hconjT : MulAut.conj M (specT r hr) = pgl2zToPGL2 ℂ (pglK * pglS) := by
    rw [hT_eq, map_mul, hK, hV, ← pglS_eq_pglU_mul_pglV, map_mul]
  have htr_eq : traceSqDivDet (specT r hr) = traceSqDivDet (pgl2zToPGL2 ℂ (pglK * pglS)) := by
    rw [← hconjT, MulAut.conj_apply, traceSqDivDet_conj]
  rw [specT_def, traceSqDivDet_mkFinTwo, map_mul, pgl2zToPGL2_pglK, pgl2zToPGL2_pglS,
    mkFinTwo_mul, traceSqDivDet_mkFinTwo] at htr_eq
  have hnum : (r + 1) ^ 2 / r = -1 := by
    convert htr_eq using 2 <;> norm_num
  have hquad : r ^ 2 + 3 * r + 1 = 0 := by
    rw [div_eq_iff hr] at hnum
    linear_combination hnum
  exact (Complex.sq_add_three_mul_add_one_eq_zero_iff.mp hquad).symm

/-- Quantitative conjugacy classification (Theorem 5.3 Part 1): `M ∈ PGL(2, ℂ)` conjugates
`U_r, K_r, V_r` to `U, K, U V` if and only if `(r, M)` is `(-φ̄², goldenConjSharp)` or
`(-φ², goldenConjFlat)`. -/
theorem conj_mgoSpecPGLRep_eq_dyerPGLRep_generators_iff {r : ℂ} (hr : r ≠ 0)
    (hcyc : r ^ 2 - r + 1 ≠ 0) (M : PGL(2, ℂ)) :
    MulAut.conj M (specU r hcyc) = pgl2zToPGL2 ℂ pglU ∧
      MulAut.conj M (specK r hcyc) = pgl2zToPGL2 ℂ pglK ∧
      MulAut.conj M (specV r hr hcyc) = pgl2zToPGL2 ℂ (pglU * pglV) ↔
        (r = -((Real.goldenPhiConj : ℂ) ^ 2) ∧ M = goldenConjSharp) ∨
        (r = -((Real.goldenPhi : ℂ) ^ 2) ∧ M = goldenConjFlat) := by
  refine ⟨fun ⟨hU, hK, hV⟩ ↦ ?_, ?_⟩
  · rcases eq_neg_goldenPhi_sq_of_conj_K_V hr hcyc hK hV with rfl | rfl
    · left
      refine ⟨rfl, eq_of_conj_mgo_generators hr hcyc hU hK hV ?_ ?_ ?_⟩
      · simpa using conj_goldenConjSharp_mgoSpecPGLRep pglU
      · simpa using conj_goldenConjSharp_mgoSpecPGLRep pglK
      · simpa [pglS_eq_pglU_mul_pglV] using conj_goldenConjSharp_mgoSpecPGLRep pglV
    · right
      refine ⟨rfl, eq_of_conj_mgo_generators hr hcyc hU hK hV ?_ ?_ ?_⟩
      · simpa using conj_goldenConjFlat_mgoSpecPGLRep pglU
      · simpa using conj_goldenConjFlat_mgoSpecPGLRep pglK
      · simpa [pglS_eq_pglU_mul_pglV] using conj_goldenConjFlat_mgoSpecPGLRep pglV
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · exact ⟨by simpa using conj_goldenConjSharp_mgoSpecPGLRep pglU,
        by simpa using conj_goldenConjSharp_mgoSpecPGLRep pglK,
        by simpa [pglS_eq_pglU_mul_pglV] using conj_goldenConjSharp_mgoSpecPGLRep pglV⟩
    · exact ⟨by simpa using conj_goldenConjFlat_mgoSpecPGLRep pglU,
        by simpa using conj_goldenConjFlat_mgoSpecPGLRep pglK,
        by simpa [pglS_eq_pglU_mul_pglV] using conj_goldenConjFlat_mgoSpecPGLRep pglV⟩

/-- Qualitative conjugacy classification (Theorem 5.3 Part 1): `mgoSpecPGLRep r hr hcyc` is
conjugate in `PGL(2, ℂ)` to `dyerPGLRep ℂ` if and only if `r = -φ²` or `r = -φ̄²`. -/
theorem exists_conj_mgoSpecPGLRep_eq_dyerPGLRep_iff {r : ℂ} (hr : r ≠ 0)
    (hcyc : r ^ 2 - r + 1 ≠ 0) :
    (∃ M : PGL(2, ℂ), ∀ g : PGL(2, ℤ), MulAut.conj M (mgoSpecPGLRep r hr hcyc g) = dyerPGLRep ℂ g) ↔
      r = -((Real.goldenPhi : ℂ) ^ 2) ∨ r = -((Real.goldenPhiConj : ℂ) ^ 2) := by
  constructor
  · rintro ⟨M, hM⟩
    have hgens :
        MulAut.conj M (specU r hcyc) = pgl2zToPGL2 ℂ pglU ∧
          MulAut.conj M (specK r hcyc) = pgl2zToPGL2 ℂ pglK ∧
          MulAut.conj M (specV r hr hcyc) = pgl2zToPGL2 ℂ (pglU * pglV) :=
      ⟨by simpa using hM pglU, by simpa using hM pglK,
        by simpa [pglS_eq_pglU_mul_pglV] using hM pglV⟩
    rcases (conj_mgoSpecPGLRep_eq_dyerPGLRep_generators_iff hr hcyc M).mp hgens with
      ⟨rfl, _⟩ | ⟨rfl, _⟩
    · exact Or.inr rfl
    · exact Or.inl rfl
  · rintro (rfl | rfl)
    · exact ⟨goldenConjFlat, conj_goldenConjFlat_mgoSpecPGLRep⟩
    · exact ⟨goldenConjSharp, conj_goldenConjSharp_mgoSpecPGLRep⟩

/-- Intertwining with `J_♯` (Theorem 5.3 Part 1): left multiplication by `goldenConjSharp`
transforms any `mgoSpecPSLRep (-φ̄²)`-equivariant map sending `1 ↦ 1` into `jimmSharpComplex`. -/
theorem goldenConjSharp_smul_eq_jimmSharpComplex
    {ψ : OnePoint ℚ → OnePoint ℂ}
    (hψ : IsEquivariantPair
      (mgoSpecPSLRep (-((Real.goldenPhiConj : ℂ) ^ 2)) Complex.neg_goldenPhiConj_sq_ne_zero) ψ)
    (hψ1 : ψ ((1 : ℚ) : OnePoint ℚ) = ((1 : ℂ) : OnePoint ℂ))
    (x : OnePoint ℚ) :
    goldenConjSharp • ψ x = jimmSharpComplex x := by
  have heq : IsEquivariantPair (dyerPSLRep ℂ) (fun z : OnePoint ℚ ↦ goldenConjSharp • ψ z) := by
    have hconj :
        (MulAut.conj goldenConjSharp : PGL(2, ℂ) →* PGL(2, ℂ)).comp
          (mgoSpecPSLRep (-((Real.goldenPhiConj : ℂ) ^ 2)) Complex.neg_goldenPhiConj_sq_ne_zero) =
        dyerPSLRep ℂ := by
      ext g
      dsimp only [MonoidHom.comp_apply]
      have h := conj_goldenConjSharp_mgoSpecPGLRep
        (toPGL ((QuotientGroup.mk' (Subgroup.center SL(2, ℤ))) g))
      rw [mgoSpecPGLRep_toPGL, dyerPGLRep_apply, ← dyerPSLRep_apply] at h
      exact h
    simpa [hconj] using hψ.conj_smul goldenConjSharp
  have hfun : (fun z : OnePoint ℚ ↦ goldenConjSharp • ψ z) = jimmSharpComplex :=
    heq.eq_of_apply_eq isEquivariantPair_jimmSharpComplex (x₀ := ((1 : ℚ) : OnePoint ℚ))
      (by simp [hψ1])
  exact congrFun hfun x

/-- Intertwining with `J_♭` (Theorem 5.3 Part 1): left multiplication by `goldenConjFlat`
transforms any `mgoSpecPSLRep (-φ²)`-equivariant map sending `1 ↦ 1` into `jimmFlatComplex`. -/
theorem goldenConjFlat_smul_eq_jimmFlatComplex
    {ψ : OnePoint ℚ → OnePoint ℂ}
    (hψ : IsEquivariantPair
      (mgoSpecPSLRep (-((Real.goldenPhi : ℂ) ^ 2)) Complex.neg_goldenPhi_sq_ne_zero) ψ)
    (hψ1 : ψ ((1 : ℚ) : OnePoint ℚ) = ((1 : ℂ) : OnePoint ℂ))
    (x : OnePoint ℚ) :
    goldenConjFlat • ψ x = jimmFlatComplex x := by
  have heq : IsEquivariantPair (dyerPSLRep ℂ) (fun z : OnePoint ℚ ↦ goldenConjFlat • ψ z) := by
    have hconj :
        (MulAut.conj goldenConjFlat : PGL(2, ℂ) →* PGL(2, ℂ)).comp
          (mgoSpecPSLRep (-((Real.goldenPhi : ℂ) ^ 2)) Complex.neg_goldenPhi_sq_ne_zero) =
        dyerPSLRep ℂ := by
      ext g
      dsimp only [MonoidHom.comp_apply]
      have h := conj_goldenConjFlat_mgoSpecPGLRep
        (toPGL ((QuotientGroup.mk' (Subgroup.center SL(2, ℤ))) g))
      rw [mgoSpecPGLRep_toPGL, dyerPGLRep_apply, ← dyerPSLRep_apply] at h
      exact h
    simpa [hconj] using hψ.conj_smul goldenConjFlat
  have hfun : (fun z : OnePoint ℚ ↦ goldenConjFlat • ψ z) = jimmFlatComplex :=
    heq.eq_of_apply_eq isEquivariantPair_jimmFlatComplex (x₀ := ((1 : ℚ) : OnePoint ℚ))
      (by simp [hψ1])
  exact congrFun hfun x

/-! ### 3. Theorem 5.3 Parts 2 & 3: Conjugate representations `Ψ_r^±`, errata, and repair -/

private lemma conj_specNPlus_conjSpecPGLRepPlus_generators {r : ℂ} (hr : r ≠ 0)
    (hcyc : r ^ 2 - r + 1 ≠ 0)
    (hrω : r ≠ Complex.sixthRootOmega :=
      fun h ↦ hcyc (Complex.sq_sub_add_one_eq_zero_iff.mpr (Or.inl h)))
    (M : PGL(2, ℂ)) :
    (MulAut.conj M (specUPlus r hr hcyc) = pgl2zToPGL2 ℂ pglU ∧
      MulAut.conj M (specKPlus r hr hcyc) = pgl2zToPGL2 ℂ pglK ∧
      MulAut.conj M (specVPlus r hr hcyc) = pgl2zToPGL2 ℂ (pglU * pglV)) ↔
    (MulAut.conj (M * (specNPlus r hrω)⁻¹) (specU r hcyc) = pgl2zToPGL2 ℂ pglU ∧
      MulAut.conj (M * (specNPlus r hrω)⁻¹) (specK r hcyc) = pgl2zToPGL2 ℂ pglK ∧
      MulAut.conj (M * (specNPlus r hrω)⁻¹) (specV r hr hcyc) = pgl2zToPGL2 ℂ (pglU * pglV)) := by
  have hU : MulAut.conj (specNPlus r hrω) (specUPlus r hr hcyc) = specU r hcyc := by
    simpa using conj_specNPlus_conjSpecPGLRepPlus hr hcyc hrω pglU
  have hK : MulAut.conj (specNPlus r hrω) (specKPlus r hr hcyc) = specK r hcyc := by
    simpa using conj_specNPlus_conjSpecPGLRepPlus hr hcyc hrω pglK
  have hV : MulAut.conj (specNPlus r hrω) (specVPlus r hr hcyc) = specV r hr hcyc := by
    simpa using conj_specNPlus_conjSpecPGLRepPlus hr hcyc hrω pglV
  have hstep (x y : PGL(2, ℂ)) (hx : MulAut.conj (specNPlus r hrω) x = y) :
      MulAut.conj M x = MulAut.conj (M * (specNPlus r hrω)⁻¹) y := by
    rw [← hx, MulAut.conj_apply, MulAut.conj_apply, MulAut.conj_apply]
    group
  rw [hstep _ _ hU, hstep _ _ hK, hstep _ _ hV]

private lemma conj_specNMinus_conjSpecPGLRepMinus_generators {r : ℂ} (hr : r ≠ 0)
    (hcyc : r ^ 2 - r + 1 ≠ 0)
    (hrωi : r ≠ Complex.sixthRootOmega⁻¹ :=
      fun h ↦ hcyc (Complex.sq_sub_add_one_eq_zero_iff.mpr (Or.inr h)))
    (M : PGL(2, ℂ)) :
    (MulAut.conj M (specUMinus r hr hcyc) = pgl2zToPGL2 ℂ pglU ∧
      MulAut.conj M (specKMinus r hr hcyc) = pgl2zToPGL2 ℂ pglK ∧
      MulAut.conj M (specVMinus r hr hcyc) = pgl2zToPGL2 ℂ (pglU * pglV)) ↔
    (MulAut.conj (M * (specNMinus r hrωi)⁻¹) (specU r hcyc) = pgl2zToPGL2 ℂ pglU ∧
      MulAut.conj (M * (specNMinus r hrωi)⁻¹) (specK r hcyc) = pgl2zToPGL2 ℂ pglK ∧
      MulAut.conj (M * (specNMinus r hrωi)⁻¹) (specV r hr hcyc) = pgl2zToPGL2 ℂ (pglU * pglV)) := by
  have hU : MulAut.conj (specNMinus r hrωi) (specUMinus r hr hcyc) = specU r hcyc := by
    simpa using conj_specNMinus_conjSpecPGLRepMinus hr hcyc hrωi pglU
  have hK : MulAut.conj (specNMinus r hrωi) (specKMinus r hr hcyc) = specK r hcyc := by
    simpa using conj_specNMinus_conjSpecPGLRepMinus hr hcyc hrωi pglK
  have hV : MulAut.conj (specNMinus r hrωi) (specVMinus r hr hcyc) = specV r hr hcyc := by
    simpa using conj_specNMinus_conjSpecPGLRepMinus hr hcyc hrωi pglV
  have hstep (x y : PGL(2, ℂ)) (hx : MulAut.conj (specNMinus r hrωi) x = y) :
      MulAut.conj M x = MulAut.conj (M * (specNMinus r hrωi)⁻¹) y := by
    rw [← hx, MulAut.conj_apply, MulAut.conj_apply, MulAut.conj_apply]
    group
  rw [hstep _ _ hU, hstep _ _ hK, hstep _ _ hV]

/-- Repaired quantitative conjugacy classification for `Ψ_r^+` (Theorem 5.3 Part 2):
`M ∈ PGL(2, ℂ)` conjugates `U_r^+, K_r^+, V_r^+` to `U, K, U V` if and only if
`(r, M)` is `(-φ̄², goldenConjSharp * specNPlus r _)` or `(-φ², goldenConjFlat * specNPlus r _)`. -/
theorem conj_conjSpecPGLRepPlus_eq_dyerPGLRep_generators_iff {r : ℂ} (hr : r ≠ 0)
    (hcyc : r ^ 2 - r + 1 ≠ 0)
    (hrω : r ≠ Complex.sixthRootOmega :=
      fun h ↦ hcyc (Complex.sq_sub_add_one_eq_zero_iff.mpr (Or.inl h)))
    (M : PGL(2, ℂ)) :
    MulAut.conj M (specUPlus r hr hcyc) = pgl2zToPGL2 ℂ pglU ∧
      MulAut.conj M (specKPlus r hr hcyc) = pgl2zToPGL2 ℂ pglK ∧
      MulAut.conj M (specVPlus r hr hcyc) = pgl2zToPGL2 ℂ (pglU * pglV) ↔
        (r = -((Real.goldenPhiConj : ℂ) ^ 2) ∧ M = goldenConjSharp * specNPlus r hrω) ∨
        (r = -((Real.goldenPhi : ℂ) ^ 2) ∧ M = goldenConjFlat * specNPlus r hrω) := by
  rw [conj_specNPlus_conjSpecPGLRepPlus_generators hr hcyc hrω M,
    conj_mgoSpecPGLRep_eq_dyerPGLRep_generators_iff hr hcyc (M * (specNPlus r hrω)⁻¹)]
  simp only [mul_inv_eq_iff_eq_mul]

/-- Repaired quantitative conjugacy classification for `Ψ_r^-` (Theorem 5.3 Part 3):
`M ∈ PGL(2, ℂ)` conjugates `U_r^-, K_r^-, V_r^-` to `U, K, U V` if and only if
`(r, M)` is `(-φ̄², goldenConjSharp * specNMinus r _)` or
`(-φ², goldenConjFlat * specNMinus r _)`. -/
theorem conj_conjSpecPGLRepMinus_eq_dyerPGLRep_generators_iff {r : ℂ} (hr : r ≠ 0)
    (hcyc : r ^ 2 - r + 1 ≠ 0)
    (hrωi : r ≠ Complex.sixthRootOmega⁻¹ :=
      fun h ↦ hcyc (Complex.sq_sub_add_one_eq_zero_iff.mpr (Or.inr h)))
    (M : PGL(2, ℂ)) :
    MulAut.conj M (specUMinus r hr hcyc) = pgl2zToPGL2 ℂ pglU ∧
      MulAut.conj M (specKMinus r hr hcyc) = pgl2zToPGL2 ℂ pglK ∧
      MulAut.conj M (specVMinus r hr hcyc) = pgl2zToPGL2 ℂ (pglU * pglV) ↔
        (r = -((Real.goldenPhiConj : ℂ) ^ 2) ∧ M = goldenConjSharp * specNMinus r hrωi) ∨
        (r = -((Real.goldenPhi : ℂ) ^ 2) ∧ M = goldenConjFlat * specNMinus r hrωi) := by
  rw [conj_specNMinus_conjSpecPGLRepMinus_generators hr hcyc hrωi M,
    conj_mgoSpecPGLRep_eq_dyerPGLRep_generators_iff hr hcyc (M * (specNMinus r hrωi)⁻¹)]
  simp only [mul_inv_eq_iff_eq_mul]

/-- Qualitative conjugacy classification (Theorem 5.3 Part 2): `conjSpecPGLRepPlus r hr hcyc` is
conjugate in `PGL(2, ℂ)` to `dyerPGLRep ℂ` if and only if `r = -φ²` or `r = -φ̄²`. -/
theorem exists_conj_conjSpecPGLRepPlus_eq_dyerPGLRep_iff {r : ℂ} (hr : r ≠ 0)
    (hcyc : r ^ 2 - r + 1 ≠ 0) :
    (∃ M : PGL(2, ℂ), ∀ g : PGL(2, ℤ),
      MulAut.conj M (conjSpecPGLRepPlus r hr hcyc g) = dyerPGLRep ℂ g) ↔
      r = -((Real.goldenPhi : ℂ) ^ 2) ∨ r = -((Real.goldenPhiConj : ℂ) ^ 2) := by
  have hrω : r ≠ Complex.sixthRootOmega :=
    fun h ↦ hcyc (Complex.sq_sub_add_one_eq_zero_iff.mpr (Or.inl h))
  have hshift (M : PGL(2, ℂ)) :
      (∀ g : PGL(2, ℤ), MulAut.conj M (conjSpecPGLRepPlus r hr hcyc g) = dyerPGLRep ℂ g) ↔
        (∀ g : PGL(2, ℤ),
          MulAut.conj (M * (specNPlus r hrω)⁻¹) (mgoSpecPGLRep r hr hcyc g) = dyerPGLRep ℂ g) := by
    refine forall_congr' fun g ↦ ?_
    rw [← conj_specNPlus_conjSpecPGLRepPlus hr hcyc hrω g, MulAut.conj_apply, MulAut.conj_apply,
      MulAut.conj_apply]
    group
  constructor
  · rintro ⟨M, hM⟩
    exact (exists_conj_mgoSpecPGLRep_eq_dyerPGLRep_iff hr hcyc).mp ⟨M * (specNPlus r hrω)⁻¹,
      (hshift M).mp hM⟩
  · intro hr_gold
    obtain ⟨M', hM'⟩ := (exists_conj_mgoSpecPGLRep_eq_dyerPGLRep_iff hr hcyc).mpr hr_gold
    refine ⟨M' * specNPlus r hrω, (hshift (M' * specNPlus r hrω)).mpr ?_⟩
    simpa [mul_assoc] using hM'

/-- Qualitative conjugacy classification (Theorem 5.3 Part 3): `conjSpecPGLRepMinus r hr hcyc` is
conjugate in `PGL(2, ℂ)` to `dyerPGLRep ℂ` if and only if `r = -φ²` or `r = -φ̄²`. -/
theorem exists_conj_conjSpecPGLRepMinus_eq_dyerPGLRep_iff {r : ℂ} (hr : r ≠ 0)
    (hcyc : r ^ 2 - r + 1 ≠ 0) :
    (∃ M : PGL(2, ℂ), ∀ g : PGL(2, ℤ),
      MulAut.conj M (conjSpecPGLRepMinus r hr hcyc g) = dyerPGLRep ℂ g) ↔
      r = -((Real.goldenPhi : ℂ) ^ 2) ∨ r = -((Real.goldenPhiConj : ℂ) ^ 2) := by
  have hrωi : r ≠ Complex.sixthRootOmega⁻¹ :=
    fun h ↦ hcyc (Complex.sq_sub_add_one_eq_zero_iff.mpr (Or.inr h))
  have hshift (M : PGL(2, ℂ)) :
      (∀ g : PGL(2, ℤ), MulAut.conj M (conjSpecPGLRepMinus r hr hcyc g) = dyerPGLRep ℂ g) ↔
        (∀ g : PGL(2, ℤ),
          MulAut.conj (M * (specNMinus r hrωi)⁻¹) (mgoSpecPGLRep r hr hcyc g) =
            dyerPGLRep ℂ g) := by
    refine forall_congr' fun g ↦ ?_
    rw [← conj_specNMinus_conjSpecPGLRepMinus hr hcyc hrωi g, MulAut.conj_apply, MulAut.conj_apply,
      MulAut.conj_apply]
    group
  constructor
  · rintro ⟨M, hM⟩
    exact (exists_conj_mgoSpecPGLRep_eq_dyerPGLRep_iff hr hcyc).mp ⟨M * (specNMinus r hrωi)⁻¹,
      (hshift M).mp hM⟩
  · intro hr_gold
    obtain ⟨M', hM'⟩ := (exists_conj_mgoSpecPGLRep_eq_dyerPGLRep_iff hr hcyc).mpr hr_gold
    refine ⟨M' * specNMinus r hrωi, (hshift (M' * specNMinus r hrωi)).mpr ?_⟩
    simpa [mul_assoc] using hM'

lemma isUnit_det_paperErratumConj {α : ℝ} (hα0 : α ≠ 0) {ζ : ℂ}
    (hζ : ζ ^ 2 - ζ + 1 = 0) :
    IsUnit ((1 : ℂ) * (-((α : ℂ) * ζ + (α : ℂ) + ζ)) -
      (-ζ) * (1 + (α : ℂ) * ζ)) := by
  have hd : (1 : ℂ) * (-((α : ℂ) * ζ + (α : ℂ) + ζ)) - (-ζ) * (1 + (α : ℂ) * ζ) =
      -2 * (α : ℂ) := by
    linear_combination (α : ℂ) * hζ
  rw [hd]
  exact (mul_ne_zero (by norm_num) (mod_cast hα0)).isUnit

private lemma paperErratumConj_not_conj_conjUAux {α : ℝ} (hα : α ^ 2 = α + 1)
    {ζ : ℂ} (hζ : ζ ^ 2 - ζ + 1 = 0) (hζ_im : ζ.im ≠ 0)
    (hcyc : (-((α : ℂ) ^ 2)) ^ 2 - (-((α : ℂ) ^ 2)) + 1 ≠ 0)
    (hdet : IsUnit ((1 : ℂ) * (-((α : ℂ) * ζ + (α : ℂ) + ζ)) - (-ζ) * (1 + (α : ℂ) * ζ))) :
    MulAut.conj
      (mkFinTwo 1 (-ζ) (1 + (α : ℂ) * ζ) (-((α : ℂ) * ζ + (α : ℂ) + ζ)) hdet)
      (conjUAux (-((α : ℂ) ^ 2)) ζ hcyc hζ) ≠ pgl2zToPGL2 ℂ pglU := by
  intro heq
  rw [MulAut.conj_apply, mul_inv_eq_iff_eq_mul, conjUAux_def, pgl2zToPGL2_pglU,
    mkFinTwo_mul, mkFinTwo_mul, mkFinTwo_eq_mkFinTwo_iff] at heq
  obtain ⟨u, hu00, hu01, _, _⟩ := heq
  have hαC : (α : ℂ) ^ 2 = (α : ℂ) + 1 := by exact_mod_cast hα
  have hcross :
      (1 * (-((α : ℂ) ^ 2) - ζ) + -ζ * ((-((α : ℂ) ^ 2)) ^ 2 * ζ ^ 2 + -((α : ℂ) ^ 2))) *
          (-((α : ℂ) * ζ + (α : ℂ) + ζ)) =
        (1 * (ζ + 1) + -ζ * (-(-((α : ℂ) ^ 2)) + ζ)) * (1 + (α : ℂ) * ζ) := by
    have hmul1 := congrArg (· * (-((α : ℂ) * ζ + (α : ℂ) + ζ))) hu00
    have hmul2 := congrArg (· * (1 + (α : ℂ) * ζ)) hu01
    calc
      (1 * (-((α : ℂ) ^ 2) - ζ) + -ζ * ((-((α : ℂ) ^ 2)) ^ 2 * ζ ^ 2 + -((α : ℂ) ^ 2))) *
            (-((α : ℂ) * ζ + (α : ℂ) + ζ))
          = (1 * (-((α : ℂ) ^ 2) - ζ) + -ζ * ((-((α : ℂ) ^ 2)) ^ 2 * ζ ^ 2 + -((α : ℂ) ^ 2))) *
              (u : ℂ) * (-((α : ℂ) * ζ + (α : ℂ) + ζ)) * (u : ℂ)⁻¹ := by
              rw [mul_assoc _ (u : ℂ), mul_comm (u : ℂ), ← mul_assoc,
                mul_inv_cancel_right₀ u.ne_zero]
      _ = (0 * 1 + 1 * (1 + (α : ℂ) * ζ)) * (-((α : ℂ) * ζ + (α : ℂ) + ζ)) * (u : ℂ)⁻¹ := by
            rw [hmul1]
      _ = (0 * -ζ + 1 * (-((α : ℂ) * ζ + (α : ℂ) + ζ))) * (1 + (α : ℂ) * ζ) * (u : ℂ)⁻¹ := by
            ring
      _ = (1 * (ζ + 1) + -ζ * (-(-((α : ℂ) ^ 2)) + ζ)) * (u : ℂ) * (1 + (α : ℂ) * ζ) *
            (u : ℂ)⁻¹ := by
            rw [← hmul2]
      _ = (1 * (ζ + 1) + -ζ * (-(-((α : ℂ) ^ 2)) + ζ)) * (1 + (α : ℂ) * ζ) := by
            rw [mul_assoc _ (u : ℂ), mul_comm (u : ℂ), ← mul_assoc,
              mul_inv_cancel_right₀ u.ne_zero]
  set a : ℂ := (α : ℂ)
  have hζ2 : ζ ^ 2 = ζ - 1 := by linear_combination hζ
  have hζ3 : ζ ^ 3 = -1 := by linear_combination (ζ + 1) * hζ
  have hζ4 : ζ ^ 4 = -ζ := by linear_combination (ζ ^ 2 + ζ) * hζ
  have ha3 : a ^ 3 = 2 * a + 1 := by linear_combination (a + 1) * hαC
  have ha4 : a ^ 4 = 3 * a + 2 := by linear_combination (a ^ 2 + a + 2) * hαC
  have ha5 : a ^ 5 = 5 * a + 3 := by linear_combination (a ^ 3 + a ^ 2 + 2 * a + 3) * hαC
  have hlin : (-3 * a - 4) + (-7 * a - 3) * ζ = 0 := by
    calc
      (-3 * a - 4) + (-7 * a - 3) * ζ
          = (-a ^ 5 - a ^ 4 + a ^ 2 + 1) * ζ + (-a ^ 5 + a ^ 3 + a ^ 2 - a - 3) := by
            rw [ha5, ha4, ha3, hαC]; ring
      _ = -1 + a * (-1) + a ^ 2 * ζ * 2 - a ^ 2 * (ζ - 1) + a ^ 3 + a ^ 4 * (-ζ) +
            a ^ 5 * (-1) + a ^ 5 * (-ζ) - ζ + (ζ - 1) * 2 := by ring
      _ = -1 + a * ζ ^ 3 + a ^ 2 * ζ * 2 - a ^ 2 * ζ ^ 2 + a ^ 3 + a ^ 4 * ζ ^ 4 +
            a ^ 5 * ζ ^ 3 + a ^ 5 * ζ ^ 4 - ζ + ζ ^ 2 * 2 := by rw [← hζ4, ← hζ3, ← hζ2]
      _ = (1 * (-a ^ 2 - ζ) + -ζ * ((-a ^ 2) ^ 2 * ζ ^ 2 + -a ^ 2)) * (-(a * ζ + a + ζ)) -
            (1 * (ζ + 1) + -ζ * (-(-a ^ 2) + ζ)) * (1 + a * ζ) := by ring
      _ = 0 := sub_eq_zero.mpr hcross
  have him := congrArg Complex.im hlin
  have hlin_im : ((-3 * (α : ℂ) - 4) + (-7 * (α : ℂ) - 3) * ζ).im = (-7 * α - 3) * ζ.im := by
    simp [Complex.add_im, Complex.sub_im, Complex.mul_im]
  rw [hlin_im] at him
  have hcoeff : -7 * α - 3 = 0 := (mul_eq_zero.mp him).resolve_right hζ_im
  have hα_val : α = -3 / 7 := by linarith
  have hquad_false : (-3 / 7 : ℝ) ^ 2 = (-3 / 7 : ℝ) + 1 := by rw [← hα_val]; exact hα
  norm_num at hquad_false

/-- Source erratum disproof (`arXiv:2509.06036v1`, line 1479): the displayed matrix
`[[1, -ω], [1 + φ̄ ω, -(φ̄ ω + φ̄ + ω)]]` does not conjugate `specUPlus (-φ̄²)` to `pglU`. -/
theorem paperErratumConjPlusSharp_not_conj_specUPlus :
    MulAut.conj
      (mkFinTwo 1 (-Complex.sixthRootOmega)
        (1 + (Real.goldenPhiConj : ℂ) * Complex.sixthRootOmega)
        (-((Real.goldenPhiConj : ℂ) * Complex.sixthRootOmega +
          (Real.goldenPhiConj : ℂ) + Complex.sixthRootOmega))
        (isUnit_det_paperErratumConj Real.goldenPhiConj_ne_zero
          Complex.sixthRootOmega_sq_sub_add_one))
      (specUPlus (-((Real.goldenPhiConj : ℂ) ^ 2)) Complex.neg_goldenPhiConj_sq_ne_zero
        Complex.neg_goldenPhiConj_sq_sq_sub_add_one_ne_zero) ≠
      pgl2zToPGL2 ℂ pglU := by
  rw [specUPlus_eq_mkFinTwo]
  exact paperErratumConj_not_conj_conjUAux Real.goldenPhiConj_sq
    Complex.sixthRootOmega_sq_sub_add_one (ne_of_gt Complex.sixthRootOmega_im_pos)
    Complex.neg_goldenPhiConj_sq_sq_sub_add_one_ne_zero _

/-- Source erratum disproof (`arXiv:2509.06036v1`, line 1482): the displayed matrix
`[[1, -ω], [1 + φ ω, -(φ ω + φ + ω)]]` does not conjugate `specUPlus (-φ²)` to `pglU`. -/
theorem paperErratumConjPlusFlat_not_conj_specUPlus :
    MulAut.conj
      (mkFinTwo 1 (-Complex.sixthRootOmega)
        (1 + (Real.goldenPhi : ℂ) * Complex.sixthRootOmega)
        (-((Real.goldenPhi : ℂ) * Complex.sixthRootOmega +
          (Real.goldenPhi : ℂ) + Complex.sixthRootOmega))
        (isUnit_det_paperErratumConj Real.goldenPhi_ne_zero
          Complex.sixthRootOmega_sq_sub_add_one))
      (specUPlus (-((Real.goldenPhi : ℂ) ^ 2)) Complex.neg_goldenPhi_sq_ne_zero
        Complex.neg_goldenPhi_sq_sq_sub_add_one_ne_zero) ≠
      pgl2zToPGL2 ℂ pglU := by
  rw [specUPlus_eq_mkFinTwo]
  exact paperErratumConj_not_conj_conjUAux Real.goldenPhi_sq
    Complex.sixthRootOmega_sq_sub_add_one (ne_of_gt Complex.sixthRootOmega_im_pos)
    Complex.neg_goldenPhi_sq_sq_sub_add_one_ne_zero _

/-- Source erratum disproof (`arXiv:2509.06036v1`, line 1502): the displayed matrix
`[[1, -ω⁻¹], [1 + φ̄ ω⁻¹, -(φ̄ ω⁻¹ + φ̄ + ω⁻¹)]]` does not conjugate `specUMinus (-φ̄²)` to
`pglU`. -/
theorem paperErratumConjMinusSharp_not_conj_specUMinus :
    MulAut.conj
      (mkFinTwo 1 (-Complex.sixthRootOmega⁻¹)
        (1 + (Real.goldenPhiConj : ℂ) * Complex.sixthRootOmega⁻¹)
        (-((Real.goldenPhiConj : ℂ) * Complex.sixthRootOmega⁻¹ +
          (Real.goldenPhiConj : ℂ) + Complex.sixthRootOmega⁻¹))
        (isUnit_det_paperErratumConj Real.goldenPhiConj_ne_zero
          Complex.sixthRootOmega_inv_sq_sub_add_one))
      (specUMinus (-((Real.goldenPhiConj : ℂ) ^ 2)) Complex.neg_goldenPhiConj_sq_ne_zero
        Complex.neg_goldenPhiConj_sq_sq_sub_add_one_ne_zero) ≠
      pgl2zToPGL2 ℂ pglU := by
  rw [specUMinus_eq_mkFinTwo]
  exact paperErratumConj_not_conj_conjUAux Real.goldenPhiConj_sq
    Complex.sixthRootOmega_inv_sq_sub_add_one (ne_of_lt Complex.sixthRootOmega_inv_im_neg)
    Complex.neg_goldenPhiConj_sq_sq_sub_add_one_ne_zero _

/-- Source erratum disproof (`arXiv:2509.06036v1`, line 1505): the displayed matrix
`[[1, -ω⁻¹], [1 + φ ω⁻¹, -(φ ω⁻¹ + φ + ω⁻¹)]]` does not conjugate `specUMinus (-φ²)` to
`pglU`. -/
theorem paperErratumConjMinusFlat_not_conj_specUMinus :
    MulAut.conj
      (mkFinTwo 1 (-Complex.sixthRootOmega⁻¹)
        (1 + (Real.goldenPhi : ℂ) * Complex.sixthRootOmega⁻¹)
        (-((Real.goldenPhi : ℂ) * Complex.sixthRootOmega⁻¹ +
          (Real.goldenPhi : ℂ) + Complex.sixthRootOmega⁻¹))
        (isUnit_det_paperErratumConj Real.goldenPhi_ne_zero
          Complex.sixthRootOmega_inv_sq_sub_add_one))
      (specUMinus (-((Real.goldenPhi : ℂ) ^ 2)) Complex.neg_goldenPhi_sq_ne_zero
        Complex.neg_goldenPhi_sq_sq_sub_add_one_ne_zero) ≠
      pgl2zToPGL2 ℂ pglU := by
  rw [specUMinus_eq_mkFinTwo]
  exact paperErratumConj_not_conj_conjUAux Real.goldenPhi_sq
    Complex.sixthRootOmega_inv_sq_sub_add_one (ne_of_lt Complex.sixthRootOmega_inv_im_neg)
    Complex.neg_goldenPhi_sq_sq_sub_add_one_ne_zero _

/-- `specNPlus r hrω` maps `ω⁻¹` to `r` on `OnePoint ℂ`. -/
@[simp] theorem specNPlus_smul_sixthRootOmega_inv {r : ℂ}
    (hrω : r ≠ Complex.sixthRootOmega) :
    specNPlus r hrω • ((Complex.sixthRootOmega⁻¹ : ℂ) : OnePoint ℂ) = (r : OnePoint ℂ) := by
  classical
  have h1ω : 1 - Complex.sixthRootOmega ≠ 0 := by
    rw [← Complex.sixthRootOmega_inv]
    exact inv_ne_zero Complex.sixthRootOmega_ne_zero
  rw [specNPlus_def, mkFinTwo_smul_coe]
  simp only [zero_mul, zero_add, h1ω, ↓reduceIte, OnePoint.coe_eq_coe]
  rw [div_eq_iff h1ω, ← Complex.sixthRootOmega_inv]
  have hmul : Complex.sixthRootOmega * Complex.sixthRootOmega⁻¹ = 1 :=
    mul_inv_cancel₀ Complex.sixthRootOmega_ne_zero
  linear_combination -hmul

/-- `specNMinus r hrωi` maps `ω` to `r` on `OnePoint ℂ`. -/
@[simp] theorem specNMinus_smul_sixthRootOmega {r : ℂ}
    (hrωi : r ≠ Complex.sixthRootOmega⁻¹) :
    specNMinus r hrωi • ((Complex.sixthRootOmega : ℂ) : OnePoint ℂ) = (r : OnePoint ℂ) := by
  classical
  have h1ωi : 1 - Complex.sixthRootOmega⁻¹ ≠ 0 := by
    rw [Complex.sixthRootOmega_inv, sub_sub_cancel]
    exact Complex.sixthRootOmega_ne_zero
  rw [specNMinus_def, mkFinTwo_smul_coe]
  simp only [zero_mul, zero_add, h1ωi, ↓reduceIte, OnePoint.coe_eq_coe]
  rw [div_eq_iff h1ωi, show 1 - Complex.sixthRootOmega⁻¹ = Complex.sixthRootOmega by
    rw [Complex.sixthRootOmega_inv]; ring]
  have hmul : Complex.sixthRootOmega⁻¹ * Complex.sixthRootOmega = 1 :=
    inv_mul_cancel₀ Complex.sixthRootOmega_ne_zero
  linear_combination -hmul

/-- Intertwining for `Ψ_{-φ̄²}^+` with `ψ(1) = ω⁻¹`: left multiplication by
`goldenConjSharp * specNPlus` yields `jimmFlatComplex` on `OnePoint ℚ`. -/
theorem goldenConjSharp_mul_specNPlus_smul_eq_jimmFlatComplex
    {ψ : OnePoint ℚ → OnePoint ℂ}
    (hψ : IsEquivariantPair
      (conjSpecPSLRepPlus (-((Real.goldenPhiConj : ℂ) ^ 2)) Complex.neg_goldenPhiConj_sq_ne_zero)
      ψ)
    (hψ1 : ψ ((1 : ℚ) : OnePoint ℚ) = ((Complex.sixthRootOmega⁻¹ : ℂ) : OnePoint ℂ))
    (hrω : -((Real.goldenPhiConj : ℂ) ^ 2) ≠ Complex.sixthRootOmega :=
      fun h ↦ Complex.neg_goldenPhiConj_sq_sq_sub_add_one_ne_zero
        (Complex.sq_sub_add_one_eq_zero_iff.mpr (Or.inl h)))
    (x : OnePoint ℚ) :
    (goldenConjSharp *
      specNPlus (-((Real.goldenPhiConj : ℂ) ^ 2)) hrω) • ψ x = jimmFlatComplex x := by
  set M := goldenConjSharp * specNPlus (-((Real.goldenPhiConj : ℂ) ^ 2)) hrω
  have heq : IsEquivariantPair (dyerPSLRep ℂ) (fun z : OnePoint ℚ ↦ M • ψ z) := by
    have hconj :
        (MulAut.conj M : PGL(2, ℂ) →* PGL(2, ℂ)).comp
          (conjSpecPSLRepPlus (-((Real.goldenPhiConj : ℂ) ^ 2))
            Complex.neg_goldenPhiConj_sq_ne_zero) =
        dyerPSLRep ℂ := by
      ext g
      rw [MonoidHom.comp_apply, MonoidHom.comp_apply]
      have h1 := conj_specNPlus_conjSpecPSLRepPlus Complex.neg_goldenPhiConj_sq_ne_zero hrω
        ((QuotientGroup.mk' (Subgroup.center SL(2, ℤ))) g)
      have h2 := conj_goldenConjSharp_mgoSpecPGLRep
        (toPGL ((QuotientGroup.mk' (Subgroup.center SL(2, ℤ))) g))
      rw [mgoSpecPGLRep_toPGL] at h2
      rw [show M = goldenConjSharp * specNPlus _ hrω from rfl, coe_mulAut_conj_mul, h1, h2,
        dyerPGLRep_apply, ← dyerPSLRep_apply]; rfl
    simpa [hconj] using hψ.conj_smul M
  have hfun : (fun z : OnePoint ℚ ↦ M • ψ z) = jimmFlatComplex :=
    heq.eq_of_apply_eq isEquivariantPair_jimmFlatComplex (x₀ := ((1 : ℚ) : OnePoint ℚ))
      (by simp [M, hψ1, mul_smul])
  exact congrFun hfun x

/-- Intertwining for `Ψ_{-φ²}^+` with `ψ(1) = ω⁻¹`: left multiplication by
`goldenConjFlat * specNPlus` yields `jimmSharpComplex` on `OnePoint ℚ`. -/
theorem goldenConjFlat_mul_specNPlus_smul_eq_jimmSharpComplex
    {ψ : OnePoint ℚ → OnePoint ℂ}
    (hψ : IsEquivariantPair
      (conjSpecPSLRepPlus (-((Real.goldenPhi : ℂ) ^ 2)) Complex.neg_goldenPhi_sq_ne_zero) ψ)
    (hψ1 : ψ ((1 : ℚ) : OnePoint ℚ) = ((Complex.sixthRootOmega⁻¹ : ℂ) : OnePoint ℂ))
    (hrω : -((Real.goldenPhi : ℂ) ^ 2) ≠ Complex.sixthRootOmega :=
      fun h ↦ Complex.neg_goldenPhi_sq_sq_sub_add_one_ne_zero
        (Complex.sq_sub_add_one_eq_zero_iff.mpr (Or.inl h)))
    (x : OnePoint ℚ) :
    (goldenConjFlat *
      specNPlus (-((Real.goldenPhi : ℂ) ^ 2)) hrω) • ψ x = jimmSharpComplex x := by
  set M := goldenConjFlat * specNPlus (-((Real.goldenPhi : ℂ) ^ 2)) hrω
  have heq : IsEquivariantPair (dyerPSLRep ℂ) (fun z : OnePoint ℚ ↦ M • ψ z) := by
    have hconj :
        (MulAut.conj M : PGL(2, ℂ) →* PGL(2, ℂ)).comp
          (conjSpecPSLRepPlus (-((Real.goldenPhi : ℂ) ^ 2)) Complex.neg_goldenPhi_sq_ne_zero) =
        dyerPSLRep ℂ := by
      ext g
      rw [MonoidHom.comp_apply, MonoidHom.comp_apply]
      have h1 := conj_specNPlus_conjSpecPSLRepPlus Complex.neg_goldenPhi_sq_ne_zero hrω
        ((QuotientGroup.mk' (Subgroup.center SL(2, ℤ))) g)
      have h2 := conj_goldenConjFlat_mgoSpecPGLRep
        (toPGL ((QuotientGroup.mk' (Subgroup.center SL(2, ℤ))) g))
      rw [mgoSpecPGLRep_toPGL] at h2
      rw [show M = goldenConjFlat * specNPlus _ hrω from rfl, coe_mulAut_conj_mul, h1, h2,
        dyerPGLRep_apply, ← dyerPSLRep_apply]; rfl
    simpa [hconj] using hψ.conj_smul M
  have hfun : (fun z : OnePoint ℚ ↦ M • ψ z) = jimmSharpComplex :=
    heq.eq_of_apply_eq isEquivariantPair_jimmSharpComplex (x₀ := ((1 : ℚ) : OnePoint ℚ))
      (by simp [M, hψ1, mul_smul])
  exact congrFun hfun x

/-- Intertwining for `Ψ_{-φ̄²}^-` with `ψ(1) = ω`: left multiplication by
`goldenConjSharp * specNMinus` yields `jimmFlatComplex` on `OnePoint ℚ`. -/
theorem goldenConjSharp_mul_specNMinus_smul_eq_jimmFlatComplex
    {ψ : OnePoint ℚ → OnePoint ℂ}
    (hψ : IsEquivariantPair
      (conjSpecPSLRepMinus (-((Real.goldenPhiConj : ℂ) ^ 2)) Complex.neg_goldenPhiConj_sq_ne_zero)
      ψ)
    (hψ1 : ψ ((1 : ℚ) : OnePoint ℚ) = ((Complex.sixthRootOmega : ℂ) : OnePoint ℂ))
    (hrωi : -((Real.goldenPhiConj : ℂ) ^ 2) ≠ Complex.sixthRootOmega⁻¹ :=
      fun h ↦ Complex.neg_goldenPhiConj_sq_sq_sub_add_one_ne_zero
        (Complex.sq_sub_add_one_eq_zero_iff.mpr (Or.inr h)))
    (x : OnePoint ℚ) :
    (goldenConjSharp *
      specNMinus (-((Real.goldenPhiConj : ℂ) ^ 2)) hrωi) • ψ x = jimmFlatComplex x := by
  set M := goldenConjSharp * specNMinus (-((Real.goldenPhiConj : ℂ) ^ 2)) hrωi
  have heq : IsEquivariantPair (dyerPSLRep ℂ) (fun z : OnePoint ℚ ↦ M • ψ z) := by
    have hconj :
        (MulAut.conj M : PGL(2, ℂ) →* PGL(2, ℂ)).comp
          (conjSpecPSLRepMinus (-((Real.goldenPhiConj : ℂ) ^ 2))
            Complex.neg_goldenPhiConj_sq_ne_zero) =
        dyerPSLRep ℂ := by
      ext g
      rw [MonoidHom.comp_apply, MonoidHom.comp_apply]
      have h1 := conj_specNMinus_conjSpecPSLRepMinus Complex.neg_goldenPhiConj_sq_ne_zero hrωi
        ((QuotientGroup.mk' (Subgroup.center SL(2, ℤ))) g)
      have h2 := conj_goldenConjSharp_mgoSpecPGLRep
        (toPGL ((QuotientGroup.mk' (Subgroup.center SL(2, ℤ))) g))
      rw [mgoSpecPGLRep_toPGL] at h2
      rw [show M = goldenConjSharp * specNMinus _ hrωi from rfl, coe_mulAut_conj_mul, h1, h2,
        dyerPGLRep_apply, ← dyerPSLRep_apply]; rfl
    simpa [hconj] using hψ.conj_smul M
  have hfun : (fun z : OnePoint ℚ ↦ M • ψ z) = jimmFlatComplex :=
    heq.eq_of_apply_eq isEquivariantPair_jimmFlatComplex (x₀ := ((1 : ℚ) : OnePoint ℚ))
      (by simp [M, hψ1, mul_smul])
  exact congrFun hfun x

/-- Intertwining for `Ψ_{-φ²}^-` with `ψ(1) = ω`: left multiplication by
`goldenConjFlat * specNMinus` yields `jimmSharpComplex` on `OnePoint ℚ`. -/
theorem goldenConjFlat_mul_specNMinus_smul_eq_jimmSharpComplex
    {ψ : OnePoint ℚ → OnePoint ℂ}
    (hψ : IsEquivariantPair
      (conjSpecPSLRepMinus (-((Real.goldenPhi : ℂ) ^ 2)) Complex.neg_goldenPhi_sq_ne_zero) ψ)
    (hψ1 : ψ ((1 : ℚ) : OnePoint ℚ) = ((Complex.sixthRootOmega : ℂ) : OnePoint ℂ))
    (hrωi : -((Real.goldenPhi : ℂ) ^ 2) ≠ Complex.sixthRootOmega⁻¹ :=
      fun h ↦ Complex.neg_goldenPhi_sq_sq_sub_add_one_ne_zero
        (Complex.sq_sub_add_one_eq_zero_iff.mpr (Or.inr h)))
    (x : OnePoint ℚ) :
    (goldenConjFlat *
      specNMinus (-((Real.goldenPhi : ℂ) ^ 2)) hrωi) • ψ x = jimmSharpComplex x := by
  set M := goldenConjFlat * specNMinus (-((Real.goldenPhi : ℂ) ^ 2)) hrωi
  have heq : IsEquivariantPair (dyerPSLRep ℂ) (fun z : OnePoint ℚ ↦ M • ψ z) := by
    have hconj :
        (MulAut.conj M : PGL(2, ℂ) →* PGL(2, ℂ)).comp
          (conjSpecPSLRepMinus (-((Real.goldenPhi : ℂ) ^ 2)) Complex.neg_goldenPhi_sq_ne_zero) =
        dyerPSLRep ℂ := by
      ext g
      rw [MonoidHom.comp_apply, MonoidHom.comp_apply]
      have h1 := conj_specNMinus_conjSpecPSLRepMinus Complex.neg_goldenPhi_sq_ne_zero hrωi
        ((QuotientGroup.mk' (Subgroup.center SL(2, ℤ))) g)
      have h2 := conj_goldenConjFlat_mgoSpecPGLRep
        (toPGL ((QuotientGroup.mk' (Subgroup.center SL(2, ℤ))) g))
      rw [mgoSpecPGLRep_toPGL] at h2
      rw [show M = goldenConjFlat * specNMinus _ hrωi from rfl, coe_mulAut_conj_mul, h1, h2,
        dyerPGLRep_apply, ← dyerPSLRep_apply]; rfl
    simpa [hconj] using hψ.conj_smul M
  have hfun : (fun z : OnePoint ℚ ↦ M • ψ z) = jimmSharpComplex :=
    heq.eq_of_apply_eq isEquivariantPair_jimmSharpComplex (x₀ := ((1 : ℚ) : OnePoint ℚ))
      (by simp [M, hψ1, mul_smul])
  exact congrFun hfun x

/-! ### 4. Real golden specializations, projective determinant exact sequence, and lifts -/

private lemma not_mem_range_toPGL_real_of_det_neg {a b c d : ℝ}
    (h : IsUnit (a * d - b * c)) (hneg : a * d - b * c < 0) :
    mkFinTwo a b c d h ∉ (Matrix.SpecialLinearGroup.toPGL (n := Fin 2) (R := ℝ)).range := by
  rw [mkFinTwo_def, Matrix.ProjGenLinGroup.mk_mem_range_toPGL_iff]
  rintro ⟨u, hu⟩
  have hval := congrArg Units.val hu
  simp only [Units.val_pow_eq_pow_val, Fintype.card_fin, Matrix.GeneralLinearGroup.val_det_apply,
    Matrix.GeneralLinearGroup.coe_mkFinTwo, Matrix.det_fin_two, Matrix.of_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one] at hval
  linarith [sq_nonneg (u : ℝ)]

/-- For `r < 0`, `specTReal r hr` does not lift to `SL(2, ℝ)`. -/
theorem specTReal_notMem_range_toPGL_of_neg {r : ℝ} (hr : r ≠ 0) (hr_neg : r < 0) :
    specTReal r hr ∉ (Matrix.SpecialLinearGroup.toPGL (n := Fin 2) (R := ℝ)).range := by
  rw [specTReal_def]
  exact not_mem_range_toPGL_real_of_det_neg _ (by linarith)

/-- For `r < 0`, `specSReal r hr` does not lift to `SL(2, ℝ)`. -/
theorem specSReal_notMem_range_toPGL_of_neg {r : ℝ} (hr : r ≠ 0) (hr_neg : r < 0) :
    specSReal r hr ∉ (Matrix.SpecialLinearGroup.toPGL (n := Fin 2) (R := ℝ)).range := by
  rw [specSReal_def]
  exact not_mem_range_toPGL_real_of_det_neg _ (by linarith)

/-- `specTReal` at `r = -φ²` does not lie in the image of `SL(2, ℝ) →* PGL(2, ℝ)`. -/
theorem specTReal_neg_goldenPhi_sq_notMem_range_toPGL :
    specTReal (-Real.goldenPhi ^ 2) (neg_ne_zero.mpr (pow_ne_zero 2 Real.goldenPhi_ne_zero)) ∉
      (Matrix.SpecialLinearGroup.toPGL (n := Fin 2) (R := ℝ)).range :=
  specTReal_notMem_range_toPGL_of_neg _ (neg_lt_zero.mpr Real.goldenPhi_sq_pos)

/-- `specSReal` at `r = -φ²` does not lie in the image of `SL(2, ℝ) →* PGL(2, ℝ)`. -/
theorem specSReal_neg_goldenPhi_sq_notMem_range_toPGL :
    specSReal (-Real.goldenPhi ^ 2) (neg_ne_zero.mpr (pow_ne_zero 2 Real.goldenPhi_ne_zero)) ∉
      (Matrix.SpecialLinearGroup.toPGL (n := Fin 2) (R := ℝ)).range :=
  specSReal_notMem_range_toPGL_of_neg _ (neg_lt_zero.mpr Real.goldenPhi_sq_pos)

/-- `specTReal` at `r = -φ̄²` does not lie in the image of `SL(2, ℝ) →* PGL(2, ℝ)`. -/
theorem specTReal_neg_goldenPhiConj_sq_notMem_range_toPGL :
    specTReal (-Real.goldenPhiConj ^ 2)
        (neg_ne_zero.mpr (pow_ne_zero 2 Real.goldenPhiConj_ne_zero)) ∉
      (Matrix.SpecialLinearGroup.toPGL (n := Fin 2) (R := ℝ)).range :=
  specTReal_notMem_range_toPGL_of_neg _ (neg_lt_zero.mpr Real.goldenPhiConj_sq_pos)

/-- `specSReal` at `r = -φ̄²` does not lie in the image of `SL(2, ℝ) →* PGL(2, ℝ)`. -/
theorem specSReal_neg_goldenPhiConj_sq_notMem_range_toPGL :
    specSReal (-Real.goldenPhiConj ^ 2)
        (neg_ne_zero.mpr (pow_ne_zero 2 Real.goldenPhiConj_ne_zero)) ∉
      (Matrix.SpecialLinearGroup.toPGL (n := Fin 2) (R := ℝ)).range :=
  specSReal_notMem_range_toPGL_of_neg _ (neg_lt_zero.mpr Real.goldenPhiConj_sq_pos)

/-- For any `r < 0`, `mgoSpecPSLRepReal r hr g` lifts to `SL(2, ℝ)` if and only if
`g ∈ dyerSubgroup`. -/
theorem mgoSpecPSLRepReal_mem_range_toPGL_iff {r : ℝ} (hr : r ≠ 0) (hr_neg : r < 0)
    (g : PSL(2, ℤ)) :
    mgoSpecPSLRepReal r hr g ∈ (Matrix.SpecialLinearGroup.toPGL (n := Fin 2) (R := ℝ)).range ↔
      g ∈ dyerSubgroup := by
  rw [← Matrix.ProjGenLinGroup.ker_detClass, MonoidHom.mem_ker]
  set φ : PSL(2, ℤ) →* ℝˣ ⧸ (powMonoidHom (α := ℝˣ) (Fintype.card (Fin 2))).range :=
    (Matrix.ProjGenLinGroup.detClass (n := Fin 2) (R := ℝ)).comp (mgoSpecPSLRepReal r hr)
  have hL : φ pslL = 1 := by
    change Matrix.ProjGenLinGroup.detClass (mgoSpecPSLRepReal r hr pslL) = 1
    rw [mgoSpecPSLRepReal_pslL, ← MonoidHom.mem_ker, Matrix.ProjGenLinGroup.ker_detClass,
      specLReal_def, mkFinTwo_def, Matrix.ProjGenLinGroup.mk_mem_range_toPGL_iff]
    refine ⟨1, Units.ext ?_⟩
    simp [Matrix.GeneralLinearGroup.val_det_apply, Matrix.det_fin_two]
  have hS_ne : φ pslS ≠ 1 := by
    intro h1
    change Matrix.ProjGenLinGroup.detClass (mgoSpecPSLRepReal r hr pslS) = 1 at h1
    rw [mgoSpecPSLRepReal_pslS, ← MonoidHom.mem_ker, Matrix.ProjGenLinGroup.ker_detClass] at h1
    exact specSReal_notMem_range_toPGL_of_neg hr hr_neg h1
  have hS_sq : φ pslS ^ 2 = 1 := by
    change Matrix.ProjGenLinGroup.detClass (mgoSpecPSLRepReal r hr pslS) ^ 2 = 1
    rw [← map_pow, mgoSpecPSLRepReal_pslS, specSReal_sq hr, map_one]
  have hsub : dyerSubgroup ≤ φ.ker := by
    rw [dyerSubgroup_def, Subgroup.closure_le]
    rintro _ (rfl | rfl)
    · exact hL
    · change φ (pslS * pslL * pslS) = 1
      rw [map_mul, map_mul, hL, mul_one, ← sq, hS_sq]
  refine ⟨fun hg ↦ (mem_dyerSubgroup_or_pslS_mul_mem g).resolve_right fun hSg ↦ ?_,
    fun hg ↦ hsub hg⟩
  have h1 : φ (pslS * g) = 1 := hsub hSg
  rw [map_mul, show φ g = 1 from hg, mul_one] at h1
  exact hS_ne h1

/-- For any `r < 0`, `mgoSpecPSLRepReal r hr g` lies in the kernel of `detClass` if and only if
`g ∈ dyerSubgroup`. -/
theorem mgoSpecPSLRepReal_mem_ker_detClass_iff {r : ℝ} (hr : r ≠ 0) (hr_neg : r < 0)
    (g : PSL(2, ℤ)) :
    mgoSpecPSLRepReal r hr g ∈
        (Matrix.ProjGenLinGroup.detClass (n := Fin 2) (R := ℝ)).ker ↔
      g ∈ dyerSubgroup := by
  rw [Matrix.ProjGenLinGroup.ker_detClass]
  exact mgoSpecPSLRepReal_mem_range_toPGL_iff hr hr_neg g

private noncomputable def realUnitsSignHom : ℝˣ →* ℤˣ where
  toFun u := if 0 < (u : ℝ) then 1 else -1
  map_one' := by simp
  map_mul' u v := by
    by_cases hu : 0 < (u : ℝ) <;> by_cases hv : 0 < (v : ℝ)
    · simp [hu, hv, mul_pos hu hv]
    · have hv' : (v : ℝ) < 0 := lt_of_le_of_ne (not_lt.mp hv) v.ne_zero
      have huv : ¬ 0 < (u : ℝ) * (v : ℝ) := not_lt.mpr (mul_nonpos_of_nonneg_of_nonpos hu.le hv'.le)
      simp [hu, hv, huv]
    · have hu' : (u : ℝ) < 0 := lt_of_le_of_ne (not_lt.mp hu) u.ne_zero
      have huv : ¬ 0 < (u : ℝ) * (v : ℝ) := not_lt.mpr (mul_nonpos_of_nonpos_of_nonneg hu'.le hv.le)
      simp [hu, hv, huv]
    · have hu' : (u : ℝ) < 0 := lt_of_le_of_ne (not_lt.mp hu) u.ne_zero
      have hv' : (v : ℝ) < 0 := lt_of_le_of_ne (not_lt.mp hv) v.ne_zero
      have huv : 0 < (u : ℝ) * (v : ℝ) := mul_pos_of_neg_of_neg hu' hv'
      simp [hu, hv, huv]

private lemma ker_realUnitsSignHom :
    realUnitsSignHom.ker = (powMonoidHom (α := ℝˣ) (Fintype.card (Fin 2))).range := by
  ext u
  rw [MonoidHom.mem_ker, MonoidHom.mem_range]
  simp only [realUnitsSignHom, MonoidHom.coe_mk, OneHom.coe_mk, powMonoidHom_apply,
    Fintype.card_fin]
  constructor
  · intro h
    have hpos : 0 < (u : ℝ) := by
      by_contra hnp
      simp [hnp] at h
    let s : ℝˣ := Units.mk0 (Real.sqrt (u : ℝ)) (ne_of_gt (Real.sqrt_pos.mpr hpos))
    refine ⟨s, Units.ext ?_⟩
    simp [s, Real.sq_sqrt hpos.le]
  · rintro ⟨s, rfl⟩
    simp

private lemma surjective_realUnitsSignHom : Function.Surjective realUnitsSignHom := by
  intro ε
  rcases Int.units_eq_one_or ε with rfl | rfl
  · exact ⟨1, map_one _⟩
  · refine ⟨-1, ?_⟩
    simp [realUnitsSignHom]

/-- Isomorphism identifying `ℝˣ ⧸ (ℝˣ)²` with `{±1} = ℤˣ` via the sign of the determinant. -/
noncomputable def detClassRealEquivUnits :
    (ℝˣ ⧸ (powMonoidHom (α := ℝˣ) (Fintype.card (Fin 2))).range) ≃* ℤˣ :=
  (QuotientGroup.quotientMulEquivOfEq ker_realUnitsSignHom.symm).trans
    (QuotientGroup.quotientKerEquivOfSurjective realUnitsSignHom surjective_realUnitsSignHom)

/-- Projective determinant sign homomorphism `PGL(2, ℝ) →* ℤˣ` (`{±1}`). -/
noncomputable def realProjDetSign : PGL(2, ℝ) →* ℤˣ :=
  detClassRealEquivUnits.toMonoidHom.comp (Matrix.ProjGenLinGroup.detClass (n := Fin 2) (R := ℝ))

/-- Explicit definition of `ModularGroup.realProjDetSign`. -/
theorem realProjDetSign_def :
    realProjDetSign =
      detClassRealEquivUnits.toMonoidHom.comp
        (Matrix.ProjGenLinGroup.detClass (n := Fin 2) (R := ℝ)) := by rfl

private lemma realProjDetSign_specSReal {r : ℝ} (hr : r ≠ 0) (hr_neg : r < 0) :
    realProjDetSign (specSReal r hr) = -1 := by
  rw [specSReal_def, mkFinTwo_def, realProjDetSign_def, MonoidHom.comp_apply,
    Matrix.ProjGenLinGroup.detClass_mk]
  change realUnitsSignHom _ = -1
  have hdet : ((Matrix.GeneralLinearGroup.mkFinTwo (0 : ℝ) (-1) r 0
      (by simpa using hr.isUnit)).det : ℝ) = r := by
    simp [Matrix.GeneralLinearGroup.val_det_apply, Matrix.det_fin_two]
  have hnot : ¬ 0 < r := not_lt.mpr hr_neg.le
  simp [realUnitsSignHom, hdet, hnot]

/-- Kernel identification for the exact sequence: the kernel of `realProjDetSign` restricted to
`(mgoSpecPSLRepReal r hr).range` equals `dyerSubgroup.map (mgoSpecPSLRepReal r hr)`. -/
theorem ker_realProjDetSign_range_eq_map_dyerSubgroup {r : ℝ} (hr : r ≠ 0) (hr_neg : r < 0) :
    (realProjDetSign.domRestrict (mgoSpecPSLRepReal r hr).range).ker =
      (dyerSubgroup.map (mgoSpecPSLRepReal r hr)).subgroupOf (mgoSpecPSLRepReal r hr).range := by
  ext ⟨_, g, rfl⟩
  have hinj : Function.Injective detClassRealEquivUnits.toMonoidHom :=
    detClassRealEquivUnits.injective
  rw [MonoidHom.mem_ker, MonoidHom.domRestrict_apply, realProjDetSign_def, MonoidHom.comp_apply,
    map_eq_one_iff _ hinj, ← MonoidHom.mem_ker,
    mgoSpecPSLRepReal_mem_ker_detClass_iff hr hr_neg, Subgroup.mem_subgroupOf, Subgroup.mem_map]
  constructor
  · intro hg; exact ⟨g, hg, rfl⟩
  · rintro ⟨h, hh, heq⟩
    have h1 : mgoSpecPSLRepReal r hr (h⁻¹ * g) ∈
        (Matrix.ProjGenLinGroup.detClass (n := Fin 2) (R := ℝ)).ker := by
      rw [map_mul, map_inv, heq, inv_mul_cancel]
      exact Subgroup.one_mem _
    have h2 := (mgoSpecPSLRepReal_mem_ker_detClass_iff hr hr_neg (h⁻¹ * g)).mp h1
    simpa using mul_mem hh h2

/-- Exact sequence `1 → Ψ_r(Γ) → Ψ_r(PSL(2, ℤ)) → ℤˣ → 1` for `r < 0`: the quotient of
`(mgoSpecPSLRepReal r hr).range` by `ker(realProjDetSign|range)` is isomorphic to `ℤˣ = {±1}`. -/
noncomputable def quotientRangeMgoSpecPSLRepRealEquivUnits {r : ℝ} (hr : r ≠ 0) (hr_neg : r < 0) :
    (mgoSpecPSLRepReal r hr).range ⧸
      (realProjDetSign.domRestrict (mgoSpecPSLRepReal r hr).range).ker ≃*
      ℤˣ := by
  refine QuotientGroup.quotientKerEquivOfSurjective
    (realProjDetSign.domRestrict (mgoSpecPSLRepReal r hr).range) ?_
  intro ε
  rcases Int.units_eq_one_or ε with h1 | hm1
  · refine ⟨1, ?_⟩
    rw [map_one, h1]
  · refine ⟨⟨specSReal r hr, ⟨pslS, mgoSpecPSLRepReal_pslS hr⟩⟩, ?_⟩
    rw [MonoidHom.domRestrict_apply, realProjDetSign_specSReal hr hr_neg, hm1]

/-- The `SL(2, ℝ)` generator `[[1, -1], [1, 0]]` lifting `Ψ_r(L)`. -/
noncomputable def slLReal : SL(2, ℝ) :=
  ⟨Matrix.of ![![1, -1], ![1, 0]], by norm_num⟩

/-- Explicit definition of `ModularGroup.slLReal`. -/
theorem slLReal_def : slLReal = ⟨Matrix.of ![![1, -1], ![1, 0]], by norm_num⟩ := by rfl

/-- The `SL(2, ℝ)` generator `[[0, (φ²)⁻¹], [-φ², 1]]` lifting `Ψ_{-φ²}(S L S)`. -/
noncomputable def slGammaGenNegGoldenPhiSq : SL(2, ℝ) :=
  ⟨Matrix.of ![![0, (Real.goldenPhi ^ 2)⁻¹], ![-Real.goldenPhi ^ 2, 1]], by
    have hφ : Real.goldenPhi ^ 2 ≠ 0 := pow_ne_zero 2 Real.goldenPhi_ne_zero
    rw [Matrix.det_fin_two]
    simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    field_simp [hφ]
    norm_num⟩

/-- Explicit definition of `ModularGroup.slGammaGenNegGoldenPhiSq`. -/
theorem slGammaGenNegGoldenPhiSq_def :
    slGammaGenNegGoldenPhiSq =
      ⟨Matrix.of ![![0, (Real.goldenPhi ^ 2)⁻¹], ![-Real.goldenPhi ^ 2, 1]], by
        have hφ : Real.goldenPhi ^ 2 ≠ 0 := pow_ne_zero 2 Real.goldenPhi_ne_zero
        rw [Matrix.det_fin_two]
        simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val_fin_one]
        field_simp [hφ]
        norm_num⟩ := by rfl

/-- The `SL(2, ℝ)` generator `[[0, φ²], [-(φ²)⁻¹, 1]]` lifting `Ψ_{-φ̄²}(S L S)`. -/
noncomputable def slGammaGenNegGoldenPhiConjSq : SL(2, ℝ) :=
  ⟨Matrix.of ![![0, Real.goldenPhi ^ 2], ![-(Real.goldenPhi ^ 2)⁻¹, 1]], by
    have hφ : Real.goldenPhi ^ 2 ≠ 0 := pow_ne_zero 2 Real.goldenPhi_ne_zero
    rw [Matrix.det_fin_two]
    simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    field_simp [hφ]
    norm_num⟩

/-- Explicit definition of `ModularGroup.slGammaGenNegGoldenPhiConjSq`. -/
theorem slGammaGenNegGoldenPhiConjSq_def :
    slGammaGenNegGoldenPhiConjSq =
      ⟨Matrix.of ![![0, Real.goldenPhi ^ 2], ![-(Real.goldenPhi ^ 2)⁻¹, 1]], by
        have hφ : Real.goldenPhi ^ 2 ≠ 0 := pow_ne_zero 2 Real.goldenPhi_ne_zero
        rw [Matrix.det_fin_two]
        simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val_fin_one]
        field_simp [hφ]
        norm_num⟩ := by rfl

/-- `mgoSpecPSLRepReal r hr pslL` equals `toPGL (slLReal : PSL(2, ℝ))`. -/
theorem mgoSpecPSLRepReal_pslL_eq_toPGL {r : ℝ} (hr : r ≠ 0) :
    mgoSpecPSLRepReal r hr pslL = toPGL (slLReal : PSL(2, ℝ)) := by
  rw [mgoSpecPSLRepReal_pslL, specLReal_def, toPGL_mk,
    Matrix.ProjGenLinGroup.mk_eq_mkFinTwo (Matrix.SpecialLinearGroup.toGL slLReal),
    Matrix.ProjGenLinGroup.mkFinTwo_eq_mkFinTwo_iff]
  refine ⟨1, ?_, ?_, ?_, ?_⟩ <;>
    simp only [Units.val_one, mul_one, slLReal_def] <;> rfl

private lemma mgoSpecPSLRepReal_conj_pslS_pslL {r : ℝ} (hr : r ≠ 0) :
    mgoSpecPSLRepReal r hr (pslS * pslL * pslS) =
      mkFinTwo 0 (-r⁻¹) r 1 (by
        have hd : (0 : ℝ) * 1 - (-r⁻¹) * r = 1 := by field_simp [hr]; ring
        rw [hd]; exact isUnit_one) := by
  simp only [map_mul, mgoSpecPSLRepReal_pslS, mgoSpecPSLRepReal_pslL, specSReal_def, specLReal_def,
    mkFinTwo_mul]
  refine mkFinTwo_eq_of_scale _ _ (inv_ne_zero (neg_ne_zero.mpr hr)) ?_ ?_ ?_ ?_
  · ring
  · field_simp [hr]; ring
  · field_simp [hr]; ring
  · field_simp [hr]; ring

/-- At `r = -φ²`, `mgoSpecPSLRepReal r hr (pslS * pslL * pslS)` equals
`toPGL (slGammaGenNegGoldenPhiSq : PSL(2, ℝ))`. -/
theorem mgoSpecPSLRepReal_neg_goldenPhi_sq_conj_pslS_pslL :
    mgoSpecPSLRepReal (-Real.goldenPhi ^ 2)
        (neg_ne_zero.mpr (pow_ne_zero 2 Real.goldenPhi_ne_zero)) (pslS * pslL * pslS) =
      toPGL (slGammaGenNegGoldenPhiSq : PSL(2, ℝ)) := by
  rw [mgoSpecPSLRepReal_conj_pslS_pslL, toPGL_mk,
    Matrix.ProjGenLinGroup.mk_eq_mkFinTwo
      (Matrix.SpecialLinearGroup.toGL slGammaGenNegGoldenPhiSq),
    Matrix.ProjGenLinGroup.mkFinTwo_eq_mkFinTwo_iff]
  refine ⟨1, ?_, ?_, ?_, ?_⟩ <;>
    simp only [Units.val_one, mul_one, neg_inv, neg_neg, slGammaGenNegGoldenPhiSq_def] <;> rfl

/-- At `r = -φ̄²`, `mgoSpecPSLRepReal r hr (pslS * pslL * pslS)` equals
`toPGL (slGammaGenNegGoldenPhiConjSq : PSL(2, ℝ))`. -/
theorem mgoSpecPSLRepReal_neg_goldenPhiConj_sq_conj_pslS_pslL :
    mgoSpecPSLRepReal (-Real.goldenPhiConj ^ 2)
        (neg_ne_zero.mpr (pow_ne_zero 2 Real.goldenPhiConj_ne_zero)) (pslS * pslL * pslS) =
      toPGL (slGammaGenNegGoldenPhiConjSq : PSL(2, ℝ)) := by
  have hinv : Real.goldenPhiConj ^ 2 = (Real.goldenPhi ^ 2)⁻¹ := by
    rw [inv_eq_of_mul_eq_one_right Real.goldenPhi_sq_mul_conj_sq]
  rw [mgoSpecPSLRepReal_conj_pslS_pslL, toPGL_mk,
    Matrix.ProjGenLinGroup.mk_eq_mkFinTwo
      (Matrix.SpecialLinearGroup.toGL slGammaGenNegGoldenPhiConjSq),
    Matrix.ProjGenLinGroup.mkFinTwo_eq_mkFinTwo_iff]
  refine ⟨1, ?_, ?_, ?_, ?_⟩ <;>
    simp only [Units.val_one, mul_one, neg_inv, neg_neg, inv_inv, hinv,
      slGammaGenNegGoldenPhiConjSq_def] <;> rfl

/-- Explicit `SL(2, ℝ)` generators of `Ψ_{-φ²}(Γ)`. -/
theorem map_dyerSubgroup_mgoSpecPSLRepReal_neg_goldenPhi_sq :
    dyerSubgroup.map
        (mgoSpecPSLRepReal (-Real.goldenPhi ^ 2)
          (neg_ne_zero.mpr (pow_ne_zero 2 Real.goldenPhi_ne_zero))) =
      Subgroup.closure
        {toPGL (slLReal : PSL(2, ℝ)), toPGL (slGammaGenNegGoldenPhiSq : PSL(2, ℝ))} := by
  rw [dyerSubgroup_def, MonoidHom.map_closure, Set.image_pair,
    mgoSpecPSLRepReal_pslL_eq_toPGL, mgoSpecPSLRepReal_neg_goldenPhi_sq_conj_pslS_pslL]

/-- Explicit `SL(2, ℝ)` generators of `Ψ_{-φ̄²}(Γ)`. -/
theorem map_dyerSubgroup_mgoSpecPSLRepReal_neg_goldenPhiConj_sq :
    dyerSubgroup.map
        (mgoSpecPSLRepReal (-Real.goldenPhiConj ^ 2)
          (neg_ne_zero.mpr (pow_ne_zero 2 Real.goldenPhiConj_ne_zero))) =
      Subgroup.closure
        {toPGL (slLReal : PSL(2, ℝ)), toPGL (slGammaGenNegGoldenPhiConjSq : PSL(2, ℝ))} := by
  rw [dyerSubgroup_def, MonoidHom.map_closure, Set.image_pair,
    mgoSpecPSLRepReal_pslL_eq_toPGL, mgoSpecPSLRepReal_neg_goldenPhiConj_sq_conj_pslS_pslL]

/-- Source erratum disproof (`arXiv:2509.06036v1`, line 1603): the unipotent projective matrix
`[[1, -1], [0, 1]]` does not belong to `(mgoSpecPSLRepReal (-φ²) _).range`. -/
theorem mkFinTwo_one_neg_one_zero_one_notMem_range_mgoSpecPSLRepReal :
    mkFinTwo (1 : ℝ) (-1) 0 1 (by norm_num) ∉
      (mgoSpecPSLRepReal (-Real.goldenPhi ^ 2)
        (neg_ne_zero.mpr (pow_ne_zero 2 Real.goldenPhi_ne_zero))).range := by
  rintro ⟨g, hg⟩
  have hC : mkFinTwo (1 : ℂ) (-1) 0 1 (by norm_num) =
      mgoSpecPSLRep (-((Real.goldenPhi : ℂ) ^ 2)) Complex.neg_goldenPhi_sq_ne_zero g := by
    have hmap := congrArg (Matrix.ProjGenLinGroup.map (n := Fin 2) Complex.ofRealHom) hg
    rw [Matrix.ProjGenLinGroup.map_mkFinTwo, map_mgoSpecPSLRepReal] at hmap
    simpa [Complex.ofRealHom_eq_coe] using hmap.symm
  have hconj := congrArg (MulAut.conj goldenConjFlat) hC
  have hrhs : MulAut.conj goldenConjFlat
      (mgoSpecPSLRep (-((Real.goldenPhi : ℂ) ^ 2)) Complex.neg_goldenPhi_sq_ne_zero g) =
      pgl2zToPGL2 ℂ (dyerAut (toPGL g)) := by
    have h := conj_goldenConjFlat_mgoSpecPGLRep (toPGL g)
    rw [mgoSpecPGLRep_toPGL, dyerPGLRep_apply] at h
    exact h
  rw [hrhs] at hconj
  have hdet : IsUnit ((2 + (Real.goldenPhi : ℂ)) * (2 - (Real.goldenPhi : ℂ)) -
      (-((Real.goldenPhi : ℂ) ^ 2)) * 1) := by
    have hd : (2 + (Real.goldenPhi : ℂ)) * (2 - (Real.goldenPhi : ℂ)) -
        (-((Real.goldenPhi : ℂ) ^ 2)) * 1 = 4 := by ring
    rw [hd]; norm_num
  have hlhs : MulAut.conj goldenConjFlat (mkFinTwo (1 : ℂ) (-1) 0 1 (by norm_num)) =
      mkFinTwo (2 + (Real.goldenPhi : ℂ)) (-((Real.goldenPhi : ℂ) ^ 2)) 1
        (2 - (Real.goldenPhi : ℂ)) hdet := by
    have hφ_sub : (Real.goldenPhi : ℂ) = 1 - (Real.goldenPhiConj : ℂ) := by
      linear_combination goldenPhi_complex_add_conj
    have hφb_sq : (Real.goldenPhiConj : ℂ) ^ 2 = (Real.goldenPhiConj : ℂ) + 1 :=
      goldenPhiConj_complex_sq
    have hφb_cube : (Real.goldenPhiConj : ℂ) ^ 3 = 2 * (Real.goldenPhiConj : ℂ) + 1 := by
      linear_combination ((Real.goldenPhiConj : ℂ) + 1) * hφb_sq
    have hφb_4 : (Real.goldenPhiConj : ℂ) ^ 4 = 3 * (Real.goldenPhiConj : ℂ) + 2 := by
      linear_combination ((Real.goldenPhiConj : ℂ) ^ 2 + (Real.goldenPhiConj : ℂ) + 2) * hφb_sq
    rw [MulAut.conj_apply, mul_inv_eq_iff_eq_mul, goldenConjFlat_def, mkFinTwo_mul, mkFinTwo_mul]
    refine mkFinTwo_eq_of_scale _ _ (two_ne_zero (α := ℂ)) ?_ ?_ ?_ ?_
    · simp only [hφ_sub]; ring_nf; simp only [hφb_cube, hφb_sq]; ring
    · simp only [hφ_sub]; ring_nf; simp only [hφb_4, hφb_cube, hφb_sq]; ring
    · simp only [hφ_sub]; ring_nf; simp only [hφb_sq]; ring
    · simp only [hφ_sub]; ring_nf; simp only [hφb_cube, hφb_sq]; ring
  rw [hlhs] at hconj
  generalize hdyer : dyerAut (toPGL g) = M at hconj
  induction M using Matrix.ProjGenLinGroup.induction_on with | mk H =>
  rw [pgl2zToPGL2_mk, Matrix.ProjGenLinGroup.mk_eq_mkFinTwo, mkFinTwo_eq_mkFinTwo_iff] at hconj
  obtain ⟨u, hu00, _, hu10, _⟩ := hconj
  simp only [Matrix.GeneralLinearGroup.map_apply, Int.coe_castRingHom] at hu00 hu10
  have hu_eq : (u : ℂ) = ((H : Matrix (Fin 2) (Fin 2) ℤ) 1 0 : ℂ) := by
    simpa using hu10
  rw [hu_eq] at hu00
  have hrat_eq : (2 + Real.goldenPhi) * ((H : Matrix (Fin 2) (Fin 2) ℤ) 1 0 : ℝ) =
      ((H : Matrix (Fin 2) (Fin 2) ℤ) 0 0 : ℝ) := by
    exact_mod_cast hu00
  have hc0 : ((H : Matrix (Fin 2) (Fin 2) ℤ) 1 0 : ℝ) ≠ 0 := by
    intro hc0
    have hc0C : ((H : Matrix (Fin 2) (Fin 2) ℤ) 1 0 : ℂ) = 0 := by exact_mod_cast hc0
    exact u.ne_zero (hu_eq.trans hc0C)
  refine Real.goldenRatio_irrational ⟨((H : Matrix (Fin 2) (Fin 2) ℤ) 0 0 : ℚ) /
    ((H : Matrix (Fin 2) (Fin 2) ℤ) 1 0 : ℚ) - 2, ?_⟩
  rw [← Real.goldenPhi_eq_goldenRatio]
  push_cast
  have hc0Q : ((H : Matrix (Fin 2) (Fin 2) ℤ) 1 0 : ℝ) ≠ 0 := hc0
  rw [sub_eq_iff_eq_add, div_eq_iff hc0Q]
  linarith [hrat_eq]

end ModularGroup

end Papers.arxiv_2509_06036
