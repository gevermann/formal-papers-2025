module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anton A. Gerasimov, Dmitry R. Lebedev,
   and Sergey V. Oblezin, "Global $GL_2$ Hecke-Baxter operator", arXiv:2507.09979 (v2),
   https://arxiv.org/abs/2507.09979. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (Section 5; see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Measure.Haar.Unique
public import Mathlib.Topology.Algebra.Group.Matrix
public import TauCeti.MeasureTheory.Measure.Lebesgue.Matrix

import Mathlib.Analysis.SpecialFunctions.PolarCoord
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Topology.Algebra.IsOpenUnits
import TauCeti.MeasureTheory.Constructions.Pi
import TauCeti.Topology.Instances.Matrix

/-!
# Haar Measure and Iwasawa Integration on $\mathrm{GL}_2(\mathbb{R})$

This module constructs the canonical bi-invariant Haar measure `HeckeBaxter.gl2Haar` on
$\mathrm{GL}_2(\mathbb{R})$ (`GL (Fin 2) ℝ`) as the pullback of
$\pi^{-1} |\det A|^{-2} \, \mathrm{d}A$ along `Units.val`, proves its left, right,
inversion, transpose, and Gram-involution invariances, and establishes the upper and lower Iwasawa
$K A N_+$ and $K A N_-$ integration formulas.

## Main declarations

- **Bi-invariant Haar measure on $\mathrm{GL}_2(\mathbb{R})$**:
  `HeckeBaxter.instLocallyCompactSpaceGL2R`, `HeckeBaxter.instSecondCountableTopologyGL2R`,
  `HeckeBaxter.instBorelSpaceGL2R`, `HeckeBaxter.instPolishSpaceGL2R`,
  `HeckeBaxter.gl2MatrixDensity`, `HeckeBaxter.gl2MatrixHaar`, `HeckeBaxter.gl2Haar`,
  `HeckeBaxter.gl2Haar_isMulLeftInvariant`, `HeckeBaxter.gl2Haar_isMulRightInvariant`,
  `HeckeBaxter.gl2Haar_isHaarMeasure`, `HeckeBaxter.gl2Haar_isInvInvariant`,
  `HeckeBaxter.transposeGL`, `HeckeBaxter.measurePreserving_transposeGL_gl2Haar`,
  `HeckeBaxter.gramInvGL`, `HeckeBaxter.measurePreserving_gramInvGL_gl2Haar`.
- **Iwasawa decompositions and integration formulas**:
  `HeckeBaxter.rotO2`, `HeckeBaxter.upperBorelGL`, `HeckeBaxter.lowerBorelGL`,
  `HeckeBaxter.lintegral_gl2Haar_eq_iwasawa_upper`,
  `HeckeBaxter.lintegral_gl2Haar_eq_iwasawa_lower`,
  `HeckeBaxter.lintegral_gl2Haar_of_left_orthogonal_upper`,
  `HeckeBaxter.lintegral_gl2Haar_of_left_orthogonal_lower`,
  `HeckeBaxter.integral_gl2Haar_of_left_orthogonal_upper`,
  `HeckeBaxter.integral_gl2Haar_of_left_orthogonal_lower`.

## Source correspondence

- `HBGL2Qv2.tex` (`arXiv:2507.09979v2`):
  - Section 5, eqs. (5.8) and (5.24)–(5.30):
    `HeckeBaxter.gramInvGL`, `HeckeBaxter.measurePreserving_gramInvGL_gl2Haar`,
    `HeckeBaxter.upperBorelGL`, `HeckeBaxter.lowerBorelGL`,
    `HeckeBaxter.lintegral_gl2Haar_eq_iwasawa_upper`,
    `HeckeBaxter.lintegral_gl2Haar_eq_iwasawa_lower`.
-/

public section

noncomputable section

namespace Papers.arxiv_2507_09979
namespace HeckeBaxter

open MeasureTheory Measure Set Filter Real TopologicalSpace
open scoped ENNReal NNReal Matrix Topology

/-! ### 1. Topological, Borel, Polish, and Haar-measure infrastructure on `GL (Fin 2) ℝ` -/

private lemma isOpenEmbedding_unitsVal_gl2R :
    Topology.IsOpenEmbedding (Units.val : GL (Fin 2) ℝ → Matrix (Fin 2) (Fin 2) ℝ) :=
  IsOpenUnits.isOpenEmbedding_unitsVal

/-- `GL (Fin 2) ℝ` is locally compact as an open subspace of `Matrix (Fin 2) (Fin 2) ℝ`. -/
scoped instance instLocallyCompactSpaceGL2R : LocallyCompactSpace (GL (Fin 2) ℝ) := by
  have : LocallyCompactSpace (Matrix (Fin 2) (Fin 2) ℝ) :=
    inferInstanceAs (LocallyCompactSpace (Fin 2 → Fin 2 → ℝ))
  exact isOpenEmbedding_unitsVal_gl2R.locallyCompactSpace

/-- `GL (Fin 2) ℝ` has a second-countable topology induced from `Matrix (Fin 2) (Fin 2) ℝ`. -/
scoped instance instSecondCountableTopologyGL2R : SecondCountableTopology (GL (Fin 2) ℝ) :=
  isOpenEmbedding_unitsVal_gl2R.isEmbedding.secondCountableTopology

/-- Borel measurable space instance on `GL (Fin 2) ℝ` compatible with its topology. -/
scoped instance instBorelSpaceGL2R : BorelSpace (GL (Fin 2) ℝ) where
  measurable_eq := by
    change MeasurableSpace.comap (Units.val : GL (Fin 2) ℝ → Matrix (Fin 2) (Fin 2) ℝ) _ = _
    rw [BorelSpace.measurable_eq (α := Matrix (Fin 2) (Fin 2) ℝ), ← borel_comap,
      isOpenEmbedding_unitsVal_gl2R.isInducing.eq_induced]

/-- `GL (Fin 2) ℝ` is a Polish space as an open subset of `Matrix (Fin 2) (Fin 2) ℝ`. -/
scoped instance instPolishSpaceGL2R : PolishSpace (GL (Fin 2) ℝ) := by
  have : PolishSpace (Matrix (Fin 2) (Fin 2) ℝ) :=
    inferInstanceAs (PolishSpace (Fin 2 → Fin 2 → ℝ))
  have : PolishSpace (Set.range (Units.val : GL (Fin 2) ℝ → Matrix (Fin 2) (Fin 2) ℝ)) :=
    isOpenEmbedding_unitsVal_gl2R.isOpen_range.polishSpace
  exact isOpenEmbedding_unitsVal_gl2R.isEmbedding.toHomeomorph.isClosedEmbedding.polishSpace

private lemma measurableEmbedding_unitsVal_gl2R :
    MeasurableEmbedding (Units.val : GL (Fin 2) ℝ → Matrix (Fin 2) (Fin 2) ℝ) :=
  isOpenEmbedding_unitsVal_gl2R.measurableEmbedding

/-- The Haar density $\pi^{-1} |\det A|^{-2}$ on `Matrix (Fin 2) (Fin 2) ℝ` (zero at singular
matrices). -/
@[expose] def gl2MatrixDensity (A : Matrix (Fin 2) (Fin 2) ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal (Real.pi⁻¹ * |A.det| ^ (-2 : ℝ))

/-- Definitional equation for `gl2MatrixDensity`. -/
theorem gl2MatrixDensity_def (A : Matrix (Fin 2) (Fin 2) ℝ) :
    gl2MatrixDensity A = ENNReal.ofReal (Real.pi⁻¹ * |A.det| ^ (-2 : ℝ)) := rfl

@[fun_prop]
private lemma measurable_gl2MatrixDensity : Measurable gl2MatrixDensity := by
  unfold gl2MatrixDensity
  refine ENNReal.measurable_ofReal.comp (measurable_const.mul ?_)
  exact (continuous_abs.measurable.comp (Continuous.matrix_det continuous_id).measurable).pow_const
    (-2 : ℝ)

private lemma gl2MatrixDensity_pos {A : Matrix (Fin 2) (Fin 2) ℝ} (hA : A.det ≠ 0) :
    0 < gl2MatrixDensity A := by
  rw [gl2MatrixDensity_def, ENNReal.ofReal_pos]
  exact mul_pos (inv_pos.mpr Real.pi_pos) (rpow_pos_of_pos (abs_pos.mpr hA) _)

private lemma gl2MatrixDensity_of_det_eq_zero {A : Matrix (Fin 2) (Fin 2) ℝ} (hA : A.det = 0) :
    gl2MatrixDensity A = 0 := by
  rw [gl2MatrixDensity_def, hA, abs_zero, Real.zero_rpow (by norm_num), mul_zero,
    ENNReal.ofReal_zero]

private lemma gl2MatrixDensity_lt_top (A : Matrix (Fin 2) (Fin 2) ℝ) :
    gl2MatrixDensity A < ⊤ :=
  ENNReal.ofReal_lt_top

private lemma gl2MatrixDensity_mul_left (C A : Matrix (Fin 2) (Fin 2) ℝ) :
    gl2MatrixDensity (C * A) = ENNReal.ofReal (|C.det| ^ (-2 : ℝ)) * gl2MatrixDensity A := by
  rw [gl2MatrixDensity_def, gl2MatrixDensity_def, Matrix.det_mul, abs_mul,
    mul_rpow (abs_nonneg _) (abs_nonneg _),
    ← ENNReal.ofReal_mul (rpow_nonneg (abs_nonneg _) _)]
  congr 1; ring

private lemma gl2MatrixDensity_mul_right (A C : Matrix (Fin 2) (Fin 2) ℝ) :
    gl2MatrixDensity (A * C) = ENNReal.ofReal (|C.det| ^ (-2 : ℝ)) * gl2MatrixDensity A := by
  rw [gl2MatrixDensity_def, gl2MatrixDensity_def, Matrix.det_mul, abs_mul,
    mul_rpow (abs_nonneg _) (abs_nonneg _),
    ← ENNReal.ofReal_mul (rpow_nonneg (abs_nonneg _) _)]
  congr 1; ring

private lemma gl2MatrixDensity_transpose (A : Matrix (Fin 2) (Fin 2) ℝ) :
    gl2MatrixDensity Aᵀ = gl2MatrixDensity A := by
  simp only [gl2MatrixDensity_def, Matrix.det_transpose]

/-- The Haar-weighted Lebesgue measure on `Matrix (Fin 2) (Fin 2) ℝ`. -/
@[expose] def gl2MatrixHaar : Measure (Matrix (Fin 2) (Fin 2) ℝ) :=
  (volume : Measure (Matrix (Fin 2) (Fin 2) ℝ)).withDensity gl2MatrixDensity

/-- The canonical bi-invariant Haar measure on `GL (Fin 2) ℝ`, normalized as
$\pi^{-1} |\det g|^{-2} \, \mathrm{d}g$. -/
@[expose] def gl2Haar : Measure (GL (Fin 2) ℝ) :=
  Measure.comap Units.val gl2MatrixHaar

/-- Definitional equation for `gl2Haar`. -/
theorem gl2Haar_def : gl2Haar = Measure.comap Units.val gl2MatrixHaar := rfl

private lemma gl2MatrixHaar_compl_range_unitsVal :
    gl2MatrixHaar (Set.range (Units.val : GL (Fin 2) ℝ → Matrix (Fin 2) (Fin 2) ℝ))ᶜ = 0 := by
  rw [gl2MatrixHaar, withDensity_apply _
    measurableEmbedding_unitsVal_gl2R.measurableSet_range.compl,
    lintegral_eq_zero_iff measurable_gl2MatrixDensity]
  refine ae_restrict_of_forall_mem measurableEmbedding_unitsVal_gl2R.measurableSet_range.compl
    fun A hA ↦ gl2MatrixDensity_of_det_eq_zero ?_
  by_contra hdet
  exact hA ⟨(Matrix.isUnit_iff_isUnit_det A |>.mpr (isUnit_iff_ne_zero.mpr hdet)).unit, rfl⟩

private lemma map_unitsVal_gl2Haar :
    Measure.map (Units.val : GL (Fin 2) ℝ → Matrix (Fin 2) (Fin 2) ℝ) gl2Haar = gl2MatrixHaar := by
  rw [gl2Haar_def, measurableEmbedding_unitsVal_gl2R.map_comap]
  exact Measure.restrict_eq_self_of_ae_mem (mem_ae_iff.mpr gl2MatrixHaar_compl_range_unitsVal)

private lemma lintegral_gl2Haar_comp_val (F : Matrix (Fin 2) (Fin 2) ℝ → ℝ≥0∞) :
    ∫⁻ g : GL (Fin 2) ℝ, F g.val ∂gl2Haar =
      ∫⁻ A : Matrix (Fin 2) (Fin 2) ℝ, gl2MatrixDensity A * F A := by
  rw [← measurableEmbedding_unitsVal_gl2R.lintegral_map, map_unitsVal_gl2Haar, gl2MatrixHaar,
    lintegral_withDensity_eq_lintegral_mul_non_measurable _ measurable_gl2MatrixDensity
      (ae_of_all _ gl2MatrixDensity_lt_top)]
  rfl

/-- Lower Lebesgue integral with respect to `gl2Haar` expressed as a set integral over
`Set.range Units.val` in `Matrix (Fin 2) (Fin 2) ℝ`. -/
theorem lintegral_gl2Haar (f : GL (Fin 2) ℝ → ℝ≥0∞) :
    ∫⁻ g : GL (Fin 2) ℝ, f g ∂gl2Haar =
      ∫⁻ A in Set.range (Units.val : GL (Fin 2) ℝ → Matrix (Fin 2) (Fin 2) ℝ),
        gl2MatrixDensity A *
          Function.extend (Units.val : GL (Fin 2) ℝ → Matrix (Fin 2) (Fin 2) ℝ) f 0 A := by
  calc
    ∫⁻ g : GL (Fin 2) ℝ, f g ∂gl2Haar
      = ∫⁻ g : GL (Fin 2) ℝ,
          Function.extend (Units.val : GL (Fin 2) ℝ → Matrix (Fin 2) (Fin 2) ℝ) f 0 g.val
          ∂gl2Haar := lintegral_congr fun g ↦ (Units.val_injective.extend_apply f 0 g).symm
    _ = ∫⁻ A : Matrix (Fin 2) (Fin 2) ℝ,
          Function.extend (Units.val : GL (Fin 2) ℝ → Matrix (Fin 2) (Fin 2) ℝ) f 0 A
          ∂Measure.map (Units.val : GL (Fin 2) ℝ → Matrix (Fin 2) (Fin 2) ℝ) gl2Haar :=
        (measurableEmbedding_unitsVal_gl2R.lintegral_map _).symm
    _ = ∫⁻ A in Set.range (Units.val : GL (Fin 2) ℝ → Matrix (Fin 2) (Fin 2) ℝ),
          gl2MatrixDensity A *
            Function.extend (Units.val : GL (Fin 2) ℝ → Matrix (Fin 2) (Fin 2) ℝ) f 0 A := by
        rw [gl2Haar_def, measurableEmbedding_unitsVal_gl2R.map_comap, gl2MatrixHaar,
          setLIntegral_withDensity_eq_setLIntegral_mul_non_measurable _ measurable_gl2MatrixDensity
            _ measurableEmbedding_unitsVal_gl2R.measurableSet_range
            (ae_of_all _ gl2MatrixDensity_lt_top)]
        rfl

/-- Lower Lebesgue integral over `gl2Haar` pulled back to all of `Matrix (Fin 2) (Fin 2) ℝ`. -/
theorem lintegral_gl2Haar_eq_lintegral_matrix (f : GL (Fin 2) ℝ → ℝ≥0∞) :
    ∫⁻ g : GL (Fin 2) ℝ, f g ∂gl2Haar =
      ∫⁻ A : Matrix (Fin 2) (Fin 2) ℝ,
        gl2MatrixDensity A *
          Function.extend (Units.val : GL (Fin 2) ℝ → Matrix (Fin 2) (Fin 2) ℝ) f 0 A := by
  calc
    ∫⁻ g : GL (Fin 2) ℝ, f g ∂gl2Haar
      = ∫⁻ g : GL (Fin 2) ℝ,
          Function.extend (Units.val : GL (Fin 2) ℝ → Matrix (Fin 2) (Fin 2) ℝ) f 0 g.val
          ∂gl2Haar := lintegral_congr fun g ↦ (Units.val_injective.extend_apply f 0 g).symm
    _ = ∫⁻ A : Matrix (Fin 2) (Fin 2) ℝ,
          gl2MatrixDensity A *
            Function.extend (Units.val : GL (Fin 2) ℝ → Matrix (Fin 2) (Fin 2) ℝ) f 0 A :=
        lintegral_gl2Haar_comp_val _

private def matFinFourEquiv : (Fin 4 → ℝ) ≃ᵐ Matrix (Fin 2) (Fin 2) ℝ where
  toFun v := Matrix.of ![![v 0, v 1], ![v 2, v 3]]
  invFun M := ![M 0 0, M 0 1, M 1 0, M 1 1]
  left_inv v := by ext i; fin_cases i <;> rfl
  right_inv M := by ext i j; fin_cases i <;> fin_cases j <;> rfl
  measurable_toFun := by
    rw [Matrix.measurable_iff]
    intro i j; fin_cases i <;> fin_cases j <;> simp [measurable_pi_apply]
  measurable_invFun := by
    refine measurable_pi_iff.mpr fun i ↦ ?_
    fin_cases i <;> exact Matrix.measurable_apply

private lemma measurePreserving_matFinFourEquiv :
    MeasurePreserving matFinFourEquiv volume volume := by
  let idxEquiv : Fin 4 ≃ (Σ _ : Fin 2, Fin 2) :=
    { toFun := fun ⟨k, hk⟩ ↦
        match k, hk with | 0, _ => ⟨0, 0⟩ | 1, _ => ⟨0, 1⟩ | 2, _ => ⟨1, 0⟩ | 3, _ => ⟨1, 1⟩
      invFun := fun p ↦ if p.1 = 0 then (if p.2 = 0 then 0 else 1) else (if p.2 = 0 then 2 else 3)
      left_inv := fun k ↦ by fin_cases k <;> rfl
      right_inv := fun ⟨i, j⟩ ↦ by fin_cases i <;> fin_cases j <;> rfl }
  have hm0 := volume_measurePreserving_piCongrLeft (fun _ : Σ _ : Fin 2, Fin 2 ↦ ℝ) idxEquiv
  have hm1 := TauCeti.measurePreserving_piCurry (fun _ _ : Fin 2 ↦ (volume : Measure ℝ))
  have hm2 := Matrix.volume_preserving_ofMeasurableEquiv (Fin 2) (Fin 2) ℝ
  refine ((hm2.comp hm1).comp hm0).congr matFinFourEquiv.measurable (ae_of_all _ fun v ↦ ?_)
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [idxEquiv, matFinFourEquiv, MeasurableEquiv.coe_piCongrLeft, Sigma.curry,
      Equiv.piCongrLeft_apply_eq_cast]

private lemma lintegral_matrix_eq_pi4 (f : Matrix (Fin 2) (Fin 2) ℝ → ℝ≥0∞) :
    ∫⁻ A : Matrix (Fin 2) (Fin 2) ℝ, f A = ∫⁻ v : Fin 4 → ℝ, f (matFinFourEquiv v) :=
  (measurePreserving_matFinFourEquiv.lintegral_comp_emb matFinFourEquiv.measurableEmbedding f).symm

private def mulLeftLinearMap (C : Matrix (Fin 2) (Fin 2) ℝ) : (Fin 4 → ℝ) →ₗ[ℝ] (Fin 4 → ℝ) where
  toFun v := matFinFourEquiv.symm (C * matFinFourEquiv v)
  map_add' x y := by
    ext i; fin_cases i <;> simp [matFinFourEquiv, Matrix.mul_apply, Fin.sum_univ_two] <;> ring
  map_smul' r x := by
    ext i; fin_cases i <;> simp [matFinFourEquiv, Matrix.mul_apply, Fin.sum_univ_two] <;> ring

private lemma linearMap_det_mulLeft (C : Matrix (Fin 2) (Fin 2) ℝ) :
    LinearMap.det (mulLeftLinearMap C) = C.det ^ 2 := by
  rw [← LinearMap.det_toMatrix (Pi.basisFun ℝ (Fin 4)) (mulLeftLinearMap C)]
  have hM : LinearMap.toMatrix (Pi.basisFun ℝ (Fin 4)) (Pi.basisFun ℝ (Fin 4))
      (mulLeftLinearMap C) =
      Matrix.of ![![C 0 0, 0, C 0 1, 0], ![0, C 0 0, 0, C 0 1],
        ![C 1 0, 0, C 1 1, 0], ![0, C 1 0, 0, C 1 1]] := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [mulLeftLinearMap, matFinFourEquiv, Matrix.mul_apply, Fin.sum_univ_two]
  rw [hM, Matrix.det_succ_row_zero]
  simp [Fin.sum_univ_four, Matrix.submatrix, Fin.succAbove, Matrix.det_fin_three,
    Matrix.det_fin_two]; ring

private def transposeLinearEquiv : (Fin 4 → ℝ) ≃ₗ[ℝ] (Fin 4 → ℝ) where
  toFun v := matFinFourEquiv.symm (matFinFourEquiv v)ᵀ
  map_add' x y := by ext i; fin_cases i <;> rfl
  map_smul' r x := by ext i; fin_cases i <;> rfl
  invFun v := matFinFourEquiv.symm (matFinFourEquiv v)ᵀ
  left_inv v := by ext i; fin_cases i <;> rfl
  right_inv v := by ext i; fin_cases i <;> rfl

private lemma linearMap_det_transpose :
    LinearMap.det transposeLinearEquiv.toLinearMap = -1 := by
  rw [← LinearMap.det_toMatrix (Pi.basisFun ℝ (Fin 4)) transposeLinearEquiv.toLinearMap]
  have hM : LinearMap.toMatrix (Pi.basisFun ℝ (Fin 4)) (Pi.basisFun ℝ (Fin 4))
      transposeLinearEquiv.toLinearMap =
      Matrix.of ![![1, 0, 0, 0], ![0, 0, 1, 0], ![0, 1, 0, 0], ![0, 0, 0, 1]] := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [transposeLinearEquiv, matFinFourEquiv]
  rw [hM, Matrix.det_succ_row_zero]
  simp [Fin.sum_univ_four, Matrix.submatrix, Fin.succAbove, Matrix.det_fin_three]

private lemma lintegral_pi4_comp_linearEquiv (e : (Fin 4 → ℝ) ≃ₗ[ℝ] (Fin 4 → ℝ))
    (G : (Fin 4 → ℝ) → ℝ≥0∞) :
    ∫⁻ v : Fin 4 → ℝ, G (e v) =
      ENNReal.ofReal (|LinearMap.det e.toLinearMap|⁻¹) * ∫⁻ v : Fin 4 → ℝ, G v := by
  let cle : (Fin 4 → ℝ) ≃L[ℝ] (Fin 4 → ℝ) := e.toContinuousLinearEquiv
  have hdet_pos : 0 < |LinearMap.det e.toLinearMap| := abs_pos.mpr e.isUnit_det'.ne_zero
  have hjac := lintegral_image_eq_lintegral_abs_det_fderiv_mul
    (volume : Measure (Fin 4 → ℝ)) MeasurableSet.univ
    (fun x _ ↦ cle.toContinuousLinearMap.hasFDerivAt.hasFDerivWithinAt) cle.injective.injOn G
  have himg : ((cle.toContinuousLinearMap : (Fin 4 → ℝ) → (Fin 4 → ℝ)) '' Set.univ) = Set.univ := by
    rw [Set.image_univ]; exact cle.surjective.range_eq
  rw [himg, setLIntegral_univ, setLIntegral_univ] at hjac
  have hdet_cle : ContinuousLinearMap.det cle.toContinuousLinearMap =
      LinearMap.det e.toLinearMap := rfl
  simp_rw [hdet_cle] at hjac
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top] at hjac
  have hcoe : ∀ v, cle.toContinuousLinearMap v = e v := fun _ ↦ rfl
  simp_rw [hcoe] at hjac
  rw [hjac, ← mul_assoc, ← ENNReal.ofReal_mul (inv_nonneg.mpr hdet_pos.le),
    inv_mul_cancel₀ hdet_pos.ne', ENNReal.ofReal_one, one_mul]

private lemma lintegral_matrix_comp_mulLeft (C : GL (Fin 2) ℝ)
    (F : Matrix (Fin 2) (Fin 2) ℝ → ℝ≥0∞) :
    ∫⁻ A : Matrix (Fin 2) (Fin 2) ℝ, F ((C : Matrix (Fin 2) (Fin 2) ℝ) * A) =
      ENNReal.ofReal (|(C : Matrix (Fin 2) (Fin 2) ℝ).det| ^ (-2 : ℝ)) *
        ∫⁻ A : Matrix (Fin 2) (Fin 2) ℝ, F A := by
  rw [lintegral_matrix_eq_pi4, lintegral_matrix_eq_pi4]
  let e : (Fin 4 → ℝ) ≃ₗ[ℝ] (Fin 4 → ℝ) :=
    { toLinearMap := mulLeftLinearMap C
      invFun := mulLeftLinearMap (C⁻¹ : GL (Fin 2) ℝ)
      left_inv := fun v ↦ by simp [mulLeftLinearMap, ← Matrix.mul_assoc]
      right_inv := fun v ↦ by simp [mulLeftLinearMap, ← Matrix.mul_assoc] }
  have hcomp : (fun v : Fin 4 → ℝ ↦ F ((C : Matrix (Fin 2) (Fin 2) ℝ) * matFinFourEquiv v)) =
      fun v ↦ (fun w ↦ F (matFinFourEquiv w)) (e v) := by ext v; simp [e, mulLeftLinearMap]
  rw [hcomp, lintegral_pi4_comp_linearEquiv e (fun w ↦ F (matFinFourEquiv w))]
  congr 2
  have hdet : LinearMap.det e.toLinearMap = (C : Matrix (Fin 2) (Fin 2) ℝ).det ^ 2 :=
    linearMap_det_mulLeft C
  rw [hdet, abs_pow, ← Real.rpow_natCast _ 2, ← Real.rpow_neg (abs_nonneg _)]; norm_num

private lemma lintegral_matrix_comp_transpose (F : Matrix (Fin 2) (Fin 2) ℝ → ℝ≥0∞) :
    ∫⁻ A : Matrix (Fin 2) (Fin 2) ℝ, F Aᵀ = ∫⁻ A : Matrix (Fin 2) (Fin 2) ℝ, F A := by
  rw [lintegral_matrix_eq_pi4, lintegral_matrix_eq_pi4]
  have hcomp : (fun v : Fin 4 → ℝ ↦ F (matFinFourEquiv v)ᵀ) =
      fun v ↦ (fun w ↦ F (matFinFourEquiv w)) (transposeLinearEquiv v) := by
    ext v; simp [transposeLinearEquiv]
  rw [hcomp, lintegral_pi4_comp_linearEquiv transposeLinearEquiv (fun w ↦ F (matFinFourEquiv w)),
    linearMap_det_transpose, abs_neg, abs_one, inv_one, ENNReal.ofReal_one, one_mul]

/-- `gl2Haar` is left-multiplication invariant on `GL (Fin 2) ℝ`. -/
instance gl2Haar_isMulLeftInvariant : IsMulLeftInvariant gl2Haar where
  map_mul_left_eq_self g := by
    ext s hs
    rw [Measure.map_apply (measurable_const_mul g) hs, ← lintegral_indicator_one hs,
      ← lintegral_indicator_one ((measurable_const_mul g) hs)]
    have hind : ∀ x : GL (Fin 2) ℝ, ((g * ·) ⁻¹' s).indicator (1 : GL (Fin 2) ℝ → ℝ≥0∞) x =
        s.indicator 1 (g * x) := fun _ ↦ rfl
    simp_rw [hind]
    rw [lintegral_gl2Haar_eq_lintegral_matrix, lintegral_gl2Haar_eq_lintegral_matrix]
    have hpos : 0 < |(g : Matrix (Fin 2) (Fin 2) ℝ).det| :=
      abs_pos.mpr (Matrix.GeneralLinearGroup.det_ne_zero g)
    have hmul : ∫⁻ A : Matrix (Fin 2) (Fin 2) ℝ,
        gl2MatrixDensity A *
          Function.extend (Units.val : GL (Fin 2) ℝ → Matrix (Fin 2) (Fin 2) ℝ)
            (fun x ↦ s.indicator 1 (g * x)) 0 A =
        ENNReal.ofReal (|(g : Matrix (Fin 2) (Fin 2) ℝ).det| ^ (2 : ℝ)) *
          ∫⁻ A : Matrix (Fin 2) (Fin 2) ℝ,
            gl2MatrixDensity ((g : Matrix (Fin 2) (Fin 2) ℝ) * A) *
              Function.extend (Units.val : GL (Fin 2) ℝ → Matrix (Fin 2) (Fin 2) ℝ)
                (s.indicator 1) 0 ((g : Matrix (Fin 2) (Fin 2) ℝ) * A) := by
      rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      refine lintegral_congr fun A ↦ ?_
      rw [gl2MatrixDensity_mul_left, ← mul_assoc, ← mul_assoc,
        ← ENNReal.ofReal_mul (rpow_nonneg hpos.le _), ← Real.rpow_add hpos, add_neg_cancel,
        Real.rpow_zero, ENNReal.ofReal_one, one_mul]
      congr 1
      by_cases hA : A ∈ Set.range (Units.val : GL (Fin 2) ℝ → Matrix (Fin 2) (Fin 2) ℝ)
      · rcases hA with ⟨u, rfl⟩
        have hgu : ((g * u : GL (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ) =
            (g : Matrix (Fin 2) (Fin 2) ℝ) * (u : Matrix (Fin 2) (Fin 2) ℝ) := rfl
        rw [Units.val_injective.extend_apply, ← hgu, Units.val_injective.extend_apply]
      · have hgA : (g : Matrix (Fin 2) (Fin 2) ℝ) * A ∉
            Set.range (Units.val : GL (Fin 2) ℝ → Matrix (Fin 2) (Fin 2) ℝ) := by
          rintro ⟨u, hu⟩
          exact hA ⟨g⁻¹ * u, by rw [Units.val_mul, hu, ← Matrix.mul_assoc, Units.inv_mul,
            Matrix.one_mul]⟩
        rw [Function.extend_apply' _ _ _ hA, Function.extend_apply' _ _ _ hgA]; rfl
    rw [hmul, lintegral_matrix_comp_mulLeft g (fun B ↦ gl2MatrixDensity B *
      Function.extend (Units.val : GL (Fin 2) ℝ → Matrix (Fin 2) (Fin 2) ℝ) (s.indicator 1) 0 B),
      ← mul_assoc, ← ENNReal.ofReal_mul (rpow_nonneg hpos.le _), ← Real.rpow_add hpos,
      add_neg_cancel, Real.rpow_zero, ENNReal.ofReal_one, one_mul]

/-- Matrix transposition $g \mapsto g^\top$ as a self-homeomorphism of `GL (Fin 2) ℝ`. -/
@[expose] def transposeGL : GL (Fin 2) ℝ ≃ₜ GL (Fin 2) ℝ where
  toFun g := ⟨(g : Matrix (Fin 2) (Fin 2) ℝ)ᵀ, (g⁻¹ : GL (Fin 2) ℝ).valᵀ,
    by rw [← Matrix.transpose_mul, Units.inv_mul, Matrix.transpose_one],
    by rw [← Matrix.transpose_mul, Units.mul_inv, Matrix.transpose_one]⟩
  invFun g := ⟨(g : Matrix (Fin 2) (Fin 2) ℝ)ᵀ, (g⁻¹ : GL (Fin 2) ℝ).valᵀ,
    by rw [← Matrix.transpose_mul, Units.inv_mul, Matrix.transpose_one],
    by rw [← Matrix.transpose_mul, Units.mul_inv, Matrix.transpose_one]⟩
  left_inv g := by ext i j; rfl
  right_inv g := by ext i j; rfl
  continuous_toFun := by
    exact isOpenEmbedding_unitsVal_gl2R.isInducing.continuous_iff.mpr
      (isOpenEmbedding_unitsVal_gl2R.continuous.matrix_transpose)
  continuous_invFun := by
    exact isOpenEmbedding_unitsVal_gl2R.isInducing.continuous_iff.mpr
      (isOpenEmbedding_unitsVal_gl2R.continuous.matrix_transpose)

@[simp, grind =]
theorem transposeGL_coe (g : GL (Fin 2) ℝ) :
    (transposeGL g : Matrix (Fin 2) (Fin 2) ℝ) = (g : Matrix (Fin 2) (Fin 2) ℝ)ᵀ := rfl

@[simp, grind =]
theorem transposeGL_symm : transposeGL.symm = transposeGL := rfl

@[simp, grind =]
theorem transposeGL_involution (g : GL (Fin 2) ℝ) : transposeGL (transposeGL g) = g :=
  transposeGL.left_inv g

/-- `transposeGL` preserves the Haar measure `gl2Haar` on `GL (Fin 2) ℝ`. -/
theorem measurePreserving_transposeGL_gl2Haar :
    MeasurePreserving transposeGL gl2Haar gl2Haar where
  measurable := transposeGL.continuous.measurable
  map_eq := by
    ext s hs
    rw [Measure.map_apply transposeGL.continuous.measurable hs, ← lintegral_indicator_one hs,
      ← lintegral_indicator_one (transposeGL.continuous.measurable hs)]
    have hind : ∀ x : GL (Fin 2) ℝ, (transposeGL ⁻¹' s).indicator (1 : GL (Fin 2) ℝ → ℝ≥0∞) x =
        s.indicator 1 (transposeGL x) := fun _ ↦ rfl
    simp_rw [hind]
    rw [lintegral_gl2Haar_eq_lintegral_matrix, lintegral_gl2Haar_eq_lintegral_matrix,
      ← lintegral_matrix_comp_transpose]
    refine lintegral_congr fun A ↦ ?_
    rw [gl2MatrixDensity_transpose]
    congr 1
    by_cases hA : A ∈ Set.range (Units.val : GL (Fin 2) ℝ → Matrix (Fin 2) (Fin 2) ℝ)
    · rcases hA with ⟨u, rfl⟩
      have hut : ((transposeGL u : GL (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ) =
          (u : Matrix (Fin 2) (Fin 2) ℝ)ᵀ := rfl
      rw [Units.val_injective.extend_apply, ← hut, Units.val_injective.extend_apply,
        transposeGL_involution]
    · have hAt : Aᵀ ∉ Set.range (Units.val : GL (Fin 2) ℝ → Matrix (Fin 2) (Fin 2) ℝ) := by
        rintro ⟨u, hu⟩
        exact hA ⟨transposeGL u, by rw [transposeGL_coe, hu, Matrix.transpose_transpose]⟩
      rw [Function.extend_apply' _ _ _ hA, Function.extend_apply' _ _ _ hAt]; rfl

/-- `gl2Haar` is right-multiplication invariant on `GL (Fin 2) ℝ`. -/
instance gl2Haar_isMulRightInvariant : IsMulRightInvariant gl2Haar where
  map_mul_right_eq_self g := by
    have hcomp : (· * g : GL (Fin 2) ℝ → GL (Fin 2) ℝ) =
        transposeGL ∘ (transposeGL g * ·) ∘ transposeGL := by
      funext x; apply Units.ext; simp [Matrix.transpose_mul]
    rw [hcomp, ← Measure.map_map transposeGL.continuous.measurable
      ((measurable_const_mul (transposeGL g)).comp transposeGL.continuous.measurable),
      ← Measure.map_map (measurable_const_mul (transposeGL g)) transposeGL.continuous.measurable,
      measurePreserving_transposeGL_gl2Haar.map_eq, map_mul_left_eq_self,
      measurePreserving_transposeGL_gl2Haar.map_eq]

/-- `gl2Haar` is a Haar measure on `GL (Fin 2) ℝ`: left-invariant, finite on compact sets, and
strictly positive on nonempty open sets. -/
instance gl2Haar_isHaarMeasure : IsHaarMeasure gl2Haar where
  lt_top_of_isCompact := by
    intro K hK
    rcases K.eq_empty_or_nonempty with rfl | hKne
    · simp
    have hcont : Continuous (fun x : GL (Fin 2) ℝ ↦
        Real.pi⁻¹ * |(x : Matrix (Fin 2) (Fin 2) ℝ).det| ^ (-2 : ℝ)) :=
      continuous_const.mul ((continuous_abs.comp
        (Continuous.matrix_det isOpenEmbedding_unitsVal_gl2R.continuous)).rpow_const fun x ↦
          Or.inl (abs_ne_zero.mpr (Matrix.GeneralLinearGroup.det_ne_zero x)))
    obtain ⟨x₀, _, hx₀⟩ := hK.exists_isMaxOn hKne hcont.continuousOn
    let C : ℝ≥0∞ := ENNReal.ofReal (Real.pi⁻¹ * |(x₀ : Matrix (Fin 2) (Fin 2) ℝ).det| ^ (-2 : ℝ))
    have hK_pre : IsCompact (matFinFourEquiv ⁻¹'
        ((Units.val : GL (Fin 2) ℝ → Matrix (Fin 2) (Fin 2) ℝ) '' K)) := by
      have hcont_symm : Continuous matFinFourEquiv.symm :=
        continuous_pi fun i ↦ by fin_cases i <;> exact continuous_apply_apply _ _
      have heq : matFinFourEquiv ⁻¹'
          ((Units.val : GL (Fin 2) ℝ → Matrix (Fin 2) (Fin 2) ℝ) '' K) =
          (fun x : GL (Fin 2) ℝ ↦ matFinFourEquiv.symm (x : Matrix (Fin 2) (Fin 2) ℝ)) '' K := by
        ext v; simp only [Set.mem_preimage, Set.mem_image]
        refine ⟨fun ⟨g, hg, hgv⟩ ↦ ⟨g, hg, by rw [hgv]; exact matFinFourEquiv.left_inv v⟩, ?_⟩
        rintro ⟨g, hg, rfl⟩
        exact ⟨g, hg, (matFinFourEquiv.right_inv _).symm⟩
      rw [heq]; exact hK.image (hcont_symm.comp isOpenEmbedding_unitsVal_gl2R.continuous)
    have hvol_lt : volume ((Units.val : GL (Fin 2) ℝ → Matrix (Fin 2) (Fin 2) ℝ) '' K) < ⊤ := by
      rw [← measurePreserving_matFinFourEquiv.map_eq, Measure.map_apply matFinFourEquiv.measurable
        (measurableEmbedding_unitsVal_gl2R.measurableSet_image.mpr hK.measurableSet)]
      exact hK_pre.measure_lt_top
    rw [gl2Haar_def, measurableEmbedding_unitsVal_gl2R.comap_apply, gl2MatrixHaar,
      withDensity_apply _
        (measurableEmbedding_unitsVal_gl2R.measurableSet_image.mpr hK.measurableSet)]
    have hbound : ∫⁻ A in (Units.val : GL (Fin 2) ℝ → Matrix (Fin 2) (Fin 2) ℝ) '' K,
        gl2MatrixDensity A ≤
        ∫⁻ _ in (Units.val : GL (Fin 2) ℝ → Matrix (Fin 2) (Fin 2) ℝ) '' K, C := by
      refine setLIntegral_mono'
        (measurableEmbedding_unitsVal_gl2R.measurableSet_image.mpr hK.measurableSet) ?_
      rintro _ ⟨x, hx, rfl⟩
      exact ENNReal.ofReal_le_ofReal (hx₀ hx)
    refine lt_of_le_of_lt hbound ?_
    rw [setLIntegral_const]; exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top hvol_lt
  open_pos := by
    intro U hU hUne
    have hU_open : IsOpen ((Units.val : GL (Fin 2) ℝ → Matrix (Fin 2) (Fin 2) ℝ) '' U) :=
      isOpenEmbedding_unitsVal_gl2R.isOpenMap U hU
    rw [gl2Haar_def, measurableEmbedding_unitsVal_gl2R.comap_apply, gl2MatrixHaar,
      withDensity_apply _ hU_open.measurableSet, ← pos_iff_ne_zero,
      lintegral_pos_iff_support measurable_gl2MatrixDensity,
      Measure.restrict_apply (measurableSet_support measurable_gl2MatrixDensity)]
    have hsub : (Units.val : GL (Fin 2) ℝ → Matrix (Fin 2) (Fin 2) ℝ) '' U ⊆
        Function.support gl2MatrixDensity := by
      rintro _ ⟨g, _, rfl⟩
      exact (gl2MatrixDensity_pos (Matrix.GeneralLinearGroup.det_ne_zero g)).ne'
    rw [Set.inter_eq_self_of_subset_right hsub, ← measurePreserving_matFinFourEquiv.map_eq,
      Measure.map_apply matFinFourEquiv.measurable hU_open.measurableSet]
    have hcont_mat : Continuous matFinFourEquiv :=
      continuous_matrix fun i j ↦ by
        fin_cases i <;> fin_cases j <;> simp [matFinFourEquiv, continuous_apply]
    rcases hUne with ⟨g₀, hg₀⟩
    exact (hU_open.preimage hcont_mat).measure_pos volume
      ⟨matFinFourEquiv.symm g₀, g₀, hg₀, (matFinFourEquiv.right_inv _).symm⟩

/-- `gl2Haar` is invariant under group inversion $g \mapsto g^{-1}$ on `GL (Fin 2) ℝ`. -/
instance gl2Haar_isInvInvariant : IsInvInvariant gl2Haar where
  inv_eq_self := by
    have : IsHaarMeasure gl2Haar.inv :=
      { lt_top_of_isCompact := fun K hK ↦ by rw [Measure.inv_apply]; exact hK.inv.measure_lt_top
        open_pos := fun U hU hUne ↦ by
          rw [Measure.inv_apply]; exact (hU.inv.measure_pos gl2Haar hUne.inv).ne' }
    let c : ℝ≥0∞ := haarScalarFactor gl2Haar.inv gl2Haar
    have hc : gl2Haar.inv = c • gl2Haar := isMulLeftInvariant_eq_smul gl2Haar.inv gl2Haar
    have hsq : Measure.map Inv.inv (Measure.map Inv.inv gl2Haar) = c ^ 2 • gl2Haar := by
      rw [← Measure.inv_def gl2Haar, hc, Measure.map_smul _ measurable_inv.aemeasurable,
        ← Measure.inv_def gl2Haar, hc, smul_smul, pow_two]
    have hμeq : gl2Haar = c ^ 2 • gl2Haar := by
      rw [Measure.map_map measurable_inv measurable_inv] at hsq
      simpa only [inv_involutive, Function.Involutive.comp_self, Measure.map_id] using hsq
    let K : PositiveCompacts (GL (Fin 2) ℝ) := Classical.arbitrary _
    have hK_eq : c ^ 2 * gl2Haar K = 1 ^ 2 * gl2Haar K := by conv_rhs => rw [hμeq]; simp
    have hc2 : c ^ 2 = 1 ^ 2 :=
      (ENNReal.mul_left_inj (measure_pos_of_nonempty_interior _ K.interior_nonempty).ne'
        K.isCompact.measure_lt_top.ne).mp hK_eq
    rw [hc, (ENNReal.pow_right_strictMono two_ne_zero).injective hc2, one_smul]

/-- The Cartan / Gram involution $J(g) = (g^\top)^{-1}$ as a self-homeomorphism of
`GL (Fin 2) ℝ`. -/
@[expose] def gramInvGL : GL (Fin 2) ℝ ≃ₜ GL (Fin 2) ℝ :=
  transposeGL.trans (Homeomorph.inv (GL (Fin 2) ℝ))

/-- Definitional equation for `gramInvGL`. -/
theorem gramInvGL_def (g : GL (Fin 2) ℝ) : gramInvGL g = (transposeGL g)⁻¹ := rfl

@[simp, grind =]
theorem gramInvGL_coe (g : GL (Fin 2) ℝ) :
    (gramInvGL g : Matrix (Fin 2) (Fin 2) ℝ) = ((g⁻¹ : GL (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ)ᵀ :=
  rfl

/-- `gramInvGL` is an involution on `GL (Fin 2) ℝ`. -/
@[simp, grind =]
theorem gramInvGL_involution (g : GL (Fin 2) ℝ) : gramInvGL (gramInvGL g) = g := by
  have h2 : transposeGL ((transposeGL g)⁻¹) = (transposeGL (transposeGL g))⁻¹ := Units.ext rfl
  rw [gramInvGL_def, gramInvGL_def, h2, transposeGL_involution, inv_inv]

/-- Determinant identity $\det(J(g)) = (\det g)^{-1}$ for `gramInvGL`. -/
theorem gramInvGL_det (g : GL (Fin 2) ℝ) :
    (gramInvGL g : Matrix (Fin 2) (Fin 2) ℝ).det = ((g : Matrix (Fin 2) (Fin 2) ℝ).det)⁻¹ := by
  refine eq_inv_of_mul_eq_one_left ?_
  rw [gramInvGL_coe, Matrix.det_transpose, ← Matrix.det_mul, Units.inv_mul, Matrix.det_one]

/-- Under `gramInvGL`, the Gram matrix $g^\top g$ transforms to $(g^\top g)^{-1}$. -/
theorem gramInvGL_transpose_mul_self (g : GL (Fin 2) ℝ) :
    (gramInvGL g : Matrix (Fin 2) (Fin 2) ℝ)ᵀ * (gramInvGL g : Matrix (Fin 2) (Fin 2) ℝ) =
      ((g : Matrix (Fin 2) (Fin 2) ℝ)ᵀ * (g : Matrix (Fin 2) (Fin 2) ℝ))⁻¹ := by
  symm
  apply Matrix.inv_eq_left_inv
  rw [gramInvGL_coe, Matrix.transpose_transpose, Matrix.mul_assoc,
    ← Matrix.mul_assoc ((g⁻¹ : GL (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ)ᵀ,
    ← Matrix.transpose_mul, Units.mul_inv, Matrix.transpose_one, Matrix.one_mul, Units.inv_mul]

/-- `gramInvGL` preserves the Haar measure `gl2Haar` on `GL (Fin 2) ℝ`. -/
theorem measurePreserving_gramInvGL_gl2Haar :
    MeasurePreserving gramInvGL gl2Haar gl2Haar :=
  (measurePreserving_inv gl2Haar).comp measurePreserving_transposeGL_gl2Haar

/-! ### 2. Iwasawa $K A N_+$ and $K A N_-$ decompositions and integration formulas -/

/-- Parametrization of $\mathrm{O}_2(\mathbb{R}) \subset \mathrm{GL}_2(\mathbb{R})$ by orientation
`refl : Bool` and angle `θ : ℝ`. -/
def rotO2 (refl : Bool) (θ : ℝ) : GL (Fin 2) ℝ :=
  if refl then
    Matrix.GeneralLinearGroup.mk''
      (Matrix.of ![![Real.cos θ, Real.sin θ], ![Real.sin θ, -Real.cos θ]])
      (isUnit_iff_ne_zero.mpr <| by
        rw [Matrix.det_fin_two_of]
        have h : Real.cos θ * -Real.cos θ - Real.sin θ * Real.sin θ = -1 := by
          linear_combination -Real.cos_sq_add_sin_sq θ
        linarith)
  else
    Matrix.GeneralLinearGroup.mk''
      (Matrix.of ![![Real.cos θ, -Real.sin θ], ![Real.sin θ, Real.cos θ]])
      (isUnit_iff_ne_zero.mpr <| by
        rw [Matrix.det_fin_two_of]
        have h : Real.cos θ * Real.cos θ - -Real.sin θ * Real.sin θ = 1 := by
          linear_combination Real.cos_sq_add_sin_sq θ
        linarith)

@[simp, grind =]
theorem rotO2_false_coe (θ : ℝ) :
    (rotO2 false θ : Matrix (Fin 2) (Fin 2) ℝ) =
      Matrix.of ![![Real.cos θ, -Real.sin θ], ![Real.sin θ, Real.cos θ]] := by
  simp [rotO2]

@[simp, grind =]
theorem rotO2_true_coe (θ : ℝ) :
    (rotO2 true θ : Matrix (Fin 2) (Fin 2) ℝ) =
      Matrix.of ![![Real.cos θ, Real.sin θ], ![Real.sin θ, -Real.cos θ]] := by
  simp [rotO2]

/-- Every `rotO2 refl θ` lies in `Matrix.orthogonalGroup (Fin 2) ℝ`. -/
theorem rotO2_mem_orthogonalGroup (refl : Bool) (θ : ℝ) :
    (rotO2 refl θ : Matrix (Fin 2) (Fin 2) ℝ) ∈ Matrix.orthogonalGroup (Fin 2) ℝ := by
  rw [Matrix.mem_orthogonalGroup_iff]
  cases refl
  · rw [rotO2_false_coe]
    have ht : (Matrix.of ![![Real.cos θ, -Real.sin θ], ![Real.sin θ, Real.cos θ]])ᵀ =
        Matrix.of ![![Real.cos θ, Real.sin θ], ![-Real.sin θ, Real.cos θ]] := by
      ext i j; fin_cases i <;> fin_cases j <;> rfl
    rw [ht, Matrix.mul_fin_two]
    ext i j; fin_cases i <;> fin_cases j
    · simp; linear_combination Real.cos_sq_add_sin_sq θ
    · simp; ring
    · simp; ring
    · simp; linear_combination Real.cos_sq_add_sin_sq θ
  · rw [rotO2_true_coe]
    have ht : (Matrix.of ![![Real.cos θ, Real.sin θ], ![Real.sin θ, -Real.cos θ]])ᵀ =
        Matrix.of ![![Real.cos θ, Real.sin θ], ![Real.sin θ, -Real.cos θ]] := by
      ext i j; fin_cases i <;> fin_cases j <;> rfl
    rw [ht, Matrix.mul_fin_two]
    ext i j; fin_cases i <;> fin_cases j
    · simp; linear_combination Real.cos_sq_add_sin_sq θ
    · simp; ring
    · simp; ring
    · simp; linear_combination Real.cos_sq_add_sin_sq θ

@[fun_prop]
private lemma continuous_rotO2 (refl : Bool) : Continuous (rotO2 refl) := by
  refine isOpenEmbedding_unitsVal_gl2R.isInducing.continuous_iff.mpr ?_
  cases refl
  · have heq : ((Units.val : GL (Fin 2) ℝ → Matrix (Fin 2) (Fin 2) ℝ) ∘ rotO2 false) =
        fun θ ↦ Matrix.of ![![Real.cos θ, -Real.sin θ], ![Real.sin θ, Real.cos θ]] := by
      ext θ i j; simp
    rw [heq]
    refine continuous_matrix fun i j ↦ ?_
    fin_cases i <;> fin_cases j
    · exact Real.continuous_cos
    · exact Real.continuous_sin.neg
    · exact Real.continuous_sin
    · exact Real.continuous_cos
  · have heq : ((Units.val : GL (Fin 2) ℝ → Matrix (Fin 2) (Fin 2) ℝ) ∘ rotO2 true) =
        fun θ ↦ Matrix.of ![![Real.cos θ, Real.sin θ], ![Real.sin θ, -Real.cos θ]] := by
      ext θ i j; simp
    rw [heq]
    refine continuous_matrix fun i j ↦ ?_
    fin_cases i <;> fin_cases j
    · exact Real.continuous_cos
    · exact Real.continuous_sin
    · exact Real.continuous_sin
    · exact Real.continuous_cos.neg

/-- Positive-diagonal upper-triangular Borel element
$\begin{pmatrix} a_1 & a_1 x \\ 0 & a_2 \end{pmatrix} \in \mathrm{GL}_2(\mathbb{R})$ for
$0 < a_1$ and $0 < a_2$, totalized to `1` outside $a_1 > 0 \wedge a_2 > 0$. -/
def upperBorelGL (a₁ a₂ x : ℝ) : GL (Fin 2) ℝ :=
  if h : 0 < a₁ ∧ 0 < a₂ then
    Matrix.GeneralLinearGroup.mk'' (Matrix.of ![![a₁, a₁ * x], ![0, a₂]])
      (isUnit_iff_ne_zero.mpr <| by
        rw [Matrix.det_fin_two_of, mul_zero, sub_zero]
        exact mul_ne_zero h.1.ne' h.2.ne')
  else 1

/-- Definitional equation for `upperBorelGL` on the positive octant $0 < a_1, 0 < a_2$. -/
@[simp, grind =]
theorem upperBorelGL_coe_of_pos {a₁ a₂ : ℝ} (ha₁ : 0 < a₁) (ha₂ : 0 < a₂) (x : ℝ) :
    (upperBorelGL a₁ a₂ x : Matrix (Fin 2) (Fin 2) ℝ) =
      Matrix.of ![![a₁, a₁ * x], ![0, a₂]] := by
  simp [upperBorelGL, ha₁, ha₂]

/-- Positive-diagonal lower-triangular Borel element
$\begin{pmatrix} a_1 & 0 \\ a_2 x & a_2 \end{pmatrix} \in \mathrm{GL}_2(\mathbb{R})$ for
$0 < a_1$ and $0 < a_2$, totalized to `1` outside $a_1 > 0 \wedge a_2 > 0$. -/
def lowerBorelGL (a₁ a₂ x : ℝ) : GL (Fin 2) ℝ :=
  if h : 0 < a₁ ∧ 0 < a₂ then
    Matrix.GeneralLinearGroup.mk'' (Matrix.of ![![a₁, 0], ![a₂ * x, a₂]])
      (isUnit_iff_ne_zero.mpr <| by
        rw [Matrix.det_fin_two_of, zero_mul, sub_zero]
        exact mul_ne_zero h.1.ne' h.2.ne')
  else 1

/-- Definitional equation for `lowerBorelGL` on the positive octant $0 < a_1, 0 < a_2$. -/
@[simp, grind =]
theorem lowerBorelGL_coe_of_pos {a₁ a₂ : ℝ} (ha₁ : 0 < a₁) (ha₂ : 0 < a₂) (x : ℝ) :
    (lowerBorelGL a₁ a₂ x : Matrix (Fin 2) (Fin 2) ℝ) =
      Matrix.of ![![a₁, 0], ![a₂ * x, a₂]] := by
  simp [lowerBorelGL, ha₁, ha₂]

private lemma measurable_upperBorelGL_uncurry :
    Measurable (fun p : ℝ × ℝ × ℝ ↦ upperBorelGL p.1 p.2.1 p.2.2) := by
  have hs : MeasurableSet {p : ℝ × ℝ × ℝ | 0 < p.1 ∧ 0 < p.2.1} :=
    (isOpen_lt continuous_const continuous_fst).measurableSet.inter
      (isOpen_lt continuous_const (continuous_fst.comp continuous_snd)).measurableSet
  refine isOpenEmbedding_unitsVal_gl2R.measurableEmbedding.measurable_comp_iff.mp ?_
  have heq : ((Units.val : GL (Fin 2) ℝ → Matrix (Fin 2) (Fin 2) ℝ) ∘
      fun p : ℝ × ℝ × ℝ ↦ upperBorelGL p.1 p.2.1 p.2.2) =
      {p : ℝ × ℝ × ℝ | 0 < p.1 ∧ 0 < p.2.1}.piecewise
        (fun p ↦ Matrix.of ![![p.1, p.1 * p.2.2], ![0, p.2.1]]) (fun _ ↦ 1) := by
    ext ⟨a₁, a₂, x⟩ i j
    by_cases h : 0 < a₁ ∧ 0 < a₂ <;> simp [Set.piecewise, upperBorelGL, h]
  rw [heq]
  refine Measurable.piecewise hs (Measurable.of_eval_matrix _ fun i j ↦ ?_) measurable_const
  fin_cases i <;> fin_cases j
  · exact measurable_fst
  · exact measurable_fst.mul (measurable_snd.comp measurable_snd)
  · exact measurable_const
  · exact measurable_fst.comp measurable_snd

private lemma measurable_lowerBorelGL_uncurry :
    Measurable (fun p : ℝ × ℝ × ℝ ↦ lowerBorelGL p.1 p.2.1 p.2.2) := by
  have hs : MeasurableSet {p : ℝ × ℝ × ℝ | 0 < p.1 ∧ 0 < p.2.1} :=
    (isOpen_lt continuous_const continuous_fst).measurableSet.inter
      (isOpen_lt continuous_const (continuous_fst.comp continuous_snd)).measurableSet
  refine isOpenEmbedding_unitsVal_gl2R.measurableEmbedding.measurable_comp_iff.mp ?_
  have heq : ((Units.val : GL (Fin 2) ℝ → Matrix (Fin 2) (Fin 2) ℝ) ∘
      fun p : ℝ × ℝ × ℝ ↦ lowerBorelGL p.1 p.2.1 p.2.2) =
      {p : ℝ × ℝ × ℝ | 0 < p.1 ∧ 0 < p.2.1}.piecewise
        (fun p ↦ Matrix.of ![![p.1, 0], ![p.2.1 * p.2.2, p.2.1]]) (fun _ ↦ 1) := by
    ext ⟨a₁, a₂, x⟩ i j
    by_cases h : 0 < a₁ ∧ 0 < a₂ <;> simp [Set.piecewise, lowerBorelGL, h]
  rw [heq]
  refine Measurable.piecewise hs (Measurable.of_eval_matrix _ fun i j ↦ ?_) measurable_const
  fin_cases i <;> fin_cases j
  · exact measurable_fst
  · exact measurable_const
  · exact (measurable_fst.comp measurable_snd).mul (measurable_snd.comp measurable_snd)
  · exact measurable_fst.comp measurable_snd

private def matColsProdEquiv : ((ℝ × ℝ) × (ℝ × ℝ)) ≃ᵐ Matrix (Fin 2) (Fin 2) ℝ where
  toFun q := Matrix.of ![![q.1.1, q.2.1], ![q.1.2, q.2.2]]
  invFun M := ((M 0 0, M 1 0), (M 0 1, M 1 1))
  left_inv q := by rcases q with ⟨⟨_, _⟩, ⟨_, _⟩⟩; rfl
  right_inv M := by ext i j; fin_cases i <;> fin_cases j <;> rfl
  measurable_toFun := by
    change Measurable fun q : (ℝ × ℝ) × (ℝ × ℝ) ↦ Matrix.of ![![q.1.1, q.2.1], ![q.1.2, q.2.2]]
    refine Measurable.of_eval_matrix _ fun i j ↦ ?_
    fin_cases i <;> fin_cases j
    · exact measurable_fst.comp measurable_fst
    · exact measurable_fst.comp measurable_snd
    · exact measurable_snd.comp measurable_fst
    · exact measurable_snd.comp measurable_snd
  measurable_invFun := by
    refine Measurable.prodMk (Measurable.prodMk ?_ ?_) (Measurable.prodMk ?_ ?_) <;>
      exact Matrix.measurable_apply

private lemma measurePreserving_matColsProdEquiv :
    MeasurePreserving matColsProdEquiv volume volume := by
  let eFin4 : ((ℝ × ℝ) × (ℝ × ℝ)) ≃ᵐ (Fin 4 → ℝ) :=
    { toFun := fun q ↦ ![q.1.1, q.2.1, q.1.2, q.2.2]
      invFun := fun v ↦ ((v 0, v 2), (v 1, v 3))
      left_inv := fun ⟨⟨_, _⟩, ⟨_, _⟩⟩ ↦ rfl
      right_inv := fun v ↦ by ext i; fin_cases i <;> rfl
      measurable_toFun := by
        change Measurable fun q : (ℝ × ℝ) × (ℝ × ℝ) ↦ ![q.1.1, q.2.1, q.1.2, q.2.2]
        refine measurable_pi_iff.mpr fun i ↦ ?_
        fin_cases i
        · exact measurable_fst.comp measurable_fst
        · exact measurable_fst.comp measurable_snd
        · exact measurable_snd.comp measurable_fst
        · exact measurable_snd.comp measurable_snd
      measurable_invFun := by
        refine Measurable.prodMk (Measurable.prodMk ?_ ?_) (Measurable.prodMk ?_ ?_) <;>
          exact measurable_pi_apply _ }
  have hm_eFin4 : MeasurePreserving eFin4 volume volume := by
    refine ⟨eFin4.measurable, ?_⟩
    symm
    refine Measure.pi_eq fun s hs ↦ ?_
    rw [Measure.map_apply eFin4.measurable (MeasurableSet.univ_pi hs)]
    have hpre : eFin4 ⁻¹' (Set.univ.pi s) = (s 0 ×ˢ s 2) ×ˢ (s 1 ×ˢ s 3) := by
      ext ⟨⟨x0, x2⟩, ⟨x1, x3⟩⟩
      simp only [eFin4, MeasurableEquiv.coe_mk, Equiv.coe_fn_mk, Set.mem_preimage,
        Set.mem_univ_pi, Set.mem_prod]
      exact ⟨fun h ↦ ⟨⟨h 0, h 2⟩, ⟨h 1, h 3⟩⟩, fun ⟨⟨h0, h2⟩, ⟨h1, h3⟩⟩ i ↦ by
        fin_cases i <;> assumption⟩
    rw [hpre]
    simp only [Measure.volume_eq_prod, Measure.prod_prod, Fin.prod_univ_four]
    ac_rfl
  refine (measurePreserving_matFinFourEquiv.comp hm_eFin4).congr matColsProdEquiv.measurable
    (ae_of_all _ fun q ↦ ?_)
  ext i j; fin_cases i <;> fin_cases j <;> rfl

private def rot2DLinearEquiv (θ : ℝ) : (ℝ × ℝ) ≃ₗ[ℝ] (ℝ × ℝ) where
  toFun p := (p.1 * Real.cos θ - p.2 * Real.sin θ, p.1 * Real.sin θ + p.2 * Real.cos θ)
  map_add' p q := by ext <;> dsimp <;> ring
  map_smul' r p := by ext <;> dsimp <;> ring
  invFun p := (p.1 * Real.cos θ + p.2 * Real.sin θ, -p.1 * Real.sin θ + p.2 * Real.cos θ)
  left_inv := fun ⟨u, y⟩ ↦ by
    have hc := Real.cos_sq_add_sin_sq θ
    ext <;> dsimp
    · linear_combination u * hc
    · linear_combination y * hc
  right_inv := fun ⟨u, y⟩ ↦ by
    have hc := Real.cos_sq_add_sin_sq θ
    ext <;> dsimp
    · linear_combination u * hc
    · linear_combination y * hc

private lemma lintegral_rot2D (θ : ℝ) (g : ℝ × ℝ → ℝ≥0∞) :
    ∫⁻ v : ℝ × ℝ, g v =
      ∫⁻ p : ℝ × ℝ, g (p.1 * Real.cos θ - p.2 * Real.sin θ,
        p.1 * Real.sin θ + p.2 * Real.cos θ) := by
  let cle : (ℝ × ℝ) ≃L[ℝ] (ℝ × ℝ) := (rot2DLinearEquiv θ).toContinuousLinearEquiv
  have hdet : LinearMap.det (rot2DLinearEquiv θ).toLinearMap = 1 := by
    rw [← LinearMap.det_toMatrix (.finTwoProd ℝ) (rot2DLinearEquiv θ).toLinearMap]
    have hM : LinearMap.toMatrix (.finTwoProd ℝ) (.finTwoProd ℝ)
        (rot2DLinearEquiv θ).toLinearMap =
        Matrix.of ![![Real.cos θ, -Real.sin θ], ![Real.sin θ, Real.cos θ]] := by
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [rot2DLinearEquiv, LinearMap.toMatrix_apply, Module.Basis.finTwoProd]
    rw [hM, Matrix.det_fin_two_of]
    nlinarith [Real.cos_sq_add_sin_sq θ]
  have hjac := lintegral_image_eq_lintegral_abs_det_fderiv_mul
    (volume : Measure (ℝ × ℝ)) MeasurableSet.univ
    (fun x _ ↦ cle.toContinuousLinearMap.hasFDerivAt.hasFDerivWithinAt) cle.injective.injOn g
  have himg : ((cle.toContinuousLinearMap : (ℝ × ℝ) → (ℝ × ℝ)) '' Set.univ) = Set.univ := by
    rw [Set.image_univ]; exact cle.surjective.range_eq
  rw [himg, setLIntegral_univ, setLIntegral_univ] at hjac
  have hdet_cle : ContinuousLinearMap.det cle.toContinuousLinearMap = 1 := hdet
  simp_rw [hdet_cle, abs_one, ENNReal.ofReal_one, one_mul] at hjac
  exact hjac

private lemma lintegral_mul_left_real {a : ℝ} (ha : 0 < a) (g : ℝ → ℝ≥0∞) :
    ∫⁻ u : ℝ, g u = ENNReal.ofReal a * ∫⁻ x : ℝ, g (a * x) := by
  have hemb : MeasurableEmbedding (a * · : ℝ → ℝ) :=
    (Homeomorph.mulLeft₀ a ha.ne').measurableEmbedding
  rw [(hemb.lintegral_map g).symm, Real.map_volume_mul_left ha.ne', lintegral_smul_measure,
    smul_eq_mul, ← mul_assoc, ← ENNReal.ofReal_mul ha.le, abs_inv, abs_of_pos ha,
    mul_inv_cancel₀ ha.ne', ENNReal.ofReal_one, one_mul]

private lemma lintegral_real_split_pos_neg (g : ℝ → ℝ≥0∞) :
    ∫⁻ y : ℝ, g y = (∫⁻ a₂ in Ioi (0 : ℝ), g a₂) + (∫⁻ a₂ in Ioi (0 : ℝ), g (-a₂)) := by
  have hae : (Ioi (0 : ℝ) ∪ Iio (0 : ℝ) : Set ℝ) =ᵐ[volume] Set.univ := by
    have hcompl : (Ioi (0 : ℝ) ∪ Iio (0 : ℝ))ᶜ = {(0 : ℝ)} := by ext y; simp [le_antisymm_iff]
    rw [ae_eq_univ, hcompl, Real.volume_singleton]
  have hdisj : Disjoint (Ioi (0 : ℝ)) (Iio (0 : ℝ)) :=
    Set.disjoint_left.mpr fun _ h1 h2 ↦ lt_asymm h1 h2
  rw [← setLIntegral_univ, ← setLIntegral_congr hae, lintegral_union measurableSet_Iio hdisj]
  congr 1
  rw [← (Measure.measurePreserving_neg (volume : Measure ℝ)).setLIntegral_comp_preimage_emb
    (Homeomorph.neg ℝ).measurableEmbedding g (Iio 0)]
  simp [neg_preimage]

/-- Full `lintegral` Iwasawa $K A N_+$ integration formula on `GL (Fin 2) ℝ`:
$$\int_{\mathrm{GL}_2(\mathbb{R})} f(g)\,\mathrm{d}\mu(g)
  = \sum_{\mathrm{refl} \in \{\mathrm{false}, \mathrm{true}\}}
    \int_{-\pi}^{\pi} \mathrm{d}\theta \int_0^\infty \mathrm{d}a_1
    \int_0^\infty \mathrm{d}a_2 \int_{\mathbb{R}} \mathrm{d}x \,
    \pi^{-1} a_2^{-2} f\bigl(k(\mathrm{refl}, \theta)\, b_+(a_1, a_2, x)\bigr).$$ -/
theorem lintegral_gl2Haar_eq_iwasawa_upper {f : GL (Fin 2) ℝ → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ g : GL (Fin 2) ℝ, f g ∂gl2Haar =
      ∑ refl : Bool,
        ∫⁻ θ in Ioo (-Real.pi) Real.pi,
          ∫⁻ a₁ in Ioi (0 : ℝ),
            ∫⁻ a₂ in Ioi (0 : ℝ),
              ∫⁻ x : ℝ,
                ENNReal.ofReal (Real.pi⁻¹ * a₂ ^ (-2 : ℝ)) *
                  f (rotO2 refl θ * upperBorelGL a₁ a₂ x) := by
  let F : Matrix (Fin 2) (Fin 2) ℝ → ℝ≥0∞ :=
    fun A ↦ gl2MatrixDensity A *
      Function.extend (Units.val : GL (Fin 2) ℝ → Matrix (Fin 2) (Fin 2) ℝ) f 0 A
  have hF_meas : Measurable F :=
    measurable_gl2MatrixDensity.mul
      (measurableEmbedding_unitsVal_gl2R.measurable_extend hf measurable_const)
  rw [lintegral_gl2Haar_eq_lintegral_matrix,
    ← measurePreserving_matColsProdEquiv.lintegral_comp_emb matColsProdEquiv.measurableEmbedding F,
    Measure.volume_eq_prod,
    lintegral_prod (fun q ↦ F (matColsProdEquiv q))
      (hF_meas.comp matColsProdEquiv.measurable).aemeasurable,
    ← lintegral_comp_polarCoord_symm]
  have hinner : ∀ p ∈ polarCoord.target,
      ENNReal.ofReal p.1 • ∫⁻ v₂ : ℝ × ℝ, F (matColsProdEquiv (polarCoord.symm p, v₂)) =
        (∫⁻ a₂ in Ioi (0 : ℝ), ∫⁻ x : ℝ,
          ENNReal.ofReal (Real.pi⁻¹ * a₂ ^ (-2 : ℝ)) *
            f (rotO2 false p.2 * upperBorelGL p.1 a₂ x)) +
        (∫⁻ a₂ in Ioi (0 : ℝ), ∫⁻ x : ℝ,
          ENNReal.ofReal (Real.pi⁻¹ * a₂ ^ (-2 : ℝ)) *
            f (rotO2 true p.2 * upperBorelGL p.1 a₂ x)) := by
    rintro ⟨a₁, θ⟩ ⟨ha₁, _⟩
    have ha₁_pos : 0 < a₁ := ha₁
    dsimp only
    rw [smul_eq_mul, lintegral_rot2D θ, Measure.volume_eq_prod, lintegral_prod_symm]
    · rw [lintegral_real_split_pos_neg, mul_add]
      have ha₁_pow : a₁ * a₁ * a₁ ^ (-2 : ℝ) = 1 := by
        rw [show a₁ * a₁ = a₁ ^ (2 : ℝ) by rw [Real.rpow_two, sq], ← Real.rpow_add ha₁_pos,
          add_neg_cancel, Real.rpow_zero]
      congr 1
      · rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        refine setLIntegral_congr_fun measurableSet_Ioi fun a₂ ha₂ ↦ ?_
        have ha₂_pos : 0 < a₂ := ha₂
        rw [lintegral_mul_left_real ha₁_pos, ← mul_assoc,
          ← lintegral_const_mul' _ _ (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
            ENNReal.ofReal_ne_top)]
        refine lintegral_congr fun x ↦ ?_
        have hmat : matColsProdEquiv (polarCoord.symm (a₁, θ),
            ((a₁ * x) * Real.cos θ - a₂ * Real.sin θ,
              (a₁ * x) * Real.sin θ + a₂ * Real.cos θ)) =
            ((rotO2 false θ * upperBorelGL a₁ a₂ x : GL (Fin 2) ℝ) :
              Matrix (Fin 2) (Fin 2) ℝ) := by
          rw [Units.val_mul, rotO2_false_coe, upperBorelGL_coe_of_pos ha₁_pos ha₂_pos,
            polarCoord_symm_apply, Matrix.mul_fin_two]
          ext i j; fin_cases i <;> fin_cases j <;> simp [matColsProdEquiv] <;> ring
        have hdet : ((rotO2 false θ * upperBorelGL a₁ a₂ x : GL (Fin 2) ℝ) :
            Matrix (Fin 2) (Fin 2) ℝ).det = a₁ * a₂ := by
          rw [Units.val_mul, Matrix.det_mul, rotO2_false_coe,
            upperBorelGL_coe_of_pos ha₁_pos ha₂_pos, Matrix.det_fin_two_of, Matrix.det_fin_two_of]
          linear_combination (a₁ * a₂) * Real.cos_sq_add_sin_sq θ
        dsimp only [F]
        rw [hmat, Units.val_injective.extend_apply, gl2MatrixDensity_def, hdet,
          abs_of_pos (mul_pos ha₁_pos ha₂_pos), mul_rpow ha₁_pos.le ha₂_pos.le, ← mul_assoc]
        congr 1
        rw [← ENNReal.ofReal_mul ha₁_pos.le, ← ENNReal.ofReal_mul (mul_nonneg ha₁_pos.le
          ha₁_pos.le)]
        congr 1; linear_combination Real.pi⁻¹ * a₂ ^ (-2 : ℝ) * ha₁_pow
      · rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        refine setLIntegral_congr_fun measurableSet_Ioi fun a₂ ha₂ ↦ ?_
        have ha₂_pos : 0 < a₂ := ha₂
        rw [lintegral_mul_left_real ha₁_pos, ← mul_assoc,
          ← lintegral_const_mul' _ _ (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
            ENNReal.ofReal_ne_top)]
        refine lintegral_congr fun x ↦ ?_
        have hmat : matColsProdEquiv (polarCoord.symm (a₁, θ),
            ((a₁ * x) * Real.cos θ - (-a₂) * Real.sin θ,
              (a₁ * x) * Real.sin θ + (-a₂) * Real.cos θ)) =
            ((rotO2 true θ * upperBorelGL a₁ a₂ x : GL (Fin 2) ℝ) :
              Matrix (Fin 2) (Fin 2) ℝ) := by
          rw [Units.val_mul, rotO2_true_coe, upperBorelGL_coe_of_pos ha₁_pos ha₂_pos,
            polarCoord_symm_apply, Matrix.mul_fin_two]
          ext i j; fin_cases i <;> fin_cases j <;> simp [matColsProdEquiv] <;> ring
        have hdet : |((rotO2 true θ * upperBorelGL a₁ a₂ x : GL (Fin 2) ℝ) :
            Matrix (Fin 2) (Fin 2) ℝ).det| = a₁ * a₂ := by
          have hd : ((rotO2 true θ * upperBorelGL a₁ a₂ x : GL (Fin 2) ℝ) :
              Matrix (Fin 2) (Fin 2) ℝ).det = -(a₁ * a₂) := by
            rw [Units.val_mul, Matrix.det_mul, rotO2_true_coe,
              upperBorelGL_coe_of_pos ha₁_pos ha₂_pos, Matrix.det_fin_two_of,
              Matrix.det_fin_two_of]
            linear_combination -(a₁ * a₂) * Real.cos_sq_add_sin_sq θ
          rw [hd, abs_neg, abs_of_pos (mul_pos ha₁_pos ha₂_pos)]
        dsimp only [F]
        rw [hmat, Units.val_injective.extend_apply, gl2MatrixDensity_def, hdet,
          mul_rpow ha₁_pos.le ha₂_pos.le, ← mul_assoc]
        congr 1
        rw [← ENNReal.ofReal_mul ha₁_pos.le, ← ENNReal.ofReal_mul (mul_nonneg ha₁_pos.le
          ha₁_pos.le)]
        congr 1; linear_combination Real.pi⁻¹ * a₂ ^ (-2 : ℝ) * ha₁_pow
    · refine (hF_meas.comp (matColsProdEquiv.measurable.comp ?_)).aemeasurable
      exact Measurable.prodMk measurable_const
        (rot2DLinearEquiv θ).toContinuousLinearEquiv.continuous.measurable
  rw [setLIntegral_congr_fun polarCoord.open_target.measurableSet hinner]
  have hmeas_branch : ∀ refl : Bool, Measurable (fun p : ℝ × ℝ ↦
      ∫⁻ a₂ in Ioi (0 : ℝ), ∫⁻ x : ℝ,
        ENNReal.ofReal (Real.pi⁻¹ * a₂ ^ (-2 : ℝ)) *
          f (rotO2 refl p.2 * upperBorelGL p.1 a₂ x)) := fun refl ↦ by
    refine Measurable.lintegral_prod_right (Measurable.lintegral_prod_right ?_)
    refine (ENNReal.measurable_ofReal.comp
      (measurable_const.mul ((measurable_snd.comp measurable_fst).pow_const (-2 : ℝ)))).mul ?_
    exact hf.comp (((continuous_rotO2 refl).measurable.comp
      (measurable_snd.comp (measurable_fst.comp measurable_fst))).mul
      (measurable_upperBorelGL_uncurry.comp
        (Measurable.prodMk (measurable_fst.comp (measurable_fst.comp measurable_fst))
          (Measurable.prodMk (measurable_snd.comp measurable_fst) measurable_snd))))
  rw [lintegral_add_left (hmeas_branch false), Fintype.sum_bool, add_comm]
  congr 1 <;>
    · rw [polarCoord_target, Measure.volume_eq_prod, ← Measure.prod_restrict,
        lintegral_prod_symm _ (hmeas_branch _).aemeasurable]

private def weylSwapGL : GL (Fin 2) ℝ := rotO2 true (Real.pi / 2)

private lemma weylSwapGL_coe :
    (weylSwapGL : Matrix (Fin 2) (Fin 2) ℝ) = Matrix.of ![![0, 1], ![1, 0]] := by
  rw [weylSwapGL, rotO2_true_coe]
  ext i j; fin_cases i <;> fin_cases j <;> simp

private lemma weylSwapGL_conj_upperBorelGL {a₁ a₂ : ℝ} (ha₁ : 0 < a₁) (ha₂ : 0 < a₂) (x : ℝ) :
    weylSwapGL * upperBorelGL a₂ a₁ x * weylSwapGL = lowerBorelGL a₁ a₂ x := by
  apply Units.ext
  rw [Units.val_mul, Units.val_mul, weylSwapGL_coe, upperBorelGL_coe_of_pos ha₂ ha₁,
    lowerBorelGL_coe_of_pos ha₁ ha₂, Matrix.mul_fin_two, Matrix.mul_fin_two]
  ext i j; fin_cases i <;> fin_cases j <;> simp

private lemma rotO2_mul_weylSwapGL_false (θ : ℝ) :
    rotO2 false θ * weylSwapGL = rotO2 true (Real.pi / 2 + θ) := by
  apply Units.ext
  rw [Units.val_mul, weylSwapGL_coe, rotO2_false_coe, rotO2_true_coe, Matrix.mul_fin_two]
  have hcos : Real.cos (Real.pi / 2 + θ) = -Real.sin θ := by
    rw [add_comm, Real.cos_add_pi_div_two]
  have hsin : Real.sin (Real.pi / 2 + θ) = Real.cos θ := by
    rw [add_comm, Real.sin_add_pi_div_two]
  ext i j; fin_cases i <;> fin_cases j <;> simp [hcos, hsin]

private lemma rotO2_mul_weylSwapGL_true (θ : ℝ) :
    rotO2 true θ * weylSwapGL = rotO2 false (θ - Real.pi / 2) := by
  apply Units.ext
  rw [Units.val_mul, weylSwapGL_coe, rotO2_true_coe, rotO2_false_coe, Matrix.mul_fin_two]
  have hcos : Real.cos (θ - Real.pi / 2) = Real.sin θ := by
    rw [show θ - Real.pi / 2 = -(Real.pi / 2 - θ) by ring, Real.cos_neg, Real.cos_pi_div_two_sub]
  have hsin : Real.sin (θ - Real.pi / 2) = -Real.cos θ := by
    rw [show θ - Real.pi / 2 = -(Real.pi / 2 - θ) by ring, Real.sin_neg, Real.sin_pi_div_two_sub]
  ext i j; fin_cases i <;> fin_cases j <;> simp [hcos, hsin]

private lemma rotO2_add_two_pi (refl : Bool) (θ : ℝ) :
    rotO2 refl (θ + 2 * Real.pi) = rotO2 refl θ := by
  apply Units.ext
  cases refl
  · rw [rotO2_false_coe, rotO2_false_coe]
    ext i j; fin_cases i <;> fin_cases j <;> simp [Real.cos_add_two_pi, Real.sin_add_two_pi]
  · rw [rotO2_true_coe, rotO2_true_coe]
    ext i j; fin_cases i <;> fin_cases j <;> simp [Real.cos_add_two_pi, Real.sin_add_two_pi]

private lemma ae_eq_Ioo_split {a b c : ℝ} (hab : a < b) (hbc : b < c) :
    Ioo a c =ᵐ[volume] Ioo a b ∪ Ioo b c := by
  have hsub : Ioo a b ∪ Ioo b c ⊆ Ioo a c := by
    rintro x (hx | hx) <;> exact ⟨by linarith [hx.1], by linarith [hx.2]⟩
  have hdiff : Ioo a c \ (Ioo a b ∪ Ioo b c) = {b} := by
    ext x; simp only [Set.mem_sdiff, Set.mem_Ioo, Set.mem_union, Set.mem_singleton_iff]
    refine ⟨fun ⟨⟨h1, h2⟩, hn⟩ ↦ ?_, ?_⟩
    · rcases lt_trichotomy x b with hlt | rfl | hgt
      · exact False.elim (hn (Or.inl ⟨h1, hlt⟩))
      · rfl
      · exact False.elim (hn (Or.inr ⟨hgt, h2⟩))
    · rintro rfl; exact ⟨⟨hab, hbc⟩, fun h ↦ by rcases h with ⟨_, h⟩ | ⟨h, _⟩ <;> linarith⟩
  exact (ae_eq_set.mpr ⟨by rw [Set.sdiff_eq_empty.mpr hsub, measure_empty],
    by rw [hdiff, Real.volume_singleton]⟩).symm

private lemma lintegral_Ioo_neg_pi_pi_sub_pi_div_two {g : ℝ → ℝ≥0∞}
    (hper : ∀ θ, g (θ + 2 * Real.pi) = g θ) :
    ∫⁻ θ in Ioo (-Real.pi) Real.pi, g (θ - Real.pi / 2) =
      ∫⁻ θ in Ioo (-Real.pi) Real.pi, g θ := by
  have h1 := ae_eq_Ioo_split (a := -Real.pi) (b := -Real.pi / 2) (c := Real.pi)
    (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])
  have h2 := ae_eq_Ioo_split (a := -Real.pi) (b := Real.pi / 2) (c := Real.pi)
    (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])
  have hdisj1 : Disjoint (Ioo (-Real.pi) (-Real.pi / 2)) (Ioo (-Real.pi / 2) Real.pi) :=
    Set.disjoint_left.mpr fun _ hx hy ↦ by linarith [hx.2, hy.1]
  have hdisj2 : Disjoint (Ioo (-Real.pi) (Real.pi / 2)) (Ioo (Real.pi / 2) Real.pi) :=
    Set.disjoint_left.mpr fun _ hx hy ↦ by linarith [hx.2, hy.1]
  rw [setLIntegral_congr h1, lintegral_union measurableSet_Ioo hdisj1,
    setLIntegral_congr h2, lintegral_union measurableSet_Ioo hdisj2, add_comm]
  congr 1
  · let e1 : ℝ ≃ₜ ℝ := Homeomorph.addRight (-Real.pi / 2)
    have hm1 : MeasurePreserving e1 volume volume :=
      measurePreserving_add_right volume (-Real.pi / 2)
    have hpre1 : e1 ⁻¹' Ioo (-Real.pi) (Real.pi / 2) = Ioo (-Real.pi / 2) Real.pi := by
      ext x; simp only [e1, Homeomorph.coe_addRight, Set.mem_preimage, Set.mem_Ioo]
      exact ⟨fun ⟨ha, hb⟩ ↦ ⟨by linarith, by linarith⟩, fun ⟨ha, hb⟩ ↦ ⟨by linarith, by linarith⟩⟩
    rw [← hm1.setLIntegral_comp_preimage_emb e1.measurableEmbedding g
      (Ioo (-Real.pi) (Real.pi / 2)), hpre1]
    refine setLIntegral_congr_fun measurableSet_Ioo fun θ _ ↦ ?_
    dsimp only [Function.comp_def, e1, Homeomorph.coe_addRight]; congr 1; ring
  · let e2 : ℝ ≃ₜ ℝ := Homeomorph.addRight (3 * Real.pi / 2)
    have hm2 : MeasurePreserving e2 volume volume :=
      measurePreserving_add_right volume (3 * Real.pi / 2)
    have hpre2 : e2 ⁻¹' Ioo (Real.pi / 2) Real.pi = Ioo (-Real.pi) (-Real.pi / 2) := by
      ext x; simp only [e2, Homeomorph.coe_addRight, Set.mem_preimage, Set.mem_Ioo]
      exact ⟨fun ⟨ha, hb⟩ ↦ ⟨by linarith, by linarith⟩, fun ⟨ha, hb⟩ ↦ ⟨by linarith, by linarith⟩⟩
    rw [← hm2.setLIntegral_comp_preimage_emb e2.measurableEmbedding g (Ioo (Real.pi / 2) Real.pi),
      hpre2]
    refine setLIntegral_congr_fun measurableSet_Ioo fun θ _ ↦ ?_
    dsimp only [Function.comp_def, e2, Homeomorph.coe_addRight]
    rw [show θ + 3 * Real.pi / 2 = (θ - Real.pi / 2) + 2 * Real.pi by ring, hper]

private lemma lintegral_Ioo_neg_pi_pi_add_pi_div_two {g : ℝ → ℝ≥0∞}
    (hper : ∀ θ, g (θ + 2 * Real.pi) = g θ) :
    ∫⁻ θ in Ioo (-Real.pi) Real.pi, g (Real.pi / 2 + θ) =
      ∫⁻ θ in Ioo (-Real.pi) Real.pi, g θ := by
  have hshift := lintegral_Ioo_neg_pi_pi_sub_pi_div_two (g := fun θ ↦ g (Real.pi / 2 + θ))
    (fun θ ↦ by
      rw [show Real.pi / 2 + (θ + 2 * Real.pi) = (Real.pi / 2 + θ) + 2 * Real.pi by ring, hper])
  have h1 : (fun θ ↦ g (Real.pi / 2 + (θ - Real.pi / 2))) = g := by ext θ; congr 1; ring
  rw [← hshift, h1]

private lemma lintegral_Ioo_neg_pi_pi_pi_div_two_sub {g : ℝ → ℝ≥0∞}
    (hper : ∀ θ, g (θ + 2 * Real.pi) = g θ) :
    ∫⁻ θ in Ioo (-Real.pi) Real.pi, g (Real.pi / 2 - θ) =
      ∫⁻ θ in Ioo (-Real.pi) Real.pi, g θ := by
  let e : ℝ ≃ₜ ℝ := Homeomorph.neg ℝ
  have hm : MeasurePreserving e volume volume := Measure.measurePreserving_neg volume
  have hpre : e ⁻¹' Ioo (-Real.pi) Real.pi = Ioo (-Real.pi) Real.pi := by
    ext x; simp only [e, Homeomorph.coe_neg, Set.mem_preimage, Set.mem_Ioo]
    exact ⟨fun ⟨ha, hb⟩ ↦ ⟨by linarith, by linarith⟩, fun ⟨ha, hb⟩ ↦ ⟨by linarith, by linarith⟩⟩
  have hneg := hm.setLIntegral_comp_preimage_emb e.measurableEmbedding
    (fun θ ↦ g (Real.pi / 2 - θ)) (Ioo (-Real.pi) Real.pi)
  rw [hpre] at hneg
  rw [← hneg]
  have hcongr : ∀ θ : ℝ, (fun x ↦ g (Real.pi / 2 - x)) (e θ) = g (Real.pi / 2 + θ) :=
    fun θ ↦ by dsimp [e]; congr 1; ring
  rw [setLIntegral_congr_fun measurableSet_Ioo fun θ _ ↦ hcongr θ]
  exact lintegral_Ioo_neg_pi_pi_add_pi_div_two hper

/-- Full `lintegral` Iwasawa $K A N_-$ integration formula on `GL (Fin 2) ℝ`:
$$\int_{\mathrm{GL}_2(\mathbb{R})} f(g)\,\mathrm{d}\mu(g)
  = \sum_{\mathrm{refl} \in \{\mathrm{false}, \mathrm{true}\}}
    \int_{-\pi}^{\pi} \mathrm{d}\theta \int_0^\infty \mathrm{d}a_1
    \int_0^\infty \mathrm{d}a_2 \int_{\mathbb{R}} \mathrm{d}x \,
    \pi^{-1} a_1^{-2} f\bigl(k(\mathrm{refl}, \theta)\, b_-(a_1, a_2, x)\bigr).$$ -/
theorem lintegral_gl2Haar_eq_iwasawa_lower {f : GL (Fin 2) ℝ → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ g : GL (Fin 2) ℝ, f g ∂gl2Haar =
      ∑ refl : Bool,
        ∫⁻ θ in Ioo (-Real.pi) Real.pi,
          ∫⁻ a₁ in Ioi (0 : ℝ),
            ∫⁻ a₂ in Ioi (0 : ℝ),
              ∫⁻ x : ℝ,
                ENNReal.ofReal (Real.pi⁻¹ * a₁ ^ (-2 : ℝ)) *
                  f (rotO2 refl θ * lowerBorelGL a₁ a₂ x) := by
  have hf_right : Measurable (fun g : GL (Fin 2) ℝ ↦ f (g * weylSwapGL)) :=
    hf.comp (measurable_mul_const weylSwapGL)
  rw [← lintegral_mul_right_eq_self (μ := gl2Haar) f weylSwapGL,
    lintegral_gl2Haar_eq_iwasawa_upper hf_right, Fintype.sum_bool, Fintype.sum_bool, add_comm]
  have hmeas_inner : ∀ refl : Bool, ∀ θ : ℝ, Measurable (fun p : ℝ × ℝ ↦
      ∫⁻ x : ℝ, ENNReal.ofReal (Real.pi⁻¹ * p.2 ^ (-2 : ℝ)) *
        f (rotO2 refl θ * upperBorelGL p.1 p.2 x * weylSwapGL)) := fun refl θ ↦ by
    refine Measurable.lintegral_prod_right ?_
    refine (ENNReal.measurable_ofReal.comp
      (measurable_const.mul ((measurable_snd.comp measurable_fst).pow_const (-2 : ℝ)))).mul ?_
    exact hf_right.comp (measurable_const.mul (measurable_upperBorelGL_uncurry.comp
      (Measurable.prodMk (measurable_fst.comp measurable_fst)
        (Measurable.prodMk (measurable_snd.comp measurable_fst) measurable_snd))))
  have hweyl_inv : weylSwapGL * weylSwapGL = 1 := by
    apply Units.ext; rw [Units.val_mul, weylSwapGL_coe, Matrix.mul_fin_two]
    ext i j; fin_cases i <;> fin_cases j <;> simp
  congr 1
  · let Gtrue : ℝ → ℝ≥0∞ := fun θ ↦
      ∫⁻ a₁ in Ioi (0 : ℝ), ∫⁻ a₂ in Ioi (0 : ℝ), ∫⁻ x : ℝ,
        ENNReal.ofReal (Real.pi⁻¹ * a₁ ^ (-2 : ℝ)) *
          f (rotO2 true θ * lowerBorelGL a₁ a₂ x)
    have htrue_eq : ∀ θ : ℝ,
        (∫⁻ a₁ in Ioi (0 : ℝ), ∫⁻ a₂ in Ioi (0 : ℝ), ∫⁻ x : ℝ,
          ENNReal.ofReal (Real.pi⁻¹ * a₂ ^ (-2 : ℝ)) *
            f (rotO2 false θ * upperBorelGL a₁ a₂ x * weylSwapGL)) =
        Gtrue (Real.pi / 2 + θ) := fun θ ↦ by
      dsimp only [Gtrue]
      rw [lintegral_lintegral_swap (hmeas_inner false θ).aemeasurable]
      refine setLIntegral_congr_fun measurableSet_Ioi fun a₁ ha₁ ↦
        setLIntegral_congr_fun measurableSet_Ioi fun a₂ ha₂ ↦ lintegral_congr fun x ↦ ?_
      congr 2
      have h1 : rotO2 false θ = rotO2 true (Real.pi / 2 + θ) * weylSwapGL := by
        rw [← mul_one (rotO2 false θ), ← hweyl_inv, ← mul_assoc, rotO2_mul_weylSwapGL_false]
      rw [h1, mul_assoc, mul_assoc, ← mul_assoc weylSwapGL, weylSwapGL_conj_upperBorelGL ha₁ ha₂ x]
    rw [setLIntegral_congr_fun measurableSet_Ioo fun θ _ ↦ htrue_eq θ]
    exact lintegral_Ioo_neg_pi_pi_add_pi_div_two (g := Gtrue)
      (fun θ ↦ by dsimp only [Gtrue]; simp_rw [rotO2_add_two_pi])
  · let Gfalse : ℝ → ℝ≥0∞ := fun θ ↦
      ∫⁻ a₁ in Ioi (0 : ℝ), ∫⁻ a₂ in Ioi (0 : ℝ), ∫⁻ x : ℝ,
        ENNReal.ofReal (Real.pi⁻¹ * a₁ ^ (-2 : ℝ)) *
          f (rotO2 false θ * lowerBorelGL a₁ a₂ x)
    have hfalse_eq : ∀ θ : ℝ,
        (∫⁻ a₁ in Ioi (0 : ℝ), ∫⁻ a₂ in Ioi (0 : ℝ), ∫⁻ x : ℝ,
          ENNReal.ofReal (Real.pi⁻¹ * a₂ ^ (-2 : ℝ)) *
            f (rotO2 true θ * upperBorelGL a₁ a₂ x * weylSwapGL)) =
        Gfalse (θ - Real.pi / 2) := fun θ ↦ by
      dsimp only [Gfalse]
      rw [lintegral_lintegral_swap (hmeas_inner true θ).aemeasurable]
      refine setLIntegral_congr_fun measurableSet_Ioi fun a₁ ha₁ ↦
        setLIntegral_congr_fun measurableSet_Ioi fun a₂ ha₂ ↦ lintegral_congr fun x ↦ ?_
      congr 2
      have h1 : rotO2 true θ = rotO2 false (θ - Real.pi / 2) * weylSwapGL := by
        rw [← mul_one (rotO2 true θ), ← hweyl_inv, ← mul_assoc, rotO2_mul_weylSwapGL_true]
      rw [h1, mul_assoc, mul_assoc, ← mul_assoc weylSwapGL, weylSwapGL_conj_upperBorelGL ha₁ ha₂ x]
    rw [setLIntegral_congr_fun measurableSet_Ioo fun θ _ ↦ hfalse_eq θ]
    exact lintegral_Ioo_neg_pi_pi_sub_pi_div_two (g := Gfalse)
      (fun θ ↦ by dsimp only [Gfalse]; simp_rw [rotO2_add_two_pi])

private lemma volume_Ioo_neg_pi_pi :
    volume (Ioo (-Real.pi) Real.pi) = ENNReal.ofReal (2 * Real.pi) := by
  rw [Real.volume_Ioo, sub_neg_eq_add, two_mul]

private lemma pi_inv_mul_two_pi_sum (I : ℝ≥0∞) :
    ENNReal.ofReal Real.pi⁻¹ * I * ENNReal.ofReal (2 * Real.pi) +
      ENNReal.ofReal Real.pi⁻¹ * I * ENNReal.ofReal (2 * Real.pi) = ENNReal.ofReal 4 * I := by
  have h2 : ENNReal.ofReal Real.pi⁻¹ * ENNReal.ofReal (2 * Real.pi) = ENNReal.ofReal 2 := by
    rw [← ENNReal.ofReal_mul (inv_nonneg.mpr Real.pi_pos.le), inv_mul_eq_div, mul_div_assoc,
      div_self Real.pi_ne_zero, mul_one]
  calc
    ENNReal.ofReal Real.pi⁻¹ * I * ENNReal.ofReal (2 * Real.pi) +
        ENNReal.ofReal Real.pi⁻¹ * I * ENNReal.ofReal (2 * Real.pi)
      = (ENNReal.ofReal Real.pi⁻¹ * ENNReal.ofReal (2 * Real.pi) +
          ENNReal.ofReal Real.pi⁻¹ * ENNReal.ofReal (2 * Real.pi)) * I := by ring
    _ = (ENNReal.ofReal 2 + ENNReal.ofReal 2) * I := by rw [h2]
    _ = ENNReal.ofReal 4 * I := by rw [← ENNReal.ofReal_add zero_le_two zero_le_two]; norm_num

/-- For left $\mathrm{O}_2(\mathbb{R})$-invariant nonnegative measurable functions, the `gl2Haar`
integral collapses to a $3$-variable integral over $A N_+$ with factor $4$:
$$\int_{\mathrm{GL}_2(\mathbb{R})} f(g)\,\mathrm{d}\mu(g)
  = \int_0^\infty \mathrm{d}a_1 \int_0^\infty \mathrm{d}a_2 \int_{\mathbb{R}} \mathrm{d}x \,
    4 a_2^{-2} f\bigl(b_+(a_1, a_2, x)\bigr).$$ -/
theorem lintegral_gl2Haar_of_left_orthogonal_upper {f : GL (Fin 2) ℝ → ℝ≥0∞} (hf : Measurable f)
    (hO : ∀ k g : GL (Fin 2) ℝ,
      (k : Matrix (Fin 2) (Fin 2) ℝ) ∈ Matrix.orthogonalGroup (Fin 2) ℝ → f (k * g) = f g) :
    ∫⁻ g : GL (Fin 2) ℝ, f g ∂gl2Haar =
      ∫⁻ a₁ in Ioi (0 : ℝ), ∫⁻ a₂ in Ioi (0 : ℝ), ∫⁻ x : ℝ,
        ENNReal.ofReal (4 * a₂ ^ (-2 : ℝ)) * f (upperBorelGL a₁ a₂ x) := by
  rw [lintegral_gl2Haar_eq_iwasawa_upper hf]
  have hconst : ∀ refl : Bool, ∀ θ : ℝ,
      (∫⁻ a₁ in Ioi (0 : ℝ), ∫⁻ a₂ in Ioi (0 : ℝ), ∫⁻ x : ℝ,
        ENNReal.ofReal (Real.pi⁻¹ * a₂ ^ (-2 : ℝ)) *
          f (rotO2 refl θ * upperBorelGL a₁ a₂ x)) =
      ENNReal.ofReal Real.pi⁻¹ *
        ∫⁻ a₁ in Ioi (0 : ℝ), ∫⁻ a₂ in Ioi (0 : ℝ), ∫⁻ x : ℝ,
          ENNReal.ofReal (a₂ ^ (-2 : ℝ)) * f (upperBorelGL a₁ a₂ x) := fun refl θ ↦ by
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine setLIntegral_congr_fun measurableSet_Ioi fun a₁ _ ↦ ?_
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine setLIntegral_congr_fun measurableSet_Ioi fun a₂ _ ↦ ?_
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine lintegral_congr fun x ↦ ?_
    rw [hO (rotO2 refl θ) _ (rotO2_mem_orthogonalGroup refl θ), ← mul_assoc,
      ENNReal.ofReal_mul (inv_nonneg.mpr Real.pi_pos.le)]
  simp_rw [hconst, setLIntegral_const, volume_Ioo_neg_pi_pi, Fintype.sum_bool,
    pi_inv_mul_two_pi_sum]
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine setLIntegral_congr_fun measurableSet_Ioi fun a₁ _ ↦ ?_
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine setLIntegral_congr_fun measurableSet_Ioi fun a₂ _ ↦ ?_
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  exact lintegral_congr fun x ↦ by rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]

/-- For left $\mathrm{O}_2(\mathbb{R})$-invariant nonnegative measurable functions, the `gl2Haar`
integral collapses to a $3$-variable integral over $A N_-$ with factor $4$:
$$\int_{\mathrm{GL}_2(\mathbb{R})} f(g)\,\mathrm{d}\mu(g)
  = \int_0^\infty \mathrm{d}a_1 \int_0^\infty \mathrm{d}a_2 \int_{\mathbb{R}} \mathrm{d}x \,
    4 a_1^{-2} f\bigl(b_-(a_1, a_2, x)\bigr).$$ -/
theorem lintegral_gl2Haar_of_left_orthogonal_lower {f : GL (Fin 2) ℝ → ℝ≥0∞} (hf : Measurable f)
    (hO : ∀ k g : GL (Fin 2) ℝ,
      (k : Matrix (Fin 2) (Fin 2) ℝ) ∈ Matrix.orthogonalGroup (Fin 2) ℝ → f (k * g) = f g) :
    ∫⁻ g : GL (Fin 2) ℝ, f g ∂gl2Haar =
      ∫⁻ a₁ in Ioi (0 : ℝ), ∫⁻ a₂ in Ioi (0 : ℝ), ∫⁻ x : ℝ,
        ENNReal.ofReal (4 * a₁ ^ (-2 : ℝ)) * f (lowerBorelGL a₁ a₂ x) := by
  rw [lintegral_gl2Haar_eq_iwasawa_lower hf]
  have hconst : ∀ refl : Bool, ∀ θ : ℝ,
      (∫⁻ a₁ in Ioi (0 : ℝ), ∫⁻ a₂ in Ioi (0 : ℝ), ∫⁻ x : ℝ,
        ENNReal.ofReal (Real.pi⁻¹ * a₁ ^ (-2 : ℝ)) *
          f (rotO2 refl θ * lowerBorelGL a₁ a₂ x)) =
      ENNReal.ofReal Real.pi⁻¹ *
        ∫⁻ a₁ in Ioi (0 : ℝ), ∫⁻ a₂ in Ioi (0 : ℝ), ∫⁻ x : ℝ,
          ENNReal.ofReal (a₁ ^ (-2 : ℝ)) * f (lowerBorelGL a₁ a₂ x) := fun refl θ ↦ by
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine setLIntegral_congr_fun measurableSet_Ioi fun a₁ _ ↦ ?_
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine setLIntegral_congr_fun measurableSet_Ioi fun a₂ _ ↦ ?_
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine lintegral_congr fun x ↦ ?_
    rw [hO (rotO2 refl θ) _ (rotO2_mem_orthogonalGroup refl θ), ← mul_assoc,
      ENNReal.ofReal_mul (inv_nonneg.mpr Real.pi_pos.le)]
  simp_rw [hconst, setLIntegral_const, volume_Ioo_neg_pi_pi, Fintype.sum_bool,
    pi_inv_mul_two_pi_sum]
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine setLIntegral_congr_fun measurableSet_Ioi fun a₁ _ ↦ ?_
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine setLIntegral_congr_fun measurableSet_Ioi fun a₂ _ ↦ ?_
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  exact lintegral_congr fun x ↦ by rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]

private lemma integral_gl2Haar_of_left_orthogonal_aux
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {B : ℝ → ℝ → ℝ → GL (Fin 2) ℝ} (hB : Measurable fun p : ℝ × ℝ × ℝ ↦ B p.1 p.2.1 p.2.2)
    {u : ℝ × ℝ → ℝ} (hu_meas : Measurable u)
    (hu_pos : ∀ p : ℝ × ℝ, 0 < p.1 → 0 < p.2 → 0 ≤ u p)
    (hlint : ∀ {f : GL (Fin 2) ℝ → ℝ≥0∞}, Measurable f →
      ∫⁻ g : GL (Fin 2) ℝ, f g ∂gl2Haar =
        ∑ refl : Bool, ∫⁻ θ in Ioo (-Real.pi) Real.pi,
          ∫⁻ a₁ in Ioi (0 : ℝ), ∫⁻ a₂ in Ioi (0 : ℝ), ∫⁻ x : ℝ,
            ENNReal.ofReal (Real.pi⁻¹ * u (a₁, a₂)) * f (rotO2 refl θ * B a₁ a₂ x))
    {f : GL (Fin 2) ℝ → E} (hf : Integrable f gl2Haar)
    (hO : ∀ k g : GL (Fin 2) ℝ,
      (k : Matrix (Fin 2) (Fin 2) ℝ) ∈ Matrix.orthogonalGroup (Fin 2) ℝ → f (k * g) = f g) :
    ∫ g : GL (Fin 2) ℝ, f g ∂gl2Haar =
      ∫ a₁ in Ioi (0 : ℝ), ∫ a₂ in Ioi (0 : ℝ), ∫ x : ℝ,
        (4 * u (a₁, a₂)) • f (B a₁ a₂ x) := by
  let μOct := (volume.restrict (Ioi (0 : ℝ))).prod
    ((volume.restrict (Ioi (0 : ℝ))).prod (volume : Measure ℝ))
  let μSub := (volume.restrict (Ioo (-Real.pi) Real.pi)).prod μOct
  let μParam := (Measure.count : Measure Bool).prod μSub
  let w0 : ℝ × ℝ × ℝ → ℝ≥0 := fun p ↦ Real.toNNReal (Real.pi⁻¹ * u (p.1, p.2.1))
  have hw0_meas : Measurable w0 :=
    measurable_real_toNNReal.comp (measurable_const.mul
      (hu_meas.comp (Measurable.prodMk measurable_fst (measurable_fst.comp measurable_snd))))
  let w : Bool × ℝ × ℝ × ℝ × ℝ → ℝ≥0 := fun q ↦ w0 q.2.2
  have hw_meas : Measurable w := hw0_meas.comp (measurable_snd.comp measurable_snd)
  let Φ : Bool × ℝ × ℝ × ℝ × ℝ → GL (Fin 2) ℝ :=
    fun q ↦ rotO2 q.1 q.2.1 * B q.2.2.1 q.2.2.2.1 q.2.2.2.2
  have hΦ_meas : Measurable Φ := by
    have hrot : Measurable (fun q : Bool × ℝ ↦ rotO2 q.1 q.2) := by
      refine measurable_from_prod_countable_right fun b ↦ ?_
      simpa using (continuous_rotO2 b).measurable
    exact (hrot.comp (Measurable.prodMk measurable_fst (measurable_fst.comp measurable_snd))).mul
      (hB.comp (measurable_snd.comp measurable_snd))
  let ν : Measure (Bool × ℝ × ℝ × ℝ × ℝ) := μParam.withDensity (fun q ↦ (w q : ℝ≥0∞))
  have hmap : Measure.map Φ ν = gl2Haar := by
    ext s hs
    rw [Measure.map_apply hΦ_meas hs, ← lintegral_indicator_one hs,
      hlint (measurable_one.indicator hs), ← lintegral_indicator_one (hΦ_meas hs),
      lintegral_withDensity_eq_lintegral_mul _ hw_meas.coe_nnreal_ennreal
        (measurable_one.indicator (hΦ_meas hs)),
      lintegral_prod _
        ((hw_meas.coe_nnreal_ennreal.mul (measurable_one.indicator (hΦ_meas hs))).aemeasurable),
      lintegral_count]
    simp only [tsum_fintype, Fintype.sum_bool, Pi.mul_apply]
    have hbranch : ∀ b : Bool,
        (∫⁻ r : ℝ × ℝ × ℝ × ℝ, (w (b, r) : ℝ≥0∞) * (Φ ⁻¹' s).indicator 1 (b, r) ∂μSub) =
        ∫⁻ θ in Ioo (-Real.pi) Real.pi, ∫⁻ a₁ in Ioi (0 : ℝ), ∫⁻ a₂ in Ioi (0 : ℝ), ∫⁻ x : ℝ,
          ENNReal.ofReal (Real.pi⁻¹ * u (a₁, a₂)) *
            s.indicator 1 (rotO2 b θ * B a₁ a₂ x) := fun b ↦ by
      have hm1 : Measurable (fun r : ℝ × ℝ × ℝ × ℝ ↦
          (w (b, r) : ℝ≥0∞) * (Φ ⁻¹' s).indicator 1 (b, r)) :=
        (hw_meas.coe_nnreal_ennreal.mul (measurable_one.indicator (hΦ_meas hs))).comp
          (Measurable.prodMk measurable_const measurable_id)
      rw [lintegral_prod _ hm1.aemeasurable]
      refine setLIntegral_congr_fun measurableSet_Ioo fun θ _ ↦ ?_
      have hm2 : Measurable (fun p : ℝ × ℝ × ℝ ↦
          (w (b, θ, p) : ℝ≥0∞) * (Φ ⁻¹' s).indicator 1 (b, θ, p)) :=
        hm1.comp (Measurable.prodMk measurable_const measurable_id)
      rw [lintegral_prod _ hm2.aemeasurable]
      refine setLIntegral_congr_fun measurableSet_Ioi fun a₁ _ ↦ ?_
      have hm3 : Measurable (fun p : ℝ × ℝ ↦
          (w (b, θ, a₁, p) : ℝ≥0∞) * (Φ ⁻¹' s).indicator 1 (b, θ, a₁, p)) :=
        hm2.comp (Measurable.prodMk measurable_const measurable_id)
      rw [lintegral_prod _ hm3.aemeasurable]
      refine setLIntegral_congr_fun measurableSet_Ioi fun a₂ _ ↦ lintegral_congr fun x ↦ ?_
      dsimp only [w, w0, Φ]; rfl
    rw [hbranch true, hbranch false]
  have hf_map : Integrable f (Measure.map Φ ν) := hmap.symm ▸ hf
  have hcomp_int : Integrable (fun q ↦ w q • f (Φ q)) μParam := by
    have h1 := (integrable_map_measure hf_map.aestronglyMeasurable hΦ_meas.aemeasurable).mp hf_map
    rwa [integrable_withDensity_iff_integrable_smul hw_meas] at h1
  let G : ℝ × ℝ × ℝ → E := fun p ↦ w0 p • f (B p.1 p.2.1 p.2.2)
  have hO_val : ∀ q : Bool × ℝ × ℝ × ℝ × ℝ, w q • f (Φ q) = G q.2.2 := fun q ↦ by
    dsimp only [w, Φ, G]
    rw [hO (rotO2 q.1 q.2.1) _ (rotO2_mem_orthogonalGroup q.1 q.2.1)]
  have hG_int : Integrable G μOct := by
    have hcount_ne : (Measure.count : Measure Bool) ≠ 0 := by
      intro h0
      have h1 : (Measure.count : Measure Bool) {false} = 0 := by rw [h0]; simp
      simp at h1
    have hsub_int : Integrable (fun r : ℝ × ℝ × ℝ × ℝ ↦ G r.2) μSub :=
      Integrable.of_comp_snd (by simpa only [hO_val] using hcomp_int) hcount_ne
    have hvol_ne : volume.restrict (Ioo (-Real.pi) Real.pi) ≠ 0 := by
      intro h0
      have h1 : (volume.restrict (Ioo (-Real.pi) Real.pi)) Set.univ = 0 := by rw [h0]; simp
      rw [Measure.restrict_apply_univ, volume_Ioo_neg_pi_pi] at h1
      exact (ENNReal.ofReal_pos.mpr (by positivity)).ne' h1
    exact Integrable.of_comp_snd hsub_int hvol_ne
  have : IsFiniteMeasure (volume.restrict (Ioo (-Real.pi) Real.pi)) :=
    ⟨by rw [Measure.restrict_apply_univ, volume_Ioo_neg_pi_pi]; exact ENNReal.ofReal_lt_top⟩
  rw [← hmap, integral_map hΦ_meas.aemeasurable hf_map.aestronglyMeasurable,
    integral_withDensity_eq_integral_smul hw_meas]
  simp_rw [hO_val]
  rw [integral_prod _ (by simpa only [hO_val] using hcomp_int),
    integral_fintype (by simp [Integrable.of_finite])]
  simp only [Measure.real_def, Measure.count_singleton, ENNReal.toReal_one, one_smul,
    Fintype.sum_bool]
  have htheta_int : ∫ _ in Ioo (-Real.pi) Real.pi, (∫ p, G p ∂μOct) =
      (2 * Real.pi) • ∫ p, G p ∂μOct := by
    rw [setIntegral_const, Measure.real_def, volume_Ioo_neg_pi_pi,
      ENNReal.toReal_ofReal (by positivity)]
  rw [integral_prod _ (hG_int.comp_snd _), htheta_int, ← add_smul, ← integral_smul,
    integral_prod (fun p ↦ (2 * Real.pi + 2 * Real.pi) • G p) (hG_int.smul _)]
  have hae_a1 := (hG_int.smul (2 * Real.pi + 2 * Real.pi)).prod_right_ae
  refine integral_congr_ae ?_
  filter_upwards [hae_a1, ae_restrict_mem measurableSet_Ioi] with a₁ ha₁_int ha₁
  rw [integral_prod (fun y ↦ (2 * Real.pi + 2 * Real.pi) • G (a₁, y)) ha₁_int]
  refine setIntegral_congr_ae measurableSet_Ioi (ae_of_all _ fun a₂ ha₂ ↦ ?_)
  refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
  dsimp only [G, w0]
  have hnn : 0 ≤ Real.pi⁻¹ * u (a₁, a₂) :=
    mul_nonneg (inv_nonneg.mpr Real.pi_pos.le) (hu_pos (a₁, a₂) ha₁ ha₂)
  rw [NNReal.smul_def, Real.coe_toNNReal _ hnn, smul_smul]
  congr 1; field_simp [Real.pi_ne_zero]; ring

/-- Upper Iwasawa $A N_+$ Bochner integration formula for left $\mathrm{O}_2(\mathbb{R})$-invariant
integrable functions on `GL (Fin 2) ℝ`. -/
theorem integral_gl2Haar_of_left_orthogonal_upper
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {f : GL (Fin 2) ℝ → E} (hf : Integrable f gl2Haar)
    (hO : ∀ k g : GL (Fin 2) ℝ,
      (k : Matrix (Fin 2) (Fin 2) ℝ) ∈ Matrix.orthogonalGroup (Fin 2) ℝ → f (k * g) = f g) :
    ∫ g : GL (Fin 2) ℝ, f g ∂gl2Haar =
      ∫ a₁ in Ioi (0 : ℝ), ∫ a₂ in Ioi (0 : ℝ), ∫ x : ℝ,
        (4 * a₂ ^ (-2 : ℝ)) • f (upperBorelGL a₁ a₂ x) :=
  integral_gl2Haar_of_left_orthogonal_aux measurable_upperBorelGL_uncurry
    (measurable_snd.pow_const (-2 : ℝ)) (fun _ _ ha₂ ↦ rpow_nonneg ha₂.le _)
    (fun hfm ↦ lintegral_gl2Haar_eq_iwasawa_upper hfm) hf hO

/-- Lower Iwasawa $A N_-$ Bochner integration formula for left $\mathrm{O}_2(\mathbb{R})$-invariant
integrable functions on `GL (Fin 2) ℝ`. -/
theorem integral_gl2Haar_of_left_orthogonal_lower
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {f : GL (Fin 2) ℝ → E} (hf : Integrable f gl2Haar)
    (hO : ∀ k g : GL (Fin 2) ℝ,
      (k : Matrix (Fin 2) (Fin 2) ℝ) ∈ Matrix.orthogonalGroup (Fin 2) ℝ → f (k * g) = f g) :
    ∫ g : GL (Fin 2) ℝ, f g ∂gl2Haar =
      ∫ a₁ in Ioi (0 : ℝ), ∫ a₂ in Ioi (0 : ℝ), ∫ x : ℝ,
        (4 * a₁ ^ (-2 : ℝ)) • f (lowerBorelGL a₁ a₂ x) :=
  integral_gl2Haar_of_left_orthogonal_aux measurable_lowerBorelGL_uncurry
    (measurable_fst.pow_const (-2 : ℝ)) (fun _ ha₁ _ ↦ rpow_nonneg ha₁.le _)
    (fun hfm ↦ lintegral_gl2Haar_eq_iwasawa_lower hfm) hf hO

end HeckeBaxter
end Papers.arxiv_2507_09979
