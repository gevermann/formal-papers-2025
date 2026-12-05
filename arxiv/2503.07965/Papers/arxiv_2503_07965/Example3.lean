module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michael Updike, Nicholas Bohlsen, Hong Qin,
   Nathaniel Fisch, "On Minimizing Phase Space Energies", arXiv:2503.07965 (v1),
   https://arxiv.org/abs/2503.07965v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2503_07965.AppendixRestackingGrid
public import Papers.arxiv_2503_07965.GromovEnergy

import Mathlib.MeasureTheory.Constructions.HaarToSphere
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.Topology.Algebra.Module.FiniteDimension
import TauCeti.Analysis.Matrix.Rpow
import TauCeti.Analysis.Matrix.Sqrt

/-!
# Example 3: Symplectic Equivalence of Ellipsoids

This module formalizes Section 2.5 (Example 3: Symplectic Equivalence of Ellipsoids,
`2nd_draft.tex`, lines 228–233) of Updike, Bohlsen, Qin, and Fisch (`arXiv:2503.07965v1`,
*On Minimizing Phase Space Energies*) under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2503_07965.ellipsoid`, `Papers.arxiv_2503_07965.ellipsoidIndicator`,
  `Papers.arxiv_2503_07965.example3Potential`, and
  `Papers.arxiv_2503_07965.volume_ellipsoid`: phase-space ellipsoids `El(M)`, indicator
  distributions, quadratic potentials, and volume characterization `det M = det M'`.
* `Papers.arxiv_2503_07965.exists_specialLinear_map_ellipsoid`,
  `Papers.arxiv_2503_07965.ellipsoid_eq_iff`, and
  `Papers.arxiv_2503_07965.covarianceMatrix_ellipsoidIndicator`: `SL(2n)` equivalence, matrix
  uniqueness, and centered second moments of uniform ellipsoid distributions.
* `Papers.arxiv_2503_07965.gardnerEnergy_ellipsoidIndicator_eq_linearGardnerEnergy`,
  `Papers.arxiv_2503_07965.distributionEnergy_ellipsoidIndicator_eq_gardnerEnergy_iff_ae`,
  `Papers.arxiv_2503_07965.image_ellipsoid_eq_of_homeomorph_eq_gardnerEnergy`, and
  `Papers.arxiv_2503_07965.ellipsoid_linearlySymplectomorphic_iff`: equality `E_G = E_{SL(2n)}`,
  `a.e.` and homeomorphic uniqueness of optimal rearrangements, and Williamson symplectic-spectrum
  equivalence of ellipsoids.

## Source correspondence

* Section 2.5 (`2nd_draft.tex`, lines 228–233, Example `\ref{ex3}`): `ellipsoid`,
  `ellipsoidIndicator`, `example3Potential`, `volume_ellipsoid`,
  `exists_specialLinear_map_ellipsoid`, `covarianceMatrix_ellipsoidIndicator`,
  `gardnerEnergy_ellipsoidIndicator_eq_linearGardnerEnergy`,
  `distributionEnergy_ellipsoidIndicator_eq_gardnerEnergy_iff_ae`,
  `image_ellipsoid_eq_of_homeomorph_eq_gardnerEnergy`, `symplecticEigenvaluesDesc_smul_inv`, and
  `ellipsoid_linearlySymplectomorphic_iff`.

## Formalization Notes

None.
-/

public section

open Filter Matrix MeasureTheory Set
open scoped BigOperators ENNReal MatrixOrder Nat Topology
open scoped Matrix.SpecialLinearGroup

namespace Papers.arxiv_2503_07965

/-! ### 1. Ellipsoid Definitions, Square Roots, and Linear Change of Variables -/

/-- Phase-space ellipsoid `{ z | zᵀ M z ≤ 1 }` determined by a matrix `M`. -/
def ellipsoid {n : ℕ} (M : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ) : Set (PhaseSpace n) :=
  { z | dotProduct z (M *ᵥ z) ≤ 1 }

lemma ellipsoid_def {n : ℕ} (M : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ) :
    ellipsoid M = { z | dotProduct z (M *ᵥ z) ≤ 1 } := by rfl

@[simp]
lemma mem_ellipsoid_iff {n : ℕ} (M : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ)
    (z : PhaseSpace n) :
    z ∈ ellipsoid M ↔ dotProduct z (M *ᵥ z) ≤ 1 := by rfl

private lemma continuous_dotProduct_mulVec {n : ℕ}
    (M : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ) :
    Continuous (fun z : PhaseSpace n ↦ dotProduct z (M *ᵥ z)) := by
  simp only [dotProduct, mulVec]
  fun_prop

/-- Every phase-space ellipsoid is closed in `PhaseSpace n`. -/
theorem isClosed_ellipsoid {n : ℕ} (M : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ) :
    IsClosed (ellipsoid M) :=
  isClosed_le (continuous_dotProduct_mulVec M) continuous_const

/-- Every phase-space ellipsoid is measurable in `PhaseSpace n`. -/
theorem measurableSet_ellipsoid {n : ℕ} (M : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ) :
    MeasurableSet (ellipsoid M) :=
  (isClosed_ellipsoid M).measurableSet

/-- Indicator distribution of an ellipsoid `ellipsoid M'`. -/
noncomputable def ellipsoidIndicator {n : ℕ}
    (M' : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ) : PhaseSpace n → ℝ :=
  Set.indicator (ellipsoid M') (1 : PhaseSpace n → ℝ)

lemma ellipsoidIndicator_def {n : ℕ} (M' : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ) :
    ellipsoidIndicator M' = Set.indicator (ellipsoid M') (1 : PhaseSpace n → ℝ) := by rfl

@[simp]
lemma ellipsoidIndicator_apply_of_mem {n : ℕ}
    {M' : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ} {z : PhaseSpace n}
    (hz : z ∈ ellipsoid M') :
    ellipsoidIndicator M' z = 1 := by
  rw [ellipsoidIndicator_def, Set.indicator_of_mem hz, Pi.one_apply]

@[simp]
lemma ellipsoidIndicator_apply_of_notMem {n : ℕ}
    {M' : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ} {z : PhaseSpace n}
    (hz : z ∉ ellipsoid M') :
    ellipsoidIndicator M' z = 0 := by
  rw [ellipsoidIndicator_def, Set.indicator_of_notMem hz]

/-- Homogeneous quadratic potential `ℰ(z) = zᵀ M z` centered at the origin. -/
def example3Potential {n : ℕ} (M : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ)
    (hM : M.IsSymm) : CenteredQuadraticPotential n where
  V₀ := 0
  d := 0
  V := M
  V_symm := hM

@[simp] lemma example3Potential_V₀ {n : ℕ} (M : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ)
    (hM : M.IsSymm) : (example3Potential M hM).V₀ = 0 := by rfl

@[simp] lemma example3Potential_d {n : ℕ} (M : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ)
    (hM : M.IsSymm) : (example3Potential M hM).d = 0 := by rfl

@[simp] lemma example3Potential_V {n : ℕ} (M : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ)
    (hM : M.IsSymm) : (example3Potential M hM).V = M := by rfl

lemma example3Potential_eval_def {n : ℕ} (M : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ)
    (hM : M.IsSymm) :
    (example3Potential M hM).eval = fun z ↦ dotProduct z (M *ᵥ z) := by
  ext z; simp [CenteredQuadraticPotential.eval_apply]

lemma example3Potential_eval_apply {n : ℕ} (M : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ)
    (hM : M.IsSymm) (z : PhaseSpace n) :
    (example3Potential M hM).eval z = dotProduct z (M *ᵥ z) := by
  simp [CenteredQuadraticPotential.eval_apply]

/-- Closed Euclidean unit ball `{ z | z · z ≤ 1 }` in `PhaseSpace n`. -/
def phaseSpaceClosedUnitBall (n : ℕ) : Set (PhaseSpace n) := { z | dotProduct z z ≤ 1 }

lemma phaseSpaceClosedUnitBall_def (n : ℕ) :
    phaseSpaceClosedUnitBall n = { z | dotProduct z z ≤ 1 } := by rfl

@[simp]
lemma mem_phaseSpaceClosedUnitBall_iff {n : ℕ} (z : PhaseSpace n) :
    z ∈ phaseSpaceClosedUnitBall n ↔ dotProduct z z ≤ 1 := by rfl

theorem isClosed_phaseSpaceClosedUnitBall (n : ℕ) : IsClosed (phaseSpaceClosedUnitBall n) := by
  simpa only [phaseSpaceClosedUnitBall_def, ellipsoid_def, one_mulVec] using
    isClosed_ellipsoid (1 : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ)

theorem measurableSet_phaseSpaceClosedUnitBall (n : ℕ) :
    MeasurableSet (phaseSpaceClosedUnitBall n) :=
  (isClosed_phaseSpaceClosedUnitBall n).measurableSet

private lemma isUnit_det_of_posDef {n : ℕ}
    {M : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ} (hM : M.PosDef) : IsUnit M.det :=
  isUnit_iff_ne_zero.mpr hM.det_pos.ne'

/-- For a positive-definite real matrix `M`, `CFC.sqrt M` is symmetric. -/
theorem isSymm_cfcSqrt {n : ℕ} {M : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ}
    (hM : M.PosDef) : (CFC.sqrt M).IsSymm := by
  rw [← isHermitian_iff_isSymm, CFC.sqrt_eq_rpow]
  exact (hM.rpow_posDef (1 / 2)).isHermitian

/-- For a positive-definite real matrix `M`, `CFC.sqrt M` is positive definite. -/
theorem posDef_cfcSqrt {n : ℕ} {M : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ}
    (hM : M.PosDef) : (CFC.sqrt M).PosDef := by
  rw [CFC.sqrt_eq_rpow]; exact hM.rpow_posDef (1 / 2)

/-- `CFC.sqrt M * CFC.sqrt M = M` for positive-definite `M`. -/
theorem cfcSqrt_mul_cfcSqrt {n : ℕ} {M : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ}
    (hM : M.PosDef) : CFC.sqrt M * CFC.sqrt M = M :=
  CFC.sqrt_mul_sqrt_self M hM.posSemidef.nonneg

/-- Determinant identity `(CFC.sqrt M).det = Real.sqrt M.det` for positive-definite `M`. -/
theorem det_cfcSqrt {n : ℕ} {M : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ}
    (hM : M.PosDef) : (CFC.sqrt M).det = Real.sqrt M.det := by
  rw [CFC.sqrt_eq_rpow]
  simpa [RCLike.re_to_real, Real.sqrt_eq_rpow] using hM.posSemidef.det_rpow (1 / 2 : ℝ)

private lemma inv_cfcSqrt_mul_M_mul_inv_cfcSqrt {n : ℕ}
    {M : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ} (hM : M.PosDef) :
    (CFC.sqrt M)⁻¹ * M * (CFC.sqrt M)⁻¹ = 1 := by
  let S := CFC.sqrt M; have hu := isUnit_det_of_posDef (posDef_cfcSqrt hM)
  have hSS : S * S = M := cfcSqrt_mul_cfcSqrt hM
  calc S⁻¹ * M * S⁻¹ = S⁻¹ * (S * S) * S⁻¹ := by rw [← hSS]
    _ = (S⁻¹ * S) * (S * S⁻¹) := by simp only [Matrix.mul_assoc]
    _ = 1 := by rw [Matrix.nonsing_inv_mul _ hu, Matrix.mul_nonsing_inv _ hu, Matrix.mul_one]

/-- Matrix identity `CFC.sqrt M * M⁻¹ * CFC.sqrt M = 1` for positive-definite `M`. -/
theorem cfcSqrt_mul_M_inv_mul_cfcSqrt {n : ℕ}
    {M : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ} (hM : M.PosDef) :
    CFC.sqrt M * M⁻¹ * CFC.sqrt M = 1 := by
  let S := CFC.sqrt M; have hu := isUnit_det_of_posDef (posDef_cfcSqrt hM)
  have hSS : S * S = M := cfcSqrt_mul_cfcSqrt hM
  calc S * M⁻¹ * S = S * (S * S)⁻¹ * S := by rw [← hSS]
    _ = (S * S⁻¹) * (S⁻¹ * S) := by rw [Matrix.mul_inv_rev]; simp only [Matrix.mul_assoc]
    _ = 1 := by rw [Matrix.mul_nonsing_inv _ hu, Matrix.nonsing_inv_mul _ hu, Matrix.mul_one]

/-- Image of the closed Euclidean unit ball under `(CFC.sqrt M)⁻¹` is `ellipsoid M`. -/
theorem image_inv_cfcSqrt_closedUnitBall {n : ℕ}
    {M : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ} (hM : M.PosDef) :
    (fun z : PhaseSpace n ↦ (CFC.sqrt M)⁻¹ *ᵥ z) '' phaseSpaceClosedUnitBall n =
      ellipsoid M := by
  let S := CFC.sqrt M; have hS_pd := posDef_cfcSqrt hM
  have hSinv_symm : S⁻¹.IsSymm := isHermitian_iff_isSymm.mp hS_pd.inv.isHermitian
  have huS := isUnit_det_of_posDef hS_pd
  have hquad : ∀ w : PhaseSpace n, dotProduct (S⁻¹ *ᵥ w) (M *ᵥ (S⁻¹ *ᵥ w)) = dotProduct w w :=
    fun w ↦ by
      rw [dotProduct_mulVec, vecMul_mulVec, ← dotProduct_mulVec, mulVec_mulVec, hSinv_symm.eq,
        inv_cfcSqrt_mul_M_mul_inv_cfcSqrt hM, one_mulVec]
  ext z; simp only [Set.mem_image, mem_phaseSpaceClosedUnitBall_iff, mem_ellipsoid_iff]
  refine ⟨fun ⟨w, hw, hwz⟩ ↦ by rw [← hwz]; rwa [hquad w], fun hz ↦ ?_⟩
  have hzw : S⁻¹ *ᵥ (S *ᵥ z) = z := by
    rw [mulVec_mulVec, Matrix.nonsing_inv_mul _ huS, one_mulVec]
  exact ⟨S *ᵥ z, by simpa only [← hquad (S *ᵥ z), hzw] using hz, hzw⟩

private noncomputable def mulVecMeasurableEquiv {n : ℕ}
    {T : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ} (hT : IsUnit T.det) :
    PhaseSpace n ≃ᵐ PhaseSpace n where
  toFun := (T *ᵥ ·); invFun := (T⁻¹ *ᵥ ·)
  left_inv z := by dsimp only; rw [mulVec_mulVec, Matrix.nonsing_inv_mul _ hT, one_mulVec]
  right_inv z := by dsimp only; rw [mulVec_mulVec, Matrix.mul_nonsing_inv _ hT, one_mulVec]
  measurable_toFun :=
    (LinearMap.continuous_of_finiteDimensional (Matrix.toLin' T)).measurable
  measurable_invFun :=
    (LinearMap.continuous_of_finiteDimensional (Matrix.toLin' T⁻¹)).measurable

private lemma map_mulVecMeasurableEquiv {n : ℕ}
    {T : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ} (hT : IsUnit T.det) :
    Measure.map (mulVecMeasurableEquiv hT) (volume : Measure (PhaseSpace n)) =
      ENNReal.ofReal |T.det|⁻¹ • (volume : Measure (PhaseSpace n)) := by
  change Measure.map (Matrix.toLin' T) _ = _
  rw [Real.map_matrix_volume_pi_eq_smul_volume_pi hT.ne_zero, abs_inv]

private lemma volume_image_mulVec_of_isUnit {n : ℕ}
    {T : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ} (hT : IsUnit T.det)
    {s : Set (PhaseSpace n)} (hs : MeasurableSet s) :
    volume ((fun z : PhaseSpace n ↦ T *ᵥ z) '' s) = ENNReal.ofReal |T.det| * volume s := by
  let e := mulVecMeasurableEquiv hT
  have hTinv : IsUnit T⁻¹.det := by rw [Matrix.det_nonsing_inv]; exact hT.ringInverse
  have hmap : Measure.map e.symm (volume : Measure (PhaseSpace n)) =
      ENNReal.ofReal |T.det| • (volume : Measure (PhaseSpace n)) := by
    change Measure.map (mulVecMeasurableEquiv hTinv) _ = _
    rw [map_mulVecMeasurableEquiv hTinv, Matrix.det_nonsing_inv, Ring.inverse_eq_inv,
      abs_inv, inv_inv]
  rw [show (fun z : PhaseSpace n ↦ T *ᵥ z) '' s = e.symm ⁻¹' s from
      e.image_eq_preimage_symm s,
    ← Measure.map_apply e.symm.measurable hs, hmap, smul_apply, smul_eq_mul]

private lemma integral_comp_mulVec_of_isUnit {n : ℕ}
    {T : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ} (hT : IsUnit T.det) (g : PhaseSpace n → ℝ) :
    (∫ z : PhaseSpace n, g z) = |T.det| * ∫ w : PhaseSpace n, g (T *ᵥ w) := by
  let e := mulVecMeasurableEquiv hT
  have hcomp : (∫ w : PhaseSpace n, g (T *ᵥ w)) = |T.det|⁻¹ * ∫ z : PhaseSpace n, g z := by
    change (∫ w : PhaseSpace n, g (e w)) = _
    rw [← MeasureTheory.integral_map_equiv e g, map_mulVecMeasurableEquiv hT,
      MeasureTheory.integral_smul_measure, smul_eq_mul,
      ENNReal.toReal_ofReal (inv_nonneg.mpr (abs_nonneg _))]
  rw [hcomp, ← mul_assoc, mul_inv_cancel₀ (abs_ne_zero.mpr hT.ne_zero), one_mul]

/-! ### 2. Volumes, `SL(2n)` Equivalence, and Ellipsoid Moments -/

private lemma card_phaseSpace (n : ℕ) : Fintype.card (Fin n ⊕ Fin n) = 2 * n := by
  rw [Fintype.card_sum, Fintype.card_fin, two_mul]

private lemma volume_phaseSpace_univ_zero : (volume : Measure (PhaseSpace 0)) Set.univ = 1 := by
  have hmp :=
    MeasureTheory.measurePreserving_pi_empty (fun _ : Fin 0 ⊕ Fin 0 ↦ (volume : Measure ℝ))
  have hpre : (MeasurableEquiv.ofUniqueOfUnique (PhaseSpace 0) Unit) ⁻¹' Set.univ = Set.univ :=
    rfl
  change (Measure.pi fun _ : Fin 0 ⊕ Fin 0 ↦ (volume : Measure ℝ)) Set.univ = 1
  rw [← hpre, hmp.measure_preimage MeasurableSet.univ.nullMeasurableSet,
    Measure.dirac_apply' () MeasurableSet.univ]
  simp

/-- Lebesgue volume of the closed Euclidean unit ball in `PhaseSpace n`. -/
theorem volume_phaseSpaceClosedUnitBall (n : ℕ) :
    volume (phaseSpaceClosedUnitBall n) = ENNReal.ofReal (Real.pi ^ n / (n : ℕ)!) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · rw [show phaseSpaceClosedUnitBall 0 = Set.univ by ext z; simp [phaseSpaceClosedUnitBall_def],
      volume_phaseSpace_univ_zero]
    simp
  · let E := EuclideanSpace ℝ (Fin n ⊕ Fin n)
    have hpre : (WithLp.toLp 2 : PhaseSpace n → E) ⁻¹' Metric.closedBall (0 : E) 1 =
        phaseSpaceClosedUnitBall n := by
      ext z; simp only [mem_preimage, Metric.mem_closedBall, dist_zero_right,
        mem_phaseSpaceClosedUnitBall_iff]
      have hsq : ‖WithLp.toLp 2 z‖ ^ 2 = dotProduct z z := by
        rw [EuclideanSpace.norm_sq_eq]; simp [dotProduct, sq]
      rw [← sq_le_sq₀ (norm_nonneg _) zero_le_one, one_pow, hsq]
    rw [← hpre, (PiLp.volume_preserving_toLp (Fin n ⊕ Fin n)).measure_preimage
      Metric.isClosed_closedBall.measurableSet.nullMeasurableSet]
    have hfin : Module.finrank ℝ E = 2 * n := by
      dsimp [E]; rw [finrank_euclideanSpace, card_phaseSpace]
    have _ := Module.nontrivial_of_finrank_pos (R := ℝ) (by rw [hfin]; exact Nat.mul_pos two_pos hn)
    simpa only [hfin, ENNReal.ofReal_one, one_pow, one_mul] using
      InnerProductSpace.volume_closedBall_of_dim_even hfin (0 : E) 1

/-- Real-valued volume of the closed Euclidean unit ball in `PhaseSpace n`. -/
theorem volume_real_phaseSpaceClosedUnitBall (n : ℕ) :
    volume.real (phaseSpaceClosedUnitBall n) = Real.pi ^ n / (n : ℕ)! := by
  rw [measureReal_def, volume_phaseSpaceClosedUnitBall, ENNReal.toReal_ofReal (by positivity)]

/-- Lebesgue volume of an ellipsoid `El(M)` for positive-definite `M`. -/
theorem volume_ellipsoid {n : ℕ} {M : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ}
    (hM : M.PosDef) :
    volume (ellipsoid M) = ENNReal.ofReal ((Real.sqrt M.det)⁻¹ * (Real.pi ^ n / (n : ℕ)!)) := by
  have huSinv : IsUnit (CFC.sqrt M)⁻¹.det := by
    rw [Matrix.det_nonsing_inv]; exact (isUnit_det_of_posDef (posDef_cfcSqrt hM)).ringInverse
  rw [← image_inv_cfcSqrt_closedUnitBall hM,
    volume_image_mulVec_of_isUnit huSinv (measurableSet_phaseSpaceClosedUnitBall n),
    volume_phaseSpaceClosedUnitBall, Matrix.det_nonsing_inv, Ring.inverse_eq_inv, det_cfcSqrt hM,
    abs_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _)),
    ← ENNReal.ofReal_mul (inv_nonneg.mpr (Real.sqrt_nonneg _))]

/-- Real-valued Lebesgue volume of `El(M)` for positive-definite `M`. -/
theorem volume_real_ellipsoid {n : ℕ} {M : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ}
    (hM : M.PosDef) :
    volume.real (ellipsoid M) = (Real.sqrt M.det)⁻¹ * (Real.pi ^ n / (n : ℕ)!) := by
  rw [measureReal_def, volume_ellipsoid hM, ENNReal.toReal_ofReal (by positivity)]

/-- Two positive-definite ellipsoids have the same volume iff their defining matrices have the
same determinant. -/
theorem volume_ellipsoid_eq_iff {n : ℕ} {M M' : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ}
    (hM : M.PosDef) (hM' : M'.PosDef) :
    volume (ellipsoid M) = volume (ellipsoid M') ↔ M.det = M'.det := by
  rw [volume_ellipsoid hM, volume_ellipsoid hM',
    ENNReal.ofReal_eq_ofReal_iff (by positivity) (by positivity)]
  have hc_pos : (0 : ℝ) < Real.pi ^ n / (n : ℕ)! := by positivity
  rw [mul_left_inj' hc_pos.ne', _root_.inv_inj, Real.sqrt_inj hM.det_pos.le hM'.det_pos.le]

private lemma isCompact_phaseSpaceClosedUnitBall (n : ℕ) :
    IsCompact (phaseSpaceClosedUnitBall n) := by
  have hsub : phaseSpaceClosedUnitBall n ⊆ Metric.closedBall (0 : PhaseSpace n) 1 := by
    intro z hz; rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg zero_le_one]
    intro i; have hsq : z i ^ 2 ≤ dotProduct z z := by
      simpa [dotProduct, sq] using Finset.single_le_sum (f := fun k ↦ z k * z k)
        (fun k _ ↦ mul_self_nonneg (z k)) (Finset.mem_univ i)
    exact Real.norm_eq_abs (z i) ▸ abs_le.mpr
      (abs_le_of_sq_le_sq' (by linarith [(mem_phaseSpaceClosedUnitBall_iff z).mp hz]) zero_le_one)
  exact Metric.isCompact_of_isClosed_isBounded (isClosed_phaseSpaceClosedUnitBall n)
    (Metric.isBounded_closedBall.subset hsub)

/-- Every positive-definite ellipsoid `El(M)` is compact in `PhaseSpace n`. -/
theorem isCompact_ellipsoid {n : ℕ} {M : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ}
    (hM : M.PosDef) : IsCompact (ellipsoid M) := by
  rw [← image_inv_cfcSqrt_closedUnitBall hM]
  exact (isCompact_phaseSpaceClosedUnitBall n).image
    (LinearMap.continuous_of_finiteDimensional (Matrix.toLin' (CFC.sqrt M)⁻¹))

/-- Matrix equality from equality of positive-definite ellipsoids: `El(P₁) = El(P₂) ↔ P₁ = P₂`. -/
theorem ellipsoid_eq_iff {n : ℕ} {P₁ P₂ : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ}
    (hP₁ : P₁.PosDef) (hP₂ : P₂.PosDef) : ellipsoid P₁ = ellipsoid P₂ ↔ P₁ = P₂ := by
  refine ⟨fun heq ↦ ?_, fun h ↦ by subst h; rfl⟩
  have hq_le : ∀ {A B : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ},
      A.PosDef → B.PosDef → ellipsoid A ⊆ ellipsoid B →
      ∀ v : PhaseSpace n, dotProduct v (B *ᵥ v) ≤ dotProduct v (A *ᵥ v) :=
    fun {A B} hA hB hAB v ↦ by
    by_cases hv : v = 0
    · subst hv; simp
    · have hpos : 0 < dotProduct v (A *ᵥ v) := by simpa using hA.re_dotProduct_pos hv
      let t := (Real.sqrt (dotProduct v (A *ᵥ v)))⁻¹
      have ht_sq : t ^ 2 * dotProduct v (A *ᵥ v) = 1 := by
        dsimp [t]; rw [inv_pow, Real.sq_sqrt hpos.le, inv_mul_cancel₀ hpos.ne']
      have hmemB : t ^ 2 * dotProduct v (B *ᵥ v) ≤ 1 := by
        simpa [mulVec_smul, dotProduct_smul, smul_dotProduct, smul_eq_mul, ← mul_assoc, ← sq]
          using hAB (show t • v ∈ ellipsoid A by
            rw [mem_ellipsoid_iff, mulVec_smul, dotProduct_smul, smul_dotProduct, smul_eq_mul,
              smul_eq_mul, ← mul_assoc, ← sq, ht_sq])
      have ht2 : 0 < t ^ 2 := sq_pos_of_pos (inv_pos.mpr (Real.sqrt_pos.mpr hpos))
      calc dotProduct v (B *ᵥ v) = (t ^ 2)⁻¹ * (t ^ 2 * dotProduct v (B *ᵥ v)) := by
              rw [← mul_assoc, inv_mul_cancel₀ ht2.ne', one_mul]
        _ ≤ (t ^ 2)⁻¹ * (t ^ 2 * dotProduct v (A *ᵥ v)) := by nlinarith [inv_nonneg.mpr ht2.le]
        _ = dotProduct v (A *ᵥ v) := by rw [← mul_assoc, inv_mul_cancel₀ ht2.ne', one_mul]
  have hq : ∀ v, dotProduct v (P₁ *ᵥ v) = dotProduct v (P₂ *ᵥ v) := fun v ↦
    le_antisymm (hq_le hP₂ hP₁ heq.superset v) (hq_le hP₁ hP₂ heq.subset v)
  have hexp : ∀ {P : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ}, P.IsSymm → ∀ i j,
      dotProduct (Pi.single i 1 + Pi.single j 1) (P *ᵥ (Pi.single i 1 + Pi.single j 1)) =
        P i i + P j j + 2 * P i j := fun {P} hP i j ↦ by
    have hPij : P j i = P i j := by
      simpa [transpose_apply] using congrFun (congrFun hP.eq i) j
    rw [mulVec_add, dotProduct_add, add_dotProduct, add_dotProduct]
    simp only [mulVec_single, MulOpposite.op_one, one_smul, single_dotProduct, one_mul, col_apply,
      hPij]
    ring
  ext i j; have hdiag : ∀ k, P₁ k k = P₂ k k := fun k ↦ by
    simpa [mulVec_single, single_dotProduct, col_apply] using hq (Pi.single k 1)
  have hsum := hq (Pi.single i 1 + Pi.single j 1)
  rw [hexp (isHermitian_iff_isSymm.mp hP₁.isHermitian),
    hexp (isHermitian_iff_isSymm.mp hP₂.isHermitian), hdiag i, hdiag j] at hsum
  linarith

/-- Characterization of linear maps between positive-definite ellipsoids: for invertible `T`,
`T '' El(M') = El(M) ↔ Tᵀ * M * T = M'`. -/
theorem image_mulVec_ellipsoid_eq_iff {n : ℕ}
    {M M' T : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ}
    (hM : M.PosDef) (hM' : M'.PosDef) (hT : IsUnit T.det) :
    (fun z : PhaseSpace n ↦ T *ᵥ z) '' ellipsoid M' = ellipsoid M ↔ Tᵀ * M * T = M' := by
  have hinj : Function.Injective T⁻¹.mulVec := fun u v huv ↦ by
    simpa only [mulVec_mulVec, Matrix.mul_nonsing_inv _ hT, one_mulVec] using
      congrArg (T *ᵥ ·) huv
  have hP_pd : (T⁻¹ᵀ * M' * T⁻¹).PosDef := by
    simpa only [conjTranspose_eq_transpose_of_trivial] using hM'.conjTranspose_mul_mul_same hinj
  have hTTinv : Tᵀ * (T⁻¹ᵀ * M' * T⁻¹) * T = M' := by
    calc Tᵀ * (T⁻¹ᵀ * M' * T⁻¹) * T = (Tᵀ * T⁻¹ᵀ) * M' * (T⁻¹ * T) := by
          simp only [Matrix.mul_assoc]
      _ = (T⁻¹ * T)ᵀ * M' * (T⁻¹ * T) := by rw [← transpose_mul]
      _ = M' := by rw [Matrix.nonsing_inv_mul _ hT, transpose_one, Matrix.one_mul, Matrix.mul_one]
  have hleft : ∀ (A : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ) (u v : PhaseSpace n),
      dotProduct (A *ᵥ u) v = dotProduct u (Aᵀ *ᵥ v) := fun A u v ↦ by
    rw [dotProduct_mulVec, vecMul_transpose]
  have himg : (fun z : PhaseSpace n ↦ T *ᵥ z) '' ellipsoid M' =
      ellipsoid (T⁻¹ᵀ * M' * T⁻¹) := by
    ext w; simp only [Set.mem_image, mem_ellipsoid_iff]
    refine ⟨fun ⟨z, hz, hw⟩ ↦ ?_, fun hw ↦ ⟨T⁻¹ *ᵥ w, ?_, ?_⟩⟩
    · have hquad : dotProduct (T *ᵥ z) ((T⁻¹ᵀ * M' * T⁻¹) *ᵥ (T *ᵥ z)) =
          dotProduct z (M' *ᵥ z) := by
        rw [hleft, mulVec_mulVec, mulVec_mulVec, Matrix.mul_assoc]; congr 2
        simpa only [Matrix.mul_assoc] using hTTinv
      rwa [← hw, hquad]
    · rwa [hleft, mulVec_mulVec, mulVec_mulVec]
    · rw [mulVec_mulVec, Matrix.mul_nonsing_inv _ hT, one_mulVec]
  rw [himg, ellipsoid_eq_iff hP_pd hM]
  refine ⟨fun heq ↦ by rw [← heq, hTTinv], fun heq ↦ ?_⟩
  calc T⁻¹ᵀ * M' * T⁻¹ = (T⁻¹ᵀ * Tᵀ) * M * (T * T⁻¹) := by
        rw [← heq]; simp only [Matrix.mul_assoc]
    _ = (T * T⁻¹)ᵀ * M * (T * T⁻¹) := by rw [← transpose_mul]
    _ = M := by rw [Matrix.mul_nonsing_inv _ hT, transpose_one, Matrix.one_mul, Matrix.mul_one]

/-- When `det M = det M'`, there exists `A ∈ SL(2n)` mapping `El(M')` onto `El(M)`. -/
theorem exists_specialLinear_map_ellipsoid {n : ℕ}
    {M M' : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ}
    (hM : M.PosDef) (hM' : M'.PosDef) (hdet : M.det = M'.det) :
    ∃ A : Matrix.SpecialLinearGroup (Fin n ⊕ Fin n) ℝ,
      (fun z : PhaseSpace n ↦ A.1 *ᵥ z) '' ellipsoid M' = ellipsoid M := by
  let S := CFC.sqrt M; let S' := CFC.sqrt M'
  have hAdet : (S⁻¹ * S').det = 1 := by
    rw [det_mul, Matrix.det_nonsing_inv, Ring.inverse_eq_inv, det_cfcSqrt hM, det_cfcSqrt hM',
      hdet, inv_mul_cancel₀ (det_cfcSqrt hM' ▸ (posDef_cfcSqrt hM').det_pos.ne')]
  refine ⟨⟨S⁻¹ * S', hAdet⟩, ?_⟩
  rw [image_mulVec_ellipsoid_eq_iff hM hM' (by simp [hAdet])]
  change (S⁻¹ * S')ᵀ * M * (S⁻¹ * S') = M'
  have hS'symm : S'ᵀ = S' := (isSymm_cfcSqrt hM').eq
  have hSinv_symm : S⁻¹ᵀ = S⁻¹ :=
    (isHermitian_iff_isSymm.mp (posDef_cfcSqrt hM).inv.isHermitian).eq
  rw [transpose_mul, hS'symm, hSinv_symm]
  calc S' * S⁻¹ * M * (S⁻¹ * S') = S' * (S⁻¹ * M * S⁻¹) * S' := by simp only [Matrix.mul_assoc]
    _ = M' := by rw [inv_cfcSqrt_mul_M_mul_inv_cfcSqrt hM, Matrix.mul_one, cfcSqrt_mul_cfcSqrt hM']

/-! ### 3. Integrability, Moments, and Coordinate Integrals on the Unit Ball -/

theorem integrable_ellipsoidIndicator {n : ℕ}
    {M' : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ} (hM' : M'.PosDef) :
    Integrable (ellipsoidIndicator M') :=
  (integrableOn_const (C := (1 : ℝ))
    (isCompact_ellipsoid hM').measure_lt_top.ne).integrable_indicator (measurableSet_ellipsoid M')

private lemma mul_ellipsoidIndicator_eq_indicator {n : ℕ}
    (M' : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ) (f : PhaseSpace n → PhaseSpace n)
    (g : PhaseSpace n → ℝ) (S : Set (PhaseSpace n)) (hS : ∀ z, z ∈ S ↔ f z ∈ ellipsoid M') :
    (fun z ↦ g z * ellipsoidIndicator M' (f z)) = Set.indicator S g := by
  classical
  ext z
  by_cases hz : z ∈ S
  · rw [Set.indicator_of_mem hz, ellipsoidIndicator_apply_of_mem ((hS z).mp hz), mul_one]
  · rw [Set.indicator_of_notMem hz, ellipsoidIndicator_apply_of_notMem (mt (hS z).mpr hz),
      mul_zero]

theorem integrable_coord_mul_ellipsoidIndicator {n : ℕ}
    {M' : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ} (hM' : M'.PosDef) (i : Fin n ⊕ Fin n) :
    Integrable (fun z : PhaseSpace n ↦ z i * ellipsoidIndicator M' z) := by
  rw [mul_ellipsoidIndicator_eq_indicator M' (fun z ↦ z) (fun z ↦ z i) (ellipsoid M')
    (fun _ ↦ Iff.rfl)]
  exact ((continuous_apply i).continuousOn.integrableOn_compact
    (isCompact_ellipsoid hM')).integrable_indicator (measurableSet_ellipsoid M')

theorem integrable_coord_mul_coord_mul_ellipsoidIndicator {n : ℕ}
    {M' : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ} (hM' : M'.PosDef)
    (i j : Fin n ⊕ Fin n) :
    Integrable (fun z : PhaseSpace n ↦
      z i * z j * ellipsoidIndicator M' (z + centerOfMass (ellipsoidIndicator M'))) := by
  let c := centerOfMass (ellipsoidIndicator M')
  let S := (fun z : PhaseSpace n ↦ z - c) '' ellipsoid M'
  have hs : IsCompact S := (isCompact_ellipsoid hM').image (continuous_id.sub continuous_const)
  rw [mul_ellipsoidIndicator_eq_indicator M' (· + c) (fun z ↦ z i * z j) S fun z ↦
    ⟨fun ⟨w, hw, h⟩ ↦ by rwa [← h, sub_add_cancel], fun h ↦ ⟨z + c, h, add_sub_cancel_right z c⟩⟩]
  exact (((continuous_apply i).mul (continuous_apply j)).continuousOn.integrableOn_compact
    hs).integrable_indicator hs.isClosed.measurableSet

theorem integrable_quadForm_mul_ellipsoidIndicator {n : ℕ}
    {M M' : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ} (hM : M.IsSymm) (hM' : M'.PosDef)
    (A : Matrix.SpecialLinearGroup (Fin n ⊕ Fin n) ℝ) (b : PhaseSpace n) :
    Integrable (fun z : PhaseSpace n ↦
      (example3Potential M hM).eval z *
        linearTransformDist (A : Matrix _ _ ℝ) b (ellipsoidIndicator M') z) := by
  let Amat : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ := A
  have huA : IsUnit Amat.det := by simp [Amat, A.2]
  let S := (fun w : PhaseSpace n ↦ Amat *ᵥ (w - b)) '' ellipsoid M'
  have hs : IsCompact S := (isCompact_ellipsoid hM').image
    ((LinearMap.continuous_of_finiteDimensional (Matrix.toLin' Amat)).comp
      (continuous_id.sub continuous_const))
  change Integrable (fun z : PhaseSpace n ↦
    (example3Potential M hM).eval z * linearTransformDist Amat b (ellipsoidIndicator M') z)
  simp_rw [linearTransformDist_apply]
  rw [mul_ellipsoidIndicator_eq_indicator M' (fun z ↦ Amat⁻¹ *ᵥ z + b)
    (example3Potential M hM).eval S fun z ↦
      ⟨fun ⟨w, hw, hwz⟩ ↦ by
        rwa [← hwz, mulVec_mulVec, Matrix.nonsing_inv_mul _ huA, one_mulVec, sub_add_cancel],
      fun hz ↦ ⟨Amat⁻¹ *ᵥ z + b, hz, by
        dsimp only; rw [add_sub_cancel_right, mulVec_mulVec, Matrix.mul_nonsing_inv _ huA,
          one_mulVec]⟩⟩]
  exact ((continuous_dotProduct_mulVec M |>.congr fun z ↦
    (example3Potential_eval_apply M hM z).symm).continuousOn.integrableOn_compact
    hs).integrable_indicator hs.isClosed.measurableSet

/-- Particle number of `ellipsoidIndicator M'` equals `volume.real (ellipsoid M')`. -/
theorem particleNumber_ellipsoidIndicator {n : ℕ}
    (M' : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ) :
    particleNumber (ellipsoidIndicator M') = volume.real (ellipsoid M') := by
  rw [particleNumber_def, ellipsoidIndicator_def,
    MeasureTheory.integral_indicator_one (measurableSet_ellipsoid M')]

/-- Positive-definite ellipsoids have strictly positive particle number. -/
theorem particleNumber_ellipsoidIndicator_pos {n : ℕ}
    {M' : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ} (hM' : M'.PosDef) :
    0 < particleNumber (ellipsoidIndicator M') := by
  rw [particleNumber_ellipsoidIndicator, volume_real_ellipsoid hM']
  have _ := hM'.det_pos; positivity

/-- Center of mass of `ellipsoidIndicator M'` vanishes by central symmetry `z ↦ -z`. -/
theorem centerOfMass_ellipsoidIndicator {n : ℕ}
    (M' : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ) :
    centerOfMass (ellipsoidIndicator M') = 0 := by
  classical
  ext i; rw [centerOfMass_apply, Pi.zero_apply]
  have hneg : (∫ z : PhaseSpace n, z i * ellipsoidIndicator M' z) =
      -∫ z : PhaseSpace n, z i * ellipsoidIndicator M' z := by
    conv_lhs => rw [← MeasureTheory.integral_neg_eq_self _ (volume : Measure (PhaseSpace n))]
    rw [← integral_neg]
    refine integral_congr_ae (Filter.Eventually.of_forall fun z ↦ ?_)
    dsimp only
    have hsymm : -z ∈ ellipsoid M' ↔ z ∈ ellipsoid M' := by
      simp [mem_ellipsoid_iff, mulVec_neg, dotProduct_neg, neg_dotProduct]
    by_cases hz : z ∈ ellipsoid M'
    · rw [Pi.neg_apply, neg_mul, ellipsoidIndicator_apply_of_mem (hsymm.mpr hz),
        ellipsoidIndicator_apply_of_mem hz]
    · rw [Pi.neg_apply, neg_mul, ellipsoidIndicator_apply_of_notMem (mt hsymm.mp hz),
        ellipsoidIndicator_apply_of_notMem hz, mul_zero, neg_zero]
  rw [show (∫ z : PhaseSpace n, z i * ellipsoidIndicator M' z) = 0 by linarith, mul_zero]

private lemma integral_closedUnitBall_coord_mul_ne {n : ℕ} {i j : Fin n ⊕ Fin n} (hij : i ≠ j) :
    (∫ z in phaseSpaceClosedUnitBall n, z i * z j) = 0 := by
  classical
  let D : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ :=
    diagonal (Function.update (1 : Fin n ⊕ Fin n → ℝ) i (-1))
  have hD_det : |D.det| = 1 := by
    dsimp [D]; rw [det_diagonal, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i),
      Finset.prod_eq_one fun k hk ↦ by simp [(Finset.mem_erase.mp hk).1]]
    simp
  have hD_mul : ∀ z : PhaseSpace n, D *ᵥ z = fun k ↦ if k = i then -z i else z k := fun z ↦ by
    ext k; by_cases hki : k = i <;> simp [D, mulVec_diagonal, hki]
  have hD_ball : ∀ z : PhaseSpace n, D *ᵥ z ∈ phaseSpaceClosedUnitBall n ↔
      z ∈ phaseSpaceClosedUnitBall n := fun z ↦ by
    simp only [mem_phaseSpaceClosedUnitBall_iff, dotProduct]
    refine iff_of_eq (congrArg (· ≤ 1) (Finset.sum_congr rfl fun k _ ↦ ?_))
    rw [hD_mul z]; by_cases hki : k = i <;> simp [hki]
  have hint_eq : (∫ z in phaseSpaceClosedUnitBall n, z i * z j) =
      -∫ z in phaseSpaceClosedUnitBall n, z i * z j := by
    rw [← MeasureTheory.integral_indicator (measurableSet_phaseSpaceClosedUnitBall n)]
    conv_lhs => rw [← integral_comp_mulVec_of_abs_det_eq_one hD_det]
    rw [← integral_neg]
    refine integral_congr_ae (Filter.Eventually.of_forall fun z ↦ ?_)
    dsimp only; rw [Set.indicator_apply, Set.indicator_apply, hD_ball, hD_mul]
    simp only [hij.symm, ↓reduceIte]; split_ifs <;> ring
  linarith

private lemma integral_closedUnitBall_coord_sq_eq {n : ℕ} (i k : Fin n ⊕ Fin n) :
    (∫ z in phaseSpaceClosedUnitBall n, z i ^ 2) =
      ∫ z in phaseSpaceClosedUnitBall n, z k ^ 2 := by
  classical
  let σ : (Fin n ⊕ Fin n) ≃ (Fin n ⊕ Fin n) := Equiv.swap i k
  let e : PhaseSpace n ≃ᵐ PhaseSpace n := MeasurableEquiv.piCongrLeft (fun _ ↦ ℝ) σ
  have hmp := MeasureTheory.volume_measurePreserving_piCongrLeft (fun _ ↦ ℝ) σ
  have he_apply : ∀ (z : PhaseSpace n) m, e z m = z (σ.symm m) := fun z m ↦ by
    simp [e, MeasurableEquiv.piCongrLeft, Equiv.piCongrLeft]
  have he_ball : ∀ z : PhaseSpace n,
      e z ∈ phaseSpaceClosedUnitBall n ↔ z ∈ phaseSpaceClosedUnitBall n := fun z ↦ by
    simp only [mem_phaseSpaceClosedUnitBall_iff, dotProduct]
    simp_rw [he_apply]; rw [σ.symm.sum_comp (fun m ↦ z m * z m)]
  rw [← MeasureTheory.integral_indicator (measurableSet_phaseSpaceClosedUnitBall n),
    ← MeasureTheory.integral_indicator (measurableSet_phaseSpaceClosedUnitBall n),
    ← hmp.integral_comp' (Set.indicator (phaseSpaceClosedUnitBall n)
      (fun z : PhaseSpace n ↦ z k ^ 2))]
  refine integral_congr_ae (Filter.Eventually.of_forall fun z ↦ ?_)
  dsimp only; rw [Set.indicator_apply, Set.indicator_apply, he_ball, he_apply]
  dsimp only [σ]; rw [Equiv.symm_swap, Equiv.swap_apply_right]

private lemma integral_closedUnitBall_dotProduct {n : ℕ} [NeZero n] :
    (∫ z in phaseSpaceClosedUnitBall n, dotProduct z z) =
      (2 * n : ℝ) * volume.real (phaseSpaceClosedUnitBall n) / (2 * n + 2 : ℝ) := by
  classical
  let E := EuclideanSpace ℝ (Fin n ⊕ Fin n)
  let e := MeasurableEquiv.toLp 2 (Fin n ⊕ Fin n → ℝ)
  have hmp : MeasurePreserving e :=
    (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin n ⊕ Fin n)).symm
  have hfin : Module.finrank ℝ E = 2 * n := by
    dsimp [E]; rw [finrank_euclideanSpace, card_phaseSpace]
  have hnorm : ∀ z : PhaseSpace n, dotProduct z z = ‖e z‖ ^ 2 := fun z ↦ by
    simp only [e, MeasurableEquiv.toLp_apply]; rw [EuclideanSpace.norm_sq_eq]; simp [dotProduct, sq]
  have hstep1 : (∫ z in phaseSpaceClosedUnitBall n, dotProduct z z) =
      ∫ x : E, Set.indicator (Set.Iic (1 : ℝ)) (fun r ↦ r ^ 2) ‖x‖ := by
    rw [← MeasureTheory.integral_indicator (measurableSet_phaseSpaceClosedUnitBall n)]
    have heq : (fun z : PhaseSpace n ↦
        Set.indicator (phaseSpaceClosedUnitBall n) (fun w ↦ dotProduct w w) z) =
        fun z ↦ Set.indicator (Set.Iic (1 : ℝ)) (fun r ↦ r ^ 2) ‖e z‖ := by
      ext z; have hmem : ‖e z‖ ∈ Set.Iic (1 : ℝ) ↔ z ∈ phaseSpaceClosedUnitBall n := by
        rw [Set.mem_Iic, mem_phaseSpaceClosedUnitBall_iff, hnorm z,
          ← sq_le_sq₀ (norm_nonneg _) zero_le_one, one_pow]
      by_cases hz : z ∈ phaseSpaceClosedUnitBall n
      · rw [Set.indicator_of_mem hz, Set.indicator_of_mem (hmem.mpr hz), hnorm]
      · rw [Set.indicator_of_notMem hz, Set.indicator_of_notMem (mt hmem.mp hz)]
    rw [heq]
    exact hmp.integral_comp' (fun x : E ↦ Set.indicator (Set.Iic (1 : ℝ)) (fun r ↦ r ^ 2) ‖x‖)
  rw [hstep1, MeasureTheory.integral_fun_norm_addHaar]
  have hvol1 :
      volume.real (Metric.ball (0 : E) 1) = volume.real (phaseSpaceClosedUnitBall n) := by
    have _ := Module.nontrivial_of_finrank_pos (R := ℝ)
      (by rw [hfin]; exact Nat.mul_pos two_pos (NeZero.pos n))
    have hpi : (0 : ℝ) ≤ Real.pi ^ n / (n : ℕ)! := by positivity
    rw [measureReal_def, InnerProductSpace.volume_ball_of_dim_even hfin (0 : E) 1,
      volume_real_phaseSpaceClosedUnitBall]
    simp [ENNReal.toReal_ofReal hpi]
  have hrad : (∫ y in Set.Ioi (0 : ℝ),
      y ^ (Module.finrank ℝ E - 1) • Set.indicator (Set.Iic (1 : ℝ)) (fun r ↦ r ^ 2) y) =
      (2 * n + 2 : ℝ)⁻¹ := by
    have hcongr : Set.EqOn
        (fun y : ℝ ↦
          y ^ (Module.finrank ℝ E - 1) • Set.indicator (Set.Iic (1 : ℝ)) (fun r ↦ r ^ 2) y)
        (Set.indicator (Set.Iic (1 : ℝ)) (fun y : ℝ ↦ y ^ (2 * n + 1))) (Set.Ioi 0) :=
      fun y _ ↦ by
      dsimp only; by_cases hy : y ≤ 1
      · rw [Set.indicator_of_mem hy, Set.indicator_of_mem hy, smul_eq_mul, ← pow_add, hfin,
          show 2 * n - 1 + 2 = 2 * n + 1 by have := NeZero.pos n; omega]
      · have hy_not : y ∉ Set.Iic (1 : ℝ) := hy
        rw [Set.indicator_of_notMem hy_not, Set.indicator_of_notMem hy_not, smul_zero]
    rw [MeasureTheory.setIntegral_congr_fun measurableSet_Ioi hcongr,
      MeasureTheory.setIntegral_indicator measurableSet_Iic]
    change (∫ y in Set.Ioc (0 : ℝ) 1, y ^ (2 * n + 1)) = (2 * n + 2 : ℝ)⁻¹
    rw [← intervalIntegral.integral_of_le zero_le_one, integral_pow]; push_cast; norm_num; ring
  rw [hvol1, hrad, hfin, nsmul_eq_mul, smul_eq_mul]; push_cast; ring

private lemma integral_closedUnitBall_coord_mul {n : ℕ} [NeZero n] (i j : Fin n ⊕ Fin n) :
    (∫ z in phaseSpaceClosedUnitBall n, z i * z j) =
      (if i = j then 1 else 0) *
        (volume.real (phaseSpaceClosedUnitBall n) / (2 * n + 2 : ℝ)) := by
  by_cases hij : i = j
  · subst hij; simp only [ite_true, one_mul]
    have hsum_eq : (∑ _k : Fin n ⊕ Fin n, ∫ z in phaseSpaceClosedUnitBall n, z i ^ 2) =
        ∫ z in phaseSpaceClosedUnitBall n, dotProduct z z := by
      rw [Finset.sum_congr rfl fun k _ ↦ integral_closedUnitBall_coord_sq_eq i k,
        ← MeasureTheory.integral_finsetSum (s := Finset.univ)
          (f := fun k (z : PhaseSpace n) ↦ z k ^ 2) fun k _ ↦
          ((continuous_apply k).pow 2).continuousOn.integrableOn_compact
            (isCompact_phaseSpaceClosedUnitBall n)]
      exact setIntegral_congr_fun (measurableSet_phaseSpaceClosedUnitBall n)
        fun z _ ↦ by simp [dotProduct, sq]
    have hcard : (∑ _k : Fin n ⊕ Fin n, ∫ z in phaseSpaceClosedUnitBall n, z i ^ 2) =
        (2 * n : ℝ) * ∫ z in phaseSpaceClosedUnitBall n, z i ^ 2 := by
      rw [Finset.sum_const, Finset.card_univ, card_phaseSpace, nsmul_eq_mul]; push_cast; rfl
    have h2n_ne : (2 * n : ℝ) ≠ 0 := by have := NeZero.pos n; positivity
    have heq : (2 * n : ℝ) * ∫ z in phaseSpaceClosedUnitBall n, z i ^ 2 =
        (2 * n : ℝ) * (volume.real (phaseSpaceClosedUnitBall n) / (2 * n + 2 : ℝ)) := by
      rw [← hcard, hsum_eq, integral_closedUnitBall_dotProduct]; ring
    simpa only [sq] using mul_left_cancel₀ h2n_ne heq
  · simp [hij, integral_closedUnitBall_coord_mul_ne hij]

/-- Covariance matrix of `ellipsoidIndicator M'` (`n ≠ 0`):
`covarianceMatrix (ellipsoidIndicator M') = (volume.real (ellipsoid M') / (2n + 2)) • M'⁻¹`. -/
theorem covarianceMatrix_ellipsoidIndicator {n : ℕ} [NeZero n]
    {M' : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ} (hM' : M'.PosDef) :
    covarianceMatrix (ellipsoidIndicator M') =
      (volume.real (ellipsoid M') / (2 * n + 2 : ℝ)) • M'⁻¹ := by
  let S' := CFC.sqrt M'; have hS'_pd := posDef_cfcSqrt hM'
  have hS'inv_symm : S'⁻¹.IsSymm := isHermitian_iff_isSymm.mp hS'_pd.inv.isHermitian
  have huS'inv : IsUnit S'⁻¹.det := by
    rw [Matrix.det_nonsing_inv]; exact (isUnit_det_of_posDef hS'_pd).ringInverse
  have hpre : ∀ w : PhaseSpace n, S'⁻¹ *ᵥ w ∈ ellipsoid M' ↔ w ∈ phaseSpaceClosedUnitBall n :=
    fun w ↦ by
      rw [mem_ellipsoid_iff, dotProduct_mulVec, vecMul_mulVec, ← dotProduct_mulVec, mulVec_mulVec,
        hS'inv_symm.eq, inv_cfcSqrt_mul_M_mul_inv_cfcSqrt hM', one_mulVec,
        mem_phaseSpaceClosedUnitBall_iff]
  have hint_ij (i j : Fin n ⊕ Fin n) :
      (∫ z : PhaseSpace n, z i * z j * ellipsoidIndicator M' z) =
        (volume.real (ellipsoid M') / (2 * n + 2 : ℝ)) * (S'⁻¹ * S'⁻¹) i j := by
    rw [integral_comp_mulVec_of_isUnit huS'inv, Matrix.det_nonsing_inv, Ring.inverse_eq_inv,
      det_cfcSqrt hM', abs_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _))]
    have hcongr : (∫ w : PhaseSpace n,
        (S'⁻¹ *ᵥ w) i * (S'⁻¹ *ᵥ w) j * ellipsoidIndicator M' (S'⁻¹ *ᵥ w)) =
        ∫ w in phaseSpaceClosedUnitBall n, (S'⁻¹ *ᵥ w) i * (S'⁻¹ *ᵥ w) j := by
      rw [← MeasureTheory.integral_indicator (measurableSet_phaseSpaceClosedUnitBall n),
        mul_ellipsoidIndicator_eq_indicator M' (S'⁻¹ *ᵥ ·) _ _ fun w ↦ (hpre w).symm]
    have hexp : (fun w : PhaseSpace n ↦ (S'⁻¹ *ᵥ w) i * (S'⁻¹ *ᵥ w) j) =
        fun w ↦ ∑ k, ∑ l, S'⁻¹ i k * S'⁻¹ j l * (w k * w l) := by
      ext w; change (∑ k, S'⁻¹ i k * w k) * (∑ l, S'⁻¹ j l * w l) = _
      simp_rw [Finset.sum_mul, Finset.mul_sum]
      exact Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun l _ ↦ by ring
    have hint_unit : ∀ k l : Fin n ⊕ Fin n,
        IntegrableOn (fun w : PhaseSpace n ↦ S'⁻¹ i k * S'⁻¹ j l * (w k * w l))
          (phaseSpaceClosedUnitBall n) volume := fun k l ↦
      (continuous_const.mul ((continuous_apply k).mul
        (continuous_apply l))).continuousOn.integrableOn_compact
        (isCompact_phaseSpaceClosedUnitBall n)
    rw [hcongr, hexp, MeasureTheory.integral_finsetSum _ fun k _ ↦
      integrable_finsetSum Finset.univ fun l _ ↦ hint_unit k l]
    have hsum_inner :
        (∑ k : Fin n ⊕ Fin n, ∫ w in phaseSpaceClosedUnitBall n,
          ∑ l : Fin n ⊕ Fin n, S'⁻¹ i k * S'⁻¹ j l * (w k * w l)) =
        ∑ k : Fin n ⊕ Fin n, ∑ l : Fin n ⊕ Fin n,
          (S'⁻¹ i k * S'⁻¹ j l) * ∫ w in phaseSpaceClosedUnitBall n, w k * w l :=
      Finset.sum_congr rfl fun k _ ↦ by
        rw [MeasureTheory.integral_finsetSum _ fun l _ ↦ hint_unit k l]
        exact Finset.sum_congr rfl fun l _ ↦ integral_const_mul _ _
    rw [hsum_inner]
    simp only [integral_closedUnitBall_coord_mul, mul_ite, mul_zero, ite_mul, zero_mul,
      Finset.sum_ite_eq, Finset.mem_univ, ite_true, one_mul, ← Finset.sum_mul]
    rw [Matrix.mul_apply, show (∑ k, S'⁻¹ i k * S'⁻¹ k j) = ∑ k, S'⁻¹ i k * S'⁻¹ j k from
      Finset.sum_congr rfl fun k _ ↦ by
        rw [show S'⁻¹ k j = S'⁻¹ j k from by
          simpa [transpose_apply] using congrFun (congrFun hS'inv_symm.eq j) k]]
    rw [volume_real_phaseSpaceClosedUnitBall, volume_real_ellipsoid hM']; ring
  ext i j
  simp only [Matrix.smul_apply, smul_eq_mul, covarianceMatrix_apply,
    centerOfMass_ellipsoidIndicator, add_zero, hint_ij i j,
    show S'⁻¹ * S'⁻¹ = M'⁻¹ from by rw [← cfcSqrt_mul_cfcSqrt hM', Matrix.mul_inv_rev]]

/-! ### 4. Nonlinear vs Linear Gardner Energy and Ellipsoid Symplectic Equivalence -/

private lemma linearTransformDist_zero_ellipsoidIndicator_eq {n : ℕ}
    {M M' T : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ} (hT : IsUnit T.det)
    (himg : (fun z : PhaseSpace n ↦ T *ᵥ z) '' ellipsoid M' = ellipsoid M) :
    linearTransformDist T 0 (ellipsoidIndicator M') = ellipsoidIndicator M := by
  classical
  ext z
  have hmem : T⁻¹ *ᵥ z ∈ ellipsoid M' ↔ z ∈ ellipsoid M := by
    rw [← himg]; simp only [Set.mem_image]
    exact ⟨fun hz ↦ ⟨T⁻¹ *ᵥ z, hz, by rw [mulVec_mulVec, Matrix.mul_nonsing_inv _ hT, one_mulVec]⟩,
      fun ⟨w, hw, hwz⟩ ↦ by rwa [← hwz, mulVec_mulVec, Matrix.nonsing_inv_mul _ hT, one_mulVec]⟩
  rw [linearTransformDist_apply, add_zero]
  by_cases hz : z ∈ ellipsoid M
  · rw [ellipsoidIndicator_apply_of_mem (hmem.mpr hz), ellipsoidIndicator_apply_of_mem hz]
  · rw [ellipsoidIndicator_apply_of_notMem (mt hmem.mp hz), ellipsoidIndicator_apply_of_notMem hz]

private lemma example3_potential_bddBelow {n : ℕ}
    {M : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ} (hM : M.PosDef) :
    BddBelow
      (Set.range (example3Potential M (isHermitian_iff_isSymm.mp hM.isHermitian)).eval) :=
  ⟨0, by rintro _ ⟨z, rfl⟩; rw [example3Potential_eval_apply]
         exact hM.posSemidef.dotProduct_mulVec_nonneg z⟩

private lemma distributionEnergy_example3_nonneg {n : ℕ}
    {M : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ} (hM : M.PosDef) (f : PhaseSpace n → ℝ)
    (hf : ∀ z, 0 ≤ f z) :
    0 ≤ distributionEnergy
      (example3Potential M (isHermitian_iff_isSymm.mp hM.isHermitian)).eval f := by
  rw [distributionEnergy_def]
  exact integral_nonneg fun z ↦ mul_nonneg
    (by rw [example3Potential_eval_apply]; exact hM.posSemidef.dotProduct_mulVec_nonneg z) (hf z)

private lemma distributionEnergy_example3_linearTransformDist_nonneg {n : ℕ}
    {M M' : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ} (hM : M.PosDef)
    (A : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ) (b : PhaseSpace n) :
    0 ≤ distributionEnergy
      (example3Potential M (isHermitian_iff_isSymm.mp hM.isHermitian)).eval
      (linearTransformDist A b (ellipsoidIndicator M')) :=
  distributionEnergy_example3_nonneg hM _ fun z ↦ by
    rw [linearTransformDist_apply, ellipsoidIndicator_def]
    exact Set.indicator_nonneg (fun _ _ ↦ zero_le_one) _

private lemma bathtub_setup {n : ℕ} {M M' : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ}
    (hM : M.PosDef) (hM' : M'.PosDef) (hdet : M.det = M'.det) (ϕ : MeasurePreservingEquiv n)
    (hint : Integrable (fun z : PhaseSpace n ↦
      (example3Potential M (isHermitian_iff_isSymm.mp hM.isHermitian)).eval z *
        ellipsoidIndicator M' (ϕ.1.symm z))) :
    let hMs := isHermitian_iff_isSymm.mp hM.isHermitian
    let ℰ := (example3Potential M hMs).eval
    let E := ellipsoid M; let T := ϕ.1 '' ellipsoid M'
    MeasurableSet (T \ E) ∧ MeasurableSet (E \ T) ∧ volume (T \ E) = volume (E \ T) ∧
      IntegrableOn (fun z ↦ ℰ z - 1) (T \ E) volume ∧
      IntegrableOn (fun z ↦ 1 - ℰ z) (E \ T) volume ∧
      (distributionEnergy ℰ (fun z ↦ ellipsoidIndicator M' (ϕ.1.symm z)) -
          distributionEnergy ℰ (ellipsoidIndicator M) =
        (∫ z in T \ E, (ℰ z - 1)) + (∫ z in E \ T, (1 - ℰ z))) := by
  intro hMs ℰ E T
  have hE_meas := measurableSet_ellipsoid M
  have hT_eq : T = ϕ.1.symm ⁻¹' ellipsoid M' := ϕ.1.image_eq_preimage_symm (ellipsoid M')
  have hT_meas : MeasurableSet T := hT_eq ▸ ϕ.1.symm.measurable (measurableSet_ellipsoid M')
  have hvol_eq : volume T = volume E := by
    rw [hT_eq, (ϕ.2.symm ϕ.1).measure_preimage (measurableSet_ellipsoid M').nullMeasurableSet,
      ← (volume_ellipsoid_eq_iff hM hM').mpr hdet]
  have hE_fin : volume E < ⊤ := (isCompact_ellipsoid hM).measure_lt_top
  have hT_fin : volume T < ⊤ := hvol_eq ▸ hE_fin
  have hsdiff_vol : volume (T \ E) = volume (E \ T) :=
    WithTop.add_left_cancel (measure_mono Set.inter_subset_right |>.trans_lt hE_fin).ne
      ((measure_inter_add_sdiff T hE_meas).trans (hvol_eq.trans
        (by rw [Set.inter_comm]; exact (measure_inter_add_sdiff E hT_meas).symm)))
  have hfT : (fun z : PhaseSpace n ↦ ℰ z * ellipsoidIndicator M' (ϕ.1.symm z)) =
      Set.indicator T ℰ := mul_ellipsoidIndicator_eq_indicator M' ϕ.1.symm ℰ T
    (fun z ↦ by rw [hT_eq]; rfl)
  have hfE : (fun z : PhaseSpace n ↦ ℰ z * ellipsoidIndicator M z) = Set.indicator E ℰ :=
    mul_ellipsoidIndicator_eq_indicator M (fun z ↦ z) ℰ E (fun _ ↦ Iff.rfl)
  have hint_T : IntegrableOn ℰ T volume := by
    rw [← integrable_indicator_iff hT_meas, ← hfT]; exact hint
  have hint_E : IntegrableOn ℰ E volume :=
    (continuous_dotProduct_mulVec M |>.congr fun z ↦
      (example3Potential_eval_apply M hMs z).symm).continuousOn.integrableOn_compact
      (isCompact_ellipsoid hM)
  have hT_split : (∫ z in T, ℰ z) = (∫ z in T ∩ E, ℰ z) + ∫ z in T \ E, ℰ z := by
    conv_lhs => rw [← Set.inter_union_sdiff T E]
    exact MeasureTheory.setIntegral_union
      (disjoint_sdiff_self_right.mono_left Set.inter_subset_right)
      (hT_meas.diff hE_meas) (hint_T.mono_set Set.inter_subset_left)
      (hint_T.mono_set Set.sdiff_subset)
  have hE_split : (∫ z in E, ℰ z) = (∫ z in T ∩ E, ℰ z) + ∫ z in E \ T, ℰ z := by
    conv_lhs =>
      rw [show E = (T ∩ E) ∪ (E \ T) by
        rw [Set.inter_comm]; exact (Set.inter_union_sdiff E T).symm]
    exact MeasureTheory.setIntegral_union
      (disjoint_sdiff_self_right.mono_left Set.inter_subset_left)
      (hE_meas.diff hT_meas) (hint_E.mono_set Set.inter_subset_right)
      (hint_E.mono_set Set.sdiff_subset)
  have h1_TE : IntegrableOn (fun _ : PhaseSpace n ↦ (1 : ℝ)) (T \ E) volume :=
    integrableOn_const (measure_mono Set.sdiff_subset |>.trans_lt hT_fin).ne
  have h1_ET : IntegrableOn (fun _ : PhaseSpace n ↦ (1 : ℝ)) (E \ T) volume :=
    integrableOn_const (measure_mono Set.sdiff_subset |>.trans_lt hE_fin).ne
  refine ⟨hT_meas.diff hE_meas, hE_meas.diff hT_meas, hsdiff_vol,
    (hint_T.mono_set Set.sdiff_subset).sub h1_TE, h1_ET.sub (hint_E.mono_set Set.sdiff_subset), ?_⟩
  rw [distributionEnergy_def, hfT, MeasureTheory.integral_indicator hT_meas,
    distributionEnergy_def, hfE, MeasureTheory.integral_indicator hE_meas,
    hT_split, hE_split, integral_sub (hint_T.mono_set Set.sdiff_subset) h1_TE,
    integral_sub h1_ET (hint_E.mono_set Set.sdiff_subset), setIntegral_const, setIntegral_const,
    smul_eq_mul, smul_eq_mul, mul_one, mul_one,
    show volume.real (T \ E) = volume.real (E \ T) by simp [measureReal_def, hsdiff_vol]]
  ring

/-- When `det M = det M'`, the nonlinear Gardner energy of `ellipsoidIndicator M'` under
`(example3Potential M).eval` equals `distributionEnergy (example3Potential M).eval
(ellipsoidIndicator M)`. -/
theorem gardnerEnergy_ellipsoidIndicator_eq_distributionEnergy {n : ℕ}
    {M M' : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ}
    (hM : M.PosDef) (hM' : M'.PosDef) (hdet : M.det = M'.det) :
    let hMs := isHermitian_iff_isSymm.mp hM.isHermitian
    gardnerEnergy (example3Potential M hMs).eval (ellipsoidIndicator M') =
      distributionEnergy (example3Potential M hMs).eval (ellipsoidIndicator M) := by
  intro hMs; let ℰ := (example3Potential M hMs).eval
  obtain ⟨A, hA_img⟩ := exists_specialLinear_map_ellipsoid hM hM' hdet
  have hlin_eq := linearTransformDist_zero_ellipsoidIndicator_eq (by simp [A.2]) hA_img
  have h0_int : Integrable (fun z : PhaseSpace n ↦ ℰ z * ellipsoidIndicator M' z) := by
    simpa only [linearTransformDist_apply, Matrix.SpecialLinearGroup.coe_one, inv_one, one_mulVec,
      add_zero] using integrable_quadForm_mul_ellipsoidIndicator hMs hM' 1 0
  have hle :
      distributionEnergy ℰ (ellipsoidIndicator M) ≤ gardnerEnergy ℰ (ellipsoidIndicator M') :=
    le_gardnerEnergy h0_int fun ϕ hint ↦ by
      obtain ⟨hmTE, hmET, _, _, _, hdiff⟩ := bathtub_setup hM hM' hdet ϕ hint
      have hTE : 0 ≤ ∫ z in (ϕ.1 '' ellipsoid M') \ ellipsoid M, (ℰ z - 1) :=
        setIntegral_nonneg hmTE fun z hz ↦ by
          have hnot : ¬ (dotProduct z (M *ᵥ z) ≤ 1) := by simpa [mem_ellipsoid_iff] using hz.2
          dsimp only [ℰ]; rw [example3Potential_eval_apply]; linarith
      have hET : 0 ≤ ∫ z in ellipsoid M \ (ϕ.1 '' ellipsoid M'), (1 - ℰ z) :=
        setIntegral_nonneg hmET fun z hz ↦ by
          dsimp only [ℰ]; rw [example3Potential_eval_apply]
          linarith [(mem_ellipsoid_iff M z).mp hz.1]
      linarith
  have hge :
      gardnerEnergy ℰ (ellipsoidIndicator M') ≤ distributionEnergy ℰ (ellipsoidIndicator M) := by
    have hint_mp : Integrable (fun z ↦ ℰ z *
        ellipsoidIndicator M' ((affineSLMeasurePreservingEquiv A 0).1.symm z)) := by
      simpa only [affineSLMeasurePreservingEquiv_symm_apply, ← linearTransformDist_apply] using
        integrable_quadForm_mul_ellipsoidIndicator hMs hM' A 0
    have h1 := gardnerEnergy_le (example3_potential_bddBelow hM)
      (fun z ↦ by rw [ellipsoidIndicator_def]; exact Set.indicator_nonneg (fun _ _ ↦ zero_le_one) z)
      (integrable_ellipsoidIndicator hM') (affineSLMeasurePreservingEquiv A 0) hint_mp
    simpa only [affineSLMeasurePreservingEquiv_symm_apply, ← linearTransformDist_apply,
      hlin_eq] using h1
  exact le_antisymm hge hle

/-- When `det M = det M'`, the nonlinear Gardner energy and linear Gardner energy coincide on
`ellipsoidIndicator M'`. -/
theorem gardnerEnergy_ellipsoidIndicator_eq_linearGardnerEnergy {n : ℕ}
    {M M' : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ}
    (hM : M.PosDef) (hM' : M'.PosDef) (hdet : M.det = M'.det) :
    let hMs := isHermitian_iff_isSymm.mp hM.isHermitian
    gardnerEnergy (example3Potential M hMs).eval (ellipsoidIndicator M') =
      linearGardnerEnergy (example3Potential M hMs).eval (ellipsoidIndicator M') := by
  intro hMs; let ℰ := (example3Potential M hMs).eval
  have hle := gardnerEnergy_le_linearGardnerEnergy (example3_potential_bddBelow hM)
    (fun z ↦ by rw [ellipsoidIndicator_def]; exact Set.indicator_nonneg (fun _ _ ↦ zero_le_one) z)
    (integrable_ellipsoidIndicator hM')
    (fun A b ↦ integrable_quadForm_mul_ellipsoidIndicator hMs hM' A b)
  obtain ⟨A, hA_img⟩ := exists_specialLinear_map_ellipsoid hM hM' hdet
  have hbdd_b : ∀ B : Matrix.SpecialLinearGroup (Fin n ⊕ Fin n) ℝ, BddBelow (Set.range fun
      b : PhaseSpace n ↦
      distributionEnergy ℰ (linearTransformDist B.1 b (ellipsoidIndicator M'))) :=
    fun B ↦ ⟨0, by
      rintro _ ⟨b, rfl⟩
      exact distributionEnergy_example3_linearTransformDist_nonneg hM B.1 b⟩
  have hbdd : BddBelow (Set.range fun B : Matrix.SpecialLinearGroup (Fin n ⊕ Fin n) ℝ ↦
      ⨅ b : PhaseSpace n,
        distributionEnergy ℰ (linearTransformDist B.1 b (ellipsoidIndicator M'))) :=
    ⟨0, by rintro _ ⟨B, rfl⟩; exact le_ciInf fun b ↦
      distributionEnergy_example3_linearTransformDist_nonneg hM B.1 b⟩
  have hge :
      linearGardnerEnergy ℰ (ellipsoidIndicator M') ≤ gardnerEnergy ℰ (ellipsoidIndicator M') := by
    rw [gardnerEnergy_ellipsoidIndicator_eq_distributionEnergy hM hM' hdet, linearGardnerEnergy_def]
    exact (ciInf_le hbdd A).trans ((ciInf_le (hbdd_b A) 0).trans_eq
      (congrArg (distributionEnergy ℰ)
        (linearTransformDist_zero_ellipsoidIndicator_eq (by simp [A.2]) hA_img)))
  exact le_antisymm hle hge

/-- A volume-preserving rearrangement `ϕ` minimizes the Gardner energy of `ellipsoidIndicator M'`
if and only if `ϕ '' ellipsoid M'` agrees with `ellipsoid M` up to a null set. -/
theorem distributionEnergy_ellipsoidIndicator_eq_gardnerEnergy_iff_ae {n : ℕ}
    {M M' : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ}
    (hM : M.PosDef) (hM' : M'.PosDef) (hdet : M.det = M'.det) (ϕ : MeasurePreservingEquiv n)
    (hint : Integrable (fun z : PhaseSpace n ↦
      (example3Potential M (isHermitian_iff_isSymm.mp hM.isHermitian)).eval z *
        ellipsoidIndicator M' (ϕ.1.symm z))) :
    let hMs := isHermitian_iff_isSymm.mp hM.isHermitian
    distributionEnergy (example3Potential M hMs).eval
        (fun z ↦ ellipsoidIndicator M' (ϕ.1.symm z)) =
      gardnerEnergy (example3Potential M hMs).eval (ellipsoidIndicator M') ↔
        volume (symmDiff (ϕ.1 '' ellipsoid M') (ellipsoid M)) = 0 := by
  intro hMs; let ℰ := (example3Potential M hMs).eval
  let E := ellipsoid M; let T := ϕ.1 '' ellipsoid M'
  obtain ⟨hmTE, hmET, hsdiff_vol, hint_TE, _, hdiff⟩ := bathtub_setup hM hM' hdet ϕ hint
  rw [gardnerEnergy_ellipsoidIndicator_eq_distributionEnergy hM hM' hdet]
  have hTE_pos : ∀ z ∈ T \ E, 0 < ℰ z - 1 := fun z hz ↦ by
    have hnot : ¬ (dotProduct z (M *ᵥ z) ≤ 1) := by simpa [E, mem_ellipsoid_iff] using hz.2
    dsimp only [ℰ]; rw [example3Potential_eval_apply]; linarith
  have h1_nonneg : 0 ≤ ∫ z in T \ E, (ℰ z - 1) :=
    setIntegral_nonneg hmTE fun z hz ↦ (hTE_pos z hz).le
  have h2_nonneg : 0 ≤ ∫ z in E \ T, (1 - ℰ z) := setIntegral_nonneg hmET fun z hz ↦ by
    dsimp only [ℰ]; rw [example3Potential_eval_apply]; linarith [(mem_ellipsoid_iff M z).mp hz.1]
  constructor
  · intro heq
    have hae := (setIntegral_eq_zero_iff_of_nonneg_ae ((ae_restrict_iff' hmTE).mpr
      (Eventually.of_forall fun z hz ↦ (hTE_pos z hz).le)) hint_TE).mp (by linarith [hdiff])
    change ∀ᵐ z ∂volume.restrict (T \ E), ℰ z - 1 = 0 at hae
    rw [ae_restrict_iff' hmTE] at hae
    have hTE0 : volume (T \ E) = 0 := by
      simpa only [imp_false, not_not, Set.ofPred_mem_eq] using
        ae_iff.mp (hae.mono fun z hz hmem ↦ (hTE_pos z hmem).ne' (hz hmem))
    rw [Set.symmDiff_def]; exact measure_union_null hTE0 (hsdiff_vol.symm.trans hTE0)
  · intro hzero
    rw [Set.symmDiff_def, measure_union_null_iff] at hzero
    have hi1 : (∫ z in T \ E, (ℰ z - 1)) = 0 := by
      rw [Measure.restrict_eq_zero.mpr hzero.1, integral_zero_measure]
    have hi2 : (∫ z in E \ T, (1 - ℰ z)) = 0 := by
      rw [Measure.restrict_eq_zero.mpr (hsdiff_vol.symm.trans hzero.1), integral_zero_measure]
    linarith [hdiff]

/-- Every positive-definite ellipsoid equals the closure of its interior. -/
theorem ellipsoid_eq_closure_interior {n : ℕ}
    {P : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ} (_hP : P.PosDef) :
    ellipsoid P = closure (interior (ellipsoid P)) := by
  apply Subset.antisymm
  · intro z hz
    let U : Set (PhaseSpace n) := { w | dotProduct w (P *ᵥ w) < 1 }
    have hU_sub : U ⊆ interior (ellipsoid P) := interior_maximal
      (fun _ hw ↦ (mem_ellipsoid_iff P _).mpr (le_of_lt hw))
      (isOpen_lt (continuous_dotProduct_mulVec P) continuous_const)
    let f : ℕ → PhaseSpace n := fun k ↦ (1 - ((k : ℝ) + 2)⁻¹) • z
    have hf_mem : ∀ k : ℕ, f k ∈ interior (ellipsoid P) := fun k ↦ hU_sub (by
      have hk_pos : (0 : ℝ) < ((k : ℝ) + 2)⁻¹ := by positivity
      have hk_lt1 : ((k : ℝ) + 2)⁻¹ < 1 := by rw [inv_lt_one_iff₀]; right; linarith
      let c : ℝ := 1 - ((k : ℝ) + 2)⁻¹
      have hquad : dotProduct (f k) (P *ᵥ f k) = c ^ 2 * dotProduct z (P *ᵥ z) := by
        dsimp [f, c]
        rw [mulVec_smul, dotProduct_smul, smul_dotProduct, smul_eq_mul, smul_eq_mul,
          ← mul_assoc, ← sq]
      rw [show (f k ∈ U) = (dotProduct (f k) (P *ᵥ f k) < 1) from rfl, hquad]
      have h1 : c ^ 2 * dotProduct z (P *ᵥ z) ≤ c ^ 2 * 1 :=
        mul_le_mul_of_nonneg_left ((mem_ellipsoid_iff P z).mp hz) (sq_nonneg c)
      have h2 : c ^ 2 < 1 := by
        simpa using (sq_lt_sq₀ (sub_nonneg.mpr hk_lt1.le) zero_le_one).mpr (sub_lt_self 1 hk_pos)
      linarith)
    have htend : Tendsto f atTop (𝓝 z) := by
      have hinv := tendsto_inv_atTop_zero.comp
        ((tendsto_natCast_atTop_atTop (R := ℝ)).atTop_add (tendsto_const_nhds (x := (2 : ℝ))))
      simpa only [f, Function.comp_apply, sub_zero, one_smul] using
        (((tendsto_const_nhds (x := (1 : ℝ))).sub hinv).smul_const z)
    exact mem_closure_of_tendsto htend (Eventually.of_forall hf_mem)
  · exact (isClosed_ellipsoid P).closure_subset_iff.mpr interior_subset

/-- If a volume-preserving homeomorphism `ϕ` minimizes the Gardner energy of
`ellipsoidIndicator M'`, then `ϕ` maps `ellipsoid M'` exactly onto `ellipsoid M`. -/
theorem image_ellipsoid_eq_of_homeomorph_eq_gardnerEnergy {n : ℕ}
    {M M' : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ}
    (hM : M.PosDef) (hM' : M'.PosDef) (hdet : M.det = M'.det) (ϕ : PhaseSpace n ≃ₜ PhaseSpace n)
    (hmp : MeasurePreserving ϕ (volume : Measure (PhaseSpace n)) (volume : Measure (PhaseSpace n)))
    (hmin :
      let hMs := isHermitian_iff_isSymm.mp hM.isHermitian
      distributionEnergy (example3Potential M hMs).eval
          (fun z ↦ ellipsoidIndicator M' (ϕ.symm z)) =
        gardnerEnergy (example3Potential M hMs).eval (ellipsoidIndicator M')) :
    ϕ '' ellipsoid M' = ellipsoid M := by
  let hMs := isHermitian_iff_isSymm.mp hM.isHermitian
  let ℰ := (example3Potential M hMs).eval; let E := ellipsoid M; let T := ϕ '' ellipsoid M'
  let ϕm : MeasurePreservingEquiv n := ⟨ϕ.toMeasurableEquiv, hmp⟩
  have hint : Integrable (fun z : PhaseSpace n ↦ ℰ z * ellipsoidIndicator M' (ϕm.1.symm z)) := by
    have hs : IsCompact T := (isCompact_ellipsoid hM').image ϕ.continuous
    rw [mul_ellipsoidIndicator_eq_indicator M' ϕm.1.symm ℰ T (fun z ↦ by
      change z ∈ ϕ '' ellipsoid M' ↔ _; rw [ϕ.image_eq_preimage_symm]; rfl)]
    exact ((continuous_dotProduct_mulVec M |>.congr fun z ↦
      (example3Potential_eval_apply M hMs z).symm).continuousOn.integrableOn_compact
      hs).integrable_indicator hs.isClosed.measurableSet
  have hsymm_zero :=
    (distributionEnergy_ellipsoidIndicator_eq_gardnerEnergy_iff_ae hM hM' hdet ϕm hint).mp hmin
  rw [Set.symmDiff_def, measure_union_null_iff] at hsymm_zero
  have hT_closed : IsClosed T := ((isCompact_ellipsoid hM').image ϕ.continuous).isClosed
  have hE_closed : IsClosed E := isClosed_ellipsoid M
  have h_sub : ∀ {A B : Set (PhaseSpace n)}, IsClosed B → volume (A \ B) = 0 →
      interior A ⊆ B := fun {A B} hB hnull x hx ↦ by
    by_contra hxB
    have hpos := (isOpen_interior.sdiff hB).measure_pos volume ⟨x, hx, hxB⟩
    have hsub_AB : interior A \ B ⊆ A \ B := fun _ h ↦ ⟨interior_subset h.1, h.2⟩
    have hle := (measure_mono hsub_AB).trans_eq hnull
    exact (lt_of_lt_of_le hpos hle).false
  have hT_eq_cl : T = closure (interior T) := by
    calc T = ϕ '' closure (interior (ellipsoid M')) := by rw [← ellipsoid_eq_closure_interior hM']
      _ = closure (ϕ '' interior (ellipsoid M')) := ϕ.image_closure _
      _ = closure (interior T) := by rw [ϕ.image_interior]
  apply Subset.antisymm
  · change T ⊆ E; rw [hT_eq_cl]
    exact hE_closed.closure_subset_iff.mpr (h_sub hE_closed hsymm_zero.1)
  · change E ⊆ T; dsimp only [E]; rw [ellipsoid_eq_closure_interior hM]
    exact hT_closed.closure_subset_iff.mpr (h_sub hT_closed hsymm_zero.2)

/-- Symplectic eigenvalues of `c • M'⁻¹` (`0 < c`) satisfy
`λᵢ(c M'⁻¹) = c / λ_{n+1-i}(M')`. -/
theorem symplecticEigenvaluesDesc_smul_inv {n : ℕ} {c : ℝ} (hc : 0 < c)
    {M' : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ} (hM' : M'.PosDef)
    (hcM' : (c • M'⁻¹).PosDef) (i : Fin n) :
    symplecticEigenvaluesDesc hcM' i = c / symplecticEigenvaluesDesc hM' i.rev := by
  have hM'inv : M'⁻¹.PosDef := hM'.inv
  simp only [symplecticEigenvaluesDesc_apply,
    Matrix.PosDef.symplecticEigenvalues_smul hM'inv hc hcM',
    hM'.symplecticEigenvalues_inv hM'inv, Fin.rev_rev, div_eq_mul_inv]

private lemma symplecticEigenvaluesDesc_congr {n : ℕ}
    {A B : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ} (h : A = B)
    (hA : A.PosDef) (hB : B.PosDef) :
    symplecticEigenvaluesDesc hA = symplecticEigenvaluesDesc hB := by
  subst h; rfl

/-- Two positive-definite ellipsoids `El(M')` and `El(M)` are linearly symplectomorphic if and
only if `det M = det M'` and `E_{Sp(2n)} = E_{SL(2n)}`, if and only if `M` and `M'` have the same
symplectic eigenvalues. -/
theorem ellipsoid_linearlySymplectomorphic_iff {n : ℕ} [NeZero n]
    {M M' : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ} (hM : M.PosDef) (hM' : M'.PosDef) :
    let hMs := isHermitian_iff_isSymm.mp hM.isHermitian
    ((∃ S : Matrix.symplecticGroup (Fin n) ℝ,
        (fun z : PhaseSpace n ↦ S.1 *ᵥ z) '' ellipsoid M' = ellipsoid M) ↔
      (M.det = M'.det ∧
        linearGromovEnergy (example3Potential M hMs).eval (ellipsoidIndicator M') =
          linearGardnerEnergy (example3Potential M hMs).eval (ellipsoidIndicator M'))) ∧
    ((M.det = M'.det ∧
        linearGromovEnergy (example3Potential M hMs).eval (ellipsoidIndicator M') =
          linearGardnerEnergy (example3Potential M hMs).eval (ellipsoidIndicator M')) ↔
      (∀ i : Fin n, symplecticEigenvaluesDesc hM i = symplecticEigenvaluesDesc hM' i)) := by
  intro hMs; let P := example3Potential M hMs; let f₀ := ellipsoidIndicator M'
  have hf_int := integrable_ellipsoidIndicator hM'
  have hN := particleNumber_ellipsoidIndicator_pos hM'
  have hzm := integrable_coord_mul_ellipsoidIndicator hM'
  have hint := integrable_coord_mul_coord_mul_ellipsoidIndicator hM'
  let c : ℝ := volume.real (ellipsoid M') / (2 * n + 2 : ℝ)
  have hc_pos : 0 < c := by
    dsimp [c]; rw [volume_real_ellipsoid hM']; have _ := hM'.det_pos; positivity
  have hH_eq : covarianceMatrix f₀ = c • M'⁻¹ := covarianceMatrix_ellipsoidIndicator hM'
  have hH_pd : (covarianceMatrix f₀).PosDef := by rw [hH_eq]; exact hM'.inv.smul hc_pos
  have hcM' : (c • M'⁻¹).PosDef := hM'.inv.smul hc_pos
  have hev : ∀ k : Fin n,
      symplecticEigenvaluesDesc hH_pd k = c / symplecticEigenvaluesDesc hM' k.rev := fun k ↦ by
    rw [symplecticEigenvaluesDesc_congr hH_eq hH_pd hcM',
      symplecticEigenvaluesDesc_smul_inv hc_pos hM' hcM' k]
  constructor
  · constructor
    · rintro ⟨S, hS⟩
      have huS : IsUnit S.1.det := SymplecticGroup.symplectic_det S.2
      have hdet : M.det = M'.det := by
        rw [← (image_mulVec_ellipsoid_eq_iff hM hM' huS).mp hS, det_mul, det_mul, det_transpose,
          SymplecticGroup.det_eq_one S.2, mul_one, one_mul]
      refine ⟨hdet, le_antisymm ?_
        (linearGardnerEnergy_le_linearGromovEnergy_explicit P hM hH_pd hN hf_int hzm hint)⟩
      have hbdd_sp : BddBelow (Set.range fun A : Matrix.symplecticGroup (Fin n) ℝ ↦
          ⨅ b : PhaseSpace n, distributionEnergy P.eval (linearTransformDist A.1 b f₀)) :=
        ⟨0, by rintro _ ⟨A, rfl⟩; exact le_ciInf fun b ↦
          distributionEnergy_example3_linearTransformDist_nonneg hM A.1 b⟩
      have hbdd_b : BddBelow (Set.range fun b : PhaseSpace n ↦
          distributionEnergy P.eval (linearTransformDist S.1 b f₀)) :=
        ⟨0, by rintro _ ⟨b, rfl⟩; exact
          distributionEnergy_example3_linearTransformDist_nonneg hM S.1 b⟩
      calc linearGromovEnergy P.eval f₀
          ≤ ⨅ b : PhaseSpace n, distributionEnergy P.eval (linearTransformDist S.1 b f₀) :=
              by rw [linearGromovEnergy_def]; exact ciInf_le hbdd_sp S
        _ ≤ distributionEnergy P.eval (linearTransformDist S.1 0 f₀) := ciInf_le hbdd_b 0
        _ = distributionEnergy P.eval (ellipsoidIndicator M) :=
              by rw [linearTransformDist_zero_ellipsoidIndicator_eq huS hS]
        _ = linearGardnerEnergy P.eval f₀ := by
              rw [← gardnerEnergy_ellipsoidIndicator_eq_distributionEnergy hM hM' hdet,
                gardnerEnergy_ellipsoidIndicator_eq_linearGardnerEnergy hM hM' hdet]
    · rintro ⟨hdet, heq⟩
      obtain ⟨b, hb⟩ := exists_eq_linearGromovEnergy P hM hH_pd hN hf_int hzm hint 0
      let S := gromovMinimizerSp hM hH_pd 0; have huS : IsUnit S.1.det :=
        SymplecticGroup.symplectic_det S.2
      let ϕ : PhaseSpace n ≃ₜ PhaseSpace n :=
        { toFun := fun z ↦ S.1 *ᵥ (z - b), invFun := fun z ↦ S.1⁻¹ *ᵥ z + b
          left_inv := fun z ↦ by
            dsimp only; rw [mulVec_mulVec, Matrix.nonsing_inv_mul _ huS, one_mulVec, sub_add_cancel]
          right_inv := fun z ↦ by
            dsimp only; rw [add_sub_cancel_right, mulVec_mulVec, Matrix.mul_nonsing_inv _ huS,
              one_mulVec]
          continuous_toFun :=
            ((LinearMap.continuous_of_finiteDimensional (Matrix.toLin' S.1)).comp
              (continuous_id.sub continuous_const)).congr fun _ ↦ rfl
          continuous_invFun := ((LinearMap.continuous_of_finiteDimensional
            (Matrix.toLin' S.1⁻¹)).comp continuous_id |>.add continuous_const).congr fun _ ↦ rfl }
      have hmp_lin : MeasurePreserving (mulVecMeasurableEquiv huS)
          (volume : Measure (PhaseSpace n)) volume :=
        ⟨(mulVecMeasurableEquiv huS).measurable, by
          rw [map_mulVecMeasurableEquiv huS, SymplecticGroup.det_eq_one S.2]; simp⟩
      have hmp : MeasurePreserving ϕ (volume : Measure (PhaseSpace n)) volume :=
        hmp_lin.comp (measurePreserving_sub_right (volume : Measure (PhaseSpace n)) b)
      have hmin : distributionEnergy P.eval (fun z ↦ f₀ (ϕ.symm z)) = gardnerEnergy P.eval f₀ := by
        calc distributionEnergy P.eval (fun z ↦ f₀ (ϕ.symm z))
            = distributionEnergy P.eval (linearTransformDist S.1 b f₀) := by
                simp only [show ∀ z, ϕ.symm z = S.1⁻¹ *ᵥ z + b from fun _ ↦ rfl,
                  ← linearTransformDist_apply]
          _ = linearGromovEnergy P.eval f₀ := hb
          _ = linearGardnerEnergy P.eval f₀ := heq
          _ = gardnerEnergy P.eval f₀ :=
              (gardnerEnergy_ellipsoidIndicator_eq_linearGardnerEnergy hM hM' hdet).symm
      have himg := image_ellipsoid_eq_of_homeomorph_eq_gardnerEnergy hM hM' hdet ϕ hmp hmin
      have hb0 : b = 0 := by
        by_contra hbne
        have hpos : 0 < dotProduct b (M' *ᵥ b) := by simpa using hM'.re_dotProduct_pos hbne
        let t := (Real.sqrt (dotProduct b (M' *ᵥ b)))⁻¹
        have ht_sq : t ^ 2 * dotProduct b (M' *ᵥ b) = 1 := by
          dsimp [t]; rw [inv_pow, Real.sq_sqrt hpos.le, inv_mul_cancel₀ hpos.ne']
        have hw : (-t) • b ∈ ellipsoid M' := by
          rw [mem_ellipsoid_iff, mulVec_smul, dotProduct_smul, smul_dotProduct, smul_eq_mul,
            smul_eq_mul, ← mul_assoc, ← sq, neg_sq, ht_sq]
        have hzw : ϕ ((-t) • b) ∈ ellipsoid M := himg ▸ Set.mem_image_of_mem ϕ hw
        have hneg_zw : -(ϕ ((-t) • b)) ∈ ellipsoid M := by
          simpa [mem_ellipsoid_iff, mulVec_neg, dotProduct_neg, neg_dotProduct] using hzw
        have hback : ϕ.symm (-(ϕ ((-t) • b))) ∈ ellipsoid M' := by
          rcases himg.symm ▸ hneg_zw with ⟨u, hu, hu_eq⟩; rwa [← hu_eq, ϕ.symm_apply_apply]
        have hback_val : ϕ.symm (-(ϕ ((-t) • b))) = (t + 2) • b := by
          change S.1⁻¹ *ᵥ (-(S.1 *ᵥ ((-t) • b - b))) + b = (t + 2) • b
          rw [← mulVec_neg, mulVec_mulVec, Matrix.nonsing_inv_mul _ huS, one_mulVec]
          ext i; simp; ring
        rw [hback_val, mem_ellipsoid_iff, mulVec_smul, dotProduct_smul, smul_dotProduct,
          smul_eq_mul, smul_eq_mul, ← mul_assoc, ← sq] at hback
        have ht_pos : 0 < t := inv_pos.mpr (Real.sqrt_pos.mpr hpos)
        linarith [ht_sq.symm ▸ mul_lt_mul_of_pos_right
          (show t ^ 2 < (t + 2) ^ 2 by nlinarith) hpos]
      exact ⟨S, by simpa [ϕ, hb0] using himg⟩
  · have hPV : P.V.PosDef := hM
    have hPV_eq : symplecticEigenvaluesDesc hPV = symplecticEigenvaluesDesc hM :=
      symplecticEigenvaluesDesc_congr (example3Potential_V M hMs) hPV hM
    constructor
    · rintro ⟨hdet, heq⟩ i
      have hconst :=
        (linearGardnerEnergy_eq_linearGromovEnergy_iff P hPV hH_pd hN hf_int hzm hint).mp heq.symm
      let k := symplecticEigenvaluesDesc hM 0 / symplecticEigenvaluesDesc hM' 0
      have hscale : ∀ j : Fin n,
          symplecticEigenvaluesDesc hM j = k * symplecticEigenvaluesDesc hM' j := fun j ↦ by
        have hij := hconst j.rev (0 : Fin n).rev
        rw [hev j.rev, hev (0 : Fin n).rev, Fin.rev_rev, Fin.rev_rev, hPV_eq] at hij
        have hmul :
            c * (symplecticEigenvaluesDesc hM j / symplecticEigenvaluesDesc hM' j) = c * k := by
          calc c * (symplecticEigenvaluesDesc hM j / symplecticEigenvaluesDesc hM' j)
              = (c / symplecticEigenvaluesDesc hM' j) * symplecticEigenvaluesDesc hM j := by ring
            _ = (c / symplecticEigenvaluesDesc hM' 0) * symplecticEigenvaluesDesc hM 0 := hij
            _ = c * k := by dsimp [k]; ring
        exact (div_eq_iff (symplecticEigenvaluesDesc_ne_zero hM' j)).mp
          (mul_left_cancel₀ hc_pos.ne' hmul)
      have hdet_scale : (k ^ 2) ^ n * M'.det = M'.det := by
        calc (k ^ 2) ^ n * M'.det
            = (∏ _j : Fin n, k ^ 2) * ∏ j : Fin n, symplecticEigenvaluesDesc hM' j ^ 2 := by
                rw [det_eq_prod_symplecticEigenvaluesDesc_sq hM', Finset.prod_const,
                  Finset.card_univ, Fintype.card_fin]
          _ = ∏ j : Fin n, (k * symplecticEigenvaluesDesc hM' j) ^ 2 := by
                rw [← Finset.prod_mul_distrib]; exact Finset.prod_congr rfl fun j _ ↦ by ring
          _ = M'.det := by
                rw [← hdet, det_eq_prod_symplecticEigenvaluesDesc_sq hM]
                exact Finset.prod_congr rfl fun j _ ↦ by rw [hscale j]
      have hkn : (k ^ 2) ^ n = 1 :=
        mul_right_cancel₀ hM'.det_pos.ne' (hdet_scale.trans (one_mul M'.det).symm)
      have hk2 : k ^ 2 = 1 :=
        (pow_left_inj₀ (sq_nonneg k) zero_le_one (NeZero.ne n)).mp (by simpa using hkn)
      have hk_pos : 0 < k :=
        div_pos (symplecticEigenvaluesDesc_pos hM 0) (symplecticEigenvaluesDesc_pos hM' 0)
      rw [hscale i, show k = 1 by nlinarith, one_mul]
    · intro heig
      refine ⟨?_, ((linearGardnerEnergy_eq_linearGromovEnergy_iff
        P hPV hH_pd hN hf_int hzm hint).mpr fun i j ↦ ?_).symm⟩
      · rw [det_eq_prod_symplecticEigenvaluesDesc_sq hM,
          det_eq_prod_symplecticEigenvaluesDesc_sq hM']
        exact Finset.prod_congr rfl fun i _ ↦ by rw [heig i]
      · rw [hev i, hev j, hPV_eq, ← heig i.rev, ← heig j.rev,
          div_mul_cancel₀ _ (symplecticEigenvaluesDesc_ne_zero hM i.rev),
          div_mul_cancel₀ _ (symplecticEigenvaluesDesc_ne_zero hM j.rev)]

end Papers.arxiv_2503_07965
