module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dongwei Chen and Martin Schmoll,
   "Probabilistic frames and Wasserstein distances", arXiv:2501.02602 (2025-06-16),
   https://arxiv.org/abs/2501.02602. Original paper copyright (c) 2025 Dongwei Chen and
   Martin Schmoll, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see Section 5 of
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md. -/

public import Mathlib.Topology.Homotopy.Equiv
public import Papers.arxiv_2501_02602.FiberHomeomorphism
public import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.Geodesic.DisplacementInterpolation

import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Commute
import TauCeti.Analysis.Matrix.L2OpNorm
import TauCeti.MeasureTheory.Measure.ProbabilityMeasure.Convex
import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.Mixture.Basic

/-!
# Ray Distance Minimization, Fiber Convexity, Deformation Retractions, and Wasserstein Geodesics

Applications and geometric refinements of the positive-definite frame-fiber homeomorphism on
`TauCeti.WassersteinSpace 2 (EuclideanSpace ℝ (Fin n))`: quadratic Wasserstein minimization to an
open positive-definite matrix ray and the unique closest tight probabilistic frame, convexity and
`W_2`-path-connectedness of frame fibers and the probabilistic frame locus, strong deformation
retractions and homotopy equivalences from `probFrameSpace n` onto any positive-definite fiber, and
congruence-lift faithfulness, joint continuity, distance minimization, and constant-speed
`2`-Wasserstein displacement-interpolation geodesics.

## Main declarations

- **Ray minimization & closest tight probabilistic frame**: `MeasureTheory.rayMinScale`,
  `MeasureTheory.rayDistSq`, `MeasureTheory.posDef_wassersteinFrameMap_iff`,
  `MeasureTheory.rayMinScale_pos`, `MeasureTheory.trace_pos_and_rayMinScale_pos`,
  `MeasureTheory.wassersteinLinearMap_rayMinScale_mem_frameFiber`,
  `MeasureTheory.infDist_frameFiber_smul_sq`, `MeasureTheory.rayDistSq_eq_dist_sq`,
  `MeasureTheory.rayDistSq_eq_trace_sub`, `MeasureTheory.rayDistSq_le_dist_sq`,
  `MeasureTheory.dist_sq_eq_rayDistSq_iff`,
  `MeasureTheory.existsUnique_mem_biUnion_ray_dist_sq_eq_rayDistSq`,
  `MeasureTheory.rayMinScale_one`, `MeasureTheory.optimalPushMatrix_one_right`,
  `MeasureTheory.isTightProbFrame_toMeasure_iff`, `MeasureTheory.closest_tightProbFrame_unique`.
- **Convexity & `W_2`-path-connectedness**: `MeasureTheory.frameMeasureFiber`,
  `MeasureTheory.frameMeasureFiber_nonempty`, `MeasureTheory.convex_frameMeasureFiber`,
  `MeasureTheory.ofReal_smul_add_smul_mem_frameMeasureFiber`,
  `MeasureTheory.convex_probMeasures_hasFiniteMoment_two`,
  `MeasureTheory.ofReal_smul_add_smul_isProbabilityMeasure_and_hasFiniteMoment_two`,
  `MeasureTheory.convex_setOf_isProbFrame`, `MeasureTheory.isProbFrame_ofReal_smul_add_smul`,
  `MeasureTheory.wassersteinMixturePath`, `MeasureTheory.dist_wassersteinMixturePath_sq_le`,
  `MeasureTheory.dist_wassersteinMixturePath_le`, `MeasureTheory.continuous_wassersteinMixturePath`,
  `MeasureTheory.wassersteinMixtureContinuousPath`,
  `MeasureTheory.instPathConnectedSpaceWassersteinSpaceTwo`,
  `MeasureTheory.isPathConnected_univ_wassersteinSpace_two`,
  `MeasureTheory.isPathConnected_frameFiber`, `MeasureTheory.pathConnectedSpace_frameFiber`,
  `MeasureTheory.probFrameSpace_nonempty`, `MeasureTheory.isPathConnected_probFrameSpace`,
  `MeasureTheory.instPathConnectedSpaceProbFrameSpace`.
- **Strong deformation retraction & homotopy equivalence**: `MeasureTheory.linearInterpMatrix`,
  `MeasureTheory.isHermitian_linearInterpMatrix`, `MeasureTheory.posSemidef_linearInterpMatrix`,
  `MeasureTheory.posDef_linearInterpMatrix`, `MeasureTheory.commute_linearInterpMatrix`,
  `MeasureTheory.continuous_wassersteinLinearMap_uncurry`,
  `MeasureTheory.frameFiber_subset_probFrameSpace`,
  `MeasureTheory.continuous_optimalPushMatrix_wassersteinFrameMap`,
  `MeasureTheory.frameFiberInclusion`, `MeasureTheory.frameFiberRetraction`,
  `MeasureTheory.frameFiberRetraction_comp_inclusion`,
  `MeasureTheory.frameFiberDeformationHomotopy`,
  `MeasureTheory.frameFiberDeformationHomotopy_inclusion`, `MeasureTheory.frameFiberHomotopyEquiv`.
- **Congruence lift & constant-speed `2`-Wasserstein geodesics**:
  `MeasureTheory.wassersteinLinearMap_mem_probFrameSpace`,
  `MeasureTheory.instMulActionUnitsProbFrameSpace`,
  `MeasureTheory.instContinuousSMulUnitsProbFrameSpace`,
  `MeasureTheory.instFaithfulSMulUnitsProbFrameSpace`,
  `MeasureTheory.wassersteinFrameMap_units_smul`,
  `MeasureTheory.exists_posDef_mul_not_isHermitian_finTwo`,
  `MeasureTheory.wassersteinLinearMap_eq_iff_of_posDef`,
  `MeasureTheory.continuous_congruenceLift_posDef`,
  `MeasureTheory.dist_wassersteinLinearMap_eq_infDist_frameFiber`,
  `MeasureTheory.linearInterpGeodesic`, `MeasureTheory.linearInterpGeodesic_mem_probFrameSpace`,
  `MeasureTheory.dist_linearInterpGeodesic`,
  `MeasureTheory.isDisplacementInterpolation_linearInterpGeodesic`,
  `MeasureTheory.isGeodesicSegment_linearInterpGeodesic`.

## Source correspondence

`Wasserstein2.tex` (`arXiv:2501.02602`, lines `248–260`, `342–414`):
- `248–260`: `rayMinScale`, `rayDistSq`, `rayDistSq_eq_dist_sq`, `rayDistSq_eq_trace_sub`,
  `dist_sq_eq_rayDistSq_iff`, `rayMinScale_one`, `closest_tightProbFrame_unique`.
- `342–349`: `frameMeasureFiber`, `convex_frameMeasureFiber`,
  `convex_probMeasures_hasFiniteMoment_two`, `convex_setOf_isProbFrame`, `wassersteinMixturePath`,
  `dist_wassersteinMixturePath_sq_le`, `isPathConnected_frameFiber`,
  `isPathConnected_probFrameSpace`.
- `353–369`: `linearInterpMatrix`, `frameFiberInclusion`, `frameFiberRetraction`,
  `frameFiberRetraction_comp_inclusion`, `frameFiberDeformationHomotopy`,
  `frameFiberDeformationHomotopy_inclusion`, `frameFiberHomotopyEquiv`.
- `377–410` (`\label{prop_geod_act}`): `instMulActionUnitsProbFrameSpace`,
  `wassersteinFrameMap_units_smul`, `wassersteinLinearMap_eq_iff_of_posDef`,
  `continuous_congruenceLift_posDef`, `dist_wassersteinLinearMap_eq_infDist_frameFiber`,
  `linearInterpGeodesic`, `linearInterpGeodesic_mem_probFrameSpace`, `dist_linearInterpGeodesic`,
  `isDisplacementInterpolation_linearInterpGeodesic`.

## Formalization notes

- On `Wasserstein2.tex:377–379`, the cone of symmetric positive-definite matrices is not closed
  under matrix multiplication for `n ≥ 2` when factors do not commute
  (`exists_posDef_mul_not_isHermitian_finTwo`). Accordingly, the multiplicative group action on
  `probFrameSpace n` intertwining `(U, S) ↦ U * S * Uᵀ` is formalized for the general linear group
  `(Matrix (Fin n) (Fin n) ℝ)ˣ` (`instMulActionUnitsProbFrameSpace`), while freeness/faithfulness
  on each fiber (`wassersteinLinearMap_eq_iff_of_posDef`), joint continuity
  (`continuous_congruenceLift_posDef`), fiber distance minimization
  (`dist_wassersteinLinearMap_eq_infDist_frameFiber`), and constant-speed geodesic interpolation
  (`dist_linearInterpGeodesic`) hold for positive-definite matrices.
-/

@[expose] public section

noncomputable section

open ContinuousMap Filter Matrix _root_.MeasureTheory ProbabilityTheory Set Topology
  unitInterval WithLp
open scoped ENNReal NNReal InnerProductSpace RealInnerProductSpace MatrixOrder

namespace Papers.arxiv_2501_02602

namespace MeasureTheory

/-! ### 1. Ray distance minimization and closest tight probabilistic frame -/

section RayMinimization
variable {n : ℕ}

/-- Optimal positive scale factor `c_min = tr((S^{1/2} T S^{1/2})^{1/2}) / tr(T)` for projecting a
frame matrix `S` onto the open positive ray `ℝ_+ • T`. -/
def rayMinScale (S T : Matrix (Fin n) (Fin n) ℝ) : ℝ :=
  (CFC.sqrt (CFC.sqrt S * T * CFC.sqrt S)).trace / T.trace

/-- Definitional expansion of `MeasureTheory.rayMinScale`. -/
theorem rayMinScale_def (S T : Matrix (Fin n) (Fin n) ℝ) :
    rayMinScale S T = (CFC.sqrt (CFC.sqrt S * T * CFC.sqrt S)).trace / T.trace := rfl

/-- Squared `2`-Wasserstein distance `W_2^2(μ, ℝ_+ T) = inf_{λ > 0} W_2^2(μ, P_{λ T})` from `μ` to
the union of positive-ray fibers `frameFiber (lam • T)` (`lam > 0`). -/
def rayDistSq (μ : TauCeti.WassersteinSpace 2 (EuclideanSpace ℝ (Fin n)))
    (T : Matrix (Fin n) (Fin n) ℝ) : ℝ :=
  sInf {v : ℝ | ∃ lam : ℝ, 0 < lam ∧ v = Metric.infDist μ (frameFiber (lam • T)) ^ 2}

/-- Definitional expansion of `MeasureTheory.rayDistSq`. -/
theorem rayDistSq_def (μ : TauCeti.WassersteinSpace 2 (EuclideanSpace ℝ (Fin n)))
    (T : Matrix (Fin n) (Fin n) ℝ) :
    rayDistSq μ T =
      sInf {v : ℝ | ∃ lam : ℝ, 0 < lam ∧ v = Metric.infDist μ (frameFiber (lam • T)) ^ 2} := rfl

private lemma posDef_cfc_sqrt_aux {M : Matrix (Fin n) (Fin n) ℝ} (hM : M.PosDef) :
    (CFC.sqrt M).PosDef :=
  (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg M)).posDef_iff_isUnit.mpr
    (hM.isStrictlyPositive.isUnit_cfcSqrt M)

private lemma posSemidef_sqrt_conj_aux (S : Matrix (Fin n) (Fin n) ℝ)
    {T : Matrix (Fin n) (Fin n) ℝ} (hT : T.PosSemidef) :
    (CFC.sqrt S * T * CFC.sqrt S).PosSemidef := by
  simpa only [(Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg S)).isHermitian.eq] using
    hT.conjTranspose_mul_mul_same (CFC.sqrt S)

private lemma posDef_sqrt_conj_aux {S T : Matrix (Fin n) (Fin n) ℝ}
    (hS : S.PosDef) (hT : T.PosDef) : (CFC.sqrt S * T * CFC.sqrt S).PosDef := by
  have hR := posDef_cfc_sqrt_aux hS
  rw [← Matrix.congruenceMap_of_isHermitian T hR.isHermitian]
  exact Matrix.posDef_congruenceMap hT hR.isUnit

private lemma trace_pos_of_posDef_aux [NeZero n] {M : Matrix (Fin n) (Fin n) ℝ} (hM : M.PosDef) :
    0 < M.trace := by
  rw [Matrix.trace]
  refine Finset.sum_pos (fun i _ ↦ ?_) ⟨⟨0, NeZero.pos n⟩, Finset.mem_univ _⟩
  let e : Fin n → ℝ := Pi.single i 1
  have he : e ≠ 0 := fun h0 ↦ by simpa [e] using congrFun h0 i
  simpa [e, Matrix.diag_apply, Matrix.mulVec_single_one] using hM.dotProduct_mulVec_pos he

private lemma cfc_sqrt_conj_smul_aux {S T : Matrix (Fin n) (Fin n) ℝ} (hT : T.PosSemidef)
    {c : ℝ} (hc : 0 ≤ c) :
    CFC.sqrt (CFC.sqrt S * (c • T) * CFC.sqrt S) =
      Real.sqrt c • CFC.sqrt (CFC.sqrt S * T * CFC.sqrt S) := by
  let M := CFC.sqrt S * T * CFC.sqrt S
  rw [Matrix.mul_smul, Matrix.smul_mul]
  refine CFC.sqrt_unique ?_ (smul_nonneg (Real.sqrt_nonneg c) (CFC.sqrt_nonneg M))
  rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, Real.mul_self_sqrt hc,
    CFC.sqrt_mul_sqrt_self M (posSemidef_sqrt_conj_aux S hT).nonneg]

/-- Positive-definiteness of `wassersteinFrameMap n μ` characterizes `μ ∈ probFrameSpace n`. -/
theorem posDef_wassersteinFrameMap_iff
    {μ : TauCeti.WassersteinSpace 2 (EuclideanSpace ℝ (Fin n))} :
    (wassersteinFrameMap n μ).PosDef ↔ μ ∈ probFrameSpace n := by
  rw [probFrameSpace_eq_preimage_posDef, mem_preimage, mem_ofPred_eq]

/-- In positive dimension `n ≠ 0`, `rayMinScale S T > 0` for positive-definite `S` and `T`. -/
theorem rayMinScale_pos [NeZero n] {S T : Matrix (Fin n) (Fin n) ℝ}
    (hS : S.PosDef) (hT : T.PosDef) : 0 < rayMinScale S T :=
  div_pos (trace_pos_of_posDef_aux (posDef_cfc_sqrt_aux (posDef_sqrt_conj_aux hS hT)))
    (trace_pos_of_posDef_aux hT)

/-- In positive dimension `n ≠ 0`, both `T.trace` and `rayMinScale (wassersteinFrameMap n μ) T` are
strictly positive for every `μ ∈ probFrameSpace n` and positive-definite `T`. -/
theorem trace_pos_and_rayMinScale_pos [NeZero n]
    {μ : TauCeti.WassersteinSpace 2 (EuclideanSpace ℝ (Fin n))} (hμ : μ ∈ probFrameSpace n)
    {T : Matrix (Fin n) (Fin n) ℝ} (hT : T.PosDef) :
    0 < T.trace ∧ 0 < rayMinScale (wassersteinFrameMap n μ) T :=
  ⟨trace_pos_of_posDef_aux hT, rayMinScale_pos (posDef_wassersteinFrameMap_iff.mpr hμ) hT⟩

/-- Pushing `μ ∈ probFrameSpace n` forward by `rayMinScale S_μ T • optimalPushMatrix S_μ T` lands in
`frameFiber (rayMinScale S_μ T ^ 2 • T)` whenever `T` is positive semidefinite. -/
theorem wassersteinLinearMap_rayMinScale_mem_frameFiber
    {μ : TauCeti.WassersteinSpace 2 (EuclideanSpace ℝ (Fin n))} (hμ : μ ∈ probFrameSpace n)
    {T : Matrix (Fin n) (Fin n) ℝ} (hT : T.PosSemidef) :
    wassersteinLinearMap
        (rayMinScale (wassersteinFrameMap n μ) T •
          Matrix.optimalPushMatrix (wassersteinFrameMap n μ) T) μ ∈
      frameFiber (rayMinScale (wassersteinFrameMap n μ) T ^ 2 • T) := by
  set S := wassersteinFrameMap n μ
  set c := rayMinScale S T
  set A := Matrix.optimalPushMatrix S T
  have hS : S.PosDef := posDef_wassersteinFrameMap_iff.mpr hμ
  have hcA_herm : (c • A).IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_smul, star_trivial,
      (Matrix.isHermitian_optimalPushMatrix S T).eq]
  have hmem := wassersteinLinearMap_mem_frameFiber hcA_herm (mem_frameFiber_iff.mpr rfl :
    μ ∈ frameFiber S)
  have hmul : (c • A) * S * (c • A) = c ^ 2 • T := by
    rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul, smul_smul, ← sq,
      Matrix.optimalPushMatrix_mul_mul_self hS hT]
  rwa [hmul] at hmem

/-- Exact quadratic completion-of-squares formula for `Metric.infDist μ (frameFiber (lam • T)) ^ 2`
along the ray `lam > 0`. -/
theorem infDist_frameFiber_smul_sq [NeZero n]
    {μ : TauCeti.WassersteinSpace 2 (EuclideanSpace ℝ (Fin n))} (hμ : μ ∈ probFrameSpace n)
    {T : Matrix (Fin n) (Fin n) ℝ} (hT : T.PosDef) {lam : ℝ} (hlam : 0 < lam) :
    Metric.infDist μ (frameFiber (lam • T)) ^ 2 =
      ((wassersteinFrameMap n μ).trace -
          (CFC.sqrt (CFC.sqrt (wassersteinFrameMap n μ) * T *
            CFC.sqrt (wassersteinFrameMap n μ))).trace ^ 2 / T.trace) +
        T.trace * (Real.sqrt lam - rayMinScale (wassersteinFrameMap n μ) T) ^ 2 := by
  set S := wassersteinFrameMap n μ
  have hS : S.PosDef := posDef_wassersteinFrameMap_iff.mpr hμ
  have hT_tr : 0 < T.trace := trace_pos_of_posDef_aux hT
  have hinf := (dist_optimalPushMatrix_and_unique_minimizer hS (hT.smul hlam)
    (mem_frameFiber_iff.mpr rfl)).2.1
  rw [hinf, Matrix.frameBuresDist_sq hS.posSemidef (hT.smul hlam).posSemidef,
    cfc_sqrt_conj_smul_aux hT.posSemidef hlam.le, Matrix.trace_smul, Matrix.trace_smul,
    smul_eq_mul, smul_eq_mul, rayMinScale_def]
  generalize hr : Real.sqrt lam = r
  have hlam_eq : lam = r ^ 2 := by rw [← hr, Real.sq_sqrt hlam.le]
  rw [hlam_eq]
  field_simp [hT_tr.ne']
  ring

/-- Squared distance to the ray `ℝ_+ T` equals the explicit trace residual
`tr(S_μ) - tr((S_μ^{1/2} T S_μ^{1/2})^{1/2})^2 / tr(T)`. -/
theorem rayDistSq_eq_trace_sub [NeZero n]
    {μ : TauCeti.WassersteinSpace 2 (EuclideanSpace ℝ (Fin n))} (hμ : μ ∈ probFrameSpace n)
    {T : Matrix (Fin n) (Fin n) ℝ} (hT : T.PosDef) :
    rayDistSq μ T =
      (wassersteinFrameMap n μ).trace -
        (CFC.sqrt (CFC.sqrt (wassersteinFrameMap n μ) * T *
          CFC.sqrt (wassersteinFrameMap n μ))).trace ^ 2 / T.trace := by
  obtain ⟨hT_tr, hc_pos⟩ := trace_pos_and_rayMinScale_pos hμ hT
  set c := rayMinScale (wassersteinFrameMap n μ) T
  rw [rayDistSq_def]
  refine IsLeast.csInf_eq ⟨⟨c ^ 2, sq_pos_of_pos hc_pos, ?_⟩, ?_⟩
  · rw [infDist_frameFiber_smul_sq hμ hT (sq_pos_of_pos hc_pos), Real.sqrt_sq hc_pos.le, sub_self,
      zero_pow two_ne_zero, mul_zero, add_zero]
  · rintro v ⟨lam, hlam, rfl⟩
    rw [infDist_frameFiber_smul_sq hμ hT hlam]
    linarith [mul_nonneg hT_tr.le (sq_nonneg (Real.sqrt lam - c))]

/-- The ray infimum `rayDistSq μ T` is attained by pushing `μ` forward along
`rayMinScale S_μ T • Matrix.optimalPushMatrix S_μ T`. -/
theorem rayDistSq_eq_dist_sq [NeZero n]
    {μ : TauCeti.WassersteinSpace 2 (EuclideanSpace ℝ (Fin n))} (hμ : μ ∈ probFrameSpace n)
    {T : Matrix (Fin n) (Fin n) ℝ} (hT : T.PosDef) :
    rayDistSq μ T =
      dist μ (wassersteinLinearMap
        (rayMinScale (wassersteinFrameMap n μ) T •
          Matrix.optimalPushMatrix (wassersteinFrameMap n μ) T) μ) ^ 2 := by
  set S := wassersteinFrameMap n μ
  set c := rayMinScale S T
  have hS : S.PosDef := posDef_wassersteinFrameMap_iff.mpr hμ
  have hc_pos : 0 < c := (trace_pos_and_rayMinScale_pos hμ hT).2
  have hopt := dist_optimalPushMatrix_and_unique_minimizer hS (hT.smul (sq_pos_of_pos hc_pos))
    (mem_frameFiber_iff.mpr rfl)
  have hsmul : Matrix.optimalPushMatrix S (c ^ 2 • T) = c • Matrix.optimalPushMatrix S T := by
    rw [Matrix.optimalPushMatrix_smul_right hT.posSemidef (sq_nonneg c), Real.sqrt_sq hc_pos.le]
  have hd : dist μ (wassersteinLinearMap (c • Matrix.optimalPushMatrix S T) μ) =
      Metric.infDist μ (frameFiber (c ^ 2 • T)) := by rw [← hsmul, hopt.1, hopt.2.1]
  rw [hd, infDist_frameFiber_smul_sq hμ hT (sq_pos_of_pos hc_pos), Real.sqrt_sq hc_pos.le,
    sub_self, zero_pow two_ne_zero, mul_zero, add_zero, rayDistSq_eq_trace_sub hμ hT]

/-- Lower bound `rayDistSq μ T ≤ dist μ ν ^ 2` for every `lam > 0` and `ν ∈ frameFiber (lam • T)`.
-/
theorem rayDistSq_le_dist_sq [NeZero n]
    {μ ν : TauCeti.WassersteinSpace 2 (EuclideanSpace ℝ (Fin n))} (hμ : μ ∈ probFrameSpace n)
    {T : Matrix (Fin n) (Fin n) ℝ} (hT : T.PosDef) {lam : ℝ} (hlam : 0 < lam)
    (hν : ν ∈ frameFiber (lam • T)) :
    rayDistSq μ T ≤ dist μ ν ^ 2 := by
  have hT_tr : 0 < T.trace := (trace_pos_and_rayMinScale_pos hμ hT).1
  have hinf_le : Metric.infDist μ (frameFiber (lam • T)) ^ 2 ≤ dist μ ν ^ 2 :=
    pow_le_pow_left₀ Metric.infDist_nonneg (Metric.infDist_le_dist_of_mem hν) 2
  rw [infDist_frameFiber_smul_sq hμ hT hlam, ← rayDistSq_eq_trace_sub hμ hT] at hinf_le
  have hnn := mul_nonneg hT_tr.le
    (sq_nonneg (Real.sqrt lam - rayMinScale (wassersteinFrameMap n μ) T))
  linarith

/-- Strict uniqueness on the ray fibers: for `lam > 0` and `ν ∈ frameFiber (lam • T)`, equality
`dist μ ν ^ 2 = rayDistSq μ T` holds if and only if `lam = rayMinScale S_μ T ^ 2` and
`ν = wassersteinLinearMap (rayMinScale S_μ T • Matrix.optimalPushMatrix S_μ T) μ`. -/
theorem dist_sq_eq_rayDistSq_iff [NeZero n]
    {μ ν : TauCeti.WassersteinSpace 2 (EuclideanSpace ℝ (Fin n))} (hμ : μ ∈ probFrameSpace n)
    {T : Matrix (Fin n) (Fin n) ℝ} (hT : T.PosDef) {lam : ℝ} (hlam : 0 < lam)
    (hν : ν ∈ frameFiber (lam • T)) :
    dist μ ν ^ 2 = rayDistSq μ T ↔
      lam = rayMinScale (wassersteinFrameMap n μ) T ^ 2 ∧
        ν = wassersteinLinearMap
          (rayMinScale (wassersteinFrameMap n μ) T •
            Matrix.optimalPushMatrix (wassersteinFrameMap n μ) T) μ := by
  set S := wassersteinFrameMap n μ
  set c := rayMinScale S T
  have hS : S.PosDef := posDef_wassersteinFrameMap_iff.mpr hμ
  obtain ⟨hT_tr, hc_pos⟩ := trace_pos_and_rayMinScale_pos hμ hT
  constructor
  · intro heq
    have hinf_le : Metric.infDist μ (frameFiber (lam • T)) ^ 2 ≤ dist μ ν ^ 2 :=
      pow_le_pow_left₀ Metric.infDist_nonneg (Metric.infDist_le_dist_of_mem hν) 2
    have hquad := infDist_frameFiber_smul_sq hμ hT hlam
    rw [← rayDistSq_eq_trace_sub hμ hT] at hquad
    have hterm_zero : T.trace * (Real.sqrt lam - c) ^ 2 = 0 := by
      linarith [mul_nonneg hT_tr.le (sq_nonneg (Real.sqrt lam - c))]
    have hsqrt_eq : Real.sqrt lam = c :=
      sub_eq_zero.mp (sq_eq_zero_iff.mp ((mul_eq_zero.mp hterm_zero).resolve_left hT_tr.ne'))
    have hlam_eq : lam = c ^ 2 := by rw [← Real.sq_sqrt hlam.le, hsqrt_eq]
    have hd_eq : dist μ ν = Metric.infDist μ (frameFiber (lam • T)) :=
      (sq_eq_sq₀ dist_nonneg Metric.infDist_nonneg).mp (by linarith)
    set A := Matrix.optimalPushMatrix S (lam • T)
    have hA : A.PosDef := Matrix.posDef_optimalPushMatrix hS (hT.smul hlam)
    have hASA : A * S * A = lam • T :=
      Matrix.optimalPushMatrix_mul_mul_self hS (hT.smul hlam).posSemidef
    have hopt := dist_optimalPushMatrix_and_unique_minimizer hS (hT.smul hlam)
      (mem_frameFiber_iff.mpr rfl)
    have hν_eq : ν = wassersteinLinearMap A μ :=
      (dist_eq_dist_wassersteinLinearMap_iff hA (mem_frameFiber_iff.mpr rfl)
        (hASA.symm ▸ hν)).mp (hd_eq.trans (hopt.2.1.trans hopt.1.symm))
    dsimp only [A] at hν_eq
    rw [hlam_eq, Matrix.optimalPushMatrix_smul_right hT.posSemidef (sq_nonneg c),
      Real.sqrt_sq hc_pos.le] at hν_eq
    exact ⟨hlam_eq, hν_eq⟩
  · rintro ⟨_, rfl⟩
    exact (rayDistSq_eq_dist_sq hμ hT).symm

/-- Unique ray-minimizer theorem on the union of positive-ray fibers
`⋃ (lam : ℝ) (_ : 0 < lam), frameFiber (lam • T)`. -/
theorem existsUnique_mem_biUnion_ray_dist_sq_eq_rayDistSq [NeZero n]
    {μ : TauCeti.WassersteinSpace 2 (EuclideanSpace ℝ (Fin n))} (hμ : μ ∈ probFrameSpace n)
    {T : Matrix (Fin n) (Fin n) ℝ} (hT : T.PosDef) :
    ∃! ν : TauCeti.WassersteinSpace 2 (EuclideanSpace ℝ (Fin n)),
      ν ∈ (⋃ (lam : ℝ) (_ : 0 < lam), frameFiber (lam • T)) ∧
        dist μ ν ^ 2 = rayDistSq μ T := by
  set S := wassersteinFrameMap n μ
  set c := rayMinScale S T
  set ν₀ := wassersteinLinearMap (c • Matrix.optimalPushMatrix S T) μ
  have hc_pos : 0 < c := (trace_pos_and_rayMinScale_pos hμ hT).2
  refine ⟨ν₀, ⟨mem_iUnion₂.mpr ⟨c ^ 2, sq_pos_of_pos hc_pos,
      wassersteinLinearMap_rayMinScale_mem_frameFiber hμ hT.posSemidef⟩,
    (rayDistSq_eq_dist_sq hμ hT).symm⟩, ?_⟩
  rintro ν ⟨hmem, hd⟩
  obtain ⟨lam, hlam, hν⟩ := mem_iUnion₂.mp hmem
  exact ((dist_sq_eq_rayDistSq_iff hμ hT hlam hν).mp hd).2

/-- Specialization of `rayMinScale` to `T = 1`:
`rayMinScale S 1 = (CFC.sqrt S).trace / (n : ℝ)` for positive-semidefinite `S`. -/
theorem rayMinScale_one {S : Matrix (Fin n) (Fin n) ℝ} (hS : S.PosSemidef) :
    rayMinScale S 1 = (CFC.sqrt S).trace / (n : ℝ) := by
  have hmid : CFC.sqrt (CFC.sqrt S * 1 * CFC.sqrt S) = CFC.sqrt S := by
    rw [Matrix.mul_one, CFC.sqrt_mul_sqrt_self S hS.nonneg]
  rw [rayMinScale_def, hmid, Matrix.trace_one, Fintype.card_fin]

/-- For positive-definite `S`, `Matrix.optimalPushMatrix S 1 = (CFC.sqrt S)⁻¹`. -/
theorem optimalPushMatrix_one_right {S : Matrix (Fin n) (Fin n) ℝ} (hS : S.PosDef) :
    Matrix.optimalPushMatrix S 1 = (CFC.sqrt S)⁻¹ := by
  let _ : Invertible (CFC.sqrt S) := (posDef_cfc_sqrt_aux hS).isUnit.invertible
  rw [Matrix.optimalPushMatrix_of_posDef hS 1, Matrix.mul_one,
    CFC.sqrt_mul_sqrt_self S hS.posSemidef.nonneg, Matrix.inv_mul_of_invertible, Matrix.one_mul]

/-- Characterization of tight probabilistic frames in `WassersteinSpace 2`: `ν` is a tight
probabilistic frame with bound `A` if and only if `0 < A` and `ν ∈ frameFiber (A • 1)`. -/
theorem isTightProbFrame_toMeasure_iff {A : ℝ}
    {ν : TauCeti.WassersteinSpace 2 (EuclideanSpace ℝ (Fin n))} :
    IsTightProbFrame A (ν.toProbabilityMeasure : Measure (EuclideanSpace ℝ (Fin n))) ↔
      0 < A ∧ ν ∈ frameFiber (A • 1) := by
  rw [isTightProbFrame_iff_probFrameOp_eq_smul_one, mem_frameFiber_iff, wassersteinFrameMap_apply]
  have hclm (M : Measure (EuclideanSpace ℝ (Fin n))) :
      Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ) (probFrameMatrix M) = probFrameOp M := by
    ext x : 1
    have hx : (Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ) (probFrameMatrix M)) x =
        (probFrameMatrix M).toEuclideanLin x := rfl
    rw [hx, toEuclideanLin_probFrameMatrix]; rfl
  refine ⟨fun ⟨_, _, hA, hop⟩ ↦ ⟨hA, ?_⟩,
    fun ⟨hA, hmat⟩ ↦ ⟨inferInstance, ν.hasFiniteMoment, hA, ?_⟩⟩
  · apply EquivLike.injective (Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ))
    rw [hclm, hop, map_smul, map_one]
  · rw [← hclm, hmat, map_smul, map_one]

/-- Unique closest tight probabilistic frame to `μ ∈ probFrameSpace n` (`n ≠ 0`):
`ν₀ = wassersteinLinearMap (rayMinScale S_μ 1 • (CFC.sqrt S_μ)⁻¹) μ` is a tight probabilistic frame
with bound `rayMinScale S_μ 1 ^ 2` and strictly minimizes `W_2(μ, ν)` among all tight probabilistic
frames `ν`. -/
theorem closest_tightProbFrame_unique [NeZero n]
    {μ : TauCeti.WassersteinSpace 2 (EuclideanSpace ℝ (Fin n))} (hμ : μ ∈ probFrameSpace n) :
    IsTightProbFrame (rayMinScale (wassersteinFrameMap n μ) 1 ^ 2)
      ((wassersteinLinearMap
          (rayMinScale (wassersteinFrameMap n μ) 1 •
            (CFC.sqrt (wassersteinFrameMap n μ))⁻¹) μ).toProbabilityMeasure :
        Measure (EuclideanSpace ℝ (Fin n))) ∧
    rayDistSq μ 1 =
      dist μ (wassersteinLinearMap
        (rayMinScale (wassersteinFrameMap n μ) 1 •
          (CFC.sqrt (wassersteinFrameMap n μ))⁻¹) μ) ^ 2 ∧
    rayDistSq μ 1 =
      (wassersteinFrameMap n μ).trace -
        (CFC.sqrt (wassersteinFrameMap n μ)).trace ^ 2 / (n : ℝ) ∧
    ∀ (A : ℝ) (ν : TauCeti.WassersteinSpace 2 (EuclideanSpace ℝ (Fin n))),
      IsTightProbFrame A (ν.toProbabilityMeasure : Measure (EuclideanSpace ℝ (Fin n))) →
        dist μ (wassersteinLinearMap
            (rayMinScale (wassersteinFrameMap n μ) 1 •
              (CFC.sqrt (wassersteinFrameMap n μ))⁻¹) μ) ≤ dist μ ν ∧
          (dist μ ν =
              dist μ (wassersteinLinearMap
                (rayMinScale (wassersteinFrameMap n μ) 1 •
                  (CFC.sqrt (wassersteinFrameMap n μ))⁻¹) μ) ↔
            A = rayMinScale (wassersteinFrameMap n μ) 1 ^ 2 ∧
              ν = wassersteinLinearMap
                (rayMinScale (wassersteinFrameMap n μ) 1 •
                  (CFC.sqrt (wassersteinFrameMap n μ))⁻¹) μ) := by
  set S := wassersteinFrameMap n μ
  set c := rayMinScale S 1
  have hS : S.PosDef := posDef_wassersteinFrameMap_iff.mpr hμ
  have hc_pos : 0 < c := (trace_pos_and_rayMinScale_pos hμ Matrix.PosDef.one).2
  have hopt_one : Matrix.optimalPushMatrix S 1 = (CFC.sqrt S)⁻¹ := optimalPushMatrix_one_right hS
  have hmem₀ : wassersteinLinearMap (c • (CFC.sqrt S)⁻¹) μ ∈ frameFiber (c ^ 2 • 1) := by
    rw [← hopt_one]
    exact wassersteinLinearMap_rayMinScale_mem_frameFiber hμ Matrix.PosSemidef.one
  have htight₀ : IsTightProbFrame (c ^ 2)
      ((wassersteinLinearMap (c • (CFC.sqrt S)⁻¹) μ).toProbabilityMeasure :
        Measure (EuclideanSpace ℝ (Fin n))) :=
    isTightProbFrame_toMeasure_iff.mpr ⟨sq_pos_of_pos hc_pos, hmem₀⟩
  have hray_dist : rayDistSq μ 1 = dist μ (wassersteinLinearMap (c • (CFC.sqrt S)⁻¹) μ) ^ 2 := by
    rw [rayDistSq_eq_dist_sq hμ Matrix.PosDef.one, hopt_one]
  have hray_tr : rayDistSq μ 1 = S.trace - (CFC.sqrt S).trace ^ 2 / (n : ℝ) := by
    have hmid : CFC.sqrt (CFC.sqrt S * 1 * CFC.sqrt S) = CFC.sqrt S := by
      rw [Matrix.mul_one, CFC.sqrt_mul_sqrt_self S hS.posSemidef.nonneg]
    rw [rayDistSq_eq_trace_sub hμ Matrix.PosDef.one, hmid, Matrix.trace_one, Fintype.card_fin]
  refine ⟨htight₀, hray_dist, hray_tr, fun A ν hν_tight ↦ ?_⟩
  obtain ⟨hA_pos, hν_fib⟩ := isTightProbFrame_toMeasure_iff.mp hν_tight
  have hle_sq : dist μ (wassersteinLinearMap (c • (CFC.sqrt S)⁻¹) μ) ^ 2 ≤ dist μ ν ^ 2 := by
    rw [← hray_dist]; exact rayDistSq_le_dist_sq hμ Matrix.PosDef.one hA_pos hν_fib
  refine ⟨(sq_le_sq₀ dist_nonneg dist_nonneg).mp hle_sq, ?_⟩
  rw [← sq_eq_sq₀ dist_nonneg dist_nonneg, ← hray_dist,
    dist_sq_eq_rayDistSq_iff hμ Matrix.PosDef.one hA_pos hν_fib, hopt_one]

end RayMinimization

/-! ### 2. Convexity and `W_2`-path-connectedness of `P_S`, `P_2`, and `P_{++}` -/

section ConvexityAndPathConnectedness
variable {n : ℕ}

/-- Measure-level fiber of probability measures on `EuclideanSpace ℝ (Fin n)` with finite second
moment and frame matrix `S`. -/
def frameMeasureFiber (S : Matrix (Fin n) (Fin n) ℝ) :
    Set (Measure (EuclideanSpace ℝ (Fin n))) :=
  {μ | IsProbabilityMeasure μ ∧ TauCeti.HasFiniteMoment 2 μ ∧ probFrameMatrix μ = S}

/-- Definitional expansion of `MeasureTheory.frameMeasureFiber`. -/
theorem frameMeasureFiber_def (S : Matrix (Fin n) (Fin n) ℝ) :
    frameMeasureFiber S =
      {μ | IsProbabilityMeasure μ ∧ TauCeti.HasFiniteMoment 2 μ ∧ probFrameMatrix μ = S} := rfl

@[simp, grind =]
theorem mem_frameMeasureFiber_iff {S : Matrix (Fin n) (Fin n) ℝ}
    {μ : Measure (EuclideanSpace ℝ (Fin n))} :
    μ ∈ frameMeasureFiber S ↔
      IsProbabilityMeasure μ ∧ TauCeti.HasFiniteMoment 2 μ ∧ probFrameMatrix μ = S := Iff.rfl

/-- For every positive-semidefinite matrix `S`, `frameMeasureFiber S` is nonempty. -/
theorem frameMeasureFiber_nonempty {S : Matrix (Fin n) (Fin n) ℝ} (hS : S.PosSemidef) :
    (frameMeasureFiber S).Nonempty := by
  obtain ⟨μ, hμ⟩ := frameFiber_nonempty hS
  refine ⟨(μ.toProbabilityMeasure : Measure (EuclideanSpace ℝ (Fin n))),
    inferInstance, μ.hasFiniteMoment, ?_⟩
  rwa [mem_frameFiber_iff, wassersteinFrameMap_apply] at hμ

private lemma probFrameMatrix_smul_add_smul_ennreal {a b : ℝ≥0∞} (ha : a ≠ ∞) (hb : b ≠ ∞)
    {μ ν : Measure (EuclideanSpace ℝ (Fin n))} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (hμ : TauCeti.HasFiniteMoment 2 μ) (hν : TauCeti.HasFiniteMoment 2 ν) :
    probFrameMatrix (a • μ + b • ν) =
      a.toReal • probFrameMatrix μ + b.toReal • probFrameMatrix ν := by
  let _ : IsFiniteMeasure (a • μ) := Measure.smul_finite μ ha
  let _ : IsFiniteMeasure (b • ν) := Measure.smul_finite ν hb
  have hmom : TauCeti.HasFiniteMoment 2 (a • μ + b • ν) :=
    (hμ.smul_measure ha).add_measure (hν.smul_measure hb)
  rw [probFrameMatrix_eq_secondMomentMatrix hmom, probFrameMatrix_eq_secondMomentMatrix hμ,
    probFrameMatrix_eq_secondMomentMatrix hν]
  ext i j
  have hint_μ : Integrable (fun x : EuclideanSpace ℝ (Fin n) ↦ x i * x j) μ :=
    ((EuclideanSpace.proj (𝕜 := ℝ) i).comp_memLp' hμ.memLp_id).integrable_mul
      ((EuclideanSpace.proj (𝕜 := ℝ) j).comp_memLp' hμ.memLp_id)
  have hint_ν : Integrable (fun x : EuclideanSpace ℝ (Fin n) ↦ x i * x j) ν :=
    ((EuclideanSpace.proj (𝕜 := ℝ) i).comp_memLp' hν.memLp_id).integrable_mul
      ((EuclideanSpace.proj (𝕜 := ℝ) j).comp_memLp' hν.memLp_id)
  simp only [ProbabilityTheory.secondMomentMatrix_apply, Matrix.add_apply, Matrix.smul_apply,
    id_eq, smul_eq_mul]
  rw [integral_add_measure (hint_μ.smul_measure ha) (hint_ν.smul_measure hb),
    integral_smul_measure, integral_smul_measure, smul_eq_mul, smul_eq_mul]

private lemma prob_and_moment_nnreal_smul_add_smul
    {μ ν : Measure (EuclideanSpace ℝ (Fin n))} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hμ : TauCeti.HasFiniteMoment 2 μ) (hν : TauCeti.HasFiniteMoment 2 ν)
    {a b : ℝ≥0} (hab : a + b = 1) :
    IsProbabilityMeasure (a • μ + b • ν) ∧ TauCeti.HasFiniteMoment 2 (a • μ + b • ν) := by
  have hab_enn : (a : ℝ≥0∞) + (b : ℝ≥0∞) = 1 := by exact_mod_cast hab
  let _ : IsFiniteMeasure ((b : ℝ≥0∞) • ν) := Measure.smul_finite ν ENNReal.coe_ne_top
  refine ⟨by simpa only [Measure.coe_nnreal_smul] using
      TauCeti.MeasureTheory.isProbabilityMeasure_smul_add_smul hab_enn μ ν,
    by simpa only [Measure.coe_nnreal_smul] using
      (hμ.smul_measure (c := (a : ℝ≥0∞)) ENNReal.coe_ne_top).add_measure
        (hν.smul_measure (c := (b : ℝ≥0∞)) ENNReal.coe_ne_top)⟩

private lemma convex_mem_ofReal_smul_add_smul {F : Set (Measure (EuclideanSpace ℝ (Fin n)))}
    (hF : Convex ℝ≥0 F) {μ ν : Measure (EuclideanSpace ℝ (Fin n))} (hμ : μ ∈ F) (hν : ν ∈ F)
    {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    ENNReal.ofReal (1 - t) • μ + ENNReal.ofReal t • ν ∈ F := by
  let a : ℝ≥0 := ⟨1 - t, sub_nonneg.mpr ht.2⟩
  let b : ℝ≥0 := ⟨t, ht.1⟩
  have hab : a + b = 1 := Subtype.ext (sub_add_cancel 1 t)
  rw [ENNReal.ofReal_eq_coe_nnreal (sub_nonneg.mpr ht.2), ENNReal.ofReal_eq_coe_nnreal ht.1,
    Measure.coe_nnreal_smul, Measure.coe_nnreal_smul]
  exact (convex_iff_add_mem.mp hF) hμ hν zero_le zero_le hab

/-- `Convex ℝ≥0` of the measure-level fiber `frameMeasureFiber S`. -/
theorem convex_frameMeasureFiber (S : Matrix (Fin n) (Fin n) ℝ) :
    Convex ℝ≥0 (frameMeasureFiber S) := by
  rw [convex_iff_add_mem]
  intro μ ⟨hμ_prob, hμ_mom, hμ_S⟩ ν ⟨hν_prob, hν_mom, hν_S⟩ a b _ _ hab
  obtain ⟨hp, hm⟩ := prob_and_moment_nnreal_smul_add_smul hμ_mom hν_mom hab
  refine ⟨hp, hm, ?_⟩
  rw [← Measure.coe_nnreal_smul, ← Measure.coe_nnreal_smul,
    probFrameMatrix_smul_add_smul_ennreal ENNReal.coe_ne_top ENNReal.coe_ne_top hμ_mom hν_mom,
    ENNReal.coe_toReal, ENNReal.coe_toReal, hμ_S, hν_S, ← add_smul,
    show (a : ℝ) + (b : ℝ) = 1 by exact_mod_cast hab, one_smul]

/-- Real `[0, 1]` convex-combination closure of `frameMeasureFiber S`. -/
theorem ofReal_smul_add_smul_mem_frameMeasureFiber {S : Matrix (Fin n) (Fin n) ℝ}
    {μ ν : Measure (EuclideanSpace ℝ (Fin n))} (hμ : μ ∈ frameMeasureFiber S)
    (hν : ν ∈ frameMeasureFiber S) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    ENNReal.ofReal (1 - t) • μ + ENNReal.ofReal t • ν ∈ frameMeasureFiber S :=
  convex_mem_ofReal_smul_add_smul (convex_frameMeasureFiber S) hμ hν ht

/-- `Convex ℝ≥0` of the space `{μ | IsProbabilityMeasure μ ∧ HasFiniteMoment 2 μ}` of probability
measures with finite second moment. -/
theorem convex_probMeasures_hasFiniteMoment_two (n : ℕ) :
    Convex ℝ≥0 {μ : Measure (EuclideanSpace ℝ (Fin n)) |
      IsProbabilityMeasure μ ∧ TauCeti.HasFiniteMoment 2 μ} := by
  rw [convex_iff_add_mem]
  intro μ ⟨hμ_prob, hμ_mom⟩ ν ⟨hν_prob, hν_mom⟩ a b _ _ hab
  exact prob_and_moment_nnreal_smul_add_smul hμ_mom hν_mom hab

/-- Real `[0, 1]` convex-combination closure of finite-second-moment probability measures. -/
theorem ofReal_smul_add_smul_isProbabilityMeasure_and_hasFiniteMoment_two
    {μ ν : Measure (EuclideanSpace ℝ (Fin n))} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hμ : TauCeti.HasFiniteMoment 2 μ) (hν : TauCeti.HasFiniteMoment 2 ν)
    {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    IsProbabilityMeasure (ENNReal.ofReal (1 - t) • μ + ENNReal.ofReal t • ν) ∧
      TauCeti.HasFiniteMoment 2 (ENNReal.ofReal (1 - t) • μ + ENNReal.ofReal t • ν) :=
  convex_mem_ofReal_smul_add_smul (convex_probMeasures_hasFiniteMoment_two n)
    ⟨inferInstance, hμ⟩ ⟨inferInstance, hν⟩ ht

/-- `Convex ℝ≥0` of the set `{μ | IsProbFrame μ}` of probabilistic frames. -/
theorem convex_setOf_isProbFrame (n : ℕ) :
    Convex ℝ≥0 {μ : Measure (EuclideanSpace ℝ (Fin n)) | IsProbFrame μ} := by
  rw [convex_iff_add_mem]
  intro μ hμ ν hν a b _ _ hab
  have hμ_prob := hμ.isProbabilityMeasure; have hν_prob := hν.isProbabilityMeasure
  obtain ⟨hp, hm⟩ := prob_and_moment_nnreal_smul_add_smul hμ.hasFiniteMoment hν.hasFiniteMoment hab
  refine (posDef_probFrameMatrix_iff hp hm).mp ?_
  rw [← Measure.coe_nnreal_smul, ← Measure.coe_nnreal_smul,
    probFrameMatrix_smul_add_smul_ennreal ENNReal.coe_ne_top ENNReal.coe_ne_top
      hμ.hasFiniteMoment hν.hasFiniteMoment, ENNReal.coe_toReal, ENNReal.coe_toReal]
  have hSμ := (posDef_probFrameMatrix_iff hμ_prob hμ.hasFiniteMoment).mpr hμ
  have hSν := (posDef_probFrameMatrix_iff hν_prob hν.hasFiniteMoment).mpr hν
  rcases eq_or_lt_of_le (NNReal.coe_nonneg a) with ha0 | ha_pos
  · have hb1 : (b : ℝ) = 1 := by
      have hsum : (a : ℝ) + (b : ℝ) = 1 := by exact_mod_cast hab
      linarith
    rw [← ha0, zero_smul, zero_add, hb1, one_smul]
    exact hSν
  · exact (hSμ.smul ha_pos).add_posSemidef (hSν.posSemidef.smul (NNReal.coe_nonneg b))

/-- Real `[0, 1]` convex-combination closure of `IsProbFrame`. -/
theorem isProbFrame_ofReal_smul_add_smul {μ ν : Measure (EuclideanSpace ℝ (Fin n))}
    (hμ : IsProbFrame μ) (hν : IsProbFrame ν) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    IsProbFrame (ENNReal.ofReal (1 - t) • μ + ENNReal.ofReal t • ν) :=
  convex_mem_ofReal_smul_add_smul (convex_setOf_isProbFrame n) hμ hν ht

private lemma ofReal_one_sub_add_ofReal_unitInterval (t : unitInterval) :
    ENNReal.ofReal (1 - (t : ℝ)) + ENNReal.ofReal (t : ℝ) = 1 := by
  rw [← ENNReal.ofReal_add (sub_nonneg.mpr t.2.2) t.2.1, sub_add_cancel, ENNReal.ofReal_one]

/-- Affine measure-mixture curve `t ↦ (1 - t) μ + t ν` in
`TauCeti.WassersteinSpace 2 (EuclideanSpace ℝ (Fin n))` indexed by `unitInterval`. -/
def wassersteinMixturePath (μ ν : TauCeti.WassersteinSpace 2 (EuclideanSpace ℝ (Fin n)))
    (t : unitInterval) : TauCeti.WassersteinSpace 2 (EuclideanSpace ℝ (Fin n)) :=
  TauCeti.WassersteinSpace.mk
    (⟨ENNReal.ofReal (1 - (t : ℝ)) •
        (μ.toProbabilityMeasure : Measure (EuclideanSpace ℝ (Fin n))) +
      ENNReal.ofReal (t : ℝ) •
        (ν.toProbabilityMeasure : Measure (EuclideanSpace ℝ (Fin n))),
      (ofReal_smul_add_smul_isProbabilityMeasure_and_hasFiniteMoment_two
        μ.hasFiniteMoment ν.hasFiniteMoment t.2).1⟩ :
      ProbabilityMeasure (EuclideanSpace ℝ (Fin n)))
    (ofReal_smul_add_smul_isProbabilityMeasure_and_hasFiniteMoment_two
      μ.hasFiniteMoment ν.hasFiniteMoment t.2).2

/-- Definitional expansion of `MeasureTheory.wassersteinMixturePath`. -/
theorem wassersteinMixturePath_def (μ ν : TauCeti.WassersteinSpace 2 (EuclideanSpace ℝ (Fin n)))
    (t : unitInterval) :
    wassersteinMixturePath μ ν t =
      TauCeti.WassersteinSpace.mk
        (⟨ENNReal.ofReal (1 - (t : ℝ)) •
            (μ.toProbabilityMeasure : Measure (EuclideanSpace ℝ (Fin n))) +
          ENNReal.ofReal (t : ℝ) •
            (ν.toProbabilityMeasure : Measure (EuclideanSpace ℝ (Fin n))),
          (ofReal_smul_add_smul_isProbabilityMeasure_and_hasFiniteMoment_two
            μ.hasFiniteMoment ν.hasFiniteMoment t.2).1⟩ :
          ProbabilityMeasure (EuclideanSpace ℝ (Fin n)))
        (ofReal_smul_add_smul_isProbabilityMeasure_and_hasFiniteMoment_two
          μ.hasFiniteMoment ν.hasFiniteMoment t.2).2 := rfl

@[simp, grind =]
theorem wassersteinMixturePath_toMeasure
    (μ ν : TauCeti.WassersteinSpace 2 (EuclideanSpace ℝ (Fin n))) (t : unitInterval) :
    ((wassersteinMixturePath μ ν t).toProbabilityMeasure : Measure (EuclideanSpace ℝ (Fin n))) =
      ENNReal.ofReal (1 - (t : ℝ)) •
          (μ.toProbabilityMeasure : Measure (EuclideanSpace ℝ (Fin n))) +
        ENNReal.ofReal (t : ℝ) •
          (ν.toProbabilityMeasure : Measure (EuclideanSpace ℝ (Fin n))) :=
  (congrArg ProbabilityMeasure.toMeasure (TauCeti.WassersteinSpace.coe_mk _ _)).trans
    (ProbabilityMeasure.coe_mk _ _)

@[simp, grind =]
theorem wassersteinMixturePath_zero
    (μ ν : TauCeti.WassersteinSpace 2 (EuclideanSpace ℝ (Fin n))) :
    wassersteinMixturePath μ ν 0 = μ := by
  apply TauCeti.WassersteinSpace.ext
  apply ProbabilityMeasure.toMeasure_injective
  simp [wassersteinMixturePath_toMeasure]

@[simp, grind =]
theorem wassersteinMixturePath_one
    (μ ν : TauCeti.WassersteinSpace 2 (EuclideanSpace ℝ (Fin n))) :
    wassersteinMixturePath μ ν 1 = ν := by
  apply TauCeti.WassersteinSpace.ext
  apply ProbabilityMeasure.toMeasure_injective
  simp [wassersteinMixturePath_toMeasure]

@[simp, grind =]
theorem wassersteinMixturePath_self
    (μ : TauCeti.WassersteinSpace 2 (EuclideanSpace ℝ (Fin n))) (t : unitInterval) :
    wassersteinMixturePath μ μ t = μ := by
  apply TauCeti.WassersteinSpace.ext
  apply ProbabilityMeasure.toMeasure_injective
  rw [wassersteinMixturePath_toMeasure, ← add_smul, ofReal_one_sub_add_ofReal_unitInterval t,
    one_smul]

/-- Frame-map affinity along `wassersteinMixturePath`. -/
@[grind =]
theorem wassersteinFrameMap_wassersteinMixturePath
    (μ ν : TauCeti.WassersteinSpace 2 (EuclideanSpace ℝ (Fin n))) (t : unitInterval) :
    wassersteinFrameMap n (wassersteinMixturePath μ ν t) =
      (1 - (t : ℝ)) • wassersteinFrameMap n μ + (t : ℝ) • wassersteinFrameMap n ν := by
  rw [wassersteinFrameMap_apply, wassersteinMixturePath_toMeasure,
    probFrameMatrix_smul_add_smul_ennreal ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top
      μ.hasFiniteMoment ν.hasFiniteMoment,
    ENNReal.toReal_ofReal (sub_nonneg.mpr t.2.2), ENNReal.toReal_ofReal t.2.1,
    wassersteinFrameMap_apply, wassersteinFrameMap_apply]

/-- `frameFiber S` is closed along `wassersteinMixturePath`. -/
theorem wassersteinMixturePath_mem_frameFiber {S : Matrix (Fin n) (Fin n) ℝ}
    {μ ν : TauCeti.WassersteinSpace 2 (EuclideanSpace ℝ (Fin n))}
    (hμ : μ ∈ frameFiber S) (hν : ν ∈ frameFiber S) (t : unitInterval) :
    wassersteinMixturePath μ ν t ∈ frameFiber S := by
  rw [mem_frameFiber_iff, wassersteinFrameMap_wassersteinMixturePath,
    mem_frameFiber_iff.mp hμ, mem_frameFiber_iff.mp hν, ← add_smul, sub_add_cancel, one_smul]

/-- `probFrameSpace n` is closed along `wassersteinMixturePath`. -/
theorem wassersteinMixturePath_mem_probFrameSpace
    {μ ν : TauCeti.WassersteinSpace 2 (EuclideanSpace ℝ (Fin n))}
    (hμ : μ ∈ probFrameSpace n) (hν : ν ∈ probFrameSpace n) (t : unitInterval) :
    wassersteinMixturePath μ ν t ∈ probFrameSpace n := by
  rw [mem_probFrameSpace_iff, wassersteinMixturePath_toMeasure]
  exact isProbFrame_ofReal_smul_add_smul (mem_probFrameSpace_iff.mp hμ)
    (mem_probFrameSpace_iff.mp hν) t.2

/-- Sharp `1/2`-Hölder squared-distance bound along `wassersteinMixturePath`:
`dist (wassersteinMixturePath μ ν s) (wassersteinMixturePath μ ν t) ^ 2 ≤ dist μ ν ^ 2 * |s - t|`.
-/
theorem dist_wassersteinMixturePath_sq_le
    (μ ν : TauCeti.WassersteinSpace 2 (EuclideanSpace ℝ (Fin n))) (s t : unitInterval) :
    dist (wassersteinMixturePath μ ν s) (wassersteinMixturePath μ ν t) ^ 2 ≤
      dist μ ν ^ 2 * |(s : ℝ) - (t : ℝ)| := by
  wlog hst : s ≤ t generalizing s t
  · rw [dist_comm, abs_sub_comm]
    exact this t s (le_of_not_ge hst)
  have hst_r : (s : ℝ) ≤ (t : ℝ) := hst
  set P := (μ.toProbabilityMeasure : Measure (EuclideanSpace ℝ (Fin n)))
  set Q := (ν.toProbabilityMeasure : Measure (EuclideanSpace ℝ (Fin n)))
  let w : Fin 3 → ℝ≥0∞
    | 0 => ENNReal.ofReal (1 - (t : ℝ))
    | 1 => ENNReal.ofReal ((t : ℝ) - (s : ℝ))
    | 2 => ENNReal.ofReal (s : ℝ)
  let M₁ : Fin 3 → Measure (EuclideanSpace ℝ (Fin n))
    | 0 => P | 1 => P | 2 => Q
  let M₂ : Fin 3 → Measure (EuclideanSpace ℝ (Fin n))
    | 0 => P | 1 => Q | 2 => Q
  have hw_fin (i : Fin 3) (_ : i ∈ Finset.univ) : w i ≠ ∞ := by
    fin_cases i <;> simp [w]
  have hsum₁ : (∑ i : Fin 3, w i • M₁ i) =
      ((wassersteinMixturePath μ ν s).toProbabilityMeasure :
        Measure (EuclideanSpace ℝ (Fin n))) := by
    rw [Fin.sum_univ_three, wassersteinMixturePath_toMeasure]
    change ENNReal.ofReal (1 - (t : ℝ)) • P + ENNReal.ofReal ((t : ℝ) - (s : ℝ)) • P +
      ENNReal.ofReal (s : ℝ) • Q = ENNReal.ofReal (1 - (s : ℝ)) • P + ENNReal.ofReal (s : ℝ) • Q
    rw [← add_smul, ← ENNReal.ofReal_add (sub_nonneg.mpr t.2.2) (sub_nonneg.mpr hst_r),
      sub_add_sub_cancel]
  have hsum₂ : (∑ i : Fin 3, w i • M₂ i) =
      ((wassersteinMixturePath μ ν t).toProbabilityMeasure :
        Measure (EuclideanSpace ℝ (Fin n))) := by
    rw [Fin.sum_univ_three, wassersteinMixturePath_toMeasure]
    change ENNReal.ofReal (1 - (t : ℝ)) • P + ENNReal.ofReal ((t : ℝ) - (s : ℝ)) • Q +
      ENNReal.ofReal (s : ℝ) • Q =
      ENNReal.ofReal (1 - (t : ℝ)) • P + ENNReal.ofReal (t : ℝ) • Q
    rw [add_assoc, ← add_smul, ← ENNReal.ofReal_add (sub_nonneg.mpr hst_r) s.2.1, sub_add_cancel]
  have hmix := TauCeti.wassersteinEDist_finset_sum_smul_rpow_le (p := 2) measurable_edist
    two_ne_zero ENNReal.ofNat_ne_top Finset.univ hw_fin M₁ M₂
  rw [hsum₁, hsum₂, Fin.sum_univ_three] at hmix
  simp only [ENNReal.toReal_ofNat, w, M₁, M₂, TauCeti.wassersteinEDist_self,
    ENNReal.zero_rpow_of_pos zero_lt_two, mul_zero, zero_add, add_zero] at hmix
  have hW_ne : TauCeti.wassersteinEDist 2 P Q ≠ ∞ :=
    (TauCeti.hasFiniteMoment_iff_wassersteinEDist_ne_top_of_hasFiniteMoment measurable_edist
      μ.hasFiniteMoment).mp ν.hasFiniteMoment
  have hrhs_ne : ENNReal.ofReal ((t : ℝ) - (s : ℝ)) *
      TauCeti.wassersteinEDist 2 P Q ^ (2 : ℝ) ≠ ∞ :=
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ENNReal.rpow_ne_top_of_nonneg zero_le_two hW_ne)
  have hreal := ENNReal.toReal_mono hrhs_ne hmix
  rw [← ENNReal.toReal_rpow, ENNReal.toReal_mul, ENNReal.toReal_ofReal (sub_nonneg.mpr hst_r),
    ← ENNReal.toReal_rpow] at hreal
  rw [TauCeti.WassersteinSpace.dist_def, TauCeti.WassersteinSpace.dist_def,
    abs_of_nonpos (sub_nonpos.mpr hst_r), neg_sub, mul_comm]
  simpa only [Real.rpow_two] using hreal

/-- `1/2`-Hölder distance bound along `wassersteinMixturePath`:
`dist (wassersteinMixturePath μ ν s) (wassersteinMixturePath μ ν t) ≤ dist μ ν * √|s - t|`. -/
theorem dist_wassersteinMixturePath_le
    (μ ν : TauCeti.WassersteinSpace 2 (EuclideanSpace ℝ (Fin n))) (s t : unitInterval) :
    dist (wassersteinMixturePath μ ν s) (wassersteinMixturePath μ ν t) ≤
      dist μ ν * Real.sqrt |(s : ℝ) - (t : ℝ)| := by
  refine (sq_le_sq₀ dist_nonneg (mul_nonneg dist_nonneg (Real.sqrt_nonneg _))).mp ?_
  rw [mul_pow, Real.sq_sqrt (abs_nonneg _)]
  exact dist_wassersteinMixturePath_sq_le μ ν s t

/-- Continuity of `wassersteinMixturePath μ ν` in the `2`-Wasserstein metric topology. -/
theorem continuous_wassersteinMixturePath
    (μ ν : TauCeti.WassersteinSpace 2 (EuclideanSpace ℝ (Fin n))) :
    Continuous (wassersteinMixturePath μ ν) := by
  rw [Metric.continuous_iff]
  intro s ε hε
  let M : ℝ := dist μ ν + 1
  have hM : 0 < M := by positivity
  refine ⟨(ε / M) ^ 2, sq_pos_of_pos (div_pos hε hM), fun t hts ↦ ?_⟩
  have hsqrt_lt : Real.sqrt |(t : ℝ) - (s : ℝ)| < ε / M := by
    have hlt : |(t : ℝ) - (s : ℝ)| < (ε / M) ^ 2 := by
      simpa only [Subtype.dist_eq, Real.dist_eq] using hts
    exact (Real.sqrt_lt_sqrt (abs_nonneg _) hlt).trans_eq (Real.sqrt_sq (div_pos hε hM).le)
  calc dist (wassersteinMixturePath μ ν t) (wassersteinMixturePath μ ν s)
      ≤ dist μ ν * Real.sqrt |(t : ℝ) - (s : ℝ)| := dist_wassersteinMixturePath_le μ ν t s
    _ ≤ M * Real.sqrt |(t : ℝ) - (s : ℝ)| :=
        mul_le_mul_of_nonneg_right (by dsimp only [M]; linarith) (Real.sqrt_nonneg _)
    _ < M * (ε / M) := mul_lt_mul_of_pos_left hsqrt_lt hM
    _ = ε := mul_div_cancel₀ ε hM.ne'

/-- Continuous path `Path μ ν` in `TauCeti.WassersteinSpace 2 (EuclideanSpace ℝ (Fin n))` realized
by `wassersteinMixturePath μ ν`. -/
def wassersteinMixtureContinuousPath
    (μ ν : TauCeti.WassersteinSpace 2 (EuclideanSpace ℝ (Fin n))) : Path μ ν where
  toFun := wassersteinMixturePath μ ν
  continuous_toFun := continuous_wassersteinMixturePath μ ν
  source' := wassersteinMixturePath_zero μ ν
  target' := wassersteinMixturePath_one μ ν

@[simp, grind =]
theorem wassersteinMixtureContinuousPath_apply
    (μ ν : TauCeti.WassersteinSpace 2 (EuclideanSpace ℝ (Fin n))) (t : unitInterval) :
    wassersteinMixtureContinuousPath μ ν t = wassersteinMixturePath μ ν t := rfl

/-- `TauCeti.WassersteinSpace 2 (EuclideanSpace ℝ (Fin n))` is path-connected via affine measure
mixtures. -/
instance instPathConnectedSpaceWassersteinSpaceTwo (n : ℕ) :
    PathConnectedSpace (TauCeti.WassersteinSpace 2 (EuclideanSpace ℝ (Fin n))) where
  nonempty := by
    let x₀ : EuclideanSpace ℝ (Fin n) := 0
    have hd : ((diracProba x₀ : ProbabilityMeasure (EuclideanSpace ℝ (Fin n))) :
        Measure (EuclideanSpace ℝ (Fin n))) = Measure.dirac x₀ :=
      Measure.ext fun s hs ↦ by rw [diracProba_toMeasure_apply' x₀ hs, Measure.dirac_apply' x₀ hs]
    exact ⟨TauCeti.WassersteinSpace.mk (diracProba x₀) (hd ▸ TauCeti.hasFiniteMoment_dirac 2 x₀)⟩
  joined μ ν := ⟨wassersteinMixtureContinuousPath μ ν⟩

/-- The full space `Set.univ` of `TauCeti.WassersteinSpace 2 (EuclideanSpace ℝ (Fin n))` is
path-connected. -/
theorem isPathConnected_univ_wassersteinSpace_two (n : ℕ) :
    IsPathConnected (Set.univ : Set (TauCeti.WassersteinSpace 2 (EuclideanSpace ℝ (Fin n)))) :=
  isPathConnected_univ

/-- For every positive-semidefinite matrix `S`, `frameFiber S` is path-connected in
`TauCeti.WassersteinSpace 2 (EuclideanSpace ℝ (Fin n))`. -/
theorem isPathConnected_frameFiber {S : Matrix (Fin n) (Fin n) ℝ} (hS : S.PosSemidef) :
    IsPathConnected (frameFiber S) := by
  rw [isPathConnected_iff]
  exact ⟨frameFiber_nonempty hS, fun μ hμ ν hν ↦
    ⟨wassersteinMixtureContinuousPath μ ν, fun t ↦ wassersteinMixturePath_mem_frameFiber hμ hν t⟩⟩

/-- For every positive-semidefinite matrix `S`, the subtype `frameFiber S` is a path-connected
topological space. -/
theorem pathConnectedSpace_frameFiber {S : Matrix (Fin n) (Fin n) ℝ} (hS : S.PosSemidef) :
    PathConnectedSpace (frameFiber S) :=
  isPathConnected_iff_pathConnectedSpace.mp (isPathConnected_frameFiber hS)

/-- `probFrameSpace n` is nonempty for every dimension `n : ℕ`. -/
theorem probFrameSpace_nonempty (n : ℕ) : (probFrameSpace n).Nonempty := by
  obtain ⟨μ, hμ⟩ :=
    frameFiber_nonempty (Matrix.PosSemidef.one : (1 : Matrix (Fin n) (Fin n) ℝ).PosSemidef)
  refine ⟨μ, posDef_wassersteinFrameMap_iff.mp ?_⟩
  rw [mem_frameFiber_iff.mp hμ]
  exact Matrix.PosDef.one

/-- `probFrameSpace n` is path-connected in `TauCeti.WassersteinSpace 2 (EuclideanSpace ℝ (Fin n))`.
-/
theorem isPathConnected_probFrameSpace (n : ℕ) : IsPathConnected (probFrameSpace n) := by
  rw [isPathConnected_iff]
  exact ⟨probFrameSpace_nonempty n, fun μ hμ ν hν ↦
    ⟨wassersteinMixtureContinuousPath μ ν,
      fun t ↦ wassersteinMixturePath_mem_probFrameSpace hμ hν t⟩⟩

/-- The subtype `probFrameSpace n` is a path-connected topological space. -/
instance instPathConnectedSpaceProbFrameSpace (n : ℕ) :
    PathConnectedSpace (probFrameSpace n) :=
  isPathConnected_iff_pathConnectedSpace.mp (isPathConnected_probFrameSpace n)

end ConvexityAndPathConnectedness

/-! ### 3. Strong deformation retraction and homotopy equivalence `frameFiber S ≃ₕ probFrameSpace n`
-/

section DeformationRetraction
variable {n : ℕ}

/-- Linear matrix interpolation `I_A(t) = (1 - t) • 1 + t • A`. -/
def linearInterpMatrix (A : Matrix (Fin n) (Fin n) ℝ) (t : ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  (1 - t) • 1 + t • A

/-- Definitional expansion of `MeasureTheory.linearInterpMatrix`. -/
theorem linearInterpMatrix_def (A : Matrix (Fin n) (Fin n) ℝ) (t : ℝ) :
    linearInterpMatrix A t = (1 - t) • 1 + t • A := rfl

@[simp, grind =]
theorem linearInterpMatrix_zero (A : Matrix (Fin n) (Fin n) ℝ) :
    linearInterpMatrix A 0 = 1 := by simp [linearInterpMatrix_def]

@[simp, grind =]
theorem linearInterpMatrix_one (A : Matrix (Fin n) (Fin n) ℝ) :
    linearInterpMatrix A 1 = A := by simp [linearInterpMatrix_def]

@[simp, grind =]
theorem linearInterpMatrix_one_matrix (t : ℝ) :
    linearInterpMatrix (1 : Matrix (Fin n) (Fin n) ℝ) t = 1 := by
  rw [linearInterpMatrix_def, ← add_smul, sub_add_cancel, one_smul]

/-- Symmetry preservation for `linearInterpMatrix`. -/
theorem isHermitian_linearInterpMatrix {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.IsHermitian)
    (t : ℝ) : (linearInterpMatrix A t).IsHermitian := by
  rw [linearInterpMatrix_def, Matrix.IsHermitian, Matrix.conjTranspose_add,
    Matrix.conjTranspose_smul, Matrix.conjTranspose_smul, Matrix.conjTranspose_one, star_trivial,
    star_trivial, hA.eq]

/-- Positive-semidefiniteness of `linearInterpMatrix A t` for `A.PosSemidef` and `t ∈ [0, 1]`. -/
theorem posSemidef_linearInterpMatrix {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.PosSemidef)
    {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) : (linearInterpMatrix A t).PosSemidef :=
  (Matrix.PosSemidef.one.smul (sub_nonneg.mpr ht.2)).add (hA.smul ht.1)

/-- Positive-definiteness of `linearInterpMatrix A t` for `A.PosDef` and `t ∈ [0, 1]`. -/
theorem posDef_linearInterpMatrix {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.PosDef)
    {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) : (linearInterpMatrix A t).PosDef := by
  rcases eq_or_lt_of_le ht.1 with rfl | ht_pos
  · rw [linearInterpMatrix_zero]; exact Matrix.PosDef.one
  · rw [linearInterpMatrix_def, add_comm]
    exact (hA.smul ht_pos).add_posSemidef (Matrix.PosSemidef.one.smul (sub_nonneg.mpr ht.2))

/-- Any two values `linearInterpMatrix A s` and `linearInterpMatrix A t` along the same matrix ray
commute. -/
theorem commute_linearInterpMatrix (A : Matrix (Fin n) (Fin n) ℝ) (s t : ℝ) :
    Commute (linearInterpMatrix A s) (linearInterpMatrix A t) := by
  rw [linearInterpMatrix_def, linearInterpMatrix_def]
  exact ((Commute.one_left _).smul_left (1 - s)).add_left
    ((((Commute.one_right A).smul_right (1 - t)).add_right
      ((Commute.refl A).smul_right t)).smul_left s)

/-- Joint continuity of `(A, μ) ↦ wassersteinLinearMap A μ` on
`Matrix (Fin n) (Fin n) ℝ × TauCeti.WassersteinSpace 2 (EuclideanSpace ℝ (Fin n))`. -/
theorem continuous_wassersteinLinearMap_uncurry :
    Continuous (fun p : Matrix (Fin n) (Fin n) ℝ ×
      TauCeti.WassersteinSpace 2 (EuclideanSpace ℝ (Fin n)) ↦
        wassersteinLinearMap p.1 p.2) := by
  let eL := Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ)
  let L : Matrix (Fin n) (Fin n) ℝ → (EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)) :=
    eL
  have hclm_cont : Continuous L := eL.toAlgEquiv.toLinearMap.continuous_of_finiteDimensional
  rw [continuous_iff_continuousAt]
  intro p₀
  let C₀ : ℝ := Real.sqrt
    (∫ x, ‖x‖ ^ 2 ∂(p₀.2.toProbabilityMeasure : Measure (EuclideanSpace ℝ (Fin n))))
  let g : Matrix (Fin n) (Fin n) ℝ ×
      TauCeti.WassersteinSpace 2 (EuclideanSpace ℝ (Fin n)) → ℝ :=
    fun p ↦ ‖L p₀.1 - L p.1‖ * C₀ + ‖L p.1‖ * dist p₀.2 p.2
  have hg_cont : Continuous g :=
    (((continuous_const.sub (hclm_cont.comp continuous_fst)).norm).mul continuous_const).add
      (((hclm_cont.comp continuous_fst).norm).mul (continuous_const.dist continuous_snd))
  have hg0 : g p₀ = 0 := by simp [g]
  rw [ContinuousAt, Metric.tendsto_nhds]
  intro ε hε
  filter_upwards [hg_cont.continuousAt.eventually (gt_mem_nhds (hg0 ▸ hε))] with p hp
  have hmap_eq (M : Matrix (Fin n) (Fin n) ℝ)
      (ν : TauCeti.WassersteinSpace 2 (EuclideanSpace ℝ (Fin n))) :
      ((wassersteinLinearMap M ν).toProbabilityMeasure : Measure (EuclideanSpace ℝ (Fin n))) =
        (ν.toProbabilityMeasure : Measure (EuclideanSpace ℝ (Fin n))).map (L M) := by
    rw [wassersteinLinearMap_toMeasure]; rfl
  have hbound : dist (wassersteinLinearMap p.1 p.2) (wassersteinLinearMap p₀.1 p₀.2) ≤ g p := by
    rw [dist_comm, TauCeti.WassersteinSpace.dist_def, hmap_eq, hmap_eq]
    simpa only [g, C₀, TauCeti.WassersteinSpace.dist_def] using
      wassersteinEDist_two_map_clm_toReal_le p₀.2.hasFiniteMoment p.2.hasFiniteMoment (L p₀.1)
        (L p.1)
  exact hbound.trans_lt hp

/-- Linear pushforward by any invertible matrix preserves `probFrameSpace n`. -/
theorem wassersteinLinearMap_mem_probFrameSpace {A : Matrix (Fin n) (Fin n) ℝ} (hA : IsUnit A)
    {μ : TauCeti.WassersteinSpace 2 (EuclideanSpace ℝ (Fin n))} (hμ : μ ∈ probFrameSpace n) :
    wassersteinLinearMap A μ ∈ probFrameSpace n := by
  rw [← posDef_wassersteinFrameMap_iff, wassersteinFrameMap_wassersteinLinearMap,
    ← Matrix.congruenceMap_def]
  exact Matrix.posDef_congruenceMap (posDef_wassersteinFrameMap_iff.mpr hμ) hA

/-- Every positive-definite fiber `frameFiber S` is contained in `probFrameSpace n`. -/
theorem frameFiber_subset_probFrameSpace {S : Matrix (Fin n) (Fin n) ℝ} (hS : S.PosDef) :
    frameFiber S ⊆ probFrameSpace n :=
  fun _ hμ ↦ posDef_wassersteinFrameMap_iff.mp (mem_frameFiber_iff.mp hμ ▸ hS)

/-- Continuity of `μ ↦ Matrix.optimalPushMatrix (wassersteinFrameMap n μ.1) S` on
`probFrameSpace n` for positive-semidefinite `S`. -/
theorem continuous_optimalPushMatrix_wassersteinFrameMap (S : Matrix (Fin n) (Fin n) ℝ)
    (hS : S.PosSemidef) :
    Continuous (fun μ : probFrameSpace n ↦
      Matrix.optimalPushMatrix (wassersteinFrameMap n μ.1) S) :=
  Matrix.continuousOn_optimalPushMatrix.comp_continuous
    (f := fun μ : probFrameSpace n ↦ (wassersteinFrameMap n μ.1, S))
    ((continuous_wassersteinFrameMap.comp continuous_subtype_val).prodMk continuous_const)
    fun μ ↦ ⟨posDef_wassersteinFrameMap_iff.mpr μ.2, hS⟩

/-- Continuous inclusion `i : frameFiber S → probFrameSpace n` for a positive-definite matrix `S`.
-/
def frameFiberInclusion (S : Matrix (Fin n) (Fin n) ℝ) (hS : S.PosDef) :
    C(frameFiber S, probFrameSpace n) where
  toFun μ := ⟨μ.1, frameFiber_subset_probFrameSpace hS μ.2⟩
  continuous_toFun := continuous_subtype_val.subtype_mk fun μ ↦
    frameFiber_subset_probFrameSpace hS μ.2

/-- Definitional expansion of `MeasureTheory.frameFiberInclusion`. -/
theorem frameFiberInclusion_def (S : Matrix (Fin n) (Fin n) ℝ) (hS : S.PosDef) :
    frameFiberInclusion S hS =
      ⟨fun μ ↦ ⟨μ.1, frameFiber_subset_probFrameSpace hS μ.2⟩,
        continuous_subtype_val.subtype_mk _⟩ := rfl

@[simp, grind =]
theorem frameFiberInclusion_apply (S : Matrix (Fin n) (Fin n) ℝ) (hS : S.PosDef)
    (μ : frameFiber S) : (frameFiberInclusion S hS μ).1 = μ.1 := rfl

/-- Continuous optimal pushforward retraction `r : probFrameSpace n → frameFiber S` sending
`μ ↦ (optimalPushMatrix S_μ S)_# μ` for positive-definite `S`. -/
def frameFiberRetraction (S : Matrix (Fin n) (Fin n) ℝ) (hS : S.PosDef) :
    C(probFrameSpace n, frameFiber S) where
  toFun μ := ⟨wassersteinLinearMap (Matrix.optimalPushMatrix (wassersteinFrameMap n μ.1) S) μ.1,
    wassersteinLinearMap_optimalPushMatrix_mem (posDef_wassersteinFrameMap_iff.mpr μ.2)
      hS.posSemidef (mem_frameFiber_iff.mpr rfl)⟩
  continuous_toFun :=
    (continuous_wassersteinLinearMap_uncurry.comp
      ((continuous_optimalPushMatrix_wassersteinFrameMap S hS.posSemidef).prodMk
        continuous_subtype_val)).subtype_mk _

/-- Definitional expansion of `MeasureTheory.frameFiberRetraction`. -/
theorem frameFiberRetraction_def (S : Matrix (Fin n) (Fin n) ℝ) (hS : S.PosDef) :
    frameFiberRetraction S hS =
      ⟨fun μ ↦ ⟨wassersteinLinearMap (Matrix.optimalPushMatrix (wassersteinFrameMap n μ.1) S) μ.1,
        wassersteinLinearMap_optimalPushMatrix_mem (posDef_wassersteinFrameMap_iff.mpr μ.2)
          hS.posSemidef (mem_frameFiber_iff.mpr rfl)⟩,
        (continuous_wassersteinLinearMap_uncurry.comp
          ((continuous_optimalPushMatrix_wassersteinFrameMap S hS.posSemidef).prodMk
            continuous_subtype_val)).subtype_mk _⟩ := rfl

@[simp, grind =]
theorem frameFiberRetraction_apply (S : Matrix (Fin n) (Fin n) ℝ) (hS : S.PosDef)
    (μ : probFrameSpace n) :
    (frameFiberRetraction S hS μ).1 =
      wassersteinLinearMap (Matrix.optimalPushMatrix (wassersteinFrameMap n μ.1) S) μ.1 := rfl

/-- Retraction identity `r ∘ i = id` on `frameFiber S`. -/
theorem frameFiberRetraction_comp_inclusion (S : Matrix (Fin n) (Fin n) ℝ) (hS : S.PosDef) :
    (frameFiberRetraction S hS).comp (frameFiberInclusion S hS) =
      ContinuousMap.id (frameFiber S) := by
  ext μ : 1
  apply Subtype.ext
  rw [ContinuousMap.comp_apply, ContinuousMap.id_apply, frameFiberRetraction_apply,
    frameFiberInclusion_apply, mem_frameFiber_iff.mp μ.2, Matrix.optimalPushMatrix_self hS,
    wassersteinLinearMap_one]

/-- Continuous deformation-retraction homotopy `H(t, μ) = (I_{A(S_μ, S)}(t))_# μ` from
`ContinuousMap.id (probFrameSpace n)` to
`(frameFiberInclusion S hS).comp (frameFiberRetraction S hS)`. -/
def frameFiberDeformationHomotopy (S : Matrix (Fin n) (Fin n) ℝ) (hS : S.PosDef) :
    ContinuousMap.Homotopy (ContinuousMap.id (probFrameSpace n))
      ((frameFiberInclusion S hS).comp (frameFiberRetraction S hS)) where
  toFun p :=
    ⟨wassersteinLinearMap
        (linearInterpMatrix (Matrix.optimalPushMatrix (wassersteinFrameMap n p.2.1) S) (p.1 : ℝ))
        p.2.1,
      wassersteinLinearMap_mem_probFrameSpace
        (posDef_linearInterpMatrix
          (Matrix.posDef_optimalPushMatrix (posDef_wassersteinFrameMap_iff.mpr p.2.2) hS)
          p.1.2).isUnit p.2.2⟩
  continuous_toFun := by
    have hmat : Continuous (fun p : unitInterval × probFrameSpace n ↦
        linearInterpMatrix
          (Matrix.optimalPushMatrix (wassersteinFrameMap n p.2.1) S) (p.1 : ℝ)) := by
      simp_rw [linearInterpMatrix_def]
      exact (((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).smul
        continuous_const).add
        ((continuous_subtype_val.comp continuous_fst).smul
          ((continuous_optimalPushMatrix_wassersteinFrameMap S hS.posSemidef).comp
            continuous_snd)))
    exact (continuous_wassersteinLinearMap_uncurry.comp
      (hmat.prodMk (continuous_subtype_val.comp continuous_snd))).subtype_mk _
  map_zero_left μ := Subtype.ext <| by
    simp [Icc.coe_zero, linearInterpMatrix_zero, wassersteinLinearMap_one]
  map_one_left μ := Subtype.ext <| by
    simp [Icc.coe_one, linearInterpMatrix_one]

@[simp, grind =]
theorem frameFiberDeformationHomotopy_apply_coe (S : Matrix (Fin n) (Fin n) ℝ) (hS : S.PosDef)
    (t : unitInterval) (μ : probFrameSpace n) :
    (frameFiberDeformationHomotopy S hS (t, μ)).1 =
      wassersteinLinearMap
        (linearInterpMatrix (Matrix.optimalPushMatrix (wassersteinFrameMap n μ.1) S) (t : ℝ))
        μ.1 := rfl

/-- Strong deformation-retraction property: `frameFiberDeformationHomotopy S hS` fixes every point
`frameFiberInclusion S hS μ` of `frameFiber S` throughout all times `t ∈ unitInterval`. -/
@[simp, grind =]
theorem frameFiberDeformationHomotopy_inclusion (S : Matrix (Fin n) (Fin n) ℝ) (hS : S.PosDef)
    (t : unitInterval) (μ : frameFiber S) :
    frameFiberDeformationHomotopy S hS (t, frameFiberInclusion S hS μ) =
      frameFiberInclusion S hS μ := by
  apply Subtype.ext
  rw [frameFiberDeformationHomotopy_apply_coe, frameFiberInclusion_apply,
    mem_frameFiber_iff.mp μ.2, Matrix.optimalPushMatrix_self hS, linearInterpMatrix_one_matrix,
    wassersteinLinearMap_one]

/-- Homotopy equivalence `frameFiber S ≃ₕ probFrameSpace n` induced by `frameFiberInclusion` and
`frameFiberRetraction` for any positive-definite matrix `S`. -/
def frameFiberHomotopyEquiv {S : Matrix (Fin n) (Fin n) ℝ} (hS : S.PosDef) :
    ContinuousMap.HomotopyEquiv (frameFiber S) (probFrameSpace n) where
  toFun := frameFiberInclusion S hS
  invFun := frameFiberRetraction S hS
  left_inv := by rw [frameFiberRetraction_comp_inclusion S hS]
  right_inv := ⟨(frameFiberDeformationHomotopy S hS).symm⟩

@[simp, grind =]
theorem frameFiberHomotopyEquiv_apply {S : Matrix (Fin n) (Fin n) ℝ} (hS : S.PosDef)
    (μ : frameFiber S) :
    frameFiberHomotopyEquiv hS μ = frameFiberInclusion S hS μ := rfl

@[simp, grind =]
theorem frameFiberHomotopyEquiv_symm_apply {S : Matrix (Fin n) (Fin n) ℝ} (hS : S.PosDef)
    (μ : probFrameSpace n) :
    (frameFiberHomotopyEquiv hS).symm μ = frameFiberRetraction S hS μ := rfl

end DeformationRetraction

/-! ### 4. Congruence lift properties and constant-speed `2`-Wasserstein geodesics -/

section CongruenceLiftAndGeodesics
variable {n : ℕ}

/-- Multiplicative group action of `GL_n(ℝ) = (Matrix (Fin n) (Fin n) ℝ)ˣ` on `probFrameSpace n`
by linear pushforward `U • μ = (U.1)_# μ`. -/
instance instMulActionUnitsProbFrameSpace :
    MulAction (Matrix (Fin n) (Fin n) ℝ)ˣ (probFrameSpace n) where
  smul U μ := ⟨wassersteinLinearMap U.1 μ.1, wassersteinLinearMap_mem_probFrameSpace U.isUnit μ.2⟩
  one_smul μ := Subtype.ext (wassersteinLinearMap_one μ.1)
  mul_smul U V μ := Subtype.ext (wassersteinLinearMap_mul U.1 V.1 μ.1)

@[simp, grind =]
theorem units_smul_probFrameSpace_coe (U : (Matrix (Fin n) (Fin n) ℝ)ˣ) (μ : probFrameSpace n) :
    (U • μ).1 = wassersteinLinearMap U.1 μ.1 := rfl

/-- Equivariance of `wassersteinFrameMap n` under the `(Matrix (Fin n) (Fin n) ℝ)ˣ` action on
`probFrameSpace n`, intertwining `(U, S) ↦ U.1 * S * U.1ᵀ`. -/
@[grind =]
theorem wassersteinFrameMap_units_smul (U : (Matrix (Fin n) (Fin n) ℝ)ˣ) (μ : probFrameSpace n) :
    wassersteinFrameMap n (U • μ).1 = U.1 * wassersteinFrameMap n μ.1 * U.1ᵀ :=
  wassersteinFrameMap_wassersteinLinearMap U.1 μ.1

/-- Joint continuity of the `(Matrix (Fin n) (Fin n) ℝ)ˣ` action on `probFrameSpace n`. -/
instance instContinuousSMulUnitsProbFrameSpace :
    ContinuousSMul (Matrix (Fin n) (Fin n) ℝ)ˣ (probFrameSpace n) where
  continuous_smul :=
    (continuous_wassersteinLinearMap_uncurry.comp
      ((Units.continuous_val.comp continuous_fst).prodMk
        (continuous_subtype_val.comp continuous_snd))).subtype_mk _

private theorem eq_of_units_smul_probFrameSpace_eq {U V : (Matrix (Fin n) (Fin n) ℝ)ˣ}
    (h : ∀ μ : probFrameSpace n, U • μ = V • μ) : U = V := by
  apply Units.ext
  apply EquivLike.injective (Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ))
  ext x : 1
  obtain ⟨μ₀, hμ₀⟩ := probFrameSpace_nonempty n
  have hhalf_fin : (2 : ℝ≥0∞)⁻¹ ≠ ∞ := by norm_num
  have hhalf_add : (2 : ℝ≥0∞)⁻¹ + (2 : ℝ≥0∞)⁻¹ = 1 := ENNReal.inv_two_add_inv_two
  have htoR : ((2 : ℝ≥0∞)⁻¹).toReal = (2 : ℝ)⁻¹ := by norm_num
  let M₀ : Measure (EuclideanSpace ℝ (Fin n)) :=
    (μ₀.toProbabilityMeasure : Measure (EuclideanSpace ℝ (Fin n)))
  let mv (v : EuclideanSpace ℝ (Fin n)) : Measure (EuclideanSpace ℝ (Fin n)) :=
    (2 : ℝ≥0∞)⁻¹ • M₀ + (2 : ℝ≥0∞)⁻¹ • Measure.dirac v
  have hmv_prob (v : EuclideanSpace ℝ (Fin n)) : IsProbabilityMeasure (mv v) :=
    TauCeti.MeasureTheory.isProbabilityMeasure_smul_add_smul hhalf_add M₀ (Measure.dirac v)
  have hmv_mom (v : EuclideanSpace ℝ (Fin n)) : TauCeti.HasFiniteMoment 2 (mv v) := by
    let _ : IsFiniteMeasure ((2 : ℝ≥0∞)⁻¹ • Measure.dirac v) :=
      Measure.smul_finite (Measure.dirac v) hhalf_fin
    exact (μ₀.hasFiniteMoment.smul_measure hhalf_fin).add_measure
      ((TauCeti.hasFiniteMoment_dirac 2 v).smul_measure hhalf_fin)
  have hmv_fr (v : EuclideanSpace ℝ (Fin n)) : IsProbFrame (mv v) := by
    refine (posDef_probFrameMatrix_iff (hmv_prob v) (hmv_mom v)).mp ?_
    rw [probFrameMatrix_smul_add_smul_ennreal hhalf_fin hhalf_fin μ₀.hasFiniteMoment
      (TauCeti.hasFiniteMoment_dirac 2 v), htoR]
    exact ((posDef_wassersteinFrameMap_iff.mpr hμ₀).smul (by norm_num)).add_posSemidef
      ((posSemidef_probFrameMatrix _).smul (by norm_num))
  have hto_meas (v : EuclideanSpace ℝ (Fin n)) :
      ((TauCeti.WassersteinSpace.mk
          (⟨mv v, hmv_prob v⟩ : ProbabilityMeasure (EuclideanSpace ℝ (Fin n)))
          (hmv_mom v)).toProbabilityMeasure : Measure (EuclideanSpace ℝ (Fin n))) = mv v :=
    (congrArg ProbabilityMeasure.toMeasure (TauCeti.WassersteinSpace.coe_mk _ _)).trans
      (ProbabilityMeasure.coe_mk _ _)
  let mkMix (v : EuclideanSpace ℝ (Fin n)) : probFrameSpace n :=
    ⟨TauCeti.WassersteinSpace.mk
        (⟨mv v, hmv_prob v⟩ : ProbabilityMeasure (EuclideanSpace ℝ (Fin n))) (hmv_mom v), by
      rw [mem_probFrameSpace_iff, hto_meas]
      exact hmv_fr v⟩
  have hmean_eq (v : EuclideanSpace ℝ (Fin n)) :
      U.1.toEuclideanLin (measureMean (mv v)) = V.1.toEuclideanLin (measureMean (mv v)) := by
    have hv_eq := congrArg (fun ρ : probFrameSpace n ↦
      measureMean (ρ.1.toProbabilityMeasure : Measure (EuclideanSpace ℝ (Fin n)))) (h (mkMix v))
    simpa only [mkMix, units_smul_probFrameSpace_coe, wassersteinLinearMap_toMeasure, hto_meas,
      measureMean_map_toEuclideanLin (hmv_mom v)] using hv_eq
  have hmean_mix (v : EuclideanSpace ℝ (Fin n)) :
      measureMean (mv v) = (2 : ℝ)⁻¹ • measureMean M₀ + (2 : ℝ)⁻¹ • v := by
    have hint_id : Integrable (fun x : EuclideanSpace ℝ (Fin n) ↦ x) M₀ :=
      μ₀.hasFiniteMoment.memLp_id.integrable one_le_two
    dsimp only [mv]
    rw [measureMean_def, integral_add_measure (hint_id.smul_measure hhalf_fin)
      ((integrable_dirac (by simp)).smul_measure hhalf_fin),
      integral_smul_measure, integral_smul_measure, integral_dirac, htoR, ← measureMean_def]
  have hx_decomp : x = (2 : ℝ) • (measureMean (mv x) - measureMean (mv 0)) := by
    rw [hmean_mix x, hmean_mix 0, smul_zero, add_zero, add_sub_cancel_left, smul_smul]; norm_num
  change U.1.toEuclideanLin x = V.1.toEuclideanLin x
  rw [hx_decomp, map_smul, map_sub, hmean_eq x, hmean_eq 0, ← map_sub, ← map_smul]

/-- Faithfulness of the `(Matrix (Fin n) (Fin n) ℝ)ˣ` action on `probFrameSpace n`. -/
instance instFaithfulSMulUnitsProbFrameSpace :
    FaithfulSMul (Matrix (Fin n) (Fin n) ℝ)ˣ (probFrameSpace n) where
  eq_of_smul_eq_smul h := eq_of_units_smul_probFrameSpace_eq h

/-- Explicit `Fin 2` witness (`A = [[2, 0], [0, 1]]`, `B = [[2, 1], [1, 2]]`) showing that the
product of two non-commuting positive-definite matrices need not be symmetric (hence is not
positive definite). -/
theorem exists_posDef_mul_not_isHermitian_finTwo :
    ∃ A B : Matrix (Fin 2) (Fin 2) ℝ,
      A.PosDef ∧ B.PosDef ∧ ¬ (A * B).IsHermitian ∧ ¬ (A * B).PosDef := by
  let A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![2, 0], ![0, 1]]
  let B : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![2, 1], ![1, 2]]
  have hvec_ne {x : Fin 2 → ℝ} (hx : x ≠ 0) : x 0 ≠ 0 ∨ x 1 ≠ 0 := by
    by_contra! h; exact hx (by ext i; fin_cases i <;> simp [h])
  have hA_herm : A.IsHermitian := by ext i j; fin_cases i <;> fin_cases j <;> simp [A]
  have hB_herm : B.IsHermitian := by ext i j; fin_cases i <;> fin_cases j <;> simp [B]
  have hA_pd : A.PosDef := Matrix.PosDef.of_dotProduct_mulVec_pos hA_herm fun x hx ↦ by
    simp only [star_trivial, dotProduct, mulVec, Fin.sum_univ_two, A, of_apply,
      cons_val_zero, cons_val_one]
    rcases hvec_ne hx with h0 | h1
    · nlinarith [sq_pos_of_ne_zero h0, sq_nonneg (x 1)]
    · nlinarith [sq_pos_of_ne_zero h1, sq_nonneg (x 0)]
  have hB_pd : B.PosDef := Matrix.PosDef.of_dotProduct_mulVec_pos hB_herm fun x hx ↦ by
    simp only [star_trivial, dotProduct, mulVec, Fin.sum_univ_two, B, of_apply,
      cons_val_zero, cons_val_one]
    rcases hvec_ne hx with h0 | h1
    · nlinarith [sq_pos_of_ne_zero h0, sq_nonneg (x 0 + x 1), sq_nonneg (x 1)]
    · nlinarith [sq_pos_of_ne_zero h1, sq_nonneg (x 0 + x 1), sq_nonneg (x 0)]
  have hnot_herm : ¬ (A * B).IsHermitian := by
    intro hh
    have h01 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℝ ↦ M 0 1) hh.eq
    simp [A, B, Matrix.mul_apply, Fin.sum_univ_two] at h01
  exact ⟨A, B, hA_pd, hB_pd, hnot_herm, fun hpd ↦ hnot_herm hpd.isHermitian⟩

/-- Pointwise freeness and faithfulness on positive-definite matrices: for any single
`μ ∈ probFrameSpace n` and any positive-definite `A` and `B`,
`wassersteinLinearMap A μ = wassersteinLinearMap B μ` holds if and only if `A = B`. -/
theorem wassersteinLinearMap_eq_iff_of_posDef {A B : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.PosDef) (hB : B.PosDef)
    {μ : TauCeti.WassersteinSpace 2 (EuclideanSpace ℝ (Fin n))} (hμ : μ ∈ probFrameSpace n) :
    wassersteinLinearMap A μ = wassersteinLinearMap B μ ↔ A = B := by
  refine ⟨fun heq ↦ ?_, fun h ↦ h ▸ rfl⟩
  have hS : (wassersteinFrameMap n μ).PosDef := posDef_wassersteinFrameMap_iff.mpr hμ
  have hcong : Matrix.congruenceMap (wassersteinFrameMap n μ) A =
      Matrix.congruenceMap (wassersteinFrameMap n μ) B := by
    simpa only [Matrix.congruenceMap_def, wassersteinFrameMap_wassersteinLinearMap] using
      congrArg (wassersteinFrameMap n) heq
  have hequiv : Matrix.congruencePosDefEquiv hS ⟨A, hA⟩ =
      Matrix.congruencePosDefEquiv hS ⟨B, hB⟩ := Subtype.ext hcong
  exact congrArg Subtype.val ((Matrix.congruencePosDefEquiv hS).injective hequiv)

/-- Joint continuity of the positive-definite congruence lift
`(A, μ) ↦ wassersteinLinearMap A μ` into `probFrameSpace n`. -/
theorem continuous_congruenceLift_posDef :
    Continuous (fun p : {A : Matrix (Fin n) (Fin n) ℝ // A.PosDef} × probFrameSpace n ↦
      (⟨wassersteinLinearMap p.1.1 p.2.1,
        wassersteinLinearMap_mem_probFrameSpace p.1.2.isUnit p.2.2⟩ : probFrameSpace n)) :=
  (continuous_wassersteinLinearMap_uncurry.comp
    ((continuous_subtype_val.comp continuous_fst).prodMk
      (continuous_subtype_val.comp continuous_snd))).subtype_mk _

/-- Distance-minimization property of the congruence lift: for `hA : A.PosDef` and
`μ : probFrameSpace n`, `wassersteinLinearMap A μ.1` minimizes `W_2` distance from `μ.1` to
`frameFiber (A * wassersteinFrameMap n μ.1 * A)`. -/
theorem dist_wassersteinLinearMap_eq_infDist_frameFiber {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.PosDef) (μ : probFrameSpace n) :
    dist μ.1 (wassersteinLinearMap A μ.1) =
      Metric.infDist μ.1 (frameFiber (A * wassersteinFrameMap n μ.1 * A)) :=
  (infDist_frameFiber_mul_self_eq (posDef_wassersteinFrameMap_iff.mpr μ.2) hA
    (mem_frameFiber_iff.mpr rfl)).1.symm

/-- Linear-pushforward interpolation curve `t ↦ (I_A(t))_# μ` in
`TauCeti.WassersteinSpace 2 (EuclideanSpace ℝ (Fin n))` indexed by `unitInterval`. -/
def linearInterpGeodesic (A : Matrix (Fin n) (Fin n) ℝ)
    (μ : TauCeti.WassersteinSpace 2 (EuclideanSpace ℝ (Fin n))) (t : unitInterval) :
    TauCeti.WassersteinSpace 2 (EuclideanSpace ℝ (Fin n)) :=
  wassersteinLinearMap (linearInterpMatrix A (t : ℝ)) μ

/-- Definitional expansion of `MeasureTheory.linearInterpGeodesic`. -/
theorem linearInterpGeodesic_def (A : Matrix (Fin n) (Fin n) ℝ)
    (μ : TauCeti.WassersteinSpace 2 (EuclideanSpace ℝ (Fin n))) (t : unitInterval) :
    linearInterpGeodesic A μ t = wassersteinLinearMap (linearInterpMatrix A (t : ℝ)) μ := rfl

@[simp, grind =]
theorem linearInterpGeodesic_zero (A : Matrix (Fin n) (Fin n) ℝ)
    (μ : TauCeti.WassersteinSpace 2 (EuclideanSpace ℝ (Fin n))) :
    linearInterpGeodesic A μ 0 = μ := by
  rw [linearInterpGeodesic_def, Icc.coe_zero, linearInterpMatrix_zero, wassersteinLinearMap_one]

@[simp, grind =]
theorem linearInterpGeodesic_one (A : Matrix (Fin n) (Fin n) ℝ)
    (μ : TauCeti.WassersteinSpace 2 (EuclideanSpace ℝ (Fin n))) :
    linearInterpGeodesic A μ 1 = wassersteinLinearMap A μ := by
  rw [linearInterpGeodesic_def, Icc.coe_one, linearInterpMatrix_one]

@[simp, grind =]
theorem linearInterpGeodesic_one_matrix
    (μ : TauCeti.WassersteinSpace 2 (EuclideanSpace ℝ (Fin n))) (t : unitInterval) :
    linearInterpGeodesic 1 μ t = μ := by
  rw [linearInterpGeodesic_def, linearInterpMatrix_one_matrix, wassersteinLinearMap_one]

/-- For positive-definite `A` and `μ ∈ probFrameSpace n`, `linearInterpGeodesic A μ t` remains in
`probFrameSpace n` for every `t : unitInterval`. -/
theorem linearInterpGeodesic_mem_probFrameSpace {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.PosDef)
    {μ : TauCeti.WassersteinSpace 2 (EuclideanSpace ℝ (Fin n))} (hμ : μ ∈ probFrameSpace n)
    (t : unitInterval) :
    linearInterpGeodesic A μ t ∈ probFrameSpace n :=
  wassersteinLinearMap_mem_probFrameSpace (posDef_linearInterpMatrix hA t.2).isUnit hμ

/-- Constant-speed `2`-Wasserstein geodesic identity along `linearInterpGeodesic`: for
positive-definite `A` and any `μ` in `WassersteinSpace 2`,
`dist (linearInterpGeodesic A μ s) (linearInterpGeodesic A μ t) = dist s t * dist μ (A_# μ)`. -/
theorem dist_linearInterpGeodesic {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.PosDef)
    (μ : TauCeti.WassersteinSpace 2 (EuclideanSpace ℝ (Fin n))) (s t : unitInterval) :
    dist (linearInterpGeodesic A μ s) (linearInterpGeodesic A μ t) =
      dist s t * dist μ (wassersteinLinearMap A μ) := by
  set S := wassersteinFrameMap n μ
  set Ms := linearInterpMatrix A (s : ℝ)
  set Mt := linearInterpMatrix A (t : ℝ)
  have hMs : Ms.PosDef := posDef_linearInterpMatrix hA s.2
  have hMt : Mt.PosDef := posDef_linearInterpMatrix hA t.2
  let _ : Invertible Ms := hMs.isUnit.invertible
  have hcomm : Commute Ms Mt := commute_linearInterpMatrix A s t
  let R := CFC.sqrt Ms
  have hR : R.PosDef := posDef_cfc_sqrt_aux hMs
  let _ : Invertible R := hR.isUnit.invertible
  have hR_comm : Commute R Mt := by
    change Commute (CFC.sqrt Ms) Mt
    rw [Matrix.cfc_sqrt_eq_cfc_real_sqrt hMs.posSemidef]
    exact Commute.cfc_real hcomm Real.sqrt
  have hRinv_comm : R⁻¹ * Mt = Mt * R⁻¹ := by
    calc R⁻¹ * Mt = R⁻¹ * (Mt * R) * R⁻¹ := by
          rw [Matrix.mul_assoc, Matrix.mul_assoc, Matrix.mul_inv_of_invertible, Matrix.mul_one]
      _ = R⁻¹ * (R * Mt) * R⁻¹ := by rw [hR_comm.eq]
      _ = Mt * R⁻¹ := by rw [← Matrix.mul_assoc, Matrix.inv_mul_of_invertible, Matrix.one_mul]
  set B := Mt * Ms⁻¹
  have hB_cong : B = Matrix.congruenceMap Mt R⁻¹ := by
    have hMs_inv : Ms⁻¹ = R⁻¹ * R⁻¹ := by
      change Ms⁻¹ = (CFC.sqrt Ms)⁻¹ * (CFC.sqrt Ms)⁻¹
      nth_rw 1 [← CFC.sqrt_mul_sqrt_self Ms hMs.posSemidef.nonneg]
      rw [Matrix.mul_inv_rev]
    rw [Matrix.congruenceMap_of_isHermitian Mt hR.inv.isHermitian]
    calc Mt * Ms⁻¹ = (Mt * R⁻¹) * R⁻¹ := by rw [hMs_inv, Matrix.mul_assoc]
      _ = R⁻¹ * Mt * R⁻¹ := by rw [hRinv_comm]
  have hB : B.PosDef := hB_cong ▸ Matrix.posDef_congruenceMap hMt hR.inv.isUnit
  have hstep : linearInterpGeodesic A μ t =
      wassersteinLinearMap B (linearInterpGeodesic A μ s) := by
    rw [linearInterpGeodesic_def, linearInterpGeodesic_def, ← wassersteinLinearMap_mul]
    have hBM : B * Ms = Mt := by
      dsimp only [B]; rw [Matrix.mul_assoc, Matrix.inv_mul_of_invertible, Matrix.mul_one]
    rw [hBM]
  have hfib_s : linearInterpGeodesic A μ s ∈ frameFiber (Ms * S * Ms) :=
    wassersteinLinearMap_mem_frameFiber hMs.isHermitian (mem_frameFiber_iff.mpr rfl)
  have hMs1B_left : Ms * (1 - B) = Ms - Mt := by
    dsimp only [B]
    rw [Matrix.mul_sub, Matrix.mul_one, ← Matrix.mul_assoc, hcomm.eq, Matrix.mul_assoc,
      Matrix.mul_inv_of_invertible, Matrix.mul_one]
  have hMs1B_right : (1 - B) * Ms = Ms - Mt := by
    dsimp only [B]
    rw [Matrix.sub_mul, Matrix.one_mul, Matrix.mul_assoc, Matrix.inv_mul_of_invertible,
      Matrix.mul_one]
  have hdiff : Ms - Mt = ((t : ℝ) - (s : ℝ)) • (1 - A) := by
    ext i j; simp [Ms, Mt, linearInterpMatrix_def]; ring
  have hsq_diff : (Ms - Mt) * (Ms - Mt) = ((s : ℝ) - (t : ℝ)) ^ 2 • (1 - A) ^ 2 := by
    rw [hdiff, Matrix.smul_mul, Matrix.mul_smul, smul_smul, ← sq, ← sq]
    congr 1; ring
  have htr : ((Ms * S * Ms) * (1 - B) ^ 2).trace =
      ((s : ℝ) - (t : ℝ)) ^ 2 * (S * (1 - A) ^ 2).trace := by
    calc ((Ms * S * Ms) * (1 - B) ^ 2).trace
        = ((Ms * S) * (Ms * (1 - B)) * (1 - B)).trace := by simp only [sq, Matrix.mul_assoc]
      _ = (((1 - B) * Ms) * S * (Ms * (1 - B))).trace := by
          rw [Matrix.trace_mul_comm ((Ms * S) * (Ms * (1 - B))) (1 - B)]
          simp only [Matrix.mul_assoc]
      _ = (S * ((Ms - Mt) * (Ms - Mt))).trace := by
          rw [hMs1B_left, hMs1B_right, Matrix.trace_mul_comm ((Ms - Mt) * S) (Ms - Mt),
            ← Matrix.mul_assoc, Matrix.trace_mul_comm ((Ms - Mt) * (Ms - Mt)) S]
      _ = ((s : ℝ) - (t : ℝ)) ^ 2 * (S * (1 - A) ^ 2).trace := by
          rw [hsq_diff, Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul]
  refine (sq_eq_sq₀ dist_nonneg (mul_nonneg dist_nonneg dist_nonneg)).mp ?_
  rw [hstep, dist_wassersteinLinearMap_sq hB hfib_s, htr, mul_pow,
    dist_wassersteinLinearMap_sq hA (mem_frameFiber_iff.mpr rfl), Subtype.dist_eq, Real.dist_eq,
    sq_abs]

/-- `linearInterpGeodesic A μ` (`A.PosDef`) is a `2`-Wasserstein displacement interpolation in the
sense of `TauCeti.IsDisplacementInterpolation 2`. -/
theorem isDisplacementInterpolation_linearInterpGeodesic {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.PosDef) (μ : TauCeti.WassersteinSpace 2 (EuclideanSpace ℝ (Fin n))) :
    TauCeti.IsDisplacementInterpolation 2
      (fun t : unitInterval ↦
        (linearInterpGeodesic A μ t : ProbabilityMeasure (EuclideanSpace ℝ (Fin n)))) := by
  let c : unitInterval → ProbabilityMeasure (EuclideanSpace ℝ (Fin n)) :=
    fun t ↦ (linearInterpGeodesic A μ t : ProbabilityMeasure (EuclideanSpace ℝ (Fin n)))
  let T : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) := A.toEuclideanLin
  have hc0 : (c 0 : Measure (EuclideanSpace ℝ (Fin n))) =
      (μ.toProbabilityMeasure : Measure (EuclideanSpace ℝ (Fin n))) := by simp [c]
  have hc1 : (c 1 : Measure (EuclideanSpace ℝ (Fin n))) =
      (μ.toProbabilityMeasure : Measure (EuclideanSpace ℝ (Fin n))).map T := by
    change ((linearInterpGeodesic A μ 1).toProbabilityMeasure :
      Measure (EuclideanSpace ℝ (Fin n))) = _
    rw [linearInterpGeodesic_one, wassersteinLinearMap_toMeasure]
  have hT_meas : Measurable T := A.toEuclideanLin.toContinuousLinearMap.continuous.measurable
  have hlaw : ProbabilityTheory.HasLaw T
      (c 1 : Measure (EuclideanSpace ℝ (Fin n)))
      (c 0 : Measure (EuclideanSpace ℝ (Fin n))) :=
    { aemeasurable := hT_meas.aemeasurable
      map_eq := by rw [hc0, hc1] }
  refine hlaw.isDisplacementInterpolation_smul_add_smul ?_ fun t ↦ ?_
  · rw [hc0, hc1]
    set M := (μ.toProbabilityMeasure : Measure (EuclideanSpace ℝ (Fin n)))
    have hAt : (1 - A)ᵀ = 1 - A := by
      have hA_symm : Aᵀ = A := by
        simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using hA.isHermitian.eq
      rw [Matrix.transpose_sub, Matrix.transpose_one, hA_symm]
    have hint_disp : ∫ x, ‖x - T x‖ ^ 2 ∂M = (wassersteinFrameMap n μ * (1 - A) ^ 2).trace := by
      have hq := ProbabilityTheory.integral_norm_mulVec_sq μ.hasFiniteMoment.memLp_id (1 - A)
      simp only [id_eq, hAt] at hq
      have hcongr : ∫ x, ‖x - T x‖ ^ 2 ∂M = ∫ x, ‖(1 - A).toEuclideanLin x‖ ^ 2 ∂M :=
        integral_congr_ae (ae_of_all M fun x ↦ by
          dsimp only [T]
          rw [map_sub, LinearMap.sub_apply, Matrix.toLpLin_one, LinearMap.id_apply])
      rw [hcongr, hq, ← probFrameMatrix_eq_secondMomentMatrix μ.hasFiniteMoment,
        ← wassersteinFrameMap_apply,
        Matrix.trace_mul_comm ((1 - A) * (1 - A)) (wassersteinFrameMap n μ), ← sq]
    have hint_int : Integrable (fun x : EuclideanSpace ℝ (Fin n) ↦ ‖x - T x‖ ^ 2) M :=
      (μ.hasFiniteMoment.memLp_id.sub
        (A.toEuclideanLin.toContinuousLinearMap.comp_memLp'
          μ.hasFiniteMoment.memLp_id)).norm.integrable_sq
    have heLp_sq : eLpNorm (fun z : EuclideanSpace ℝ (Fin n) × _ ↦ edist z.1 z.2) 2
        (TauCeti.graphPlan T M) ^ (2 : ℝ) =
        TauCeti.wassersteinEDist 2 M (M.map T) ^ (2 : ℝ) := by
      have hr := TauCeti.eLpNorm_rpow_eq_lintegral (p := 2) (μ := TauCeti.graphPlan T M)
        (f := fun z : EuclideanSpace ℝ (Fin n) × _ ↦ edist z.1 z.2)
        two_ne_zero ENNReal.ofNat_ne_top measurable_edist.aemeasurable
      simp only [ENNReal.toReal_ofNat] at hr
      rw [hr, TauCeti.graphPlan_def,
        lintegral_map (measurable_edist.pow_const 2) (measurable_id'.prodMk hT_meas)]
      have hl : (∫⁻ x, edist x (T x) ^ (2 : ℝ) ∂M) = ENNReal.ofReal (∫ x, ‖x - T x‖ ^ 2 ∂M) := by
        rw [ofReal_integral_eq_lintegral_ofReal hint_int (ae_of_all M fun _ ↦ sq_nonneg _)]
        refine lintegral_congr fun x ↦ ?_
        rw [ENNReal.rpow_two, edist_dist, dist_eq_norm, ENNReal.ofReal_pow (norm_nonneg _)]
      rw [hl, hint_disp, ← dist_wassersteinLinearMap_sq hA (mem_frameFiber_iff.mpr rfl),
        TauCeti.WassersteinSpace.dist_def, wassersteinLinearMap_toMeasure]
      have hW_ne : TauCeti.wassersteinEDist 2 M (M.map T) ≠ ∞ :=
        (TauCeti.hasFiniteMoment_iff_wassersteinEDist_ne_top_of_hasFiniteMoment measurable_edist
          μ.hasFiniteMoment).mp
          (hasFiniteMoment_map_clm μ.hasFiniteMoment A.toEuclideanLin.toContinuousLinearMap)
      rw [← ENNReal.toReal_pow, ENNReal.ofReal_toReal (ENNReal.pow_ne_top hW_ne), ENNReal.rpow_two]
    exact ENNReal.rpow_left_injective two_ne_zero heLp_sq
  · rw [hc0]
    change ((linearInterpGeodesic A μ t).toProbabilityMeasure :
      Measure (EuclideanSpace ℝ (Fin n))) = _
    rw [linearInterpGeodesic_def, wassersteinLinearMap_toMeasure]
    congr 1; funext x
    simp [linearInterpMatrix_def, T]

/-- Extending `linearInterpGeodesic A μ` (`A.PosDef`) via `Set.IccExtend` yields a metric geodesic
segment in `TauCeti.WassersteinSpace 2 (EuclideanSpace ℝ (Fin n))` from `μ` to
`wassersteinLinearMap A μ`. -/
theorem isGeodesicSegment_linearInterpGeodesic {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.PosDef)
    (μ : TauCeti.WassersteinSpace 2 (EuclideanSpace ℝ (Fin n))) :
    TauCeti.IsGeodesicSegment (Set.IccExtend zero_le_one (linearInterpGeodesic A μ))
      μ (wassersteinLinearMap A μ) := by
  have h := (TauCeti.WassersteinSpace.isGeodesicSegment_iff_isDisplacementInterpolation
    (p := 2) (X := EuclideanSpace ℝ (Fin n)) (by norm_num : (1 : ℝ≥0∞) < 2) ENNReal.ofNat_ne_top
    (γ := Set.IccExtend zero_le_one (linearInterpGeodesic A μ))).mpr
  simp only [Set.IccExtend_left, Set.IccExtend_right, Set.IccExtend_val] at h
  have hseg := h (isDisplacementInterpolation_linearInterpGeodesic hA μ)
  rwa [show (⟨0, Set.left_mem_Icc.mpr zero_le_one⟩ : unitInterval) = 0 from rfl,
    show (⟨1, Set.right_mem_Icc.mpr zero_le_one⟩ : unitInterval) = 1 from rfl,
    linearInterpGeodesic_zero, linearInterpGeodesic_one] at hseg

end CongruenceLiftAndGeodesics

end MeasureTheory

end Papers.arxiv_2501_02602

end

end
