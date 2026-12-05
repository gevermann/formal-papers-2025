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

public import Papers.arxiv_2501_02602.CongruenceMatrix
public import Papers.arxiv_2501_02602.HyperplaneFrame

import PaperLib.MeasureTheory.OptimalTransport.GaussianBures
import TauCeti.MeasureTheory.Measure.ProbabilityMeasure.Convex

/-!
# Centering, Hyperplane Projection Estimates, and Gelbrich Bounds for Probabilistic Frames

Mean centering, singular range-projector identities, optimal linear pushforward matrices between
measures, directional and orthonormal-basis hyperplane `2`-Wasserstein lower bounds with diagonal
positive-semidefinite pushforward equality characterizations, coupling second-moment expansions, and
Gelbrich lower bounds on `EuclideanSpace ℝ (Fin n)`.

## Main declarations

- **Centering, range projector & optimal pushforward matrices**: `MeasureTheory.measureMean`,
  `MeasureTheory.centeredMeasure`, `MeasureTheory.measureOptimalPushMatrix`,
  `MeasureTheory.frameRangeProj`, `MeasureTheory.isProbabilityMeasure_centeredMeasure`,
  `MeasureTheory.hasFiniteMoment_centeredMeasure`,
  `MeasureTheory.hasFiniteMoment_two_centeredMeasure`, `MeasureTheory.measureMean_centeredMeasure`,
  `MeasureTheory.measureMean_map_toEuclideanLin`,
  `MeasureTheory.centeredMeasure_map_toEuclideanLin`,
  `MeasureTheory.probFrameMatrix_centeredMeasure`,
  `MeasureTheory.measureOptimalPushMatrix_centeredMeasure`,
  `MeasureTheory.frameRangeProj_of_isProbFrame`, `MeasureTheory.map_frameRangeProj_eq_self`,
  `MeasureTheory.measureOptimalPushMatrix_map_posSemidef`,
  `MeasureTheory.measureOptimalPushMatrix_map_of_isProbFrame`,
  `MeasureTheory.centeredMeasure_map_frameRangeProj_eq_of_eq_map`.
- **Hyperplane projection lower bounds & equality characterizations**:
  `MeasureTheory.sq_sub_wasserstein_orthoProjCompl_le_orthoProjSpan`,
  `MeasureTheory.abs_sub_wasserstein_orthoProjCompl_le`,
  `MeasureTheory.sum_wasserstein_orthoProjSpan_sq_le`,
  `MeasureTheory.sum_sq_sub_wasserstein_orthoProjCompl_le`,
  `MeasureTheory.sum_sq_sub_wasserstein_orthoProjCompl_eq_of_posSemidef_diag`,
  `MeasureTheory.sum_sq_sub_wasserstein_orthoProjCompl_eq_iff_of_isProbFrame`,
  `MeasureTheory.exists_not_isProbFrame_wasserstein_proj_eq_not_exists_linear_map_finTwo`.
- **Coupling second-moment expansion & Gelbrich bounds**:
  `MeasureTheory.integral_norm_sub_sq_eq_trace_of_isCoupling`,
  `MeasureTheory.posSemidef_fromBlocks_probFrameMatrix_of_isCoupling`,
  `MeasureTheory.frameBuresDist_probFrameMatrix_sq_le`,
  `MeasureTheory.frameBuresDist_probFrameMatrix_le`,
  `MeasureTheory.trace_mul_one_sub_measureOptimalPushMatrix_sq_le`,
  `MeasureTheory.wasserstein_sq_eq_frameBuresDist_sq_of_eq_map`.

## Source correspondence

`Wasserstein2.tex` (`arXiv:2501.02602`, lines `164–167`, `542–757`):
- `542–590` (`\label{Lemma:A_properties}`, `\label{lemma:push}`, `\label{lemma:cent_opt_cond}`):
  `measureMean`, `centeredMeasure`, `measureOptimalPushMatrix`, `frameRangeProj`,
  `probFrameMatrix_centeredMeasure`, `measureOptimalPushMatrix_centeredMeasure`,
  `map_frameRangeProj_eq_self`, `measureOptimalPushMatrix_map_posSemidef`,
  `measureOptimalPushMatrix_map_of_isProbFrame`, `centeredMeasure_map_frameRangeProj_eq_of_eq_map`.
- `164–167`, `596–634` (`\label{prop:wasserstein_upper_est_and_eq_cond}`,
  `\label{prop:est:was:gen_proj_rel}`, `\label{was_proj_est}`, `\label{was_ltwo_est}`):
  `sq_sub_wasserstein_orthoProjCompl_le_orthoProjSpan`,
  `abs_sub_wasserstein_orthoProjCompl_le`, `sum_wasserstein_orthoProjSpan_sq_le`,
  `sum_sq_sub_wasserstein_orthoProjCompl_le`,
  `sum_sq_sub_wasserstein_orthoProjCompl_eq_of_posSemidef_diag`,
  `sum_sq_sub_wasserstein_orthoProjCompl_eq_iff_of_isProbFrame`.
- `683–757` (`\label{prop_lower_est}`, `\label{matrix_ineq_lower_est}`,
  `\label{frame_op_coupling}`): `integral_norm_sub_sq_eq_trace_of_isCoupling`,
  `posSemidef_fromBlocks_probFrameMatrix_of_isCoupling`, `frameBuresDist_probFrameMatrix_sq_le`,
  `trace_mul_one_sub_measureOptimalPushMatrix_sq_le`,
  `wasserstein_sq_eq_frameBuresDist_sq_of_eq_map`.

## Formalization notes

- On `Wasserstein2.tex:167`, the necessity direction of the equality characterization in
  `\label{prop:est:was:gen_proj_rel}` requires `μ` to be a probabilistic frame (`IsProbFrame μ`,
  proved in `sum_sq_sub_wasserstein_orthoProjCompl_eq_iff_of_isProbFrame`). For degenerate laws in
  `P_2(ℝ^2) \ P_{++}(ℝ^2)` such as `μ = δ_0` and `ν = (1/2) δ_{e_0} + (1/2) δ_{-e_0}`, equality
  holds for the standard orthonormal basis while no linear map satisfies `ν = T_# μ`
  (`exists_not_isProbFrame_wasserstein_proj_eq_not_exists_linear_map_finTwo`).
-/

@[expose] public section

noncomputable section

open Filter Matrix _root_.MeasureTheory ProbabilityTheory Set Topology WithLp
open scoped ENNReal NNReal InnerProductSpace RealInnerProductSpace MatrixOrder

namespace Papers.arxiv_2501_02602

namespace MeasureTheory

/-! ### 1. Mean, centered measure, range projector, and optimal pushforward properties -/

section CenteringAndRangeProj
variable {n : ℕ}

/-- Mean (center of mass) `m_μ = ∫ v, v ∂μ` of a measure on `EuclideanSpace ℝ (Fin n)`. -/
def measureMean (μ : Measure (EuclideanSpace ℝ (Fin n))) : EuclideanSpace ℝ (Fin n) :=
  ∫ v, v ∂μ

/-- Definitional expansion of `MeasureTheory.measureMean`. -/
theorem measureMean_def (μ : Measure (EuclideanSpace ℝ (Fin n))) :
    measureMean μ = ∫ v, v ∂μ := rfl

/-- Centered measure `μ̄ = (v ↦ v - m_μ)_# μ` on `EuclideanSpace ℝ (Fin n)`. -/
def centeredMeasure (μ : Measure (EuclideanSpace ℝ (Fin n))) :
    Measure (EuclideanSpace ℝ (Fin n)) :=
  μ.map (fun v ↦ v - measureMean μ)

/-- Definitional expansion of `MeasureTheory.centeredMeasure`. -/
theorem centeredMeasure_def (μ : Measure (EuclideanSpace ℝ (Fin n))) :
    centeredMeasure μ = μ.map (fun v ↦ v - measureMean μ) := rfl

/-- Optimal linear pushforward matrix `A_{μ, ν} = optimalPushMatrix S_μ S_ν` between the frame
matrices of `μ` and `ν`. -/
def measureOptimalPushMatrix (μ ν : Measure (EuclideanSpace ℝ (Fin n))) :
    Matrix (Fin n) (Fin n) ℝ :=
  Matrix.optimalPushMatrix (probFrameMatrix μ) (probFrameMatrix ν)

/-- Definitional expansion of `MeasureTheory.measureOptimalPushMatrix`. -/
theorem measureOptimalPushMatrix_def (μ ν : Measure (EuclideanSpace ℝ (Fin n))) :
    measureOptimalPushMatrix μ ν =
      Matrix.optimalPushMatrix (probFrameMatrix μ) (probFrameMatrix ν) := rfl

/-- Orthogonal range projector matrix `Π_μ = (S_μ).hermitianRangeProj` onto the image of `S_μ`. -/
def frameRangeProj (μ : Measure (EuclideanSpace ℝ (Fin n))) : Matrix (Fin n) (Fin n) ℝ :=
  (probFrameMatrix μ).hermitianRangeProj

/-- Definitional expansion of `MeasureTheory.frameRangeProj`. -/
theorem frameRangeProj_def (μ : Measure (EuclideanSpace ℝ (Fin n))) :
    frameRangeProj μ = (probFrameMatrix μ).hermitianRangeProj := rfl

/-- Centering preserves total mass `1` for probability measures. -/
instance isProbabilityMeasure_centeredMeasure (μ : Measure (EuclideanSpace ℝ (Fin n)))
    [IsProbabilityMeasure μ] : IsProbabilityMeasure (centeredMeasure μ) := by
  rw [centeredMeasure_def]
  exact (Measure.isProbabilityMeasure_map_iff
    (continuous_id.sub continuous_const).aemeasurable).2 inferInstance

/-- Centering preserves finite `p`-moments for every exponent `p : ℝ≥0∞`. -/
theorem hasFiniteMoment_centeredMeasure {p : ℝ≥0∞} {μ : Measure (EuclideanSpace ℝ (Fin n))}
    (hμ : TauCeti.HasFiniteMoment p μ) : TauCeti.HasFiniteMoment p (centeredMeasure μ) := by
  rw [centeredMeasure_def]
  have hlip : LipschitzWith 1 (fun v : EuclideanSpace ℝ (Fin n) ↦ v - measureMean μ) :=
    LipschitzWith.of_dist_le_mul fun x y ↦ by simp [dist_eq_norm, sub_sub_sub_cancel_right]
  exact hμ.map (fun _ ↦ measurable_edist_right) (continuous_id.sub continuous_const).measurable hlip

/-- Centering preserves finite second moments. -/
theorem hasFiniteMoment_two_centeredMeasure {μ : Measure (EuclideanSpace ℝ (Fin n))}
    (hμ : TauCeti.HasFiniteMoment 2 μ) : TauCeti.HasFiniteMoment 2 (centeredMeasure μ) :=
  hasFiniteMoment_centeredMeasure hμ

/-- The centered measure of any finite-second-moment probability measure has zero mean. -/
@[simp] theorem measureMean_centeredMeasure {μ : Measure (EuclideanSpace ℝ (Fin n))}
    [IsProbabilityMeasure μ] (hμ : TauCeti.HasFiniteMoment 2 μ) :
    measureMean (centeredMeasure μ) = 0 := by
  have hmeas : Measurable (fun v : EuclideanSpace ℝ (Fin n) ↦ v - measureMean μ) := by fun_prop
  have hid : AEStronglyMeasurable (fun v : EuclideanSpace ℝ (Fin n) ↦ v) (centeredMeasure μ) :=
    continuous_id.aestronglyMeasurable
  rw [measureMean_def, centeredMeasure_def, integral_map hmeas.aemeasurable hid,
    integral_sub (f := fun v ↦ v) (hμ.memLp_id.integrable one_le_two) (integrable_const _),
    integral_const, probReal_univ, one_smul, ← measureMean_def, sub_self]

/-- Linear pushforward commutes with `measureMean` under finite second moment. -/
theorem measureMean_map_toEuclideanLin {μ : Measure (EuclideanSpace ℝ (Fin n))}
    [IsFiniteMeasure μ] (hμ : TauCeti.HasFiniteMoment 2 μ) (L : Matrix (Fin n) (Fin n) ℝ) :
    measureMean (μ.map L.toEuclideanLin) = L.toEuclideanLin (measureMean μ) := by
  have hL : Continuous (L.toEuclideanLin : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) :=
    L.toEuclideanLin.toContinuousLinearMap.continuous
  have hid : AEStronglyMeasurable (fun v : EuclideanSpace ℝ (Fin n) ↦ v)
      (μ.map L.toEuclideanLin) := continuous_id.aestronglyMeasurable
  rw [measureMean_def, integral_map hL.aemeasurable hid, measureMean_def]
  simpa only [id_eq, LinearMap.coe_toContinuousLinearMap'] using
    L.toEuclideanLin.toContinuousLinearMap.integral_comp_comm
      (hμ.memLp_id.integrable one_le_two)

/-- Centering commutes with linear pushforward for finite-second-moment probability measures. -/
theorem centeredMeasure_map_toEuclideanLin {μ : Measure (EuclideanSpace ℝ (Fin n))}
    [IsProbabilityMeasure μ] (hμ : TauCeti.HasFiniteMoment 2 μ) (L : Matrix (Fin n) (Fin n) ℝ) :
    centeredMeasure (μ.map L.toEuclideanLin) = (centeredMeasure μ).map L.toEuclideanLin := by
  have hL : Measurable (L.toEuclideanLin : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) :=
    L.toEuclideanLin.toContinuousLinearMap.continuous.measurable
  have hsub (c : EuclideanSpace ℝ (Fin n)) :
      Measurable (fun v : EuclideanSpace ℝ (Fin n) ↦ v - c) := by fun_prop
  rw [centeredMeasure_def, measureMean_map_toEuclideanLin hμ L, centeredMeasure_def,
    Measure.map_map (hsub _) hL, Measure.map_map hL (hsub _)]
  congr 1; funext v; simp [map_sub]

/-- The frame matrix of the centered measure `centeredMeasure μ` equals `TauCeti.covMatrix μ`. -/
theorem probFrameMatrix_centeredMeasure {μ : Measure (EuclideanSpace ℝ (Fin n))}
    [IsProbabilityMeasure μ] (hμ : TauCeti.HasFiniteMoment 2 μ) :
    probFrameMatrix (centeredMeasure μ) = TauCeti.covMatrix μ := by
  rw [probFrameMatrix_eq_secondMomentMatrix (hasFiniteMoment_two_centeredMeasure hμ)]
  have hmeas : Measurable (fun v : EuclideanSpace ℝ (Fin n) ↦ v - measureMean μ) := by fun_prop
  have hint : Integrable (id : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) μ :=
    hμ.memLp_id.integrable one_le_two
  have hm (k : Fin n) : (measureMean μ) k = ∫ x, x k ∂μ := by
    rw [measureMean_def]
    simpa only [id_eq, EuclideanSpace.coe_proj] using
      ((EuclideanSpace.proj (𝕜 := ℝ) k).integral_comp_comm hint).symm
  ext i j
  have hmeas_ij : AEStronglyMeasurable (fun y : EuclideanSpace ℝ (Fin n) ↦ (id y).ofLp i *
      (id y).ofLp j) (centeredMeasure μ) :=
    (((EuclideanSpace.proj (𝕜 := ℝ) i).continuous).mul
      (EuclideanSpace.proj (𝕜 := ℝ) j).continuous).aestronglyMeasurable
  rw [ProbabilityTheory.secondMomentMatrix_apply, centeredMeasure_def,
    integral_map hmeas.aemeasurable hmeas_ij,
    TauCeti.covMatrix_apply, ProbabilityTheory.covariance]
  exact integral_congr_ae (ae_of_all μ fun x ↦ by simp [hm])

/-- Optimal pushforward matrix between centered measures equals `optimalPushMatrix Σ_μ Σ_ν`. -/
theorem measureOptimalPushMatrix_centeredMeasure
    {μ ν : Measure (EuclideanSpace ℝ (Fin n))} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hμ : TauCeti.HasFiniteMoment 2 μ) (hν : TauCeti.HasFiniteMoment 2 ν) :
    measureOptimalPushMatrix (centeredMeasure μ) (centeredMeasure ν) =
      Matrix.optimalPushMatrix (TauCeti.covMatrix μ) (TauCeti.covMatrix ν) := by
  rw [measureOptimalPushMatrix_def, probFrameMatrix_centeredMeasure hμ,
    probFrameMatrix_centeredMeasure hν]

/-- `frameRangeProj μ` is symmetric for every measure `μ`. -/
@[simp] theorem transpose_frameRangeProj (μ : Measure (EuclideanSpace ℝ (Fin n))) :
    (frameRangeProj μ)ᵀ = frameRangeProj μ := by
  rw [frameRangeProj_def]
  simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
    (Matrix.isHermitian_hermitianRangeProj (probFrameMatrix μ)).eq

/-- When `μ` is a probabilistic frame, `frameRangeProj μ = 1`. -/
theorem frameRangeProj_of_isProbFrame {μ : Measure (EuclideanSpace ℝ (Fin n))}
    (hμ : IsProbFrame μ) : frameRangeProj μ = 1 := by
  have hpd := (posDef_probFrameMatrix_iff hμ.isProbabilityMeasure hμ.hasFiniteMoment).mpr hμ
  let _ : Invertible (probFrameMatrix μ) := hpd.isUnit.invertible
  rw [frameRangeProj_def, Matrix.hermitianRangeProj_def,
    Matrix.hermitianPseudoInverse_of_posDef hpd, Matrix.mul_inv_of_invertible]

/-- Every finite measure with finite second moment is invariant under pushforward by its own frame
range projector `frameRangeProj μ`. -/
@[simp] theorem map_frameRangeProj_eq_self {μ : Measure (EuclideanSpace ℝ (Fin n))}
    [IsFiniteMeasure μ] (hμ : TauCeti.HasFiniteMoment 2 μ) :
    μ.map (frameRangeProj μ).toEuclideanLin = μ := by
  set P := frameRangeProj μ
  have hPS : (1 - P) * probFrameMatrix μ = 0 := by
    dsimp only [P]
    rw [Matrix.sub_mul, Matrix.one_mul, frameRangeProj_def,
      Matrix.hermitianRangeProj_mul_eq (isHermitian_probFrameMatrix μ), sub_self]
  have hint_sq : Integrable (fun x ↦ ‖(1 - P).toEuclideanLin x‖ ^ 2) μ :=
    ((1 - P).toEuclideanLin.toContinuousLinearMap.comp_memLp' hμ.memLp_id).norm.integrable_sq
  have hzero_int : ∫ x, ‖(1 - P).toEuclideanLin x‖ ^ 2 ∂μ = 0 := by
    have hq := ProbabilityTheory.integral_norm_mulVec_sq hμ.memLp_id (1 - P)
    simp only [id_eq] at hq
    rw [hq, ← probFrameMatrix_eq_secondMomentMatrix hμ, Matrix.mul_assoc, hPS, Matrix.mul_zero,
      Matrix.trace_zero]
  have hae : (fun x : EuclideanSpace ℝ (Fin n) ↦ P.toEuclideanLin x) =ᵐ[μ] id := by
    have hae0 := (integral_eq_zero_iff_of_nonneg (fun _ ↦ sq_nonneg _) hint_sq).mp hzero_int
    filter_upwards [hae0] with x hx
    have h0 : (1 - P).toEuclideanLin x = 0 := norm_eq_zero.mp (sq_eq_zero_iff.mp hx)
    rw [map_sub, LinearMap.sub_apply, Matrix.toLpLin_one, LinearMap.id_apply, sub_eq_zero] at h0
    exact h0.symm
  rw [Measure.map_congr hae, Measure.map_id]

/-- `measureOptimalPushMatrix μ ν` is always symmetric and positive semidefinite. -/
theorem posSemidef_measureOptimalPushMatrix (μ ν : Measure (EuclideanSpace ℝ (Fin n))) :
    (measureOptimalPushMatrix μ ν).PosSemidef := by
  rw [measureOptimalPushMatrix_def]
  exact Matrix.posSemidef_optimalPushMatrix _ (posSemidef_probFrameMatrix ν)

/-- For a finite measure `μ` with finite second moment and positive-semidefinite `S`,
`measureOptimalPushMatrix μ (μ.map S.toEuclideanLin)` equals
`frameRangeProj μ * S * frameRangeProj μ`. -/
theorem measureOptimalPushMatrix_map_posSemidef {μ : Measure (EuclideanSpace ℝ (Fin n))}
    [IsFiniteMeasure μ] (hμ : TauCeti.HasFiniteMoment 2 μ) {S : Matrix (Fin n) (Fin n) ℝ}
    (hS : S.PosSemidef) :
    measureOptimalPushMatrix μ (μ.map S.toEuclideanLin) =
      frameRangeProj μ * S * frameRangeProj μ := by
  have hSt : Sᵀ = S := by
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using hS.isHermitian.eq
  rw [measureOptimalPushMatrix_def, probFrameMatrix_map_toEuclideanLin hμ S, hSt,
    Matrix.optimalPushMatrix_mul_self_mul (posSemidef_probFrameMatrix μ) hS, frameRangeProj_def]

/-- When `μ` is a probabilistic frame and `S` is positive semidefinite,
`measureOptimalPushMatrix μ (μ.map S.toEuclideanLin) = S`. -/
theorem measureOptimalPushMatrix_map_of_isProbFrame {μ : Measure (EuclideanSpace ℝ (Fin n))}
    (hμ : IsProbFrame μ) {S : Matrix (Fin n) (Fin n) ℝ} (hS : S.PosSemidef) :
    measureOptimalPushMatrix μ (μ.map S.toEuclideanLin) = S := by
  have hprob := hμ.isProbabilityMeasure
  rw [measureOptimalPushMatrix_map_posSemidef hμ.hasFiniteMoment hS,
    frameRangeProj_of_isProbFrame hμ, Matrix.one_mul, Matrix.mul_one]

/-- If `ν = μ.map (measureOptimalPushMatrix μ ν).toEuclideanLin` for finite-second-moment
probability measures `μ, ν`, then centering preserves the projected optimality relation
`(Π_{μ̄})_# ν̄ = (A_{μ̄, ν̄})_# μ̄`. -/
theorem centeredMeasure_map_frameRangeProj_eq_of_eq_map
    {μ ν : Measure (EuclideanSpace ℝ (Fin n))} [IsProbabilityMeasure μ]
    (hμ : TauCeti.HasFiniteMoment 2 μ)
    (hν_eq : ν = μ.map (measureOptimalPushMatrix μ ν).toEuclideanLin) :
    (centeredMeasure ν).map (frameRangeProj (centeredMeasure μ)).toEuclideanLin =
      (centeredMeasure μ).map
        (measureOptimalPushMatrix (centeredMeasure μ) (centeredMeasure ν)).toEuclideanLin := by
  set A := measureOptimalPushMatrix μ ν
  set Q := frameRangeProj (centeredMeasure μ)
  have hA : A.PosSemidef := posSemidef_measureOptimalPushMatrix μ ν
  have hcent_ν : centeredMeasure ν = (centeredMeasure μ).map A.toEuclideanLin := by
    rw [hν_eq, centeredMeasure_map_toEuclideanLin hμ A]
  have hopt_cent : measureOptimalPushMatrix (centeredMeasure μ) (centeredMeasure ν) =
      Q * A * Q := by
    rw [hcent_ν]
    exact measureOptimalPushMatrix_map_posSemidef (hasFiniteMoment_two_centeredMeasure hμ) hA
  have hmeasA : Measurable (A.toEuclideanLin : EuclideanSpace ℝ (Fin n) → _) :=
    A.toEuclideanLin.toContinuousLinearMap.continuous.measurable
  have hmeasQ : Measurable (Q.toEuclideanLin : EuclideanSpace ℝ (Fin n) → _) :=
    Q.toEuclideanLin.toContinuousLinearMap.continuous.measurable
  rw [hopt_cent, hcent_ν]
  have hcomp : ((Q * A * Q).toEuclideanLin : EuclideanSpace ℝ (Fin n) → _) =
      Q.toEuclideanLin ∘ A.toEuclideanLin ∘ Q.toEuclideanLin := by
    funext x; simp [Matrix.toLpLin_mul_same]
  rw [hcomp, ← Measure.map_map hmeasQ (hmeasA.comp hmeasQ), ← Measure.map_map hmeasA hmeasQ,
    map_frameRangeProj_eq_self (hasFiniteMoment_two_centeredMeasure hμ)]

end CenteringAndRangeProj

/-! ### 2. Projection Wasserstein lower bounds and equality characterizations -/

section ProjectionBounds
variable {n : ℕ}

private lemma diracProba_toMeasure_eq {X : Type*} [MeasurableSpace X] (x : X) :
    ((diracProba x : ProbabilityMeasure X) : Measure X) = Measure.dirac x :=
  Measure.ext fun s hs ↦ by rw [diracProba_toMeasure_apply' x hs, Measure.dirac_apply' x hs]

private lemma map_dirac_zero {E : Type*} [AddZeroClass E] [MeasurableSpace E]
    {f : E → E} (hf : Measurable f) (hf0 : f 0 = 0) :
    (Measure.dirac (0 : E)).map f = Measure.dirac 0 := by
  ext s hs
  rw [Measure.map_apply hf hs, Measure.dirac_apply' _ hs, Measure.dirac_apply' _ (hf hs)]
  by_cases h0 : (0 : E) ∈ s <;> simp [h0, hf0]

private def mkW2 (μ : Measure (EuclideanSpace ℝ (Fin n))) [hprob : IsProbabilityMeasure μ]
    (hμ : TauCeti.HasFiniteMoment 2 μ) : TauCeti.WassersteinSpace 2 (EuclideanSpace ℝ (Fin n)) :=
  TauCeti.WassersteinSpace.mk (⟨μ, hprob⟩ : ProbabilityMeasure _) hμ

private lemma mkW2_toMeasure (μ : Measure (EuclideanSpace ℝ (Fin n))) [IsProbabilityMeasure μ]
    (hμ : TauCeti.HasFiniteMoment 2 μ) :
    ((mkW2 μ hμ).toProbabilityMeasure : Measure (EuclideanSpace ℝ (Fin n))) = μ :=
  (congrArg ProbabilityMeasure.toMeasure (TauCeti.WassersteinSpace.coe_mk _ _)).trans
    (ProbabilityMeasure.coe_mk _ _)

/-- For an optimal quadratic coupling `γ` of finite-second-moment probability measures `μ, ν`,
`(W_2(μ, ν)).toReal ^ 2 = ∫ z, ‖z.1 - z.2‖ ^ 2 ∂γ`. -/
theorem wassersteinEDist_two_toReal_sq_eq_integral_of_optimal
    {μ ν : Measure (EuclideanSpace ℝ (Fin n))} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hμ : TauCeti.HasFiniteMoment 2 μ) (hν : TauCeti.HasFiniteMoment 2 ν)
    {γ : Measure (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n))}
    (hγ : TauCeti.IsOptimalCoupling (fun z ↦ edist z.1 z.2 ^ (2 : ℝ≥0∞).toReal) γ μ ν) :
    (TauCeti.wassersteinEDist 2 μ ν).toReal ^ 2 = ∫ z, ‖z.1 - z.2‖ ^ 2 ∂γ := by
  have hγ' : TauCeti.IsOptimalCoupling (fun z ↦ edist z.1 z.2 ^ (2 : ℝ)) γ
      ((mkW2 μ hμ).toProbabilityMeasure : Measure _)
      ((mkW2 ν hν).toProbabilityMeasure : Measure _) := by
    rw [mkW2_toMeasure, mkW2_toMeasure]; simpa only [ENNReal.toReal_ofNat] using hγ
  have h := TauCeti.WassersteinSpace.dist_sq_eq_integral (ν₀ := mkW2 μ hμ) (ν₁ := mkW2 ν hν) hγ'
  rwa [TauCeti.WassersteinSpace.dist_def, mkW2_toMeasure, mkW2_toMeasure] at h

/-- For any coupling `γ` of finite-second-moment probability measures `μ, ν`,
`(W_2(μ, ν)).toReal ^ 2 ≤ ∫ z, ‖z.1 - z.2‖ ^ 2 ∂γ`. -/
theorem wassersteinEDist_two_toReal_sq_le_integral_of_isCoupling
    {μ ν : Measure (EuclideanSpace ℝ (Fin n))} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hμ : TauCeti.HasFiniteMoment 2 μ) (hν : TauCeti.HasFiniteMoment 2 ν)
    {γ : Measure (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n))}
    (hγ : TauCeti.IsCoupling γ μ ν) :
    (TauCeti.wassersteinEDist 2 μ ν).toReal ^ 2 ≤ ∫ z, ‖z.1 - z.2‖ ^ 2 ∂γ := by
  have hγ' : TauCeti.IsCoupling γ ((mkW2 μ hμ).toProbabilityMeasure : Measure _)
      ((mkW2 ν hν).toProbabilityMeasure : Measure _) := by
    rwa [mkW2_toMeasure, mkW2_toMeasure]
  have h := TauCeti.WassersteinSpace.dist_sq_le_integral (ν₀ := mkW2 μ hμ) (ν₁ := mkW2 ν hν) hγ'
  rwa [TauCeti.WassersteinSpace.dist_def, mkW2_toMeasure, mkW2_toMeasure] at h

/-- For a unit vector `x` and finite-second-moment probability measures `μ, ν`,
`(W_2(μ, (π_{x^⊥})_# μ) - W_2(ν, (π_{x^⊥})_# ν))^2 ≤ W_2((π_x)_# μ, (π_x)_# ν)^2`. -/
theorem sq_sub_wasserstein_orthoProjCompl_le_orthoProjSpan
    {μ ν : Measure (EuclideanSpace ℝ (Fin n))} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hμ : TauCeti.HasFiniteMoment 2 μ) (hν : TauCeti.HasFiniteMoment 2 ν)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1) :
    ((TauCeti.wassersteinEDist 2 μ (μ.map (orthoProjCompl x))).toReal -
        (TauCeti.wassersteinEDist 2 ν (ν.map (orthoProjCompl x))).toReal) ^ 2 ≤
      (TauCeti.wassersteinEDist 2 (μ.map (orthoProjSpan x))
        (ν.map (orthoProjSpan x))).toReal ^ 2 := by
  have hof2 : ENNReal.ofReal 2 = (2 : ℝ≥0∞) := by norm_num
  have hμ' : TauCeti.HasFiniteMoment (ENNReal.ofReal 2) μ := by rwa [hof2]
  have hν' : TauCeti.HasFiniteMoment (ENNReal.ofReal 2) ν := by rwa [hof2]
  have _ : IsProbabilityMeasure (μ.map (orthoProjSpan x)) :=
    (Measure.isProbabilityMeasure_map_iff (orthoProjSpan x).continuous.aemeasurable).2 inferInstance
  have _ : IsProbabilityMeasure (ν.map (orthoProjSpan x)) :=
    (Measure.isProbabilityMeasure_map_iff (orthoProjSpan x).continuous.aemeasurable).2 inferInstance
  let A := mkW2 (μ.map (orthoProjSpan x)) (hasFiniteMoment_map_clm hμ (orthoProjSpan x))
  let B := mkW2 (ν.map (orthoProjSpan x)) (hasFiniteMoment_map_clm hν (orthoProjSpan x))
  let O := mkW2 (Measure.dirac (0 : EuclideanSpace ℝ (Fin n))) (TauCeti.hasFiniteMoment_dirac 2 0)
  have hAO : dist A O = (TauCeti.wassersteinEDist 2 μ (μ.map (orthoProjCompl x))).toReal := by
    have h := wassersteinEDist_orthoProjCompl_eq_orthoProjSpan_dirac_zero
      (by norm_num : (1 : ℝ) ≤ 2) hμ' hx
    rw [hof2] at h; rw [TauCeti.WassersteinSpace.dist_def, mkW2_toMeasure, mkW2_toMeasure, h]
  have hBO : dist B O = (TauCeti.wassersteinEDist 2 ν (ν.map (orthoProjCompl x))).toReal := by
    have h := wassersteinEDist_orthoProjCompl_eq_orthoProjSpan_dirac_zero
      (by norm_num : (1 : ℝ) ≤ 2) hν' hx
    rw [hof2] at h; rw [TauCeti.WassersteinSpace.dist_def, mkW2_toMeasure, mkW2_toMeasure, h]
  have hAB : dist A B =
      (TauCeti.wassersteinEDist 2 (μ.map (orthoProjSpan x)) (ν.map (orthoProjSpan x))).toReal := by
    rw [TauCeti.WassersteinSpace.dist_def, mkW2_toMeasure, mkW2_toMeasure]
  have htri : |dist A O - dist B O| ≤ dist A B := abs_dist_sub_le A B O
  rw [hAO, hBO, hAB] at htri
  exact sq_le_sq.mpr (by rwa [abs_of_nonneg ENNReal.toReal_nonneg])

/-- Directional Rayleigh-root `1`-Lipschitz bound: for any unit vector `x`,
`|W_2(μ, (π_{x^⊥})_# μ) - W_2(ν, (π_{x^⊥})_# ν)| ≤ W_2(μ, ν)`. -/
theorem abs_sub_wasserstein_orthoProjCompl_le
    {μ ν : Measure (EuclideanSpace ℝ (Fin n))} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hμ : TauCeti.HasFiniteMoment 2 μ) (hν : TauCeti.HasFiniteMoment 2 ν)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1) :
    |(TauCeti.wassersteinEDist 2 μ (μ.map (orthoProjCompl x))).toReal -
        (TauCeti.wassersteinEDist 2 ν (ν.map (orthoProjCompl x))).toReal| ≤
      (TauCeti.wassersteinEDist 2 μ ν).toReal := by
  have h1 : |(TauCeti.wassersteinEDist 2 μ (μ.map (orthoProjCompl x))).toReal -
      (TauCeti.wassersteinEDist 2 ν (ν.map (orthoProjCompl x))).toReal| ≤
      (TauCeti.wassersteinEDist 2 (μ.map (orthoProjSpan x)) (ν.map (orthoProjSpan x))).toReal := by
    have hsq := sq_sub_wasserstein_orthoProjCompl_le_orthoProjSpan hμ hν hx
    simpa only [abs_of_nonneg ENNReal.toReal_nonneg] using sq_le_sq.mp hsq
  have hnorm_le : ‖orthoProjSpan x‖ ≤ 1 := by
    rw [orthoProjSpan_def]; exact Submodule.starProjection_norm_le (K := ℝ ∙ x)
  have hlip : LipschitzWith 1 (orthoProjSpan x) :=
    LipschitzWith.of_dist_le_mul fun u v ↦ by
      rw [NNReal.coe_one, one_mul, dist_eq_norm, dist_eq_norm, ← map_sub]
      exact ((orthoProjSpan x).le_opNorm (u - v)).trans
        (mul_le_of_le_one_left (norm_nonneg _) hnorm_le)
  have hW_ne : TauCeti.wassersteinEDist 2 μ ν ≠ ∞ :=
    (TauCeti.hasFiniteMoment_iff_wassersteinEDist_ne_top_of_hasFiniteMoment measurable_edist hμ).mp
      hν
  have hmap_le := TauCeti.wassersteinEDist_map_le_mul (p := 2) measurable_edist
    (orthoProjSpan x).continuous.measurable hlip μ ν
  rw [ENNReal.coe_one, one_mul] at hmap_le
  exact h1.trans (ENNReal.toReal_mono hW_ne hmap_le)

private lemma norm_sq_eq_sum_inner_sq (e : OrthonormalBasis (Fin n) ℝ (EuclideanSpace ℝ (Fin n)))
    (w : EuclideanSpace ℝ (Fin n)) : ‖w‖ ^ 2 = ∑ i : Fin n, ⟪e i, w⟫_ℝ ^ 2 := by
  have h := e.sum_sq_norm_inner_right w
  simpa only [Real.norm_eq_abs, sq_abs] using h.symm

private lemma integral_coupling_norm_sub_sq_eq_sum
    {μ ν : Measure (EuclideanSpace ℝ (Fin n))} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hμ : TauCeti.HasFiniteMoment 2 μ) (hν : TauCeti.HasFiniteMoment 2 ν)
    {γ : Measure (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n))}
    (hγ : TauCeti.IsCoupling γ μ ν)
    (e : OrthonormalBasis (Fin n) ℝ (EuclideanSpace ℝ (Fin n))) :
    ∫ z, ‖z.1 - z.2‖ ^ 2 ∂γ = ∑ i : Fin n, ∫ z, (⟪e i, z.1⟫_ℝ - ⟪e i, z.2⟫_ℝ) ^ 2 ∂γ := by
  have _ : IsProbabilityMeasure γ := hγ.isProbabilityMeasure
  have hfst := hμ.memLp_id.comp_measurePreserving hγ.measurePreserving_fst
  have hsnd := hν.memLp_id.comp_measurePreserving hγ.measurePreserving_snd
  have hint (i : Fin n) : Integrable (fun z : EuclideanSpace ℝ (Fin n) × _ ↦
      (⟪e i, z.1⟫_ℝ - ⟪e i, z.2⟫_ℝ) ^ 2) γ :=
    (((innerSL ℝ (e i)).comp_memLp' hfst).sub ((innerSL ℝ (e i)).comp_memLp' hsnd)).integrable_sq
  calc ∫ z, ‖z.1 - z.2‖ ^ 2 ∂γ
      = ∫ z, (∑ i : Fin n, (⟪e i, z.1⟫_ℝ - ⟪e i, z.2⟫_ℝ) ^ 2) ∂γ :=
        integral_congr_ae (ae_of_all γ fun z ↦ by
          dsimp only
          rw [norm_sq_eq_sum_inner_sq e (z.1 - z.2)]
          exact Finset.sum_congr rfl fun i _ ↦ by rw [inner_sub_right])
    _ = ∑ i : Fin n, ∫ z, (⟪e i, z.1⟫_ℝ - ⟪e i, z.2⟫_ℝ) ^ 2 ∂γ :=
        integral_finsetSum _ fun i _ ↦ hint i

/-- Sum of one-dimensional line-projection squared `W_2` distances along an orthonormal basis is at
most `W_2(μ, ν)^2`. -/
theorem sum_wasserstein_orthoProjSpan_sq_le
    {μ ν : Measure (EuclideanSpace ℝ (Fin n))} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hμ : TauCeti.HasFiniteMoment 2 μ) (hν : TauCeti.HasFiniteMoment 2 ν)
    (e : OrthonormalBasis (Fin n) ℝ (EuclideanSpace ℝ (Fin n))) :
    (∑ i : Fin n, (TauCeti.wassersteinEDist 2 (μ.map (orthoProjSpan (e i)))
        (ν.map (orthoProjSpan (e i)))).toReal ^ 2) ≤
      (TauCeti.wassersteinEDist 2 μ ν).toReal ^ 2 := by
  obtain ⟨γ, hγ⟩ := TauCeti.exists_isOptimalCoupling_edist_rpow μ ν (2 : ℝ≥0∞).toReal
  rw [wassersteinEDist_two_toReal_sq_eq_integral_of_optimal hμ hν hγ,
    integral_coupling_norm_sub_sq_eq_sum hμ hν hγ.toIsCoupling e]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  let L := orthoProjSpan (e i)
  have hprob1 : IsProbabilityMeasure (μ.map L) :=
    (Measure.isProbabilityMeasure_map_iff L.continuous.aemeasurable).2 inferInstance
  have hprob2 : IsProbabilityMeasure (ν.map L) :=
    (Measure.isProbabilityMeasure_map_iff L.continuous.aemeasurable).2 inferInstance
  have hcoup : TauCeti.IsCoupling (γ.map (Prod.map L L)) (μ.map L) (ν.map L) :=
    hγ.toIsCoupling.map L.continuous.measurable L.continuous.measurable
  have hle := wassersteinEDist_two_toReal_sq_le_integral_of_isCoupling
    (hasFiniteMoment_map_clm hμ L) (hasFiniteMoment_map_clm hν L) hcoup
  have hmeas : AEStronglyMeasurable
      (fun w : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦ ‖w.1 - w.2‖ ^ 2)
      (γ.map (Prod.map L L)) := (by fun_prop : Continuous _).aestronglyMeasurable
  rw [integral_map (L.continuous.measurable.prodMap L.continuous.measurable).aemeasurable hmeas]
    at hle
  refine hle.trans_eq (integral_congr_ae (ae_of_all γ fun z ↦ ?_))
  dsimp only [Prod.map_fst, Prod.map_snd, L]
  rw [← map_sub, norm_orthoProjSpan_of_norm_eq_one (e.orthonormal.norm_eq_one i), sq_abs,
    inner_sub_right]

/-- Orthonormal-basis hyperplane projection lower bound for `W_2(μ, ν)^2`. -/
theorem sum_sq_sub_wasserstein_orthoProjCompl_le
    {μ ν : Measure (EuclideanSpace ℝ (Fin n))} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hμ : TauCeti.HasFiniteMoment 2 μ) (hν : TauCeti.HasFiniteMoment 2 ν)
    (e : OrthonormalBasis (Fin n) ℝ (EuclideanSpace ℝ (Fin n))) :
    (∑ i : Fin n, ((TauCeti.wassersteinEDist 2 μ (μ.map (orthoProjCompl (e i)))).toReal -
        (TauCeti.wassersteinEDist 2 ν (ν.map (orthoProjCompl (e i)))).toReal) ^ 2) ≤
      (TauCeti.wassersteinEDist 2 μ ν).toReal ^ 2 :=
  (Finset.sum_le_sum fun i _ ↦ sq_sub_wasserstein_orthoProjCompl_le_orthoProjSpan hμ hν
    (mem_sphere_zero_iff_norm.mpr (e.orthonormal.norm_eq_one i))).trans
    (sum_wasserstein_orthoProjSpan_sq_le hμ hν e)

/-- Sufficient equality condition on `P_2(ℝ^n)`: if `ν = T_# μ` for a positive-semidefinite matrix
`T` diagonalized by the orthonormal basis `e`, then equality holds in
`sum_sq_sub_wasserstein_orthoProjCompl_le`. -/
theorem sum_sq_sub_wasserstein_orthoProjCompl_eq_of_posSemidef_diag
    {μ ν : Measure (EuclideanSpace ℝ (Fin n))} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hμ : TauCeti.HasFiniteMoment 2 μ) (hν : TauCeti.HasFiniteMoment 2 ν)
    (e : OrthonormalBasis (Fin n) ℝ (EuclideanSpace ℝ (Fin n)))
    {T : Matrix (Fin n) (Fin n) ℝ} (hT : T.PosSemidef)
    (heig : ∀ i : Fin n, ∃ c : ℝ, 0 ≤ c ∧ T.toEuclideanLin (e i) = c • e i)
    (hν_eq : ν = μ.map T.toEuclideanLin) :
    (∑ i : Fin n, ((TauCeti.wassersteinEDist 2 μ (μ.map (orthoProjCompl (e i)))).toReal -
        (TauCeti.wassersteinEDist 2 ν (ν.map (orthoProjCompl (e i)))).toReal) ^ 2) =
      (TauCeti.wassersteinEDist 2 μ ν).toReal ^ 2 := by
  refine le_antisymm (sum_sq_sub_wasserstein_orthoProjCompl_le hμ hν e) ?_
  choose c hc_nonneg hc_eig using heig
  have hsym := Matrix.isSymmetric_toEuclideanLin_iff.mpr hT.isHermitian
  have hinner_T (i : Fin n) (v : EuclideanSpace ℝ (Fin n)) :
      ⟪e i, T.toEuclideanLin v⟫_ℝ = c i * ⟪e i, v⟫_ℝ := by
    rw [← hsym (e i) v, hc_eig i, inner_smul_left, RCLike.conj_to_real]
  have hmeasT : Measurable (T.toEuclideanLin : EuclideanSpace ℝ (Fin n) → _) :=
    T.toEuclideanLin.toContinuousLinearMap.continuous.measurable
  have hcoup : TauCeti.IsCoupling (TauCeti.graphPlan T.toEuclideanLin μ) μ ν :=
    hν_eq ▸ TauCeti.isCoupling_graphPlan_map hmeasT.aemeasurable
  have hW_le : (TauCeti.wassersteinEDist 2 μ ν).toReal ^ 2 ≤
      ∫ v, ‖v - T.toEuclideanLin v‖ ^ 2 ∂μ := by
    have hle := wassersteinEDist_two_toReal_sq_le_integral_of_isCoupling hμ hν hcoup
    rw [TauCeti.graphPlan_def] at hle
    have hmeas_sq : AEStronglyMeasurable
        (fun z : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦ ‖z.1 - z.2‖ ^ 2)
        (μ.map fun x ↦ (x, T.toEuclideanLin x)) := (by fun_prop : Continuous _).aestronglyMeasurable
    rwa [integral_map (measurable_id'.prodMk hmeasT).aemeasurable hmeas_sq] at hle
  have hof2 : ENNReal.ofReal 2 = (2 : ℝ≥0∞) := by norm_num
  have hμ' : TauCeti.HasFiniteMoment (ENNReal.ofReal 2) μ := by rwa [hof2]
  have hν' : TauCeti.HasFiniteMoment (ENNReal.ofReal 2) ν := by rwa [hof2]
  have ha_sq (i : Fin n) :
      (TauCeti.wassersteinEDist 2 μ (μ.map (orthoProjCompl (e i)))).toReal ^ 2 =
        ∫ v, ⟪e i, v⟫_ℝ ^ 2 ∂μ := by
    have h := wassersteinEDist_orthoProjCompl_toReal_rpow (by norm_num : (1 : ℝ) ≤ 2) hμ'
      (mem_sphere_zero_iff_norm.mpr (e.orthonormal.norm_eq_one i))
    simpa only [hof2, Real.rpow_two, sq_abs] using h
  have hb_eq (i : Fin n) :
      (TauCeti.wassersteinEDist 2 ν (ν.map (orthoProjCompl (e i)))).toReal =
        c i * (TauCeti.wassersteinEDist 2 μ (μ.map (orthoProjCompl (e i)))).toReal := by
    have hb_sq : (TauCeti.wassersteinEDist 2 ν (ν.map (orthoProjCompl (e i)))).toReal ^ 2 =
        (c i * (TauCeti.wassersteinEDist 2 μ (μ.map (orthoProjCompl (e i)))).toReal) ^ 2 := by
      have h := wassersteinEDist_orthoProjCompl_toReal_rpow (by norm_num : (1 : ℝ) ≤ 2) hν'
        (mem_sphere_zero_iff_norm.mpr (e.orthonormal.norm_eq_one i))
      simp only [hof2, Real.rpow_two, sq_abs] at h
      rw [h, hν_eq, integral_map hmeasT.aemeasurable
        ((continuous_const.inner continuous_id).pow 2).aestronglyMeasurable]
      simp_rw [hinner_T i, mul_pow]
      rw [integral_const_mul, ← ha_sq i]
    exact (sq_eq_sq₀ ENNReal.toReal_nonneg
      (mul_nonneg (hc_nonneg i) ENNReal.toReal_nonneg)).mp hb_sq
  have hint_i (i : Fin n) : Integrable (fun v ↦ (1 - c i) ^ 2 * ⟪e i, v⟫_ℝ ^ 2) μ :=
    (integrable_inner_sq hμ (e i)).const_mul _
  have hint_disp : ∫ v, ‖v - T.toEuclideanLin v‖ ^ 2 ∂μ =
      ∑ i : Fin n, ((TauCeti.wassersteinEDist 2 μ (μ.map (orthoProjCompl (e i)))).toReal -
        (TauCeti.wassersteinEDist 2 ν (ν.map (orthoProjCompl (e i)))).toReal) ^ 2 := by
    calc ∫ v, ‖v - T.toEuclideanLin v‖ ^ 2 ∂μ
        = ∫ v, (∑ i : Fin n, (1 - c i) ^ 2 * ⟪e i, v⟫_ℝ ^ 2) ∂μ :=
          integral_congr_ae (ae_of_all μ fun v ↦ by
            dsimp only
            rw [norm_sq_eq_sum_inner_sq e (v - T.toEuclideanLin v)]
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            rw [inner_sub_right, hinner_T i]; ring)
      _ = ∑ i : Fin n, (1 - c i) ^ 2 * ∫ v, ⟪e i, v⟫_ℝ ^ 2 ∂μ := by
          rw [integral_finsetSum _ fun i _ ↦ hint_i i]
          exact Finset.sum_congr rfl fun i _ ↦ integral_const_mul _ _
      _ = ∑ i : Fin n, ((TauCeti.wassersteinEDist 2 μ (μ.map (orthoProjCompl (e i)))).toReal -
            (TauCeti.wassersteinEDist 2 ν (ν.map (orthoProjCompl (e i)))).toReal) ^ 2 := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [← ha_sq i, hb_eq i]; ring
  exact hint_disp ▸ hW_le

/-- Necessary and sufficient equality condition on `P_{++}(ℝ^n)`: when `IsProbFrame μ`, equality
holds in `sum_sq_sub_wasserstein_orthoProjCompl_le` for an orthonormal basis `e` if and only if
`ν = T_# μ` for a positive-semidefinite matrix `T` diagonalized by `e`. -/
theorem sum_sq_sub_wasserstein_orthoProjCompl_eq_iff_of_isProbFrame
    {μ ν : Measure (EuclideanSpace ℝ (Fin n))} [IsProbabilityMeasure ν]
    (hμ_frame : IsProbFrame μ) (hν : TauCeti.HasFiniteMoment 2 ν)
    (e : OrthonormalBasis (Fin n) ℝ (EuclideanSpace ℝ (Fin n))) :
    (∑ i : Fin n, ((TauCeti.wassersteinEDist 2 μ (μ.map (orthoProjCompl (e i)))).toReal -
        (TauCeti.wassersteinEDist 2 ν (ν.map (orthoProjCompl (e i)))).toReal) ^ 2) =
      (TauCeti.wassersteinEDist 2 μ ν).toReal ^ 2 ↔
      ∃ T : Matrix (Fin n) (Fin n) ℝ, T.PosSemidef ∧
        (∀ i : Fin n, ∃ c : ℝ, 0 ≤ c ∧ T.toEuclideanLin (e i) = c • e i) ∧
        ν = μ.map T.toEuclideanLin := by
  have hprobμ : IsProbabilityMeasure μ := hμ_frame.isProbabilityMeasure
  have hμ : TauCeti.HasFiniteMoment 2 μ := hμ_frame.hasFiniteMoment
  refine ⟨fun heq ↦ ?_, fun ⟨T, hT, heig, hν_eq⟩ ↦
    sum_sq_sub_wasserstein_orthoProjCompl_eq_of_posSemidef_diag hμ hν e hT heig hν_eq⟩
  have hof2 : ENNReal.ofReal 2 = (2 : ℝ≥0∞) := by norm_num
  have hμ' : TauCeti.HasFiniteMoment (ENNReal.ofReal 2) μ := by rwa [hof2]
  have hν' : TauCeti.HasFiniteMoment (ENNReal.ofReal 2) ν := by rwa [hof2]
  set a : Fin n → ℝ := fun i ↦
    (TauCeti.wassersteinEDist 2 μ (μ.map (orthoProjCompl (e i)))).toReal
  set b : Fin n → ℝ := fun i ↦
    (TauCeti.wassersteinEDist 2 ν (ν.map (orthoProjCompl (e i)))).toReal
  have ha_pos (i : Fin n) : 0 < a i := by
    have h := (isProbPFrame_iff_forall_sphere_wasserstein_pos (by norm_num : (1 : ℝ) ≤ 2) hμ').mp
      ((isProbPFrame_two_iff μ).mpr hμ_frame) (e i)
      (mem_sphere_zero_iff_norm.mpr (e.orthonormal.norm_eq_one i))
    rwa [hof2] at h
  have hb_nonneg (i : Fin n) : 0 ≤ b i := ENNReal.toReal_nonneg
  let c : Fin n → ℝ := fun i ↦ b i / a i
  have hc_nonneg (i : Fin n) : 0 ≤ c i := div_nonneg (hb_nonneg i) (ha_pos i).le
  obtain ⟨γ, hγ⟩ := TauCeti.exists_isOptimalCoupling_edist_rpow μ ν (2 : ℝ≥0∞).toReal
  have hγ_coup := hγ.toIsCoupling
  have _ : IsProbabilityMeasure γ := hγ_coup.isProbabilityMeasure
  have hW_eq := wassersteinEDist_two_toReal_sq_eq_integral_of_optimal hμ hν hγ
  have hu_m (i : Fin n) : MemLp (fun z : EuclideanSpace ℝ (Fin n) × _ ↦ ⟪e i, z.1⟫_ℝ) 2 γ :=
    (innerSL ℝ (e i)).comp_memLp' (hμ.memLp_id.comp_measurePreserving hγ_coup.measurePreserving_fst)
  have hv_m (i : Fin n) : MemLp (fun z : EuclideanSpace ℝ (Fin n) × _ ↦ ⟪e i, z.2⟫_ℝ) 2 γ :=
    (innerSL ℝ (e i)).comp_memLp' (hν.memLp_id.comp_measurePreserving hγ_coup.measurePreserving_snd)
  have ha_int (i : Fin n) : ∫ z, ⟪e i, z.1⟫_ℝ ^ 2 ∂γ = a i ^ 2 := by
    rw [hγ_coup.integral_comp_fst (f := fun x ↦ ⟪e i, x⟫_ℝ ^ 2)
      ((continuous_const.inner continuous_id).pow 2).aestronglyMeasurable]
    have h := wassersteinEDist_orthoProjCompl_toReal_rpow (by norm_num : (1 : ℝ) ≤ 2) hμ'
      (mem_sphere_zero_iff_norm.mpr (e.orthonormal.norm_eq_one i))
    simpa only [a, hof2, Real.rpow_two, sq_abs] using h.symm
  have hb_int (i : Fin n) : ∫ z, ⟪e i, z.2⟫_ℝ ^ 2 ∂γ = b i ^ 2 := by
    rw [hγ_coup.integral_comp_snd (f := fun y ↦ ⟪e i, y⟫_ℝ ^ 2)
      ((continuous_const.inner continuous_id).pow 2).aestronglyMeasurable]
    have h := wassersteinEDist_orthoProjCompl_toReal_rpow (by norm_num : (1 : ℝ) ≤ 2) hν'
      (mem_sphere_zero_iff_norm.mpr (e.orthonormal.norm_eq_one i))
    simpa only [b, hof2, Real.rpow_two, sq_abs] using h.symm
  have hlin_sq_exp (i : Fin n) (s : ℝ) :
      ∫ z, (s * ⟪e i, z.1⟫_ℝ - ⟪e i, z.2⟫_ℝ) ^ 2 ∂γ =
        s ^ 2 * a i ^ 2 - 2 * s * (∫ z, ⟪e i, z.1⟫_ℝ * ⟪e i, z.2⟫_ℝ ∂γ) + b i ^ 2 := by
    have h1 : Integrable (fun z : EuclideanSpace ℝ (Fin n) × _ ↦ s ^ 2 * ⟪e i, z.1⟫_ℝ ^ 2) γ :=
      ((hu_m i).integrable_sq).const_mul (s ^ 2)
    have h12 : Integrable (fun z : EuclideanSpace ℝ (Fin n) × _ ↦
        ⟪e i, z.1⟫_ℝ * ⟪e i, z.2⟫_ℝ) γ := (hu_m i).integrable_mul (hv_m i)
    have h2 : Integrable (fun z : EuclideanSpace ℝ (Fin n) × _ ↦
        2 * s * (⟪e i, z.1⟫_ℝ * ⟪e i, z.2⟫_ℝ)) γ := h12.const_mul (2 * s)
    have h3 : Integrable (fun z : EuclideanSpace ℝ (Fin n) × _ ↦ ⟪e i, z.2⟫_ℝ ^ 2) γ :=
      (hv_m i).integrable_sq
    calc ∫ z, (s * ⟪e i, z.1⟫_ℝ - ⟪e i, z.2⟫_ℝ) ^ 2 ∂γ
        = ∫ z, ((s ^ 2 * ⟪e i, z.1⟫_ℝ ^ 2 - 2 * s * (⟪e i, z.1⟫_ℝ * ⟪e i, z.2⟫_ℝ)) +
            ⟪e i, z.2⟫_ℝ ^ 2) ∂γ :=
          integral_congr_ae (ae_of_all γ fun _ ↦ by ring)
      _ = s ^ 2 * a i ^ 2 - 2 * s * (∫ z, ⟪e i, z.1⟫_ℝ * ⟪e i, z.2⟫_ℝ ∂γ) + b i ^ 2 := by
          rw [integral_add (f := fun z ↦ s ^ 2 * ⟪e i, z.1⟫_ℝ ^ 2 -
            2 * s * (⟪e i, z.1⟫_ℝ * ⟪e i, z.2⟫_ℝ)) (h1.sub h2) h3,
            integral_sub h1 h2, integral_const_mul, integral_const_mul, ha_int i, hb_int i]
  have hident_pos (i : Fin n) (hbi : b i ≠ 0) :
      ∫ z, (⟪e i, z.1⟫_ℝ - ⟪e i, z.2⟫_ℝ) ^ 2 ∂γ - (a i - b i) ^ 2 =
        (a i / b i) * ∫ z, (c i * ⟪e i, z.1⟫_ℝ - ⟪e i, z.2⟫_ℝ) ^ 2 ∂γ := by
    have h1 := hlin_sq_exp i 1
    simp only [one_mul, one_pow] at h1
    rw [h1, hlin_sq_exp i (c i)]; dsimp only [c]
    field_simp [(ha_pos i).ne', hbi]; ring
  have hv0_of_zero (i : Fin n) (hbi : b i = 0) :
      ∀ᵐ z ∂γ, ⟪e i, z.2⟫_ℝ = 0 := by
    have hv0 := (integral_eq_zero_iff_of_nonneg (fun _ ↦ sq_nonneg _) (hv_m i).integrable_sq).mp
      (by rw [hb_int i, hbi, zero_pow two_ne_zero])
    filter_upwards [hv0] with z hz using sq_eq_zero_iff.mp hz
  have hterm_le (i : Fin n) :
      (a i - b i) ^ 2 ≤ ∫ z, (⟪e i, z.1⟫_ℝ - ⟪e i, z.2⟫_ℝ) ^ 2 ∂γ := by
    by_cases hbi : b i = 0
    · have hcongr : ∫ z, (⟪e i, z.1⟫_ℝ - ⟪e i, z.2⟫_ℝ) ^ 2 ∂γ = ∫ z, ⟪e i, z.1⟫_ℝ ^ 2 ∂γ :=
        integral_congr_ae ((hv0_of_zero i hbi).mono fun _ hz ↦ by dsimp only; rw [hz, sub_zero])
      rw [hbi, sub_zero, hcongr, ha_int i]
    · linarith [hident_pos i hbi, mul_nonneg (div_nonneg (ha_pos i).le
        (lt_of_le_of_ne (hb_nonneg i) (Ne.symm hbi)).le) (integral_nonneg (μ := γ) fun z ↦
          sq_nonneg (c i * ⟪e i, z.1⟫_ℝ - ⟪e i, z.2⟫_ℝ))]
  have hsum_eq : ∑ i : Fin n, (a i - b i) ^ 2 =
      ∑ i : Fin n, ∫ z, (⟪e i, z.1⟫_ℝ - ⟪e i, z.2⟫_ℝ) ^ 2 ∂γ := by
    rw [← integral_coupling_norm_sub_sq_eq_sum hμ hν hγ_coup e, ← hW_eq]; exact heq
  have hterm_eq (i : Fin n) :
      ∫ z, (⟪e i, z.1⟫_ℝ - ⟪e i, z.2⟫_ℝ) ^ 2 ∂γ = (a i - b i) ^ 2 :=
    ((Finset.sum_eq_sum_iff_of_le fun j _ ↦ hterm_le j).mp hsum_eq i (Finset.mem_univ i)).symm
  have hae_coord (i : Fin n) : ∀ᵐ z ∂γ, ⟪e i, z.2⟫_ℝ = c i * ⟪e i, z.1⟫_ℝ := by
    by_cases hbi : b i = 0
    · filter_upwards [hv0_of_zero i hbi] with _ hz; simp [c, hbi, hz]
    · have hb_pos : 0 < b i := lt_of_le_of_ne (hb_nonneg i) (Ne.symm hbi)
      have hint_lin := (((hu_m i).const_mul (c i)).sub (hv_m i)).integrable_sq
      have hmul0 : (a i / b i) * ∫ z, (c i * ⟪e i, z.1⟫_ℝ - ⟪e i, z.2⟫_ℝ) ^ 2 ∂γ = 0 := by
        linarith [hident_pos i hbi, hterm_eq i]
      have h0_int := (mul_eq_zero.mp hmul0).resolve_left (div_pos (ha_pos i) hb_pos).ne'
      filter_upwards [(integral_eq_zero_iff_of_nonneg (fun _ ↦ sq_nonneg _) hint_lin).mp h0_int]
        with z hz
      dsimp only [Pi.sub_apply] at hz; linarith [sq_eq_zero_iff.mp hz]
  let L : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n) :=
    ∑ i : Fin n, LinearMap.smulRight (innerSL ℝ (e i)).toLinearMap (c i • e i)
  let T : Matrix (Fin n) (Fin n) ℝ :=
    LinearMap.toMatrix (PiLp.basisFun 2 ℝ (Fin n)) (PiLp.basisFun 2 ℝ (Fin n)) L
  have hTL : T.toEuclideanLin = L :=
    Matrix.toLin_toMatrix (PiLp.basisFun 2 ℝ (Fin n)) (PiLp.basisFun 2 ℝ (Fin n)) L
  have hL_apply (v : EuclideanSpace ℝ (Fin n)) :
      T.toEuclideanLin v = ∑ i : Fin n, (c i * ⟪e i, v⟫_ℝ) • e i := by
    rw [hTL]; simp [L, LinearMap.sum_apply, smul_smul, mul_comm]
  have hTe (i : Fin n) : T.toEuclideanLin (e i) = c i • e i := by
    rw [hL_apply, Finset.sum_eq_single i]
    · rw [real_inner_self_eq_norm_sq, e.orthonormal.norm_eq_one i, one_pow, mul_one]
    · intro j _ hji; rw [e.orthonormal.2 hji, mul_zero, zero_smul]
    · intro hi; exact absurd (Finset.mem_univ i) hi
  have hT_psd : T.PosSemidef := by
    rw [← Matrix.isPositive_toEuclideanLin_iff]
    refine ⟨fun x y ↦ ?_, fun x ↦ ?_⟩
    · simp only [hL_apply, inner_sum, sum_inner, inner_smul_left, inner_smul_right,
        RCLike.conj_to_real]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [real_inner_comm y (e i), real_inner_comm x (e i)]; ring
    · simp only [RCLike.re_to_real, hL_apply, sum_inner, inner_smul_left, RCLike.conj_to_real]
      refine Finset.sum_nonneg fun i _ ↦ ?_
      rw [real_inner_comm x (e i), mul_assoc]
      exact mul_nonneg (hc_nonneg i) (mul_self_nonneg _)
  have hae_eq : (Prod.snd : EuclideanSpace ℝ (Fin n) × _ → _) =ᵐ[γ]
      fun z ↦ T.toEuclideanLin z.1 := by
    filter_upwards [ae_all_iff.mpr hae_coord] with z hz
    rw [← e.sum_repr' z.2, hL_apply]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [hz i]
  have hmeasT : Measurable (T.toEuclideanLin : EuclideanSpace ℝ (Fin n) → _) :=
    T.toEuclideanLin.toContinuousLinearMap.continuous.measurable
  refine ⟨T, hT_psd, fun i ↦ ⟨c i, hc_nonneg i, hTe i⟩, ?_⟩
  calc ν = γ.map Prod.snd := hγ_coup.measurePreserving_snd.map_eq.symm
    _ = γ.map (T.toEuclideanLin ∘ Prod.fst) := Measure.map_congr hae_eq
    _ = (γ.map Prod.fst).map T.toEuclideanLin := (Measure.map_map hmeasT measurable_fst).symm
    _ = μ.map T.toEuclideanLin := by rw [hγ_coup.measurePreserving_fst.map_eq]

/-- Explicit counterexample on `P_2(ℝ^2) \ P_{++}(ℝ^2)` (`μ = δ_0` and
`ν = (1/2) δ_{e_0} + (1/2) δ_{-e_0}`) satisfying equality in
`sum_sq_sub_wasserstein_orthoProjCompl_le` for the standard orthonormal basis while admitting no
linear pushforward `ν = T_# μ`. -/
theorem exists_not_isProbFrame_wasserstein_proj_eq_not_exists_linear_map_finTwo :
    ∃ μ ν : Measure (EuclideanSpace ℝ (Fin 2)),
      IsProbabilityMeasure μ ∧ IsProbabilityMeasure ν ∧
      TauCeti.HasFiniteMoment 2 μ ∧ TauCeti.HasFiniteMoment 2 ν ∧
      ¬ IsProbFrame μ ∧
      (∑ i : Fin 2, ((TauCeti.wassersteinEDist 2 μ
          (μ.map (orthoProjCompl (EuclideanSpace.basisFun (Fin 2) ℝ i)))).toReal -
        (TauCeti.wassersteinEDist 2 ν
          (ν.map (orthoProjCompl (EuclideanSpace.basisFun (Fin 2) ℝ i)))).toReal) ^ 2) =
        (TauCeti.wassersteinEDist 2 μ ν).toReal ^ 2 ∧
      ¬ ∃ T : Matrix (Fin 2) (Fin 2) ℝ, ν = μ.map T.toEuclideanLin := by
  let e := EuclideanSpace.basisFun (Fin 2) ℝ
  let v₀ : EuclideanSpace ℝ (Fin 2) := e 0
  let μ : Measure (EuclideanSpace ℝ (Fin 2)) := Measure.dirac 0
  let νp : ProbabilityMeasure (EuclideanSpace ℝ (Fin 2)) :=
    (diracProba v₀).convexComb ENNReal.inv_two_add_inv_two (diracProba (-v₀))
  let ν : Measure (EuclideanSpace ℝ (Fin 2)) := (νp : Measure (EuclideanSpace ℝ (Fin 2)))
  have hν_def : ν = (2 : ℝ≥0∞)⁻¹ • Measure.dirac v₀ + (2 : ℝ≥0∞)⁻¹ • Measure.dirac (-v₀) := by
    dsimp only [ν, νp]
    rw [ProbabilityMeasure.toMeasure_convexComb, diracProba_toMeasure_eq, diracProba_toMeasure_eq]
  have hprobμ : IsProbabilityMeasure μ := inferInstance
  have hprobν : IsProbabilityMeasure ν := νp.prop
  have hmomμ : TauCeti.HasFiniteMoment 2 μ := TauCeti.hasFiniteMoment_dirac 2 0
  have hmomν : TauCeti.HasFiniteMoment 2 ν := by
    rw [hν_def]
    have hfin : (2 : ℝ≥0∞)⁻¹ ≠ ∞ := by norm_num
    let _ : IsFiniteMeasure ((2 : ℝ≥0∞)⁻¹ • Measure.dirac (-v₀)) := Measure.smul_finite _ hfin
    exact ((TauCeti.hasFiniteMoment_dirac 2 v₀).smul_measure hfin).add_measure
      ((TauCeti.hasFiniteMoment_dirac 2 (-v₀)).smul_measure hfin)
  have hnot_frame : ¬ IsProbFrame μ := by
    rintro ⟨A, B, hAB⟩
    have hlo := (hAB.2.2.2.2 v₀).1
    have hv₀_norm : ‖v₀‖ = 1 := e.orthonormal.norm_eq_one 0
    dsimp only [μ] at hlo
    rw [hv₀_norm, one_pow, mul_one, integral_dirac, inner_zero_right,
      zero_pow two_ne_zero] at hlo
    linarith [hAB.2.2.1]
  refine ⟨μ, ν, hprobμ, hprobν, hmomμ, hmomν, hnot_frame, ?_, ?_⟩
  · have hμ0 (i : Fin 2) :
        (TauCeti.wassersteinEDist 2 μ
          (μ.map (orthoProjCompl (EuclideanSpace.basisFun (Fin 2) ℝ i)))).toReal = 0 := by
      have hmap0 : μ.map (orthoProjCompl (EuclideanSpace.basisFun (Fin 2) ℝ i)) = μ :=
        map_dirac_zero (orthoProjCompl _).continuous.measurable (map_zero _)
      rw [hmap0, TauCeti.wassersteinEDist_self, ENNReal.toReal_zero]
    simp_rw [hμ0, zero_sub, neg_sq]
    rw [sum_orthonormalBasis_wasserstein_two_orthoProjCompl_sq_eq_trace hmomν e,
      trace_probFrameMatrix_eq_integral_norm_sq hmomν]
    have hW : TauCeti.wassersteinEDist 2 ν μ ^ (2 : ℝ) = ENNReal.ofReal (∫ y, ‖y‖ ^ 2 ∂ν) := by
      have hr := TauCeti.eLpNorm_rpow_eq_lintegral (p := 2) (μ := ν)
        (f := fun y : EuclideanSpace ℝ (Fin 2) ↦ edist y 0)
        two_ne_zero ENNReal.ofNat_ne_top measurable_edist_left.aemeasurable
      simp only [ENNReal.toReal_ofNat] at hr
      have hint : Integrable (fun y : EuclideanSpace ℝ (Fin 2) ↦ ‖y‖ ^ 2) ν :=
        hmomν.memLp_id.norm.integrable_sq
      rw [TauCeti.wassersteinEDist_dirac_right measurable_edist, hr,
        ofReal_integral_eq_lintegral_ofReal hint (ae_of_all ν fun _ ↦ sq_nonneg _)]
      exact lintegral_congr fun y ↦ by
        rw [edist_dist, dist_zero_right, ENNReal.rpow_two, ← ENNReal.ofReal_pow (norm_nonneg y)]
    rw [TauCeti.wassersteinEDist_comm measurable_edist 2 μ ν]
    have hto := congrArg ENNReal.toReal hW
    rw [ENNReal.rpow_two, ENNReal.toReal_pow,
      ENNReal.toReal_ofReal (integral_nonneg fun _ ↦ sq_nonneg _)] at hto
    exact hto.symm
  · rintro ⟨T, hT⟩
    have hmeas_T : Measurable (T.toEuclideanLin : EuclideanSpace ℝ (Fin 2) → _) :=
      T.toEuclideanLin.toContinuousLinearMap.continuous.measurable
    have hdir : μ.map T.toEuclideanLin = Measure.dirac 0 := map_dirac_zero hmeas_T (map_zero _)
    rw [hdir] at hT
    have heval := congrArg (fun m : Measure (EuclideanSpace ℝ (Fin 2)) ↦ m {v₀}) hT
    have hv₀_ne0 : (0 : EuclideanSpace ℝ (Fin 2)) ≠ v₀ := (e.orthonormal.ne_zero 0).symm
    have hv₀_neneg : -v₀ ≠ v₀ := fun h ↦ hv₀_ne0.symm (by
      have h2 : (2 : ℝ) • v₀ = 0 := by rw [two_smul, ← add_eq_zero_iff_eq_neg.mpr h.symm]
      exact (smul_eq_zero.mp h2).resolve_left two_ne_zero)
    rw [hν_def, add_apply, smul_apply, smul_eq_mul, smul_apply, smul_eq_mul,
      Measure.dirac_apply' v₀ (measurableSet_singleton v₀),
      Measure.dirac_apply' (-v₀) (measurableSet_singleton v₀),
      Measure.dirac_apply' 0 (measurableSet_singleton v₀),
      indicator_of_mem (mem_singleton v₀),
      indicator_of_notMem (mem_singleton_iff.not.mpr hv₀_neneg),
      indicator_of_notMem (mem_singleton_iff.not.mpr hv₀_ne0)] at heval
    change (2 : ℝ≥0∞)⁻¹ * 1 + (2 : ℝ≥0∞)⁻¹ * 0 = 0 at heval
    norm_num at heval

end ProjectionBounds

/-! ### 3. Coupling second-moment expansions and Gelbrich lower bounds -/

section GelbrichBounds
variable {n : ℕ}

/-- Marginal second-moment matrices of any coupling `γ` of `μ` and `ν` agree with
`probFrameMatrix μ` and `probFrameMatrix ν`. -/
theorem secondMomentMatrix_marginals_of_isCoupling
    {μ ν : Measure (EuclideanSpace ℝ (Fin n))} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hμ : TauCeti.HasFiniteMoment 2 μ) (hν : TauCeti.HasFiniteMoment 2 ν)
    {γ : Measure (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n))}
    (hγ : TauCeti.IsCoupling γ μ ν) :
    ProbabilityTheory.secondMomentMatrix γ Prod.fst = probFrameMatrix μ ∧
      ProbabilityTheory.secondMomentMatrix γ Prod.snd = probFrameMatrix ν := by
  refine ⟨?_, ?_⟩
  · rw [probFrameMatrix_eq_secondMomentMatrix hμ]; ext i j
    rw [ProbabilityTheory.secondMomentMatrix_apply, ProbabilityTheory.secondMomentMatrix_apply]
    exact hγ.integral_comp_fst (f := fun x : EuclideanSpace ℝ (Fin n) ↦ x i * x j)
      (((EuclideanSpace.proj (𝕜 := ℝ) i).continuous).mul
        (EuclideanSpace.proj (𝕜 := ℝ) j).continuous).aestronglyMeasurable
  · rw [probFrameMatrix_eq_secondMomentMatrix hν]; ext i j
    rw [ProbabilityTheory.secondMomentMatrix_apply, ProbabilityTheory.secondMomentMatrix_apply]
    exact hγ.integral_comp_snd (f := fun y : EuclideanSpace ℝ (Fin n) ↦ y i * y j)
      (((EuclideanSpace.proj (𝕜 := ℝ) i).continuous).mul
        (EuclideanSpace.proj (𝕜 := ℝ) j).continuous).aestronglyMeasurable

/-- Quadratic transport cost expansion in terms of frame matrices and cross-second-moment trace for
any coupling `γ` of `μ` and `ν`. -/
theorem integral_norm_sub_sq_eq_trace_of_isCoupling
    {μ ν : Measure (EuclideanSpace ℝ (Fin n))} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hμ : TauCeti.HasFiniteMoment 2 μ) (hν : TauCeti.HasFiniteMoment 2 ν)
    {γ : Measure (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n))}
    (hγ : TauCeti.IsCoupling γ μ ν) :
    ∫ z, ‖z.1 - z.2‖ ^ 2 ∂γ =
      (probFrameMatrix μ).trace + (probFrameMatrix ν).trace -
        2 * (ProbabilityTheory.crossSecondMomentMatrix γ Prod.fst Prod.snd).trace := by
  have _ : IsProbabilityMeasure γ := hγ.isProbabilityMeasure
  have hfst : MemLp (Prod.fst : EuclideanSpace ℝ (Fin n) × _ → _) 2 γ :=
    hμ.memLp_id.comp_measurePreserving hγ.measurePreserving_fst
  have hsnd : MemLp (Prod.snd : EuclideanSpace ℝ (Fin n) × _ → _) 2 γ :=
    hν.memLp_id.comp_measurePreserving hγ.measurePreserving_snd
  obtain ⟨hs1, hs2⟩ := secondMomentMatrix_marginals_of_isCoupling hμ hν hγ
  have hquad := ProbabilityTheory.integral_norm_mulVec_sub_sq hfst hsnd
    (1 : Matrix (Fin n) (Fin n) ℝ) (1 : Matrix (Fin n) (Fin n) ℝ)
  simp only [Matrix.toLpLin_one, LinearMap.id_apply, Matrix.transpose_one, Matrix.one_mul] at hquad
  have htr_sym : (ProbabilityTheory.crossSecondMomentMatrix γ Prod.snd Prod.fst).trace =
      (ProbabilityTheory.crossSecondMomentMatrix γ Prod.fst Prod.snd).trace := by
    rw [← ProbabilityTheory.crossSecondMomentMatrix_transpose, Matrix.trace_transpose]
  rwa [hs1, hs2, htr_sym] at hquad

/-- For any coupling `γ` of `μ` and `ν`, the `2n × 2n` block frame matrix
`fromBlocks S_μ Ψ Ψᵀ S_ν` (`Ψ = crossSecondMomentMatrix γ Prod.fst Prod.snd`) is positive
semidefinite. -/
theorem posSemidef_fromBlocks_probFrameMatrix_of_isCoupling
    {μ ν : Measure (EuclideanSpace ℝ (Fin n))} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hμ : TauCeti.HasFiniteMoment 2 μ) (hν : TauCeti.HasFiniteMoment 2 ν)
    {γ : Measure (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n))}
    (hγ : TauCeti.IsCoupling γ μ ν) :
    (Matrix.fromBlocks (probFrameMatrix μ)
      (ProbabilityTheory.crossSecondMomentMatrix γ Prod.fst Prod.snd)
      (ProbabilityTheory.crossSecondMomentMatrix γ Prod.fst Prod.snd)ᵀ
      (probFrameMatrix ν)).PosSemidef := by
  have hfst : MemLp (Prod.fst : EuclideanSpace ℝ (Fin n) × _ → _) 2 γ :=
    hμ.memLp_id.comp_measurePreserving hγ.measurePreserving_fst
  have hsnd : MemLp (Prod.snd : EuclideanSpace ℝ (Fin n) × _ → _) 2 γ :=
    hν.memLp_id.comp_measurePreserving hγ.measurePreserving_snd
  obtain ⟨hs1, hs2⟩ := secondMomentMatrix_marginals_of_isCoupling hμ hν hγ
  have hblk := ProbabilityTheory.posSemidef_fromBlocks_secondMoment hfst hsnd
  rwa [hs1, hs2, ← ProbabilityTheory.crossSecondMomentMatrix_transpose γ Prod.fst Prod.snd]
    at hblk

/-- Gelbrich lower bound for frame matrices on all of `P_2(ℝ^n)`:
`frameBuresDist S_μ S_ν ^ 2 ≤ W_2(μ, ν)^2`. -/
theorem frameBuresDist_probFrameMatrix_sq_le
    {μ ν : Measure (EuclideanSpace ℝ (Fin n))} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hμ : TauCeti.HasFiniteMoment 2 μ) (hν : TauCeti.HasFiniteMoment 2 ν) :
    Matrix.frameBuresDist (probFrameMatrix μ) (probFrameMatrix ν) ^ 2 ≤
      (TauCeti.wassersteinEDist 2 μ ν).toReal ^ 2 := by
  obtain ⟨γ, hγ⟩ := TauCeti.exists_isOptimalCoupling_edist_rpow μ ν (2 : ℝ≥0∞).toReal
  have htr_le := (le_abs_self _).trans
    (MeasureTheory.abs_trace_le_trace_sqrt_of_posSemidef_fromBlocks
      (posSemidef_fromBlocks_probFrameMatrix_of_isCoupling hμ hν hγ.toIsCoupling))
  rw [wassersteinEDist_two_toReal_sq_eq_integral_of_optimal hμ hν hγ,
    integral_norm_sub_sq_eq_trace_of_isCoupling hμ hν hγ.toIsCoupling,
    Matrix.frameBuresDist_sq (posSemidef_probFrameMatrix μ) (posSemidef_probFrameMatrix ν)]
  linarith

/-- Unsquared Gelbrich lower bound `frameBuresDist S_μ S_ν ≤ W_2(μ, ν)` on `P_2(ℝ^n)`. -/
theorem frameBuresDist_probFrameMatrix_le
    {μ ν : Measure (EuclideanSpace ℝ (Fin n))} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hμ : TauCeti.HasFiniteMoment 2 μ) (hν : TauCeti.HasFiniteMoment 2 ν) :
    Matrix.frameBuresDist (probFrameMatrix μ) (probFrameMatrix ν) ≤
      (TauCeti.wassersteinEDist 2 μ ν).toReal :=
  (sq_le_sq₀ (Matrix.frameBuresDist_nonneg (posSemidef_probFrameMatrix μ)
    (posSemidef_probFrameMatrix ν)) ENNReal.toReal_nonneg).mp
    (frameBuresDist_probFrameMatrix_sq_le hμ hν)

/-- On `P_{++}(ℝ^n)`, `frameBuresDist S_μ S_ν ^ 2 = (S_μ * (1 - A_{μ, ν})^2).trace` and bounds
`W_2(μ, ν)^2` from below. -/
theorem trace_mul_one_sub_measureOptimalPushMatrix_sq_le
    {μ ν : Measure (EuclideanSpace ℝ (Fin n))} (hμ : IsProbFrame μ) (hν : IsProbFrame ν) :
    Matrix.frameBuresDist (probFrameMatrix μ) (probFrameMatrix ν) ^ 2 =
        (probFrameMatrix μ * (1 - measureOptimalPushMatrix μ ν) ^ 2).trace ∧
      (probFrameMatrix μ * (1 - measureOptimalPushMatrix μ ν) ^ 2).trace ≤
        (TauCeti.wassersteinEDist 2 μ ν).toReal ^ 2 := by
  have hprobμ := hμ.isProbabilityMeasure; have hprobν := hν.isProbabilityMeasure
  have hS := (posDef_probFrameMatrix_iff hprobμ hμ.hasFiniteMoment).mpr hμ
  have hT := (posDef_probFrameMatrix_iff hprobν hν.hasFiniteMoment).mpr hν
  have heq : Matrix.frameBuresDist (probFrameMatrix μ) (probFrameMatrix ν) ^ 2 =
      (probFrameMatrix μ * (1 - measureOptimalPushMatrix μ ν) ^ 2).trace := by
    rw [measureOptimalPushMatrix_def]; exact Matrix.frameBuresDist_sq_eq_trace_one_sub_sq hS hT
  exact ⟨heq, heq ▸ frameBuresDist_probFrameMatrix_sq_le hμ.hasFiniteMoment hν.hasFiniteMoment⟩

/-- Equality in the Gelbrich bound holds whenever `ν = (A_{μ, ν})_# μ` for probabilistic frames
`μ, ν`. -/
theorem wasserstein_sq_eq_frameBuresDist_sq_of_eq_map
    {μ ν : Measure (EuclideanSpace ℝ (Fin n))} (hμ : IsProbFrame μ) (hν : IsProbFrame ν)
    (hν_eq : ν = μ.map (measureOptimalPushMatrix μ ν).toEuclideanLin) :
    (TauCeti.wassersteinEDist 2 μ ν).toReal ^ 2 =
      Matrix.frameBuresDist (probFrameMatrix μ) (probFrameMatrix ν) ^ 2 := by
  have hprobμ := hμ.isProbabilityMeasure; have hprobν := hν.isProbabilityMeasure
  obtain ⟨hform, hlo⟩ := trace_mul_one_sub_measureOptimalPushMatrix_sq_le hμ hν
  refine le_antisymm ?_ (hform ▸ hlo)
  set A := measureOptimalPushMatrix μ ν
  have hAt : Aᵀ = A := Matrix.transpose_optimalPushMatrix _ _
  have hmeasA : Measurable (A.toEuclideanLin : EuclideanSpace ℝ (Fin n) → _) :=
    A.toEuclideanLin.toContinuousLinearMap.continuous.measurable
  have hcoup : TauCeti.IsCoupling (TauCeti.graphPlan A.toEuclideanLin μ) μ ν :=
    hν_eq ▸ TauCeti.isCoupling_graphPlan_map hmeasA.aemeasurable
  have hle := wassersteinEDist_two_toReal_sq_le_integral_of_isCoupling
    hμ.hasFiniteMoment hν.hasFiniteMoment hcoup
  rw [TauCeti.graphPlan_def] at hle
  have hmeas_sq : AEStronglyMeasurable
      (fun z : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦ ‖z.1 - z.2‖ ^ 2)
      (μ.map fun x ↦ (x, A.toEuclideanLin x)) := (by fun_prop : Continuous _).aestronglyMeasurable
  rw [integral_map (measurable_id'.prodMk hmeasA).aemeasurable hmeas_sq] at hle
  have hdisp := ProbabilityTheory.integral_norm_mulVec_sub_sq hμ.hasFiniteMoment.memLp_id
    hμ.hasFiniteMoment.memLp_id (1 : Matrix (Fin n) (Fin n) ℝ) A
  simp only [Matrix.toLpLin_one, LinearMap.id_apply, Matrix.transpose_one, Matrix.one_mul,
    ← ProbabilityTheory.secondMomentMatrix_eq_crossSecondMomentMatrix_self,
    ← probFrameMatrix_eq_secondMomentMatrix hμ.hasFiniteMoment, hAt, id_eq] at hdisp
  have halg : (probFrameMatrix μ).trace + (A * A * probFrameMatrix μ).trace -
      2 * (A * probFrameMatrix μ).trace = (probFrameMatrix μ * (1 - A) ^ 2).trace := by
    have hexp : probFrameMatrix μ * (1 - A) ^ 2 =
        probFrameMatrix μ - probFrameMatrix μ * A - probFrameMatrix μ * A +
          probFrameMatrix μ * (A * A) := by
      simp only [sq, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, Matrix.one_mul]; abel
    rw [hexp, Matrix.trace_add, Matrix.trace_sub, Matrix.trace_sub,
      Matrix.trace_mul_comm (probFrameMatrix μ) A,
      Matrix.trace_mul_comm (probFrameMatrix μ) (A * A)]; ring
  rw [hform]; exact hle.trans_eq (hdisp.trans halg)

end GelbrichBounds

end MeasureTheory

end Papers.arxiv_2501_02602

end

end
