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

public import Papers.arxiv_2501_02602.FiberEstimates

import PaperLib.MeasureTheory.OptimalTransport.GaussianBures
import Mathlib.Probability.Distributions.Gaussian.Fernique
import TauCeti.Analysis.Matrix.L2OpNorm
import TauCeti.MeasureTheory.Measure.ProbabilityMeasure.Convex

/-!
# Frame-Map Continuity, Frame Fibers, and Optimal Pushforward Homeomorphisms

Continuity and operator-norm bounds for the frame map on
`TauCeti.WassersteinSpace 2 (EuclideanSpace ℝ (Fin n))`, weak-`*` and non-commuting sharpness
counterexamples, frame fibers and openness of the probabilistic frame locus, unique
distance-minimizing linear pushforwards, and positive-definite fiber homeomorphisms.

## Main declarations

- **Frame map continuity, norm bounds & sharpness counterexamples**:
  `MeasureTheory.wassersteinFrameMap`, `MeasureTheory.lipschitzWith_wassersteinFrameMap_bures`,
  `MeasureTheory.continuous_wassersteinFrameMap`,
  `MeasureTheory.continuous_cfc_sqrt_wassersteinFrameMap`,
  `MeasureTheory.l2_opNorm_sqrt_probFrameMatrix_sub_le_of_commute`,
  `MeasureTheory.l2_opNorm_sqrt_probFrameMatrix_sub_sq_le`,
  `MeasureTheory.exists_isProbFrame_wasserstein_lt_l2OpNorm_sqrt_sub_finTwo`,
  `MeasureTheory.exists_isProbFrame_tendsto_weak_not_tendsto_probFrameMatrix`.
- **Frame fibers, openness, unique optimal pushforward & homeomorphisms**:
  `MeasureTheory.frameFiber`, `MeasureTheory.probFrameSpace`,
  `MeasureTheory.degenerateFrameSpace`, `MeasureTheory.wassersteinLinearMap`,
  `MeasureTheory.frameFiber_nonempty`, `MeasureTheory.probFrameSpace_eq_preimage_posDef`,
  `MeasureTheory.probFrameSpace_eq_preimage_det_pos`, `MeasureTheory.isOpen_probFrameSpace`,
  `MeasureTheory.infDist_frameFiber_sq_le`,
  `MeasureTheory.integral_norm_sub_sq_eq_trace_add_weighted_norm_sq`,
  `MeasureTheory.dist_wassersteinLinearMap_sq`,
  `MeasureTheory.dist_eq_dist_wassersteinLinearMap_iff`,
  `MeasureTheory.frameFiberOptimalHomeomorph`,
  `MeasureTheory.dist_optimalPushMatrix_and_unique_minimizer`, `MeasureTheory.frameFiberHomeomorph`,
  `MeasureTheory.dist_frameFiberHomeomorph_sq`, `MeasureTheory.infDist_frameFiber_mul_self_eq`,
  `MeasureTheory.dist_frameFiberHomeomorph_lt_of_ne`, `MeasureTheory.frameFiberDist`,
  `MeasureTheory.frameFiberDist_eq_frameBuresDist`,
  `MeasureTheory.infDist_frameFiber_eq_frameFiberDist`,
  `MeasureTheory.frameFiberDist_le_frobenius_sqrt_sub`,
  `MeasureTheory.l2_opNorm_sqrt_sub_le_frameFiberDist_of_commute`.

## Source correspondence

`Wasserstein2.tex` (`arXiv:2501.02602`, lines `168–211`, `636–947`):
- `203–211`, `636–660` (`\label{cor_continuity_fr_map}`): `wassersteinFrameMap`,
  `continuous_wassersteinFrameMap`, `continuous_cfc_sqrt_wassersteinFrameMap`,
  `l2_opNorm_sqrt_probFrameMatrix_sub_le_of_commute`, `l2_opNorm_sqrt_probFrameMatrix_sub_sq_le`,
  `probFrameSpace`, `degenerateFrameSpace`, `probFrameSpace_eq_preimage_posDef`,
  `probFrameSpace_eq_preimage_det_pos`, `isOpen_probFrameSpace`.
- `758–760` (`\label{Wasserstein_trace_estimate}`): `infDist_frameFiber_sq_le`.
- `168–202`, `856–946` (`\label{thm_main_1}`, `\label{thm_main_1_Wasserstein_dist}`,
  `\label{prop_universal_lin_push}`, `\label{prop_metric_equivalence}`,
  `\label{prop_eq_metric_norm_equivalence}`): `frameFiber`, `wassersteinLinearMap`,
  `frameFiber_nonempty`, `integral_norm_sub_sq_eq_trace_add_weighted_norm_sq`,
  `frameFiberOptimalHomeomorph`, `dist_optimalPushMatrix_and_unique_minimizer`,
  `frameFiberHomeomorph`, `dist_frameFiberHomeomorph_sq`, `infDist_frameFiber_mul_self_eq`,
  `dist_frameFiberHomeomorph_lt_of_ne`, `frameFiberDist`, `frameFiberDist_eq_frameBuresDist`,
  `infDist_frameFiber_eq_frameFiberDist`, `frameFiberDist_le_frobenius_sqrt_sub`,
  `l2_opNorm_sqrt_sub_le_frameFiberDist_of_commute`.

## Formalization notes

- On `Wasserstein2.tex:637–638` (`\label{cor_continuity_fr_map}`), the frame map is continuous in
  the `W_2` topology (`continuous_wassersteinFrameMap`) and satisfies the general Hölder bound
  `‖S_μ^{1/2} - S_ν^{1/2}‖_{op}^2 ≤ (√(tr S_μ) + √(tr S_ν)) W_2(μ, ν)`
  (`l2_opNorm_sqrt_probFrameMatrix_sub_sq_le`), whereas weak-`*` convergence on `P_{++}(ℝ^n)` does
  not preserve frame matrices without uniform second-moment integrability
  (`exists_isProbFrame_tendsto_weak_not_tendsto_probFrameMatrix`), and the `1`-Lipschitz bound
  `‖S_μ^{1/2} - S_ν^{1/2}‖_{op} ≤ W_2(μ, ν)` requires commutativity
  (`l2_opNorm_sqrt_probFrameMatrix_sub_le_of_commute`,
  `exists_isProbFrame_wasserstein_lt_l2OpNorm_sqrt_sub_finTwo`).
-/

@[expose] public section

noncomputable section

open Filter Matrix _root_.MeasureTheory ProbabilityTheory Set Topology WithLp
open scoped ENNReal NNReal InnerProductSpace RealInnerProductSpace MatrixOrder

namespace Papers.arxiv_2501_02602

namespace MeasureTheory

/-! ### 1. Frame-map continuity, operator-norm bounds, and sharpness counterexamples -/

section FrameMapContinuity
variable {n : ℕ}

private lemma diracProba_toMeasure_local {X : Type*} [MeasurableSpace X] (x : X) :
    ((diracProba x : ProbabilityMeasure X) : Measure X) = Measure.dirac x :=
  Measure.ext fun s hs ↦ by rw [diracProba_toMeasure_apply' x hs, Measure.dirac_apply' x hs]

private lemma hasFiniteMoment_two_multivariateGaussian (m : EuclideanSpace ℝ (Fin n))
    (S : Matrix (Fin n) (Fin n) ℝ) : TauCeti.HasFiniteMoment 2 (multivariateGaussian m S) := by
  have hm : MemLp (id : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) 2
      (multivariateGaussian m S) := IsGaussian.memLp_two_id
  rw [TauCeti.hasFiniteMoment_iff_memLp_edist (x := 0) measurable_edist_right.aestronglyMeasurable]
  exact (memLp_congr_eNorm hm.aestronglyMeasurable measurable_edist_right.aestronglyMeasurable
    (.of_forall fun x ↦ by simp [eDist_eq_eNorm_sub])).1 hm

private lemma probFrameMatrix_multivariateGaussian_zero {S : Matrix (Fin n) (Fin n) ℝ}
    (hS : S.PosSemidef) :
    probFrameMatrix (multivariateGaussian (0 : EuclideanSpace ℝ (Fin n)) S) = S := by
  have hm : MemLp (id : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) 2
      (multivariateGaussian (0 : EuclideanSpace ℝ (Fin n)) S) := IsGaussian.memLp_two_id
  rw [probFrameMatrix_eq_secondMomentMatrix (hasFiniteMoment_two_multivariateGaussian 0 S),
    ProbabilityTheory.secondMomentMatrix_eq_covMatrix_add_outer hm,
    Measure.map_id, TauCeti.Probability.covMatrix_multivariateGaussian 0 hS]
  have hm0 : ∫ ω, id ω ∂multivariateGaussian (0 : EuclideanSpace ℝ (Fin n)) S = 0 := by
    simp only [id_eq, integral_id_multivariateGaussian]
  rw [hm0]; ext i j; simp

private lemma wassersteinEDist_multivariateGaussian_zero_toReal
    {S T : Matrix (Fin n) (Fin n) ℝ} (hS : S.PosSemidef) (hT : T.PosSemidef) :
    (TauCeti.wassersteinEDist 2
        (multivariateGaussian (0 : EuclideanSpace ℝ (Fin n)) S)
        (multivariateGaussian (0 : EuclideanSpace ℝ (Fin n)) T)).toReal =
      Matrix.frameBuresDist S T := by
  rw [MeasureTheory.wassersteinEDist_two_multivariateGaussian_of_posSemidef hS hT,
    ← Matrix.frameBuresDist_eq_sqrt_gaussianWassersteinSq,
    ENNReal.toReal_ofReal (Matrix.frameBuresDist_nonneg hS hT)]

/-- The **frame map** `S : P_2(ℝ^n) → M_n(ℝ)` sending each law in
`TauCeti.WassersteinSpace 2 (EuclideanSpace ℝ (Fin n))` to its frame matrix `probFrameMatrix μ`. -/
def wassersteinFrameMap (n : ℕ) :
    TauCeti.WassersteinSpace 2 (EuclideanSpace ℝ (Fin n)) → Matrix (Fin n) (Fin n) ℝ :=
  fun μ ↦ probFrameMatrix (μ.toProbabilityMeasure : Measure (EuclideanSpace ℝ (Fin n)))

/-- Definitional expansion of `MeasureTheory.wassersteinFrameMap`. -/
theorem wassersteinFrameMap_def (n : ℕ) :
    wassersteinFrameMap n =
      fun μ : TauCeti.WassersteinSpace 2 (EuclideanSpace ℝ (Fin n)) ↦
        probFrameMatrix (μ.toProbabilityMeasure : Measure (EuclideanSpace ℝ (Fin n))) := rfl

@[simp, grind =]
theorem wassersteinFrameMap_apply (μ : TauCeti.WassersteinSpace 2 (EuclideanSpace ℝ (Fin n))) :
    wassersteinFrameMap n μ =
      probFrameMatrix (μ.toProbabilityMeasure : Measure (EuclideanSpace ℝ (Fin n))) := rfl

/-- Every value of `wassersteinFrameMap n` is positive semidefinite. -/
theorem posSemidef_wassersteinFrameMap
    (μ : TauCeti.WassersteinSpace 2 (EuclideanSpace ℝ (Fin n))) :
    (wassersteinFrameMap n μ).PosSemidef :=
  posSemidef_probFrameMatrix _

/-- The frame map `wassersteinFrameMap n` is `1`-Lipschitz into `Matrix.PosSemidefBures n`. -/
theorem lipschitzWith_wassersteinFrameMap_bures (n : ℕ) :
    LipschitzWith 1 (fun μ : TauCeti.WassersteinSpace 2 (EuclideanSpace ℝ (Fin n)) ↦
      (⟨wassersteinFrameMap n μ, posSemidef_wassersteinFrameMap μ⟩ :
        Matrix.PosSemidefBures n)) := by
  refine LipschitzWith.of_dist_le_mul fun μ ν ↦ ?_
  rw [NNReal.coe_one, one_mul, Matrix.PosSemidefBures.dist_eq, TauCeti.WassersteinSpace.dist_def]
  dsimp only
  rw [wassersteinFrameMap_apply, wassersteinFrameMap_apply]
  exact frameBuresDist_probFrameMatrix_le μ.hasFiniteMoment ν.hasFiniteMoment

/-- Continuity of `wassersteinFrameMap n` with respect to the `2`-Wasserstein topology on
`TauCeti.WassersteinSpace 2 (EuclideanSpace ℝ (Fin n))` and the standard norm topology on matrices.
-/
theorem continuous_wassersteinFrameMap : Continuous (wassersteinFrameMap n) := by
  have hcomp : wassersteinFrameMap n =
      Subtype.val ∘ Matrix.posSemidefBuresHomeomorph ∘
        fun μ : TauCeti.WassersteinSpace 2 (EuclideanSpace ℝ (Fin n)) ↦
          (⟨wassersteinFrameMap n μ, posSemidef_wassersteinFrameMap μ⟩ :
            Matrix.PosSemidefBures n) := rfl
  rw [hcomp]
  exact continuous_subtype_val.comp (Matrix.posSemidefBuresHomeomorph.continuous.comp
    (lipschitzWith_wassersteinFrameMap_bures n).continuous)

/-- Continuity of the matrix square-root frame map `μ ↦ CFC.sqrt (wassersteinFrameMap n μ)` on
`TauCeti.WassersteinSpace 2 (EuclideanSpace ℝ (Fin n))`. -/
theorem continuous_cfc_sqrt_wassersteinFrameMap :
    Continuous (fun μ ↦ CFC.sqrt (wassersteinFrameMap n μ)) :=
  Matrix.continuousOn_cfc_sqrt.comp_continuous continuous_wassersteinFrameMap
    fun μ ↦ posSemidef_wassersteinFrameMap μ

open scoped _root_.Matrix.Norms.L2Operator in
/-- When `probFrameMatrix μ` and `probFrameMatrix ν` commute, the `ℓ²` operator-norm distance
between their square roots is bounded by `(W_2(μ, ν)).toReal`. -/
theorem l2_opNorm_sqrt_probFrameMatrix_sub_le_of_commute
    {μ ν : Measure (EuclideanSpace ℝ (Fin n))} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hμ : TauCeti.HasFiniteMoment 2 μ) (hν : TauCeti.HasFiniteMoment 2 ν)
    (hcomm : Commute (probFrameMatrix μ) (probFrameMatrix ν)) :
    ‖CFC.sqrt (probFrameMatrix μ) - CFC.sqrt (probFrameMatrix ν)‖ ≤
      (TauCeti.wassersteinEDist 2 μ ν).toReal :=
  (Matrix.l2_opNorm_sqrt_sub_le_frameBuresDist_of_commute
    (posSemidef_probFrameMatrix μ) (posSemidef_probFrameMatrix ν) hcomm).trans
    (frameBuresDist_probFrameMatrix_le hμ hν)

open scoped _root_.Matrix.Norms.L2Operator in
/-- General quantitative Hölder bound in the `ℓ²` operator norm for square-root frame matrices on
`P_2(ℝ^n)`: `‖S_μ^{1/2} - S_ν^{1/2}‖^2 ≤ (√(tr S_μ) + √(tr S_ν)) * W_2(μ, ν)`. -/
theorem l2_opNorm_sqrt_probFrameMatrix_sub_sq_le
    {μ ν : Measure (EuclideanSpace ℝ (Fin n))} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hμ : TauCeti.HasFiniteMoment 2 μ) (hν : TauCeti.HasFiniteMoment 2 ν) :
    ‖CFC.sqrt (probFrameMatrix μ) - CFC.sqrt (probFrameMatrix ν)‖ ^ 2 ≤
      (Real.sqrt (probFrameMatrix μ).trace + Real.sqrt (probFrameMatrix ν).trace) *
        (TauCeti.wassersteinEDist 2 μ ν).toReal := by
  calc ‖CFC.sqrt (probFrameMatrix μ) - CFC.sqrt (probFrameMatrix ν)‖ ^ 2
      ≤ ‖probFrameMatrix μ - probFrameMatrix ν‖ :=
        Matrix.l2_opNorm_sqrt_sub_sq_le_l2_opNorm_sub
          (posSemidef_probFrameMatrix μ) (posSemidef_probFrameMatrix ν)
    _ ≤ (Real.sqrt (probFrameMatrix μ).trace + Real.sqrt (probFrameMatrix ν).trace) *
          Matrix.frameBuresDist (probFrameMatrix μ) (probFrameMatrix ν) :=
        Matrix.l2_opNorm_sub_le_add_sqrt_trace_mul_frameBuresDist
          (posSemidef_probFrameMatrix μ) (posSemidef_probFrameMatrix ν)
    _ ≤ (Real.sqrt (probFrameMatrix μ).trace + Real.sqrt (probFrameMatrix ν).trace) *
          (TauCeti.wassersteinEDist 2 μ ν).toReal :=
        mul_le_mul_of_nonneg_left (frameBuresDist_probFrameMatrix_le hμ hν) (by positivity)

open scoped _root_.Matrix.Norms.L2Operator in
/-- Measure-level `Fin 2` counterexample showing that non-commuting probabilistic frames `μ, ν` can
satisfy `(W_2(μ, ν)).toReal < ‖CFC.sqrt (probFrameMatrix μ) - CFC.sqrt (probFrameMatrix ν)‖` in the
`ℓ²` operator norm. -/
theorem exists_isProbFrame_wasserstein_lt_l2OpNorm_sqrt_sub_finTwo :
    ∃ μ ν : Measure (EuclideanSpace ℝ (Fin 2)),
      IsProbFrame μ ∧ IsProbFrame ν ∧
      (TauCeti.wassersteinEDist 2 μ ν).toReal <
        ‖CFC.sqrt (probFrameMatrix μ) - CFC.sqrt (probFrameMatrix ν)‖ := by
  obtain ⟨S, T, hS, hT, hlt⟩ := Matrix.exists_posDef_frameBuresDist_lt_l2OpNorm_sqrt_sub_finTwo
  let μ := multivariateGaussian (0 : EuclideanSpace ℝ (Fin 2)) S
  let ν := multivariateGaussian (0 : EuclideanSpace ℝ (Fin 2)) T
  have hS_eq : probFrameMatrix μ = S := probFrameMatrix_multivariateGaussian_zero hS.posSemidef
  have hT_eq : probFrameMatrix ν = T := probFrameMatrix_multivariateGaussian_zero hT.posSemidef
  have hμ_fr : IsProbFrame μ := by
    refine (posDef_probFrameMatrix_iff inferInstance
      (hasFiniteMoment_two_multivariateGaussian 0 S)).mp ?_
    rwa [hS_eq]
  have hν_fr : IsProbFrame ν := by
    refine (posDef_probFrameMatrix_iff inferInstance
      (hasFiniteMoment_two_multivariateGaussian 0 T)).mp ?_
    rwa [hT_eq]
  refine ⟨μ, ν, hμ_fr, hν_fr, ?_⟩
  rwa [hS_eq, hT_eq, wassersteinEDist_multivariateGaussian_zero_toReal hS.posSemidef hT.posSemidef]

private lemma secondMomentMatrix_smul_add_smul {a b : ℝ≥0∞} (ha : a ≠ ∞) (hb : b ≠ ∞)
    {α β : Measure (EuclideanSpace ℝ (Fin n))} [IsFiniteMeasure α] [IsFiniteMeasure β]
    (hα : TauCeti.HasFiniteMoment 2 α) (hβ : TauCeti.HasFiniteMoment 2 β) :
    ProbabilityTheory.secondMomentMatrix (a • α + b • β) id =
      a.toReal • ProbabilityTheory.secondMomentMatrix α id +
        b.toReal • ProbabilityTheory.secondMomentMatrix β id := by
  ext i j
  have hint_α : Integrable (fun x : EuclideanSpace ℝ (Fin n) ↦ x i * x j) α :=
    (((EuclideanSpace.proj (𝕜 := ℝ) i).comp_memLp' hα.memLp_id).integrable_mul
      ((EuclideanSpace.proj (𝕜 := ℝ) j).comp_memLp' hα.memLp_id))
  have hint_β : Integrable (fun x : EuclideanSpace ℝ (Fin n) ↦ x i * x j) β :=
    (((EuclideanSpace.proj (𝕜 := ℝ) i).comp_memLp' hβ.memLp_id).integrable_mul
      ((EuclideanSpace.proj (𝕜 := ℝ) j).comp_memLp' hβ.memLp_id))
  simp only [ProbabilityTheory.secondMomentMatrix_apply, Matrix.add_apply, Matrix.smul_apply,
    id_eq, smul_eq_mul]
  rw [integral_add_measure (hint_α.smul_measure ha) (hint_β.smul_measure hb),
    integral_smul_measure, integral_smul_measure, smul_eq_mul, smul_eq_mul]

/-- Weak-`*` discontinuity of `probFrameMatrix` on `P_{++}(ℝ^n)` (`n ≠ 0`): there exists a sequence
of probabilistic frames `μ k` converging weakly (`ProbabilityMeasure` topology) to a probabilistic
frame `μ₀` whose frame matrices `probFrameMatrix (μ k)` do not converge to `probFrameMatrix μ₀`. -/
theorem exists_isProbFrame_tendsto_weak_not_tendsto_probFrameMatrix [NeZero n] :
    ∃ μ : ℕ → ProbabilityMeasure (EuclideanSpace ℝ (Fin n)),
      (∀ k, IsProbFrame (μ k : Measure (EuclideanSpace ℝ (Fin n)))) ∧
      ∃ μ₀ : ProbabilityMeasure (EuclideanSpace ℝ (Fin n)),
        IsProbFrame (μ₀ : Measure (EuclideanSpace ℝ (Fin n))) ∧
        Tendsto μ atTop (𝓝 μ₀) ∧
        ¬ Tendsto (fun k ↦ probFrameMatrix (μ k : Measure (EuclideanSpace ℝ (Fin n))))
            atTop (𝓝 (probFrameMatrix (μ₀ : Measure (EuclideanSpace ℝ (Fin n))))) := by
  let i₀ : Fin n := ⟨0, NeZero.pos n⟩
  let e₀ : EuclideanSpace ℝ (Fin n) := EuclideanSpace.basisFun (Fin n) ℝ i₀
  have he₀_i₀ : e₀ i₀ = 1 := by simp [e₀, EuclideanSpace.basisFun_apply]
  let G : Measure (EuclideanSpace ℝ (Fin n)) :=
    multivariateGaussian (0 : EuclideanSpace ℝ (Fin n)) (1 : Matrix (Fin n) (Fin n) ℝ)
  let Gp : ProbabilityMeasure (EuclideanSpace ℝ (Fin n)) := ⟨G, inferInstance⟩
  have hGp_meas : (Gp : Measure _) = G := rfl
  have hmomG : TauCeti.HasFiniteMoment 2 G := hasFiniteMoment_two_multivariateGaussian 0 1
  have hSG : ProbabilityTheory.secondMomentMatrix G id = 1 := by
    rw [← probFrameMatrix_eq_secondMomentMatrix hmomG]
    exact probFrameMatrix_multivariateGaussian_zero Matrix.PosSemidef.one
  have hw_sum (k : ℕ) : (1 - ((k : ℝ≥0∞) + 1)⁻¹) + ((k : ℝ≥0∞) + 1)⁻¹ = 1 :=
    tsub_add_cancel_of_le (ENNReal.inv_le_one.mpr le_add_self)
  let v : ℕ → EuclideanSpace ℝ (Fin n) := fun k ↦ Real.sqrt ((k : ℝ) + 1) • e₀
  let η : ℕ → ProbabilityMeasure (EuclideanSpace ℝ (Fin n)) := fun k ↦
    (diracProba (0 : EuclideanSpace ℝ (Fin n))).convexComb (hw_sum k) (diracProba (v k))
  let μ : ℕ → ProbabilityMeasure (EuclideanSpace ℝ (Fin n)) := fun k ↦
    Gp.convexComb ENNReal.inv_two_add_inv_two (η k)
  let μ₀ : ProbabilityMeasure (EuclideanSpace ℝ (Fin n)) :=
    Gp.convexComb ENNReal.inv_two_add_inv_two (diracProba 0)
  have hhalf_fin : (2 : ℝ≥0∞)⁻¹ ≠ ∞ := by norm_num
  have hhalf_toReal : ((2 : ℝ≥0∞)⁻¹).toReal = (2 : ℝ)⁻¹ := by norm_num
  have hmom_η (k : ℕ) : TauCeti.HasFiniteMoment 2 (η k : Measure (EuclideanSpace ℝ (Fin n))) := by
    rw [ProbabilityMeasure.toMeasure_convexComb, diracProba_toMeasure_local,
      diracProba_toMeasure_local]
    obtain ⟨ha, hb⟩ := ENNReal.add_ne_top.mp (hw_sum k ▸ ENNReal.one_ne_top)
    let _ : IsFiniteMeasure (((k : ℝ≥0∞) + 1)⁻¹ • Measure.dirac (v k)) :=
      Measure.smul_finite (Measure.dirac (v k)) hb
    exact ((TauCeti.hasFiniteMoment_dirac 2 0).smul_measure ha).add_measure
      ((TauCeti.hasFiniteMoment_dirac 2 (v k)).smul_measure hb)
  have hmom_μ (k : ℕ) : TauCeti.HasFiniteMoment 2 (μ k : Measure (EuclideanSpace ℝ (Fin n))) := by
    rw [ProbabilityMeasure.toMeasure_convexComb, hGp_meas]
    let _ : IsFiniteMeasure ((2 : ℝ≥0∞)⁻¹ • (η k).toMeasure) :=
      Measure.smul_finite (η k).toMeasure hhalf_fin
    exact (hmomG.smul_measure hhalf_fin).add_measure ((hmom_η k).smul_measure hhalf_fin)
  have hmom_μ₀ : TauCeti.HasFiniteMoment 2 (μ₀ : Measure (EuclideanSpace ℝ (Fin n))) := by
    rw [ProbabilityMeasure.toMeasure_convexComb, hGp_meas, diracProba_toMeasure_local]
    let _ : IsFiniteMeasure ((2 : ℝ≥0∞)⁻¹ • Measure.dirac (0 : EuclideanSpace ℝ (Fin n))) :=
      Measure.smul_finite (Measure.dirac (0 : EuclideanSpace ℝ (Fin n))) hhalf_fin
    exact (hmomG.smul_measure hhalf_fin).add_measure
      ((TauCeti.hasFiniteMoment_dirac 2 0).smul_measure hhalf_fin)
  have hinv_toReal (k : ℕ) : (((k : ℝ≥0∞) + 1)⁻¹).toReal = ((k : ℝ) + 1)⁻¹ := by
    rw [ENNReal.toReal_inv, ENNReal.toReal_add (ENNReal.natCast_ne_top k) ENNReal.one_ne_top,
      ENNReal.toReal_natCast, ENNReal.toReal_one]
  have hS_η_i₀ (k : ℕ) : ProbabilityTheory.secondMomentMatrix (η k : Measure _) id i₀ i₀ = 1 := by
    obtain ⟨ha, hb⟩ := ENNReal.add_ne_top.mp (hw_sum k ▸ ENNReal.one_ne_top)
    rw [ProbabilityMeasure.toMeasure_convexComb, diracProba_toMeasure_local,
      diracProba_toMeasure_local, secondMomentMatrix_smul_add_smul ha hb
        (TauCeti.hasFiniteMoment_dirac 2 0) (TauCeti.hasFiniteMoment_dirac 2 (v k))]
    simp only [Matrix.add_apply, Matrix.smul_apply, ProbabilityTheory.secondMomentMatrix_apply,
      id_eq, integral_dirac, PiLp.zero_apply, mul_zero, smul_eq_mul, zero_add, hinv_toReal,
      v, PiLp.smul_apply, he₀_i₀, mul_one]
    rw [← sq, Real.sq_sqrt (by positivity), inv_mul_cancel₀ (by positivity)]
  have hS_μ (k : ℕ) : probFrameMatrix (μ k : Measure _) =
      (2 : ℝ)⁻¹ • (1 : Matrix (Fin n) (Fin n) ℝ) +
        (2 : ℝ)⁻¹ • ProbabilityTheory.secondMomentMatrix (η k : Measure _) id := by
    rw [probFrameMatrix_eq_secondMomentMatrix (hmom_μ k),
      ProbabilityMeasure.toMeasure_convexComb, hGp_meas,
      secondMomentMatrix_smul_add_smul hhalf_fin hhalf_fin hmomG (hmom_η k), hhalf_toReal, hSG]
  have hS_μ₀ : probFrameMatrix (μ₀ : Measure _) = (2 : ℝ)⁻¹ • (1 : Matrix (Fin n) (Fin n) ℝ) := by
    rw [probFrameMatrix_eq_secondMomentMatrix hmom_μ₀,
      ProbabilityMeasure.toMeasure_convexComb, hGp_meas, diracProba_toMeasure_local,
      secondMomentMatrix_smul_add_smul hhalf_fin hhalf_fin hmomG
        (TauCeti.hasFiniteMoment_dirac 2 0), hhalf_toReal, hSG]
    ext i j; simp [ProbabilityTheory.secondMomentMatrix_apply]
  have hframe_μ (k : ℕ) : IsProbFrame (μ k : Measure (EuclideanSpace ℝ (Fin n))) := by
    refine (posDef_probFrameMatrix_iff inferInstance (hmom_μ k)).mp ?_
    rw [hS_μ k]
    exact (Matrix.PosDef.one.smul (by norm_num)).add_posSemidef
      ((ProbabilityTheory.posSemidef_secondMomentMatrix (hmom_η k).memLp_id).smul (by norm_num))
  have hframe_μ₀ : IsProbFrame (μ₀ : Measure (EuclideanSpace ℝ (Fin n))) := by
    refine (posDef_probFrameMatrix_iff inferInstance hmom_μ₀).mp ?_
    rw [hS_μ₀]; exact Matrix.PosDef.one.smul (by norm_num)
  refine ⟨μ, hframe_μ, μ₀, hframe_μ₀, ?_, ?_⟩
  · rw [ProbabilityMeasure.tendsto_iff_forall_integral_tendsto]
    intro g
    have _ : IsProbabilityMeasure G := inferInstance
    have hint_comb (Q : ProbabilityMeasure (EuclideanSpace ℝ (Fin n))) :
        ∫ x, g x ∂(Gp.convexComb ENNReal.inv_two_add_inv_two Q : Measure _) =
          (2 : ℝ)⁻¹ * ∫ x, g x ∂G + (2 : ℝ)⁻¹ * ∫ x, g x ∂(Q : Measure _) := by
      rw [ProbabilityMeasure.toMeasure_convexComb, hGp_meas,
        integral_add_measure ((g.integrable (μ := G)).smul_measure hhalf_fin)
          ((g.integrable (μ := (Q : Measure _))).smul_measure hhalf_fin),
        integral_smul_measure, integral_smul_measure, hhalf_toReal, smul_eq_mul, smul_eq_mul]
    have hint_η (k : ℕ) : ∫ x, g x ∂(η k : Measure _) =
        (1 - ((k : ℝ) + 1)⁻¹) * g 0 + ((k : ℝ) + 1)⁻¹ * g (v k) := by
      obtain ⟨ha, hb⟩ := ENNReal.add_ne_top.mp (hw_sum k ▸ ENNReal.one_ne_top)
      rw [ProbabilityMeasure.toMeasure_convexComb, diracProba_toMeasure_local,
        diracProba_toMeasure_local,
        integral_add_measure ((integrable_dirac (by simp)).smul_measure ha)
          ((integrable_dirac (by simp)).smul_measure hb),
        integral_smul_measure, integral_smul_measure, integral_dirac, integral_dirac,
        ENNReal.toReal_sub_of_le (ENNReal.inv_le_one.mpr le_add_self) ENNReal.one_ne_top,
        ENNReal.toReal_one, hinv_toReal, smul_eq_mul, smul_eq_mul]
    have hlim_inv : Tendsto (fun k : ℕ ↦ ((k : ℝ) + 1)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp
        (tendsto_atTop_add_const_right atTop 1 tendsto_natCast_atTop_atTop)
    have hlim_η : Tendsto (fun k ↦ ∫ x, g x ∂(η k : Measure _)) atTop (𝓝 (g 0)) := by
      simp_rw [hint_η]
      have h1 : Tendsto (fun k : ℕ ↦ (1 - ((k : ℝ) + 1)⁻¹) * g 0) atTop (𝓝 (g 0)) := by
        simpa using ((tendsto_const_nhds (x := (1 : ℝ))).sub hlim_inv).mul_const (g 0)
      have h2 : Tendsto (fun k : ℕ ↦ ((k : ℝ) + 1)⁻¹ * g (v k)) atTop (𝓝 0) := by
        refine squeeze_zero_norm (fun k ↦ ?_) (by simpa using hlim_inv.abs.mul_const ‖g‖)
        rw [norm_mul, Real.norm_eq_abs, abs_inv]
        exact mul_le_mul_of_nonneg_left (g.norm_coe_le_norm _) (by positivity)
      simpa using h1.add h2
    simp_rw [μ, μ₀, hint_comb, diracProba_toMeasure_local, integral_dirac]
    exact tendsto_const_nhds.add (hlim_η.const_mul _)
  · intro hconv
    have hev : Tendsto (fun k ↦ probFrameMatrix (μ k : Measure _) i₀ i₀) atTop
        (𝓝 (probFrameMatrix (μ₀ : Measure _) i₀ i₀)) :=
      ((by fun_prop : Continuous fun M : Matrix (Fin n) (Fin n) ℝ ↦ M i₀ i₀).tendsto _).comp hconv
    have hconst (k : ℕ) : probFrameMatrix (μ k : Measure _) i₀ i₀ = 1 := by
      rw [hS_μ k, Matrix.add_apply, Matrix.smul_apply, Matrix.smul_apply,
        Matrix.one_apply_eq, hS_η_i₀ k, smul_eq_mul]; norm_num
    have hlim0 : probFrameMatrix (μ₀ : Measure _) i₀ i₀ = (2 : ℝ)⁻¹ := by
      rw [hS_μ₀, Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one]
    rw [hlim0] at hev
    have h12 : (1 : ℝ) = (2 : ℝ)⁻¹ :=
      tendsto_nhds_unique (tendsto_const_nhds.congr fun k ↦ (hconst k).symm) hev
    norm_num at h12

end FrameMapContinuity

/-! ### 2. Frame fibers, openness, unique optimal pushforward, and fiber homeomorphisms -/

section FibersAndHomeomorphism
variable {n : ℕ}

/-- Fiber `P_S = {μ ∈ P_2(ℝ^n) | S_μ = S}` of probability laws with prescribed frame matrix `S`. -/
def frameFiber (S : Matrix (Fin n) (Fin n) ℝ) :
    Set (TauCeti.WassersteinSpace 2 (EuclideanSpace ℝ (Fin n))) :=
  {μ | wassersteinFrameMap n μ = S}

/-- Definitional expansion of `MeasureTheory.frameFiber`. -/
theorem frameFiber_def (S : Matrix (Fin n) (Fin n) ℝ) :
    frameFiber S = {μ | wassersteinFrameMap n μ = S} := rfl

@[simp, grind =]
theorem mem_frameFiber_iff {S : Matrix (Fin n) (Fin n) ℝ}
    {μ : TauCeti.WassersteinSpace 2 (EuclideanSpace ℝ (Fin n))} :
    μ ∈ frameFiber S ↔ wassersteinFrameMap n μ = S := Iff.rfl

/-- Subset `P_{++} ⊆ P_2(ℝ^n)` of probabilistic frames inside `WassersteinSpace 2`. -/
def probFrameSpace (n : ℕ) : Set (TauCeti.WassersteinSpace 2 (EuclideanSpace ℝ (Fin n))) :=
  {μ : TauCeti.WassersteinSpace 2 (EuclideanSpace ℝ (Fin n)) |
    IsProbFrame (μ.toProbabilityMeasure : Measure (EuclideanSpace ℝ (Fin n)))}

/-- Definitional expansion of `MeasureTheory.probFrameSpace`. -/
theorem probFrameSpace_def (n : ℕ) :
    probFrameSpace n =
      {μ : TauCeti.WassersteinSpace 2 (EuclideanSpace ℝ (Fin n)) |
        IsProbFrame (μ.toProbabilityMeasure : Measure (EuclideanSpace ℝ (Fin n)))} := rfl

@[simp, grind =]
theorem mem_probFrameSpace_iff {μ : TauCeti.WassersteinSpace 2 (EuclideanSpace ℝ (Fin n))} :
    μ ∈ probFrameSpace n ↔
      IsProbFrame (μ.toProbabilityMeasure : Measure (EuclideanSpace ℝ (Fin n))) := Iff.rfl

/-- Complement `P_+ = P_2(ℝ^n) \ P_{++}` of degenerate (non-frame) probability measures in
`WassersteinSpace 2`. -/
def degenerateFrameSpace (n : ℕ) : Set (TauCeti.WassersteinSpace 2 (EuclideanSpace ℝ (Fin n))) :=
  (probFrameSpace n)ᶜ

/-- Definitional expansion of `MeasureTheory.degenerateFrameSpace`. -/
theorem degenerateFrameSpace_def (n : ℕ) :
    degenerateFrameSpace n = (probFrameSpace n)ᶜ := rfl

@[simp, grind =]
theorem mem_degenerateFrameSpace_iff {μ : TauCeti.WassersteinSpace 2 (EuclideanSpace ℝ (Fin n))} :
    μ ∈ degenerateFrameSpace n ↔ μ ∉ probFrameSpace n := Iff.rfl

/-- Linear pushforward `A_# : P_2(ℝ^n) → P_2(ℝ^n)` on `WassersteinSpace 2` induced by a matrix `A`.
-/
def wassersteinLinearMap (A : Matrix (Fin n) (Fin n) ℝ) :
    TauCeti.WassersteinSpace 2 (EuclideanSpace ℝ (Fin n)) →
      TauCeti.WassersteinSpace 2 (EuclideanSpace ℝ (Fin n)) :=
  TauCeti.WassersteinSpace.map A.toEuclideanLin.toContinuousLinearMap
    (fun _ ↦ measurable_edist_right)
    A.toEuclideanLin.toContinuousLinearMap.continuous.measurable
    A.toEuclideanLin.toContinuousLinearMap.lipschitzWith

/-- Definitional expansion of `MeasureTheory.wassersteinLinearMap`. -/
theorem wassersteinLinearMap_def (A : Matrix (Fin n) (Fin n) ℝ) :
    wassersteinLinearMap A =
      TauCeti.WassersteinSpace.map A.toEuclideanLin.toContinuousLinearMap
        (fun _ ↦ measurable_edist_right)
        A.toEuclideanLin.toContinuousLinearMap.continuous.measurable
        A.toEuclideanLin.toContinuousLinearMap.lipschitzWith := rfl

@[simp, grind =]
theorem wassersteinLinearMap_toMeasure (A : Matrix (Fin n) (Fin n) ℝ)
    (μ : TauCeti.WassersteinSpace 2 (EuclideanSpace ℝ (Fin n))) :
    ((wassersteinLinearMap A μ).toProbabilityMeasure : Measure (EuclideanSpace ℝ (Fin n))) =
      (μ.toProbabilityMeasure : Measure (EuclideanSpace ℝ (Fin n))).map A.toEuclideanLin := by
  rw [wassersteinLinearMap_def, TauCeti.WassersteinSpace.coe_map, ProbabilityMeasure.toMeasure_map]
  rfl

@[simp, grind =]
theorem wassersteinLinearMap_one (μ : TauCeti.WassersteinSpace 2 (EuclideanSpace ℝ (Fin n))) :
    wassersteinLinearMap 1 μ = μ := by
  apply TauCeti.WassersteinSpace.ext
  apply ProbabilityMeasure.toMeasure_injective
  rw [wassersteinLinearMap_toMeasure, Matrix.toLpLin_one]
  exact Measure.map_id

/-- Functoriality `(A * B)_# = A_# ∘ B_#` of `wassersteinLinearMap`. -/
theorem wassersteinLinearMap_mul (A B : Matrix (Fin n) (Fin n) ℝ)
    (μ : TauCeti.WassersteinSpace 2 (EuclideanSpace ℝ (Fin n))) :
    wassersteinLinearMap (A * B) μ = wassersteinLinearMap A (wassersteinLinearMap B μ) := by
  apply TauCeti.WassersteinSpace.ext
  apply ProbabilityMeasure.toMeasure_injective
  have hA : Measurable (A.toEuclideanLin : EuclideanSpace ℝ (Fin n) → _) :=
    A.toEuclideanLin.toContinuousLinearMap.continuous.measurable
  have hB : Measurable (B.toEuclideanLin : EuclideanSpace ℝ (Fin n) → _) :=
    B.toEuclideanLin.toContinuousLinearMap.continuous.measurable
  rw [wassersteinLinearMap_toMeasure, wassersteinLinearMap_toMeasure,
    wassersteinLinearMap_toMeasure, Measure.map_map hA hB, Matrix.toLpLin_mul_same]
  rfl

/-- `wassersteinLinearMap A` is Lipschitz with constant `‖A.toEuclideanLin.toContinuousLinearMap‖₊`.
-/
theorem lipschitzWith_wassersteinLinearMap (A : Matrix (Fin n) (Fin n) ℝ) :
    LipschitzWith ‖A.toEuclideanLin.toContinuousLinearMap‖₊ (wassersteinLinearMap A) := by
  rw [wassersteinLinearMap_def]
  exact TauCeti.WassersteinSpace.lipschitzWith_map
    A.toEuclideanLin.toContinuousLinearMap.continuous.measurable
    A.toEuclideanLin.toContinuousLinearMap.lipschitzWith

/-- Continuity of `wassersteinLinearMap A` on `WassersteinSpace 2`. -/
theorem continuous_wassersteinLinearMap (A : Matrix (Fin n) (Fin n) ℝ) :
    Continuous (wassersteinLinearMap A) :=
  (lipschitzWith_wassersteinLinearMap A).continuous

/-- Congruence equivariance `S(A_# μ) = A * S(μ) * Aᵀ` of `wassersteinFrameMap`. -/
@[grind =]
theorem wassersteinFrameMap_wassersteinLinearMap (A : Matrix (Fin n) (Fin n) ℝ)
    (μ : TauCeti.WassersteinSpace 2 (EuclideanSpace ℝ (Fin n))) :
    wassersteinFrameMap n (wassersteinLinearMap A μ) = A * wassersteinFrameMap n μ * Aᵀ := by
  rw [wassersteinFrameMap_apply, wassersteinLinearMap_toMeasure,
    probFrameMatrix_map_toEuclideanLin μ.hasFiniteMoment A, wassersteinFrameMap_apply]

/-- For a symmetric matrix `A`, `wassersteinLinearMap A` maps `frameFiber S` into
`frameFiber (A * S * A)`. -/
theorem wassersteinLinearMap_mem_frameFiber {S A : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.IsHermitian) {μ : TauCeti.WassersteinSpace 2 (EuclideanSpace ℝ (Fin n))}
    (hμ : μ ∈ frameFiber S) : wassersteinLinearMap A μ ∈ frameFiber (A * S * A) := by
  have hAt : Aᵀ = A := by
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using hA.eq
  rw [mem_frameFiber_iff, wassersteinFrameMap_wassersteinLinearMap, mem_frameFiber_iff.mp hμ, hAt]

private def gaussianWassersteinLaw (S : Matrix (Fin n) (Fin n) ℝ) :
    TauCeti.WassersteinSpace 2 (EuclideanSpace ℝ (Fin n)) :=
  TauCeti.WassersteinSpace.mk (⟨multivariateGaussian 0 S, inferInstance⟩ : ProbabilityMeasure _)
    (hasFiniteMoment_two_multivariateGaussian 0 S)

private lemma gaussianWassersteinLaw_toMeasure (S : Matrix (Fin n) (Fin n) ℝ) :
    ((gaussianWassersteinLaw S).toProbabilityMeasure : Measure (EuclideanSpace ℝ (Fin n))) =
      multivariateGaussian 0 S :=
  (congrArg ProbabilityMeasure.toMeasure (TauCeti.WassersteinSpace.coe_mk _ _)).trans
    (ProbabilityMeasure.coe_mk _ _)

private lemma gaussianWassersteinLaw_mem_frameFiber {S : Matrix (Fin n) (Fin n) ℝ}
    (hS : S.PosSemidef) : gaussianWassersteinLaw S ∈ frameFiber S := by
  rw [mem_frameFiber_iff, wassersteinFrameMap_apply, gaussianWassersteinLaw_toMeasure]
  exact probFrameMatrix_multivariateGaussian_zero hS

/-- For every positive-semidefinite matrix `S`, the frame fiber `frameFiber S` is nonempty. -/
theorem frameFiber_nonempty {S : Matrix (Fin n) (Fin n) ℝ} (hS : S.PosSemidef) :
    (frameFiber S).Nonempty :=
  ⟨gaussianWassersteinLaw S, gaussianWassersteinLaw_mem_frameFiber hS⟩

/-- `probFrameSpace n` is the preimage of the positive-definite cone under `wassersteinFrameMap n`.
-/
theorem probFrameSpace_eq_preimage_posDef (n : ℕ) :
    probFrameSpace n = wassersteinFrameMap n ⁻¹' {S | S.PosDef} := by
  ext μ
  rw [mem_probFrameSpace_iff, mem_preimage, mem_ofPred_eq, wassersteinFrameMap_apply]
  exact (posDef_probFrameMatrix_iff μ.toProbabilityMeasure.prop μ.hasFiniteMoment).symm

/-- `probFrameSpace n` equals the locus where `(wassersteinFrameMap n μ).det > 0`. -/
theorem probFrameSpace_eq_preimage_det_pos (n : ℕ) :
    probFrameSpace n = (fun μ ↦ (wassersteinFrameMap n μ).det) ⁻¹' Set.Ioi 0 := by
  rw [probFrameSpace_eq_preimage_posDef]
  ext μ
  have hpsd := posSemidef_wassersteinFrameMap μ
  simp only [mem_preimage, mem_ofPred_eq, mem_Ioi, hpsd.posDef_iff_det_ne_zero]
  exact ⟨fun hne ↦ lt_of_le_of_ne hpsd.det_nonneg hne.symm, ne_of_gt⟩

/-- `probFrameSpace n` is an open subset of `WassersteinSpace 2 (EuclideanSpace ℝ (Fin n))`. -/
theorem isOpen_probFrameSpace (n : ℕ) : IsOpen (probFrameSpace n) := by
  rw [probFrameSpace_eq_preimage_det_pos]
  exact isOpen_Ioi.preimage continuous_wassersteinFrameMap.matrix_det

/-- Coupling upper bound `Metric.infDist μ (frameFiber T) ^ 2 ≤ tr(S + T - 2 • Ψ)` for any `μ` in
`frameFiber S`, `ν` in `frameFiber T`, and coupling `γ` of `μ` and `ν`. -/
theorem infDist_frameFiber_sq_le {S T : Matrix (Fin n) (Fin n) ℝ}
    {μ ν : TauCeti.WassersteinSpace 2 (EuclideanSpace ℝ (Fin n))}
    (hμ : μ ∈ frameFiber S) (hν : ν ∈ frameFiber T)
    {γ : Measure (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n))}
    (hγ : TauCeti.IsCoupling γ
      (μ.toProbabilityMeasure : Measure (EuclideanSpace ℝ (Fin n)))
      (ν.toProbabilityMeasure : Measure (EuclideanSpace ℝ (Fin n)))) :
    Metric.infDist μ (frameFiber T) ^ 2 ≤
      (S + T - 2 • ProbabilityTheory.crossSecondMomentMatrix γ Prod.fst Prod.snd).trace := by
  have hd_le : Metric.infDist μ (frameFiber T) ^ 2 ≤ dist μ ν ^ 2 :=
    pow_le_pow_left₀ Metric.infDist_nonneg (Metric.infDist_le_dist_of_mem hν) 2
  have hint_le := TauCeti.WassersteinSpace.dist_sq_le_integral hγ
  have hquad := integral_norm_sub_sq_eq_trace_of_isCoupling μ.hasFiniteMoment ν.hasFiniteMoment hγ
  rw [← wassersteinFrameMap_apply μ, mem_frameFiber_iff.mp hμ,
    ← wassersteinFrameMap_apply ν, mem_frameFiber_iff.mp hν] at hquad
  rw [two_nsmul, Matrix.trace_sub, Matrix.trace_add, Matrix.trace_add]
  linarith [hd_le.trans (hint_le.trans_eq hquad)]

private lemma posDef_cfc_sqrt_of_posDef {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.PosDef) :
    (CFC.sqrt A).PosDef :=
  (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg A)).posDef_iff_isUnit.mpr
    (hA.isStrictlyPositive.isUnit_cfcSqrt A)

/-- Exact algebraic completion-of-squares identity for couplings between `frameFiber S` and
`frameFiber (A * S * A)` (`A.PosDef`), isolating uniqueness of `A_# μ`. -/
theorem integral_norm_sub_sq_eq_trace_add_weighted_norm_sq
    {S A : Matrix (Fin n) (Fin n) ℝ} (hA : A.PosDef)
    {μ ν : TauCeti.WassersteinSpace 2 (EuclideanSpace ℝ (Fin n))}
    (hμ : μ ∈ frameFiber S) (hν : ν ∈ frameFiber (A * S * A))
    {γ : Measure (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n))}
    (hγ : TauCeti.IsCoupling γ
      (μ.toProbabilityMeasure : Measure (EuclideanSpace ℝ (Fin n)))
      (ν.toProbabilityMeasure : Measure (EuclideanSpace ℝ (Fin n)))) :
    ∫ z, ‖z.1 - z.2‖ ^ 2 ∂γ =
      (S * (1 - A) ^ 2).trace +
        ∫ z, ‖(CFC.sqrt A).toEuclideanLin z.1 - (CFC.sqrt A)⁻¹.toEuclideanLin z.2‖ ^ 2 ∂γ := by
  have _ : IsProbabilityMeasure γ := hγ.isProbabilityMeasure
  set R := CFC.sqrt A
  have hR_pd : R.PosDef := posDef_cfc_sqrt_of_posDef hA
  let _ : Invertible R := hR_pd.isUnit.invertible
  let _ : Invertible A := hA.isUnit.invertible
  have hRR : R * R = A := CFC.sqrt_mul_sqrt_self A hA.posSemidef.nonneg
  have hRt : Rᵀ = R := by
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using hR_pd.isHermitian.eq
  have hRinv_t : (R⁻¹)ᵀ = R⁻¹ := by
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using hR_pd.inv.isHermitian.eq
  have hRinv_sq : R⁻¹ * R⁻¹ = A⁻¹ := by rw [← hRR, Matrix.mul_inv_rev]
  have hfst : MemLp (Prod.fst : EuclideanSpace ℝ (Fin n) × _ → _) 2 γ :=
    μ.hasFiniteMoment.memLp_id.comp_measurePreserving hγ.measurePreserving_fst
  have hsnd : MemLp (Prod.snd : EuclideanSpace ℝ (Fin n) × _ → _) 2 γ :=
    ν.hasFiniteMoment.memLp_id.comp_measurePreserving hγ.measurePreserving_snd
  obtain ⟨hs1_raw, hs2_raw⟩ :=
    secondMomentMatrix_marginals_of_isCoupling μ.hasFiniteMoment ν.hasFiniteMoment hγ
  have hs1 : ProbabilityTheory.secondMomentMatrix γ Prod.fst = S := by
    rw [hs1_raw, ← wassersteinFrameMap_apply μ, mem_frameFiber_iff.mp hμ]
  have hs2 : ProbabilityTheory.secondMomentMatrix γ Prod.snd = A * S * A := by
    rw [hs2_raw, ← wassersteinFrameMap_apply ν, mem_frameFiber_iff.mp hν]
  have h1 := ProbabilityTheory.integral_norm_mulVec_sub_sq hfst hsnd
    (1 : Matrix (Fin n) (Fin n) ℝ) (1 : Matrix (Fin n) (Fin n) ℝ)
  simp only [Matrix.toLpLin_one, LinearMap.id_apply, Matrix.transpose_one, Matrix.one_mul,
    hs1, hs2] at h1
  have h2 := ProbabilityTheory.integral_norm_mulVec_sub_sq hfst hsnd R R⁻¹
  rw [hs1, hs2, hRt, hRR, hRinv_t, hRinv_sq, Matrix.mul_inv_of_invertible, Matrix.one_mul] at h2
  have hASA_inv : A⁻¹ * (A * S * A) = S * A := by
    calc A⁻¹ * (A * S * A) = (A⁻¹ * A) * S * A := by simp only [Matrix.mul_assoc]
      _ = S * A := by rw [Matrix.inv_mul_of_invertible, Matrix.one_mul]
  rw [hASA_inv, Matrix.trace_mul_comm S A] at h2
  have htr1 : (S * (1 - A) ^ 2).trace =
      S.trace - 2 * (A * S).trace + (A * S * A).trace := by
    have hexp : S * (1 - A) ^ 2 = S - S * A - S * A + S * (A * A) := by
      simp only [sq, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, Matrix.one_mul]; abel
    rw [hexp, Matrix.trace_add, Matrix.trace_sub, Matrix.trace_sub, Matrix.trace_mul_comm S A,
      Matrix.trace_mul_comm S (A * A), Matrix.mul_assoc A A S,
      Matrix.trace_mul_comm A (A * S)]; ring
  rw [h1, h2, htr1]; ring

/-- For `μ ∈ frameFiber S` and `ν ∈ frameFiber (A * S * A)` (`A.PosDef`),
`(S * (1 - A) ^ 2).trace ≤ dist μ ν ^ 2`. -/
theorem trace_mul_one_sub_sq_le_dist_sq_of_mem_frameFiber {S A : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.PosDef) {μ ν : TauCeti.WassersteinSpace 2 (EuclideanSpace ℝ (Fin n))}
    (hμ : μ ∈ frameFiber S) (hν : ν ∈ frameFiber (A * S * A)) :
    (S * (1 - A) ^ 2).trace ≤ dist μ ν ^ 2 := by
  obtain ⟨γ, hγ⟩ := TauCeti.exists_isOptimalCoupling_edist_rpow
    (μ.toProbabilityMeasure : Measure (EuclideanSpace ℝ (Fin n)))
    (ν.toProbabilityMeasure : Measure (EuclideanSpace ℝ (Fin n))) (2 : ℝ≥0∞).toReal
  have hdist := TauCeti.WassersteinSpace.dist_sq_eq_integral (ν₀ := μ) (ν₁ := ν)
    (by simpa only [ENNReal.toReal_ofNat] using hγ)
  have hid := integral_norm_sub_sq_eq_trace_add_weighted_norm_sq hA hμ hν hγ.toIsCoupling
  have hnn : 0 ≤ ∫ z, ‖(CFC.sqrt A).toEuclideanLin z.1 -
      (CFC.sqrt A)⁻¹.toEuclideanLin z.2‖ ^ 2 ∂γ := integral_nonneg fun _ ↦ sq_nonneg _
  linarith

/-- Squared Wasserstein distance `dist μ (wassersteinLinearMap A μ) ^ 2 = (S * (1 - A) ^ 2).trace`
for `μ ∈ frameFiber S` and positive-definite `A`. -/
theorem dist_wassersteinLinearMap_sq {S A : Matrix (Fin n) (Fin n) ℝ} (hA : A.PosDef)
    {μ : TauCeti.WassersteinSpace 2 (EuclideanSpace ℝ (Fin n))} (hμ : μ ∈ frameFiber S) :
    dist μ (wassersteinLinearMap A μ) ^ 2 = (S * (1 - A) ^ 2).trace := by
  refine le_antisymm ?_
    (trace_mul_one_sub_sq_le_dist_sq_of_mem_frameFiber hA hμ
      (wassersteinLinearMap_mem_frameFiber hA.isHermitian hμ))
  set R := CFC.sqrt A
  let _ : Invertible R := (posDef_cfc_sqrt_of_posDef hA).isUnit.invertible
  have hRR : R * R = A := CFC.sqrt_mul_sqrt_self A hA.posSemidef.nonneg
  have hmeasA : Measurable (A.toEuclideanLin : EuclideanSpace ℝ (Fin n) → _) :=
    A.toEuclideanLin.toContinuousLinearMap.continuous.measurable
  have hcoup : TauCeti.IsCoupling
      (TauCeti.graphPlan A.toEuclideanLin (μ.toProbabilityMeasure : Measure _))
      (μ.toProbabilityMeasure : Measure _)
      ((wassersteinLinearMap A μ).toProbabilityMeasure : Measure _) := by
    rw [wassersteinLinearMap_toMeasure]
    exact TauCeti.isCoupling_graphPlan_map hmeasA.aemeasurable
  have hle := TauCeti.WassersteinSpace.dist_sq_le_integral
    (ν₀ := μ) (ν₁ := wassersteinLinearMap A μ) hcoup
  have hid := integral_norm_sub_sq_eq_trace_add_weighted_norm_sq hA hμ
    (wassersteinLinearMap_mem_frameFiber hA.isHermitian hμ) hcoup
  have hzero : ∫ z, ‖R.toEuclideanLin z.1 - R⁻¹.toEuclideanLin z.2‖ ^ 2
      ∂TauCeti.graphPlan A.toEuclideanLin
        (μ.toProbabilityMeasure : Measure (EuclideanSpace ℝ (Fin n))) = 0 := by
    rw [TauCeti.graphPlan_def, integral_map (measurable_id'.prodMk hmeasA).aemeasurable
      (by fun_prop : Continuous _).aestronglyMeasurable]
    have hpt (x : EuclideanSpace ℝ (Fin n)) :
        R.toEuclideanLin x - R⁻¹.toEuclideanLin (A.toEuclideanLin x) = 0 := by
      have hRA : R⁻¹ * A = R := by
        rw [← hRR, ← Matrix.mul_assoc, Matrix.inv_mul_of_invertible, Matrix.one_mul]
      rw [← LinearMap.comp_apply, ← Matrix.toLpLin_mul_same, hRA, sub_self]
    simp [hpt]
  linarith

/-- Uniqueness of the distance minimizer in `frameFiber (A * S * A)`: for `μ ∈ frameFiber S` and
`ν ∈ frameFiber (A * S * A)` (`A.PosDef`), `dist μ ν = dist μ (wassersteinLinearMap A μ)` if and
only if `ν = wassersteinLinearMap A μ`. -/
theorem dist_eq_dist_wassersteinLinearMap_iff {S A : Matrix (Fin n) (Fin n) ℝ} (hA : A.PosDef)
    {μ ν : TauCeti.WassersteinSpace 2 (EuclideanSpace ℝ (Fin n))}
    (hμ : μ ∈ frameFiber S) (hν : ν ∈ frameFiber (A * S * A)) :
    dist μ ν = dist μ (wassersteinLinearMap A μ) ↔ ν = wassersteinLinearMap A μ := by
  refine ⟨fun heq ↦ ?_, fun h ↦ h ▸ rfl⟩
  obtain ⟨γ, hγ⟩ := TauCeti.exists_isOptimalCoupling_edist_rpow
    (μ.toProbabilityMeasure : Measure (EuclideanSpace ℝ (Fin n)))
    (ν.toProbabilityMeasure : Measure (EuclideanSpace ℝ (Fin n))) (2 : ℝ≥0∞).toReal
  have hγ_coup := hγ.toIsCoupling
  have _ : IsProbabilityMeasure γ := hγ_coup.isProbabilityMeasure
  have hdist := TauCeti.WassersteinSpace.dist_sq_eq_integral (ν₀ := μ) (ν₁ := ν)
    (by simpa only [ENNReal.toReal_ofNat] using hγ)
  have hid := integral_norm_sub_sq_eq_trace_add_weighted_norm_sq hA hμ hν hγ_coup
  have hd_sq : dist μ ν ^ 2 = (S * (1 - A) ^ 2).trace := by
    rw [heq, dist_wassersteinLinearMap_sq hA hμ]
  set R := CFC.sqrt A
  let _ : Invertible R := (posDef_cfc_sqrt_of_posDef hA).isUnit.invertible
  have hRR : R * R = A := CFC.sqrt_mul_sqrt_self A hA.posSemidef.nonneg
  have hfst : MemLp (Prod.fst : EuclideanSpace ℝ (Fin n) × _ → _) 2 γ :=
    μ.hasFiniteMoment.memLp_id.comp_measurePreserving hγ_coup.measurePreserving_fst
  have hsnd : MemLp (Prod.snd : EuclideanSpace ℝ (Fin n) × _ → _) 2 γ :=
    ν.hasFiniteMoment.memLp_id.comp_measurePreserving hγ_coup.measurePreserving_snd
  have hint_w : Integrable (fun z : EuclideanSpace ℝ (Fin n) × _ ↦
      ‖R.toEuclideanLin z.1 - R⁻¹.toEuclideanLin z.2‖ ^ 2) γ :=
    ((R.toEuclideanLin.toContinuousLinearMap.comp_memLp' hfst).sub
      (R⁻¹.toEuclideanLin.toContinuousLinearMap.comp_memLp' hsnd)).norm.integrable_sq
  have h0_int : ∫ z, ‖R.toEuclideanLin z.1 - R⁻¹.toEuclideanLin z.2‖ ^ 2 ∂γ = 0 := by linarith
  have hae : (Prod.snd : EuclideanSpace ℝ (Fin n) × _ → _) =ᵐ[γ]
      fun z ↦ A.toEuclideanLin z.1 := by
    filter_upwards [(integral_eq_zero_iff_of_nonneg (fun _ ↦ sq_nonneg _) hint_w).mp h0_int]
      with z hz
    have hsub0 : R.toEuclideanLin z.1 = R⁻¹.toEuclideanLin z.2 :=
      sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hz))
    have happ := congrArg R.toEuclideanLin hsub0
    rw [← LinearMap.comp_apply, ← LinearMap.comp_apply, ← Matrix.toLpLin_mul_same,
      ← Matrix.toLpLin_mul_same, hRR, Matrix.mul_inv_of_invertible, Matrix.toLpLin_one,
      LinearMap.id_apply] at happ
    exact happ.symm
  have hmeasA : Measurable (A.toEuclideanLin : EuclideanSpace ℝ (Fin n) → _) :=
    A.toEuclideanLin.toContinuousLinearMap.continuous.measurable
  apply TauCeti.WassersteinSpace.ext
  apply ProbabilityMeasure.toMeasure_injective
  rw [wassersteinLinearMap_toMeasure]
  calc (ν.toProbabilityMeasure : Measure _)
      = γ.map Prod.snd := hγ_coup.measurePreserving_snd.map_eq.symm
    _ = γ.map (A.toEuclideanLin ∘ Prod.fst) := Measure.map_congr hae
    _ = (γ.map Prod.fst).map A.toEuclideanLin := (Measure.map_map hmeasA measurable_fst).symm
    _ = (μ.toProbabilityMeasure : Measure _).map A.toEuclideanLin := by
        rw [hγ_coup.measurePreserving_fst.map_eq]

/-- Pushforward by `Matrix.optimalPushMatrix S T` maps `frameFiber S` into `frameFiber T` for
`S.PosDef` and `T.PosSemidef`. -/
theorem wassersteinLinearMap_optimalPushMatrix_mem {S T : Matrix (Fin n) (Fin n) ℝ}
    (hS : S.PosDef) (hT : T.PosSemidef)
    {μ : TauCeti.WassersteinSpace 2 (EuclideanSpace ℝ (Fin n))} (hμ : μ ∈ frameFiber S) :
    wassersteinLinearMap (Matrix.optimalPushMatrix S T) μ ∈ frameFiber T := by
  have hmem := wassersteinLinearMap_mem_frameFiber (Matrix.isHermitian_optimalPushMatrix S T) hμ
  rwa [Matrix.optimalPushMatrix_mul_mul_self hS hT] at hmem

/-- Optimal pushforward homeomorphism `frameFiber S ≃ₜ frameFiber T` between any two
positive-definite frame fibers, given by `wassersteinLinearMap (Matrix.optimalPushMatrix S T)` with
inverse `wassersteinLinearMap (Matrix.optimalPushMatrix T S)`. -/
def frameFiberOptimalHomeomorph {S T : Matrix (Fin n) (Fin n) ℝ} (hS : S.PosDef) (hT : T.PosDef) :
    frameFiber S ≃ₜ frameFiber T where
  toFun μ := ⟨wassersteinLinearMap (Matrix.optimalPushMatrix S T) μ.1,
    wassersteinLinearMap_optimalPushMatrix_mem hS hT.posSemidef μ.2⟩
  invFun ν := ⟨wassersteinLinearMap (Matrix.optimalPushMatrix T S) ν.1,
    wassersteinLinearMap_optimalPushMatrix_mem hT hS.posSemidef ν.2⟩
  left_inv μ := Subtype.ext <| by
    dsimp only
    rw [← wassersteinLinearMap_mul, Matrix.optimalPushMatrix_mul_optimalPushMatrix hS hT,
      wassersteinLinearMap_one]
  right_inv ν := Subtype.ext <| by
    dsimp only
    rw [← wassersteinLinearMap_mul, Matrix.optimalPushMatrix_mul_optimalPushMatrix hT hS,
      wassersteinLinearMap_one]
  continuous_toFun :=
    Continuous.subtype_mk
      ((continuous_wassersteinLinearMap (Matrix.optimalPushMatrix S T)).comp
        continuous_subtype_val)
      fun μ ↦ wassersteinLinearMap_optimalPushMatrix_mem hS hT.posSemidef μ.2
  continuous_invFun :=
    Continuous.subtype_mk
      ((continuous_wassersteinLinearMap (Matrix.optimalPushMatrix T S)).comp
        continuous_subtype_val)
      fun ν ↦ wassersteinLinearMap_optimalPushMatrix_mem hT hS.posSemidef ν.2

@[simp, grind =]
theorem frameFiberOptimalHomeomorph_apply {S T : Matrix (Fin n) (Fin n) ℝ} (hS : S.PosDef)
    (hT : T.PosDef) (μ : frameFiber S) :
    (frameFiberOptimalHomeomorph hS hT μ).1 =
      wassersteinLinearMap (Matrix.optimalPushMatrix S T) μ.1 := rfl

@[simp, grind =]
theorem frameFiberOptimalHomeomorph_symm_apply {S T : Matrix (Fin n) (Fin n) ℝ} (hS : S.PosDef)
    (hT : T.PosDef) (ν : frameFiber T) :
    ((frameFiberOptimalHomeomorph hS hT).symm ν).1 =
      wassersteinLinearMap (Matrix.optimalPushMatrix T S) ν.1 := rfl

/-- Universal optimal linear pushforward between positive-definite frame fibers: for every
`μ ∈ frameFiber S`, `wassersteinLinearMap (Matrix.optimalPushMatrix S T) μ` is the unique element
`ν ∈ frameFiber T` achieving `dist μ ν = Metric.infDist μ (frameFiber T) = frameBuresDist S T`. -/
theorem dist_optimalPushMatrix_and_unique_minimizer {S T : Matrix (Fin n) (Fin n) ℝ}
    (hS : S.PosDef) (hT : T.PosDef)
    {μ : TauCeti.WassersteinSpace 2 (EuclideanSpace ℝ (Fin n))} (hμ : μ ∈ frameFiber S) :
    dist μ (wassersteinLinearMap (Matrix.optimalPushMatrix S T) μ) = Matrix.frameBuresDist S T ∧
    Metric.infDist μ (frameFiber T) = Matrix.frameBuresDist S T ∧
    ∃! ν, ν ∈ frameFiber T ∧ dist μ ν = Metric.infDist μ (frameFiber T) := by
  set A := Matrix.optimalPushMatrix S T
  have hA : A.PosDef := Matrix.posDef_optimalPushMatrix hS hT
  have hASA : A * S * A = T := Matrix.optimalPushMatrix_mul_mul_self hS hT.posSemidef
  have hdist_sq : dist μ (wassersteinLinearMap A μ) ^ 2 = Matrix.frameBuresDist S T ^ 2 := by
    rw [dist_wassersteinLinearMap_sq hA hμ, Matrix.frameBuresDist_sq_eq_trace_one_sub_sq hS hT]
  have hdist : dist μ (wassersteinLinearMap A μ) = Matrix.frameBuresDist S T :=
    (sq_eq_sq₀ dist_nonneg (Matrix.frameBuresDist_nonneg hS.posSemidef hT.posSemidef)).mp hdist_sq
  have hmem : wassersteinLinearMap A μ ∈ frameFiber T := by
    rw [← hASA]; exact wassersteinLinearMap_mem_frameFiber hA.isHermitian hμ
  have hinf : Metric.infDist μ (frameFiber T) = dist μ (wassersteinLinearMap A μ) := by
    refine le_antisymm (Metric.infDist_le_dist_of_mem hmem)
      ((Metric.le_infDist ⟨_, hmem⟩).mpr fun ν hν ↦ ?_)
    refine (sq_le_sq₀ dist_nonneg dist_nonneg).mp ?_
    rw [dist_wassersteinLinearMap_sq hA hμ]
    exact trace_mul_one_sub_sq_le_dist_sq_of_mem_frameFiber hA hμ (hASA.symm ▸ hν)
  refine ⟨hdist, hinf.trans hdist, wassersteinLinearMap A μ, ⟨hmem, hinf.symm⟩, ?_⟩
  rintro ν ⟨hν, hd⟩
  rw [hinf] at hd
  exact (dist_eq_dist_wassersteinLinearMap_iff hA hμ (hASA.symm ▸ hν)).mp hd

/-- Inverse pushforward `wassersteinLinearMap A⁻¹` maps `frameFiber (A * S * A)` back into
`frameFiber S` for `S.PosDef` and `A.PosDef`. -/
theorem wassersteinLinearMap_inv_mem_frameFiber {S A : Matrix (Fin n) (Fin n) ℝ}
    (hS : S.PosDef) (hA : A.PosDef)
    {ν : TauCeti.WassersteinSpace 2 (EuclideanSpace ℝ (Fin n))}
    (hν : ν ∈ frameFiber (A * S * A)) :
    wassersteinLinearMap A⁻¹ ν ∈ frameFiber S := by
  have hASA : (A * S * A).PosDef :=
    Matrix.congruenceMap_of_isHermitian S hA.isHermitian ▸
      Matrix.posDef_congruenceMap hS hA.isUnit
  have hinv_eq : A⁻¹ = Matrix.optimalPushMatrix (A * S * A) S := by
    rw [← Matrix.optimalPushMatrix_inv hASA hS,
      Matrix.optimalPushMatrix_mul_self_mul_of_posDef hS hA.posSemidef]
  rw [hinv_eq]
  exact wassersteinLinearMap_optimalPushMatrix_mem hASA hS.posSemidef hν

/-- For positive-definite `S` and `A`, linear pushforward `wassersteinLinearMap A` defines a
homeomorphism `frameFiber S ≃ₜ frameFiber (A * S * A)` with inverse `wassersteinLinearMap A⁻¹`. -/
def frameFiberHomeomorph {S A : Matrix (Fin n) (Fin n) ℝ} (hS : S.PosDef) (hA : A.PosDef) :
    frameFiber S ≃ₜ frameFiber (A * S * A) where
  toFun μ := ⟨wassersteinLinearMap A μ.1, wassersteinLinearMap_mem_frameFiber hA.isHermitian μ.2⟩
  invFun ν := ⟨wassersteinLinearMap A⁻¹ ν.1, wassersteinLinearMap_inv_mem_frameFiber hS hA ν.2⟩
  left_inv μ := Subtype.ext <| by
    let _ : Invertible A := hA.isUnit.invertible
    dsimp only
    rw [← wassersteinLinearMap_mul, Matrix.inv_mul_of_invertible, wassersteinLinearMap_one]
  right_inv ν := Subtype.ext <| by
    let _ : Invertible A := hA.isUnit.invertible
    dsimp only
    rw [← wassersteinLinearMap_mul, Matrix.mul_inv_of_invertible, wassersteinLinearMap_one]
  continuous_toFun :=
    Continuous.subtype_mk ((continuous_wassersteinLinearMap A).comp continuous_subtype_val)
      fun μ ↦ wassersteinLinearMap_mem_frameFiber hA.isHermitian μ.2
  continuous_invFun :=
    Continuous.subtype_mk ((continuous_wassersteinLinearMap A⁻¹).comp continuous_subtype_val)
      fun ν ↦ wassersteinLinearMap_inv_mem_frameFiber hS hA ν.2

@[simp, grind =]
theorem frameFiberHomeomorph_apply {S A : Matrix (Fin n) (Fin n) ℝ} (hS : S.PosDef) (hA : A.PosDef)
    (μ : frameFiber S) : (frameFiberHomeomorph hS hA μ).1 = wassersteinLinearMap A μ.1 := rfl

@[simp, grind =]
theorem frameFiberHomeomorph_symm_apply {S A : Matrix (Fin n) (Fin n) ℝ} (hS : S.PosDef)
    (hA : A.PosDef) (ν : frameFiber (A * S * A)) :
    ((frameFiberHomeomorph hS hA).symm ν).1 = wassersteinLinearMap A⁻¹ ν.1 := rfl

/-- Squared distance identity `dist μ (A_# μ) ^ 2 = tr(S (1 - A)^2)` for `frameFiberHomeomorph`. -/
theorem dist_frameFiberHomeomorph_sq {S A : Matrix (Fin n) (Fin n) ℝ} (hS : S.PosDef)
    (hA : A.PosDef) (μ : frameFiber S) :
    dist μ.1 (frameFiberHomeomorph hS hA μ).1 ^ 2 = (S * (1 - A) ^ 2).trace :=
  dist_wassersteinLinearMap_sq hA μ.2

/-- Exact fiber infimum distance `Metric.infDist μ (frameFiber (A * S * A))` equals
`dist μ (wassersteinLinearMap A μ)` for `μ ∈ frameFiber S` (`S.PosDef`, `A.PosDef`). -/
theorem infDist_frameFiber_mul_self_eq {S A : Matrix (Fin n) (Fin n) ℝ} (hS : S.PosDef)
    (hA : A.PosDef) {μ : TauCeti.WassersteinSpace 2 (EuclideanSpace ℝ (Fin n))}
    (hμ : μ ∈ frameFiber S) :
    Metric.infDist μ (frameFiber (A * S * A)) = dist μ (wassersteinLinearMap A μ) ∧
      Metric.infDist μ (frameFiber (A * S * A)) ^ 2 = (S * (1 - A) ^ 2).trace := by
  have hASA : (A * S * A).PosDef :=
    Matrix.congruenceMap_of_isHermitian S hA.isHermitian ▸ Matrix.posDef_congruenceMap hS hA.isUnit
  have hopt := dist_optimalPushMatrix_and_unique_minimizer hS hASA hμ
  rw [Matrix.optimalPushMatrix_mul_self_mul_of_posDef hS hA.posSemidef] at hopt
  have hinf : Metric.infDist μ (frameFiber (A * S * A)) = dist μ (wassersteinLinearMap A μ) :=
    hopt.2.1.trans hopt.1.symm
  exact ⟨hinf, hinf ▸ dist_wassersteinLinearMap_sq hA hμ⟩

/-- Strict uniqueness inequality `dist μ (frameFiberHomeomorph hS hA μ).1 < dist μ ν` for every
`ν ∈ frameFiber (A * S * A)` distinct from `(frameFiberHomeomorph hS hA μ).1`. -/
theorem dist_frameFiberHomeomorph_lt_of_ne {S A : Matrix (Fin n) (Fin n) ℝ} (hS : S.PosDef)
    (hA : A.PosDef) (μ : frameFiber S)
    {ν : TauCeti.WassersteinSpace 2 (EuclideanSpace ℝ (Fin n))}
    (hν : ν ∈ frameFiber (A * S * A)) (hne : ν ≠ (frameFiberHomeomorph hS hA μ).1) :
    dist μ.1 (frameFiberHomeomorph hS hA μ).1 < dist μ.1 ν := by
  have hle : dist μ.1 (frameFiberHomeomorph hS hA μ).1 ≤ dist μ.1 ν := by
    rw [frameFiberHomeomorph_apply, ← (infDist_frameFiber_mul_self_eq hS hA μ.2).1]
    exact Metric.infDist_le_dist_of_mem hν
  exact lt_of_le_of_ne hle fun heq ↦
    hne ((dist_eq_dist_wassersteinLinearMap_iff hA μ.2 hν).mp heq.symm)

/-- Set-to-set Wasserstein distance `W_2(P_S, P_T)` between two frame fibers in `P_2(ℝ^n)`. -/
def frameFiberDist (S T : Matrix (Fin n) (Fin n) ℝ) : ℝ :=
  sInf {d : ℝ | ∃ μ ∈ frameFiber S, ∃ ν ∈ frameFiber T, d = dist μ ν}

/-- Definitional expansion of `MeasureTheory.frameFiberDist`. -/
theorem frameFiberDist_def (S T : Matrix (Fin n) (Fin n) ℝ) :
    frameFiberDist S T = sInf {d : ℝ | ∃ μ ∈ frameFiber S, ∃ ν ∈ frameFiber T, d = dist μ ν} :=
  rfl

/-- For arbitrary positive-semidefinite matrices `S` and `T` (including singular matrices),
`frameFiberDist S T = Matrix.frameBuresDist S T`. -/
theorem frameFiberDist_eq_frameBuresDist {S T : Matrix (Fin n) (Fin n) ℝ}
    (hS : S.PosSemidef) (hT : T.PosSemidef) :
    frameFiberDist S T = Matrix.frameBuresDist S T := by
  rw [frameFiberDist_def]
  refine IsLeast.csInf_eq ⟨?_, ?_⟩
  · refine ⟨gaussianWassersteinLaw S, gaussianWassersteinLaw_mem_frameFiber hS,
      gaussianWassersteinLaw T, gaussianWassersteinLaw_mem_frameFiber hT, ?_⟩
    rw [TauCeti.WassersteinSpace.dist_def, gaussianWassersteinLaw_toMeasure,
      gaussianWassersteinLaw_toMeasure, wassersteinEDist_multivariateGaussian_zero_toReal hS hT]
  · rintro d ⟨μ, hμ, ν, hν, rfl⟩
    rw [TauCeti.WassersteinSpace.dist_def, ← mem_frameFiber_iff.mp hμ,
      ← mem_frameFiber_iff.mp hν, wassersteinFrameMap_apply, wassersteinFrameMap_apply]
    exact frameBuresDist_probFrameMatrix_le μ.hasFiniteMoment ν.hasFiniteMoment

/-- For positive-definite `S` and `T` and any `μ ∈ frameFiber S`, `Metric.infDist μ (frameFiber T)`
equals `frameFiberDist S T` (independent of the choice of `μ ∈ frameFiber S`). -/
theorem infDist_frameFiber_eq_frameFiberDist {S T : Matrix (Fin n) (Fin n) ℝ}
    (hS : S.PosDef) (hT : T.PosDef)
    {μ : TauCeti.WassersteinSpace 2 (EuclideanSpace ℝ (Fin n))} (hμ : μ ∈ frameFiber S) :
    Metric.infDist μ (frameFiber T) = frameFiberDist S T := by
  rw [(dist_optimalPushMatrix_and_unique_minimizer hS hT hμ).2.1,
    frameFiberDist_eq_frameBuresDist hS.posSemidef hT.posSemidef]

open scoped _root_.Matrix.Norms.Frobenius in
/-- Frobenius-norm upper bound `frameFiberDist S T ≤ ‖CFC.sqrt S - CFC.sqrt T‖` on
positive-semidefinite matrices. -/
theorem frameFiberDist_le_frobenius_sqrt_sub {S T : Matrix (Fin n) (Fin n) ℝ}
    (hS : S.PosSemidef) (hT : T.PosSemidef) :
    frameFiberDist S T ≤ ‖CFC.sqrt S - CFC.sqrt T‖ := by
  rw [frameFiberDist_eq_frameBuresDist hS hT]
  exact Matrix.frameBuresDist_le_frobenius_sqrt_sub hS hT

open scoped _root_.Matrix.Norms.L2Operator in
/-- Commuting `ℓ²` operator-norm lower bound `‖CFC.sqrt S - CFC.sqrt T‖ ≤ frameFiberDist S T` on
commuting positive-semidefinite matrices. -/
theorem l2_opNorm_sqrt_sub_le_frameFiberDist_of_commute {S T : Matrix (Fin n) (Fin n) ℝ}
    (hS : S.PosSemidef) (hT : T.PosSemidef) (hcomm : Commute S T) :
    ‖CFC.sqrt S - CFC.sqrt T‖ ≤ frameFiberDist S T := by
  rw [frameFiberDist_eq_frameBuresDist hS hT]
  exact Matrix.l2_opNorm_sqrt_sub_le_frameBuresDist_of_commute hS hT hcomm

end FibersAndHomeomorphism

end MeasureTheory

end Papers.arxiv_2501_02602

end

end
