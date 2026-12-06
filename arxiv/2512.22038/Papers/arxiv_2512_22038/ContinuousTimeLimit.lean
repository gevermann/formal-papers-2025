module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Wataru Nozawa, "Mean-Field Analysis and Optimal
   Control of a Dynamic Rating and Matchmaking System", arXiv:2512.22038v1,
   https://arxiv.org/abs/2512.22038. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4 (licensed under Apache-2.0); no endorsement by
   the original authors is implied. See README.md.
-/

public import PaperLib.Probability.StochasticPartialDifferentialEquation.DiscreteOrnsteinUhlenbeck
public import Mathlib.Probability.CondVar
public import TauCeti.Probability.Distributions.Gaussian.Conditional.Basic
public import TauCeti.Probability.Distributions.Gaussian.Density

import Mathlib.MeasureTheory.Measure.CharacteristicFunction.TaylorExpansion
import Mathlib.Probability.Distributions.Gaussian.Fernique
import TauCeti.Analysis.Matrix.L2OpNorm
import TauCeti.Probability.Distributions.Gaussian.LowDimension

/-!
# Continuous-Time Diffusion Limit and Exact Gaussian Closure

Formalization of Appendix A.2 of Wataru Nozawa (`arXiv:2512.22038v1`),
"Mean-Field Analysis and Optimal Control of a Dynamic Rating and Matchmaking System".

## Main declarations (`Papers.arxiv_2512_22038.MeanFieldRating`)

* `bivariateBaseCov`, `shadowOpponentBaseMeasure`, `ctCondVarValue`,
  `condDistrib_ctOpponentDiff_ae`, `variance_condDistrib_ctOpponentDiff_ae`,
  `condVar_ctOpponentDiff_ae`: shadow-opponent conditional variance (Eq. (29)).
* `ouRatingDrift`, `ouRatingDiff`, `ouMean`, `ouCov`, `ouTransitionMeasure`,
  `bivariateGaussianDensity`, `fokkerPlanckRhs`, `hasDerivAt_bivariateGaussianDensity_ou`:
  OU semigroup and Fokker–Planck PDE (Eqs. (27), (30)).
* `ouStationaryCov`, `eq_ouStationaryCov_of_generalLyapunovMap_eq`,
  `fokkerPlanckRhs_stationary_eq_zero`,
  `eq_multivariateGaussian_ouStationaryCov_of_stationary`: stationary closure and uniqueness.
* `existsUnique_selfConsistent_ouStationaryCov_iff`, `unique_selfConsistent_ouStationaryCov`,
  `not_exists_selfConsistent_ouStationaryCov_witness`, `ouStationaryCov_condVar_eq`: threshold
  `κ * (1 - η ^ 2) < 2`, witness at `κ = 2, η = 0`, and Schur variance.

## Source correspondence (`main_1225.tex`, Appendix A.2)

* Eqs. (27), (30): `ouRatingDrift`, `ouRatingDiff`,
  `ouTransitionMeasure`, `fokkerPlanckRhs`.
* Eq. (28), Lemma A.1, Eq. (29):
  `ctRatingDiffSq_eq_kappa_sq_add_condVar`, `condDistrib_ctOpponentDiff_ae`,
  `variance_condDistrib_ctOpponentDiff_ae`, `condVar_ctOpponentDiff_ae`.
* Proposition A.2: `ouTransitionMeasure_multivariateGaussian`,
  `hasDerivAt_bivariateGaussianDensity_ou`, `ouStationaryCov_posDef`,
  `eq_ouStationaryCov_of_generalLyapunovMap_eq`, `fokkerPlanckRhs_stationary_eq_zero`,
  `eq_multivariateGaussian_ouStationaryCov_of_stationary`.

## Formalization Notes

* In `main_1225.tex` (line 1151), stationary conditional rating variance is stated as
  `σ_X ^ 2 / (2 * κ)`; for `θ > 0` and `s₀₀ > 0`, the exact Schur complement equals
  `σ_X ^ 2 / (2 * κ) + θ * κ / (θ + κ) ^ 2 * s₀₀ > σ_X ^ 2 / (2 * κ)`
  (`ouStationaryCov_condVar_eq`, `ouStationaryCov_condVar_gt`).
* Coupling Eq. (28) with Eq. (29) (`s₀₀ = 1`) admits a
  self-consistent positive-definite solution iff `κ * (1 - η ^ 2) < 2`
  (`existsUnique_selfConsistent_ouStationaryCov_iff`), failing at `κ = 2, η = 0`
  (`not_exists_selfConsistent_ouStationaryCov_witness`).
-/

public section

open Filter MeasureTheory ProbabilityTheory Real
open scoped Matrix NNReal RealInnerProductSpace Topology

namespace Papers.arxiv_2512_22038.MeanFieldRating

/-! ### 1. Shadow-Opponent Coupling and State-Independent Conditional Variance -/

section ShadowOpponent

/-- Base covariance matrix of `(ρ, X)` with unit skill variance and rating variance `σ ^ 2`. -/
def bivariateBaseCov (r σ : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦ match i, j with
    | 0, 0 => 1 | 0, 1 => r * σ | 1, 0 => r * σ | 1, 1 => σ ^ 2

/-- Positive semidefiniteness of `bivariateBaseCov r σ` for `r ∈ [-1, 1]`. -/
theorem bivariateBaseCov_posSemidef {r : ℝ} (hr : r ∈ Set.Icc (-1 : ℝ) 1) (σ : ℝ) :
    (bivariateBaseCov r σ).PosSemidef := by
  refine Matrix.posSemidef_iff_dotProduct_mulVec.mpr ⟨by ext i j; fin_cases i <;> fin_cases j <;>
    simp [bivariateBaseCov], fun v ↦ ?_⟩
  have hr2 : r ^ 2 ≤ 1 := by nlinarith [hr.1, hr.2]
  rw [star_trivial, show v ⬝ᵥ (bivariateBaseCov r σ *ᵥ v) =
      (v 0 + r * σ * v 1) ^ 2 + (1 - r ^ 2) * (σ * v 1) ^ 2 by
    simp [dotProduct, Matrix.mulVec, Fin.sum_univ_two, bivariateBaseCov]; ring]
  exact add_nonneg (sq_nonneg _) (mul_nonneg (sub_nonneg.mpr hr2) (sq_nonneg _))

/-- Ambient product probability measure for `(ρ, X) ~ N(0, S_base)` and noises `Z, ζ`. -/
noncomputable def shadowOpponentBaseMeasure (r σ : ℝ) :
    Measure (EuclideanSpace ℝ (Fin 2) × ℝ × ℝ) :=
  (multivariateGaussian 0 (bivariateBaseCov r σ)).prod
    ((gaussianReal 0 (NNReal.mk (σ ^ 2) (sq_nonneg σ))).prod (gaussianReal 0 1))

noncomputable instance instIsProbabilityMeasureShadowOpponentBaseMeasure (r σ : ℝ) :
    IsProbabilityMeasure (shadowOpponentBaseMeasure r σ) := by
  rw [shadowOpponentBaseMeasure]; infer_instance
noncomputable instance instIsGaussianShadowOpponentBaseMeasure (r σ : ℝ) :
    IsGaussian (shadowOpponentBaseMeasure r σ) := by rw [shadowOpponentBaseMeasure]; infer_instance

/-- Agent latent skill `ρ`. -/
def ctSkill (ω : EuclideanSpace ℝ (Fin 2) × ℝ × ℝ) : ℝ := ω.1 0
/-- Agent observable rating `X`. -/
def ctRating (ω : EuclideanSpace ℝ (Fin 2) × ℝ × ℝ) : ℝ := ω.1 1
/-- Independent matching noise `Z ~ N(0, σ ^ 2)`. -/
def ctMatchNoise (ω : EuclideanSpace ℝ (Fin 2) × ℝ × ℝ) : ℝ := ω.2.1
/-- Independent opponent-skill noise `ζ ~ N(0, 1)`. -/
def ctSkillNoise (ω : EuclideanSpace ℝ (Fin 2) × ℝ × ℝ) : ℝ := ω.2.2
/-- Shadow opponent's rating `X' = η * X + √(1 - η ^ 2) * Z`. -/
noncomputable def ctOpponentRating (η : ℝ) (ω : EuclideanSpace ℝ (Fin 2) × ℝ × ℝ) : ℝ :=
  η * ctRating ω + Real.sqrt (1 - η ^ 2) * ctMatchNoise ω
/-- Shadow opponent's latent skill `ρ' = (r / σ) * X' + √(1 - r ^ 2) * ζ`. -/
noncomputable def ctOpponentSkill (r σ η : ℝ) (ω : EuclideanSpace ℝ (Fin 2) × ℝ × ℝ) : ℝ :=
  (r / σ) * ctOpponentRating η ω + Real.sqrt (1 - r ^ 2) * ctSkillNoise ω

@[fun_prop] lemma measurable_ctRating : Measurable ctRating := by
  change Measurable fun ω : EuclideanSpace ℝ (Fin 2) × ℝ × ℝ ↦
    (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)) ω.1; fun_prop
@[fun_prop] lemma measurable_ctMatchNoise : Measurable ctMatchNoise :=
  measurable_fst.comp measurable_snd
@[fun_prop] lemma measurable_ctSkillNoise : Measurable ctSkillNoise :=
  measurable_snd.comp measurable_snd
@[fun_prop] lemma measurable_ctOpponentRating (η : ℝ) : Measurable (ctOpponentRating η) := by
  unfold ctOpponentRating; fun_prop
@[fun_prop] lemma measurable_ctOpponentSkill (r σ η : ℝ) :
    Measurable (ctOpponentSkill r σ η) := by unfold ctOpponentSkill; fun_prop

/-- Joint covariance matrix of `(ρ, X, Z, ζ)`. -/
def sourceNoiseBlockCov (r σ : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of fun i j ↦ match i, j with
    | 0, 0 => 1 | 0, 1 => r * σ | 1, 0 => r * σ | 1, 1 => σ ^ 2
    | 2, 2 => σ ^ 2 | 3, 3 => 1 | _, _ => 0

/-- Positive semidefiniteness of `sourceNoiseBlockCov r σ` for `r ∈ [-1, 1]`. -/
theorem sourceNoiseBlockCov_posSemidef {r : ℝ} (hr : r ∈ Set.Icc (-1 : ℝ) 1) (σ : ℝ) :
    (sourceNoiseBlockCov r σ).PosSemidef := by
  refine Matrix.posSemidef_iff_dotProduct_mulVec.mpr ⟨by ext i j; fin_cases i <;> fin_cases j <;>
    simp [sourceNoiseBlockCov], fun v ↦ ?_⟩
  have hr2 : r ^ 2 ≤ 1 := by nlinarith [hr.1, hr.2]
  rw [star_trivial, show v ⬝ᵥ (sourceNoiseBlockCov r σ *ᵥ v) = (v 0 + r * σ * v 1) ^ 2 +
      (1 - r ^ 2) * (σ * v 1) ^ 2 + (σ * v 2) ^ 2 + v 3 ^ 2 by
    simp [dotProduct, Matrix.mulVec, Fin.sum_univ_four, sourceNoiseBlockCov]; ring]
  have h1 : 0 ≤ 1 - r ^ 2 := sub_nonneg.mpr hr2; positivity

private noncomputable def sourceNoiseVecCLM :
    (EuclideanSpace ℝ (Fin 2) × ℝ × ℝ) →L[ℝ] EuclideanSpace ℝ (Fin 4) where
  toLinearMap :=
    { toFun := fun ω ↦ WithLp.toLp 2 ![ctSkill ω, ctRating ω, ctMatchNoise ω, ctSkillNoise ω]
      map_add' := fun _ _ ↦ by
        ext i; fin_cases i <;> simp [ctSkill, ctRating, ctMatchNoise, ctSkillNoise]
      map_smul' := fun _ _ ↦ by
        ext i; fin_cases i <;> simp [ctSkill, ctRating, ctMatchNoise, ctSkillNoise] }
  cont := (PiLp.continuous_toLp 2 (fun _ : Fin 4 ↦ ℝ)).comp <| continuous_pi fun i ↦ by
    fin_cases i
    · exact (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous.comp continuous_fst
    · exact (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous.comp continuous_fst
    · exact continuous_fst.comp continuous_snd
    · exact continuous_snd.comp continuous_snd

/-- Joint law of `(ρ, X, Z, ζ)` on `shadowOpponentBaseMeasure r σ`. -/
theorem hasLaw_sourceNoiseVec {r : ℝ} (hr : r ∈ Set.Icc (-1 : ℝ) 1) (σ : ℝ) :
    HasLaw (fun ω ↦ WithLp.toLp 2 ![ctSkill ω, ctRating ω, ctMatchNoise ω, ctSkillNoise ω])
      (multivariateGaussian 0 (sourceNoiseBlockCov r σ)) (shadowOpponentBaseMeasure r σ) := by
  refine ⟨sourceNoiseVecCLM.continuous.measurable.aemeasurable, ?_⟩
  change (shadowOpponentBaseMeasure r σ).map sourceNoiseVecCLM =
    multivariateGaussian 0 (sourceNoiseBlockCov r σ)
  refine Measure.ext_of_charFun ?_; ext ξ
  rw [charFun_multivariateGaussian (sourceNoiseBlockCov_posSemidef hr σ), charFun_apply,
    integral_map sourceNoiseVecCLM.continuous.measurable.aemeasurable (by fun_prop)]
  let ξ₁ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![ξ 0, ξ 1]
  simp_rw [show ∀ ω : EuclideanSpace ℝ (Fin 2) × ℝ × ℝ,
      Complex.exp (⟪sourceNoiseVecCLM ω, ξ⟫ * Complex.I) = Complex.exp (⟪ω.1, ξ₁⟫ * Complex.I) *
        (Complex.exp (ξ 2 * ω.2.1 * Complex.I) * Complex.exp (ξ 3 * ω.2.2 * Complex.I)) from
    fun ω ↦ by rw [← Complex.exp_add, ← Complex.exp_add]; congr 2; push_cast [show
      ⟪sourceNoiseVecCLM ω, ξ⟫ = ⟪ω.1, ξ₁⟫ + ξ 2 * ω.2.1 + ξ 3 * ω.2.2 by simp [PiLp.inner_apply,
        Fin.sum_univ_four, Fin.sum_univ_two, sourceNoiseVecCLM, ctSkill, ctRating, ctMatchNoise,
        ctSkillNoise, ξ₁]]; ring]
  rw [shadowOpponentBaseMeasure,
    integral_prod_mul (f := fun u : EuclideanSpace ℝ (Fin 2) ↦ Complex.exp (⟪u, ξ₁⟫ * Complex.I))
      (g := fun v : ℝ × ℝ ↦ Complex.exp (ξ 2 * v.1 * Complex.I) *
        Complex.exp (ξ 3 * v.2 * Complex.I)),
    integral_prod_mul (f := fun y : ℝ ↦ Complex.exp (ξ 2 * y * Complex.I))
      (g := fun z : ℝ ↦ Complex.exp (ξ 3 * z * Complex.I)),
    show (∫ u, Complex.exp (⟪u, ξ₁⟫ * Complex.I) ∂multivariateGaussian 0 (bivariateBaseCov r σ)) =
      charFun (multivariateGaussian 0 (bivariateBaseCov r σ)) ξ₁ from rfl,
    show (∫ y, Complex.exp (ξ 2 * y * Complex.I)
        ∂gaussianReal 0 (NNReal.mk (σ ^ 2) (sq_nonneg σ))) =
      charFun (gaussianReal 0 (NNReal.mk (σ ^ 2) (sq_nonneg σ))) (ξ 2) from by
      rw [charFun_apply_real],
    show (∫ z, Complex.exp (ξ 3 * z * Complex.I) ∂gaussianReal 0 1) =
      charFun (gaussianReal 0 1) (ξ 3) from by rw [charFun_apply_real],
    charFun_multivariateGaussian (bivariateBaseCov_posSemidef hr σ),
    charFun_gaussianReal, charFun_gaussianReal, ← Complex.exp_add, ← Complex.exp_add]; congr 1
  simp only [inner_zero_right, Complex.ofReal_zero, zero_mul, zero_sub, NNReal.coe_mk,
    NNReal.coe_one, Complex.ofReal_one, one_mul, mul_zero]
  push_cast [show ξ.ofLp ⬝ᵥ (sourceNoiseBlockCov r σ *ᵥ ξ.ofLp) =
      ξ₁.ofLp ⬝ᵥ (bivariateBaseCov r σ *ᵥ ξ₁.ofLp) + σ ^ 2 * ξ 2 ^ 2 + ξ 3 ^ 2 by
    simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_four, Fin.sum_univ_two,
      sourceNoiseBlockCov, bivariateBaseCov, Matrix.of_apply, ξ₁, Matrix.cons_val_zero,
      Matrix.cons_val_one]; ring]; ring

/-- Covariance matrix of `(ρ' - X', X)` indexed by `Fin 1 ⊕ Fin 1`. -/
noncomputable def shadowOpponentDiffCov (r σ η : ℝ) :
    Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℝ :=
  Matrix.of fun i j ↦ match i, j with
    | Sum.inl _, Sum.inl _ => (r - σ) ^ 2 + (1 - r ^ 2)
    | Sum.inl _, Sum.inr _ => (r / σ - 1) * η * σ ^ 2
    | Sum.inr _, Sum.inl _ => (r / σ - 1) * η * σ ^ 2 | Sum.inr _, Sum.inr _ => σ ^ 2

private noncomputable def shadowOpponentDiffMatrix (r σ η : ℝ) :
    Matrix (Fin 1 ⊕ Fin 1) (Fin 4) ℝ :=
  Matrix.of fun i j ↦ match i, (j : ℕ) with
    | Sum.inl _, 1 => (r / σ - 1) * η | Sum.inl _, 2 => (r / σ - 1) * Real.sqrt (1 - η ^ 2)
    | Sum.inl _, 3 => Real.sqrt (1 - r ^ 2) | Sum.inr _, 1 => 1 | _, _ => 0

private theorem shadowOpponentDiffMatrix_cov {r σ η : ℝ} (hr : r ∈ Set.Icc (-1 : ℝ) 1)
    (hσ : 0 < σ) (hη : η ∈ Set.Ico (0 : ℝ) 1) :
    shadowOpponentDiffMatrix r σ η * sourceNoiseBlockCov r σ *
        (shadowOpponentDiffMatrix r σ η).transpose = shadowOpponentDiffCov r σ η := by
  have hσ0 : σ ≠ 0 := hσ.ne'
  ext i j; rcases i with i | i <;> rcases j with j | j <;> fin_cases i <;> fin_cases j <;>
    simp only [Matrix.mul_apply, Matrix.transpose_apply, shadowOpponentDiffMatrix,
      sourceNoiseBlockCov, shadowOpponentDiffCov, Matrix.of_apply, Fin.sum_univ_four,
      Fin.val_zero, Fin.val_one, Fin.val_two, zero_mul, mul_zero, add_zero, zero_add] <;>
    (try rw [show ((3 : Fin 4) : ℕ) = 3 from rfl]) <;> simp only [mul_one, one_mul]
  · calc ((r / σ - 1) * η * σ ^ 2 * ((r / σ - 1) * η) +
          (r / σ - 1) * Real.sqrt (1 - η ^ 2) * σ ^ 2 * ((r / σ - 1) * Real.sqrt (1 - η ^ 2))) +
          Real.sqrt (1 - r ^ 2) * Real.sqrt (1 - r ^ 2)
        = (r / σ - 1) ^ 2 * σ ^ 2 * (η ^ 2 + Real.sqrt (1 - η ^ 2) ^ 2) +
            Real.sqrt (1 - r ^ 2) ^ 2 := by ring
      _ = (r - σ) ^ 2 + (1 - r ^ 2) := by
          rw [Real.sq_sqrt (sub_nonneg.mpr (by nlinarith [hη.1, hη.2])),
            Real.sq_sqrt (sub_nonneg.mpr (by nlinarith [hr.1, hr.2]))]; field_simp; ring
  · ring

private lemma toEuclideanLin_vec4_apply {m : Type*} (M : Matrix m (Fin 4) ℝ)
    (v : EuclideanSpace ℝ (Fin 4)) (i : m) : (M.toEuclideanLin v) i = M.mulVec v.ofLp i := by
  have hm : (M.toEuclideanLin v).ofLp = M *ᵥ v.ofLp := by
    simpa only [Matrix.toLin'_apply] using Matrix.ofLp_toLpLin (p := 2) (q := 2) M v
  change (M.toEuclideanLin v).ofLp i = _; rw [hm]

/-- Positive semidefiniteness of `shadowOpponentDiffCov r σ η`. -/
theorem shadowOpponentDiffCov_posSemidef {r : ℝ} (hr : r ∈ Set.Icc (-1 : ℝ) 1) {σ : ℝ}
    (hσ : 0 < σ) {η : ℝ} (hη : η ∈ Set.Ico (0 : ℝ) 1) :
    (shadowOpponentDiffCov r σ η).PosSemidef := by
  rw [← shadowOpponentDiffMatrix_cov hr hσ hη]
  simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
    (sourceNoiseBlockCov_posSemidef hr σ).mul_mul_conjTranspose_same
      (shadowOpponentDiffMatrix r σ η)

/-- Joint bivariate Gaussian law of `(ρ' - X', X)` on `shadowOpponentBaseMeasure r σ`. -/
theorem hasLaw_ctOpponentDiffPair {r : ℝ} (hr : r ∈ Set.Icc (-1 : ℝ) 1) {σ : ℝ} (hσ : 0 < σ)
    {η : ℝ} (hη : η ∈ Set.Ico (0 : ℝ) 1) :
    HasLaw (fun ω ↦ WithLp.toLp 2 (Sum.elim
        (fun _ : Fin 1 ↦ ctOpponentSkill r σ η ω - ctOpponentRating η ω)
        (fun _ : Fin 1 ↦ ctRating ω)))
      (multivariateGaussian 0 (shadowOpponentDiffCov r σ η)) (shadowOpponentBaseMeasure r σ) := by
  convert (⟨by fun_prop, by
    rw [TauCeti.Probability.map_affine_multivariateGaussian 0 (sourceNoiseBlockCov_posSemidef hr σ)
      (shadowOpponentDiffMatrix r σ η) 0, map_zero, add_zero,
      shadowOpponentDiffMatrix_cov hr hσ hη]⟩ : HasLaw (fun x : EuclideanSpace ℝ (Fin 4) ↦
      (shadowOpponentDiffMatrix r σ η).toEuclideanLin x + 0)
      (multivariateGaussian 0 (shadowOpponentDiffCov r σ η))
      (multivariateGaussian 0 (sourceNoiseBlockCov r σ))).comp (hasLaw_sourceNoiseVec hr σ) using 1
  funext ω; ext i; simp only [Function.comp_apply, add_zero]
  change _ = (shadowOpponentDiffMatrix r σ η).toEuclideanLin _ i
  rw [toEuclideanLin_vec4_apply]; rcases i with i | i <;> fin_cases i
  · simp [shadowOpponentDiffMatrix, Matrix.mulVec, dotProduct, Fin.sum_univ_four,
      ctOpponentSkill, ctOpponentRating]; ring
  · simp [shadowOpponentDiffMatrix, Matrix.mulVec, dotProduct, Fin.sum_univ_four]

/-- Constant conditional variance `(1 - r ^ 2) + (1 - η ^ 2) * (r - σ) ^ 2`. -/
def ctCondVarValue (r σ η : ℝ) : ℝ := (1 - r ^ 2) + (1 - η ^ 2) * (r - σ) ^ 2

/-- Nonnegativity of `ctCondVarValue r σ η` for `r ∈ [-1, 1]` and `η ∈ [0, 1)`. -/
theorem ctCondVarValue_nonneg {r : ℝ} (hr : r ∈ Set.Icc (-1 : ℝ) 1) (σ : ℝ)
    {η : ℝ} (hη : η ∈ Set.Ico (0 : ℝ) 1) : 0 ≤ ctCondVarValue r σ η := by
  have hr2 : 0 ≤ 1 - r ^ 2 := sub_nonneg.mpr (by nlinarith [hr.1, hr.2])
  have hη2 : 0 ≤ 1 - η ^ 2 := sub_nonneg.mpr (by nlinarith [hη.1, hη.2])
  rw [ctCondVarValue]; positivity

/-- Canonical Gaussian conditional kernel of `ρ' - X'` given `X = x`. -/
noncomputable def ctOpponentDiffCondKernel {r : ℝ} (hr : r ∈ Set.Icc (-1 : ℝ) 1) (σ : ℝ)
    {η : ℝ} (hη : η ∈ Set.Ico (0 : ℝ) 1) : Kernel ℝ ℝ where
  toFun x := gaussianReal ((r / σ - 1) * η * x)
    (NNReal.mk (ctCondVarValue r σ η) (ctCondVarValue_nonneg hr σ hη))
  measurable' :=
    measurable_gaussianReal.comp ((measurable_const.mul measurable_id).prodMk measurable_const)

@[simp] theorem ctOpponentDiffCondKernel_apply {r : ℝ} (hr : r ∈ Set.Icc (-1 : ℝ) 1) (σ : ℝ)
    {η : ℝ} (hη : η ∈ Set.Ico (0 : ℝ) 1) (x : ℝ) :
    ctOpponentDiffCondKernel hr σ hη x = gaussianReal ((r / σ - 1) * η * x)
      (NNReal.mk (ctCondVarValue r σ η) (ctCondVarValue_nonneg hr σ hη)) := by rfl

instance instIsMarkovKernelCtOpponentDiffCondKernel {r : ℝ} (hr : r ∈ Set.Icc (-1 : ℝ) 1)
    (σ : ℝ) {η : ℝ} (hη : η ∈ Set.Ico (0 : ℝ) 1) :
    IsMarkovKernel (ctOpponentDiffCondKernel hr σ hη) where
  isProbabilityMeasure x := by rw [ctOpponentDiffCondKernel_apply]; infer_instance

private lemma multivariateGaussian_finOne_eq_map_single
    (μ : EuclideanSpace ℝ (Fin 1)) (S : Matrix (Fin 1) (Fin 1) ℝ) :
    multivariateGaussian μ S = (gaussianReal (μ 0) (S 0 0).toNNReal).map
      (EuclideanSpace.single (0 : Fin 1)) := by
  convert EuclideanSpace.multivariateGaussian_eq_map_single μ S

/-- Agreement between TauCeti's canonical `gaussianCondKernel` and `ctOpponentDiffCondKernel`. -/
theorem gaussianCondKernel_shadowOpponentDiffCov_eq {r : ℝ} (hr : r ∈ Set.Icc (-1 : ℝ) 1)
    {σ : ℝ} (hσ : 0 < σ) {η : ℝ} (hη : η ∈ Set.Ico (0 : ℝ) 1)
    (x₂ : EuclideanSpace ℝ (Fin 1)) :
    (0 : EuclideanSpace ℝ (Fin 1 ⊕ Fin 1)).gaussianCondKernel (shadowOpponentDiffCov r σ η) x₂ =
      (ctOpponentDiffCondKernel hr σ hη (x₂ 0)).map (EuclideanSpace.single (0 : Fin 1)) := by
  have hS22_pos : ((shadowOpponentDiffCov r σ η).submatrix Sum.inr Sum.inr).PosDef :=
    Matrix.posDef_iff_dotProduct_mulVec.mpr ⟨by ext i j; fin_cases i; fin_cases j; simp,
      fun v hv ↦ by
        have hv0 : v 0 ≠ 0 := fun h0 ↦ hv (by ext i; fin_cases i; exact h0)
        simp only [star_trivial, dotProduct, Matrix.mulVec, Fin.sum_univ_one,
          Matrix.submatrix_apply, shadowOpponentDiffCov, Matrix.of_apply]
        calc 0 < σ ^ 2 * v 0 ^ 2 := by positivity
          _ = v 0 * (σ ^ 2 * v 0) := by ring⟩
  have hS22_inv : (((shadowOpponentDiffCov r σ η).submatrix Sum.inr Sum.inr)⁻¹) 0 0 =
      (σ ^ 2)⁻¹ := eq_inv_of_mul_eq_one_right <| by
    simpa only [Matrix.mul_apply, Fin.sum_univ_one, Matrix.submatrix_apply, shadowOpponentDiffCov,
      Matrix.of_apply, Matrix.one_apply_eq] using congrFun (congrFun (Matrix.mul_nonsing_inv
        ((shadowOpponentDiffCov r σ η).submatrix Sum.inr Sum.inr) hS22_pos.det_pos.ne'.isUnit) 0) 0
  have hσ0 : σ ≠ 0 := hσ.ne'
  have hmean : EuclideanSpace.gaussianCondMean 0 (shadowOpponentDiffCov r σ η) x₂ 0 =
      (r / σ - 1) * η * x₂ 0 := by
    rw [EuclideanSpace.gaussianCondMean_of_posDef 0 hS22_pos x₂]
    let M : Matrix (Fin 1) (Fin 1) ℝ := (shadowOpponentDiffCov r σ η).submatrix Sum.inl Sum.inr *
      ((shadowOpponentDiffCov r σ η).submatrix Sum.inr Sum.inr)⁻¹
    let w : EuclideanSpace ℝ (Fin 1) :=
      x₂ - (EuclideanSpace.sumEquivProd (0 : EuclideanSpace ℝ (Fin 1 ⊕ Fin 1))).2
    have hm : (M.toEuclideanLin w) 0 = M 0 0 * w 0 := by
      have h : (M.toEuclideanLin w).ofLp = M *ᵥ w.ofLp := by
        simpa only [Matrix.toLin'_apply] using Matrix.ofLp_toLpLin (p := 2) (q := 2) M w
      change (M.toEuclideanLin w).ofLp 0 = _; rw [h]; simp [Matrix.mulVec, dotProduct]
    change (0 : ℝ) + (M.toEuclideanLin w) 0 = _
    rw [hm, zero_add, show w 0 = x₂ 0 by simp [w, EuclideanSpace.sumEquivProd]]
    dsimp only [M]; rw [Matrix.mul_apply, Fin.sum_univ_one, Matrix.submatrix_apply, hS22_inv]
    simp only [shadowOpponentDiffCov, Matrix.of_apply]; field_simp
  have hvar : (shadowOpponentDiffCov r σ η).gaussianCondCov 0 0 = ctCondVarValue r σ η := by
    rw [Matrix.gaussianCondCov_of_posDef hS22_pos]
    simp only [Matrix.sub_apply, Matrix.mul_apply, Matrix.submatrix_apply, Fin.sum_univ_one]
    rw [hS22_inv]; simp only [shadowOpponentDiffCov, Matrix.of_apply, ctCondVarValue]
    field_simp; ring
  rw [EuclideanSpace.gaussianCondKernel_apply, multivariateGaussian_finOne_eq_map_single,
    ctOpponentDiffCondKernel_apply, hmean, hvar, show (ctCondVarValue r σ η).toNNReal =
      NNReal.mk (ctCondVarValue r σ η) (ctCondVarValue_nonneg hr σ hη) from NNReal.coe_injective (by
        simp only [Real.coe_toNNReal', NNReal.coe_mk]
        exact max_eq_left (ctCondVarValue_nonneg hr σ hη))]

/-- Conditional law of `ρ' - X'` given `X`. -/
theorem condDistrib_ctOpponentDiff_ae {r : ℝ} (hr : r ∈ Set.Icc (-1 : ℝ) 1)
    {σ : ℝ} (hσ : 0 < σ) {η : ℝ} (hη : η ∈ Set.Ico (0 : ℝ) 1) :
    condDistrib (fun ω ↦ ctOpponentSkill r σ η ω - ctOpponentRating η ω) ctRating
        (shadowOpponentBaseMeasure r σ) =ᵐ[(shadowOpponentBaseMeasure r σ).map ctRating]
      ctOpponentDiffCondKernel hr σ hη := by
  let S := shadowOpponentDiffCov r σ η; have hZ := hasLaw_ctOpponentDiffPair hr hσ hη
  let e1 : EuclideanSpace ℝ (Fin 1) → ℝ := fun v ↦ v 0
  let s1 : ℝ → EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single (0 : Fin 1)
  have he1 : Measurable e1 := (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).continuous.measurable
  have hs1 : Measurable s1 := (show s1 = fun x : ℝ ↦ WithLp.toLp 2 (fun _ : Fin 1 ↦ x) from
    by funext x; ext i; fin_cases i; simp [s1]) ▸ ((PiLp.continuous_toLp 2
      (fun _ : Fin 1 ↦ ℝ)).comp (continuous_pi fun _ ↦ continuous_id)).measurable
  refine condDistrib_ae_eq_of_measure_eq_compProd measurable_ctRating.aemeasurable
    ((measurable_ctOpponentSkill r σ η).sub (measurable_ctOpponentRating η)).aemeasurable ?_
  have hfact := EuclideanSpace.map_snd_fst_multivariateGaussian 0
    (shadowOpponentDiffCov_posSemidef hr hσ hη)
  have hZ_meas : Measurable (fun ω ↦ WithLp.toLp 2 (Sum.elim
      (fun _ : Fin 1 ↦ ctOpponentSkill r σ η ω - ctOpponentRating η ω)
      (fun _ : Fin 1 ↦ ctRating ω))) := (PiLp.continuous_toLp 2
    (fun _ : Fin 1 ⊕ Fin 1 ↦ ℝ)).measurable.comp (measurable_pi_iff.mpr fun i ↦ by
      rcases i with i | i
      · exact (measurable_ctOpponentSkill r σ η).sub (measurable_ctOpponentRating η)
      · exact measurable_ctRating)
  have hZ2_eq : (shadowOpponentBaseMeasure r σ).map ctRating = (multivariateGaussian
      (EuclideanSpace.sumEquivProd (0 : EuclideanSpace ℝ (Fin 1 ⊕ Fin 1))).2
        (S.submatrix Sum.inr Sum.inr)).map e1 := by
    have hfst := congrArg Measure.fst hfact
    rw [Measure.fst_compProd, Measure.fst_map_prodMk (by fun_prop) (by fun_prop)] at hfst
    rw [← hfst, Measure.map_map he1 (by fun_prop), ← hZ.map_eq, Measure.map_map
      (he1.comp (by fun_prop : Measurable fun x : EuclideanSpace ℝ (Fin 1 ⊕ Fin 1) ↦
        (EuclideanSpace.sumEquivProd x).2)) hZ_meas]; congr 1
  ext A hA; rw [Measure.compProd_apply hA, hZ2_eq,
    lintegral_map (Kernel.measurable_kernel_prodMk_left hA) he1]
  simp_rw [show ∀ y₂ : EuclideanSpace ℝ (Fin 1), ctOpponentDiffCondKernel hr σ hη (e1 y₂)
      (Prod.mk (e1 y₂) ⁻¹' A) = ((0 : EuclideanSpace ℝ (Fin 1 ⊕ Fin 1)).gaussianCondKernel S y₂)
        (Prod.mk y₂ ⁻¹' ((Prod.map e1 e1) ⁻¹' A)) from fun y₂ ↦ by
    rw [gaussianCondKernel_shadowOpponentDiffCov_eq hr hσ hη y₂, Measure.map_apply hs1
      (measurable_prodMk_left (hA.preimage (he1.prodMap he1)))]; congr 1]
  rw [← Measure.compProd_apply (hA.preimage (he1.prodMap he1)), ← hfact, Measure.map_apply
    (by fun_prop) (hA.preimage (he1.prodMap he1)), ← hZ.map_eq, Measure.map_apply hZ_meas
    ((hA.preimage (he1.prodMap he1)).preimage (by fun_prop)), Measure.map_apply
    (measurable_ctRating.prodMk ((measurable_ctOpponentSkill r σ η).sub
      (measurable_ctOpponentRating η))) hA]; rfl

/-- State-independent conditional variance under `condDistrib (ρ' - X') X P x`. -/
theorem variance_condDistrib_ctOpponentDiff_ae {r : ℝ} (hr : r ∈ Set.Icc (-1 : ℝ) 1)
    {σ : ℝ} (hσ : 0 < σ) {η : ℝ} (hη : η ∈ Set.Ico (0 : ℝ) 1) :
    ∀ᵐ x ∂(shadowOpponentBaseMeasure r σ).map ctRating,
      Var[id; condDistrib (fun ω ↦ ctOpponentSkill r σ η ω - ctOpponentRating η ω) ctRating
        (shadowOpponentBaseMeasure r σ) x] = ctCondVarValue r σ η := by
  filter_upwards [condDistrib_ctOpponentDiff_ae hr hσ hη] with x hx
  rw [hx, ctOpponentDiffCondKernel_apply, variance_id_gaussianReal]; rfl

/-- Conditional variance identity: `Var[ρ' - X'; P | σ(X)] = ctCondVarValue r σ η` a.s. -/
theorem condVar_ctOpponentDiff_ae {r : ℝ} (hr : r ∈ Set.Icc (-1 : ℝ) 1)
    {σ : ℝ} (hσ : 0 < σ) {η : ℝ} (hη : η ∈ Set.Ico (0 : ℝ) 1) :
    Var[fun ω ↦ ctOpponentSkill r σ η ω - ctOpponentRating η ω;
        shadowOpponentBaseMeasure r σ | MeasurableSpace.comap ctRating inferInstance] =ᵐ[
      shadowOpponentBaseMeasure r σ] fun _ ↦ ctCondVarValue r σ η := by
  let P := shadowOpponentBaseMeasure r σ
  let Y := fun ω ↦ ctOpponentSkill r σ η ω - ctOpponentRating η ω
  have hZ := hasLaw_ctOpponentDiffPair hr hσ hη
  have hY_mem : MemLp Y 2 P := by
    rw [show Y = (fun v : EuclideanSpace ℝ (Fin 1 ⊕ Fin 1) ↦ v (Sum.inl 0)) ∘ (fun ω ↦
        WithLp.toLp 2 (Sum.elim (fun _ : Fin 1 ↦ ctOpponentSkill r σ η ω - ctOpponentRating η ω)
          (fun _ : Fin 1 ↦ ctRating ω))) from funext fun _ ↦ rfl]
    have hproj_law : MemLp (fun v : EuclideanSpace ℝ (Fin 1 ⊕ Fin 1) ↦ v (Sum.inl 0)) 2
        (P.map (fun ω ↦ WithLp.toLp 2 (Sum.elim
          (fun _ : Fin 1 ↦ ctOpponentSkill r σ η ω - ctOpponentRating η ω)
          (fun _ : Fin 1 ↦ ctRating ω)))) := by
      rw [hZ.map_eq]
      simpa using (EuclideanSpace.proj (𝕜 := ℝ) (Sum.inl (0 : Fin 1))).comp_memLp'
        (IsGaussian.memLp_two_id (μ := multivariateGaussian 0 (shadowOpponentDiffCov r σ η)))
    exact (memLp_map_measure_iff hproj_law.aestronglyMeasurable hZ.aemeasurable).mp hproj_law
  have hE1 : P[Y | MeasurableSpace.comap ctRating inferInstance] =ᵐ[P]
      fun ω ↦ ∫ y, y ∂condDistrib Y ctRating P (ctRating ω) :=
    condExp_ae_eq_integral_condDistrib' measurable_ctRating (hY_mem.integrable one_le_two)
  have hE2 : P[Y ^ 2 | MeasurableSpace.comap ctRating inferInstance] =ᵐ[P]
      fun ω ↦ ∫ y, y ^ 2 ∂condDistrib Y ctRating P (ctRating ω) :=
    condExp_ae_eq_integral_condDistrib measurable_ctRating
      (hY_mem.integrable one_le_two).1.aemeasurable (f := fun y : ℝ ↦ y ^ 2) (by fun_prop)
      hY_mem.integrable_sq
  filter_upwards [condVar_ae_eq_condExp_sq_sub_sq_condExp
      (m := MeasurableSpace.comap ctRating inferInstance) measurable_ctRating.comap_le hY_mem,
    hE1, hE2, ae_of_ae_map measurable_ctRating.aemeasurable
      (condDistrib_ctOpponentDiff_ae hr hσ hη)] with ω hsub h1 h2 hcdω
  change Var[Y; P | MeasurableSpace.comap ctRating inferInstance] ω = ctCondVarValue r σ η
  rw [hsub, Pi.sub_apply, Pi.pow_apply, h2, h1, hcdω]
  have hv := variance_eq_sub (μ := ctOpponentDiffCondKernel hr σ hη (ctRating ω))
    (by rw [ctOpponentDiffCondKernel_apply]; exact memLp_id_gaussianReal 2)
  rw [ctOpponentDiffCondKernel_apply, variance_id_gaussianReal] at hv; simpa using hv.symm

/-- Squared diffusion coefficient `κ^2 * (σ_M^2 + (1 - r^2) + (1 - η^2) * (r - σ)^2)`. -/
def ctRatingDiffSq (σ_M κ r σ η : ℝ) : ℝ := κ ^ 2 * (σ_M ^ 2 + ctCondVarValue r σ η)

/-- `ctRatingDiffSq` expressed in terms of the conditional variance `Var[id; condDistrib ...]`. -/
theorem ctRatingDiffSq_eq_kappa_sq_add_condVar (σ_M κ : ℝ) {r : ℝ} (hr : r ∈ Set.Icc (-1 : ℝ) 1)
    {σ : ℝ} (hσ : 0 < σ) {η : ℝ} (hη : η ∈ Set.Ico (0 : ℝ) 1) :
    ∀ᵐ x ∂(shadowOpponentBaseMeasure r σ).map ctRating,
      ctRatingDiffSq σ_M κ r σ η =
        κ ^ 2 * (σ_M ^ 2 + Var[id;
          condDistrib (fun ω ↦ ctOpponentSkill r σ η ω - ctOpponentRating η ω) ctRating
            (shadowOpponentBaseMeasure r σ) x]) := by
  filter_upwards [variance_condDistrib_ctOpponentDiff_ae hr hσ hη] with x hx
  rw [ctRatingDiffSq, hx]

end ShadowOpponent

/-! ### 2. Two-Dimensional Ornstein–Uhlenbeck Flows and Fokker–Planck PDE -/

section OUFlowsAndFokkerPlanck

/-- Linear drift matrix `A = [[-θ, 0], [κ, -κ]]` of the coupled Ornstein–Uhlenbeck SDE. -/
def ouRatingDrift (θ κ : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦ if i = 0 then (if j = 0 then -θ else 0) else (if j = 0 then κ else -κ)

@[simp, grind =] theorem ouRatingDrift_apply (θ κ : ℝ) (i j : Fin 2) : ouRatingDrift θ κ i j =
    if i = 0 then (if j = 0 then -θ else 0) else (if j = 0 then κ else -κ) := by rfl

/-- Diffusion covariance matrix `D = [[σ_ρ ^ 2, 0], [0, σ_X ^ 2]]`. -/
def ouRatingDiff (σ_ρ σ_X : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦
    if i = 0 then (if j = 0 then σ_ρ ^ 2 else 0) else (if j = 0 then 0 else σ_X ^ 2)

@[simp, grind =] theorem ouRatingDiff_apply (σ_ρ σ_X : ℝ) (i j : Fin 2) : ouRatingDiff σ_ρ σ_X i j =
    if i = 0 then (if j = 0 then σ_ρ ^ 2 else 0) else (if j = 0 then 0 else σ_X ^ 2) := by rfl

/-- Symmetry of `ouRatingDiff`. -/
theorem ouRatingDiff_isSymm (σ_ρ σ_X : ℝ) : (ouRatingDiff σ_ρ σ_X).IsSymm := by
  ext i j; fin_cases i <;> fin_cases j <;> simp

/-- Positive semidefiniteness of `ouRatingDiff`. -/
theorem ouRatingDiff_posSemidef (σ_ρ σ_X : ℝ) : (ouRatingDiff σ_ρ σ_X).PosSemidef := by
  refine Matrix.posSemidef_iff_dotProduct_mulVec.mpr ⟨ouRatingDiff_isSymm σ_ρ σ_X, fun v ↦ ?_⟩
  rw [star_trivial, show v ⬝ᵥ (ouRatingDiff σ_ρ σ_X *ᵥ v) = (σ_ρ * v 0) ^ 2 + (σ_X * v 1) ^ 2 by
    simp [dotProduct, Matrix.mulVec, Fin.sum_univ_two]; ring]; positivity

/-- Evolved Ornstein–Uhlenbeck mean vector `exp (t • A) *ᵥ m₀`. -/
noncomputable def ouMean (θ κ : ℝ) (m₀ : Fin 2 → ℝ) (t : ℝ) : Fin 2 → ℝ :=
  (NormedSpace.exp (t • ouRatingDrift θ κ)).mulVec m₀

@[simp, grind =] theorem ouMean_zero (θ κ : ℝ) (m₀ : Fin 2 → ℝ) : ouMean θ κ m₀ 0 = m₀ := by
  simp [ouMean, NormedSpace.exp_zero]

theorem ouMean_def (θ κ : ℝ) (m₀ : Fin 2 → ℝ) (t : ℝ) :
    ouMean θ κ m₀ t = (NormedSpace.exp (t • ouRatingDrift θ κ)).mulVec m₀ := by rfl

/-- Evolved Ornstein–Uhlenbeck covariance matrix. -/
noncomputable def ouCov (θ σ_ρ κ σ_X : ℝ) (S₀ : Matrix (Fin 2) (Fin 2) ℝ) (t : ℝ) :
    Matrix (Fin 2) (Fin 2) ℝ :=
  NormedSpace.exp (t • ouRatingDrift θ κ) * S₀ * (NormedSpace.exp (t • ouRatingDrift θ κ))ᵀ +
    Matrix.duhamelCov (-(ouRatingDrift θ κ)) (ouRatingDiff σ_ρ σ_X) t

@[simp, grind =] theorem ouCov_zero (θ σ_ρ κ σ_X : ℝ) (S₀ : Matrix (Fin 2) (Fin 2) ℝ) :
    ouCov θ σ_ρ κ σ_X S₀ 0 = S₀ := by simp [ouCov, NormedSpace.exp_zero]

theorem ouCov_def (θ σ_ρ κ σ_X : ℝ) (S₀ : Matrix (Fin 2) (Fin 2) ℝ) (t : ℝ) :
    ouCov θ σ_ρ κ σ_X S₀ t =
      NormedSpace.exp (t • ouRatingDrift θ κ) * S₀ * (NormedSpace.exp (t • ouRatingDrift θ κ))ᵀ +
        Matrix.duhamelCov (-(ouRatingDrift θ κ)) (ouRatingDiff σ_ρ σ_X) t := by rfl

/-- Ornstein–Uhlenbeck Markov transition operator on `EuclideanSpace ℝ (Fin 2)`. -/
noncomputable def ouTransitionMeasure (θ σ_ρ κ σ_X : ℝ) (t : ℝ)
    (μ : Measure (EuclideanSpace ℝ (Fin 2))) : Measure (EuclideanSpace ℝ (Fin 2)) :=
  (μ.map (Matrix.toEuclideanLin (NormedSpace.exp (t • ouRatingDrift θ κ)))) ∗
    multivariateGaussian 0 (Matrix.duhamelCov (-(ouRatingDrift θ κ)) (ouRatingDiff σ_ρ σ_X) t)

section MatrixCalculus

open scoped Matrix.Norms.L2Operator

private noncomputable def matrixEntryCLM (i j : Fin 2) : Matrix (Fin 2) (Fin 2) ℝ →L[ℝ] ℝ :=
  LinearMap.mkContinuous
    { toFun := fun M ↦ M i j, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
    1 (fun M ↦ by
      change |M i j| ≤ 1 * ‖M‖; rw [one_mul, ← Real.norm_eq_abs]
      exact Matrix.norm_apply_le_l2_opNorm M i j)

private noncomputable def quadCLM (v : Fin 2 → ℝ) : Matrix (Fin 2) (Fin 2) ℝ →L[ℝ] ℝ :=
  ({ toFun := fun M ↦ v ⬝ᵥ (M *ᵥ v), map_add' := fun M N ↦ by rw [Matrix.add_mulVec, dotProduct_add]
     map_smul' := fun c M ↦ by rw [Matrix.smul_mulVec, dotProduct_smul, RingHom.id_apply] } :
    Matrix (Fin 2) (Fin 2) ℝ →ₗ[ℝ] ℝ).toContinuousLinearMap

private noncomputable def mulVecCLM (m₀ : Fin 2 → ℝ) : Matrix (Fin 2) (Fin 2) ℝ →L[ℝ] (Fin 2 → ℝ) :=
  ({ toFun := fun M ↦ M *ᵥ m₀, map_add' := fun M N ↦ Matrix.add_mulVec M N m₀
     map_smul' := fun c M ↦ Matrix.smul_mulVec c M m₀ } :
    Matrix (Fin 2) (Fin 2) ℝ →ₗ[ℝ] (Fin 2 → ℝ)).toContinuousLinearMap

private theorem duhamelCov_ouRatingDiff_eq_integral (θ σ_ρ κ σ_X t : ℝ) :
    Matrix.duhamelCov (-(ouRatingDrift θ κ)) (ouRatingDiff σ_ρ σ_X) t =
      ∫ u in (0 : ℝ)..t, NormedSpace.exp (u • ouRatingDrift θ κ) * ouRatingDiff σ_ρ σ_X *
        (NormedSpace.exp (u • ouRatingDrift θ κ))ᵀ := by
  rw [Matrix.duhamelCov_eq_integral_neg]; congr 1; funext u
  rw [neg_smul, smul_neg, neg_neg, Matrix.transpose_neg, neg_smul, smul_neg, neg_neg,
    ← Matrix.transpose_smul, ← Matrix.exp_transpose]

private theorem continuous_duhamel_integrand (θ σ_ρ κ σ_X : ℝ) :
    Continuous (fun u : ℝ ↦ NormedSpace.exp (u • ouRatingDrift θ κ) * ouRatingDiff σ_ρ σ_X *
        (NormedSpace.exp (u • ouRatingDrift θ κ))ᵀ) :=
  ((differentiable_exp_smul_const ℝ (ouRatingDrift θ κ)).continuous.mul continuous_const).mul
    ((differentiable_exp_smul_const ℝ (ouRatingDrift θ κ)ᵀ).continuous.congr fun u ↦ by
      rw [← Matrix.exp_transpose, Matrix.transpose_smul])

/-- Symmetry of the Duhamel covariance matrix `duhamelCov (-A) D t` for all `t : ℝ`. -/
theorem duhamelCov_ouRatingDiff_isSymm (θ σ_ρ κ σ_X t : ℝ) :
    (Matrix.duhamelCov (-(ouRatingDrift θ κ)) (ouRatingDiff σ_ρ σ_X) t).IsSymm := by
  rw [duhamelCov_ouRatingDiff_eq_integral, Matrix.IsSymm]
  let T := (Matrix.transposeLinearEquiv (Fin 2) (Fin 2) ℝ ℝ).toLinearMap.toContinuousLinearMap
  change T (∫ u in (0 : ℝ)..t, _) = _
  rw [← T.intervalIntegral_comp_comm
    ((continuous_duhamel_integrand θ σ_ρ κ σ_X).intervalIntegrable 0 t)]
  refine intervalIntegral.integral_congr fun u _ ↦ ?_
  change (NormedSpace.exp (u • ouRatingDrift θ κ) * ouRatingDiff σ_ρ σ_X *
    (NormedSpace.exp (u • ouRatingDrift θ κ))ᵀ)ᵀ = _
  rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
    (ouRatingDiff_isSymm σ_ρ σ_X).eq, Matrix.mul_assoc]

/-- Positive semidefiniteness of `duhamelCov (-A) D t` for all `t ≥ 0`. -/
theorem duhamelCov_ouRatingDiff_posSemidef (θ σ_ρ κ σ_X : ℝ) {t : ℝ} (ht : 0 ≤ t) :
    (Matrix.duhamelCov (-(ouRatingDrift θ κ)) (ouRatingDiff σ_ρ σ_X) t).PosSemidef := by
  refine Matrix.posSemidef_iff_dotProduct_mulVec.mpr
    ⟨duhamelCov_ouRatingDiff_isSymm θ σ_ρ κ σ_X t, fun v ↦ ?_⟩
  rw [star_trivial, duhamelCov_ouRatingDiff_eq_integral]
  change 0 ≤ quadCLM v (∫ u in (0 : ℝ)..t, _)
  rw [← (quadCLM v).intervalIntegral_comp_comm
    ((continuous_duhamel_integrand θ σ_ρ κ σ_X).intervalIntegrable 0 t)]
  refine intervalIntegral.integral_nonneg ht fun u _ ↦ ?_
  change 0 ≤ v ⬝ᵥ ((NormedSpace.exp (u • ouRatingDrift θ κ) * ouRatingDiff σ_ρ σ_X *
    (NormedSpace.exp (u • ouRatingDrift θ κ))ᵀ) *ᵥ v)
  rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose,
    ← Matrix.mulVec_mulVec]
  simpa only [star_trivial] using (ouRatingDiff_posSemidef σ_ρ σ_X).dotProduct_mulVec_nonneg
    ((NormedSpace.exp (u • ouRatingDrift θ κ))ᵀ *ᵥ v)

/-- Positive definiteness of `ouCov θ σ_ρ κ σ_X S₀ t` for all `t ≥ 0` whenever `S₀.PosDef`. -/
theorem ouCov_posDef {θ σ_ρ κ σ_X : ℝ} {S₀ : Matrix (Fin 2) (Fin 2) ℝ}
    (hS₀ : S₀.PosDef) {t : ℝ} (ht : 0 ≤ t) : (ouCov θ σ_ρ κ σ_X S₀ t).PosDef := by
  rw [ouCov]
  have hdet_t : ((NormedSpace.exp (t • ouRatingDrift θ κ))ᵀ).det ≠ 0 := by
    rw [Matrix.det_transpose]
    exact ((Matrix.isUnit_iff_isUnit_det _).mp (Matrix.isUnit_exp (t • ouRatingDrift θ κ))).ne_zero
  refine Matrix.PosDef.add_posSemidef (Matrix.posDef_iff_dotProduct_mulVec.mpr ⟨by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_mul,
      Matrix.transpose_mul, Matrix.transpose_transpose,
      ← Matrix.conjTranspose_eq_transpose_of_trivial S₀, hS₀.isHermitian.eq, Matrix.mul_assoc],
    fun v hv ↦ by
      rw [star_trivial, Matrix.mul_assoc, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec,
        ← Matrix.mulVec_transpose, ← Matrix.mulVec_mulVec]
      simpa only [star_trivial] using hS₀.dotProduct_mulVec_pos
        (fun h0 ↦ hv (Matrix.eq_zero_of_mulVec_eq_zero hdet_t h0))⟩)
    (duhamelCov_ouRatingDiff_posSemidef θ σ_ρ κ σ_X ht)

/-- Time derivative of `ouMean θ κ m₀`: `d/dt m(t) = A *ᵥ m(t)`. -/
theorem hasDerivAt_ouMean (θ κ : ℝ) (m₀ : Fin 2 → ℝ) (t : ℝ) :
    HasDerivAt (ouMean θ κ m₀) (ouRatingDrift θ κ *ᵥ ouMean θ κ m₀ t) t := by
  refine ((mulVecCLM m₀).hasFDerivAt.comp_hasDerivAt t
    (hasDerivAt_exp_smul_const' (ouRatingDrift θ κ) t)).congr_deriv ?_
  change (ouRatingDrift θ κ * NormedSpace.exp (t • ouRatingDrift θ κ)) *ᵥ m₀ = _
  rw [← Matrix.mulVec_mulVec, ← ouMean]

/-- Time derivative of `ouCov θ σ_ρ κ σ_X S₀`: `d/dt S(t) = generalLyapunovMap A (S t) + D`. -/
theorem hasDerivAt_ouCov (θ σ_ρ κ σ_X : ℝ) (S₀ : Matrix (Fin 2) (Fin 2) ℝ) (t : ℝ) :
    HasDerivAt (ouCov θ σ_ρ κ σ_X S₀)
      (Matrix.generalLyapunovMap (ouRatingDrift θ κ) (ouCov θ σ_ρ κ σ_X S₀ t) +
        ouRatingDiff σ_ρ σ_X) t := by
  let A := ouRatingDrift θ κ; let D := ouRatingDiff σ_ρ σ_X
  have hET : HasDerivAt (fun s : ℝ ↦ (NormedSpace.exp (s • A))ᵀ)
      ((NormedSpace.exp (t • A))ᵀ * Aᵀ) t :=
    ((hasDerivAt_exp_smul_const Aᵀ t).congr_of_eventuallyEq (Eventually.of_forall fun s ↦ by
      rw [← Matrix.exp_transpose, Matrix.transpose_smul])).congr_deriv
      (by rw [← Matrix.exp_transpose, Matrix.transpose_smul])
  have hhom : HasDerivAt (fun s : ℝ ↦ NormedSpace.exp (s • A) * S₀ * (NormedSpace.exp (s • A))ᵀ)
      (Matrix.generalLyapunovMap A (NormedSpace.exp (t • A) * S₀ * (NormedSpace.exp (t • A))ᵀ))
      t := (((hasDerivAt_exp_smul_const' A t).mul_const S₀).mul hET).congr_deriv (by
    simp only [Matrix.generalLyapunovMap_apply, Matrix.mul_assoc])
  have hcont := continuous_duhamel_integrand θ σ_ρ κ σ_X
  have hftc := (intervalIntegral.integral_hasDerivAt_right (hcont.intervalIntegrable 0 t)
    (hcont.stronglyMeasurableAtFilter volume (𝓝 t)) hcont.continuousAt).congr_of_eventuallyEq
    (Eventually.of_forall fun s ↦ duhamelCov_ouRatingDiff_eq_integral θ σ_ρ κ σ_X s)
  have hduhamel_rhs : NormedSpace.exp (t • A) * D * (NormedSpace.exp (t • A))ᵀ =
      Matrix.generalLyapunovMap A (Matrix.duhamelCov (-A) D t) + D := by
    have hlyap := Matrix.generalLyapunovMap_duhamelCov (-A) D t
    rw [Matrix.generalLyapunovMap_apply, neg_smul, smul_neg, neg_neg, Matrix.transpose_neg,
      neg_smul, smul_neg, neg_neg, ← Matrix.transpose_smul, Matrix.exp_transpose,
      Matrix.neg_mul, Matrix.mul_neg, ← neg_add] at hlyap
    rw [Matrix.generalLyapunovMap_apply]; ext i j
    have hij := congrFun (congrFun hlyap i) j
    simp only [Matrix.neg_apply, Matrix.add_apply, Matrix.sub_apply] at hij ⊢; linarith
  refine ((hhom.add (hduhamel_rhs ▸ hftc)).congr_of_eventuallyEq
    (Eventually.of_forall fun _ ↦ rfl)).congr_deriv ?_
  dsimp only [A, D]; rw [← add_assoc, ← map_add]; rfl

private theorem hasDerivAt_ouCov_inv_entry {θ σ_ρ κ σ_X : ℝ}
    {S₀ : Matrix (Fin 2) (Fin 2) ℝ} (hS₀ : S₀.PosDef) {t : ℝ} (ht : 0 ≤ t) (i j : Fin 2) :
    HasDerivAt (fun s ↦ (ouCov θ σ_ρ κ σ_X S₀ s)⁻¹ i j)
      ((-((ouCov θ σ_ρ κ σ_X S₀ t)⁻¹ *
        (Matrix.generalLyapunovMap (ouRatingDrift θ κ) (ouCov θ σ_ρ κ σ_X S₀ t) +
          ouRatingDiff σ_ρ σ_X) * (ouCov θ σ_ρ κ σ_X S₀ t)⁻¹)) i j) t := by
  obtain ⟨u, hu⟩ := (ouCov_posDef hS₀ ht).isUnit
  have hinv' : HasDerivAt (fun s ↦ (ouCov θ σ_ρ κ σ_X S₀ s)⁻¹)
      (-((ouCov θ σ_ρ κ σ_X S₀ t)⁻¹ *
        (Matrix.generalLyapunovMap (ouRatingDrift θ κ) (ouCov θ σ_ρ κ σ_X S₀ t) +
          ouRatingDiff σ_ρ σ_X) * (ouCov θ σ_ρ κ σ_X S₀ t)⁻¹)) t :=
    (((hasFDerivAt_ringInverse (𝕜 := ℝ) u).comp_hasDerivAt_of_eq t
      (hasDerivAt_ouCov θ σ_ρ κ σ_X S₀ t) hu).congr_of_eventuallyEq (Eventually.of_forall fun s ↦
      by simp only [Function.comp_apply, Matrix.nonsing_inv_eq_ringInverse])).congr_deriv
      (by rw [neg_apply, ContinuousLinearMap.mulLeftRight_apply, Matrix.coe_units_inv, hu])
  exact (matrixEntryCLM i j).hasFDerivAt.comp_hasDerivAt t hinv'

private theorem hasDerivAt_ouCov_det {θ σ_ρ κ σ_X : ℝ}
    {S₀ : Matrix (Fin 2) (Fin 2) ℝ} (hS₀ : S₀.PosDef) {t : ℝ} (ht : 0 ≤ t) :
    HasDerivAt (fun s ↦ (ouCov θ σ_ρ κ σ_X S₀ s).det)
      ((ouCov θ σ_ρ κ σ_X S₀ t).det *
        ((ouCov θ σ_ρ κ σ_X S₀ t)⁻¹ *
          (Matrix.generalLyapunovMap (ouRatingDrift θ κ) (ouCov θ σ_ρ κ σ_X S₀ t) +
            ouRatingDiff σ_ρ σ_X)).trace) t := by
  let S := ouCov θ σ_ρ κ σ_X S₀
  let S' := Matrix.generalLyapunovMap (ouRatingDrift θ κ) (S t) + ouRatingDiff σ_ρ σ_X
  have hS : ∀ i j, HasDerivAt (fun s ↦ S s i j) (S' i j) t := fun i j ↦
    (matrixEntryCLM i j).hasFDerivAt.comp_hasDerivAt t (hasDerivAt_ouCov θ σ_ρ κ σ_X S₀ t)
  refine (((hS 0 0).mul (hS 1 1)).sub ((hS 0 1).mul (hS 1 0)) |>.congr_of_eventuallyEq
    (Eventually.of_forall fun s ↦ Matrix.det_fin_two (ouCov θ σ_ρ κ σ_X S₀ s))).congr_deriv ?_
  rw [show (S t)⁻¹ = (S t).det⁻¹ • (S t).adjugate by rw [Matrix.inv_def, Ring.inverse_eq_inv],
    Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul, ← mul_assoc,
    mul_inv_cancel₀ (ouCov_posDef hS₀ ht).det_pos.ne', one_mul, Matrix.adjugate_fin_two]
  simp only [Matrix.trace, Matrix.diag, Fin.sum_univ_two, Matrix.mul_apply,
    Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]; ring

end MatrixCalculus

/-- Exact Gaussian closure under the Ornstein–Uhlenbeck transition semigroup. -/
theorem ouTransitionMeasure_multivariateGaussian (θ σ_ρ κ σ_X : ℝ)
    (m₀ : EuclideanSpace ℝ (Fin 2)) {S₀ : Matrix (Fin 2) (Fin 2) ℝ} (hS₀ : S₀.PosSemidef)
    {t : ℝ} (ht : 0 ≤ t) :
    ouTransitionMeasure θ σ_ρ κ σ_X t (multivariateGaussian m₀ S₀) =
      multivariateGaussian (WithLp.toLp 2 (ouMean θ κ m₀.ofLp t))
        (ouCov θ σ_ρ κ σ_X S₀ t) := by
  let A := ouRatingDrift θ κ; let D := ouRatingDiff σ_ρ σ_X; let E := NormedSpace.exp (t • A)
  have hDt := duhamelCov_ouRatingDiff_posSemidef θ σ_ρ κ σ_X ht
  have hSt : (ouCov θ σ_ρ κ σ_X S₀ t).PosSemidef := by
    rw [ouCov]; exact Matrix.PosSemidef.add (by simpa only
      [Matrix.conjTranspose_eq_transpose_of_trivial] using hS₀.mul_mul_conjTranspose_same E) hDt
  change (multivariateGaussian m₀ S₀).map (Matrix.toEuclideanLin E) ∗
      multivariateGaussian 0 (Matrix.duhamelCov (-A) D t) = _
  rw [show (multivariateGaussian m₀ S₀).map (Matrix.toEuclideanLin E) =
      multivariateGaussian (WithLp.toLp 2 (ouMean θ κ m₀.ofLp t)) (E * S₀ * Eᵀ) by
    simpa only [add_zero, show E.toEuclideanLin m₀ = WithLp.toLp 2 (ouMean θ κ m₀.ofLp t) by
      ext i; have h : (E.toEuclideanLin m₀).ofLp = E *ᵥ m₀.ofLp := by
        simpa only [Matrix.toLin'_apply] using Matrix.ofLp_toLpLin (p := 2) (q := 2) E m₀
      change (E.toEuclideanLin m₀).ofLp i = _; rw [h, ouMean]] using
      TauCeti.Probability.map_affine_multivariateGaussian m₀ hS₀ E 0]
  refine Measure.ext_of_charFun ?_; ext ξ
  rw [charFun_conv, charFun_multivariateGaussian (by simpa only
      [Matrix.conjTranspose_eq_transpose_of_trivial] using hS₀.mul_mul_conjTranspose_same E),
    charFun_multivariateGaussian hDt, charFun_multivariateGaussian hSt, ← Complex.exp_add]
  congr 1; simp only [inner_zero_right, Complex.ofReal_zero, zero_mul, zero_sub]
  push_cast [← (show ξ.ofLp ⬝ᵥ ((E * S₀ * Eᵀ) *ᵥ ξ.ofLp) +
      ξ.ofLp ⬝ᵥ (Matrix.duhamelCov (-A) D t *ᵥ ξ.ofLp) =
      ξ.ofLp ⬝ᵥ (ouCov θ σ_ρ κ σ_X S₀ t *ᵥ ξ.ofLp) by
    rw [ouCov, Matrix.add_mulVec, dotProduct_add])]; ring

/-- Nondegenerate bivariate Gaussian density on `ℝ × ℝ` with mean `m` and covariance `S`. -/
noncomputable def bivariateGaussianDensity (m : Fin 2 → ℝ) (S : Matrix (Fin 2) (Fin 2) ℝ)
    (ρ x : ℝ) : ℝ :=
  (2 * Real.pi)⁻¹ * (Real.sqrt S.det)⁻¹ *
    Real.exp (-(1 / 2 : ℝ) * (![ρ, x] - m) ⬝ᵥ (S⁻¹ *ᵥ (![ρ, x] - m)))

theorem bivariateGaussianDensity_def (m : Fin 2 → ℝ) (S : Matrix (Fin 2) (Fin 2) ℝ)
    (ρ x : ℝ) :
    bivariateGaussianDensity m S ρ x =
      (2 * Real.pi)⁻¹ * (Real.sqrt S.det)⁻¹ *
        Real.exp (-(1 / 2 : ℝ) * (![ρ, x] - m) ⬝ᵥ (S⁻¹ *ᵥ (![ρ, x] - m))) := by rfl

/-- Identification of `bivariateGaussianDensity` with `multivariateGaussianPDFReal`. -/
theorem bivariateGaussianDensity_eq_multivariateGaussianPDFReal
    (m : EuclideanSpace ℝ (Fin 2)) {S : Matrix (Fin 2) (Fin 2) ℝ} (hS : S.PosDef)
    (z : EuclideanSpace ℝ (Fin 2)) :
    bivariateGaussianDensity m.ofLp S (z 0) (z 1) =
      TauCeti.Probability.multivariateGaussianPDFReal m S z := by
  rw [bivariateGaussianDensity, TauCeti.Probability.multivariateGaussianPDFReal_def]; dsimp only
  have hlin : (S⁻¹.toEuclideanLin (z - m)).ofLp = S⁻¹ *ᵥ (z.ofLp - m.ofLp) := by
    simpa only [Matrix.toLin'_apply, WithLp.ofLp_sub] using
      Matrix.ofLp_toLpLin (p := 2) (q := 2) S⁻¹ (z - m)
  rw [show (2 * Real.pi) ^ (-(Fintype.card (Fin 2) : ℝ) / 2) = (2 * Real.pi)⁻¹ by
      rw [Fintype.card_fin, Nat.cast_ofNat, show -(2 : ℝ) / 2 = -1 by norm_num, Real.rpow_neg_one],
    show S.det ^ (-(1 : ℝ) / 2) = (Real.sqrt S.det)⁻¹ by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_neg hS.det_pos.le]; congr 1; ring,
    show ![z 0, z 1] = z.ofLp by ext i; fin_cases i <;> rfl,
    show ⟪z - m, S⁻¹.toEuclideanLin (z - m)⟫ = (z.ofLp - m.ofLp) ⬝ᵥ (S⁻¹ *ᵥ (z.ofLp - m.ofLp)) by
      rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, hlin, dotProduct_comm,
        WithLp.ofLp_sub]]; congr 2; ring

/-- Spatial differential operator on the right-hand side of the Fokker–Planck PDE. -/
noncomputable def fokkerPlanckRhs (θ σ_ρ κ σ_X : ℝ) (f : ℝ → ℝ → ℝ) (ρ x : ℝ) : ℝ :=
  θ * deriv (fun u ↦ u * f u x) ρ + (σ_ρ ^ 2 / 2) * deriv (deriv (fun u ↦ f u x)) ρ +
    κ * deriv (fun v ↦ (v - ρ) * f ρ v) x + (σ_X ^ 2 / 2) * deriv (deriv (fun v ↦ f ρ v)) x

private lemma bivariateGaussianDensity_expand (m : Fin 2 → ℝ) {S : Matrix (Fin 2) (Fin 2) ℝ}
    (hS : S.IsSymm) (u v : ℝ) :
    bivariateGaussianDensity m S u v = (2 * Real.pi)⁻¹ * (Real.sqrt S.det)⁻¹ *
      Real.exp (-(1 / 2 : ℝ) * (S⁻¹ 0 0 * (u - m 0) ^ 2 +
        2 * S⁻¹ 0 1 * (u - m 0) * (v - m 1) + S⁻¹ 1 1 * (v - m 1) ^ 2)) := by
  have hP10 : S⁻¹ 1 0 = S⁻¹ 0 1 := (congrFun (congrFun hS.inv.eq 1) 0).symm
  rw [bivariateGaussianDensity]; congr 2
  simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_two, Pi.sub_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one, hP10]; ring

private lemma hasDerivAt_gaussianQuad1D (C a b c m₀ x : ℝ) :
    HasDerivAt (fun w ↦ C * Real.exp (-(1 / 2 : ℝ) * (a * (w - m₀) ^ 2 + 2 * b * (w - m₀) + c)))
      (-(a * (x - m₀) + b) *
        (C * Real.exp (-(1 / 2 : ℝ) * (a * (x - m₀) ^ 2 + 2 * b * (x - m₀) + c)))) x := by
  have h1 : HasDerivAt (fun w ↦ w - m₀) 1 x := (hasDerivAt_id x).sub_const m₀
  have h3 : HasDerivAt (fun w ↦ a * ((w - m₀) * (w - m₀)) + 2 * b * (w - m₀) + c)
      (a * (2 * (x - m₀)) + 2 * b * 1) x :=
    ((((h1.mul h1).congr_deriv (by ring)).const_mul a).add (h1.const_mul (2 * b))).add_const c
  have hq : HasDerivAt (fun w ↦ -(1 / 2 : ℝ) * (a * (w - m₀) ^ 2 + 2 * b * (w - m₀) + c))
      (-(a * (x - m₀) + b)) x := ((h3.const_mul (-(1 / 2 : ℝ))).congr_of_eventuallyEq
    (Eventually.of_forall fun w ↦ by ring)).congr_deriv (by ring)
  exact (hq.exp.const_mul C).congr_deriv (by ring)

private lemma hasDerivAt_bivariateGaussianDensity_fst (m : Fin 2 → ℝ)
    {S : Matrix (Fin 2) (Fin 2) ℝ} (hS : S.IsSymm) (u v : ℝ) :
    HasDerivAt (fun w ↦ bivariateGaussianDensity m S w v)
      (-(S⁻¹ 0 0 * (u - m 0) + S⁻¹ 0 1 * (v - m 1)) * bivariateGaussianDensity m S u v) u :=
  ((hasDerivAt_gaussianQuad1D ((2 * Real.pi)⁻¹ * (Real.sqrt S.det)⁻¹)
    (S⁻¹ 0 0) (S⁻¹ 0 1 * (v - m 1)) (S⁻¹ 1 1 * (v - m 1) ^ 2) (m 0) u).congr_of_eventuallyEq
    (Eventually.of_forall fun w ↦ by
      rw [bivariateGaussianDensity_expand m hS w v]; ring_nf)).congr_deriv (by
    rw [bivariateGaussianDensity_expand m hS u v]; ring_nf)

private lemma hasDerivAt_bivariateGaussianDensity_snd (m : Fin 2 → ℝ)
    {S : Matrix (Fin 2) (Fin 2) ℝ} (hS : S.IsSymm) (u v : ℝ) :
    HasDerivAt (fun w ↦ bivariateGaussianDensity m S u w)
      (-(S⁻¹ 0 1 * (u - m 0) + S⁻¹ 1 1 * (v - m 1)) * bivariateGaussianDensity m S u v) v :=
  ((hasDerivAt_gaussianQuad1D ((2 * Real.pi)⁻¹ * (Real.sqrt S.det)⁻¹)
    (S⁻¹ 1 1) (S⁻¹ 0 1 * (u - m 0)) (S⁻¹ 0 0 * (u - m 0) ^ 2) (m 1) v).congr_of_eventuallyEq
    (Eventually.of_forall fun w ↦ by
      rw [bivariateGaussianDensity_expand m hS u w]; ring_nf)).congr_deriv (by
    rw [bivariateGaussianDensity_expand m hS u v]; ring_nf)

private lemma deriv2_neg_aff_mul {a b m₀ x : ℝ} {g : ℝ → ℝ}
    (hg : ∀ u, HasDerivAt g (-(a * (u - m₀) + b) * g u) u) :
    deriv (deriv g) x = ((a * (x - m₀) + b) ^ 2 - a) * g x := by
  rw [funext fun u ↦ (hg u).deriv]
  have hl : HasDerivAt (fun u ↦ -(a * (u - m₀) + b)) (-a) x :=
    ((((hasDerivAt_id x).sub_const m₀).const_mul a).add_const b).neg.congr_of_eventuallyEq
      (Eventually.of_forall fun _ ↦ rfl) |>.congr_deriv (by ring)
  rw [show (fun u ↦ -(a * (u - m₀) + b) * g u) = (fun u ↦ -(a * (u - m₀) + b)) * g from rfl,
    (hl.mul (hg x)).deriv]; ring

private lemma fokkerPlanckRhs_bivariateGaussianDensity (θ σ_ρ κ σ_X : ℝ) (m : Fin 2 → ℝ)
    {S : Matrix (Fin 2) (Fin 2) ℝ} (hS : S.IsSymm) (ρ x : ℝ) :
    let w := S⁻¹ *ᵥ (![ρ, x] - m)
    fokkerPlanckRhs θ σ_ρ κ σ_X (bivariateGaussianDensity m S) ρ x =
      bivariateGaussianDensity m S ρ x *
        ((θ + κ) + (-θ * ρ * w 0 + κ * (ρ - x) * w 1) +
          (σ_ρ ^ 2 * (w 0 ^ 2 - S⁻¹ 0 0) + σ_X ^ 2 * (w 1 ^ 2 - S⁻¹ 1 1)) / 2) := by
  intro w; have hP10 : S⁻¹ 1 0 = S⁻¹ 0 1 := (congrFun (congrFun hS.inv.eq 1) 0).symm
  have hw0 : w 0 = S⁻¹ 0 0 * (ρ - m 0) + S⁻¹ 0 1 * (x - m 1) := by
    simp only [w, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Pi.sub_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one]
  have hw1 : w 1 = S⁻¹ 0 1 * (ρ - m 0) + S⁻¹ 1 1 * (x - m 1) := by
    simp only [w, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Pi.sub_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, hP10]
  have hd_fst : deriv (fun u ↦ u * bivariateGaussianDensity m S u x) ρ =
      (1 - ρ * w 0) * bivariateGaussianDensity m S ρ x := by
    have h' : HasDerivAt (fun u ↦ u * bivariateGaussianDensity m S u x) _ ρ :=
      (hasDerivAt_id ρ).mul (hasDerivAt_bivariateGaussianDensity_fst m hS ρ x)
    rw [h'.deriv, hw0]; simp only [id_eq]; ring
  have hd_snd : deriv (fun v ↦ (v - ρ) * bivariateGaussianDensity m S ρ v) x =
      (1 - (x - ρ) * w 1) * bivariateGaussianDensity m S ρ x := by
    have h' : HasDerivAt (fun v ↦ (v - ρ) * bivariateGaussianDensity m S ρ v) _ x :=
      ((hasDerivAt_id x).sub_const ρ).mul (hasDerivAt_bivariateGaussianDensity_snd m hS ρ x)
    rw [h'.deriv, hw1]; simp only [id_eq]; ring
  rw [fokkerPlanckRhs, hd_fst, hd_snd,
    show deriv (deriv (fun u ↦ bivariateGaussianDensity m S u x)) ρ =
        (w 0 ^ 2 - S⁻¹ 0 0) * bivariateGaussianDensity m S ρ x by
      rw [deriv2_neg_aff_mul (fun u ↦ hasDerivAt_bivariateGaussianDensity_fst m hS u x), hw0],
    show deriv (deriv (fun v ↦ bivariateGaussianDensity m S ρ v)) x =
        (w 1 ^ 2 - S⁻¹ 1 1) * bivariateGaussianDensity m S ρ x by
      rw [deriv2_neg_aff_mul (a := S⁻¹ 1 1) (b := S⁻¹ 0 1 * (ρ - m 0)) (m₀ := m 1)
        (fun v ↦ by simpa only [add_comm] using hasDerivAt_bivariateGaussianDensity_snd m hS ρ v),
        hw1]; ring]; ring

/-- Exact Fokker–Planck PDE Theorem for evolving bivariate Gaussian densities. -/
theorem hasDerivAt_bivariateGaussianDensity_ou (θ σ_ρ κ σ_X : ℝ) (m₀ : Fin 2 → ℝ)
    {S₀ : Matrix (Fin 2) (Fin 2) ℝ} (hS₀ : S₀.PosDef) {t : ℝ} (ht : 0 ≤ t) (ρ x : ℝ) :
    let f := fun s u v ↦
      bivariateGaussianDensity (ouMean θ κ m₀ s) (ouCov θ σ_ρ κ σ_X S₀ s) u v
    HasDerivAt (fun s ↦ f s ρ x) (fokkerPlanckRhs θ σ_ρ κ σ_X (f t) ρ x) t := by
  intro f; let A := ouRatingDrift θ κ; let D := ouRatingDiff σ_ρ σ_X
  let m := ouMean θ κ m₀; let S := ouCov θ σ_ρ κ σ_X S₀
  let S' := Matrix.generalLyapunovMap A (S t) + D
  let P := fun s ↦ (S s)⁻¹; let P' := -(P t * S' * P t)
  let z : Fin 2 → ℝ := ![ρ, x]; let y := fun s ↦ z - m s; let w := P t *ᵥ y t
  have hSt : (S t).PosDef := ouCov_posDef hS₀ ht
  have hSt_symm : (S t).IsSymm := hSt.isHermitian
  have hPt_symm : (P t).IsSymm := hSt_symm.inv; have hdet_pos : 0 < (S t).det := hSt.det_pos
  have hsqrt_deriv : HasDerivAt (fun s ↦ (Real.sqrt (S s).det)⁻¹)
      (-(1 / 2 : ℝ) * (P t * S').trace * (Real.sqrt (S t).det)⁻¹) t := by
    refine (((hasDerivAt_ouCov_det hS₀ ht).sqrt hdet_pos.ne').inv
      (Real.sqrt_pos.mpr hdet_pos).ne').congr_deriv ?_
    have hsqrt_ne : Real.sqrt (S t).det ≠ 0 := (Real.sqrt_pos.mpr hdet_pos).ne'
    rw [Real.sq_sqrt hdet_pos.le]; field
  have hm_entry : ∀ i : Fin 2, HasDerivAt (fun s ↦ m s i) ((A *ᵥ m t) i) t := fun i ↦ by
    simpa only [Function.comp_def, ContinuousLinearMap.proj_apply] using
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) i).hasFDerivAt.comp_hasDerivAt
        t (hasDerivAt_ouMean θ κ m₀ t)
  have hy_entry : ∀ i : Fin 2, HasDerivAt (fun s ↦ y s i) (-(A *ᵥ m t) i) t := fun i ↦
    ((hasDerivAt_const t (z i)).sub (hm_entry i)).congr_deriv (by simp)
  have hP_entry : ∀ i j : Fin 2, HasDerivAt (fun s ↦ P s i j) (P' i j) t :=
    hasDerivAt_ouCov_inv_entry hS₀ ht
  let Q : ℝ → ℝ := fun s ↦ y s ⬝ᵥ (P s *ᵥ y s)
  have hQ_deriv : HasDerivAt Q ((-2 * ((A *ᵥ m t) ⬝ᵥ w)) + y t ⬝ᵥ (P' *ᵥ y t)) t := by
    have hsum : HasDerivAt (fun s ↦ ∑ i : Fin 2, ∑ j : Fin 2, y s i * (P s i j * y s j))
        (∑ i : Fin 2, ∑ j : Fin 2, (-(A *ᵥ m t) i * (P t i j * y t j) +
          y t i * (P' i j * y t j + P t i j * -(A *ᵥ m t) j))) t :=
      HasDerivAt.fun_sum fun i _ ↦ HasDerivAt.fun_sum fun j _ ↦
        (hy_entry i).mul ((hP_entry i j).mul (hy_entry j))
    refine (hsum.congr_of_eventuallyEq (Eventually.of_forall fun s ↦ by
      simp only [Q, dotProduct, Matrix.mulVec, Finset.mul_sum])).congr_deriv ?_
    have hPt10 : P t 1 0 = P t 0 1 := (congrFun (congrFun hPt_symm.eq 1) 0).symm
    simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_two, w, hPt10]; ring
  have hPS_id : P t * S t = 1 := Matrix.nonsing_inv_mul (S t) hSt.det_pos.ne'.isUnit
  have hSP_id : S t * P t = 1 := Matrix.mul_nonsing_inv (S t) hSt.det_pos.ne'.isUnit
  have hP'_eq : P' = -(P t * A) - Aᵀ * P t - P t * D * P t := by
    calc P' = -(P t * A * (S t * P t) + (P t * S t) * Aᵀ * P t + P t * D * P t) := by
          simp only [P', S', Matrix.generalLyapunovMap_apply, Matrix.mul_add, Matrix.add_mul,
            Matrix.mul_assoc]
      _ = -(P t * A) - Aᵀ * P t - P t * D * P t := by
          rw [hSP_id, hPS_id, Matrix.mul_one, Matrix.one_mul]; abel
  have hQ_simpl : (-2 * ((A *ᵥ m t) ⬝ᵥ w)) + y t ⬝ᵥ (P' *ᵥ y t) =
      -2 * ((A *ᵥ z) ⬝ᵥ w) - w ⬝ᵥ (D *ᵥ w) := by
    rw [show y t ⬝ᵥ (P' *ᵥ y t) = -(y t ⬝ᵥ ((P t * A) *ᵥ y t)) -
        y t ⬝ᵥ ((Aᵀ * P t) *ᵥ y t) - y t ⬝ᵥ ((P t * D * P t) *ᵥ y t) by
        rw [hP'_eq, Matrix.sub_mulVec, Matrix.sub_mulVec, dotProduct_sub, dotProduct_sub,
          Matrix.neg_mulVec, dotProduct_neg],
      show y t ⬝ᵥ ((P t * A) *ᵥ y t) = (A *ᵥ y t) ⬝ᵥ w by
        rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose,
          hPt_symm.eq, dotProduct_comm],
      show y t ⬝ᵥ ((Aᵀ * P t) *ᵥ y t) = (A *ᵥ y t) ⬝ᵥ w by
        rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose,
          Matrix.transpose_transpose],
      show y t ⬝ᵥ ((P t * D * P t) *ᵥ y t) = w ⬝ᵥ (D *ᵥ w) by
        rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
          Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hPt_symm.eq]]
    have hdot : (A *ᵥ m t) ⬝ᵥ w + (A *ᵥ y t) ⬝ᵥ w = (A *ᵥ z) ⬝ᵥ w := by
      rw [← add_dotProduct, ← Matrix.mulVec_add]; simp only [y, add_sub_cancel]
    linarith
  have hexp_deriv : HasDerivAt (fun s ↦ Real.exp (-(1 / 2 : ℝ) * Q s))
      (((A *ᵥ z) ⬝ᵥ w + (1 / 2 : ℝ) * (w ⬝ᵥ (D *ᵥ w))) * Real.exp (-(1 / 2 : ℝ) * Q t)) t :=
    ((hQ_simpl ▸ hQ_deriv).const_mul (-(1 / 2 : ℝ))).exp.congr_deriv (by ring)
  have htr_PS' : (P t * S').trace = 2 * A.trace + (P t * D).trace := by
    have h1 : (P t * (A * S t)).trace = A.trace :=
      (Matrix.trace_mul_comm _ _).trans (by rw [Matrix.mul_assoc, hSP_id, Matrix.mul_one])
    have h2 : (P t * (S t * Aᵀ)).trace = A.trace := by
      rw [← Matrix.mul_assoc, hPS_id, Matrix.one_mul, Matrix.trace_transpose]
    rw [show P t * S' = P t * (A * S t) + P t * (S t * Aᵀ) + P t * D by
      simp only [S', Matrix.generalLyapunovMap_apply, Matrix.mul_add], Matrix.trace_add,
      Matrix.trace_add, h1, h2]; ring
  rw [show (fun s ↦ f s ρ x) = fun s ↦ ((2 * Real.pi)⁻¹ * (Real.sqrt (S s).det)⁻¹) *
      Real.exp (-(1 / 2 : ℝ) * Q s) from funext fun s ↦ by
      dsimp only [f]; rw [bivariateGaussianDensity]]
  refine ((hsqrt_deriv.const_mul (2 * Real.pi)⁻¹).mul hexp_deriv).congr_deriv ?_
  have hA_tr : A.trace = -(θ + κ) := by
    simp only [A, Matrix.trace, Matrix.diag, Fin.sum_univ_two, ouRatingDrift_apply,
      Fin.isValue, ↓reduceIte, one_ne_zero]; ring
  have hPD_tr : (P t * D).trace = P t 0 0 * σ_ρ ^ 2 + P t 1 1 * σ_X ^ 2 := by
    simp only [D, Matrix.trace, Matrix.diag, Fin.sum_univ_two, Matrix.mul_apply,
      ouRatingDiff_apply, Fin.isValue, ↓reduceIte, one_ne_zero]; ring
  have hAzw : (A *ᵥ z) ⬝ᵥ w = -θ * ρ * w 0 + κ * (ρ - x) * w 1 := by
    simp only [A, z, dotProduct, Matrix.mulVec, Fin.sum_univ_two, ouRatingDrift_apply,
      Fin.isValue, ↓reduceIte, one_ne_zero, Matrix.cons_val_zero, Matrix.cons_val_one]; ring
  have hwDw : w ⬝ᵥ (D *ᵥ w) = σ_ρ ^ 2 * w 0 ^ 2 + σ_X ^ 2 * w 1 ^ 2 := by
    simp only [D, dotProduct, Matrix.mulVec, Fin.sum_univ_two, ouRatingDiff_apply,
      Fin.isValue, ↓reduceIte, one_ne_zero]; ring
  rw [fokkerPlanckRhs_bivariateGaussianDensity θ σ_ρ κ σ_X (m t) hSt_symm ρ x,
    bivariateGaussianDensity, htr_PS', hA_tr, hPD_tr, hAzw, hwDw]
  change ((2 * Real.pi)⁻¹ * (-(1 / 2 : ℝ) * (2 * -(θ + κ) + (P t 0 0 * σ_ρ ^ 2 +
      P t 1 1 * σ_X ^ 2)) * (Real.sqrt (S t).det)⁻¹) * Real.exp (-(1 / 2 : ℝ) * Q t) +
    (2 * Real.pi)⁻¹ * (Real.sqrt (S t).det)⁻¹ * ((-θ * ρ * w 0 + κ * (ρ - x) * w 1 +
      1 / 2 * (σ_ρ ^ 2 * w 0 ^ 2 + σ_X ^ 2 * w 1 ^ 2)) * Real.exp (-(1 / 2 : ℝ) * Q t))) =
    ((2 * Real.pi)⁻¹ * (Real.sqrt (S t).det)⁻¹ * Real.exp (-(1 / 2 : ℝ) * Q t)) * _; ring

end OUFlowsAndFokkerPlanck

/-! ### 3. Stationary Gaussian Covariance, Long-Time Convergence, and Measure Uniqueness -/

section StationaryUniqueness

/-- Stationary covariance matrix `S_∞` solving `A * S + S * Aᵀ + D = 0`. -/
noncomputable def ouStationaryCov (θ σ_ρ κ σ_X : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  let s00 := σ_ρ ^ 2 / (2 * θ); let s01 := κ / (θ + κ) * s00; let s11 := s01 + σ_X ^ 2 / (2 * κ)
  Matrix.of fun i j ↦ if i = 0 then (if j = 0 then s00 else s01) else (if j = 0 then s01 else s11)

@[simp, grind =] theorem ouStationaryCov_apply_00 (θ σ_ρ κ σ_X : ℝ) :
    ouStationaryCov θ σ_ρ κ σ_X 0 0 = σ_ρ ^ 2 / (2 * θ) := by rfl
@[simp, grind =] theorem ouStationaryCov_apply_01 (θ σ_ρ κ σ_X : ℝ) :
    ouStationaryCov θ σ_ρ κ σ_X 0 1 = κ / (θ + κ) * (σ_ρ ^ 2 / (2 * θ)) := by rfl
@[simp, grind =] theorem ouStationaryCov_apply_10 (θ σ_ρ κ σ_X : ℝ) :
    ouStationaryCov θ σ_ρ κ σ_X 1 0 = κ / (θ + κ) * (σ_ρ ^ 2 / (2 * θ)) := by rfl
@[simp, grind =] theorem ouStationaryCov_apply_11 (θ σ_ρ κ σ_X : ℝ) :
    ouStationaryCov θ σ_ρ κ σ_X 1 1 =
      κ / (θ + κ) * (σ_ρ ^ 2 / (2 * θ)) + σ_X ^ 2 / (2 * κ) := by rfl

/-- Symmetry of `ouStationaryCov`. -/
theorem ouStationaryCov_isSymm (θ σ_ρ κ σ_X : ℝ) : (ouStationaryCov θ σ_ρ κ σ_X).IsSymm := by
  ext i j; fin_cases i <;> fin_cases j <;> simp

private lemma ouStationaryCov_quad {θ κ : ℝ} (hθ : θ ≠ 0) (hκ : κ ≠ 0) (hθκ : θ + κ ≠ 0)
    (σ_ρ σ_X : ℝ) (v : Fin 2 → ℝ) :
    v ⬝ᵥ (ouStationaryCov θ σ_ρ κ σ_X *ᵥ v) =
      (σ_ρ ^ 2 / (2 * θ)) * (v 0 + κ / (θ + κ) * v 1) ^ 2 +
        (σ_X ^ 2 / (2 * κ) + θ * κ / (θ + κ) ^ 2 * (σ_ρ ^ 2 / (2 * θ))) * v 1 ^ 2 := by
  simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_two, ouStationaryCov_apply_00,
    ouStationaryCov_apply_01, ouStationaryCov_apply_10, ouStationaryCov_apply_11]; field_simp; ring

/-- Positive semidefiniteness of `ouStationaryCov` for `θ > 0` and `κ > 0`. -/
theorem ouStationaryCov_posSemidef {θ κ : ℝ} (hθ : 0 < θ) (hκ : 0 < κ) (σ_ρ σ_X : ℝ) :
    (ouStationaryCov θ σ_ρ κ σ_X).PosSemidef := by
  refine Matrix.posSemidef_iff_dotProduct_mulVec.mpr
    ⟨ouStationaryCov_isSymm θ σ_ρ κ σ_X, fun v ↦ ?_⟩
  rw [star_trivial, ouStationaryCov_quad hθ.ne' hκ.ne' (by positivity)]; positivity

/-- Positive definiteness of `ouStationaryCov` for `θ > 0, κ > 0, σ_ρ ≠ 0, σ_X ≠ 0`. -/
theorem ouStationaryCov_posDef {θ κ : ℝ} (hθ : 0 < θ) (hκ : 0 < κ) {σ_ρ σ_X : ℝ}
    (hσ_ρ : σ_ρ ≠ 0) (hσ_X : σ_X ≠ 0) : (ouStationaryCov θ σ_ρ κ σ_X).PosDef := by
  refine Matrix.posDef_iff_dotProduct_mulVec.mpr ⟨ouStationaryCov_isSymm θ σ_ρ κ σ_X, fun v hv ↦ ?_⟩
  have hs00 : 0 < σ_ρ ^ 2 / (2 * θ) := div_pos (sq_pos_of_ne_zero hσ_ρ) (by positivity)
  rw [star_trivial, ouStationaryCov_quad hθ.ne' hκ.ne' (by positivity)]
  by_cases hv1 : v 1 = 0
  · simp only [hv1, mul_zero, add_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow]
    exact mul_pos hs00 (sq_pos_of_ne_zero fun h0 ↦ hv (by ext i; fin_cases i <;> assumption))
  · linarith [mul_nonneg hs00.le (sq_nonneg (v 0 + κ / (θ + κ) * v 1)),
      mul_pos (add_pos_of_pos_of_nonneg (div_pos (sq_pos_of_ne_zero hσ_X) (by positivity))
        (by positivity) : 0 < σ_X ^ 2 / (2 * κ) + θ * κ / (θ + κ) ^ 2 * (σ_ρ ^ 2 / (2 * θ)))
        (sq_pos_of_ne_zero hv1)]

/-- `ouStationaryCov` solves the continuous-time Lyapunov equation `A * S + S * Aᵀ + D = 0`. -/
theorem generalLyapunovMap_ouStationaryCov_add_ouRatingDiff {θ κ : ℝ} (hθ : θ ≠ 0) (hκ : κ ≠ 0)
    (hθκ : θ + κ ≠ 0) (σ_ρ σ_X : ℝ) :
    Matrix.generalLyapunovMap (ouRatingDrift θ κ) (ouStationaryCov θ σ_ρ κ σ_X) +
      ouRatingDiff σ_ρ σ_X = 0 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp only [Matrix.add_apply,
    Matrix.generalLyapunovMap_apply, Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_two,
    ouRatingDrift_apply, ouRatingDiff_apply, ouStationaryCov, Matrix.of_apply, Matrix.zero_apply,
    Fin.isValue, Fin.zero_eta, Fin.mk_one, ↓reduceIte, one_ne_zero] <;> (field_simp; ring)

private lemma generalLyapunovMap_neg_ouStationaryCov {θ κ : ℝ} (hθ : 0 < θ) (hκ : 0 < κ)
    (σ_ρ σ_X : ℝ) :
    Matrix.generalLyapunovMap (-ouRatingDrift θ κ) (ouStationaryCov θ σ_ρ κ σ_X) =
      ouRatingDiff σ_ρ σ_X := by
  rw [Matrix.generalLyapunovMap_apply, Matrix.neg_mul, Matrix.transpose_neg, Matrix.mul_neg,
    ← neg_add, ← Matrix.generalLyapunovMap_apply, eq_neg_of_add_eq_zero_left
      (generalLyapunovMap_ouStationaryCov_add_ouRatingDiff hθ.ne' hκ.ne' (by positivity) σ_ρ σ_X),
    neg_neg]

/-- Explicit closed-form matrix exponential of `t • ouRatingDrift θ κ`. -/
noncomputable def ouExpMat (θ κ t : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  if θ = κ then Matrix.of fun i j ↦ if i = 0 then (if j = 0 then Real.exp (-θ * t) else 0)
    else (if j = 0 then θ * t * Real.exp (-θ * t) else Real.exp (-θ * t))
  else Matrix.of fun i j ↦ if i = 0 then (if j = 0 then Real.exp (-θ * t) else 0)
    else (if j = 0 then κ / (κ - θ) * (Real.exp (-θ * t) - Real.exp (-κ * t))
      else Real.exp (-κ * t))

section ExpAsymptotics

open scoped Matrix.Norms.L2Operator

private theorem hasDerivAt_ouExpMat (θ κ s : ℝ) :
    HasDerivAt (ouExpMat θ κ) (ouRatingDrift θ κ * ouExpMat θ κ s) s := by
  have hsum : ∀ M : Matrix (Fin 2) (Fin 2) ℝ,
      M = ∑ i : Fin 2, ∑ j : Fin 2, M i j • Matrix.single i j (1 : ℝ) := fun M ↦ by
    conv_lhs => rw [Matrix.matrix_eq_sum_single M]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by
      rw [Matrix.smul_single, smul_eq_mul, mul_one]
  have hentry : ∀ i j : Fin 2,
      HasDerivAt (fun u ↦ ouExpMat θ κ u i j) ((ouRatingDrift θ κ * ouExpMat θ κ s) i j) s := by
    intro i j
    have hexp1 : HasDerivAt (fun u ↦ Real.exp (-θ * u)) (-θ * Real.exp (-θ * s)) s :=
      (((hasDerivAt_id' s).const_mul (-θ)).exp).congr_deriv (by ring)
    by_cases hθκ : θ = κ
    · subst hθκ
      have hlin : HasDerivAt (fun u ↦ θ * u * Real.exp (-θ * u))
          (θ * Real.exp (-θ * s) - θ * (θ * s * Real.exp (-θ * s))) s :=
        (((hasDerivAt_id' s).const_mul θ).mul hexp1).congr_deriv (by ring)
      fin_cases i <;> fin_cases j <;> simp only [ouExpMat, ↓reduceIte, Matrix.of_apply,
        Matrix.mul_apply, Fin.sum_univ_two, ouRatingDrift_apply, Fin.isValue, Fin.zero_eta,
        Fin.mk_one, one_ne_zero, mul_zero, zero_mul, add_zero, zero_add]
      exacts [by simpa only [neg_mul] using hexp1, hasDerivAt_const s 0,
        hlin.congr_deriv (by ring), hexp1]
    · have hexp2 : HasDerivAt (fun u ↦ Real.exp (-κ * u)) (-κ * Real.exp (-κ * s)) s :=
        (((hasDerivAt_id' s).const_mul (-κ)).exp).congr_deriv (by ring)
      fin_cases i <;> fin_cases j <;> simp only [ouExpMat, hθκ, ↓reduceIte, Matrix.of_apply,
        Matrix.mul_apply, Fin.sum_univ_two, ouRatingDrift_apply, Fin.isValue, Fin.zero_eta,
        Fin.mk_one, one_ne_zero, mul_zero, zero_mul, add_zero, zero_add]
      exacts [hexp1, hasDerivAt_const s 0, ((hexp1.sub hexp2).const_mul (κ / (κ - θ))).congr_deriv
        (by have hne : κ - θ ≠ 0 := sub_ne_zero.mpr (Ne.symm hθκ); field_simp; ring), hexp2]
  rw [hsum (ouRatingDrift θ κ * ouExpMat θ κ s)]
  exact (HasDerivAt.fun_sum fun i _ ↦ HasDerivAt.fun_sum fun j _ ↦
    (hentry i j).smul_const (Matrix.single i j (1 : ℝ))).congr_of_eventuallyEq
    (Eventually.of_forall fun u ↦ hsum (ouExpMat θ κ u))

/-- Closed-form matrix exponential of `t • ouRatingDrift θ κ`. -/
theorem exp_smul_ouRatingDrift_eq (θ κ t : ℝ) :
    NormedSpace.exp (t • ouRatingDrift θ κ) = ouExpMat θ κ t := by
  let A := ouRatingDrift θ κ
  let F : ℝ → Matrix (Fin 2) (Fin 2) ℝ := fun s ↦ NormedSpace.exp (-s • A) * ouExpMat θ κ s
  have hE : ∀ s : ℝ, HasDerivAt (fun u ↦ NormedSpace.exp (-u • A))
      (NormedSpace.exp (-s • A) * (-A)) s := fun s ↦
    ((hasDerivAt_exp_smul_const (-A) s).congr_of_eventuallyEq
      (Eventually.of_forall fun u ↦ by rw [neg_smul, ← smul_neg])).congr_deriv
      (by rw [neg_smul, ← smul_neg])
  have hF : ∀ s : ℝ, HasDerivAt F 0 s := fun s ↦
    ((hE s).mul (hasDerivAt_ouExpMat θ κ s)).congr_deriv
      (by dsimp only [A]; rw [Matrix.mul_neg, Matrix.neg_mul, Matrix.mul_assoc]; simp)
  have hFt : NormedSpace.exp (-t • A) * ouExpMat θ κ t = 1 :=
    (is_const_of_deriv_eq_zero (fun s ↦ (hF s).differentiableAt) (fun s ↦ (hF s).deriv) t 0).trans
      (by
        have hM0 : ouExpMat θ κ 0 = 1 := by
          ext i j; by_cases hθκ : θ = κ <;> fin_cases i <;> fin_cases j <;> simp [ouExpMat, hθκ]
        simp [F, NormedSpace.exp_zero, hM0])
  calc NormedSpace.exp (t • A) = (NormedSpace.exp (t • A) * NormedSpace.exp (-t • A)) *
      ouExpMat θ κ t := by rw [Matrix.mul_assoc, hFt, Matrix.mul_one]
    _ = ouExpMat θ κ t := by rw [← Matrix.exp_add_of_commute _ _ (by simp [Commute, SemiconjBy]),
        ← add_smul, add_neg_cancel, zero_smul, NormedSpace.exp_zero, Matrix.one_mul]

/-- Exponential decay `NormedSpace.exp (t • ouRatingDrift θ κ) → 0` as `t → ∞`. -/
theorem tendsto_exp_smul_ouRatingDrift_atTop {θ κ : ℝ} (hθ : 0 < θ) (hκ : 0 < κ) :
    Tendsto (fun t : ℝ ↦ NormedSpace.exp (t • ouRatingDrift θ κ)) atTop (𝓝 0) := by
  simp_rw [show ∀ t : ℝ, NormedSpace.exp (t • ouRatingDrift θ κ) =
      ((ouExpMat θ κ t 0 0 • Matrix.single (0 : Fin 2) (0 : Fin 2) (1 : ℝ) +
        ouExpMat θ κ t 0 1 • Matrix.single (0 : Fin 2) (1 : Fin 2) (1 : ℝ)) +
        ouExpMat θ κ t 1 0 • Matrix.single (1 : Fin 2) (0 : Fin 2) (1 : ℝ)) +
        ouExpMat θ κ t 1 1 • Matrix.single (1 : Fin 2) (1 : Fin 2) (1 : ℝ) from fun t ↦ by
    rw [exp_smul_ouRatingDrift_eq]; conv_lhs => rw [Matrix.matrix_eq_sum_single (ouExpMat θ κ t)]
    simp only [Fin.sum_univ_two, Matrix.smul_single, smul_eq_mul, mul_one]; abel]
  have hexp (c : ℝ) (hc : 0 < c) : Tendsto (fun t ↦ Real.exp (-c * t)) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp ((tendsto_const_mul_atBot_of_neg (neg_lt_zero.mpr hc)).mpr
      tendsto_id)
  have hlin_θ : Tendsto (fun t ↦ θ * t * Real.exp (-θ * t)) atTop (𝓝 0) :=
    ((Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1).comp
      (tendsto_id.const_mul_atTop hθ)).congr fun t ↦ by
      simp only [Function.comp_apply, id_eq, pow_one, mul_assoc]
      rw [show -(θ * t) = -θ * t by ring]
  have hentry : ∀ i j : Fin 2, Tendsto (fun t ↦ ouExpMat θ κ t i j) atTop (𝓝 0) := by
    intro i j; by_cases hθκ : θ = κ
    · subst hθκ; fin_cases i <;> fin_cases j <;>
        simp only [ouExpMat, ↓reduceIte, Matrix.of_apply, Fin.zero_eta, Fin.mk_one, one_ne_zero]
      exacts [hexp θ hθ, tendsto_const_nhds, hlin_θ, hexp θ hθ]
    · fin_cases i <;> fin_cases j <;> simp only [ouExpMat, hθκ, ↓reduceIte, Matrix.of_apply,
        Fin.zero_eta, Fin.mk_one, one_ne_zero]
      · exact hexp θ hθ
      · exact tendsto_const_nhds
      · simpa only [sub_zero, mul_zero] using ((hexp θ hθ).sub (hexp κ hκ)).const_mul (κ / (κ - θ))
      · exact hexp κ hκ
  simpa only [zero_smul, add_zero] using
    ((((hentry 0 0).smul_const (Matrix.single (0 : Fin 2) (0 : Fin 2) (1 : ℝ))).add
      ((hentry 0 1).smul_const (Matrix.single (0 : Fin 2) (1 : Fin 2) (1 : ℝ)))).add
      ((hentry 1 0).smul_const (Matrix.single (1 : Fin 2) (0 : Fin 2) (1 : ℝ)))).add
      ((hentry 1 1).smul_const (Matrix.single (1 : Fin 2) (1 : Fin 2) (1 : ℝ)))

private lemma tendsto_exp_smul_ouRatingDrift_transpose_atTop {θ κ : ℝ} (hθ : 0 < θ) (hκ : 0 < κ) :
    Tendsto (fun t : ℝ ↦ (NormedSpace.exp (t • ouRatingDrift θ κ))ᵀ) atTop
      (𝓝 (0 : Matrix (Fin 2) (Fin 2) ℝ)) := by
  let T := (Matrix.transposeLinearEquiv (Fin 2) (Fin 2) ℝ ℝ).toLinearMap.toContinuousLinearMap
  have hT : Tendsto (fun t ↦ T (NormedSpace.exp (t • ouRatingDrift θ κ))) atTop (𝓝 (T 0)) :=
    (T.continuous.tendsto 0).comp (tendsto_exp_smul_ouRatingDrift_atTop hθ hκ)
  rwa [map_zero] at hT

/-- Lyapunov uniqueness for `ouRatingDrift`. -/
theorem eq_ouStationaryCov_of_generalLyapunovMap_eq {θ κ : ℝ} (hθ : 0 < θ) (hκ : 0 < κ)
    {σ_ρ σ_X : ℝ} {S : Matrix (Fin 2) (Fin 2) ℝ}
    (hS : Matrix.generalLyapunovMap (ouRatingDrift θ κ) S + ouRatingDiff σ_ρ σ_X = 0) :
    S = ouStationaryCov θ σ_ρ κ σ_X :=
  Matrix.eq_of_generalLyapunovMap_eq_of_tendsto_exp (by
    have h0 := eq_neg_of_add_eq_zero_left hS
    rw [Matrix.generalLyapunovMap_apply, Matrix.neg_mul, Matrix.transpose_neg, Matrix.mul_neg,
      ← neg_add, ← Matrix.generalLyapunovMap_apply, h0, neg_neg])
    (generalLyapunovMap_neg_ouStationaryCov hθ hκ σ_ρ σ_X) (by
      simpa only [neg_smul, smul_neg, neg_neg] using tendsto_exp_smul_ouRatingDrift_atTop hθ hκ)

/-- Long-time convergence `ouMean θ κ m₀ t → 0` as `t → ∞`. -/
theorem tendsto_ouMean_atTop {θ κ : ℝ} (hθ : 0 < θ) (hκ : 0 < κ) (m₀ : Fin 2 → ℝ) :
    Tendsto (ouMean θ κ m₀) atTop (𝓝 0) := by
  rw [show ouMean θ κ m₀ = mulVecCLM m₀ ∘ fun t : ℝ ↦ NormedSpace.exp (t • ouRatingDrift θ κ) from
    funext fun _ ↦ rfl, show (0 : Fin 2 → ℝ) = mulVecCLM m₀ 0 from (map_zero _).symm]
  exact ((mulVecCLM m₀).continuous.tendsto 0).comp (tendsto_exp_smul_ouRatingDrift_atTop hθ hκ)

/-- Long-time convergence `ouCov θ σ_ρ κ σ_X S₀ t → ouStationaryCov θ σ_ρ κ σ_X` as `t → ∞`. -/
theorem tendsto_ouCov_atTop {θ κ : ℝ} (hθ : 0 < θ) (hκ : 0 < κ)
    (σ_ρ σ_X : ℝ) (S₀ : Matrix (Fin 2) (Fin 2) ℝ) :
    Tendsto (ouCov θ σ_ρ κ σ_X S₀) atTop (𝓝 (ouStationaryCov θ σ_ρ κ σ_X)) := by
  have hE := tendsto_exp_smul_ouRatingDrift_atTop hθ hκ
  have hhom : Tendsto (fun t : ℝ ↦ NormedSpace.exp (t • ouRatingDrift θ κ) * S₀ *
      (NormedSpace.exp (t • ouRatingDrift θ κ))ᵀ) atTop (𝓝 (0 : Matrix (Fin 2) (Fin 2) ℝ)) := by
    simpa only [Matrix.zero_mul] using
      (hE.mul_const S₀).mul (tendsto_exp_smul_ouRatingDrift_transpose_atTop hθ hκ)
  rw [show ouCov θ σ_ρ κ σ_X S₀ = fun t : ℝ ↦
      NormedSpace.exp (t • ouRatingDrift θ κ) * S₀ * (NormedSpace.exp (t • ouRatingDrift θ κ))ᵀ +
        Matrix.duhamelCov (-(ouRatingDrift θ κ)) (ouRatingDiff σ_ρ σ_X) t from funext fun _ ↦ rfl]
  simpa only [zero_add] using hhom.add (Matrix.tendsto_duhamelCov_of_generalLyapunovMap_eq
    (generalLyapunovMap_neg_ouStationaryCov hθ hκ σ_ρ σ_X) (by
      simpa only [neg_smul, smul_neg, neg_neg] using hE))

/-- Invariance of `ouStationaryCov` under the OU covariance flow for all `t : ℝ`. -/
theorem ouCov_ouStationaryCov_eq {θ κ : ℝ} (hθ : 0 < θ) (hκ : 0 < κ) (σ_ρ σ_X t : ℝ) :
    ouCov θ σ_ρ κ σ_X (ouStationaryCov θ σ_ρ κ σ_X) t = ouStationaryCov θ σ_ρ κ σ_X := by
  rw [ouCov, Matrix.duhamelCov_eq_sub_of_generalLyapunovMap_eq
    (generalLyapunovMap_neg_ouStationaryCov hθ hκ σ_ρ σ_X) t]
  simp only [neg_smul, smul_neg, neg_neg, Matrix.transpose_neg, ← Matrix.transpose_smul,
    ← Matrix.exp_transpose]; abel

end ExpAsymptotics

/-- The stationary bivariate Gaussian density is a pointwise stationary solution to the
Fokker–Planck PDE. -/
theorem fokkerPlanckRhs_stationary_eq_zero {θ κ : ℝ} (hθ : 0 < θ) (hκ : 0 < κ) {σ_ρ σ_X : ℝ}
    (hσ_ρ : σ_ρ ≠ 0) (hσ_X : σ_X ≠ 0) (ρ x : ℝ) :
    fokkerPlanckRhs θ σ_ρ κ σ_X
      (bivariateGaussianDensity 0 (ouStationaryCov θ σ_ρ κ σ_X)) ρ x = 0 := by
  let S_inf := ouStationaryCov θ σ_ρ κ σ_X
  have hpde := hasDerivAt_bivariateGaussianDensity_ou θ σ_ρ κ σ_X 0
    (ouStationaryCov_posDef hθ hκ hσ_ρ hσ_X) (t := 0) le_rfl ρ x
  dsimp only at hpde
  rw [show (fun s ↦ bivariateGaussianDensity (ouMean θ κ 0 s)
      (ouCov θ σ_ρ κ σ_X S_inf s) ρ x) = fun _ ↦ bivariateGaussianDensity 0 S_inf ρ x from
    funext fun s ↦ by rw [show ouMean θ κ 0 s = 0 by simp [ouMean],
      ouCov_ouStationaryCov_eq hθ hκ σ_ρ σ_X s]] at hpde
  exact (by simpa only [ouMean_zero, ouCov_zero] using hpde : HasDerivAt
    (fun _ : ℝ ↦ bivariateGaussianDensity 0 S_inf ρ x) _ 0).unique (hasDerivAt_const 0 _)

/-- `multivariateGaussian 0 (ouStationaryCov θ σ_ρ κ σ_X)` is invariant under
`ouTransitionMeasure θ σ_ρ κ σ_X t` for every `t ≥ 0`. -/
theorem ouTransitionMeasure_stationary {θ κ : ℝ} (hθ : 0 < θ) (hκ : 0 < κ)
    (σ_ρ σ_X : ℝ) {t : ℝ} (ht : 0 ≤ t) :
    ouTransitionMeasure θ σ_ρ κ σ_X t
        (multivariateGaussian 0 (ouStationaryCov θ σ_ρ κ σ_X)) =
      multivariateGaussian 0 (ouStationaryCov θ σ_ρ κ σ_X) := by
  rw [ouTransitionMeasure_multivariateGaussian θ σ_ρ κ σ_X 0
      (ouStationaryCov_posSemidef hθ hκ σ_ρ σ_X) ht,
    show (0 : EuclideanSpace ℝ (Fin 2)).ofLp = 0 from rfl,
    show ouMean θ κ 0 t = 0 by simp [ouMean], ouCov_ouStationaryCov_eq hθ hκ σ_ρ σ_X t]; rfl

/-- Measure-level uniqueness of the stationary OU distribution via `charFun`. -/
theorem eq_multivariateGaussian_ouStationaryCov_of_stationary {θ κ : ℝ} (hθ : 0 < θ) (hκ : 0 < κ)
    (σ_ρ σ_X : ℝ) (μ : Measure (EuclideanSpace ℝ (Fin 2))) [IsProbabilityMeasure μ]
    (hstat : ∀ t ≥ 0, ouTransitionMeasure θ σ_ρ κ σ_X t μ = μ) :
    μ = multivariateGaussian 0 (ouStationaryCov θ σ_ρ κ σ_X) := by
  let A := ouRatingDrift θ κ; let D := ouRatingDiff σ_ρ σ_X
  let S_inf := ouStationaryCov θ σ_ρ κ σ_X; refine Measure.ext_of_charFun ?_; ext ξ
  have hchar_eq : ∀ t ≥ 0, charFun μ ξ =
      charFun μ ((NormedSpace.exp (t • A))ᵀ.toEuclideanLin ξ) *
        charFun (multivariateGaussian 0 (Matrix.duhamelCov (-A) D t)) ξ := fun t ht ↦ by
    conv_lhs => rw [← hstat t ht, ouTransitionMeasure]
    rw [charFun_conv]; congr 1
    rw [charFun_apply, charFun_apply, integral_map (by fun_prop) (by fun_prop)]
    congr 1; ext x; congr 2
    have h1 : ((NormedSpace.exp (t • A)).toEuclideanLin x).ofLp =
        NormedSpace.exp (t • A) *ᵥ x.ofLp := by
      simpa only [Matrix.toLin'_apply] using
        Matrix.ofLp_toLpLin (p := 2) (q := 2) (NormedSpace.exp (t • A)) x
    have h2 : ((NormedSpace.exp (t • A))ᵀ.toEuclideanLin ξ).ofLp =
        (NormedSpace.exp (t • A))ᵀ *ᵥ ξ.ofLp := by
      simpa only [Matrix.toLin'_apply] using
        Matrix.ofLp_toLpLin (p := 2) (q := 2) (NormedSpace.exp (t • A))ᵀ ξ
    rw [EuclideanSpace.inner_eq_star_dotProduct, EuclideanSpace.inner_eq_star_dotProduct,
      star_trivial, star_trivial, h1, h2, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose,
      dotProduct_comm]
  have hlim1 : Tendsto (fun t : ℝ ↦ charFun μ ((NormedSpace.exp (t • A))ᵀ.toEuclideanLin ξ))
      atTop (𝓝 1) := by
    rw [show (1 : ℂ) = charFun μ 0 by simp [charFun_zero]]
    refine continuous_charFun.continuousAt.tendsto.comp ?_
    open scoped Matrix.Norms.L2Operator in
    let ψ : Matrix (Fin 2) (Fin 2) ℝ →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
      ({ toFun := fun M ↦ M.toEuclideanLin ξ
         map_add' := fun M N ↦ by ext i; simp [Matrix.toLpLin_apply]
         map_smul' := fun c M ↦ by ext i; simp [Matrix.toLpLin_apply] } :
        Matrix (Fin 2) (Fin 2) ℝ →ₗ[ℝ] EuclideanSpace ℝ (Fin 2)).toContinuousLinearMap
    change Tendsto (ψ ∘ fun t : ℝ ↦ (NormedSpace.exp (t • A))ᵀ) atTop (𝓝 0)
    simpa only [Function.comp_def, map_zero] using
      (ψ.continuous.tendsto 0).comp (tendsto_exp_smul_ouRatingDrift_transpose_atTop hθ hκ)
  have hduh : Tendsto (Matrix.duhamelCov (-A) D) atTop (𝓝 S_inf) :=
    Matrix.tendsto_duhamelCov_of_generalLyapunovMap_eq
      (generalLyapunovMap_neg_ouStationaryCov hθ hκ σ_ρ σ_X) (by
        simpa only [neg_smul, smul_neg, neg_neg] using tendsto_exp_smul_ouRatingDrift_atTop hθ hκ)
  have hlim2 : Tendsto (fun t : ℝ ↦ charFun (multivariateGaussian 0 (Matrix.duhamelCov (-A) D t)) ξ)
      atTop (𝓝 (charFun (multivariateGaussian 0 S_inf) ξ)) := by
    have hev : ∀ᶠ t in atTop, charFun (multivariateGaussian 0 (Matrix.duhamelCov (-A) D t)) ξ =
        Complex.exp (-((ξ.ofLp ⬝ᵥ (Matrix.duhamelCov (-A) D t *ᵥ ξ.ofLp) : ℝ) : ℂ) / 2) := by
      filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht; dsimp only [A, D]
      rw [charFun_multivariateGaussian (duhamelCov_ouRatingDiff_posSemidef θ σ_ρ κ σ_X ht)]
      simp only [inner_zero_right, Complex.ofReal_zero, zero_mul, zero_sub, neg_div]
    dsimp only [S_inf]; rw [charFun_multivariateGaussian (ouStationaryCov_posSemidef hθ hκ σ_ρ σ_X)]
    simp only [inner_zero_right, Complex.ofReal_zero, zero_mul, zero_sub]
    refine Tendsto.congr' (hev.mono fun _ h ↦ h.symm) ?_
    have hq : Tendsto (fun t ↦ ξ.ofLp ⬝ᵥ (Matrix.duhamelCov (-A) D t *ᵥ ξ.ofLp)) atTop
        (𝓝 (ξ.ofLp ⬝ᵥ (S_inf *ᵥ ξ.ofLp))) := ((quadCLM ξ.ofLp).continuous.tendsto _).comp hduh
    have hlim_exp := Complex.continuous_exp.continuousAt.tendsto.comp
      (((Complex.continuous_ofReal.continuousAt.tendsto.comp hq).neg).div_const 2)
    simpa only [Function.comp_def, S_inf, neg_div] using hlim_exp
  exact tendsto_nhds_unique
    (tendsto_const_nhds.congr' (eventually_ge_atTop (0 : ℝ) |>.mono hchar_eq))
    (by simpa only [one_mul] using hlim1.mul hlim2)

end StationaryUniqueness

/-! ### 4. Self-Consistent McKean–Vlasov Threshold, Witness, and Conditional Variance -/

section SelfConsistentThreshold

/-- Standard deviation of the rating marginal: `σ(S) = √(S₁₁)`. -/
noncomputable def ratingStd (S : Matrix (Fin 2) (Fin 2) ℝ) : ℝ := Real.sqrt (S 1 1)
/-- Skill–rating correlation: `r(S) = S₀₁ / (√(S₀₀) * √(S₁₁))`. -/
noncomputable def skillRatingCorr (S : Matrix (Fin 2) (Fin 2) ℝ) : ℝ :=
  S 0 1 / (Real.sqrt (S 0 0) * Real.sqrt (S 1 1))
/-- Self-consistent squared rating diffusion coefficient. -/
noncomputable def selfConsistentDiffSq (σ_M κ η : ℝ) (S : Matrix (Fin 2) (Fin 2) ℝ) : ℝ :=
  κ ^ 2 * (σ_M ^ 2 + (1 - skillRatingCorr S ^ 2) +
    (1 - η ^ 2) * (skillRatingCorr S - ratingStd S) ^ 2)

private lemma selfConsistentDiffSq_sub_eq {θ κ : ℝ} (σ_M η : ℝ) (σ_X : ℝ) (hθ : 0 < θ)
    (hκ : 0 < κ) {S : Matrix (Fin 2) (Fin 2) ℝ} (hs00 : S 0 0 = 1) (hs01 : S 0 1 = κ / (θ + κ))
    (hs11 : S 1 1 = κ / (θ + κ) + σ_X ^ 2 / (2 * κ)) :
    (κ / (θ + κ) + σ_X ^ 2 / (2 * κ)) * (σ_X ^ 2 - selfConsistentDiffSq σ_M κ η S) =
      κ * ((2 - κ * (1 - η ^ 2)) * (σ_X ^ 2 / (2 * κ)) ^ 2 +
        (2 * (κ / (θ + κ)) - κ * (σ_M ^ 2 + 1)) * (σ_X ^ 2 / (2 * κ)) -
        κ * (κ / (θ + κ)) * (σ_M ^ 2 + 1 - κ / (θ + κ))) := by
  have hs11_pos : 0 < S 1 1 := by rw [hs11]; positivity
  have hsqrt11 : Real.sqrt (S 1 1) ^ 2 = S 1 1 := Real.sq_sqrt hs11_pos.le
  have hsqrt_ne : Real.sqrt (S 1 1) ≠ 0 := (Real.sqrt_pos.mpr hs11_pos).ne'
  rw [selfConsistentDiffSq, skillRatingCorr, ratingStd, hs00, hs01, Real.sqrt_one, one_mul,
    show (κ / (θ + κ)) / Real.sqrt (S 1 1) - Real.sqrt (S 1 1) =
      (κ / (θ + κ) - S 1 1) / Real.sqrt (S 1 1) by field_simp; rw [hsqrt11]]
  simp_rw [div_pow, hsqrt11, hs11]
  have hdenom : κ / (θ + κ) + σ_X ^ 2 / (2 * κ) ≠ 0 := hs11 ▸ hs11_pos.ne'
  field_simp; ring

private lemma selfConsistent_quadratic_reduction {θ σ_ρ κ σ_M η : ℝ}
    (hθ : 0 < θ) (hκ : 0 < κ) (hσ_M : 0 < σ_M) (hη : η ∈ Set.Ico (0 : ℝ) 1)
    (hσ_ρ : σ_ρ ^ 2 = 2 * θ) {S : Matrix (Fin 2) (Fin 2) ℝ} (hS : S.PosSemidef) (σ_X : ℝ) :
    (Matrix.generalLyapunovMap (ouRatingDrift θ κ) S + ouRatingDiff σ_ρ σ_X = 0 ∧
        σ_X ^ 2 = selfConsistentDiffSq σ_M κ η S) ↔
      (S = ouStationaryCov θ σ_ρ κ σ_X ∧
        let s01 := κ / (θ + κ); let y := σ_X ^ 2 / (2 * κ)
        0 < y ∧ (2 - κ * (1 - η ^ 2)) * y ^ 2 + (2 * s01 - κ * (σ_M ^ 2 + 1)) * y -
            κ * s01 * (σ_M ^ 2 + 1 - s01) = 0) := by
  let s01 : ℝ := κ / (θ + κ); have hs01_pos : 0 < s01 := by positivity
  have hη2 : η ^ 2 < 1 := by nlinarith [hη.1, hη.2]
  constructor
  · rintro ⟨hlyap, hsig⟩
    have hSeq := eq_ouStationaryCov_of_generalLyapunovMap_eq hθ hκ hlyap
    have hs00 : S 0 0 = 1 := by rw [hSeq, ouStationaryCov_apply_00, hσ_ρ]; field_simp
    have hs01_eq : S 0 1 = s01 := by
      rw [hSeq, ouStationaryCov_apply_01, hσ_ρ]; simp only [s01]; field_simp
    have hs11_eq : S 1 1 = s01 + σ_X ^ 2 / (2 * κ) := by
      rw [hSeq, ouStationaryCov_apply_11, hσ_ρ]; simp only [s01]; field_simp
    have hr_bound : skillRatingCorr S ^ 2 ≤ 1 := by
      have hdet := hS.det_nonneg
      rw [Matrix.det_fin_two, hs00, show S 1 0 = S 0 1 by simpa only [Matrix.conjTranspose_apply,
        star_trivial] using (congrFun (congrFun hS.isHermitian.eq 1) 0).symm] at hdet
      by_cases hs11_0 : S 1 1 = 0
      · simp [skillRatingCorr, hs11_0]
      · have hs11_pos : 0 < S 1 1 := lt_of_le_of_ne hS.diag_nonneg (Ne.symm hs11_0)
        rw [skillRatingCorr, hs00, Real.sqrt_one, one_mul, div_pow, Real.sq_sqrt hs11_pos.le,
          div_le_one hs11_pos]; linarith
    have hsig_pos : 0 < σ_X ^ 2 := by
      rw [hsig, selfConsistentDiffSq]; have h1 : 0 ≤ 1 - skillRatingCorr S ^ 2 :=
        sub_nonneg.mpr hr_bound; have h2 : 0 ≤ 1 - η ^ 2 := sub_nonneg.mpr hη2.le; positivity
    have hid := selfConsistentDiffSq_sub_eq σ_M η σ_X hθ hκ hs00 hs01_eq hs11_eq
    rw [sub_eq_zero.mpr hsig, mul_zero] at hid
    exact ⟨hSeq, by positivity, (mul_eq_zero.mp hid.symm).resolve_left hκ.ne'⟩
  · rintro ⟨rfl, hy_pos, hquad⟩
    have hid := selfConsistentDiffSq_sub_eq (S := ouStationaryCov θ σ_ρ κ σ_X) σ_M η σ_X hθ hκ
      (by rw [ouStationaryCov_apply_00, hσ_ρ]; field_simp)
      (by rw [ouStationaryCov_apply_01, hσ_ρ]; field_simp)
      (by rw [ouStationaryCov_apply_11, hσ_ρ]; field_simp)
    rw [hquad, mul_zero] at hid
    exact ⟨generalLyapunovMap_ouStationaryCov_add_ouRatingDiff hθ.ne' hκ.ne' (by positivity)
      σ_ρ σ_X, sub_eq_zero.mp ((mul_eq_zero.mp hid).resolve_left (add_pos hs01_pos hy_pos).ne')⟩

/-- Self-consistent McKean–Vlasov existence & uniqueness threshold. -/
theorem existsUnique_selfConsistent_ouStationaryCov_iff {θ σ_ρ κ σ_M η : ℝ}
    (hθ : 0 < θ) (hκ : 0 < κ) (hσ_M : 0 < σ_M) (hη : η ∈ Set.Ico (0 : ℝ) 1)
    (hσ_ρ : σ_ρ ^ 2 = 2 * θ) :
    (∃ S : Matrix (Fin 2) (Fin 2) ℝ, S.PosDef ∧ S 0 0 = 1 ∧ ∃ σ_X > 0,
        σ_X ^ 2 = selfConsistentDiffSq σ_M κ η S ∧
        Matrix.generalLyapunovMap (ouRatingDrift θ κ) S + ouRatingDiff σ_ρ σ_X = 0) ↔
      κ * (1 - η ^ 2) < 2 := by
  let s01 := κ / (θ + κ); have hs01_pos : 0 < s01 := by positivity
  have hs01_lt : s01 < 1 := by rw [div_lt_one (by positivity)]; linarith
  have hσ_ρ_ne : σ_ρ ≠ 0 := fun h0 ↦ by rw [h0, zero_pow two_ne_zero] at hσ_ρ; linarith
  constructor
  · rintro ⟨S, hS, _, σ_X, _, hsig, hlyap⟩
    obtain ⟨_, hy_pos, hquad⟩ := (selfConsistent_quadratic_reduction hθ hκ hσ_M hη hσ_ρ
      hS.posSemidef σ_X).mp ⟨hlyap, hsig⟩
    by_contra hge; rw [not_lt] at hge
    have ha : 2 - κ * (1 - η ^ 2) ≤ 0 := sub_nonpos.mpr hge
    have hκ2 : 2 ≤ κ := by nlinarith [sub_le_self 1 (sq_nonneg η),
      mul_le_mul_of_nonneg_left (sub_le_self 1 (sq_nonneg η)) hκ.le]
    nlinarith [mul_nonpos_of_nonpos_of_nonneg ha (sq_nonneg (σ_X ^ 2 / (2 * κ))),
      mul_neg_of_neg_of_pos (by nlinarith [sq_pos_of_pos hσ_M, hs01_lt] :
        2 * s01 - κ * (σ_M ^ 2 + 1) < 0) hy_pos,
      mul_pos (mul_pos hκ hs01_pos) (by nlinarith [sq_pos_of_pos hσ_M, hs01_lt] :
        0 < σ_M ^ 2 + 1 - s01)]
  · intro hlt
    let a := 2 - κ * (1 - η ^ 2); let b := 2 * s01 - κ * (σ_M ^ 2 + 1)
    let c := -(κ * s01 * (σ_M ^ 2 + 1 - s01)); have ha_pos : 0 < a := sub_pos.mpr hlt
    have hc_neg : c < 0 :=
      neg_neg_of_pos (mul_pos (mul_pos hκ hs01_pos) (by nlinarith [sq_pos_of_pos hσ_M, hs01_lt]))
    have hdisc : b ^ 2 < b ^ 2 - 4 * a * c := by nlinarith [mul_neg_of_pos_of_neg ha_pos hc_neg]
    have hsqrt_gt : |b| < Real.sqrt (b ^ 2 - 4 * a * c) :=
      (Real.sqrt_sq_eq_abs b).symm ▸ Real.sqrt_lt_sqrt (sq_nonneg b) hdisc
    let y := (-b + Real.sqrt (b ^ 2 - 4 * a * c)) / (2 * a)
    have hy_pos : 0 < y := div_pos (by linarith [le_abs_self b, hsqrt_gt]) (by positivity)
    have hy_root : a * y ^ 2 + b * y + c = 0 := by
      have hsq := Real.sq_sqrt (lt_of_le_of_lt (sq_nonneg b) hdisc).le
      simp only [y, div_pow, show (-b + Real.sqrt (b ^ 2 - 4 * a * c)) ^ 2 = b ^ 2 -
        2 * b * Real.sqrt (b ^ 2 - 4 * a * c) + Real.sqrt (b ^ 2 - 4 * a * c) ^ 2 by ring, hsq]
      field_simp; ring
    let σ_X := Real.sqrt (2 * κ * y); have hσ_X_pos : 0 < σ_X := Real.sqrt_pos.mpr (by positivity)
    have hy_eq : σ_X ^ 2 / (2 * κ) = y := by rw [Real.sq_sqrt (by positivity)]; field_simp
    have hS_pos := ouStationaryCov_posDef hθ hκ hσ_ρ_ne hσ_X_pos.ne'
    have hsol := (selfConsistent_quadratic_reduction hθ hκ hσ_M hη hσ_ρ
      hS_pos.posSemidef σ_X).mpr ⟨rfl, hy_eq ▸ hy_pos, by
        rw [hy_eq]; simpa [a, b, c, sub_eq_add_neg] using hy_root⟩
    exact ⟨ouStationaryCov θ σ_ρ κ σ_X, hS_pos,
      by rw [ouStationaryCov_apply_00, hσ_ρ]; field_simp, σ_X, hσ_X_pos, hsol.2, hsol.1⟩

/-- Uniqueness of the self-consistent stationary solution when `κ * (1 - η ^ 2) < 2`. -/
theorem unique_selfConsistent_ouStationaryCov {θ σ_ρ κ σ_M η : ℝ}
    (hθ : 0 < θ) (hκ : 0 < κ) (hσ_M : 0 < σ_M) (hη : η ∈ Set.Ico (0 : ℝ) 1)
    (hσ_ρ : σ_ρ ^ 2 = 2 * θ) (hlt : κ * (1 - η ^ 2) < 2) :
    ∃! p : Matrix (Fin 2) (Fin 2) ℝ × ℝ,
      p.1.PosDef ∧ p.1 0 0 = 1 ∧ 0 < p.2 ∧ p.2 ^ 2 = selfConsistentDiffSq σ_M κ η p.1 ∧
        Matrix.generalLyapunovMap (ouRatingDrift θ κ) p.1 + ouRatingDiff σ_ρ p.2 = 0 := by
  obtain ⟨S₁, hS₁, h00, σ₁, hσ₁, hsig₁, hlyap₁⟩ :=
    (existsUnique_selfConsistent_ouStationaryCov_iff hθ hκ hσ_M hη hσ_ρ).mpr hlt
  refine ⟨(S₁, σ₁), ⟨hS₁, h00, hσ₁, hsig₁, hlyap₁⟩, ?_⟩
  rintro ⟨S₂, σ₂⟩ ⟨hS₂, _, hσ₂, hsig₂, hlyap₂⟩
  obtain ⟨hS₁_eq, _, hq₁⟩ := (selfConsistent_quadratic_reduction hθ hκ hσ_M hη hσ_ρ
    hS₁.posSemidef σ₁).mp ⟨hlyap₁, hsig₁⟩
  obtain ⟨hS₂_eq, _, hq₂⟩ := (selfConsistent_quadratic_reduction hθ hκ hσ_M hη hσ_ρ
    hS₂.posSemidef σ₂).mp ⟨hlyap₂, hsig₂⟩
  let s01 := κ / (θ + κ); let y₁ := σ₁ ^ 2 / (2 * κ); let y₂ := σ₂ ^ 2 / (2 * κ)
  have hs01_lt : s01 < 1 := by rw [div_lt_one (by positivity)]; linarith
  have hy_eq : y₁ = y₂ := by
    by_contra hne
    have hsum_lin := (mul_eq_zero.mp (show (y₁ - y₂) * ((2 - κ * (1 - η ^ 2)) * (y₁ + y₂) +
        (2 * s01 - κ * (σ_M ^ 2 + 1))) = 0 by
      have hsub : _ = (0 : ℝ) := sub_eq_zero.mpr (hq₁.trans hq₂.symm)
      linear_combination hsub)).resolve_left (sub_ne_zero.mpr hne)
    nlinarith [hq₁, hsum_lin, mul_pos (mul_pos (sub_pos.mpr hlt) (by positivity : 0 < y₁))
      (by positivity : 0 < y₂), mul_pos (mul_pos hκ (by positivity : 0 < s01))
      (by nlinarith [sq_pos_of_pos hσ_M, hs01_lt] : 0 < σ_M ^ 2 + 1 - s01)]
  have hσ_eq : σ₂ = σ₁ := (sq_eq_sq₀ hσ₂.le hσ₁.le).mp (by
    have : σ₂ ^ 2 / (2 * κ) = σ₁ ^ 2 / (2 * κ) := hy_eq.symm; field_simp at this; exact this)
  subst hσ_eq; exact Prod.ext (hS₂_eq.trans hS₁_eq.symm) rfl

/-- Explicit nonexistence counterexample at `κ = 2, η = 0, θ = 1, σ_ρ = √2, σ_M = 1`. -/
theorem not_exists_selfConsistent_ouStationaryCov_witness :
    ¬ ∃ S : Matrix (Fin 2) (Fin 2) ℝ, S.PosSemidef ∧ ∃ σ_X : ℝ,
      σ_X ^ 2 = selfConsistentDiffSq 1 2 0 S ∧
      Matrix.generalLyapunovMap (ouRatingDrift 1 2) S + ouRatingDiff (Real.sqrt 2) σ_X = 0 := by
  rintro ⟨S, hS, σ_X, hsig, hlyap⟩
  obtain ⟨_, _, hquad⟩ := (selfConsistent_quadratic_reduction one_pos (by norm_num) one_pos
    ⟨le_rfl, zero_lt_one⟩ (by rw [Real.sq_sqrt (by norm_num)]; norm_num) hS σ_X).mp
    ⟨hlyap, hsig⟩
  norm_num at hquad; linarith

/-- Exact stationary conditional variance of rating given skill:
`S 1 1 - S 0 1 ^ 2 / S 0 0 = σ_X ^ 2 / (2 * κ) + θ * κ / (θ + κ) ^ 2 * S 0 0`. -/
theorem ouStationaryCov_condVar_eq {θ σ_ρ κ σ_X : ℝ} (hθ : θ ≠ 0) (hσ_ρ : σ_ρ ≠ 0)
    (hκ : κ ≠ 0) (hθκ : θ + κ ≠ 0) :
    let S := ouStationaryCov θ σ_ρ κ σ_X
    S 1 1 - S 0 1 ^ 2 / S 0 0 = σ_X ^ 2 / (2 * κ) + θ * κ / (θ + κ) ^ 2 * S 0 0 := by
  intro S; simp only [S, ouStationaryCov_apply_00, ouStationaryCov_apply_01,
    ouStationaryCov_apply_11]
  have hs00 : σ_ρ ^ 2 / (2 * θ) ≠ 0 := div_ne_zero (pow_ne_zero 2 hσ_ρ) (mul_ne_zero two_ne_zero hθ)
  field_simp; ring

/-- When `θ, κ, σ_ρ > 0`, the true stationary conditional variance strictly exceeds
`σ_X ^ 2 / (2 * κ)`. -/
theorem ouStationaryCov_condVar_gt {θ σ_ρ κ σ_X : ℝ} (hθ : 0 < θ) (hσ_ρ : 0 < σ_ρ)
    (hκ : 0 < κ) :
    let S := ouStationaryCov θ σ_ρ κ σ_X
    σ_X ^ 2 / (2 * κ) < S 1 1 - S 0 1 ^ 2 / S 0 0 := by
  intro S; rw [ouStationaryCov_condVar_eq hθ.ne' hσ_ρ.ne' hκ.ne' (by positivity),
    ouStationaryCov_apply_00]; linarith [show 0 < θ * κ / (θ + κ) ^ 2 * (σ_ρ ^ 2 / (2 * θ)) by
      positivity]

end SelfConsistentThreshold

end Papers.arxiv_2512_22038.MeanFieldRating
