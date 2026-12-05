module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Angel Reyero-Lobo, Pierre Neuvial, Bertrand
   Thirion, "Conditional Feature Importance revisited: Double Robustness, Efficiency and
   Inference", arXiv:2501.17520, https://arxiv.org/abs/2501.17520v5. Original paper copyright (c)
   2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2501_17520.LinearGaussianBias
public import PaperLib.Statistics.LinearModel.MultipleOLS

import Mathlib.Probability.Independence.Integration
import TauCeti.MeasureTheory.Measure.SymmetricMatrix.Integrable
import TauCeti.Probability.Distributions.Wishart.Agreement
import TauCeti.Probability.Distributions.Wishart.Inverse.Moments

/-!
# Finite-Sample Gaussian OLS Design, Inverse-Wishart, and Error Moments (`arXiv:2501.17520`)

Ordinary least-squares (OLS) sample design-matrix and coefficient-estimator carriers, exact
inverse-Wishart expectations of Gaussian Gram-matrix inverses, and exact finite-sample OLS
estimation-error moments and covariance-form risk in Gaussian linear models (`arXiv:2501.17520`).

## Main declarations

- **OLS carriers and measurability**: `sampleDesignMatrix`, `sampleDesignMatrix_def`,
  `sampleDesignMatrix_apply`, `sampleDesignMatrix_mulVec`, `olsCoeffHat`, `olsCoeffHat_def`,
  `olsCoeffHat_apply`, `olsCoeffHat_eq_add_of_posDef`, `measurable_gramMatrix_inv_apply`,
  `measurable_olsCoeffHat_comp`, `measurable_olsCoeffHat`.
- **Inverse-Wishart Gram-inverse moments**: `ae_posDef_gramMatrix_of_gaussian`,
  `integrable_gramMatrix_inv_of_gaussian`, `integral_gramMatrix_inv_of_gaussian`.
- **OLS error moments and covariance-form risk**: `memLp_olsError_of_gaussian`,
  `memLp_olsCoeffHat_of_gaussian`, `integral_olsError_eq_zero`, `integral_olsError_mul_olsError`,
  `integrable_covMatrixQuadForm_olsError`, `integral_covMatrixQuadForm_olsError`.

## Source correspondence

- `aistat_sobol-CPI.tex`: Section 3.2 (lines 445–461), Appendix
  D.5.1 (lines 1082–1116), and Appendix D.5.2 (lines 1173–1184).
-/

@[expose] public section

namespace Papers.arxiv_2501_17520

open MeasureTheory ProbabilityTheory
open scoped RealInnerProductSpace Matrix

/-! ### 1. Sample design matrix, OLS coefficient estimator, and measurability -/

section DesignAndOLS

variable {n : ℕ} {κ : Type*}

/-- Sample design matrix `Matrix (Fin n) κ ℝ` whose rows record `x r : EuclideanSpace ℝ κ`. -/
def sampleDesignMatrix (x : Fin n → EuclideanSpace ℝ κ) : Matrix (Fin n) κ ℝ :=
  Matrix.of fun r l ↦ x r l

/-- Definitional equality for `sampleDesignMatrix`. -/
theorem sampleDesignMatrix_def (x : Fin n → EuclideanSpace ℝ κ) :
    sampleDesignMatrix x = Matrix.of fun r l ↦ x r l := rfl

/-- Entrywise evaluation of `sampleDesignMatrix`. -/
@[simp, grind =]
theorem sampleDesignMatrix_apply (x : Fin n → EuclideanSpace ℝ κ) (r : Fin n) (l : κ) :
    sampleDesignMatrix x r l = x r l := rfl

/-- Matrix-vector product `(sampleDesignMatrix x *ᵥ β.ofLp) r = ⟪x r, β⟫`. -/
theorem sampleDesignMatrix_mulVec [Fintype κ] (x : Fin n → EuclideanSpace ℝ κ)
    (β : EuclideanSpace ℝ κ) : sampleDesignMatrix x *ᵥ β.ofLp = fun r ↦ ⟪x r, β⟫ := by
  ext r; simp only [Matrix.mulVec, dotProduct, sampleDesignMatrix_apply, PiLp.inner_apply,
    RCLike.inner_apply, starRingEnd_apply, star_trivial]
  exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _

private lemma submatrix_gramMatrix_eq_wishartGram {q : ℕ} (e : Fin q ≃ κ)
    (x : Fin n → EuclideanSpace ℝ κ) :
    (gramMatrix (sampleDesignMatrix x)).submatrix e e =
      (TauCeti.Probability.wishartGram
        (fun r ↦ WithLp.toLp 2 fun a ↦ x r (e a)) : Matrix (Fin q) (Fin q) ℝ) := by
  ext a b; simp [TauCeti.Probability.coe_wishartGram, Matrix.sum_apply, Matrix.vecMulVec_apply]

variable [Fintype κ] [DecidableEq κ]

/-- Ordinary least-squares coefficient vector in `EuclideanSpace ℝ κ` from `multipleOlsEstimate`. -/
noncomputable def olsCoeffHat (x : Fin n → EuclideanSpace ℝ κ) (y : Fin n → ℝ) :
    EuclideanSpace ℝ κ := WithLp.toLp 2 (multipleOlsEstimate (sampleDesignMatrix x) y)

/-- Definitional equality for `olsCoeffHat`. -/
theorem olsCoeffHat_def (x : Fin n → EuclideanSpace ℝ κ) (y : Fin n → ℝ) :
    olsCoeffHat x y = WithLp.toLp 2 (multipleOlsEstimate (sampleDesignMatrix x) y) := rfl

/-- Coordinatewise evaluation of `olsCoeffHat`. -/
@[simp, grind =]
theorem olsCoeffHat_apply (x : Fin n → EuclideanSpace ℝ κ) (y : Fin n → ℝ) (l : κ) :
    olsCoeffHat x y l = multipleOlsEstimate (sampleDesignMatrix x) y l := rfl

/-- On positive-definite `gramMatrix (sampleDesignMatrix x)`, `olsCoeffHat` on noisy linear
responses `⟪x r, β⟫ + ε r` decomposes as `β + WithLp.toLp 2 (multipleOlsEstimate D ε)`. -/
theorem olsCoeffHat_eq_add_of_posDef {x : Fin n → EuclideanSpace ℝ κ}
    (hG : (gramMatrix (sampleDesignMatrix x)).PosDef) (β : EuclideanSpace ℝ κ) (ε : Fin n → ℝ) :
    olsCoeffHat x (fun r ↦ ⟪x r, β⟫ + ε r) =
      β + WithLp.toLp 2 (multipleOlsEstimate (sampleDesignMatrix x) ε) := by
  have hy : (fun r ↦ ⟪x r, β⟫ + ε r) = sampleDesignMatrix x *ᵥ β.ofLp + ε := by
    rw [sampleDesignMatrix_mulVec]; rfl
  rw [olsCoeffHat_def, hy, multipleOlsEstimate_mulVec_add (isUnit_iff_ne_zero.mpr hG.det_pos.ne')]
  ext l; rfl

private lemma inv_apply_eq_inv_submatrix {q : ℕ} (M : Matrix κ κ ℝ) (e : Fin q ≃ κ) (i k : κ) :
    M⁻¹ i k = (M.submatrix e e)⁻¹ (e.symm i) (e.symm k) := by simp [Matrix.inv_submatrix_equiv]

/-- Measurability of each entry of `(gramMatrix (sampleDesignMatrix x))⁻¹`. -/
theorem measurable_gramMatrix_inv_apply (i k : κ) :
    Measurable fun x : Fin n → EuclideanSpace ℝ κ ↦ (gramMatrix (sampleDesignMatrix x))⁻¹ i k := by
  let e : Fin (Fintype.card κ) ≃ κ := (Fintype.equivFin κ).symm
  have hreidx : Measurable fun x : Fin n → EuclideanSpace ℝ κ ↦
      fun r ↦ (WithLp.toLp 2 fun a ↦ x r (e a) : EuclideanSpace ℝ (Fin (Fintype.card κ))) :=
    measurable_pi_iff.mpr fun r ↦ (WithLp.measurable_toLp 2 _).comp
      (measurable_pi_iff.mpr fun a ↦
        (measurable_eval_euclideanSpace (e a)).comp (measurable_pi_apply r))
  have heq : (fun x : Fin n → EuclideanSpace ℝ κ ↦ (gramMatrix (sampleDesignMatrix x))⁻¹ i k) =
      fun x ↦ (TauCeti.symmetricInv (TauCeti.Probability.wishartGram
        fun r ↦ WithLp.toLp 2 fun a ↦ x r (e a)) :
        Matrix (Fin (Fintype.card κ)) (Fin (Fintype.card κ)) ℝ) (e.symm i) (e.symm k) := by
    ext x; rw [TauCeti.coe_symmetricInv, ← submatrix_gramMatrix_eq_wishartGram e x,
      ← inv_apply_eq_inv_submatrix]
  exact heq ▸ (selfAdjoint.measurable_coe_apply (e.symm i) (e.symm k)).comp
    (TauCeti.measurable_symmetricInv.comp (TauCeti.Probability.measurable_wishartGram.comp hreidx))

/-- Measurability of `fun a ↦ olsCoeffHat (x a) (y a)` for measurable `x` and `y`. -/
theorem measurable_olsCoeffHat_comp {α : Type*} [MeasurableSpace α]
    {x : α → Fin n → EuclideanSpace ℝ κ} {y : α → Fin n → ℝ} (hx : Measurable x)
    (hy : Measurable y) : Measurable fun a ↦ olsCoeffHat (x a) (y a) := by
  refine (WithLp.measurable_toLp 2 _).comp (measurable_pi_iff.mpr fun i ↦ ?_)
  rw [show (fun a ↦ multipleOlsEstimate (sampleDesignMatrix (x a)) (y a) i) = fun a ↦
      ∑ k : κ, (gramMatrix (sampleDesignMatrix (x a)))⁻¹ i k * ∑ r : Fin n, x a r k * y a r by
    ext a; simp [multipleOlsEstimate_apply, Matrix.mulVec, dotProduct]]
  exact Finset.measurable_sum _ fun k _ ↦ ((measurable_gramMatrix_inv_apply i k).comp hx).mul
    (Finset.measurable_sum _ fun r _ ↦
      ((measurable_eval_euclideanSpace k).comp ((measurable_pi_apply r).comp hx)).mul
        ((measurable_pi_apply r).comp hy))

/-- Joint measurability of `olsCoeffHat` in the sample covariates and responses. -/
theorem measurable_olsCoeffHat :
    Measurable fun p : (Fin n → EuclideanSpace ℝ κ) × (Fin n → ℝ) ↦ olsCoeffHat p.1 p.2 :=
  measurable_olsCoeffHat_comp measurable_fst measurable_snd

end DesignAndOLS

/-! ### 2. Exact inverse-Wishart expectation of Gaussian Gram-matrix inverses -/

section GramMatrixInverse

variable {nTrain : ℕ} {κ Ω : Type*} [Fintype κ] [DecidableEq κ] [MeasurableSpace Ω]
  {P : Measure Ω} {S : Matrix κ κ ℝ} {XTr : Fin nTrain → Ω → EuclideanSpace ℝ κ}

private lemma hasLaw_and_indep_reindexed (hS : S.PosSemidef)
    (hX : ∀ r, HasLaw (XTr r) (multivariateGaussian 0 S) P) (hindep : iIndepFun XTr P) :
    let e : Fin (Fintype.card κ) ≃ κ := (Fintype.equivFin κ).symm
    let XFin : Fin nTrain → Ω → EuclideanSpace ℝ (Fin (Fintype.card κ)) :=
      fun r ω ↦ WithLp.toLp 2 fun a ↦ XTr r ω (e a)
    (∀ r, HasLaw (XFin r) (multivariateGaussian 0 (S.submatrix e e)) P) ∧ iIndepFun XFin P := by
  intro e XFin
  let f : EuclideanSpace ℝ κ → EuclideanSpace ℝ (Fin (Fintype.card κ)) :=
    fun x ↦ WithLp.toLp 2 fun a ↦ x (e a)
  have hf : Measurable f := (WithLp.measurable_toLp 2 _).comp
    (measurable_pi_iff.mpr fun a ↦ measurable_eval_euclideanSpace (e a))
  have h0 : (WithLp.toLp 2 fun a : Fin (Fintype.card κ) ↦ (0 : EuclideanSpace ℝ κ) (e a)) = 0 := by
    ext; simp
  have hMap : (multivariateGaussian 0 S).map f = multivariateGaussian 0 (S.submatrix e e) :=
    h0 ▸ TauCeti.Probability.map_comp_multivariateGaussian 0 hS e
  exact ⟨fun r ↦ (HasLaw.mk hf.aemeasurable hMap).fun_comp (hX r),
    hindep.comp (fun _ ↦ f) (fun _ ↦ hf)⟩

/-- Almost-sure positive definiteness of `gramMatrix (sampleDesignMatrix (XTr · ω))` for an i.i.d.
centered Gaussian sample of size `Fintype.card κ ≤ nTrain`. -/
theorem ae_posDef_gramMatrix_of_gaussian (hS : S.PosDef) (hn : Fintype.card κ ≤ nTrain)
    (hX : ∀ r, HasLaw (XTr r) (multivariateGaussian 0 S) P) (hindep : iIndepFun XTr P) :
    ∀ᵐ ω ∂P, (gramMatrix (sampleDesignMatrix fun r ↦ XTr r ω)).PosDef := by
  let e : Fin (Fintype.card κ) ≃ κ := (Fintype.equivFin κ).symm
  obtain ⟨hXFin, hIndFin⟩ := hasLaw_and_indep_reindexed hS.posSemidef hX hindep
  have hLaw := TauCeti.Probability.hasLaw_wishartGram_gaussian hXFin hIndFin
  have hae := TauCeti.Probability.ae_posDef_wishartGramMeasure (hS.submatrix e.injective) hn
  rw [← hLaw.map_eq, ae_map_iff hLaw.aemeasurable (TauCeti.measurableSet_posDefMatrix _)] at hae
  filter_upwards [hae] with ω hω
  rw [← submatrix_gramMatrix_eq_wishartGram e (fun r ↦ XTr r ω)] at hω
  simpa using hω.submatrix e.symm.injective

private lemma integrable_and_integral_gramMatrix_inv_aux (hS : S.PosDef)
    (hn : Fintype.card κ + 1 < nTrain)
    (hX : ∀ r, HasLaw (XTr r) (multivariateGaussian 0 S) P) (hindep : iIndepFun XTr P) (i k : κ) :
    Integrable (fun ω ↦ (gramMatrix (sampleDesignMatrix fun r ↦ XTr r ω))⁻¹ i k) P ∧
      ∫ ω, (gramMatrix (sampleDesignMatrix fun r ↦ XTr r ω))⁻¹ i k ∂P =
        S⁻¹ i k / ((nTrain : ℝ) - (Fintype.card κ : ℝ) - 1) := by
  let q := Fintype.card κ; let e : Fin q ≃ κ := (Fintype.equivFin κ).symm
  let SFin : Matrix (Fin q) (Fin q) ℝ := S.submatrix e e
  have hSFin : SFin.PosDef := hS.submatrix e.injective
  obtain ⟨hXFin, hIndFin⟩ := hasLaw_and_indep_reindexed hS.posSemidef hX hindep
  have hW := TauCeti.Probability.hasLaw_wishartGram_gaussian_nonsingularWishartMeasure
    hSFin (by omega) hXFin hIndFin
  let WInv : Ω → selfAdjoint.submodule ℝ (Matrix (Fin q) (Fin q) ℝ) := fun ω ↦
    TauCeti.symmetricInv
      (TauCeti.Probability.wishartGram fun r ↦ WithLp.toLp 2 fun a ↦ XTr r ω (e a))
  have hWInv_ae : AEMeasurable WInv P :=
    TauCeti.measurable_symmetricInv.aemeasurable.comp_aemeasurable hW.aemeasurable
  have hWInv_map : P.map WInv = TauCeti.Probability.inverseWishartMeasure (nTrain : ℝ) SFin⁻¹ := by
    rw [TauCeti.Probability.inverseWishartMeasure_def,
      Matrix.nonsing_inv_nonsing_inv SFin (isUnit_iff_ne_zero.mpr hSFin.det_pos.ne'),
      ← hW.map_eq, AEMeasurable.map_map_of_aemeasurable
        TauCeti.measurable_symmetricInv.aemeasurable hW.aemeasurable]; rfl
  have hnReal : (q : ℝ) + 1 < (nTrain : ℝ) := by exact_mod_cast hn
  have hIntSym : Integrable WInv P := (integrable_map_measure aestronglyMeasurable_id
    hWInv_ae).mp (hWInv_map.symm ▸
      TauCeti.Probability.integrable_id_inverseWishartMeasure hSFin.inv hnReal)
  rw [show (fun ω ↦ (gramMatrix (sampleDesignMatrix fun r ↦ XTr r ω))⁻¹ i k) =
      fun ω ↦ (WInv ω : Matrix (Fin q) (Fin q) ℝ) (e.symm i) (e.symm k) by
    ext ω; rw [TauCeti.coe_symmetricInv, ← submatrix_gramMatrix_eq_wishartGram e
      (fun r ↦ XTr r ω), ← inv_apply_eq_inv_submatrix]]
  refine ⟨(TauCeti.integrable_iff_integrable_coe_apply.mp hIntSym) (e.symm i) (e.symm k), ?_⟩
  let L : selfAdjoint.submodule ℝ (Matrix (Fin q) (Fin q) ℝ) →L[ℝ] ℝ :=
    innerSL ℝ (TauCeti.symmetricEntry (e.symm i) (e.symm k))
  have hL_apply : ∀ B : selfAdjoint.submodule ℝ (Matrix (Fin q) (Fin q) ℝ),
      L B = (B : Matrix (Fin q) (Fin q) ℝ) (e.symm i) (e.symm k) := fun B ↦ by
    change ⟪TauCeti.symmetricEntry _ _, B⟫ = _
    rw [real_inner_comm, selfAdjoint.inner_eq_trace_mul, TauCeti.trace_symmetricEntry_mul_coe]
  calc ∫ ω, (WInv ω : Matrix (Fin q) (Fin q) ℝ) (e.symm i) (e.symm k) ∂P
      = ∫ ω, L (WInv ω) ∂P := integral_congr_ae (.of_forall fun ω ↦ (hL_apply (WInv ω)).symm)
    _ = L (∫ ω, WInv ω ∂P) := L.integral_comp_comm hIntSym
    _ = L (∫ B, B ∂P.map WInv) :=
        congrArg L (integral_map hWInv_ae aestronglyMeasurable_id).symm
    _ = L (∫ B, B ∂TauCeti.Probability.inverseWishartMeasure (nTrain : ℝ) SFin⁻¹) := by
        rw [hWInv_map]
    _ = S⁻¹ i k / ((nTrain : ℝ) - (Fintype.card κ : ℝ) - 1) := by
        rw [TauCeti.Probability.integral_id_inverseWishartMeasure hSFin.inv hnReal, map_smul,
          hL_apply]
        simp only [smul_eq_mul, SFin, ← inv_apply_eq_inv_submatrix S e i k, q, div_eq_mul_inv,
          mul_comm]

/-- Entrywise integrability of `(gramMatrix (sampleDesignMatrix (XTr · ω)))⁻¹` when
`Fintype.card κ + 1 < nTrain`. -/
theorem integrable_gramMatrix_inv_of_gaussian (hS : S.PosDef) (hn : Fintype.card κ + 1 < nTrain)
    (hX : ∀ r, HasLaw (XTr r) (multivariateGaussian 0 S) P) (hindep : iIndepFun XTr P)
    (i k : κ) : Integrable (fun ω ↦ (gramMatrix (sampleDesignMatrix fun r ↦ XTr r ω))⁻¹ i k) P :=
  (integrable_and_integral_gramMatrix_inv_aux hS hn hX hindep i k).1

/-- Exact inverse-Wishart expectation `(S⁻¹ i k) / (nTrain - card κ - 1)` of the `(i, k)` entry of
`(gramMatrix (sampleDesignMatrix (XTr · ω)))⁻¹` for `Fintype.card κ + 1 < nTrain`. -/
theorem integral_gramMatrix_inv_of_gaussian (hS : S.PosDef) (hn : Fintype.card κ + 1 < nTrain)
    (hX : ∀ r, HasLaw (XTr r) (multivariateGaussian 0 S) P) (hindep : iIndepFun XTr P)
    (i k : κ) : ∫ ω, (gramMatrix (sampleDesignMatrix fun r ↦ XTr r ω))⁻¹ i k ∂P =
      S⁻¹ i k / ((nTrain : ℝ) - (Fintype.card κ : ℝ) - 1) :=
  (integrable_and_integral_gramMatrix_inv_aux hS hn hX hindep i k).2

end GramMatrixInverse

/-! ### 3. Exact OLS estimation-error moments and Mahalanobis risk -/

section OlsErrorMoments

variable {nTrain : ℕ} {κ Ω : Type*} [Fintype κ] [DecidableEq κ] [MeasurableSpace Ω]
  {P : Measure Ω} {S : Matrix κ κ ℝ} {XTr : Fin nTrain → Ω → EuclideanSpace ℝ κ}
  {εTr : Fin nTrain → Ω → ℝ}

private noncomputable def olsNoiseWeight (x : Fin nTrain → EuclideanSpace ℝ κ)
    (i : κ) (r : Fin nTrain) : ℝ :=
  ((gramMatrix (sampleDesignMatrix x))⁻¹ * (sampleDesignMatrix x)ᵀ) i r

private lemma measurable_olsNoiseWeight (i : κ) (r : Fin nTrain) :
    Measurable fun x : Fin nTrain → EuclideanSpace ℝ κ ↦ olsNoiseWeight x i r := by
  have heq : (fun x : Fin nTrain → EuclideanSpace ℝ κ ↦ olsNoiseWeight x i r) =
      fun x ↦ ∑ m : κ, (gramMatrix (sampleDesignMatrix x))⁻¹ i m * x r m := by
    ext x; simp [olsNoiseWeight, Matrix.mul_apply]
  exact heq ▸ Finset.measurable_sum _ fun m _ ↦ (measurable_gramMatrix_inv_apply i m).mul
    ((measurable_eval_euclideanSpace m).comp (measurable_pi_apply r))

private lemma olsNoiseWeight_row_dot_of_posDef {x : Fin nTrain → EuclideanSpace ℝ κ}
    (hG : (gramMatrix (sampleDesignMatrix x)).PosDef) (i k : κ) :
    ∑ r : Fin nTrain, olsNoiseWeight x i r * olsNoiseWeight x k r =
      (gramMatrix (sampleDesignMatrix x))⁻¹ i k := by
  let D := sampleDesignMatrix x; let H : Matrix κ (Fin nTrain) ℝ := (gramMatrix D)⁻¹ * Dᵀ
  have hdet : IsUnit (gramMatrix D).det := isUnit_iff_ne_zero.mpr hG.det_pos.ne'
  have hprod : H * Hᵀ = (gramMatrix D)⁻¹ := by
    dsimp [H]; rw [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc,
      ← Matrix.mul_assoc Dᵀ, ← gramMatrix_def, Matrix.transpose_nonsing_inv,
      gramMatrix_transpose, ← Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hdet, Matrix.one_mul]
  have hik := congrFun (congrFun hprod i) k
  simp only [Matrix.mul_apply, Matrix.transpose_apply] at hik; exact hik

private lemma ae_olsError_eq_sum (hS : S.PosDef) (hn : Fintype.card κ ≤ nTrain)
    (hX : ∀ r, HasLaw (XTr r) (multivariateGaussian 0 S) P) (hXIndep : iIndepFun XTr P)
    (β : EuclideanSpace ℝ κ) (εTr : Fin nTrain → Ω → ℝ) (l : κ) :
    (fun ω ↦ olsCoeffHat (fun r ↦ XTr r ω) (fun r ↦ ⟪XTr r ω, β⟫ + εTr r ω) l - β l) =ᵐ[P]
      fun ω ↦ ∑ r : Fin nTrain, olsNoiseWeight (fun s ↦ XTr s ω) l r * εTr r ω := by
  filter_upwards [ae_posDef_gramMatrix_of_gaussian hS hn hX hXIndep] with ω hGω
  rw [olsCoeffHat_eq_add_of_posDef hGω β (fun r ↦ εTr r ω)]
  simp [olsNoiseWeight, multipleOlsEstimate_def, Matrix.mulVec_mulVec, Matrix.mulVec, dotProduct]

private lemma memLp_olsNoiseWeight (hXMeas : ∀ r, Measurable (XTr r)) (hS : S.PosDef)
    (hn : Fintype.card κ + 1 < nTrain) (hX : ∀ r, HasLaw (XTr r) (multivariateGaussian 0 S) P)
    (hindep : iIndepFun XTr P) (i : κ) (r : Fin nTrain) :
    MemLp (fun ω ↦ olsNoiseWeight (fun s ↦ XTr s ω) i r) 2 P := by
  have hhMeas : Measurable fun ω ↦ olsNoiseWeight (fun s ↦ XTr s ω) i r :=
    (measurable_olsNoiseWeight i r).comp (measurable_pi_iff.mpr hXMeas)
  rw [memLp_two_iff_integrable_sq hhMeas.aestronglyMeasurable]
  refine (integrable_gramMatrix_inv_of_gaussian hS hn hX hindep i i).mono'
    (hhMeas.pow_const 2).aestronglyMeasurable ?_
  filter_upwards [ae_posDef_gramMatrix_of_gaussian hS (by omega) hX hindep] with ω hGω
  rw [Real.norm_of_nonneg (sq_nonneg _), ← olsNoiseWeight_row_dot_of_posDef hGω i i]
  simpa [sq] using Finset.single_le_sum
    (f := fun s : Fin nTrain ↦ (olsNoiseWeight (fun t ↦ XTr t ω) i s) ^ 2)
    (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ r)

/-- Square-integrability `MemLp (fun ω ↦ olsCoeffHat ... l - β l) 2 P` of each OLS estimation
error coordinate when `Fintype.card κ + 1 < nTrain`. -/
theorem memLp_olsError_of_gaussian (hXMeas : ∀ r, Measurable (XTr r)) (hS : S.PosDef)
    (hn : Fintype.card κ + 1 < nTrain) (hX : ∀ r, HasLaw (XTr r) (multivariateGaussian 0 S) P)
    (hXIndep : iIndepFun XTr P) (β : EuclideanSpace ℝ κ)
    (hεL2 : ∀ r, MemLp (εTr r) 2 P)
    (hIndepXε : IndepFun (fun ω r ↦ XTr r ω) (fun ω r ↦ εTr r ω) P) (l : κ) :
    MemLp (fun ω ↦ olsCoeffHat (fun r ↦ XTr r ω)
      (fun r ↦ ⟪XTr r ω, β⟫ + εTr r ω) l - β l) 2 P :=
  (memLp_finsetSum Finset.univ fun r _ ↦ memLp_two_mul_of_indepFun
    ((hIndepXε.comp (measurable_olsNoiseWeight l r) (measurable_pi_apply r)).congr
      (.of_forall fun _ ↦ rfl) (.of_forall fun _ ↦ rfl))
    (memLp_olsNoiseWeight hXMeas hS hn hX hXIndep l r) (hεL2 r)).ae_eq
    (ae_olsError_eq_sum hS (by omega) hX hXIndep β εTr l).symm

/-- Square-integrability `MemLp (fun ω ↦ olsCoeffHat ... l) 2 P` of each OLS estimator coordinate
when `Fintype.card κ + 1 < nTrain`. -/
theorem memLp_olsCoeffHat_of_gaussian (hXMeas : ∀ r, Measurable (XTr r)) (hS : S.PosDef)
    (hn : Fintype.card κ + 1 < nTrain) (hX : ∀ r, HasLaw (XTr r) (multivariateGaussian 0 S) P)
    (hXIndep : iIndepFun XTr P) (β : EuclideanSpace ℝ κ)
    (hεL2 : ∀ r, MemLp (εTr r) 2 P)
    (hIndepXε : IndepFun (fun ω r ↦ XTr r ω) (fun ω r ↦ εTr r ω) P) (l : κ) :
    MemLp (fun ω ↦ olsCoeffHat (fun r ↦ XTr r ω) (fun r ↦ ⟪XTr r ω, β⟫ + εTr r ω) l) 2 P := by
  let _ : IsProbabilityMeasure P := (hX ⟨0, by omega⟩).isProbabilityMeasure
  exact ((memLp_olsError_of_gaussian hXMeas hS hn hX hXIndep β hεL2 hIndepXε l).add
    (memLp_const (β l))).ae_eq (.of_forall fun _ ↦ sub_add_cancel _ _)

/-- Unbiasedness `∫ ω, (βHat ω l - β l) ∂P = 0` of the OLS estimator in a Gaussian linear model
with centered noise independent of the covariates for `Fintype.card κ + 1 < nTrain`. -/
theorem integral_olsError_eq_zero (hXMeas : ∀ r, Measurable (XTr r)) (hS : S.PosDef)
    (hn : Fintype.card κ + 1 < nTrain) (hX : ∀ r, HasLaw (XTr r) (multivariateGaussian 0 S) P)
    (hXIndep : iIndepFun XTr P) (β : EuclideanSpace ℝ κ) (hεMean : ∀ r, ∫ ω, εTr r ω ∂P = 0)
    (hεL2 : ∀ r, MemLp (εTr r) 2 P)
    (hIndepXε : IndepFun (fun ω r ↦ XTr r ω) (fun ω r ↦ εTr r ω) P) (l : κ) :
    ∫ ω, (olsCoeffHat (fun r ↦ XTr r ω) (fun r ↦ ⟪XTr r ω, β⟫ + εTr r ω) l - β l) ∂P = 0 := by
  let _ : IsProbabilityMeasure P := (hX ⟨0, by omega⟩).isProbabilityMeasure
  have hInd : ∀ r : Fin nTrain,
      IndepFun (fun ω ↦ olsNoiseWeight (fun s ↦ XTr s ω) l r) (εTr r) P := fun r ↦
    (hIndepXε.comp (measurable_olsNoiseWeight l r) (measurable_pi_apply r)).congr
      (.of_forall fun _ ↦ rfl) (.of_forall fun _ ↦ rfl)
  rw [integral_congr_ae (ae_olsError_eq_sum hS (by omega) hX hXIndep β εTr l),
    integral_finsetSum _ fun r _ ↦ (memLp_two_mul_of_indepFun (hInd r)
      (memLp_olsNoiseWeight hXMeas hS hn hX hXIndep l r) (hεL2 r)).integrable one_le_two]
  refine Finset.sum_eq_zero fun r _ ↦ ?_
  rw [(hInd r).integral_fun_mul_eq_mul_integral
    (memLp_olsNoiseWeight hXMeas hS hn hX hXIndep l r).aestronglyMeasurable
    (hεL2 r).aestronglyMeasurable, hεMean r, mul_zero]

/-- Exact second-moment covariance `σSq * S⁻¹ i k / (nTrain - card κ - 1)` of the OLS estimation
error coordinates for `Fintype.card κ + 1 < nTrain`. -/
theorem integral_olsError_mul_olsError (hXMeas : ∀ r, Measurable (XTr r)) (hS : S.PosDef)
    (hn : Fintype.card κ + 1 < nTrain) (hX : ∀ r, HasLaw (XTr r) (multivariateGaussian 0 S) P)
    (hXIndep : iIndepFun XTr P) (β : EuclideanSpace ℝ κ) {σSq : ℝ}
    (hεMean : ∀ r, ∫ ω, εTr r ω ∂P = 0) (hεL2 : ∀ r, MemLp (εTr r) 2 P)
    (hεSq : ∀ r, ∫ ω, (εTr r ω) ^ 2 ∂P = σSq) (hεIndep : iIndepFun εTr P)
    (hIndepXε : IndepFun (fun ω r ↦ XTr r ω) (fun ω r ↦ εTr r ω) P) (i k : κ) :
    ∫ ω, (olsCoeffHat (fun r ↦ XTr r ω) (fun r ↦ ⟪XTr r ω, β⟫ + εTr r ω) i - β i) *
        (olsCoeffHat (fun r ↦ XTr r ω) (fun r ↦ ⟪XTr r ω, β⟫ + εTr r ω) k - β k) ∂P =
      σSq * S⁻¹ i k / ((nTrain : ℝ) - (Fintype.card κ : ℝ) - 1) := by
  let _ : IsProbabilityMeasure P := (hX ⟨0, by omega⟩).isProbabilityMeasure
  let H (a : κ) (r : Fin nTrain) (ω : Ω) : ℝ := olsNoiseWeight (fun s ↦ XTr s ω) a r
  have hHL2 : ∀ a r, MemLp (H a r) 2 P := fun a r ↦
    memLp_olsNoiseWeight hXMeas hS hn hX hXIndep a r
  have hIndRS : ∀ r s : Fin nTrain,
      IndepFun (fun ω ↦ H i r ω * H k s ω) (fun ω ↦ εTr r ω * εTr s ω) P := fun r s ↦
    (hIndepXε.comp ((measurable_olsNoiseWeight i r).mul (measurable_olsNoiseWeight k s))
      ((measurable_pi_apply r).mul (measurable_pi_apply s))).congr
      (.of_forall fun _ ↦ rfl) (.of_forall fun _ ↦ rfl)
  have hIntRS : ∀ r s : Fin nTrain,
      Integrable (fun ω ↦ (H i r ω * H k s ω) * (εTr r ω * εTr s ω)) P := fun r s ↦
    ((hIndRS r s).integrable_mul (((hHL2 i r).integrable_mul (hHL2 k s)).congr
      (.of_forall fun _ ↦ rfl)) (((hεL2 r).integrable_mul (hεL2 s)).congr
      (.of_forall fun _ ↦ rfl))).congr (.of_forall fun _ ↦ rfl)
  have hae : (fun ω ↦ (olsCoeffHat (fun r ↦ XTr r ω) (fun r ↦ ⟪XTr r ω, β⟫ + εTr r ω) i - β i) *
        (olsCoeffHat (fun r ↦ XTr r ω) (fun r ↦ ⟪XTr r ω, β⟫ + εTr r ω) k - β k)) =ᵐ[P]
      fun ω ↦ ∑ r : Fin nTrain, ∑ s : Fin nTrain, (H i r ω * H k s ω) * (εTr r ω * εTr s ω) := by
    filter_upwards [ae_olsError_eq_sum hS (by omega) hX hXIndep β εTr i,
      ae_olsError_eq_sum hS (by omega) hX hXIndep β εTr k] with ω hi hk
    rw [hi, hk, Finset.sum_mul]; refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun s _ ↦ by dsimp [H]; ring
  rw [integral_congr_ae hae,
    integral_finsetSum _ fun r _ ↦ integrable_finsetSum _ fun s _ ↦ hIntRS r s]
  have hInner : ∀ r : Fin nTrain,
      (∑ s : Fin nTrain, ∫ ω, (H i r ω * H k s ω) * (εTr r ω * εTr s ω) ∂P) =
        σSq * ∫ ω, H i r ω * H k r ω ∂P := fun r ↦ by
    rw [Finset.sum_eq_single r]
    · rw [(hIndRS r r).integral_fun_mul_eq_mul_integral
        ((hHL2 i r).aestronglyMeasurable.mul (hHL2 k r).aestronglyMeasurable)
        ((hεL2 r).aestronglyMeasurable.mul (hεL2 r).aestronglyMeasurable)]
      simp_rw [← sq, hεSq r]; ring
    · intro s _ hsr
      rw [(hIndRS r s).integral_fun_mul_eq_mul_integral
        ((hHL2 i r).aestronglyMeasurable.mul (hHL2 k s).aestronglyMeasurable)
        ((hεL2 r).aestronglyMeasurable.mul (hεL2 s).aestronglyMeasurable),
        (hεIndep.indepFun hsr.symm).integral_fun_mul_eq_mul_integral
        (hεL2 r).aestronglyMeasurable (hεL2 s).aestronglyMeasurable, hεMean r, zero_mul, mul_zero]
    · exact fun hr ↦ absurd (Finset.mem_univ r) hr
  simp_rw [fun r ↦ integral_finsetSum Finset.univ fun s _ ↦ hIntRS r s, hInner]
  rw [← Finset.mul_sum, ← integral_finsetSum (f := fun r ω ↦ H i r ω * H k r ω) Finset.univ
    fun r _ ↦ (hHL2 i r).integrable_mul (hHL2 k r)]
  have hRow : (fun ω ↦ ∑ r : Fin nTrain, H i r ω * H k r ω) =ᵐ[P]
      fun ω ↦ (gramMatrix (sampleDesignMatrix fun r ↦ XTr r ω))⁻¹ i k := by
    filter_upwards [ae_posDef_gramMatrix_of_gaussian hS (by omega) hX hXIndep] with ω hGω
    exact olsNoiseWeight_row_dot_of_posDef hGω i k
  rw [integral_congr_ae hRow, integral_gramMatrix_inv_of_gaussian hS hn hX hXIndep i k,
    mul_div_assoc]

/-- Integrability of the `S`-covariance quadratic OLS estimation error when
`Fintype.card κ + 1 < nTrain`. -/
theorem integrable_covMatrixQuadForm_olsError (hXMeas : ∀ r, Measurable (XTr r)) (hS : S.PosDef)
    (hn : Fintype.card κ + 1 < nTrain) (hX : ∀ r, HasLaw (XTr r) (multivariateGaussian 0 S) P)
    (hXIndep : iIndepFun XTr P) (β : EuclideanSpace ℝ κ)
    (hεL2 : ∀ r, MemLp (εTr r) 2 P)
    (hIndepXε : IndepFun (fun ω r ↦ XTr r ω) (fun ω r ↦ εTr r ω) P) :
    Integrable (fun ω ↦ covMatrixQuadForm S
      (β.ofLp - (olsCoeffHat (fun r ↦ XTr r ω) (fun r ↦ ⟪XTr r ω, β⟫ + εTr r ω)).ofLp)) P := by
  let _ : IsProbabilityMeasure P := (hX ⟨0, by omega⟩).isProbabilityMeasure
  exact integrable_covMatrixQuadForm_sub_of_memLp S β.ofLp
    (memLp_olsCoeffHat_of_gaussian hXMeas hS hn hX hXIndep β hεL2 hIndepXε)

/-- Exact expected `S`-covariance quadratic OLS error `σSq * card κ / (nTrain - card κ - 1)` for
`Fintype.card κ + 1 < nTrain`. -/
theorem integral_covMatrixQuadForm_olsError (hXMeas : ∀ r, Measurable (XTr r)) (hS : S.PosDef)
    (hn : Fintype.card κ + 1 < nTrain) (hX : ∀ r, HasLaw (XTr r) (multivariateGaussian 0 S) P)
    (hXIndep : iIndepFun XTr P) (β : EuclideanSpace ℝ κ) {σSq : ℝ}
    (hεMean : ∀ r, ∫ ω, εTr r ω ∂P = 0)
    (hεL2 : ∀ r, MemLp (εTr r) 2 P) (hεSq : ∀ r, ∫ ω, (εTr r ω) ^ 2 ∂P = σSq)
    (hεIndep : iIndepFun εTr P) (hIndepXε : IndepFun (fun ω r ↦ XTr r ω) (fun ω r ↦ εTr r ω) P) :
    ∫ ω, covMatrixQuadForm S
        (β.ofLp - (olsCoeffHat (fun r ↦ XTr r ω) (fun r ↦ ⟪XTr r ω, β⟫ + εTr r ω)).ofLp) ∂P =
      σSq * (Fintype.card κ : ℝ) / ((nTrain : ℝ) - (Fintype.card κ : ℝ) - 1) := by
  have hIntIK : ∀ i k : κ, Integrable (fun ω ↦ S i k *
      ((olsCoeffHat (fun r ↦ XTr r ω) (fun r ↦ ⟪XTr r ω, β⟫ + εTr r ω) i - β i) *
        (olsCoeffHat (fun r ↦ XTr r ω) (fun r ↦ ⟪XTr r ω, β⟫ + εTr r ω) k - β k))) P := fun i k ↦
    (((memLp_olsError_of_gaussian hXMeas hS hn hX hXIndep β hεL2 hIndepXε
      i).integrable_mul (memLp_olsError_of_gaussian hXMeas hS hn hX hXIndep β hεL2
      hIndepXε k)).const_mul (S i k)).congr (.of_forall fun _ ↦ rfl)
  simp_rw [covMatrixQuadForm_sub_comm S β.ofLp _, covMatrixQuadForm_apply, Pi.sub_apply, mul_assoc]
  rw [integral_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun k _ ↦ hIntIK i k]
  simp_rw [fun i ↦ integral_finsetSum Finset.univ fun k _ ↦ hIntIK i k, integral_const_mul,
    integral_olsError_mul_olsError hXMeas hS hn hX hXIndep β hεMean hεL2 hεSq hεIndep hIndepXε]
  have hTrace : ∑ i : κ, ∑ k : κ, S i k * S⁻¹ i k = (Fintype.card κ : ℝ) := by
    have hmul : ∀ i : κ, ∑ k : κ, S i k * S⁻¹ i k = (S * S⁻¹) i i := fun i ↦ by
      simp_rw [fun k ↦ (by simpa using hS.inv.isHermitian.apply k i : S⁻¹ i k = S⁻¹ k i),
        Matrix.mul_apply]
    simp_rw [hmul, Matrix.mul_nonsing_inv S (isUnit_iff_ne_zero.mpr hS.det_pos.ne'),
      Matrix.one_apply_eq, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
  rw [show (∑ i : κ, ∑ k : κ, S i k * (σSq * S⁻¹ i k / ((nTrain : ℝ) - (Fintype.card κ : ℝ) - 1))) =
      (σSq / ((nTrain : ℝ) - (Fintype.card κ : ℝ) - 1)) * ∑ i : κ, ∑ k : κ, S i k * S⁻¹ i k by
    simp_rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring,
    hTrace, div_mul_eq_mul_div]

end OlsErrorMoments

end Papers.arxiv_2501_17520

end
