module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Victor Geadah, Juncal Arbelaiz, Harrison
   Ritz, Nathaniel D. Daw, Jonathan D. Cohen, Jonathan W. Pillow, "Inferring System and Optimal
   Control Parameters of Closed-Loop Systems from Partial Observations", arXiv:2502.15014,
   https://arxiv.org/abs/2502.15014. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2502_15014.Defs
public import Papers.arxiv_2502_15014.ModelEquivalenceIntegrability
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import TauCeti.Analysis.Matrix.EuclideanLin

/-!
# Marginal-Likelihood Equivalence Between Closed-Loop LQR and LG-SSM Models

This module formalizes Appendix A and Section 2.3 of Geadah et al. (`arXiv:2502.15014`):

- **Exact density and likelihood equivalence**:
  `lqrObsCondDensityReal_eq_lgssm`, `lqrLatentDensityReal_eq_lgssm`,
  `lqrJointDensityReal_eq_lgssm`, `lqrMarginalDensityReal_eq_lgssm`, and
  `lqrDatasetLikelihood_eq_lgssm`, showing that the closed-loop LQR model embeds into the
  LG-SSM family via `θ ↦ θ.toLGSSM`.
- **Density regularity, normalization, and cross-entropy integrability**:
  `lgssmMarginalDensityReal_pos`, `integrable_lgssmMarginalDensityReal`,
  `integral_lgssmMarginalDensityReal_eq_one`, and
  `integrable_mul_log_lgssmMarginalDensityReal`.
- **Proposition 4 (model equivalence in maximum likelihood)**:
  - Finite-sample backward direction (`prop4_backward_finite_sample`).
  - General Gibbs' inequality (`expected_log_density_le_self`).
  - Population / asymptotic (`|𝐲| → ∞`) equivalence of argmax sets
    (`prop4_population_argmax_iff_general` and `prop4_population_argmax_iff`).
- **Latent-space similarity and sign-flip non-identifiability** (Section 2.3):
  - `LGSSMParams.similarityTransform` and invariance `lgssmMarginalDensityReal_similarityTransform`,
    yielding `lgssm_unidentifiable_of_similarity`.
  - Input-matrix sign-flip `InfHorizonLQRParams.negB`, yielding `lqr_unidentifiable_sign_flip`.

All results are proved under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2502_15014

open Matrix MeasureTheory
open scoped Matrix BigOperators ENNReal RealInnerProductSpace

/-! ### Part 1: Exact Density and Likelihood Equivalence -/

section ExactEquivalence

variable {n m d : Type*} [Fintype n] [Fintype m] [Fintype d]
  [DecidableEq n] [DecidableEq m] [DecidableEq d]

private lemma toEuclideanLin_mul_apply {p q r : Type*} [Fintype q] [Fintype r]
    [DecidableEq q] [DecidableEq r]
    (M : Matrix p q ℝ) (N : Matrix q r ℝ) (x : EuclideanSpace ℝ r) :
    (M * N).toEuclideanLin x = M.toEuclideanLin (N.toEuclideanLin x) := by
  ext i
  simp [Matrix.toLpLin_apply, Matrix.mulVec_mulVec]

/-- The observation conditional densities of the closed-loop LQR model and its induced LG-SSM
coincide identically. -/
theorem lqrObsCondDensityReal_eq_lgssm (θ : InfHorizonLQRParams n m d) (T : ℕ)
    (x : Fin (T + 1) → EuclideanSpace ℝ n) (y : Fin (T + 1) → EuclideanSpace ℝ d) :
    lqrObsCondDensityReal θ T x y = lgssmObsCondDensityReal θ.toLGSSM T x y := by
  rw [lqrObsCondDensityReal_def, lgssmObsCondDensityReal_def,
    InfHorizonLQRParams.toLGSSM_C, InfHorizonLQRParams.toLGSSM_V]

/-- The latent-state trajectory densities of the closed-loop LQR model and its induced LG-SSM
coincide identically, because `A x + B (-K x) = (A - B K) x = F x`. -/
theorem lqrLatentDensityReal_eq_lgssm (θ : InfHorizonLQRParams n m d) (T : ℕ)
    (x : Fin (T + 1) → EuclideanSpace ℝ n) :
    lqrLatentDensityReal θ T x = lgssmLatentDensityReal θ.toLGSSM T x := by
  rw [lqrLatentDensityReal_def, lgssmLatentDensityReal_def,
    InfHorizonLQRParams.toLGSSM_W₀, InfHorizonLQRParams.toLGSSM_W,
    InfHorizonLQRParams.toLGSSM_F]
  congr 1
  refine Finset.prod_congr rfl fun t _ ↦ ?_
  congr 1
  rw [InfHorizonLQRParams.closedLoop_def, lqrClosedLoop_def, map_sub, LinearMap.sub_apply,
    map_neg, toEuclideanLin_mul_apply, sub_eq_add_neg]

/-- The joint densities of the closed-loop LQR model and its induced LG-SSM coincide identically. -/
theorem lqrJointDensityReal_eq_lgssm (θ : InfHorizonLQRParams n m d) (T : ℕ)
    (x : Fin (T + 1) → EuclideanSpace ℝ n) (y : Fin (T + 1) → EuclideanSpace ℝ d) :
    lqrJointDensityReal θ T x y = lgssmJointDensityReal θ.toLGSSM T x y := by
  rw [lqrJointDensityReal_def, lgssmJointDensityReal_def,
    lqrObsCondDensityReal_eq_lgssm, lqrLatentDensityReal_eq_lgssm]

/-- The marginal observation densities of the closed-loop LQR model and its induced LG-SSM
coincide identically. -/
theorem lqrMarginalDensityReal_eq_lgssm (θ : InfHorizonLQRParams n m d) (T : ℕ)
    (y : Fin (T + 1) → EuclideanSpace ℝ d) :
    lqrMarginalDensityReal θ T y = lgssmMarginalDensityReal θ.toLGSSM T y := by
  rw [lqrMarginalDensityReal_def, lgssmMarginalDensityReal_def]
  simp_rw [lqrJointDensityReal_eq_lgssm]

/-- The dataset marginal likelihoods of the closed-loop LQR model and its induced LG-SSM
coincide identically. -/
theorem lqrDatasetLikelihood_eq_lgssm (θ : InfHorizonLQRParams n m d) (T N : ℕ)
    (ys : Fin N → Fin (T + 1) → EuclideanSpace ℝ d) :
    lqrDatasetLikelihood θ T N ys = lgssmDatasetLikelihood θ.toLGSSM T N ys := by
  rw [lqrDatasetLikelihood_def, lgssmDatasetLikelihood_def]
  simp_rw [lqrMarginalDensityReal_eq_lgssm]

end ExactEquivalence

/-! ### Part 2: Proposition 4 — Model Equivalence in Maximum Likelihood -/

section Proposition4

/-- Gibbs' inequality: for any two strictly positive probability densities `p, q` on `(Ω, μ)`
with integrable `p log p` and `p log q`, the expected log-likelihood under `p` is maximized
at `q = p`. -/
theorem expected_log_density_le_self {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {p q : Ω → ℝ}
    (hp_pos : ∀ y, 0 < p y) (hq_pos : ∀ y, 0 < q y)
    (hp_int : Integrable p μ) (hq_int : Integrable q μ)
    (hp_one : ∫ y, p y ∂μ = 1) (hq_one : ∫ y, q y ∂μ = 1)
    (hplogp : Integrable (fun y ↦ p y * Real.log (p y)) μ)
    (hplogq : Integrable (fun y ↦ p y * Real.log (q y)) μ) :
    ∫ y, p y * Real.log (q y) ∂μ ≤ ∫ y, p y * Real.log (p y) ∂μ := by
  have hpw : ∀ y, p y * Real.log (q y) - p y * Real.log (p y) ≤ q y - p y := by
    intro y
    have hdiv : 0 < q y / p y := div_pos (hq_pos y) (hp_pos y)
    have hlog := Real.log_le_sub_one_of_pos hdiv
    have hmul := mul_le_mul_of_nonneg_left hlog (hp_pos y).le
    rw [Real.log_div (hq_pos y).ne' (hp_pos y).ne', mul_sub, mul_sub,
      mul_div_cancel₀ _ (hp_pos y).ne', mul_one] at hmul
    exact hmul
  have hint := integral_mono (hplogq.sub hplogp) (hq_int.sub hp_int) hpw
  simp only [Pi.sub_apply] at hint
  rw [integral_sub hplogq hplogp, integral_sub hq_int hp_int, hq_one, hp_one, sub_self] at hint
  linarith

/-- General population maximum-likelihood equivalence for nested statistical models `𝒫 ⊂ 𝒬`:
if the true distribution `p_{θ_true}` lies in `𝒫` and embeds into `𝒬` via `embed`, then
`θhat` maximizes the expected log-likelihood over `𝒫` if and only if `embed θhat` maximizes
the expected log-likelihood over `𝒬`. -/
theorem prop4_population_argmax_iff_general {Ω Θ Φ : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    (p : Θ → Ω → ℝ) (q : Φ → Ω → ℝ) (embed : Θ → Φ)
    (hemb : ∀ θ y, p θ y = q (embed θ) y)
    (hq_pos : ∀ φ y, 0 < q φ y)
    (hq_int : ∀ φ, Integrable (q φ) μ)
    (hq_one : ∀ φ, ∫ y, q φ y ∂μ = 1)
    (θ_true θhat : Θ)
    (hint : ∀ φ, Integrable (fun y ↦ p θ_true y * Real.log (q φ y)) μ) :
    (∀ θ, ∫ y, p θ_true y * Real.log (p θ y) ∂μ ≤
        ∫ y, p θ_true y * Real.log (p θhat y) ∂μ) ↔
      (∀ φ, ∫ y, p θ_true y * Real.log (q φ y) ∂μ ≤
        ∫ y, p θ_true y * Real.log (q (embed θhat) y) ∂μ) := by
  have heq_p : ∀ θ, (fun y ↦ p θ_true y * Real.log (p θ y)) =
      fun y ↦ p θ_true y * Real.log (q (embed θ) y) := by
    intro θ; ext y; rw [hemb θ y]
  constructor
  · intro hmax φ
    have htrue_le_hat : ∫ y, p θ_true y * Real.log (p θ_true y) ∂μ ≤
        ∫ y, p θ_true y * Real.log (q (embed θhat) y) ∂μ := by
      simpa [heq_p θhat] using hmax θ_true
    have hp_eq : p θ_true = q (embed θ_true) := funext (hemb θ_true)
    have hgibbs : ∫ y, p θ_true y * Real.log (q φ y) ∂μ ≤
        ∫ y, p θ_true y * Real.log (p θ_true y) ∂μ := by
      refine expected_log_density_le_self
        (fun y ↦ by rw [hp_eq]; exact hq_pos _ y)
        (hq_pos φ)
        (by rw [hp_eq]; exact hq_int _)
        (hq_int φ)
        (by rw [hp_eq]; exact hq_one _)
        (hq_one φ)
        (by simpa [heq_p θ_true] using hint (embed θ_true))
        (hint φ)
    exact le_trans hgibbs htrue_le_hat
  · intro hmax θ
    rw [heq_p θ, heq_p θhat]
    exact hmax (embed θ)

variable {n m d : Type*} [Fintype n] [Fintype m] [Fintype d]
  [DecidableEq n] [DecidableEq m] [DecidableEq d]

/-- Finite-sample backward direction of Proposition 4: any LG-SSM maximum-likelihood estimate
lying in the image of `θ ↦ θ.toLGSSM` is automatically a maximum-likelihood estimate for the
closed-loop LQR model on the same finite dataset `ys`. -/
theorem prop4_backward_finite_sample (T N : ℕ)
    (ys : Fin N → Fin (T + 1) → EuclideanSpace ℝ d)
    (θhat : InfHorizonLQRParams n m d)
    (hmax : ∀ φ : LGSSMParams n d,
      lgssmDatasetLikelihood φ T N ys ≤ lgssmDatasetLikelihood θhat.toLGSSM T N ys) :
    ∀ θ : InfHorizonLQRParams n m d,
      lqrDatasetLikelihood θ T N ys ≤ lqrDatasetLikelihood θhat T N ys := by
  intro θ
  rw [lqrDatasetLikelihood_eq_lgssm, lqrDatasetLikelihood_eq_lgssm]
  exact hmax θ.toLGSSM

/-- Population expected log-likelihood `𝔼_{p_{θ_true}}[log p_θ(y_{0:T})]` of the closed-loop
LQR model under true parameters `θ_true`. -/
noncomputable def popLogLikLQR (θ_true : InfHorizonLQRParams n m d) (T : ℕ)
    (θ : InfHorizonLQRParams n m d) : ℝ :=
  ∫ y, lqrMarginalDensityReal θ_true T y * Real.log (lqrMarginalDensityReal θ T y)

lemma popLogLikLQR_def (θ_true : InfHorizonLQRParams n m d) (T : ℕ)
    (θ : InfHorizonLQRParams n m d) :
    popLogLikLQR θ_true T θ =
      ∫ y, lqrMarginalDensityReal θ_true T y * Real.log (lqrMarginalDensityReal θ T y) := by rfl

/-- Population expected log-likelihood `𝔼_{p_{θ_true}}[log q_φ(y_{0:T})]` of an LG-SSM under
data generated by the true closed-loop LQR model `θ_true`. -/
noncomputable def popLogLikLGSSM (θ_true : InfHorizonLQRParams n m d) (T : ℕ)
    (φ : LGSSMParams n d) : ℝ :=
  ∫ y, lqrMarginalDensityReal θ_true T y * Real.log (lgssmMarginalDensityReal φ T y)

lemma popLogLikLGSSM_def (θ_true : InfHorizonLQRParams n m d) (T : ℕ)
    (φ : LGSSMParams n d) :
    popLogLikLGSSM θ_true T φ =
      ∫ y, lqrMarginalDensityReal θ_true T y * Real.log (lgssmMarginalDensityReal φ T y) := by rfl

/-- Proposition 4 (population / asymptotic equivalence of maximum likelihood): when observations
are generated by a true closed-loop LQR model `θ_true`, a parameter tuple `θhat` maximizes the
population LQR log-likelihood if and only if its induced LG-SSM `θhat.toLGSSM` maximizes the
population LG-SSM log-likelihood over all LG-SSM parameter tuples `φ`. -/
theorem prop4_population_argmax_iff (θ_true θhat : InfHorizonLQRParams n m d) (T : ℕ) :
    (∀ θ : InfHorizonLQRParams n m d, popLogLikLQR θ_true T θ ≤ popLogLikLQR θ_true T θhat) ↔
      (∀ φ : LGSSMParams n d,
        popLogLikLGSSM θ_true T φ ≤ popLogLikLGSSM θ_true T θhat.toLGSSM) := by
  simp_rw [popLogLikLQR_def, popLogLikLGSSM_def]
  exact prop4_population_argmax_iff_general
    (fun θ y ↦ lqrMarginalDensityReal θ T y)
    (fun φ y ↦ lgssmMarginalDensityReal φ T y)
    InfHorizonLQRParams.toLGSSM
    (fun θ y ↦ lqrMarginalDensityReal_eq_lgssm θ T y)
    (fun φ y ↦ lgssmMarginalDensityReal_pos φ T y)
    (fun φ ↦ integrable_lgssmMarginalDensityReal φ T)
    (fun φ ↦ integral_lgssmMarginalDensityReal_eq_one φ T)
    θ_true θhat fun φ ↦ by
      simpa [lqrMarginalDensityReal_eq_lgssm] using
        integrable_mul_log_lgssmMarginalDensityReal θ_true.toLGSSM φ T

end Proposition4

/-! ### Part 4: Latent-Space Similarity and Sign-Flip Non-Identifiability -/

section NonIdentifiability

private lemma posDef_mul_mul_transpose {n : Type*} [Fintype n] [DecidableEq n]
    {S H : Matrix n n ℝ} (hS : S.PosDef) (hH : IsUnit H) :
    (H * S * Hᵀ).PosDef := by
  have hHdet : IsUnit H.det := (Matrix.isUnit_iff_isUnit_det H).mp hH
  have hHinv : H * H⁻¹ = 1 := Matrix.mul_nonsing_inv H hHdet
  have hSt : Sᵀ = S := by
    have h := hS.1
    rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial] at h
    exact h
  rw [Matrix.posDef_iff_dotProduct_mulVec]
  refine ⟨?_, ?_⟩
  · rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial,
      Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose, hSt,
      Matrix.mul_assoc]
  · intro v hv
    have hHTv : Hᵀ *ᵥ v ≠ 0 := by
      intro hzero
      have h1 : (H⁻¹)ᵀ *ᵥ (Hᵀ *ᵥ v) = 0 := by rw [hzero, Matrix.mulVec_zero]
      rw [Matrix.mulVec_mulVec, ← Matrix.transpose_mul, hHinv, Matrix.transpose_one,
        Matrix.one_mulVec] at h1
      exact hv h1
    have hquad : star v ⬝ᵥ ((H * S * Hᵀ) *ᵥ v) = star (Hᵀ *ᵥ v) ⬝ᵥ (S *ᵥ (Hᵀ *ᵥ v)) := by
      simp only [star_trivial]
      rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec,
        ← Matrix.mulVec_transpose, ← Matrix.mulVec_mulVec]
    rw [hquad]
    exact (Matrix.posDef_iff_dotProduct_mulVec.mp hS).2 hHTv

/-- Similarity transformation of an LG-SSM under an invertible latent-space change of basis
`x̂_t = H x_t`: replaces `(F, C, W₀, W, V)` with `(H F H⁻¹, C H⁻¹, H W₀ Hᵀ, H W Hᵀ, V)`. -/
noncomputable def LGSSMParams.similarityTransform {n d : Type*} [Fintype n] [Fintype d]
    [DecidableEq n] [DecidableEq d]
    (φ : LGSSMParams n d) (H : Matrix n n ℝ) (hH : IsUnit H) : LGSSMParams n d where
  F := H * φ.F * H⁻¹
  C := φ.C * H⁻¹
  W₀ := H * φ.W₀ * Hᵀ
  W := H * φ.W * Hᵀ
  V := φ.V
  hW₀ := posDef_mul_mul_transpose φ.hW₀ hH
  hW := posDef_mul_mul_transpose φ.hW hH
  hV := φ.hV

@[simp]
lemma LGSSMParams.similarityTransform_F {n d : Type*} [Fintype n] [Fintype d]
    [DecidableEq n] [DecidableEq d]
    (φ : LGSSMParams n d) (H : Matrix n n ℝ) (hH : IsUnit H) :
    (φ.similarityTransform H hH).F = H * φ.F * H⁻¹ := by rfl

@[simp]
lemma LGSSMParams.similarityTransform_C {n d : Type*} [Fintype n] [Fintype d]
    [DecidableEq n] [DecidableEq d]
    (φ : LGSSMParams n d) (H : Matrix n n ℝ) (hH : IsUnit H) :
    (φ.similarityTransform H hH).C = φ.C * H⁻¹ := by rfl

@[simp]
lemma LGSSMParams.similarityTransform_W₀ {n d : Type*} [Fintype n] [Fintype d]
    [DecidableEq n] [DecidableEq d]
    (φ : LGSSMParams n d) (H : Matrix n n ℝ) (hH : IsUnit H) :
    (φ.similarityTransform H hH).W₀ = H * φ.W₀ * Hᵀ := by rfl

@[simp]
lemma LGSSMParams.similarityTransform_W {n d : Type*} [Fintype n] [Fintype d]
    [DecidableEq n] [DecidableEq d]
    (φ : LGSSMParams n d) (H : Matrix n n ℝ) (hH : IsUnit H) :
    (φ.similarityTransform H hH).W = H * φ.W * Hᵀ := by rfl

@[simp]
lemma LGSSMParams.similarityTransform_V {n d : Type*} [Fintype n] [Fintype d]
    [DecidableEq n] [DecidableEq d]
    (φ : LGSSMParams n d) (H : Matrix n n ℝ) (hH : IsUnit H) :
    (φ.similarityTransform H hH).V = φ.V := by rfl

private lemma multivariateGaussianPDFReal_similarity {n : Type*} [Fintype n] [DecidableEq n]
    {S H : Matrix n n ℝ} (hS : S.PosDef) (hH : IsUnit H)
    (m x : EuclideanSpace ℝ n) :
    TauCeti.Probability.multivariateGaussianPDFReal
        (H.toEuclideanLin m) (H * S * Hᵀ) (H.toEuclideanLin x) =
      |H.det|⁻¹ * TauCeti.Probability.multivariateGaussianPDFReal m S x := by
  have hdef1 := congr_fun
    (TauCeti.Probability.multivariateGaussianPDFReal_def (H.toEuclideanLin m) (H * S * Hᵀ))
    (H.toEuclideanLin x)
  have hdef2 := congr_fun (TauCeti.Probability.multivariateGaussianPDFReal_def m S) x
  rw [hdef1, hdef2]
  have hHdet_unit : IsUnit H.det := (Matrix.isUnit_iff_isUnit_det H).mp hH
  have hHdet_ne : H.det ≠ 0 := isUnit_iff_ne_zero.mp hHdet_unit
  have hHinv : H⁻¹ * H = 1 := Matrix.nonsing_inv_mul H hHdet_unit
  have hHinv_r : H * H⁻¹ = 1 := Matrix.mul_nonsing_inv H hHdet_unit
  have hSdet_unit : IsUnit S.det := isUnit_iff_ne_zero.mpr hS.det_pos.ne'
  have hSinv : S * S⁻¹ = 1 := Matrix.mul_nonsing_inv S hSdet_unit
  have hdet_eq : (H * S * Hᵀ).det = |H.det| ^ 2 * S.det := by
    rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose, sq_abs]
    ring
  have hdet_rpow : (H * S * Hᵀ).det ^ (-(1 : ℝ) / 2) = |H.det|⁻¹ * S.det ^ (-(1 : ℝ) / 2) := by
    rw [hdet_eq, Real.mul_rpow (sq_nonneg |H.det|) hS.det_pos.le]
    congr 1
    have hpos : 0 < |H.det| := abs_pos.mpr hHdet_ne
    rw [← Real.rpow_natCast |H.det| 2, ← Real.rpow_mul hpos.le]
    norm_num
    exact Real.rpow_neg_one |H.det|
  have hmat_inv : (H * S * Hᵀ)⁻¹ = (H⁻¹)ᵀ * S⁻¹ * H⁻¹ := by
    refine Matrix.inv_eq_right_inv ?_
    calc
      H * S * Hᵀ * ((H⁻¹)ᵀ * S⁻¹ * H⁻¹)
        = H * (S * ((Hᵀ * (H⁻¹)ᵀ) * S⁻¹)) * H⁻¹ := by simp only [Matrix.mul_assoc]
      _ = H * (S * ((H⁻¹ * H)ᵀ * S⁻¹)) * H⁻¹ := by rw [← Matrix.transpose_mul]
      _ = H * (S * S⁻¹) * H⁻¹ := by rw [hHinv, Matrix.transpose_one, Matrix.one_mul]
      _ = H * H⁻¹ := by rw [hSinv, Matrix.mul_one]
      _ = 1 := hHinv_r
  have hinner :
      ⟪H.toEuclideanLin x - H.toEuclideanLin m,
        (H * S * Hᵀ)⁻¹.toEuclideanLin (H.toEuclideanLin x - H.toEuclideanLin m)⟫ =
      ⟪x - m, S⁻¹.toEuclideanLin (x - m)⟫ := by
    rw [← map_sub, Matrix.inner_toEuclideanLin_toEuclideanLin]
    have hconj : Hᴴ * (H * S * Hᵀ)⁻¹ * H = S⁻¹ := by
      rw [Matrix.conjTranspose_eq_transpose_of_trivial, hmat_inv]
      calc
        Hᵀ * ((H⁻¹)ᵀ * S⁻¹ * H⁻¹) * H
          = (Hᵀ * (H⁻¹)ᵀ) * S⁻¹ * (H⁻¹ * H) := by simp only [Matrix.mul_assoc]
        _ = (H⁻¹ * H)ᵀ * S⁻¹ * 1 := by rw [← Matrix.transpose_mul, hHinv]
        _ = S⁻¹ := by rw [hHinv, Matrix.transpose_one, Matrix.one_mul, Matrix.mul_one]
    rw [hconj]
  rw [hdet_rpow, hinner]
  ring

private lemma sigmaFinite_smul_of_ne_top {α : Type*} [MeasurableSpace α]
    (μ : Measure α) [SigmaFinite μ] (c : ℝ≥0∞) (hc : c ≠ ⊤) :
    SigmaFinite (c • μ) :=
  ⟨⟨⟨fun k ↦ spanningSets μ k, fun _ ↦ Set.mem_univ _,
    fun k ↦ by
      rw [smul_apply, smul_eq_mul]
      exact ENNReal.mul_lt_top (lt_top_iff_ne_top.mpr hc) (measure_spanningSets_lt_top μ k),
    iUnion_spanningSets μ⟩⟩⟩

private lemma pi_smul_const {ι α : Type*} [Fintype ι] [MeasurableSpace α]
    (μ : Measure α) [SigmaFinite μ] (c : ℝ≥0∞) (hc : c ≠ ⊤) :
    Measure.pi (fun _ : ι ↦ c • μ) = c ^ Fintype.card ι • Measure.pi (fun _ : ι ↦ μ) := by
  have : SigmaFinite (c • μ) := sigmaFinite_smul_of_ne_top μ c hc
  refine Measure.pi_eq fun s hs ↦ ?_
  simp only [smul_apply, smul_eq_mul, Measure.pi_pi]
  rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ]

/-- Marginal observation densities of an LG-SSM are invariant under every invertible
latent-space similarity transformation `x̂_t = H x_t`. -/
theorem lgssmMarginalDensityReal_similarityTransform {n d : Type*} [Fintype n] [Fintype d]
    [DecidableEq n] [DecidableEq d]
    (φ : LGSSMParams n d) (H : Matrix n n ℝ) (hH : IsUnit H) (T : ℕ)
    (y : Fin (T + 1) → EuclideanSpace ℝ d) :
    lgssmMarginalDensityReal (φ.similarityTransform H hH) T y =
      lgssmMarginalDensityReal φ T y := by
  have hHdet_unit : IsUnit H.det := (Matrix.isUnit_iff_isUnit_det H).mp hH
  have hHdet_ne : H.det ≠ 0 := isUnit_iff_ne_zero.mp hHdet_unit
  have hHinv : H⁻¹ * H = 1 := Matrix.nonsing_inv_mul H hHdet_unit
  let f : EuclideanSpace ℝ n →ₗ[ℝ] EuclideanSpace ℝ n := H.toEuclideanLin
  let F : (Fin (T + 1) → EuclideanSpace ℝ n) → (Fin (T + 1) → EuclideanSpace ℝ n) :=
    fun x t ↦ f (x t)
  have hf_det : LinearMap.det f = H.det := by
    have hclm := Matrix.det_toEuclideanCLM (𝕜 := ℝ) H
    have heq : (Matrix.toEuclideanCLM (𝕜 := ℝ) H :
        EuclideanSpace ℝ n →ₗ[ℝ] EuclideanSpace ℝ n) = f := by
      ext x i
      exact congr_fun (congr_arg WithLp.ofLp (Matrix.toEuclideanCLM_apply (𝕜 := ℝ) H x)) i
    rw [← heq]
    exact hclm
  have hf_det_ne : LinearMap.det f ≠ 0 := by rw [hf_det]; exact hHdet_ne
  have hmap_coord : Measure.map f (volume : Measure (EuclideanSpace ℝ n)) =
      ENNReal.ofReal |H.det|⁻¹ • (volume : Measure (EuclideanSpace ℝ n)) := by
    rw [Measure.map_linearMap_addHaar_eq_smul_addHaar volume hf_det_ne, hf_det, abs_inv]
  have hf_meas : Measurable f := f.continuous_of_finiteDimensional.measurable
  have hF_meas : Measurable F := Measurable.of_eval fun t ↦ hf_meas.comp (measurable_pi_apply t)
  have hmap_F : Measure.map F (volume : Measure (Fin (T + 1) → EuclideanSpace ℝ n)) =
      (ENNReal.ofReal |H.det|⁻¹) ^ (T + 1) •
        (volume : Measure (Fin (T + 1) → EuclideanSpace ℝ n)) := by
    have hvol : (volume : Measure (Fin (T + 1) → EuclideanSpace ℝ n)) =
        Measure.pi (fun _ : Fin (T + 1) ↦ (volume : Measure (EuclideanSpace ℝ n))) := rfl
    have : SigmaFinite (Measure.map f (volume : Measure (EuclideanSpace ℝ n))) := by
      rw [hmap_coord]
      exact sigmaFinite_smul_of_ne_top volume _ ENNReal.ofReal_ne_top
    rw [hvol, Measure.pi_map_pi (fun _ ↦ hf_meas.aemeasurable)]
    simp_rw [hmap_coord]
    simpa [Fintype.card_fin] using
      pi_smul_const (ι := Fin (T + 1)) (volume : Measure (EuclideanSpace ℝ n))
        (ENNReal.ofReal |H.det|⁻¹) ENNReal.ofReal_ne_top
  have hpw : ∀ x : Fin (T + 1) → EuclideanSpace ℝ n,
      lgssmJointDensityReal (φ.similarityTransform H hH) T (F x) y =
        (|H.det|⁻¹) ^ (T + 1) * lgssmJointDensityReal φ T x y := by
    intro x
    rw [lgssmJointDensityReal_def, lgssmJointDensityReal_def]
    have hobs : lgssmObsCondDensityReal (φ.similarityTransform H hH) T (F x) y =
        lgssmObsCondDensityReal φ T x y := by
      rw [lgssmObsCondDensityReal_def, lgssmObsCondDensityReal_def]
      refine Finset.prod_congr rfl fun t _ ↦ ?_
      simp only [LGSSMParams.similarityTransform_C, LGSSMParams.similarityTransform_V, F, f]
      rw [← toEuclideanLin_mul_apply, Matrix.mul_assoc, hHinv, Matrix.mul_one]
    have hlat : lgssmLatentDensityReal (φ.similarityTransform H hH) T (F x) =
        (|H.det|⁻¹) ^ (T + 1) * lgssmLatentDensityReal φ T x := by
      rw [lgssmLatentDensityReal_def, lgssmLatentDensityReal_def]
      simp only [LGSSMParams.similarityTransform_F, LGSSMParams.similarityTransform_W₀,
        LGSSMParams.similarityTransform_W, F, f]
      have h0 : TauCeti.Probability.multivariateGaussianPDFReal 0 (H * φ.W₀ * Hᵀ)
            (H.toEuclideanLin (x 0)) =
          |H.det|⁻¹ * TauCeti.Probability.multivariateGaussianPDFReal 0 φ.W₀ (x 0) := by
        simpa [map_zero] using multivariateGaussianPDFReal_similarity φ.hW₀ hH 0 (x 0)
      have hprod : ∏ t : Fin T,
          TauCeti.Probability.multivariateGaussianPDFReal
            ((H * φ.F * H⁻¹).toEuclideanLin (H.toEuclideanLin (x t.castSucc)))
            (H * φ.W * Hᵀ) (H.toEuclideanLin (x t.succ)) =
          (|H.det|⁻¹) ^ T * ∏ t : Fin T,
            TauCeti.Probability.multivariateGaussianPDFReal
              (φ.F.toEuclideanLin (x t.castSucc)) φ.W (x t.succ) := by
        have hterm : ∀ t : Fin T,
            TauCeti.Probability.multivariateGaussianPDFReal
              ((H * φ.F * H⁻¹).toEuclideanLin (H.toEuclideanLin (x t.castSucc)))
              (H * φ.W * Hᵀ) (H.toEuclideanLin (x t.succ)) =
            |H.det|⁻¹ * TauCeti.Probability.multivariateGaussianPDFReal
              (φ.F.toEuclideanLin (x t.castSucc)) φ.W (x t.succ) := by
          intro t
          have harg : (H * φ.F * H⁻¹).toEuclideanLin (H.toEuclideanLin (x t.castSucc)) =
              H.toEuclideanLin (φ.F.toEuclideanLin (x t.castSucc)) := by
            rw [← toEuclideanLin_mul_apply, Matrix.mul_assoc, hHinv, Matrix.mul_one,
              toEuclideanLin_mul_apply]
          rw [harg]
          exact multivariateGaussianPDFReal_similarity φ.hW hH (φ.F.toEuclideanLin (x t.castSucc))
            (x t.succ)
        simp_rw [hterm]
        rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      rw [h0, hprod, pow_succ']
      ring
    rw [hobs, hlat]
    ring
  have hcont_g : Continuous (fun z ↦ lgssmJointDensityReal (φ.similarityTransform H hH) T z y) :=
    (continuous_lgssmJointDensityReal_uncurry (φ.similarityTransform H hH) T).comp
      (continuous_id.prodMk continuous_const)
  have hint_map : ∫ x, lgssmJointDensityReal (φ.similarityTransform H hH) T (F x) y =
      ∫ z, lgssmJointDensityReal (φ.similarityTransform H hH) T z y ∂(Measure.map F volume) :=
    (integral_map hF_meas.aemeasurable hcont_g.aestronglyMeasurable).symm
  rw [hmap_F, integral_smul_measure, ENNReal.toReal_pow,
    ENNReal.toReal_ofReal (inv_nonneg.mpr (abs_nonneg _)), smul_eq_mul] at hint_map
  have hlhs : ∫ x, lgssmJointDensityReal (φ.similarityTransform H hH) T (F x) y =
      (|H.det|⁻¹) ^ (T + 1) * lgssmMarginalDensityReal φ T y := by
    simp_rw [hpw]
    rw [integral_const_mul, lgssmMarginalDensityReal_def]
  have hpos : (|H.det|⁻¹) ^ (T + 1) ≠ 0 :=
    pow_ne_zero _ (inv_ne_zero (abs_ne_zero.mpr hHdet_ne))
  rw [← lgssmMarginalDensityReal_def] at hint_map
  exact mul_left_cancel₀ hpos (hint_map.symm.trans hlhs)

/-- Latent-space similarity non-identifiability (Section 2.3): for every nonempty finite state
dimension `n` and output dimension `d`, the LG-SSM marginal observation-density family is
unidentifiable (under Definition 1) because scaling the latent space by `H = 2 I` changes
`(W₀, W)` while leaving the marginal density invariant. -/
theorem lgssm_unidentifiable_of_similarity {n d : Type*} [Fintype n] [Fintype d]
    [DecidableEq n] [DecidableEq d] [Nonempty n] (T : ℕ) :
    IsUnidentifiable (fun φ : LGSSMParams n d ↦ lgssmMarginalDensityReal φ T) := by
  have hI_n : (1 : Matrix n n ℝ).PosDef := Matrix.PosDef.one
  have hI_d : (1 : Matrix d d ℝ).PosDef := Matrix.PosDef.one
  let φ₀ : LGSSMParams n d :=
    { F := 1, C := 0, W₀ := 1, W := 1, V := 1, hW₀ := hI_n, hW := hI_n, hV := hI_d }
  let H : Matrix n n ℝ := (2 : ℝ) • (1 : Matrix n n ℝ)
  have hH : IsUnit H := by
    rw [Matrix.isUnit_iff_isUnit_det]
    have hdet : H.det = (2 : ℝ) ^ Fintype.card n := by
      simp [H]
    rw [hdet]
    exact isUnit_iff_ne_zero.mpr (by positivity)
  rw [isUnidentifiable_iff]
  refine ⟨φ₀, φ₀.similarityTransform H hH, ?_, ?_⟩
  · intro heq
    obtain ⟨i₀⟩ := ‹Nonempty n›
    have hW₀ : φ₀.W₀ = (φ₀.similarityTransform H hH).W₀ := congr_arg LGSSMParams.W₀ heq
    have hentry : φ₀.W₀ i₀ i₀ = (φ₀.similarityTransform H hH).W₀ i₀ i₀ :=
      congr_fun (congr_fun hW₀ i₀) i₀
    simp [φ₀, H, LGSSMParams.similarityTransform_W₀] at hentry
    norm_num at hentry
  · ext y
    exact (lgssmMarginalDensityReal_similarityTransform φ₀ H hH T y).symm

private lemma controlTrajectory_neg_B {n m : Type*} [Fintype n] [Fintype m]
    (A : Matrix n n ℝ) (B : Matrix n m ℝ) (x₀ : n → ℝ) (u : ℕ → m → ℝ) (k : ℕ) :
    Matrix.controlTrajectory A (-B) x₀ (-u) k = Matrix.controlTrajectory A B x₀ u k := by
  induction k with
  | zero => simp [Matrix.controlTrajectory_zero]
  | succ k ih =>
    simp [Matrix.controlTrajectory_succ, ih, Pi.neg_apply, Matrix.neg_mulVec, Matrix.mulVec_neg]

private lemma isControllable_neg_B {n m : Type*} [Fintype n] [Fintype m] [DecidableEq n]
    {A : Matrix n n ℝ} {B : Matrix n m ℝ} (h : Matrix.IsControllable A B) :
    Matrix.IsControllable A (-B) := by
  rw [Matrix.isControllable_iff_forall_exists_control_zero] at h ⊢
  intro x
  obtain ⟨N, u, hu⟩ := h x
  exact ⟨N, -u, by rw [controlTrajectory_neg_B, hu]⟩

private lemma lqrControlHessian_neg_B {n m : Type*} [Fintype n]
    (B : Matrix n m ℝ) (R : Matrix m m ℝ) (P : Matrix n n ℝ) :
    Matrix.lqrControlHessian (-B) R P = Matrix.lqrControlHessian B R P := by
  simp [Matrix.lqrControlHessian_def]

private lemma lqrGain_neg_B {n m : Type*} [Fintype n] [Fintype m] [DecidableEq m]
    (A : Matrix n n ℝ) (B : Matrix n m ℝ) (R : Matrix m m ℝ) (P : Matrix n n ℝ) :
    Matrix.lqrGain A (-B) R P = -Matrix.lqrGain A B R P := by
  simp [Matrix.lqrGain_def, lqrControlHessian_neg_B]

private lemma riccatiStep_neg_B {n m : Type*} [Fintype n] [Fintype m] [DecidableEq m]
    (A : Matrix n n ℝ) (B : Matrix n m ℝ) (Q : Matrix n n ℝ) (R : Matrix m m ℝ)
    (P : Matrix n n ℝ) :
    Matrix.riccatiStep A (-B) Q R P = Matrix.riccatiStep A B Q R P := by
  simp [Matrix.riccatiStep_def, lqrControlHessian_neg_B]

private lemma lqrClosedLoop_neg_B {n m : Type*} [Fintype n] [Fintype m] [DecidableEq m]
    (A : Matrix n n ℝ) (B : Matrix n m ℝ) (R : Matrix m m ℝ) (P : Matrix n n ℝ) :
    lqrClosedLoop A (-B) R P = lqrClosedLoop A B R P := by
  simp [lqrClosedLoop_def, lqrGain_neg_B]

/-- Sign-flip transformation `B ↦ -B` on an infinite-horizon LQR parameter tuple, preserving
controllability, the stabilizing DARE solution `P`, the closed-loop matrix `F_{ss}`, and all
observation densities. -/
def InfHorizonLQRParams.negB {n m d : Type*} [Fintype n] [Fintype m] [Fintype d]
    [DecidableEq n] [DecidableEq m] [DecidableEq d]
    (θ : InfHorizonLQRParams n m d) : InfHorizonLQRParams n m d where
  A := θ.A
  B := -θ.B
  Q := θ.Q
  R := θ.R
  C := θ.C
  W₀ := θ.W₀
  W := θ.W
  V := θ.V
  P := θ.P
  hQ := θ.hQ
  hR := θ.hR
  hCtrl := isControllable_neg_B θ.hCtrl
  hObs := θ.hObs
  hW₀ := θ.hW₀
  hW := θ.hW
  hV := θ.hV
  hP := by
    obtain ⟨hPpsd, hdare, hstab⟩ := Matrix.isStabilizingDARE_iff.mp θ.hP
    refine Matrix.isStabilizingDARE_iff.mpr ⟨hPpsd, ?_, ?_⟩
    · rwa [riccatiStep_neg_B]
    · simpa [lqrGain_neg_B] using hstab

@[simp]
lemma InfHorizonLQRParams.negB_A {n m d : Type*} [Fintype n] [Fintype m] [Fintype d]
    [DecidableEq n] [DecidableEq m] [DecidableEq d]
    (θ : InfHorizonLQRParams n m d) : θ.negB.A = θ.A := by rfl

@[simp]
lemma InfHorizonLQRParams.negB_B {n m d : Type*} [Fintype n] [Fintype m] [Fintype d]
    [DecidableEq n] [DecidableEq m] [DecidableEq d]
    (θ : InfHorizonLQRParams n m d) : θ.negB.B = -θ.B := by rfl

@[simp]
lemma InfHorizonLQRParams.negB_R {n m d : Type*} [Fintype n] [Fintype m] [Fintype d]
    [DecidableEq n] [DecidableEq m] [DecidableEq d]
    (θ : InfHorizonLQRParams n m d) : θ.negB.R = θ.R := by rfl

@[simp]
lemma InfHorizonLQRParams.negB_C {n m d : Type*} [Fintype n] [Fintype m] [Fintype d]
    [DecidableEq n] [DecidableEq m] [DecidableEq d]
    (θ : InfHorizonLQRParams n m d) : θ.negB.C = θ.C := by rfl

@[simp]
lemma InfHorizonLQRParams.negB_W₀ {n m d : Type*} [Fintype n] [Fintype m] [Fintype d]
    [DecidableEq n] [DecidableEq m] [DecidableEq d]
    (θ : InfHorizonLQRParams n m d) : θ.negB.W₀ = θ.W₀ := by rfl

@[simp]
lemma InfHorizonLQRParams.negB_W {n m d : Type*} [Fintype n] [Fintype m] [Fintype d]
    [DecidableEq n] [DecidableEq m] [DecidableEq d]
    (θ : InfHorizonLQRParams n m d) : θ.negB.W = θ.W := by rfl

@[simp]
lemma InfHorizonLQRParams.negB_V {n m d : Type*} [Fintype n] [Fintype m] [Fintype d]
    [DecidableEq n] [DecidableEq m] [DecidableEq d]
    (θ : InfHorizonLQRParams n m d) : θ.negB.V = θ.V := by rfl

@[simp]
lemma InfHorizonLQRParams.negB_P {n m d : Type*} [Fintype n] [Fintype m] [Fintype d]
    [DecidableEq n] [DecidableEq m] [DecidableEq d]
    (θ : InfHorizonLQRParams n m d) : θ.negB.P = θ.P := by rfl

/-- Flipping the sign of `B` leaves the closed-loop dynamics matrix unchanged. -/
theorem InfHorizonLQRParams.negB_closedLoop {n m d : Type*} [Fintype n] [Fintype m] [Fintype d]
    [DecidableEq n] [DecidableEq m] [DecidableEq d]
    (θ : InfHorizonLQRParams n m d) :
    θ.negB.closedLoop = θ.closedLoop := by
  rw [InfHorizonLQRParams.closedLoop_def, InfHorizonLQRParams.closedLoop_def,
    InfHorizonLQRParams.negB_A, InfHorizonLQRParams.negB_B, InfHorizonLQRParams.negB_R,
    InfHorizonLQRParams.negB_P]
  exact lqrClosedLoop_neg_B θ.A θ.B θ.R θ.P

/-- Flipping the sign of `B` preserves the marginal observation density identically. -/
theorem lqrMarginalDensityReal_negB {n m d : Type*} [Fintype n] [Fintype m] [Fintype d]
    [DecidableEq n] [DecidableEq m] [DecidableEq d]
    (θ : InfHorizonLQRParams n m d) (T : ℕ) (y : Fin (T + 1) → EuclideanSpace ℝ d) :
    lqrMarginalDensityReal θ.negB T y = lqrMarginalDensityReal θ T y := by
  rw [lqrMarginalDensityReal_eq_lgssm, lqrMarginalDensityReal_eq_lgssm,
    lgssmMarginalDensityReal_def, lgssmMarginalDensityReal_def]
  congr 1
  ext x
  rw [lgssmJointDensityReal_def, lgssmJointDensityReal_def,
    lgssmObsCondDensityReal_def, lgssmObsCondDensityReal_def,
    lgssmLatentDensityReal_def, lgssmLatentDensityReal_def]
  simp only [InfHorizonLQRParams.toLGSSM_F, InfHorizonLQRParams.toLGSSM_C,
    InfHorizonLQRParams.toLGSSM_W₀, InfHorizonLQRParams.toLGSSM_W,
    InfHorizonLQRParams.toLGSSM_V, InfHorizonLQRParams.negB_closedLoop,
    InfHorizonLQRParams.negB_C, InfHorizonLQRParams.negB_W₀,
    InfHorizonLQRParams.negB_W, InfHorizonLQRParams.negB_V]

/-- Flipping the sign of `B` preserves the dataset marginal likelihood identically. -/
theorem lqrDatasetLikelihood_negB {n m d : Type*} [Fintype n] [Fintype m] [Fintype d]
    [DecidableEq n] [DecidableEq m] [DecidableEq d]
    (θ : InfHorizonLQRParams n m d) (T N : ℕ)
    (ys : Fin N → Fin (T + 1) → EuclideanSpace ℝ d) :
    lqrDatasetLikelihood θ.negB T N ys = lqrDatasetLikelihood θ T N ys := by
  rw [lqrDatasetLikelihood_def, lqrDatasetLikelihood_def]
  simp_rw [lqrMarginalDensityReal_negB]

/-- Sign-flip non-identifiability of infinite-horizon LQR parameters: for every nonempty finite
dimension `n`, flipping `B ↦ -B` changes the parameter tuple while preserving the feedback product
`B K`, closed-loop dynamics `F_{ss}`, and marginal observation density `p_θ(y_{0:T})`. -/
theorem lqr_unidentifiable_sign_flip {n : Type*} [Fintype n] [DecidableEq n] [Nonempty n]
    (T : ℕ) :
    IsUnidentifiable (fun θ : InfHorizonLQRParams n n n ↦ lqrMarginalDensityReal θ T) := by
  have hI : (1 : Matrix n n ℝ).PosDef := Matrix.PosDef.one
  have hCtrl : Matrix.IsControllable (1 : Matrix n n ℝ) (1 : Matrix n n ℝ) := by
    rw [Matrix.isControllable_iff, Submodule.eq_top_iff']
    intro x
    simpa using Matrix.mulVec_mem_reachableSubmodule (1 : Matrix n n ℝ) 1 x
  have hObs : Matrix.IsObservable (1 : Matrix n n ℝ) (1 : Matrix n n ℝ) := by
    rw [Matrix.isObservable_iff_forall_eq_zero]
    intro x hx
    simpa using hx 0
  obtain ⟨P, hP, _⟩ := Matrix.existsUnique_isStabilizingDARE
    (A := (1 : Matrix n n ℝ)) (B := (1 : Matrix n n ℝ))
    (C := (1 : Matrix n n ℝ)) (R := (1 : Matrix n n ℝ))
    hI hCtrl.isStabilizable hObs.isDetectable
  have hQ1 : ((1 : Matrix n n ℝ)ᵀ * 1) = 1 := by simp
  rw [hQ1] at hP
  let θ : InfHorizonLQRParams n n n :=
    { A := 1, B := 1, Q := 1, R := 1, C := 1, W₀ := 1, W := 1, V := 1, P := P,
      hQ := hI.posSemidef, hR := hI, hCtrl := hCtrl, hObs := hObs,
      hW₀ := hI, hW := hI, hV := hI, hP := hP }
  rw [isUnidentifiable_iff]
  refine ⟨θ, θ.negB, ?_, ?_⟩
  · intro heq
    obtain ⟨i₀⟩ := ‹Nonempty n›
    have hB : θ.B = θ.negB.B := congr_arg InfHorizonLQRParams.B heq
    have hentry : θ.B i₀ i₀ = θ.negB.B i₀ i₀ := congr_fun (congr_fun hB i₀) i₀
    simp [θ, InfHorizonLQRParams.negB_B] at hentry
    norm_num at hentry
  · ext y
    exact (lqrMarginalDensityReal_negB θ T y).symm

end NonIdentifiability

end Papers.arxiv_2502_15014
