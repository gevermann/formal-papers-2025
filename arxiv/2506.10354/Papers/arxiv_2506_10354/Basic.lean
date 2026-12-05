module

public import PaperLib.InformationTheory.KullbackLeibler.MultivariateGaussian
public import PaperLib.Statistics.HighDimensional.MinimaxRisk
public import PaperLib.Statistics.Nonparametric.MinimaxLowerBound
public import Papers.arxiv_2506_10354.LpGeometry
public import TauCeti.Probability.Distributions.Gaussian.Affine
import Mathlib.Analysis.Convex.Integral
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.Distributions.Gaussian.Fernique
import TauCeti.Probability.Distributions.Gaussian.Moments

/-!
# Gaussian Laws, Risk Identities, Minimax Bounds, Rescaling, and $n$-Sample Reductions

Provides the foundational Gaussian probability and statistical decision-theory toolkit used across
the formalization of `arXiv:2506.10354`:
- affine pushforward and coordinate product representations of `isoGaussian`,
- closed-form Kullback–Leibler divergence between isotropic Gaussians,
- second-moment identities and baseline risk bounds for `estimatorRisk`, `mleRisk`, `minimaxMSE`,
- Le Cam (Pinsker and Bretagnolle–Huber) and Fano lower-bound wrappers on `minimaxMSE`,
- scaling invariance of `minimaxMSE`, `mleRisk`, and `mleCompRatio` under $r \Theta$,
- exact $n$-sample to single-sample reductions for the MLE risk
  (`eqn:mle-risk-reduction-to-single-obs`) and minimax MSE (`eqn:minimax-reduction-to-single-obs`,
  via Gaussian Rao–Blackwell coupling and Hilbert-space Jensen's inequality).

## Main declarations

- `Papers.«arxiv-2506.10354».isoGaussian_eq_map_stdGaussian`, `isoGaussian_eq_map_pi`
- `Papers.«arxiv-2506.10354».integral_norm_sq_stdGaussian`
- `Papers.«arxiv-2506.10354».klDiv_isoGaussian`
- `Papers.«arxiv-2506.10354».estimatorRisk_eq_lintegral_stdGaussian`, `estimatorRisk_id`,
  `estimatorRisk_zero`
- `Papers.«arxiv-2506.10354».minimaxMSE_mono`, `minimaxMSE_le_supRisk`, `minimaxMSE_le_mleRisk`
- `Papers.«arxiv-2506.10354».le_cam_pinsker_minimaxMSE`, `le_cam_bretagnolleHuber_minimaxMSE`,
  `fano_minimaxMSE`
- `Papers.«arxiv-2506.10354».minimaxMSE_smul`, `mleProj_smul_of_convex`, `mleRisk_smul_of_convex`,
  `mleCompRatio_smul_of_convex`
- `Papers.«arxiv-2506.10354».map_sampleMeanVec_isoGaussianPi`
- `Papers.«arxiv-2506.10354».nSampleMleRisk_eq`, `nSampleMinimaxMSE_eq`, `nSampleMleCompRatio_eq`

## Source correspondence

Corresponds to `main.tex` (`arXiv:2506.10354`):
- Section 3.1 (rescaling footnote, `eqn:minimax-risk-p-general-radii`, `defn:comp-ratio-scaled-lp`),
- Section 3.2 (`eqn:minimax-reduction-to-single-obs`, `eqn:mle-risk-reduction-to-single-obs`).
-/

open scoped ENNReal NNReal RealInnerProductSpace Pointwise
open MeasureTheory ProbabilityTheory InformationTheory

namespace Papers.arxiv_2506_10354

public section

/-! ### Isotropic Gaussian Pushforwards, Moments, and KL Divergence -/

/-- Pushforward representation
$\mathsf{N}(\theta, \sigma^2 I_d) = (\theta + \sigma \cdot)_* \mathsf{N}(0, I_d)$. -/
theorem isoGaussian_eq_map_stdGaussian (d : ℕ) (θ : EuclideanSpace ℝ (Fin d)) (σ : ℝ) :
    isoGaussian d θ σ =
      (stdGaussian (EuclideanSpace ℝ (Fin d))).map (fun ξ ↦ θ + σ • ξ) := by
  have h := TauCeti.Probability.map_add_smul_multivariateGaussian
    (0 : EuclideanSpace ℝ (Fin d)) (Matrix.PosSemidef.one (n := Fin d)) θ σ
  rw [ProbabilityTheory.multivariateGaussian_zero_one, smul_zero, add_zero] at h
  rw [isoGaussian_def, h]

/-- Coordinate product representation of `isoGaussian d θ σ`. -/
theorem isoGaussian_eq_map_pi (d : ℕ) (θ : EuclideanSpace ℝ (Fin d)) (σ : ℝ) :
    isoGaussian d θ σ =
      (Measure.pi fun i : Fin d ↦ gaussianReal (θ i) ⟨σ ^ 2, sq_nonneg σ⟩).map (WithLp.toLp 2) := by
  let v : ℝ≥0 := ⟨σ ^ 2, sq_nonneg σ⟩
  rw [isoGaussian_eq_map_stdGaussian, ← ProbabilityTheory.map_pi_eq_stdGaussian,
    Measure.map_map (by fun_prop) (by fun_prop)]
  have hpi : (Measure.pi fun _ : Fin d ↦ gaussianReal 0 1).map (fun x i ↦ θ i + σ * x i) =
      Measure.pi fun i : Fin d ↦ gaussianReal (θ i) v := by
    have hfm : ∀ i : Fin d, AEMeasurable (fun t : ℝ ↦ θ i + σ * t) (gaussianReal 0 1) :=
      fun _ ↦ (measurable_const.add (measurable_const.mul measurable_id)).aemeasurable
    rw [Measure.pi_map_pi (f := fun (i : Fin d) (t : ℝ) ↦ θ i + σ * t) hfm]
    congr 1; funext i
    rw [TauCeti.Probability.gaussianReal_map_const_add_const_mul]
    simp only [mul_zero, add_zero, mul_one]
    rfl
  change _ = (Measure.pi fun i : Fin d ↦ gaussianReal (θ i) v).map (WithLp.toLp 2)
  rw [← hpi, Measure.map_map (WithLp.measurable_toLp 2 _) (by fun_prop)]
  congr 1

/-- Expected squared Euclidean norm of a standard Gaussian vector: $\mathbb{E}\|\xi\|_2^2 = d$. -/
theorem integral_norm_sq_stdGaussian (d : ℕ) :
    ∫ ξ : EuclideanSpace ℝ (Fin d), ‖ξ‖ ^ 2 ∂(stdGaussian (EuclideanSpace ℝ (Fin d))) =
      (d : ℝ) := by
  rw [← ProbabilityTheory.map_pi_eq_stdGaussian, integral_map (by fun_prop) (by fun_prop)]
  have hnorm : ∀ x : Fin d → ℝ, ‖WithLp.toLp 2 x‖ ^ 2 = ∑ i : Fin d, (x i) ^ 2 := fun x ↦ by
    rw [EuclideanSpace.norm_sq_eq]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp [Real.norm_eq_abs, sq_abs]
  simp_rw [hnorm]
  rw [integral_finsetSum]
  · have hcoord : ∀ i : Fin d,
        ∫ x : Fin d → ℝ, (x i) ^ 2 ∂(Measure.pi fun _ : Fin d ↦ gaussianReal 0 1) = 1 := fun i ↦ by
      have hmp := measurePreserving_eval (fun _ : Fin d ↦ gaussianReal 0 1) i
      have h1 : (∫ x : Fin d → ℝ, (x i) ^ 2 ∂(Measure.pi fun _ : Fin d ↦ gaussianReal 0 1)) =
          ∫ t : ℝ, t ^ 2 ∂(gaussianReal 0 1) := by
        conv_rhs => rw [← hmp.map_eq]
        rw [integral_map (measurable_pi_apply i).aemeasurable (by fun_prop)]
      rw [h1, TauCeti.Probability.integral_sq_gaussianReal]
      simp
    simp_rw [hcoord, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
  · intro i _
    have hmp := measurePreserving_eval (fun _ : Fin d ↦ gaussianReal 0 1) i
    have hint : Integrable (fun t : ℝ ↦ t ^ 2) (gaussianReal 0 1) := by
      have h2 := memLp_id_gaussianReal' (μ := 0) (v := 1) 2 ENNReal.ofNat_ne_top
      simpa using h2.integrable_sq
    exact (hmp.integrable_comp_of_integrable hint)

/-- Extended-nonnegative integral of $\|\xi\|_2^2$ under `stdGaussian`: equals `d`. -/
lemma lintegral_ofReal_norm_sq_stdGaussian (d : ℕ) :
    ∫⁻ ξ : EuclideanSpace ℝ (Fin d), ENNReal.ofReal (‖ξ‖ ^ 2)
        ∂(stdGaussian (EuclideanSpace ℝ (Fin d))) = (d : ℝ≥0∞) := by
  have hint : Integrable (fun ξ : EuclideanSpace ℝ (Fin d) ↦ ‖ξ‖ ^ 2)
      (stdGaussian (EuclideanSpace ℝ (Fin d))) := by
    simpa using (ProbabilityTheory.IsGaussian.memLp_two_id
      (μ := stdGaussian (EuclideanSpace ℝ (Fin d)))).norm.integrable_sq
  rw [← ofReal_integral_eq_lintegral_ofReal hint (.of_forall fun _ ↦ sq_nonneg _),
    integral_norm_sq_stdGaussian, ENNReal.ofReal_natCast]

/-- Closed-form KL divergence between isotropic Gaussians:
$D_{\mathrm{KL}}(\mathsf{N}(\theta_1, \sigma^2 I_d) \| \mathsf{N}(\theta_2, \sigma^2 I_d)) =
\frac{\|\theta_1 - \theta_2\|_2^2}{2 \sigma^2}$ for $\sigma \neq 0$. -/
theorem klDiv_isoGaussian {d : ℕ} (θ₁ θ₂ : EuclideanSpace ℝ (Fin d)) {σ : ℝ} (hσ : σ ≠ 0) :
    klDiv (isoGaussian d θ₁ σ) (isoGaussian d θ₂ σ) =
      ENNReal.ofReal (‖θ₁ - θ₂‖ ^ 2 / (2 * σ ^ 2)) := by
  have hσ2 : 0 < σ ^ 2 := sq_pos_of_ne_zero hσ
  have hS : ((σ ^ 2) • (1 : Matrix (Fin d) (Fin d) ℝ)).PosDef :=
    Matrix.PosDef.one.smul hσ2
  rw [isoGaussian_def, isoGaussian_def, klDiv_multivariateGaussian_same_cov θ₁ θ₂ hS]
  congr 1
  have hinv : ((σ ^ 2) • (1 : Matrix (Fin d) (Fin d) ℝ))⁻¹ =
      ((σ ^ 2)⁻¹) • (1 : Matrix (Fin d) (Fin d) ℝ) := by
    refine Matrix.inv_eq_right_inv ?_
    rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, smul_smul,
      mul_inv_cancel₀ hσ2.ne', one_smul]
  rw [hinv]
  have hlin : (((σ ^ 2)⁻¹) • (1 : Matrix (Fin d) (Fin d) ℝ)).toEuclideanLin (θ₂ - θ₁) =
      ((σ ^ 2)⁻¹) • (θ₂ - θ₁) := by simp
  rw [hlin, inner_smul_right, real_inner_self_eq_norm_sq, norm_sub_rev]
  ring

lemma klDiv_isoGaussian_ne_top {d : ℕ} (θ₁ θ₂ : EuclideanSpace ℝ (Fin d)) {σ : ℝ} (hσ : σ ≠ 0) :
    klDiv (isoGaussian d θ₁ σ) (isoGaussian d θ₂ σ) ≠ ∞ := by
  rw [klDiv_isoGaussian θ₁ θ₂ hσ]
  exact ENNReal.ofReal_ne_top

/-! ### Basic Risk Identities and Minimax Bounds -/

theorem estimatorRisk_eq_lintegral_stdGaussian {d : ℕ}
    {θhat : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} (hmeas : Measurable θhat)
    (θ : EuclideanSpace ℝ (Fin d)) (σ : ℝ) :
    estimatorRisk θhat θ σ =
      ∫⁻ ξ, ENNReal.ofReal (‖θhat (θ + σ • ξ) - θ‖ ^ 2)
        ∂(stdGaussian (EuclideanSpace ℝ (Fin d))) := by
  have hfm : Measurable (fun y : EuclideanSpace ℝ (Fin d) ↦ ENNReal.ofReal (‖θhat y - θ‖ ^ 2)) :=
    ((hmeas.sub measurable_const).norm.pow_const 2).ennreal_ofReal
  have haff : Measurable (fun ξ : EuclideanSpace ℝ (Fin d) ↦ θ + σ • ξ) := by fun_prop
  rw [estimatorRisk_def, isoGaussian_eq_map_stdGaussian, lintegral_map hfm haff]

lemma estimatorRisk_zero {d : ℕ} (θ : EuclideanSpace ℝ (Fin d)) (σ : ℝ) :
    estimatorRisk (fun _ ↦ (0 : EuclideanSpace ℝ (Fin d))) θ σ = ENNReal.ofReal (‖θ‖ ^ 2) := by
  rw [estimatorRisk_def]
  simp only [zero_sub, norm_neg, lintegral_const, measure_univ, mul_one]

lemma estimatorRisk_id {d : ℕ} (θ : EuclideanSpace ℝ (Fin d)) (σ : ℝ) :
    estimatorRisk id θ σ = ENNReal.ofReal (σ ^ 2 * (d : ℝ)) := by
  rw [estimatorRisk_eq_lintegral_stdGaussian measurable_id]
  have heq : ∀ ξ : EuclideanSpace ℝ (Fin d),
      ENNReal.ofReal (‖(θ + σ • ξ) - θ‖ ^ 2) =
        ENNReal.ofReal (σ ^ 2) * ENNReal.ofReal (‖ξ‖ ^ 2) := fun ξ ↦ by
    rw [add_sub_cancel_left, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs,
      ENNReal.ofReal_mul (sq_nonneg σ)]
  have hmeas : Measurable (fun ξ : EuclideanSpace ℝ (Fin d) ↦ ENNReal.ofReal (‖ξ‖ ^ 2)) :=
    (continuous_norm.pow 2).measurable.ennreal_ofReal
  simp_rw [id_eq, heq]
  rw [lintegral_const_mul _ hmeas, lintegral_ofReal_norm_sq_stdGaussian,
    ENNReal.ofReal_mul (sq_nonneg σ), ENNReal.ofReal_natCast]

lemma minimaxMSE_mono {d : ℕ} {Θ₁ Θ₂ : Set (EuclideanSpace ℝ (Fin d))} (hsub : Θ₁ ⊆ Θ₂) (σ : ℝ) :
    minimaxMSE Θ₁ σ ≤ minimaxMSE Θ₂ σ := by
  rw [minimaxMSE_def, minimaxMSE_def]
  refine le_iInf₂ fun θhat hmeas ↦ (iInf₂_le θhat hmeas).trans ?_
  rw [supRisk_def, supRisk_def]
  exact iSup₂_le fun θ hθ ↦ le_iSup₂ (f := fun θ (_ : θ ∈ Θ₂) ↦ estimatorRisk θhat θ σ) θ (hsub hθ)

lemma minimaxMSE_le_supRisk {d : ℕ} {θhat : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hmeas : Measurable θhat) (Θ : Set (EuclideanSpace ℝ (Fin d))) (σ : ℝ) :
    minimaxMSE Θ σ ≤ supRisk θhat Θ σ := by
  rw [minimaxMSE_def]
  exact iInf₂_le θhat hmeas

lemma minimaxMSE_le_mleRisk {d : ℕ} (Θ : Set (EuclideanSpace ℝ (Fin d))) (σ : ℝ) :
    minimaxMSE Θ σ ≤ mleRisk Θ σ := by
  rw [mleRisk_def]
  exact minimaxMSE_le_supRisk (measurable_mleProj Θ) Θ σ

lemma minimaxMSE_le_noise_dim {d : ℕ} (Θ : Set (EuclideanSpace ℝ (Fin d))) (σ : ℝ) :
    minimaxMSE Θ σ ≤ ENNReal.ofReal (σ ^ 2 * (d : ℝ)) := by
  refine (minimaxMSE_le_supRisk measurable_id Θ σ).trans ?_
  rw [supRisk_def]
  exact iSup₂_le fun θ _ ↦ (estimatorRisk_id θ σ).le

lemma minimaxMSE_le_setRad_sq {d : ℕ} (Θ : Set (EuclideanSpace ℝ (Fin d))) (σ : ℝ) :
    minimaxMSE Θ σ ≤ setRad Θ ^ 2 := by
  refine (minimaxMSE_le_supRisk
    (measurable_const (a := (0 : EuclideanSpace ℝ (Fin d)))) Θ σ).trans ?_
  rw [supRisk_def]
  refine iSup₂_le fun θ hθ ↦ ?_
  rw [estimatorRisk_zero, sq, ENNReal.ofReal_mul (norm_nonneg θ), sq, setRad_def]
  have hle : ENNReal.ofReal ‖θ‖ ≤ ⨆ x ∈ Θ, ENNReal.ofReal ‖x‖ :=
    le_iSup₂ (f := fun x (_ : x ∈ Θ) ↦ ENNReal.ofReal ‖x‖) θ hθ
  exact mul_le_mul' hle hle

/-! ### Information-Theoretic Minimax Lower-Bound Wrappers (Le Cam & Fano) -/

private lemma markov_sq_le_estimatorRisk {d : ℕ}
    {θhat : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} (hmeas : Measurable θhat)
    (θ : EuclideanSpace ℝ (Fin d)) (σ : ℝ) {s : ℝ} (hs : 0 ≤ s) :
    ENNReal.ofReal (s ^ 2 * (isoGaussian d θ σ).real {y | s ≤ dist (θhat y) θ}) ≤
      estimatorRisk θhat θ σ := by
  let A : Set (EuclideanSpace ℝ (Fin d)) := {y | s ≤ dist (θhat y) θ}
  have hA : MeasurableSet A := measurableSet_le measurable_const (hmeas.dist measurable_const)
  rw [ENNReal.ofReal_mul (sq_nonneg s),
    ofReal_measureReal (measure_ne_top (isoGaussian d θ σ) _), estimatorRisk_def]
  calc ENNReal.ofReal (s ^ 2) * isoGaussian d θ σ A
      = ∫⁻ _ in A, ENNReal.ofReal (s ^ 2) ∂(isoGaussian d θ σ) := by
        rw [setLIntegral_const]
    _ ≤ ∫⁻ y in A, ENNReal.ofReal (‖θhat y - θ‖ ^ 2) ∂(isoGaussian d θ σ) := by
        refine setLIntegral_mono_ae (by fun_prop) (.of_forall fun y hy ↦ ?_)
        rw [Set.mem_ofPred_eq, dist_eq_norm] at hy
        exact ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ hs hy 2)
    _ ≤ ∫⁻ y, ENNReal.ofReal (‖θhat y - θ‖ ^ 2) ∂(isoGaussian d θ σ) :=
        setLIntegral_le_lintegral A _

/-- **Le Cam two-point minimax lower bound (Pinsker form)** for `minimaxMSE`. -/
theorem le_cam_pinsker_minimaxMSE {d : ℕ} {Θ : Set (EuclideanSpace ℝ (Fin d))}
    {θ₀ θ₁ : EuclideanSpace ℝ (Fin d)} (h0 : θ₀ ∈ Θ) (h1 : θ₁ ∈ Θ) {σ : ℝ} (hσ : 0 < σ) :
    ENNReal.ofReal ((‖θ₀ - θ₁‖ ^ 2 / 8) * (1 - Real.sqrt (‖θ₀ - θ₁‖ ^ 2 / (4 * σ ^ 2)))) ≤
      minimaxMSE Θ σ := by
  rw [minimaxMSE_def]
  refine le_iInf₂ fun θhat hmeas ↦ ?_
  set s : ℝ := ‖θ₀ - θ₁‖ / 2
  have hs : 0 ≤ s := by positivity
  have hsep : 2 * s ≤ dist θ₀ θ₁ := by dsimp [s]; rw [dist_eq_norm]; linarith
  have hA : MeasurableSet {y | s ≤ dist (θhat y) θ₀} :=
    measurableSet_le measurable_const (hmeas.dist measurable_const)
  have hpin := ProbabilityTheory.two_hypotheses_pinsker_lower_bound
    (isoGaussian d θ₀ σ) (isoGaussian d θ₁ σ) hsep
    (klDiv_isoGaussian_ne_top θ₁ θ₀ hσ.ne') θhat hA
  rw [klDiv_isoGaussian θ₁ θ₀ hσ.ne', ENNReal.toReal_ofReal (by positivity), norm_sub_rev] at hpin
  have hdiv : ‖θ₀ - θ₁‖ ^ 2 / (2 * σ ^ 2) / 2 = ‖θ₀ - θ₁‖ ^ 2 / (4 * σ ^ 2) := by ring
  rw [hdiv] at hpin
  have hmax : (‖θ₀ - θ₁‖ ^ 2 / 8) * (1 - Real.sqrt (‖θ₀ - θ₁‖ ^ 2 / (4 * σ ^ 2))) ≤
      max (s ^ 2 * (isoGaussian d θ₀ σ).real {y | s ≤ dist (θhat y) θ₀})
          (s ^ 2 * (isoGaussian d θ₁ σ).real {y | s ≤ dist (θhat y) θ₁}) := by
    have hs2 : s ^ 2 * ((1 - Real.sqrt (‖θ₀ - θ₁‖ ^ 2 / (4 * σ ^ 2))) / 2) =
        (‖θ₀ - θ₁‖ ^ 2 / 8) * (1 - Real.sqrt (‖θ₀ - θ₁‖ ^ 2 / (4 * σ ^ 2))) := by
      dsimp [s]; ring
    rw [← hs2, ← mul_max_of_nonneg _ _ (sq_nonneg s)]
    exact mul_le_mul_of_nonneg_left hpin (sq_nonneg s)
  calc ENNReal.ofReal ((‖θ₀ - θ₁‖ ^ 2 / 8) * (1 - Real.sqrt (‖θ₀ - θ₁‖ ^ 2 / (4 * σ ^ 2))))
      ≤ ENNReal.ofReal (max (s ^ 2 * (isoGaussian d θ₀ σ).real {y | s ≤ dist (θhat y) θ₀})
          (s ^ 2 * (isoGaussian d θ₁ σ).real {y | s ≤ dist (θhat y) θ₁})) :=
        ENNReal.ofReal_le_ofReal hmax
    _ = max (ENNReal.ofReal (s ^ 2 * (isoGaussian d θ₀ σ).real {y | s ≤ dist (θhat y) θ₀}))
            (ENNReal.ofReal (s ^ 2 * (isoGaussian d θ₁ σ).real {y | s ≤ dist (θhat y) θ₁})) :=
        ENNReal.ofReal_max _ _
    _ ≤ supRisk θhat Θ σ := by
        rw [supRisk_def]
        refine max_le ?_ ?_
        · exact (markov_sq_le_estimatorRisk hmeas θ₀ σ hs).trans
            (le_iSup₂ (f := fun θ (_ : θ ∈ Θ) ↦ estimatorRisk θhat θ σ) θ₀ h0)
        · exact (markov_sq_le_estimatorRisk hmeas θ₁ σ hs).trans
            (le_iSup₂ (f := fun θ (_ : θ ∈ Θ) ↦ estimatorRisk θhat θ σ) θ₁ h1)

/-- **Le Cam two-point minimax lower bound (Bretagnolle–Huber form)** for `minimaxMSE`. -/
theorem le_cam_bretagnolleHuber_minimaxMSE {d : ℕ} {Θ : Set (EuclideanSpace ℝ (Fin d))}
    {θ₀ θ₁ : EuclideanSpace ℝ (Fin d)} (h0 : θ₀ ∈ Θ) (h1 : θ₁ ∈ Θ) {σ : ℝ} (hσ : 0 < σ) :
    ENNReal.ofReal ((‖θ₀ - θ₁‖ ^ 2 / 8) *
        (1 - Real.sqrt (1 - Real.exp (-(‖θ₀ - θ₁‖ ^ 2 / (2 * σ ^ 2)))))) ≤
      minimaxMSE Θ σ := by
  rw [minimaxMSE_def]
  refine le_iInf₂ fun θhat hmeas ↦ ?_
  set s : ℝ := ‖θ₀ - θ₁‖ / 2
  have hs : 0 ≤ s := by positivity
  have hsep : 2 * s ≤ dist θ₀ θ₁ := by dsimp [s]; rw [dist_eq_norm]; linarith
  have hA : MeasurableSet {y | s ≤ dist (θhat y) θ₀} :=
    measurableSet_le measurable_const (hmeas.dist measurable_const)
  have hbh := ProbabilityTheory.two_hypotheses_bretagnolleHuber_sqrt_lower_bound
    (isoGaussian d θ₀ σ) (isoGaussian d θ₁ σ) hsep
    (klDiv_isoGaussian_ne_top θ₁ θ₀ hσ.ne') θhat hA
  rw [klDiv_isoGaussian θ₁ θ₀ hσ.ne', ENNReal.toReal_ofReal (by positivity), norm_sub_rev] at hbh
  have hmax : (‖θ₀ - θ₁‖ ^ 2 / 8) *
        (1 - Real.sqrt (1 - Real.exp (-(‖θ₀ - θ₁‖ ^ 2 / (2 * σ ^ 2))))) ≤
      max (s ^ 2 * (isoGaussian d θ₀ σ).real {y | s ≤ dist (θhat y) θ₀})
          (s ^ 2 * (isoGaussian d θ₁ σ).real {y | s ≤ dist (θhat y) θ₁}) := by
    have hs2 : s ^ 2 * ((1 - Real.sqrt (1 - Real.exp (-(‖θ₀ - θ₁‖ ^ 2 / (2 * σ ^ 2))))) / 2) =
        (‖θ₀ - θ₁‖ ^ 2 / 8) *
          (1 - Real.sqrt (1 - Real.exp (-(‖θ₀ - θ₁‖ ^ 2 / (2 * σ ^ 2))))) := by
      dsimp [s]; ring
    rw [← hs2, ← mul_max_of_nonneg _ _ (sq_nonneg s)]
    exact mul_le_mul_of_nonneg_left hbh (sq_nonneg s)
  calc ENNReal.ofReal ((‖θ₀ - θ₁‖ ^ 2 / 8) *
          (1 - Real.sqrt (1 - Real.exp (-(‖θ₀ - θ₁‖ ^ 2 / (2 * σ ^ 2))))))
      ≤ max (ENNReal.ofReal (s ^ 2 * (isoGaussian d θ₀ σ).real {y | s ≤ dist (θhat y) θ₀}))
            (ENNReal.ofReal (s ^ 2 * (isoGaussian d θ₁ σ).real {y | s ≤ dist (θhat y) θ₁})) :=
        (ENNReal.ofReal_le_ofReal hmax).trans_eq (ENNReal.ofReal_max _ _)
    _ ≤ supRisk θhat Θ σ := by
        rw [supRisk_def]
        refine max_le ?_ ?_
        · exact (markov_sq_le_estimatorRisk hmeas θ₀ σ hs).trans
            (le_iSup₂ (f := fun θ (_ : θ ∈ Θ) ↦ estimatorRisk θhat θ σ) θ₀ h0)
        · exact (markov_sq_le_estimatorRisk hmeas θ₁ σ hs).trans
            (le_iSup₂ (f := fun θ (_ : θ ∈ Θ) ↦ estimatorRisk θhat θ σ) θ₁ h1)

/-- **Fano's minimax lower bound** for `minimaxMSE` on a finite $\delta$-separated packing
$S \subseteq \Theta$ centered around an anchor point $\theta_0 \in \mathbb{R}^d$. -/
theorem fano_minimaxMSE {d : ℕ} {Θ : Set (EuclideanSpace ℝ (Fin d))}
    {S : Finset (EuclideanSpace ℝ (Fin d))} (hS : 2 ≤ S.card) (hSΘ : ↑S ⊆ Θ)
    {δ : ℝ} (hδ : 0 ≤ δ) (hsep : ∀ u ∈ S, ∀ v ∈ S, u ≠ v → δ ≤ ‖u - v‖)
    (θ₀ : EuclideanSpace ℝ (Fin d)) {σ β : ℝ} (hσ : 0 < σ)
    (hkl : ∀ u ∈ S, ‖u - θ₀‖ ^ 2 / (2 * σ ^ 2) ≤ β) :
    ENNReal.ofReal ((δ ^ 2 / 4) * (1 - (β + Real.log 2) / Real.log S.card)) ≤
      minimaxMSE Θ σ := by
  rw [minimaxMSE_def]
  refine le_iInf₂ fun θhat hmeas ↦ ?_
  let A : EuclideanSpace ℝ (Fin d) → Set (EuclideanSpace ℝ (Fin d)) :=
    fun u ↦ {y | dist (θhat y) u < δ / 2}
  have hA_meas : ∀ u ∈ S, MeasurableSet (A u) := fun u _ ↦
    measurableSet_lt (hmeas.dist measurable_const) measurable_const
  have hdisj : (S : Set (EuclideanSpace ℝ (Fin d))).PairwiseDisjoint A := by
    intro u hu v hv huv
    rw [Function.onFun, Set.disjoint_left]
    intro y hyu hyv
    simp only [A, Set.mem_ofPred_eq, dist_eq_norm] at hyu hyv
    have htri : ‖u - v‖ ≤ ‖θhat y - u‖ + ‖θhat y - v‖ := by
      calc ‖u - v‖ = ‖(u - θhat y) + (θhat y - v)‖ := by abel_nf
        _ ≤ ‖u - θhat y‖ + ‖θhat y - v‖ := norm_add_le _ _
        _ = ‖θhat y - u‖ + ‖θhat y - v‖ := by rw [norm_sub_rev]
    linarith [hsep u hu v hv huv]
  have hfano := InformationTheory.one_sub_avg_klDiv_add_log_two_div_log_le hS hdisj hA_meas
    (Q := fun u ↦ isoGaussian d u σ) (fun _ _ ↦ inferInstance) (isoGaussian d θ₀ σ)
    (fun u _ ↦ klDiv_isoGaussian_ne_top u θ₀ hσ.ne')
  have hSpos : (0 : ℝ) < S.card := by exact_mod_cast (by omega : 0 < S.card)
  have hlog_pos : 0 < Real.log S.card :=
    Real.log_pos (by exact_mod_cast (by omega : 1 < S.card))
  have hkl_avg :
      (∑ u ∈ S, (klDiv (isoGaussian d u σ) (isoGaussian d θ₀ σ)).toReal) / S.card ≤ β := by
    rw [div_le_iff₀ hSpos]
    calc ∑ u ∈ S, (klDiv (isoGaussian d u σ) (isoGaussian d θ₀ σ)).toReal
        ≤ ∑ _u ∈ S, β := Finset.sum_le_sum fun u hu ↦ by
          rw [klDiv_isoGaussian u θ₀ hσ.ne', ENNReal.toReal_ofReal (by positivity)]
          exact hkl u hu
      _ = β * S.card := by simp [mul_comm]
  set pBar : ℝ := (∑ u ∈ S, (isoGaussian d u σ).real (A u)) / S.card
  have h1p : 1 - (β + Real.log 2) / Real.log S.card ≤ 1 - pBar := by
    have : ((∑ u ∈ S, (klDiv (isoGaussian d u σ) (isoGaussian d θ₀ σ)).toReal) / S.card +
        Real.log 2) / Real.log S.card ≤ (β + Real.log 2) / Real.log S.card := by gcongr
    linarith
  have hScard_ne : (S.card : ℝ≥0∞) ≠ 0 := by exact_mod_cast (by omega : S.card ≠ 0)
  have hterm : ∀ u ∈ S, ENNReal.ofReal ((δ ^ 2 / 4) * (1 - (isoGaussian d u σ).real (A u))) ≤
      supRisk θhat Θ σ := fun u hu ↦ by
    rw [supRisk_def]
    have hcompl : (A u)ᶜ = {y | δ / 2 ≤ dist (θhat y) u} := by
      ext y; simp [A]
    have heq : 1 - (isoGaussian d u σ).real (A u) =
        (isoGaussian d u σ).real {y | δ / 2 ≤ dist (θhat y) u} := by
      rw [← hcompl, measureReal_compl (hA_meas u hu), probReal_univ]
    have hsq : (δ / 2) ^ 2 = δ ^ 2 / 4 := by ring
    rw [heq, ← hsq]
    exact (markov_sq_le_estimatorRisk hmeas u σ (by positivity)).trans
      (le_iSup₂ (f := fun θ (_ : θ ∈ Θ) ↦ estimatorRisk θhat θ σ) u (hSΘ hu))
  have havg_le : ENNReal.ofReal ((δ ^ 2 / 4) * (1 - pBar)) ≤ supRisk θhat Θ σ := by
    refine (ENNReal.mul_le_mul_iff_right hScard_ne (ENNReal.natCast_ne_top S.card)).mp ?_
    have hnn : ∀ u ∈ S, 0 ≤ (δ ^ 2 / 4) * (1 - (isoGaussian d u σ).real (A u)) := fun u _ ↦
      mul_nonneg (by positivity)
        (sub_nonneg.mpr ((measureReal_mono (Set.subset_univ _)).trans_eq probReal_univ))
    have hsum_eq : (S.card : ℝ) * ((δ ^ 2 / 4) * (1 - pBar)) =
        ∑ u ∈ S, (δ ^ 2 / 4) * (1 - (isoGaussian d u σ).real (A u)) := by
      dsimp [pBar]
      rw [← Finset.mul_sum, Finset.sum_sub_distrib]
      simp only [Finset.sum_const, nsmul_eq_mul, mul_one]
      field_simp [hSpos.ne']
    calc (S.card : ℝ≥0∞) * ENNReal.ofReal ((δ ^ 2 / 4) * (1 - pBar))
        = ENNReal.ofReal ((S.card : ℝ) * ((δ ^ 2 / 4) * (1 - pBar))) := by
          rw [ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast]
      _ = ∑ u ∈ S, ENNReal.ofReal ((δ ^ 2 / 4) * (1 - (isoGaussian d u σ).real (A u))) := by
          rw [hsum_eq, ENNReal.ofReal_sum_of_nonneg hnn]
      _ ≤ ∑ _u ∈ S, supRisk θhat Θ σ := Finset.sum_le_sum hterm
      _ = (S.card : ℝ≥0∞) * supRisk θhat Θ σ := by simp
  exact (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left h1p (by positivity))).trans havg_le

/-! ### Scaling Laws under $r \Theta$ (Section 3.1) -/

/-- Exact rescaling of `minimaxMSE` for arbitrary $\Theta \subset \mathbb{R}^d$ and $r > 0$:
$\mathcal{M}(r \Theta, \sigma) = r^2 \mathcal{M}(\Theta, \sigma / r)$. -/
theorem minimaxMSE_smul {d : ℕ} (Θ : Set (EuclideanSpace ℝ (Fin d))) {r : ℝ} (hr : 0 < r)
    (σ : ℝ) :
    minimaxMSE (r • Θ) σ = ENNReal.ofReal (r ^ 2) * minimaxMSE Θ (σ / r) := by
  have hr2_ne : ENNReal.ofReal (r ^ 2) ≠ 0 := (ENNReal.ofReal_pos.mpr (sq_pos_of_pos hr)).ne'
  have hr2_top : ENNReal.ofReal (r ^ 2) ≠ ∞ := ENNReal.ofReal_ne_top
  have hscale : ∀ (θhat : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
      (hmeas : Measurable θhat) (θ : EuclideanSpace ℝ (Fin d)),
      estimatorRisk θhat (r • θ) σ =
        ENNReal.ofReal (r ^ 2) * estimatorRisk (fun y ↦ r⁻¹ • θhat (r • y)) θ (σ / r) := by
    intro θhat hmeas θ
    have hmeas_scaled : Measurable (fun y : EuclideanSpace ℝ (Fin d) ↦ r⁻¹ • θhat (r • y)) :=
      measurable_const_smul r⁻¹ |>.comp (hmeas.comp (measurable_const_smul r))
    have hmeas_int : Measurable fun ξ : EuclideanSpace ℝ (Fin d) ↦
        ENNReal.ofReal (‖r⁻¹ • θhat (r • (θ + (σ / r) • ξ)) - θ‖ ^ 2) :=
      (((hmeas_scaled.comp (measurable_const.add (measurable_const_smul (σ / r)))).sub
        measurable_const).norm.pow_const 2).ennreal_ofReal
    rw [estimatorRisk_eq_lintegral_stdGaussian hmeas,
      estimatorRisk_eq_lintegral_stdGaussian hmeas_scaled,
      ← lintegral_const_mul _ hmeas_int]
    refine lintegral_congr fun ξ ↦ ?_
    have harg : r • (θ + (σ / r) • ξ) = r • θ + σ • ξ := by
      rw [smul_add, smul_smul, mul_div_cancel₀ σ hr.ne']
    have hnorm : ‖r⁻¹ • θhat (r • θ + σ • ξ) - θ‖ = r⁻¹ * ‖θhat (r • θ + σ • ξ) - r • θ‖ := by
      have : r⁻¹ • θhat (r • θ + σ • ξ) - θ = r⁻¹ • (θhat (r • θ + σ • ξ) - r • θ) := by
        rw [smul_sub, smul_smul, inv_mul_cancel₀ hr.ne', one_smul]
      rw [this, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hr)]
    rw [harg, hnorm, mul_pow, ← ENNReal.ofReal_mul (sq_nonneg r)]
    congr 1
    field_simp [hr.ne']
  apply le_antisymm
  · rw [minimaxMSE_def Θ (σ / r), ENNReal.mul_iInf_of_ne hr2_ne hr2_top]
    refine le_iInf fun θhat ↦ ?_
    rw [ENNReal.mul_iInf_of_ne hr2_ne hr2_top]
    refine le_iInf fun hmeas ↦ ?_
    let θhat' : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) :=
      fun y ↦ r • θhat (r⁻¹ • y)
    have hmeas' : Measurable θhat' :=
      measurable_const_smul r |>.comp (hmeas.comp (measurable_const_smul r⁻¹))
    refine (minimaxMSE_le_supRisk hmeas' (r • Θ) σ).trans ?_
    rw [supRisk_def, supRisk_def, ENNReal.mul_iSup]
    refine iSup₂_le fun θ' hθ' ↦ ?_
    rcases Set.mem_smul_set.mp hθ' with ⟨θ, hθ, rfl⟩
    have hback : (fun y ↦ r⁻¹ • θhat' (r • y)) = θhat := by
      funext y
      simp only [θhat', smul_smul, inv_mul_cancel₀ hr.ne', one_smul]
    rw [hscale θhat' hmeas' θ, hback]
    refine le_trans ?_ (le_iSup (fun θ ↦ ENNReal.ofReal (r ^ 2) *
      ⨆ (_ : θ ∈ Θ), estimatorRisk θhat θ (σ / r)) θ)
    rw [ENNReal.mul_iSup]
    exact le_iSup (fun _ : θ ∈ Θ ↦ ENNReal.ofReal (r ^ 2) * estimatorRisk θhat θ (σ / r)) hθ
  · rw [minimaxMSE_def (r • Θ) σ]
    refine le_iInf₂ fun θhat hmeas ↦ ?_
    let θhat0 : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) :=
      fun y ↦ r⁻¹ • θhat (r • y)
    have hmeas0 : Measurable θhat0 :=
      measurable_const_smul r⁻¹ |>.comp (hmeas.comp (measurable_const_smul r))
    calc ENNReal.ofReal (r ^ 2) * minimaxMSE Θ (σ / r)
        ≤ ENNReal.ofReal (r ^ 2) * supRisk θhat0 Θ (σ / r) :=
          mul_le_mul_right (minimaxMSE_le_supRisk hmeas0 Θ (σ / r)) _
      _ ≤ supRisk θhat (r • Θ) σ := by
          rw [supRisk_def, supRisk_def, ENNReal.mul_iSup]
          refine iSup_le fun θ ↦ ?_
          rw [ENNReal.mul_iSup]
          refine iSup_le fun hθ ↦ ?_
          rw [← hscale θhat hmeas θ]
          exact le_iSup₂ (f := fun θ' (_ : θ' ∈ r • Θ) ↦ estimatorRisk θhat θ' σ)
            (r • θ) (Set.smul_mem_smul_set hθ)

/-- Scaling equivariance of Euclidean projection onto a closed convex nonempty set:
$\Pi_{r \Theta}(r y) = r \Pi_\Theta(y)$ for $r > 0$. -/
theorem mleProj_smul_of_convex {d : ℕ} {Θ : Set (EuclideanSpace ℝ (Fin d))}
    (hne : Θ.Nonempty) (hcl : IsClosed Θ) (hconv : Convex ℝ Θ) {r : ℝ} (hr : 0 < r)
    (y : EuclideanSpace ℝ (Fin d)) :
    mleProj (r • Θ) (r • y) = r • mleProj Θ y := by
  have hne' : (r • Θ).Nonempty := hne.smul_set
  have hcl' : IsClosed (r • Θ) := by
    have heq : r • Θ = (fun x : EuclideanSpace ℝ (Fin d) ↦ r⁻¹ • x) ⁻¹' Θ := by
      ext x
      rw [Set.mem_smul_set, Set.mem_preimage]
      constructor
      · rintro ⟨u, hu, rfl⟩
        simpa [smul_smul, inv_mul_cancel₀ hr.ne'] using hu
      · intro hx
        exact ⟨r⁻¹ • x, hx, by rw [smul_smul, mul_inv_cancel₀ hr.ne', one_smul]⟩
    rw [heq]
    exact hcl.preimage (continuous_const_smul r⁻¹)
  have hconv' : Convex ℝ (r • Θ) := hconv.smul r
  symm
  rw [eq_mleProj_iff_inner_le_zero hne' hcl' hconv']
  refine ⟨Set.smul_mem_smul_set (mleProj_mem hne hcl y), fun θ' hθ' ↦ ?_⟩
  rcases Set.mem_smul_set.mp hθ' with ⟨θ, hθ, rfl⟩
  rw [← smul_sub, ← smul_sub, inner_smul_left, inner_smul_right]
  simp only [conj_trivial]
  have hle := inner_sub_mleProj_le_zero hne hcl hconv y hθ
  nlinarith [sq_nonneg r]

/-- Exact rescaling of `mleRisk` for closed convex nonempty $\Theta$ and $r > 0$:
$\mathcal{R}^{\mathsf{MLE}}(r \Theta, \sigma) =
r^2 \mathcal{R}^{\mathsf{MLE}}(\Theta, \sigma / r)$. -/
theorem mleRisk_smul_of_convex {d : ℕ} {Θ : Set (EuclideanSpace ℝ (Fin d))}
    (hne : Θ.Nonempty) (hcl : IsClosed Θ) (hconv : Convex ℝ Θ) {r : ℝ} (hr : 0 < r) (σ : ℝ) :
    mleRisk (r • Θ) σ = ENNReal.ofReal (r ^ 2) * mleRisk Θ (σ / r) := by
  rw [mleRisk_def, mleRisk_def, supRisk_def, supRisk_def, ENNReal.mul_iSup]
  have hterm : ∀ θ : EuclideanSpace ℝ (Fin d),
      estimatorRisk (mleProj (r • Θ)) (r • θ) σ =
        ENNReal.ofReal (r ^ 2) * estimatorRisk (mleProj Θ) θ (σ / r) := fun θ ↦ by
    have hmeas_int : Measurable fun ξ : EuclideanSpace ℝ (Fin d) ↦
        ENNReal.ofReal (‖mleProj Θ (θ + (σ / r) • ξ) - θ‖ ^ 2) :=
      ((((measurable_mleProj Θ).comp (measurable_const.add
        (measurable_const_smul (σ / r)))).sub measurable_const).norm.pow_const 2).ennreal_ofReal
    rw [estimatorRisk_eq_lintegral_stdGaussian (measurable_mleProj _),
      estimatorRisk_eq_lintegral_stdGaussian (measurable_mleProj _),
      ← lintegral_const_mul _ hmeas_int]
    refine lintegral_congr fun ξ ↦ ?_
    have harg : r • θ + σ • ξ = r • (θ + (σ / r) • ξ) := by
      rw [smul_add, smul_smul, mul_div_cancel₀ σ hr.ne']
    rw [harg, mleProj_smul_of_convex hne hcl hconv hr, ← smul_sub, norm_smul, Real.norm_eq_abs,
      abs_of_pos hr, mul_pow, ENNReal.ofReal_mul (sq_nonneg r)]
  apply le_antisymm
  · refine iSup₂_le fun θ' hθ' ↦ ?_
    rcases Set.mem_smul_set.mp hθ' with ⟨θ, hθ, rfl⟩
    rw [hterm θ]
    refine le_trans ?_ (le_iSup (fun θ ↦ ENNReal.ofReal (r ^ 2) *
      ⨆ (_ : θ ∈ Θ), estimatorRisk (mleProj Θ) θ (σ / r)) θ)
    rw [ENNReal.mul_iSup]
    exact le_iSup (fun _ : θ ∈ Θ ↦
      ENNReal.ofReal (r ^ 2) * estimatorRisk (mleProj Θ) θ (σ / r)) hθ
  · refine iSup_le fun θ ↦ ?_
    rw [ENNReal.mul_iSup]
    refine iSup_le fun hθ ↦ ?_
    rw [← hterm θ]
    exact le_iSup₂ (f := fun θ' (_ : θ' ∈ r • Θ) ↦ estimatorRisk (mleProj (r • Θ)) θ' σ)
      (r • θ) (Set.smul_mem_smul_set hθ)

/-- Scale invariance of the competitive ratio for closed convex nonempty $\Theta$ and $r > 0$:
$\mathfrak{C}^{\mathsf{MLE}}(r \Theta, \sigma) =
\mathfrak{C}^{\mathsf{MLE}}(\Theta, \sigma / r)$. -/
theorem mleCompRatio_smul_of_convex {d : ℕ} {Θ : Set (EuclideanSpace ℝ (Fin d))}
    (hne : Θ.Nonempty) (hcl : IsClosed Θ) (hconv : Convex ℝ Θ) {r : ℝ} (hr : 0 < r) (σ : ℝ) :
    mleCompRatio (r • Θ) σ = mleCompRatio Θ (σ / r) := by
  rw [mleCompRatio_def, mleCompRatio_def, mleRisk_smul_of_convex hne hcl hconv hr σ,
    minimaxMSE_smul Θ hr σ, ENNReal.toReal_mul, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (sq_nonneg r), mul_div_mul_left _ _ (sq_pos_of_pos hr).ne']

/-! ### Exact $n$-Sample to Single-Sample Reductions (Section 3.2) -/

private noncomputable def prodToEuclid (n d : ℕ) :
    (Fin n → EuclideanSpace ℝ (Fin d)) → EuclideanSpace ℝ (Fin n × Fin d) :=
  fun Y ↦ WithLp.toLp 2 fun p : Fin n × Fin d ↦ Y p.1 p.2

private noncomputable def euclidToProd (n d : ℕ) :
    EuclideanSpace ℝ (Fin n × Fin d) → (Fin n → EuclideanSpace ℝ (Fin d)) :=
  fun x i ↦ WithLp.toLp 2 fun j : Fin d ↦ x (i, j)

private lemma measurable_prodToEuclid (n d : ℕ) : Measurable (prodToEuclid n d) := by
  unfold prodToEuclid
  refine (WithLp.measurable_toLp 2 _).comp (Measurable.of_eval fun p ↦ ?_)
  exact ((measurable_pi_apply p.2).comp (WithLp.measurable_ofLp 2 _)).comp (measurable_pi_apply p.1)

private lemma measurable_euclidToProd (n d : ℕ) : Measurable (euclidToProd n d) := by
  unfold euclidToProd
  refine Measurable.of_eval fun i ↦ ?_
  refine (WithLp.measurable_toLp 2 _).comp (Measurable.of_eval fun j ↦ ?_)
  exact (measurable_pi_apply (i, j)).comp (WithLp.measurable_ofLp 2 _)

private lemma euclidToProd_prodToEuclid (n d : ℕ) (Y : Fin n → EuclideanSpace ℝ (Fin d)) :
    euclidToProd n d (prodToEuclid n d Y) = Y := by
  ext i j; rfl

private lemma prodToEuclid_euclidToProd (n d : ℕ) (x : EuclideanSpace ℝ (Fin n × Fin d)) :
    prodToEuclid n d (euclidToProd n d x) = x := by
  ext p; rfl

private lemma map_prodToEuclid_isoGaussianPi (n d : ℕ) (μ : EuclideanSpace ℝ (Fin d)) (τ : ℝ) :
    (isoGaussianPi n d μ τ).map (prodToEuclid n d) =
      multivariateGaussian (WithLp.toLp 2 fun p : Fin n × Fin d ↦ μ p.2)
        ((τ ^ 2) • (1 : Matrix (Fin n × Fin d) (Fin n × Fin d) ℝ)) := by
  let v : ℝ≥0 := ⟨τ ^ 2, sq_nonneg τ⟩
  have h1 : multivariateGaussian (WithLp.toLp 2 fun p : Fin n × Fin d ↦ μ p.2)
        ((τ ^ 2) • (1 : Matrix (Fin n × Fin d) (Fin n × Fin d) ℝ)) =
      (Measure.pi fun p : Fin n × Fin d ↦ gaussianReal (μ p.2) v).map (WithLp.toLp 2) := by
    have haff := TauCeti.Probability.map_add_smul_multivariateGaussian
      (0 : EuclideanSpace ℝ (Fin n × Fin d)) (Matrix.PosSemidef.one (n := Fin n × Fin d))
      (WithLp.toLp 2 fun p : Fin n × Fin d ↦ μ p.2) τ
    rw [ProbabilityTheory.multivariateGaussian_zero_one, smul_zero, add_zero] at haff
    rw [← haff, ← ProbabilityTheory.map_pi_eq_stdGaussian,
      Measure.map_map (by fun_prop) (by fun_prop)]
    have hpi : (Measure.pi fun _ : Fin n × Fin d ↦ gaussianReal 0 1).map
        (fun x p ↦ μ p.2 + τ * x p) =
        Measure.pi fun p : Fin n × Fin d ↦ gaussianReal (μ p.2) v := by
      have hfm : ∀ p : Fin n × Fin d,
          AEMeasurable (fun t : ℝ ↦ μ p.2 + τ * t) (gaussianReal 0 1) :=
        fun _ ↦ (measurable_const.add (measurable_const.mul measurable_id)).aemeasurable
      rw [Measure.pi_map_pi (f := fun (p : Fin n × Fin d) (t : ℝ) ↦ μ p.2 + τ * t) hfm]
      congr 1; funext p
      rw [TauCeti.Probability.gaussianReal_map_const_add_const_mul]
      simp only [mul_zero, add_zero, mul_one]
      rfl
    rw [← hpi, Measure.map_map (WithLp.measurable_toLp 2 _) (by fun_prop)]
    congr 1
  rw [h1, isoGaussianPi_def]
  simp_rw [isoGaussian_eq_map_pi]
  have hpm : ∀ _ : Fin n, IsProbabilityMeasure
      ((Measure.pi fun i : Fin d ↦ gaussianReal (μ i) v).map (WithLp.toLp 2)) :=
    fun _ ↦ Measure.isProbabilityMeasure_map_iff (f := WithLp.toLp 2)
      (WithLp.measurable_toLp 2 _).aemeasurable |>.mpr inferInstance
  have hmap_pi_meas : Measurable (fun (x : Fin n → Fin d → ℝ) (i : Fin n) ↦ WithLp.toLp 2 (x i)) :=
    Measurable.of_eval fun i ↦ (WithLp.measurable_toLp 2 _).comp (measurable_pi_apply i)
  have hpi_toLp : Measure.pi (fun _ : Fin n ↦
        (Measure.pi fun i : Fin d ↦ gaussianReal (μ i) v).map (WithLp.toLp 2)) =
      (Measure.pi fun _ : Fin n ↦ Measure.pi fun i : Fin d ↦ gaussianReal (μ i) v).map
        (fun x i ↦ WithLp.toLp 2 (x i)) :=
    (Measure.pi_map_pi (f := fun (_ : Fin n) (x : Fin d → ℝ) ↦ WithLp.toLp 2 x)
      (fun _ ↦ (WithLp.measurable_toLp 2 _).aemeasurable)).symm
  change (Measure.pi fun _ : Fin n ↦
      (Measure.pi fun i : Fin d ↦ gaussianReal (μ i) v).map (WithLp.toLp 2)).map
        (prodToEuclid n d) = _
  rw [hpi_toLp, Measure.map_map (measurable_prodToEuclid n d) hmap_pi_meas]
  let f : (Fin n → Fin d → ℝ) → (Fin n × Fin d → ℝ) := fun x p ↦ x p.1 p.2
  have hf_meas : Measurable f :=
    Measurable.of_eval fun p ↦ (measurable_pi_apply p.2).comp (measurable_pi_apply p.1)
  have hpi_map : (Measure.pi fun _ : Fin n ↦
        Measure.pi fun j : Fin d ↦ gaussianReal (μ j) v).map f =
      Measure.pi fun p : Fin n × Fin d ↦ gaussianReal (μ p.2) v := by
    symm
    refine Measure.pi_eq fun s hs ↦ ?_
    rw [Measure.map_apply hf_meas (MeasurableSet.univ_pi hs)]
    have hpre : f ⁻¹' (Set.univ.pi s) =
        Set.univ.pi (fun i : Fin n ↦ Set.univ.pi (fun j : Fin d ↦ s (i, j))) := by
      ext x; simp [f]
    rw [hpre, Measure.pi_pi]
    simp_rw [Measure.pi_pi]
    rw [Fintype.prod_prod_type]
  have hcomp : prodToEuclid n d ∘ (fun x (i : Fin n) ↦ WithLp.toLp 2 (x i)) =
      WithLp.toLp 2 ∘ f := by
    funext x; ext p; rfl
  rw [hcomp, ← Measure.map_map (WithLp.measurable_toLp 2 _) hf_meas, hpi_map]

/-- The sample mean of $n \ge 1$ i.i.d. $\mathsf{N}(\mu, \tau^2 I_d)$ vectors has distribution
$\mathsf{N}(\mu, (\tau / \sqrt{n})^2 I_d)$. -/
theorem map_sampleMeanVec_isoGaussianPi {n : ℕ} (hn : 1 ≤ n) (d : ℕ)
    (μ : EuclideanSpace ℝ (Fin d)) (τ : ℝ) :
    (isoGaussianPi n d μ τ).map (sampleMeanVec n d) =
      isoGaussian d μ (τ / Real.sqrt n) := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  let L : Matrix (Fin d) (Fin n × Fin d) ℝ :=
    Matrix.of fun j p ↦ if p.2 = j then (n : ℝ)⁻¹ else 0
  have hcomp : sampleMeanVec n d = (fun x ↦ L.toEuclideanLin x + 0) ∘ prodToEuclid n d := by
    funext Y
    ext j
    simp only [Function.comp_apply, add_zero, sampleMeanVec_def, PiLp.smul_apply, smul_eq_mul]
    have hsum_j : (∑ i : Fin n, Y i) j = ∑ i : Fin n, Y i j := by
      rw [WithLp.ofLp_sum, Finset.sum_apply]
    rw [hsum_j]
    change (n : ℝ)⁻¹ * ∑ i : Fin n, Y i j =
      (L.mulVec (prodToEuclid n d Y).ofLp) j
    rw [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp [L, prodToEuclid]
  rw [hcomp, ← Measure.map_map (by fun_prop) (measurable_prodToEuclid n d),
    map_prodToEuclid_isoGaussianPi]
  have hS : ((τ ^ 2) • (1 : Matrix (Fin n × Fin d) (Fin n × Fin d) ℝ)).PosSemidef :=
    Matrix.PosSemidef.one.smul (sq_nonneg τ)
  rw [TauCeti.Probability.map_affine_multivariateGaussian _ hS L 0, add_zero, isoGaussian_def]
  congr 1
  · ext j
    change (L.mulVec fun p : Fin n × Fin d ↦ μ p.2) j = μ j
    rw [Matrix.mulVec, dotProduct, Fintype.sum_prod_type]
    simp [L, hn_pos.ne']
  · ext j k
    simp only [Matrix.mul_apply, Matrix.smul_apply, Matrix.one_apply, Matrix.transpose_apply,
      smul_eq_mul, L, Matrix.of_apply, mul_ite, mul_one, mul_zero, ite_mul, zero_mul,
      Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, Fintype.sum_prod_type]
    by_cases hjk : j = k
    · subst hjk
      simp only [↓reduceIte, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      rw [div_pow, Real.sq_sqrt hn_pos.le]
      field_simp [hn_pos.ne']
    · simp only [hjk, ↓reduceIte]
      refine Finset.sum_eq_zero fun i _ ↦ ?_
      simp [Ne.symm hjk]

/-- **Display `eqn:mle-risk-reduction-to-single-obs`**: exact reduction of the $n$-sample MLE
worst-case risk to the single-sample MLE risk with noise level $\tau / \sqrt{n}$, for every
parameter set $\Theta \subset \mathbb{R}^d$ and $n \ge 1$. -/
theorem nSampleMleRisk_eq {n : ℕ} (hn : 1 ≤ n) {d : ℕ} (Θ : Set (EuclideanSpace ℝ (Fin d)))
    (τ : ℝ) :
    nSampleMleRisk n Θ τ = mleRisk Θ (τ / Real.sqrt n) := by
  rw [nSampleMleRisk_def, mleRisk_def, nSampleSupRisk_def, supRisk_def]
  refine iSup_congr fun μ ↦ iSup_congr fun _ ↦ ?_
  have hfm : Measurable (fun y : EuclideanSpace ℝ (Fin d) ↦
      ENNReal.ofReal (‖mleProj Θ y - μ‖ ^ 2)) :=
    (((measurable_mleProj Θ).sub measurable_const).norm.pow_const 2).ennreal_ofReal
  rw [nSampleEstimatorRisk_def, estimatorRisk_def, ← map_sampleMeanVec_isoGaussianPi hn d μ τ,
    lintegral_map hfm (measurable_sampleMeanVec n d)]
  simp only [nSampleMleProj_def]

/-- Gaussian Rao–Blackwell coupling: for independent $Y \sim \mathsf{N}(\mu, (\tau/\sqrt{n})^2 I_d)$
and $Z \sim \mathsf{N}(0, \tau^2 I_d)^{\otimes n}$, $i \mapsto Y + (Z_i - \overline{Z}_n)$ has law
$\mathsf{N}(\mu, \tau^2 I_d)^{\otimes n}$. -/
private theorem map_rbCoupling_eq_isoGaussianPi {n : ℕ} (hn : 1 ≤ n) (d : ℕ)
    (μ : EuclideanSpace ℝ (Fin d)) (τ : ℝ) :
    ((isoGaussian d μ (τ / Real.sqrt n)).prod (isoGaussianPi n d 0 τ)).map
      (fun p : EuclideanSpace ℝ (Fin d) × (Fin n → EuclideanSpace ℝ (Fin d)) ↦
        fun i : Fin n ↦ p.1 + (p.2 i - sampleMeanVec n d p.2)) =
      isoGaussianPi n d μ τ := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  let v₁ : ℝ≥0 := ⟨(τ / Real.sqrt n) ^ 2, sq_nonneg _⟩
  let v₂ : ℝ≥0 := ⟨τ ^ 2, sq_nonneg _⟩
  let eIn : EuclideanSpace ℝ (Fin d) × (Fin n → EuclideanSpace ℝ (Fin d)) →
      EuclideanSpace ℝ (Sum (Fin d) (Fin n × Fin d)) :=
    fun p ↦ WithLp.toLp 2 (Sum.elim p.1.ofLp (prodToEuclid n d p.2).ofLp)
  have heIn_meas : Measurable eIn := by
    unfold eIn prodToEuclid
    refine (WithLp.measurable_toLp 2 _).comp (Measurable.of_eval fun s ↦ ?_)
    cases s with
    | inl j =>
        exact ((measurable_pi_apply j).comp (WithLp.measurable_ofLp 2 _)).comp measurable_fst
    | inr ij =>
        exact ((measurable_pi_apply ij.2).comp (WithLp.measurable_ofLp 2 _)).comp
          ((measurable_pi_apply ij.1).comp measurable_snd)
  let SIn : Matrix (Sum (Fin d) (Fin n × Fin d)) (Sum (Fin d) (Fin n × Fin d)) ℝ :=
    Matrix.diagonal (Sum.elim (fun _ ↦ (τ / Real.sqrt n) ^ 2) (fun _ ↦ τ ^ 2))
  let mIn : EuclideanSpace ℝ (Sum (Fin d) (Fin n × Fin d)) :=
    WithLp.toLp 2 (Sum.elim μ.ofLp (fun _ ↦ 0))
  have hSIn_psd : SIn.PosSemidef := by
    refine Matrix.posSemidef_diagonal_iff.mpr fun s ↦ ?_
    cases s <;> exact sq_nonneg _
  have hmap_in : ((isoGaussian d μ (τ / Real.sqrt n)).prod (isoGaussianPi n d 0 τ)).map eIn =
      multivariateGaussian mIn SIn := by
    have hprod_pi : ((isoGaussian d μ (τ / Real.sqrt n)).prod (isoGaussianPi n d 0 τ)).map eIn =
        (Measure.pi fun s : Sum (Fin d) (Fin n × Fin d) ↦
          Sum.elim (fun j ↦ gaussianReal (μ j) v₁) (fun _ ↦ gaussianReal 0 v₂) s).map
            (WithLp.toLp 2) := by
      have h1 : isoGaussian d μ (τ / Real.sqrt n) =
          (Measure.pi fun j : Fin d ↦ gaussianReal (μ j) v₁).map (WithLp.toLp 2) :=
        isoGaussian_eq_map_pi d μ (τ / Real.sqrt n)
      have h2 : isoGaussianPi n d 0 τ =
          (Measure.pi fun _ : Fin n × Fin d ↦ gaussianReal 0 v₂).map
            (euclidToProd n d ∘ WithLp.toLp 2) := by
        have h2a := map_prodToEuclid_isoGaussianPi n d 0 τ
        have h0 : (WithLp.toLp 2 fun p : Fin n × Fin d ↦ (0 : EuclideanSpace ℝ (Fin d)) p.2) =
            (0 : EuclideanSpace ℝ (Fin n × Fin d)) := by ext p; rfl
        rw [h0] at h2a
        have h2b : multivariateGaussian (0 : EuclideanSpace ℝ (Fin n × Fin d))
              ((τ ^ 2) • (1 : Matrix (Fin n × Fin d) (Fin n × Fin d) ℝ)) =
            (Measure.pi fun _ : Fin n × Fin d ↦ gaussianReal 0 v₂).map (WithLp.toLp 2) := by
          have haff := TauCeti.Probability.map_add_smul_multivariateGaussian
            (0 : EuclideanSpace ℝ (Fin n × Fin d)) (Matrix.PosSemidef.one (n := Fin n × Fin d))
            (0 : EuclideanSpace ℝ (Fin n × Fin d)) τ
          rw [ProbabilityTheory.multivariateGaussian_zero_one, smul_zero, add_zero] at haff
          rw [← haff, ← ProbabilityTheory.map_pi_eq_stdGaussian,
            Measure.map_map (by fun_prop) (by fun_prop)]
          have hpi : (Measure.pi fun _ : Fin n × Fin d ↦ gaussianReal 0 1).map
              (fun x p ↦ τ * x p) =
              Measure.pi fun _ : Fin n × Fin d ↦ gaussianReal 0 v₂ := by
            have hfm : ∀ _ : Fin n × Fin d,
                AEMeasurable (fun t : ℝ ↦ τ * t) (gaussianReal 0 1) :=
              fun _ ↦ (measurable_const.mul measurable_id).aemeasurable
            rw [Measure.pi_map_pi (f := fun (_ : Fin n × Fin d) (t : ℝ) ↦ τ * t) hfm]
            congr 1; funext p
            have h0mul := TauCeti.Probability.gaussianReal_map_const_add_const_mul 0 1 0 τ
            simp only [zero_add, mul_zero, mul_one] at h0mul
            exact h0mul
          rw [← hpi, Measure.map_map (WithLp.measurable_toLp 2 _) (by fun_prop)]
          congr 1; funext x; ext p; simp [Function.comp_apply]
        calc isoGaussianPi n d 0 τ
            = ((isoGaussianPi n d 0 τ).map (prodToEuclid n d)).map (euclidToProd n d) := by
              rw [Measure.map_map (measurable_euclidToProd n d) (measurable_prodToEuclid n d)]
              have hid : euclidToProd n d ∘ prodToEuclid n d = id := by
                funext Y; exact euclidToProd_prodToEuclid n d Y
              rw [hid, Measure.map_id]
          _ = ((Measure.pi fun _ : Fin n × Fin d ↦ gaussianReal 0 v₂).map
                (WithLp.toLp 2)).map (euclidToProd n d) := by rw [h2a, h2b]
          _ = _ := Measure.map_map (measurable_euclidToProd n d) (WithLp.measurable_toLp 2 _)
      have hm1 : Measurable (WithLp.toLp 2 : (Fin d → ℝ) → EuclideanSpace ℝ (Fin d)) :=
        WithLp.measurable_toLp 2 _
      have hm2 : Measurable (euclidToProd n d ∘ (WithLp.toLp 2 :
          (Fin n × Fin d → ℝ) → EuclideanSpace ℝ (Fin n × Fin d))) :=
        (measurable_euclidToProd n d).comp (WithLp.measurable_toLp 2 _)
      have hprod_map := Measure.map_prod_map
        (Measure.pi fun j : Fin d ↦ gaussianReal (μ j) v₁)
        (Measure.pi fun _ : Fin n × Fin d ↦ gaussianReal 0 v₂) hm1 hm2
      rw [h1, h2, hprod_map, Measure.map_map heIn_meas (hm1.prodMap hm2)]
      have hsf : ∀ s : Sum (Fin d) (Fin n × Fin d),
          SigmaFinite (Sum.elim (fun j ↦ gaussianReal (μ j) v₁) (fun _ ↦ gaussianReal 0 v₂) s) :=
        fun s ↦ by cases s <;> simp only [Sum.elim_inl, Sum.elim_inr] <;> infer_instance
      have hsum := (MeasureTheory.measurePreserving_sumPiEquivProdPi
        (fun s : Sum (Fin d) (Fin n × Fin d) ↦
          Sum.elim (fun j ↦ gaussianReal (μ j) v₁)
                   (fun _ ↦ gaussianReal 0 v₂) s)).map_eq
      simp only [Sum.elim_inl, Sum.elim_inr] at hsum
      rw [← hsum, Measure.map_map (heIn_meas.comp (hm1.prodMap hm2)) (MeasurableEquiv.measurable _)]
      congr 1; funext x; ext s; cases s <;> rfl
    rw [hprod_pi]
    have hdiag : multivariateGaussian mIn SIn =
        (stdGaussian (EuclideanSpace ℝ (Sum (Fin d) (Fin n × Fin d)))).map
          (fun x ↦
            (Matrix.diagonal (Sum.elim (fun _ ↦ τ / Real.sqrt n) (fun _ ↦ τ))).toEuclideanLin x +
              mIn) := by
      have h := TauCeti.Probability.map_affine_multivariateGaussian
        (0 : EuclideanSpace ℝ (Sum (Fin d) (Fin n × Fin d)))
        (Matrix.PosSemidef.one (n := Sum (Fin d) (Fin n × Fin d)))
        (Matrix.diagonal (Sum.elim (fun _ ↦ τ / Real.sqrt n) (fun _ ↦ τ))) mIn
      rw [ProbabilityTheory.multivariateGaussian_zero_one, map_zero, zero_add] at h
      rw [h]
      congr 1
      ext s t
      simp only [Matrix.mul_one, Matrix.diagonal_transpose, Matrix.diagonal_mul_diagonal,
        SIn, Matrix.diagonal_apply]
      by_cases hst : s = t
      · subst hst; cases s <;> simp [sq]
      · simp [hst]
    rw [hdiag, ← ProbabilityTheory.map_pi_eq_stdGaussian,
      Measure.map_map (by fun_prop) (by fun_prop)]
    have hpi : (Measure.pi fun _ : Sum (Fin d) (Fin n × Fin d) ↦ gaussianReal 0 1).map
        (fun x s ↦ Sum.elim μ.ofLp (fun _ ↦ 0) s +
          Sum.elim (fun _ ↦ τ / Real.sqrt n) (fun _ ↦ τ) s * x s) =
        Measure.pi fun s : Sum (Fin d) (Fin n × Fin d) ↦
          Sum.elim (fun j ↦ gaussianReal (μ j) v₁) (fun _ ↦ gaussianReal 0 v₂) s := by
      have hfm : ∀ s : Sum (Fin d) (Fin n × Fin d),
          AEMeasurable (fun t : ℝ ↦ Sum.elim μ.ofLp (fun _ ↦ 0) s +
            Sum.elim (fun _ ↦ τ / Real.sqrt n) (fun _ ↦ τ) s * t) (gaussianReal 0 1) :=
        fun _ ↦ (measurable_const.add (measurable_const.mul measurable_id)).aemeasurable
      rw [Measure.pi_map_pi (f := fun (s : Sum (Fin d) (Fin n × Fin d)) (t : ℝ) ↦
        Sum.elim μ.ofLp (fun _ ↦ 0) s +
          Sum.elim (fun _ ↦ τ / Real.sqrt n) (fun _ ↦ τ) s * t) hfm]
      congr 1; funext s
      cases s with
      | inl j =>
          simp only [Sum.elim_inl]
          rw [TauCeti.Probability.gaussianReal_map_const_add_const_mul]
          simp only [mul_zero, add_zero, mul_one]
          rfl
      | inr ij =>
          simp only [Sum.elim_inr]
          rw [TauCeti.Probability.gaussianReal_map_const_add_const_mul]
          simp only [mul_zero, add_zero, mul_one]
          rfl
    rw [← hpi, Measure.map_map (WithLp.measurable_toLp 2 _) (by fun_prop)]
    congr 1; funext x; ext s
    simp only [Function.comp_apply, PiLp.add_apply, mIn]
    change _ = (Matrix.diagonal (Sum.elim (fun _ ↦ τ / Real.sqrt n) (fun _ ↦ τ))).mulVec x s +
      Sum.elim μ.ofLp (fun _ ↦ 0) s
    rw [Matrix.mulVec_diagonal, add_comm]
  let L : Matrix (Fin n × Fin d) (Sum (Fin d) (Fin n × Fin d)) ℝ :=
    Matrix.of fun ij s ↦ match s with
      | Sum.inl j => if ij.2 = j then 1 else 0
      | Sum.inr kl => if ij.2 = kl.2 then (if ij.1 = kl.1 then 1 else 0) - (n : ℝ)⁻¹ else 0
  have hcomp : (fun p : EuclideanSpace ℝ (Fin d) × (Fin n → EuclideanSpace ℝ (Fin d)) ↦
        fun i : Fin n ↦ p.1 + (p.2 i - sampleMeanVec n d p.2)) =
      euclidToProd n d ∘ (fun x ↦ L.toEuclideanLin x + 0) ∘ eIn := by
    funext ⟨y, Z⟩
    ext i j
    simp only [Function.comp_apply, add_zero, PiLp.add_apply, PiLp.sub_apply, sampleMeanVec_def,
      PiLp.smul_apply, smul_eq_mul, euclidToProd]
    have hsum_j : (∑ k : Fin n, Z k) j = ∑ k : Fin n, Z k j := by
      rw [WithLp.ofLp_sum, Finset.sum_apply]
    rw [hsum_j]
    change y j + (Z i j - (n : ℝ)⁻¹ * ∑ k : Fin n, Z k j) =
      (L.mulVec (eIn (y, Z)).ofLp) (i, j)
    rw [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Fintype.sum_prod_type]
    have hleft : ∑ l : Fin d, L (i, j) (Sum.inl l) * (eIn (y, Z)).ofLp (Sum.inl l) = y j := by
      simp [L, eIn]
    have hright : ∑ k : Fin n, ∑ l : Fin d,
        L (i, j) (Sum.inr (k, l)) * (eIn (y, Z)).ofLp (Sum.inr (k, l)) =
        Z i j - (n : ℝ)⁻¹ * ∑ k : Fin n, Z k j := by
      have hinner : ∀ k : Fin n,
          ∑ l : Fin d, L (i, j) (Sum.inr (k, l)) * (eIn (y, Z)).ofLp (Sum.inr (k, l)) =
            ((if i = k then (1 : ℝ) else 0) - (n : ℝ)⁻¹) * Z k j := fun k ↦ by
        simp [L, eIn, prodToEuclid]
      simp_rw [hinner, sub_mul]
      rw [Finset.sum_sub_distrib]
      simp only [ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte,
        ← Finset.mul_sum]
    rw [hleft, hright]
  rw [hcomp, ← Measure.map_map (measurable_euclidToProd n d) (by fun_prop),
    ← Measure.map_map (by fun_prop) heIn_meas, hmap_in,
    TauCeti.Probability.map_affine_multivariateGaussian mIn hSIn_psd L 0, add_zero]
  have hmean : L.toEuclideanLin mIn = WithLp.toLp 2 fun p : Fin n × Fin d ↦ μ p.2 := by
    ext ⟨i, j⟩
    change (L.mulVec mIn.ofLp) (i, j) = μ j
    rw [Matrix.mulVec, dotProduct, Fintype.sum_sum_type]
    simp [L, mIn]
  have hcov : L * SIn * L.transpose =
      (τ ^ 2) • (1 : Matrix (Fin n × Fin d) (Fin n × Fin d) ℝ) := by
    ext ⟨i, j⟩ ⟨k, l⟩
    simp only [Matrix.mul_apply, Matrix.transpose_apply, SIn, Matrix.diagonal_apply, mul_ite,
      mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, Fintype.sum_sum_type,
      Sum.elim_inl, Sum.elim_inr, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, Prod.mk.injEq]
    have hleft : ∑ a : Fin d, L (i, j) (Sum.inl a) * (τ / Real.sqrt n) ^ 2 *
        L (k, l) (Sum.inl a) = if j = l then τ ^ 2 / (n : ℝ) else 0 := by
      simp only [L, Matrix.of_apply, ite_mul, one_mul, zero_mul, mul_ite, mul_one, mul_zero,
        Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
      by_cases hjl : j = l
      · subst hjl; simp [div_pow, Real.sq_sqrt hn_pos.le]
      · simp [hjl]
    have hright : ∑ p : Fin n × Fin d, L (i, j) (Sum.inr p) * τ ^ 2 * L (k, l) (Sum.inr p) =
        if j = l then τ ^ 2 * ((if i = k then 1 else 0) - (n : ℝ)⁻¹) else 0 := by
      rw [Fintype.sum_prod_type]
      by_cases hjl : j = l
      · subst hjl
        simp only [↓reduceIte, L, Matrix.of_apply]
        have hinner : ∀ r : Fin n,
            ∑ c : Fin d, (if j = c then (if i = r then (1 : ℝ) else 0) - (n : ℝ)⁻¹ else 0) *
              τ ^ 2 * (if j = c then (if k = r then (1 : ℝ) else 0) - (n : ℝ)⁻¹ else 0) =
              τ ^ 2 * (((if i = r then (1 : ℝ) else 0) - (n : ℝ)⁻¹) *
                ((if k = r then (1 : ℝ) else 0) - (n : ℝ)⁻¹)) := fun r ↦ by
          rw [Finset.sum_eq_single j]
          · simp; ring
          · intro c _ hcj; simp [Ne.symm hcj]
          · intro h; exact absurd (Finset.mem_univ j) h
        simp_rw [hinner, ← Finset.mul_sum]
        congr 1
        have hexpand : ∀ r : Fin n,
            ((if i = r then (1 : ℝ) else 0) - (n : ℝ)⁻¹) *
              ((if k = r then (1 : ℝ) else 0) - (n : ℝ)⁻¹) =
              (if i = r ∧ k = r then (1 : ℝ) else 0) -
              (n : ℝ)⁻¹ * (if i = r then 1 else 0) -
              (n : ℝ)⁻¹ * (if k = r then 1 else 0) + (n : ℝ)⁻¹ * (n : ℝ)⁻¹ := fun r ↦ by
          by_cases hi : i = r <;> by_cases hk : k = r <;> simp [hi, hk] <;> ring
        simp_rw [hexpand]
        rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_sub_distrib]
        simp only [← Finset.mul_sum, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte,
          Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        have hboth : ∑ r : Fin n, (if i = r ∧ k = r then (1 : ℝ) else 0) =
            if i = k then 1 else 0 := by
          rw [Finset.sum_eq_single i]
          · by_cases hik : i = k
            · subst hik; simp
            · simp [hik, Ne.symm hik]
          · intro r _ hri; simp [Ne.symm hri]
          · intro h; exact absurd (Finset.mem_univ i) h
        rw [hboth]
        field_simp [hn_pos.ne']
        ring
      · simp only [hjl, ↓reduceIte, L, Matrix.of_apply]
        refine Finset.sum_eq_zero fun r _ ↦ Finset.sum_eq_zero fun c _ ↦ ?_
        by_cases hjc : j = c
        · subst hjc; simp [Ne.symm hjl]
        · simp [hjc]
    rw [hleft, hright]
    by_cases hjl : j = l
    · subst hjl
      by_cases hik : i = k
      · subst hik; simp [div_eq_mul_inv]; ring
      · simp [hik, div_eq_mul_inv]
    · simp [hjl]
  rw [hmean, hcov, ← map_prodToEuclid_isoGaussianPi n d μ τ,
    Measure.map_map (measurable_euclidToProd n d) (measurable_prodToEuclid n d)]
  have hid : euclidToProd n d ∘ prodToEuclid n d = id := by
    funext Y; exact euclidToProd_prodToEuclid n d Y
  rw [hid, Measure.map_id]

/-- **Display `eqn:minimax-reduction-to-single-obs`**: exact reduction of the $n$-sample minimax
MSE to the single-sample minimax MSE with noise level $\tau / \sqrt{n}$, for every parameter set
$\Theta \subset \mathbb{R}^d$ and $n \ge 1$. -/
theorem nSampleMinimaxMSE_eq {n : ℕ} (hn : 1 ≤ n) {d : ℕ} (Θ : Set (EuclideanSpace ℝ (Fin d)))
    (τ : ℝ) :
    nSampleMinimaxMSE n Θ τ = minimaxMSE Θ (τ / Real.sqrt n) := by
  apply le_antisymm
  · rw [minimaxMSE_def, nSampleMinimaxMSE_def]
    refine le_iInf₂ fun θhat hmeas ↦ ?_
    let μhat : (Fin n → EuclideanSpace ℝ (Fin d)) → EuclideanSpace ℝ (Fin d) :=
      fun Y ↦ θhat (sampleMeanVec n d Y)
    have hμmeas : Measurable μhat := hmeas.comp (measurable_sampleMeanVec n d)
    refine (iInf₂_le (f := fun μhat (_ : Measurable μhat) ↦ nSampleSupRisk μhat Θ τ)
      μhat hμmeas).trans ?_
    rw [nSampleSupRisk_def, supRisk_def]
    refine iSup_mono fun μ ↦ iSup_mono fun _ ↦ le_of_eq ?_
    have hfm : Measurable (fun y : EuclideanSpace ℝ (Fin d) ↦
        ENNReal.ofReal (‖θhat y - μ‖ ^ 2)) :=
      ((hmeas.sub measurable_const).norm.pow_const 2).ennreal_ofReal
    rw [nSampleEstimatorRisk_def, estimatorRisk_def,
      ← map_sampleMeanVec_isoGaussianPi hn d μ τ,
      lintegral_map hfm (measurable_sampleMeanVec n d)]
  · rw [nSampleMinimaxMSE_def]
    refine le_iInf₂ fun μhat hμmeas ↦ ?_
    let ν := isoGaussianPi n d 0 τ
    let θtilde : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) :=
      fun y ↦ ∫ Z, μhat (fun i : Fin n ↦ y + (Z i - sampleMeanVec n d Z)) ∂ν
    have hcoupling_meas : Measurable (fun p : EuclideanSpace ℝ (Fin d) ×
        (Fin n → EuclideanSpace ℝ (Fin d)) ↦
        fun i : Fin n ↦ p.1 + (p.2 i - sampleMeanVec n d p.2)) :=
      Measurable.of_eval fun i ↦ measurable_fst.add
        (((measurable_pi_apply i).comp measurable_snd).sub
          ((measurable_sampleMeanVec n d).comp measurable_snd))
    have hF_meas : Measurable (fun p : EuclideanSpace ℝ (Fin d) ×
        (Fin n → EuclideanSpace ℝ (Fin d)) ↦
        μhat (fun i : Fin n ↦ p.1 + (p.2 i - sampleMeanVec n d p.2))) :=
      hμmeas.comp hcoupling_meas
    have hθmeas : Measurable θtilde := hF_meas.stronglyMeasurable.integral_prod_right.measurable
    refine (minimaxMSE_le_supRisk hθmeas Θ (τ / Real.sqrt n)).trans ?_
    rw [supRisk_def, nSampleSupRisk_def]
    refine iSup₂_le fun μ hμ ↦
      le_trans ?_ (le_iSup₂ (f := fun μ (_ : μ ∈ Θ) ↦ nSampleEstimatorRisk μhat μ τ) μ hμ)
    have hint_meas : Measurable (fun p : EuclideanSpace ℝ (Fin d) ×
        (Fin n → EuclideanSpace ℝ (Fin d)) ↦
        ENNReal.ofReal (‖μhat (fun i : Fin n ↦ p.1 + (p.2 i - sampleMeanVec n d p.2)) - μ‖ ^ 2)) :=
      ((hF_meas.sub measurable_const).norm.pow_const 2).ennreal_ofReal
    have hf_meas : Measurable (fun Y : (Fin n → EuclideanSpace ℝ (Fin d)) ↦
        ENNReal.ofReal (‖μhat Y - μ‖ ^ 2)) :=
      ((hμmeas.sub measurable_const).norm.pow_const 2).ennreal_ofReal
    have houter_meas : Measurable (fun x : EuclideanSpace ℝ (Fin d) ↦
        ∫⁻ y : Fin n → EuclideanSpace ℝ (Fin d),
          ENNReal.ofReal (‖μhat (fun i ↦ x + (y i - sampleMeanVec n d y)) - μ‖ ^ 2) ∂ν) :=
      hint_meas.lintegral_prod_right'
    by_cases hfin : nSampleEstimatorRisk μhat μ τ = ∞
    · rw [hfin]; exact le_top
    · rw [nSampleEstimatorRisk_def, ← map_rbCoupling_eq_isoGaussianPi hn d μ τ,
        lintegral_map hf_meas hcoupling_meas,
        lintegral_prod _ hint_meas.aemeasurable] at hfin ⊢
      rw [estimatorRisk_def]
      have hae_fin : ∀ᵐ y ∂(isoGaussian d μ (τ / Real.sqrt n)),
          ∫⁻ Z, ENNReal.ofReal (‖μhat (fun i ↦ y + (Z i - sampleMeanVec n d Z)) - μ‖ ^ 2) ∂ν ≠ ∞ :=
        (ae_lt_top houter_meas hfin).mono fun _ h ↦ h.ne
      refine lintegral_mono_ae (hae_fin.mono fun y hy ↦ ?_)
      let g : (Fin n → EuclideanSpace ℝ (Fin d)) → EuclideanSpace ℝ (Fin d) :=
        fun Z ↦ μhat (fun i ↦ y + (Z i - sampleMeanVec n d Z))
      have hg_meas : Measurable g := hF_meas.comp (measurable_const.prodMk measurable_id)
      have hsq_int : Integrable (fun Z ↦ ‖g Z - μ‖ ^ 2) ν := by
        refine ⟨(((hg_meas.sub measurable_const).norm.pow_const 2)).aestronglyMeasurable, ?_⟩
        rw [hasFiniteIntegral_iff_ofReal (.of_forall fun _ ↦ sq_nonneg _)]
        exact lt_top_iff_ne_top.mpr hy
      have hnorm_int : Integrable (fun Z ↦ ‖g Z - μ‖) ν := by
        refine Integrable.mono' ((integrable_const (1 : ℝ)).add hsq_int)
          ((hg_meas.sub measurable_const).norm.aestronglyMeasurable) (.of_forall fun Z ↦ ?_)
        rw [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)]
        change ‖g Z - μ‖ ≤ 1 + ‖g Z - μ‖ ^ 2
        nlinarith [sq_nonneg (‖g Z - μ‖ - 1)]
      have hg_sub_int : Integrable (fun Z ↦ g Z - μ) ν :=
        (integrable_norm_iff (hg_meas.sub measurable_const).aestronglyMeasurable).mp hnorm_int
      have hg_int : Integrable g ν :=
        (hg_sub_int.add (integrable_const μ)).congr (.of_forall fun Z ↦ by simp)
      have hsub_eq : θtilde y - μ = ∫ Z, (g Z - μ) ∂ν := by
        have h1 : θtilde y = ∫ Z, g Z ∂ν := rfl
        rw [h1, integral_sub hg_int (integrable_const μ), integral_const]
        simp
      have hjensen : ‖θtilde y - μ‖ ^ 2 ≤ ∫ Z, ‖g Z - μ‖ ^ 2 ∂ν := by
        have h1 : ‖θtilde y - μ‖ ≤ ∫ Z, ‖g Z - μ‖ ∂ν := by
          rw [hsub_eq]; exact norm_integral_le_integral_norm _
        have h2 : (∫ Z, ‖g Z - μ‖ ∂ν) ^ 2 ≤ ∫ Z, ‖g Z - μ‖ ^ 2 ∂ν := by
          have hmem : MemLp (fun Z ↦ ‖g Z - μ‖) (ENNReal.ofReal 2) ν := by
            rw [ENNReal.ofReal_ofNat]
            exact (memLp_two_iff_integrable_sq
              (hg_meas.sub measurable_const).norm.aestronglyMeasurable).mpr
              (by simpa using hsq_int)
          have hcs := integral_mul_le_Lp_mul_Lq_of_nonneg Real.HolderConjugate.two_two
            (.of_forall fun Z ↦ norm_nonneg (g Z - μ)) (.of_forall fun _ ↦ zero_le_one)
            hmem (memLp_const 1)
          simp only [mul_one, one_pow, integral_const, probReal_univ, smul_eq_mul,
            Real.rpow_two, Real.one_rpow] at hcs
          have hsq' := pow_le_pow_left₀ (integral_nonneg fun Z ↦ norm_nonneg _) hcs 2
          have hrhs : ((∫ Z, ‖g Z - μ‖ ^ 2 ∂ν) ^ (1 / 2 : ℝ)) ^ 2 =
              ∫ Z, ‖g Z - μ‖ ^ 2 ∂ν := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul (integral_nonneg fun Z ↦ sq_nonneg _),
              show (1 / 2 : ℝ) * ((2 : ℕ) : ℝ) = 1 by norm_num, Real.rpow_one]
          exact hsq'.trans_eq hrhs
        calc ‖θtilde y - μ‖ ^ 2 ≤ (∫ Z, ‖g Z - μ‖ ∂ν) ^ 2 :=
              pow_le_pow_left₀ (norm_nonneg _) h1 2
          _ ≤ ∫ Z, ‖g Z - μ‖ ^ 2 ∂ν := h2
      rw [← ofReal_integral_eq_lintegral_ofReal hsq_int (.of_forall fun _ ↦ sq_nonneg _)]
      exact ENNReal.ofReal_le_ofReal hjensen

/-- Exact reduction of the $n$-sample competitive ratio to the single-sample competitive ratio. -/
theorem nSampleMleCompRatio_eq {n : ℕ} (hn : 1 ≤ n) {d : ℕ}
    (Θ : Set (EuclideanSpace ℝ (Fin d))) (τ : ℝ) :
    nSampleMleCompRatio n Θ τ = mleCompRatio Θ (τ / Real.sqrt n) := by
  rw [nSampleMleCompRatio_def, mleCompRatio_def, nSampleMleRisk_eq hn, nSampleMinimaxMSE_eq hn]

end

end Papers.arxiv_2506_10354
