module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daniel Garcia Rasines, G. Alastair Young,
   "Sampling models for selective inference", arXiv:2502.02213,
   https://arxiv.org/abs/2502.02213. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2502_02213.TildeMAncillarity
public import PaperLib.Probability.GaussianTail.MillsRatio
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Function.AEEqOfLIntegral
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Measure.Haar.OfBasis
import Mathlib.Probability.Moments.Basic
import TauCeti.Probability.Density
import TauCeti.Probability.Moments.Determinacy

/-!
# Section 4 Applications, Multivariate Gaussian Completeness, and Joint Non-Vacuity

This module formalizes the concluding applications in Section 4 (`sn-article.tex:338-342`) together
with supporting non-degeneracy theorems for Examples 2–3 (`sn-article.tex:149`, `197-201`) of
Daniel García Rasines and G. Alastair Young, *Sampling models for selective inference*
(`arXiv:2502.02213`).

## Main declarations

- `Papers.arxiv_2502_02213.gaussianPosDefDensity`,
  `Papers.arxiv_2502_02213.gaussianPosDef_isCompleteForNuisance`,
  `Papers.arxiv_2502_02213.gaussianIsotropic_isCompleteForNuisance`:
  completeness of multivariate Gaussian location families $N(\chi, \Sigma)$ for arbitrary
  dimension $k$ and invertible symmetric positive-definite precision matrix $Q = \Sigma^{-1}$,
  proved via the Cramér–Wold device and `TauCeti.charFun_eq_of_mgf_eq`.
- `Papers.arxiv_2502_02213.gaussianWinnerRestDensity`,
  `Papers.arxiv_2502_02213.gaussianWinner_condSelectionProb_eq_gaussianQ`,
  `Papers.arxiv_2502_02213.gaussianWinner_isGAncillary`,
  `Papers.arxiv_2502_02213.gaussianWinner_isTildeMAncillary`,
  `Papers.arxiv_2502_02213.gaussianWinner1D_selective_ancillarity`:
  Gaussian winners ($Y_i \sim N(\theta_i, 1)$, `sn-article.tex:338-339`): both $G$-ancillarity and
  $\tilde{M}$-ancillarity of $A = (Y_2, \ldots, Y_m)$ before and after selection for all $m \ge 2$,
  plus the $m = 2$ application of Proposition 1 and repaired Proposition 2.
- `Papers.arxiv_2502_02213.linearContrastReconstruct`,
  `Papers.arxiv_2502_02213.linearContrast_norm_sq_split`,
  `Papers.arxiv_2502_02213.linearContrast_A_isGAncillary_selective`,
  `Papers.arxiv_2502_02213.linearContrast_A_isTildeMAncillary_nonselective`,
  `Papers.arxiv_2502_02213.linearContrast_A_isTildeMAncillary_selective`,
  `Papers.arxiv_2502_02213.linearContrast_selectiveCond_truncatedGaussian`:
  multivariate Gaussian linear contrast $\psi = \eta^T \theta$, $T = \eta^T Y$, $A = P^T Y$
  (`sn-article.tex:341`), proving $G$- and $\tilde{M}$-ancillarity of $A$ (before and after
  selection) and the truncated one-dimensional Gaussian conditional distribution of $T \mid (A, S)$.
- `Papers.arxiv_2502_02213.regressionProjectionParam_unique_min`,
  `Papers.arxiv_2502_02213.stdNormalCDF_strictMono`,
  `Papers.arxiv_2502_02213.randomSampleSizeSelectiveMarginalPMF_depends_on_theta`:
  uniqueness of the least-squares projection parameter (Example 2) and non-constancy of the
  unconditional selective sample-size PMF (Example 3, `sn-article.tex:197-201`).
-/

public section

namespace Papers.arxiv_2502_02213

open MeasureTheory ProbabilityTheory Matrix Filter Topology
open scoped BigOperators Matrix RealInnerProductSpace

/-! ### Multivariate Gaussian Location Completeness -/

/-- Multivariate Gaussian location density kernel
$f(a; \chi) = c \exp(-\frac{1}{2} (a - \chi)^T Q (a - \chi))$ on `EuclideanSpace ℝ (Fin k)`
with normalizing constant $c > 0$ and precision matrix $Q = \Sigma^{-1}$. -/
noncomputable def gaussianPosDefDensity {k : ℕ} (c : ℝ) (Q : Matrix (Fin k) (Fin k) ℝ)
    (χ a : EuclideanSpace ℝ (Fin k)) : ℝ :=
  c * Real.exp (-(1 / 2 : ℝ) * dotProduct (a.ofLp - χ.ofLp) (Q *ᵥ (a.ofLp - χ.ofLp)))

lemma gaussianPosDefDensity_def {k : ℕ} (c : ℝ) (Q : Matrix (Fin k) (Fin k) ℝ) :
    gaussianPosDefDensity c Q = fun χ a ↦
      c * Real.exp (-(1 / 2 : ℝ) * dotProduct (a.ofLp - χ.ofLp) (Q *ᵥ (a.ofLp - χ.ofLp))) := by
  rfl

@[simp]
lemma gaussianPosDefDensity_apply {k : ℕ} (c : ℝ) (Q : Matrix (Fin k) (Fin k) ℝ)
    (χ a : EuclideanSpace ℝ (Fin k)) :
    gaussianPosDefDensity c Q χ a =
      c * Real.exp (-(1 / 2 : ℝ) * dotProduct (a.ofLp - χ.ofLp) (Q *ᵥ (a.ofLp - χ.ofLp))) := by
  rfl

private lemma quadForm_sub_expand {k : ℕ} {Q : Matrix (Fin k) (Fin k) ℝ} (hQ : Q.IsSymm)
    (a χ : Fin k → ℝ) :
    dotProduct (a - χ) (Q *ᵥ (a - χ)) =
      dotProduct a (Q *ᵥ a) - 2 * dotProduct (Q *ᵥ χ) a + dotProduct χ (Q *ᵥ χ) := by
  have hsym : dotProduct a (Q *ᵥ χ) = dotProduct χ (Q *ᵥ a) := by
    rw [dotProduct_mulVec, ← mulVec_transpose, hQ.eq, dotProduct_comm]
  have hcomm : dotProduct a (Q *ᵥ χ) = dotProduct (Q *ᵥ χ) a := dotProduct_comm _ _
  rw [mulVec_sub, sub_dotProduct, dotProduct_sub, dotProduct_sub, hsym]
  rw [← hsym, hcomm]
  ring

private lemma gaussianPosDefDensity_factor {k : ℕ} (c : ℝ) {Q : Matrix (Fin k) (Fin k) ℝ}
    (hQ : Q.IsSymm) (χ a : EuclideanSpace ℝ (Fin k)) :
    gaussianPosDefDensity c Q χ a =
      (c * Real.exp (-(1 / 2 : ℝ) * dotProduct χ.ofLp (Q *ᵥ χ.ofLp))) *
        Real.exp (dotProduct (Q *ᵥ χ.ofLp) a.ofLp) *
        Real.exp (-(1 / 2 : ℝ) * dotProduct a.ofLp (Q *ᵥ a.ofLp)) := by
  rw [gaussianPosDefDensity_apply, quadForm_sub_expand hQ a.ofLp χ.ofLp]
  rw [mul_assoc, mul_assoc, ← Real.exp_add, ← Real.exp_add]
  congr 2
  ring

/-- Completeness of multivariate Gaussian location families $N(\chi, Q^{-1})$ on
`EuclideanSpace ℝ (Fin k)` for any invertible symmetric precision matrix $Q$ (`sn-article.tex:339`,
`341`), proved via the Cramér–Wold device and `TauCeti.charFun_eq_of_mgf_eq`. -/
theorem gaussianPosDef_isCompleteForNuisance {k : ℕ} {c : ℝ} (hc : 0 < c)
    {Q : Matrix (Fin k) (Fin k) ℝ} (hQ_symm : Q.IsSymm) (hQ_inv : IsUnit Q.det) :
    IsCompleteForNuisance (volume : Measure (EuclideanSpace ℝ (Fin k)))
      (gaussianPosDefDensity c Q) := by
  rw [isCompleteForNuisance_iff]
  intro g hg hint hzero
  set w : EuclideanSpace ℝ (Fin k) → ℝ :=
    fun a ↦ Real.exp (-(1 / 2 : ℝ) * dotProduct a.ofLp (Q *ᵥ a.ofLp))
  have hw_pos : ∀ a, 0 < w a := fun _ ↦ Real.exp_pos _
  have hw_cont : Continuous w := by
    dsimp [w]
    have h1 : Continuous (fun a : EuclideanSpace ℝ (Fin k) ↦ a.ofLp) :=
      (EuclideanSpace.equiv (Fin k) ℝ).continuous
    have h2 : Continuous (fun a : EuclideanSpace ℝ (Fin k) ↦ Q *ᵥ a.ofLp) := by
      refine continuous_pi fun i ↦ ?_
      simp only [mulVec, dotProduct]
      fun_prop
    have hdot :
        Continuous (fun a : EuclideanSpace ℝ (Fin k) ↦ dotProduct a.ofLp (Q *ᵥ a.ofLp)) := by
      simp only [dotProduct]
      fun_prop
    exact Real.continuous_exp.comp (continuous_const.mul hdot)
  set ρp : EuclideanSpace ℝ (Fin k) → ℝ := fun a ↦ max (g a) 0 * w a
  set ρm : EuclideanSpace ℝ (Fin k) → ℝ := fun a ↦ max (-g a) 0 * w a
  have hρp_meas : Measurable ρp := (hg.max measurable_const).mul hw_cont.measurable
  have hρm_meas : Measurable ρm := (hg.neg.max measurable_const).mul hw_cont.measurable
  have hρp_nn : ∀ a, 0 ≤ ρp a := fun a ↦ mul_nonneg (le_max_right _ _) (hw_pos a).le
  have hρm_nn : ∀ a, 0 ≤ ρm a := fun a ↦ mul_nonneg (le_max_right _ _) (hw_pos a).le
  have hint_exp : ∀ χ : EuclideanSpace ℝ (Fin k),
      Integrable (fun a ↦ g a * Real.exp (dotProduct (Q *ᵥ χ.ofLp) a.ofLp) * w a) volume := by
    intro χ
    set α : ℝ := c * Real.exp (-(1 / 2 : ℝ) * dotProduct χ.ofLp (Q *ᵥ χ.ofLp))
    have hα : α ≠ 0 := (mul_pos hc (Real.exp_pos _)).ne'
    have heq : (fun a ↦ g a * Real.exp (dotProduct (Q *ᵥ χ.ofLp) a.ofLp) * w a) =
        fun a ↦ α⁻¹ * (g a * gaussianPosDefDensity c Q χ a) := by
      ext a
      rw [gaussianPosDefDensity_factor c hQ_symm χ a]
      dsimp [α, w]
      field_simp [hα]
    rw [heq]
    exact (hint χ).const_mul _
  have hcont_exp_lin : ∀ χ : EuclideanSpace ℝ (Fin k),
      Continuous (fun a : EuclideanSpace ℝ (Fin k) ↦
        Real.exp (dotProduct (Q *ᵥ χ.ofLp) a.ofLp)) := by
    intro χ
    have h1 : Continuous (fun a : EuclideanSpace ℝ (Fin k) ↦ a.ofLp) :=
      (EuclideanSpace.equiv (Fin k) ℝ).continuous
    have hdot : Continuous (fun a : EuclideanSpace ℝ (Fin k) ↦
        dotProduct (Q *ᵥ χ.ofLp) a.ofLp) := by
      simp only [dotProduct]
      fun_prop
    exact Real.continuous_exp.comp hdot
  have hint_ρp_exp : ∀ χ : EuclideanSpace ℝ (Fin k),
      Integrable (fun a ↦ ρp a * Real.exp (dotProduct (Q *ᵥ χ.ofLp) a.ofLp)) volume := by
    intro χ
    refine Integrable.mono' (hint_exp χ).norm ?_ ?_
    · exact (hρp_meas.mul (hcont_exp_lin χ).measurable).aestronglyMeasurable
    · filter_upwards with a
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (hρp_nn a) (Real.exp_pos _).le),
        Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (Real.exp_pos _), abs_of_pos (hw_pos a)]
      dsimp [ρp]
      have hle : max (g a) 0 ≤ |g a| := max_le (le_abs_self _) (abs_nonneg _)
      have h1 := mul_le_mul_of_nonneg_right hle
        (mul_nonneg (hw_pos a).le (Real.exp_pos (dotProduct (Q *ᵥ χ.ofLp) a.ofLp)).le)
      linarith
  have hint_ρm_exp : ∀ χ : EuclideanSpace ℝ (Fin k),
      Integrable (fun a ↦ ρm a * Real.exp (dotProduct (Q *ᵥ χ.ofLp) a.ofLp)) volume := by
    intro χ
    refine Integrable.mono' (hint_exp χ).norm ?_ ?_
    · exact (hρm_meas.mul (hcont_exp_lin χ).measurable).aestronglyMeasurable
    · filter_upwards with a
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (hρm_nn a) (Real.exp_pos _).le),
        Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (Real.exp_pos _), abs_of_pos (hw_pos a)]
      dsimp [ρm]
      have hle : max (-g a) 0 ≤ |g a| := max_le (neg_le_abs _) (abs_nonneg _)
      have h1 := mul_le_mul_of_nonneg_right hle
        (mul_nonneg (hw_pos a).le (Real.exp_pos (dotProduct (Q *ᵥ χ.ofLp) a.ofLp)).le)
      linarith
  have hint_ρp : Integrable ρp volume := by
    simpa [mulVec_zero, zero_dotProduct, Real.exp_zero, mul_one] using hint_ρp_exp 0
  have hint_ρm : Integrable ρm volume := by
    simpa [mulVec_zero, zero_dotProduct, Real.exp_zero, mul_one] using hint_ρm_exp 0
  set μp : Measure (EuclideanSpace ℝ (Fin k)) :=
    volume.withDensity (fun a ↦ ENNReal.ofReal (ρp a))
  set μm : Measure (EuclideanSpace ℝ (Fin k)) :=
    volume.withDensity (fun a ↦ ENNReal.ofReal (ρm a))
  have : IsFiniteMeasure μp := by
    constructor
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
    have h : ∫⁻ a, ENNReal.ofReal (ρp a) ∂volume = ∫⁻ a, ‖ρp a‖ₑ ∂volume :=
      lintegral_congr fun a ↦ by
        rw [← ofReal_norm, Real.norm_eq_abs, abs_of_nonneg (hρp_nn a)]
    rw [h]
    exact hint_ρp.hasFiniteIntegral
  have : IsFiniteMeasure μm := by
    constructor
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
    have h : ∫⁻ a, ENNReal.ofReal (ρm a) ∂volume = ∫⁻ a, ‖ρm a‖ₑ ∂volume :=
      lintegral_congr fun a ↦ by
        rw [← ofReal_norm, Real.norm_eq_abs, abs_of_nonneg (hρm_nn a)]
    rw [h]
    exact hint_ρm.hasFiniteIntegral
  have hchar : charFun μp = charFun μm := by
    ext t
    set φ : EuclideanSpace ℝ (Fin k) → ℝ := fun a ↦ ⟪a, t⟫
    have hφ_cont : Continuous φ := continuous_id.inner continuous_const
    have hφ_meas : Measurable φ := hφ_cont.measurable
    set νp : Measure ℝ := μp.map φ
    set νm : Measure ℝ := μm.map φ
    have : IsFiniteMeasure νp := Measure.isFiniteMeasure_map μp φ
    have : IsFiniteMeasure νm := Measure.isFiniteMeasure_map μm φ
    have hφ_dot : ∀ a, φ a = dotProduct t.ofLp a.ofLp := by
      intro a
      dsimp [φ]
      rw [EuclideanSpace.inner_eq_star_dotProduct]
      simp
    have hχ_exists : ∀ s : ℝ, ∃ χ : EuclideanSpace ℝ (Fin k),
        ∀ a, dotProduct (Q *ᵥ χ.ofLp) a.ofLp = s * φ a := by
      intro s
      refine ⟨WithLp.toLp 2 (Q⁻¹ *ᵥ (s • t.ofLp)), fun a ↦ ?_⟩
      change dotProduct (Q *ᵥ (Q⁻¹ *ᵥ (s • t.ofLp))) a.ofLp = s * φ a
      rw [mulVec_mulVec, Matrix.mul_nonsing_inv _ hQ_inv, one_mulVec, smul_dotProduct,
        smul_eq_mul, hφ_dot a]
    have hint_exp_νp : (0 : ℝ) ∈ interior (integrableExpSet id νp) := by
      have huniv : integrableExpSet id νp = Set.univ := by
        ext s
        simp only [integrableExpSet, Set.mem_ofPred_eq, id_eq, Set.mem_univ, iff_true]
        have hcont_s : Continuous (fun ω : ℝ ↦ Real.exp (s * ω)) := by fun_prop
        rw [integrable_map_measure hcont_s.aestronglyMeasurable hφ_meas.aemeasurable,
          TauCeti.Probability.integrable_withDensity_ofReal_iff hρp_meas.aemeasurable
            (Filter.Eventually.of_forall hρp_nn)]
        rcases hχ_exists s with ⟨χ, hχ⟩
        simpa only [Function.comp_apply, smul_eq_mul, ← hχ, mul_comm] using hint_ρp_exp χ
      rw [huniv, interior_univ]
      exact Set.mem_univ 0
    have hmgf_eq : mgf id νp = mgf id νm := by
      ext s
      simp only [mgf, id_eq]
      have hcont_s : Continuous (fun ω : ℝ ↦ Real.exp (s * ω)) := by fun_prop
      rw [integral_map hφ_meas.aemeasurable hcont_s.aestronglyMeasurable,
        integral_map hφ_meas.aemeasurable hcont_s.aestronglyMeasurable,
        TauCeti.Probability.integral_withDensity_ofReal hρp_meas.aemeasurable
          (Filter.Eventually.of_forall hρp_nn),
        TauCeti.Probability.integral_withDensity_ofReal hρm_meas.aemeasurable
          (Filter.Eventually.of_forall hρm_nn)]
      rcases hχ_exists s with ⟨χ, hχ⟩
      have hsub : ∫ a, (ρp a * Real.exp (s * φ a) - ρm a * Real.exp (s * φ a)) = 0 := by
        have heq : (fun a ↦ ρp a * Real.exp (s * φ a) - ρm a * Real.exp (s * φ a)) =
            fun a ↦ g a * Real.exp (dotProduct (Q *ᵥ χ.ofLp) a.ofLp) * w a := by
          ext a
          rw [hχ a]
          dsimp [ρp, ρm]
          have hpm : max (g a) 0 - max (-g a) 0 = g a := by
            rcases le_total 0 (g a) with h | h
            · rw [max_eq_left h, max_eq_right (by linarith), sub_zero]
            · rw [max_eq_right h, max_eq_left (by linarith), zero_sub, neg_neg]
          linear_combination (w a * Real.exp (s * φ a)) * hpm
        rw [heq]
        set α : ℝ := c * Real.exp (-(1 / 2 : ℝ) * dotProduct χ.ofLp (Q *ᵥ χ.ofLp))
        have hα : α ≠ 0 := (mul_pos hc (Real.exp_pos _)).ne'
        have hrew : (fun a ↦ g a * Real.exp (dotProduct (Q *ᵥ χ.ofLp) a.ofLp) * w a) =
            fun a ↦ α⁻¹ * (g a * gaussianPosDefDensity c Q χ a) := by
          ext a
          rw [gaussianPosDefDensity_factor c hQ_symm χ a]
          dsimp [α, w]
          field_simp [hα]
        rw [hrew, integral_const_mul, hzero χ, mul_zero]
      have hp_int : Integrable (fun a ↦ ρp a * Real.exp (s * φ a)) volume := by
        simpa only [← hχ] using hint_ρp_exp χ
      have hm_int : Integrable (fun a ↦ ρm a * Real.exp (s * φ a)) volume := by
        simpa only [← hχ] using hint_ρm_exp χ
      rw [integral_sub hp_int hm_int] at hsub
      simpa only [smul_eq_mul] using sub_eq_zero.mp hsub
    have hcf_ν : charFun νp = charFun νm :=
      TauCeti.charFun_eq_of_mgf_eq hint_exp_νp (Filter.Eventually.of_forall (congrFun hmgf_eq))
    have hcf1 := congrFun hcf_ν 1
    rw [charFun_apply_real, charFun_apply_real,
      integral_map hφ_meas.aemeasurable (by fun_prop),
      integral_map hφ_meas.aemeasurable (by fun_prop)] at hcf1
    rw [charFun_apply, charFun_apply]
    simpa [φ] using hcf1
  have hμ_eq : μp = μm := Measure.ext_of_charFun hchar
  have hae_ofReal :
      (fun a ↦ ENNReal.ofReal (ρp a)) =ᵐ[volume] (fun a ↦ ENNReal.ofReal (ρm a)) :=
    (MeasureTheory.withDensity_eq_iff_of_sigmaFinite
      (hρp_meas.ennreal_ofReal.aemeasurable)
      (hρm_meas.ennreal_ofReal.aemeasurable)).mp hμ_eq
  intro χ
  filter_upwards [hae_ofReal] with a ha _
  have hρ_eq : ρp a = ρm a :=
    (ENNReal.ofReal_eq_ofReal_iff (hρp_nn a) (hρm_nn a)).mp ha
  have hpm_eq : max (g a) 0 = max (-g a) 0 :=
    mul_right_cancel₀ (hw_pos a).ne' hρ_eq
  rcases le_total 0 (g a) with h | h
  · rw [max_eq_left h, max_eq_right (by linarith)] at hpm_eq
    exact hpm_eq
  · rw [max_eq_right h, max_eq_left (by linarith)] at hpm_eq
    linarith

/-- Product of independent unit-variance Gaussian densities on `EuclideanSpace ℝ (Fin k)`:
$f(a; \chi) = \prod_{i=1}^k \phi(a_i - \chi_i)$ (`sn-article.tex:338-339`). -/
noncomputable def gaussianIsotropicDensity {k : ℕ}
    (χ a : EuclideanSpace ℝ (Fin k)) : ℝ :=
  ∏ i : Fin k, gaussianPDFReal (χ i) 1 (a i)

lemma gaussianIsotropicDensity_def {k : ℕ} :
    gaussianIsotropicDensity (k := k) =
      fun χ a ↦ ∏ i : Fin k, gaussianPDFReal (χ i) 1 (a i) := by rfl

@[simp]
lemma gaussianIsotropicDensity_apply {k : ℕ} (χ a : EuclideanSpace ℝ (Fin k)) :
    gaussianIsotropicDensity χ a = ∏ i : Fin k, gaussianPDFReal (χ i) 1 (a i) := by rfl

/-- Equality between the product Gaussian density and `gaussianPosDefDensity` with $Q = I_k$. -/
theorem gaussianIsotropicDensity_eq_posDef {k : ℕ} (χ a : EuclideanSpace ℝ (Fin k)) :
    gaussianIsotropicDensity χ a =
      gaussianPosDefDensity ((Real.sqrt (2 * Real.pi))⁻¹ ^ k) (1 : Matrix (Fin k) (Fin k) ℝ)
        χ a := by
  simp only [gaussianIsotropicDensity_apply, gaussianPosDefDensity_apply, gaussianPDFReal_def,
    NNReal.coe_one, mul_one, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ,
    Fintype.card_fin, one_mulVec]
  congr 1
  rw [← Real.exp_sum]
  congr 1
  simp only [dotProduct, Pi.sub_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  ring

/-- Completeness of the isotropic multivariate Gaussian location family $N(\chi, I_k)$ on
`EuclideanSpace ℝ (Fin k)` (`sn-article.tex:338-339`). -/
theorem gaussianIsotropic_isCompleteForNuisance {k : ℕ} :
    IsCompleteForNuisance (volume : Measure (EuclideanSpace ℝ (Fin k)))
      (gaussianIsotropicDensity (k := k)) := by
  have heq : (gaussianIsotropicDensity (k := k)) =
      gaussianPosDefDensity ((Real.sqrt (2 * Real.pi))⁻¹ ^ k) (1 : Matrix (Fin k) (Fin k) ℝ) := by
    ext χ a
    exact gaussianIsotropicDensity_eq_posDef χ a
  rw [heq]
  exact gaussianPosDef_isCompleteForNuisance (by positivity) Matrix.isSymm_one
    (by simp)

/-! ### Application 1: Gaussian Winners (`sn-article.tex:338-339`) -/

/-- Exact conditional selection probability in the Gaussian winners model ($Y_1 \sim N(\psi, 1)$,
$A = (Y_2, \ldots, Y_m) \in \mathbb{R}^{k+1}$, `sn-article.tex:338-339`):
$\varphi(\psi; a) = \mathbb{P}_\psi(Y_1 > \max_i a_i) = Q(\max_i a_i - \psi)$. -/
theorem gaussianWinner_condSelectionProb_eq_gaussianQ {k : ℕ} (ψ : ℝ)
    (a : EuclideanSpace ℝ (Fin (k + 1))) :
    condSelectionProb volume (fun (ψ' : ℝ) (_ : EuclideanSpace ℝ (Fin (k + 1))) t ↦
        gaussianPDFReal ψ' 1 t)
      (fun t a' ↦ winnerFirstSelection t a'.ofLp) ψ a =
      gaussianQ (Finset.univ.sup' Finset.univ_nonempty (fun i ↦ a i) - ψ) := by
  set M : ℝ := Finset.univ.sup' Finset.univ_nonempty (fun i ↦ a i)
  have hset : {t : ℝ | ∀ i : Fin (k + 1), a.ofLp i < t} = Set.Ioi M := by
    ext t
    simp only [Set.mem_ofPred_eq, Set.mem_Ioi, M, Finset.sup'_lt_iff]
    exact ⟨fun h i _ ↦ h i, fun h i ↦ h i (Finset.mem_univ i)⟩
  simp only [condSelectionProb_apply, winnerFirstSelection_apply, indicatorSelection_apply, hset]
  have hrew : (fun t : ℝ ↦ gaussianPDFReal ψ 1 t * (Set.Ioi M).indicator (fun _ ↦ (1 : ℝ)) t) =
      (Set.Ioi M).indicator (gaussianPDFReal ψ 1) := by
    ext t
    by_cases ht : t ∈ Set.Ioi M <;> simp [ht]
  rw [hrew, integral_indicator measurableSet_Ioi, gaussianQ_eq_integral_gaussianPDFReal]
  have hshift : ∫ t in Set.Ioi M, gaussianPDFReal ψ 1 t =
      ∫ u in Set.Ioi (M - ψ), gaussianPDFReal 0 1 u := by
    have hpdf : ∀ t : ℝ, gaussianPDFReal ψ 1 t = gaussianPDFReal 0 1 (t - ψ) := by
      intro t; simp [gaussianPDFReal_def]
    simp_rw [hpdf]
    have hpre : (fun t : ℝ ↦ t - ψ) ⁻¹' Set.Ioi (M - ψ) = Set.Ioi M := by
      ext t; simp [Set.mem_Ioi]
    rw [← hpre, ← integral_indicator measurableSet_Ioi,
      ← integral_indicator (measurableSet_Ioi.preimage (continuous_sub_right ψ).measurable)]
    have hind : (fun t : ℝ ↦ ((fun t ↦ t - ψ) ⁻¹' Set.Ioi (M - ψ)).indicator
        (fun x ↦ gaussianPDFReal 0 1 (x - ψ)) t) =
        fun t : ℝ ↦ (Set.Ioi (M - ψ)).indicator (gaussianPDFReal 0 1) (t - ψ) := by
      ext t
      by_cases ht : t - ψ ∈ Set.Ioi (M - ψ)
      · rw [Set.indicator_of_mem ht, Set.indicator_of_mem (by simpa using ht)]
      · rw [Set.indicator_of_notMem ht, Set.indicator_of_notMem (by simpa using ht)]
    rw [hind]
    exact integral_sub_right_eq_self _ ψ
  exact hshift

/-- Concavity inequality for $\log Q(x)$ derived from strict antitonicity of the Mills ratio
(`PaperLib.Probability.GaussianTail.MillsRatio.strictAnti_millsRatio`):
$\log Q(y) \le \log Q(x) - \frac{1}{R(x)}(y - x)$ for all $x, y \in \mathbb{R}$. -/
private lemma log_gaussianQ_le_linear (x y : ℝ) :
    Real.log (gaussianQ y) ≤ Real.log (gaussianQ x) - (millsRatio x)⁻¹ * (y - x) := by
  have hderiv : ∀ t : ℝ, HasDerivAt (fun u ↦ Real.log (gaussianQ u)) (-(millsRatio t)⁻¹) t := by
    intro t
    have h1 := (hasDerivAt_gaussianQ t).log (gaussianQ_ne_zero t)
    have h2 : -gaussianPDFReal 0 1 t / gaussianQ t = -(millsRatio t)⁻¹ := by
      rw [millsRatio_def, inv_div, neg_div]
    rwa [h2] at h1
  rcases lt_trichotomy x y with hxy | rfl | hyx
  · rcases exists_hasDerivAt_eq_slope (fun u ↦ Real.log (gaussianQ u))
        (fun u ↦ -(millsRatio u)⁻¹) hxy
        (fun u _ ↦ (hderiv u).continuousAt.continuousWithinAt)
        (fun u _ ↦ hderiv u) with ⟨c, ⟨hxc, _⟩, hc⟩
    have hmr : millsRatio c < millsRatio x := strictAnti_millsRatio hxc
    have hinv : (millsRatio x)⁻¹ < (millsRatio c)⁻¹ :=
      inv_strictAnti₀ (millsRatio_pos c) hmr
    have hslope : (Real.log (gaussianQ y) - Real.log (gaussianQ x)) / (y - x) ≤
        -(millsRatio x)⁻¹ := by
      rw [← hc]; linarith
    have hpos : 0 < y - x := sub_pos.mpr hxy
    have hmul := (div_le_iff₀ hpos).mp hslope
    linarith
  · simp
  · rcases exists_hasDerivAt_eq_slope (fun u ↦ Real.log (gaussianQ u))
        (fun u ↦ -(millsRatio u)⁻¹) hyx
        (fun u _ ↦ (hderiv u).continuousAt.continuousWithinAt)
        (fun u _ ↦ hderiv u) with ⟨c, ⟨_, hcx⟩, hc⟩
    have hmr : millsRatio x < millsRatio c := strictAnti_millsRatio hcx
    have hinv : (millsRatio c)⁻¹ < (millsRatio x)⁻¹ :=
      inv_strictAnti₀ (millsRatio_pos x) hmr
    have hslope : -(millsRatio x)⁻¹ ≤
        (Real.log (gaussianQ x) - Real.log (gaussianQ y)) / (x - y) := by
      rw [← hc]; linarith
    have hpos : 0 < x - y := sub_pos.mpr hyx
    have hmul := (le_div_iff₀ hpos).mp hslope
    linarith

private lemma continuous_finset_sup'_aux {ι X : Type*} [TopologicalSpace X]
    (s : Finset ι) (hs : s.Nonempty) (f : ι → X → ℝ) (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous (fun x ↦ s.sup' hs (fun i ↦ f i x)) := by
  classical
  induction s using Finset.induction with
  | empty => exact absurd hs Finset.not_nonempty_empty
  | @insert a s ha ih =>
    by_cases hsn : s.Nonempty
    · have heq : (fun x ↦ (insert a s).sup' hs (fun i ↦ f i x)) =
          fun x ↦ max (f a x) (s.sup' hsn (fun i ↦ f i x)) := by
        ext x; exact Finset.sup'_insert hsn _
      rw [heq]
      exact (hf a (Finset.mem_insert_self a s)).max
        (ih hsn fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))
    · have hs_eq : s = ∅ := Finset.not_nonempty_iff_eq_empty.mp hsn
      subst hs_eq
      simpa using hf a (Finset.mem_insert_self a ∅)

private lemma gaussianWinner_jointSelectionProb_pos {k : ℕ} (ψ : ℝ)
    (χ : EuclideanSpace ℝ (Fin (k + 1))) :
    0 < jointSelectionProb (volume : Measure (EuclideanSpace ℝ (Fin (k + 1)))) volume
      (gaussianIsotropicDensity χ)
      (fun ψ' _ t ↦ gaussianPDFReal ψ' 1 t)
      (fun t a' ↦ winnerFirstSelection t a'.ofLp) ψ := by
  simp only [jointSelectionProb_apply]
  have hrew : (fun a : EuclideanSpace ℝ (Fin (k + 1)) ↦
      gaussianIsotropicDensity χ a *
        condSelectionProb volume (fun ψ' _ t ↦ gaussianPDFReal ψ' 1 t)
          (fun t a' ↦ winnerFirstSelection t a'.ofLp) ψ a) =
      fun a ↦ gaussianIsotropicDensity χ a *
        gaussianQ (Finset.univ.sup' Finset.univ_nonempty (fun i ↦ a i) - ψ) := by
    ext a
    rw [gaussianWinner_condSelectionProb_eq_gaussianQ]
  rw [hrew]
  have hcont : Continuous (fun a : EuclideanSpace ℝ (Fin (k + 1)) ↦
      gaussianIsotropicDensity χ a *
        gaussianQ (Finset.univ.sup' Finset.univ_nonempty (fun i ↦ a i) - ψ)) := by
    refine Continuous.mul ?_ ?_
    · simp only [gaussianIsotropicDensity_def]
      have hcoord : ∀ i : Fin (k + 1),
          Continuous (fun a : EuclideanSpace ℝ (Fin (k + 1)) ↦ gaussianPDFReal (χ i) 1 (a i)) := by
        intro i
        have hgi : Continuous (gaussianPDFReal (χ i) 1) := by
          unfold gaussianPDFReal; fun_prop
        exact hgi.comp ((continuous_apply i).comp (EuclideanSpace.equiv (Fin (k + 1)) ℝ).continuous)
      fun_prop
    · refine continuous_gaussianQ.comp (Continuous.sub ?_ continuous_const)
      refine continuous_finset_sup'_aux Finset.univ Finset.univ_nonempty
        (fun i (a : EuclideanSpace ℝ (Fin (k + 1))) ↦ a i) fun i _ ↦ ?_
      exact (continuous_apply i).comp (EuclideanSpace.equiv (Fin (k + 1)) ℝ).continuous
  have hpos : ∀ a : EuclideanSpace ℝ (Fin (k + 1)),
      0 < gaussianIsotropicDensity χ a *
        gaussianQ (Finset.univ.sup' Finset.univ_nonempty (fun i ↦ a i) - ψ) := by
    intro a
    refine mul_pos ?_ (gaussianQ_pos _)
    simp only [gaussianIsotropicDensity_apply]
    exact Finset.prod_pos fun i _ ↦ gaussianPDFReal_pos (μ := χ i) (v := 1) (a i) (by norm_num)
  have hint_iso : Integrable (gaussianIsotropicDensity χ)
      (volume : Measure (EuclideanSpace ℝ (Fin (k + 1)))) := by
    have hpi : Integrable (fun a : Fin (k + 1) → ℝ ↦
        ∏ i : Fin (k + 1), gaussianPDFReal (χ i) 1 (a i)) volume :=
      MeasureTheory.Integrable.fintype_prod (μ := fun _ : Fin (k + 1) ↦ (volume : Measure ℝ))
        fun i ↦ integrable_gaussianPDFReal (χ i) 1
    exact (PiLp.volume_preserving_ofLp (ι := Fin (k + 1))).integrable_comp_of_integrable hpi
  have hint : Integrable (fun a : EuclideanSpace ℝ (Fin (k + 1)) ↦
      gaussianIsotropicDensity χ a *
        gaussianQ (Finset.univ.sup' Finset.univ_nonempty (fun i ↦ a i) - ψ)) volume := by
    refine Integrable.mono' hint_iso hcont.aestronglyMeasurable ?_
    filter_upwards with a
    rw [Real.norm_eq_abs, abs_of_pos (hpos a)]
    have hq1 : gaussianQ (Finset.univ.sup' Finset.univ_nonempty (fun i ↦ a i) - ψ) ≤ 1 :=
      (gaussianQ_lt_one _).le
    have hfnn : 0 ≤ gaussianIsotropicDensity χ a := by
      simp only [gaussianIsotropicDensity_apply]
      exact Finset.prod_nonneg fun i _ ↦ gaussianPDFReal_nonneg (χ i) 1 (a i)
    nlinarith
  exact integral_pos_of_integrable_nonneg_ne_zero hcont hint (fun a ↦ (hpos a).le) (hpos 0).ne'

/-- **Section 4 Application (Gaussian Winners — $G$-Ancillarity)** (`sn-article.tex:338-339`):
for independent $Y_1 \sim N(\psi, 1)$ and $A = (Y_2, \ldots, Y_m) \sim N(\chi, I_{k+1})$ ($m = k+2
\ge 2$), $A$ is $G$-ancillary for $\psi$ both before and after conditioning on the winner event
$Y_1 > \max_{i > 1} Y_i$. -/
theorem gaussianWinner_isGAncillary {k : ℕ} :
    let fA : ℝ → EuclideanSpace ℝ (Fin (k + 1)) → EuclideanSpace ℝ (Fin (k + 1)) → ℝ :=
      fun _ ↦ gaussianIsotropicDensity
    let fTA : ℝ → EuclideanSpace ℝ (Fin (k + 1)) → ℝ → ℝ :=
      fun ψ _ t ↦ gaussianPDFReal ψ 1 t
    let p : ℝ → EuclideanSpace ℝ (Fin (k + 1)) → ℝ :=
      fun t a ↦ winnerFirstSelection t a.ofLp
    IsGAncillary (volume : Measure (EuclideanSpace ℝ (Fin (k + 1)))) fA ∧
    IsGAncillary (volume : Measure (EuclideanSpace ℝ (Fin (k + 1))))
      (selectiveMarginalA volume volume fA fTA p) := by
  intro fA fTA p
  have hnon : IsGAncillary (volume : Measure (EuclideanSpace ℝ (Fin (k + 1)))) fA :=
    (isGAncillary_iff _ _).mpr fun _ ↦ gaussianIsotropic_isCompleteForNuisance
  have hφa : ∀ ψ a, 0 < condSelectionProb volume fTA p ψ a := by
    intro ψ a
    rw [gaussianWinner_condSelectionProb_eq_gaussianQ]
    exact gaussianQ_pos _
  have hφ : ∀ ψ χ, 0 < jointSelectionProb volume volume (fA ψ χ) fTA p ψ :=
    fun ψ χ ↦ gaussianWinner_jointSelectionProb_pos ψ χ
  have hmeas : ∀ ψ, Measurable (condSelectionProb volume fTA p ψ) := by
    intro ψ
    have heq : condSelectionProb volume fTA p ψ = fun a ↦
        gaussianQ (Finset.univ.sup' Finset.univ_nonempty (fun i ↦ a i) - ψ) :=
      funext (gaussianWinner_condSelectionProb_eq_gaussianQ ψ)
    rw [heq]
    refine continuous_gaussianQ.measurable.comp ((Continuous.sub ?_ continuous_const).measurable)
    refine continuous_finset_sup'_aux Finset.univ Finset.univ_nonempty
      (fun i (a : EuclideanSpace ℝ (Fin (k + 1))) ↦ a i) fun i _ ↦ ?_
    exact (continuous_apply i).comp (EuclideanSpace.equiv (Fin (k + 1)) ℝ).continuous
  exact ⟨hnon, (isGAncillary_selective_iff volume volume fA fTA p hφa hφ hmeas).mp hnon⟩

/-- **Section 4 Application (Gaussian Winners — $\tilde{M}$-Ancillarity for all $m \ge 2$)**
(`sn-article.tex:338-339`): for $Y_1 \sim N(\psi, 1)$ and $A = (Y_2, \ldots, Y_m) \sim
N(\chi, I_{k+1})$, $A$ is $\tilde{M}$-ancillary (in fact exact-mode $M$-ancillary with $h =
\mathrm{id}$) both before and after conditioning on $Y_1 > \max_{i > 1} Y_i$. -/
theorem gaussianWinner_isTildeMAncillary {k : ℕ} :
    let fA : ℝ → EuclideanSpace ℝ (Fin (k + 1)) → EuclideanSpace ℝ (Fin (k + 1)) → ℝ :=
      fun _ ↦ gaussianIsotropicDensity
    let fTA : ℝ → EuclideanSpace ℝ (Fin (k + 1)) → ℝ → ℝ :=
      fun ψ _ t ↦ gaussianPDFReal ψ 1 t
    let p : ℝ → EuclideanSpace ℝ (Fin (k + 1)) → ℝ :=
      fun t a ↦ winnerFirstSelection t a.ofLp
    IsTildeMAncillaryRn Set.univ fA ∧
    IsTildeMAncillaryRn Set.univ (selectiveMarginalA volume volume fA fTA p) := by
  intro fA fTA p
  have hdet_id : ∀ z : EuclideanSpace ℝ (Fin (k + 1)),
      |LinearMap.det (fderiv ℝ (id : EuclideanSpace ℝ (Fin (k + 1)) → _) z).toLinearMap| = 1 := by
    intro z
    rw [fderiv_id]
    simp
  constructor
  · rw [isTildeMAncillaryRn_iff]
    intro ψ
    refine ⟨SmoothOpenBijectionRn.refl isOpen_univ, fun z _ ↦ ?_⟩
    refine HasExactMode.hasPerfectFit
      (by rw [SmoothOpenBijectionRn.refl_target]; exact Set.mem_univ z) ?_
    rw [hasExactMode_iff]
    refine ⟨z, ?_, ?_⟩
    · simp only [transformedDensityRn_apply, SmoothOpenBijectionRn.refl_invFun, id_eq, hdet_id,
        mul_one, fA, gaussianIsotropicDensity_apply]
      exact Finset.prod_pos fun i _ ↦ gaussianPDFReal_pos (μ := z i) (v := 1) (z i) (by norm_num)
    · intro z' _
      simp only [transformedDensityRn_apply, SmoothOpenBijectionRn.refl_invFun, id_eq, hdet_id,
        mul_one, fA, gaussianIsotropicDensity_apply]
      refine Finset.prod_le_prod₀ (fun i _ ↦ gaussianPDFReal_nonneg (z i) 1 (z' i)) fun i _ ↦ ?_
      simp only [gaussianPDFReal_def]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      rw [sub_self, zero_pow two_ne_zero, neg_zero, zero_div, Real.exp_zero]
      exact Real.exp_le_one_iff.mpr
        (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) (by positivity))
  · rw [isTildeMAncillaryRn_iff]
    intro ψ
    refine ⟨SmoothOpenBijectionRn.refl isOpen_univ, fun a _ ↦ ?_⟩
    refine HasExactMode.hasPerfectFit
      (by rw [SmoothOpenBijectionRn.refl_target]; exact Set.mem_univ a) ?_
    rw [hasExactMode_iff]
    obtain ⟨j, _, hj_max⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty (fun i ↦ a i)
    set r : ℝ := (millsRatio (a j - ψ))⁻¹
    set χ : EuclideanSpace ℝ (Fin (k + 1)) :=
      WithLp.toLp 2 (Function.update a.ofLp j (a j + r))
    have hZ_pos : 0 < jointSelectionProb volume volume (fA ψ χ) fTA p ψ :=
      gaussianWinner_jointSelectionProb_pos ψ χ
    refine ⟨χ, ?_, ?_⟩
    · simp only [transformedDensityRn_apply, SmoothOpenBijectionRn.refl_invFun, id_eq, hdet_id,
        mul_one, selectiveMarginalA_apply, fA, gaussianIsotropicDensity_apply]
      rw [gaussianWinner_condSelectionProb_eq_gaussianQ]
      refine div_pos (mul_pos ?_ (gaussianQ_pos _)) hZ_pos
      exact Finset.prod_pos fun i _ ↦ gaussianPDFReal_pos (μ := χ i) (v := 1) (a i) (by norm_num)
    · intro a' _
      simp only [transformedDensityRn_apply, SmoothOpenBijectionRn.refl_invFun, id_eq, hdet_id,
        mul_one, selectiveMarginalA_apply, fA]
      rw [gaussianWinner_condSelectionProb_eq_gaussianQ,
        gaussianWinner_condSelectionProb_eq_gaussianQ]
      refine div_le_div_of_nonneg_right ?_ hZ_pos.le
      rw [gaussianIsotropicDensity_eq_posDef, gaussianIsotropicDensity_eq_posDef]
      simp only [gaussianPosDefDensity_apply, one_mulVec]
      have hc_nn : 0 ≤ (Real.sqrt (2 * Real.pi))⁻¹ ^ (k + 1) := by positivity
      rw [mul_assoc, mul_assoc]
      refine mul_le_mul_of_nonneg_left ?_ hc_nn
      set M : ℝ := Finset.univ.sup' Finset.univ_nonempty (fun i ↦ a i)
      set M' : ℝ := Finset.univ.sup' Finset.univ_nonempty (fun i ↦ a' i)
      have hM_eq : M = a j := hj_max
      have hM'_ge : a' j ≤ M' := Finset.le_sup' (fun i ↦ a' i) (Finset.mem_univ j)
      have hQ_le : gaussianQ (M' - ψ) ≤ gaussianQ (a' j - ψ) :=
        antitone_gaussianQ (by linarith)
      have hlog_Q : Real.log (gaussianQ (a' j - ψ)) ≤
          Real.log (gaussianQ (a j - ψ)) - r * (a' j - a j) := by
        have h := log_gaussianQ_le_linear (a j - ψ) (a' j - ψ)
        simpa [r, sub_sub_sub_cancel_right] using h
      have hQ_exp : gaussianQ (a' j - ψ) ≤
          gaussianQ (a j - ψ) * Real.exp (-r * (a' j - a j)) := by
        rw [← Real.exp_log (gaussianQ_pos (a' j - ψ)),
          ← Real.exp_log (gaussianQ_pos (a j - ψ)), ← Real.exp_add]
        exact Real.exp_le_exp.mpr (by linarith)
      have hquad : -(1 / 2 : ℝ) * dotProduct (a'.ofLp - χ.ofLp) (a'.ofLp - χ.ofLp) +
          (-r * (a' j - a j)) ≤
          -(1 / 2 : ℝ) * dotProduct (a.ofLp - χ.ofLp) (a.ofLp - χ.ofLp) := by
        have hdiff : dotProduct (a.ofLp - χ.ofLp) (a.ofLp - χ.ofLp) -
            dotProduct (a'.ofLp - χ.ofLp) (a'.ofLp - χ.ofLp) - 2 * r * (a' j - a j) =
            -∑ i : Fin (k + 1), (a' i - a i) ^ 2 := by
          simp only [dotProduct, Pi.sub_apply]
          have hterm : ∀ i : Fin (k + 1),
              (a i - χ i) * (a i - χ i) - (a' i - χ i) * (a' i - χ i) -
                (if i = j then 2 * r * (a' j - a j) else 0) = -(a' i - a i) ^ 2 := by
            intro i
            by_cases hij : i = j
            · subst hij
              have hχj : χ i = a i + r := by simp [χ]
              simp only [↓reduceIte, hχj]
              ring
            · have hχi : χ i = a i := by simp [χ, hij]
              simp only [hij, ↓reduceIte, hχi]
              ring
          have hsum_ite : ∑ i : Fin (k + 1), (if i = j then 2 * r * (a' j - a j) else 0) =
              2 * r * (a' j - a j) := by
            simp
          calc
            ∑ i, (a i - χ i) * (a i - χ i) - ∑ i, (a' i - χ i) * (a' i - χ i) -
                2 * r * (a' j - a j)
              = ∑ i, ((a i - χ i) * (a i - χ i) - (a' i - χ i) * (a' i - χ i) -
                  (if i = j then 2 * r * (a' j - a j) else 0)) := by
                rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, hsum_ite]
            _ = ∑ i, -(a' i - a i) ^ 2 := Finset.sum_congr rfl fun i _ ↦ hterm i
            _ = -∑ i, (a' i - a i) ^ 2 := Finset.sum_neg_distrib _
        have hsq_nn : 0 ≤ ∑ i : Fin (k + 1), (a' i - a i) ^ 2 :=
          Finset.sum_nonneg fun i _ ↦ sq_nonneg _
        linarith
      calc
        Real.exp (-(1 / 2 : ℝ) * dotProduct (a'.ofLp - χ.ofLp) (a'.ofLp - χ.ofLp)) *
            gaussianQ (M' - ψ)
          ≤ Real.exp (-(1 / 2 : ℝ) * dotProduct (a'.ofLp - χ.ofLp) (a'.ofLp - χ.ofLp)) *
              (gaussianQ (a j - ψ) * Real.exp (-r * (a' j - a j))) := by
            exact mul_le_mul_of_nonneg_left (hQ_le.trans hQ_exp) (Real.exp_pos _).le
        _ = Real.exp (-(1 / 2 : ℝ) * dotProduct (a'.ofLp - χ.ofLp) (a'.ofLp - χ.ofLp) +
              (-r * (a' j - a j))) * gaussianQ (M - ψ) := by
            rw [hM_eq, Real.exp_add]; ring
        _ ≤ Real.exp (-(1 / 2 : ℝ) * dotProduct (a.ofLp - χ.ofLp) (a.ofLp - χ.ofLp)) *
              gaussianQ (M - ψ) :=
            mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr hquad) (gaussianQ_pos _).le

/-- **Joint Non-Vacuity Witness for Proposition 1 and Repaired Proposition 2**
(`sn-article.tex:290-307`, `325-339`): in the two-arm Gaussian winner model ($Y_1 \sim N(\psi, 1)$,
$A = Y_2 \sim N(\chi, 1)$, $S = \{Y_1 > Y_2\}$), $\varphi(\psi; a) = Q(a - \psi)$ is smooth
(`ContDiffOn ℝ (⊤ : ℕ∞)`) and strictly positive everywhere, so both Proposition 1 and repaired 1D
Proposition 2 apply directly and yield selective $G$- and $\tilde{M}$-ancillarity of $A$. -/
theorem gaussianWinner1D_selective_ancillarity :
    let fA : ℝ → ℝ → ℝ → ℝ := fun _ χ a ↦ gaussianPDFReal χ 1 a
    let fTA : ℝ → ℝ → ℝ → ℝ := fun ψ _ t ↦ gaussianPDFReal ψ 1 t
    let p : ℝ → ℝ → ℝ := fun t a ↦ indicatorSelection {t' : ℝ | a < t'} t
    (∀ ψ a, 0 < condSelectionProb volume fTA p ψ a) ∧
    (∀ ψ, ContDiffOn ℝ (⊤ : ℕ∞) (condSelectionProb volume fTA p ψ) Set.univ) ∧
    (∀ ψ χ, 0 < jointSelectionProb volume volume (fA ψ χ) fTA p ψ) ∧
    IsTildeMAncillary1D Set.univ (selectiveMarginalA volume volume fA fTA p) := by
  intro fA fTA p
  have hcond : ∀ ψ a, condSelectionProb volume fTA p ψ a = gaussianQ (a - ψ) := by
    intro ψ a
    simp only [condSelectionProb_apply, fTA, p, indicatorSelection_apply]
    have hset : {t' : ℝ | a < t'} = Set.Ioi a := rfl
    rw [hset]
    have hrew : (fun t : ℝ ↦ gaussianPDFReal ψ 1 t * (Set.Ioi a).indicator (fun _ ↦ (1 : ℝ)) t) =
        (Set.Ioi a).indicator (gaussianPDFReal ψ 1) := by
      ext t; by_cases ht : t ∈ Set.Ioi a <;> simp [ht]
    rw [hrew, integral_indicator measurableSet_Ioi, gaussianQ_eq_integral_gaussianPDFReal]
    have hpdf : ∀ t : ℝ, gaussianPDFReal ψ 1 t = gaussianPDFReal 0 1 (t - ψ) := by
      intro t; simp [gaussianPDFReal_def]
    simp_rw [hpdf]
    have hpre : (fun t : ℝ ↦ t - ψ) ⁻¹' Set.Ioi (a - ψ) = Set.Ioi a := by
      ext t; simp [Set.mem_Ioi]
    rw [← hpre, ← integral_indicator measurableSet_Ioi,
      ← integral_indicator (measurableSet_Ioi.preimage (continuous_sub_right ψ).measurable)]
    have hind : (fun t : ℝ ↦ ((fun t ↦ t - ψ) ⁻¹' Set.Ioi (a - ψ)).indicator
        (fun x ↦ gaussianPDFReal 0 1 (x - ψ)) t) =
        fun t : ℝ ↦ (Set.Ioi (a - ψ)).indicator (gaussianPDFReal 0 1) (t - ψ) := by
      ext t
      by_cases ht : t - ψ ∈ Set.Ioi (a - ψ)
      · rw [Set.indicator_of_mem ht, Set.indicator_of_mem (by simpa using ht)]
      · rw [Set.indicator_of_notMem ht, Set.indicator_of_notMem (by simpa using ht)]
    rw [hind]
    exact integral_sub_right_eq_self _ ψ
  have hφa_pos : ∀ ψ a, 0 < condSelectionProb volume fTA p ψ a := fun ψ a ↦ by
    rw [hcond]; exact gaussianQ_pos _
  have hφa_cd : ∀ ψ, ContDiffOn ℝ (⊤ : ℕ∞) (condSelectionProb volume fTA p ψ) Set.univ := by
    intro ψ
    have heq : condSelectionProb volume fTA p ψ = fun a ↦ gaussianQ (a - ψ) :=
      funext (hcond ψ)
    rw [heq]
    exact (contDiff_gaussianQ.comp (contDiff_id.sub contDiff_const)).contDiffOn
  have hφ_pos : ∀ ψ χ, 0 < jointSelectionProb volume volume (fA ψ χ) fTA p ψ := by
    intro ψ χ
    simp only [jointSelectionProb_apply]
    have heq : (fun a ↦ fA ψ χ a * condSelectionProb volume fTA p ψ a) =
        fun a ↦ gaussianPDFReal χ 1 a * gaussianQ (a - ψ) := by
      ext a; rw [hcond]
    rw [heq]
    have hcont : Continuous (fun a ↦ gaussianPDFReal χ 1 a * gaussianQ (a - ψ)) := by
      refine Continuous.mul ?_ (continuous_gaussianQ.comp (continuous_id.sub continuous_const))
      unfold gaussianPDFReal; fun_prop
    have hint : Integrable (fun a ↦ gaussianPDFReal χ 1 a * gaussianQ (a - ψ)) volume := by
      refine Integrable.mono' (integrable_gaussianPDFReal χ 1) hcont.aestronglyMeasurable ?_
      filter_upwards with a
      rw [Real.norm_eq_abs,
        abs_of_nonneg (mul_nonneg (gaussianPDFReal_nonneg χ 1 a) (gaussianQ_nonneg _))]
      nlinarith [gaussianPDFReal_nonneg χ 1 a, gaussianQ_lt_one (a - ψ)]
    exact integral_pos_of_integrable_nonneg_ne_zero hcont hint
      (fun a ↦ mul_nonneg (gaussianPDFReal_nonneg χ 1 a) (gaussianQ_nonneg _))
      (mul_pos (gaussianPDFReal_pos (μ := χ) (v := 1) 0 (by norm_num))
        (gaussianQ_pos (0 - ψ))).ne'
  have hnon : IsTildeMAncillary1D Set.univ fA := by
    apply IsExactTildeMAncillary1D.isTildeMAncillary1D
    rw [isExactTildeMAncillary1D_iff]
    intro ψ
    refine ⟨SmoothOpenBijection.refl isOpen_univ, fun z _ ↦ ?_⟩
    rw [hasExactMode_iff]
    refine ⟨z, ?_, ?_⟩
    · simp only [transformedDensity1D_apply, SmoothOpenBijection.refl_invFun, id_eq, fA]
      rw [deriv_id, abs_one, mul_one]
      exact gaussianPDFReal_pos (μ := z) (v := 1) z (by norm_num)
    · intro z' _
      simp only [transformedDensity1D_apply, SmoothOpenBijection.refl_invFun, id_eq, fA]
      rw [deriv_id, deriv_id, abs_one, mul_one, mul_one, gaussianPDFReal_def]
      dsimp only
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      rw [sub_self, zero_pow two_ne_zero, neg_zero, zero_div, Real.exp_zero]
      exact Real.exp_le_one_iff.mpr
        (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) (by positivity))
  refine ⟨hφa_pos, hφa_cd, hφ_pos, ?_⟩
  exact (isTildeMAncillary1D_selective_iff volume Set.univ isPreconnected_univ Set.univ_nonempty
    fA fTA p (fun ψ a _ ↦ hφa_pos ψ a) hφa_cd hφ_pos).mp hnon

/-! ### Application 2: Multivariate Gaussian Linear Contrast (`sn-article.tex:341`) -/

/-- Orthogonal reconstruction of $y \in \mathbb{R}^p$ from $T = \eta^T y$ and $A = P^T y$
(`sn-article.tex:341`):
$y = \frac{t}{\|\eta\|^2} \eta + P (P^T P)^{-1} a$. -/
noncomputable def linearContrastReconstruct {p q : ℕ} (η : Fin p → ℝ)
    (P : Matrix (Fin p) (Fin q) ℝ) (t : ℝ) (a : Fin q → ℝ) : Fin p → ℝ :=
  (t / dotProduct η η) • η + P *ᵥ ((Pᵀ * P)⁻¹ *ᵥ a)

lemma linearContrastReconstruct_def {p q : ℕ} (η : Fin p → ℝ) (P : Matrix (Fin p) (Fin q) ℝ) :
    linearContrastReconstruct η P =
      fun t a ↦ (t / dotProduct η η) • η + P *ᵥ ((Pᵀ * P)⁻¹ *ᵥ a) := by rfl

@[simp]
lemma linearContrastReconstruct_apply {p q : ℕ} (η : Fin p → ℝ) (P : Matrix (Fin p) (Fin q) ℝ)
    (t : ℝ) (a : Fin q → ℝ) :
    linearContrastReconstruct η P t a =
      (t / dotProduct η η) • η + P *ᵥ ((Pᵀ * P)⁻¹ *ᵥ a) := by rfl

/-- Applying the contrast $\eta^T$ to `linearContrastReconstruct η P t a` recovers $t$, and
applying $P^T$ recovers $a$ whenever $P^T \eta = 0$, $\eta \neq 0$, and $P^T P$ is invertible
(`sn-article.tex:341`). -/
theorem linearContrastReconstruct_proj {p q : ℕ} {η : Fin p → ℝ}
    {P : Matrix (Fin p) (Fin q) ℝ} (hη : dotProduct η η ≠ 0)
    (hortho : Pᵀ *ᵥ η = 0) (hG : IsUnit (Pᵀ * P).det) (t : ℝ) (a : Fin q → ℝ) :
    dotProduct η (linearContrastReconstruct η P t a) = t ∧
    Pᵀ *ᵥ (linearContrastReconstruct η P t a) = a := by
  have hηP : ∀ v : Fin q → ℝ, dotProduct η (P *ᵥ v) = 0 := by
    intro v
    rw [dotProduct_mulVec, ← mulVec_transpose, hortho, zero_dotProduct]
  constructor
  · rw [linearContrastReconstruct_apply, dotProduct_add, dotProduct_smul, smul_eq_mul,
      div_mul_cancel₀ _ hη, hηP, add_zero]
  · rw [linearContrastReconstruct_apply, mulVec_add, mulVec_smul, hortho, smul_zero, zero_add,
      mulVec_mulVec, mulVec_mulVec, Matrix.mul_nonsing_inv _ hG, one_mulVec]

/-- Orthogonal norm-squared decomposition (`sn-article.tex:341`): for
$y = \mathrm{reconstruct}(t, a)$ and $\theta = \mathrm{reconstruct}(\psi, \chi)$ with $P^T \eta = 0$
and invertible $P^T P$,
$\|y - \theta\|_2^2 = \frac{(t - \psi)^2}{\|\eta\|^2} + (a - \chi)^T (P^T P)^{-1} (a - \chi)$. -/
theorem linearContrast_norm_sq_split {p q : ℕ} {η : Fin p → ℝ}
    {P : Matrix (Fin p) (Fin q) ℝ} (hη : dotProduct η η ≠ 0)
    (hortho : Pᵀ *ᵥ η = 0) (hG : IsUnit (Pᵀ * P).det)
    (t ψ : ℝ) (a χ : Fin q → ℝ) :
    dotProduct (linearContrastReconstruct η P t a - linearContrastReconstruct η P ψ χ)
      (linearContrastReconstruct η P t a - linearContrastReconstruct η P ψ χ) =
      (t - ψ) ^ 2 / dotProduct η η + dotProduct (a - χ) ((Pᵀ * P)⁻¹ *ᵥ (a - χ)) := by
  have hdiff : linearContrastReconstruct η P t a - linearContrastReconstruct η P ψ χ =
      ((t - ψ) / dotProduct η η) • η + P *ᵥ ((Pᵀ * P)⁻¹ *ᵥ (a - χ)) := by
    simp only [linearContrastReconstruct_apply]
    ext i
    simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, mulVec_sub]
    ring
  rw [hdiff]
  set u := ((t - ψ) / dotProduct η η) • η
  set v := P *ᵥ ((Pᵀ * P)⁻¹ *ᵥ (a - χ))
  have huv : dotProduct u v = 0 := by
    dsimp [u, v]
    rw [smul_dotProduct, dotProduct_mulVec, ← mulVec_transpose, hortho, zero_dotProduct,
      smul_zero]
  have hvu : dotProduct v u = 0 := by rw [dotProduct_comm, huv]
  rw [add_dotProduct, dotProduct_add, dotProduct_add, huv, hvu, add_zero, zero_add]
  have huu : dotProduct u u = (t - ψ) ^ 2 / dotProduct η η := by
    dsimp [u]
    rw [smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul]
    field_simp [hη]
  have hvv : dotProduct v v = dotProduct (a - χ) ((Pᵀ * P)⁻¹ *ᵥ (a - χ)) := by
    dsimp [v]
    rw [dotProduct_mulVec, ← mulVec_transpose, mulVec_mulVec, mulVec_mulVec,
      Matrix.mul_nonsing_inv _ hG, one_mulVec, dotProduct_comm]
  rw [huu, hvv]

/-- **Section 4 Application (Multivariate Gaussian Linear Contrast — $G$-Ancillarity)**
(`sn-article.tex:341`): for $Y \sim N(\theta, I_p)$, contrast $\psi = \eta^T \theta$, and
orthogonal complement $A = P^T Y \sim N(P^T \theta, P^T P)$ with invertible $P^T P$, $A$ is
$G$-ancillary for $\psi$ both before and after conditioning on any measurable selection mechanism
satisfying $\varphi(\psi; a) > 0$ and $\varphi(\psi, \chi) > 0$. -/
theorem linearContrast_A_isGAncillary_selective {p q : ℕ} {c : ℝ} (hc : 0 < c)
    {P : Matrix (Fin p) (Fin q) ℝ} (hG : IsUnit (Pᵀ * P).det)
    (fTA : ℝ → EuclideanSpace ℝ (Fin q) → ℝ → ℝ)
    (sel : ℝ → EuclideanSpace ℝ (Fin q) → ℝ)
    (hφa : ∀ ψ a, 0 < condSelectionProb volume fTA sel ψ a)
    (hφ : ∀ ψ χ, 0 < jointSelectionProb volume volume
      (gaussianPosDefDensity c (Pᵀ * P)⁻¹ χ) fTA sel ψ)
    (hmeas : ∀ ψ, Measurable (condSelectionProb volume fTA sel ψ)) :
    let fA : ℝ → EuclideanSpace ℝ (Fin q) → EuclideanSpace ℝ (Fin q) → ℝ :=
      fun _ ↦ gaussianPosDefDensity c (Pᵀ * P)⁻¹
    IsGAncillary (volume : Measure (EuclideanSpace ℝ (Fin q))) fA ∧
    IsGAncillary (volume : Measure (EuclideanSpace ℝ (Fin q)))
      (selectiveMarginalA volume volume fA fTA sel) := by
  intro fA
  have hsymmG : (Pᵀ * P).IsSymm := by
    rw [Matrix.IsSymm, Matrix.transpose_mul, Matrix.transpose_transpose]
  have hsymmQ : (Pᵀ * P)⁻¹.IsSymm := Matrix.IsSymm.inv hsymmG
  have hdetQ : IsUnit (Pᵀ * P)⁻¹.det := by
    rw [Matrix.det_nonsing_inv]
    exact hG.ringInverse
  have hnon : IsGAncillary (volume : Measure (EuclideanSpace ℝ (Fin q))) fA :=
    (isGAncillary_iff _ _).mpr fun _ ↦ gaussianPosDef_isCompleteForNuisance hc hsymmQ hdetQ
  exact ⟨hnon, (isGAncillary_selective_iff volume volume fA fTA sel hφa hφ hmeas).mp hnon⟩

/-- **Section 4 Application (Multivariate Gaussian Linear Contrast — $\tilde{M}$-Ancillarity)**
(`sn-article.tex:341`): before selection, $A = P^T Y \sim N(\chi, P^T P)$ attains an exact global
mode at every $a \in \mathbb{R}^q$ (achieved at $\chi = a$), hence is $\tilde{M}$-ancillary. -/
theorem linearContrast_A_isTildeMAncillary_nonselective {p q : ℕ} {c : ℝ} (hc : 0 < c)
    {P : Matrix (Fin p) (Fin q) ℝ} (hG : IsUnit (Pᵀ * P).det) :
    IsTildeMAncillaryRn Set.univ
      (fun (_ : ℝ) ↦ gaussianPosDefDensity c (Pᵀ * P)⁻¹) := by
  rw [isTildeMAncillaryRn_iff]
  intro ψ
  refine ⟨SmoothOpenBijectionRn.refl isOpen_univ, fun a _ ↦ ?_⟩
  refine HasExactMode.hasPerfectFit
    (by rw [SmoothOpenBijectionRn.refl_target]; exact Set.mem_univ a) ?_
  rw [hasExactMode_iff]
  have hdet_id : ∀ z : EuclideanSpace ℝ (Fin q),
      |LinearMap.det (fderiv ℝ (id : EuclideanSpace ℝ (Fin q) → _) z).toLinearMap| = 1 := by
    intro z; rw [fderiv_id]; simp
  refine ⟨a, ?_, ?_⟩
  · simp only [transformedDensityRn_apply, SmoothOpenBijectionRn.refl_invFun, id_eq, hdet_id,
      mul_one, gaussianPosDefDensity_apply]
    positivity
  · intro a' _
    simp only [transformedDensityRn_apply, SmoothOpenBijectionRn.refl_invFun, id_eq, hdet_id,
      mul_one, gaussianPosDefDensity_apply]
    refine mul_le_mul_of_nonneg_left ?_ hc.le
    rw [sub_self, mulVec_zero, dotProduct_zero, mul_zero, Real.exp_zero]
    refine Real.exp_le_one_iff.mpr ?_
    set v : Fin p → ℝ := P *ᵥ ((Pᵀ * P)⁻¹ *ᵥ (a'.ofLp - a.ofLp))
    have hquad_eq : dotProduct (a'.ofLp - a.ofLp) ((Pᵀ * P)⁻¹ *ᵥ (a'.ofLp - a.ofLp)) =
        dotProduct v v := by
      symm
      dsimp [v]
      rw [dotProduct_mulVec, ← mulVec_transpose, mulVec_mulVec, mulVec_mulVec,
        Matrix.mul_nonsing_inv _ hG, one_mulVec, dotProduct_comm]
    have hnn : 0 ≤ dotProduct v v := by
      unfold dotProduct
      exact Finset.sum_nonneg fun i _ ↦ mul_self_nonneg _
    rw [hquad_eq]
    linarith

/-- **Section 4 Application (Multivariate Gaussian Linear Contrast — Selective
$\tilde{M}$-Ancillarity)** (`sn-article.tex:341`): for $Y \sim N(\theta, I_p)$, contrast
$\psi = \eta^T \theta$, and orthogonal complement $A = P^T Y \sim N(P^T \theta, P^T P)$ with
invertible $P^T P$, $A$ is $\tilde{M}$-ancillary for $\psi$ both before and after conditioning on
any smooth positive selection mechanism ($\varphi(\psi; a) > 0$,
$\varphi(\psi; \cdot) \in C^\infty(\mathbb{R}^q)$, $\varphi(\psi, \chi) > 0$), by multivariate
Proposition 2 (`isTildeMAncillaryRn_selective_iff`). -/
theorem linearContrast_A_isTildeMAncillary_selective {p q : ℕ} {c : ℝ} (hc : 0 < c)
    {P : Matrix (Fin p) (Fin q) ℝ} (hG : IsUnit (Pᵀ * P).det)
    (fTA : ℝ → EuclideanSpace ℝ (Fin q) → ℝ → ℝ)
    (sel : ℝ → EuclideanSpace ℝ (Fin q) → ℝ)
    (hφa : ∀ ψ a, 0 < condSelectionProb volume fTA sel ψ a)
    (hφa_cd : ∀ ψ, ContDiffOn ℝ (⊤ : ℕ∞) (condSelectionProb volume fTA sel ψ) Set.univ)
    (hφ : ∀ ψ χ, 0 < jointSelectionProb volume volume
      (gaussianPosDefDensity c (Pᵀ * P)⁻¹ χ) fTA sel ψ) :
    let fA : ℝ → EuclideanSpace ℝ (Fin q) → EuclideanSpace ℝ (Fin q) → ℝ :=
      fun _ ↦ gaussianPosDefDensity c (Pᵀ * P)⁻¹
    IsTildeMAncillaryRn Set.univ fA ∧
    IsTildeMAncillaryRn Set.univ (selectiveMarginalA volume volume fA fTA sel) := by
  intro fA
  have hnon : IsTildeMAncillaryRn Set.univ fA :=
    linearContrast_A_isTildeMAncillary_nonselective hc hG
  exact ⟨hnon, (isTildeMAncillaryRn_selective_iff volume fA fTA sel hφa hφa_cd hφ).mp hnon⟩

/-- **Section 4 Application (Truncated 1D Gaussian Conditional Distribution of $T \mid A$)**
(`sn-article.tex:341`): given a deterministic selection event $E \subseteq \mathbb{R}^p$ with
selection function $p(t, a) = \mathbf{1}\{\mathrm{reconstruct}(t, a) \in E\}$, the selective
conditional density of $T = \eta^T Y$ given $A = a$ is a one-dimensional Gaussian $N(\psi,
\|\eta\|^2)$ density truncated to the slice $\{t \in \mathbb{R} \mid
\mathrm{reconstruct}(t, a) \in E\}$. -/
theorem linearContrast_selectiveCond_truncatedGaussian {p q : ℕ}
    (η : Fin p → ℝ) (hη : 0 ≤ dotProduct η η) (P : Matrix (Fin p) (Fin q) ℝ)
    (fA : ℝ → (Fin q → ℝ) → (Fin q → ℝ) → ℝ)
    (E : Set (Fin p → ℝ)) (μA : Measure (Fin q → ℝ))
    (ψ : ℝ) (χ a : Fin q → ℝ) (t : ℝ)
    (hfA : fA ψ χ a ≠ 0)
    (hφ : jointSelectionProb μA volume (fA ψ χ)
      (fun ψ' _ t' ↦ gaussianPDFReal ψ' ⟨dotProduct η η, hη⟩ t')
      (fun t' a' ↦ indicatorSelection {u : ℝ | linearContrastReconstruct η P u a' ∈ E} t')
      ψ ≠ 0) :
    let fTA : ℝ → (Fin q → ℝ) → ℝ → ℝ :=
      fun ψ' _ t' ↦ gaussianPDFReal ψ' ⟨dotProduct η η, hη⟩ t'
    let sel : ℝ → (Fin q → ℝ) → ℝ :=
      fun t' a' ↦ indicatorSelection {u : ℝ | linearContrastReconstruct η P u a' ∈ E} t'
    nuisanceUncondSelectiveDensity μA volume fA fTA sel ψ χ t a /
      selectiveMarginalA μA volume fA fTA sel ψ χ a =
      gaussianPDFReal ψ ⟨dotProduct η η, hη⟩ t *
        indicatorSelection {u : ℝ | linearContrastReconstruct η P u a ∈ E} t /
        ∫ t', gaussianPDFReal ψ ⟨dotProduct η η, hη⟩ t' *
          indicatorSelection {u : ℝ | linearContrastReconstruct η P u a ∈ E} t' := by
  intro fTA sel
  rw [selectiveCondDensity_eq_free_of_nuisance μA volume fA fTA sel ψ χ t a hfA hφ]
  simp only [condSelectionProb_apply, fTA, sel]
  ring

/-! ### Uniqueness in Example 2 and Non-Constancy in Example 3 -/

/-- Uniqueness of the least-squares projection parameter in Example 2 (`\label{EX: regression}`,
`sn-article.tex:149`, `279`): if $X(s)^T X(s)$ is invertible and $\beta$ achieves the same squared
prediction error as $\psi_s$, then $\beta = \psi_s$. -/
theorem regressionProjectionParam_unique_min {n p : ℕ} (X : Matrix (Fin n) (Fin p) ℝ)
    (s : Finset (Fin p)) (μ : Fin n → ℝ) (β : s → ℝ)
    (hG : IsUnit ((subDesignMatrix X s)ᵀ * subDesignMatrix X s).det)
    (heq : dotProduct (μ - subDesignMatrix X s *ᵥ β) (μ - subDesignMatrix X s *ᵥ β) =
      dotProduct (μ - subDesignMatrix X s *ᵥ regressionProjectionParam X s μ)
        (μ - subDesignMatrix X s *ᵥ regressionProjectionParam X s μ)) :
    β = regressionProjectionParam X s μ := by
  have hpyth := regressionProjectionParam_sq_dist_eq X s μ β hG
  set d := subDesignMatrix X s *ᵥ (regressionProjectionParam X s μ - β)
  have hd0 : dotProduct d d = 0 := by linarith
  have hvec0 : d = 0 := by
    ext i
    have hsum : ∑ j : Fin n, d j * d j = 0 := hd0
    have hge : ∀ j ∈ Finset.univ, 0 ≤ d j * d j := fun j _ ↦ mul_self_nonneg _
    have hi : d i * d i = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg hge).mp hsum i (Finset.mem_univ i)
    exact mul_self_eq_zero.mp hi
  have hgram0 : ((subDesignMatrix X s)ᵀ * subDesignMatrix X s) *ᵥ
      (regressionProjectionParam X s μ - β) = 0 := by
    rw [← mulVec_mulVec]
    change (subDesignMatrix X s)ᵀ *ᵥ d = 0
    rw [hvec0, mulVec_zero]
  have hdiff0 : regressionProjectionParam X s μ - β = 0 := by
    have h1 := congrArg (((subDesignMatrix X s)ᵀ * subDesignMatrix X s)⁻¹ *ᵥ ·) hgram0
    rw [mulVec_mulVec, Matrix.nonsing_inv_mul _ hG, one_mulVec, mulVec_zero] at h1
    exact h1
  exact (sub_eq_zero.mp hdiff0).symm

/-- Strict monotonicity of the standard normal CDF $\Phi(z)$ (`sn-article.tex:195-204`). -/
theorem stdNormalCDF_strictMono : StrictMono stdNormalCDF := by
  have heq : stdNormalCDF = fun z ↦ 1 - gaussianQ z := by
    ext z
    rw [stdNormalCDF_apply, gaussianQ_eq_integral_gaussianPDFReal]
    have h1 : ∫ u : ℝ, gaussianPDFReal 0 1 u = 1 :=
      integral_gaussianPDFReal_eq_one 0 (v := 1) (by norm_num)
    have hsplit := integral_add_compl (measurableSet_Iic (a := z)) (integrable_gaussianPDFReal 0 1)
    rw [Set.compl_Iic, h1] at hsplit
    linarith
  rw [heq]
  intro x y hxy
  linarith [strictAnti_gaussianQ hxy]

/-- In the unconditional selective model of Example 3 (`\label{EX: random_N}`,
`sn-article.tex:197-201`), the selective sample-size marginal PMF genuinely depends on $\theta$:
for any $1 \le n_1 < n_1'$ with $f_{N_1}(n_1) > 0$ and $f_{N_1}(n_1') > 0$ and any $\theta > 0$,
the odds ratio $f_S(n_1; \theta) / f_S(n_1'; \theta)$ is strictly smaller than its value at
$\theta = 0$. -/
theorem randomSampleSizeSelectiveMarginalPMF_depends_on_theta
    (fN1 : ℕ → ℝ) (c θ : ℝ) {n₁ n₁' : ℕ}
    (hnn : n₁ < n₁') (hf₁ : 0 < fN1 n₁) (hf₂ : 0 < fN1 n₁') (hθ : 0 < θ)
    (hZ0 : randomSampleSizeTotalProb fN1 c 0 ≠ 0)
    (hZθ : randomSampleSizeTotalProb fN1 c θ ≠ 0) :
    randomSampleSizeSelectiveMarginalPMF fN1 c θ n₁ /
        randomSampleSizeSelectiveMarginalPMF fN1 c θ n₁' <
      randomSampleSizeSelectiveMarginalPMF fN1 c 0 n₁ /
        randomSampleSizeSelectiveMarginalPMF fN1 c 0 n₁' := by
  rw [randomSampleSizeSelectiveMarginalPMF_ratio fN1 c θ n₁ n₁' hZθ,
    randomSampleSizeSelectiveMarginalPMF_ratio fN1 c 0 n₁ n₁' hZ0]
  simp only [randomSampleSizeCondProb_apply, zero_mul, zero_sub]
  have hcdf_pos : ∀ z : ℝ, 0 < stdNormalCDF z := by
    intro z
    have h1 : stdNormalCDF z = 1 - gaussianQ z := by
      rw [stdNormalCDF_apply, gaussianQ_eq_integral_gaussianPDFReal]
      have htot := integral_gaussianPDFReal_eq_one 0 (v := 1) (by norm_num)
      have hsplit :=
        integral_add_compl (measurableSet_Iic (a := z)) (integrable_gaussianPDFReal 0 1)
      rw [Set.compl_Iic, htot] at hsplit
      linarith
    rw [h1]
    linarith [gaussianQ_lt_one z]
  have hsqrt : Real.sqrt (n₁ : ℝ) < Real.sqrt (n₁' : ℝ) :=
    Real.sqrt_lt_sqrt (Nat.cast_nonneg n₁) (Nat.cast_lt.mpr hnn)
  have hΦ_lt : stdNormalCDF (θ * Real.sqrt (n₁ : ℝ) - c) <
      stdNormalCDF (θ * Real.sqrt (n₁' : ℝ) - c) :=
    stdNormalCDF_strictMono (by nlinarith)
  have hpos1 : 0 < fN1 n₁' * stdNormalCDF (θ * Real.sqrt (n₁' : ℝ) - c) :=
    mul_pos hf₂ (hcdf_pos _)
  have hpos0 : 0 < fN1 n₁' * stdNormalCDF (-c) := mul_pos hf₂ (hcdf_pos _)
  rw [div_lt_div_iff₀ hpos1 hpos0]
  have hlt1 : fN1 n₁ * stdNormalCDF (θ * Real.sqrt (n₁ : ℝ) - c) * (fN1 n₁' * stdNormalCDF (-c)) <
      fN1 n₁ * stdNormalCDF (θ * Real.sqrt (n₁' : ℝ) - c) * (fN1 n₁' * stdNormalCDF (-c)) :=
    mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_left hΦ_lt hf₁) hpos0
  linarith

end Papers.arxiv_2502_02213
