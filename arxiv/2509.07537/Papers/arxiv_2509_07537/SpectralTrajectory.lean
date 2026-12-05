module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michał Balcerek, Adrian Pacheco-Pozo,
   Agnieszka Wyłomańska, Krzysztof Burnecki, Diego Krapf, "Two-dimensional fractional Brownian
   motion: Analysis in time and frequency domains", arXiv:2509.07537,
   https://arxiv.org/abs/2509.07537, DOI: https://doi.org/10.1088/1751-8121/ae59d1. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2509_07537.Covariance

import PaperLib.Probability.FunctionalLimit.PathConvergence
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Probability.Moments.Covariance

/-!
# Trajectory Power Spectral Density (Theorem 4 and Remark 6)

Formalizes the trajectory power spectral density `trajPSD` on `[0, T]`, joint path measurability
and Fubini expectation (`integral_trajPSD_eq`), unit-square rescaling for causal and well-balanced
2D fBm, parametric differentiation and integration by parts for `specCosInt` and `specSinInt`,
Theorem 4 (`thm:spectral_vfbm`) and Remark 6 (`integral_trajPSD_causal_eq`,
`integral_trajPSD_wb_eq`), and the imaginary-part sign discrepancy witness
(`erratum_thm_spectral_vfbm_im_sign`), all under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2509_07537

open Filter MeasureTheory ProbabilityTheory Set
open scoped Interval Topology

private lemma fin_two_cases (j : Fin 2) : j = 0 ∨ j = 1 := by fin_cases j <;> simp

private lemma hurst_sum_pos {H₁ H₂ : ℝ} (hH₁ : 0 < H₁) (hH₂ : 0 < H₂) (j k : Fin 2) :
    0 < (if j = 0 then H₁ else H₂) + (if k = 0 then H₁ else H₂) := by
  rcases fin_two_cases j with rfl | rfl <;> rcases fin_two_cases k with rfl | rfl <;>
    simp <;> linarith

private lemma rpow_one_add_mul {x α : ℝ} (hx : 0 ≤ x) (hα : 0 < α) : x * x ^ α = x ^ (α + 1) := by
  rcases eq_or_lt_of_le hx with rfl | hx0
  · simp [Real.zero_rpow (by linarith : α + 1 ≠ 0)]
  · rw [← Real.rpow_one_add' hx (by linarith : 1 + α ≠ 0), add_comm 1 α]

private lemma exp_I_mul_sub (ω x y : ℝ) :
    Complex.exp (Complex.I * (ω : ℂ) * ((x - y : ℝ) : ℂ)) =
      Complex.exp (Complex.I * (ω : ℂ) * (x : ℂ)) *
        Complex.exp ((-Complex.I * (ω : ℂ)) * (y : ℂ)) := by
  rw [show Complex.I * (ω : ℂ) * ((x - y : ℝ) : ℂ) =
      Complex.I * (ω : ℂ) * (x : ℂ) + (-Complex.I * (ω : ℂ)) * (y : ℂ) by push_cast; ring,
    Complex.exp_add]

/-! ### 1. Trajectory PSD Definitions, Measurability, and Fubini Expectation -/

/-- Finite-horizon trajectory Fourier transform `∫₀ᵀ exp(i f t) Z_j(t) dt`. -/
noncomputable def trajIntegral {Ω : Type*} (Z : Fin 2 → ℝ → Ω → ℝ) (j : Fin 2)
    (f T : ℝ) (ω : Ω) : ℂ :=
  ∫ t in (0 : ℝ)..T, Complex.exp (Complex.I * (f : ℂ) * (t : ℂ)) * (Z j t ω : ℂ)

/-- Trajectory power spectral density matrix entry `S_{Z,jk}(f, T)`. -/
noncomputable def trajPSD {Ω : Type*} (Z : Fin 2 → ℝ → Ω → ℝ) (j k : Fin 2)
    (f T : ℝ) (ω : Ω) : ℂ :=
  ((T⁻¹ : ℝ) : ℂ) * trajIntegral Z j f T ω * star (trajIntegral Z k f T ω)

/-- Cosine trajectory spectral integral `𝒞(α, ω) = ∫₀¹ cos(ω x) x^α dx`. -/
noncomputable def specCosInt (α ω : ℝ) : ℝ := ∫ x in (0 : ℝ)..1, Real.cos (ω * x) * x ^ α

/-- Sine trajectory spectral integral `𝒮(α, ω) = ∫₀¹ sin(ω x) x^α dx`. -/
noncomputable def specSinInt (α ω : ℝ) : ℝ := ∫ x in (0 : ℝ)..1, Real.sin (ω * x) * x ^ α

theorem trajIntegral_def {Ω : Type*} (Z : Fin 2 → ℝ → Ω → ℝ) (j : Fin 2) (f T : ℝ) :
    trajIntegral Z j f T = fun ω ↦
      ∫ t in (0 : ℝ)..T, Complex.exp (Complex.I * (f : ℂ) * (t : ℂ)) * (Z j t ω : ℂ) := by rfl

theorem trajIntegral_apply {Ω : Type*} (Z : Fin 2 → ℝ → Ω → ℝ) (j : Fin 2) (f T : ℝ) (ω : Ω) :
    trajIntegral Z j f T ω =
      ∫ t in (0 : ℝ)..T, Complex.exp (Complex.I * (f : ℂ) * (t : ℂ)) * (Z j t ω : ℂ) := by rfl

theorem trajPSD_def {Ω : Type*} (Z : Fin 2 → ℝ → Ω → ℝ) (j k : Fin 2) (f T : ℝ) :
    trajPSD Z j k f T = fun ω ↦
      ((T⁻¹ : ℝ) : ℂ) * trajIntegral Z j f T ω * star (trajIntegral Z k f T ω) := by rfl

@[simp]
theorem trajPSD_apply {Ω : Type*} (Z : Fin 2 → ℝ → Ω → ℝ) (j k : Fin 2) (f T : ℝ) (ω : Ω) :
    trajPSD Z j k f T ω =
      ((T⁻¹ : ℝ) : ℂ) * trajIntegral Z j f T ω * star (trajIntegral Z k f T ω) := by rfl

theorem specCosInt_def (α : ℝ) :
    specCosInt α = fun ω ↦ ∫ x in (0 : ℝ)..1, Real.cos (ω * x) * x ^ α := by rfl

theorem specCosInt_apply (α ω : ℝ) :
    specCosInt α ω = ∫ x in (0 : ℝ)..1, Real.cos (ω * x) * x ^ α := by rfl

theorem specSinInt_def (α : ℝ) :
    specSinInt α = fun ω ↦ ∫ x in (0 : ℝ)..1, Real.sin (ω * x) * x ^ α := by rfl

theorem specSinInt_apply (α ω : ℝ) :
    specSinInt α ω = ∫ x in (0 : ℝ)..1, Real.sin (ω * x) * x ^ α := by rfl

/-- On the diagonal `j = k`, `trajPSD` is real and equals `T⁻¹ * ‖trajIntegral Z j f T ω‖ ^ 2`. -/
theorem trajPSD_diag {Ω : Type*} (Z : Fin 2 → ℝ → Ω → ℝ) (j : Fin 2) (f T : ℝ) (ω : Ω) :
    (trajPSD Z j j f T ω).re = T⁻¹ * ‖trajIntegral Z j f T ω‖ ^ 2 ∧
      (trajPSD Z j j f T ω).im = 0 := by
  have hmul : trajIntegral Z j f T ω * star (trajIntegral Z j f T ω) =
      ((‖trajIntegral Z j f T ω‖ ^ 2 : ℝ) : ℂ) := by
    rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  rw [trajPSD_apply, mul_assoc, hmul, ← Complex.ofReal_mul]
  exact ⟨Complex.ofReal_re _, Complex.ofReal_im _⟩

private lemma integrable_trajPSD_and_integral_eq {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {Z : Fin 2 → ℝ → Ω → ℝ}
    (hcont : ∀ j ω, Continuous (Z j · ω)) (hgp : IsGaussianProcess (Function.uncurry Z) P)
    (hmean : ∀ j t, ∫ ω, Z j t ω ∂P = 0) {T : ℝ} (hT : 0 < T) {M : ℝ}
    (hvar : ∀ j t, t ∈ Icc 0 T → Var[Z j t; P] ≤ M) (j k : Fin 2) (f : ℝ) :
    Integrable (trajPSD Z j k f T) P ∧
      ∫ ω, trajPSD Z j k f T ω ∂P = ((T⁻¹ : ℝ) : ℂ) * ∫ t in (0 : ℝ)..T, ∫ s in (0 : ℝ)..T,
        Complex.exp (Complex.I * (f : ℂ) * ((t - s : ℝ) : ℂ)) * (cov[Z j t, Z k s; P] : ℂ) := by
  have hmem (a : Fin 2) (t : ℝ) : MemLp (Z a t) 2 P := (hgp.hasGaussianLaw_eval (a, t)).memLp_two
  let Φ : Fin 2 → Ω → C(ℝ, ℝ) := fun a ω ↦ ⟨fun t ↦ Z a t ω, hcont a ω⟩
  have hΦ_ae (a : Fin 2) : AEMeasurable (Φ a) P :=
    (ContinuousMap.aemeasurable_iff_eval_of_dense dense_univ).mpr fun t _ ↦ hgp.aemeasurable (a, t)
  let Zm : Fin 2 → ℝ → Ω → ℝ := fun a t ω ↦ (hΦ_ae a).mk (Φ a) ω t
  have hZm_meas (a : Fin 2) : Measurable (fun p : ℝ × Ω ↦ Zm a p.1 p.2) :=
    continuous_eval.measurable.comp
      (((hΦ_ae a).measurable_mk.comp measurable_snd).prodMk measurable_fst)
  have hZm_ae_path (a : Fin 2) : ∀ᵐ ω ∂P, ∀ t : ℝ, Z a t ω = Zm a t ω := by
    filter_upwards [(hΦ_ae a).ae_eq_mk] with ω hω t; exact congrArg (fun γ : C(ℝ, ℝ) ↦ γ t) hω
  have hZm_ae_pt (a : Fin 2) (t : ℝ) : Zm a t =ᵐ[P] Z a t :=
    (hZm_ae_path a).mono fun _ hω ↦ (hω t).symm
  let μ₁ : Measure ℝ := volume.restrict (Ioc 0 T)
  have : IsFiniteMeasure μ₁ := ⟨by simp [μ₁]⟩
  let μ₂ : Measure (ℝ × ℝ) := μ₁.prod μ₁
  let H : (ℝ × ℝ) × Ω → ℂ := fun q ↦
    Complex.exp (Complex.I * (f : ℂ) * ((q.1.1 - q.1.2 : ℝ) : ℂ)) *
      ((Zm j q.1.1 q.2 * Zm k q.1.2 q.2 : ℝ) : ℂ)
  have hH_meas : Measurable H := (by fun_prop : Measurable fun q : (ℝ × ℝ) × Ω ↦
      Complex.exp (Complex.I * (f : ℂ) * ((q.1.1 - q.1.2 : ℝ) : ℂ))).mul
    (Complex.continuous_ofReal.measurable.comp
      (((hZm_meas j).comp (measurable_fst.fst.prodMk measurable_snd)).mul
        ((hZm_meas k).comp (measurable_fst.snd.prodMk measurable_snd))))
  have hH_norm (p : ℝ × ℝ) (ω : Ω) : ‖H (p, ω)‖ ≤ (Zm j p.1 ω ^ 2 + Zm k p.2 ω ^ 2) / 2 := by
    dsimp only [H]
    rw [norm_mul, show Complex.I * (f : ℂ) * ((p.1 - p.2 : ℝ) : ℂ) =
        ((f * (p.1 - p.2) : ℝ) : ℂ) * Complex.I by push_cast; ring,
      Complex.norm_exp_ofReal_mul_I, one_mul, Complex.norm_real, Real.norm_eq_abs, abs_mul]
    nlinarith [sq_nonneg (|Zm j p.1 ω| - |Zm k p.2 ω|), sq_abs (Zm j p.1 ω), sq_abs (Zm k p.2 ω)]
  have hsq_int (a : Fin 2) (t : ℝ) : Integrable (fun ω ↦ Zm a t ω ^ 2) P :=
    ((hmem a t).ae_eq (hZm_ae_pt a t).symm).integrable_sq
  have hsq_val (a : Fin 2) {t : ℝ} (ht : t ∈ Icc 0 T) : ∫ ω, Zm a t ω ^ 2 ∂P ≤ max M 0 := by
    have heq : ∫ ω, Zm a t ω ^ 2 ∂P = ∫ ω, Z a t ω ^ 2 ∂P :=
      integral_congr_ae ((hZm_ae_pt a t).mono fun ω hω ↦ by dsimp only; rw [hω])
    have hv : Var[Z a t; P] = ∫ ω, Z a t ω ^ 2 ∂P := by
      rw [variance_eq_sub (hmem a t), hmean a t]; simp
    exact heq.trans_le (hv ▸ (hvar a t ht).trans (le_max_left M 0))
  have hH_fiber (p : ℝ × ℝ) : Integrable (fun ω ↦ H (p, ω)) P :=
    Integrable.mono' (((hsq_int j p.1).add (hsq_int k p.2)).div_const 2)
      (hH_meas.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable
      (.of_forall fun ω ↦ hH_norm p ω)
  have hH_int : Integrable H (μ₂.prod P) := by
    refine (integrable_prod_iff hH_meas.aestronglyMeasurable).mpr ⟨.of_forall hH_fiber,
      Integrable.of_bound hH_meas.norm.stronglyMeasurable.integral_prod_right'.aestronglyMeasurable
        (max M 0) ?_⟩
    filter_upwards [show ∀ᵐ p ∂μ₂, p ∈ Ioc 0 T ×ˢ Ioc 0 T by
      dsimp only [μ₂, μ₁]; rw [Measure.prod_restrict]
      exact ae_restrict_mem (measurableSet_Ioc.prod measurableSet_Ioc)] with p hp
    rw [Real.norm_of_nonneg (integral_nonneg fun _ ↦ norm_nonneg _)]
    have hbd : Integrable (fun ω ↦ (Zm j p.1 ω ^ 2 + Zm k p.2 ω ^ 2) / 2) P :=
      ((hsq_int j p.1).add (hsq_int k p.2)).div_const 2
    refine (integral_mono (hH_fiber p).norm hbd (hH_norm p)).trans ?_
    rw [integral_div, integral_add (hsq_int j p.1) (hsq_int k p.2)]
    linarith [hsq_val j (Ioc_subset_Icc_self hp.1), hsq_val k (Ioc_subset_Icc_self hp.2)]
  have htraj_ae : ∀ᵐ ω ∂P, trajPSD Z j k f T ω = ((T⁻¹ : ℝ) : ℂ) * ∫ p, H (p, ω) ∂μ₂ := by
    filter_upwards [hZm_ae_path j, hZm_ae_path k] with ω hjω hkω
    have hI (a : Fin 2) (ha : ∀ t : ℝ, Z a t ω = Zm a t ω) : trajIntegral Z a f T ω =
        ∫ t in Ioc 0 T, Complex.exp (Complex.I * (f : ℂ) * (t : ℂ)) * (Zm a t ω : ℂ) := by
      rw [trajIntegral_apply, intervalIntegral.integral_of_le hT.le]
      exact setIntegral_congr_fun measurableSet_Ioc fun t _ ↦ by rw [ha t]
    have hstar : star (trajIntegral Z k f T ω) =
        ∫ s in Ioc 0 T, Complex.exp ((-Complex.I * (f : ℂ)) * (s : ℂ)) * (Zm k s ω : ℂ) := by
      rw [hI k hkω, Complex.star_def, ← integral_conj]
      refine setIntegral_congr_fun measurableSet_Ioc fun s _ ↦ ?_
      rw [map_mul, ← Complex.exp_conj, Complex.conj_ofReal]; congr 2
      rw [map_mul, map_mul, Complex.conj_I, Complex.conj_ofReal, Complex.conj_ofReal]
    rw [trajPSD_apply, mul_assoc, hI j hjω, hstar]; congr 1
    rw [← integral_prod_mul (μ := μ₁) (ν := μ₁)]
    exact integral_congr_ae (.of_forall fun p ↦ by
      simp only [H, exp_I_mul_sub, Complex.ofReal_mul]; ring)
  refine ⟨(hH_int.integral_prod_right.const_mul ((T⁻¹ : ℝ) : ℂ)).congr
    (htraj_ae.mono fun _ hω ↦ hω.symm), ?_⟩
  rw [integral_congr_ae htraj_ae, integral_const_mul,
    ← integral_integral_swap (f := fun p ω ↦ H (p, ω)) hH_int]
  congr 1
  have hpt : (fun p : ℝ × ℝ ↦ ∫ ω, H (p, ω) ∂P) = fun p ↦
      Complex.exp (Complex.I * (f : ℂ) * ((p.1 - p.2 : ℝ) : ℂ)) *
        (cov[Z j p.1, Z k p.2; P] : ℂ) := by
    ext p; simp only [H]; rw [integral_const_mul]; congr 1
    have hprod_int : Integrable (fun ω ↦ Zm j p.1 ω * Zm k p.2 ω) P :=
      ((hmem j p.1).ae_eq (hZm_ae_pt j p.1).symm).integrable_mul
        ((hmem k p.2).ae_eq (hZm_ae_pt k p.2).symm)
    change ∫ ω, Complex.ofRealCLM (Zm j p.1 ω * Zm k p.2 ω) ∂P = _
    rw [Complex.ofRealCLM.integral_comp_comm hprod_int, Complex.ofRealCLM_apply]; congr 1
    rw [covariance_eq_sub (hmem j p.1) (hmem k p.2), hmean j p.1, hmean k p.2, mul_zero, sub_zero]
    refine integral_congr_ae ?_
    filter_upwards [hZm_ae_pt j p.1, hZm_ae_pt k p.2] with ω hjω hkω
    simp only [Pi.mul_apply, hjω, hkω]
  have hInt_p := hH_int.integral_prod_left
  rw [hpt] at hInt_p; dsimp only [μ₂, μ₁] at hInt_p ⊢
  rw [hpt, integral_prod _ hInt_p]
  simp_rw [← intervalIntegral.integral_of_le (μ := volume) hT.le]

/-- **Integrability of Trajectory PSD (`Eq. 22–24`)**. -/
theorem integrable_trajPSD {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    [IsProbabilityMeasure P] {Z : Fin 2 → ℝ → Ω → ℝ}
    (hcont : ∀ j ω, Continuous (Z j · ω)) (hgp : IsGaussianProcess (Function.uncurry Z) P)
    (hmean : ∀ j t, ∫ ω, Z j t ω ∂P = 0) {T : ℝ} (hT : 0 < T) {M : ℝ}
    (hvar : ∀ j t, t ∈ Icc 0 T → Var[Z j t; P] ≤ M) (j k : Fin 2) (f : ℝ) :
    Integrable (trajPSD Z j k f T) P :=
  (integrable_trajPSD_and_integral_eq hcont hgp hmean hT hvar j k f).1

/-- **Fubini Expectation Theorem for Trajectory PSD (`Eq. 25–26`)**. -/
theorem integral_trajPSD_eq {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    [IsProbabilityMeasure P] {Z : Fin 2 → ℝ → Ω → ℝ}
    (hcont : ∀ j ω, Continuous (Z j · ω)) (hgp : IsGaussianProcess (Function.uncurry Z) P)
    (hmean : ∀ j t, ∫ ω, Z j t ω ∂P = 0) {T : ℝ} (hT : 0 < T) {M : ℝ}
    (hvar : ∀ j t, t ∈ Icc 0 T → Var[Z j t; P] ≤ M) (j k : Fin 2) (f : ℝ) :
    ∫ ω, trajPSD Z j k f T ω ∂P = ((T⁻¹ : ℝ) : ℂ) * ∫ t in (0 : ℝ)..T, ∫ s in (0 : ℝ)..T,
      Complex.exp (Complex.I * (f : ℂ) * ((t - s : ℝ) : ℂ)) * (cov[Z j t, Z k s; P] : ℂ) :=
  (integrable_trajPSD_and_integral_eq hcont hgp hmean hT hvar j k f).2

private lemma wParam_eq_sub_sign {ρVal ηVal α : ℝ} (h : α ≠ 1 ∨ ηVal = 0) (u : ℝ) :
    wParam ρVal ηVal α u = ρVal - ηVal * Real.sign u := by
  rcases h with h1 | rfl
  · rw [wParam_def, ite_eq_left_iff.mpr fun hne ↦ absurd h1 hne]
  · simp [wParam_zero_eta]

private lemma sign_pos_mul {T u : ℝ} (hT : 0 < T) : Real.sign (T * u) = Real.sign u := by
  rcases lt_trichotomy u 0 with hu | rfl | hu
  · rw [Real.sign_of_neg (mul_neg_of_pos_of_neg hT hu), Real.sign_of_neg hu]
  · simp
  · rw [Real.sign_of_pos (mul_pos hT hu), Real.sign_of_pos hu]

private lemma var_bound_of_pow {σ₁ σ₂ H₁ H₂ T : ℝ} (hH₁ : 0 < H₁) (hH₂ : 0 < H₂)
    {a : Fin 2} {t : ℝ} (ht : t ∈ Icc 0 T) :
    (if a = 0 then σ₁ else σ₂) ^ 2 * |t| ^ (2 * (if a = 0 then H₁ else H₂)) ≤
      max (σ₁ ^ 2 * T ^ (2 * H₁)) (σ₂ ^ 2 * T ^ (2 * H₂)) := by
  have habs : |t| ≤ T := by rw [abs_of_nonneg ht.1]; exact ht.2
  rcases fin_two_cases a with rfl | rfl <;> simp only [↓reduceIte, one_ne_zero]
  · exact (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (abs_nonneg t) habs (by linarith))
      (sq_nonneg σ₁)).trans (le_max_left _ _)
  · exact (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (abs_nonneg t) habs (by linarith))
      (sq_nonneg σ₂)).trans (le_max_right _ _)

private lemma integral_trajPSD_eq_unitSquare_of_cov {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {Z : Fin 2 → ℝ → Ω → ℝ}
    (hcont : ∀ j ω, Continuous (Z j · ω)) (hgp : IsGaussianProcess (Function.uncurry Z) P)
    (hmean : ∀ j t, ∫ ω, Z j t ω ∂P = 0) {T : ℝ} (hT : 0 < T) {M : ℝ}
    (hvar : ∀ j t, t ∈ Icc 0 T → Var[Z j t; P] ≤ M) (j k : Fin 2) (f : ℝ)
    {α c ρVal ηVal : ℝ} (hcond : α ≠ 1 ∨ ηVal = 0)
    (hcov : ∀ t s, cov[Z j t, Z k s; P] = c *
      (wParam ρVal ηVal α t * |t| ^ α + wParam ρVal ηVal α (-s) * |s| ^ α -
        wParam ρVal ηVal α (t - s) * |t - s| ^ α)) :
    ∫ ω, trajPSD Z j k f T ω ∂P =
      ((T ^ (α + 1) * c : ℝ) : ℂ) * ∫ x in (0 : ℝ)..1, ∫ y in (0 : ℝ)..1,
        Complex.exp (Complex.I * ((f * T : ℝ) : ℂ) * ((x - y : ℝ) : ℂ)) *
          ((wParam ρVal ηVal α x * x ^ α + wParam ρVal ηVal α (-y) * y ^ α -
            wParam ρVal ηVal α (x - y) * |x - y| ^ α : ℝ) : ℂ) := by
  rw [integral_trajPSD_eq hcont hgp hmean hT hvar j k f]
  have hinner (t : ℝ) := (intervalIntegral.smul_integral_comp_mul_left (a := (0 : ℝ)) (b := 1)
    (f := fun s ↦ Complex.exp (Complex.I * (f : ℂ) * ((t - s : ℝ) : ℂ)) *
      (cov[Z j t, Z k s; P] : ℂ)) T).symm
  simp only [mul_zero, mul_one, Complex.real_smul] at hinner
  simp_rw [hinner, intervalIntegral.integral_const_mul]
  have houter := (intervalIntegral.smul_integral_comp_mul_left (a := (0 : ℝ)) (b := 1)
    (f := fun t ↦ ∫ y in (0 : ℝ)..1, Complex.exp (Complex.I * (f : ℂ) * ((t - T * y : ℝ) : ℂ)) *
      (cov[Z j t, Z k (T * y); P] : ℂ)) T).symm
  simp only [mul_zero, mul_one, Complex.real_smul] at houter
  rw [houter, ← mul_assoc, ← mul_assoc]
  have hcongr : (∫ x in (0 : ℝ)..1, ∫ y in (0 : ℝ)..1,
      Complex.exp (Complex.I * (f : ℂ) * ((T * x - T * y : ℝ) : ℂ)) *
        (cov[Z j (T * x), Z k (T * y); P] : ℂ)) =
      ((T ^ α * c : ℝ) : ℂ) * ∫ x in (0 : ℝ)..1, ∫ y in (0 : ℝ)..1,
        Complex.exp (Complex.I * ((f * T : ℝ) : ℂ) * ((x - y : ℝ) : ℂ)) *
          ((wParam ρVal ηVal α x * x ^ α + wParam ρVal ηVal α (-y) * y ^ α -
            wParam ρVal ηVal α (x - y) * |x - y| ^ α : ℝ) : ℂ) := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun x hx ↦ ?_
    rw [uIcc_of_le zero_le_one] at hx; rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun y hy ↦ ?_
    rw [uIcc_of_le zero_le_one] at hy; rw [hcov (T * x) (T * y)]
    simp only [wParam_eq_sub_sign hcond, sign_pos_mul hT, show -(T * y) = T * (-y) by ring,
      show T * x - T * y = T * (x - y) by ring]
    rw [abs_mul, abs_mul, abs_mul, abs_of_pos hT, abs_of_nonneg hx.1, abs_of_nonneg hy.1,
      Real.mul_rpow hT.le hx.1, Real.mul_rpow hT.le hy.1, Real.mul_rpow hT.le (abs_nonneg _),
      show Complex.I * (f : ℂ) * ((T * (x - y) : ℝ) : ℂ) =
        Complex.I * ((f * T : ℝ) : ℂ) * ((x - y : ℝ) : ℂ) by push_cast; ring]
    push_cast; ring
  rw [hcongr, ← mul_assoc]; congr 1
  rw [show ((T⁻¹ : ℝ) : ℂ) * (T : ℂ) * (T : ℂ) * ((T ^ α * c : ℝ) : ℂ) =
      ((T⁻¹ * T * T * (T ^ α * c) : ℝ) : ℂ) by push_cast; ring, inv_mul_cancel₀ hT.ne',
    one_mul, Real.rpow_add_one hT.ne']
  congr 1; ring

/-- **Unit-square rescaling for causal 2D fBm (`Eq. 27`)**: valid whenever `H_j + H_k ≠ 1` or
`j = k`. -/
theorem integral_trajPSD_causal_eq_unitSquare {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    {B₁ B₂ : ℝ → Ω → ℝ} (hB₁ : IsTwoSidedFBM (1 / 2) B₁ P) (hB₂ : IsTwoSidedFBM (1 / 2) B₂ P)
    (hind : IndepFun (fun ω s ↦ B₁ s ω) (fun ω s ↦ B₂ s ω) P)
    {H₁ H₂ : ℝ} (hH₁ : H₁ ∈ Ioo (0 : ℝ) 1) (hH₂ : H₂ ∈ Ioo (0 : ℝ) 1)
    (σ₁ σ₂ : ℝ) {ρ : ℝ} (hρ : ρ ∈ Icc (-1 : ℝ) 1) {Z : Fin 2 → ℝ → Ω → ℝ}
    (hcont : ∀ j ω, Continuous (Z j · ω))
    (hmod : ∀ j t, Z j t =ᵐ[P] causal2DFbmL2 hB₁ hB₂ hH₁ hH₂ σ₁ σ₂ ρ j t) (j k : Fin 2)
    (hsum : (if j = 0 then H₁ else H₂) + (if k = 0 then H₁ else H₂) ≠ 1 ∨ j = k)
    {f T : ℝ} (hT : 0 < T) :
    let Hj := if j = 0 then H₁ else H₂; let Hk := if k = 0 then H₁ else H₂
    let σj := if j = 0 then σ₁ else σ₂; let σk := if k = 0 then σ₁ else σ₂
    let ρjk := rhoCausalMat H₁ H₂ ρ j k; let ηjk := etaCausalMat H₁ H₂ ρ j k
    let α := Hj + Hk; let ωtilde := f * T
    ∫ ω, trajPSD Z j k f T ω ∂P = ((T ^ (α + 1) * (σj * σk / 2) : ℝ) : ℂ) *
      ∫ x in (0 : ℝ)..1, ∫ y in (0 : ℝ)..1,
        Complex.exp (Complex.I * (ωtilde : ℂ) * ((x - y : ℝ) : ℂ)) *
          ((wParam ρjk ηjk α x * x ^ α + wParam ρjk ηjk α (-y) * y ^ α -
            wParam ρjk ηjk α (x - y) * |x - y| ^ α : ℝ) : ℂ) := by
  have := hB₁.isProbabilityMeasure
  obtain ⟨hgp, hmean⟩ := causal2DFbmCont_isGaussian_and_mean hB₁ hB₂ hind hH₁ hH₂ σ₁ σ₂ ρ hmod
  exact integral_trajPSD_eq_unitSquare_of_cov hcont hgp hmean hT
    (fun a t ht ↦ by
      rw [variance_causal2DFbmCont hB₁ hB₂ hind hH₁ hH₂ σ₁ σ₂ hρ hmod a t]
      exact var_bound_of_pow hH₁.1 hH₂.1 ht)
    j k f (hsum.imp_right fun hjk ↦ by subst hjk; simp [etaCausalMat_diag])
    (fun t s ↦ covariance_causal2DFbmCont_eq hB₁ hB₂ hind hH₁ hH₂ σ₁ σ₂ hρ hmod j k t s)

/-- **Unit-square rescaling for well-balanced 2D fBm (`Eq. 27`)**: valid for all
`H₁, H₂ ∈ (0, 1)`. -/
theorem integral_trajPSD_wb_eq_unitSquare {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    {B₁ B₂ : ℝ → Ω → ℝ} (hB₁ : IsTwoSidedFBM (1 / 2) B₁ P) (hB₂ : IsTwoSidedFBM (1 / 2) B₂ P)
    (hind : IndepFun (fun ω s ↦ B₁ s ω) (fun ω s ↦ B₂ s ω) P)
    {H₁ H₂ : ℝ} (hH₁ : H₁ ∈ Ioo (0 : ℝ) 1) (hH₂ : H₂ ∈ Ioo (0 : ℝ) 1)
    (σ₁ σ₂ : ℝ) {ρ : ℝ} (hρ : ρ ∈ Icc (-1 : ℝ) 1) {Z : Fin 2 → ℝ → Ω → ℝ}
    (hcont : ∀ j ω, Continuous (Z j · ω))
    (hmod : ∀ j t, Z j t =ᵐ[P] wb2DFbmL2 hB₁ hB₂ hH₁ hH₂ σ₁ σ₂ ρ j t)
    (j k : Fin 2) {f T : ℝ} (hT : 0 < T) :
    let Hj := if j = 0 then H₁ else H₂; let Hk := if k = 0 then H₁ else H₂
    let σj := if j = 0 then σ₁ else σ₂; let σk := if k = 0 then σ₁ else σ₂
    let ρjk := rhoWBMat H₁ H₂ ρ j k; let α := Hj + Hk; let ωtilde := f * T
    ∫ ω, trajPSD Z j k f T ω ∂P = ((T ^ (α + 1) * (σj * σk / 2) : ℝ) : ℂ) *
      ∫ x in (0 : ℝ)..1, ∫ y in (0 : ℝ)..1,
        Complex.exp (Complex.I * (ωtilde : ℂ) * ((x - y : ℝ) : ℂ)) *
          ((wParam ρjk 0 α x * x ^ α + wParam ρjk 0 α (-y) * y ^ α -
            wParam ρjk 0 α (x - y) * |x - y| ^ α : ℝ) : ℂ) := by
  have := hB₁.isProbabilityMeasure
  obtain ⟨hgp, hmean⟩ := wb2DFbmCont_isGaussian_and_mean hB₁ hB₂ hind hH₁ hH₂ σ₁ σ₂ ρ hmod
  refine integral_trajPSD_eq_unitSquare_of_cov hcont hgp hmean hT
    (fun a t ht ↦ by
      rw [variance_wb2DFbmCont hB₁ hB₂ hind hH₁ hH₂ σ₁ σ₂ hρ hmod a t]
      exact var_bound_of_pow hH₁.1 hH₂.1 ht)
    j k f (.inr rfl) fun t s ↦ ?_
  rw [covariance_wb2DFbmCont_eq hB₁ hB₂ hind hH₁ hH₂ σ₁ σ₂ hρ hmod j k t s]
  simp only [wParam_zero_eta]; ring

/-! ### 2. Derivatives and Integration by Parts for `specCosInt` and `specSinInt` -/

private lemma intervalIntegrable_cos_rpow {α : ℝ} (hα : 0 ≤ α) (ω : ℝ) :
    IntervalIntegrable (fun x : ℝ ↦ Real.cos (ω * x) * x ^ α) volume 0 1 := by
  refine ContinuousOn.intervalIntegrable ?_; rw [uIcc_of_le zero_le_one]
  exact (Real.continuous_cos.comp (continuous_const.mul continuous_id)).continuousOn.mul
    (continuousOn_id.rpow_const fun _ _ ↦ .inr hα)

private lemma intervalIntegrable_sin_rpow {α : ℝ} (hα : 0 ≤ α) (ω : ℝ) :
    IntervalIntegrable (fun x : ℝ ↦ Real.sin (ω * x) * x ^ α) volume 0 1 := by
  refine ContinuousOn.intervalIntegrable ?_; rw [uIcc_of_le zero_le_one]
  exact (Real.continuous_sin.comp (continuous_const.mul continuous_id)).continuousOn.mul
    (continuousOn_id.rpow_const fun _ _ ↦ .inr hα)

private lemma norm_trig_rpow_le_one {a x α : ℝ} (ha : |a| ≤ 1) (hx : x ∈ Ioc (0 : ℝ) 1)
    (hα : 0 ≤ α) : ‖a * x ^ α‖ ≤ 1 := by
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (Real.rpow_nonneg hx.1.le _)]
  exact (mul_le_mul ha (Real.rpow_le_one hx.1.le hx.2 hα) (Real.rpow_nonneg hx.1.le _)
    zero_le_one).trans_eq (one_mul 1)

private lemma hasDerivAt_specTrig_aux {F F' : ℝ → ℝ → ℝ} (ω : ℝ)
    (hF : ∀ u, IntervalIntegrable (F u) volume 0 1) (hF' : IntervalIntegrable (F' ω) volume 0 1)
    (hb : ∀ x ∈ Ioc (0 : ℝ) 1, ∀ u : ℝ, ‖F' u x‖ ≤ 1)
    (hd : ∀ x ∈ Ioc (0 : ℝ) 1, ∀ u : ℝ, HasDerivAt (F · x) (F' u x) u) :
    HasDerivAt (fun u ↦ ∫ x in (0 : ℝ)..1, F u x) (∫ x in (0 : ℝ)..1, F' ω x) ω := by
  let μ : Measure ℝ := volume.restrict (Ioc 0 1); have : IsFiniteMeasure μ := ⟨by simp [μ]⟩
  simpa only [← intervalIntegral.integral_of_le zero_le_one] using
    (hasDerivAt_integral_of_dominated_loc_of_deriv_le univ_mem
      (.of_forall fun u ↦ (hF u).1.aestronglyMeasurable) (hF ω).1 hF'.1.aestronglyMeasurable
      ((ae_restrict_mem measurableSet_Ioc).mono fun x hx u _ ↦ hb x hx u) (integrable_const 1)
      ((ae_restrict_mem measurableSet_Ioc).mono fun x hx u _ ↦ hd x hx u)).2

/-- Derivative of `specCosInt α` with respect to frequency `ω` for `α > 0`. -/
theorem hasDerivAt_specCosInt {α : ℝ} (hα : 0 < α) (ω : ℝ) :
    HasDerivAt (specCosInt α) (-∫ x in (0 : ℝ)..1, Real.sin (ω * x) * x ^ (α + 1)) ω := by
  have h := hasDerivAt_specTrig_aux (F := fun u x ↦ Real.cos (u * x) * x ^ α)
    (F' := fun u x ↦ -(Real.sin (u * x) * x ^ (α + 1))) ω
    (intervalIntegrable_cos_rpow hα.le) (intervalIntegrable_sin_rpow (by linarith) ω).neg
    (fun x hx u ↦ by
      have h1 := norm_trig_rpow_le_one (Real.abs_sin_le_one (u * x)) hx (by linarith : 0 ≤ α + 1)
      simpa only [Real.norm_eq_abs, abs_neg] using h1)
    (fun x hx u ↦ (((Real.hasDerivAt_cos (u * x)).comp u ((hasDerivAt_id u).mul_const x)).mul_const
      (x ^ α)).congr_deriv (by linear_combination -Real.sin (u * x) * rpow_one_add_mul hx.1.le hα))
  simpa only [specCosInt_def, intervalIntegral.integral_neg] using h

/-- Derivative of `specSinInt α` with respect to frequency `ω` for `α > 0`. -/
theorem hasDerivAt_specSinInt {α : ℝ} (hα : 0 < α) (ω : ℝ) :
    HasDerivAt (specSinInt α) (∫ x in (0 : ℝ)..1, Real.cos (ω * x) * x ^ (α + 1)) ω :=
  hasDerivAt_specTrig_aux (F := fun u x ↦ Real.sin (u * x) * x ^ α)
    (F' := fun u x ↦ Real.cos (u * x) * x ^ (α + 1)) ω
    (intervalIntegrable_sin_rpow hα.le) (intervalIntegrable_cos_rpow (by linarith) ω)
    (fun x hx u ↦ norm_trig_rpow_le_one (Real.abs_cos_le_one (u * x)) hx (by linarith))
    (fun x hx u ↦ (((Real.hasDerivAt_sin (u * x)).comp u ((hasDerivAt_id u).mul_const x)).mul_const
      (x ^ α)).congr_deriv (by linear_combination Real.cos (u * x) * rpow_one_add_mul hx.1.le hα))

private lemma ibp_rpow_trig_aux {α : ℝ} (hα : 0 < α) (v v' : ℝ → ℝ)
    (hv : ContinuousOn v [[(0 : ℝ), 1]]) (hv' : IntervalIntegrable v' volume 0 1)
    (hvv' : ∀ x : ℝ, HasDerivAt v (v' x) x) :
    ∫ x in (0 : ℝ)..1, v' x * x ^ (α + 1) = v 1 - ∫ x in (0 : ℝ)..1, (α + 1) * x ^ α * v x := by
  let u : ℝ → ℝ := fun x ↦ x ^ (α + 1)
  have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDerivAt
    (u := u) (u' := fun x ↦ (α + 1) * x ^ α) (v := v) (v' := v')
    (by rw [uIcc_of_le zero_le_one]; exact continuousOn_id.rpow_const fun _ _ ↦ .inr (by linarith))
    hv (fun x hx ↦ by
      rw [min_eq_left zero_le_one, max_eq_right zero_le_one] at hx
      simpa [u, add_sub_cancel_right] using Real.hasDerivAt_rpow_const (p := α + 1) (.inl hx.1.ne'))
    (fun x _ ↦ hvv' x)
    (ContinuousOn.intervalIntegrable (by
      rw [uIcc_of_le zero_le_one]
      exact continuousOn_const.mul (continuousOn_id.rpow_const fun _ _ ↦ .inr hα.le)))
    hv'
  rw [intervalIntegral.integral_congr fun x _ ↦ show v' x * x ^ (α + 1) = u x * v' x by
      dsimp only [u]; ring, hibp]
  dsimp only [u]; rw [Real.one_rpow, one_mul, Real.zero_rpow (by linarith), zero_mul, sub_zero]

/-- Integration-by-parts formula for `deriv (specSinInt α) ω` (`Remark 6`). -/
theorem deriv_specSinInt {α : ℝ} (hα : 0 < α) {ω : ℝ} (hω : ω ≠ 0) :
    deriv (specSinInt α) ω = Real.sin ω / ω - (α + 1) / ω * specSinInt α ω := by
  rw [(hasDerivAt_specSinInt hα ω).deriv, ibp_rpow_trig_aux hα (fun x ↦ Real.sin (ω * x) / ω)
    (fun x ↦ Real.cos (ω * x)) (by fun_prop)
    ((by fun_prop : Continuous fun x ↦ Real.cos (ω * x)).intervalIntegrable 0 1)
    fun x ↦ (((Real.hasDerivAt_sin (ω * x)).comp x ((hasDerivAt_id x).const_mul ω)).div_const
      ω).congr_deriv (by field_simp [hω])]
  rw [mul_one, specSinInt_apply, ← intervalIntegral.integral_const_mul]
  congr 1; exact intervalIntegral.integral_congr fun x _ ↦ by ring

/-- Integration-by-parts formula for `deriv (specCosInt α) ω` (`Remark 6`). -/
theorem deriv_specCosInt {α : ℝ} (hα : 0 < α) {ω : ℝ} (hω : ω ≠ 0) :
    deriv (specCosInt α) ω = Real.cos ω / ω - (α + 1) / ω * specCosInt α ω := by
  rw [(hasDerivAt_specCosInt hα ω).deriv, ibp_rpow_trig_aux hα (fun x ↦ -Real.cos (ω * x) / ω)
    (fun x ↦ Real.sin (ω * x)) (by fun_prop)
    ((by fun_prop : Continuous fun x ↦ Real.sin (ω * x)).intervalIntegrable 0 1)
    fun x ↦ ((((Real.hasDerivAt_cos (ω * x)).comp x ((hasDerivAt_id x).const_mul ω)).neg).div_const
      ω).congr_deriv (by field_simp [hω])]
  rw [mul_one, show (∫ x in (0 : ℝ)..1, (α + 1) * x ^ α * (-Real.cos (ω * x) / ω)) =
      -((α + 1) / ω * specCosInt α ω) by
    rw [specCosInt_apply, ← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_neg]
    exact intervalIntegral.integral_congr fun x _ ↦ by ring]
  ring

/-! ### 3. Theorem 4 (`thm:spectral_vfbm`), Remark 6, and Theorem 4 Sign Erratum -/

private lemma exp_I_mul_ofReal (ω x : ℝ) :
    Complex.exp (Complex.I * (ω : ℂ) * (x : ℂ)) =
      (Real.cos (ω * x) : ℂ) + Complex.I * (Real.sin (ω * x) : ℂ) := by
  rw [show Complex.I * (ω : ℂ) * (x : ℂ) = ((ω * x : ℝ) : ℂ) * Complex.I by push_cast; ring,
    Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]; ring

private lemma exp_neg_I_mul_ofReal (ω x : ℝ) :
    Complex.exp (-Complex.I * (ω : ℂ) * (x : ℂ)) =
      (Real.cos (ω * x) : ℂ) - Complex.I * (Real.sin (ω * x) : ℂ) := by
  rw [show -Complex.I * (ω : ℂ) * (x : ℂ) = ((-(ω * x) : ℝ) : ℂ) * Complex.I by push_cast; ring,
    Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_neg, Real.sin_neg]
  push_cast; ring

private lemma intervalIntegrable_ofReal {g : ℝ → ℝ} {a b : ℝ}
    (hg : IntervalIntegrable g volume a b) : IntervalIntegrable (fun x ↦ (g x : ℂ)) volume a b :=
  ⟨Complex.ofRealCLM.integrable_comp hg.1, Complex.ofRealCLM.integrable_comp hg.2⟩

private lemma integral_zero_to_one_integral_zero_to_x {φ : ℝ → ℂ} (hφ : Continuous φ) :
    ∫ x in (0 : ℝ)..1, (∫ u in (0 : ℝ)..x, φ u) = ∫ x in (0 : ℝ)..1, ((1 - x : ℝ) : ℂ) * φ x := by
  let Φ : ℝ → ℂ := fun x ↦ ∫ u in (0 : ℝ)..x, φ u; let v : ℝ → ℂ := fun x ↦ (x : ℂ) - 1
  have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDerivAt
    (u := v) (u' := fun _ ↦ (1 : ℂ)) (v := Φ) (v' := φ)
    (Complex.continuous_ofReal.sub continuous_const).continuousOn
    (intervalIntegral.continuous_primitive hφ.intervalIntegrable 0).continuousOn
    (fun x _ ↦ (Complex.ofRealCLM.hasDerivAt (x := x)).sub_const (1 : ℂ) |>.congr_deriv (by simp))
    (fun x _ ↦ intervalIntegral.integral_hasDerivAt_right (hφ.intervalIntegrable 0 x)
      (hφ.stronglyMeasurableAtFilter volume (𝓝 x)) hφ.continuousAt)
    (continuous_const.intervalIntegrable 0 1) (hφ.intervalIntegrable 0 1)
  have hzero : v 1 * Φ 1 - v 0 * Φ 0 = 0 := by simp [v, Φ]
  rw [hzero, zero_sub] at hibp
  rw [show (∫ x in (0 : ℝ)..1, ((1 - x : ℝ) : ℂ) * φ x) = -∫ x in (0 : ℝ)..1, v x * φ x by
    rw [← intervalIntegral.integral_neg]
    exact intervalIntegral.integral_congr fun x _ ↦ by dsimp only [v]; push_cast; ring,
    hibp, neg_neg]
  simp [Φ]

private lemma integral_exp_mul_rpow_zero_one {α : ℝ} (hα : 0 < α) (ω : ℝ) :
    ∫ x in (0 : ℝ)..1, Complex.exp (Complex.I * (ω : ℂ) * (x : ℂ)) * ((x ^ α : ℝ) : ℂ) =
      (specCosInt α ω : ℂ) + Complex.I * (specSinInt α ω : ℂ) := by
  have hc := intervalIntegrable_ofReal (intervalIntegrable_cos_rpow hα.le ω)
  have hs := intervalIntegrable_ofReal (intervalIntegrable_sin_rpow hα.le ω)
  simp_rw [show ∀ x : ℝ, Complex.exp (Complex.I * (ω : ℂ) * (x : ℂ)) * ((x ^ α : ℝ) : ℂ) =
      ((Real.cos (ω * x) * x ^ α : ℝ) : ℂ) + Complex.I * ((Real.sin (ω * x) * x ^ α : ℝ) : ℂ) by
    intro x; rw [exp_I_mul_ofReal]; push_cast; ring]
  rw [intervalIntegral.integral_add hc (hs.const_mul Complex.I),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_ofReal,
    intervalIntegral.integral_ofReal, specCosInt_apply, specSinInt_apply]

private lemma integral_exp_neg_mul_rpow_zero_one {α : ℝ} (hα : 0 < α) (ω : ℝ) :
    ∫ x in (0 : ℝ)..1, Complex.exp ((-Complex.I * (ω : ℂ)) * (x : ℂ)) * ((x ^ α : ℝ) : ℂ) =
      (specCosInt α ω : ℂ) - Complex.I * (specSinInt α ω : ℂ) := by
  have hc := intervalIntegrable_ofReal (intervalIntegrable_cos_rpow hα.le ω)
  have hs := intervalIntegrable_ofReal (intervalIntegrable_sin_rpow hα.le ω)
  simp_rw [show ∀ x : ℝ, Complex.exp ((-Complex.I * (ω : ℂ)) * (x : ℂ)) * ((x ^ α : ℝ) : ℂ) =
      ((Real.cos (ω * x) * x ^ α : ℝ) : ℂ) - Complex.I * ((Real.sin (ω * x) * x ^ α : ℝ) : ℂ) by
    intro x; rw [exp_neg_I_mul_ofReal]; push_cast; ring]
  rw [intervalIntegral.integral_sub hc (hs.const_mul Complex.I),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_ofReal,
    intervalIntegral.integral_ofReal, specCosInt_apply, specSinInt_apply]

private lemma unitSquareKernel_III_eq {α : ℝ} (hα : 0 < α) (ρVal ηVal ω : ℝ) :
    let g : ℝ → ℂ := fun u ↦ Complex.exp (Complex.I * (ω : ℂ) * (u : ℂ)) *
      (((ρVal - ηVal * Real.sign u) * |u| ^ α : ℝ) : ℂ)
    IntervalIntegrable (fun x ↦ ∫ y in (0 : ℝ)..1, g (x - y)) volume 0 1 ∧
      (∀ x ∈ Icc (0 : ℝ) 1, IntervalIntegrable (fun y ↦ g (x - y)) volume 0 1) ∧
      (∫ x in (0 : ℝ)..1, ∫ y in (0 : ℝ)..1, g (x - y)) =
        ((2 * ρVal : ℝ) : ℂ) * ((specCosInt α ω : ℂ) - ((deriv (specSinInt α) ω : ℝ) : ℂ)) -
          2 * Complex.I * (ηVal : ℂ) *
            ((specSinInt α ω : ℂ) + ((deriv (specCosInt α) ω : ℝ) : ℂ)) := by
  let g : ℝ → ℂ := fun u ↦ Complex.exp (Complex.I * (ω : ℂ) * (u : ℂ)) *
    (((ρVal - ηVal * Real.sign u) * |u| ^ α : ℝ) : ℂ)
  let gPlus : ℝ → ℂ := fun u ↦ Complex.exp (Complex.I * (ω : ℂ) * (u : ℂ)) *
    (((ρVal - ηVal) * (max u 0) ^ α : ℝ) : ℂ)
  let gMinus : ℝ → ℂ := fun u ↦ Complex.exp (-Complex.I * (ω : ℂ) * (u : ℂ)) *
    (((ρVal + ηVal) * (max u 0) ^ α : ℝ) : ℂ)
  have hcont_aux (c₁ c₂ : ℝ) : Continuous (fun u : ℝ ↦
      Complex.exp (Complex.I * (c₁ : ℂ) * (u : ℂ)) * ((c₂ * (max u 0) ^ α : ℝ) : ℂ)) :=
    (Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)).mul
      (Complex.continuous_ofReal.comp (continuous_const.mul
        ((continuous_id.max continuous_const).rpow_const fun _ ↦ .inr hα.le)))
  have hgPlus_cont : Continuous gPlus := hcont_aux ω (ρVal - ηVal)
  have hgMinus_cont : Continuous gMinus := by simpa [gMinus] using hcont_aux (-ω) (ρVal + ηVal)
  have hg_nn {u : ℝ} (hu : 0 ≤ u) : g u = gPlus u := by
    rcases eq_or_lt_of_le hu with rfl | hu0
    · simp [g, gPlus, Real.zero_rpow hα.ne']
    · simp [g, gPlus, Real.sign_of_pos hu0, abs_of_pos hu0, max_eq_left hu]
  have hg_neg_nn {u : ℝ} (hu : 0 ≤ u) : g (-u) = gMinus u := by
    rcases eq_or_lt_of_le hu with rfl | hu0
    · simp [g, gMinus, Real.zero_rpow hα.ne']
    · simp [g, gMinus, Real.sign_of_neg (neg_neg_of_pos hu0), abs_of_pos hu0, max_eq_left hu]
  have hsub1 (x : ℝ) (hx : x ∈ Icc (0 : ℝ) 1) : IntervalIntegrable (fun y ↦ g (x - y)) volume 0 x :=
    ContinuousOn.intervalIntegrable (by
      rw [uIcc_of_le hx.1]
      exact (hgPlus_cont.comp (continuous_const.sub continuous_id)).continuousOn.congr
        fun y hy ↦ hg_nn (sub_nonneg.mpr hy.2))
  have hsub2 (x : ℝ) (hx : x ∈ Icc (0 : ℝ) 1) : IntervalIntegrable (fun y ↦ g (x - y)) volume x 1 :=
    ContinuousOn.intervalIntegrable (by
      rw [uIcc_of_le hx.2]
      exact ContinuousOn.congr (f := fun y ↦ gMinus (y - x))
        (hgMinus_cont.comp (continuous_id.sub continuous_const)).continuousOn
        fun y hy ↦ by rw [show x - y = -(y - x) by ring, hg_neg_nn (sub_nonneg.mpr hy.1)])
  have hsplit (x : ℝ) (hx : x ∈ Icc (0 : ℝ) 1) : (∫ y in (0 : ℝ)..1, g (x - y)) =
      (∫ u in (0 : ℝ)..x, gPlus u) + (∫ u in (0 : ℝ)..(1 - x), gMinus u) := by
    rw [← intervalIntegral.integral_add_adjacent_intervals (hsub1 x hx) (hsub2 x hx)]
    have h1 : (∫ y in (0 : ℝ)..x, g (x - y)) = ∫ y in (0 : ℝ)..x, gPlus (x - y) :=
      intervalIntegral.integral_congr fun y hy ↦ by
        rw [uIcc_of_le hx.1] at hy; exact hg_nn (sub_nonneg.mpr hy.2)
    have h2 : (∫ y in x..1, g (x - y)) = ∫ y in x..1, gMinus (y - x) :=
      intervalIntegral.integral_congr fun y hy ↦ by
        rw [uIcc_of_le hx.2] at hy; rw [show x - y = -(y - x) by ring]
        exact hg_neg_nn (sub_nonneg.mpr hy.1)
    rw [h1, h2, intervalIntegral.integral_comp_sub_left gPlus x,
      intervalIntegral.integral_comp_sub_right gMinus x, sub_self, sub_zero]
  have hp1_c : Continuous fun x ↦ ∫ u in (0 : ℝ)..x, gPlus u :=
    intervalIntegral.continuous_primitive (fun _ _ ↦ hgPlus_cont.intervalIntegrable _ _) 0
  have hp2_c : Continuous fun x ↦ ∫ u in (0 : ℝ)..(1 - x), gMinus u :=
    (intervalIntegral.continuous_primitive (fun _ _ ↦ hgMinus_cont.intervalIntegrable _ _) 0).comp
      (continuous_const.sub continuous_id)
  refine ⟨ContinuousOn.intervalIntegrable (by
      rw [uIcc_of_le zero_le_one]; exact (hp1_c.add hp2_c).continuousOn.congr hsplit),
    fun x hx ↦ (hsub1 x hx).trans (hsub2 x hx), ?_⟩
  have hcongr : (∫ x in (0 : ℝ)..1, ∫ y in (0 : ℝ)..1, g (x - y)) =
      (∫ x in (0 : ℝ)..1, ∫ u in (0 : ℝ)..x, gPlus u) +
        (∫ x in (0 : ℝ)..1, ∫ u in (0 : ℝ)..(1 - x), gMinus u) := by
    rw [← intervalIntegral.integral_add (hp1_c.intervalIntegrable 0 1)
      (hp2_c.intervalIntegrable 0 1)]
    exact intervalIntegral.integral_congr fun x hx ↦
      hsplit x (by rwa [uIcc_of_le zero_le_one] at hx)
  have hsub_rev : (∫ x in (0 : ℝ)..1, ∫ u in (0 : ℝ)..(1 - x), gMinus u) =
      ∫ x in (0 : ℝ)..1, ∫ u in (0 : ℝ)..x, gMinus u := by
    simpa using intervalIntegral.integral_comp_sub_left
      (fun t ↦ ∫ u in (0 : ℝ)..t, gMinus u) (1 : ℝ) (a := 0) (b := 1)
  have hcomb : (∫ x in (0 : ℝ)..1, ((1 - x : ℝ) : ℂ) * gPlus x + ((1 - x : ℝ) : ℂ) * gMinus x) =
      ∫ x in (0 : ℝ)..1,
        ((2 * ρVal * (Real.cos (ω * x) * x ^ α - Real.cos (ω * x) * x ^ (α + 1)) : ℝ) : ℂ) -
          Complex.I * ((2 * ηVal * (Real.sin (ω * x) * x ^ α -
            Real.sin (ω * x) * x ^ (α + 1)) : ℝ) : ℂ) := by
    refine intervalIntegral.integral_congr fun x hx ↦ ?_
    have hx' : x ∈ Icc (0 : ℝ) 1 := by rwa [uIcc_of_le zero_le_one] at hx
    dsimp only [gPlus, gMinus]; rw [max_eq_left hx'.1, exp_I_mul_ofReal, exp_neg_I_mul_ofReal]
    have h1 : (1 - x) * x ^ α = x ^ α - x ^ (α + 1) := by linarith [rpow_one_add_mul hx'.1 hα]
    apply Complex.ext <;> simp only [Complex.add_re, Complex.add_im, Complex.sub_re,
      Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im,
      Complex.ofReal_re, Complex.ofReal_im]
    · linear_combination (2 * ρVal * Real.cos (ω * x)) * h1
    · linear_combination -(2 * ηVal * Real.sin (ω * x)) * h1
  have hi1 : IntervalIntegrable (fun x : ℝ ↦ ((1 - x : ℝ) : ℂ) * gPlus x) volume 0 1 :=
    ((Complex.continuous_ofReal.comp (continuous_const.sub continuous_id)).mul
      hgPlus_cont).intervalIntegrable 0 1
  have hi2 : IntervalIntegrable (fun x : ℝ ↦ ((1 - x : ℝ) : ℂ) * gMinus x) volume 0 1 :=
    ((Complex.continuous_ofReal.comp (continuous_const.sub continuous_id)).mul
      hgMinus_cont).intervalIntegrable 0 1
  have hc0 := intervalIntegrable_cos_rpow hα.le ω
  have hc1 := intervalIntegrable_cos_rpow (α := α + 1) (by linarith) ω
  have hs0 := intervalIntegrable_sin_rpow hα.le ω
  have hs1 := intervalIntegrable_sin_rpow (α := α + 1) (by linarith) ω
  rw [hcongr, hsub_rev, integral_zero_to_one_integral_zero_to_x hgPlus_cont,
    integral_zero_to_one_integral_zero_to_x hgMinus_cont, ← intervalIntegral.integral_add hi1 hi2,
    hcomb, intervalIntegral.integral_sub (intervalIntegrable_ofReal ((hc0.sub hc1).const_mul _))
      ((intervalIntegrable_ofReal ((hs0.sub hs1).const_mul _)).const_mul Complex.I),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_ofReal,
    intervalIntegral.integral_ofReal, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_sub hc0 hc1,
    intervalIntegral.integral_sub hs0 hs1, ← specCosInt_apply, ← specSinInt_apply,
    ← (hasDerivAt_specSinInt hα ω).deriv, (hasDerivAt_specCosInt hα ω).deriv]
  push_cast; ring

/-- **Exact unit-square Fourier–kernel double integral (`Theorem 4` core evaluation)** for any
`α > 0`, `ρVal ηVal : ℝ`, and `ω ≠ 0`. -/
theorem unitSquareKernelIntegral_eq {α : ℝ} (hα : 0 < α) (ρVal ηVal : ℝ) {ω : ℝ} (hω : ω ≠ 0) :
    ∫ x in (0 : ℝ)..1, ∫ y in (0 : ℝ)..1,
      Complex.exp (Complex.I * (ω : ℂ) * ((x - y : ℝ) : ℂ)) *
        (((ρVal - ηVal * Real.sign x) * x ^ α + (ρVal - ηVal * Real.sign (-y)) * y ^ α -
          (ρVal - ηVal * Real.sign (x - y)) * |x - y| ^ α : ℝ) : ℂ) =
      ((2 * ρVal * (((1 - Real.cos ω) / ω) * specSinInt α ω -
        (1 - Real.sin ω / ω) * specCosInt α ω + deriv (specSinInt α) ω) : ℝ) : ℂ) +
      Complex.I * ((2 * ηVal * (((1 - Real.cos ω) / ω) * specCosInt α ω +
        (1 - Real.sin ω / ω) * specSinInt α ω + deriv (specCosInt α) ω) : ℝ) : ℂ) := by
  let fI : ℝ → ℝ → ℂ := fun x y ↦ Complex.exp (Complex.I * (ω : ℂ) * ((x - y : ℝ) : ℂ)) *
    (((ρVal - ηVal * Real.sign x) * x ^ α : ℝ) : ℂ)
  let fII : ℝ → ℝ → ℂ := fun x y ↦ Complex.exp (Complex.I * (ω : ℂ) * ((x - y : ℝ) : ℂ)) *
    (((ρVal - ηVal * Real.sign (-y)) * y ^ α : ℝ) : ℂ)
  let fIII : ℝ → ℝ → ℂ := fun x y ↦ Complex.exp (Complex.I * (ω : ℂ) * ((x - y : ℝ) : ℂ)) *
    (((ρVal - ηVal * Real.sign (x - y)) * |x - y| ^ α : ℝ) : ℂ)
  let cI : ℂ := ((ρVal - ηVal : ℝ) : ℂ) * ((Complex.exp (-Complex.I * (ω : ℂ)) - 1) /
    (-Complex.I * (ω : ℂ)))
  let cII : ℂ := ((ρVal + ηVal : ℝ) : ℂ) * ((specCosInt α ω : ℂ) -
    Complex.I * (specSinInt α ω : ℂ))
  have hI_int (x : ℝ) : IntervalIntegrable (fI x) volume 0 1 :=
    ((Complex.continuous_exp.comp (continuous_const.mul
      (Complex.continuous_ofReal.comp (continuous_const.sub continuous_id)))).mul
      continuous_const).intervalIntegrable 0 1
  have hII_int (x : ℝ) : IntervalIntegrable (fII x) volume 0 1 := by
    refine ContinuousOn.intervalIntegrable ?_; rw [uIcc_of_le zero_le_one]
    refine ContinuousOn.congr (f := fun y : ℝ ↦
        Complex.exp (Complex.I * (ω : ℂ) * ((x - y : ℝ) : ℂ)) * (((ρVal + ηVal) * y ^ α : ℝ) : ℂ))
      ((Complex.continuous_exp.comp (continuous_const.mul (Complex.continuous_ofReal.comp
        (continuous_const.sub continuous_id)))).continuousOn.mul
        (Complex.continuous_ofReal.comp_continuousOn (continuousOn_const.mul
          (continuousOn_id.rpow_const fun _ _ ↦ .inr hα.le)))) fun y hy ↦ ?_
    rcases eq_or_lt_of_le hy.1 with rfl | hy0
    · simp [fII, Real.zero_rpow hα.ne']
    · simp [fII, Real.sign_of_neg (neg_neg_of_pos hy0)]
  obtain ⟨hIII_outer, hIII_int, hIII_val⟩ := unitSquareKernel_III_eq hα ρVal ηVal ω
  have hI_in (x : ℝ) (hx : x ∈ Icc (0 : ℝ) 1) : (∫ y in (0 : ℝ)..1, fI x y) =
      cI * (Complex.exp (Complex.I * (ω : ℂ) * (x : ℂ)) * ((x ^ α : ℝ) : ℂ)) := by
    simp_rw [show ∀ y : ℝ, fI x y = (Complex.exp (Complex.I * (ω : ℂ) * (x : ℂ)) *
          (((ρVal - ηVal * Real.sign x) * x ^ α : ℝ) : ℂ)) *
        Complex.exp ((-Complex.I * (ω : ℂ)) * (y : ℂ)) by
      intro y; dsimp only [fI]; rw [exp_I_mul_sub]; ring, intervalIntegral.integral_const_mul,
      integral_exp_mul_complex (a := (0 : ℝ)) (b := 1)
        (mul_ne_zero (neg_ne_zero.mpr Complex.I_ne_zero) (Complex.ofReal_ne_zero.mpr hω))]
    rcases eq_or_lt_of_le hx.1 with rfl | hx0
    · simp [Real.zero_rpow hα.ne']
    · simp only [cI, Real.sign_of_pos hx0, mul_one, Complex.ofReal_one, Complex.ofReal_zero,
        mul_zero, Complex.exp_zero]; push_cast; ring
  have hI_outer : IntervalIntegrable (fun x ↦ ∫ y in (0 : ℝ)..1, fI x y) volume 0 1 := by
    refine ContinuousOn.intervalIntegrable ?_; rw [uIcc_of_le zero_le_one]
    exact (continuousOn_const.mul ((Complex.continuous_exp.comp
      (continuous_const.mul Complex.continuous_ofReal)).continuousOn.mul
      (Complex.continuous_ofReal.comp_continuousOn
        (continuousOn_id.rpow_const fun _ _ ↦ .inr hα.le)))).congr hI_in
  have hI_val : (∫ x in (0 : ℝ)..1, ∫ y in (0 : ℝ)..1, fI x y) =
      cI * ((specCosInt α ω : ℂ) + Complex.I * (specSinInt α ω : ℂ)) := by
    rw [intervalIntegral.integral_congr fun x hx ↦ hI_in x (by rwa [uIcc_of_le zero_le_one] at hx),
      intervalIntegral.integral_const_mul, integral_exp_mul_rpow_zero_one hα]
  have hII_in (x : ℝ) :
      (∫ y in (0 : ℝ)..1, fII x y) = Complex.exp (Complex.I * (ω : ℂ) * (x : ℂ)) * cII := by
    have hpt (y : ℝ) (hy : y ∈ Icc (0 : ℝ) 1) : fII x y =
        (Complex.exp (Complex.I * (ω : ℂ) * (x : ℂ)) * ((ρVal + ηVal : ℝ) : ℂ)) *
          (Complex.exp ((-Complex.I * (ω : ℂ)) * (y : ℂ)) * ((y ^ α : ℝ) : ℂ)) := by
      dsimp only [fII]; rw [exp_I_mul_sub]
      rcases eq_or_lt_of_le hy.1 with rfl | hy0
      · simp [Real.zero_rpow hα.ne']
      · simp only [Real.sign_of_neg (neg_neg_of_pos hy0)]; push_cast; ring
    rw [intervalIntegral.integral_congr fun y hy ↦ hpt y (by rwa [uIcc_of_le zero_le_one] at hy),
      intervalIntegral.integral_const_mul, integral_exp_neg_mul_rpow_zero_one hα ω]
    dsimp only [cII]; ring
  have hII_outer : IntervalIntegrable (fun x ↦ ∫ y in (0 : ℝ)..1, fII x y) volume 0 1 := by
    rw [show (fun x ↦ ∫ y in (0 : ℝ)..1, fII x y) = fun x : ℝ ↦
        Complex.exp (Complex.I * (ω : ℂ) * (x : ℂ)) * cII from funext hII_in]
    exact ((Complex.continuous_exp.comp
      (continuous_const.mul Complex.continuous_ofReal)).mul continuous_const).intervalIntegrable 0 1
  have hII_val : (∫ x in (0 : ℝ)..1, ∫ y in (0 : ℝ)..1, fII x y) =
      ((Complex.exp (Complex.I * (ω : ℂ)) - 1) / (Complex.I * (ω : ℂ))) * cII := by
    simp_rw [hII_in, intervalIntegral.integral_mul_const]; congr 1
    simpa using integral_exp_mul_complex (a := (0 : ℝ)) (b := 1)
      (mul_ne_zero Complex.I_ne_zero (Complex.ofReal_ne_zero.mpr hω))
  simp_rw [show ∀ x y : ℝ, Complex.exp (Complex.I * (ω : ℂ) * ((x - y : ℝ) : ℂ)) *
      (((ρVal - ηVal * Real.sign x) * x ^ α + (ρVal - ηVal * Real.sign (-y)) * y ^ α -
        (ρVal - ηVal * Real.sign (x - y)) * |x - y| ^ α : ℝ) : ℂ) =
      fI x y + fII x y - fIII x y by intro x y; dsimp only [fI, fII, fIII]; push_cast; ring]
  rw [intervalIntegral.integral_congr (g := fun x ↦ (∫ y in (0 : ℝ)..1, fI x y) +
      (∫ y in (0 : ℝ)..1, fII x y) - (∫ y in (0 : ℝ)..1, fIII x y)) fun x hx ↦ by
      have hx' : x ∈ Icc (0 : ℝ) 1 := by rwa [uIcc_of_le zero_le_one] at hx
      rw [intervalIntegral.integral_sub ((hI_int x).add (hII_int x)) (hIII_int x hx'),
        intervalIntegral.integral_add (hI_int x) (hII_int x)],
    intervalIntegral.integral_sub (hI_outer.add hII_outer) hIII_outer,
    intervalIntegral.integral_add hI_outer hII_outer, hI_val, hII_val, hIII_val]
  dsimp only [cI, cII]
  rw [show Complex.exp (Complex.I * (ω : ℂ)) = (Real.cos ω : ℂ) + Complex.I * (Real.sin ω : ℂ) by
      simpa using exp_I_mul_ofReal ω 1,
    show Complex.exp (-Complex.I * (ω : ℂ)) = (Real.cos ω : ℂ) - Complex.I * (Real.sin ω : ℂ) by
      simpa using exp_neg_I_mul_ofReal ω 1]
  apply Complex.ext <;> simp only [Complex.add_re, Complex.add_im, Complex.sub_re,
    Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.div_re, Complex.div_im,
    Complex.neg_re, Complex.neg_im, Complex.I_re, Complex.I_im, Complex.ofReal_re,
    Complex.ofReal_im, Complex.one_re, Complex.one_im, Complex.re_ofNat, Complex.im_ofNat,
    Complex.normSq_apply] <;> field_simp [hω] <;> ring

/-- **Theorem 4 (`thm:spectral_vfbm`) & Remark 6 (Causal case)**: exact trajectory ensemble-averaged
PSD in both derivative form (with the corrected imaginary sign `+(1 - sin ω̃/ω̃) S + C'`) and
derivative-free integration-by-parts form (`Remark 6`). -/
theorem integral_trajPSD_causal_eq {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    {B₁ B₂ : ℝ → Ω → ℝ} (hB₁ : IsTwoSidedFBM (1 / 2) B₁ P) (hB₂ : IsTwoSidedFBM (1 / 2) B₂ P)
    (hind : IndepFun (fun ω s ↦ B₁ s ω) (fun ω s ↦ B₂ s ω) P)
    {H₁ H₂ : ℝ} (hH₁ : H₁ ∈ Ioo (0 : ℝ) 1) (hH₂ : H₂ ∈ Ioo (0 : ℝ) 1)
    (σ₁ σ₂ : ℝ) {ρ : ℝ} (hρ : ρ ∈ Icc (-1 : ℝ) 1) {Z : Fin 2 → ℝ → Ω → ℝ}
    (hcont : ∀ j ω, Continuous (Z j · ω))
    (hmod : ∀ j t, Z j t =ᵐ[P] causal2DFbmL2 hB₁ hB₂ hH₁ hH₂ σ₁ σ₂ ρ j t) (j k : Fin 2)
    (hsum : (if j = 0 then H₁ else H₂) + (if k = 0 then H₁ else H₂) ≠ 1 ∨ j = k)
    {f T : ℝ} (hT : 0 < T) (hf : f ≠ 0) :
    let Hj := if j = 0 then H₁ else H₂; let Hk := if k = 0 then H₁ else H₂
    let σj := if j = 0 then σ₁ else σ₂; let σk := if k = 0 then σ₁ else σ₂
    let ρjk := rhoCausalMat H₁ H₂ ρ j k; let ηjk := etaCausalMat H₁ H₂ ρ j k
    let α := Hj + Hk; let ωtilde := f * T
    (∫ ω, trajPSD Z j k f T ω ∂P =
      ((T ^ (α + 1) * σj * σk * ρjk * (((1 - Real.cos ωtilde) / ωtilde) * specSinInt α ωtilde -
        (1 - Real.sin ωtilde / ωtilde) * specCosInt α ωtilde +
        deriv (specSinInt α) ωtilde) : ℝ) : ℂ) +
      Complex.I * ((T ^ (α + 1) * σj * σk * ηjk *
        (((1 - Real.cos ωtilde) / ωtilde) * specCosInt α ωtilde +
          (1 - Real.sin ωtilde / ωtilde) * specSinInt α ωtilde +
          deriv (specCosInt α) ωtilde) : ℝ) : ℂ)) ∧
    (∫ ω, trajPSD Z j k f T ω ∂P =
      ((T ^ (α + 1) * σj * σk * ρjk *
        (((1 - Real.cos ωtilde - (α + 1)) / ωtilde) * specSinInt α ωtilde -
          (1 - Real.sin ωtilde / ωtilde) * specCosInt α ωtilde +
          Real.sin ωtilde / ωtilde) : ℝ) : ℂ) +
      Complex.I * ((T ^ (α + 1) * σj * σk * ηjk *
        (((1 - Real.cos ωtilde - (α + 1)) / ωtilde) * specCosInt α ωtilde +
          (1 - Real.sin ωtilde / ωtilde) * specSinInt α ωtilde +
          Real.cos ωtilde / ωtilde) : ℝ) : ℂ)) := by
  have hα := hurst_sum_pos hH₁.1 hH₂.1 j k
  have hcond : (if j = 0 then H₁ else H₂) + (if k = 0 then H₁ else H₂) ≠ 1 ∨
      etaCausalMat H₁ H₂ ρ j k = 0 :=
    hsum.imp_right fun hjk ↦ by subst hjk; simp [etaCausalMat_diag]
  have hω : f * T ≠ 0 := mul_ne_zero hf hT.ne'
  have hbase := integral_trajPSD_causal_eq_unitSquare hB₁ hB₂ hind hH₁ hH₂ σ₁ σ₂ hρ hcont hmod
    j k hsum (f := f) hT
  dsimp only at hbase ⊢; simp_rw [wParam_eq_sub_sign hcond] at hbase
  rw [unitSquareKernelIntegral_eq hα _ _ hω] at hbase
  refine ⟨by rw [hbase]; push_cast; ring, ?_⟩
  rw [hbase, deriv_specSinInt hα hω, deriv_specCosInt hα hω]; push_cast; field_simp [hω]; ring

/-- **Theorem 4 (`thm:spectral_vfbm`) & Remark 6 (Well-balanced case)**: exact trajectory
ensemble-averaged PSD across all `H₁, H₂ ∈ (0, 1)`, with vanishing imaginary part (`η_{jk} = 0`). -/
theorem integral_trajPSD_wb_eq {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    {B₁ B₂ : ℝ → Ω → ℝ} (hB₁ : IsTwoSidedFBM (1 / 2) B₁ P) (hB₂ : IsTwoSidedFBM (1 / 2) B₂ P)
    (hind : IndepFun (fun ω s ↦ B₁ s ω) (fun ω s ↦ B₂ s ω) P)
    {H₁ H₂ : ℝ} (hH₁ : H₁ ∈ Ioo (0 : ℝ) 1) (hH₂ : H₂ ∈ Ioo (0 : ℝ) 1)
    (σ₁ σ₂ : ℝ) {ρ : ℝ} (hρ : ρ ∈ Icc (-1 : ℝ) 1) {Z : Fin 2 → ℝ → Ω → ℝ}
    (hcont : ∀ j ω, Continuous (Z j · ω))
    (hmod : ∀ j t, Z j t =ᵐ[P] wb2DFbmL2 hB₁ hB₂ hH₁ hH₂ σ₁ σ₂ ρ j t)
    (j k : Fin 2) {f T : ℝ} (hT : 0 < T) (hf : f ≠ 0) :
    let Hj := if j = 0 then H₁ else H₂; let Hk := if k = 0 then H₁ else H₂
    let σj := if j = 0 then σ₁ else σ₂; let σk := if k = 0 then σ₁ else σ₂
    let ρjk := rhoWBMat H₁ H₂ ρ j k; let α := Hj + Hk; let ωtilde := f * T
    (∫ ω, trajPSD Z j k f T ω ∂P =
      ((T ^ (α + 1) * σj * σk * ρjk * (((1 - Real.cos ωtilde) / ωtilde) * specSinInt α ωtilde -
        (1 - Real.sin ωtilde / ωtilde) * specCosInt α ωtilde +
        deriv (specSinInt α) ωtilde) : ℝ) : ℂ)) ∧
    (∫ ω, trajPSD Z j k f T ω ∂P =
      ((T ^ (α + 1) * σj * σk * ρjk *
        (((1 - Real.cos ωtilde - (α + 1)) / ωtilde) * specSinInt α ωtilde -
          (1 - Real.sin ωtilde / ωtilde) * specCosInt α ωtilde +
          Real.sin ωtilde / ωtilde) : ℝ) : ℂ)) := by
  have hα := hurst_sum_pos hH₁.1 hH₂.1 j k
  have hω : f * T ≠ 0 := mul_ne_zero hf hT.ne'
  have hbase := integral_trajPSD_wb_eq_unitSquare hB₁ hB₂ hind hH₁ hH₂ σ₁ σ₂ hρ hcont hmod j k
    (f := f) hT
  dsimp only at hbase ⊢; simp_rw [wParam_eq_sub_sign (.inr rfl)] at hbase
  rw [unitSquareKernelIntegral_eq hα _ 0 hω] at hbase
  refine ⟨by rw [hbase]; push_cast; ring, ?_⟩
  rw [hbase, deriv_specSinInt hα hω]; push_cast; field_simp [hω]; ring

/-- **Erratum 8 (`thm:spectral_vfbm` & `Remark 6` imaginary-part sign discrepancy)**: at
`H₁ = 1/4`, `H₂ = 1/2`, `σ₁ = σ₂ = 1`, `ρ = 1`, `T = 1`, `f = π`, the true imaginary part of
`∫ ω, trajPSD Z 0 1 π 1 ω ∂P` strictly disagrees with both Eq. (29) and Eq. (31). -/
theorem erratum_thm_spectral_vfbm_im_sign :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (Z : Fin 2 → ℝ → Ω → ℝ),
      let hH₁ : (1 / 4 : ℝ) ∈ Ioo (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
      let hH₂ : (1 / 2 : ℝ) ∈ Ioo (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
      let α : ℝ := 1 / 4 + 1 / 2; let ηc : ℝ := eta12Causal (1 / 4) (1 / 2) 1
      (∃ (B₁ B₂ : ℝ → Ω → ℝ) (hB₁ : IsTwoSidedFBM (1 / 2) B₁ P)
          (hB₂ : IsTwoSidedFBM (1 / 2) B₂ P),
          IndepFun (fun ω s ↦ B₁ s ω) (fun ω s ↦ B₂ s ω) P ∧
          (∀ j ω, Continuous (Z j · ω)) ∧
          ∀ j t, Z j t =ᵐ[P] causal2DFbmL2 hB₁ hB₂ hH₁ hH₂ 1 1 1 j t) ∧
      (∫ ω, trajPSD Z 0 1 Real.pi 1 ω ∂P).im ≠
        ηc * (((1 - Real.cos Real.pi) / Real.pi) * specCosInt α Real.pi -
          (1 + Real.sin Real.pi / Real.pi) * specSinInt α Real.pi -
          deriv (specCosInt α) Real.pi) ∧
      (∫ ω, trajPSD Z 0 1 Real.pi 1 ω ∂P).im ≠
        ηc * (((1 - Real.cos Real.pi + α + 1) / Real.pi) * specCosInt α Real.pi -
          (1 + Real.sin Real.pi / Real.pi) * specSinInt α Real.pi -
          Real.cos Real.pi / Real.pi) := by
  obtain ⟨Ω, mΩ, P, hP, B₁, B₂, hB₁, hB₂, hind⟩ := exists_indep_twoSidedFBM_half
  have hH₁ : (1 / 4 : ℝ) ∈ Ioo (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have hH₂ : (1 / 2 : ℝ) ∈ Ioo (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have hρ1 : (1 : ℝ) ∈ Icc (-1 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  obtain ⟨Z, hcont, hmod, _, _, _⟩ := exists_continuous_causal2DFbm hB₁ hB₂ hind hH₁ hH₂ 1 1 hρ1
  have hthm := integral_trajPSD_causal_eq hB₁ hB₂ hind hH₁ hH₂ 1 1 hρ1 hcont hmod 0 1
    (.inl (by norm_num)) zero_lt_one Real.pi_ne_zero
  let α : ℝ := 1 / 4 + 1 / 2; let ηc : ℝ := eta12Causal (1 / 4) (1 / 2) 1
  have him1 : (∫ ω, trajPSD Z 0 1 Real.pi 1 ω ∂P).im = ηc * (((1 - Real.cos Real.pi) / Real.pi) *
      specCosInt α Real.pi + (1 - Real.sin Real.pi / Real.pi) * specSinInt α Real.pi +
      deriv (specCosInt α) Real.pi) := by rw [hthm.1]; simp [ηc, α, etaCausalMat_zero_one]
  have him2 : (∫ ω, trajPSD Z 0 1 Real.pi 1 ω ∂P).im =
      ηc * (((1 - Real.cos Real.pi - (α + 1)) / Real.pi) * specCosInt α Real.pi +
        (1 - Real.sin Real.pi / Real.pi) * specSinInt α Real.pi + Real.cos Real.pi / Real.pi) := by
    rw [hthm.2]; simp [ηc, α, etaCausalMat_zero_one]
  have hpos : 0 < specSinInt α Real.pi + deriv (specCosInt α) Real.pi := by
    have hα : 0 < α := by norm_num [α]
    rw [(hasDerivAt_specCosInt hα Real.pi).deriv, specSinInt_apply, ← sub_eq_add_neg,
      ← intervalIntegral.integral_sub (intervalIntegrable_sin_rpow hα.le Real.pi)
        (intervalIntegrable_sin_rpow (by linarith) Real.pi),
      intervalIntegral.integral_congr fun x hx ↦ show Real.sin (Real.pi * x) * x ^ α -
          Real.sin (Real.pi * x) * x ^ (α + 1) =
          Real.sin (Real.pi * x) * x ^ α * (1 - x) by
        rw [uIcc_of_le zero_le_one] at hx; rw [← rpow_one_add_mul hx.1 hα]; ring]
    refine intervalIntegral.integral_pos zero_lt_one ?_ ?_ ⟨1 / 2, ⟨by norm_num, by norm_num⟩, ?_⟩
    · exact ((Real.continuous_sin.comp (continuous_const.mul continuous_id)).continuousOn.mul
        (continuousOn_id.rpow_const fun _ _ ↦ .inr hα.le)).mul
        (continuousOn_const.sub continuousOn_id)
    · exact fun x hx ↦ mul_nonneg (mul_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi
        (mul_nonneg Real.pi_pos.le hx.1.le) (by nlinarith [Real.pi_pos, hx.2]))
        (Real.rpow_nonneg hx.1.le _)) (sub_nonneg.mpr hx.2)
    · exact mul_pos (mul_pos (Real.sin_pos_of_pos_of_lt_pi (by positivity)
        (by nlinarith [Real.pi_pos])) (Real.rpow_pos_of_pos (by norm_num) _)) (by norm_num)
  have hdiff_ne : 2 * ηc * (specSinInt α Real.pi + deriv (specCosInt α) Real.pi) ≠ 0 :=
    mul_ne_zero (mul_ne_zero two_ne_zero ((eta12Causal_ne_zero_iff hH₁ hH₂ 1).mpr
      ⟨one_ne_zero, by norm_num⟩)) hpos.ne'
  refine ⟨Ω, mΩ, P, hP, Z, ⟨B₁, B₂, hB₁, hB₂, hind, hcont, hmod⟩, ?_, ?_⟩
  · rw [him1]; intro heq; apply hdiff_ne; linear_combination heq
  · rw [him2]; intro heq; apply hdiff_ne
    rw [deriv_specCosInt (by norm_num) Real.pi_ne_zero]; linear_combination heq

end Papers.arxiv_2509_07537
