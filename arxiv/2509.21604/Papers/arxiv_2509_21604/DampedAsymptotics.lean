module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexey Elokhin, "Asymptotics for a class of
   singular integrals of quotients with highly degenerate denominators", arXiv:2509.21604 (v1),
   https://arxiv.org/abs/2509.21604. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2509_21604/README.md.
-/

public import Papers.arxiv_2509_21604.DampedChartBounds
public import Papers.arxiv_2509_21604.MainAsymptotics

import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import TauCeti.Geometry.Manifold.PartitionOfUnity.Compact
import TauCeti.Geometry.Manifold.Riemannian.VolumeDensity.Isometry

/-!
# Global Asymptotics for `I^A_\nu` (`Section 1.1`)

Local chart and global manifold asymptotic bounds for the first singular integral `I^A_\nu` with
positive variable damping `\Gamma_A` from Alexey Elokhin, *Asymptotics for a class of singular
integrals of quotients with highly degenerate denominators* (`arXiv:2509.21604v1`), Section 1.1:

* `Papers.arxiv_2509_21604.localChart_damped_noncritical_asymptotic_bound`: local chart bound for
  `I^{A,\mathrm{loc}}_\nu` on a chart free of critical zeros.
* `Papers.arxiv_2509_21604.localChart_damped_critical_asymptotic_bound`: local chart bound for
  `I^{A,\mathrm{loc}}_\nu` around an isolated critical zero at `0` with `4q \leq d`.
* `Papers.arxiv_2509_21604.singularIntegralA_asymptotic`: global asymptotic approximation
  `I^A_\nu(F, \Omega, \Gamma_A) = \nu^{-1} I_0(F / \Gamma_A, \Omega) + O(\chi_{d, 4q}(\nu))`.
* `Papers.arxiv_2509_21604.asymptoticIntegral_div_fun_eq`: equality of `I_0(F / \Gamma_A^2,
  \Omega / \Gamma_A)` and `I_0(F / \Gamma_A, \Omega)` for positive `C^5` damping `\Gamma_A`.
-/

public section

open Bundle Filter MeasureTheory Metric Module Riemannian.Tensor Set TauCeti
open scoped ContDiff ENNReal InnerProductSpace Manifold Matrix NNReal Topology

noncomputable section

namespace Papers.arxiv_2509_21604

section DampedPrivateHelpers

private lemma abs_sum5_le {a b c d e : ℝ} :
    |a + b + c + d + e| ≤ |a| + |b| + |c| + |d| + |e| :=
  (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans
    (add_le_add (abs_add_le a b) le_rfl)) le_rfl)) le_rfl)

private lemma exists_pos_min_on_compact {α : Type*} [TopologicalSpace α] {f : α → ℝ}
    (hf : Continuous f) {S : Set α} (hS : IsCompact S) (hpos : ∀ x ∈ S, 0 < f x) :
    ∃ c > 0, ∀ x ∈ S, c ≤ f x := by
  rcases S.eq_empty_or_nonempty with rfl | hne
  · exact ⟨1, zero_lt_one, fun _ h ↦ h.elim⟩
  · obtain ⟨x, hx, hmin⟩ := hS.exists_isMinOn hne hf.continuousOn
    exact ⟨f x, hpos x hx, fun _ hy ↦ hmin hy⟩

private lemma abs_setIntegral_le_setIntegral_of_subset {α : Type*} [MeasurableSpace α]
    {μ : Measure α} {A B : Set α} (hA : MeasurableSet A) (hAB : A ⊆ B) {g h : α → ℝ}
    (hg : IntegrableOn g A μ) (hh : IntegrableOn h B μ) (hh_nn : ∀ x, 0 ≤ h x)
    (hgh : ∀ x ∈ A, |g x| ≤ h x) : |∫ x in A, g x ∂μ| ≤ ∫ x in B, h x ∂μ :=
  abs_integral_le_integral_abs.trans ((setIntegral_mono_on hg.abs (hh.mono_set hAB) hA hgh).trans
    (setIntegral_mono_set hh (ae_of_all _ hh_nn) hAB.eventuallySubset))

private lemma integrableOn_const_mul_of_lintegral {α : Type*} [MeasurableSpace α]
    {μ : Measure α} {B : Set α} {φ : α → ℝ} (hφm : Measurable φ) (hφ_nn : ∀ y, 0 ≤ φ y)
    {c R : ℝ} (hc : 0 ≤ c) (hlin : ∫⁻ y in B, ENNReal.ofReal (φ y) ∂μ ≤ ENNReal.ofReal R) :
    IntegrableOn (fun y ↦ c * φ y) B μ := by
  refine ⟨(measurable_const.mul hφm).aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_ofReal (ae_of_all _ fun y ↦ mul_nonneg hc (hφ_nn y))]
  simp_rw [ENNReal.ofReal_mul hc]; rw [lintegral_const_mul _ hφm.ennreal_ofReal]
  exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left hlin bot_le)
    (ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top)

private lemma setIntegral_const_mul_le_of_lintegral {α : Type*} [MeasurableSpace α]
    {μ : Measure α} {B : Set α} {φ : α → ℝ} (hφm : Measurable φ) (hφ_nn : ∀ y, 0 ≤ φ y)
    {c R : ℝ} (hc : 0 ≤ c) (hR : 0 ≤ R)
    (hlin : ∫⁻ y in B, ENNReal.ofReal (φ y) ∂μ ≤ ENNReal.ofReal R) :
    ∫ y in B, c * φ y ∂μ ≤ c * R := by
  have hto := ENNReal.toReal_mono ENNReal.ofReal_ne_top hlin; rw [ENNReal.toReal_ofReal hR] at hto
  rw [integral_const_mul, integral_eq_lintegral_of_nonneg_ae (ae_of_all _ hφ_nn)
    hφm.aestronglyMeasurable]
  exact mul_le_mul_of_nonneg_left hto hc

private lemma abs_setIntegral_le_mul_of_lintegral {α : Type*} [MeasurableSpace α]
    {μ : Measure α} {A B : Set α} (hA : MeasurableSet A) (hAB : A ⊆ B) {g φ : α → ℝ}
    (hg : IntegrableOn g A μ) (hφm : Measurable φ) (hφ_nn : ∀ y, 0 ≤ φ y)
    {c R : ℝ} (hc : 0 ≤ c) (hR : 0 ≤ R) (hgh : ∀ x ∈ A, |g x| ≤ c * φ x)
    (hlin : ∫⁻ y in B, ENNReal.ofReal (φ y) ∂μ ≤ ENNReal.ofReal R) :
    |∫ x in A, g x ∂μ| ≤ c * R :=
  (abs_setIntegral_le_setIntegral_of_subset hA hAB hg
    (integrableOn_const_mul_of_lintegral hφm hφ_nn hc hlin)
    (fun y ↦ mul_nonneg hc (hφ_nn y)) hgh).trans
    (setIntegral_const_mul_le_of_lintegral hφm hφ_nn hc hR hlin)

private lemma continuous_of_abs_sub_le_mul_norm {E : Type*} [SeminormedAddCommGroup E]
    {Γ : E → ℝ} {L : ℝ} (hL : 0 ≤ L) (hΓ : ∀ y₁ y₂, |Γ y₁ - Γ y₂| ≤ L * ‖y₁ - y₂‖) :
    Continuous Γ :=
  Metric.continuous_iff.mpr fun x ε hε ↦ ⟨ε / (L + 1), div_pos hε (by linarith), fun y hy ↦ by
    have h1 : |Γ y - Γ x| ≤ L * dist y x := by rw [dist_eq_norm]; exact hΓ y x
    rw [Real.dist_eq]; nlinarith [mul_le_mul_of_nonneg_left hy.le hL,
      div_mul_cancel₀ ε (by linarith : L + 1 ≠ 0), div_pos hε (by linarith : 0 < L + 1)]⟩

private lemma closedBall_inter_closure_thickening_subset {d : ℕ}
    {A U : Set (EuclideanSpace ℝ (Fin d))} {r : ℝ} (hr : 0 < r) (hsub : Metric.thickening r A ⊆ U) :
    Metric.closedBall 0 1 ∩ closure (Metric.thickening (r / 2) A) ⊆ U := fun _ hx ↦ hsub <| by
  obtain ⟨z, hz, hxz⟩ := Metric.mem_closure_iff.mp hx.2 (r / 2) (half_pos hr)
  obtain ⟨w, hw, hzw⟩ := Metric.mem_thickening_iff.mp hz
  exact Metric.mem_thickening_iff.mpr ⟨w, hw, lt_of_le_of_lt (dist_triangle _ z w) (by linarith)⟩

private lemma isLocallyFiniteMeasure_euclideanHypersurface
    {d : ℕ} {D : Set (EuclideanSpace ℝ (Fin d))} (hD_open : IsOpen D)
    {Ω : EuclideanSpace ℝ (Fin d) → ℝ} (hΩ : ContDiff ℝ 5 Ω) :
    let _ := euclideanHypersurfaceChartedSpace hD_open hΩ
    let _ : MeasurableSpace (regularZeroEuclidean D Ω) := borel _
    IsLocallyFiniteMeasure (euclideanHypersurfaceMeasure hD_open hΩ) := by
  let _ := euclideanHypersurfaceChartedSpace hD_open hΩ
  have _ : IsManifold 𝓘(ℝ, Fin (d - 1) → ℝ) 1 (regularZeroEuclidean D Ω) :=
    (isManifold_regularZeroEuclidean hD_open hΩ).of_le (by norm_cast)
  let _ : MeasurableSpace (regularZeroEuclidean D Ω) := borel _
  have _ : BorelSpace (regularZeroEuclidean D Ω) := ⟨rfl⟩
  let _ : RiemannianBundle (fun y : regularZeroEuclidean D Ω ↦
      TangentSpace 𝓘(ℝ, Fin (d - 1) → ℝ) y) :=
    ⟨(euclideanHypersurfaceMetric hD_open hΩ).toRiemannianMetric⟩
  have _ : IsContinuousRiemannianBundle (Fin (d - 1) → ℝ)
      (fun y : regularZeroEuclidean D Ω ↦ TangentSpace 𝓘(ℝ, Fin (d - 1) → ℝ) y) :=
    ((Bundle.instIsContMDiffRiemannianBundle (euclideanHypersurfaceMetric hD_open hΩ)).of_le
      zero_le_two).toIsContinuousRiemannianBundle
  rw [euclideanHypersurfaceMeasure_eq_riemannianVolume hD_open hΩ]
  exact TauCeti.isLocallyFiniteMeasure_riemannianVolume

private lemma exists_fderiv_bounds_of_compact_tsupport {d : ℕ}
    {D : Set (EuclideanSpace ℝ (Fin d))} (hD_bdd : Bornology.IsBounded D)
    {F_g : EuclideanSpace ℝ (Fin d) → ℝ} (hFg : ContDiff ℝ 2 F_g) (hsupp : tsupport F_g ⊆ D) :
    ∃ B : ℝ, ∀ z, ‖F_g z‖ ≤ B ∧ ‖fderiv ℝ F_g z‖ ≤ B ∧ ‖fderiv ℝ (fderiv ℝ F_g) z‖ ≤ B := by
  have hcs0 : HasCompactSupport F_g := hD_bdd.isCompact_closure.of_isClosed_subset
    (isClosed_tsupport F_g) (hsupp.trans subset_closure)
  obtain ⟨B₀, hB₀⟩ := hcs0.exists_bound_of_continuous hFg.continuous
  have hcs1 := hcs0.fderiv ℝ
  have hfd1 := hFg.fderiv_right (by norm_cast : (1 : WithTop ℕ∞) + 1 ≤ 2)
  obtain ⟨B₁, hB₁⟩ := hcs1.exists_bound_of_continuous hfd1.continuous
  obtain ⟨B₂, hB₂⟩ := (hcs1.fderiv ℝ).exists_bound_of_continuous
    (hfd1.fderiv_right (by norm_cast : (0 : WithTop ℕ∞) + 1 ≤ 1)).continuous
  exact ⟨max B₀ (max B₁ B₂), fun z ↦ ⟨(hB₀ z).trans (le_max_left _ _),
    (hB₁ z).trans ((le_max_left _ _).trans (le_max_right _ _)),
    (hB₂ z).trans ((le_max_right _ _).trans (le_max_right _ _))⟩⟩

private lemma add_mul_chiFactor_le_div_log_two {d : ℕ} {q ν A B : ℝ}
    (hν0 : 0 < ν) (hν_half : ν ≤ 1 / 2) (hA : 0 ≤ A) (hB : 0 ≤ B) :
    A + B * chiFactor (d : ℝ) (4 * q) ν ≤
      ((A + B + 1) / Real.log 2) * chiFactor (d : ℝ) (4 * q) ν := by
  have hlog_le1 : Real.log 2 ≤ 1 := by
    rw [Real.log_le_iff_le_exp zero_lt_two]; linarith [Real.add_one_le_exp (1 : ℝ)]
  rw [div_mul_eq_mul_div, le_div_iff₀ (Real.log_pos one_lt_two)]
  nlinarith [mul_le_mul_of_nonneg_left (log_two_le_chiFactor hν0 hν_half (d : ℝ) (4 * q)) hA,
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hlog_le1
      (chiFactor_nonneg (d : ℝ) (4 * q) ν)) hB,
    chiFactor_nonneg (d : ℝ) (4 * q) ν]

private lemma continuous_dampedIntegrand {d : ℕ} {Ω F_g Γ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hΩ : Continuous Ω) (hFg : Continuous F_g) (hΓ : Continuous Γ) {γ_min ν : ℝ}
    (hγ_min : 0 < γ_min) (hΓ_lo : ∀ z, γ_min ≤ Γ z) (hν : 0 < ν) :
    Continuous (fun x ↦ F_g x / (Ω x ^ 2 + ν ^ 2 * Γ x ^ 2)) :=
  hFg.div ((hΩ.pow 2).add ((hΓ.pow 2).const_mul (ν ^ 2))) fun x ↦ by
    have := mul_pos (sq_pos_of_pos hν) (sq_pos_of_pos (lt_of_lt_of_le hγ_min (hΓ_lo x)))
    linarith [sq_nonneg (Ω x)]

private lemma integrableOn_damped {d : ℕ} {D : Set (EuclideanSpace ℝ (Fin d))}
    (hD_unit : ∀ x ∈ D, ‖x‖ < 1) {Ω F_g Γ : EuclideanSpace ℝ (Fin d) → ℝ} (hΩ : Continuous Ω)
    (hFg : Continuous F_g) (hΓ : Continuous Γ) {γ_min ν : ℝ} (hγ_min : 0 < γ_min)
    (hΓ_lo : ∀ z, γ_min ≤ Γ z) (hν : 0 < ν) :
    IntegrableOn (fun x ↦ F_g x / (Ω x ^ 2 + ν ^ 2 * Γ x ^ 2)) D :=
  ((continuous_dampedIntegrand hΩ hFg hΓ hγ_min hΓ_lo hν).continuousOn.integrableOn_compact
    (isCompact_closedBall 0 1)).mono_set fun x hx ↦
    Metric.mem_closedBall.mpr (by rw [dist_zero_right]; exact (hD_unit x hx).le)

private lemma abs_setIntegral_damped_outer_le {d : ℕ}
    {D S K : Set (EuclideanSpace ℝ (Fin d))} (hSD : S ⊆ D) (hD_unit : ∀ x ∈ D, ‖x‖ < 1)
    (Ω F_g Γ : EuclideanSpace ℝ (Fin d) → ℝ) (hsupp : tsupport F_g ⊆ K)
    {M_F γ_min c_Ω ν : ℝ} (hM_F : 0 ≤ M_F) (hF_bd : ∀ x, |F_g x| ≤ M_F) (hγ_min : 0 < γ_min)
    (hΓ_lo : ∀ x, γ_min ≤ Γ x) (hc_Ω : 0 < c_Ω) (hΩ_lo : ∀ x ∈ S ∩ K, c_Ω ≤ |Ω x|) (hν : 0 < ν) :
    |∫ x in S, F_g x / (Ω x ^ 2 + ν ^ 2 * Γ x ^ 2)| ≤
      (M_F / c_Ω ^ 2) * (volume (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1)).toReal := by
  have hS_ball : S ⊆ Metric.ball 0 1 := fun x hx ↦
    Metric.mem_ball.mpr (by rw [dist_zero_right]; exact hD_unit x (hSD hx))
  have hpt : ∀ x ∈ S, ‖F_g x / (Ω x ^ 2 + ν ^ 2 * Γ x ^ 2)‖ ≤ M_F / c_Ω ^ 2 := fun x hx ↦ by
    rw [Real.norm_eq_abs]; by_cases hxK : x ∈ K
    · have hden : 0 < Ω x ^ 2 + ν ^ 2 * Γ x ^ 2 := by
        have := mul_pos (sq_pos_of_pos hν) (sq_pos_of_pos (lt_of_lt_of_le hγ_min (hΓ_lo x)))
        linarith [sq_nonneg (Ω x)]
      have hc := pow_le_pow_left₀ hc_Ω.le (hΩ_lo x ⟨hx, hxK⟩) 2; rw [sq_abs] at hc
      rw [abs_div, abs_of_pos hden]; exact div_le_div₀ hM_F (hF_bd x) (sq_pos_of_pos hc_Ω)
        (by linarith [mul_nonneg (sq_nonneg ν) (sq_nonneg (Γ x))])
    · rw [image_eq_zero_of_notMem_tsupport fun h ↦ hxK (hsupp h), zero_div, abs_zero]; positivity
  have hball_lt : volume (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1) < ⊤ :=
    measure_ball_lt_top
  have hnorm := norm_setIntegral_le_of_norm_le_const
    (lt_of_le_of_lt (measure_mono hS_ball) hball_lt) hpt
  rw [Real.norm_eq_abs] at hnorm
  exact hnorm.trans (mul_le_mul_of_nonneg_left
    (ENNReal.toReal_mono hball_lt.ne (measure_mono hS_ball)) (by positivity))

private lemma tubular_damped_sub_asymptotic {d : ℕ}
    {D : Set (EuclideanSpace ℝ (Fin d))} {Ω F_g Γ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hΩ : ContDiff ℝ 5 Ω) (hFg : ContDiff ℝ 2 F_g) (hΓ : Continuous Γ)
    {γ_min Θ ν : ℝ} (hγ_min : 0 < γ_min) (hΓ_lo : ∀ z, γ_min ≤ Γ z) (hν : 0 < ν) (hΘ_pos : 0 < Θ)
    {mS : MeasurableSpace (regularZeroEuclidean D Ω)} [BorelSpace (regularZeroEuclidean D Ω)]
    (μ_S : @Measure (regularZeroEuclidean D Ω) mS) [IsLocallyFiniteMeasure μ_S]
    (hinj : InjOn (normalParamMap Ω) (regularZeroEuclidean D Ω ×ˢ Ioo (-Θ) Θ))
    (hμ_nn : ∀ x₀ ∈ D, ∀ θ ∈ Ioo (-Θ) Θ, 0 ≤ normalJacobianFactor Ω x₀ θ)
    (htub : ∀ (f : EuclideanSpace ℝ (Fin d) → ℝ≥0∞), Measurable f →
      ∫⁻ x in tubularNeighborhood D Ω Θ, f x = ∫⁻ y : regularZeroEuclidean D Ω,
        (∫⁻ θ in Ioo (-Θ) Θ, D.indicator (fun z ↦
          ENNReal.ofReal (‖normalVec Ω y.1‖ * normalJacobianFactor Ω y.1 θ) * f z)
          (normalParamMap Ω (y.1, θ))) ∂μ_S)
    {S : Set (regularZeroEuclidean D Ω)} (hS_comp : IsCompact S)
    (hmapD : ∀ y ∈ S, ∀ θ ∈ Ioo (-Θ) Θ, normalParamMap Ω (y.1, θ) ∈ D)
    (hg_int_D : IntegrableOn (fun x ↦ F_g x / (Ω x ^ 2 + ν ^ 2 * Γ x ^ 2)) D)
    {dom : regularZeroEuclidean D Ω → ℝ} (hdom_int : IntegrableOn dom S μ_S)
    (hdom_nn : ∀ y, 0 ≤ dom y)
    (hdom_bd : ∀ y ∈ S, |fiberDampedIntegral Ω F_g Γ y.1 Θ ν -
      ν⁻¹ * Real.pi * ((F_g y.1 / Γ y.1) / ‖normalVec Ω y.1‖)| ≤ dom y) :
    MeasurableSet {x ∈ tubularNeighborhood D Ω Θ |
        ∃ y ∈ S, ∃ θ ∈ Ioo (-Θ) Θ, normalParamMap Ω (y.1, θ) = x} ∧
      |(∫ x in {x ∈ tubularNeighborhood D Ω Θ |
          ∃ y ∈ S, ∃ θ ∈ Ioo (-Θ) Θ, normalParamMap Ω (y.1, θ) = x},
          F_g x / (Ω x ^ 2 + ν ^ 2 * Γ x ^ 2)) -
          ν⁻¹ * (Real.pi * ∫ y in S, (F_g y.1 / Γ y.1) / ‖normalVec Ω y.1‖ ∂μ_S)| ≤
        ∫ y in S, dom y ∂μ_S := by
  have hg_cont := continuous_dampedIntegrand hΩ.continuous hFg.continuous hΓ hγ_min hΓ_lo hν
  obtain ⟨hW_meas, hW_fub⟩ := tubular_setIntegral_eq hΩ hΘ_pos μ_S hinj hμ_nn htub hS_comp
    hmapD hg_cont (hg_int_D.mono_set fun _ hx ↦ hx.1)
  refine ⟨hW_meas, ?_⟩
  let f_in : regularZeroEuclidean D Ω → ℝ := fun y ↦ fiberDampedIntegral Ω F_g Γ y.1 Θ ν
  let f_as : regularZeroEuclidean D Ω → ℝ :=
    fun y ↦ ν⁻¹ * Real.pi * ((F_g y.1 / Γ y.1) / ‖normalVec Ω y.1‖)
  have hf_in_cont : Continuous f_in :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      (((continuous_normalParamWeight hΩ).mul
        (hg_cont.comp (continuous_normalParamMap_subtype hΩ))).congr fun ⟨_, _⟩ ↦ by
          dsimp [Function.uncurry, Function.comp]; ring) (-Θ) Θ
  have hf_as_cont : Continuous f_as :=
    continuous_const.mul (((hFg.continuous.comp continuous_subtype_val).div
      (hΓ.comp continuous_subtype_val) fun y ↦ (lt_of_lt_of_le hγ_min (hΓ_lo y.1)).ne').div
      ((continuous_normalVec hΩ).comp continuous_subtype_val).norm
      fun y ↦ norm_ne_zero_iff.mpr y.2.2.2)
  have hW_eq : ∫ x in {x ∈ tubularNeighborhood D Ω Θ |
        ∃ y ∈ S, ∃ θ ∈ Ioo (-Θ) Θ, normalParamMap Ω (y.1, θ) = x},
        F_g x / (Ω x ^ 2 + ν ^ 2 * Γ x ^ 2) = ∫ y in S, f_in y ∂μ_S := by
    rw [hW_fub]; congr 1 with y; dsimp only [f_in]; rw [fiberDampedIntegral_def]
    exact intervalIntegral.integral_congr fun _ _ ↦ by ring
  have hasym_eq : ν⁻¹ * (Real.pi * ∫ y in S, (F_g y.1 / Γ y.1) / ‖normalVec Ω y.1‖ ∂μ_S) =
      ∫ y in S, f_as y ∂μ_S := by
    dsimp only [f_as]; simp_rw [← integral_const_mul]; congr 1; funext y; ring
  rw [hW_eq, hasym_eq, ← integral_sub (hf_in_cont.continuousOn.integrableOn_compact hS_comp)
    (hf_as_cont.continuousOn.integrableOn_compact hS_comp)]
  exact abs_setIntegral_le_setIntegral_of_subset hS_comp.isClosed.measurableSet Subset.rfl
    ((hf_in_cont.sub hf_as_cont).continuousOn.integrableOn_compact hS_comp)
    hdom_int hdom_nn hdom_bd

private lemma exists_damped_tubular_params {d : ℕ}
    {D : Set (EuclideanSpace ℝ (Fin d))} (hD_open : IsOpen D) (hD_bdd : Bornology.IsBounded D)
    {Ω F_g Γ : EuclideanSpace ℝ (Fin d) → ℝ} (hΩ : ContDiff ℝ 5 Ω) (hd1 : 1 ≤ d)
    (hFg : ContDiff ℝ 2 F_g) (hsupp_sub : tsupport F_g ⊆ D)
    {γ_min γ_max L_Γ : ℝ} (hγ_min : 0 < γ_min) (hγ_le : γ_min ≤ γ_max) (hL_Γ : 0 ≤ L_Γ)
    (hΓ_bd : ∀ z, γ_min ≤ Γ z ∧ Γ z ≤ γ_max)
    (hΓ_lip : ∀ y₁ y₂, |Γ y₁ - Γ y₂| ≤ L_Γ * ‖y₁ - y₂‖) {Θ_cap : ℝ} (hΘ_cap : 0 < Θ_cap) :
    ∃ M_F Θ C_fib : ℝ, 0 < M_F ∧ 0 < Θ ∧ Θ < Θ_cap ∧ 0 < C_fib ∧ (∀ z, |F_g z| ≤ M_F) ∧
      InjOn (normalParamMap Ω) (regularZeroEuclidean D Ω ×ˢ Ioo (-Θ) Θ) ∧
      (∀ x₀ ∈ D, ∀ θ ∈ Ioo (-Θ) Θ, 0 ≤ normalJacobianFactor Ω x₀ θ) ∧
      (∀ (f : EuclideanSpace ℝ (Fin d) → ℝ≥0∞), Measurable f →
        ∫⁻ x in tubularNeighborhood D Ω Θ, f x = ∫⁻ y : regularZeroEuclidean D Ω,
          (∫⁻ θ in Ioo (-Θ) Θ, D.indicator (fun z ↦
            ENNReal.ofReal (‖normalVec Ω y.1‖ * normalJacobianFactor Ω y.1 θ) * f z)
            (normalParamMap Ω (y.1, θ))) ∂euclideanHypersurfaceMeasure hD_open hΩ) ∧
      (∀ x₀ ∈ D, Ω x₀ = 0 → normalVec Ω x₀ ≠ 0 → ∀ {ν : ℝ}, 0 < ν →
        |fiberDampedIntegral Ω F_g Γ x₀ Θ ν -
          ν⁻¹ * Real.pi * ((F_g x₀ / Γ x₀) / ‖normalVec Ω x₀‖)| ≤
          C_fib * ‖normalVec Ω x₀‖ ^ (-3 : ℝ)) := by
  obtain ⟨B, hB⟩ := exists_fderiv_bounds_of_compact_tsupport hD_bdd hFg hsupp_sub
  obtain ⟨M_ray, _, hray_all⟩ := exists_ray_deriv_bounds_of_fderiv_bounds hD_bdd hΩ B
  let M_F : ℝ := max M_ray (max B 1)
  have hF_bd : ∀ z, |F_g z| ≤ M_F := fun z ↦ by
    rw [← Real.norm_eq_abs]; exact (hB z).1.trans (le_trans (le_max_left B 1) (le_max_right _ _))
  obtain ⟨Θ₁, hΘ₁, htub_all⟩ := tubular_lintegral_eq hD_open hD_bdd hΩ hd1
  obtain ⟨Θ₂, hΘ₂, _, _, hμ_bounds⟩ := normalJacobianFactor_bounds hD_bdd hΩ
  obtain ⟨Θ₃, hΘ₃, hfib_all⟩ := fiberDamped_sub_asymptotic_le_of_ray_bounds hD_bdd hΩ
  obtain ⟨Θ₄, hΘ₄, hinj_all⟩ := normalParamMap_injOn hD_bdd (hΩ.of_le (by norm_cast))
  let Θ_m := min Θ₁ (min Θ₂ (min Θ₃ (min Θ₄ Θ_cap))); let Θ := (1 / 2) * Θ_m
  have hΘ_m : 0 < Θ_m := lt_min hΘ₁.1 (lt_min hΘ₂.1 (lt_min hΘ₃.1 (lt_min hΘ₄ hΘ_cap)))
  have hΘ_pos : 0 < Θ := mul_pos (by norm_num) hΘ_m
  have hΘ_lt : Θ < Θ_m := by dsimp only [Θ]; linarith
  simp only [Θ_m, lt_min_iff] at hΘ_lt; rcases hΘ_lt with ⟨hΘ1, hΘ2, hΘ3, hΘ4, hΘ_c⟩
  obtain ⟨C_fib, hC_fib_pos, hfib_bound⟩ := hfib_all Θ ⟨hΘ_pos, hΘ3⟩
    (le_trans (le_max_right B 1) (le_max_right M_ray _)) hγ_min hγ_le hL_Γ
  exact ⟨M_F, Θ, C_fib, by linarith [le_max_right B 1, le_max_right M_ray (max B 1)],
    hΘ_pos, hΘ_c, hC_fib_pos, hF_bd, hinj_all Θ ⟨hΘ_pos, hΘ4⟩,
    fun x₀ hx₀ θ hθ ↦ le_trans (inv_nonneg.mpr (by linarith))
      (hμ_bounds Θ ⟨hΘ_pos, hΘ2⟩ x₀ hx₀ θ hθ).1,
    htub_all Θ ⟨hΘ_pos, hΘ1⟩, fun x₀ hx₀ hΩ0 hN0 {ν} hν0 ↦
      hfib_bound hFg (fun x₀ hx₀ θ hθ k hk ↦ (hray_all hFg hB x₀ hx₀ θ hθ k hk).trans
        (le_max_left _ _)) hF_bd hΓ_bd hΓ_lip x₀ hx₀ hΩ0 hN0 hν0⟩

private lemma mem_interior_tubularSlice_of_mem_interior
    {d : ℕ} (hd1 : 1 ≤ d) {D : Set (EuclideanSpace ℝ (Fin d))} (hD_open : IsOpen D)
    {Ω : EuclideanSpace ℝ (Fin d) → ℝ} (hΩ : ContDiff ℝ 5 Ω) {Θ : ℝ} (hΘ_pos : 0 < Θ)
    {K₁ : Set (EuclideanSpace ℝ (Fin d))} (hK₁_sub : K₁ ⊆ D)
    (hmapD_S₁ : ∀ y : regularZeroEuclidean D Ω, y.1 ∈ K₁ →
      ∀ θ ∈ Ioo (-Θ) Θ, normalParamMap Ω (y.1, θ) ∈ D)
    {x₀ : EuclideanSpace ℝ (Fin d)} (hx₀_int : x₀ ∈ interior K₁)
    (hx₀_Ω : Ω x₀ = 0) (hx₀_grad : gradient Ω x₀ ≠ 0) :
    x₀ ∈ interior {x ∈ tubularNeighborhood D Ω Θ |
      ∃ y ∈ {y : regularZeroEuclidean D Ω | y.1 ∈ K₁},
        ∃ θ ∈ Ioo (-Θ) Θ, normalParamMap Ω (y.1, θ) = x} := by
  let _ := euclideanHypersurfaceChartedSpace hD_open hΩ
  have _ : IsManifold 𝓘(ℝ, Fin (d - 1) → ℝ) 5 (regularZeroEuclidean D Ω) :=
    isManifold_regularZeroEuclidean hD_open hΩ
  have _ : IsManifold 𝓘(ℝ, Fin (d - 1) → ℝ) 1 (regularZeroEuclidean D Ω) :=
    (isManifold_regularZeroEuclidean hD_open hΩ).of_le (by norm_cast)
  have hemb := isSmoothEmbedding_coe_regularZeroEuclidean hD_open hΩ
  let J₁ := 𝓘(ℝ, Fin (d - 1) → ℝ); let J₂ := 𝓘(ℝ, EuclideanSpace ℝ (Fin d))
  let y₀ : regularZeroEuclidean D Ω := ⟨x₀, hK₁_sub (interior_subset hx₀_int), hx₀_Ω, hx₀_grad⟩
  let e := extChartAt J₁ y₀; let u₀ : Fin (d - 1) → ℝ := e y₀
  have hu₀_targ : u₀ ∈ e.target := e.map_source (mem_extChartAt_source y₀)
  let φ_val : (Fin (d - 1) → ℝ) → EuclideanSpace ℝ (Fin d) := fun u ↦ (e.symm u).1
  have hφ_u₀ : φ_val u₀ = x₀ := by dsimp [φ_val, u₀]; rw [e.left_inv (mem_extChartAt_source y₀)]
  have hsymm_cd : ContMDiffAt J₁ J₁ 5 e.symm u₀ := (contMDiffOn_extChartAt_symm (I := J₁) (n := 5)
    y₀).contMDiffAt ((isOpen_extChartAt_target y₀).mem_nhds hu₀_targ)
  have hφ_cd : ContDiffAt ℝ 5 φ_val u₀ :=
    contMDiffAt_iff_contDiffAt.mp ((hemb.contMDiff (e.symm u₀)).comp u₀ hsymm_cd)
  have hgrad_cd : ContDiff ℝ 4 (gradient Ω) := by
    rw [show gradient Ω = fun x ↦
        (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d))).symm (fderiv ℝ Ω x) from rfl]
    exact (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d))).symm.contDiff.comp
      (hΩ.fderiv_right (by norm_cast : (4 : WithTop ℕ∞) + 1 ≤ 5))
  let Φ : (Fin (d - 1) → ℝ) × ℝ → EuclideanSpace ℝ (Fin d) :=
    fun p ↦ normalParamMap Ω (φ_val p.1, p.2)
  have hΦ_cd : ContDiffAt ℝ 4 Φ (u₀, (0 : ℝ)) := by
    have h1 : ContDiffAt ℝ 4 (fun p : (Fin (d - 1) → ℝ) × ℝ ↦ φ_val p.1) (u₀, (0 : ℝ)) := by
      change ContDiffAt ℝ 4 (φ_val ∘ Prod.fst) (u₀, (0 : ℝ))
      exact (hφ_cd.of_le (by norm_cast : (4 : WithTop ℕ∞) ≤ 5)).comp (u₀, (0 : ℝ))
        ((contDiff_fst (𝕜 := ℝ) (E := Fin (d - 1) → ℝ) (F := ℝ)).contDiffAt (x := (u₀, (0 : ℝ))))
    have h2 : ContDiffAt ℝ 4 (fun p : (Fin (d - 1) → ℝ) × ℝ ↦
        p.2 • gradient Ω (φ_val p.1)) (u₀, (0 : ℝ)) := by
      change ContDiffAt ℝ 4 (fun p : (Fin (d - 1) → ℝ) × ℝ ↦
        p.2 • (gradient Ω ∘ fun q : (Fin (d - 1) → ℝ) × ℝ ↦ φ_val q.1) p) (u₀, (0 : ℝ))
      exact ((contDiff_snd (𝕜 := ℝ) (E := Fin (d - 1) → ℝ) (F := ℝ)).contDiffAt
        (x := (u₀, (0 : ℝ)))).smul ((hgrad_cd.contDiffAt (x := φ_val u₀)).comp (u₀, (0 : ℝ)) h1)
    simpa only [Φ, normalParamMap_def, normalVec_def] using h1.add h2
  let L₁ : (Fin (d - 1) → ℝ) →L[ℝ] EuclideanSpace ℝ (Fin d) := fderiv ℝ φ_val u₀
  have hL₁_inj : Function.Injective L₁ := by
    have he_inv : e.symm u₀ = y₀ := e.left_inv (mem_extChartAt_source y₀)
    have hsymm_md := hsymm_cd.mdifferentiableAt (by decide)
    have hsymm_inj : Function.Injective (mfderiv J₁ J₁ e.symm u₀) := by
      have hev : e ∘ e.symm =ᶠ[𝓝 u₀] id := Filter.eventually_of_mem
        ((isOpen_extChartAt_target y₀).mem_nhds hu₀_targ) fun _ hu ↦ e.right_inv hu
      have hcomp := mfderiv_comp u₀ (by rw [he_inv]; exact
        (contMDiffAt_extChartAt (x := y₀)).mdifferentiableAt one_ne_zero) hsymm_md
      exact Function.HasLeftInverse.injective ⟨_, fun w ↦
        congrArg (fun f ↦ f w) (hcomp.symm.trans (hev.mfderiv_eq.trans mfderiv_id))⟩
    have hcomp := mfderiv_comp u₀ ((hemb.contMDiff (e.symm u₀)).mdifferentiableAt (by norm_cast))
      hsymm_md
    rw [he_inv] at hcomp; intro w₁ w₂ hw
    have hmf : mfderiv J₁ J₂ (Subtype.val ∘ e.symm) u₀ w₁ =
        mfderiv J₁ J₂ (Subtype.val ∘ e.symm) u₀ w₂ := by rw [mfderiv_eq_fderiv]; exact hw
    rw [hcomp] at hmf
    exact hsymm_inj (hemb.isImmersion.mfderiv_injective (by norm_cast : (5 : ℕ∞ω) ≠ 0) y₀ hmf)
  have hL₁_orth : ∀ du, inner ℝ (normalVec Ω x₀) (L₁ du) = 0 := fun du ↦ by
    have hev : (Ω ∘ φ_val) =ᶠ[𝓝 u₀] 0 := Filter.eventually_of_mem
      ((isOpen_extChartAt_target y₀).mem_nhds hu₀_targ) fun u _ ↦ (e.symm u).2.2.1
    have hfd0 : fderiv ℝ (Ω ∘ φ_val) u₀ = 0 := by rw [hev.fderiv_eq]; simp
    have hcomp := fderiv_comp u₀ ((hΩ.differentiable (by decide)).differentiableAt (x := φ_val u₀))
      (hφ_cd.differentiableAt (by decide))
    rw [hφ_u₀] at hcomp
    have h0 := congrArg (fun f ↦ f du) (hcomp.symm.trans hfd0)
    simp only [ContinuousLinearMap.comp_apply, zero_apply] at h0
    rw [normalVec_def, gradient, InnerProductSpace.toDual_symm_apply]; exact h0
  let T : ((Fin (d - 1) → ℝ) × ℝ) →L[ℝ] EuclideanSpace ℝ (Fin d) :=
    L₁.comp (ContinuousLinearMap.fst ℝ (Fin (d - 1) → ℝ) ℝ) +
      (ContinuousLinearMap.snd ℝ (Fin (d - 1) → ℝ) ℝ).smulRight (normalVec Ω x₀)
  have hΦ_fderiv : HasFDerivAt Φ T (u₀, (0 : ℝ)) := by
    have h1 : HasFDerivAt (fun p : (Fin (d - 1) → ℝ) × ℝ ↦ φ_val p.1)
        (L₁.comp (ContinuousLinearMap.fst ℝ (Fin (d - 1) → ℝ) ℝ)) (u₀, (0 : ℝ)) := by
      change HasFDerivAt (φ_val ∘ Prod.fst) _ (u₀, (0 : ℝ))
      exact ((hφ_cd.differentiableAt (by decide)).hasFDerivAt).comp (u₀, (0 : ℝ))
        (hasFDerivAt_fst (𝕜 := ℝ) (E := Fin (d - 1) → ℝ) (F := ℝ))
    have hg_diff : DifferentiableAt ℝ
        (fun p : (Fin (d - 1) → ℝ) × ℝ ↦ gradient Ω (φ_val p.1)) (u₀, (0 : ℝ)) := by
      change DifferentiableAt ℝ (gradient Ω ∘ (φ_val ∘ Prod.fst)) (u₀, (0 : ℝ))
      exact ((hgrad_cd.differentiable (by decide)).differentiableAt (x := φ_val u₀)).comp
        (u₀, (0 : ℝ)) ((hφ_cd.differentiableAt (by decide)).comp (u₀, (0 : ℝ))
          (hasFDerivAt_fst (𝕜 := ℝ) (E := Fin (d - 1) → ℝ) (F := ℝ)).differentiableAt)
    have h2 := (hasFDerivAt_snd (𝕜 := ℝ) (E := Fin (d - 1) → ℝ) (F := ℝ)).smul hg_diff.hasFDerivAt
    rw [hφ_u₀, zero_smul, zero_add] at h2; exact h1.add h2
  have hT_inj : Function.Injective T := by
    rw [injective_iff_map_eq_zero]; rintro ⟨du, dθ⟩ h0
    have h0' : L₁ du + dθ • normalVec Ω x₀ = 0 := by simpa [T] using h0
    have hN_ne : normalVec Ω x₀ ≠ 0 := by rwa [normalVec_def]
    have hinner := congrArg (inner ℝ (normalVec Ω x₀)) h0'
    rw [inner_add_right, hL₁_orth du, zero_add, inner_smul_right,
      real_inner_self_eq_norm_sq, inner_zero_right] at hinner
    have hdθ : dθ = 0 := (mul_eq_zero.mp hinner).elim id
      fun h ↦ absurd (norm_eq_zero.mp (sq_eq_zero_iff.mp h)) hN_ne
    rw [hdθ, zero_smul, add_zero] at h0'
    exact Prod.ext (hL₁_inj (h0'.trans (map_zero L₁).symm)) hdθ
  have hfin_eq : Module.finrank ℝ ((Fin (d - 1) → ℝ) × ℝ) =
      Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) := by
    simp only [Module.finrank_prod, Module.finrank_fin_fun, Module.finrank_self,
      finrank_euclideanSpace_fin]; omega
  let e_cle : ((Fin (d - 1) → ℝ) × ℝ) ≃L[ℝ] EuclideanSpace ℝ (Fin d) :=
    (LinearEquiv.ofBijective T.toLinearMap ⟨hT_inj,
      (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hfin_eq).mp hT_inj⟩
      ).toContinuousLinearEquiv
  have hΦ_fderiv' : HasFDerivAt Φ (e_cle : ((Fin (d - 1) → ℝ) × ℝ) →L[ℝ]
      EuclideanSpace ℝ (Fin d)) (u₀, (0 : ℝ)) := by
    rwa [show (e_cle : ((Fin (d - 1) → ℝ) × ℝ) →L[ℝ] EuclideanSpace ℝ (Fin d)) = T from
      ContinuousLinearMap.ext fun ⟨_, _⟩ ↦ rfl]
  let φ_loc := hΦ_cd.toOpenPartialHomeomorph (n := 4) Φ hΦ_fderiv' (by norm_cast)
  let U_u := e.target ∩ (φ_val ⁻¹' interior K₁)
  have hU_u_open : IsOpen U_u := (continuousOn_extChartAt_symm (I := J₁) y₀).isOpen_inter_preimage
    (isOpen_extChartAt_target y₀) (continuous_subtype_val.isOpen_preimage _ isOpen_interior)
  let U_good := φ_loc.source ∩ (U_u ×ˢ Ioo (-Θ) Θ)
  have hu₀_good : (u₀, (0 : ℝ)) ∈ U_good :=
    ⟨hΦ_cd.mem_toOpenPartialHomeomorph_source hΦ_fderiv' (by decide),
      ⟨hu₀_targ, by simpa [Set.mem_preimage, hφ_u₀] using hx₀_int⟩,
      ⟨neg_lt_zero.mpr hΘ_pos, hΘ_pos⟩⟩
  have hmap : φ_loc (u₀, 0) = x₀ := by change Φ (u₀, 0) = x₀; simp [Φ, normalParamMap_def, hφ_u₀]
  refine mem_interior.mpr ⟨φ_loc.target ∩ φ_loc.symm ⁻¹' U_good, fun z hz ↦ ?_,
    φ_loc.isOpen_inter_preimage_symm (φ_loc.open_source.inter (hU_u_open.prod isOpen_Ioo)),
    ⟨hmap ▸ φ_loc.map_source hu₀_good.1, by
      rw [Set.mem_preimage, ← hmap, φ_loc.left_inv hu₀_good.1]; exact hu₀_good⟩⟩
  obtain ⟨_, ⟨_, hu_K₁⟩, hθ⟩ := hz.2
  have hz_eq : normalParamMap Ω ((e.symm (φ_loc.symm z).1).1, (φ_loc.symm z).2) = z :=
    φ_loc.right_inv hz.1
  have hy_K₁ : (e.symm (φ_loc.symm z).1).1 ∈ K₁ := interior_subset hu_K₁
  exact ⟨⟨hz_eq ▸ hmapD_S₁ (e.symm (φ_loc.symm z).1) hy_K₁ (φ_loc.symm z).2 hθ,
    _, (e.symm (φ_loc.symm z).1).2, (φ_loc.symm z).2, hθ, hz_eq⟩,
    _, hy_K₁, (φ_loc.symm z).2, hθ, hz_eq⟩

end DampedPrivateHelpers

section LocalDampedBounds

variable {d : ℕ}

/-- **Local chart asymptotic bound for `I^{A,\mathrm{loc}}_\nu` — noncritical chart**:
if `D` contains no critical zeros of `\Omega`, then for any positive bounded Lipschitz damping
`\Gamma`, `|I^{A,\mathrm{loc}}_\nu - \nu^{-1} I_0^{\mathrm{loc}}(F_g/\Gamma)| \leq
C \chi_{d, 4q}(\nu)` uniformly for `\nu \in (0, 1/2]`. -/
theorem localChart_damped_noncritical_asymptotic_bound
    {D : Set (EuclideanSpace ℝ (Fin d))} (hD_open : IsOpen D) (hD_bdd : Bornology.IsBounded D)
    (hD_unit : ∀ x ∈ D, ‖x‖ < 1) {Ω F_g Γ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hΩ : ContDiff ℝ 5 Ω) (hFg : ContDiff ℝ 2 F_g) (hsupp_sub : tsupport F_g ⊆ D)
    {γ_min γ_max L_Γ : ℝ} (hγ_min : 0 < γ_min) (hγ_le : γ_min ≤ γ_max) (hL_Γ : 0 ≤ L_Γ)
    (hΓ_bd : ∀ z, γ_min ≤ Γ z ∧ Γ z ≤ γ_max) (hΓ_lip : ∀ y₁ y₂, |Γ y₁ - Γ y₂| ≤ L_Γ * ‖y₁ - y₂‖)
    (hnoncrit : ∀ x ∈ D, Ω x = 0 → gradient Ω x ≠ 0) (q : ℝ) :
    ∃ C > 0, ∀ {ν : ℝ}, 0 < ν → ν ≤ 1 / 2 →
      |localChartDampedIntegral D Ω F_g Γ ν -
        ν⁻¹ * localChartAsymptoticIntegral hD_open hΩ (fun x ↦ F_g x / Γ x)| ≤
        C * chiFactor (d : ℝ) (4 * q) ν := by
  classical
  have hΓ_cont := continuous_of_abs_sub_le_mul_norm hL_Γ hΓ_lip
  let K := tsupport F_g; let V₁ := (volume (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1)).toReal
  have hK_comp : IsCompact K := hD_bdd.isCompact_closure.of_isClosed_subset
    (isClosed_tsupport F_g) (hsupp_sub.trans subset_closure)
  rcases Nat.eq_zero_or_pos d with rfl | hd1
  · have _ : IsEmpty (regularZeroEuclidean D Ω) := ⟨fun y ↦ y.2.2.2 (Subsingleton.elim _ _)⟩
    obtain ⟨B, hB⟩ := exists_fderiv_bounds_of_compact_tsupport hD_bdd hFg hsupp_sub
    let M_F : ℝ := max B 1
    have hF_bd : ∀ x, |F_g x| ≤ M_F := fun x ↦ by
      rw [← Real.norm_eq_abs]; exact (hB x).1.trans (le_max_left _ _)
    obtain ⟨c_Ω, hc_Ω_pos, hc_Ω_bd⟩ := exists_pos_min_on_compact (continuous_abs.comp hΩ.continuous)
      hK_comp fun x hx ↦ abs_pos.mpr fun h0 ↦ hnoncrit x (hsupp_sub hx) h0 (Subsingleton.elim _ _)
    refine ⟨((M_F / c_Ω ^ 2) * V₁ + 1) / Real.log 2,
      div_pos (by positivity) (Real.log_pos one_lt_two), fun {ν} hν0 hν_half ↦ ?_⟩
    rw [localChartAsymptoticIntegral_def, integral_of_isEmpty, mul_zero, mul_zero, sub_zero,
      localChartDampedIntegral_def]
    have h1 := add_mul_chiFactor_le_div_log_two (d := 0) (q := q)
      (A := (M_F / c_Ω ^ 2) * V₁) (B := 0) hν0 hν_half (by positivity) le_rfl
    rw [zero_mul, add_zero] at h1
    exact (abs_setIntegral_damped_outer_le Subset.rfl hD_unit Ω F_g Γ Subset.rfl (by positivity)
      hF_bd hγ_min (fun x ↦ (hΓ_bd x).1) hc_Ω_pos (fun x hx ↦ hc_Ω_bd x hx.2) hν0).trans h1
  · let Z₀ := K ∩ {x | Ω x = 0}
    have hZ₀_comp : IsCompact Z₀ := hK_comp.inter_right (isClosed_eq hΩ.continuous continuous_const)
    have hV_reg_open : IsOpen (D ∩ {x | gradient Ω x ≠ 0}) :=
      hD_open.inter (isOpen_ne_fun (continuous_normalVec hΩ) continuous_const)
    obtain ⟨K₁, hK₁_comp, hK₁_sub_V, hZ₀_int⟩ : ∃ K₁ : Set (EuclideanSpace ℝ (Fin d)),
        IsCompact K₁ ∧ K₁ ⊆ D ∩ {x | gradient Ω x ≠ 0} ∧ Z₀ ⊆ interior K₁ := by
      rcases Z₀.eq_empty_or_nonempty with hemp | _
      · exact ⟨∅, isCompact_empty, empty_subset _, by simp [hemp]⟩
      · obtain ⟨r₀, hr₀_pos, hr₀_sub⟩ := hZ₀_comp.exists_thickening_subset_open hV_reg_open
          fun x hx ↦ ⟨hsupp_sub hx.1, hnoncrit x (hsupp_sub hx.1) hx.2⟩
        exact ⟨Metric.closedBall 0 1 ∩ closure (Metric.thickening (r₀ / 2) Z₀),
          (isCompact_closedBall 0 1).inter_right isClosed_closure,
          closedBall_inter_closure_thickening_subset hr₀_pos hr₀_sub,
          fun x hx ↦ mem_interior.mpr ⟨Metric.ball 0 1 ∩ Metric.thickening (r₀ / 2) Z₀,
            fun _ hz ↦ ⟨Metric.ball_subset_closedBall hz.1, subset_closure hz.2⟩,
            Metric.isOpen_ball.inter Metric.isOpen_thickening,
            ⟨Metric.mem_ball.mpr (by rw [dist_zero_right]; exact hD_unit x (hsupp_sub hx.1)),
              Metric.mem_thickening_iff.mpr ⟨x, hx, by simpa using half_pos hr₀_pos⟩⟩⟩⟩
    have hK₁_sub : K₁ ⊆ D := fun _ hx ↦ (hK₁_sub_V hx).1
    have hK₁_grad : ∀ x ∈ K₁, gradient Ω x ≠ 0 := fun _ hx ↦ (hK₁_sub_V hx).2
    let S₁ : Set (regularZeroEuclidean D Ω) := {y | y.1 ∈ K₁}
    have hS₁_comp := isCompact_regularZeroEuclidean_of_compact hD_open hΩ hK₁_comp hK₁_sub
      fun x hx _ ↦ hK₁_grad x hx
    obtain ⟨c_low, hc_low_pos, hc_low_bound⟩ := exists_pos_min_on_compact
      ((continuous_normalVec hΩ).comp continuous_subtype_val).norm hS₁_comp
      fun y _ ↦ norm_pos_iff.mpr y.2.2.2
    obtain ⟨M_g_raw, hM_g_raw⟩ :=
      hK₁_comp.exists_bound_of_continuousOn (continuous_normalVec hΩ).continuousOn
    let M_g : ℝ := max M_g_raw 1
    obtain ⟨δ_K₁, _, hδ_K₁_sub⟩ : ∃ δ > 0, Metric.thickening δ K₁ ⊆ D := by
      rcases K₁.eq_empty_or_nonempty with hemp | _
      · exact ⟨1, zero_lt_one, by simp [hemp]⟩
      · exact hK₁_comp.exists_thickening_subset_open hD_open hK₁_sub
    obtain ⟨M_F, Θ, C_fib, hM_F_pos, hΘ_pos, hΘ_cap, hC_fib_pos, hF_bd, hinj_Θ, hμ_nn_Θ, htub_Θ,
        hfib_bound⟩ := exists_damped_tubular_params hD_open hD_bdd hΩ hd1 hFg hsupp_sub
      hγ_min hγ_le hL_Γ hΓ_bd hΓ_lip (Θ_cap := δ_K₁ / (2 * M_g)) (by positivity)
    have hmapD_S₁ : ∀ y : regularZeroEuclidean D Ω, y ∈ S₁ →
        ∀ θ ∈ Ioo (-Θ) Θ, normalParamMap Ω (y.1, θ) ∈ D := fun y hyK₁ θ hθ ↦ by
      apply hδ_K₁_sub; rw [Metric.mem_thickening_iff]; refine ⟨y.1, hyK₁, ?_⟩
      rw [dist_eq_norm, normalParamMap_def, add_sub_cancel_left, norm_smul, Real.norm_eq_abs]
      have hM_g_pos : 0 < M_g := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
      have hstep : |θ| * ‖normalVec Ω y.1‖ < (δ_K₁ / (2 * M_g)) * M_g :=
        (mul_le_mul (abs_lt.mpr hθ).le ((hM_g_raw y.1 hyK₁).trans (le_max_left _ _))
          (norm_nonneg _) hΘ_pos.le).trans_lt (mul_lt_mul_of_pos_right hΘ_cap hM_g_pos)
      have hdiv : (δ_K₁ / (2 * M_g)) * M_g = δ_K₁ / 2 := by field_simp [hM_g_pos.ne']
      linarith
    let W := {x ∈ tubularNeighborhood D Ω Θ |
      ∃ y ∈ S₁, ∃ θ ∈ Ioo (-Θ) Θ, normalParamMap Ω (y.1, θ) = x}
    have hZ₀_sub_intW : Z₀ ⊆ interior W := fun x₀ hx₀ ↦
      mem_interior_tubularSlice_of_mem_interior hd1 hD_open hΩ hΘ_pos hK₁_sub hmapD_S₁
        (hZ₀_int hx₀) hx₀.2 (hK₁_grad x₀ (interior_subset (hZ₀_int hx₀)))
    obtain ⟨c_Ω, hc_Ω_pos, hc_Ω_bound⟩ := exists_pos_min_on_compact
      (continuous_abs.comp hΩ.continuous) (hK_comp.diff isOpen_interior)
      fun x hx ↦ abs_pos.mpr fun h0 ↦ hx.2 (hZ₀_sub_intW ⟨hx.1, h0⟩)
    let _ := euclideanHypersurfaceChartedSpace hD_open hΩ
    let _ : MeasurableSpace (regularZeroEuclidean D Ω) := borel _
    have _ : BorelSpace (regularZeroEuclidean D Ω) := ⟨rfl⟩
    let μ_S := euclideanHypersurfaceMeasure hD_open hΩ
    have _ : IsLocallyFiniteMeasure μ_S := isLocallyFiniteMeasure_euclideanHypersurface hD_open hΩ
    refine ⟨((M_F / c_Ω ^ 2) * V₁ + C_fib * c_low ^ (-3 : ℝ) * (μ_S S₁).toReal + 1) / Real.log 2,
      div_pos (by positivity) (Real.log_pos one_lt_two), fun {ν} hν0 hν_half ↦ ?_⟩
    let g_damp : EuclideanSpace ℝ (Fin d) → ℝ := fun x ↦ F_g x / (Ω x ^ 2 + ν ^ 2 * Γ x ^ 2)
    have hg_int_D := integrableOn_damped hD_unit hΩ.continuous hFg.continuous hΓ_cont hγ_min
      (fun z ↦ (hΓ_bd z).1) hν0
    have hI₀_eq : localChartAsymptoticIntegral hD_open hΩ (fun x ↦ F_g x / Γ x) =
        Real.pi * ∫ y in S₁, (F_g y.1 / Γ y.1) / ‖normalVec Ω y.1‖ ∂μ_S := by
      rw [localChartAsymptoticIntegral_def]; congr 1
      exact (setIntegral_eq_integral_of_forall_compl_eq_zero fun y hyS₁ ↦ by
        have hyK : y.1 ∉ K := fun hyK ↦
          hyS₁ (show y.1 ∈ K₁ from interior_subset (hZ₀_int ⟨hyK, y.2.2.1⟩))
        simp [image_eq_zero_of_notMem_tsupport hyK]).symm
    obtain ⟨hW_meas, hfib_raw⟩ := tubular_damped_sub_asymptotic hΩ hFg hΓ_cont hγ_min
      (fun z ↦ (hΓ_bd z).1) hν0 hΘ_pos μ_S hinj_Θ hμ_nn_Θ htub_Θ hS₁_comp hmapD_S₁ hg_int_D
      (integrableOn_const hS₁_comp.measure_lt_top.ne) (fun _ ↦ by positivity)
      fun y hyS₁ ↦ (hfib_bound y.1 y.2.1 y.2.2.1 y.2.2.2 hν0).trans (mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_nonpos hc_low_pos (hc_low_bound y hyS₁) (by norm_num)) hC_fib_pos.le)
    have hsum_le : |localChartDampedIntegral D Ω F_g Γ ν -
          ν⁻¹ * localChartAsymptoticIntegral hD_open hΩ (fun x ↦ F_g x / Γ x)| ≤
        (M_F / c_Ω ^ 2) * V₁ + C_fib * c_low ^ (-3 : ℝ) * (μ_S S₁).toReal := by
      have hD_split : localChartDampedIntegral D Ω F_g Γ ν =
          (∫ x in D \ W, g_damp x) + (∫ x in W, g_damp x) := by
        rw [localChartDampedIntegral_def]; change ∫ x in D, g_damp x = _
        rw [setIntegral_sdiff hW_meas hg_int_D fun _ hx ↦ hx.1.1]; ring
      have hDW := abs_setIntegral_damped_outer_le (sdiff_subset (s := D) (t := W)) hD_unit Ω F_g Γ
        Subset.rfl hM_F_pos.le hF_bd hγ_min (fun z ↦ (hΓ_bd z).1) hc_Ω_pos
        (fun x hx ↦ hc_Ω_bound x ⟨hx.2, fun h ↦ hx.1.2 (interior_subset h)⟩) hν0
      have hfib_d : |(∫ x in W, g_damp x) -
            ν⁻¹ * (Real.pi * ∫ y in S₁, (F_g y.1 / Γ y.1) / ‖normalVec Ω y.1‖ ∂μ_S)| ≤
          C_fib * c_low ^ (-3 : ℝ) * (μ_S S₁).toReal :=
        hfib_raw.trans_eq (by rw [setIntegral_const, smul_eq_mul, mul_comm, Measure.real])
      rw [hD_split, add_sub_assoc, hI₀_eq]
      exact (abs_add_le _ _).trans (add_le_add hDW hfib_d)
    have hadd := add_mul_chiFactor_le_div_log_two (d := d) (q := q)
      (A := (M_F / c_Ω ^ 2) * V₁ + C_fib * c_low ^ (-3 : ℝ) * (μ_S S₁).toReal) (B := 0)
      hν0 hν_half (by positivity) le_rfl
    rw [zero_mul, add_zero] at hadd; exact hsum_le.trans hadd

/-- **Local chart asymptotic bound for `I^{A,\mathrm{loc}}_\nu` — critical zero at the origin**:
under the local coordinate hypotheses with `4q \leq d`, `q \geq 1`, and positive bounded Lipschitz
damping `\Gamma`, `|I^{A,\mathrm{loc}}_\nu - \nu^{-1} I_0^{\mathrm{loc}}(F_g/\Gamma)| \leq
C \chi_{d, 4q}(\nu)` uniformly for `\nu \in (0, 1/2]`. -/
theorem localChart_damped_critical_asymptotic_bound
    {D : Set (EuclideanSpace ℝ (Fin d))} (hD_open : IsOpen D) (hD_bdd : Bornology.IsBounded D)
    (hD_unit : ∀ x ∈ D, ‖x‖ < 1) (h0D : (0 : EuclideanSpace ℝ (Fin d)) ∈ D)
    {Ω F_g Γ : EuclideanSpace ℝ (Fin d) → ℝ} (hΩ : ContDiff ℝ 5 Ω) (hΩ0 : Ω 0 = 0)
    (hFg : ContDiff ℝ 2 F_g) (hsupp_sub : tsupport F_g ⊆ D)
    {γ_min γ_max L_Γ : ℝ} (hγ_min : 0 < γ_min) (hγ_le : γ_min ≤ γ_max) (hL_Γ : 0 ≤ L_Γ)
    (hΓ_bd : ∀ z, γ_min ≤ Γ z ∧ Γ z ≤ γ_max) (hΓ_lip : ∀ y₁ y₂, |Γ y₁ - Γ y₂| ≤ L_Γ * ‖y₁ - y₂‖)
    {q c_low c_up : ℝ} (hq : 1 ≤ q) (hc_low : 0 < c_low) (hc_up : 0 < c_up)
    (hdq : 4 * q ≤ (d : ℝ)) (hgrad_lower : ∀ x ∈ D, c_low * ‖x‖ ^ q ≤ ‖gradient Ω x‖)
    (hgrad_upper : ∀ x ∈ D, ‖gradient Ω x‖ ≤ c_up * ‖x‖)
    (hD_prop : ∀ x ∈ D, zeroLevelSet Ω ∩ frontier D = ∅ ∨
      Metric.infDist x (zeroLevelSet Ω ∩ D) < Metric.infDist x (zeroLevelSet Ω ∩ frontier D)) :
    ∃ C > 0, ∀ {ν : ℝ}, 0 < ν → ν ≤ 1 / 2 →
      |localChartDampedIntegral D Ω F_g Γ ν -
        ν⁻¹ * localChartAsymptoticIntegral hD_open hΩ (fun x ↦ F_g x / Γ x)| ≤
        C * chiFactor (d : ℝ) (4 * q) ν := by
  classical
  have hq_pos : 0 < q := lt_of_lt_of_le zero_lt_one hq
  have hd1 : 1 ≤ d := Nat.succ_le_of_lt (Nat.cast_pos.mp (show (0 : ℝ) < d by linarith))
  have hΓ_cont := continuous_of_abs_sub_le_mul_norm hL_Γ hΓ_lip
  let K := tsupport F_g; let V₁ := (volume (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1)).toReal
  have hK_comp : IsCompact K := hD_bdd.isCompact_closure.of_isClosed_subset
    (isClosed_tsupport F_g) (hsupp_sub.trans subset_closure)
  obtain ⟨r_K, hr_K_pos, hr_K_sub⟩ := hK_comp.exists_thickening_subset_open hD_open hsupp_sub
  let K₁ := Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) 1 ∩
    closure (Metric.thickening (r_K / 2) K)
  have hK₁_comp : IsCompact K₁ := (isCompact_closedBall 0 1).inter_right isClosed_closure
  have hK₁_sub : K₁ ⊆ D := closedBall_inter_closure_thickening_subset hr_K_pos hr_K_sub
  obtain ⟨r_0, hr_0_pos, hr_0_sub⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (hD_open.mem_nhds h0D)
  let β : ℝ := min (r_0 / 3) (1 / 4); have hβ_pos : 0 < β := lt_min (by positivity) (by norm_num)
  have h2β_sub : Metric.closedBall 0 (2 * β) ⊆ D := (Metric.closedBall_subset_closedBall
    (by linarith [min_le_left (r_0 / 3) (1 / 4), hr_0_pos])).trans hr_0_sub
  obtain ⟨M_F, Θ, C_fib, hM_F_pos, hΘ_pos, hΘ_cap, hC_fib_pos, hF_bd, hinj_Θ, hμ_nn_Θ, htub_Θ,
      hfib_bound⟩ := exists_damped_tubular_params hD_open hD_bdd hΩ hd1 hFg hsupp_sub
    hγ_min hγ_le hL_Γ hΓ_bd hΓ_lip (Θ_cap := min (1 / (2 * (c_up + 1))) (r_K / (4 * (c_up + 1))))
    (lt_min (by positivity) (by positivity))
  obtain ⟨C_bar, hC_bar_pos, hbar_bound⟩ := gradientFlow_barrier_rpow hD_open hD_unit h0D hΩ hΩ0
    hq hc_low hgrad_lower hD_prop hΘ_pos hβ_pos h2β_sub
  obtain ⟨C_rad, hC_rad_pos, hrad_outer⟩ :=
    dyadic_outer_rpow_lintegral_le hd1 (α := 4 * q) hdq (R := 1) zero_lt_one
  obtain ⟨C_sdiff, hC_sdiff_pos, hsdiff_bound⟩ :=
    lintegral_regularZeroEuclidean_sdiff_ball_le hD_open hD_bdd hD_unit hΩ hd1 hq hc_low hc_up
      hgrad_lower hgrad_upper hK₁_comp hK₁_sub (p := 3 * q) (by linarith only [hq, hdq])
  obtain ⟨C_inter, hC_inter_pos, hinter_bound⟩ :=
    lintegral_regularZeroEuclidean_inter_ball_le hD_open hD_bdd hD_unit hΩ hd1 hq hc_low hc_up
      hgrad_lower hgrad_upper hK₁_comp hK₁_sub (p := q) (by linarith only [hq, hdq])
  have hstep_half : ∀ {x₀ : EuclideanSpace ℝ (Fin d)}, x₀ ∈ D → ∀ {θ : ℝ}, |θ| < Θ →
      |θ| * ‖normalVec Ω x₀‖ ≤ (1 / 2) * ‖x₀‖ := fun {x₀} hx₀ {θ} hθ ↦ by
    have hΘc : Θ * c_up ≤ 1 / 2 := by
      have := (le_div_iff₀ (by positivity : (0 : ℝ) < 2 * (c_up + 1))).mp
        (hΘ_cap.le.trans (min_le_left _ _)); nlinarith
    exact (mul_le_mul hθ.le (hgrad_upper _ hx₀) (norm_nonneg _) hΘ_pos.le).trans
      (by rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right hΘc (norm_nonneg _))
  have hstep_rK : ∀ {x₀ : EuclideanSpace ℝ (Fin d)}, x₀ ∈ D → ∀ {θ : ℝ}, |θ| < Θ →
      |θ| * ‖normalVec Ω x₀‖ < r_K / 2 := fun {x₀} hx₀ {θ} hθ ↦ by
    have hΘc : Θ * (4 * (c_up + 1)) < r_K :=
      (lt_div_iff₀ (by positivity : (0 : ℝ) < 4 * (c_up + 1))).mp
        (hΘ_cap.trans_le (min_le_right _ _))
    have hcup : c_up * ‖x₀‖ ≤ 2 * (c_up + 1) := by
      nlinarith [hD_unit _ hx₀, norm_nonneg x₀]
    exact (mul_le_mul hθ.le (hgrad_upper _ hx₀) (norm_nonneg _) hΘ_pos.le).trans_lt
      ((mul_le_mul_of_nonneg_left hcup hΘ_pos.le).trans_lt (by linarith only [hΘc]))
  have hgrad_ne : ∀ x ∈ D, x ≠ 0 → Ω x = 0 → gradient Ω x ≠ 0 := fun x hxD hx0 _ hg0 ↦ by
    have hlo := hgrad_lower x hxD; rw [hg0, norm_zero] at hlo
    linarith [mul_pos hc_low (Real.rpow_pos_of_pos (norm_pos_iff.mpr hx0) q)]
  obtain ⟨c_Ω, hc_Ω_pos, hc_Ω_bound⟩ :
      ∃ c_Ω > 0, ∀ x ∈ K \ (Metric.ball 0 β ∪ tubularNeighborhood D Ω Θ), c_Ω ≤ |Ω x| := by
    let S₀ : Set (EuclideanSpace ℝ (Fin d)) := K ∩ {x | β ≤ ‖x‖}
    have hS₀_closed : IsClosed S₀ :=
      hK_comp.isClosed.inter (isClosed_le continuous_const continuous_norm)
    have hK_S₀ : K \ (Metric.ball 0 β ∪ tubularNeighborhood D Ω Θ) ⊆ S₀ := fun x hx ↦
      ⟨hx.1, not_lt.mp fun hlt ↦ hx.2 (Or.inl (by rwa [Metric.mem_ball, dist_zero_right]))⟩
    by_cases hSigma₀_ne : (regularZeroEuclidean D Ω).Nonempty
    · obtain ⟨α, hα_mem, hα_prop⟩ := mem_tubularNeighborhood_of_infDist_le hD_open hD_unit h0D
        hΩ hΩ0 hq hc_low hgrad_lower hD_prop hSigma₀_ne hΘ_pos
      obtain ⟨c, hc, hbd⟩ := exists_pos_min_on_compact (continuous_abs.comp hΩ.continuous)
        (hK_comp.of_isClosed_subset
          (hS₀_closed.inter (isClosed_le (f := fun _ ↦ α * β ^ q) continuous_const
            (Metric.continuous_infDist_pt (regularZeroEuclidean D Ω))))
          fun _ hx ↦ hx.1.1) fun x hx ↦ abs_pos.mpr fun hΩx ↦ by
        have hβx : β ≤ ‖x‖ := hx.1.2
        have hx0 : x ≠ 0 := fun h0 ↦ by rw [h0, norm_zero] at hβx; linarith
        have hinf : α * β ^ q ≤ Metric.infDist x (regularZeroEuclidean D Ω) := hx.2
        rw [Metric.infDist_zero_of_mem (mem_regularZeroEuclidean.mpr
          ⟨hsupp_sub hx.1.1, hΩx, hgrad_ne x (hsupp_sub hx.1.1) hx0 hΩx⟩)] at hinf
        linarith [mul_pos hα_mem.1 (Real.rpow_pos_of_pos hβ_pos q)]
      exact ⟨c, hc, fun x hx ↦ hbd x ⟨hK_S₀ hx, not_lt.mp
        fun (hlt : Metric.infDist x (regularZeroEuclidean D Ω) < α * β ^ q) ↦
          hx.2 (Or.inr (hα_prop x (hsupp_sub hx.1) (norm_pos_iff.mp (lt_of_lt_of_le hβ_pos
            (hK_S₀ hx).2)) (lt_of_lt_of_le hlt (mul_le_mul_of_nonneg_left
              (Real.rpow_le_rpow hβ_pos.le (hK_S₀ hx).2 hq_pos.le) hα_mem.1.le)).le))⟩⟩
    · obtain ⟨c, hc, hbd⟩ := exists_pos_min_on_compact (continuous_abs.comp hΩ.continuous)
        (hK_comp.of_isClosed_subset hS₀_closed fun _ hx ↦ hx.1) fun x hx ↦
        abs_pos.mpr fun hΩx ↦ by
          have hβx : β ≤ ‖x‖ := hx.2
          have hx0 : x ≠ 0 := fun h0 ↦ by rw [h0, norm_zero] at hβx; linarith
          exact hSigma₀_ne ⟨x, mem_regularZeroEuclidean.mpr
            ⟨hsupp_sub hx.1, hΩx, hgrad_ne x (hsupp_sub hx.1) hx0 hΩx⟩⟩
      exact ⟨c, hc, fun x hx ↦ hbd x (hK_S₀ hx)⟩
  let κ : ℝ := min ((1 / 2) * (2 : ℝ) ^ (1 / (2 * q))) (((2 / 3) * β) * (2 : ℝ) ^ (1 / (2 * q)))
  have hκ_pos : 0 < κ := lt_min (by positivity) (by positivity)
  obtain ⟨C_χ, _, hχ_scale⟩ := chiFactor_scale_rpow_le (d := (d : ℝ)) hq hκ_pos
  have hmapD_K₁ : ∀ y : regularZeroEuclidean D Ω, y.1 ∈ K₁ →
      ∀ θ ∈ Ioo (-Θ) Θ, normalParamMap Ω (y.1, θ) ∈ D := fun y hyK₁ θ hθ ↦ by
    apply hr_K_sub; rw [Metric.mem_thickening_iff]
    have hstep : dist (normalParamMap Ω (y.1, θ)) y.1 < r_K / 2 := by
      rw [normalParamMap_def, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs]
      exact hstep_rK y.2.1 (abs_lt.mpr hθ)
    obtain ⟨z', hz'_th, hyz'⟩ := Metric.mem_closure_iff.mp hyK₁.2
      (r_K / 2 - dist (normalParamMap Ω (y.1, θ)) y.1) (sub_pos.mpr hstep)
    obtain ⟨w', hw'K, hz'w'⟩ := Metric.mem_thickening_iff.mp hz'_th
    exact ⟨w', hw'K, by
      linarith [dist_triangle (normalParamMap Ω (y.1, θ)) y.1 w',
        dist_triangle y.1 z' w', hyz', hz'w']⟩
  have hK_to_K₁ : ∀ {y : regularZeroEuclidean D Ω} {θ : ℝ}, |θ| < Θ →
      normalParamMap Ω (y.1, θ) ∈ K → y.1 ∈ K₁ := fun {y θ} hθ hxK ↦
    ⟨by rw [Metric.mem_closedBall, dist_zero_right]; exact (hD_unit y.1 y.2.1).le,
      subset_closure (Metric.mem_thickening_iff.mpr ⟨normalParamMap Ω (y.1, θ), hxK, by
        rw [normalParamMap_def, dist_comm, dist_eq_norm, add_sub_cancel_left, norm_smul,
          Real.norm_eq_abs]; exact hstep_rK y.2.1 hθ⟩)⟩
  have hnorm_bounds_tub : ∀ {y : regularZeroEuclidean D Ω} {θ : ℝ}, |θ| < Θ →
      (1 / 2) * ‖y.1‖ ≤ ‖normalParamMap Ω (y.1, θ)‖ ∧
      ‖normalParamMap Ω (y.1, θ)‖ ≤ (3 / 2) * ‖y.1‖ := fun {y θ} hθ ↦ by
    have hdiff : ‖normalParamMap Ω (y.1, θ) - y.1‖ ≤ (1 / 2) * ‖y.1‖ := by
      simpa [normalParamMap_def, norm_smul, Real.norm_eq_abs] using hstep_half y.2.1 hθ
    exact ⟨by have := norm_sub_norm_le y.1 (normalParamMap Ω (y.1, θ)); rw [norm_sub_rev] at this
              linarith,
      by have := norm_add_le y.1 (normalParamMap Ω (y.1, θ) - y.1); rw [add_sub_cancel] at this
         linarith⟩
  let C_ball1 := (M_F / γ_min ^ 2) * V₁ * κ ^ d
  let C_outer_const := (M_F / c_Ω ^ 2) * V₁ + (M_F / γ_min ^ 2) * V₁ * ((3 / 2 : ℝ) * κ) ^ d
  let C_outer_chi := (M_F / C_bar ^ 2) * C_rad * C_χ
  let C_fib_tot := C_fib * c_low ^ (-3 : ℝ) * C_sdiff * C_χ
  let C_tail := Real.pi * (M_F / γ_min) * c_low⁻¹ * C_inter * (κ ^ ((d : ℝ) - 2 * q) + 1)
  let C_all := (2 * C_ball1 + (C_outer_const + C_outer_chi) + C_fib_tot + C_tail + 1) / Real.log 2
  refine ⟨C_all, div_pos (by positivity) (Real.log_pos one_lt_two), fun {ν} hν0 hν_half ↦ ?_⟩
  let δ : ℝ := κ * ν ^ (1 / (2 * q))
  have hδ_pos : 0 < δ := mul_pos hκ_pos (Real.rpow_pos_of_pos hν0 _)
  have h2ν_pow_le1 : (2 * ν) ^ (1 / (2 * q)) ≤ 1 :=
    Real.rpow_le_one (by positivity) (by linarith) (by positivity)
  have hδ_half : δ ≤ 1 / 2 := calc
    δ ≤ ((1 / 2) * (2 : ℝ) ^ (1 / (2 * q))) * ν ^ (1 / (2 * q)) :=
          mul_le_mul_of_nonneg_right (min_le_left _ _) (by positivity)
    _ = (1 / 2) * (2 * ν) ^ (1 / (2 * q)) := by rw [mul_assoc, ← Real.mul_rpow zero_le_two hν0.le]
    _ ≤ 1 / 2 := by nlinarith [h2ν_pow_le1]
  have hδ_β : (3 / 2 : ℝ) * δ ≤ β := by
    have h1 : δ ≤ (((2 / 3) * β) * (2 : ℝ) ^ (1 / (2 * q))) * ν ^ (1 / (2 * q)) :=
      mul_le_mul_of_nonneg_right (min_le_right _ _) (Real.rpow_nonneg hν0.le (1 / (2 * q)))
    have h2 : (3 / 2 : ℝ) * (((2 / 3) * β) * (2 : ℝ) ^ (1 / (2 * q)) * ν ^ (1 / (2 * q))) =
        β * (2 * ν) ^ (1 / (2 * q)) := by
      have : (3 / 2 : ℝ) * (2 / 3 * β) = β := by ring
      rw [← mul_assoc, ← mul_assoc, this, mul_assoc, ← Real.mul_rpow zero_le_two hν0.le]
    nlinarith [h1, h2, h2ν_pow_le1, hβ_pos]
  have hexp_nn : 0 ≤ (d : ℝ) / (2 * q) - 2 := by
    have : 2 ≤ (d : ℝ) / (2 * q) := by rw [le_div_iff₀ (by positivity)]; linarith
    linarith
  have hδ_rpow_nu : ∀ {r : ℝ}, 0 < r → (r * δ) ^ d * ν ^ (-2 : ℝ) ≤ (r * κ) ^ d := fun {r} _ ↦ by
    have hpow : (r * δ) ^ d = (r * κ) ^ d * ν ^ ((d : ℝ) / (2 * q)) := by
      rw [show r * δ = (r * κ) * ν ^ (1 / (2 * q)) by dsimp only [δ]; ring, mul_pow,
        ← Real.rpow_natCast (ν ^ (1 / (2 * q))) d, ← Real.rpow_mul hν0.le]; congr 2; ring
    rw [hpow, mul_assoc, ← Real.rpow_add hν0,
      show (d : ℝ) / (2 * q) + (-2 : ℝ) = (d : ℝ) / (2 * q) - 2 by ring]
    exact (mul_le_mul_of_nonneg_left (Real.rpow_le_one hν0.le (by linarith) hexp_nn)
      (by positivity)).trans_eq (mul_one _)
  let S_δ : Set (regularZeroEuclidean D Ω) := {y | y.1 ∈ K₁ \ Metric.ball 0 δ}
  have hS_δ_comp : IsCompact S_δ := isCompact_regularZeroEuclidean_of_compact hD_open hΩ
    (hK₁_comp.diff isOpen_ball) (sdiff_subset.trans hK₁_sub) fun x hx hΩx ↦ hgrad_ne x
      (hK₁_sub hx.1) (fun h0 ↦ by rw [h0] at hx; exact hx.2 (Metric.mem_ball_self hδ_pos)) hΩx
  let g_damp : EuclideanSpace ℝ (Fin d) → ℝ := fun x ↦ F_g x / (Ω x ^ 2 + ν ^ 2 * Γ x ^ 2)
  have hg_int_D := integrableOn_damped hD_unit hΩ.continuous hFg.continuous hΓ_cont hγ_min
    (fun z ↦ (hΓ_bd z).1) hν0
  let _ := euclideanHypersurfaceChartedSpace hD_open hΩ
  let _ : MeasurableSpace (regularZeroEuclidean D Ω) := borel _
  have _ : BorelSpace (regularZeroEuclidean D Ω) := ⟨rfl⟩
  let μ_S := euclideanHypersurfaceMeasure hD_open hΩ
  have _ : IsLocallyFiniteMeasure μ_S := isLocallyFiniteMeasure_euclideanHypersurface hD_open hΩ
  let hc3_nn : ℝ := C_fib * c_low ^ (-3 : ℝ)
  have hdom_cont : Continuous (fun y : regularZeroEuclidean D Ω ↦ hc3_nn * ‖y.1‖ ^ (-3 * q)) :=
    continuous_const.mul (Continuous.rpow_const (continuous_norm.comp continuous_subtype_val)
      fun y ↦ Or.inl (norm_ne_zero_iff.mpr fun h0 ↦ y.2.2.2 (norm_le_zero_iff.mp
        ((hgrad_upper y.1 y.2.1).trans_eq (by rw [h0, norm_zero, mul_zero])))))
  let W_δ := {x ∈ tubularNeighborhood D Ω Θ |
    ∃ y ∈ S_δ, ∃ θ ∈ Ioo (-Θ) Θ, normalParamMap Ω (y.1, θ) = x}
  let I_δ_zero : ℝ := Real.pi * ∫ y in S_δ, (F_g y.1 / Γ y.1) / ‖normalVec Ω y.1‖ ∂μ_S
  obtain ⟨hW_δ_meas, hfib_raw⟩ := tubular_damped_sub_asymptotic hΩ hFg hΓ_cont hγ_min
    (fun z ↦ (hΓ_bd z).1) hν0 hΘ_pos μ_S hinj_Θ hμ_nn_Θ htub_Θ hS_δ_comp
    (fun y hy _ hθ ↦ hmapD_K₁ y hy.1 _ hθ) hg_int_D
    (hdom_cont.continuousOn.integrableOn_compact hS_δ_comp)
    (fun y ↦ mul_nonneg (by positivity) (Real.rpow_nonneg (norm_nonneg y.1) _)) fun y hy ↦ by
      have hy_pos : 0 < ‖y.1‖ := by
        have h := hy.2; rw [Metric.mem_ball, dist_zero_right] at h; linarith
      have hN_pow : ‖normalVec Ω y.1‖ ^ (-3 : ℝ) ≤ c_low ^ (-3 : ℝ) * ‖y.1‖ ^ (-3 * q) := by
        rw [show -3 * q = -(3 * q) by ring, Real.rpow_neg (norm_nonneg _),
          Real.rpow_neg hc_low.le, Real.rpow_neg hy_pos.le, ← mul_inv]
        refine inv_anti₀ (by positivity) ?_
        have hpow3 := Real.rpow_le_rpow (z := (3 : ℝ))
          (mul_nonneg hc_low.le (Real.rpow_nonneg hy_pos.le q))
          (hgrad_lower y.1 y.2.1) (by norm_num)
        rwa [Real.mul_rpow hc_low.le (Real.rpow_nonneg hy_pos.le q), ← Real.rpow_mul hy_pos.le,
          show q * 3 = 3 * q by ring] at hpow3
      exact (hfib_bound y.1 y.2.1 y.2.2.1 y.2.2.2 hν0).trans
        ((mul_le_mul_of_nonneg_left hN_pow hC_fib_pos.le).trans_eq (by ring))
  have hsdiff' : ∫⁻ y in S_δ, ENNReal.ofReal (‖y.1‖ ^ (-3 * q)) ∂μ_S ≤
      ENNReal.ofReal (C_sdiff * chiFactor (d : ℝ) (4 * q) δ) := by
    have h := hsdiff_bound δ ⟨hδ_pos, hδ_half⟩
    rwa [show -(3 * q) = -3 * q by ring, show 3 * q + q = 4 * q by ring] at h
  have hfib_int_diff : |(∫ x in W_δ, g_damp x) - ν⁻¹ * I_δ_zero| ≤
      C_fib_tot * chiFactor (d : ℝ) (4 * q) ν :=
    (hfib_raw.trans (setIntegral_const_mul_le_of_lintegral
      ((continuous_norm.comp continuous_subtype_val).measurable.pow_const (-3 * q))
      (fun y ↦ Real.rpow_nonneg (norm_nonneg y.1) _) (by positivity)
      (mul_nonneg hC_sdiff_pos.le (chiFactor_nonneg _ _ _)) hsdiff')).trans
      ((mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hχ_scale hν0 hν_half)
        hC_sdiff_pos.le) (by positivity)).trans_eq (by dsimp only [C_fib_tot, hc3_nn]; ring))
  let 𝔇₁ := D ∩ Metric.ball 0 δ; let 𝔇₂ := (D \ Metric.ball 0 δ) \ W_δ
  let 𝔇₃ := (D \ Metric.ball 0 δ) ∩ W_δ
  have h𝔇₂_meas : MeasurableSet 𝔇₂ := (hD_open.measurableSet.diff measurableSet_ball).diff hW_δ_meas
  have h𝔇₃_meas : MeasurableSet 𝔇₃ :=
    (hD_open.measurableSet.diff measurableSet_ball).inter hW_δ_meas
  have hI_split : localChartDampedIntegral D Ω F_g Γ ν =
      (∫ x in 𝔇₁, g_damp x) + (∫ x in 𝔇₂, g_damp x) + (∫ x in 𝔇₃, g_damp x) := by
    have hun : 𝔇₁ ∪ 𝔇₂ ∪ 𝔇₃ = D := by
      ext x; simp only [𝔇₁, 𝔇₂, 𝔇₃, mem_union, mem_inter_iff, Set.mem_sdiff, Metric.mem_ball]; tauto
    have hdisj12 : Disjoint 𝔇₁ 𝔇₂ := disjoint_left.mpr fun _ h1 h2 ↦ h2.1.2 h1.2
    have hdisj123 : Disjoint (𝔇₁ ∪ 𝔇₂) 𝔇₃ := disjoint_union_left.mpr
      ⟨disjoint_left.mpr fun _ h1 h3 ↦ h3.1.2 h1.2, disjoint_left.mpr fun _ h2 h3 ↦ h2.2 h3.2⟩
    rw [localChartDampedIntegral_def]; change ∫ x in D, g_damp x = _
    rw [← hun, setIntegral_union hdisj123 h𝔇₃_meas
        (hg_int_D.mono_set (union_subset inter_subset_left (sdiff_subset.trans sdiff_subset)))
        (hg_int_D.mono_set (inter_subset_left.trans sdiff_subset)),
      setIntegral_union hdisj12 h𝔇₂_meas (hg_int_D.mono_set inter_subset_left)
        (hg_int_D.mono_set (sdiff_subset.trans sdiff_subset))]
  have hball_le : ∀ {S : Set (EuclideanSpace ℝ (Fin d))}, S ⊆ D → ∀ {r : ℝ}, 0 < r →
      |∫ x in S ∩ Metric.ball 0 (r * δ), g_damp x| ≤ (M_F / γ_min ^ 2) * V₁ * (r * κ) ^ d :=
    fun {S} hSD {r} hr ↦
      (abs_setIntegral_damped_inter_ball_le hSD Ω F_g Γ hM_F_pos.le (fun x _ ↦ hF_bd x)
        hγ_min (fun x _ ↦ (hΓ_bd x).1) (mul_pos hr hδ_pos) hν0).trans
        (by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left (hδ_rpow_nu hr) (by positivity))
  have hI₁_bound : |∫ x in 𝔇₁, g_damp x| ≤ C_ball1 := by
    simpa only [𝔇₁, one_mul, C_ball1] using hball_le Subset.rfl zero_lt_one
  have hnot_Wδ : ∀ {x}, x ∈ 𝔇₂ → (3 / 2) * δ ≤ ‖x‖ → x ∈ K → x ∉ tubularNeighborhood D Ω Θ := by
    rintro x hx hx_ge hxK ⟨_, x₀, hx₀, θ, hθ, rfl⟩
    have hy_K₁ := hK_to_K₁ (y := ⟨x₀, hx₀⟩) (abs_lt.mpr hθ) hxK
    have hup := (hnorm_bounds_tub (y := ⟨x₀, hx₀⟩) (abs_lt.mpr hθ)).2
    exact hx.2 ⟨⟨hmapD_K₁ ⟨x₀, hx₀⟩ hy_K₁ θ hθ, x₀, hx₀, θ, hθ, rfl⟩,
      ⟨x₀, hx₀⟩, ⟨hy_K₁, by rw [Metric.mem_ball, dist_zero_right]; linarith⟩, θ, hθ, rfl⟩
  have hI₂_bound : |∫ x in 𝔇₂, g_damp x| ≤
      C_outer_const + C_outer_chi * chiFactor (d : ℝ) (4 * q) ν := by
    have hsplit2 : ∫ x in 𝔇₂, g_damp x =
        (∫ x in 𝔇₂ \ Metric.ball 0 β, g_damp x) + (∫ x in 𝔇₂ ∩ Metric.ball 0 β, g_damp x) := by
      conv_lhs => rw [← sdiff_union_inter 𝔇₂ (Metric.ball 0 β)]
      exact setIntegral_union disjoint_sdiff_inter (h𝔇₂_meas.inter measurableSet_ball)
        (hg_int_D.mono_set (sdiff_subset.trans (sdiff_subset.trans sdiff_subset)))
        (hg_int_D.mono_set (inter_subset_left.trans (sdiff_subset.trans sdiff_subset)))
    have hb2_out := abs_setIntegral_damped_outer_le
      (sdiff_subset.trans (sdiff_subset.trans sdiff_subset)) hD_unit Ω F_g Γ Subset.rfl
      hM_F_pos.le hF_bd hγ_min (fun z ↦ (hΓ_bd z).1) hc_Ω_pos
      (fun x hx ↦ hc_Ω_bound x ⟨hx.2, fun hm ↦ hm.elim hx.1.2 (hnot_Wδ hx.1.1 (by
        have h := hx.1.2; rw [Metric.mem_ball, dist_zero_right] at h; linarith) hx.2)⟩) hν0
    have hb2_in : |∫ x in 𝔇₂ ∩ Metric.ball 0 β, g_damp x| ≤
        C_outer_chi * chiFactor (d : ℝ) (4 * q) ν +
          (M_F / γ_min ^ 2) * V₁ * ((3 / 2 : ℝ) * κ) ^ d := by
      let B_mid := Metric.ball (0 : EuclideanSpace ℝ (Fin d)) ((3 / 2) * δ)
      rw [← sdiff_union_inter (𝔇₂ ∩ Metric.ball 0 β) B_mid,
        setIntegral_union disjoint_sdiff_inter
          ((h𝔇₂_meas.inter measurableSet_ball).inter measurableSet_ball)
          (hg_int_D.mono_set (sdiff_subset.trans (inter_subset_left.trans
            (sdiff_subset.trans sdiff_subset))))
          (hg_int_D.mono_set (inter_subset_left.trans
            (inter_subset_left.trans (sdiff_subset.trans sdiff_subset))))]
      have hmid_ball := hball_le (S := 𝔇₂ ∩ Metric.ball 0 β)
        (inter_subset_left.trans (sdiff_subset.trans sdiff_subset)) (by norm_num : (0 : ℝ) < 3 / 2)
      let S_ann := Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1 \ Metric.ball 0 δ
      have hpt_ann : ∀ x ∈ (𝔇₂ ∩ Metric.ball 0 β) \ B_mid,
          |g_damp x| ≤ (M_F / C_bar ^ 2) * ‖x‖ ^ (-4 * q) := fun x hx ↦ by
        by_cases hxK : x ∈ K
        · have hx_pos : 0 < ‖x‖ := by
            have h1 := hx.1.1.1.2; rw [Metric.mem_ball, dist_zero_right] at h1; linarith
          have hx_mid : (3 / 2) * δ ≤ ‖x‖ := by
            have h1 := hx.2; rw [Metric.mem_ball, dist_zero_right] at h1; linarith
          have hΩ_sq : C_bar ^ 2 * ‖x‖ ^ (4 * q) ≤ Ω x ^ 2 + ν ^ 2 * Γ x ^ 2 := by
            have h1 := pow_le_pow_left₀ (by positivity)
              (hbar_bound x ⟨hx.1.2, hnot_Wδ hx.1.1 hx_mid hxK⟩) 2
            rw [sq_abs, mul_pow, ← Real.rpow_natCast (‖x‖ ^ (2 * q)) 2,
              ← Real.rpow_mul hx_pos.le, show (2 * q) * (2 : ℕ) = 4 * q by ring] at h1
            linarith [mul_nonneg (sq_nonneg ν) (sq_nonneg (Γ x))]
          have hden : 0 < Ω x ^ 2 + ν ^ 2 * Γ x ^ 2 := by
            have := mul_pos (sq_pos_of_pos hν0) (sq_pos_of_pos (lt_of_lt_of_le hγ_min (hΓ_bd x).1))
            linarith [sq_nonneg (Ω x)]
          dsimp only [g_damp]; rw [abs_div, abs_of_pos hden, show (-4 : ℝ) * q = -(4 * q) by ring,
            Real.rpow_neg hx_pos.le, div_eq_mul_inv]
          exact (div_le_div₀ (by positivity) (hF_bd x) (by positivity) hΩ_sq).trans_eq (by
            field_simp [hC_bar_pos.ne', (Real.rpow_pos_of_pos hx_pos (4 * q)).ne'])
        · dsimp only [g_damp]; rw [image_eq_zero_of_notMem_tsupport hxK, zero_div, abs_zero]
          positivity
      have hrad_δ : ∫⁻ x in S_ann, ENNReal.ofReal (‖x‖ ^ (-4 * q)) ≤
          ENNReal.ofReal (C_rad * chiFactor (d : ℝ) (4 * q) δ) := by
        simpa only [neg_mul] using hrad_outer δ ⟨hδ_pos, by rw [min_self]; exact hδ_half⟩
      have hfar_grad : |∫ x in (𝔇₂ ∩ Metric.ball 0 β) \ B_mid, g_damp x| ≤
          C_outer_chi * chiFactor (d : ℝ) (4 * q) ν :=
        (abs_setIntegral_le_mul_of_lintegral (B := S_ann)
          ((h𝔇₂_meas.inter measurableSet_ball).diff measurableSet_ball)
          (fun x hx ↦ ⟨Metric.mem_ball.mpr (by rw [dist_zero_right]; exact hD_unit x hx.1.1.1.1),
            hx.1.1.1.2⟩)
          (hg_int_D.mono_set (sdiff_subset.trans (inter_subset_left.trans
            (sdiff_subset.trans sdiff_subset))))
          (measurable_norm.pow_const (-4 * q)) (fun _ ↦ by positivity)
          (by positivity : 0 ≤ M_F / C_bar ^ 2)
          (mul_nonneg hC_rad_pos.le (chiFactor_nonneg _ _ _)) hpt_ann hrad_δ).trans
          ((mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hχ_scale hν0 hν_half)
            hC_rad_pos.le) (by positivity)).trans_eq (by dsimp only [C_outer_chi]; ring))
      exact (abs_add_le _ _).trans (add_le_add hfar_grad hmid_ball)
    rw [hsplit2]
    exact (abs_add_le _ _).trans ((add_le_add hb2_out hb2_in).trans_eq (by
      dsimp only [C_outer_const]; ring))
  have hI₃_W_diff : |(∫ x in 𝔇₃, g_damp x) - ∫ x in W_δ, g_damp x| ≤ C_ball1 := by
    have hsub_W : W_δ ⊆ D := fun _ hx ↦ hx.1.1
    have hun : 𝔇₃ ∪ (W_δ ∩ Metric.ball 0 δ) = W_δ := by
      ext x; simp only [𝔇₃, mem_union, mem_inter_iff, Set.mem_sdiff]
      exact ⟨fun h ↦ h.elim (fun h1 ↦ h1.2) (fun h2 ↦ h2.1), fun hx ↦
        if hb : x ∈ Metric.ball 0 δ then Or.inr ⟨hx, hb⟩ else Or.inl ⟨⟨hsub_W hx, hb⟩, hx⟩⟩
    have hun_int : ∫ x in W_δ, g_damp x =
        (∫ x in 𝔇₃, g_damp x) + (∫ x in W_δ ∩ Metric.ball 0 δ, g_damp x) := by
      conv_lhs => rw [← hun]
      exact setIntegral_union (disjoint_left.mpr fun _ h1 h2 ↦ h1.1.2 h2.2)
        (hW_δ_meas.inter measurableSet_ball)
        (hg_int_D.mono_set (inter_subset_left.trans sdiff_subset))
        (hg_int_D.mono_set (inter_subset_left.trans hsub_W))
    rw [abs_sub_comm, show (∫ x in W_δ, g_damp x) - ∫ x in 𝔇₃, g_damp x =
      ∫ x in W_δ ∩ Metric.ball 0 δ, g_damp x by rw [hun_int]; ring]
    simpa only [one_mul, C_ball1] using hball_le (S := W_δ) hsub_W zero_lt_one
  let S_in : Set (regularZeroEuclidean D Ω) := {y | y.1 ∈ K₁ ∩ Metric.ball 0 δ}
  have hS_in_meas : MeasurableSet S_in :=
    (hK₁_comp.isClosed.measurableSet.inter measurableSet_ball).preimage
      continuous_subtype_val.measurable
  let h₀ : regularZeroEuclidean D Ω → ℝ := fun y ↦ (F_g y.1 / Γ y.1) / ‖normalVec Ω y.1‖
  have hh₀_cont : Continuous h₀ := ((hFg.continuous.div hΓ_cont fun x ↦
    (lt_of_lt_of_le hγ_min (hΓ_bd x).1).ne').comp continuous_subtype_val).div
    (continuous_norm.comp ((continuous_normalVec hΩ).comp continuous_subtype_val))
    fun y ↦ norm_ne_zero_iff.mpr y.2.2.2
  have hc_h0_nn : 0 ≤ (M_F / γ_min) * c_low⁻¹ :=
    mul_nonneg (div_nonneg hM_F_pos.le hγ_min.le) (inv_nonneg.mpr hc_low.le)
  have hinter' : ∫⁻ y in S_in, ENNReal.ofReal (‖y.1‖ ^ (-q)) ∂μ_S ≤
      ENNReal.ofReal (C_inter * δ ^ ((d : ℝ) - 2 * q)) := by
    have h := hinter_bound δ ⟨hδ_pos, hδ_half⟩
    rwa [show (d : ℝ) - q - q = (d : ℝ) - 2 * q by ring] at h
  have hh₀_bd : ∀ y : regularZeroEuclidean D Ω,
      |h₀ y| ≤ ((M_F / γ_min) * c_low⁻¹) * ‖y.1‖ ^ (-q) := fun y ↦ by
    have hy_pos : 0 < ‖y.1‖ := norm_pos_iff.mpr fun h0 ↦ y.2.2.2 (norm_le_zero_iff.mp
      ((hgrad_upper y.1 y.2.1).trans_eq (by rw [h0, norm_zero, mul_zero])))
    have hnorm_pos : 0 < ‖normalVec Ω y.1‖ := by rw [normalVec_def]; exact norm_pos_iff.mpr y.2.2.2
    have hFG : |F_g y.1 / Γ y.1| ≤ M_F / γ_min := by
      rw [abs_div, abs_of_pos (lt_of_lt_of_le hγ_min (hΓ_bd y.1).1)]
      exact div_le_div₀ hM_F_pos.le (hF_bd y.1) hγ_min (hΓ_bd y.1).1
    dsimp only [h₀]; rw [abs_div, abs_of_pos hnorm_pos, Real.rpow_neg hy_pos.le]
    exact (div_le_div₀ (by positivity) hFG (by positivity) (hgrad_lower y.1 y.2.1)).trans_eq
      (by ring)
  have hint_S_in : IntegrableOn h₀ S_in μ_S :=
    (integrableOn_const_mul_of_lintegral
      ((measurable_norm.comp continuous_subtype_val.measurable).pow_const (-q))
      (fun y ↦ Real.rpow_nonneg (norm_nonneg y.1) _) hc_h0_nn hinter').mono'
      hh₀_cont.measurable.aestronglyMeasurable (ae_of_all _ fun y ↦ by
        rw [Real.norm_eq_abs]; exact hh₀_bd y)
  have hI₀_split : localChartAsymptoticIntegral hD_open hΩ (fun x ↦ F_g x / Γ x) - I_δ_zero =
      Real.pi * ∫ y in S_in, h₀ y ∂μ_S := by
    have hsupp_h₀ : Function.support h₀ ⊆ S_δ ∪ S_in := fun y hy ↦ by
      have hyK₁ := hK_to_K₁ (y := y) (θ := 0) (by rwa [abs_zero])
        (by simpa [normalParamMap_def] using subset_tsupport F_g fun h0 ↦ hy (by simp [h₀, h0]))
      exact if hb : y.1 ∈ Metric.ball 0 δ then Or.inr ⟨hyK₁, hb⟩ else Or.inl ⟨hyK₁, hb⟩
    have huniv_eq : ∫ y : regularZeroEuclidean D Ω, h₀ y ∂μ_S = ∫ y in S_δ ∪ S_in, h₀ y ∂μ_S :=
      (setIntegral_eq_integral_of_forall_compl_eq_zero fun y hy ↦ by
        by_contra hne; exact hy (hsupp_h₀ hne)).symm
    have hdisj : Disjoint S_δ S_in := disjoint_left.mpr fun _ h1 h2 ↦ h1.2 h2.2
    rw [localChartAsymptoticIntegral_def]
    change Real.pi * ∫ y, h₀ y ∂μ_S - Real.pi * ∫ y in S_δ, h₀ y ∂μ_S = _
    rw [huniv_eq, setIntegral_union hdisj hS_in_meas
      (hh₀_cont.continuousOn.integrableOn_compact hS_δ_comp) hint_S_in]; ring
  have htail_bound :
      |ν⁻¹ * (I_δ_zero - localChartAsymptoticIntegral hD_open hΩ (fun x ↦ F_g x / Γ x))| ≤
        C_tail := by
    rw [abs_mul, abs_sub_comm I_δ_zero _, hI₀_split, abs_of_pos (inv_pos.mpr hν0),
      abs_mul, abs_of_pos Real.pi_pos]
    have hint_in_le := abs_setIntegral_le_mul_of_lintegral hS_in_meas Subset.rfl hint_S_in
      ((measurable_norm.comp continuous_subtype_val.measurable).pow_const (-q))
      (fun y ↦ Real.rpow_nonneg (norm_nonneg y.1) _) hc_h0_nn
      (mul_nonneg hC_inter_pos.le (Real.rpow_nonneg hδ_pos.le _)) (fun y _ ↦ hh₀_bd y) hinter'
    have hnu_δ : ν⁻¹ * δ ^ ((d : ℝ) - 2 * q) ≤ κ ^ ((d : ℝ) - 2 * q) + 1 := by
      have hpow : δ ^ ((d : ℝ) - 2 * q) =
          κ ^ ((d : ℝ) - 2 * q) * ν ^ ((d : ℝ) / (2 * q) - 1) := by
        dsimp only [δ]; rw [Real.mul_rpow hκ_pos.le (Real.rpow_nonneg hν0.le _),
          ← Real.rpow_mul hν0.le]; congr 2; field_simp [hq_pos.ne']
      calc ν⁻¹ * δ ^ ((d : ℝ) - 2 * q)
          = κ ^ ((d : ℝ) - 2 * q) * (ν ^ (-1 : ℝ) * ν ^ ((d : ℝ) / (2 * q) - 1)) := by
            rw [hpow, Real.rpow_neg_one]; ring
        _ = κ ^ ((d : ℝ) - 2 * q) * ν ^ ((d : ℝ) / (2 * q) - 2) := by
            rw [← Real.rpow_add hν0]; congr 2; ring
        _ ≤ κ ^ ((d : ℝ) - 2 * q) * 1 := mul_le_mul_of_nonneg_left
            (Real.rpow_le_one hν0.le (by linarith) hexp_nn) (by positivity)
        _ ≤ κ ^ ((d : ℝ) - 2 * q) + 1 := by linarith
    calc ν⁻¹ * (Real.pi * |∫ y in S_in, h₀ y ∂μ_S|)
        ≤ ν⁻¹ * (Real.pi * ((M_F / γ_min) * c_low⁻¹ * (C_inter * δ ^ ((d : ℝ) - 2 * q)))) := by
          gcongr
      _ ≤ C_tail := (mul_le_mul_of_nonneg_left hnu_δ (by positivity)).trans_eq' (by ring)
  have hsum : |localChartDampedIntegral D Ω F_g Γ ν -
        ν⁻¹ * localChartAsymptoticIntegral hD_open hΩ (fun x ↦ F_g x / Γ x)| ≤
      (2 * C_ball1 + C_outer_const + C_tail) +
        (C_outer_chi + C_fib_tot) * chiFactor (d : ℝ) (4 * q) ν := by
    rw [show localChartDampedIntegral D Ω F_g Γ ν -
          ν⁻¹ * localChartAsymptoticIntegral hD_open hΩ (fun x ↦ F_g x / Γ x) =
        (∫ x in 𝔇₁, g_damp x) + (∫ x in 𝔇₂, g_damp x) +
          ((∫ x in 𝔇₃, g_damp x) - ∫ x in W_δ, g_damp x) +
          ((∫ x in W_δ, g_damp x) - ν⁻¹ * I_δ_zero) +
          (ν⁻¹ * (I_δ_zero - localChartAsymptoticIntegral hD_open hΩ (fun x ↦ F_g x / Γ x))) by
      rw [hI_split]; ring]
    linarith only [abs_sum5_le (a := ∫ x in 𝔇₁, g_damp x) (b := ∫ x in 𝔇₂, g_damp x)
      (c := (∫ x in 𝔇₃, g_damp x) - ∫ x in W_δ, g_damp x)
      (d := (∫ x in W_δ, g_damp x) - ν⁻¹ * I_δ_zero)
      (e := ν⁻¹ * (I_δ_zero - localChartAsymptoticIntegral hD_open hΩ (fun x ↦ F_g x / Γ x))),
      hI₁_bound, hI₂_bound, hI₃_W_diff, hfib_int_diff, htail_bound]
  exact hsum.trans ((add_mul_chiFactor_le_div_log_two (d := d) (q := q) hν0 hν_half
    (by positivity : 0 ≤ 2 * C_ball1 + C_outer_const + C_tail)
    (by positivity : 0 ≤ C_outer_chi + C_fib_tot)).trans_eq (by dsimp only [C_all]; ring))

end LocalDampedBounds

section GlobalDampedAsymptotics

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [MetricSpace M] [ChartedSpace H M] [I.Boundaryless] [IsManifold I 1 M]
  [IsManifold I 5 M] [CompactSpace M] [SecondCountableTopology M]
  [MeasurableSpace M] [BorelSpace M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I 2 E (fun x : M ↦ TangentSpace I x)]
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]
  [IsRiemannianManifold I M]

/-- **Global asymptotic expansion for `I^A_\nu` (`Section 1.1`)**: for
variable positive `C^2` damping `\Gamma_A` on a closed Riemannian manifold with `d \geq 4q` and
degeneracy bound `\eqref{grad_cond_manifold}`, `I^A_\nu(F, \Omega, \Gamma_A) = \nu^{-1}
I_0(F / \Gamma_A, \Omega) + O(\chi_{d, 4q}(\nu))`. -/
theorem singularIntegralA_asymptotic
    {F Ω ΓA : M → ℝ} (hF : ContMDiff I 𝓘(ℝ) 2 F) (hΩ : ContMDiff I 𝓘(ℝ) 5 Ω)
    (hΓA : ContMDiff I 𝓘(ℝ) 2 ΓA) (hΓA_pos : ∀ x : M, 0 < ΓA x)
    {q C_deg : ℝ} (hq : 1 ≤ q) (hC_deg : 0 < C_deg)
    (hdq : 4 * q ≤ (Module.finrank ℝ E : ℝ))
    (hdeg : HasDegeneracyLowerBound (I := I) Ω C_deg q) :
    ∃ C > 0, ∀ {ν : ℝ}, 0 < ν → ν ≤ 1 / 2 →
      |singularIntegralA I M F Ω ΓA ν -
        ν⁻¹ * asymptoticIntegral I M toContMDiffRiemannianMetric
          (fun x ↦ F x / ΓA x) Ω hΩ| ≤
        C * chiFactor (Module.finrank ℝ E : ℝ) (4 * q) ν := by
  classical
  rcases isEmpty_or_nonempty M with hemp | _
  · refine ⟨1, zero_lt_one, fun {ν} _ _ ↦ ?_⟩
    have hA0 : singularIntegralA I M F Ω ΓA ν = 0 := by
      change ∫ x : M, F x / (Ω x ^ 2 + ν ^ 2 * ΓA x ^ 2) ∂TauCeti.riemannianVolume I M = 0
      exact integral_of_isEmpty
    have hemp_reg : IsEmpty (regularZeroSet I Ω) := ⟨fun y ↦ hemp.false y.1⟩
    have hI0 : asymptoticIntegral I M toContMDiffRiemannianMetric
        (fun x ↦ F x / ΓA x) Ω hΩ = 0 := by
      change Real.pi * ∫ y : regularZeroSet I Ω,
        (F y.1 / ΓA y.1) / covectorNormGrad (I := I) Ω y.1
        ∂regularZeroVolume toContMDiffRiemannianMetric hΩ = 0
      rw [integral_of_isEmpty, mul_zero]
    rw [hA0, hI0, mul_zero, sub_zero, abs_zero, one_mul]; exact chiFactor_nonneg _ _ _
  obtain ⟨x_min, _, hΓA_min⟩ :=
    isCompact_univ.exists_isMinOn Set.univ_nonempty hΓA.continuous.continuousOn
  obtain ⟨x_max, _, hΓA_max⟩ :=
    isCompact_univ.exists_isMaxOn Set.univ_nonempty hΓA.continuous.continuousOn
  let γ_min := ΓA x_min; let γ_max := ΓA x_max
  have hγ_min : 0 < γ_min := hΓA_pos x_min
  have hγ_le : γ_min ≤ γ_max := hΓA_max (mem_univ x_min)
  let d := finrank ℝ E
  obtain ⟨W_deg, hW_deg_open, haW_deg, hW_prop⟩ := exists_degenerate_open_cover hΩ hC_deg hdeg
  choose U_of hU_open haU _ r_of D_of hD_open_of Ωloc_of hΩloc_of hr0_pos hr0_half hDbdd
    hDunit hball_D hK_D hD_ball hr0_targ hr0_W hΩ_agree hD_prop hrep using
    fun a : M ↦ exists_coord_representation_of_support_subset a a (mem_extChartAt_source a)
      (hW_deg_open a) (haW_deg a) hΩ
  let U'_of : M → Set M := fun a ↦ U_of a ∩ (chartCoordInv I a a '' Metric.ball 0 (r_of a / 4))
  have hU'_open : ∀ a : M, IsOpen (U'_of a) := fun a ↦ (hU_open a).inter (by
    have him : chartCoordInv I a a '' Metric.ball (0 : EuclideanSpace ℝ (Fin d)) (r_of a / 4) =
        (extChartAt I a).source ∩ chartCoordMap I a a ⁻¹' Metric.ball 0 (r_of a / 4) := by
      ext x; simp only [Set.mem_image, Set.mem_inter_iff, Set.mem_preimage]
      refine ⟨?_, fun ⟨hx_src, hxB⟩ ↦ ⟨chartCoordMap I a a x, hxB, chartCoordInv_leftInv hx_src⟩⟩
      rintro ⟨y, hyB, rfl⟩
      have hyV := hr0_targ a (Metric.ball_subset_closedBall
        (Metric.ball_subset_ball (by linarith [hr0_pos a]) hyB))
      exact ⟨chartCoordInv_mapsTo a a hyV, by rwa [chartCoordMap_rightInv hyV]⟩
    rw [him]; exact (continuousOn_chartCoordMap a a).isOpen_inter_preimage
      (isOpen_extChartAt_source a) Metric.isOpen_ball)
  obtain ⟨n, c, ρ, hρ5, hρ_sub, hρ_sum⟩ := exists_c5_partition_of_unity I U'_of fun a ↦
    (hU'_open a).mem_nhds ⟨haU a, 0, Metric.mem_ball_self (div_pos (hr0_pos a) (by norm_num)),
      chartCoordInv_zero (mem_extChartAt_source a)⟩
  have hF_div : ContMDiff I 𝓘(ℝ) 2 (fun x ↦ F x / ΓA x) :=
    hF.div₀ hΓA (fun x ↦ (hΓA_pos x).ne')
  have hpiece_bound : ∀ i : Fin n, ∃ C_i > 0, ∀ {ν : ℝ}, 0 < ν → ν ≤ 1 / 2 →
      |singularIntegralA I M (fun x ↦ F x * ρ i x) Ω ΓA ν -
        ν⁻¹ * asymptoticIntegral I M toContMDiffRiemannianMetric
          (fun x ↦ (F x / ΓA x) * ρ i x) Ω hΩ| ≤
        C_i * chiFactor (d : ℝ) (4 * q) ν := fun i ↦ by
    let a := c i; let ψ_inv := chartCoordInv I a a; let r₀ := r_of a
    have hD_targ : D_of a ⊆ chartCoordTarget I a a := (hD_ball a).trans
      (Metric.ball_subset_closedBall.trans
        ((Metric.closedBall_subset_closedBall (by linarith [hr0_pos a])).trans (hr0_targ a)))
    obtain ⟨χ, hχ_cd', hχ_one, _, hχ_supp, hχ_Icc⟩ :=
      (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin d))
        r₀).exists_contMDiff_one_nhds_tsupport_subset
        (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin d))) Metric.isOpen_ball
        (Metric.closedBall_subset_ball (by linarith [hr0_pos a] : r₀ < 3 * r₀ / 2))
    have hχ_cd : ContDiff ℝ 2 χ := (contMDiff_iff_contDiff.mp hχ_cd').of_le (by simp)
    let Γ_loc : EuclideanSpace ℝ (Fin d) → ℝ := fun z ↦
      χ z * (if z ∈ chartCoordTarget I a a then ΓA (ψ_inv z) else γ_min) + (1 - χ z) * γ_min
    have hΓ_loc_bd : ∀ z, γ_min ≤ Γ_loc z ∧ Γ_loc z ≤ γ_max := fun z ↦ by
      have hv : γ_min ≤ (if z ∈ chartCoordTarget I a a then ΓA (ψ_inv z) else γ_min) ∧
          (if z ∈ chartCoordTarget I a a then ΓA (ψ_inv z) else γ_min) ≤ γ_max := by
        split_ifs
        · exact ⟨hΓA_min (mem_univ _), hΓA_max (mem_univ _)⟩
        · exact ⟨le_rfl, hγ_le⟩
      have hχ0 := (hχ_Icc z).1; have hχ1 := (hχ_Icc z).2
      dsimp only [Γ_loc]; constructor <;> nlinarith [hv.1, hv.2]
    have hΓ_loc_cd : ContDiff ℝ 2 Γ_loc := by
      have _ : IsManifold I 2 M := IsManifold.of_le (n := 5) (by norm_cast : (2 : ℕ∞ω) ≤ 5)
      rw [contDiff_iff_contDiffAt]; intro z
      by_cases hz : z ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin d)) (3 * r₀ / 2)
      · have hev : Γ_loc =ᶠ[𝓝 z] fun y ↦ χ y * ΓA (ψ_inv y) + (1 - χ y) * γ_min := by
          filter_upwards [Metric.isOpen_ball.mem_nhds hz] with y hy
          have hyT := hr0_targ a (Metric.ball_subset_closedBall
            (Metric.ball_subset_ball (by linarith [hr0_pos a]) hy))
          simp only [Γ_loc, hyT, ↓reduceIte]
        have hzT := hr0_targ a (Metric.ball_subset_closedBall
          (Metric.ball_subset_ball (by linarith [hr0_pos a]) hz))
        have hΓA_at : ContDiffAt ℝ 2 (fun y ↦ ΓA (ψ_inv y)) z := contMDiffAt_iff_contDiffAt.mp
          ((hΓA.comp_contMDiffOn ((contMDiffOn_chartCoordInv a a).of_le
            (by norm_cast : (2 : ℕ∞ω) ≤ 5))).contMDiffAt
            ((isOpen_chartCoordTarget a a).mem_nhds hzT))
        exact ((hχ_cd.contDiffAt.mul hΓA_at).add
          ((contDiffAt_const.sub hχ_cd.contDiffAt).mul contDiffAt_const)).congr_of_eventuallyEq hev
      · exact (contDiffAt_const (c := γ_min)).congr_of_eventuallyEq (by
          filter_upwards [notMem_tsupport_iff_eventuallyEq.mp fun hm ↦ hz (hχ_supp hm)] with y hy0
          simp [Γ_loc, hy0])
    obtain ⟨B_d, hB_d⟩ := (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin d))
      (3 * r₀ / 2)).exists_bound_of_continuousOn
      (hΓ_loc_cd.fderiv_right (by norm_cast : (1 : WithTop ℕ∞) + 1 ≤ 2)).continuous.continuousOn
    let L_Γ := max B_d 0; have hL_Γ_nn : 0 ≤ L_Γ := le_max_right _ _
    have hΓ_loc_lip : ∀ y₁ y₂, |Γ_loc y₁ - Γ_loc y₂| ≤ L_Γ * ‖y₁ - y₂‖ := fun y₁ y₂ ↦ by
      have hbd := Convex.norm_image_sub_le_of_norm_fderiv_le
        (fun z _ ↦ (hΓ_loc_cd.differentiable (by decide) z).hasFDerivAt.differentiableAt)
        (fun z _ ↦ if hz : z ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) (3 * r₀ / 2)
          then (hB_d z hz).trans (le_max_left _ _) else by
            have hev : Γ_loc =ᶠ[𝓝 z] fun _ ↦ γ_min := by
              filter_upwards [notMem_tsupport_iff_eventuallyEq.mp
                fun hm ↦ hz (Metric.ball_subset_closedBall (hχ_supp hm))] with y hy0
              simp [Γ_loc, hy0]
            rw [hev.fderiv_eq, fderiv_const_apply, norm_zero]; exact hL_Γ_nn)
        convex_univ (mem_univ y₂) (mem_univ y₁)
      rwa [Real.norm_eq_abs] at hbd
    have hΓ_agree : ∀ y ∈ D_of a, Γ_loc y = ΓA (ψ_inv y) := fun y hyD ↦ by
      have hχ1 := hχ_one.self_of_nhdsSet y (Metric.ball_subset_closedBall (hD_ball a hyD))
      simp [Γ_loc, hD_targ hyD, hχ1]
    let g₁ : M → ℝ := fun x ↦ F x * ρ i x; let g₂ : M → ℝ := fun x ↦ (F x / ΓA x) * ρ i x
    have hg₁_cd : ContMDiff I 𝓘(ℝ) 2 g₁ := hF.mul ((hρ5 i).of_le (by norm_cast : (2 : ℕ∞ω) ≤ 5))
    have hg₂_cd : ContMDiff I 𝓘(ℝ) 2 g₂ :=
      hF_div.mul ((hρ5 i).of_le (by norm_cast : (2 : ℕ∞ω) ≤ 5))
    have hg₁_supp_U' : tsupport g₁ ⊆ U'_of a := tsupport_mul_subset_right.trans (hρ_sub i)
    obtain ⟨F_g, hFg_cd, hFg_supp, hFg_agree, _, _⟩ :=
      hrep a hg₁_cd (hg₁_supp_U'.trans inter_subset_left)
    obtain ⟨_, hFg2_cd, hFg2_supp, hFg2_agree, _, hFg2_asymp⟩ :=
      hrep a hg₂_cd ((tsupport_mul_subset_right.trans (hρ_sub i)).trans inter_subset_left)
    have hFg_supp_D : tsupport F_g ⊆ D_of a := hFg_supp.trans (hK_D a)
    have hloc_int2 := localChart_piece_integrable a (hD_open := hD_open_of a) hΩ (hΩloc_of a)
      hFg2_cd (hr0_pos a) (hr0_half a) (hDbdd a) (hDunit a) (hball_D a) (hK_D a) (hD_ball a)
      (hr0_targ a) (hr0_W a) (hΩ_agree a) hFg2_supp hq hC_deg hdq (hW_prop a).1 (hW_prop a).2
    have hasym_eq : asymptoticIntegral I M toContMDiffRiemannianMetric g₂ Ω hΩ =
        localChartAsymptoticIntegral (hD_open_of a) (hΩloc_of a) (fun z ↦ F_g z / Γ_loc z) := by
      rw [(hFg2_asymp hloc_int2).1, localChartAsymptoticIntegral_def,
        localChartAsymptoticIntegral_def]
      congr 2 with y; have hy_ball := hD_ball a y.2.1
      rw [hFg2_agree y.1 hy_ball, hFg_agree y.1 hy_ball, hΓ_agree y.1 y.2.1]
      dsimp only [g₁, g₂]; ring
    obtain ⟨C_chart, hC_chart_pos, hchart⟩ : ∃ C > 0, ∀ {ν : ℝ}, 0 < ν → ν ≤ 1 / 2 →
        |localChartDampedIntegral (D_of a) (Ωloc_of a) F_g Γ_loc ν -
          ν⁻¹ * localChartAsymptoticIntegral (hD_open_of a) (hΩloc_of a)
            (fun z ↦ F_g z / Γ_loc z)| ≤
          C * chiFactor (d : ℝ) (4 * q) ν := by
      by_cases ha_crit : a ∈ criticalZeroSet I Ω
      · obtain ⟨U_deg, hW_Udeg, hdeg_local⟩ := (hW_prop a).1 ha_crit
        have h0D : (0 : EuclideanSpace ℝ (Fin d)) ∈ D_of a :=
          hball_D a (Metric.mem_ball_self (div_pos (hr0_pos a) (by norm_num)))
        obtain ⟨hΩ0, hgrad0⟩ := localChart_critical_zero_and_grad0 a (mem_extChartAt_source a)
          (hD_open_of a) h0D hΩ ha_crit (fun y hy ↦ hΩ_agree a y (hD_ball a hy)) hD_targ
        obtain ⟨c_up, hc_up, hgrad_up⟩ := coord_grad_upper_bound (hΩloc_of a) hgrad0 (hr0_pos a)
        obtain ⟨c_low, hc_low, hgrad_lo⟩ := coord_grad_bounds_of_degeneracy a a
          (mem_extChartAt_source a) (hr0_pos a) (hr0_targ a) hΩ (hΩ_agree a) hC_deg hq
          (fun y hy ↦ hW_Udeg (hr0_W a ⟨y, Metric.ball_subset_closedBall
            (Metric.ball_subset_ball (by linarith [hr0_pos a]) hy), rfl⟩)) hdeg_local
        exact localChart_damped_critical_asymptotic_bound (hD_open_of a) (hDbdd a)
          (hDunit a) h0D (hΩloc_of a) hΩ0 hFg_cd hFg_supp_D hγ_min hγ_le hL_Γ_nn
          hΓ_loc_bd hΓ_loc_lip hq hc_low hc_up hdq
          (fun x hx ↦ hgrad_lo x (hD_ball a hx)) (fun x hx ↦ hgrad_up x (hD_ball a hx))
          (hD_prop a)
      · exact localChart_damped_noncritical_asymptotic_bound (hD_open_of a) (hDbdd a)
          (hDunit a) (hΩloc_of a) hFg_cd hFg_supp_D hγ_min hγ_le hL_Γ_nn hΓ_loc_bd hΓ_loc_lip
          (localChart_noncritical_of_disjoint a a hD_targ (hD_open_of a) (hΩloc_of a)
            (fun y hy ↦ hΩ_agree a y (hD_ball a hy)) fun y hy ↦ (hW_prop a).2 ha_crit _
            (hr0_W a ⟨y, Metric.ball_subset_closedBall
              (Metric.ball_subset_ball (by linarith [hr0_pos a]) (hD_ball a hy)), rfl⟩)) q
    refine ⟨C_chart, hC_chart_pos, fun {ν} hν0 hν_half ↦ ?_⟩
    have hsing_eq := ambient_singularIntegralA_eq_localChart a a (hD_open_of a) (hDbdd a) hD_targ
      (isCompact_closedBall 0 (r₀ / 4)) (hK_D a) hΩ.continuous hΓA.continuous
      (fun x ↦ (hΓA_pos x).ne') (hΩloc_of a).continuous hΓ_loc_cd.continuous
      (fun y ↦ (lt_of_lt_of_le hγ_min (hΓ_loc_bd y).1).ne')
      (fun y hyD ↦ hΩ_agree a y (hD_ball a hyD)) hΓ_agree hg₁_cd.continuous
      (hg₁_supp_U'.trans (inter_subset_right.trans (Set.image_mono Metric.ball_subset_closedBall)))
      hFg_cd.continuous (fun y hyD ↦ hFg_agree y (hD_ball a hyD)) hν0.ne'
    rw [hsing_eq, hasym_eq]; exact hchart hν0 hν_half
  choose C_of hC_pos_of hC_bound_of using hpiece_bound
  refine ⟨(∑ i : Fin n, C_of i) + 1,
    by linarith [Finset.sum_nonneg fun i (_ : i ∈ Finset.univ) ↦ (hC_pos_of i).le],
    fun {ν} hν0 hν_half ↦ ?_⟩
  have hsing_split : singularIntegralA I M F Ω ΓA ν =
      ∑ i : Fin n, singularIntegralA I M (fun x ↦ F x * ρ i x) Ω ΓA ν := by
    have _ := TauCeti.isLocallyFiniteMeasure_riemannianVolume (I := I) (M := M)
    have _ : IsFiniteMeasure (TauCeti.riemannianVolume I M) := CompactSpace.isFiniteMeasure
    have hint_piece : ∀ i ∈ (Finset.univ : Finset (Fin n)), Integrable
        (fun x : M ↦ (F x * ρ i x) / (Ω x ^ 2 + ν ^ 2 * ΓA x ^ 2))
        (TauCeti.riemannianVolume I M) := fun i _ ↦
      Continuous.integrable_of_hasCompactSupport
        ((hF.continuous.mul (hρ5 i).continuous).div
          ((hΩ.continuous.pow 2).add ((hΓA.continuous.pow 2).const_mul (ν ^ 2))) fun x ↦ by
            have := mul_pos (sq_pos_of_pos hν0) (sq_pos_of_pos (hΓA_pos x))
            linarith [sq_nonneg (Ω x)])
        (HasCompactSupport.of_compactSpace _)
    change (∫ x, F x / (Ω x ^ 2 + ν ^ 2 * ΓA x ^ 2) ∂TauCeti.riemannianVolume I M) =
      ∑ i : Fin n, ∫ x, (F x * ρ i x) / (Ω x ^ 2 + ν ^ 2 * ΓA x ^ 2)
        ∂TauCeti.riemannianVolume I M
    rw [← integral_finsetSum Finset.univ hint_piece]
    congr 1 with x; simp_rw [← Finset.sum_div, ← Finset.mul_sum, hρ_sum x, mul_one]
  have hasymp_split : asymptoticIntegral I M toContMDiffRiemannianMetric
        (fun x ↦ F x / ΓA x) Ω hΩ =
      ∑ i : Fin n, asymptoticIntegral I M toContMDiffRiemannianMetric
        (fun x ↦ (F x / ΓA x) * ρ i x) Ω hΩ := by
    have hint_piece : ∀ i ∈ (Finset.univ : Finset (Fin n)), Integrable
        (fun y : regularZeroSet I Ω ↦
          ((F y.1 / ΓA y.1) * ρ i y.1) / covectorNormGrad (I := I) Ω y.1)
        (regularZeroVolume toContMDiffRiemannianMetric hΩ) := fun i _ ↦
      integrable_asymptoticIntegrand (hF_div.mul ((hρ5 i).of_le (by norm_cast : (2 : ℕ∞ω) ≤ 5)))
        hΩ hq hC_deg hdq hdeg
    change Real.pi * ∫ y : regularZeroSet I Ω, (F y.1 / ΓA y.1) / covectorNormGrad (I := I) Ω y.1
        ∂regularZeroVolume toContMDiffRiemannianMetric hΩ =
      ∑ i : Fin n, Real.pi * ∫ y : regularZeroSet I Ω,
        ((F y.1 / ΓA y.1) * ρ i y.1) / covectorNormGrad (I := I) Ω y.1
        ∂regularZeroVolume toContMDiffRiemannianMetric hΩ
    rw [← Finset.mul_sum, ← integral_finsetSum Finset.univ hint_piece]
    congr 2 with y; rw [← Finset.sum_div, ← Finset.mul_sum, hρ_sum y.1, mul_one]
  rw [hsing_split, hasymp_split, Finset.mul_sum, ← Finset.sum_sub_distrib]
  calc |∑ i : Fin n, (singularIntegralA I M (fun x ↦ F x * ρ i x) Ω ΓA ν -
          ν⁻¹ * asymptoticIntegral I M toContMDiffRiemannianMetric
            (fun x ↦ (F x / ΓA x) * ρ i x) Ω hΩ)|
      ≤ ∑ i : Fin n, |singularIntegralA I M (fun x ↦ F x * ρ i x) Ω ΓA ν -
          ν⁻¹ * asymptoticIntegral I M toContMDiffRiemannianMetric
            (fun x ↦ (F x / ΓA x) * ρ i x) Ω hΩ| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i : Fin n, C_of i * chiFactor (d : ℝ) (4 * q) ν :=
        Finset.sum_le_sum fun i _ ↦ hC_bound_of i hν0 hν_half
    _ ≤ ((∑ i : Fin n, C_of i) + 1) * chiFactor (Module.finrank ℝ E : ℝ) (4 * q) ν := by
        rw [← Finset.sum_mul]; exact mul_le_mul_of_nonneg_right (by linarith)
          (chiFactor_nonneg _ _ _)

end GlobalDampedAsymptotics

section AsymptoticDivFun

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [MetricSpace M] [ChartedSpace H M] [I.Boundaryless] [IsManifold I 1 M]
  [IsManifold I 5 M] [SecondCountableTopology M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I 2 E (fun x : M ↦ TangentSpace I x)]

/-- Reparametrization identity for `I_0` under variable positive `C^5` damping `\Gamma_A`:
`I_0(F / \Gamma_A^2, \Omega / \Gamma_A) = I_0(F / \Gamma_A, \Omega)`. -/
theorem asymptoticIntegral_div_fun_eq
    {F Ω ΓA : M → ℝ} (hΩ : ContMDiff I 𝓘(ℝ) 5 Ω)
    (hΓA : ContMDiff I 𝓘(ℝ) 5 ΓA) (hΓA_pos : ∀ x : M, 0 < ΓA x)
    (hΩ' : ContMDiff I 𝓘(ℝ) 5 (fun x ↦ Ω x / ΓA x)) :
    asymptoticIntegral I M toContMDiffRiemannianMetric
        (fun x ↦ F x / ΓA x ^ 2) (fun x ↦ Ω x / ΓA x) hΩ' =
      asymptoticIntegral I M toContMDiffRiemannianMetric
        (fun x ↦ F x / ΓA x) Ω hΩ := by
  let Ω' : M → ℝ := fun x ↦ Ω x / ΓA x
  have hmv : ∀ x : M, Ω x = 0 → mvfderiv I Ω' x = (ΓA x)⁻¹ • mvfderiv I Ω x := fun x hΩx ↦ by
    have hdiv_eq : mvfderiv I Ω' x =
        (1 / ΓA x) • mvfderiv I Ω x - (Ω x / ΓA x ^ 2) • mvfderiv I ΓA x :=
      (((hΩ x).mdifferentiableAt (by decide)).hasMFDerivAt.div
        ((hΓA x).mdifferentiableAt (by decide)).hasMFDerivAt (hΓA_pos x).ne').mfderiv
    rw [hdiv_eq, hΩx, zero_div, zero_smul, sub_zero, one_div]
  have hcov : ∀ x : M, Ω x = 0 →
      covectorNormGrad (I := I) Ω' x = (ΓA x)⁻¹ * covectorNormGrad (I := I) Ω x := fun x hΩx ↦ by
    change ‖rieszDual (I := I) x (mvfderiv I Ω' x)‖ =
      (ΓA x)⁻¹ * ‖rieszDual (I := I) x (mvfderiv I Ω x)‖
    rw [hmv x hΩx, map_smul, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (hΓA_pos x).le)]
  have hset : ∀ x : M, x ∈ regularZeroSet I Ω' ↔ x ∈ regularZeroSet I Ω := fun x ↦ by
    simp only [mem_regularZeroSet]
    refine ⟨fun ⟨hΩ'x, hmv'⟩ ↦ ?_, fun ⟨hΩx, hmv0⟩ ↦ ?_⟩
    · have hΩx : Ω x = 0 := (div_eq_zero_iff.mp hΩ'x).resolve_right (hΓA_pos x).ne'
      exact ⟨hΩx, by rwa [hmv x hΩx, ne_eq, smul_eq_zero, inv_eq_zero,
        or_iff_right (hΓA_pos x).ne'] at hmv'⟩
    · exact ⟨by dsimp only [Ω']; rw [hΩx, zero_div], by rwa [hmv x hΩx, ne_eq, smul_eq_zero,
        inv_eq_zero, or_iff_right (hΓA_pos x).ne']⟩
  let N₁ := regularZeroSet I Ω'; let N₂ := regularZeroSet I Ω
  let FJ := Fin (finrank ℝ E - finrank ℝ ℝ) → ℝ; let J := 𝓘(ℝ, FJ)
  let _ := regularZeroChartedSpace hΩ'; let _ := regularZeroChartedSpace hΩ
  have _ : IsManifold J 1 N₁ := (isManifold_regularZeroSet hΩ').of_le (by norm_cast)
  have _ : IsManifold J 1 N₂ := (isManifold_regularZeroSet hΩ).of_le (by norm_cast)
  let _ : MeasurableSpace N₁ := borel N₁; let _ : MeasurableSpace N₂ := borel N₂
  have _ : BorelSpace N₁ := ⟨rfl⟩; have _ : BorelSpace N₂ := ⟨rfl⟩
  let g_met := toContMDiffRiemannianMetric (I := I) (E := E) (M := M)
  let _ : RiemannianBundle (fun y : N₁ ↦ TangentSpace J y) :=
    ⟨(regularZeroRiemannianMetric g_met hΩ').toRiemannianMetric⟩
  let _ : RiemannianBundle (fun y : N₂ ↦ TangentSpace J y) :=
    ⟨(regularZeroRiemannianMetric g_met hΩ).toRiemannianMetric⟩
  have h2_1 : IsContMDiffRiemannianBundle J 2 FJ (fun y : N₁ ↦ TangentSpace J y) :=
    ⟨_, (regularZeroRiemannianMetric g_met hΩ').contMDiff, fun _ _ _ ↦ rfl⟩
  have h2_2 : IsContMDiffRiemannianBundle J 2 FJ (fun y : N₂ ↦ TangentSpace J y) :=
    ⟨_, (regularZeroRiemannianMetric g_met hΩ).contMDiff, fun _ _ _ ↦ rfl⟩
  have _ : IsContinuousRiemannianBundle FJ (fun y : N₁ ↦ TangentSpace J y) :=
    (h2_1.of_le zero_le_two).toIsContinuousRiemannianBundle
  have _ : IsContinuousRiemannianBundle FJ (fun y : N₂ ↦ TangentSpace J y) :=
    (h2_2.of_le zero_le_two).toIsContinuousRiemannianBundle
  let Φ : N₁ → N₂ := fun y ↦ ⟨y.1, (hset y.1).mp y.2⟩
  let Ψ : N₂ → N₁ := fun y ↦ ⟨y.1, (hset y.1).mpr y.2⟩
  have hemb1 := isSmoothEmbedding_coe_regularZeroSet hΩ'
  have hemb2 := isSmoothEmbedding_coe_regularZeroSet hΩ
  have hΦ_diff : ContMDiff J J 1 Φ :=
    ((hemb2.of_le (by norm_cast : (1 : ℕ∞ω) ≤ 5)).contMDiff_iff_comp).mpr
      (hemb1.contMDiff.of_le (by norm_cast : (1 : ℕ∞ω) ≤ 5))
  have hΨ_diff : ContMDiff J J 1 Ψ :=
    ((hemb1.of_le (by norm_cast : (1 : ℕ∞ω) ≤ 5)).contMDiff_iff_comp).mpr
      (hemb2.contMDiff.of_le (by norm_cast : (1 : ℕ∞ω) ≤ 5))
  let e_hom : N₁ ≃ₜ N₂ := ⟨⟨Φ, Ψ, fun _ ↦ rfl, fun _ ↦ rfl⟩, hΦ_diff.continuous, hΨ_diff.continuous⟩
  have hΦ_iso : ∀ x : N₁, ∀ u v : TangentSpace J x,
      inner ℝ (mfderiv J J Φ x u) (mfderiv J J Φ x v) = inner ℝ u v := fun x u v ↦ by
    have hcomp := mfderiv_comp (I := J) (I' := J) (I'' := I) x
      ((hemb2.contMDiff (Φ x)).mdifferentiableAt (by decide))
      ((hΦ_diff x).mdifferentiableAt one_ne_zero)
    rw [show (Subtype.val : N₂ → M) ∘ Φ = (Subtype.val : N₁ → M) from rfl] at hcomp
    have hu := congrArg (fun L ↦ L u) hcomp; have hv := congrArg (fun L ↦ L v) hcomp
    simp only [ContinuousLinearMap.comp_apply] at hu hv
    change (g_met.pullback (Subtype.val : N₂ → M)
        (hemb2.contMDiff.of_le (by norm_cast : (2 + 1 : ℕ∞ω) ≤ 5))
        (fun y ↦ hemb2.isImmersion.mfderiv_injective (by norm_cast) y)).inner (Φ x)
        (mfderiv J J Φ x u) (mfderiv J J Φ x v) =
      (g_met.pullback (Subtype.val : N₁ → M)
        (hemb1.contMDiff.of_le (by norm_cast : (2 + 1 : ℕ∞ω) ≤ 5))
        (fun y ↦ hemb1.isImmersion.mfderiv_injective (by norm_cast) y)).inner x u v
    rw [ContMDiffRiemannianMetric.pullback_inner, ContMDiffRiemannianMetric.pullback_inner,
      ← hu, ← hv]
  have hint_eq := (e_hom.measurePreserving_riemannianVolume (I := J) (I' := J)
    hΦ_iso).integral_comp e_hom.measurableEmbedding
    (fun y : N₂ ↦ (F y.1 / ΓA y.1) / covectorNormGrad (I := I) Ω y.1)
  have hlhs_congr : ∫ y : N₁, (F y.1 / ΓA y.1 ^ 2) / covectorNormGrad (I := I) Ω' y.1
        ∂regularZeroVolume g_met hΩ' =
      ∫ y : N₁, (F (e_hom y).1 / ΓA (e_hom y).1) / covectorNormGrad (I := I) Ω (e_hom y).1
        ∂TauCeti.riemannianVolume J N₁ := by
    refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
    have hΩy : Ω y.1 = 0 :=
      (div_eq_zero_iff.mp ((mem_regularZeroSet I).mp y.2).1).resolve_right (hΓA_pos y.1).ne'
    change (F y.1 / ΓA y.1 ^ 2) / covectorNormGrad (I := I) Ω' y.1 =
      (F y.1 / ΓA y.1) / covectorNormGrad (I := I) Ω y.1
    rw [hcov y.1 hΩy]; field_simp [(hΓA_pos y.1).ne']
  change Real.pi * ∫ y : N₁, (F y.1 / ΓA y.1 ^ 2) / covectorNormGrad (I := I) Ω' y.1
      ∂regularZeroVolume g_met hΩ' =
    Real.pi * ∫ y : N₂, (F y.1 / ΓA y.1) / covectorNormGrad (I := I) Ω y.1
      ∂regularZeroVolume g_met hΩ
  rw [hlhs_congr, hint_eq]; rfl

end AsymptoticDivFun

end Papers.arxiv_2509_21604
