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

public import Papers.arxiv_2509_21604.ChartDecomposition

import TauCeti.Geometry.Manifold.Riemannian.Basic

/-!
# Local Chart Asymptotic Bound at a Critical Zero (`Section 3.1`–`3.3`)

Section 3 (`\label{delta_def}`–`\label{I_a_final}`) of Alexey Elokhin, *Asymptotics for a class of
singular integrals of quotients with highly degenerate denominators* (`arXiv:2509.21604v1`),
`integrals_en_7_.tex` lines 383–500:

* `Papers.arxiv_2509_21604.localChart_critical_asymptotic_bound`: proof of `\eqref{I_a_final}`
  for a chart centered at an isolated critical zero `0 \in \Psi \cap D` via the three-way
  decomposition `D = \mathfrak{D}_1 \cup \mathfrak{D}_2 \cup \mathfrak{D}_3` at scale
  `\delta = \kappa \nu^{1/(2q)}`.
-/

public section

open Bundle Filter MeasureTheory Metric Module Set
open scoped ContDiff ENNReal InnerProductSpace Manifold NNReal Topology

noncomputable section

namespace Papers.arxiv_2509_21604

section CriticalChartBound

variable {d : ℕ}

private lemma abs_setIntegral_le_setIntegral_of_subset {α : Type*} [MeasurableSpace α]
    {μ : Measure α} {A B : Set α} (hA : MeasurableSet A) (hAB : A ⊆ B)
    {g h : α → ℝ} (hg : IntegrableOn g A μ) (hh : IntegrableOn h B μ)
    (hh_nn : ∀ x, 0 ≤ h x) (hgh : ∀ x ∈ A, |g x| ≤ h x) :
    |∫ x in A, g x ∂μ| ≤ ∫ x in B, h x ∂μ := by
  calc |∫ x in A, g x ∂μ|
      ≤ ∫ x in A, |g x| ∂μ := abs_integral_le_integral_abs
    _ ≤ ∫ x in A, h x ∂μ := setIntegral_mono_on hg.abs (hh.mono_set hAB) hA hgh
    _ ≤ ∫ x in B, h x ∂μ :=
      setIntegral_mono_set hh (ae_of_all _ hh_nn) (Eventually.of_forall hAB)

private lemma localChart_critical_asymptotic_bound_step
    {D : Set (EuclideanSpace ℝ (Fin d))} (hD_open : IsOpen D)
    (hD_unit : ∀ x ∈ D, ‖x‖ < 1)
    (Ω F_g : EuclideanSpace ℝ (Fin d) → ℝ)
    (hΩ : ContDiff ℝ 5 Ω) (hFg : ContDiff ℝ 2 F_g)
    {q c_low c_up : ℝ} (hq : 1 ≤ q) (hc_low : 0 < c_low)
    (hdq : 4 * q ≤ (d : ℝ))
    (hgrad_lower : ∀ x ∈ D, c_low * ‖x‖ ^ q ≤ ‖gradient Ω x‖)
    (hgrad_upper : ∀ x ∈ D, ‖gradient Ω x‖ ≤ c_up * ‖x‖)
    {K K₁ : Set (EuclideanSpace ℝ (Fin d))} (hK₁_comp : IsCompact K₁) (hK₁_sub : K₁ ⊆ D)
    (hsupp_K : tsupport F_g ⊆ K)
    {M_F β Θ C_fib C_bar C_rad C_sdiff C_inter c_Ω C_χ κ : ℝ}
    (hM_F_pos : 0 < M_F) (hF_bound : ∀ x, |F_g x| ≤ M_F)
    (hβ_pos : 0 < β) (hΘ_pos : 0 < Θ)
    (hC_fib_pos : 0 < C_fib) (hC_bar_pos : 0 < C_bar) (hC_rad_pos : 0 < C_rad)
    (hC_sdiff_pos : 0 < C_sdiff) (hC_inter_pos : 0 < C_inter) (hc_Ω_pos : 0 < c_Ω)
    (hC_χ_pos : 0 < C_χ) (hκ_pos : 0 < κ)
    (hκ_le1 : κ ≤ (1 / 2) * (2 : ℝ) ^ (1 / (2 * q)))
    (hκ_le2 : κ ≤ ((2 / 3) * β) * (2 : ℝ) ^ (1 / (2 * q)))
    (hinj_Θ : InjOn (normalParamMap Ω) (regularZeroEuclidean D Ω ×ˢ Ioo (-Θ) Θ))
    (hμ_nn_Θ : ∀ x₀ ∈ D, ∀ θ ∈ Ioo (-Θ) Θ, 0 ≤ normalJacobianFactor Ω x₀ θ)
    (htub_Θ : ∀ (f : EuclideanSpace ℝ (Fin d) → ℝ≥0∞), Measurable f →
      ∫⁻ x in tubularNeighborhood D Ω Θ, f x =
        ∫⁻ y : regularZeroEuclidean D Ω, (∫⁻ θ in Ioo (-Θ) Θ,
          D.indicator (fun z ↦
            ENNReal.ofReal (‖normalVec Ω y.1‖ * normalJacobianFactor Ω y.1 θ) * f z)
            (normalParamMap Ω (y.1, θ))) ∂euclideanHypersurfaceMeasure hD_open hΩ)
    (hfib_bound : ∀ x₀ ∈ D, Ω x₀ = 0 → normalVec Ω x₀ ≠ 0 → ∀ {ν ρ : ℝ}, 0 < ν →
      |fiberOscillatoryIntegral Ω F_g x₀ Θ ρ ν -
        ν⁻¹ * Real.pi * Real.exp (-|ρ|) * (F_g x₀ / ‖normalVec Ω x₀‖)| ≤
        C_fib * ‖normalVec Ω x₀‖ ^ (-3 : ℝ))
    (hbar_bound : ∀ x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin d)) β \ tubularNeighborhood D Ω Θ,
      C_bar * ‖x‖ ^ (2 * q) ≤ |Ω x|)
    (hrad_outer : ∀ r ∈ Ioc (0 : ℝ) (min (1 / 2) (1 / 2)),
      ∫⁻ x in Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1 \ Metric.ball 0 r,
        ENNReal.ofReal (‖x‖ ^ (-(4 * q))) ≤
        ENNReal.ofReal (C_rad * chiFactor (d : ℝ) (4 * q) r))
    (hsdiff_bound : ∀ δ ∈ Ioc (0 : ℝ) (1 / 2),
      ∫⁻ y : regularZeroEuclidean D Ω in {y | y.1 ∈ K₁ \ Metric.ball 0 δ},
        ENNReal.ofReal (‖y.1‖ ^ (-(3 * q))) ∂euclideanHypersurfaceMeasure hD_open hΩ ≤
        ENNReal.ofReal (C_sdiff * chiFactor (d : ℝ) (3 * q + q) δ))
    (hinter_bound : ∀ δ ∈ Ioc (0 : ℝ) (1 / 2),
      ∫⁻ y : regularZeroEuclidean D Ω in {y | y.1 ∈ K₁ ∩ Metric.ball 0 δ},
        ENNReal.ofReal (‖y.1‖ ^ (-q)) ∂euclideanHypersurfaceMeasure hD_open hΩ ≤
        ENNReal.ofReal (C_inter * δ ^ ((d : ℝ) - q - q)))
    (hc_Ω_bound : ∀ x ∈ K \ (Metric.ball 0 β ∪ tubularNeighborhood D Ω Θ), c_Ω ≤ |Ω x|)
    (hχ_scale : ∀ {ν : ℝ}, 0 < ν → ν ≤ 1 / 2 →
      chiFactor (d : ℝ) (4 * q) (κ * ν ^ (1 / (2 * q))) ≤
        C_χ * chiFactor (d : ℝ) (4 * q) ν)
    (hK₁_reg : ∀ x ∈ K₁, x ≠ 0 → Ω x = 0 → gradient Ω x ≠ 0)
    (hmapD_K₁ : ∀ (y : regularZeroEuclidean D Ω), y.1 ∈ K₁ →
      ∀ θ ∈ Ioo (-Θ) Θ, normalParamMap Ω (y.1, θ) ∈ D)
    (hK_to_K₁ : ∀ {y : regularZeroEuclidean D Ω} {θ : ℝ},
      |θ| < Θ → normalParamMap Ω (y.1, θ) ∈ K → y.1 ∈ K₁)
    (hnorm_bounds_tub : ∀ {y : regularZeroEuclidean D Ω} {θ : ℝ}, |θ| < Θ →
      (1 / 2) * ‖y.1‖ ≤ ‖normalParamMap Ω (y.1, θ)‖ ∧
      ‖normalParamMap Ω (y.1, θ)‖ ≤ (3 / 2) * ‖y.1‖)
    (hμ_p_cont : Continuous (fun p : regularZeroEuclidean D Ω × ℝ ↦
      normalJacobianFactor Ω p.1.1 p.2))
    {ν ρ : ℝ} (hν0 : 0 < ν) (hν_half : ν ≤ 1 / 2) :
    let V₁ := (volume (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1)).toReal
    let C_ball1 := M_F * V₁ * κ ^ d
    let C_outer := (M_F / c_Ω ^ 2) * V₁ + (M_F / C_bar ^ 2) * C_rad * C_χ +
      M_F * V₁ * ((3 / 2 : ℝ) * κ) ^ d
    let C_fib_tot := C_fib * c_low ^ (-3 : ℝ) * C_sdiff * C_χ
    let C_tail := Real.pi * M_F * c_low⁻¹ * C_inter * (κ ^ ((d : ℝ) - 2 * q) + 1)
    let C_all := (2 * C_ball1 + C_outer + C_fib_tot + C_tail + 1) / Real.log 2
    |localChartSingularIntegral D Ω F_g ρ ν -
      ν⁻¹ * Real.exp (-|ρ|) * localChartAsymptoticIntegral hD_open hΩ F_g| ≤
      C_all * chiFactor (d : ℝ) (4 * q) ν := by
  intro V₁ C_ball1 C_outer C_fib_tot C_tail C_all
  have hq_pos : 0 < q := by linarith
  let δ : ℝ := κ * ν ^ (1 / (2 * q))
  have hδ_pos : 0 < δ := mul_pos hκ_pos (Real.rpow_pos_of_pos hν0 _)
  have h2ν_le1 : 2 * ν ≤ 1 := by linarith
  have h2ν_pow_le1 : (2 * ν) ^ (1 / (2 * q)) ≤ 1 :=
    Real.rpow_le_one (by positivity) h2ν_le1 (by positivity)
  have hδ_half : δ ≤ 1 / 2 := by
    calc δ ≤ ((1 / 2) * (2 : ℝ) ^ (1 / (2 * q))) * ν ^ (1 / (2 * q)) :=
          mul_le_mul_of_nonneg_right hκ_le1 (by positivity)
      _ = (1 / 2) * ((2 : ℝ) ^ (1 / (2 * q)) * ν ^ (1 / (2 * q))) := by ring
      _ = (1 / 2) * (2 * ν) ^ (1 / (2 * q)) := by
          rw [← Real.mul_rpow zero_le_two hν0.le]
      _ ≤ (1 / 2) * 1 := mul_le_mul_of_nonneg_left h2ν_pow_le1 (by norm_num)
      _ = 1 / 2 := mul_one _
  have hδ_β : (3 / 2 : ℝ) * δ ≤ β := by
    calc (3 / 2 : ℝ) * δ ≤ (3 / 2 : ℝ) * (((2 / 3) * β) * (2 : ℝ) ^ (1 / (2 * q)) *
            ν ^ (1 / (2 * q))) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_right hκ_le2 (by positivity)) (by norm_num)
      _ = β * ((2 : ℝ) ^ (1 / (2 * q)) * ν ^ (1 / (2 * q))) := by ring
      _ = β * (2 * ν) ^ (1 / (2 * q)) := by rw [← Real.mul_rpow zero_le_two hν0.le]
      _ ≤ β * 1 := mul_le_mul_of_nonneg_left h2ν_pow_le1 hβ_pos.le
      _ = β := mul_one _
  have hδ_rpow_nu : ∀ {r : ℝ}, 0 < r →
      (r * δ) ^ d * ν ^ (-2 : ℝ) ≤ (r * κ) ^ d := by
    intro r hr
    have hpow : (r * δ) ^ d = (r * κ) ^ d * ν ^ ((d : ℝ) / (2 * q)) := by
      have heq : r * δ = (r * κ) * ν ^ (1 / (2 * q)) := by dsimp only [δ]; ring
      rw [heq, mul_pow, ← Real.rpow_natCast (ν ^ (1 / (2 * q))) d,
        ← Real.rpow_mul hν0.le]
      congr 2; ring
    have hexp_nn : 0 ≤ (d : ℝ) / (2 * q) - 2 := by
      have : 2 ≤ (d : ℝ) / (2 * q) := by
        rw [le_div_iff₀ (by positivity)]
        linarith
      linarith
    have hnu_le1 : ν ^ ((d : ℝ) / (2 * q) - 2) ≤ 1 :=
      Real.rpow_le_one hν0.le (by linarith) hexp_nn
    rw [hpow, mul_assoc, ← Real.rpow_add hν0,
      show (d : ℝ) / (2 * q) + (-2 : ℝ) = (d : ℝ) / (2 * q) - 2 by ring]
    calc (r * κ) ^ d * ν ^ ((d : ℝ) / (2 * q) - 2) ≤ (r * κ) ^ d * 1 :=
          mul_le_mul_of_nonneg_left hnu_le1 (by positivity)
      _ = (r * κ) ^ d := mul_one _
  let S_δ : Set (regularZeroEuclidean D Ω) :=
    {y : regularZeroEuclidean D Ω | y.1 ∈ K₁ \ Metric.ball 0 δ}
  have hS_δ_comp : IsCompact S_δ := by
    refine isCompact_regularZeroEuclidean_of_compact hD_open hΩ
      (hK₁_comp.diff isOpen_ball) (sdiff_subset.trans hK₁_sub) ?_
    intro x hx hΩx
    refine hK₁_reg x hx.1 ?_ hΩx
    intro h0; rw [h0] at hx; exact hx.2 (Metric.mem_ball_self hδ_pos)
  have hS_δ_meas :
      let _ : MeasurableSpace (regularZeroEuclidean D Ω) := borel (regularZeroEuclidean D Ω)
      MeasurableSet S_δ := by
    let _ : MeasurableSpace (regularZeroEuclidean D Ω) := borel (regularZeroEuclidean D Ω)
    have _ : BorelSpace (regularZeroEuclidean D Ω) := ⟨rfl⟩
    exact hS_δ_comp.isClosed.measurableSet
  let g_osc : EuclideanSpace ℝ (Fin d) → ℝ := fun x ↦
    (F_g x * Real.cos (ρ * ν⁻¹ * Ω x)) / (Ω x ^ 2 + ν ^ 2)
  have hg_cont : Continuous g_osc :=
    Continuous.div (by fun_prop) (by fun_prop) (fun x ↦ by positivity)
  have hD_sub_ball1 : D ⊆ Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) 1 := by
    intro x hx; rw [Metric.mem_closedBall, dist_zero_right]; exact (hD_unit x hx).le
  have hg_int_D : IntegrableOn g_osc D :=
    (hg_cont.continuousOn.integrableOn_compact (isCompact_closedBall 0 1)).mono_set hD_sub_ball1
  have hg_int_tub : IntegrableOn g_osc (tubularNeighborhood D Ω Θ) :=
    hg_int_D.mono_set (fun _ hx ↦ hx.1)
  let _ : MeasurableSpace (regularZeroEuclidean D Ω) := borel (regularZeroEuclidean D Ω)
  have _ : BorelSpace (regularZeroEuclidean D Ω) := ⟨rfl⟩
  have _ : IsLocallyFiniteMeasure (euclideanHypersurfaceMeasure hD_open hΩ) := by
    let _ := euclideanHypersurfaceChartedSpace hD_open hΩ
    have _ := isManifold_regularZeroEuclidean hD_open hΩ
    have _ : IsManifold 𝓘(ℝ, Fin (d - 1) → ℝ) 1 (regularZeroEuclidean D Ω) :=
      (isManifold_regularZeroEuclidean hD_open hΩ).of_le (by norm_cast)
    let _ : RiemannianBundle
        (fun y : regularZeroEuclidean D Ω ↦ TangentSpace 𝓘(ℝ, Fin (d - 1) → ℝ) y) :=
      ⟨(euclideanHypersurfaceMetric hD_open hΩ).toRiemannianMetric⟩
    have h2 : IsContMDiffRiemannianBundle 𝓘(ℝ, Fin (d - 1) → ℝ) 2 (Fin (d - 1) → ℝ)
        (fun y : regularZeroEuclidean D Ω ↦ TangentSpace 𝓘(ℝ, Fin (d - 1) → ℝ) y) :=
      ⟨fun y ↦ (euclideanHypersurfaceMetric hD_open hΩ).inner y,
        (euclideanHypersurfaceMetric hD_open hΩ).contMDiff, fun _ _ _ ↦ rfl⟩
    have _ : IsContinuousRiemannianBundle (Fin (d - 1) → ℝ)
        (fun y : regularZeroEuclidean D Ω ↦ TangentSpace 𝓘(ℝ, Fin (d - 1) → ℝ) y) :=
      (h2.of_le zero_le_two).toIsContinuousRiemannianBundle
    rw [euclideanHypersurfaceMeasure_eq_riemannianVolume hD_open hΩ]
    infer_instance
  obtain ⟨hW_δ_meas, hW_δ_fub⟩ := tubular_setIntegral_eq hΩ hΘ_pos
    (euclideanHypersurfaceMeasure hD_open hΩ) hinj_Θ hμ_nn_Θ htub_Θ
    hS_δ_comp (fun y hy _ hθ ↦ hmapD_K₁ y hy.1 _ hθ) hg_cont hg_int_tub
  let W_δ : Set (EuclideanSpace ℝ (Fin d)) :=
    {x ∈ tubularNeighborhood D Ω Θ |
      ∃ y ∈ S_δ, ∃ θ ∈ Ioo (-Θ) Θ, normalParamMap Ω (y.1, θ) = x}
  change ∫ x in W_δ, g_osc x =
    ∫ y in S_δ,
      (∫ θ in (-Θ)..Θ, ‖normalVec Ω y.1‖ * normalJacobianFactor Ω y.1 θ *
        g_osc (normalParamMap Ω (y.1, θ)))
      ∂euclideanHypersurfaceMeasure hD_open hΩ at hW_δ_fub
  let 𝔇₁ : Set (EuclideanSpace ℝ (Fin d)) := D ∩ Metric.ball 0 δ
  let 𝔇₂ : Set (EuclideanSpace ℝ (Fin d)) := (D \ Metric.ball 0 δ) \ W_δ
  let 𝔇₃ : Set (EuclideanSpace ℝ (Fin d)) := (D \ Metric.ball 0 δ) ∩ W_δ
  have h𝔇₁_meas : MeasurableSet 𝔇₁ := hD_open.measurableSet.inter measurableSet_ball
  have h𝔇₂_meas : MeasurableSet 𝔇₂ :=
    (hD_open.measurableSet.diff measurableSet_ball).diff hW_δ_meas
  have h𝔇₃_meas : MeasurableSet 𝔇₃ :=
    (hD_open.measurableSet.diff measurableSet_ball).inter hW_δ_meas
  have hI_split : localChartSingularIntegral D Ω F_g ρ ν =
      (∫ x in 𝔇₁, g_osc x) + (∫ x in 𝔇₂, g_osc x) + (∫ x in 𝔇₃, g_osc x) := by
    have hunion12 : 𝔇₁ ∪ 𝔇₂ ∪ 𝔇₃ = D := by
      ext x
      simp only [𝔇₁, 𝔇₂, 𝔇₃, Set.mem_union, Set.mem_inter_iff, Set.mem_sdiff, Metric.mem_ball]
      tauto
    have hdisj12 : Disjoint 𝔇₁ 𝔇₂ := disjoint_left.mpr fun _ h1 h2 ↦ h2.1.2 h1.2
    have hdisj123 : Disjoint (𝔇₁ ∪ 𝔇₂) 𝔇₃ := by
      rw [disjoint_union_left]
      exact ⟨disjoint_left.mpr fun _ h1 h3 ↦ h3.1.2 h1.2,
        disjoint_left.mpr fun _ h2 h3 ↦ h2.2 h3.2⟩
    rw [localChartSingularIntegral_def, ← hunion12,
      setIntegral_union hdisj123 h𝔇₃_meas
        (hg_int_D.mono_set (by rw [← hunion12]; exact subset_union_left))
        (hg_int_D.mono_set (by rw [← hunion12]; exact subset_union_right)),
      setIntegral_union hdisj12 h𝔇₂_meas
        (hg_int_D.mono_set (by rw [← hunion12]; exact subset_union_left.trans subset_union_left))
        (hg_int_D.mono_set (by rw [← hunion12]; exact subset_union_right.trans subset_union_left))]
  -- Estimate `I_ν^1` (`\eqref{int_estimate_1}`)
  have hI₁_bound : |∫ x in 𝔇₁, g_osc x| ≤ C_ball1 := by
    calc |∫ x in 𝔇₁, g_osc x|
        ≤ M_F * V₁ * δ ^ d * ν ^ (-2 : ℝ) :=
          abs_setIntegral_oscillatory_inter_ball_le (Subset.rfl) Ω F_g
            hM_F_pos.le (fun x _ ↦ hF_bound x) hδ_pos hν0
      _ = M_F * V₁ * (δ ^ d * ν ^ (-2 : ℝ)) := by ring
      _ ≤ M_F * V₁ * κ ^ d := by
          have := hδ_rpow_nu zero_lt_one
          rw [one_mul, one_mul] at this
          exact mul_le_mul_of_nonneg_left this (by positivity)
  -- Estimate `I_ν^2` (`\eqref{int_estimate_2}`)
  let C_outer_const : ℝ := (M_F / c_Ω ^ 2) * V₁ + M_F * V₁ * ((3 / 2 : ℝ) * κ) ^ d
  let C_outer_chi : ℝ := (M_F / C_bar ^ 2) * C_rad * C_χ
  have hI₂_bound : |∫ x in 𝔇₂, g_osc x| ≤
      C_outer_const + C_outer_chi * chiFactor (d : ℝ) (4 * q) ν := by
    have hsplit2 : ∫ x in 𝔇₂, g_osc x =
        (∫ x in 𝔇₂ \ Metric.ball 0 β, g_osc x) + (∫ x in 𝔇₂ ∩ Metric.ball 0 β, g_osc x) := by
      conv_lhs => rw [← sdiff_union_inter 𝔇₂ (Metric.ball 0 β)]
      exact setIntegral_union disjoint_sdiff_inter (h𝔇₂_meas.inter measurableSet_ball)
        (hg_int_D.mono_set (sdiff_subset.trans (sdiff_subset.trans sdiff_subset)))
        (hg_int_D.mono_set (inter_subset_left.trans (sdiff_subset.trans sdiff_subset)))
    have hb2_out : |∫ x in 𝔇₂ \ Metric.ball 0 β, g_osc x| ≤ (M_F / c_Ω ^ 2) * V₁ := by
      have hfin : volume (𝔇₂ \ Metric.ball 0 β) < ⊤ :=
        lt_of_le_of_lt (measure_mono (sdiff_subset.trans (sdiff_subset.trans
          (sdiff_subset.trans hD_sub_ball1)))) measure_closedBall_lt_top
      have hpt : ∀ x ∈ 𝔇₂ \ Metric.ball 0 β, ‖g_osc x‖ ≤ M_F / c_Ω ^ 2 := by
        intro x hx
        rw [Real.norm_eq_abs]
        by_cases hxK : x ∈ K
        · have hx_not_tub : x ∉ tubularNeighborhood D Ω Θ := by
            intro hxtub
            obtain ⟨_, x₀, hx₀, θ, hθ, rfl⟩ := hxtub
            have hy_K₁ : (⟨x₀, hx₀⟩ : regularZeroEuclidean D Ω).1 ∈ K₁ :=
              hK_to_K₁ (y := ⟨x₀, hx₀⟩) (abs_lt.mpr hθ) hxK
            have hy_norm : δ ≤ ‖x₀‖ := by
              have hx_ge_β : β ≤ ‖normalParamMap Ω (x₀, θ)‖ := by
                have := hx.2; rw [Metric.mem_ball, dist_zero_right] at this; linarith
              have hup := (hnorm_bounds_tub (y := ⟨x₀, hx₀⟩) (abs_lt.mpr hθ)).2
              linarith
            have hy_mem_S : (⟨x₀, hx₀⟩ : regularZeroEuclidean D Ω) ∈ S_δ :=
              ⟨hy_K₁, by rw [Metric.mem_ball, dist_zero_right]; linarith⟩
            exact hx.1.2 ⟨⟨hmapD_K₁ ⟨x₀, hx₀⟩ hy_K₁ θ hθ, x₀, hx₀, θ, hθ, rfl⟩,
              ⟨x₀, hx₀⟩, hy_mem_S, θ, hθ, rfl⟩
          have hc := hc_Ω_bound x ⟨hxK, fun hmem ↦ hmem.elim hx.2 hx_not_tub⟩
          have hc2 : c_Ω ^ 2 ≤ Ω x ^ 2 + ν ^ 2 := by
            have : c_Ω ^ 2 ≤ |Ω x| ^ 2 := pow_le_pow_left₀ hc_Ω_pos.le hc 2
            rw [sq_abs] at this
            linarith [sq_nonneg ν]
          dsimp only [g_osc]
          rw [abs_div, abs_mul, abs_of_pos (by positivity : 0 < Ω x ^ 2 + ν ^ 2)]
          calc |F_g x| * |Real.cos (ρ * ν⁻¹ * Ω x)| / (Ω x ^ 2 + ν ^ 2)
              ≤ M_F * 1 / c_Ω ^ 2 :=
                div_le_div₀ (by positivity)
                  (mul_le_mul (hF_bound x) (Real.abs_cos_le_one _) (abs_nonneg _) hM_F_pos.le)
                  (sq_pos_of_pos hc_Ω_pos) hc2
            _ = M_F / c_Ω ^ 2 := by ring
        · have h0 : F_g x = 0 := image_eq_zero_of_notMem_tsupport (fun hmem ↦ hxK (hsupp_K hmem))
          have hnn : 0 ≤ M_F / c_Ω ^ 2 := by positivity
          dsimp only [g_osc]
          rw [h0, zero_mul, zero_div, abs_zero]
          exact hnn
      have hvol : (volume (𝔇₂ \ Metric.ball 0 β)).toReal ≤ V₁ := by
        have h1 :
            volume (𝔇₂ \ Metric.ball 0 β) ≤ volume (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1) :=
          measure_mono (sdiff_subset.trans (sdiff_subset.trans (sdiff_subset.trans fun z hz ↦ by
            rw [Metric.mem_ball, dist_zero_right]; exact hD_unit z hz)))
        exact ENNReal.toReal_mono measure_ball_lt_top.ne h1
      have hnorm_le := norm_setIntegral_le_of_norm_le_const hfin hpt
      rw [Real.norm_eq_abs] at hnorm_le
      calc |∫ x in 𝔇₂ \ Metric.ball 0 β, g_osc x|
          ≤ (M_F / c_Ω ^ 2) * (volume (𝔇₂ \ Metric.ball 0 β)).toReal := hnorm_le
        _ ≤ (M_F / c_Ω ^ 2) * V₁ := mul_le_mul_of_nonneg_left hvol (by positivity)
    have hb2_in : |∫ x in 𝔇₂ ∩ Metric.ball 0 β, g_osc x| ≤
        (M_F / C_bar ^ 2) * C_rad * C_χ * chiFactor (d : ℝ) (4 * q) ν +
          M_F * V₁ * ((3 / 2 : ℝ) * κ) ^ d := by
      let B_mid := Metric.ball (0 : EuclideanSpace ℝ (Fin d)) ((3 / 2) * δ)
      have hun_mid : ((𝔇₂ ∩ Metric.ball 0 β) \ B_mid) ∪ ((𝔇₂ ∩ Metric.ball 0 β) ∩ B_mid) =
          𝔇₂ ∩ Metric.ball 0 β := sdiff_union_inter _ _
      rw [← hun_mid, setIntegral_union (s := (𝔇₂ ∩ Metric.ball 0 β) \ B_mid)
        (t := (𝔇₂ ∩ Metric.ball 0 β) ∩ B_mid) disjoint_sdiff_inter
        ((h𝔇₂_meas.inter measurableSet_ball).inter measurableSet_ball)
        (hg_int_D.mono_set
          (sdiff_subset.trans (inter_subset_left.trans (sdiff_subset.trans sdiff_subset))))
        (hg_int_D.mono_set
          (inter_subset_left.trans (inter_subset_left.trans (sdiff_subset.trans sdiff_subset))))]
      have hmid_ball : |∫ x in (𝔇₂ ∩ Metric.ball 0 β) ∩ B_mid, g_osc x| ≤
          M_F * V₁ * ((3 / 2 : ℝ) * κ) ^ d := by
        calc |∫ x in (𝔇₂ ∩ Metric.ball 0 β) ∩ B_mid, g_osc x|
            ≤ M_F * V₁ * ((3 / 2) * δ) ^ d * ν ^ (-2 : ℝ) :=
              abs_setIntegral_oscillatory_inter_ball_le
                (inter_subset_left.trans (sdiff_subset.trans sdiff_subset)) Ω F_g
                hM_F_pos.le (fun x _ ↦ hF_bound x) (by positivity) hν0
          _ = M_F * V₁ * (((3 / 2) * δ) ^ d * ν ^ (-2 : ℝ)) := by ring
          _ ≤ M_F * V₁ * ((3 / 2 : ℝ) * κ) ^ d :=
              mul_le_mul_of_nonneg_left (hδ_rpow_nu (by norm_num)) (by positivity)
      have hfar_grad : |∫ x in (𝔇₂ ∩ Metric.ball 0 β) \ B_mid, g_osc x| ≤
          (M_F / C_bar ^ 2) * C_rad * C_χ * chiFactor (d : ℝ) (4 * q) ν := by
        let S_ann := Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1 \ Metric.ball 0 δ
        have hsub_ann : (𝔇₂ ∩ Metric.ball 0 β) \ B_mid ⊆ S_ann := by
          intro x hx
          refine ⟨?_, hx.1.1.1.2⟩
          rw [Metric.mem_ball, dist_zero_right]
          exact hD_unit x hx.1.1.1.1
        have hpt_ann : ∀ x ∈ (𝔇₂ ∩ Metric.ball 0 β) \ B_mid,
            |g_osc x| ≤ (M_F / C_bar ^ 2) * ‖x‖ ^ (-4 * q) := by
          intro x hx
          by_cases hxK : x ∈ K
          · have hx_not_tub : x ∉ tubularNeighborhood D Ω Θ := by
              intro hxtub
              obtain ⟨_, x₀, hx₀, θ, hθ, rfl⟩ := hxtub
              have hy_K₁ := hK_to_K₁ (y := ⟨x₀, hx₀⟩) (abs_lt.mpr hθ) hxK
              have hy_ge_δ : δ ≤ ‖x₀‖ := by
                have hx_ge : (3 / 2) * δ ≤ ‖normalParamMap Ω (x₀, θ)‖ := by
                  have := hx.2; rw [Metric.mem_ball, dist_zero_right] at this; linarith
                have hup := (hnorm_bounds_tub (y := ⟨x₀, hx₀⟩) (abs_lt.mpr hθ)).2
                linarith
              exact hx.1.1.2 ⟨⟨hmapD_K₁ ⟨x₀, hx₀⟩ hy_K₁ θ hθ, x₀, hx₀, θ, hθ, rfl⟩,
                ⟨x₀, hx₀⟩, ⟨hy_K₁, by rw [Metric.mem_ball, dist_zero_right]; linarith⟩, θ, hθ, rfl⟩
            have hΩ_lo := hbar_bound x ⟨hx.1.2, hx_not_tub⟩
            have hx_norm_pos : 0 < ‖x‖ := by
              have := hx.1.1.1.2; rw [Metric.mem_ball, dist_zero_right] at this; linarith
            have hΩ_sq : C_bar ^ 2 * ‖x‖ ^ (4 * q) ≤ Ω x ^ 2 + ν ^ 2 := by
              have h1 : (C_bar * ‖x‖ ^ (2 * q)) ^ 2 ≤ |Ω x| ^ 2 :=
                pow_le_pow_left₀ (by positivity) hΩ_lo 2
              rw [sq_abs, mul_pow, ← Real.rpow_natCast (‖x‖ ^ (2 * q)) 2,
                ← Real.rpow_mul hx_norm_pos.le, show (2 * q) * (2 : ℕ) = 4 * q by ring] at h1
              linarith [sq_nonneg ν]
            dsimp only [g_osc]
            rw [abs_div, abs_mul, abs_of_pos (by positivity : 0 < Ω x ^ 2 + ν ^ 2)]
            calc |F_g x| * |Real.cos (ρ * ν⁻¹ * Ω x)| / (Ω x ^ 2 + ν ^ 2)
                ≤ M_F * 1 / (C_bar ^ 2 * ‖x‖ ^ (4 * q)) :=
                  div_le_div₀ (by positivity)
                    (mul_le_mul (hF_bound x) (Real.abs_cos_le_one _) (abs_nonneg _) hM_F_pos.le)
                    (by positivity) hΩ_sq
              _ = (M_F / C_bar ^ 2) * ‖x‖ ^ (-4 * q) := by
                  rw [show (-4 : ℝ) * q = -(4 * q) by ring, Real.rpow_neg hx_norm_pos.le]
                  field_simp [hC_bar_pos.ne', (Real.rpow_pos_of_pos hx_norm_pos (4 * q)).ne']
          · have h0 : F_g x = 0 := image_eq_zero_of_notMem_tsupport (fun hmem ↦ hxK (hsupp_K hmem))
            have hnn : 0 ≤ (M_F / C_bar ^ 2) * ‖x‖ ^ (-4 * q) := by positivity
            dsimp only [g_osc]
            rw [h0, zero_mul, zero_div, abs_zero]
            exact hnn
        have hδ_ioc : δ ∈ Ioc (0 : ℝ) (min (1 / 2) (1 / 2)) :=
          ⟨hδ_pos, by rw [min_self]; exact hδ_half⟩
        have hrad_δ : ∫⁻ x in S_ann, ENNReal.ofReal (‖x‖ ^ (-4 * q)) ≤
            ENNReal.ofReal (C_rad * chiFactor (d : ℝ) (4 * q) δ) := by
          simpa only [neg_mul] using hrad_outer δ hδ_ioc
        have hdom_int : IntegrableOn (fun x : EuclideanSpace ℝ (Fin d) ↦
            (M_F / C_bar ^ 2) * ‖x‖ ^ (-4 * q)) S_ann := by
          refine ⟨(measurable_const.mul (measurable_norm.pow_const _)).aestronglyMeasurable, ?_⟩
          rw [hasFiniteIntegral_iff_ofReal (ae_of_all _ fun x ↦ by positivity)]
          calc ∫⁻ x in S_ann, ENNReal.ofReal ((M_F / C_bar ^ 2) * ‖x‖ ^ (-4 * q))
              = ENNReal.ofReal (M_F / C_bar ^ 2) *
                  ∫⁻ x in S_ann, ENNReal.ofReal (‖x‖ ^ (-4 * q)) := by
                simp_rw [ENNReal.ofReal_mul (by positivity : 0 ≤ M_F / C_bar ^ 2)]
                exact lintegral_const_mul _ (measurable_norm.pow_const _).ennreal_ofReal
            _ ≤ ENNReal.ofReal (M_F / C_bar ^ 2) *
                  ENNReal.ofReal (C_rad * chiFactor (d : ℝ) (4 * q) δ) :=
                mul_le_mul_of_nonneg_left hrad_δ bot_le
            _ < ⊤ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top
        have hnorm_le := abs_setIntegral_le_setIntegral_of_subset
          ((h𝔇₂_meas.inter measurableSet_ball).diff measurableSet_ball) hsub_ann
          (hg_int_D.mono_set
            (sdiff_subset.trans (inter_subset_left.trans (sdiff_subset.trans sdiff_subset))))
          hdom_int (fun x ↦ by positivity) hpt_ann
        have hdom_eval : ∫ x in S_ann, (M_F / C_bar ^ 2) * ‖x‖ ^ (-4 * q) ≤
            (M_F / C_bar ^ 2) * C_rad * C_χ * chiFactor (d : ℝ) (4 * q) ν := by
          rw [integral_const_mul,
            integral_eq_lintegral_of_nonneg_ae
              (ae_of_all _ fun x ↦ Real.rpow_nonneg (norm_nonneg x) _)
              (measurable_norm.pow_const _).aestronglyMeasurable]
          have h1 : (∫⁻ x in S_ann, ENNReal.ofReal (‖x‖ ^ (-4 * q))).toReal ≤
              C_rad * chiFactor (d : ℝ) (4 * q) δ := by
            have := ENNReal.toReal_mono ENNReal.ofReal_ne_top hrad_δ
            rwa [ENNReal.toReal_ofReal (mul_nonneg hC_rad_pos.le (chiFactor_nonneg _ _ _))] at this
          calc (M_F / C_bar ^ 2) * (∫⁻ x in S_ann, ENNReal.ofReal (‖x‖ ^ (-4 * q))).toReal
              ≤ (M_F / C_bar ^ 2) * (C_rad * chiFactor (d : ℝ) (4 * q) δ) :=
                mul_le_mul_of_nonneg_left h1 (by positivity)
            _ ≤ (M_F / C_bar ^ 2) * (C_rad * (C_χ * chiFactor (d : ℝ) (4 * q) ν)) :=
                mul_le_mul_of_nonneg_left
                  (mul_le_mul_of_nonneg_left (hχ_scale hν0 hν_half) hC_rad_pos.le) (by positivity)
            _ = (M_F / C_bar ^ 2) * C_rad * C_χ * chiFactor (d : ℝ) (4 * q) ν := by ring
        exact hnorm_le.trans hdom_eval
      calc |(∫ x in (𝔇₂ ∩ Metric.ball 0 β) \ B_mid, g_osc x) +
              (∫ x in (𝔇₂ ∩ Metric.ball 0 β) ∩ B_mid, g_osc x)|
          ≤ |∫ x in (𝔇₂ ∩ Metric.ball 0 β) \ B_mid, g_osc x| +
              |∫ x in (𝔇₂ ∩ Metric.ball 0 β) ∩ B_mid, g_osc x| := abs_add_le _ _
        _ ≤ (M_F / C_bar ^ 2) * C_rad * C_χ * chiFactor (d : ℝ) (4 * q) ν +
              M_F * V₁ * ((3 / 2 : ℝ) * κ) ^ d := add_le_add hfar_grad hmid_ball
    rw [hsplit2]
    calc |(∫ x in 𝔇₂ \ Metric.ball 0 β, g_osc x) + (∫ x in 𝔇₂ ∩ Metric.ball 0 β, g_osc x)|
        ≤ |∫ x in 𝔇₂ \ Metric.ball 0 β, g_osc x| + |∫ x in 𝔇₂ ∩ Metric.ball 0 β, g_osc x| :=
          abs_add_le _ _
      _ ≤ (M_F / c_Ω ^ 2) * V₁ +
            ((M_F / C_bar ^ 2) * C_rad * C_χ * chiFactor (d : ℝ) (4 * q) ν +
              M_F * V₁ * ((3 / 2 : ℝ) * κ) ^ d) := add_le_add hb2_out hb2_in
      _ = C_outer_const + C_outer_chi * chiFactor (d : ℝ) (4 * q) ν := by
          dsimp only [C_outer_const, C_outer_chi]; ring
  -- Compare `I_ν^3` with `∫ x in W_δ, g_osc x` (`\eqref{int_estimate_3}`)
  have hI₃_W_diff : |(∫ x in 𝔇₃, g_osc x) - ∫ x in W_δ, g_osc x| ≤ C_ball1 := by
    have hsub_eq : (∫ x in W_δ, g_osc x) - ∫ x in 𝔇₃, g_osc x =
        ∫ x in W_δ ∩ Metric.ball 0 δ, g_osc x := by
      have hsub_W : W_δ ⊆ D := fun _ hx ↦ hx.1.1
      have hun : 𝔇₃ ∪ (W_δ ∩ Metric.ball 0 δ) = W_δ := by
        ext x
        simp only [𝔇₃, Set.mem_union, Set.mem_inter_iff, Set.mem_sdiff]
        refine ⟨fun h ↦ h.elim (fun h1 ↦ h1.2) (fun h2 ↦ h2.1), fun hx ↦ ?_⟩
        by_cases hb : x ∈ Metric.ball 0 δ
        · exact Or.inr ⟨hx, hb⟩
        · exact Or.inl ⟨⟨hsub_W hx, hb⟩, hx⟩
      have hdisj : Disjoint 𝔇₃ (W_δ ∩ Metric.ball 0 δ) :=
        disjoint_left.mpr fun _ h1 h2 ↦ h1.1.2 h2.2
      have hun_int : ∫ x in W_δ, g_osc x =
          (∫ x in 𝔇₃, g_osc x) + (∫ x in W_δ ∩ Metric.ball 0 δ, g_osc x) := by
        conv_lhs => rw [← hun]
        exact setIntegral_union hdisj (hW_δ_meas.inter measurableSet_ball)
          (hg_int_D.mono_set (inter_subset_left.trans sdiff_subset))
          (hg_int_D.mono_set (inter_subset_left.trans hsub_W))
      rw [hun_int]
      ring
    rw [abs_sub_comm, hsub_eq]
    calc |∫ x in W_δ ∩ Metric.ball 0 δ, g_osc x|
        ≤ M_F * V₁ * δ ^ d * ν ^ (-2 : ℝ) :=
          abs_setIntegral_oscillatory_inter_ball_le (S := W_δ)
            (fun _ hx ↦ hx.1) Ω F_g hM_F_pos.le (fun x _ ↦ hF_bound x) hδ_pos hν0
      _ = M_F * V₁ * (δ ^ d * ν ^ (-2 : ℝ)) := by ring
      _ ≤ M_F * V₁ * κ ^ d := by
          have := hδ_rpow_nu zero_lt_one
          rw [one_mul, one_mul] at this
          exact mul_le_mul_of_nonneg_left this (by positivity)
  -- Compare `∫ x in W_δ, g_osc x` with `ν⁻¹ e^{-|ρ|} I_δ^0` (`\eqref{prepreestimate}`)
  let _ := euclideanHypersurfaceChartedSpace hD_open hΩ
  let _ : MeasurableSpace (regularZeroEuclidean D Ω) := borel (regularZeroEuclidean D Ω)
  have _ : BorelSpace (regularZeroEuclidean D Ω) := ⟨rfl⟩
  have hS_δ_meas' : MeasurableSet S_δ := hS_δ_comp.isClosed.measurableSet
  let μ_S := euclideanHypersurfaceMeasure hD_open hΩ
  let I_δ_zero : ℝ := Real.pi * ∫ y in S_δ, F_g y.1 / ‖normalVec Ω y.1‖ ∂μ_S
  have hfib_int_diff : |(∫ x in W_δ, g_osc x) - ν⁻¹ * Real.exp (-|ρ|) * I_δ_zero| ≤
      C_fib_tot * chiFactor (d : ℝ) (4 * q) ν := by
    have hW_eq : ∫ x in W_δ, g_osc x =
        ∫ y in S_δ, fiberOscillatoryIntegral Ω F_g y.1 Θ ρ ν ∂μ_S := by
      rw [hW_δ_fub]
      congr 1 with y
      change ∫ θ in (-Θ)..Θ,
          ‖normalVec Ω y.1‖ * normalJacobianFactor Ω y.1 θ *
            (F_g (normalParamMap Ω (y.1, θ)) *
              Real.cos (ρ * ν⁻¹ * Ω (normalParamMap Ω (y.1, θ))) /
              (Ω (normalParamMap Ω (y.1, θ)) ^ 2 + ν ^ 2)) =
        ∫ θ in (-Θ)..Θ,
          (‖normalVec Ω y.1‖ * (normalJacobianFactor Ω y.1 θ * F_g (normalParamMap Ω (y.1, θ))) *
            Real.cos (ρ * ν⁻¹ * Ω (normalParamMap Ω (y.1, θ)))) /
            (Ω (normalParamMap Ω (y.1, θ)) ^ 2 + ν ^ 2)
      refine intervalIntegral.integral_congr fun θ _ ↦ ?_
      ring
    have hasym_eq : ν⁻¹ * Real.exp (-|ρ|) * I_δ_zero =
        ∫ y in S_δ, ν⁻¹ * Real.pi * Real.exp (-|ρ|) * (F_g y.1 / ‖normalVec Ω y.1‖) ∂μ_S := by
      dsimp only [I_δ_zero]
      simp_rw [← integral_const_mul]
      congr 1
      funext y
      ring
    have hN_cont : Continuous (normalVec Ω) := continuous_normalVec hΩ
    have hasym_cont : Continuous (fun y : regularZeroEuclidean D Ω ↦
        ν⁻¹ * Real.pi * Real.exp (-|ρ|) * (F_g y.1 / ‖normalVec Ω y.1‖)) := by
      refine Continuous.mul continuous_const
        ((hFg.continuous.comp continuous_subtype_val).div
          (continuous_norm.comp (hN_cont.comp continuous_subtype_val)) fun y ↦ ?_)
      exact norm_ne_zero_iff.mpr y.2.2.2
    have hfib_cont : Continuous (fun y : regularZeroEuclidean D Ω ↦
        fiberOscillatoryIntegral Ω F_g y.1 Θ ρ ν) := by
      change Continuous (fun y : regularZeroEuclidean D Ω ↦
        ∫ θ in (-Θ)..Θ,
          (‖normalVec Ω y.1‖ * (normalJacobianFactor Ω y.1 θ * F_g (normalParamMap Ω (y.1, θ))) *
            Real.cos (ρ * ν⁻¹ * Ω (normalParamMap Ω (y.1, θ)))) /
            (Ω (normalParamMap Ω (y.1, θ)) ^ 2 + ν ^ 2))
      refine intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' ?_ (-Θ) Θ
      have hN_p : Continuous (fun p : regularZeroEuclidean D Ω × ℝ ↦ ‖normalVec Ω p.1.1‖) :=
        continuous_norm.comp (hN_cont.comp (continuous_subtype_val.comp continuous_fst))
      have hmap_p : Continuous (fun p : regularZeroEuclidean D Ω × ℝ ↦
          normalParamMap Ω (p.1.1, p.2)) := by
        have heq : (fun p : regularZeroEuclidean D Ω × ℝ ↦ normalParamMap Ω (p.1.1, p.2)) =
            fun p ↦ p.1.1 + p.2 • normalVec Ω p.1.1 :=
          funext fun p ↦ normalParamMap_def Ω (p.1.1, p.2)
        rw [heq]
        exact (continuous_subtype_val.comp continuous_fst).add
          (continuous_snd.smul (hN_cont.comp (continuous_subtype_val.comp continuous_fst)))
      refine Continuous.div ?_ ?_ (fun p ↦ by positivity)
      · exact ((hN_p.mul (hμ_p_cont.mul (hFg.continuous.comp hmap_p))).mul
          (Real.continuous_cos.comp (continuous_const.mul (hΩ.continuous.comp hmap_p))))
      · exact ((hΩ.continuous.comp hmap_p).pow 2).add continuous_const
    rw [hW_eq, hasym_eq, ← integral_sub (hfib_cont.continuousOn.integrableOn_compact hS_δ_comp)
      (hasym_cont.continuousOn.integrableOn_compact hS_δ_comp)]
    have hdom_cont : Continuous (fun y : regularZeroEuclidean D Ω ↦
        C_fib * c_low ^ (-3 : ℝ) * ‖y.1‖ ^ (-3 * q)) := by
      refine continuous_const.mul
        (Continuous.rpow_const (continuous_norm.comp continuous_subtype_val) ?_)
      intro y
      left
      refine norm_ne_zero_iff.mpr fun h0 ↦ ?_
      have hg0 : ‖gradient Ω y.1‖ ≤ 0 := by
        calc ‖gradient Ω y.1‖ ≤ c_up * ‖y.1‖ := hgrad_upper y.1 y.2.1
          _ = 0 := by rw [h0, norm_zero, mul_zero]
      exact y.2.2.2 (norm_le_zero_iff.mp hg0)
    have hnorm_le := abs_setIntegral_le_setIntegral_of_subset (μ := μ_S) hS_δ_meas' (Subset.rfl)
      ((hfib_cont.sub hasym_cont).continuousOn.integrableOn_compact hS_δ_comp)
      (hdom_cont.continuousOn.integrableOn_compact hS_δ_comp)
      (fun y ↦ by positivity) fun y hy ↦ by
        dsimp only [Pi.sub_apply]
        have h1 : |fiberOscillatoryIntegral Ω F_g y.1 Θ ρ ν -
              ν⁻¹ * Real.pi * Real.exp (-|ρ|) * (F_g y.1 / ‖normalVec Ω y.1‖)| ≤
            C_fib * ‖normalVec Ω y.1‖ ^ (-3 : ℝ) := by
          simpa using hfib_bound y.1 y.2.1 y.2.2.1 y.2.2.2 hν0
        have hy_norm_pos : 0 < ‖y.1‖ := by
          have := hy.2; rw [Metric.mem_ball, dist_zero_right] at this; linarith
        have hN_lo : c_low * ‖y.1‖ ^ q ≤ ‖normalVec Ω y.1‖ := hgrad_lower y.1 y.2.1
        have hN_pow : ‖normalVec Ω y.1‖ ^ (-3 : ℝ) ≤ c_low ^ (-3 : ℝ) * ‖y.1‖ ^ (-3 * q) := by
          rw [show -3 * q = -(3 * q) by ring, Real.rpow_neg (norm_nonneg _),
            Real.rpow_neg hc_low.le, Real.rpow_neg hy_norm_pos.le, ← mul_inv]
          refine inv_anti₀ (by positivity) ?_
          have hpow3 : (c_low * ‖y.1‖ ^ q) ^ (3 : ℝ) ≤ ‖normalVec Ω y.1‖ ^ (3 : ℝ) :=
            Real.rpow_le_rpow (by positivity) hN_lo (by norm_num)
          rw [Real.mul_rpow hc_low.le (Real.rpow_nonneg hy_norm_pos.le q),
            ← Real.rpow_mul hy_norm_pos.le, show q * 3 = 3 * q by ring] at hpow3
          exact hpow3
        exact h1.trans ((mul_le_mul_of_nonneg_left hN_pow hC_fib_pos.le).trans_eq (by ring))
    have hdom_eval : ∫ y in S_δ, C_fib * c_low ^ (-3 : ℝ) * ‖y.1‖ ^ (-3 * q) ∂μ_S ≤
        C_fib_tot * chiFactor (d : ℝ) (4 * q) ν := by
      rw [integral_const_mul,
        integral_eq_lintegral_of_nonneg_ae
          (ae_of_all _ fun y ↦ Real.rpow_nonneg (norm_nonneg _) _)
          ((continuous_norm.comp
            continuous_subtype_val).measurable.pow_const _).aestronglyMeasurable]
      have h1 : (∫⁻ y in S_δ, ENNReal.ofReal (‖y.1‖ ^ (-3 * q)) ∂μ_S).toReal ≤
          C_sdiff * chiFactor (d : ℝ) (4 * q) δ := by
        have := ENNReal.toReal_mono ENNReal.ofReal_ne_top (hsdiff_bound δ ⟨hδ_pos, hδ_half⟩)
        rw [show -(3 * q) = -3 * q by ring, show 3 * q + q = 4 * q by ring] at this
        rwa [ENNReal.toReal_ofReal (mul_nonneg hC_sdiff_pos.le (chiFactor_nonneg _ _ _))] at this
      calc (C_fib * c_low ^ (-3 : ℝ)) *
              (∫⁻ y in S_δ, ENNReal.ofReal (‖y.1‖ ^ (-3 * q)) ∂μ_S).toReal
          ≤ (C_fib * c_low ^ (-3 : ℝ)) * (C_sdiff * chiFactor (d : ℝ) (4 * q) δ) :=
            mul_le_mul_of_nonneg_left h1 (by positivity)
        _ ≤ (C_fib * c_low ^ (-3 : ℝ)) * (C_sdiff * (C_χ * chiFactor (d : ℝ) (4 * q) ν)) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left (hχ_scale hν0 hν_half) hC_sdiff_pos.le) (by positivity)
        _ = C_fib_tot * chiFactor (d : ℝ) (4 * q) ν := by dsimp only [C_fib_tot]; ring
    exact hnorm_le.trans hdom_eval
  -- Tail bound on `|I_δ^0 - I_0^loc|` (`\eqref{K_zero_est}`)
  let S_in : Set (regularZeroEuclidean D Ω) :=
    {y : regularZeroEuclidean D Ω | y.1 ∈ K₁ ∩ Metric.ball 0 δ}
  have hS_in_meas : MeasurableSet S_in :=
    (hK₁_comp.isClosed.measurableSet.inter measurableSet_ball).preimage
      continuous_subtype_val.measurable
  let h₀ : regularZeroEuclidean D Ω → ℝ := fun y ↦ F_g y.1 / ‖normalVec Ω y.1‖
  have hint_S_in : IntegrableOn h₀ S_in μ_S := by
    have hmeas_h₀ : Measurable h₀ :=
      (hFg.continuous.comp continuous_subtype_val).measurable.div
        (continuous_norm.comp ((continuous_normalVec hΩ).comp continuous_subtype_val)).measurable
    refine ⟨hmeas_h₀.aestronglyMeasurable, ?_⟩
    calc ∫⁻ y in S_in, ‖h₀ y‖₊ ∂μ_S
        ≤ ∫⁻ y in S_in, ENNReal.ofReal ((M_F * c_low⁻¹) * ‖y.1‖ ^ (-q)) ∂μ_S := by
          refine setLIntegral_mono' hS_in_meas fun y hy ↦ ?_
          have h_en : (↑‖h₀ y‖₊ : ℝ≥0∞) = ENNReal.ofReal |h₀ y| := by
            rw [← Real.eNorm_eq_ofReal_abs]
            rfl
          rw [h_en]
          refine ENNReal.ofReal_le_ofReal ?_
          have hy_norm_pos : 0 < ‖y.1‖ := by
            refine norm_pos_iff.mpr fun h0 ↦ ?_
            have hg0 : ‖gradient Ω y.1‖ ≤ 0 := by
              calc ‖gradient Ω y.1‖ ≤ c_up * ‖y.1‖ := hgrad_upper y.1 y.2.1
                _ = 0 := by rw [h0, norm_zero, mul_zero]
            exact y.2.2.2 (norm_le_zero_iff.mp hg0)
          have hN_lo := hgrad_lower y.1 y.2.1
          have hnorm_pos : 0 < ‖normalVec Ω y.1‖ := by
            rw [normalVec_def]
            exact norm_pos_iff.mpr y.2.2.2
          dsimp only [h₀]
          rw [abs_div, abs_of_pos hnorm_pos, Real.rpow_neg hy_norm_pos.le]
          calc |F_g y.1| / ‖normalVec Ω y.1‖
              ≤ M_F / (c_low * ‖y.1‖ ^ q) :=
                div_le_div₀ hM_F_pos.le (hF_bound y.1) (by positivity) hN_lo
            _ = M_F * c_low⁻¹ * (‖y.1‖ ^ q)⁻¹ := by ring
      _ = ENNReal.ofReal (M_F * c_low⁻¹) *
            ∫⁻ y in S_in, ENNReal.ofReal (‖y.1‖ ^ (-q)) ∂μ_S := by
          simp_rw [ENNReal.ofReal_mul (by positivity : 0 ≤ M_F * c_low⁻¹)]
          exact lintegral_const_mul _
            ((measurable_norm.comp continuous_subtype_val.measurable).pow_const _).ennreal_ofReal
      _ ≤ ENNReal.ofReal (M_F * c_low⁻¹) *
            ENNReal.ofReal (C_inter * δ ^ ((d : ℝ) - q - q)) :=
          mul_le_mul_of_nonneg_left (hinter_bound δ ⟨hδ_pos, hδ_half⟩) bot_le
      _ < ⊤ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top
  have hI₀_split : localChartAsymptoticIntegral hD_open hΩ F_g - I_δ_zero =
      Real.pi * ∫ y in S_in, F_g y.1 / ‖normalVec Ω y.1‖ ∂μ_S := by
    have hsupp_h₀ : Function.support h₀ ⊆ S_δ ∪ S_in := by
      intro y hy
      have hyF : F_g y.1 ≠ 0 := fun h0 ↦ hy (by simp [h₀, h0])
      have hyK : y.1 ∈ K := hsupp_K (subset_tsupport F_g hyF)
      have hyK₁ : y.1 ∈ K₁ := hK_to_K₁ (θ := 0) (by simpa [abs_zero] using hΘ_pos)
        (by simpa [normalParamMap_def] using hyK)
      by_cases hb : y.1 ∈ Metric.ball 0 δ
      · exact Or.inr ⟨hyK₁, hb⟩
      · exact Or.inl ⟨hyK₁, hb⟩
    have hint_S_δ : IntegrableOn h₀ S_δ μ_S := by
      have hcont : Continuous h₀ :=
        (hFg.continuous.comp continuous_subtype_val).div
          (continuous_norm.comp ((continuous_normalVec hΩ).comp continuous_subtype_val)) fun y ↦
            norm_ne_zero_iff.mpr y.2.2.2
      exact hcont.continuousOn.integrableOn_compact hS_δ_comp
    have hdisj : Disjoint S_δ S_in := disjoint_left.mpr fun _ h1 h2 ↦ h1.2 h2.2
    have huniv_eq : ∫ y : regularZeroEuclidean D Ω, h₀ y ∂μ_S =
        ∫ y in S_δ ∪ S_in, h₀ y ∂μ_S :=
      (setIntegral_eq_integral_of_forall_compl_eq_zero fun y hy ↦ by
        by_contra hne; exact hy (hsupp_h₀ hne)).symm
    rw [localChartAsymptoticIntegral_def]
    dsimp only [I_δ_zero]
    rw [huniv_eq, setIntegral_union hdisj hS_in_meas hint_S_δ hint_S_in]
    ring
  have htail_bound :
      |ν⁻¹ * Real.exp (-|ρ|) * (I_δ_zero - localChartAsymptoticIntegral hD_open hΩ F_g)| ≤
        C_tail := by
    have habs_swap : |I_δ_zero - localChartAsymptoticIntegral hD_open hΩ F_g| =
        |localChartAsymptoticIntegral hD_open hΩ F_g - I_δ_zero| := abs_sub_comm _ _
    rw [abs_mul, abs_mul, habs_swap, hI₀_split,
      abs_of_pos (inv_pos.mpr hν0), abs_of_pos (Real.exp_pos _), abs_mul,
      abs_of_pos Real.pi_pos]
    have hfin_in : (∫⁻ y in S_in, ENNReal.ofReal (‖y.1‖ ^ (-q)) ∂μ_S).toReal ≤
        C_inter * δ ^ ((d : ℝ) - q - q) := by
      have := ENNReal.toReal_mono ENNReal.ofReal_ne_top (hinter_bound δ ⟨hδ_pos, hδ_half⟩)
      rwa [ENNReal.toReal_ofReal
        (mul_nonneg hC_inter_pos.le (Real.rpow_nonneg hδ_pos.le _))] at this
    have hfin_in' : (∫⁻ y in S_in, ENNReal.ofReal (‖y.1‖ ^ (-q)) ∂μ_S).toReal ≤
        C_inter * δ ^ ((d : ℝ) - 2 * q) := by
      convert hfin_in using 3
      ring
    have hint_in_le : |∫ y in S_in, F_g y.1 / ‖normalVec Ω y.1‖ ∂μ_S| ≤
        M_F * c_low⁻¹ * (C_inter * δ ^ ((d : ℝ) - 2 * q)) := by
      have hdom_int : IntegrableOn (fun y : regularZeroEuclidean D Ω ↦
          (M_F * c_low⁻¹) * ‖y.1‖ ^ (-q)) S_in μ_S := by
        refine ⟨(measurable_const.mul
          ((measurable_norm.comp
            continuous_subtype_val.measurable).pow_const _)).aestronglyMeasurable, ?_⟩
        rw [hasFiniteIntegral_iff_ofReal (ae_of_all _ fun y ↦ by positivity)]
        calc ∫⁻ y in S_in, ENNReal.ofReal ((M_F * c_low⁻¹) * ‖y.1‖ ^ (-q)) ∂μ_S
            = ENNReal.ofReal (M_F * c_low⁻¹) *
                ∫⁻ y in S_in, ENNReal.ofReal (‖y.1‖ ^ (-q)) ∂μ_S := by
              simp_rw [ENNReal.ofReal_mul (by positivity : 0 ≤ M_F * c_low⁻¹)]
              exact lintegral_const_mul _
                ((measurable_norm.comp
                  continuous_subtype_val.measurable).pow_const _).ennreal_ofReal
          _ ≤ ENNReal.ofReal (M_F * c_low⁻¹) *
                ENNReal.ofReal (C_inter * δ ^ ((d : ℝ) - q - q)) :=
              mul_le_mul_of_nonneg_left (hinter_bound δ ⟨hδ_pos, hδ_half⟩) bot_le
          _ < ⊤ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top
      have hnorm_le := abs_setIntegral_le_setIntegral_of_subset hS_in_meas (Subset.rfl)
        hint_S_in hdom_int (fun y ↦ by positivity) fun y _ ↦ by
          have hy_norm_pos : 0 < ‖y.1‖ := by
            refine norm_pos_iff.mpr fun h0 ↦ ?_
            have hg0 : ‖gradient Ω y.1‖ ≤ 0 := by
              calc ‖gradient Ω y.1‖ ≤ c_up * ‖y.1‖ := hgrad_upper y.1 y.2.1
                _ = 0 := by rw [h0, norm_zero, mul_zero]
            exact y.2.2.2 (norm_le_zero_iff.mp hg0)
          have hnorm_pos : 0 < ‖normalVec Ω y.1‖ := by
            rw [normalVec_def]
            exact norm_pos_iff.mpr y.2.2.2
          dsimp only [h₀]
          rw [abs_div, abs_of_pos hnorm_pos, Real.rpow_neg hy_norm_pos.le]
          calc |F_g y.1| / ‖normalVec Ω y.1‖
              ≤ M_F / (c_low * ‖y.1‖ ^ q) :=
                div_le_div₀ hM_F_pos.le (hF_bound y.1) (by positivity) (hgrad_lower y.1 y.2.1)
            _ = M_F * c_low⁻¹ * (‖y.1‖ ^ q)⁻¹ := by ring
      have hdom_eval : ∫ y in S_in, (M_F * c_low⁻¹) * ‖y.1‖ ^ (-q) ∂μ_S ≤
          M_F * c_low⁻¹ * (C_inter * δ ^ ((d : ℝ) - 2 * q)) := by
        rw [integral_const_mul,
          integral_eq_lintegral_of_nonneg_ae
            (ae_of_all _ fun y ↦ Real.rpow_nonneg (norm_nonneg _) _)
            ((measurable_norm.comp
              continuous_subtype_val.measurable).pow_const _).aestronglyMeasurable]
        exact mul_le_mul_of_nonneg_left hfin_in' (by positivity)
      exact hnorm_le.trans hdom_eval
    have hexp_le1 : Real.exp (-|ρ|) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith [abs_nonneg ρ])
    have hnu_δ : ν⁻¹ * δ ^ ((d : ℝ) - 2 * q) ≤ κ ^ ((d : ℝ) - 2 * q) + 1 := by
      have hpow : δ ^ ((d : ℝ) - 2 * q) =
          κ ^ ((d : ℝ) - 2 * q) * ν ^ ((d : ℝ) / (2 * q) - 1) := by
        dsimp only [δ]
        rw [Real.mul_rpow hκ_pos.le (Real.rpow_nonneg hν0.le _),
          ← Real.rpow_mul hν0.le]
        congr 2; field_simp [hq_pos.ne']
      have hexp_nn : 0 ≤ (d : ℝ) / (2 * q) - 2 := by
        have : 2 ≤ (d : ℝ) / (2 * q) := by rw [le_div_iff₀ (by positivity)]; linarith
        linarith
      have hnu_le1 : ν ^ ((d : ℝ) / (2 * q) - 2) ≤ 1 :=
        Real.rpow_le_one hν0.le (by linarith) hexp_nn
      calc ν⁻¹ * δ ^ ((d : ℝ) - 2 * q)
          = κ ^ ((d : ℝ) - 2 * q) * (ν ^ (-1 : ℝ) * ν ^ ((d : ℝ) / (2 * q) - 1)) := by
            rw [hpow, Real.rpow_neg_one]; ring
        _ = κ ^ ((d : ℝ) - 2 * q) * ν ^ ((d : ℝ) / (2 * q) - 2) := by
            rw [← Real.rpow_add hν0]; congr 2; ring
        _ ≤ κ ^ ((d : ℝ) - 2 * q) * 1 := mul_le_mul_of_nonneg_left hnu_le1 (by positivity)
        _ ≤ κ ^ ((d : ℝ) - 2 * q) + 1 := by linarith
    calc ν⁻¹ * Real.exp (-|ρ|) * (Real.pi * |∫ y in S_in, F_g y.1 / ‖normalVec Ω y.1‖ ∂μ_S|)
        ≤ ν⁻¹ * 1 * (Real.pi * (M_F * c_low⁻¹ * (C_inter * δ ^ ((d : ℝ) - 2 * q)))) := by
          gcongr
      _ = Real.pi * M_F * c_low⁻¹ * C_inter * (ν⁻¹ * δ ^ ((d : ℝ) - 2 * q)) := by ring
      _ ≤ Real.pi * M_F * c_low⁻¹ * C_inter * (κ ^ ((d : ℝ) - 2 * q) + 1) :=
          mul_le_mul_of_nonneg_left hnu_δ (by positivity)
  have hlog2_le1 : Real.log 2 ≤ 1 := by
    rw [Real.log_le_iff_le_exp zero_lt_two]; linarith [Real.add_one_le_exp (1 : ℝ)]
  have hdecomp : localChartSingularIntegral D Ω F_g ρ ν -
        ν⁻¹ * Real.exp (-|ρ|) * localChartAsymptoticIntegral hD_open hΩ F_g =
      (((∫ x in 𝔇₁, g_osc x) + (∫ x in 𝔇₂, g_osc x)) +
        ((∫ x in 𝔇₃, g_osc x) - (∫ x in W_δ, g_osc x))) +
        ((∫ x in W_δ, g_osc x) - ν⁻¹ * Real.exp (-|ρ|) * I_δ_zero) +
        (ν⁻¹ * Real.exp (-|ρ|) * (I_δ_zero - localChartAsymptoticIntegral hD_open hΩ F_g)) := by
    rw [hI_split]; ring
  have htri0 : |localChartSingularIntegral D Ω F_g ρ ν -
        ν⁻¹ * Real.exp (-|ρ|) * localChartAsymptoticIntegral hD_open hΩ F_g| =
      |(((∫ x in 𝔇₁, g_osc x) + (∫ x in 𝔇₂, g_osc x)) +
          ((∫ x in 𝔇₃, g_osc x) - (∫ x in W_δ, g_osc x))) +
          ((∫ x in W_δ, g_osc x) - ν⁻¹ * Real.exp (-|ρ|) * I_δ_zero) +
          (ν⁻¹ * Real.exp (-|ρ|) * (I_δ_zero - localChartAsymptoticIntegral hD_open hΩ F_g))| :=
    congrArg abs hdecomp
  have htri1 := abs_add_le
    ((((∫ x in 𝔇₁, g_osc x) + (∫ x in 𝔇₂, g_osc x)) +
      ((∫ x in 𝔇₃, g_osc x) - (∫ x in W_δ, g_osc x))) +
      ((∫ x in W_δ, g_osc x) - ν⁻¹ * Real.exp (-|ρ|) * I_δ_zero))
    (ν⁻¹ * Real.exp (-|ρ|) * (I_δ_zero - localChartAsymptoticIntegral hD_open hΩ F_g))
  have htri2 := abs_add_le
    (((∫ x in 𝔇₁, g_osc x) + (∫ x in 𝔇₂, g_osc x)) +
      ((∫ x in 𝔇₃, g_osc x) - (∫ x in W_δ, g_osc x)))
    ((∫ x in W_δ, g_osc x) - ν⁻¹ * Real.exp (-|ρ|) * I_δ_zero)
  have htri3 := abs_add_le
    ((∫ x in 𝔇₁, g_osc x) + (∫ x in 𝔇₂, g_osc x))
    ((∫ x in 𝔇₃, g_osc x) - (∫ x in W_δ, g_osc x))
  have htri4 := abs_add_le (∫ x in 𝔇₁, g_osc x) (∫ x in 𝔇₂, g_osc x)
  have hsum_le : C_ball1 + (C_outer_const + C_outer_chi * chiFactor (d : ℝ) (4 * q) ν) + C_ball1 +
      C_fib_tot * chiFactor (d : ℝ) (4 * q) ν + C_tail ≤
      C_all * chiFactor (d : ℝ) (4 * q) ν := by
    have hlog_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
    have hlog_le_chi := log_two_le_chiFactor hν0 hν_half (d : ℝ) (4 * q)
    have houter_eq : C_outer_const + C_outer_chi = C_outer := by
      dsimp only [C_outer_const, C_outer_chi, C_outer]; ring
    dsimp only [C_all]
    rw [div_mul_eq_mul_div, le_div_iff₀ hlog_pos]
    have hnonneg_c : 0 ≤ 2 * C_ball1 + C_outer + C_fib_tot + C_tail + 1 := by positivity
    calc (C_ball1 + (C_outer_const + C_outer_chi * chiFactor (d : ℝ) (4 * q) ν) + C_ball1 +
            C_fib_tot * chiFactor (d : ℝ) (4 * q) ν + C_tail) * Real.log 2
        = (2 * C_ball1 + C_outer_const + C_tail) * Real.log 2 +
            (C_outer_chi + C_fib_tot) * Real.log 2 * chiFactor (d : ℝ) (4 * q) ν := by ring
      _ ≤ (2 * C_ball1 + C_outer_const + C_tail) * chiFactor (d : ℝ) (4 * q) ν +
            (C_outer_chi + C_fib_tot) * 1 * chiFactor (d : ℝ) (4 * q) ν := by
          gcongr
          exact chiFactor_nonneg (d : ℝ) (4 * q) ν
      _ ≤ (2 * C_ball1 + (C_outer_const + C_outer_chi) + C_fib_tot + C_tail + 1) *
            chiFactor (d : ℝ) (4 * q) ν := by
          nlinarith only [chiFactor_nonneg (d : ℝ) (4 * q) ν]
      _ = (2 * C_ball1 + C_outer + C_fib_tot + C_tail + 1) * chiFactor (d : ℝ) (4 * q) ν := by
          rw [houter_eq]
  have hI₃' : |(∫ x in 𝔇₃, g_osc x) - ∫ x in W_δ, g_osc x| ≤ C_ball1 := hI₃_W_diff
  have hfib' : |(∫ x in W_δ, g_osc x) - ν⁻¹ * Real.exp (-|ρ|) * I_δ_zero| ≤
      C_fib_tot * chiFactor (d : ℝ) (4 * q) ν := hfib_int_diff
  linarith only [htri0, htri1, htri2, htri3, htri4, hI₁_bound, hI₂_bound, hI₃',
    hfib', htail_bound, hsum_le]

/-- **Uniform local chart asymptotic bound (`\eqref{I_a_final}`) — critical zero at the origin**:
for any compact `K \subseteq D` and derivative bound `B \in \mathbb{R}`, a single constant `C > 0`
controls `|I_\nu^{\mathrm{loc}} - \nu^{-1} e^{-|\rho|} I_0^{\mathrm{loc}}|` across all
`F_g \in C^2_c(D)` supported in `K` with `C^2` derivatives bounded by `B`. -/
theorem localChart_critical_asymptotic_bound_uniform
    {D : Set (EuclideanSpace ℝ (Fin d))} (hD_open : IsOpen D) (hD_bdd : Bornology.IsBounded D)
    (hD_unit : ∀ x ∈ D, ‖x‖ < 1) (h0D : (0 : EuclideanSpace ℝ (Fin d)) ∈ D)
    {Ω : EuclideanSpace ℝ (Fin d) → ℝ} (hΩ : ContDiff ℝ 5 Ω) (hΩ0 : Ω 0 = 0)
    {K : Set (EuclideanSpace ℝ (Fin d))} (hK_comp : IsCompact K) (hK_sub : K ⊆ D)
    {q c_low c_up : ℝ} (hq : 1 ≤ q) (hc_low : 0 < c_low) (hc_up : 0 < c_up)
    (hdq : 4 * q ≤ (d : ℝ))
    (hgrad_lower : ∀ x ∈ D, c_low * ‖x‖ ^ q ≤ ‖gradient Ω x‖)
    (hgrad_upper : ∀ x ∈ D, ‖gradient Ω x‖ ≤ c_up * ‖x‖)
    (hD_prop : ∀ x ∈ D,
      zeroLevelSet Ω ∩ frontier D = ∅ ∨
      Metric.infDist x (zeroLevelSet Ω ∩ D) < Metric.infDist x (zeroLevelSet Ω ∩ frontier D))
    (B : ℝ) :
    ∃ C > 0, ∀ {F_g : EuclideanSpace ℝ (Fin d) → ℝ}, ContDiff ℝ 2 F_g → tsupport F_g ⊆ K →
      (∀ z, ‖F_g z‖ ≤ B ∧ ‖fderiv ℝ F_g z‖ ≤ B ∧ ‖fderiv ℝ (fderiv ℝ F_g) z‖ ≤ B) →
      ∀ {ν ρ : ℝ}, 0 < ν → ν ≤ 1 / 2 →
        |localChartSingularIntegral D Ω F_g ρ ν -
          ν⁻¹ * Real.exp (-|ρ|) * localChartAsymptoticIntegral hD_open hΩ F_g| ≤
          C * chiFactor (d : ℝ) (4 * q) ν := by
  have hq_pos : 0 < q := lt_of_lt_of_le zero_lt_one hq
  have hd_pos : (0 : ℝ) < d := by linarith
  have hd1 : 1 ≤ d := by
    have : 0 < d := Nat.cast_pos.mp hd_pos
    omega
  obtain ⟨M_ray, hM_ray1, hray_all⟩ := exists_ray_deriv_bounds_of_fderiv_bounds hD_bdd hΩ B
  let M_F : ℝ := max B 1
  have hM_F_pos : 0 < M_F := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  obtain ⟨r_K, hr_K_pos, hr_K_sub⟩ := hK_comp.exists_thickening_subset_open hD_open hK_sub
  let K₁ : Set (EuclideanSpace ℝ (Fin d)) :=
    Metric.closedBall 0 1 ∩ closure (Metric.thickening (r_K / 2) K)
  have hK₁_comp : IsCompact K₁ := (isCompact_closedBall 0 1).inter_right isClosed_closure
  have hK₁_sub : K₁ ⊆ D := by
    intro x hx
    apply hr_K_sub
    rw [Metric.mem_thickening_iff]
    obtain ⟨z, hz_th, hxz⟩ := Metric.mem_closure_iff.mp hx.2 (r_K / 2) (by positivity)
    rw [Metric.mem_thickening_iff] at hz_th
    obtain ⟨w, hwK, hzw⟩ := hz_th
    exact ⟨w, hwK, lt_of_le_of_lt (dist_triangle x z w) (by linarith only [hxz, hzw])⟩
  obtain ⟨r_0, hr_0_pos, hr_0_sub⟩ :=
    Metric.nhds_basis_closedBall.mem_iff.mp (hD_open.mem_nhds h0D)
  let β : ℝ := min (r_0 / 3) (1 / 4)
  have hβ_pos : 0 < β := lt_min (by positivity) (by norm_num)
  have hβ_half : β < 1 / 2 := lt_of_le_of_lt (min_le_right _ _) (by norm_num)
  have h2β_sub : Metric.closedBall 0 (2 * β) ⊆ D := by
    refine Subset.trans (Metric.closedBall_subset_closedBall ?_) hr_0_sub
    have h1 : β ≤ r_0 / 3 := min_le_left _ _
    linarith only [h1, hr_0_pos]
  obtain ⟨Θ₁, hΘ₁_mem, htub_all⟩ := tubular_lintegral_eq hD_open hD_bdd hΩ hd1
  obtain ⟨Θ₂, hΘ₂_mem, C_μ, hC_μ1, hμ_bounds⟩ := normalJacobianFactor_bounds hD_bdd hΩ
  obtain ⟨Θ₃, hΘ₃_mem, hfib_all⟩ :=
    fiberOscillatoryIntegral_sub_asymptotic_le_of_ray_bounds hD_bdd hΩ
  obtain ⟨Θ₄, hΘ₄_mem, hinj_all⟩ := normalParamMap_injOn hD_bdd (hΩ.of_le (by norm_cast))
  let Θ_min : ℝ := min Θ₁ (min Θ₂ (min Θ₃ (min Θ₄
    (min (1 / (2 * (c_up + 1))) (r_K / (4 * (c_up + 1)))))))
  let Θ : ℝ := (1 / 2) * Θ_min
  have hΘ_min_pos : 0 < Θ_min :=
    lt_min hΘ₁_mem.1 (lt_min hΘ₂_mem.1 (lt_min hΘ₃_mem.1 (lt_min hΘ₄_mem
      (lt_min (by positivity) (by positivity)))))
  have hΘ_pos : 0 < Θ := by dsimp only [Θ]; linarith only [hΘ_min_pos]
  have hΘ_lt1 : Θ < Θ₁ := by
    have hle : Θ_min ≤ Θ₁ := min_le_left _ _
    dsimp only [Θ]; linarith only [hle, hΘ_min_pos]
  have hΘ_lt2 : Θ < Θ₂ := by
    have hle : Θ_min ≤ Θ₂ := le_trans (min_le_right _ _) (min_le_left _ _)
    dsimp only [Θ]; linarith only [hle, hΘ_min_pos]
  have hΘ_lt3 : Θ < Θ₃ := by
    have hle : Θ_min ≤ Θ₃ :=
      le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_left _ _))
    dsimp only [Θ]; linarith only [hle, hΘ_min_pos]
  have hΘ_lt4 : Θ < Θ₄ := by
    have hle : Θ_min ≤ Θ₄ :=
      le_trans (min_le_right _ _) (le_trans (min_le_right _ _)
        (le_trans (min_le_right _ _) (min_le_left _ _)))
    dsimp only [Θ]; linarith only [hle, hΘ_min_pos]
  have hΘ_half : Θ ≤ 1 / (2 * (c_up + 1)) := by
    have hle : Θ_min ≤ 1 / (2 * (c_up + 1)) :=
      le_trans (min_le_right _ _) (le_trans (min_le_right _ _)
        (le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_left _ _))))
    dsimp only [Θ]; linarith only [hle, hΘ_min_pos]
  have hΘ_rK : Θ < r_K / (4 * (c_up + 1)) := by
    have hle : Θ_min ≤ r_K / (4 * (c_up + 1)) :=
      le_trans (min_le_right _ _) (le_trans (min_le_right _ _)
        (le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_right _ _))))
    dsimp only [Θ]; linarith only [hle, hΘ_min_pos]
  obtain ⟨C_fib, hC_fib_pos, hfib_bound⟩ := hfib_all Θ ⟨hΘ_pos, hΘ_lt3⟩ hM_ray1
  obtain ⟨C_bar, hC_bar_pos, hbar_bound⟩ :=
    gradientFlow_barrier_rpow hD_open hD_unit h0D hΩ hΩ0 hq hc_low hgrad_lower hD_prop
      hΘ_pos hβ_pos h2β_sub
  obtain ⟨C_rad, hC_rad_pos, hrad_outer⟩ :=
    dyadic_outer_rpow_lintegral_le hd1 (α := 4 * q) hdq (R := 1) zero_lt_one
  obtain ⟨C_sdiff, hC_sdiff_pos, hsdiff_bound⟩ :=
    lintegral_regularZeroEuclidean_sdiff_ball_le hD_open hD_bdd hD_unit hΩ hd1 hq hc_low hc_up
      hgrad_lower hgrad_upper hK₁_comp hK₁_sub (p := 3 * q) (by linarith only [hq, hdq])
  obtain ⟨C_inter, hC_inter_pos, hinter_bound⟩ :=
    lintegral_regularZeroEuclidean_inter_ball_le hD_open hD_bdd hD_unit hΩ hd1 hq hc_low hc_up
      hgrad_lower hgrad_upper hK₁_comp hK₁_sub (p := q) (by linarith only [hq, hdq])
  have hstep_half : ∀ {x₀ : EuclideanSpace ℝ (Fin d)}, x₀ ∈ D → ∀ {θ : ℝ}, |θ| < Θ →
      |θ| * ‖normalVec Ω x₀‖ ≤ (1 / 2) * ‖x₀‖ := by
    intro x₀ hx₀ θ hθ
    have hup : ‖normalVec Ω x₀‖ ≤ c_up * ‖x₀‖ := hgrad_upper x₀ hx₀
    have hΘc : Θ * c_up ≤ 1 / 2 := by
      have h1 := (le_div_iff₀ (by positivity : (0 : ℝ) < 2 * (c_up + 1))).mp hΘ_half
      nlinarith
    calc |θ| * ‖normalVec Ω x₀‖ ≤ Θ * (c_up * ‖x₀‖) :=
          mul_le_mul hθ.le hup (norm_nonneg _) hΘ_pos.le
      _ = (Θ * c_up) * ‖x₀‖ := by ring
      _ ≤ (1 / 2) * ‖x₀‖ := mul_le_mul_of_nonneg_right hΘc (norm_nonneg _)
  have hstep_rK : ∀ {x₀ : EuclideanSpace ℝ (Fin d)}, x₀ ∈ D → ∀ {θ : ℝ}, |θ| < Θ →
      |θ| * ‖normalVec Ω x₀‖ < r_K / 2 := by
    intro x₀ hx₀ θ hθ
    have hup : ‖normalVec Ω x₀‖ ≤ c_up * ‖x₀‖ := hgrad_upper x₀ hx₀
    calc |θ| * ‖normalVec Ω x₀‖ ≤ Θ * (c_up * ‖x₀‖) :=
          mul_le_mul hθ.le hup (norm_nonneg _) hΘ_pos.le
      _ ≤ Θ * (2 * (c_up + 1)) := by
          have : c_up * ‖x₀‖ ≤ 2 * (c_up + 1) := by nlinarith [hD_unit x₀ hx₀]
          exact mul_le_mul_of_nonneg_left this hΘ_pos.le
      _ < r_K / 2 := by
          have h1 := (lt_div_iff₀ (by positivity : (0 : ℝ) < 4 * (c_up + 1))).mp hΘ_rK
          linarith only [h1]
  have houter_Ω_bound : ∃ c_Ω > 0, ∀ x ∈ K \ (Metric.ball 0 β ∪ tubularNeighborhood D Ω Θ),
      c_Ω ≤ |Ω x| := by
    by_cases hSigma₀_ne : (regularZeroEuclidean D Ω).Nonempty
    · obtain ⟨α, hα_mem, hα_prop⟩ :=
        mem_tubularNeighborhood_of_infDist_le hD_open hD_unit h0D hΩ hΩ0 hq hc_low
          hgrad_lower hD_prop hSigma₀_ne hΘ_pos
      let K_out : Set (EuclideanSpace ℝ (Fin d)) :=
        {x ∈ K | β ≤ ‖x‖ ∧ α * β ^ q ≤ Metric.infDist x (regularZeroEuclidean D Ω)}
      have hK_out_comp : IsCompact K_out := by
        refine hK_comp.of_isClosed_subset ?_ (fun _ hx ↦ hx.1)
        exact hK_comp.isClosed.inter
          ((isClosed_le continuous_const continuous_norm).inter
            (isClosed_le continuous_const (Metric.continuous_infDist_pt _)))
      have hΩ_ne_out : ∀ x ∈ K_out, |Ω x| ≠ 0 := by
        intro x hx hΩx
        rw [abs_eq_zero] at hΩx
        have hxD : x ∈ D := hK_sub hx.1
        have hx0 : x ≠ 0 := by
          intro h0
          have h0_norm : ‖x‖ = 0 := by rw [h0, norm_zero]
          linarith [hx.2.1, h0_norm]
        have hx_reg : x ∈ regularZeroEuclidean D Ω := by
          rw [mem_regularZeroEuclidean]
          refine ⟨hxD, hΩx, ?_⟩
          intro hg0
          have hlo := hgrad_lower x hxD
          rw [hg0, norm_zero] at hlo
          have : 0 < c_low * ‖x‖ ^ q :=
            mul_pos hc_low (Real.rpow_pos_of_pos (norm_pos_iff.mpr hx0) q)
          linarith
        have hinf0 : Metric.infDist x (regularZeroEuclidean D Ω) = 0 :=
          Metric.infDist_zero_of_mem hx_reg
        linarith [hx.2.2, show 0 < α * β ^ q from mul_pos hα_mem.1 (Real.rpow_pos_of_pos hβ_pos q)]
      have hx_mem_Kout : ∀ x ∈ K \ (Metric.ball 0 β ∪ tubularNeighborhood D Ω Θ),
          x ∈ K_out := by
        intro x hx
        refine ⟨hx.1, ?_, ?_⟩
        · by_contra hlt; push Not at hlt
          exact hx.2 (Or.inl (by rw [Metric.mem_ball, dist_zero_right]; exact hlt))
        · by_contra hlt; push Not at hlt
          have hx_norm : β ≤ ‖x‖ := by
            by_contra hlt2; push Not at hlt2
            exact hx.2 (Or.inl (by rw [Metric.mem_ball, dist_zero_right]; exact hlt2))
          have hxq : β ^ q ≤ ‖x‖ ^ q := Real.rpow_le_rpow hβ_pos.le hx_norm (by linarith)
          have hinf_le : Metric.infDist x (regularZeroEuclidean D Ω) ≤ α * ‖x‖ ^ q := by
            nlinarith [hα_mem.1]
          exact hx.2 (Or.inr (hα_prop x (hK_sub hx.1)
            (norm_pos_iff.mp (by linarith)) hinf_le))
      rcases K_out.eq_empty_or_nonempty with hemp | hne
      · refine ⟨1, zero_lt_one, fun x hx ↦ ?_⟩
        exfalso
        have hx_out := hx_mem_Kout x hx
        rw [hemp] at hx_out; exact hx_out
      · obtain ⟨x_min, hx_min, hmin⟩ :=
          hK_out_comp.exists_isMinOn hne (continuous_abs.comp hΩ.continuous).continuousOn
        exact ⟨|Ω x_min|, lt_of_le_of_ne (abs_nonneg _) (Ne.symm (hΩ_ne_out x_min hx_min)),
          fun x hx ↦ hmin (hx_mem_Kout x hx)⟩
    · let K_out : Set (EuclideanSpace ℝ (Fin d)) := {x ∈ K | β ≤ ‖x‖}
      have hK_out_comp : IsCompact K_out :=
        hK_comp.of_isClosed_subset
          (hK_comp.isClosed.inter (isClosed_le continuous_const continuous_norm))
          (fun _ hx ↦ hx.1)
      have hΩ_ne_out : ∀ x ∈ K_out, |Ω x| ≠ 0 := by
        intro x hx hΩx
        rw [abs_eq_zero] at hΩx
        have hxD : x ∈ D := hK_sub hx.1
        have hx0 : x ≠ 0 := by
          intro h0
          have h0_norm : ‖x‖ = 0 := by rw [h0, norm_zero]
          linarith [hx.2, h0_norm]
        have hx_reg : x ∈ regularZeroEuclidean D Ω := by
          rw [mem_regularZeroEuclidean]
          refine ⟨hxD, hΩx, fun hg0 ↦ ?_⟩
          have hlo := hgrad_lower x hxD
          rw [hg0, norm_zero] at hlo
          linarith [mul_pos hc_low (Real.rpow_pos_of_pos (norm_pos_iff.mpr hx0) q)]
        exact hSigma₀_ne ⟨x, hx_reg⟩
      have hx_mem_Kout : ∀ x ∈ K \ (Metric.ball 0 β ∪ tubularNeighborhood D Ω Θ),
          x ∈ K_out := by
        intro x hx
        refine ⟨hx.1, ?_⟩
        by_contra hlt; push Not at hlt
        exact hx.2 (Or.inl (by rw [Metric.mem_ball, dist_zero_right]; exact hlt))
      rcases K_out.eq_empty_or_nonempty with hemp | hne
      · refine ⟨1, zero_lt_one, fun x hx ↦ ?_⟩
        exfalso; have hx_out := hx_mem_Kout x hx; rw [hemp] at hx_out; exact hx_out
      · obtain ⟨x_min, hx_min, hmin⟩ :=
          hK_out_comp.exists_isMinOn hne (continuous_abs.comp hΩ.continuous).continuousOn
        exact ⟨|Ω x_min|, lt_of_le_of_ne (abs_nonneg _) (Ne.symm (hΩ_ne_out x_min hx_min)),
          fun x hx ↦ hmin (hx_mem_Kout x hx)⟩
  obtain ⟨c_Ω, hc_Ω_pos, hc_Ω_bound⟩ := houter_Ω_bound
  let V₁ : ℝ := (volume (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1)).toReal
  let κ : ℝ := min ((1 / 2) * (2 : ℝ) ^ (1 / (2 * q))) (((2 / 3) * β) * (2 : ℝ) ^ (1 / (2 * q)))
  have hκ_pos : 0 < κ := lt_min (by positivity) (by positivity)
  obtain ⟨C_χ, hC_χ_pos, hχ_scale⟩ := chiFactor_scale_rpow_le (d := (d : ℝ)) hq hκ_pos
  have hK₁_reg : ∀ x ∈ K₁, x ≠ 0 → Ω x = 0 → gradient Ω x ≠ 0 := by
    intro x hxK₁ hx0 _ hg0
    have hlo := hgrad_lower x (hK₁_sub hxK₁)
    rw [hg0, norm_zero] at hlo
    linarith [mul_pos hc_low (Real.rpow_pos_of_pos (norm_pos_iff.mpr hx0) q)]
  have hmapD_K₁ : ∀ y : regularZeroEuclidean D Ω, y.1 ∈ K₁ →
      ∀ θ ∈ Ioo (-Θ) Θ, normalParamMap Ω (y.1, θ) ∈ D := by
    intro y hyK₁ θ hθ
    apply hr_K_sub
    rw [Metric.mem_thickening_iff]
    have hstep : dist (normalParamMap Ω (y.1, θ)) y.1 < r_K / 2 := by
      rw [normalParamMap_def, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs]
      exact hstep_rK y.2.1 (abs_lt.mpr hθ)
    obtain ⟨z', hz'_th, hyz'⟩ :=
      Metric.mem_closure_iff.mp hyK₁.2 (r_K / 2 - dist (normalParamMap Ω (y.1, θ)) y.1)
        (sub_pos.mpr hstep)
    rw [Metric.mem_thickening_iff] at hz'_th
    obtain ⟨w', hw'K, hz'w'⟩ := hz'_th
    have htri1 := dist_triangle (normalParamMap Ω (y.1, θ)) y.1 w'
    have htri2 := dist_triangle y.1 z' w'
    exact ⟨w', hw'K, by linarith only [htri1, htri2, hyz', hz'w']⟩
  have hK_to_K₁ : ∀ {y : regularZeroEuclidean D Ω} {θ : ℝ}, |θ| < Θ →
      normalParamMap Ω (y.1, θ) ∈ K → y.1 ∈ K₁ := by
    intro y θ hθ hxK
    refine ⟨?_, ?_⟩
    · rw [Metric.mem_closedBall, dist_zero_right]
      exact (hD_unit y.1 y.2.1).le
    · apply subset_closure
      rw [Metric.mem_thickening_iff]
      refine ⟨normalParamMap Ω (y.1, θ), hxK, ?_⟩
      rw [normalParamMap_def, dist_comm, dist_eq_norm, add_sub_cancel_left, norm_smul,
        Real.norm_eq_abs]
      exact hstep_rK y.2.1 hθ
  have hnorm_bounds_tub : ∀ {y : regularZeroEuclidean D Ω} {θ : ℝ}, |θ| < Θ →
      (1 / 2) * ‖y.1‖ ≤ ‖normalParamMap Ω (y.1, θ)‖ ∧
      ‖normalParamMap Ω (y.1, θ)‖ ≤ (3 / 2) * ‖y.1‖ := by
    intro y θ hθ
    have hstep := hstep_half y.2.1 hθ
    have hdiff : ‖normalParamMap Ω (y.1, θ) - y.1‖ ≤ (1 / 2) * ‖y.1‖ := by
      simpa [normalParamMap_def, norm_smul, Real.norm_eq_abs] using hstep
    refine ⟨?_, ?_⟩
    · have := norm_sub_norm_le y.1 (normalParamMap Ω (y.1, θ))
      rw [norm_sub_rev] at this
      linarith
    · have := norm_add_le y.1 (normalParamMap Ω (y.1, θ) - y.1)
      rw [add_sub_cancel] at this
      linarith
  have hμ_p_cont : Continuous (fun p : regularZeroEuclidean D Ω × ℝ ↦
      normalJacobianFactor Ω p.1.1 p.2) := by
    have hsub_prod : Continuous (fun p : regularZeroEuclidean D Ω × ℝ ↦ (p.1.1, p.2)) :=
      continuous_subtype_val.prodMap continuous_id
    have hμ_contOn : ContinuousOn
        ((fun q : EuclideanSpace ℝ (Fin d) × ℝ ↦ normalJacobianFactor Ω q.1 q.2) ∘
          (fun p : regularZeroEuclidean D Ω × ℝ ↦ (p.1.1, p.2))) univ :=
      (continuousOn_normalJacobianFactor hΩ).comp hsub_prod.continuousOn
        (fun p _ ↦ ⟨p.1.2.2.2, mem_univ _⟩)
    exact continuousOn_univ.mp hμ_contOn
  let C_ball1 : ℝ := M_F * V₁ * κ ^ d
  let C_outer : ℝ := (M_F / c_Ω ^ 2) * V₁ + (M_F / C_bar ^ 2) * C_rad * C_χ +
    M_F * V₁ * ((3 / 2 : ℝ) * κ) ^ d
  let C_fib_tot : ℝ := C_fib * c_low ^ (-3 : ℝ) * C_sdiff * C_χ
  let C_tail : ℝ := Real.pi * M_F * c_low⁻¹ * C_inter * (κ ^ ((d : ℝ) - 2 * q) + 1)
  let C_all : ℝ := (2 * C_ball1 + C_outer + C_fib_tot + C_tail + 1) / Real.log 2
  have hμ_nn_Θ : ∀ x₀ ∈ D, ∀ θ ∈ Ioo (-Θ) Θ, 0 ≤ normalJacobianFactor Ω x₀ θ := by
    intro x₀ hx₀ θ hθ
    have hlo := (hμ_bounds Θ ⟨hΘ_pos, hΘ_lt2⟩ x₀ hx₀ θ hθ).1
    exact le_trans (inv_nonneg.mpr (by linarith)) hlo
  refine ⟨C_all, by positivity, fun {F_g} hFg hsupp_K hB_F {ν ρ} hν0 hν_half ↦ ?_⟩
  have hF_bound : ∀ x, |F_g x| ≤ M_F := fun x ↦ by
    rw [← Real.norm_eq_abs]
    exact le_trans (hB_F x).1 (le_max_left B 1)
  exact localChart_critical_asymptotic_bound_step hD_open hD_unit Ω F_g hΩ hFg
    hq hc_low hdq hgrad_lower hgrad_upper hK₁_comp hK₁_sub hsupp_K
    hM_F_pos hF_bound hβ_pos hΘ_pos hC_fib_pos hC_bar_pos hC_rad_pos hC_sdiff_pos
    hC_inter_pos hc_Ω_pos hC_χ_pos hκ_pos (min_le_left _ _) (min_le_right _ _)
    (hinj_all Θ ⟨hΘ_pos, hΘ_lt4⟩) hμ_nn_Θ (htub_all Θ ⟨hΘ_pos, hΘ_lt1⟩)
    (hfib_bound hFg (hray_all hFg hB_F)) hbar_bound hrad_outer hsdiff_bound hinter_bound
    hc_Ω_bound hχ_scale hK₁_reg hmapD_K₁ hK_to_K₁ hnorm_bounds_tub hμ_p_cont hν0 hν_half

/-- **Local chart asymptotic bound (`\eqref{I_a_final}`) — critical zero at the origin**:
under the local coordinate hypotheses of `Section 1.3` (`\eqref{D_property}`, `\eqref{grad_cond}`,
`\eqref{grad_upper}`) with `d \geq 4q`, `q \geq 1`, `F_g \in C^2_c(D)`, and `\Omega \in C^5`,
`|I_\nu^{\mathrm{loc}} - \nu^{-1} e^{-|\rho|} I_0^{\mathrm{loc}}| \leq C \chi_{d, 4q}(\nu)`
uniformly for `\nu \in (0, 1/2]` and `\rho \in \mathbb{R}`. -/
theorem localChart_critical_asymptotic_bound
    {D : Set (EuclideanSpace ℝ (Fin d))} (hD_open : IsOpen D) (hD_bdd : Bornology.IsBounded D)
    (hD_unit : ∀ x ∈ D, ‖x‖ < 1) (h0D : (0 : EuclideanSpace ℝ (Fin d)) ∈ D)
    {Ω F_g : EuclideanSpace ℝ (Fin d) → ℝ} (hΩ : ContDiff ℝ 5 Ω) (hΩ0 : Ω 0 = 0)
    (hFg : ContDiff ℝ 2 F_g) (hsupp_sub : tsupport F_g ⊆ D)
    {q c_low c_up : ℝ} (hq : 1 ≤ q) (hc_low : 0 < c_low) (hc_up : 0 < c_up)
    (hdq : 4 * q ≤ (d : ℝ))
    (hgrad_lower : ∀ x ∈ D, c_low * ‖x‖ ^ q ≤ ‖gradient Ω x‖)
    (hgrad_upper : ∀ x ∈ D, ‖gradient Ω x‖ ≤ c_up * ‖x‖)
    (hD_prop : ∀ x ∈ D,
      zeroLevelSet Ω ∩ frontier D = ∅ ∨
      Metric.infDist x (zeroLevelSet Ω ∩ D) < Metric.infDist x (zeroLevelSet Ω ∩ frontier D)) :
    ∃ C > 0, ∀ {ν ρ : ℝ}, 0 < ν → ν ≤ 1 / 2 →
      |localChartSingularIntegral D Ω F_g ρ ν -
        ν⁻¹ * Real.exp (-|ρ|) * localChartAsymptoticIntegral hD_open hΩ F_g| ≤
        C * chiFactor (d : ℝ) (4 * q) ν := by
  let K := tsupport F_g
  have hK_comp : IsCompact K :=
    hD_bdd.isCompact_closure.of_isClosed_subset (isClosed_tsupport F_g)
      (hsupp_sub.trans subset_closure)
  have hcs0 : HasCompactSupport F_g := hK_comp
  obtain ⟨B₀, hB₀⟩ := hcs0.exists_bound_of_continuous hFg.continuous
  have hcs1 : HasCompactSupport (fderiv ℝ F_g) := hcs0.fderiv ℝ
  obtain ⟨B₁, hB₁⟩ := hcs1.exists_bound_of_continuous
    (hFg.fderiv_right (by norm_cast : (1 : WithTop ℕ∞) + 1 ≤ 2)).continuous
  have hcs2 : HasCompactSupport (fderiv ℝ (fderiv ℝ F_g)) := hcs1.fderiv ℝ
  obtain ⟨B₂, hB₂⟩ := hcs2.exists_bound_of_continuous
    (((hFg.fderiv_right (by norm_cast : (1 : WithTop ℕ∞) + 1 ≤ 2)).fderiv_right
      (by norm_cast : (0 : WithTop ℕ∞) + 1 ≤ 1))).continuous
  let B := max B₀ (max B₁ B₂)
  obtain ⟨C, hC_pos, hC⟩ := localChart_critical_asymptotic_bound_uniform hD_open hD_bdd hD_unit
    h0D hΩ hΩ0 hK_comp hsupp_sub hq hc_low hc_up hdq hgrad_lower hgrad_upper hD_prop B
  refine ⟨C, hC_pos, fun {ν ρ} hν0 hν_half ↦ hC hFg Subset.rfl (fun z ↦ ⟨?_, ?_, ?_⟩) hν0 hν_half⟩
  · exact le_trans (hB₀ z) (le_max_left _ _)
  · exact le_trans (hB₁ z) (le_trans (le_max_left _ _) (le_max_right _ _))
  · exact le_trans (hB₂ z) (le_trans (le_max_right _ _) (le_max_right _ _))

end CriticalChartBound

end Papers.arxiv_2509_21604
