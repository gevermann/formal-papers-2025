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

public import Papers.arxiv_2509_21604.HypersurfaceChartBridge

import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Chart Pullback and Fiberwise Bounds for `I^A_\nu` (`Section 1.1` & `Section 3`)

Chart pullback, ball bounds, and fiberwise asymptotic estimates for the variable-damping
singular integral `I^A_\nu` from Alexey Elokhin, *Asymptotics for a class
of singular integrals of quotients with highly degenerate denominators* (`arXiv:2509.21604v1`),
`integrals_en_7_.tex` lines 55–80:

* `Papers.arxiv_2509_21604.localChartDampedIntegral`: the local coordinate damped integral
  `\int_D F_g(x) / (\Omega(x)^2 + \nu^2 \Gamma(x)^2)\,dx`.
* `Papers.arxiv_2509_21604.fiberDampedIntegral`: the fiberwise damped integral along the
  normal ray `(-\Theta, \Theta)` at `x_0 \in \Sigma_0`.
* `Papers.arxiv_2509_21604.ambient_singularIntegralA_eq_localChart`: identification of
  `singularIntegralA` for compactly supported integrands in a chart with
  `localChartDampedIntegral`.
* `Papers.arxiv_2509_21604.fiberDamped_sub_oscillatory_le` and
  `Papers.arxiv_2509_21604.fiberDamped_sub_asymptotic_le_of_ray_bounds`: uniform fiberwise
  comparison with `fiberOscillatoryIntegral` at `\rho = 0` and `\nu' = \nu \Gamma(x_0)`.
-/

public section

open Bundle Filter MeasureTheory Metric Module Riemannian.Tensor Set TauCeti
open scoped ContDiff ENNReal InnerProductSpace Manifold Matrix NNReal Topology

noncomputable section

namespace Papers.arxiv_2509_21604

section DampedDefinitions

variable {d : ℕ}

/-- Local coordinate variable-damping singular integral `I^{A,\mathrm{loc}}_\nu`. -/
@[expose] def localChartDampedIntegral (D : Set (EuclideanSpace ℝ (Fin d)))
    (Ω F_g Γ : EuclideanSpace ℝ (Fin d) → ℝ) (ν : ℝ) : ℝ :=
  ∫ x in D, F_g x / (Ω x ^ 2 + ν ^ 2 * Γ x ^ 2)

/-- Unfolding lemma for `localChartDampedIntegral`. -/
theorem localChartDampedIntegral_def (D : Set (EuclideanSpace ℝ (Fin d)))
    (Ω F_g Γ : EuclideanSpace ℝ (Fin d) → ℝ) (ν : ℝ) :
    localChartDampedIntegral D Ω F_g Γ ν =
      ∫ x in D, F_g x / (Ω x ^ 2 + ν ^ 2 * Γ x ^ 2) :=
  rfl

/-- Fiberwise variable-damping integral along the normal segment `(-\Theta, \Theta)` at
`x_0 \in \Sigma_0`. -/
@[expose] def fiberDampedIntegral (Ω F_g Γ : EuclideanSpace ℝ (Fin d) → ℝ)
    (x₀ : EuclideanSpace ℝ (Fin d)) (Θ ν : ℝ) : ℝ :=
  ∫ θ in (-Θ)..Θ,
    (‖normalVec Ω x₀‖ * (normalJacobianFactor Ω x₀ θ * F_g (normalParamMap Ω (x₀, θ)))) /
      (Ω (normalParamMap Ω (x₀, θ)) ^ 2 + ν ^ 2 * Γ (normalParamMap Ω (x₀, θ)) ^ 2)

/-- Unfolding lemma for `fiberDampedIntegral`. -/
theorem fiberDampedIntegral_def (Ω F_g Γ : EuclideanSpace ℝ (Fin d) → ℝ)
    (x₀ : EuclideanSpace ℝ (Fin d)) (Θ ν : ℝ) :
    fiberDampedIntegral Ω F_g Γ x₀ Θ ν =
      ∫ θ in (-Θ)..Θ,
        (‖normalVec Ω x₀‖ * (normalJacobianFactor Ω x₀ θ * F_g (normalParamMap Ω (x₀, θ)))) /
          (Ω (normalParamMap Ω (x₀, θ)) ^ 2 + ν ^ 2 * Γ (normalParamMap Ω (x₀, θ)) ^ 2) :=
  rfl

/-- Trivial ball estimate for `I^{A,\mathrm{loc}}_\nu`: on any `S \subseteq D`, the damped
integral over `S \cap B_r` is bounded by `(M_F / \gamma_{\min}^2) \mathrm{vol}(B_1) r^d \nu^{-2}`.
-/
theorem abs_setIntegral_damped_inter_ball_le
    {D S : Set (EuclideanSpace ℝ (Fin d))} (hSD : S ⊆ D)
    (Ω F_g Γ : EuclideanSpace ℝ (Fin d) → ℝ)
    {M_F γ_min : ℝ} (hM_F : 0 ≤ M_F) (hF_bound : ∀ x ∈ D, |F_g x| ≤ M_F)
    (hγ_min : 0 < γ_min) (hΓ_lo : ∀ x ∈ D, γ_min ≤ Γ x)
    {r ν : ℝ} (hr : 0 < r) (hν : 0 < ν) :
    |∫ x in S ∩ Metric.ball 0 r, F_g x / (Ω x ^ 2 + ν ^ 2 * Γ x ^ 2)| ≤
      (M_F / γ_min ^ 2) * (volume (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1)).toReal *
        r ^ d * ν ^ (-2 : ℝ) := by
  let g : EuclideanSpace ℝ (Fin d) → ℝ := fun x ↦ F_g x / (Ω x ^ 2 + ν ^ 2 * Γ x ^ 2)
  have hfin : volume (S ∩ Metric.ball (0 : EuclideanSpace ℝ (Fin d)) r) < ⊤ :=
    lt_of_le_of_lt (measure_mono inter_subset_right) measure_ball_lt_top
  have hpt : ∀ x ∈ S ∩ Metric.ball (0 : EuclideanSpace ℝ (Fin d)) r,
      ‖g x‖ ≤ (M_F / γ_min ^ 2) * ν ^ (-2 : ℝ) := by
    intro x hx
    have hxD : x ∈ D := hSD hx.1
    have hγx : γ_min ≤ Γ x := hΓ_lo x hxD
    have hγsq : γ_min ^ 2 ≤ Γ x ^ 2 :=
      pow_le_pow_left₀ hγ_min.le hγx 2
    have hden_lo : ν ^ 2 * γ_min ^ 2 ≤ Ω x ^ 2 + ν ^ 2 * Γ x ^ 2 := by
      have h1 : ν ^ 2 * γ_min ^ 2 ≤ ν ^ 2 * Γ x ^ 2 :=
        mul_le_mul_of_nonneg_left hγsq (sq_nonneg ν)
      linarith [sq_nonneg (Ω x)]
    have hden_pos : 0 < Ω x ^ 2 + ν ^ 2 * Γ x ^ 2 := by
      have : 0 < ν ^ 2 * γ_min ^ 2 := mul_pos (sq_pos_of_pos hν) (sq_pos_of_pos hγ_min)
      linarith
    rw [Real.norm_eq_abs]
    dsimp only [g]
    rw [abs_div, abs_of_pos hden_pos]
    calc |F_g x| / (Ω x ^ 2 + ν ^ 2 * Γ x ^ 2)
        ≤ M_F / (ν ^ 2 * γ_min ^ 2) :=
          div_le_div₀ hM_F (hF_bound x hxD)
            (mul_pos (sq_pos_of_pos hν) (sq_pos_of_pos hγ_min)) hden_lo
      _ = (M_F / γ_min ^ 2) * ν ^ (-2 : ℝ) := by
          rw [Real.rpow_neg hν.le]
          norm_cast
          ring
  have hnorm_le := norm_setIntegral_le_of_norm_le_const hfin hpt
  rw [Real.norm_eq_abs] at hnorm_le
  have hvol_le : (volume (S ∩ Metric.ball (0 : EuclideanSpace ℝ (Fin d)) r)).toReal ≤
      (volume (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1)).toReal * r ^ d := by
    have h1 : volume (S ∩ Metric.ball (0 : EuclideanSpace ℝ (Fin d)) r) ≤
        volume (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) r) := measure_mono inter_subset_right
    have h2 : volume (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) r) =
        ENNReal.ofReal (r ^ d) * volume (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1) := by
      rw [Measure.addHaar_ball_of_pos volume (0 : EuclideanSpace ℝ (Fin d)) hr,
        finrank_euclideanSpace_fin]
    have h3 : (volume (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) r)).toReal =
        (volume (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1)).toReal * r ^ d := by
      rw [h2, ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity), mul_comm]
    rw [← h3]
    exact ENNReal.toReal_mono measure_ball_lt_top.ne h1
  calc |∫ x in S ∩ Metric.ball 0 r, g x|
      ≤ ((M_F / γ_min ^ 2) * ν ^ (-2 : ℝ)) *
          (volume (S ∩ Metric.ball (0 : EuclideanSpace ℝ (Fin d)) r)).toReal := hnorm_le
    _ ≤ ((M_F / γ_min ^ 2) * ν ^ (-2 : ℝ)) *
          ((volume (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1)).toReal * r ^ d) :=
        mul_le_mul_of_nonneg_left hvol_le (by positivity)
    _ = (M_F / γ_min ^ 2) * (volume (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1)).toReal *
          r ^ d * ν ^ (-2 : ℝ) := by ring

end DampedDefinitions

section ManifoldChartPullback

/-- Manifold-to-chart pullback identity for `singularIntegralA` on compactly supported chart
pieces. -/
theorem ambient_singularIntegralA_eq_localChart
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [MetricSpace M] [ChartedSpace H M] [IsManifold I 1 M]
    [MeasurableSpace M] [BorelSpace M] [SecondCountableTopology M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]
    (x₀ a : M)
    {D : Set (EuclideanSpace ℝ (Fin (finrank ℝ E)))} (hD_open : IsOpen D)
    (hD_bdd : Bornology.IsBounded D)
    (hD_target : D ⊆ chartCoordTarget I x₀ a)
    {K_D : Set (EuclideanSpace ℝ (Fin (finrank ℝ E)))}
    (hK_D : IsCompact K_D) (hK_D_sub : K_D ⊆ D)
    {Ω ΓA : M → ℝ} (hΩ : Continuous Ω) (hΓA_cont : Continuous ΓA) (hΓA_ne : ∀ x, ΓA x ≠ 0)
    {Ω_loc Γ_loc : EuclideanSpace ℝ (Fin (finrank ℝ E)) → ℝ}
    (hΩ_loc : Continuous Ω_loc) (hΓ_loc : Continuous Γ_loc) (hΓ_loc_ne : ∀ y, Γ_loc y ≠ 0)
    (hΩ_agree : ∀ y ∈ D, Ω_loc y = Ω (chartCoordInv I x₀ a y))
    (hΓ_agree : ∀ y ∈ D, Γ_loc y = ΓA (chartCoordInv I x₀ a y))
    {g : M → ℝ} (hg : Continuous g)
    (hg_supp : tsupport g ⊆ chartCoordInv I x₀ a '' K_D)
    {F_g : EuclideanSpace ℝ (Fin (finrank ℝ E)) → ℝ} (hFg_cont : Continuous F_g)
    (hFg_agree : ∀ y ∈ D,
      F_g y = g (chartCoordInv I x₀ a y) * chartVolumeDensity (I := I) x₀ (chartCoordInv I x₀ a y))
    {ν : ℝ} (hν : ν ≠ 0) :
    singularIntegralA I M g Ω ΓA ν = localChartDampedIntegral D Ω_loc F_g Γ_loc ν := by
  let d := finrank ℝ E
  let ψ_inv := chartCoordInv I x₀ a
  have _ : IsLocallyFiniteMeasure (TauCeti.riemannianVolume I M) :=
    TauCeti.isLocallyFiniteMeasure_riemannianVolume
  let c₀ : EuclideanSpace ℝ (Fin d) := chartEuclEquiv E (extChartAt I x₀ a)
  let A_aff : E → EuclideanSpace ℝ (Fin d) := fun e ↦ chartEuclEquiv E e - c₀
  let A_inv : EuclideanSpace ℝ (Fin d) → E := fun y ↦ (chartEuclEquiv E).symm (y + c₀)
  have hA_left : ∀ e : E, A_inv (A_aff e) = e := fun e ↦ by simp [A_inv, A_aff, sub_add_cancel]
  have hA_right : ∀ y : EuclideanSpace ℝ (Fin d), A_aff (A_inv y) = y := fun y ↦ by
    simp [A_inv, A_aff, add_sub_cancel_right]
  let Ω_E : Set E := A_inv '' D
  have hΩ_E_open : IsOpen Ω_E := by
    have heq : Ω_E = A_aff ⁻¹' D := by
      ext e
      simp only [Ω_E, Set.mem_image, Set.mem_preimage]
      exact ⟨fun ⟨y, hy, hey⟩ ↦ by rw [← hey, hA_right]; exact hy,
        fun he ↦ ⟨A_aff e, he, hA_left e⟩⟩
    rw [heq]
    exact hD_open.preimage ((chartEuclEquiv E).continuous.sub continuous_const)
  have hΩ_E_sub : Ω_E ⊆ (extChartAt I x₀).target := by
    rintro _ ⟨y, hy, rfl⟩
    exact hD_target hy
  let _ : MeasurableSpace E := borel E
  have _ : BorelSpace E := ⟨rfl⟩
  have hA_mp : MeasurePreserving A_aff (Module.finBasis ℝ E).addHaar volume := by
    have hcomp : A_aff = (fun y : EuclideanSpace ℝ (Fin d) ↦ y - c₀) ∘ chartEuclEquiv E := rfl
    rw [hcomp]
    refine MeasurePreserving.comp ?_
      ⟨(chartEuclEquiv E).continuous.measurable, map_chartEuclEquiv_addHaar⟩
    exact measurePreserving_sub_right volume c₀
  have hA_emb : MeasurableEmbedding A_aff :=
    ⟨fun e₁ e₂ h ↦ by simpa [hA_left] using congrArg A_inv h,
      ((chartEuclEquiv E).continuous.sub continuous_const).measurable, fun s hs ↦ by
        have him : A_aff '' s = A_inv ⁻¹' s := by
          ext y
          simp only [Set.mem_image, Set.mem_preimage]
          exact ⟨fun ⟨e, he, hey⟩ ↦ by rw [← hey, hA_left]; exact he,
            fun hy ↦ ⟨A_inv y, hy, hA_right y⟩⟩
        rw [him]
        exact hs.preimage
          ((chartEuclEquiv E).symm.continuous.comp (continuous_add_const _)).measurable⟩
  have hK_M_comp : IsCompact (ψ_inv '' K_D) :=
    hK_D.image_of_continuousOn
      ((continuousOn_chartCoordInv x₀ a).mono (hK_D_sub.trans hD_target))
  let f_M : M → ℝ := fun x ↦ g x / (Ω x ^ 2 + ν ^ 2 * ΓA x ^ 2)
  have hf_M_cont : Continuous f_M := by
    refine hg.div ((hΩ.pow 2).add (continuous_const.mul (hΓA_cont.pow 2))) fun x ↦ ?_
    have hpos : 0 < ν ^ 2 * ΓA x ^ 2 :=
      mul_pos (sq_pos_of_ne_zero hν) (sq_pos_of_ne_zero (hΓA_ne x))
    linarith [sq_nonneg (Ω x)]
  have hf_M_tsupp_sub : tsupport f_M ⊆ ψ_inv '' K_D := by
    refine closure_minimal (Function.support_subset_iff'.mpr fun x hx ↦ ?_) hK_M_comp.isClosed
    have hg0 : g x = 0 := image_eq_zero_of_notMem_tsupport fun hmem ↦ hx (hg_supp hmem)
    simp [f_M, hg0]
  have hf_M_comp_supp : HasCompactSupport f_M :=
    hK_M_comp.of_isClosed_subset (isClosed_tsupport f_M) hf_M_tsupp_sub
  have hf_M_supp_chart : Function.support f_M ⊆
      (extChartAt I x₀).source ∩ extChartAt I x₀ ⁻¹' Ω_E := by
    intro x hx
    obtain ⟨y, hyK, rfl⟩ := hf_M_tsupp_sub (subset_tsupport f_M hx)
    have hyD : y ∈ D := hK_D_sub hyK
    refine ⟨chartCoordInv_mapsTo x₀ a (hD_target hyD), ?_⟩
    rw [Set.mem_preimage]
    refine ⟨y, hyD, ?_⟩
    change (chartEuclEquiv E).symm (y + chartEuclEquiv E (extChartAt I x₀ a)) =
      extChartAt I x₀ ((extChartAt I x₀).symm ((chartEuclEquiv E).symm
        (y + chartEuclEquiv E (extChartAt I x₀ a))))
    rw [(extChartAt I x₀).right_inv (hD_target hyD)]
  let f_loc : EuclideanSpace ℝ (Fin d) → ℝ := fun y ↦ F_g y / (Ω_loc y ^ 2 + ν ^ 2 * Γ_loc y ^ 2)
  have hf_loc_cont : Continuous f_loc := by
    refine hFg_cont.div ((hΩ_loc.pow 2).add (continuous_const.mul (hΓ_loc.pow 2))) fun y ↦ ?_
    have hpos : 0 < ν ^ 2 * Γ_loc y ^ 2 :=
      mul_pos (sq_pos_of_ne_zero hν) (sq_pos_of_ne_zero (hΓ_loc_ne y))
    linarith [sq_nonneg (Ω_loc y)]
  have hf_loc_int_D : IntegrableOn f_loc D :=
    (hf_loc_cont.continuousOn.integrableOn_compact hD_bdd.isCompact_closure).mono_set
      subset_closure
  have hpos_part : ∀ (hM : M → ℝ) (hloc : EuclideanSpace ℝ (Fin d) → ℝ),
      Continuous hM → Continuous hloc → HasCompactSupport hM →
      Function.support hM ⊆ (extChartAt I x₀).source ∩ extChartAt I x₀ ⁻¹' Ω_E →
      (∀ x, 0 ≤ hM x) → (∀ y, 0 ≤ hloc y) →
      (∀ y ∈ D, chartVolumeDensity (I := I) x₀ (ψ_inv y) * hM (ψ_inv y) = hloc y) →
      ∫ x, hM x ∂TauCeti.riemannianVolume I M = ∫ y in D, hloc y := by
    intro hM hloc hhM_cont hhloc_cont hhM_cs hhM_supp hhM_nn hhloc_nn hh_agree
    have hhM_int : Integrable hM (TauCeti.riemannianVolume I M) :=
      hhM_cont.integrable_of_hasCompactSupport hhM_cs
    have hhloc_int : IntegrableOn hloc D :=
      (hhloc_cont.continuousOn.integrableOn_compact hD_bdd.isCompact_closure).mono_set
        subset_closure
    have h1 := TauCeti.ofReal_integral_riemannianVolume_eq_of_support_subset (I := I) x₀
      hΩ_E_open hΩ_E_sub hhM_nn hhM_int hhM_supp
    have h2 : ∫⁻ e in Ω_E, ENNReal.ofReal (chartVolumeDensity (I := I) x₀
          ((extChartAt I x₀).symm e) * hM ((extChartAt I x₀).symm e))
          ∂(Module.finBasis ℝ E).addHaar =
        ∫⁻ y in D, ENNReal.ofReal (hloc y) := by
      have him : A_aff ⁻¹' D = Ω_E := by
        ext e
        simp only [Ω_E, Set.mem_image, Set.mem_preimage]
        exact ⟨fun he ↦ ⟨A_aff e, he, hA_left e⟩,
          fun ⟨y, hy, hey⟩ ↦ by rw [← hey, hA_right]; exact hy⟩
      rw [← hA_mp.map_eq,
        setLIntegral_map (f := fun y ↦ ENNReal.ofReal (hloc y)) hD_open.measurableSet
          (ENNReal.measurable_ofReal.comp hhloc_cont.measurable) hA_emb.measurable,
        him]
      refine setLIntegral_congr_fun hΩ_E_open.measurableSet fun e he ↦ ?_
      obtain ⟨y, hyD, rfl⟩ := he
      rw [hA_right y]
      have hsymm_eq : (extChartAt I x₀).symm (A_inv y) = ψ_inv y := rfl
      rw [hsymm_eq, hh_agree y hyD]
    rw [h2, ← ofReal_integral_eq_lintegral_ofReal hhloc_int (ae_of_all _ hhloc_nn)] at h1
    exact (ENNReal.ofReal_eq_ofReal_iff (integral_nonneg hhM_nn)
      (setIntegral_nonneg hD_open.measurableSet fun y _ ↦ hhloc_nn y)).mp h1
  have hM_split : ∀ x, f_M x = max (f_M x) 0 - max (-f_M x) 0 := by
    intro x
    rcases le_total 0 (f_M x) with h | h
    · simp [max_eq_left h, max_eq_right (neg_nonpos.mpr h)]
    · simp [max_eq_right h, max_eq_left (neg_nonneg.mpr h)]
  have hloc_split : ∀ y, f_loc y = max (f_loc y) 0 - max (-f_loc y) 0 := by
    intro y
    rcases le_total 0 (f_loc y) with h | h
    · simp [max_eq_left h, max_eq_right (neg_nonpos.mpr h)]
    · simp [max_eq_right h, max_eq_left (neg_nonneg.mpr h)]
  have hpos_int : ∫ x, max (f_M x) 0 ∂TauCeti.riemannianVolume I M =
      ∫ y in D, max (f_loc y) 0 := by
    refine hpos_part (fun x ↦ max (f_M x) 0) (fun y ↦ max (f_loc y) 0)
      (hf_M_cont.max continuous_const) (hf_loc_cont.max continuous_const)
      (hf_M_comp_supp.mono' (fun x hx ↦ by
        simp only [Function.mem_support, ne_eq, max_eq_right_iff, not_le] at hx
        exact subset_tsupport f_M (ne_of_gt hx)))
      (fun x hx ↦ hf_M_supp_chart (by
        simp only [Function.mem_support, ne_eq, max_eq_right_iff, not_le] at hx
        exact ne_of_gt hx))
      (fun _ ↦ le_max_right _ _) (fun _ ↦ le_max_right _ _) fun y hyD ↦ ?_
    rw [mul_max_of_nonneg _ _ (TauCeti.chartVolumeDensity_nonneg x₀ (ψ_inv y)), mul_zero]
    congr 1
    dsimp only [f_M, f_loc]
    rw [hFg_agree y hyD, hΩ_agree y hyD, hΓ_agree y hyD]
    ring
  have hneg_int : ∫ x, max (-f_M x) 0 ∂TauCeti.riemannianVolume I M =
      ∫ y in D, max (-f_loc y) 0 := by
    refine hpos_part (fun x ↦ max (-f_M x) 0) (fun y ↦ max (-f_loc y) 0)
      (hf_M_cont.neg.max continuous_const) (hf_loc_cont.neg.max continuous_const)
      (hf_M_comp_supp.mono' (fun x hx ↦ by
        simp only [Function.mem_support, ne_eq, max_eq_right_iff, not_le, neg_pos] at hx
        exact subset_tsupport f_M (ne_of_lt hx)))
      (fun x hx ↦ hf_M_supp_chart (by
        simp only [Function.mem_support, ne_eq, max_eq_right_iff, not_le, neg_pos] at hx
        exact ne_of_lt hx))
      (fun _ ↦ le_max_right _ _) (fun _ ↦ le_max_right _ _) fun y hyD ↦ ?_
    rw [mul_max_of_nonneg _ _ (TauCeti.chartVolumeDensity_nonneg x₀ (ψ_inv y)), mul_zero]
    congr 1
    dsimp only [f_M, f_loc]
    rw [hFg_agree y hyD, hΩ_agree y hyD, hΓ_agree y hyD]
    ring
  rw [localChartDampedIntegral_def]
  change ∫ x, f_M x ∂TauCeti.riemannianVolume I M = ∫ y in D, f_loc y
  have hfM_pos_int : Integrable (fun x ↦ max (f_M x) 0) (TauCeti.riemannianVolume I M) :=
    (hf_M_cont.max continuous_const).integrable_of_hasCompactSupport
      (hf_M_comp_supp.mono' (fun x hx ↦ by
        simp only [Function.mem_support, ne_eq, max_eq_right_iff, not_le] at hx
        exact subset_tsupport f_M (ne_of_gt hx)))
  have hfM_neg_int : Integrable (fun x ↦ max (-f_M x) 0) (TauCeti.riemannianVolume I M) :=
    (hf_M_cont.neg.max continuous_const).integrable_of_hasCompactSupport
      (hf_M_comp_supp.mono' (fun x hx ↦ by
        simp only [Function.mem_support, ne_eq, max_eq_right_iff, not_le, Pi.neg_apply,
          neg_pos] at hx
        exact subset_tsupport f_M (ne_of_lt hx)))
  have hD_vol : volume D ≠ ⊤ := hD_bdd.measure_lt_top.ne
  have hfloc_pos_int : IntegrableOn (fun y ↦ max (f_loc y) 0) D :=
    hf_loc_int_D.sup (integrableOn_const hD_vol)
  have hfloc_neg_int : IntegrableOn (fun y ↦ max (-f_loc y) 0) D :=
    hf_loc_int_D.neg.sup (integrableOn_const hD_vol)
  have hfM_eq : ∫ x, f_M x ∂TauCeti.riemannianVolume I M =
      ∫ x, (max (f_M x) 0 - max (-f_M x) 0) ∂TauCeti.riemannianVolume I M :=
    integral_congr_ae (ae_of_all _ hM_split)
  have hfloc_eq : ∫ y in D, f_loc y =
      ∫ y in D, (max (f_loc y) 0 - max (-f_loc y) 0) :=
    setIntegral_congr_ae hD_open.measurableSet (ae_of_all _ fun y _ ↦ hloc_split y)
  rw [hfM_eq, hfloc_eq,
    integral_sub hfM_pos_int hfM_neg_int,
    integral_sub hfloc_pos_int hfloc_neg_int,
    hpos_int, hneg_int]

end ManifoldChartPullback

section FiberDampedComparison

variable {d : ℕ}

private lemma abs_theta_div_sq_add_sq_integral_le
    {Θ A B : ℝ} (hΘ : 0 ≤ Θ) (hA : 0 < A) (hB : 0 < B) :
    ∫ θ in (-Θ)..Θ, |θ| / (A * θ ^ 2 + B) ^ 2 ≤ (A * B)⁻¹ := by
  let f : ℝ → ℝ := fun θ ↦ |θ| / (A * θ ^ 2 + B) ^ 2
  have hf_cont : Continuous f :=
    continuous_abs.div
      (((continuous_const.mul (continuous_id.pow 2)).add continuous_const).pow 2)
      fun θ ↦ pow_ne_zero 2 (by positivity : 0 < A * θ ^ 2 + B).ne'
  have hsplit := (intervalIntegral.integral_add_adjacent_intervals (μ := volume)
    (hf_cont.intervalIntegrable (-Θ) 0) (hf_cont.intervalIntegrable 0 Θ)).symm
  have hneg_part : ∫ θ in (-Θ)..0, f θ = ∫ θ in (0 : ℝ)..Θ, f θ := by
    have h1 := intervalIntegral.integral_comp_neg (a := 0) (b := Θ) f
    simp only [neg_zero] at h1
    rw [← h1]
    refine intervalIntegral.integral_congr fun θ _ ↦ ?_
    simp only [f, abs_neg, neg_sq]
  have hpos_part : ∫ θ in (0 : ℝ)..Θ, f θ =
      ∫ θ in (0 : ℝ)..Θ, θ / (A * θ ^ 2 + B) ^ 2 := by
    refine intervalIntegral.integral_congr fun θ hθ ↦ ?_
    rw [uIcc_of_le hΘ] at hθ
    dsimp only [f]
    rw [abs_of_nonneg hθ.1]
  have hg_cont : Continuous (fun θ : ℝ ↦ θ / (A * θ ^ 2 + B) ^ 2) :=
    continuous_id.div
      (((continuous_const.mul (continuous_id.pow 2)).add continuous_const).pow 2)
      fun θ ↦ pow_ne_zero 2 (by positivity : 0 < A * θ ^ 2 + B).ne'
  let F : ℝ → ℝ := fun θ ↦ -(2 * A * (A * θ ^ 2 + B))⁻¹
  have hF_deriv : ∀ θ ∈ uIcc (0 : ℝ) Θ,
      HasDerivAt F (θ / (A * θ ^ 2 + B) ^ 2) θ := by
    intro θ _
    let u : ℝ → ℝ := fun t ↦ 2 * A * (A * t ^ 2 + B)
    have hu_pos : 0 < u θ := by positivity
    have hu_deriv : HasDerivAt u (2 * A * (2 * A * θ)) θ := by
      have hsq : HasDerivAt (fun t : ℝ ↦ t ^ 2) (2 * θ) θ := by
        simpa using hasDerivAt_pow 2 θ
      exact (((hsq.const_mul A).add_const B).const_mul (2 * A)).congr_deriv (by ring)
    have hinv : HasDerivAt (fun t ↦ (u t)⁻¹) (-(2 * A * (2 * A * θ)) / u θ ^ 2) θ :=
      hu_deriv.inv hu_pos.ne'
    refine hinv.neg.congr_deriv ?_
    dsimp only [u]
    have hden_ne : A * θ ^ 2 + B ≠ 0 := (by positivity : 0 < A * θ ^ 2 + B).ne'
    field_simp [hA.ne', hden_ne]
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hF_deriv
    (hg_cont.intervalIntegrable 0 Θ)
  have hle_pos : ∫ θ in (0 : ℝ)..Θ, θ / (A * θ ^ 2 + B) ^ 2 ≤ (2 * A * B)⁻¹ := by
    rw [hftc]
    dsimp only [F]
    have hnonneg : 0 ≤ (2 * A * (A * Θ ^ 2 + B))⁻¹ := by positivity
    linarith [show -(2 * A * (A * (0 : ℝ) ^ 2 + B))⁻¹ = -(2 * A * B)⁻¹ by ring]
  have hsum_inv : (2 * A * B)⁻¹ + (2 * A * B)⁻¹ = (A * B)⁻¹ := by
    field_simp [hA.ne', hB.ne']
    ring
  change (∫ θ in (-Θ)..Θ, f θ) ≤ (A * B)⁻¹
  rw [hsplit, hneg_part, hpos_part]
  linarith

private lemma abs_damped_integrand_sub_le
    {N μ f w g₀ g₁ ν A B K₀ θ γ_min γ_max L_Γ C_μ M_F : ℝ}
    (hN_nn : 0 ≤ N) (hν : 0 < ν) (hγ_min : 0 < γ_min)
    (hA_pos : 0 < A) (hB_eq : B = ν ^ 2 * γ_min ^ 2)
    (hμ : |μ| ≤ C_μ) (hf : |f| ≤ M_F)
    (hg₀_lo : γ_min ≤ g₀) (hg₀_hi : g₀ ≤ γ_max)
    (hg₁_lo : γ_min ≤ g₁) (hg₁_hi : g₁ ≤ γ_max)
    (hw_sq : A * θ ^ 2 ≤ w ^ 2) (hg_diff : |g₀ - g₁| ≤ L_Γ * |θ| * N)
    (hK₀ : K₀ = 2 * C_μ * M_F * γ_max * L_Γ)
    (hC_μ : 0 ≤ C_μ) (hM_F : 0 ≤ M_F) (hL_Γ : 0 ≤ L_Γ) :
    ‖(N * (μ * f)) / (w ^ 2 + ν ^ 2 * g₁ ^ 2) -
      (N * (μ * f) * Real.cos (0 * (ν * g₀)⁻¹ * w)) / (w ^ 2 + (ν * g₀) ^ 2)‖ ≤
      K₀ * ν ^ 2 * N ^ 2 * (|θ| / (A * θ ^ 2 + B) ^ 2) := by
  have hB_pos : 0 < B := by rw [hB_eq]; exact mul_pos (sq_pos_of_pos hν) (sq_pos_of_pos hγ_min)
  have hden_AB_pos : 0 < A * θ ^ 2 + B := by positivity
  have hden1_lo : A * θ ^ 2 + B ≤ w ^ 2 + ν ^ 2 * g₁ ^ 2 := by
    have hγsq : γ_min ^ 2 ≤ g₁ ^ 2 := pow_le_pow_left₀ hγ_min.le hg₁_lo 2
    have h1 : B ≤ ν ^ 2 * g₁ ^ 2 := by
      rw [hB_eq]; exact mul_le_mul_of_nonneg_left hγsq (sq_nonneg ν)
    exact add_le_add hw_sq h1
  have hden2_lo : A * θ ^ 2 + B ≤ w ^ 2 + (ν * g₀) ^ 2 := by
    have hγsq : γ_min ^ 2 ≤ g₀ ^ 2 := pow_le_pow_left₀ hγ_min.le hg₀_lo 2
    have h1 : B ≤ (ν * g₀) ^ 2 := by
      rw [hB_eq, mul_pow]; exact mul_le_mul_of_nonneg_left hγsq (sq_nonneg ν)
    exact add_le_add hw_sq h1
  have hden1_pos : 0 < w ^ 2 + ν ^ 2 * g₁ ^ 2 := lt_of_lt_of_le hden_AB_pos hden1_lo
  have hden2_pos : 0 < w ^ 2 + (ν * g₀) ^ 2 := lt_of_lt_of_le hden_AB_pos hden2_lo
  have hden2_pos' : 0 < w ^ 2 + ν ^ 2 * g₀ ^ 2 := by linarith [hden2_pos]
  have hcos0 : Real.cos (0 * (ν * g₀)⁻¹ * w) = 1 := by simp
  have hdiff_eq :
      (N * (μ * f)) / (w ^ 2 + ν ^ 2 * g₁ ^ 2) -
        (N * (μ * f) * Real.cos (0 * (ν * g₀)⁻¹ * w)) / (w ^ 2 + (ν * g₀) ^ 2) =
      (N * μ * f * (ν ^ 2 * ((g₀ - g₁) * (g₀ + g₁)))) /
        ((w ^ 2 + ν ^ 2 * g₁ ^ 2) * (w ^ 2 + (ν * g₀) ^ 2)) := by
    rw [hcos0, mul_pow]
    field_simp [hden1_pos.ne', hden2_pos'.ne']
    ring
  have hg_sum : |g₀ + g₁| ≤ 2 * γ_max := by
    have h0 : 0 ≤ g₀ + g₁ := by linarith
    rw [abs_of_nonneg h0]
    linarith
  have hγ_max : 0 ≤ γ_max := by linarith
  have hK₀_nn : 0 ≤ K₀ := by rw [hK₀]; positivity
  have hnum_abs :
      |N * μ * f * (ν ^ 2 * ((g₀ - g₁) * (g₀ + g₁)))| ≤ K₀ * ν ^ 2 * N ^ 2 * |θ| := by
    rw [abs_mul, abs_mul, abs_mul, abs_mul, abs_mul, abs_of_nonneg hN_nn,
      abs_of_pos (sq_pos_of_pos hν)]
    have h1 : N * |μ| * |f| ≤ N * C_μ * M_F :=
      mul_le_mul (mul_le_mul_of_nonneg_left hμ hN_nn) hf (abs_nonneg _) (by positivity)
    have h2 : ν ^ 2 * (|g₀ - g₁| * |g₀ + g₁|) ≤
        ν ^ 2 * (L_Γ * |θ| * N * (2 * γ_max)) :=
      mul_le_mul_of_nonneg_left
        (mul_le_mul hg_diff hg_sum (abs_nonneg _) (by positivity)) (sq_nonneg ν)
    calc N * |μ| * |f| * (ν ^ 2 * (|g₀ - g₁| * |g₀ + g₁|))
        ≤ (N * C_μ * M_F) * (ν ^ 2 * (L_Γ * |θ| * N * (2 * γ_max))) :=
          mul_le_mul h1 h2 (by positivity) (by positivity)
      _ = K₀ * ν ^ 2 * N ^ 2 * |θ| := by rw [hK₀]; ring
  have hden_sq_le : (A * θ ^ 2 + B) ^ 2 ≤ (w ^ 2 + ν ^ 2 * g₁ ^ 2) * (w ^ 2 + (ν * g₀) ^ 2) := by
    rw [sq]; exact mul_le_mul hden1_lo hden2_lo hden_AB_pos.le hden1_pos.le
  rw [Real.norm_eq_abs, hdiff_eq, abs_div, abs_of_pos (mul_pos hden1_pos hden2_pos)]
  calc |N * μ * f * (ν ^ 2 * ((g₀ - g₁) * (g₀ + g₁)))| /
          ((w ^ 2 + ν ^ 2 * g₁ ^ 2) * (w ^ 2 + (ν * g₀) ^ 2))
      ≤ (K₀ * ν ^ 2 * N ^ 2 * |θ|) / (A * θ ^ 2 + B) ^ 2 :=
        div_le_div₀ (by positivity) hnum_abs (pow_pos hden_AB_pos 2) hden_sq_le
    _ = K₀ * ν ^ 2 * N ^ 2 * (|θ| / (A * θ ^ 2 + B) ^ 2) := by ring

private lemma fiberDamped_bound_arith
    {K₀ ν N C_μ M_F γ_max L_Γ γ_min C_tot : ℝ}
    (hN : 0 < N) (hν : 0 < ν) (hγ_min : 0 < γ_min)
    (hK₀ : K₀ = 2 * C_μ * M_F * γ_max * L_Γ)
    (hC_tot : C_tot = 8 * C_μ * M_F * γ_max * L_Γ / γ_min ^ 2 + 1) :
    K₀ * ν ^ 2 * N ^ 2 * (((1 / 4) * N ^ 4) * (ν ^ 2 * γ_min ^ 2))⁻¹ ≤
      C_tot * N ^ (-2 : ℝ) := by
  have heq : K₀ * ν ^ 2 * N ^ 2 * (((1 / 4) * N ^ 4) * (ν ^ 2 * γ_min ^ 2))⁻¹ =
      (8 * C_μ * M_F * γ_max * L_Γ / γ_min ^ 2) * N ^ (-2 : ℝ) := by
    rw [hK₀, Real.rpow_neg hN.le, Real.rpow_two]
    field_simp [hN.ne', hν.ne', hγ_min.ne']
    ring
  rw [heq, hC_tot]
  exact mul_le_mul_of_nonneg_right (by linarith) (Real.rpow_nonneg hN.le _)

private lemma fiberDamped_sub_oscillatory_abstract
    {Θ N A B K₀ C_μ M_F γ_min γ_max L_Γ ν C_tot : ℝ}
    {μ f_ray Ω_ray Γ_ray : ℝ → ℝ}
    (hΘ : 0 < Θ) (hN : 0 < N) (hν : 0 < ν) (hγ_min : 0 < γ_min) (hγ_max_le : γ_min ≤ γ_max)
    (hA : A = (1 / 4) * N ^ 4) (hB : B = ν ^ 2 * γ_min ^ 2)
    (hK₀ : K₀ = 2 * C_μ * M_F * γ_max * L_Γ)
    (hC_tot : C_tot = 8 * C_μ * M_F * γ_max * L_Γ / γ_min ^ 2 + 1)
    (hC_μ : 0 ≤ C_μ) (hM_F : 0 ≤ M_F) (hL_Γ : 0 ≤ L_Γ)
    (hμ_cont : Continuous μ) (hf_cont : Continuous f_ray)
    (hΩ_cont : Continuous Ω_ray) (hΓ_cont : Continuous Γ_ray)
    (hμ_bd : ∀ θ ∈ Icc (-Θ) Θ, |μ θ| ≤ C_μ)
    (hf_bd : ∀ θ ∈ Icc (-Θ) Θ, |f_ray θ| ≤ M_F)
    (hΓ₀_bd : γ_min ≤ Γ_ray 0 ∧ Γ_ray 0 ≤ γ_max)
    (hΓ_bd : ∀ θ, γ_min ≤ Γ_ray θ ∧ Γ_ray θ ≤ γ_max)
    (hΩ_sq : ∀ θ ∈ Icc (-Θ) Θ, A * θ ^ 2 ≤ Ω_ray θ ^ 2)
    (hΓ_diff : ∀ θ ∈ Icc (-Θ) Θ, |Γ_ray 0 - Γ_ray θ| ≤ L_Γ * |θ| * N) :
    |(∫ θ in (-Θ)..Θ, (N * (μ θ * f_ray θ)) / (Ω_ray θ ^ 2 + ν ^ 2 * Γ_ray θ ^ 2)) -
      (∫ θ in (-Θ)..Θ,
        (N * (μ θ * f_ray θ) * Real.cos (0 * (ν * Γ_ray 0)⁻¹ * Ω_ray θ)) /
          (Ω_ray θ ^ 2 + (ν * Γ_ray 0) ^ 2))| ≤ C_tot * N ^ (-2 : ℝ) := by
  have hA_pos : 0 < A := by rw [hA]; positivity
  have hB_pos : 0 < B := by rw [hB]; exact mul_pos (sq_pos_of_pos hν) (sq_pos_of_pos hγ_min)
  have hf_damped_cont : Continuous (fun θ : ℝ ↦
      (N * (μ θ * f_ray θ)) / (Ω_ray θ ^ 2 + ν ^ 2 * Γ_ray θ ^ 2)) := by
    refine (continuous_const.mul (hμ_cont.mul hf_cont)).div
      ((hΩ_cont.pow 2).add (continuous_const.mul (hΓ_cont.pow 2))) fun θ ↦ ?_
    have hpos : 0 < ν ^ 2 * Γ_ray θ ^ 2 :=
      mul_pos (sq_pos_of_pos hν) (sq_pos_of_pos (lt_of_lt_of_le hγ_min (hΓ_bd θ).1))
    exact ne_of_gt (add_pos_of_nonneg_of_pos (sq_nonneg _) hpos)
  have hf_osc_cont : Continuous (fun θ : ℝ ↦
      (N * (μ θ * f_ray θ) * Real.cos (0 * (ν * Γ_ray 0)⁻¹ * Ω_ray θ)) /
        (Ω_ray θ ^ 2 + (ν * Γ_ray 0) ^ 2)) := by
    refine ((continuous_const.mul (hμ_cont.mul hf_cont)).mul
      (Real.continuous_cos.comp (continuous_const.mul hΩ_cont))).div
      ((hΩ_cont.pow 2).add continuous_const) fun θ ↦ ?_
    have hpos : 0 < (ν * Γ_ray 0) ^ 2 :=
      sq_pos_of_pos (mul_pos hν (lt_of_lt_of_le hγ_min hΓ₀_bd.1))
    exact ne_of_gt (add_pos_of_nonneg_of_pos (sq_nonneg _) hpos)
  rw [← intervalIntegral.integral_sub (hf_damped_cont.intervalIntegrable (-Θ) Θ)
    (hf_osc_cont.intervalIntegrable (-Θ) Θ)]
  let bound_fn : ℝ → ℝ := fun θ ↦ K₀ * ν ^ 2 * N ^ 2 * (|θ| / (A * θ ^ 2 + B) ^ 2)
  have hbound_cont : Continuous bound_fn :=
    continuous_const.mul (continuous_abs.div
      (((continuous_const.mul (continuous_id.pow 2)).add continuous_const).pow 2)
      fun θ ↦ pow_ne_zero 2 (by positivity : 0 < A * θ ^ 2 + B).ne')
  have hpt_le : ∀ θ ∈ Icc (-Θ) Θ,
      ‖(N * (μ θ * f_ray θ)) / (Ω_ray θ ^ 2 + ν ^ 2 * Γ_ray θ ^ 2) -
        (N * (μ θ * f_ray θ) * Real.cos (0 * (ν * Γ_ray 0)⁻¹ * Ω_ray θ)) /
          (Ω_ray θ ^ 2 + (ν * Γ_ray 0) ^ 2)‖ ≤ bound_fn θ := fun θ hθ ↦
    abs_damped_integrand_sub_le hN.le hν hγ_min hA_pos hB
      (hμ_bd θ hθ) (hf_bd θ hθ) hΓ₀_bd.1 hΓ₀_bd.2 (hΓ_bd θ).1 (hΓ_bd θ).2
      (hΩ_sq θ hθ) (hΓ_diff θ hθ) hK₀ hC_μ hM_F hL_Γ
  have hnorm_int := intervalIntegral.norm_integral_le_of_norm_le
    (μ := volume) (a := -Θ) (b := Θ) (by linarith only [hΘ])
    (ae_of_all _ fun θ hθ ↦ hpt_le θ (Ioc_subset_Icc_self hθ))
    (hbound_cont.intervalIntegrable (-Θ) Θ)
  rw [Real.norm_eq_abs] at hnorm_int
  have hbound_int : ∫ θ in (-Θ)..Θ, bound_fn θ ≤ C_tot * N ^ (-2 : ℝ) := by
    dsimp only [bound_fn]
    rw [intervalIntegral.integral_const_mul]
    have h1 := abs_theta_div_sq_add_sq_integral_le hΘ.le hA_pos hB_pos
    have hγ_max : 0 ≤ γ_max := (lt_of_lt_of_le hγ_min hγ_max_le).le
    have hK₀_nn : 0 ≤ K₀ := by rw [hK₀]; positivity
    have h2 : K₀ * ν ^ 2 * N ^ 2 * ∫ θ in (-Θ)..Θ, |θ| / (A * θ ^ 2 + B) ^ 2 ≤
        K₀ * ν ^ 2 * N ^ 2 * (A * B)⁻¹ :=
      mul_le_mul_of_nonneg_left h1 (by positivity)
    have h3 := fiberDamped_bound_arith hN hν hγ_min hK₀ hC_tot
    rw [← hA, ← hB] at h3
    exact h2.trans h3
  exact hnorm_int.trans hbound_int

private lemma fiberOscillatoryIntegral_eq
    (Ω F_g : EuclideanSpace ℝ (Fin d) → ℝ)
    (x₀ : EuclideanSpace ℝ (Fin d)) (Θ ρ ν : ℝ) :
    fiberOscillatoryIntegral Ω F_g x₀ Θ ρ ν =
      ∫ θ in (-Θ)..Θ,
        (‖normalVec Ω x₀‖ * (normalJacobianFactor Ω x₀ θ * F_g (normalParamMap Ω (x₀, θ))) *
          Real.cos (ρ * ν⁻¹ * Ω (normalParamMap Ω (x₀, θ)))) /
          (Ω (normalParamMap Ω (x₀, θ)) ^ 2 + ν ^ 2) :=
  rfl

private lemma continuous_of_abs_sub_le_mul_norm {E : Type*} [SeminormedAddCommGroup E]
    {Γ : E → ℝ} {L : ℝ} (hL : 0 ≤ L) (hΓ : ∀ y₁ y₂, |Γ y₁ - Γ y₂| ≤ L * ‖y₁ - y₂‖) :
    Continuous Γ := by
  rw [Metric.continuous_iff]
  intro x ε hε
  refine ⟨ε / (L + 1), div_pos hε (by linarith), fun y hy ↦ ?_⟩
  rw [Real.dist_eq]
  have h1 : |Γ y - Γ x| ≤ L * ‖y - x‖ := hΓ y x
  rw [← dist_eq_norm] at h1
  have h2 : L * dist y x ≤ L * (ε / (L + 1)) := mul_le_mul_of_nonneg_left hy.le hL
  have h3 : L * (ε / (L + 1)) < ε := by
    rw [mul_div_assoc', div_lt_iff₀ (by linarith : (0 : ℝ) < L + 1)]
    nlinarith
  linarith

private lemma fiberDamped_omega_sq_lower
    {Ω : EuclideanSpace ℝ (Fin d) → ℝ} (hΩ : ContDiff ℝ 5 Ω)
    {C_h Θ : ℝ} (hC_h : 1 ≤ C_h) (hΘ_lt_Ch : Θ < 1 / (4 * C_h)) (hΘ_lt1 : Θ < 1)
    {x₀ : EuclideanSpace ℝ (Fin d)} (hΩx₀ : Ω x₀ = 0)
    (hh_dev : ∀ θ ∈ Ioo (-1 : ℝ) 1, |normalParamFactor Ω x₀ θ - 1| ≤ C_h * |θ|) :
    ∀ θ ∈ Icc (-Θ) Θ,
      ((1 / 4) * ‖normalVec Ω x₀‖ ^ 4) * θ ^ 2 ≤ Ω (normalParamMap Ω (x₀, θ)) ^ 2 := by
  intro θ hθ_icc
  have hθ_ioo : θ ∈ Ioo (-1 : ℝ) 1 :=
    ⟨by linarith only [hθ_icc.1, hΘ_lt1], by linarith only [hθ_icc.2, hΘ_lt1]⟩
  have hC_h_pos : 0 < C_h := by linarith
  have hCθ : C_h * |θ| ≤ 1 / 4 := by
    have h1 : Θ * (4 * C_h) ≤ 1 := (le_div_iff₀ (by positivity)).mp hΘ_lt_Ch.le
    have habs : |θ| ≤ Θ := abs_le.mpr hθ_icc
    have h2 : C_h * |θ| ≤ C_h * Θ := mul_le_mul_of_nonneg_left habs hC_h_pos.le
    linarith only [h1, h2]
  have hh_lo : (1 / 2 : ℝ) ≤ normalParamFactor Ω x₀ θ := by
    have h1 := (abs_le.mp (hh_dev θ hθ_ioo)).1
    linarith only [h1, hCθ]
  have hΩ_eq : Ω (normalParamMap Ω (x₀, θ)) =
      θ * ‖normalVec Ω x₀‖ ^ 2 * normalParamFactor Ω x₀ θ :=
    omega_eq_mul_normalParamFactor Ω (hΩ.of_le (by norm_cast)) hΩx₀ θ
  rw [hΩ_eq, mul_pow, mul_pow]
  have hh_sq : (1 / 4 : ℝ) ≤ normalParamFactor Ω x₀ θ ^ 2 := by nlinarith only [hh_lo]
  calc ((1 / 4) * ‖normalVec Ω x₀‖ ^ 4) * θ ^ 2
      = (1 / 4) * (θ ^ 2 * (‖normalVec Ω x₀‖ ^ 2) ^ 2) := by ring
    _ ≤ normalParamFactor Ω x₀ θ ^ 2 * (θ ^ 2 * (‖normalVec Ω x₀‖ ^ 2) ^ 2) :=
        mul_le_mul_of_nonneg_right hh_sq (by positivity)
    _ = θ ^ 2 * (‖normalVec Ω x₀‖ ^ 2) ^ 2 * normalParamFactor Ω x₀ θ ^ 2 := by ring

/-- Uniform comparison between `fiberDampedIntegral` and `fiberOscillatoryIntegral` at `\rho = 0`
and rescaled parameter `\nu \Gamma(x_0)`, with error `O(\|N_0\|^{-2})`. -/
theorem fiberDamped_sub_oscillatory_le
    {D : Set (EuclideanSpace ℝ (Fin d))} (hD : Bornology.IsBounded D)
    {Ω : EuclideanSpace ℝ (Fin d) → ℝ} (hΩ : ContDiff ℝ 5 Ω) :
    ∃ Θ₀ ∈ Ioo (0 : ℝ) 1, ∀ Θ ∈ Ioo 0 Θ₀,
      ∀ {M_F γ_min γ_max L_Γ : ℝ},
        0 ≤ M_F → 0 < γ_min → γ_min ≤ γ_max → 0 ≤ L_Γ →
        ∃ C > 0, ∀ {F_g Γ : EuclideanSpace ℝ (Fin d) → ℝ},
          Continuous F_g →
          (∀ z, |F_g z| ≤ M_F) →
          (∀ z, γ_min ≤ Γ z ∧ Γ z ≤ γ_max) →
          (∀ y₁ y₂, |Γ y₁ - Γ y₂| ≤ L_Γ * ‖y₁ - y₂‖) →
          ∀ x₀ ∈ D, Ω x₀ = 0 → normalVec Ω x₀ ≠ 0 → ∀ {ν : ℝ}, 0 < ν →
            |fiberDampedIntegral Ω F_g Γ x₀ Θ ν -
              fiberOscillatoryIntegral Ω F_g x₀ Θ 0 (ν * Γ x₀)| ≤
              C * ‖normalVec Ω x₀‖ ^ (-2 : ℝ) := by
  obtain ⟨C_h, hC_h1, hh_bounds⟩ := normalParamFactor_bounds hD hΩ
  obtain ⟨Θ_μ, hΘ_μ_mem, C_μ, hC_μ1, hμ_bounds⟩ := normalJacobianFactor_bounds hD hΩ
  refine ⟨min Θ_μ (1 / (4 * C_h)),
    ⟨lt_min hΘ_μ_mem.1 (by positivity), lt_of_le_of_lt (min_le_left _ _) hΘ_μ_mem.2⟩,
    fun Θ hΘ {M_F γ_min γ_max L_Γ} hM_F hγ_min hγ_le hL_Γ ↦ ?_⟩
  have hΘ_pos : 0 < Θ := hΘ.1
  have hΘ_lt_μ : Θ < Θ_μ := lt_of_lt_of_le hΘ.2 (min_le_left _ _)
  have hΘ_lt_Ch : Θ < 1 / (4 * C_h) := lt_of_lt_of_le hΘ.2 (min_le_right _ _)
  have hΘ_lt1 : Θ < 1 := lt_trans hΘ_lt_μ hΘ_μ_mem.2
  have hΘ'_mem : (Θ + Θ_μ) / 2 ∈ Ioo 0 Θ_μ := ⟨by linarith, by linarith⟩
  have hC_tot_pos : 0 < 8 * C_μ * M_F * γ_max * L_Γ / γ_min ^ 2 + 1 := by
    have hγ_max : 0 < γ_max := lt_of_lt_of_le hγ_min hγ_le
    have hnn : 0 ≤ 8 * C_μ * M_F * γ_max * L_Γ / γ_min ^ 2 := by positivity
    linarith only [hnn]
  refine ⟨8 * C_μ * M_F * γ_max * L_Γ / γ_min ^ 2 + 1, hC_tot_pos,
    fun {F_g Γ} hFg_cont hF_bd hΓ_bd hΓ_lip x₀ hx₀ hΩx₀ hN_ne {ν} hν ↦ ?_⟩
  have hN_pos : 0 < ‖normalVec Ω x₀‖ := norm_pos_iff.mpr hN_ne
  have hΓ_cont : Continuous Γ := continuous_of_abs_sub_le_mul_norm hL_Γ hΓ_lip
  have hray_cont : Continuous (fun θ : ℝ ↦ normalParamMap Ω (x₀, θ)) := by
    simp_rw [normalParamMap_def]
    exact continuous_const.add (continuous_id.smul continuous_const)
  have hgrad_ne : gradient Ω x₀ ≠ 0 := by rwa [← normalVec_def]
  have hμ_ray_cont : Continuous (fun θ : ℝ ↦ normalJacobianFactor Ω x₀ θ) :=
    ContinuousOn.comp_continuous
      (s := {x | gradient Ω x ≠ 0} ×ˢ univ)
      (g := fun p : EuclideanSpace ℝ (Fin d) × ℝ ↦ normalJacobianFactor Ω p.1 p.2)
      (f := fun θ : ℝ ↦ (x₀, θ))
      (continuousOn_normalJacobianFactor hΩ)
      (continuous_const.prodMk continuous_id)
      (fun θ ↦ ⟨hgrad_ne, mem_univ θ⟩)
  have hmap0 : normalParamMap Ω (x₀, 0) = x₀ := by
    rw [normalParamMap_def, zero_smul, add_zero]
  have hμ_bd : ∀ θ ∈ Icc (-Θ) Θ, |normalJacobianFactor Ω x₀ θ| ≤ C_μ := fun θ hθ_icc ↦ by
    have hθ_Θ' : θ ∈ Ioo (-((Θ + Θ_μ) / 2)) ((Θ + Θ_μ) / 2) :=
      ⟨by linarith only [hθ_icc.1, hΘ_lt_μ], by linarith only [hθ_icc.2, hΘ_lt_μ]⟩
    have h := (hμ_bounds ((Θ + Θ_μ) / 2) hΘ'_mem x₀ hx₀ θ hθ_Θ').2 0 (by simp)
    rwa [iteratedDeriv_zero] at h
  have hΩ_sq : ∀ θ ∈ Icc (-Θ) Θ,
      ((1 / 4) * ‖normalVec Ω x₀‖ ^ 4) * θ ^ 2 ≤ Ω (normalParamMap Ω (x₀, θ)) ^ 2 :=
    fiberDamped_omega_sq_lower hΩ hC_h1 hΘ_lt_Ch hΘ_lt1 hΩx₀
      (fun θ hθ ↦ (hh_bounds x₀ hx₀ θ hθ).1)
  have hΓ_diff : ∀ θ ∈ Icc (-Θ) Θ,
      |Γ (normalParamMap Ω (x₀, 0)) - Γ (normalParamMap Ω (x₀, θ))| ≤
        L_Γ * |θ| * ‖normalVec Ω x₀‖ := fun θ _ ↦ by
    rw [hmap0]
    have h1 := hΓ_lip x₀ (normalParamMap Ω (x₀, θ))
    have hnorm : ‖x₀ - normalParamMap Ω (x₀, θ)‖ = |θ| * ‖normalVec Ω x₀‖ := by
      rw [normalParamMap_def, sub_add_cancel_left, norm_neg, norm_smul, Real.norm_eq_abs]
    rw [hnorm] at h1
    exact h1.trans_eq (by ring)
  rw [fiberDampedIntegral_def, fiberOscillatoryIntegral_eq]
  have h_abs := fiberDamped_sub_oscillatory_abstract
    (μ := normalJacobianFactor Ω x₀) (f_ray := fun θ ↦ F_g (normalParamMap Ω (x₀, θ)))
    (Ω_ray := fun θ ↦ Ω (normalParamMap Ω (x₀, θ)))
    (Γ_ray := fun θ ↦ Γ (normalParamMap Ω (x₀, θ)))
    (A := (1 / 4) * ‖normalVec Ω x₀‖ ^ 4) (B := ν ^ 2 * γ_min ^ 2)
    (K₀ := 2 * C_μ * M_F * γ_max * L_Γ)
    (C_tot := 8 * C_μ * M_F * γ_max * L_Γ / γ_min ^ 2 + 1)
    hΘ_pos hN_pos hν hγ_min hγ_le rfl rfl rfl rfl (by positivity) hM_F hL_Γ
    hμ_ray_cont (hFg_cont.comp hray_cont) (hΩ.continuous.comp hray_cont) (hΓ_cont.comp hray_cont)
    hμ_bd (fun θ _ ↦ hF_bd _) (by rw [hmap0]; exact hΓ_bd x₀) (fun θ ↦ hΓ_bd _)
    hΩ_sq hΓ_diff
  rw [hmap0] at h_abs
  exact h_abs

/-- Combined fiberwise damped asymptotic bound in terms of `\|N_0\|^{-3}` for bounded `D`
and `C^2` ray bounds. -/
theorem fiberDamped_sub_asymptotic_le_of_ray_bounds
    {D : Set (EuclideanSpace ℝ (Fin d))} (hD : Bornology.IsBounded D)
    {Ω : EuclideanSpace ℝ (Fin d) → ℝ} (hΩ : ContDiff ℝ 5 Ω) :
    ∃ Θ₀ ∈ Ioo (0 : ℝ) 1, ∀ Θ ∈ Ioo 0 Θ₀,
      ∀ {M_F γ_min γ_max L_Γ : ℝ},
        (1 : ℝ) ≤ M_F → 0 < γ_min → γ_min ≤ γ_max → 0 ≤ L_Γ →
        ∃ C > 0, ∀ {F_g Γ : EuclideanSpace ℝ (Fin d) → ℝ}, ContDiff ℝ 2 F_g →
          (∀ x₀ ∈ D, ∀ θ ∈ Icc (-1 : ℝ) 1, ∀ k ∈ ({0, 1, 2} : Finset ℕ),
            |iteratedDeriv k (fun t : ℝ ↦ F_g (normalParamMap Ω (x₀, t))) θ| ≤ M_F) →
          (∀ z, |F_g z| ≤ M_F) →
          (∀ z, γ_min ≤ Γ z ∧ Γ z ≤ γ_max) →
          (∀ y₁ y₂, |Γ y₁ - Γ y₂| ≤ L_Γ * ‖y₁ - y₂‖) →
          ∀ x₀ ∈ D, Ω x₀ = 0 → normalVec Ω x₀ ≠ 0 → ∀ {ν : ℝ}, 0 < ν →
            |fiberDampedIntegral Ω F_g Γ x₀ Θ ν -
              ν⁻¹ * Real.pi * ((F_g x₀ / Γ x₀) / ‖normalVec Ω x₀‖)| ≤
              C * ‖normalVec Ω x₀‖ ^ (-3 : ℝ) := by
  obtain ⟨Θ₁, hΘ₁_mem, hdamp_all⟩ := fiberDamped_sub_oscillatory_le hD hΩ
  obtain ⟨Θ₂, hΘ₂_mem, hosc_all⟩ := fiberOscillatoryIntegral_sub_asymptotic_le_of_ray_bounds hD hΩ
  obtain ⟨R, hR⟩ := hD.subset_closedBall (0 : EuclideanSpace ℝ (Fin d))
  obtain ⟨M_N, hM_N⟩ :=
    (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin d)) (max R 1)).exists_bound_of_continuousOn
      (continuous_normalVec hΩ).continuousOn
  let N_max : ℝ := max M_N 0 + 1
  have hN_max_pos : 0 < N_max := by dsimp only [N_max]; linarith [le_max_right M_N 0]
  have hN_bd : ∀ x₀ ∈ D, ‖normalVec Ω x₀‖ ≤ N_max := fun x₀ hx₀ ↦ by
    have h1 := hM_N x₀ (Metric.closedBall_subset_closedBall (le_max_left R 1) (hR hx₀))
    have h2 : M_N ≤ max M_N 0 := le_max_left _ _
    dsimp only [N_max]
    linarith
  let Θ₀ : ℝ := min Θ₁ Θ₂
  refine ⟨Θ₀, ⟨lt_min hΘ₁_mem.1 hΘ₂_mem.1, lt_of_le_of_lt (min_le_left _ _) hΘ₁_mem.2⟩,
    fun Θ hΘ {M_F γ_min γ_max L_Γ} hM_F hγ_min hγ_le hL_Γ ↦ ?_⟩
  have hΘ₁ : Θ ∈ Ioo 0 Θ₁ := ⟨hΘ.1, lt_of_lt_of_le hΘ.2 (min_le_left _ _)⟩
  have hΘ₂ : Θ ∈ Ioo 0 Θ₂ := ⟨hΘ.1, lt_of_lt_of_le hΘ.2 (min_le_right _ _)⟩
  obtain ⟨C_d, hC_d_pos, hC_d⟩ :=
    hdamp_all Θ hΘ₁ (by linarith : 0 ≤ M_F) hγ_min hγ_le hL_Γ
  obtain ⟨C_osc, hC_osc_pos, hC_osc⟩ := hosc_all Θ hΘ₂ hM_F
  refine ⟨C_d * N_max + C_osc, by positivity,
    fun {F_g Γ} hFg hray hF_bd hΓ_bd hΓ_lip x₀ hx₀ hΩx₀ hN_ne {ν} hν ↦ ?_⟩
  have hN_pos : 0 < ‖normalVec Ω x₀‖ := norm_pos_iff.mpr hN_ne
  have hΓx₀_pos : 0 < Γ x₀ := lt_of_lt_of_le hγ_min (hΓ_bd x₀).1
  have h1 := hC_d hFg.continuous hF_bd hΓ_bd hΓ_lip x₀ hx₀ hΩx₀ hN_ne hν
  have h2 := hC_osc hFg hray x₀ hx₀ hΩx₀ hN_ne (ν := ν * Γ x₀) (ρ := 0) (mul_pos hν hΓx₀_pos)
  have hlead : (ν * Γ x₀)⁻¹ * Real.pi * Real.exp (-|(0 : ℝ)|) *
      (F_g x₀ / ‖normalVec Ω x₀‖) =
      ν⁻¹ * Real.pi * ((F_g x₀ / Γ x₀) / ‖normalVec Ω x₀‖) := by
    simp only [abs_zero, neg_zero, Real.exp_zero, mul_one]
    field_simp [hν.ne', hΓx₀_pos.ne', hN_pos.ne']
  rw [hlead] at h2
  have hpow23 : ‖normalVec Ω x₀‖ ^ (-2 : ℝ) ≤ N_max * ‖normalVec Ω x₀‖ ^ (-3 : ℝ) := by
    have heq : ‖normalVec Ω x₀‖ ^ (-2 : ℝ) =
        ‖normalVec Ω x₀‖ * ‖normalVec Ω x₀‖ ^ (-3 : ℝ) := by
      rw [← Real.rpow_one_add' hN_pos.le (by norm_num : (1 : ℝ) + (-3) ≠ 0)]
      norm_num
    rw [heq]
    exact mul_le_mul_of_nonneg_right (hN_bd x₀ hx₀) (Real.rpow_nonneg hN_pos.le _)
  calc |fiberDampedIntegral Ω F_g Γ x₀ Θ ν -
          ν⁻¹ * Real.pi * ((F_g x₀ / Γ x₀) / ‖normalVec Ω x₀‖)|
      = |(fiberDampedIntegral Ω F_g Γ x₀ Θ ν -
            fiberOscillatoryIntegral Ω F_g x₀ Θ 0 (ν * Γ x₀)) +
          (fiberOscillatoryIntegral Ω F_g x₀ Θ 0 (ν * Γ x₀) -
            ν⁻¹ * Real.pi * ((F_g x₀ / Γ x₀) / ‖normalVec Ω x₀‖))| := by ring_nf
    _ ≤ |fiberDampedIntegral Ω F_g Γ x₀ Θ ν -
            fiberOscillatoryIntegral Ω F_g x₀ Θ 0 (ν * Γ x₀)| +
          |fiberOscillatoryIntegral Ω F_g x₀ Θ 0 (ν * Γ x₀) -
            ν⁻¹ * Real.pi * ((F_g x₀ / Γ x₀) / ‖normalVec Ω x₀‖)| := abs_add_le _ _
    _ ≤ C_d * ‖normalVec Ω x₀‖ ^ (-2 : ℝ) + C_osc * ‖normalVec Ω x₀‖ ^ (-3 : ℝ) :=
        add_le_add h1 h2
    _ ≤ C_d * (N_max * ‖normalVec Ω x₀‖ ^ (-3 : ℝ)) + C_osc * ‖normalVec Ω x₀‖ ^ (-3 : ℝ) :=
        add_le_add (mul_le_mul_of_nonneg_left hpow23 hC_d_pos.le) le_rfl
    _ = (C_d * N_max + C_osc) * ‖normalVec Ω x₀‖ ^ (-3 : ℝ) := by ring

end FiberDampedComparison

end Papers.arxiv_2509_21604
