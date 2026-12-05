module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jongmin Lee, Sungkyu Jung, "General
   M-estimators of location on Riemannian manifolds: existence and uniqueness",
   arXiv:2508.16149v2, https://arxiv.org/abs/2508.16149v2, DOI:
   https://doi.org/10.1016/j.spl.2026.110670. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2508_16149.Existence
public import Papers.arxiv_2508_16149.RiemannianComparison

import Mathlib.Analysis.Calculus.ParametricIntegral

/-!
# Localization of Population M-Estimators in Strongly Convex Balls (Lemma 1)

Formalizes in Lean with standard axioms Lemma 1 (Appendix C) from Jongmin Lee and
Sungkyu Jung, *General M-estimators of location on Riemannian manifolds: existence and uniqueness*
(`arXiv:2508.16149v2`): under `(C1)`, either `(C2)` or `(C3)`, `(A1)`, and `(A2)`, the population
M-estimator set `E = populationMEstimatorSet ρ μ` is contained in an open metric ball
`Metric.ball p₀ r` with `0 < r` and `ENNReal.ofReal r ≤ r₀` (and `r = r₀.toReal` whenever `r₀` is
finite).

## Main declarations

- `Papers.arxiv_2508_16149.populationMEstimatorSet_subset_ball_of_finite`:
  Case II (`r₀ < ∞`) of Lemma 1 (Appendix C), showing
  `populationMEstimatorSet ρ μ ⊆ Metric.ball p₀ r₀.toReal` via the three-step contradiction
  (`d(p₀, m₀) < 2r`, midpoint reflection `d(m'', x) < d(m₀, x)`, and inward boundary radial
  derivative `< 0`).
- `Papers.arxiv_2508_16149.exists_ball_superset_populationMEstimatorSet`:
  full statement of Lemma 1 (Appendix C) covering both `r₀ = ∞` and `r₀ < ∞`
  under `(C2)` or `(C3)`.

## Source correspondence

Corresponds to `main.tex`:
- Appendix C, Lemma 1:
  `populationMEstimatorSet_subset_ball_of_finite`,
  `exists_ball_superset_populationMEstimatorSet`.
-/

public section

namespace Papers.arxiv_2508_16149

open Bundle CovariantDerivative Filter Function Manifold MeasureTheory Metric Set TauCeti
  TauCeti.Manifold Topology
open scoped ContDiff ENNReal InnerProductSpace Manifold Matrix NNReal RealInnerProductSpace
  Topology

noncomputable section

section BallContainment

private theorem abs_sub_loss_le_of_isLossC2 {ρ : ℝ → ℝ} (hC1 : IsLossC1 ρ) (hC2 : IsLossC2 ρ)
    {M : ℝ} (hM : 0 < M) {a b : ℝ} (ha : a ∈ Icc 0 M) (hb : b ∈ Icc 0 M) :
    |ρ a - ρ b| ≤ derivWithin ρ (Ici 0) M * |a - b| := by
  wlog hab : a ≤ b generalizing a b
  · rw [abs_sub_comm, abs_sub_comm a b]
    exact this hb ha (le_of_not_ge hab)
  rcases hab.eq_or_lt with rfl | hlt
  · simp
  · rw [abs_of_nonpos (sub_nonpos.mpr (hC1.monotoneOn ha.1 hb.1 hlt.le)), neg_sub,
      abs_of_nonpos (sub_nonpos.mpr hlt.le), neg_sub]
    obtain ⟨c, ⟨hac, hcb⟩, hc_eq⟩ := exists_deriv_eq_slope ρ hlt
      (hC1.continuousOn.mono (Icc_subset_Ici_self.trans' (Icc_subset_Icc_left ha.1)))
      (hC2.differentiableOn_Ioi.mono fun x hx ↦ ha.1.trans_lt hx.1)
    have hc_pos : 0 < c := ha.1.trans_lt hac
    rw [eq_div_iff (sub_ne_zero.mpr hlt.ne')] at hc_eq
    rw [← hc_eq, ← derivWithin_Ici_eq_deriv hc_pos]
    exact mul_le_mul_of_nonneg_right (hC2.monotoneOn_deriv hc_pos hM (hcb.trans_le hb.2).le)
      (sub_nonneg.mpr hlt.le)

private theorem integral_lt_of_ae_lt {M : Type*} [MeasurableSpace M] {μ : Measure M}
    [IsProbabilityMeasure μ] {f g : M → ℝ} (hf : Integrable f μ) (hg : Integrable g μ)
    (hae : ∀ᵐ x ∂μ, f x < g x) :
    ∫ x, f x ∂μ < ∫ x, g x ∂μ := by
  have hpos : 0 < ∫ x, (g x - f x) ∂μ := by
    rw [integral_pos_iff_support_of_nonneg_ae]
    · have hsupp : Function.support (fun x ↦ g x - f x) =ᵐ[μ] univ := by
        filter_upwards [hae] with x hx
        simp [sub_ne_zero.mpr hx.ne']
      rw [measure_congr hsupp, measure_univ]
      exact zero_lt_one
    · exact hae.mono fun x hx ↦ sub_nonneg.mpr hx.le
    · exact hg.sub hf
  rw [integral_sub hg hf] at hpos
  linarith

variable
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]

private theorem exists_integrable_dist_lt_of_sphere [CompleteSpace M] [IsRiemannianManifold I M]
    [I.Boundaryless] [MeasurableSpace M] [OpensMeasurableSpace M]
    {Δ r : ℝ} (hΔ : IsSectionalCurvatureLe I M Δ) (hr : 0 < r)
    (hr_inj : ENNReal.ofReal (2 * r) ≤ injectivityRadius I M)
    (hr_curv : 0 < Δ → r ≤ Real.pi / (2 * Real.sqrt Δ))
    {ρ : ℝ → ℝ} (hC1 : IsLossC1 ρ) (hC2 : IsLossC2 ρ)
    {μ : Measure M} [IsProbabilityMeasure μ] (hA1 : IsIntegrableLoss ρ μ)
    {p₀ m₀ : M} (hsupp : μ.support ⊆ Metric.ball p₀ r) (hm₀ : m₀ ∈ Metric.sphere p₀ r) :
    ∃ m' : M, ∫ x, ρ (dist x m') ∂μ < ∫ x, ρ (dist x m₀) ∂μ := by
  let _ : IsManifold I 2 M := IsManifold.of_le (n := ∞) (by simp)
  let _ : IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x) :=
    IsContMDiffRiemannianBundle.of_le (n := ∞) (by simp)
  have : ProperSpace M := properSpace_of_completeSpace (I := I)
  have hm₀_dist : dist p₀ m₀ = r := by simpa only [dist_comm] using Metric.mem_sphere.mp hm₀
  have h3r2_inj : ENNReal.ofReal (3 * r / 2) < injectivityRadius I M :=
    ((ENNReal.ofReal_lt_ofReal_iff (by positivity)).mpr (by linarith)).trans_le hr_inj
  have hUm₀ : IsNormalDomain I M m₀ (Metric.ball 0 (3 * r / 2)) :=
    isNormalDomain_ball_of_lt_inj (by positivity) h3r2_inj m₀
  have hp₀_ball : p₀ ∈ Metric.ball m₀ (3 * r / 2) := by
    rw [Metric.mem_ball, hm₀_dist]; linarith
  have hm₀p₀_ne : p₀ ≠ m₀ := by intro h; rw [h, dist_self] at hm₀_dist; linarith
  obtain ⟨u, hu_norm, hu_exp, _⟩ := exists_unit_tangent_log hUm₀ hp₀_ball hm₀p₀_ne
  rw [dist_comm, hm₀_dist] at hu_exp
  let γ : ℝ → M := fun t ↦ riemannianExp I M m₀ (t • u)
  have hγ_geo : IsGeodesicCurve I γ := isGeodesicCurve_riemannianExp_smul m₀ u
  have hγ_speed : ‖curveVelocity I γ 0‖ = 1 :=
    (norm_curveVelocity_riemannianExp_smul_zero m₀ u).trans hu_norm
  have hae_ball : ∀ᵐ x ∂μ, x ∈ Metric.ball p₀ r := by
    rw [ae_iff]
    exact measure_mono_null (compl_subset_compl.mpr hsupp) μ.measure_compl_support
  let F : ℝ → M → ℝ := fun t x ↦ ρ (dist x (γ t))
  let F' : M → ℝ := fun x ↦
    derivWithin ρ (Ici 0) (dist x m₀) * inner ℝ (mgradient I (dist x) m₀) (curveVelocity I γ 0)
  let C_lip : ℝ := derivWithin ρ (Ici 0) (3 * r)
  have hF_meas : ∀ t : ℝ, AEStronglyMeasurable (F t) μ := fun t ↦ by
    have hcont : Continuous (F t) :=
      hC1.continuousOn.comp_continuous (continuous_id.dist continuous_const) fun _ ↦ dist_nonneg
    exact hcont.aestronglyMeasurable
  have hF'_meas : AEStronglyMeasurable F' μ := by
    have hd1 : AEMeasurable (fun x : M ↦ derivWithin ρ (Ici 0) (dist x m₀)) μ := by
      have hmono : Monotone (fun s : ℝ ↦ if 0 < s then derivWithin ρ (Ici 0) s else 0) := by
        intro a b hab
        by_cases ha : 0 < a
        · have hb : 0 < b := ha.trans_le hab
          simp only [ha, hb, ↓reduceIte]
          exact hC2.monotoneOn_deriv ha hb hab
        · by_cases hb : 0 < b
          · simp only [ha, hb, ↓reduceIte]
            exact (hC2.deriv_pos hb).le
          · simp [ha, hb]
      have hmeas_g : Measurable (fun x : M ↦
          if 0 < dist x m₀ then derivWithin ρ (Ici 0) (dist x m₀) else 0) :=
        hmono.measurable.comp (continuous_id.dist continuous_const).measurable
      refine hmeas_g.aemeasurable.congr ?_
      filter_upwards [hae_ball] with x hx
      have hx_lt : dist p₀ x < r := by simpa only [dist_comm] using Metric.mem_ball.mp hx
      have hxm₀_ne : x ≠ m₀ := by intro h; rw [h] at hx_lt; linarith
      simp [dist_pos.mpr hxm₀_ne]
    have hcont_grad : ContinuousOn (fun x : M ↦ mgradient I (dist x) m₀) (Metric.ball p₀ r) := by
      refine Metric.isOpen_ball.continuousOn_iff.mpr fun x₀ hx₀ ↦ ?_
      have hx₀_lt : dist p₀ x₀ < r := by simpa only [dist_comm] using Metric.mem_ball.mp hx₀
      have hx₀m₀_lt : dist m₀ x₀ < 2 * r :=
        (dist_triangle m₀ p₀ x₀).trans_lt (by rw [dist_comm m₀ p₀, hm₀_dist]; linarith)
      set R₀ : ℝ := (dist m₀ x₀ + 2 * r) / 2
      have hR₀_pos : 0 < R₀ := by dsimp [R₀]; linarith [dist_nonneg (x := m₀) (y := x₀)]
      have hR₀_lt : R₀ < 2 * r := by dsimp [R₀]; linarith
      have hR₀_inj : ENNReal.ofReal R₀ < injectivityRadius I M :=
        ((ENNReal.ofReal_lt_ofReal_iff_of_nonneg hR₀_pos.le).mpr hR₀_lt).trans_le hr_inj
      have hUm₀_R₀ : IsNormalDomain I M m₀ (Metric.ball 0 R₀) :=
        isNormalDomain_ball_of_lt_inj hR₀_pos hR₀_inj m₀
      set δ₀ : ℝ := (2 * r - dist m₀ x₀) / 4
      have hδ₀_pos : 0 < δ₀ := by dsimp [δ₀]; linarith
      have hδ₀_bound : δ₀ + dist m₀ x₀ < R₀ := by dsimp [R₀, δ₀]; linarith
      let U₀ : Set M := Metric.ball p₀ r ∩ Metric.ball x₀ δ₀
      have hU₀_open : IsOpen U₀ := Metric.isOpen_ball.inter Metric.isOpen_ball
      have hx₀_U₀ : x₀ ∈ U₀ := ⟨hx₀, Metric.mem_ball_self hδ₀_pos⟩
      have h_eq : EqOn (fun x : M ↦ mgradient I (dist x) m₀)
          (fun x : M ↦ -((dist m₀ x)⁻¹ • riemannianLog I M m₀ (Metric.ball 0 R₀) x)) U₀ := by
        intro x hxU₀
        have hx_lt : dist p₀ x < r := by simpa only [dist_comm] using Metric.mem_ball.mp hxU₀.1
        have hxm₀_ne : x ≠ m₀ := by intro h; rw [h] at hx_lt; linarith
        have hx_ball_m₀ : x ∈ Metric.ball m₀ R₀ := by
          rw [Metric.mem_ball]
          have hdx : dist x x₀ < δ₀ := Metric.mem_ball.mp hxU₀.2
          calc dist x m₀ ≤ dist x x₀ + dist x₀ m₀ := dist_triangle x x₀ m₀
            _ < δ₀ + dist m₀ x₀ := by rw [dist_comm x₀ m₀]; linarith
            _ < R₀ := hδ₀_bound
        have hUx : IsNormalDomain I M x (Metric.ball 0 R₀) :=
          isNormalDomain_ball_of_lt_inj hR₀_pos hR₀_inj x
        exact mgradient_dist_eq_neg_inv_dist_smul_riemannianLog hUm₀_R₀ hUx hx_ball_m₀ hxm₀_ne
      have hcont_rhs : ContinuousOn
          (fun x : M ↦ -((dist m₀ x)⁻¹ • riemannianLog I M m₀ (Metric.ball 0 R₀) x)) U₀ := by
        refine ((ContinuousOn.inv₀
          (continuous_const.dist continuous_id).continuousOn ?_).smul
          (hUm₀_R₀.continuousOn_riemannianLog.mono ?_)).neg
        · intro x hxU₀
          have hx_lt : dist p₀ x < r := by simpa only [dist_comm] using Metric.mem_ball.mp hxU₀.1
          have hxm₀_ne : x ≠ m₀ := by intro h; rw [h] at hx_lt; linarith
          exact (dist_pos.mpr hxm₀_ne.symm).ne'
        · intro x hxU₀
          have hx_ball_m₀ : x ∈ Metric.ball m₀ R₀ := by
            rw [Metric.mem_ball]
            have hdx : dist x x₀ < δ₀ := Metric.mem_ball.mp hxU₀.2
            calc dist x m₀ ≤ dist x x₀ + dist x₀ m₀ := dist_triangle x x₀ m₀
              _ < δ₀ + dist m₀ x₀ := by rw [dist_comm x₀ m₀]; linarith
              _ < R₀ := hδ₀_bound
          exact mem_image_riemannianExp_ball_of_mem_ball hUm₀_R₀ hx_ball_m₀
      exact (hcont_rhs.congr h_eq).continuousAt (hU₀_open.mem_nhds hx₀_U₀)
    have hmeas_inner : AEStronglyMeasurable
        (fun x : M ↦ inner ℝ (mgradient I (dist x) m₀) (curveVelocity I γ 0)) μ := by
      have hcont_in : ContinuousOn
          (fun x : M ↦ inner ℝ (mgradient I (dist x) m₀) (curveVelocity I γ 0))
          (Metric.ball p₀ r) :=
        hcont_grad.inner continuousOn_const
      rw [← Measure.restrict_eq_self_of_ae_mem hae_ball]
      exact hcont_in.aestronglyMeasurable Metric.isOpen_ball.measurableSet
    exact hd1.aestronglyMeasurable.mul hmeas_inner
  have h_lipsch :
      ∀ᵐ x ∂μ, LipschitzOnWith (Real.nnabs C_lip) (F · x) (Metric.ball (0 : ℝ) (r / 2)) := by
    filter_upwards [hae_ball] with x hx
    have hx_lt : dist p₀ x < r := by simpa only [dist_comm] using Metric.mem_ball.mp hx
    have hxm₀_lt : dist x m₀ < 2 * r :=
      (dist_triangle x p₀ m₀).trans_lt (by rw [dist_comm x p₀, hm₀_dist]; linarith)
    refine LipschitzOnWith.of_dist_le_mul fun t₁ ht₁ t₂ ht₂ ↦ ?_
    rw [Real.coe_nnabs, abs_of_pos (hC2.deriv_pos (by positivity))]
    have ht₁_lt : |t₁| < r / 2 := by simpa [Real.dist_eq] using Metric.mem_ball.mp ht₁
    have ht₂_lt : |t₂| < r / 2 := by simpa [Real.dist_eq] using Metric.mem_ball.mp ht₂
    have hγ_dist : ∀ t : ℝ, |t| < r / 2 → dist m₀ (γ t) = |t| := fun t ht ↦ by
      dsimp only [γ]
      exact dist_riemannianExp_smul_of_norm_one hUm₀ hu_norm (by linarith)
    have hd1_lt : dist x (γ t₁) < 3 * r := by
      calc dist x (γ t₁) ≤ dist x m₀ + dist m₀ (γ t₁) := dist_triangle x m₀ (γ t₁)
        _ < 2 * r + r / 2 := by rw [hγ_dist t₁ ht₁_lt]; linarith
        _ < 3 * r := by linarith
    have hd2_lt : dist x (γ t₂) < 3 * r := by
      calc dist x (γ t₂) ≤ dist x m₀ + dist m₀ (γ t₂) := dist_triangle x m₀ (γ t₂)
        _ < 2 * r + r / 2 := by rw [hγ_dist t₂ ht₂_lt]; linarith
        _ < 3 * r := by linarith
    have hd1_mem : dist x (γ t₁) ∈ Icc 0 (3 * r) := ⟨dist_nonneg, hd1_lt.le⟩
    have hd2_mem : dist x (γ t₂) ∈ Icc 0 (3 * r) := ⟨dist_nonneg, hd2_lt.le⟩
    have hdist_γ : dist (γ t₁) (γ t₂) = |t₁ - t₂| := by
      obtain ⟨w, hw_norm, hshift⟩ := exists_unit_tangent_shift hγ_geo hγ_speed (rfl : γ t₁ = γ t₁)
      have hU_t₁ : IsNormalDomain I M (γ t₁) (Metric.ball 0 (3 * r / 2)) :=
        isNormalDomain_ball_of_lt_inj (by positivity) h3r2_inj (γ t₁)
      have hγt₂ : γ t₂ = riemannianExp I M (γ t₁) ((t₂ - t₁) • w) := by
        have h1 := hshift (t₂ - t₁); rwa [add_sub_cancel] at h1
      have hsub_lt : |t₂ - t₁| < 3 * r / 2 :=
        (abs_sub t₂ t₁).trans_lt (by linarith)
      rw [hγt₂, dist_riemannianExp_smul_of_norm_one hU_t₁ hw_norm hsub_lt, abs_sub_comm]
    rw [Real.dist_eq, Real.dist_eq]
    calc |F t₁ x - F t₂ x| ≤ C_lip * |dist x (γ t₁) - dist x (γ t₂)| :=
          abs_sub_loss_le_of_isLossC2 hC1 hC2 (by positivity) hd1_mem hd2_mem
      _ ≤ C_lip * dist (γ t₁) (γ t₂) :=
          mul_le_mul_of_nonneg_left
            (by simpa only [dist_comm x] using abs_dist_sub_le (γ t₁) (γ t₂) x)
            (hC2.deriv_pos (by positivity)).le
      _ = C_lip * |t₁ - t₂| := by rw [hdist_γ]
  have h_diff : ∀ᵐ x ∂μ, HasDerivAt (F · x) (F' x) 0 := by
    filter_upwards [hae_ball] with x hx
    have hx_lt : dist p₀ x < r := by simpa only [dist_comm] using Metric.mem_ball.mp hx
    have hxm₀_ne : x ≠ m₀ := by intro h; rw [h] at hx_lt; linarith
    have hxm₀_lt : dist x m₀ < 2 * r :=
      (dist_triangle x p₀ m₀).trans_lt (by rw [dist_comm x p₀, hm₀_dist]; linarith)
    set R_x : ℝ := (dist x m₀ + 2 * r) / 2
    have hRx_pos : 0 < R_x := by dsimp [R_x]; linarith [dist_nonneg (x := x) (y := m₀)]
    have hRx_lt : R_x < 2 * r := by dsimp [R_x]; linarith
    have hRx_inj : ENNReal.ofReal R_x < injectivityRadius I M :=
      ((ENNReal.ofReal_lt_ofReal_iff_of_nonneg hRx_pos.le).mpr hRx_lt).trans_le hr_inj
    have hUx : IsNormalDomain I M x (Metric.ball 0 R_x) :=
      isNormalDomain_ball_of_lt_inj hRx_pos hRx_inj x
    have hm₀_ball_x : m₀ ∈ Metric.ball x R_x := by
      rw [Metric.mem_ball, dist_comm]; dsimp [R_x]; linarith
    have hd_md : MDifferentiableAt I 𝓘(ℝ) (dist x) (γ 0) := by
      have h0 : γ 0 = m₀ := by simp [γ]
      rw [h0]
      exact (contMDiffAt_dist_of_mem_ball_ne hUx hm₀_ball_x hxm₀_ne.symm).mdifferentiableAt
        (by simp)
    have hγ_md : MDifferentiableAt 𝓘(ℝ, ℝ) I γ 0 :=
      ((isGeodesicCurveOn_univ.mpr hγ_geo).mdifferentiableOn 0 (mem_univ _)).mdifferentiableAt
        Filter.univ_mem
    have hm := hasMFDerivAt_iff_hasFDerivAt.mp (hd_md.hasMFDerivAt.comp 0 hγ_md.hasMFDerivAt)
    have hd_deriv : HasDerivAt (fun t : ℝ ↦ dist x (γ t))
        (inner ℝ (mgradient I (dist x) m₀) (curveVelocity I γ 0)) 0 := by
      refine hasDerivAt_iff_hasFDerivAt.mpr
        (hm.congr_fderiv (ContinuousLinearMap.ext fun (s : ℝ) ↦ ?_))
      change mvfderiv I (dist x) (γ 0) ((mfderiv 𝓘(ℝ, ℝ) I γ 0) s) =
        s • inner ℝ (mgradient I (dist x) m₀) (curveVelocity I γ 0)
      rw [mfderiv_curve_apply, map_smul, smul_eq_mul]
      congr 1
      have h0 : γ 0 = m₀ := by simp [γ]
      have hvel : curveVelocity I γ 0 = curveVelocity I γ 0 := rfl
      revert hvel
      generalize γ 0 = q' at h0 ⊢
      subst h0
      intro _
      exact (inner_mgradient (f := dist x) (x := q') (curveVelocity I γ 0)).symm
    have hd_pos : 0 < dist x m₀ := dist_pos.mpr hxm₀_ne
    have hρ_deriv : HasDerivAt ρ (derivWithin ρ (Ici 0) (dist x m₀)) (dist x m₀) := by
      have hdiff := (hC2.differentiableOn_Ioi (dist x m₀) hd_pos).differentiableAt
        (Ioi_mem_nhds hd_pos)
      rw [derivWithin_Ici_eq_deriv hd_pos]
      exact hdiff.hasDerivAt
    have h0 : dist x m₀ = dist x (γ 0) := by simp [γ]
    exact hρ_deriv.comp_of_eq 0 hd_deriv h0
  have hF0_int : Integrable (F 0) μ := by
    have h0 : F 0 = fun x ↦ ρ (dist x m₀) := by ext x; simp [F, γ]
    rw [h0]
    exact hA1.integrable hC1 m₀
  obtain ⟨hF'_int, hderiv_int⟩ := hasDerivAt_integral_of_dominated_loc_of_lip
    (Metric.ball_mem_nhds 0 (by positivity : 0 < r / 2))
    (Filter.Eventually.of_forall hF_meas) hF0_int hF'_meas h_lipsch (integrable_const C_lip) h_diff
  have hae_neg : ∀ᵐ x ∂μ, F' x < 0 := by
    filter_upwards [hae_ball] with x hx
    have hx_lt : dist p₀ x < r := by simpa only [dist_comm] using Metric.mem_ball.mp hx
    have hxm₀_ne : x ≠ m₀ := by intro h; rw [h] at hx_lt; linarith
    have hd_pos : 0 < dist x m₀ := dist_pos.mpr hxm₀_ne
    have hρ'_pos : 0 < derivWithin ρ (Ici 0) (dist x m₀) := hC2.deriv_pos hd_pos
    have hinner_neg : inner ℝ (mgradient I (dist x) m₀) (curveVelocity I γ 0) < 0 :=
      inner_mgradient_dist_curveVelocity_neg_at_sphere hΔ hr hr_inj hr_curv hm₀ hx
        hγ_geo hγ_speed (by simp [γ]) hu_exp
    exact mul_neg_of_pos_of_neg hρ'_pos hinner_neg
  have hint_neg : ∫ x, F' x ∂μ < 0 := by
    have h := integral_lt_of_ae_lt hF'_int (integrable_zero M ℝ μ) hae_neg
    simpa using h
  have hslope := hasDerivAt_iff_tendsto_slope.mp hderiv_int
  have hev_neg : ∀ᶠ t in 𝓝[≠] (0 : ℝ), slope (fun s ↦ ∫ x, F s x ∂μ) 0 t < 0 :=
    hslope.eventually (Iio_mem_nhds hint_neg)
  have hev_pos : ∀ᶠ t in 𝓝[>] (0 : ℝ), slope (fun s ↦ ∫ x, F s x ∂μ) 0 t < 0 :=
    nhdsWithin_mono 0 (fun _ ht ↦ ne_of_gt ht) hev_neg
  obtain ⟨t, ht_slope, ht_pos⟩ := (hev_pos.and self_mem_nhdsWithin).exists
  rw [slope_def_field, sub_zero, div_lt_iff₀ ht_pos, zero_mul, sub_lt_zero] at ht_slope
  refine ⟨γ t, ?_⟩
  have h0 : (fun x ↦ F 0 x) = fun x ↦ ρ (dist x m₀) := by ext x; simp [F, γ]
  rwa [h0] at ht_slope

variable (I) in
/-- **Case II (`r₀ < ∞`) of Lemma 1 (Appendix C).**
Suppose `(C1)`, `(C2)`, `(A1)`, and `μ.support ⊆ Metric.eball p₀ r₀` with
`r₀ ≤ supportRadiusC3 I M` and `r₀ ≠ ⊤`. Setting `r := r₀.toReal`, we have `0 < r` and
`populationMEstimatorSet ρ μ ⊆ Metric.ball p₀ r`. -/
theorem populationMEstimatorSet_subset_ball_of_finite [CompleteSpace M] [IsRiemannianManifold I M]
    [I.Boundaryless] [MeasurableSpace M] [OpensMeasurableSpace M]
    {ρ : ℝ → ℝ} (hC1 : IsLossC1 ρ) (hC2 : IsLossC2 ρ) {μ : Measure M} [IsProbabilityMeasure μ]
    (hA1 : IsIntegrableLoss ρ μ) {r₀ : ℝ≥0∞} (hr₀_le : r₀ ≤ supportRadiusC3 I M)
    (hr₀_ne_top : r₀ ≠ ⊤) {p₀ : M} (hp₀ : μ.support ⊆ Metric.eball p₀ r₀) :
    0 < r₀.toReal ∧ populationMEstimatorSet ρ μ ⊆ Metric.ball p₀ r₀.toReal := by
  let _ : IsManifold I 2 M := IsManifold.of_le (n := ∞) (by simp)
  let _ : IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x) :=
    IsContMDiffRiemannianBundle.of_le (n := ∞) (by simp)
  have : ProperSpace M := properSpace_of_completeSpace (I := I)
  have hsupp_ne : μ.support.Nonempty := by
    by_contra hempty
    rw [not_nonempty_iff_eq_empty] at hempty
    have h0 : μ univ = 0 := by
      have hc : (μ.support)ᶜ = univ := by simp [hempty]
      rw [← hc]
      exact μ.measure_compl_support
    exact one_ne_zero (measure_univ.symm.trans h0)
  obtain ⟨x_supp, hx_supp⟩ := hsupp_ne
  have hx_eball : x_supp ∈ Metric.eball p₀ r₀ := hp₀ hx_supp
  rw [Metric.mem_eball] at hx_eball
  have hr₀_pos : 0 < r₀ := pos_iff_ne_zero.mpr (by rintro rfl; simp at hx_eball)
  set r : ℝ := r₀.toReal
  have hr_pos : 0 < r := ENNReal.toReal_pos hr₀_pos.ne' hr₀_ne_top
  have hr_coe : ENNReal.ofReal r = r₀ := ENNReal.ofReal_toReal hr₀_ne_top
  have hsupp_ball : μ.support ⊆ Metric.ball p₀ r := by
    rwa [← Metric.eball_ofReal, hr_coe]
  have hae_ball : ∀ᵐ x ∂μ, x ∈ Metric.ball p₀ r := by
    rw [ae_iff]
    exact measure_mono_null (compl_subset_compl.mpr hsupp_ball) μ.measure_compl_support
  have hcurv_lt_top : sectionalCurvatureSup I M < ⊤ := by
    by_contra htop
    rw [not_lt, top_le_iff] at htop
    have h0 : supportRadiusC3 I M = 0 := by simp [supportRadiusC3_def, htop]
    rw [h0] at hr₀_le
    exact (hr₀_pos.trans_le hr₀_le).false
  set Δ : ℝ := (sectionalCurvatureSup I M).toReal
  have hΔ : IsSectionalCurvatureLe I M Δ :=
    isSectionalCurvatureLe_toReal_sectionalCurvatureSup hcurv_lt_top
  have hr₀_bound : ENNReal.ofReal r ≤ supportRadiusC3OfBound I M Δ := by
    rw [hr_coe]
    refine hr₀_le.trans ?_
    simp [supportRadiusC3_def, hcurv_lt_top.ne, Δ]
  obtain ⟨hr_inj, hr_curv⟩ := two_mul_le_injectivityRadius_and_le_pi_div_two_sqrt hr₀_bound
  refine ⟨hr_pos, fun m₀ hm₀ ↦ ?_⟩
  rw [mem_populationMEstimatorSet_iff_integral_le hC1 hA1] at hm₀
  by_contra hm₀_not_ball
  rw [Metric.mem_ball, dist_comm, not_lt] at hm₀_not_ball
  by_cases hfar : 2 * r ≤ dist p₀ m₀
  · have hae_lt : ∀ᵐ x ∂μ, ρ (dist x p₀) < ρ (dist x m₀) := by
      filter_upwards [hae_ball] with x hx
      have hx_lt : dist p₀ x < r := by simpa only [dist_comm] using Metric.mem_ball.mp hx
      have htri : dist p₀ m₀ ≤ dist p₀ x + dist x m₀ := dist_triangle p₀ x m₀
      have hlt_dist : dist x p₀ < dist x m₀ := by rw [dist_comm x p₀]; linarith
      exact hC2.strictMonoOn hC1 dist_nonneg dist_nonneg hlt_dist
    have hlt_int := integral_lt_of_ae_lt (hA1.integrable hC1 p₀) (hA1.integrable hC1 m₀) hae_lt
    exact (hlt_int.trans_le (hm₀ p₀)).false
  · push Not at hfar
    rcases hm₀_not_ball.eq_or_lt with heq | hgt
    · have hm₀_sph : m₀ ∈ Metric.sphere p₀ r := by
        rw [Metric.mem_sphere, dist_comm]; exact heq.symm
      obtain ⟨m', hm'⟩ := exists_integrable_dist_lt_of_sphere hΔ hr_pos hr_inj hr_curv
        hC1 hC2 hA1 hsupp_ball hm₀_sph
      exact (hm'.trans_le (hm₀ m')).false
    · set δ : ℝ := dist p₀ m₀ - r
      have hδ_pos : 0 < δ := sub_pos.mpr hgt
      have hδ_lt : δ < r := by dsimp [δ]; linarith
      set R' : ℝ := (dist p₀ m₀ + 2 * r) / 2
      have hR'_pos : 0 < R' := by dsimp [R']; linarith
      have hR'_lt : R' < 2 * r := by dsimp [R']; linarith
      have hR'_inj : ENNReal.ofReal R' < injectivityRadius I M :=
        ((ENNReal.ofReal_lt_ofReal_iff_of_nonneg hR'_pos.le).mpr hR'_lt).trans_le hr_inj
      have hUp₀ : IsNormalDomain I M p₀ (Metric.ball 0 R') :=
        isNormalDomain_ball_of_lt_inj hR'_pos hR'_inj p₀
      have hm₀_ball_p₀ : m₀ ∈ Metric.ball p₀ R' := by
        rw [Metric.mem_ball, dist_comm]; dsimp [R']; linarith
      have hp₀m₀_ne : m₀ ≠ p₀ := by intro h; rw [h, dist_self] at hgt; linarith
      obtain ⟨u, hu_norm, hu_exp, _⟩ := exists_unit_tangent_log hUp₀ hm₀_ball_p₀ hp₀m₀_ne
      have hrδ_eq : dist p₀ m₀ = r + δ := by dsimp [δ]; ring
      rw [hrδ_eq] at hu_exp
      set m'' : M := riemannianExp I M p₀ ((r - δ) • u)
      have hae_lt : ∀ᵐ x ∂μ, ρ (dist x m'') < ρ (dist x m₀) := by
        filter_upwards [hae_ball] with x hx
        have hrefl := dist_reflection_lt_of_mem_ball hΔ hr_pos hr_inj hr_curv
          hu_norm hδ_pos hδ_lt hx
        rw [hu_exp, dist_comm m'' x, dist_comm m₀ x] at hrefl
        exact hC2.strictMonoOn hC1 dist_nonneg dist_nonneg hrefl
      have hlt_int := integral_lt_of_ae_lt (hA1.integrable hC1 m'') (hA1.integrable hC1 m₀) hae_lt
      exact (hlt_int.trans_le (hm₀ m'')).false

variable (I) in
/-- **Lemma 1 (Appendix C): Localization of population M-estimators in an open strongly convex
ball.**
Suppose `(C1)` and either `(C2)` or `(C3)` hold, `(A1)` holds, and `(A2)` holds for a radius
`r₀ ≤ supportRadiusC3 I M` (in particular `r₀ = supportRadiusC2 I M` under `(C2)` or
`r₀ = supportRadiusC3 I M` under `(C3)`). Then there exist `p₀ ∈ M` and a finite radius `r > 0`
with `ENNReal.ofReal r ≤ r₀` (and `r = r₀.toReal` whenever `r₀ ≠ ⊤`) such that
`populationMEstimatorSet ρ μ ⊆ Metric.ball p₀ r`. -/
theorem exists_ball_superset_populationMEstimatorSet [CompleteSpace M] [IsRiemannianManifold I M]
    [I.Boundaryless] [MeasurableSpace M] [OpensMeasurableSpace M]
    {ρ : ℝ → ℝ} (hC1 : IsLossC1 ρ) (hC23 : IsLossC2 ρ ∨ IsLossC3 ρ)
    {μ : Measure M} [IsProbabilityMeasure μ] (hA1 : IsIntegrableLoss ρ μ)
    {r₀ : ℝ≥0∞} (hr₀_le : r₀ ≤ supportRadiusC3 I M) (hA2 : IsSupportedInBall μ r₀) :
    ∃ (p₀ : M) (r : ℝ), 0 < r ∧ ENNReal.ofReal r ≤ r₀ ∧
      (r₀ ≠ ⊤ → r = r₀.toReal) ∧ populationMEstimatorSet ρ μ ⊆ Metric.ball p₀ r := by
  have hC2 : IsLossC2 ρ := hC23.elim id IsLossC3.toIsLossC2
  by_cases hr₀_top : r₀ = ⊤
  · subst hr₀_top
    obtain ⟨K, hK_comp, hK_eq, hK_lt⟩ := exists_compact_coercive I hC1 hA1
    have hE_sub : populationMEstimatorSet ρ μ ⊆ K :=
      populationMEstimatorSet_subset_of_coercive hK_eq hK_lt
    have : Nonempty M := (Filter.nonempty_of_mem (Filter.univ_mem : Set.univ ∈ ae μ)).to_type
    obtain ⟨p₀⟩ := ‹Nonempty M›
    obtain ⟨r', hr'⟩ := hK_comp.isBounded.subset_ball p₀
    set r : ℝ := max r' 1
    have hr_pos : 0 < r := zero_lt_one.trans_le (le_max_right r' 1)
    refine ⟨p₀, r, hr_pos, le_top, fun h ↦ absurd rfl h, hE_sub.trans (hr'.trans ?_)⟩
    exact Metric.ball_subset_ball (le_max_left r' 1)
  · obtain ⟨p₀, hp₀⟩ := hA2
    obtain ⟨hr_pos, hE_sub⟩ :=
      populationMEstimatorSet_subset_ball_of_finite I hC1 hC2 hA1 hr₀_le hr₀_top hp₀
    refine ⟨p₀, r₀.toReal, hr_pos, (ENNReal.ofReal_toReal hr₀_top).le, fun _ ↦ rfl, hE_sub⟩

end BallContainment

end

end Papers.arxiv_2508_16149
