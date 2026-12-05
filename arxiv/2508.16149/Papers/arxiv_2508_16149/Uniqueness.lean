module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jongmin Lee, Sungkyu Jung, "General
   M-estimators of location on Riemannian manifolds: existence and uniqueness",
   arXiv:2508.16149, https://arxiv.org/abs/2508.16149, DOI:
   https://doi.org/10.1016/j.spl.2026.110670. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2508_16149.DegreeUniqueness
public import Papers.arxiv_2508_16149.GeodesicConvexityUniqueness
public import Papers.arxiv_2508_16149.NormalCoordinates

/-!
# Uniqueness of Population M-Estimators under `(C3)` (Theorem 2(b) and Unified Theorem 2)

Formalizes in Lean with standard axioms Theorem 2(b) Case II (`\label{thm:unique:pop}`(b), `Δ > 0`),
the combined Theorem 2(b), and the unified Theorem 2 from Jongmin Lee and
Sungkyu Jung, *General M-estimators of location on Riemannian manifolds: existence and uniqueness*
(`arXiv:2508.16149`).

## Main declarations

- `Papers.arxiv_2508_16149.unique_populationMEstimator_of_isLossC3_of_pos`:
  Theorem 2(b) Case II (`\label{thm:unique:pop}`(b), `Δ > 0`), uniqueness of the population
  M-estimator under `(C1)`, `(C3)`, `(A1)`, and `(A2)` when `¬ sectionalCurvatureSup I M ≤ 0` and
  `r₀ ≤ supportRadiusC3 I M`, proved via normal-coordinate critical-point degree uniqueness,
  Hessian comparison, Lemma 1 (`derivWithin_le_mul_iteratedDerivWithin`), and the spherical
  cotangent inequality (`cot_mul_sqrt_gt_neg_tan_mul_cos`).
- `Papers.arxiv_2508_16149.unique_populationMEstimator_of_isLossC3`:
  Theorem 2(b) (`\label{thm:unique:pop}`(b)), combined uniqueness under `(C3)` for all `Δ < ∞`.
- `Papers.arxiv_2508_16149.unique_populationMEstimator`:
  Theorem 2, unified uniqueness under either `(C2)` with non-geodesic
  support or `(C3)`.

## Source correspondence

Corresponds to `main.tex`:
- Section 3, Theorem 2 (`\label{thm:unique:pop}`, lines 602–618, 717–797):
  `unique_populationMEstimator_of_isLossC3_of_pos`, `unique_populationMEstimator_of_isLossC3`,
  `unique_populationMEstimator`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2508_16149

open Bundle CovariantDerivative Filter Function Manifold MeasureTheory Metric Set TauCeti
  TauCeti.Manifold Topology
open scoped ContDiff ENNReal InnerProductSpace Manifold Matrix NNReal RealInnerProductSpace
  Topology

noncomputable section

section SphericalCalculusAndCriticalPoints

private theorem sqrt_mul_cot_le_one {θ : ℝ} (hθ_pos : 0 < θ) (hθ_lt_pi : θ < Real.pi) :
    θ * Real.cot θ ≤ 1 := by
  let g : ℝ → ℝ := fun t ↦ Real.sin t - t * Real.cos t
  have hg_deriv : ∀ t : ℝ, HasDerivAt g (t * Real.sin t) t := fun t ↦ by
    have h1 : HasDerivAt (fun s : ℝ ↦ s * Real.cos s)
        (1 * Real.cos t + t * (-Real.sin t)) t :=
      (hasDerivAt_id' t).mul (Real.hasDerivAt_cos t)
    exact ((Real.hasDerivAt_sin t).sub h1).congr_deriv (by ring)
  have hg_mono : MonotoneOn g (Icc 0 Real.pi) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc 0 Real.pi)
      (by fun_prop) (fun t _ ↦ (hg_deriv t).differentiableAt.differentiableWithinAt) fun t ht ↦ ?_
    rw [interior_Icc] at ht
    rw [(hg_deriv t).deriv]
    exact mul_nonneg ht.1.le (Real.sin_pos_of_pos_of_lt_pi ht.1 ht.2).le
  have h0_le : g 0 ≤ g θ :=
    hg_mono (left_mem_Icc.mpr Real.pi_pos.le) ⟨hθ_pos.le, hθ_lt_pi.le⟩ hθ_pos.le
  have hsin_pos : 0 < Real.sin θ := Real.sin_pos_of_pos_of_lt_pi hθ_pos hθ_lt_pi
  have h_prod : θ * Real.cos θ ≤ Real.sin θ := by
    dsimp [g] at h0_le; simp only [Real.sin_zero, zero_mul, sub_zero] at h0_le; linarith
  rw [Real.cot_eq_cos_div_sin, ← mul_div_assoc, div_le_one hsin_pos]
  exact h_prod

variable
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]

private theorem deriv_and_secondDeriv_loss_dist_comp_geodesic [CompleteSpace M]
    [IsRiemannianManifold I M] [I.Boundaryless] {r t₀ : ℝ} (hr : 0 < r)
    (hr_inj : ENNReal.ofReal (2 * r) ≤ injectivityRadius I M)
    {ρ : ℝ → ℝ} (hC1 : IsLossC1 ρ) (hC3 : IsLossC3 ρ) {p₀ x : M} (hx : x ∈ Metric.ball p₀ r)
    {γ : ℝ → M} (hγ : IsGeodesicCurve I γ) (hspeed : ‖curveVelocity I γ 0‖ = 1)
    (hγt₀ : γ t₀ ∈ Metric.ball p₀ r) :
    (x = γ t₀ →
      HasDerivAt (fun s ↦ ρ (dist x (γ s))) 0 t₀ ∧
      deriv (deriv (fun s ↦ ρ (dist x (γ s)))) t₀ = iteratedDerivWithin 2 ρ (Ici 0) 0) ∧
    (x ≠ γ t₀ →
      HasDerivAt (fun s ↦ ρ (dist x (γ s)))
        (derivWithin ρ (Ici 0) (dist x (γ t₀)) *
          inner ℝ (mgradient I (dist x) (γ t₀)) (curveVelocity I γ t₀)) t₀ ∧
      deriv (deriv (fun s ↦ ρ (dist x (γ s)))) t₀ =
        iteratedDerivWithin 2 ρ (Ici 0) (dist x (γ t₀)) *
            inner ℝ (mgradient I (dist x) (γ t₀)) (curveVelocity I γ t₀) ^ 2 +
          derivWithin ρ (Ici 0) (dist x (γ t₀)) *
            hessian I (dist x) (γ t₀) (curveVelocity I γ t₀) (curveVelocity I γ t₀)) := by
  let _ : IsManifold I 2 M := IsManifold.of_le (n := ∞) (by simp)
  let _ : IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x) :=
    IsContMDiffRiemannianBundle.of_le (n := ∞) (by simp)
  have hx_lt : dist p₀ x < r := by simpa only [dist_comm] using Metric.mem_ball.mp hx
  have hγt₀_lt : dist p₀ (γ t₀) < r := by simpa only [dist_comm] using Metric.mem_ball.mp hγt₀
  set R' : ℝ := (dist p₀ x + dist p₀ (γ t₀) + 2 * r) / 2
  have hR'_pos : 0 < R' := by
    dsimp [R']; linarith [dist_nonneg (x := p₀) (y := x), dist_nonneg (x := p₀) (y := γ t₀)]
  have hR'_lt : R' < 2 * r := by dsimp [R']; linarith
  have hR'_inj : ENNReal.ofReal R' < injectivityRadius I M :=
    ((ENNReal.ofReal_lt_ofReal_iff (mul_pos zero_lt_two hr)).mpr hR'_lt).trans_le hr_inj
  have hUx : IsNormalDomain I M x (Metric.ball 0 R') :=
    isNormalDomain_ball_of_lt_inj hR'_pos hR'_inj x
  have hγt₀_ball_x : γ t₀ ∈ Metric.ball x R' := by
    rw [Metric.mem_ball, dist_comm]
    calc dist x (γ t₀) ≤ dist x p₀ + dist p₀ (γ t₀) := dist_triangle x p₀ (γ t₀)
      _ = dist p₀ x + dist p₀ (γ t₀) := by rw [dist_comm x p₀]
      _ < R' := by dsimp [R']; linarith
  have hγ_cont : Continuous γ :=
    (contMDiffOn_univ.mp (isGeodesicCurveOn_univ.mpr hγ).contMDiffOn).continuous
  constructor
  · rintro rfl
    obtain ⟨w, hw_norm, hshift⟩ := exists_unit_tangent_shift hγ hspeed (rfl : γ t₀ = γ t₀)
    have h_ev : (fun s : ℝ ↦ ρ (dist (γ t₀) (γ s))) =ᶠ[𝓝 t₀] fun s : ℝ ↦ ρ ‖s - t₀‖ := by
      filter_upwards [Metric.ball_mem_nhds t₀ hR'_pos] with s hs
      have hs_lt : |s - t₀| < R' := by simpa [Real.dist_eq] using Metric.mem_ball.mp hs
      have h_exp : γ s = riemannianExp I M (γ t₀) ((s - t₀) • w) := by
        have h1 := hshift (s - t₀)
        rwa [add_sub_cancel] at h1
      rw [h_exp, dist_riemannianExp_smul_of_norm_one hUx hw_norm hs_lt, Real.norm_eq_abs]
    have h_c2 : ContDiff ℝ 2 (fun w : ℝ ↦ ρ ‖w‖) := hC3.contDiff_comp_norm (V := ℝ) hC1
    have h_d0 : HasDerivAt (fun s : ℝ ↦ ρ ‖s - t₀‖) 0 t₀ := by
      have h0 : HasFDerivAt (fun w : ℝ ↦ ρ ‖w‖) (0 : ℝ →L[ℝ] ℝ) (t₀ - t₀) := by
        rw [sub_self]
        have hf := (h_c2.differentiable (by simp) 0).hasFDerivAt
        rwa [hC3.fderiv_comp_norm_zero (V := ℝ)] at hf
      exact (h0.comp_hasDerivAt (f := fun s : ℝ ↦ s - t₀) t₀
        ((hasDerivAt_id' t₀).sub_const t₀)).congr_deriv (by simp)
    have h_d2_eq : deriv (deriv (fun s : ℝ ↦ ρ ‖s - t₀‖)) t₀ =
        iteratedDerivWithin 2 ρ (Ici 0) 0 := by
      let η₀ : ℝ → ℝ := fun s ↦ s - t₀
      have hη : ContDiffAt ℝ 2 η₀ t₀ := contDiffAt_id.sub contDiffAt_const
      have hg_at : ContDiffAt ℝ 2 (fun w : ℝ ↦ ρ ‖w‖) (η₀ t₀) := h_c2.contDiffAt
      have hsec := secondDeriv_comp_eq hg_at hη
      change deriv (deriv ((fun w : ℝ ↦ ρ ‖w‖) ∘ η₀)) t₀ = _
      rw [hsec]
      have hη_val : η₀ t₀ = 0 := sub_self t₀
      rw [hη_val, hC3.fderiv_comp_norm_zero (V := ℝ), zero_apply, add_zero]
      have h_der : deriv η₀ t₀ = 1 := by
        simpa only [sub_zero] using ((hasDerivAt_id' t₀).sub_const t₀).deriv
      rw [h_der, hC3.fderiv_fderiv_comp_norm_zero (V := ℝ) 1 1, real_inner_self_eq_norm_sq,
        norm_one, one_pow, mul_one]
    refine ⟨h_d0.congr_of_eventuallyEq h_ev, ?_⟩
    rw [h_ev.deriv.deriv.eq_of_nhds, h_d2_eq]
  · intro hx_ne
    have h_ne_nhds : ∀ᶠ s in 𝓝 t₀, γ s ≠ x :=
      (hγ_cont.continuousAt (x := t₀)).eventually_ne hx_ne.symm
    have h_ball_nhds : ∀ᶠ s in 𝓝 t₀, γ s ∈ Metric.ball x R' :=
      (hγ_cont.continuousAt (x := t₀)).preimage_mem_nhds (Metric.isOpen_ball.mem_nhds hγt₀_ball_x)
    have hd_c2 : ContDiffAt ℝ 2 (fun s ↦ dist x (γ s)) t₀ := by
      have hd_md : ContMDiffAt I 𝓘(ℝ) 2 (dist x) (γ t₀) :=
        (contMDiffAt_dist_of_mem_ball_ne hUx hγt₀_ball_x hx_ne.symm).of_le (by simp)
      have hγ_md : ContMDiffAt 𝓘(ℝ, ℝ) I 2 γ t₀ :=
        ((isGeodesicCurveOn_univ.mpr hγ).contMDiffOn t₀ (mem_univ t₀)).contMDiffAt Filter.univ_mem
      exact contMDiffAt_iff_contDiffAt.mp (hd_md.comp t₀ hγ_md)
    have hd_d1_ev : ∀ᶠ s in 𝓝 t₀, HasDerivAt (fun z ↦ dist x (γ z))
        (inner ℝ (mgradient I (dist x) (γ s)) (curveVelocity I γ s)) s := by
      filter_upwards [h_ball_nhds, h_ne_nhds] with s hs_ball hs_ne
      have hd_md : MDifferentiableAt I 𝓘(ℝ) (dist x) (γ s) :=
        (contMDiffAt_dist_of_mem_ball_ne hUx hs_ball hs_ne).mdifferentiableAt (by simp)
      have hγ_md : MDifferentiableAt 𝓘(ℝ, ℝ) I γ s :=
        ((isGeodesicCurveOn_univ.mpr hγ).mdifferentiableOn s (mem_univ s)).mdifferentiableAt
          Filter.univ_mem
      have hm := hasMFDerivAt_iff_hasFDerivAt.mp (hd_md.hasMFDerivAt.comp s hγ_md.hasMFDerivAt)
      refine hasDerivAt_iff_hasFDerivAt.mpr
        (hm.congr_fderiv (ContinuousLinearMap.ext fun (u : ℝ) ↦ ?_))
      change mvfderiv I (dist x) (γ s) ((mfderiv 𝓘(ℝ, ℝ) I γ s) u) =
        u • inner ℝ (mgradient I (dist x) (γ s)) (curveVelocity I γ s)
      rw [mfderiv_curve_apply, map_smul, inner_mgradient, smul_eq_mul]
    have hd_d1 : HasDerivAt (fun s ↦ dist x (γ s))
        (inner ℝ (mgradient I (dist x) (γ t₀)) (curveVelocity I γ t₀)) t₀ :=
      hd_d1_ev.self_of_nhds
    have hd_d2 : HasDerivAt (deriv (fun s ↦ dist x (γ s)))
        (hessian I (dist x) (γ t₀) (curveVelocity I γ t₀) (curveVelocity I γ t₀)) t₀ :=
      hasDerivAt_secondDeriv_comp_geodesic
        ((contMDiffAt_dist_of_mem_ball_ne hUx hγt₀_ball_x hx_ne.symm).of_le (by simp)) hγ
    have hu_pos : 0 < dist x (γ t₀) := dist_pos.mpr hx_ne
    have hρ_d1 : HasDerivAt ρ (derivWithin ρ (Ici 0) (dist x (γ t₀))) (dist x (γ t₀)) := by
      have hdiff := (hC3.differentiableOn (dist x (γ t₀)) hu_pos.le).differentiableAt
        (Ici_mem_nhds hu_pos)
      rw [derivWithin_Ici_eq_deriv hu_pos]
      exact hdiff.hasDerivAt
    have hρ_d2 : HasDerivAt (derivWithin ρ (Ici 0))
        (iteratedDerivWithin 2 ρ (Ici 0) (dist x (γ t₀))) (dist x (γ t₀)) := by
      have hdiff := (hC3.differentiableOn_derivWithin (dist x (γ t₀)) hu_pos.le).differentiableAt
        (Ici_mem_nhds hu_pos)
      rw [show iteratedDerivWithin 2 ρ (Ici 0) = derivWithin (derivWithin ρ (Ici 0)) (Ici 0) by
        rw [show (2 : ℕ) = 1 + 1 from rfl, iteratedDerivWithin_succ, iteratedDerivWithin_one],
        derivWithin_Ici_eq_deriv hu_pos]
      exact hdiff.hasDerivAt
    have hev_d1 : deriv (fun s ↦ ρ (dist x (γ s))) =ᶠ[𝓝 t₀]
        fun s ↦ derivWithin ρ (Ici 0) (dist x (γ s)) * deriv (fun z ↦ dist x (γ z)) s := by
      filter_upwards [hd_d1_ev, h_ne_nhds] with s hs_d1 hs_ne
      have hs_pos : 0 < dist x (γ s) := dist_pos.mpr hs_ne.symm
      have hρs : HasDerivAt ρ (derivWithin ρ (Ici 0) (dist x (γ s))) (dist x (γ s)) := by
        have hdiff := (hC3.differentiableOn (dist x (γ s)) hs_pos.le).differentiableAt
          (Ici_mem_nhds hs_pos)
        rw [derivWithin_Ici_eq_deriv hs_pos]
        exact hdiff.hasDerivAt
      exact (hρs.comp s hs_d1).deriv.trans (by rw [hs_d1.deriv])
    have hd2 : HasDerivAt (deriv (fun s ↦ ρ (dist x (γ s))))
        (iteratedDerivWithin 2 ρ (Ici 0) (dist x (γ t₀)) *
            inner ℝ (mgradient I (dist x) (γ t₀)) (curveVelocity I γ t₀) ^ 2 +
          derivWithin ρ (Ici 0) (dist x (γ t₀)) *
            hessian I (dist x) (γ t₀) (curveVelocity I γ t₀) (curveVelocity I γ t₀)) t₀ := by
      have h1 := (hρ_d2.comp t₀ hd_d1).mul hd_d2
      refine (h1.congr_of_eventuallyEq hev_d1).congr_deriv ?_
      dsimp only [Function.comp_def]; rw [hd_d1.deriv]; ring
    exact ⟨hρ_d1.comp t₀ hd_d1, hd2.deriv⟩

private theorem exists_ball_strict_superset_support_of_isSupportedInBall [ProperSpace M]
    [MeasurableSpace M] {μ : Measure M} [IsProbabilityMeasure μ] {p₀ : M} {r : ℝ}
    (hr : 0 < r) (hsupp : μ.support ⊆ Metric.ball p₀ r) :
    ∃ r_supp : ℝ, 0 < r_supp ∧ r_supp < r ∧ μ.support ⊆ Metric.ball p₀ r_supp := by
  have h_comp : IsCompact μ.support :=
    (isCompact_closedBall p₀ r).of_isClosed_subset Measure.isClosed_support
      (hsupp.trans Metric.ball_subset_closedBall)
  have h_ne : μ.support.Nonempty := by
    by_contra hemp
    rw [not_nonempty_iff_eq_empty] at hemp
    have h1 : μ univ = 0 := by
      have h2 := μ.measure_compl_support
      rwa [hemp, compl_empty] at h2
    simp at h1
  obtain ⟨x_max, hx_max_mem, hx_max⟩ :=
    h_comp.exists_isMaxOn h_ne (continuous_const.dist continuous_id).continuousOn
  have hx_lt : dist p₀ x_max < r := by
    simpa only [dist_comm] using Metric.mem_ball.mp (hsupp hx_max_mem)
  refine ⟨(dist p₀ x_max + r) / 2, by linarith [dist_nonneg (x := p₀) (y := x_max)],
    by linarith, fun x hx ↦ ?_⟩
  rw [Metric.mem_ball, dist_comm]
  have hle : dist p₀ x ≤ dist p₀ x_max := hx_max hx
  linarith

omit [FiniteDimensional ℝ E] [IsManifold I ∞ M] [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)] in
private theorem curveVelocity_congr_time {γ : ℝ → M} {a b : ℝ} (h : a = b) :
    curveVelocity I γ a = curveVelocity I γ b := by
  subst h; rfl

private theorem secondDeriv_loss_dist_comp_geodesic_lower_bound [CompleteSpace M]
    [IsRiemannianManifold I M] [I.Boundaryless] {Δ r : ℝ}
    (hΔ : IsSectionalCurvatureLe I M Δ) (hΔ_pos : 0 < Δ) (hr_pos : 0 < r)
    (hr_inj : ENNReal.ofReal (2 * r) ≤ injectivityRadius I M)
    (hr_curv : r ≤ Real.pi / (2 * Real.sqrt Δ))
    {ρ : ℝ → ℝ} (hC1 : IsLossC1 ρ) (hC3 : IsLossC3 ρ)
    {p₀ q₀ x : M} (hx : x ∈ Metric.ball p₀ r) (hq₀ : q₀ ∈ Metric.ball p₀ r) (hxq : x ≠ q₀)
    {u' : TangentSpace I q₀} (hu'_norm : ‖u'‖ = 1) :
    curvatureCotangent Δ (dist x q₀) * derivWithin ρ (Ici 0) (dist x q₀) ≤
      deriv (deriv (fun t : ℝ ↦ ρ (dist x (riemannianExp I M q₀ (t • u'))))) 0 ∧
    (q₀ = p₀ →
      0 < deriv (deriv (fun t : ℝ ↦ ρ (dist x (riemannianExp I M q₀ (t • u'))))) 0) := by
  let γ : ℝ → M := fun t ↦ riemannianExp I M q₀ (t • u')
  have hγ : IsGeodesicCurve I γ := isGeodesicCurve_riemannianExp_smul q₀ u'
  have hspeed : ‖curveVelocity I γ 0‖ = 1 :=
    (norm_curveVelocity_riemannianExp_smul_zero q₀ u').trans hu'_norm
  have hγ0 : γ 0 = q₀ := by simp [γ]
  have hd2_eq := ((deriv_and_secondDeriv_loss_dist_comp_geodesic hr_pos hr_inj hC1 hC3 hx hγ
    hspeed (hγ0 ▸ hq₀)).2 (by rwa [hγ0])).2
  rw [hγ0, curveVelocity_riemannianExp_smul_zero q₀ u'] at hd2_eq
  set d : ℝ := dist x q₀
  set c : ℝ := inner ℝ (mgradient I (dist x) q₀) u'
  have hd_pos : 0 < d := dist_pos.mpr hxq
  have hx_lt : dist p₀ x < r := by simpa only [dist_comm] using Metric.mem_ball.mp hx
  have hq_lt : dist p₀ q₀ < r := by simpa only [dist_comm] using Metric.mem_ball.mp hq₀
  have hd_lt_2r : d < 2 * r :=
    (dist_triangle x p₀ q₀).trans_lt (by rw [dist_comm x p₀]; linarith)
  set R_x : ℝ := (d + 2 * r) / 2
  have hRx_pos : 0 < R_x := by dsimp [R_x]; linarith
  have hRx_lt : R_x < 2 * r := by dsimp [R_x]; linarith
  have hRx_inj : ENNReal.ofReal R_x < injectivityRadius I M :=
    ((ENNReal.ofReal_lt_ofReal_iff (mul_pos zero_lt_two hr_pos)).mpr hRx_lt).trans_le hr_inj
  have hUx : IsNormalDomain I M x (Metric.ball 0 R_x) :=
    isNormalDomain_ball_of_lt_inj hRx_pos hRx_inj x
  have hq₀_Rx : q₀ ∈ Metric.ball x R_x := by
    rw [Metric.mem_ball, dist_comm]; dsimp [R_x]; linarith
  have hω : 0 < Real.sqrt Δ := Real.sqrt_pos.mpr hΔ_pos
  have h2r_curv : 2 * r ≤ Real.pi / Real.sqrt Δ := by
    rw [le_div_iff₀' (mul_pos zero_lt_two hω)] at hr_curv
    rw [le_div_iff₀' hω]; linarith
  have hωd_lt : Real.sqrt Δ * d < Real.pi := by
    rw [le_div_iff₀' hω] at h2r_curv
    have h2 := mul_lt_mul_of_pos_left hd_lt_2r hω
    linarith
  have hdom : 0 < Δ → dist x q₀ < Real.pi / Real.sqrt Δ := fun _ ↦
    (lt_div_iff₀' hω).mpr hωd_lt
  have hhess := hessian_dist_ge_curvatureCotangent_sub_sq hUx hq₀_Rx hxq.symm hdom
    (fun t _ w_t hli ↦ hΔ _ w_t _ hli) u'
  rw [hu'_norm, one_pow] at hhess
  have hρ'_pos : 0 < derivWithin ρ (Ici 0) d := hC3.derivWithin_pos hd_pos
  have hρ''_pos : 0 < iteratedDerivWithin 2 ρ (Ici 0) d := hC3.secondDeriv_pos hd_pos
  have h_quad_le : iteratedDerivWithin 2 ρ (Ici 0) d * c ^ 2 +
      derivWithin ρ (Ici 0) d * curvatureCotangent Δ d * (1 - c ^ 2) ≤
      deriv (deriv (fun t ↦ ρ (dist x (γ t)))) 0 := by
    rw [hd2_eq]
    nlinarith [mul_le_mul_of_nonneg_left hhess hρ'_pos.le]
  have hcot_le_ρ'' : curvatureCotangent Δ d * derivWithin ρ (Ici 0) d ≤
      iteratedDerivWithin 2 ρ (Ici 0) d := by
    rw [curvatureCotangent_of_pos hΔ_pos]
    by_cases hcot_nn : 0 ≤ Real.cot (Real.sqrt Δ * d)
    · have h1 : Real.sqrt Δ * d * Real.cot (Real.sqrt Δ * d) ≤ 1 :=
        sqrt_mul_cot_le_one (mul_pos hω hd_pos) hωd_lt
      have h2 := hC3.derivWithin_le_mul_iteratedDerivWithin hd_pos.le
      have hsc_nn : 0 ≤ Real.sqrt Δ * Real.cot (Real.sqrt Δ * d) := mul_nonneg hω.le hcot_nn
      calc Real.sqrt Δ * Real.cot (Real.sqrt Δ * d) * derivWithin ρ (Ici 0) d
          ≤ Real.sqrt Δ * Real.cot (Real.sqrt Δ * d) *
              (d * iteratedDerivWithin 2 ρ (Ici 0) d) := mul_le_mul_of_nonneg_left h2 hsc_nn
        _ = iteratedDerivWithin 2 ρ (Ici 0) d *
              (Real.sqrt Δ * d * Real.cot (Real.sqrt Δ * d)) := by ring
        _ ≤ iteratedDerivWithin 2 ρ (Ici 0) d * 1 :=
              mul_le_mul_of_nonneg_left h1 hρ''_pos.le
        _ = iteratedDerivWithin 2 ρ (Ici 0) d := mul_one _
    · push Not at hcot_nn
      exact (mul_nonpos_of_nonpos_of_nonneg
        (mul_nonpos_of_nonneg_of_nonpos hω.le hcot_nn.le) hρ'_pos.le).trans hρ''_pos.le
  have h_alg : curvatureCotangent Δ d * derivWithin ρ (Ici 0) d ≤
      iteratedDerivWithin 2 ρ (Ici 0) d * c ^ 2 +
        derivWithin ρ (Ici 0) d * curvatureCotangent Δ d * (1 - c ^ 2) := by
    have hc_sq_nn : 0 ≤ c ^ 2 := sq_nonneg c
    have h_diff_eq :
        iteratedDerivWithin 2 ρ (Ici 0) d * c ^ 2 +
          derivWithin ρ (Ici 0) d * curvatureCotangent Δ d * (1 - c ^ 2) -
        curvatureCotangent Δ d * derivWithin ρ (Ici 0) d =
        (iteratedDerivWithin 2 ρ (Ici 0) d -
          curvatureCotangent Δ d * derivWithin ρ (Ici 0) d) * c ^ 2 := by ring
    nlinarith [mul_nonneg (sub_nonneg.mpr hcot_le_ρ'') hc_sq_nn]
  have h_main : curvatureCotangent Δ d * derivWithin ρ (Ici 0) d ≤
      deriv (deriv (fun t ↦ ρ (dist x (γ t)))) 0 :=
    h_alg.trans h_quad_le
  refine ⟨h_main, fun hq₀_eq ↦ ?_⟩
  have hd_lt : d < Real.pi / (2 * Real.sqrt Δ) := by
    dsimp only [d]; rw [hq₀_eq, dist_comm]; exact hx_lt.trans_le hr_curv
  have hωd_half : Real.sqrt Δ * d < Real.pi / 2 := by
    rw [lt_div_iff₀' (mul_pos zero_lt_two hω)] at hd_lt; linarith
  have hcot_pos : 0 < curvatureCotangent Δ d := by
    rw [curvatureCotangent_of_pos hΔ_pos, Real.cot_eq_cos_div_sin]
    exact mul_pos hω (div_pos
      (Real.cos_pos_of_mem_Ioo ⟨by nlinarith, hωd_half⟩)
      (Real.sin_pos_of_pos_of_lt_pi (mul_pos hω hd_pos) hωd_lt))
  exact (mul_pos hcot_pos hρ'_pos).trans_le h_main

end SphericalCalculusAndCriticalPoints

section UniquenessTheorems

variable
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]

omit [FiniteDimensional ℝ E] [IsManifold I ∞ M]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)] in
private theorem unique_populationMEstimator_of_dirac
    [MeasurableSpace M] [OpensMeasurableSpace M]
    {ρ : ℝ → ℝ} (hC1 : IsLossC1 ρ) (hC3 : IsLossC3 ρ) {μ : Measure M} [IsProbabilityMeasure μ]
    (hA1 : IsIntegrableLoss ρ μ) {q : M} (hq : μ {q} = 1) :
    ∃! m : M, m ∈ populationMEstimatorSet ρ μ := by
  have hae_q : ∀ᵐ x ∂μ, x = q := by
    rw [ae_iff]
    have h_compl : μ ({q}ᶜ) = 0 := by
      have h1 := prob_compl_eq_zero_iff (by simp : MeasurableSet ({q} : Set M)) |>.mpr hq
      exact h1
    simpa [Set.compl_def] using h_compl
  have h_obj_eq : ∀ m : M, ∫ x, ρ (dist x m) ∂μ = ρ (dist q m) := fun m ↦ by
    have hae : (fun x : M ↦ ρ (dist x m)) =ᵐ[μ] fun _ ↦ ρ (dist q m) :=
      hae_q.mono fun x hx ↦ by rw [hx]
    rw [integral_congr_ae hae, integral_const, smul_eq_mul, Measure.real, measure_univ,
      ENNReal.toReal_one, one_mul]
  have h_strict : ∀ {t : ℝ}, 0 < t → 0 < ρ t := fun {t} ht ↦ by
    have hmono := hC3.toIsLossC2.strictMonoOn hC1
    simpa only [hC1.map_zero] using hmono (mem_Ici.mpr (le_refl (0 : ℝ))) (mem_Ici.mpr ht.le) ht
  refine ⟨q, ?_, fun m hm ↦ ?_⟩
  · dsimp only
    rw [mem_populationMEstimatorSet_iff_integral_le hC1 hA1]
    intro m
    rw [h_obj_eq q, h_obj_eq m, dist_self, hC1.map_zero]
    rcases (dist_nonneg (x := q) (y := m)).eq_or_lt with h0 | hpos
    · rw [← h0, hC1.map_zero]
    · exact (h_strict hpos).le
  · by_contra hne
    have hle := (mem_populationMEstimatorSet_iff_integral_le hC1 hA1).mp hm q
    rw [h_obj_eq m, h_obj_eq q, dist_self, hC1.map_zero] at hle
    exact (h_strict (dist_pos.mpr (Ne.symm hne))).not_ge hle

private theorem bdry_radial_fderiv_pos_of_normalCoords [CompleteSpace M]
    [IsRiemannianManifold I M] [I.Boundaryless] [MeasurableSpace M]
    {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {Δ r r_star R_star : ℝ} (hΔ : IsSectionalCurvatureLe I M Δ) (hr_pos : 0 < r)
    (hr_inj : ENNReal.ofReal (2 * r) ≤ injectivityRadius I M)
    (hr_curv : Δ ≤ 0 → True) (hr_curv_pos : 0 < Δ → r ≤ Real.pi / (2 * Real.sqrt Δ))
    (hr_star_pos : 0 < r_star) (hr_star_lt_R : r_star < R_star) (hR_star_lt : R_star < r)
    {p₀ : M} (hUp₀ : IsNormalDomain I M p₀ (Metric.ball 0 R_star))
    {ρ : ℝ → ℝ} (hC1 : IsLossC1 ρ) (hC3 : IsLossC3 ρ) {μ : Measure M} [IsProbabilityMeasure μ]
    (hae_ball_star : ∀ᵐ x ∂μ, x ∈ Metric.ball p₀ r_star)
    (e₀ : TangentSpace I p₀ ≃ₗᵢ[ℝ] V)
    (hf_d1 : ∀ w ∈ Metric.ball (0 : V) R_star,
      fderiv ℝ (fun z : V ↦ ∫ x, ρ (dist x (riemannianExp I M p₀ (e₀.symm z))) ∂μ) w =
        ∫ x, fderiv ℝ (fun z : V ↦ ρ (dist x (riemannianExp I M p₀ (e₀.symm z)))) w ∂μ)
    (hF'_int : ∀ w ∈ Metric.ball (0 : V) R_star,
      Integrable (fun x ↦ fderiv ℝ (fun z : V ↦ ρ (dist x (riemannianExp I M p₀ (e₀.symm z)))) w)
        μ)
    (hF_c2_x : ∀ x ∈ Metric.closedBall p₀ r,
      ContDiffOn ℝ 2 (fun z : V ↦ ρ (dist x (riemannianExp I M p₀ (e₀.symm z))))
        (Metric.ball 0 R_star))
    {v : V} (hv : v ∈ Metric.sphere (0 : V) r_star) :
    0 < fderiv ℝ (fun w : V ↦ ∫ x, ρ (dist x (riemannianExp I M p₀ (e₀.symm w))) ∂μ) v v := by
  let _ := hr_curv
  let f : V → ℝ := fun w ↦ ∫ x, ρ (dist x (riemannianExp I M p₀ (e₀.symm w))) ∂μ
  have hv_norm : ‖v‖ = r_star := by simpa only [dist_zero_right] using Metric.mem_sphere.mp hv
  have hv_ball : v ∈ Metric.ball (0 : V) R_star := by
    rw [Metric.mem_ball, dist_zero_right, hv_norm]; exact hr_star_lt_R
  let v_T : TangentSpace I p₀ := e₀.symm v
  have hvT_norm : ‖v_T‖ = r_star := (e₀.symm.norm_map v).trans hv_norm
  have hvT_ball : v_T ∈ Metric.ball (0 : TangentSpace I p₀) R_star := by
    rw [Metric.mem_ball, dist_zero_right, hvT_norm]; exact hr_star_lt_R
  let u_V : V := r_star⁻¹ • v
  let u_T : TangentSpace I p₀ := r_star⁻¹ • v_T
  have huT_symm : e₀.symm u_V = u_T := map_smul e₀.symm r_star⁻¹ v
  have huT_norm : ‖u_T‖ = 1 := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hr_star_pos), hvT_norm,
      inv_mul_cancel₀ hr_star_pos.ne']
  let γ : ℝ → M := fun s ↦ riemannianExp I M p₀ (s • u_T)
  have hγ : IsGeodesicCurve I γ := isGeodesicCurve_riemannianExp_smul p₀ u_T
  have hspeed : ‖curveVelocity I γ 0‖ = 1 :=
    (norm_curveVelocity_riemannianExp_smul_zero p₀ u_T).trans huT_norm
  have hγ_star : γ r_star = riemannianExp I M p₀ v_T := by
    dsimp [γ, u_T]; rw [smul_smul, mul_inv_cancel₀ hr_star_pos.ne', one_smul]
  set m₀ : M := γ r_star
  have hm₀_sphere : m₀ ∈ Metric.sphere p₀ r_star := by
    rw [Metric.mem_sphere, dist_comm, hγ_star,
      hUp₀.dist_riemannianExp_eq_of_mem_ball Subset.rfl hvT_ball, hvT_norm]
  have hγ_ball_r : γ r_star ∈ Metric.ball p₀ r := by
    change m₀ ∈ Metric.ball p₀ r
    rw [Metric.mem_ball, dist_comm, hγ_star,
      hUp₀.dist_riemannianExp_eq_of_mem_ball Subset.rfl hvT_ball, hvT_norm]
    linarith
  let F_x : M → V → ℝ := fun x w ↦ ρ (dist x (riemannianExp I M p₀ (e₀.symm w)))
  have h_fderiv_x_eq : ∀ x ∈ Metric.closedBall p₀ r,
      fderiv ℝ (F_x x) v u_V = deriv (fun s ↦ ρ (dist x (γ s))) r_star := by
    intro x hx
    have hFx_at : HasFDerivAt (F_x x) (fderiv ℝ (F_x x) v) v :=
      (((hF_c2_x x hx v hv_ball).differentiableWithinAt (by simp)).differentiableAt
        (Metric.isOpen_ball.mem_nhds hv_ball)).hasFDerivAt
    have h_eq_v : r_star • u_V = v := by
      dsimp [u_V]; rw [smul_smul, mul_inv_cancel₀ hr_star_pos.ne', one_smul]
    rw [← h_eq_v] at hFx_at
    have h_smul : HasDerivAt (fun s : ℝ ↦ s • u_V) u_V r_star := by
      simpa only [one_smul] using (hasDerivAt_id' r_star).smul_const u_V
    have h_comp := hFx_at.comp_hasDerivAt r_star h_smul
    have h_fn_eq : F_x x ∘ (fun s : ℝ ↦ s • u_V) = fun s : ℝ ↦ ρ (dist x (γ s)) := by
      ext s; simp only [Function.comp_apply, F_x, γ, map_smul, huT_symm]
    rw [h_fn_eq] at h_comp
    rw [h_eq_v] at h_comp
    exact h_comp.deriv.symm
  have h_pos_ball : ∀ x ∈ Metric.ball p₀ r_star, 0 < fderiv ℝ (F_x x) v u_V := by
    intro x hx
    have hx_ne : x ≠ m₀ := by
      intro heq; subst heq
      have h1 : dist p₀ m₀ < r_star := by simpa only [dist_comm] using Metric.mem_ball.mp hx
      have h2 : dist p₀ m₀ = r_star := by
        simpa only [dist_comm] using Metric.mem_sphere.mp hm₀_sphere
      linarith
    have hx_r : x ∈ Metric.ball p₀ r :=
      Metric.ball_subset_ball (hr_star_lt_R.trans hR_star_lt).le hx
    rw [h_fderiv_x_eq x (Metric.ball_subset_closedBall hx_r)]
    have hd1 := ((deriv_and_secondDeriv_loss_dist_comp_geodesic hr_pos hr_inj hC1 hC3 hx_r hγ
      hspeed hγ_ball_r).2 hx_ne).1
    rw [hd1.deriv]
    refine mul_pos (hC3.derivWithin_pos (dist_pos.mpr hx_ne)) ?_
    let γ_rev : ℝ → M := fun t ↦ γ (r_star - t)
    have hγ_rev : IsGeodesicCurve I γ_rev := isGeodesicCurve_reverse hγ r_star
    have hrev_speed : ‖curveVelocity I γ_rev 0‖ = 1 := by
      rw [show curveVelocity I γ_rev 0 = -curveVelocity I γ (r_star - 0) from
        isGeodesicCurve_reverse_vel hγ r_star 0, norm_neg,
        ← hγ.norm_curveVelocity_eq 0 (r_star - 0), hspeed]
    have hrev0 : γ_rev 0 = m₀ := by simp [γ_rev, m₀]
    have hrev_star : γ_rev r_star = p₀ := by simp [γ_rev, γ]
    have h_neg := inner_mgradient_dist_curveVelocity_neg_at_sphere hΔ hr_star_pos
      (((ENNReal.ofReal_lt_ofReal_iff (mul_pos zero_lt_two hr_pos)).mpr (by linarith)).trans_le
        hr_inj).le
      (fun hΔ_pos ↦ (by linarith [hr_curv_pos hΔ_pos] : r_star ≤ Real.pi / (2 * Real.sqrt Δ)))
      hm₀_sphere hx hγ_rev hrev_speed hrev0 hrev_star
    have h_vel_rev : curveVelocity I γ_rev 0 = -curveVelocity I γ r_star :=
      (isGeodesicCurve_reverse_vel hγ r_star 0).trans
        (congrArg Neg.neg (curveVelocity_congr_time (I := I) (sub_zero r_star)))
    rw [h_vel_rev, inner_neg_right, neg_lt_zero] at h_neg
    exact h_neg
  have h_int_u : Integrable (fun x ↦ fderiv ℝ (F_x x) v u_V) μ :=
    (ContinuousLinearMap.apply ℝ ℝ u_V).integrable_comp (hF'_int v hv_ball)
  have h_int_pos : 0 < ∫ x, fderiv ℝ (F_x x) v u_V ∂μ := by
    rw [integral_pos_iff_support_of_nonneg_ae
      (hae_ball_star.mono fun x hx ↦ (h_pos_ball x hx).le) h_int_u]
    have h_sub : Metric.ball p₀ r_star ⊆ Function.support (fun x ↦ fderiv ℝ (F_x x) v u_V) :=
      fun x hx ↦ Function.mem_support.mpr (h_pos_ball x hx).ne'
    have h_ball_pos : 0 < μ (Metric.ball p₀ r_star) := by
      have h1 : μ (Metric.ball p₀ r_star) = 1 := by
        rw [← measure_univ (μ := μ)]
        exact measure_congr (ae_iff.mp (by simpa using hae_ball_star))
      rw [h1]; exact zero_lt_one
    exact h_ball_pos.trans_le (measure_mono h_sub)
  have h_app : ∫ x, fderiv ℝ (F_x x) v u_V ∂μ = fderiv ℝ f v u_V := by
    have ha := ContinuousLinearMap.integral_apply (hF'_int v hv_ball) u_V
    dsimp only [F_x, f] at ha ⊢
    rw [← hf_d1 v hv_ball] at ha
    exact ha.symm
  rw [h_app, show u_V = r_star⁻¹ • v from rfl, map_smul, smul_eq_mul] at h_int_pos
  exact (mul_pos_iff_of_pos_left (inv_pos.mpr hr_star_pos)).mp h_int_pos

private theorem hessian_pos_at_criticalPoint_of_normalCoords [CompleteSpace M]
    [IsRiemannianManifold I M] [I.Boundaryless] [MeasurableSpace M]
    {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {Δ r r_star R_star : ℝ} (hΔ : IsSectionalCurvatureLe I M Δ) (hΔ_pos : 0 < Δ)
    (hr_pos : 0 < r) (hr_inj : ENNReal.ofReal (2 * r) ≤ injectivityRadius I M)
    (hr_curv : r ≤ Real.pi / (2 * Real.sqrt Δ))
    (hr_star_pos : 0 < r_star) (hr_star_lt_R : r_star < R_star) (hR_star_lt : R_star < r)
    {p₀ : M} (hUp₀ : IsNormalDomain I M p₀ (Metric.ball 0 R_star))
    {ρ : ℝ → ℝ} (hC1 : IsLossC1 ρ) (hC3 : IsLossC3 ρ) {μ : Measure M} [IsProbabilityMeasure μ]
    (h_dirac : ∀ q : M, μ {q} ≠ 1)
    (hae_ball_star : ∀ᵐ x ∂μ, x ∈ Metric.ball p₀ r_star)
    (e₀ : TangentSpace I p₀ ≃ₗᵢ[ℝ] V)
    (hf_d1 : ∀ w ∈ Metric.ball (0 : V) R_star,
      fderiv ℝ (fun z : V ↦ ∫ x, ρ (dist x (riemannianExp I M p₀ (e₀.symm z))) ∂μ) w =
        ∫ x, fderiv ℝ (fun z : V ↦ ρ (dist x (riemannianExp I M p₀ (e₀.symm z)))) w ∂μ)
    (hf_d2 : ∀ w ∈ Metric.ball (0 : V) R_star,
      fderiv ℝ (fderiv ℝ (fun z : V ↦ ∫ x, ρ (dist x (riemannianExp I M p₀ (e₀.symm z))) ∂μ)) w =
        ∫ x, fderiv ℝ (fderiv ℝ (fun z : V ↦ ρ (dist x (riemannianExp I M p₀ (e₀.symm z))))) w
          ∂μ)
    (hF'_int : ∀ w ∈ Metric.ball (0 : V) R_star,
      Integrable (fun x ↦ fderiv ℝ (fun z : V ↦ ρ (dist x (riemannianExp I M p₀ (e₀.symm z)))) w)
        μ)
    (hF''_int : ∀ w ∈ Metric.ball (0 : V) R_star,
      Integrable
        (fun x ↦ fderiv ℝ (fderiv ℝ (fun z : V ↦ ρ (dist x (riemannianExp I M p₀ (e₀.symm z))))) w)
        μ)
    (hF_c2_x : ∀ x ∈ Metric.closedBall p₀ r,
      ContDiffOn ℝ 2 (fun z : V ↦ ρ (dist x (riemannianExp I M p₀ (e₀.symm z))))
        (Metric.ball 0 R_star))
    {v : V} (hv : v ∈ Metric.ball (0 : V) r_star)
    (hfv : fderiv ℝ (fun w : V ↦ ∫ x, ρ (dist x (riemannianExp I M p₀ (e₀.symm w))) ∂μ) v = 0)
    {w : V} (hw : w ≠ 0) :
    0 < fderiv ℝ (fderiv ℝ
      (fun z : V ↦ ∫ x, ρ (dist x (riemannianExp I M p₀ (e₀.symm z))) ∂μ)) v w w := by
  let f : V → ℝ := fun z ↦ ∫ x, ρ (dist x (riemannianExp I M p₀ (e₀.symm z))) ∂μ
  have hv_R : v ∈ Metric.ball (0 : V) R_star := Metric.ball_subset_ball hr_star_lt_R.le hv
  let v_T : TangentSpace I p₀ := e₀.symm v
  let w_T : TangentSpace I p₀ := e₀.symm w
  have hvT_star : ‖v_T‖ < r_star := by
    rw [show ‖v_T‖ = ‖v‖ from e₀.symm.norm_map v]
    simpa only [dist_zero_right] using Metric.mem_ball.mp hv
  have hvT_R : v_T ∈ Metric.ball (0 : TangentSpace I p₀) R_star := by
    rw [Metric.mem_ball, dist_zero_right]; exact hvT_star.trans hr_star_lt_R
  have hwT_ne : w_T ≠ 0 := fun h ↦ hw (e₀.symm.injective (by simpa only [map_zero] using h))
  set q₀ : M := riemannianExp I M p₀ v_T
  have hq₀_lt_star : dist p₀ q₀ < r_star := by
    rw [show q₀ = riemannianExp I M p₀ v_T from rfl,
      hUp₀.dist_riemannianExp_eq_of_mem_ball Subset.rfl hvT_R]
    exact hvT_star
  have hq₀_ball_star : q₀ ∈ Metric.ball p₀ r_star := by
    rw [Metric.mem_ball, dist_comm]; exact hq₀_lt_star
  have hq₀_ball_r : q₀ ∈ Metric.ball p₀ r :=
    Metric.ball_subset_ball (hr_star_lt_R.trans hR_star_lt).le hq₀_ball_star
  let w' : TangentSpace I q₀ :=
    mfderiv 𝓘(ℝ, TangentSpace I p₀) I (riemannianExp I M p₀) v_T w_T
  have hw'_ne : w' ≠ 0 := by
    intro h0
    exact hwT_ne (hUp₀.injective_mfderiv_riemannianExp hvT_R (h0.trans (map_zero _).symm))
  set a : ℝ := ‖w'‖⁻¹
  have ha_pos : 0 < a := inv_pos.mpr (norm_pos_iff.mpr hw'_ne)
  let u' : TangentSpace I q₀ := a • w'
  have hu'_norm : ‖u'‖ = 1 := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos ha_pos,
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr hw'_ne)]
  let γ : ℝ → M := fun t ↦ riemannianExp I M q₀ (t • u')
  have hγ : IsGeodesicCurve I γ := isGeodesicCurve_riemannianExp_smul q₀ u'
  have hspeed : ‖curveVelocity I γ 0‖ = 1 :=
    (norm_curveVelocity_riemannianExp_smul_zero q₀ u').trans hu'_norm
  have hγ0 : γ 0 = q₀ := by simp [γ]
  let η_T : ℝ → TangentSpace I p₀ := fun t ↦ riemannianLog I M p₀ (Metric.ball 0 R_star) (γ t)
  let η : ℝ → V := fun t ↦ e₀ (η_T t)
  have hη0 : η 0 = v := by
    simp only [η, η_T, hγ0, q₀, v_T, hUp₀.riemannianLog_riemannianExp hvT_R, e₀.apply_symm_apply]
  have hγ_md : ContMDiffAt 𝓘(ℝ, ℝ) I 2 γ 0 :=
    ((isGeodesicCurveOn_univ.mpr hγ).contMDiffOn 0 (mem_univ 0)).contMDiffAt Filter.univ_mem
  have hlog_md : ContMDiffAt I 𝓘(ℝ, TangentSpace I p₀) 2
      (riemannianLog I M p₀ (Metric.ball 0 R_star)) q₀ :=
    (hUp₀.contMDiffOn_riemannianLog.contMDiffAt
      (hUp₀.isOpen_image.mem_nhds ⟨v_T, hvT_R, rfl⟩)).of_le (by simp)
  have hη_T_c2 : ContDiffAt ℝ 2 η_T 0 :=
    contMDiffAt_iff_contDiffAt.mp (hlog_md.comp_of_eq hγ_md hγ0)
  have hη_c2 : ContDiffAt ℝ 2 η 0 :=
    (e₀.toContinuousLinearEquiv.toContinuousLinearMap.contDiff (n := 2)).contDiffAt.comp 0 hη_T_c2
  have hη_deriv0 : deriv η 0 = a • w := by
    have hlog_diff := (hUp₀.mdifferentiableAt_riemannianLog ⟨v_T, hvT_R, rfl⟩).hasMFDerivAt
    have hγ_exp : γ 0 = riemannianExp I M p₀ v_T := hγ0
    have hlog_at : HasMFDerivAt I 𝓘(ℝ, TangentSpace I p₀)
        (riemannianLog I M p₀ (Metric.ball 0 R_star)) (γ 0)
        (mfderiv I 𝓘(ℝ, TangentSpace I p₀) (riemannianLog I M p₀ (Metric.ball 0 R_star)) (γ 0)) :=
      hγ_exp.symm ▸ hlog_diff
    have h_comp := hasMFDerivAt_iff_hasFDerivAt.mp
      (hlog_at.comp 0 (hγ_md.mdifferentiableAt (by simp)).hasMFDerivAt)
    have h_T_has : HasDerivAt η_T (deriv η_T 0) 0 :=
      (hη_T_c2.differentiableAt (by simp)).hasDerivAt
    have h_eq_fderiv :
        ContinuousLinearMap.toSpanSingleton ℝ (deriv η_T 0) =
          (mfderiv I 𝓘(ℝ, TangentSpace I p₀)
            (riemannianLog I M p₀ (Metric.ball 0 R_star)) (γ 0)).comp
            (mfderiv 𝓘(ℝ, ℝ) I γ 0) :=
      h_T_has.hasFDerivAt.unique h_comp
    have h_T_deriv : deriv η_T 0 = a • w_T := by
      have h_eq1 := congrArg (fun L ↦ L (1 : ℝ)) h_eq_fderiv
      simp only [ContinuousLinearMap.toSpanSingleton_apply, one_smul] at h_eq1
      rw [h_eq1]
      change mfderiv I 𝓘(ℝ, TangentSpace I p₀)
          (riemannianLog I M p₀ (Metric.ball 0 R_star)) (γ 0)
          ((mfderiv 𝓘(ℝ, ℝ) I γ 0) (1 : ℝ)) = a • w_T
      rw [mfderiv_curve_apply, one_smul]
      have hvel0 : curveVelocity I γ 0 = u' := curveVelocity_riemannianExp_smul_zero q₀ u'
      have h_eq : γ 0 = riemannianExp I M p₀ v_T := hγ0
      revert hvel0
      generalize γ 0 = y at h_eq ⊢
      subst h_eq
      intro hvel0
      rw [hvel0]
      dsimp only [u', w']
      rw [map_smul]
      congr 1
      exact congrArg (fun L ↦ L w_T) (hUp₀.mfderiv_riemannianLog_comp_mfderiv_riemannianExp hvT_R)
    have h_V_has :=
      (e₀.toContinuousLinearEquiv.toContinuousLinearMap.hasFDerivAt).comp_hasDerivAt 0 h_T_has
    have h_V_deriv : deriv η 0 = e₀ (deriv η_T 0) := h_V_has.deriv
    rw [h_V_deriv, h_T_deriv, map_smul, e₀.apply_symm_apply]
  let g : M → V → ℝ := fun x z ↦ ρ (dist x (riemannianExp I M p₀ (e₀.symm z)))
  have hev_img : ∀ᶠ t : ℝ in 𝓝 0, γ t ∈ riemannianExp I M p₀ '' Metric.ball 0 R_star :=
    hγ_md.continuousAt.preimage_mem_nhds (hUp₀.isOpen_image.mem_nhds ⟨v_T, hvT_R, hγ0.symm⟩)
  have h_sec_eq : ∀ x ∈ Metric.closedBall p₀ r,
      deriv (deriv (fun t ↦ ρ (dist x (γ t)))) 0 =
        fderiv ℝ (fderiv ℝ (g x)) v (a • w) (a • w) +
          fderiv ℝ (g x) v (deriv (deriv η) 0) := by
    intro x hx
    have hev_x : (fun t ↦ ρ (dist x (γ t))) =ᶠ[𝓝 0] (g x ∘ η) := by
      filter_upwards [hev_img] with t ht
      simp only [Function.comp_def, g, η, η_T, e₀.symm_apply_apply,
        riemannianExp_riemannianLog ht]
    rw [hev_x.deriv.deriv.eq_of_nhds]
    have hg_at : ContDiffAt ℝ 2 (g x) (η 0) := by
      rw [hη0]
      exact (hF_c2_x x hx).contDiffAt (Metric.isOpen_ball.mem_nhds hv_R)
    have hs := secondDeriv_comp_eq hg_at hη_c2
    rwa [hη0, hη_deriv0] at hs
  have h_int_d2 : Integrable (fun x ↦ fderiv ℝ (fderiv ℝ (g x)) v (a • w) (a • w)) μ :=
    ((ContinuousLinearMap.apply ℝ ℝ (a • w)).comp
      (ContinuousLinearMap.apply ℝ (V →L[ℝ] ℝ) (a • w))).integrable_comp (hF''_int v hv_R)
  have h_int_d1 : Integrable (fun x ↦ fderiv ℝ (g x) v (deriv (deriv η) 0)) μ :=
    (ContinuousLinearMap.apply ℝ ℝ (deriv (deriv η) 0)).integrable_comp (hF'_int v hv_R)
  have h_int_lhs : Integrable (fun x ↦ deriv (deriv (fun t ↦ ρ (dist x (γ t)))) 0) μ := by
    refine (h_int_d2.add h_int_d1).congr ?_
    filter_upwards [hae_ball_star] with x hx
    exact (h_sec_eq x (Metric.ball_subset_closedBall
      (Metric.ball_subset_ball (hr_star_lt_R.trans hR_star_lt).le hx))).symm
  have h_ae_eq : (fun x ↦ deriv (deriv (fun t ↦ ρ (dist x (γ t)))) 0) =ᵐ[μ]
      fun x ↦ fderiv ℝ (fderiv ℝ (g x)) v (a • w) (a • w) +
        fderiv ℝ (g x) v (deriv (deriv η) 0) := by
    filter_upwards [hae_ball_star] with x hx
    exact h_sec_eq x (Metric.ball_subset_closedBall
      (Metric.ball_subset_ball (hr_star_lt_R.trans hR_star_lt).le hx))
  have h_eq_hess : a ^ 2 * fderiv ℝ (fderiv ℝ f) v w w =
      ∫ x, deriv (deriv (fun t ↦ ρ (dist x (γ t)))) 0 ∂μ := by
    rw [integral_congr_ae h_ae_eq, integral_add h_int_d2 h_int_d1]
    have h1 : ∫ x, fderiv ℝ (g x) v (deriv (deriv η) 0) ∂μ = 0 := by
      have h_app := ContinuousLinearMap.integral_apply (hF'_int v hv_R) (deriv (deriv η) 0)
      dsimp only [g, f] at h_app hfv ⊢
      rw [← hf_d1 v hv_R] at h_app
      rw [← h_app, hfv, zero_apply]
    have h2 : ∫ x, fderiv ℝ (fderiv ℝ (g x)) v (a • w) (a • w) ∂μ =
        a ^ 2 * fderiv ℝ (fderiv ℝ f) v w w := by
      have h_app1 := ContinuousLinearMap.integral_apply (hF''_int v hv_R) (a • w)
      have h_int_mid : Integrable (fun x ↦ fderiv ℝ (fderiv ℝ (g x)) v (a • w)) μ :=
        (ContinuousLinearMap.apply ℝ (V →L[ℝ] ℝ) (a • w)).integrable_comp (hF''_int v hv_R)
      have h_app2 := ContinuousLinearMap.integral_apply h_int_mid (a • w)
      dsimp only [g, f] at h_app1 h_app2 ⊢
      rw [← h_app2, ← h_app1, ← hf_d2 v hv_R]
      simp only [map_smul, smul_apply, smul_eq_mul]
      ring
    rw [h1, h2, add_zero]
  have h_meas_diff_pos : 0 < μ (Metric.ball p₀ r_star \ {q₀}) := by
    by_contra hzero; push Not at hzero
    have h0 : μ (Metric.ball p₀ r_star \ {q₀}) = 0 := nonpos_iff_eq_zero.mp hzero
    have h_ball_1 : μ (Metric.ball p₀ r_star) = 1 := by
      rw [← measure_univ (μ := μ)]
      exact measure_congr (ae_iff.mp (by simpa using hae_ball_star))
    have h_sub : Metric.ball p₀ r_star ⊆ (Metric.ball p₀ r_star \ {q₀}) ∪ {q₀} := fun x hx ↦ by
      by_cases hx_q : x = q₀
      · exact Or.inr hx_q
      · exact Or.inl ⟨hx, hx_q⟩
    have h_le : (1 : ℝ≥0∞) ≤ μ {q₀} := by
      calc (1 : ℝ≥0∞) = μ (Metric.ball p₀ r_star) := h_ball_1.symm
        _ ≤ μ ((Metric.ball p₀ r_star \ {q₀}) ∪ {q₀}) := measure_mono h_sub
        _ ≤ μ (Metric.ball p₀ r_star \ {q₀}) + μ {q₀} := measure_union_le _ _
        _ = μ {q₀} := by rw [h0, zero_add]
    exact h_dirac q₀ (le_antisymm prob_le_one h_le)
  have h_lb : ∀ x ∈ Metric.ball p₀ r_star \ {q₀},
      curvatureCotangent Δ (dist x q₀) * derivWithin ρ (Ici 0) (dist x q₀) ≤
        deriv (deriv (fun t ↦ ρ (dist x (γ t)))) 0 ∧
      (q₀ = p₀ → 0 < deriv (deriv (fun t ↦ ρ (dist x (γ t)))) 0) := fun x hx ↦
    secondDeriv_loss_dist_comp_geodesic_lower_bound hΔ hΔ_pos hr_pos hr_inj hr_curv hC1 hC3
      (Metric.ball_subset_ball (hr_star_lt_R.trans hR_star_lt).le hx.1) hq₀_ball_r hx.2 hu'_norm
  have h_int_pos : 0 < ∫ x, deriv (deriv (fun t ↦ ρ (dist x (γ t)))) 0 ∂μ := by
    by_cases hq₀_eq : q₀ = p₀
    · have h_nonneg_ball : ∀ x ∈ Metric.ball p₀ r_star,
          0 ≤ deriv (deriv (fun t ↦ ρ (dist x (γ t)))) 0 := by
        intro x hx
        by_cases hxq : x = q₀
        · have hx_r : x ∈ Metric.ball p₀ r :=
            Metric.ball_subset_ball (hr_star_lt_R.trans hR_star_lt).le hx
          have hd2_at := ((deriv_and_secondDeriv_loss_dist_comp_geodesic hr_pos hr_inj hC1 hC3
            hx_r hγ hspeed (hγ0 ▸ hq₀_ball_r)).1 (by rw [hγ0, hxq])).2
          rw [hd2_at]
          exact hC3.iteratedDerivWithin_two_nonneg (mem_Ici.mpr (le_refl (0 : ℝ)))
        · exact ((h_lb x ⟨hx, hxq⟩).2 hq₀_eq).le
      rw [integral_pos_iff_support_of_nonneg_ae
        (hae_ball_star.mono h_nonneg_ball) h_int_lhs]
      have h_sub : Metric.ball p₀ r_star \ {q₀} ⊆
          Function.support (fun x ↦ deriv (deriv (fun t ↦ ρ (dist x (γ t)))) 0) :=
        fun x hx ↦ Function.mem_support.mpr ((h_lb x hx).2 hq₀_eq).ne'
      exact h_meas_diff_pos.trans_le (measure_mono h_sub)
    · let u_rad : TangentSpace I q₀ := mgradient I (dist p₀) q₀
      let z_T : TangentSpace I p₀ :=
        mfderiv I 𝓘(ℝ, TangentSpace I p₀) (riemannianLog I M p₀ (Metric.ball 0 R_star)) q₀ u_rad
      let z : V := e₀ z_T
      have hz_symm : e₀.symm z = z_T := e₀.symm_apply_apply z_T
      have hz_exp : mfderiv 𝓘(ℝ, TangentSpace I p₀) I (riemannianExp I M p₀) v_T z_T = u_rad := by
        dsimp only [z_T]
        have hc := hUp₀.mfderiv_riemannianExp_comp_mfderiv_riemannianLog hvT_R
        exact congrArg (fun L ↦ L u_rad) hc
      let ψ : M → ℝ := fun x ↦ fderiv ℝ (g x) v z
      have hψ_int : Integrable ψ μ :=
        (ContinuousLinearMap.apply ℝ ℝ z).integrable_comp (hF'_int v hv_R)
      have hψ_integral_zero : ∫ x, ψ x ∂μ = 0 := by
        have h_app := ContinuousLinearMap.integral_apply (hF'_int v hv_R) z
        dsimp only [ψ, g, f] at h_app hfv ⊢
        rw [← hf_d1 v hv_R] at h_app
        rw [← h_app, hfv, zero_apply]
      have hψ_at : ∀ x ∈ Metric.ball p₀ r_star,
          (x = q₀ → ψ x = 0) ∧
          (x ≠ q₀ → ψ x = derivWithin ρ (Ici 0) (dist x q₀) *
            inner ℝ (mgradient I (dist x) q₀) u_rad) := by
        intro x hx
        constructor
        · rintro rfl
          have h_min : IsLocalMin (g q₀) v := by
            refine Filter.Eventually.of_forall fun w' ↦ ?_
            change ρ (dist q₀ q₀) ≤ ρ (dist q₀ (riemannianExp I M p₀ (e₀.symm w')))
            rw [dist_self, hC1.map_zero]
            exact hC1.nonneg dist_nonneg
          simp only [ψ, h_min.fderiv_eq_zero, zero_apply]
        · intro hxq
          have hx_r : x ∈ Metric.ball p₀ r :=
            Metric.ball_subset_ball (hr_star_lt_R.trans hR_star_lt).le hx
          have hx_lt : dist p₀ x < r := by simpa only [dist_comm] using Metric.mem_ball.mp hx_r
          have hq_lt : dist p₀ q₀ < r := by
            simpa only [dist_comm] using Metric.mem_ball.mp hq₀_ball_r
          have hd_2r : dist x q₀ < 2 * r :=
            (dist_triangle x p₀ q₀).trans_lt (by rw [dist_comm x p₀]; linarith)
          set R_x : ℝ := (dist x q₀ + 2 * r) / 2
          have hRx_pos : 0 < R_x := by dsimp [R_x]; linarith [dist_nonneg (x := x) (y := q₀)]
          have hRx_lt : R_x < 2 * r := by dsimp [R_x]; linarith
          have hRx_inj : ENNReal.ofReal R_x < injectivityRadius I M :=
            ((ENNReal.ofReal_lt_ofReal_iff (mul_pos zero_lt_two hr_pos)).mpr hRx_lt).trans_le
              hr_inj
          have hUx : IsNormalDomain I M x (Metric.ball 0 R_x) :=
            isNormalDomain_ball_of_lt_inj hRx_pos hRx_inj x
          have hq₀_Rx : q₀ ∈ Metric.ball x R_x := by
            rw [Metric.mem_ball, dist_comm]; dsimp [R_x]; linarith
          have hd_md : MDifferentiableAt I 𝓘(ℝ) (dist x) q₀ :=
            (contMDiffAt_dist_of_mem_ball_ne hUx hq₀_Rx (Ne.symm hxq)).mdifferentiableAt
              (by simp)
          have hexp_md : MDifferentiableAt 𝓘(ℝ, TangentSpace I p₀) I
              (riemannianExp I M p₀) v_T :=
            (contMDiffAt_riemannianExp (hUp₀.subset_expDomain hvT_R)).mdifferentiableAt (by simp)
          have hσ_deriv : HasDerivAt (fun t : ℝ ↦ v_T + t • z_T) z_T 0 := by
            simpa only [one_smul] using ((hasDerivAt_id' (0 : ℝ)).smul_const z_T).const_add v_T
          have hd_fderiv : HasFDerivAt (fun w' : TangentSpace I p₀ ↦
                dist x (riemannianExp I M p₀ w'))
              ((mfderiv I 𝓘(ℝ) (dist x) q₀).comp
                (mfderiv 𝓘(ℝ, TangentSpace I p₀) I (riemannianExp I M p₀) v_T)) v_T :=
            hasMFDerivAt_iff_hasFDerivAt.mp (hd_md.hasMFDerivAt.comp v_T hexp_md.hasMFDerivAt)
          have hd_deriv : HasDerivAt (fun t : ℝ ↦ dist x (riemannianExp I M p₀ (v_T + t • z_T)))
              (mvfderiv I (dist x) q₀
                (mfderiv 𝓘(ℝ, TangentSpace I p₀) I (riemannianExp I M p₀) v_T z_T)) 0 := by
            have hd_fderiv' : HasFDerivAt (fun w' : TangentSpace I p₀ ↦
                  dist x (riemannianExp I M p₀ w'))
                ((mfderiv I 𝓘(ℝ) (dist x) q₀).comp
                  (mfderiv 𝓘(ℝ, TangentSpace I p₀) I (riemannianExp I M p₀) v_T))
                (v_T + (0 : ℝ) • z_T) := by
              simpa only [zero_smul, add_zero] using hd_fderiv
            exact hd_fderiv'.comp_hasDerivAt (f := fun t : ℝ ↦ v_T + t • z_T) 0 hσ_deriv
          have hd_pos : 0 < dist x q₀ := dist_pos.mpr hxq
          have hρ_d : HasDerivAt ρ (derivWithin ρ (Ici 0) (dist x q₀))
              (dist x (riemannianExp I M p₀ (v_T + (0 : ℝ) • z_T))) := by
            have hdiff := (hC3.differentiableOn (dist x q₀) hd_pos.le).differentiableAt
              (Ici_mem_nhds hd_pos)
            rw [derivWithin_Ici_eq_deriv hd_pos]
            simpa only [zero_smul, add_zero, show riemannianExp I M p₀ v_T = q₀ from rfl] using
              hdiff.hasDerivAt
          have hg_t_deriv :=
            hρ_d.comp (h := fun t : ℝ ↦ dist x (riemannianExp I M p₀ (v_T + t • z_T))) 0 hd_deriv
          have hg_V_at : HasFDerivAt (g x) (fderiv ℝ (g x) v) (v + (0 : ℝ) • z) := by
            simpa only [zero_smul, add_zero] using
              (((hF_c2_x x (Metric.ball_subset_closedBall hx_r) v hv_R).differentiableWithinAt
                (by simp)).differentiableAt (Metric.isOpen_ball.mem_nhds hv_R)).hasFDerivAt
          have h_line_V : HasDerivAt (fun t : ℝ ↦ v + t • z) z 0 := by
            simpa only [one_smul] using ((hasDerivAt_id' (0 : ℝ)).smul_const z).const_add v
          have h_line_at : HasDerivAt (fun t : ℝ ↦ g x (v + t • z)) (fderiv ℝ (g x) v z) 0 :=
            hg_V_at.comp_hasDerivAt (f := fun t : ℝ ↦ v + t • z) 0 h_line_V
          have h_fn_eq : (fun t : ℝ ↦ g x (v + t • z)) =
              fun t : ℝ ↦ ρ (dist x (riemannianExp I M p₀ (v_T + t • z_T))) := by
            ext t
            simp only [g, map_add, map_smul, hz_symm, show e₀.symm v = v_T from rfl]
          rw [h_fn_eq] at h_line_at
          have h_eq := h_line_at.unique hg_t_deriv
          change fderiv ℝ (g x) v z = _ at h_eq
          rw [show ψ x = fderiv ℝ (g x) v z from rfl, h_eq, hz_exp, inner_mgradient, mul_comm]
      let C₀ : ℝ := Real.sqrt Δ * (-Real.tan (Real.sqrt Δ * dist q₀ p₀))
      have h_c_lt_sdiff : ∀ x ∈ Metric.ball p₀ r_star \ {q₀},
          C₀ * ψ x < deriv (deriv (fun t ↦ ρ (dist x (γ t)))) 0 := by
        intro x hx
        have h1 := (h_lb x hx).1
        have hcot := cot_mul_sqrt_gt_neg_tan_mul_cos hΔ hΔ_pos hr_pos hr_inj hr_curv
          ⟨hq₀_ball_r, hq₀_eq⟩
          ⟨Metric.ball_subset_ball (hr_star_lt_R.trans hR_star_lt).le hx.1, hx.2⟩
        rw [(hψ_at x hx.1).2 hx.2]
        have hω : 0 < Real.sqrt Δ := Real.sqrt_pos.mpr hΔ_pos
        have hρ'_pos : 0 < derivWithin ρ (Ici 0) (dist x q₀) :=
          hC3.derivWithin_pos (dist_pos.mpr hx.2)
        have h_strict : C₀ * (derivWithin ρ (Ici 0) (dist x q₀) *
            inner ℝ (mgradient I (dist x) q₀) u_rad) <
            curvatureCotangent Δ (dist x q₀) * derivWithin ρ (Ici 0) (dist x q₀) := by
          rw [curvatureCotangent_of_pos hΔ_pos]
          have h_mul := mul_lt_mul_of_pos_left hcot (mul_pos hω hρ'_pos)
          refine lt_of_eq_of_lt ?_ (lt_of_lt_of_eq h_mul ?_)
          · dsimp only [C₀, u_rad]; ring
          · ring
        exact h_strict.trans_le h1
      have h_c_le_ball : ∀ x ∈ Metric.ball p₀ r_star,
          C₀ * ψ x ≤ deriv (deriv (fun t ↦ ρ (dist x (γ t)))) 0 := by
        intro x hx
        by_cases hxq : x = q₀
        · rw [(hψ_at x hx).1 hxq, mul_zero]
          have hx_r : x ∈ Metric.ball p₀ r :=
            Metric.ball_subset_ball (hr_star_lt_R.trans hR_star_lt).le hx
          have hd2_at := ((deriv_and_secondDeriv_loss_dist_comp_geodesic hr_pos hr_inj hC1 hC3
            hx_r hγ hspeed (hγ0 ▸ hq₀_ball_r)).1 (by rw [hγ0, hxq])).2
          rw [hd2_at]
          exact hC3.iteratedDerivWithin_two_nonneg (mem_Ici.mpr (le_refl (0 : ℝ)))
        · exact (h_c_lt_sdiff x ⟨hx, hxq⟩).le
      have h_diff_pos : 0 <
          ∫ x, (deriv (deriv (fun t ↦ ρ (dist x (γ t)))) 0 - C₀ * ψ x) ∂μ := by
        rw [integral_pos_iff_support_of_nonneg_ae
          (hae_ball_star.mono fun x hx ↦ sub_nonneg.mpr (h_c_le_ball x hx))
          (h_int_lhs.sub (hψ_int.const_mul C₀))]
        have h_sub : Metric.ball p₀ r_star \ {q₀} ⊆
            Function.support (fun x ↦ deriv (deriv (fun t ↦ ρ (dist x (γ t)))) 0 - C₀ * ψ x) :=
          fun x hx ↦ Function.mem_support.mpr (sub_pos.mpr (h_c_lt_sdiff x hx)).ne'
        exact h_meas_diff_pos.trans_le (measure_mono h_sub)
      rw [integral_sub h_int_lhs (hψ_int.const_mul C₀), integral_const_mul,
        hψ_integral_zero, mul_zero, sub_zero] at h_diff_pos
      exact h_diff_pos
  rw [← h_eq_hess] at h_int_pos
  exact (mul_pos_iff_of_pos_left (pow_pos ha_pos 2)).mp h_int_pos

private theorem unique_populationMEstimator_of_normalCoords [CompleteSpace M]
    [IsRiemannianManifold I M] [I.Boundaryless] [MeasurableSpace M] [OpensMeasurableSpace M]
    {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    {Δ r r_star R_star : ℝ} (hΔ : IsSectionalCurvatureLe I M Δ) (hΔ_pos : 0 < Δ)
    (hr_pos : 0 < r) (hr_inj : ENNReal.ofReal (2 * r) ≤ injectivityRadius I M)
    (hr_curv : r ≤ Real.pi / (2 * Real.sqrt Δ))
    (hr_star_pos : 0 < r_star) (hr_star_lt_R : r_star < R_star) (hR_star_lt : R_star < r)
    {p₀ : M} (hUp₀ : IsNormalDomain I M p₀ (Metric.ball 0 R_star))
    {ρ : ℝ → ℝ} (hC1 : IsLossC1 ρ) (hC3 : IsLossC3 ρ) {μ : Measure M} [IsProbabilityMeasure μ]
    (hA1 : IsIntegrableLoss ρ μ) (h_dirac : ∀ q : M, μ {q} ≠ 1)
    (hp₀_ball : μ.support ⊆ Metric.ball p₀ r)
    (hp₀_ball_star : μ.support ⊆ Metric.ball p₀ r_star)
    (e₀ : TangentSpace I p₀ ≃ₗᵢ[ℝ] V)
    {m_ex m' : M} (hm_ex : m_ex ∈ populationMEstimatorSet ρ μ)
    (hm' : m' ∈ populationMEstimatorSet ρ μ)
    (hm_ex_star : dist p₀ m_ex < r_star) (hm'_star : dist p₀ m' < r_star) :
    m' = m_ex := by
  let _ : ProperSpace M := properSpace_of_completeSpace (I := I)
  have hae_ball_star : ∀ᵐ x ∂μ, x ∈ Metric.ball p₀ r_star := by
    rw [ae_iff]
    exact measure_mono_null (compl_subset_compl.mpr hp₀_ball_star) μ.measure_compl_support
  have hR_star_pos : 0 < R_star := hr_star_pos.trans hr_star_lt_R
  obtain ⟨hf_c2, hf_d1, hf_d2, hF'_int, hF''_int, hF_c2_x⟩ :=
    contDiffOn_integral_loss_dist_riemannianExp hr_pos hr_inj hR_star_pos hR_star_lt
      hC1 hC3 hp₀_ball e₀
  let f : V → ℝ := fun w ↦ ∫ x, ρ (dist x (riemannianExp I M p₀ (e₀.symm w))) ∂μ
  have h_min_crit : ∀ q ∈ populationMEstimatorSet ρ μ, dist p₀ q < r_star →
      ∃ v ∈ Metric.ball (0 : V) r_star,
        riemannianExp I M p₀ (e₀.symm v) = q ∧ fderiv ℝ f v = 0 := by
    intro q hq hq_lt
    have hq_ball : q ∈ Metric.ball p₀ R_star := by
      rw [Metric.mem_ball, dist_comm]; linarith
    set v_T : TangentSpace I p₀ := riemannianLog I M p₀ (Metric.ball 0 R_star) q
    have hvT_mem : v_T ∈ Metric.ball (0 : TangentSpace I p₀) R_star :=
      riemannianLog_mem (mem_image_riemannianExp_ball_of_mem_ball hUp₀ hq_ball)
    have hvT_exp : riemannianExp I M p₀ v_T = q :=
      riemannianExp_riemannianLog (mem_image_riemannianExp_ball_of_mem_ball hUp₀ hq_ball)
    set v : V := e₀ v_T
    have hv_symm : e₀.symm v = v_T := e₀.symm_apply_apply v_T
    have hv_mem : v ∈ Metric.ball (0 : V) R_star := by
      simpa only [Metric.mem_ball, dist_zero_right, e₀.norm_map, v] using hvT_mem
    have hv_star : v ∈ Metric.ball (0 : V) r_star := by
      rw [Metric.mem_ball, dist_zero_right, show ‖v‖ = ‖v_T‖ from e₀.norm_map v_T,
        ← hUp₀.dist_riemannianExp_eq_of_mem_ball Subset.rfl hvT_mem, hvT_exp]
      exact hq_lt
    have hv_local_min : IsLocalMin f v := by
      filter_upwards [Metric.isOpen_ball.mem_nhds hv_mem] with w _
      change ∫ x, ρ (dist x (riemannianExp I M p₀ (e₀.symm v))) ∂μ ≤
        ∫ x, ρ (dist x (riemannianExp I M p₀ (e₀.symm w))) ∂μ
      rw [hv_symm, hvT_exp]
      exact (mem_populationMEstimatorSet_iff_integral_le hC1 hA1).mp hq _
    exact ⟨v, hv_star, by rw [hv_symm, hvT_exp], hv_local_min.fderiv_eq_zero⟩
  have h_bdry : ∀ v ∈ Metric.sphere (0 : V) r_star, 0 < fderiv ℝ f v v := fun v hv ↦
    bdry_radial_fderiv_pos_of_normalCoords hΔ hr_pos hr_inj (fun _ ↦ trivial) (fun _ ↦ hr_curv)
      hr_star_pos hr_star_lt_R hR_star_lt hUp₀ hC1 hC3 hae_ball_star e₀
      hf_d1 hF'_int hF_c2_x hv
  have h_crit : ∀ v ∈ Metric.ball (0 : V) r_star, fderiv ℝ f v = 0 →
      ∀ w : V, w ≠ 0 → 0 < fderiv ℝ (fderiv ℝ f) v w w := fun v hv hfv w hw ↦
    hessian_pos_at_criticalPoint_of_normalCoords hΔ hΔ_pos hr_pos hr_inj hr_curv hr_star_pos
      hr_star_lt_R hR_star_lt hUp₀ hC1 hC3 h_dirac hae_ball_star e₀ hf_d1 hf_d2 hF'_int hF''_int
      hF_c2_x hv hfv hw
  obtain ⟨v₀, _, hv₀_uniq⟩ := existsUnique_criticalPoint_ball_of_contDiffOn hr_star_pos hr_star_lt_R
    hf_c2 h_bdry h_crit
  obtain ⟨v_ex, hv_ex_star, hv_ex_exp, hv_ex_crit⟩ := h_min_crit m_ex hm_ex hm_ex_star
  obtain ⟨v', hv'_star, hv'_exp, hv'_crit⟩ := h_min_crit m' hm' hm'_star
  have h_eq1 : v_ex = v₀ := hv₀_uniq v_ex ⟨hv_ex_star, hv_ex_crit⟩
  have h_eq2 : v' = v₀ := hv₀_uniq v' ⟨hv'_star, hv'_crit⟩
  rw [← hv'_exp, ← hv_ex_exp, h_eq1, h_eq2]

/-- **Theorem 2(b), Case II (`\label{thm:unique:pop}`(b), `Δ > 0`)**: Under `(C1)`, `(C3)`, `(A1)`,
and `(A2)` (with `r₀ ≤ supportRadiusC3 I M`), when `0 < (sectionalCurvatureSup I M).toReal`,
the population M-estimator is unique. -/
theorem unique_populationMEstimator_of_isLossC3_of_pos [CompleteSpace M]
    [IsRiemannianManifold I M] [I.Boundaryless] [MeasurableSpace M] [OpensMeasurableSpace M]
    {ρ : ℝ → ℝ} (hC1 : IsLossC1 ρ) (hC3 : IsLossC3 ρ) {μ : Measure M} [IsProbabilityMeasure μ]
    (hA1 : IsIntegrableLoss ρ μ) {r₀ : ℝ≥0∞} (hr₀_le : r₀ ≤ supportRadiusC3 I M)
    (hA2 : IsSupportedInBall μ r₀) (hΔ_not_nonpos : ¬ sectionalCurvatureSup I M ≤ 0) :
    ∃! m : M, m ∈ populationMEstimatorSet ρ μ := by
  by_cases h_dirac : ∃ q : M, μ {q} = 1
  · obtain ⟨q, hq⟩ := h_dirac
    exact unique_populationMEstimator_of_dirac hC1 hC3 hA1 hq
  push Not at h_dirac
  let _ : ProperSpace M := properSpace_of_completeSpace (I := I)
  have hcurv_ne_top : sectionalCurvatureSup I M ≠ ⊤ := by
    intro htop
    have h0 : supportRadiusC3 I M = 0 := by simp [supportRadiusC3_def, htop]
    rw [h0] at hr₀_le
    obtain ⟨p₀, hp₀⟩ := hA2
    rw [nonpos_iff_eq_zero.mp hr₀_le] at hp₀
    have hemp : μ.support = ∅ := eq_empty_of_subset hp₀ (by simp)
    have h1 : μ univ = 0 := by
      have h2 := μ.measure_compl_support
      rwa [hemp, compl_empty] at h2
    simp at h1
  have hcurv_ne_bot : sectionalCurvatureSup I M ≠ ⊥ := by
    intro hbot
    exact hΔ_not_nonpos (hbot ▸ bot_le)
  have hcurv_lt_top : sectionalCurvatureSup I M < ⊤ := lt_top_iff_ne_top.mpr hcurv_ne_top
  set Δ : ℝ := (sectionalCurvatureSup I M).toReal
  have hΔ_pos : 0 < Δ := by
    by_contra hle; push Not at hle
    have h_coe : sectionalCurvatureSup I M = (Δ : EReal) :=
      (EReal.coe_toReal hcurv_ne_top hcurv_ne_bot).symm
    exact hΔ_not_nonpos (h_coe ▸ EReal.coe_nonpos.mpr hle)
  have hΔ : IsSectionalCurvatureLe I M Δ :=
    isSectionalCurvatureLe_toReal_sectionalCurvatureSup hcurv_lt_top
  have hinv2_ne_top : (2⁻¹ : ℝ≥0∞) ≠ ⊤ := ENNReal.inv_ne_top.mpr (by norm_num)
  have hsup_lt_top : supportRadiusC3 I M < ⊤ := by
    have hΔ_raw : 0 < (sectionalCurvatureSup I M).toReal := hΔ_pos
    simp only [supportRadiusC3_def, hcurv_ne_top, ↓reduceIte, supportRadiusC3OfBound_def,
      hΔ_raw, ↓reduceIte]
    exact ENNReal.mul_lt_top hinv2_ne_top.lt_top ((min_le_left _ _).trans_lt ENNReal.ofReal_lt_top)
  have hr₀_ne_top : r₀ ≠ ⊤ := (hr₀_le.trans_lt hsup_lt_top).ne
  obtain ⟨p₀, hp₀⟩ := hA2
  obtain ⟨hr_pos, hE_sub⟩ := populationMEstimatorSet_subset_ball_of_finite I hC1 hC3.toIsLossC2
    hA1 hr₀_le hr₀_ne_top hp₀
  set r : ℝ := r₀.toReal
  have hr_coe : ENNReal.ofReal r = r₀ := ENNReal.ofReal_toReal hr₀_ne_top
  have hr_bound : ENNReal.ofReal r ≤ supportRadiusC3OfBound I M Δ := by
    refine (hr_coe.le.trans hr₀_le).trans ?_
    simp [supportRadiusC3_def, hcurv_ne_top, Δ]
  have hmul2 : ENNReal.ofReal (2 * r) ≤ (2 : ℝ≥0∞) * supportRadiusC3OfBound I M Δ := by
    rw [ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2), ENNReal.ofReal_ofNat]
    exact mul_le_mul_right hr_bound 2
  rw [supportRadiusC3OfBound_def, ← mul_assoc, ENNReal.mul_inv_cancel (by norm_num) (by norm_num),
    one_mul] at hmul2
  have hr_inj : ENNReal.ofReal (2 * r) ≤ injectivityRadius I M := hmul2.trans (min_le_right _ _)
  have h2r_curv : 2 * r ≤ Real.pi / Real.sqrt Δ := by
    have hcurv := hmul2.trans (min_le_left _ _)
    simp only [hΔ_pos, ↓reduceIte] at hcurv
    exact (ENNReal.ofReal_le_ofReal_iff
      (div_nonneg Real.pi_pos.le (Real.sqrt_nonneg Δ))).mp hcurv
  have hr_curv : r ≤ Real.pi / (2 * Real.sqrt Δ) := by
    have hω : 0 < Real.sqrt Δ := Real.sqrt_pos.mpr hΔ_pos
    rw [le_div_iff₀' hω] at h2r_curv
    rw [le_div_iff₀' (mul_pos zero_lt_two hω)]
    linarith
  have hp₀_ball : μ.support ⊆ Metric.ball p₀ r := by rwa [← Metric.eball_ofReal, hr_coe]
  obtain ⟨m_ex, hm_ex⟩ := nonempty_populationMEstimatorSet I hC1 hA1
  refine ⟨m_ex, hm_ex, fun m' hm' ↦ ?_⟩
  obtain ⟨r_supp, hr_supp_pos, hr_supp_lt, hp₀_supp⟩ :=
    exists_ball_strict_superset_support_of_isSupportedInBall hr_pos hp₀_ball
  have hm_ex_lt : dist p₀ m_ex < r := by
    simpa only [dist_comm] using Metric.mem_ball.mp (hE_sub hm_ex)
  have hm'_lt : dist p₀ m' < r := by
    simpa only [dist_comm] using Metric.mem_ball.mp (hE_sub hm')
  set r₁ : ℝ := max (max (dist p₀ m_ex) (dist p₀ m')) r_supp
  have hr₁_pos : 0 < r₁ := hr_supp_pos.trans_le (le_max_right _ _)
  have hr₁_lt : r₁ < r := max_lt (max_lt hm_ex_lt hm'_lt) hr_supp_lt
  set r_star : ℝ := (r₁ + r) / 2
  set R_star : ℝ := (r_star + r) / 2
  have hr_star_pos : 0 < r_star := by dsimp [r_star]; linarith
  have hr_star_lt : r_star < r := by dsimp [r_star]; linarith
  have hr_star_lt_R : r_star < R_star := by dsimp [R_star]; linarith
  have hR_star_lt : R_star < r := by dsimp [R_star, r_star]; linarith
  have hR_star_pos : 0 < R_star := hr_star_pos.trans hr_star_lt_R
  have hR_star_lt_2r : R_star < 2 * r := by linarith
  have hR_star_inj : ENNReal.ofReal R_star < injectivityRadius I M :=
    ((ENNReal.ofReal_lt_ofReal_iff (mul_pos zero_lt_two hr_pos)).mpr hR_star_lt_2r).trans_le hr_inj
  have hUp₀ : IsNormalDomain I M p₀ (Metric.ball 0 R_star) :=
    isNormalDomain_ball_of_lt_inj hR_star_pos hR_star_inj p₀
  have hp₀_ball_star : μ.support ⊆ Metric.ball p₀ r_star :=
    hp₀_supp.trans (Metric.ball_subset_ball (by
      have : r_supp ≤ r₁ := le_max_right _ _
      dsimp [r_star]; linarith))
  have hm_ex_star : dist p₀ m_ex < r_star := by
    have : dist p₀ m_ex ≤ r₁ := (le_max_left _ _).trans (le_max_left _ _)
    dsimp [r_star]; linarith
  have hm'_star : dist p₀ m' < r_star := by
    have : dist p₀ m' ≤ r₁ := (le_max_right _ _).trans (le_max_left _ _)
    dsimp [r_star]; linarith
  exact unique_populationMEstimator_of_normalCoords hΔ hΔ_pos hr_pos hr_inj hr_curv hr_star_pos
    hr_star_lt_R hR_star_lt hUp₀ hC1 hC3 hA1 h_dirac hp₀_ball hp₀_ball_star
    (stdOrthonormalBasis ℝ (TangentSpace I p₀)).repr hm_ex hm' hm_ex_star hm'_star

/-- **Theorem 2(b) (`\label{thm:unique:pop}`(b))**: Under `(C1)`, `(C3)`, `(A1)`, and `(A2)`
(with `r₀ ≤ supportRadiusC3 I M`), the population M-estimator is unique without any curvature-sign
or non-geodesic support restriction. -/
theorem unique_populationMEstimator_of_isLossC3 [CompleteSpace M]
    [IsRiemannianManifold I M] [I.Boundaryless] [MeasurableSpace M] [OpensMeasurableSpace M]
    {ρ : ℝ → ℝ} (hC1 : IsLossC1 ρ) (hC3 : IsLossC3 ρ) {μ : Measure M} [IsProbabilityMeasure μ]
    (hA1 : IsIntegrableLoss ρ μ) {r₀ : ℝ≥0∞} (hr₀_le : r₀ ≤ supportRadiusC3 I M)
    (hA2 : IsSupportedInBall μ r₀) :
    ∃! m : M, m ∈ populationMEstimatorSet ρ μ := by
  by_cases hΔ : sectionalCurvatureSup I M ≤ 0
  · exact unique_populationMEstimator_of_isLossC3_of_nonpos hC1 hC3 hA1 hr₀_le hA2 hΔ
  · exact unique_populationMEstimator_of_isLossC3_of_pos hC1 hC3 hA1 hr₀_le hA2 hΔ

/-- **Theorem 2 (`\label{thm:unique:pop}`, Uniqueness of population M-estimators)**:
Under `(C1)` and `(A1)`, `populationMEstimatorSet ρ μ` is a singleton whenever either:
- **(a)** `(C2)` holds, `μ` is supported in a ball of radius `r₀ ≤ supportRadiusC2 I M`, and
  `μ` is not supported on any single geodesic (`¬ IsSupportedOnGeodesic I μ`), or
- **(b)** `(C3)` holds and `μ` is supported in a ball of radius `r₀ ≤ supportRadiusC3 I M`. -/
theorem unique_populationMEstimator [CompleteSpace M]
    [IsRiemannianManifold I M] [I.Boundaryless] [MeasurableSpace M] [OpensMeasurableSpace M]
    {ρ : ℝ → ℝ} (hC1 : IsLossC1 ρ) {μ : Measure M} [IsProbabilityMeasure μ]
    (hA1 : IsIntegrableLoss ρ μ)
    (h_cond :
      (IsLossC2 ρ ∧ ∃ r₀ : ℝ≥0∞, r₀ ≤ supportRadiusC2 I M ∧ IsSupportedInBall μ r₀ ∧
        ¬ IsSupportedOnGeodesic I μ) ∨
      (IsLossC3 ρ ∧ ∃ r₀ : ℝ≥0∞, r₀ ≤ supportRadiusC3 I M ∧ IsSupportedInBall μ r₀)) :
    ∃! m : M, m ∈ populationMEstimatorSet ρ μ := by
  rcases h_cond with ⟨hC2, r₀, hr₀_le, hA2, hnot_geo⟩ | ⟨hC3, r₀, hr₀_le, hA2⟩
  · exact unique_populationMEstimator_of_isLossC2 hC1 hC2 hA1 hr₀_le hA2 hnot_geo
  · exact unique_populationMEstimator_of_isLossC3 hC1 hC3 hA1 hr₀_le hA2

end UniquenessTheorems

end

end Papers.arxiv_2508_16149
