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

public import Papers.arxiv_2508_16149.Defs
public import Papers.arxiv_2508_16149.SturmComparison

import TauCeti.Geometry.Manifold.Riemannian.Geodesic.ConstantSpeed
import TauCeti.Geometry.Manifold.Riemannian.Geodesic.HopfRinow
import TauCeti.Geometry.Manifold.Riemannian.Geodesic.Uniqueness

/-!
# Geodesic Reparametrizations and Toponogov Hinge Comparison (`K ≤ Δ`)

Formalizes in Lean with standard axioms unit-speed geodesic reparametrizations on normal balls,
the second-order radial potential differential inequality along geodesics under an upper sectional
curvature bound `K ≤ Δ`, Toponogov's hinge comparison theorem (`toponogov_hinge_upper`), and the
Riemannian logarithm representation of the distance gradient from Jongmin Lee and Sungkyu Jung,
*General M-estimators of location on Riemannian manifolds: existence and uniqueness*
(`arXiv:2508.16149`).

## Main declarations

- `Papers.arxiv_2508_16149.radialDistancePotential_comp_geodesic_ode`:
  `C²` regularity, initial derivative, and second-order differential inequality for
  `t ↦ radialDistancePotential Δ (dist p (γ t))` along a unit-speed geodesic `γ`.
- `Papers.arxiv_2508_16149.toponogov_hinge_upper`:
  Toponogov hinge comparison inequalities for `K ≤ Δ` (`Δ > 0`, `Δ = 0`, `Δ < 0`).
- `Papers.arxiv_2508_16149.mgradient_dist_eq_neg_inv_dist_smul_riemannianLog`:
  formula `mgradient I (dist p) q = -(dist q p)⁻¹ • riemannianLog I M q (Metric.ball 0 R) p` on
  normal balls.

## Source correspondence

Corresponds to `main.tex`:
- Section 3, Lemma 2 (`\label{lem:contain:ball}`, Steps 2–3) and Theorem 2
  (`\label{thm:unique:pop}`, Case II `\label{ineq:central:positive}`): Toponogov hinge comparison
  and Riemannian logarithm distance gradient identity.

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

section ToponogovHinge

theorem mfderiv_curve_apply
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
    {γ : ℝ → M} (t x : ℝ) :
    (mfderiv 𝓘(ℝ, ℝ) I γ t) x = x • curveVelocity I γ t := by
  calc
    (mfderiv 𝓘(ℝ, ℝ) I γ t) x = (mfderiv 𝓘(ℝ, ℝ) I γ t) (x • (1 : ℝ)) := by simp
    _ = x • (mfderiv 𝓘(ℝ, ℝ) I γ t) (1 : ℝ) :=
        (mfderiv 𝓘(ℝ, ℝ) I γ t).map_smul x (1 : ℝ)
    _ = x • curveVelocity I γ t := by rw [curveVelocity_apply]

variable
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]

omit [FiniteDimensional ℝ E] [IsManifold I ∞ M]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)] in
theorem mem_ball_smul_of_norm_one {p : M} {v : TangentSpace I p} (hv : ‖v‖ = 1)
    {t R : ℝ} (ht : |t| < R) :
    t • v ∈ Metric.ball (0 : TangentSpace I p) R := by
  rw [mem_ball_zero_iff, norm_smul, Real.norm_eq_abs, hv, mul_one]; exact ht

theorem isNormalDomain_ball_of_lt_inj [CompleteSpace M] [IsRiemannianManifold I M]
    [I.Boundaryless] {R : ℝ} (hR_pos : 0 < R) (hR_inj : ENNReal.ofReal R < injectivityRadius I M)
    (x : M) :
    IsNormalDomain I M x (Metric.ball 0 R) :=
  isNormalDomain_ball_of_lt_injectivityRadiusAt hR_pos
    (hR_inj.trans_le (injectivityRadius_le_injectivityRadiusAt x))

theorem norm_curveVelocity_riemannianExp_smul_zero
    [I.Boundaryless] (p : M) (v : TangentSpace I p) :
    ‖curveVelocity I (fun t : ℝ ↦ riemannianExp I M p (t • v)) 0‖ = ‖v‖ := by
  have h0 : riemannianExp I M p ((0 : ℝ) • v) = p := by simp
  have h1 : curveVelocity I (fun t : ℝ ↦ riemannianExp I M p (t • v)) 0 = v :=
    curveVelocity_riemannianExp_smul_zero p v
  have hcast : ∀ (q : M) (hq : q = p) (w : TangentSpace I q),
      w = v → ‖w‖ = ‖v‖ := fun q hq w hw ↦ by subst hq; rw [hw]
  exact hcast _ h0 _ h1

/-- Shifting a global geodesic curve `γ` by `τ : ℝ` yields a global geodesic curve with initial
velocity `curveVelocity I γ τ`. -/
theorem isGeodesicCurve_shift {γ : ℝ → M} (hγ : IsGeodesicCurve I γ) (τ : ℝ) :
    IsGeodesicCurve I (fun t : ℝ ↦ γ (τ + t)) ∧
      curveVelocity I (fun t : ℝ ↦ γ (τ + t)) 0 = curveVelocity I γ τ := by
  have hgeo : IsGeodesicCurve I (fun t : ℝ ↦ γ (τ + t)) := by
    simpa [Function.comp_def, one_mul, add_comm] using hγ.comp_affine 1 τ
  have hd : HasDerivAt (fun t : ℝ ↦ τ + t) 1 0 := by
    simpa using (hasDerivAt_id' (0 : ℝ)).const_add τ
  have hmd : MDifferentiableAt 𝓘(ℝ, ℝ) I γ (τ + 0) :=
    ((isGeodesicCurveOn_univ.mpr hγ).mdifferentiableOn (τ + 0) (mem_univ _)).mdifferentiableAt
      Filter.univ_mem
  have hcomp := curveVelocity_comp (I := I) (γ := γ) hd hmd
  rw [Function.comp_def, one_smul, add_zero] at hcomp
  exact ⟨hgeo, hcomp⟩

section GeodesicHelpers

variable [I.Boundaryless]

theorem dist_riemannianExp_smul_of_norm_one [IsRiemannianManifold I M] {p : M} {R : ℝ}
    (hU : IsNormalDomain I M p (Metric.ball 0 R)) {v : TangentSpace I p} (hv : ‖v‖ = 1)
    {t : ℝ} (ht : |t| < R) :
    dist p (riemannianExp I M p (t • v)) = |t| := by
  rw [hU.dist_riemannianExp_eq_of_mem_ball Subset.rfl (mem_ball_smul_of_norm_one hv ht),
    norm_smul, Real.norm_eq_abs, hv, mul_one]

/-- A global geodesic curve `γ : ℝ → M` equals
`t ↦ riemannianExp I M (γ 0) (t • curveVelocity I γ 0)` everywhere on `ℝ`. -/
theorem eq_riemannianExp_smul_of_isGeodesicCurve {γ : ℝ → M} (hγ : IsGeodesicCurve I γ)
    (t : ℝ) :
    γ t = riemannianExp I M (γ 0) (t • curveVelocity I γ 0) := by
  have hfrom : IsGeodesicCurveOnFrom I γ univ (γ 0) (curveVelocity I γ 0) := by
    simpa only [curveVelocityWithin_univ] using
      (isGeodesicCurveOn_univ.mpr hγ).isGeodesicCurveOnFrom (mem_univ (0 : ℝ))
  rw [riemannianExp_smul]
  exact (hfrom.eq_maximalGeodesic_of_univ t).symm

/-- Reparametrizing a unit-speed global geodesic `γ` from `γ t₀ = p` produces a unit tangent vector
`w : TangentSpace I p` such that `γ (t₀ + s) = riemannianExp I M p (s • w)` for all `s : ℝ`. -/
theorem exists_unit_tangent_shift {γ : ℝ → M}
    (hγ : IsGeodesicCurve I γ) (hspeed : ‖curveVelocity I γ 0‖ = 1) {t₀ : ℝ} {p : M}
    (ht₀ : γ t₀ = p) :
    ∃ w : TangentSpace I p, ‖w‖ = 1 ∧ ∀ s : ℝ, γ (t₀ + s) = riemannianExp I M p (s • w) := by
  obtain ⟨hδ_geo, hδ_vel⟩ := isGeodesicCurve_shift hγ t₀
  refine ⟨ht₀ ▸ curveVelocity I γ t₀, ?_, fun s ↦ ?_⟩
  · have hcast : ∀ (q : M) (hq : q = p) (v : TangentSpace I q),
        ‖(hq ▸ v : TangentSpace I p)‖ = ‖v‖ := fun q hq v ↦ by subst hq; rfl
    rw [hcast (γ t₀) ht₀, ← hγ.norm_curveVelocity_eq 0 t₀, hspeed]
  · have h1 := eq_riemannianExp_smul_of_isGeodesicCurve hδ_geo s
    have h0 : γ (t₀ + 0) = γ t₀ := by rw [add_zero]
    have htr : ∀ (q₁ q₂ : M) (h1 : q₁ = q₂) (h2 : q₂ = p) (v₁ : TangentSpace I q₁)
        (v₂ : TangentSpace I q₂), v₁ = v₂ →
        riemannianExp I M q₁ (s • v₁) =
          riemannianExp I M p (s • (h2 ▸ v₂ : TangentSpace I p)) := by
      intro q₁ q₂ h1 h2 v₁ v₂ hv; subst h1; subst h2; rw [hv]
    rw [h1, htr _ _ h0 ht₀ _ _ hδ_vel]

/-- On a complete Riemannian manifold, the radial ray `t ↦ riemannianExp I M p (t • v)` is a
global geodesic curve with initial velocity `v`. -/
theorem isGeodesicCurve_riemannianExp_smul [CompleteSpace M] [IsRiemannianManifold I M]
    (p : M) (v : TangentSpace I p) :
    IsGeodesicCurve I (fun t : ℝ ↦ riemannianExp I M p (t • v)) :=
  isGeodesicCurveOn_univ.mp
    ((isGeodesicCurveOnFrom_maximalGeodesic_univ (I := I) p v).isGeodesicCurveOn.congr
      fun t _ ↦ riemannianExp_smul p v t)

/-- Along a unit-speed geodesic `γ` passing through `p` at `t₀ ∈ [0, L]` and staying inside a
normal ball `Metric.ball p R` on `[0, L]`, we have `dist p (γ t) = |t - t₀|` for all `t ∈ [0, L]`.
-/
theorem dist_eq_abs_sub_of_mem_normalBall [IsRiemannianManifold I M] {p : M} {R L t₀ : ℝ}
    (hU : IsNormalDomain I M p (Metric.ball 0 R)) (hR : 0 < R)
    {γ : ℝ → M} (hγ : IsGeodesicCurve I γ) (hspeed : ‖curveVelocity I γ 0‖ = 1)
    (hγ_ball : ∀ t ∈ Icc 0 L, γ t ∈ Metric.ball p R) (ht₀ : t₀ ∈ Icc 0 L) (ht₀_eq : γ t₀ = p)
    {t : ℝ} (ht : t ∈ Icc 0 L) :
    dist p (γ t) = |t - t₀| := by
  let _ : IsManifold I 2 M := IsManifold.of_le (n := ∞) (by simp)
  let _ : IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x) :=
    IsContMDiffRiemannianBundle.of_le (n := ∞) (by simp)
  obtain ⟨w, hw_norm, hδ_exp⟩ := exists_unit_tangent_shift hγ hspeed ht₀_eq
  have hγ_s : γ t = riemannianExp I M p ((t - t₀) • w) := by
    have h1 := hδ_exp (t - t₀); rwa [add_sub_cancel] at h1
  have habs_lt : |t - t₀| < R := by
    by_contra hge
    push Not at hge
    have hs_pos : 0 < |t - t₀| := hR.trans_le hge
    set c : ℝ := R / |t - t₀|
    have hc_pos : 0 < c := div_pos hR hs_pos
    have hc_le : c ≤ 1 := (div_le_one hs_pos).mpr hge
    set u_mid : ℝ := t₀ + c * (t - t₀)
    have hu_mid_mem : u_mid ∈ Icc 0 L := ⟨by nlinarith [ht₀.1, ht.1], by nlinarith [ht₀.2, ht.2]⟩
    have hball_mid : dist p (γ u_mid) < R := by
      simpa only [dist_comm] using Metric.mem_ball.mp (hγ_ball u_mid hu_mid_mem)
    have hcont : ContinuousAt
        (fun ε : ℝ ↦ dist p (riemannianExp I M p ((ε * (t - t₀)) • w))) c := by
      have hγ_cont : Continuous γ :=
        (contMDiffOn_univ.mp (isGeodesicCurveOn_univ.mpr hγ).contMDiffOn).continuous
      exact ((continuous_const.dist (hγ_cont.comp
        (continuous_const.add (continuous_id.mul continuous_const)))).continuousAt).congr
        (Filter.Eventually.of_forall fun ε ↦ by
          change dist p (γ (t₀ + ε * (t - t₀))) = _; rw [hδ_exp])
    have hlim : Tendsto (fun ε : ℝ ↦ dist p (riemannianExp I M p ((ε * (t - t₀)) • w)))
        (𝓝[<] c) (𝓝 (dist p (γ u_mid))) := by
      simpa only [u_mid, hδ_exp] using hcont.tendsto.mono_left nhdsWithin_le_nhds
    have hlim_R : Tendsto (fun ε : ℝ ↦ dist p (riemannianExp I M p ((ε * (t - t₀)) • w)))
        (𝓝[<] c) (𝓝 (c * |t - t₀|)) := by
      have hlin : Tendsto (fun ε : ℝ ↦ ε * |t - t₀|) (𝓝[<] c) (𝓝 (c * |t - t₀|)) :=
        ((continuous_id.mul continuous_const).continuousAt.tendsto).mono_left nhdsWithin_le_nhds
      refine hlin.congr' (Filter.mem_of_superset (Ioo_mem_nhdsLT hc_pos) fun ε hε ↦ ?_)
      change ε * |t - t₀| = dist p (riemannianExp I M p ((ε * (t - t₀)) • w))
      have hlt : |ε * (t - t₀)| < R := by
        rw [abs_mul, abs_of_pos hε.1]
        have := mul_lt_mul_of_pos_right hε.2 hs_pos
        rwa [div_mul_cancel₀ _ hs_pos.ne'] at this
      rw [dist_riemannianExp_smul_of_norm_one hU hw_norm hlt, abs_mul, abs_of_pos hε.1]
    have heq := tendsto_nhds_unique hlim hlim_R
    rw [div_mul_cancel₀ _ hs_pos.ne'] at heq
    linarith
  rw [hγ_s, dist_riemannianExp_smul_of_norm_one hU hw_norm habs_lt]

end GeodesicHelpers

/-- Second derivative of `t ↦ f (γ t)` along a global geodesic curve `γ` equals the Hessian
`hessian I f (γ t) (curveVelocity I γ t) (curveVelocity I γ t)`. -/
theorem hasDerivAt_secondDeriv_comp_geodesic {f : M → ℝ}
    {γ : ℝ → M} {t : ℝ} (hf : ContMDiffAt I 𝓘(ℝ) 2 f (γ t)) (hγ : IsGeodesicCurve I γ) :
    HasDerivAt (deriv (fun s ↦ f (γ s)))
      (hessian I f (γ t) (curveVelocity I γ t) (curveVelocity I γ t)) t := by
  let _ : IsManifold I 2 M := IsManifold.of_le (n := ∞) (by simp)
  let _ : IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x) :=
    IsContMDiffRiemannianBundle.of_le (n := ∞) (by simp)
  obtain ⟨hδ_geo, hδ_vel⟩ := isGeodesicCurve_shift hγ t
  have h0 : (fun s : ℝ ↦ γ (t + s)) 0 = γ t := by simp
  have hsec := hasDerivAt_deriv_comp_geodesicOn_eq_hessian hf Filter.univ_mem
    (isGeodesicCurveOn_univ.mpr hδ_geo) h0
  have h1 : deriv (f ∘ fun s : ℝ ↦ γ (t + s)) = fun s : ℝ ↦ deriv (fun z ↦ f (γ z)) (t + s) := by
    funext s
    have hcomp : (f ∘ fun w : ℝ ↦ γ (t + w)) = fun w : ℝ ↦ f (γ (t + w)) := rfl
    rw [hcomp, deriv_comp_const_add (fun z ↦ f (γ z))]
  have hcast_vel : (h0 ▸ curveVelocity I (fun s : ℝ ↦ γ (t + s)) 0 :
      TangentSpace I (γ t)) = curveVelocity I γ t := by
    have htr : ∀ (q : M) (hq : q = γ t) (v : TangentSpace I q),
        v = curveVelocity I γ t → (hq ▸ v : TangentSpace I (γ t)) = curveVelocity I γ t := by
      intro q hq v hv; subst hq; exact hv
    exact htr _ h0 _ hδ_vel
  rw [h1, hcast_vel] at hsec
  have hsub : HasDerivAt (fun z : ℝ ↦ z - t) 1 t := by
    simpa using (hasDerivAt_id' t).sub_const t
  have hcomp2 := hsec.comp_of_eq t hsub (sub_self t).symm
  simp only [Function.comp_def, add_sub_cancel, mul_one] at hcomp2
  exact hcomp2

section GeodesicHelpers

variable [I.Boundaryless]

/-- Along a unit-speed geodesic `γ` staying inside a normal ball `Metric.ball p R` and away from
`p` on `[0, L]`, `u(t) = radialDistancePotential Δ (dist p (γ t))` is `C²` on `[0, L]`, has the
chain-rule derivative at `0`, and satisfies `c_Δ ≤ u''(t) + Δ u(t)` on `(0, L)`. -/
theorem radialDistancePotential_comp_geodesic_ode [IsRiemannianManifold I M]
    {Δ R L : ℝ} {p : M} (hΔ : IsSectionalCurvatureLe I M Δ)
    (hU : IsNormalDomain I M p (Metric.ball 0 R))
    (hR_bound : 0 < Δ → R ≤ Real.pi / Real.sqrt Δ)
    {γ : ℝ → M} (hγ : IsGeodesicCurve I γ) (hspeed : ‖curveVelocity I γ 0‖ = 1)
    (hL : 0 < L) (hγ_ball : ∀ t ∈ Icc 0 L, γ t ∈ Metric.ball p R)
    (hγ_ne : ∀ t ∈ Icc 0 L, γ t ≠ p) :
    ContDiffOn ℝ 2 (fun t ↦ radialDistancePotential Δ (dist p (γ t))) (Icc 0 L) ∧
      HasDerivAt (fun t ↦ radialDistancePotential Δ (dist p (γ t)))
        (radialDistancePotentialDeriv Δ (dist p (γ 0)) *
          inner ℝ (mgradient I (dist p) (γ 0)) (curveVelocity I γ 0)) 0 ∧
      ∀ t ∈ Ioo 0 L,
        (if 0 < Δ then Δ else if Δ = 0 then 2 else 0) ≤
          deriv (deriv (fun t ↦ radialDistancePotential Δ (dist p (γ t)))) t +
            Δ * radialDistancePotential Δ (dist p (γ t)) := by
  let _ : IsManifold I 2 M := IsManifold.of_le (n := ∞) (by simp)
  let _ : IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x) :=
    IsContMDiffRiemannianBundle.of_le (n := ∞) (by simp)
  let r : ℝ → ℝ := fun t ↦ dist p (γ t)
  let φ : ℝ → ℝ := radialDistancePotential Δ
  let u : ℝ → ℝ := fun t ↦ φ (r t)
  let c_Δ : ℝ := if 0 < Δ then Δ else if Δ = 0 then 2 else 0
  have hr_pos : ∀ t ∈ Icc 0 L, 0 < r t := fun t ht ↦ dist_pos.mpr (hγ_ne t ht).symm
  have hr_dom : ∀ t ∈ Icc 0 L, 0 < Δ → r t < Real.pi / Real.sqrt Δ := fun t ht hΔ_pos ↦ by
    have hlt : r t < R := by simpa only [r, dist_comm] using Metric.mem_ball.mp (hγ_ball t ht)
    exact hlt.trans_le (hR_bound hΔ_pos)
  have hr_c2 : ∀ t ∈ Icc 0 L, ContDiffAt ℝ 2 r t := fun t ht ↦ by
    have hd_c2 : ContMDiffAt I 𝓘(ℝ) 2 (dist p) (γ t) :=
      (contMDiffAt_dist_of_mem_ball_ne hU (hγ_ball t ht) (hγ_ne t ht)).of_le (by simp)
    have hγ_c2 : ContMDiffAt 𝓘(ℝ, ℝ) I 2 γ t :=
      ((isGeodesicCurveOn_univ.mpr hγ).contMDiffOn t (mem_univ t)).contMDiffAt Filter.univ_mem
    exact contMDiffAt_iff_contDiffAt.mp (hd_c2.comp t hγ_c2)
  have hr_d1 : ∀ t ∈ Icc 0 L,
      HasDerivAt r (inner ℝ (mgradient I (dist p) (γ t)) (curveVelocity I γ t)) t := fun t ht ↦ by
    have hd_md : MDifferentiableAt I 𝓘(ℝ) (dist p) (γ t) :=
      (contMDiffAt_dist_of_mem_ball_ne hU (hγ_ball t ht) (hγ_ne t ht)).mdifferentiableAt (by simp)
    have hγ_md : MDifferentiableAt 𝓘(ℝ, ℝ) I γ t :=
      ((isGeodesicCurveOn_univ.mpr hγ).mdifferentiableOn t (mem_univ t)).mdifferentiableAt
        Filter.univ_mem
    have hm := hasMFDerivAt_iff_hasFDerivAt.mp (hd_md.hasMFDerivAt.comp t hγ_md.hasMFDerivAt)
    refine hasDerivAt_iff_hasFDerivAt.mpr
      (hm.congr_fderiv (ContinuousLinearMap.ext fun (x : ℝ) ↦ ?_))
    change mvfderiv I (dist p) (γ t) ((mfderiv 𝓘(ℝ, ℝ) I γ t) x) =
      x • inner ℝ (mgradient I (dist p) (γ t)) (curveVelocity I γ t)
    rw [mfderiv_curve_apply, map_smul, inner_mgradient, smul_eq_mul]
  have hr_d2 : ∀ t ∈ Ioo 0 L,
      HasDerivAt (deriv r)
        (hessian I (dist p) (γ t) (curveVelocity I γ t) (curveVelocity I γ t)) t := fun t ht ↦
    hasDerivAt_secondDeriv_comp_geodesic
      ((contMDiffAt_dist_of_mem_ball_ne hU (hγ_ball t (Ioo_subset_Icc_self ht))
        (hγ_ne t (Ioo_subset_Icc_self ht))).of_le (by simp)) hγ
  have hu_c2 : ContDiffOn ℝ 2 u (Icc 0 L) := fun t ht ↦
    (((contDiff_radialDistancePotential Δ).of_le (by simp)).contDiffAt.comp t
      (hr_c2 t ht)).contDiffWithinAt
  have hu_d1 : ∀ t ∈ Icc 0 L,
      HasDerivAt u (radialDistancePotentialDeriv Δ (r t) * deriv r t) t := fun t ht ↦
    (hasDerivAt_radialDistancePotential Δ (r t)).comp t ((hr_d1 t ht).deriv ▸ (hr_d1 t ht))
  have hu_d2 : ∀ t ∈ Ioo 0 L,
      HasDerivAt (deriv u)
        (radialDistancePotentialSecondDeriv Δ (r t) * (deriv r t) ^ 2 +
          radialDistancePotentialDeriv Δ (r t) * deriv (deriv r) t) t := fun t ht ↦ by
    have hev : deriv u =ᶠ[𝓝 t] fun s : ℝ ↦ radialDistancePotentialDeriv Δ (r s) * deriv r s := by
      filter_upwards [Icc_mem_nhds ht.1 ht.2] with s hs
      exact (hu_d1 s hs).deriv
    have h1 := (hasDerivAt_radialDistancePotentialDeriv Δ (r t)).comp t
      ((hr_d1 t (Ioo_subset_Icc_self ht)).deriv ▸ hr_d1 t (Ioo_subset_Icc_self ht))
    refine ((h1.mul (hr_d2 t ht)).congr_of_eventuallyEq hev).congr_deriv ?_
    dsimp only [Function.comp_def]; rw [(hr_d2 t ht).deriv]; ring
  refine ⟨hu_c2, ?_, fun t ht ↦ ?_⟩
  · have h0 := hu_d1 0 (left_mem_Icc.mpr hL.le)
    rwa [(hr_d1 0 (left_mem_Icc.mpr hL.le)).deriv] at h0
  · have ht_icc := Ioo_subset_Icc_self ht
    rw [(hu_d2 t ht).deriv, (hr_d2 t ht).deriv]
    have hhess := hessian_dist_ge_curvatureCotangent_sub_sq hU (hγ_ball t ht_icc)
      (hγ_ne t ht_icc) (hr_dom t ht_icc)
      (fun s _ w hli ↦ hΔ _ w _ hli) (curveVelocity I γ t)
    have hspeed_t : ‖curveVelocity I γ t‖ = 1 := by
      rw [← hγ.norm_curveVelocity_eq 0 t, hspeed]
    rw [hspeed_t, one_pow, ← (hr_d1 t ht_icc).deriv] at hhess
    have hmul := mul_le_mul_of_nonneg_left hhess
      (radialDistancePotentialDeriv_pos_of_lt_pi_div_sqrt (hr_pos t ht_icc) (hr_dom t ht_icc)).le
    have hode_phi := radialDistancePotentialSecondDeriv_eq_of_lt_pi_div_sqrt
      (hr_pos t ht_icc) (hr_dom t ht_icc)
    rcases lt_trichotomy 0 Δ with hΔ_pos | rfl | hΔ_neg
    · simp only [hΔ_pos, ↓reduceIte, radialDistancePotential_of_pos hΔ_pos,
        radialDistancePotentialSecondDeriv_of_pos hΔ_pos] at hode_phi ⊢
      nlinarith
    · simp only [lt_irrefl, ↓reduceIte, radialDistancePotential_zero_left,
        radialDistancePotentialSecondDeriv_zero_left, zero_mul, add_zero] at hode_phi ⊢
      nlinarith
    · simp only [hΔ_neg.not_gt, hΔ_neg.ne, ↓reduceIte,
        radialDistancePotential_of_neg hΔ_neg,
        radialDistancePotentialSecondDeriv_of_neg hΔ_neg] at hode_phi ⊢
      nlinarith

/-- Smoothness and second-order ODE `u'' + k² u = k²` for `t ↦ 1 - (A cos(k t) + B sin(k t))`. -/
theorem modelOneSubTrig_spec (k A B : ℝ) :
    ContDiff ℝ 2 (fun t ↦ 1 - (A * Real.cos (k * t) + B * Real.sin (k * t))) ∧
      ∀ t : ℝ, deriv (deriv (fun s ↦ 1 - (A * Real.cos (k * s) + B * Real.sin (k * s)))) t +
        k ^ 2 * (1 - (A * Real.cos (k * t) + B * Real.sin (k * t))) = k ^ 2 := by
  have hc2 : ContDiff ℝ 2 (fun t ↦ 1 - (A * Real.cos (k * t) + B * Real.sin (k * t))) :=
    contDiff_const.sub
      ((contDiff_const.mul (Real.contDiff_cos.comp (contDiff_const.mul contDiff_id))).add
        (contDiff_const.mul (Real.contDiff_sin.comp (contDiff_const.mul contDiff_id))))
  have hd1 : ∀ t : ℝ, HasDerivAt (fun s ↦ 1 - (A * Real.cos (k * s) + B * Real.sin (k * s)))
      (A * k * Real.sin (k * t) - B * k * Real.cos (k * t)) t := fun t ↦ by
    refine ((hasDerivAt_const t (1 : ℝ)).sub ((((hasDerivAt_id' t).const_mul k).cos.const_mul A).add
      (((hasDerivAt_id' t).const_mul k).sin.const_mul B))).congr_deriv ?_; ring
  refine ⟨hc2, fun t ↦ ?_⟩
  have hd1_fn : deriv (fun s ↦ 1 - (A * Real.cos (k * s) + B * Real.sin (k * s))) =
      fun s ↦ A * k * Real.sin (k * s) - B * k * Real.cos (k * s) :=
    funext fun s ↦ (hd1 s).deriv
  have hd2 : HasDerivAt (deriv (fun s ↦ 1 - (A * Real.cos (k * s) + B * Real.sin (k * s))))
      (A * k * (Real.cos (k * t) * k) - B * k * (-Real.sin (k * t) * k)) t := by
    rw [hd1_fn]
    refine ((((hasDerivAt_id' t).const_mul k).sin.const_mul (A * k)).sub
      (((hasDerivAt_id' t).const_mul k).cos.const_mul (B * k))).congr_deriv ?_; ring
  rw [hd2.deriv]; ring

/-- Smoothness and second-order ODE `f'' - k² f = 0` for `t ↦ A cosh(k t) + B sinh(k t)`. -/
theorem modelHyp_spec (k A B : ℝ) :
    ContDiff ℝ 2 (fun t ↦ A * Real.cosh (k * t) + B * Real.sinh (k * t)) ∧
      ∀ t : ℝ, deriv (deriv (fun s ↦ A * Real.cosh (k * s) + B * Real.sinh (k * s))) t -
        k ^ 2 * (A * Real.cosh (k * t) + B * Real.sinh (k * t)) = 0 := by
  have hc2 : ContDiff ℝ 2 (fun t ↦ A * Real.cosh (k * t) + B * Real.sinh (k * t)) :=
    (contDiff_const.mul (Real.contDiff_cosh.comp (contDiff_const.mul contDiff_id))).add
      (contDiff_const.mul (Real.contDiff_sinh.comp (contDiff_const.mul contDiff_id)))
  have hd1 : ∀ t : ℝ, HasDerivAt (fun s ↦ A * Real.cosh (k * s) + B * Real.sinh (k * s))
      (A * k * Real.sinh (k * t) + B * k * Real.cosh (k * t)) t := fun t ↦ by
    refine ((((hasDerivAt_id' t).const_mul k).cosh.const_mul A).add
      (((hasDerivAt_id' t).const_mul k).sinh.const_mul B)).congr_deriv ?_; ring
  refine ⟨hc2, fun t ↦ ?_⟩
  have hd1_fn : deriv (fun s ↦ A * Real.cosh (k * s) + B * Real.sinh (k * s)) =
      fun s ↦ A * k * Real.sinh (k * s) + B * k * Real.cosh (k * s) :=
    funext fun s ↦ (hd1 s).deriv
  have hd2 : HasDerivAt (deriv (fun s ↦ A * Real.cosh (k * s) + B * Real.sinh (k * s)))
      (A * k * (Real.cosh (k * t) * k) + B * k * (Real.sinh (k * t) * k)) t := by
    rw [hd1_fn]
    refine ((((hasDerivAt_id' t).const_mul k).sinh.const_mul (A * k)).add
      (((hasDerivAt_id' t).const_mul k).cosh.const_mul (B * k))).congr_deriv ?_; ring
  rw [hd2.deriv]; ring

/-- Two-point Sturm comparison against a global `C²` model solution `u_mod'' + Δ u_mod = c` when
`u` is `C²` on `[0, L]`, `c ≤ u'' + Δ u` on `(0, L)`, and `u = u_mod` at `0` and `L`:
then `u(t) ≤ u_mod(t)` on `[0, L]`. -/
theorem sturm_compare_le_model {Δ L c : ℝ} {u u_mod : ℝ → ℝ}
    (hL_pos : 0 < L) (hL_bound : 0 < Δ → L < Real.pi / Real.sqrt Δ)
    (hu_c2 : ContDiffOn ℝ 2 u (Icc 0 L)) (hmod_c2 : ContDiff ℝ 2 u_mod)
    (h0 : u_mod 0 = u 0) (hL : u_mod L = u L)
    (hu_ode : ∀ t ∈ Ioo 0 L, c ≤ deriv (deriv u) t + Δ * u t)
    (hmod_ode : ∀ t : ℝ, deriv (deriv u_mod) t + Δ * u_mod t = c) :
    ∀ t ∈ Icc 0 L, u t ≤ u_mod t := by
  let w : ℝ → ℝ := fun t ↦ u_mod t - u t
  have hw_c2 : ContDiffOn ℝ 2 w (Icc 0 L) := hmod_c2.contDiffOn.sub hu_c2
  have hw_ode : ∀ t ∈ Ioo 0 L, deriv (deriv w) t + Δ * w t ≤ 0 := fun t ht ↦ by
    have hev : deriv w =ᶠ[𝓝 t] fun s ↦ deriv u_mod s - deriv u s := by
      filter_upwards [isOpen_Ioo.mem_nhds ht] with s hs
      exact ((hasDerivAt_of_contDiffOn_Ioo hmod_c2.contDiffOn hs).sub
        (hasDerivAt_of_contDiffOn_Ioo hu_c2 hs)).deriv
    have hd2 : HasDerivAt (deriv w) (deriv (deriv u_mod) t - deriv (deriv u) t) t :=
      ((hasDerivAt_deriv_of_contDiffOn_Ioo hmod_c2.contDiffOn ht).sub
        (hasDerivAt_deriv_of_contDiffOn_Ioo hu_c2 ht)).congr_of_eventuallyEq hev
    dsimp only [w]; rw [hd2.deriv]; linarith [hu_ode t ht, hmod_ode t]
  intro t ht
  exact sub_nonneg.mp (sturm_two_point_nonneg hL_pos hL_bound hw_c2
    (sub_eq_zero.mpr h0) (sub_eq_zero.mpr hL) hw_ode t ht)

/-- **Toponogov hinge comparison under an upper sectional curvature bound `K ≤ Δ`.**
Let `Metric.ball 0 R` be a normal domain at `p` (`0 < R`, `0 < Δ → R ≤ π / √Δ`), and let
`γ : ℝ → M` be a unit-speed geodesic (`‖curveVelocity I γ 0‖ = 1`) lying inside `Metric.ball p R`
throughout `[0, L]` (`0 ≤ L`, `0 < Δ → L < π / √Δ`). Setting `a = dist p (γ 0)` and
`c₀ = ⟪mgradient I (dist p) (γ 0), curveVelocity I γ 0⟫`, `dist p (γ L)` satisfies the three
model-space hinge bounds for `0 < Δ`, `Δ = 0`, and `Δ < 0`. -/
theorem toponogov_hinge_upper [IsRiemannianManifold I M] {Δ R L : ℝ} {p : M}
    (hΔ : IsSectionalCurvatureLe I M Δ) (hU : IsNormalDomain I M p (Metric.ball 0 R))
    (hR : 0 < R) (hR_bound : 0 < Δ → R ≤ Real.pi / Real.sqrt Δ)
    {γ : ℝ → M} (hγ : IsGeodesicCurve I γ) (hspeed : ‖curveVelocity I γ 0‖ = 1)
    (hL : 0 ≤ L) (hL_bound : 0 < Δ → L < Real.pi / Real.sqrt Δ)
    (hγ_ball : ∀ t ∈ Icc 0 L, γ t ∈ Metric.ball p R) :
    let a := dist p (γ 0)
    let c₀ : ℝ := inner ℝ (mgradient I (dist p) (γ 0)) (curveVelocity I γ 0)
    (0 < Δ →
      Real.cos (Real.sqrt Δ * dist p (γ L)) ≤
        Real.cos (Real.sqrt Δ * a) * Real.cos (Real.sqrt Δ * L) -
          Real.sin (Real.sqrt Δ * a) * Real.sin (Real.sqrt Δ * L) * c₀) ∧
    (Δ = 0 → a ^ 2 + 2 * a * L * c₀ + L ^ 2 ≤ dist p (γ L) ^ 2) ∧
    (Δ < 0 →
      Real.cosh (Real.sqrt (-Δ) * a) * Real.cosh (Real.sqrt (-Δ) * L) +
        Real.sinh (Real.sqrt (-Δ) * a) * Real.sinh (Real.sqrt (-Δ) * L) * c₀ ≤
        Real.cosh (Real.sqrt (-Δ) * dist p (γ L))) := by
  intro a c₀
  let _ : IsManifold I 2 M := IsManifold.of_le (n := ∞) (by simp)
  let _ : IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x) :=
    IsContMDiffRiemannianBundle.of_le (n := ∞) (by simp)
  by_cases hp_hit : ∃ t₀ ∈ Icc 0 L, γ t₀ = p
  · obtain ⟨t₀, ht₀, ht₀_eq⟩ := hp_hit
    have ha_eq : a = t₀ := by
      dsimp only [a]
      rw [dist_eq_abs_sub_of_mem_normalBall hU hR hγ hspeed hγ_ball ht₀ ht₀_eq
        (left_mem_Icc.mpr hL), zero_sub, abs_neg, abs_of_nonneg ht₀.1]
    have hL_eq : dist p (γ L) = L - t₀ := by
      rw [dist_eq_abs_sub_of_mem_normalBall hU hR hγ hspeed hγ_ball ht₀ ht₀_eq
        (right_mem_Icc.mpr hL), abs_of_nonneg (sub_nonneg.mpr ht₀.2)]
    rcases ht₀.1.eq_or_lt with rfl | ht₀_pos
    · refine ⟨fun _ ↦ ?_, fun _ ↦ ?_, fun _ ↦ ?_⟩ <;> simp [ha_eq, hL_eq]
    · have hc₀_eq : c₀ = -1 := by
        obtain ⟨w, hw_norm, hδ_exp⟩ := exists_unit_tangent_shift hγ hspeed ht₀_eq
        have hγ0_exp : γ 0 = riemannianExp I M p (t₀ • (-w)) := by
          have h1 := hδ_exp (-t₀); simpa only [add_neg_cancel, neg_smul, smul_neg] using h1
        have ht₀_lt : t₀ < R := by
          rw [← ha_eq]; simpa only [a, dist_comm] using
            Metric.mem_ball.mp (hγ_ball 0 (left_mem_Icc.mpr hL))
        have hgrad : mgradient I (dist p) (γ 0) =
            curveVelocity I (fun s : ℝ ↦ riemannianExp I M p (s • (-w))) t₀ := by
          rw [hγ0_exp]
          exact mgradient_dist_eq_curveVelocity hU (by simpa using hw_norm) ht₀_pos ht₀_lt
        have hray_eq : (fun s : ℝ ↦ riemannianExp I M p (s • (-w))) = fun s : ℝ ↦ γ (t₀ - s) := by
          funext s; rw [smul_neg, ← neg_smul, ← hδ_exp (-s), sub_eq_add_neg]
        have hvel_rev : curveVelocity I (fun s : ℝ ↦ γ (t₀ - s)) t₀ = -curveVelocity I γ 0 := by
          have hd : HasDerivAt (fun s : ℝ ↦ t₀ - s) (-1) t₀ := by
            simpa using (hasDerivAt_id' t₀).const_sub t₀
          have hmd : MDifferentiableAt 𝓘(ℝ, ℝ) I γ (t₀ - t₀) :=
            ((isGeodesicCurveOn_univ.mpr hγ).mdifferentiableOn (t₀ - t₀)
              (mem_univ _)).mdifferentiableAt Filter.univ_mem
          have hcomp := curveVelocity_comp (I := I) (γ := γ) hd hmd
          rw [Function.comp_def, sub_self] at hcomp
          exact hcomp.trans (neg_one_smul ℝ _)
        dsimp only [c₀]
        rw [hgrad, hray_eq, hvel_rev, inner_neg_left, real_inner_self_eq_norm_sq, hspeed, one_pow]
      refine ⟨fun _ ↦ ?_, fun _ ↦ ?_, fun _ ↦ ?_⟩
      · rw [ha_eq, hL_eq, hc₀_eq]
        have hsub : Real.sqrt Δ * (L - t₀) = -(Real.sqrt Δ * t₀ - Real.sqrt Δ * L) := by ring
        rw [hsub, Real.cos_neg, Real.cos_sub]; linarith
      · rw [ha_eq, hL_eq, hc₀_eq]
        linarith [show (L - t₀) ^ 2 = t₀ ^ 2 + 2 * t₀ * L * (-1) + L ^ 2 by ring]
      · rw [ha_eq, hL_eq, hc₀_eq]
        have hsub : Real.sqrt (-Δ) * (L - t₀) = -(Real.sqrt (-Δ) * t₀ - Real.sqrt (-Δ) * L) := by
          ring
        rw [hsub, Real.cosh_neg, Real.cosh_sub]; linarith
  · push Not at hp_hit
    rcases hL.eq_or_lt with rfl | hL_pos
    · refine ⟨fun _ ↦ ?_, fun _ ↦ ?_, fun _ ↦ ?_⟩ <;> simp [a]
    · let φ : ℝ → ℝ := radialDistancePotential Δ
      let u : ℝ → ℝ := fun t ↦ φ (dist p (γ t))
      let c_Δ : ℝ := if 0 < Δ then Δ else if Δ = 0 then 2 else 0
      let u_mod : ℝ → ℝ := fun t ↦
        φ a * curvatureCosine Δ t + (radialDistancePotentialDeriv Δ a * c₀) * curvatureSine Δ t +
          if 0 ≤ Δ then φ t else 0
      obtain ⟨hu_c2, hu_d0, hu_ode⟩ := radialDistancePotential_comp_geodesic_ode hΔ hU hR_bound
        hγ hspeed hL_pos hγ_ball hp_hit
      have hu_c2' : ContDiffOn ℝ 2 u (Icc 0 L) := hu_c2
      have humod_c2 : ContDiff ℝ 2 u_mod := by
        have hc1 : ContDiff ℝ 2 (curvatureCosine Δ) := (contDiff_curvatureCosine Δ).of_le (by simp)
        have hc2 : ContDiff ℝ 2 (curvatureSine Δ) := (contDiff_curvatureSine Δ).of_le (by simp)
        have hc3 : ContDiff ℝ 2 (radialDistancePotential Δ) :=
          (contDiff_radialDistancePotential Δ).of_le (by simp)
        by_cases hΔ_nn : 0 ≤ Δ
        · have hfun : u_mod = fun t ↦
              φ a * curvatureCosine Δ t +
                (radialDistancePotentialDeriv Δ a * c₀) * curvatureSine Δ t + φ t :=
            funext fun t ↦ by simp [u_mod, hΔ_nn]
          rw [hfun]; exact ((contDiff_const.mul hc1).add (contDiff_const.mul hc2)).add hc3
        · have hfun : u_mod = fun t ↦
              φ a * curvatureCosine Δ t +
                (radialDistancePotentialDeriv Δ a * c₀) * curvatureSine Δ t :=
            funext fun t ↦ by simp [u_mod, hΔ_nn]
          rw [hfun]; exact (contDiff_const.mul hc1).add (contDiff_const.mul hc2)
      have humod_d1 : ∀ t : ℝ, HasDerivAt u_mod
          (φ a * (-Δ * curvatureSine Δ t) +
            (radialDistancePotentialDeriv Δ a * c₀) * curvatureCosine Δ t +
            if 0 ≤ Δ then radialDistancePotentialDeriv Δ t else 0) t := fun t ↦ by
        have h1 := (hasDerivAt_curvatureCosine Δ t).const_mul (φ a)
        have h2 := (hasDerivAt_curvatureSine Δ t).const_mul (radialDistancePotentialDeriv Δ a * c₀)
        by_cases hΔ_nn : 0 ≤ Δ
        · exact (((h1.add h2).add (hasDerivAt_radialDistancePotential Δ t)).congr_of_eventuallyEq
            (Filter.Eventually.of_forall fun s ↦ by simp [u_mod, φ, hΔ_nn])).congr_deriv
            (by simp [hΔ_nn])
        · exact ((h1.add h2).congr_of_eventuallyEq
            (Filter.Eventually.of_forall fun s ↦ by simp [u_mod, hΔ_nn])).congr_deriv
            (by simp [hΔ_nn])
      have humod_ode : ∀ t : ℝ, deriv (deriv u_mod) t + Δ * u_mod t = c_Δ := fun t ↦ by
        have hd1_fn : deriv u_mod = fun s ↦
            φ a * (-Δ * curvatureSine Δ s) +
              (radialDistancePotentialDeriv Δ a * c₀) * curvatureCosine Δ s +
              if 0 ≤ Δ then radialDistancePotentialDeriv Δ s else 0 :=
          funext fun s ↦ (humod_d1 s).deriv
        have hd2 : HasDerivAt (deriv u_mod)
            (φ a * (-Δ * curvatureCosine Δ t) +
              (radialDistancePotentialDeriv Δ a * c₀) * (-Δ * curvatureSine Δ t) +
              if 0 ≤ Δ then radialDistancePotentialSecondDeriv Δ t else 0) t := by
          rw [hd1_fn]
          have h1 := ((hasDerivAt_curvatureSine Δ t).const_mul (-Δ)).const_mul (φ a)
          have h2 := (hasDerivAt_curvatureCosine Δ t).const_mul
            (radialDistancePotentialDeriv Δ a * c₀)
          by_cases hΔ_nn : 0 ≤ Δ
          · exact (((h1.add h2).add
              (hasDerivAt_radialDistancePotentialDeriv Δ t)).congr_of_eventuallyEq
              (Filter.Eventually.of_forall fun s ↦ by simp [hΔ_nn])).congr_deriv
              (by simp [hΔ_nn])
          · exact ((h1.add h2).congr_of_eventuallyEq
              (Filter.Eventually.of_forall fun s ↦ by simp [hΔ_nn])).congr_deriv
              (by simp [hΔ_nn])
        rw [hd2.deriv]; dsimp only [u_mod]
        by_cases hΔ_nn : 0 ≤ Δ
        · simp only [hΔ_nn, ↓reduceIte]
          rcases hΔ_nn.eq_or_lt with rfl | hΔ_pos
          · simp [φ, c_Δ]
          · simp only [φ, c_Δ, hΔ_pos, ↓reduceIte, radialDistancePotential_of_pos hΔ_pos,
              radialDistancePotentialSecondDeriv_of_pos hΔ_pos]
            ring
        · simp only [hΔ_nn, ↓reduceIte, c_Δ, show ¬ 0 < Δ by linarith, show Δ ≠ 0 by linarith]
          ring
      let w : ℝ → ℝ := fun t ↦ u t - u_mod t
      have hw_c2 : ContDiffOn ℝ 2 w (Icc 0 L) := hu_c2'.sub humod_c2.contDiffOn
      have hw0 : w 0 = 0 := by simp [w, u, u_mod, a, φ]
      have hw_diff0 : DifferentiableAt ℝ w 0 := (hu_d0.sub (humod_d1 0)).differentiableAt
      have hw'0 : deriv w 0 = 0 := by
        have hd := (hu_d0.sub (humod_d1 0)).deriv
        change deriv ((fun t ↦ radialDistancePotential Δ (dist p (γ t))) - u_mod) 0 = 0
        rw [hd]; simp [a, c₀]
      have hw_ode : ∀ t ∈ Ioo 0 L, 0 ≤ deriv (deriv w) t + Δ * w t := fun t ht ↦ by
        have hev : deriv w =ᶠ[𝓝 t] fun s ↦ deriv u s - deriv u_mod s := by
          filter_upwards [isOpen_Ioo.mem_nhds ht] with s hs
          have hd := ((hasDerivAt_of_contDiffOn_Ioo hu_c2' hs).sub (humod_d1 s)).deriv
          rw [(humod_d1 s).deriv]; exact hd
        have hd2 : HasDerivAt (deriv w) (deriv (deriv u) t - deriv (deriv u_mod) t) t :=
          ((hasDerivAt_deriv_of_contDiffOn_Ioo hu_c2' ht).sub
            (hasDerivAt_deriv_of_contDiffOn_Ioo humod_c2.contDiffOn ht)).congr_of_eventuallyEq hev
        dsimp only [w]; rw [hd2.deriv]; linarith [hu_ode t ht, humod_ode t]
      have hwL : u_mod L ≤ u L := sub_nonneg.mp (show 0 ≤ u L - u_mod L from
        sturm_comparison_nonneg_of_deriv_zero hL_pos hL_bound hw_c2 hw0 hw_diff0 hw'0
          hw_ode L (right_mem_Icc.mpr hL_pos.le))
      refine ⟨fun hΔ_pos ↦ ?_, fun hΔ_zero ↦ ?_, fun hΔ_neg ↦ ?_⟩
      · have hω : 0 < Real.sqrt Δ := Real.sqrt_pos.mpr hΔ_pos
        dsimp only [u, u_mod, φ] at hwL
        simp only [hΔ_pos.le, ↓reduceIte, radialDistancePotential_of_pos hΔ_pos,
          radialDistancePotentialDeriv_of_pos hΔ_pos, curvatureCosine_of_pos hΔ_pos,
          curvatureSine_of_pos hΔ_pos] at hwL
        have hdiv : (Real.sqrt Δ * Real.sin (Real.sqrt Δ * a) * c₀) *
            (Real.sin (Real.sqrt Δ * L) / Real.sqrt Δ) =
            Real.sin (Real.sqrt Δ * a) * Real.sin (Real.sqrt Δ * L) * c₀ := by
          field_simp [hω.ne']
        linarith
      · subst hΔ_zero
        dsimp only [u, u_mod, φ] at hwL
        simp only [le_rfl, ↓reduceIte, radialDistancePotential_zero_left,
          radialDistancePotentialDeriv_zero_left, curvatureCosine_zero_left,
          curvatureSine_zero_left] at hwL
        linarith
      · have hω : 0 < Real.sqrt (-Δ) := Real.sqrt_pos.mpr (neg_pos.mpr hΔ_neg)
        dsimp only [u, u_mod, φ] at hwL
        simp only [hΔ_neg.not_ge, ↓reduceIte, radialDistancePotential_of_neg hΔ_neg,
          radialDistancePotentialDeriv_of_neg hΔ_neg, curvatureCosine_of_neg hΔ_neg,
          curvatureSine_of_neg hΔ_neg] at hwL
        have hdiv : (Real.sqrt (-Δ) * Real.sinh (Real.sqrt (-Δ) * a) * c₀) *
            (Real.sinh (Real.sqrt (-Δ) * L) / Real.sqrt (-Δ)) =
            Real.sinh (Real.sqrt (-Δ) * a) * Real.sinh (Real.sqrt (-Δ) * L) * c₀ := by
          field_simp [hω.ne']
        linarith

theorem dist_riemannianExp_smul_endpoint_of_mem_Icc [IsRiemannianManifold I M]
    {p q : M} {u : TangentSpace I p} {L t : ℝ} (hu : ‖u‖ = 1) (hL : 0 < L)
    (hexp : riemannianExp I M p (L • u) = q) (hdist : dist p q = L) (ht : t ∈ Icc 0 L) :
    dist (riemannianExp I M p (t • u)) q = L - t := by
  have hmin : dist p (riemannianExp I M p (L • u)) = ‖L • u‖ := by
    rw [hexp, hdist, norm_smul, Real.norm_eq_abs, abs_of_pos hL, hu, mul_one]
  rw [← hexp, dist_riemannianExp_smul_riemannianExp_smul_of_mem_Icc hmin ht
    (right_mem_Icc.mpr hL.le), abs_of_nonpos (sub_nonpos.mpr ht.2), neg_sub, hu, mul_one]

/-- On normal balls `Metric.ball 0 R` at both `q` and `p`, for `p ∈ Metric.ball q R` with
`p ≠ q`, the gradient of `dist p` at `q` equals
`-(dist q p)⁻¹ • riemannianLog I M q (Metric.ball 0 R) p`. -/
theorem mgradient_dist_eq_neg_inv_dist_smul_riemannianLog [IsRiemannianManifold I M] {q p : M}
    {R : ℝ} (hUq : IsNormalDomain I M q (Metric.ball 0 R))
    (hUp : IsNormalDomain I M p (Metric.ball 0 R)) (hp : p ∈ Metric.ball q R) (hne : p ≠ q) :
    mgradient I (dist p) q =
      -((dist q p)⁻¹ • riemannianLog I M q (Metric.ball 0 R) p) := by
  let w : TangentSpace I q := riemannianLog I M q (Metric.ball 0 R) p
  have hw_exp : riemannianExp I M q w = p :=
    riemannianExp_riemannianLog (mem_image_riemannianExp_ball_of_mem_ball hUq hp)
  have hw_norm : ‖w‖ = dist q p := norm_riemannianLog_eq_dist hUq hp
  have hd_pos : 0 < dist q p := dist_pos.mpr hne.symm
  have hd_lt_R : dist q p < R := by
    rw [← hw_norm]
    exact mem_ball_zero_iff.mp (riemannianLog_mem (mem_image_riemannianExp_ball_of_mem_ball hUq hp))
  let u : TangentSpace I q := (dist q p)⁻¹ • w
  have hu_norm : ‖u‖ = 1 := by
    dsimp only [u]
    rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hd_pos, hw_norm,
      inv_mul_cancel₀ hd_pos.ne']
  have hu_exp : riemannianExp I M q (dist q p • u) = p := by
    dsimp only [u]; rw [smul_smul, mul_inv_cancel₀ hd_pos.ne', one_smul, hw_exp]
  have hq_ball : q ∈ Metric.ball p R := by rw [Metric.mem_ball]; exact hd_lt_R
  let ray : ℝ → M := fun s ↦ riemannianExp I M q (s • u)
  have hcomp_Icc : ∀ s ∈ Icc (0 : ℝ) (dist q p), dist p (ray s) = dist q p - s := fun s hs ↦ by
    rw [dist_comm]
    exact dist_riemannianExp_smul_endpoint_of_mem_Icc hu_norm hd_pos hu_exp rfl hs
  have hray0 : ray 0 = q := by simp [ray]
  have hd_md : MDifferentiableAt I 𝓘(ℝ) (dist p) (ray 0) := by
    rw [hray0]
    exact (contMDiffAt_dist_of_mem_ball_ne hUp hq_ball hne.symm).mdifferentiableAt (by simp)
  have hray_md : MDifferentiableAt 𝓘(ℝ, ℝ) I ray 0 :=
    (contMDiffAt_riemannianExp_smul_zero q u).mdifferentiableAt (by simp)
  have hm := hasMFDerivAt_iff_hasFDerivAt.mp (hd_md.hasMFDerivAt.comp 0 hray_md.hasMFDerivAt)
  have hright : HasDerivWithinAt (dist p ∘ ray) (-1) (Icc 0 (dist q p)) 0 :=
    (((hasDerivAt_id' (0 : ℝ)).const_sub (dist q p)).hasDerivWithinAt).congr
      (fun s hs ↦ hcomp_Icc s hs) (hcomp_Icc 0 (left_mem_Icc.mpr hd_pos.le))
  have hderiv_eq : deriv (dist p ∘ ray) 0 = -1 := by
    rw [← (hm.differentiableAt.hasDerivAt.hasDerivWithinAt).derivWithin
      (uniqueDiffOn_Icc hd_pos 0 (left_mem_Icc.mpr hd_pos.le)),
      hright.derivWithin (uniqueDiffOn_Icc hd_pos 0 (left_mem_Icc.mpr hd_pos.le))]
  have hchain_val : deriv (dist p ∘ ray) 0 = inner ℝ (mgradient I (dist p) q) u := by
    have h1 : HasDerivAt (dist p ∘ ray) (inner ℝ (mgradient I (dist p) q) u) 0 := by
      refine (hasDerivAt_iff_hasFDerivAt (f' := inner ℝ (mgradient I (dist p) q) u)).mpr
        (hm.congr_fderiv (ContinuousLinearMap.ext fun (x : ℝ) ↦ ?_))
      change mvfderiv I (dist p) (ray 0) ((mfderiv 𝓘(ℝ, ℝ) I ray 0) x) =
        x • inner ℝ (mgradient I (dist p) q) u
      rw [mfderiv_curve_apply, map_smul, smul_eq_mul]
      congr 1
      have hvel : curveVelocity I ray 0 = u := curveVelocity_riemannianExp_smul_zero q u
      revert hvel
      generalize ray 0 = q' at hray0 ⊢
      subst hray0
      intro hvel
      rw [hvel, ← inner_mgradient]
    exact h1.deriv
  have hdiff_sq : ‖mgradient I (dist p) q + u‖ ^ 2 = 0 := by
    rw [norm_add_sq_real, norm_mgradient_dist_eq_one hUp hq_ball hne.symm, hu_norm,
      ← hchain_val, hderiv_eq]
    ring
  exact eq_neg_of_add_eq_zero_left (norm_eq_zero.mp (sq_eq_zero_iff.mp hdiff_sq))

theorem exists_unit_tangent_log [IsRiemannianManifold I M] {q p : M} {R : ℝ}
    (hUq : IsNormalDomain I M q (Metric.ball 0 R)) (hp : p ∈ Metric.ball q R) (hne : p ≠ q) :
    ∃ u : TangentSpace I q, ‖u‖ = 1 ∧ riemannianExp I M q (dist q p • u) = p ∧
      u = (dist q p)⁻¹ • riemannianLog I M q (Metric.ball 0 R) p := by
  let w : TangentSpace I q := riemannianLog I M q (Metric.ball 0 R) p
  have hd_pos : 0 < dist q p := dist_pos.mpr hne.symm
  have hw_norm : ‖w‖ = dist q p := norm_riemannianLog_eq_dist hUq hp
  have hw_exp : riemannianExp I M q w = p :=
    riemannianExp_riemannianLog (mem_image_riemannianExp_ball_of_mem_ball hUq hp)
  refine ⟨(dist q p)⁻¹ • w, ?_, ?_, rfl⟩
  · rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hd_pos, hw_norm,
      inv_mul_cancel₀ hd_pos.ne']
  · rw [smul_smul, mul_inv_cancel₀ hd_pos.ne', one_smul, hw_exp]

end GeodesicHelpers

end ToponogovHinge

end

end Papers.arxiv_2508_16149
