module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Stefan Henneking, Sreeram Venkat, Omar
   Ghattas, "Goal-Oriented Real-Time Bayesian Inference for Linear Autonomous Dynamical Systems
   With Application to Digital Twins for Tsunami Early Warning", arXiv:2501.14911,
   https://arxiv.org/abs/2501.14911, DOI: https://doi.org/10.1016/j.jcp.2026.114682. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2501_14911.AcousticGravityPDE

import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
public import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.SpecialFunctions.Sqrt
import TauCeti.Analysis.Calculus.Gradient
import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic
import TauCeti.Analysis.InnerProductSpace.Laplacian.Trace
import TauCeti.Analysis.SpecialFunctions.SmoothTransition

/-!
# Smooth 3D Spherical Wave Non-Vacuity Witness on the Ocean Test Domain

Constructs an explicit $C^\infty$ compactly supported radial spherical wave potential on
$\mathbb{R}^3$ centered at $(64, 64, -1)$ below the seafloor, derives the associated velocity,
pressure, and seafloor boundary forcing fields, proves that they satisfy the full classical
coupled acoustic-gravity forward PDE predicate `IsClassicalFwdAcousticGravity` on
`testOceanDomain` up to time horizon $T = 2 / c$, and proves non-vanishing bottom pressure and
seafloor velocity at $(1 / c, (64, 64, 0))$.

## Main declarations

* `Papers.arxiv_2501_14911.sphericalWaveCenter`, `Papers.arxiv_2501_14911.sphericalWavePot`,
  `Papers.arxiv_2501_14911.sphericalWaveVel`, `Papers.arxiv_2501_14911.sphericalWavePress`,
  `Papers.arxiv_2501_14911.sphericalWaveBottomSrc`: smooth 3D spherical wave fields.
* `Papers.arxiv_2501_14911.isClassicalFwdAcousticGravity_sphericalWave`: proof that the
  spherical wave
  solves `IsClassicalFwdAcousticGravity P testOceanDomain (2 / P.soundSpeed)`.
* `Papers.arxiv_2501_14911.sphericalWavePress_active`,
  `Papers.arxiv_2501_14911.sphericalWaveBottomSrc_active`: non-vanishing bottom pressure and
  seafloor
  forcing at $(1 / c, (64, 64, 0))$.

## Source correspondence

* `JCP-tsunami-paper.tex` (Section 3): non-vacuity of `\eq{fwd-pde}` on the 3D test
  domain from Section 5.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2501_14911

open Filter InnerProductSpace Laplacian MeasureTheory Metric Set Topology
open scoped ContDiff Gradient InnerProductSpace

/-! ### 4. Smooth 3D spherical wave non-vacuity witness on `testOceanDomain` -/

section SphericalWaveWitness

/-- Spatial center $x_0 = (64, 64, -1)$ of the spherical wave witness, strictly below the
seafloor $z = 0$. -/
def sphericalWaveCenter : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 ![64, 64, -1]

/-- Smooth spherical potential $\varphi(t, x) = \psi(c t - \|x - x_0\| + 1) / \|x - x_0\|$ built
from `expNegInvGlue`. -/
def sphericalWavePot (P : AcousticGravityParams) (t : ℝ)
    (x : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  expNegInvGlue (P.soundSpeed * t - dist x sphericalWaveCenter + 1) /
    dist x sphericalWaveCenter

/-- Velocity field $u(t, x) = \nabla_x \varphi(t, x)$ of the spherical wave witness. -/
def sphericalWaveVel (P : AcousticGravityParams) (t : ℝ)
    (x : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  gradient (sphericalWavePot P t) x

/-- Pressure field $p(t, x) = -\rho \, \partial_t \varphi(t, x)$ of the spherical wave
witness. -/
def sphericalWavePress (P : AcousticGravityParams) (t : ℝ)
    (x : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  -P.ρ * deriv (fun s ↦ sphericalWavePot P s x) t

/-- Seafloor normal-velocity source $m(t, x) = u(t, x) \cdot n(x)$ of the spherical wave
witness. -/
def sphericalWaveBottomSrc (P : AcousticGravityParams) (t : ℝ)
    (x : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  ⟪sphericalWaveVel P t x, testOceanDomain.outwardNormal x⟫_ℝ

private lemma contDiffAt_dist_center {x : EuclideanSpace ℝ (Fin 3)}
    (hx : x ≠ sphericalWaveCenter) :
    ContDiffAt ℝ ∞ (fun y ↦ dist y sphericalWaveCenter) x := by
  have hr : (fun y ↦ dist y sphericalWaveCenter) = fun y ↦ √(‖y - sphericalWaveCenter‖ ^ 2) :=
    funext fun y ↦ by rw [dist_eq_norm, Real.sqrt_sq (norm_nonneg _)]
  rw [hr]
  have hne : ‖x - sphericalWaveCenter‖ ^ 2 ≠ 0 :=
    pow_ne_zero 2 (norm_ne_zero_iff.mpr (sub_ne_zero.mpr hx))
  exact (Real.contDiffAt_sqrt hne).comp x
    ((contDiff_norm_sq ℝ).contDiffAt.comp x (contDiffAt_id.sub contDiffAt_const))

private lemma contDiffAt_sphericalWavePot (P : AcousticGravityParams) (t : ℝ)
    {x : EuclideanSpace ℝ (Fin 3)} (hx : x ≠ sphericalWaveCenter) :
    ContDiffAt ℝ ∞ (fun q : ℝ × EuclideanSpace ℝ (Fin 3) ↦ sphericalWavePot P q.1 q.2) (t, x) := by
  have hd : ContDiffAt ℝ ∞ (fun q : ℝ × EuclideanSpace ℝ (Fin 3) ↦
      dist q.2 sphericalWaveCenter) (t, x) :=
    (contDiffAt_dist_center hx).comp (t, x) contDiffAt_snd
  have harg : ContDiffAt ℝ ∞ (fun q : ℝ × EuclideanSpace ℝ (Fin 3) ↦
      P.soundSpeed * q.1 - dist q.2 sphericalWaveCenter + 1) (t, x) :=
    ((contDiffAt_const.mul contDiffAt_fst).sub hd).add contDiffAt_const
  exact ((expNegInvGlue.contDiff (n := ⊤)).contDiffAt.comp (t, x) harg).div hd
    (show dist (t, x).2 sphericalWaveCenter ≠ 0 from dist_ne_zero.mpr hx)

private lemma sphericalWave_contDiffAt_vel_press (P : AcousticGravityParams) (t : ℝ)
    {x : EuclideanSpace ℝ (Fin 3)} (hx : x ≠ sphericalWaveCenter) :
    ContDiffAt ℝ ∞ (fun q : ℝ × EuclideanSpace ℝ (Fin 3) ↦ sphericalWaveVel P q.1 q.2) (t, x) ∧
    ContDiffAt ℝ ∞
      (fun q : ℝ × EuclideanSpace ℝ (Fin 3) ↦ sphericalWavePress P q.1 q.2) (t, x) := by
  let Φ : ℝ × EuclideanSpace ℝ (Fin 3) → ℝ := Function.uncurry (sphericalWavePot P)
  have hΦ : ContDiffAt ℝ ∞ Φ (t, x) := contDiffAt_sphericalWavePot P t hx
  have hvel_fd : ContDiffAt ℝ ∞ (fun q : ℝ × EuclideanSpace ℝ (Fin 3) ↦
      fderiv ℝ (fun y ↦ Φ (q.1, y)) q.2) (t, x) := by
    have hcomp : ContDiffAt ℝ ∞ (Function.uncurry fun q : ℝ × EuclideanSpace ℝ (Fin 3) ↦
        fun y : EuclideanSpace ℝ (Fin 3) ↦ Φ (q.1, y)) ((t, x), x) :=
      hΦ.comp ((t, x), x) ((contDiffAt_fst.comp _ contDiffAt_fst).prodMk contDiffAt_snd)
    exact ContDiffAt.fderiv hcomp contDiffAt_snd le_rfl
  have hvel : ContDiffAt ℝ ∞ (fun q : ℝ × EuclideanSpace ℝ (Fin 3) ↦
      sphericalWaveVel P q.1 q.2) (t, x) := by
    have heq : (fun q : ℝ × EuclideanSpace ℝ (Fin 3) ↦ sphericalWaveVel P q.1 q.2) =
        (toDual ℝ (EuclideanSpace ℝ (Fin 3))).symm ∘
          (fun q : ℝ × EuclideanSpace ℝ (Fin 3) ↦ fderiv ℝ (fun y ↦ Φ (q.1, y)) q.2) := rfl
    rw [heq]
    exact ((toDual ℝ (EuclideanSpace ℝ (Fin 3))).symm.contDiff.contDiffAt.of_le le_top).comp
      (t, x) hvel_fd
  have hpress_fd : ContDiffAt ℝ ∞ (fun q : ℝ × EuclideanSpace ℝ (Fin 3) ↦
      fderiv ℝ (fun s ↦ Φ (s, q.2)) q.1) (t, x) := by
    have hcomp : ContDiffAt ℝ ∞ (Function.uncurry fun q : ℝ × EuclideanSpace ℝ (Fin 3) ↦
        fun s : ℝ ↦ Φ (s, q.2)) ((t, x), t) :=
      hΦ.comp ((t, x), t) (contDiffAt_snd.prodMk (contDiffAt_snd.comp _ contDiffAt_fst))
    exact ContDiffAt.fderiv hcomp contDiffAt_fst le_rfl
  have hpress : ContDiffAt ℝ ∞ (fun q : ℝ × EuclideanSpace ℝ (Fin 3) ↦
      sphericalWavePress P q.1 q.2) (t, x) := by
    have heq : (fun q : ℝ × EuclideanSpace ℝ (Fin 3) ↦ sphericalWavePress P q.1 q.2) =
        fun q ↦ -P.ρ * (fderiv ℝ (fun s ↦ Φ (s, q.2)) q.1 1) := by
      ext q
      simp [sphericalWavePress, Φ]
    rw [heq]
    exact contDiffAt_const.mul (hpress_fd.clm_apply contDiffAt_const)
  exact ⟨hvel, hpress⟩

private lemma sphericalWave_vanish_of_lt {P : AcousticGravityParams} {t : ℝ}
    {x : EuclideanSpace ℝ (Fin 3)}
    (hlt : P.soundSpeed * t - dist x sphericalWaveCenter + 1 < 0) :
    sphericalWaveVel P t x = 0 ∧ sphericalWavePress P t x = 0 := by
  have hcont : Continuous fun q : ℝ × EuclideanSpace ℝ (Fin 3) ↦
      P.soundSpeed * q.1 - dist q.2 sphericalWaveCenter + 1 :=
    ((continuous_const.mul continuous_fst).sub
      (continuous_snd.dist continuous_const)).add continuous_const
  have hnhds : {q : ℝ × EuclideanSpace ℝ (Fin 3) |
      P.soundSpeed * q.1 - dist q.2 sphericalWaveCenter + 1 < 0} ∈ 𝓝 (t, x) :=
    (isOpen_lt hcont continuous_const).mem_nhds hlt
  obtain ⟨U, hU, V, hV, hUV⟩ := mem_nhds_prod_iff.mp hnhds
  have hzero_x : (sphericalWavePot P t) =ᶠ[𝓝 x] 0 := by
    filter_upwards [hV] with y hy
    have hlt_y : P.soundSpeed * t - dist y sphericalWaveCenter + 1 < 0 :=
      hUV (mk_mem_prod (mem_of_mem_nhds hU) hy)
    simp [sphericalWavePot, expNegInvGlue.zero_of_nonpos hlt_y.le]
  have hzero_t : (fun s ↦ sphericalWavePot P s x) =ᶠ[𝓝 t] 0 := by
    filter_upwards [hU] with s hs
    have hlt_s : P.soundSpeed * s - dist x sphericalWaveCenter + 1 < 0 :=
      hUV (mk_mem_prod hs (mem_of_mem_nhds hV))
    simp [sphericalWavePot, expNegInvGlue.zero_of_nonpos hlt_s.le]
  refine ⟨?_, ?_⟩
  · have hfd : fderiv ℝ (sphericalWavePot P t) x = 0 := by rw [hzero_x.fderiv_eq]; simp
    simp [sphericalWaveVel, gradient, hfd]
  · simp [sphericalWavePress, hzero_t.deriv_eq]

private lemma laplacian_dist_center {x : EuclideanSpace ℝ (Fin 3)}
    (hx : x ≠ sphericalWaveCenter) :
    ‖gradient (fun y ↦ dist y sphericalWaveCenter) x‖ ^ 2 = 1 ∧
      Δ (fun y ↦ dist y sphericalWaveCenter) x = 2 / dist x sphericalWaveCenter := by
  let x₀ := sphericalWaveCenter
  let q : EuclideanSpace ℝ (Fin 3) → ℝ := fun y ↦ ‖y - x₀‖ ^ 2
  let r : ℝ := dist x x₀
  have hr : 0 < r := dist_pos.mpr hx
  have hq_val : q x = r ^ 2 := by simp [q, r, dist_eq_norm]
  have hq_cd : ContDiff ℝ 2 q :=
    ((contDiff_norm_sq ℝ).comp (contDiff_id.sub contDiff_const)).of_le le_top
  have hgrad_q : HasGradientAt q ((2 : ℝ) • (x - x₀)) x := by
    have h := TauCeti.hasGradientAt_norm_sq_sub x₀ x
    simpa [q] using h
  have hlap_q : Δ q x = 6 := by
    have hshift : q = fun y ↦ (fun z : EuclideanSpace ℝ (Fin 3) ↦ ‖z‖ ^ 2) (y + (-x₀)) := by
      ext y; simp [q, sub_eq_add_neg]
    rw [hshift, congrFun (TauCeti.laplacian_comp_add_right
      (fun z : EuclideanSpace ℝ (Fin 3) ↦ ‖z‖ ^ 2) (-x₀)) x,
      TauCeti.laplacian_norm_sq, finrank_euclideanSpace_fin]
    norm_num
  have hsqrt_cd : ContDiffAt ℝ 2 Real.sqrt (q x) := by
    rw [hq_val]
    exact Real.contDiffAt_sqrt (pow_ne_zero 2 hr.ne')
  have hsqrt_d1 : deriv Real.sqrt (q x) = (2 * r)⁻¹ := by
    rw [hq_val]
    have hhd : HasDerivAt Real.sqrt (2 * √(r ^ 2))⁻¹ (r ^ 2) := by
      convert Real.hasDerivAt_sqrt (pow_ne_zero 2 hr.ne') using 1
      rw [one_div]
    rw [hhd.deriv, Real.sqrt_sq hr.le]
  have hsqrt_d2 : deriv (deriv Real.sqrt) (q x) = -(4 * r ^ 3)⁻¹ := by
    have hev : deriv Real.sqrt =ᶠ[𝓝 (q x)] fun w ↦ (2 * √w)⁻¹ := by
      have hpos : 0 < q x := hq_val ▸ pow_pos hr 2
      filter_upwards [Ioi_mem_nhds hpos] with w hw
      have hhd : HasDerivAt Real.sqrt (2 * √w)⁻¹ w := by
        convert Real.hasDerivAt_sqrt hw.ne' using 1
        rw [one_div]
      exact hhd.deriv
    rw [hev.deriv_eq]
    have h1 : HasDerivAt (fun w ↦ 2 * √w) (2 * (2 * √(q x))⁻¹) (q x) := by
      have hhd : HasDerivAt Real.sqrt (2 * √(q x))⁻¹ (q x) := by
        convert Real.hasDerivAt_sqrt (hq_val ▸ pow_ne_zero 2 hr.ne') using 1
        rw [one_div]
      exact hhd.const_mul 2
    have h2 : HasDerivAt (fun w ↦ (2 * √w)⁻¹)
        (-(2 * (2 * √(q x))⁻¹) / (2 * √(q x)) ^ 2) (q x) := by
      refine h1.inv ?_
      rw [hq_val, Real.sqrt_sq hr.le]
      positivity
    rw [h2.deriv, hq_val, Real.sqrt_sq hr.le]
    field_simp
    norm_num
  have hgrad_r : HasGradientAt (fun y ↦ dist y x₀) (r⁻¹ • (x - x₀)) x := by
    have heq : (fun y ↦ dist y x₀) = Real.sqrt ∘ q :=
      funext fun y ↦ by rw [Function.comp_apply, dist_eq_norm, Real.sqrt_sq (norm_nonneg _)]
    rw [heq]
    have hcomp := (hsqrt_cd.differentiableAt (by norm_num)).hasDerivAt.comp_hasGradientAt hgrad_q
    convert hcomp using 1
    rw [hsqrt_d1, smul_smul]
    congr 1
    field_simp
  refine ⟨?_, ?_⟩
  · rw [hgrad_r.gradient, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hr)]
    have hnx : ‖x - x₀‖ = r := (dist_eq_norm x x₀).symm
    rw [hnx, inv_mul_cancel₀ hr.ne', one_pow]
  · have heq : (fun y ↦ dist y x₀) = Real.sqrt ∘ q :=
      funext fun y ↦ by rw [Function.comp_apply, dist_eq_norm, Real.sqrt_sq (norm_nonneg _)]
    rw [heq, hsqrt_cd.laplacian_comp (hq_cd.contDiffAt), hsqrt_d2, hsqrt_d1, hgrad_q.gradient,
      hlap_q]
    have hnq : ‖(2 : ℝ) • (x - x₀)‖ ^ 2 = 4 * r ^ 2 := by
      rw [norm_smul, Real.norm_ofNat, mul_pow]
      have hnx : ‖x - x₀‖ = r := (dist_eq_norm x x₀).symm
      rw [hnx]; ring
    have hrx : dist x sphericalWaveCenter = r := rfl
    rw [hnq, hrx]
    field_simp
    ring

private lemma laplacian_radial_div_dist {h : ℝ → ℝ} {x : EuclideanSpace ℝ (Fin 3)}
    (hx : x ≠ sphericalWaveCenter) (hh : ContDiff ℝ 2 h) :
    Δ (fun y ↦ h (dist y sphericalWaveCenter) / dist y sphericalWaveCenter) x =
      deriv (deriv h) (dist x sphericalWaveCenter) / dist x sphericalWaveCenter := by
  let x₀ := sphericalWaveCenter
  let r : ℝ := dist x x₀
  have hr : 0 < r := dist_pos.mpr hx
  let G : ℝ → ℝ := fun ρ ↦ h ρ / ρ
  have hG_cd : ContDiffAt ℝ 2 G r := (hh.contDiffAt).div contDiffAt_id hr.ne'
  have hh_d1 : Differentiable ℝ h := hh.differentiable (by norm_num)
  have hh_d2 : Differentiable ℝ (deriv h) := hh.differentiable_deriv_two
  have hG_d1 : deriv G =ᶠ[𝓝 r] fun ρ ↦ (deriv h ρ * ρ - h ρ) / ρ ^ 2 := by
    filter_upwards [Ioi_mem_nhds hr] with ρ hρ
    have hG_at : HasDerivAt G ((deriv h ρ * ρ - h ρ * 1) / ρ ^ 2) ρ :=
      (hh_d1 ρ).hasDerivAt.div (hasDerivAt_id ρ) hρ.ne'
    simpa [mul_one] using hG_at.deriv
  have hG_d1_val : deriv G r = (deriv h r * r - h r) / r ^ 2 := hG_d1.self_of_nhds
  have hG_d2 : deriv (deriv G) r =
      (deriv (deriv h) r * r ^ 2 - 2 * deriv h r * r + 2 * h r) / r ^ 3 := by
    rw [hG_d1.deriv_eq]
    have hnum : HasDerivAt (fun ρ ↦ deriv h ρ * ρ - h ρ)
        ((deriv (deriv h) r * r + deriv h r * 1) - deriv h r) r :=
      (((hh_d2 r).hasDerivAt.mul (hasDerivAt_id r)).sub (hh_d1 r).hasDerivAt)
    have hden : HasDerivAt (fun ρ : ℝ ↦ ρ ^ 2) (2 * r) r := by
      simpa using hasDerivAt_pow 2 r
    have hdiv : HasDerivAt (fun ρ ↦ (deriv h ρ * ρ - h ρ) / ρ ^ 2)
        (((deriv (deriv h) r * r + deriv h r * 1 - deriv h r) * r ^ 2 -
          (deriv h r * r - h r) * (2 * r)) / (r ^ 2) ^ 2) r :=
      hnum.div hden (pow_ne_zero 2 hr.ne')
    rw [hdiv.deriv]
    field_simp
    ring
  obtain ⟨hgrad_norm, hlap_r⟩ := laplacian_dist_center hx
  have hr_cd : ContDiffAt ℝ 2 (fun y ↦ dist y x₀) x := (contDiffAt_dist_center hx).of_le (by simp)
  have heq : (fun y ↦ h (dist y x₀) / dist y x₀) = G ∘ fun y ↦ dist y x₀ := rfl
  have hrx : dist x sphericalWaveCenter = r := rfl
  rw [heq, hG_cd.laplacian_comp hr_cd, hG_d2, hG_d1_val, hgrad_norm, hlap_r, hrx]
  field_simp
  ring

private lemma sphericalWave_bulk_eqs (P : AcousticGravityParams) {t : ℝ}
    {x : EuclideanSpace ℝ (Fin 3)} (hx : x ≠ sphericalWaveCenter) :
    P.ρ • timeDeriv (sphericalWaveVel P) t x + spatialGrad (sphericalWavePress P) t x = 0 ∧
    P.bulkMod⁻¹ * timeDeriv (sphericalWavePress P) t x +
      spatialDiv (sphericalWaveVel P) t x = 0 := by
  let Φ : ℝ × EuclideanSpace ℝ (Fin 3) → ℝ := Function.uncurry (sphericalWavePot P)
  have hΦ : ContDiffAt ℝ ∞ Φ (t, x) := contDiffAt_sphericalWavePot P t hx
  have hΦ2 : ContDiffAt ℝ 2 Φ (t, x) := hΦ.of_le (by simp)
  have hvel_cd := (sphericalWave_contDiffAt_vel_press P t hx).1
  refine ⟨?_, ?_⟩
  · refine ext_inner_right ℝ fun w ↦ ?_
    rw [inner_zero_left, inner_add_left, inner_smul_left]
    have h_vel_t : DifferentiableAt ℝ (fun s ↦ sphericalWaveVel P s x) t :=
      (hvel_cd.comp t (contDiffAt_id.prodMk contDiffAt_const)).differentiableAt (by simp)
    have h_inner_td : ⟪timeDeriv (sphericalWaveVel P) t x, w⟫_ℝ =
        deriv (fun s ↦ ⟪sphericalWaveVel P s x, w⟫_ℝ) t := by
      rw [timeDeriv_apply]
      have hhd := ((innerSL ℝ w).hasFDerivAt.comp_hasDerivAt t h_vel_t.hasDerivAt)
      simpa only [Function.comp_def, innerSL_apply_apply, real_inner_comm w] using hhd.deriv.symm
    have hev_t : (fun s ↦ ⟪sphericalWaveVel P s x, w⟫_ℝ) =ᶠ[𝓝 t]
        fun s ↦ fderiv ℝ Φ (s, x) (0, w) := by
      have hdiff_ev : ∀ᶠ s in 𝓝 t, DifferentiableAt ℝ Φ (s, x) := by
        have hopen : ∀ᶠ q in 𝓝 (t, x), ContDiffAt ℝ 2 Φ q := hΦ2.eventually (by simp)
        exact ((continuous_id.prodMk continuous_const).continuousAt.eventually hopen).mono
          fun s hs ↦ hs.differentiableAt (by norm_num)
      filter_upwards [hdiff_ev] with s hs
      rw [sphericalWaveVel, real_inner_comm, inner_gradient_right]
      have hslice : (sphericalWavePot P s) = Φ ∘ fun y ↦ (s, y) := rfl
      rw [hslice, (hs.hasFDerivAt.comp x (hasFDerivAt_prodMk_right s x)).fderiv]
      rfl
    have h_t_snd : deriv (fun s ↦ fderiv ℝ Φ (s, x) (0, w)) t =
        fderiv ℝ (fderiv ℝ Φ) (t, x) (1, 0) (0, w) := by
      have hD : HasFDerivAt (fderiv ℝ Φ) (fderiv ℝ (fderiv ℝ Φ) (t, x)) (t, x) :=
        ((hΦ2.fderiv_right (m := (1 : ℕ)) (by norm_num)).differentiableAt one_ne_zero).hasFDerivAt
      have hcomp := (ContinuousLinearMap.apply ℝ ℝ ((0 : ℝ), w)).hasFDerivAt.comp t
        (hD.comp t (hasFDerivAt_prodMk_left t x))
      have hderiv := hcomp.hasDerivAt.deriv
      simpa [Function.comp_def] using hderiv
    have hev_x : (fun y ↦ deriv (fun s ↦ Φ (s, y)) t) =ᶠ[𝓝 x]
        fun y ↦ fderiv ℝ Φ (t, y) (1, 0) := by
      have hdiff_ev : ∀ᶠ y in 𝓝 x, DifferentiableAt ℝ Φ (t, y) := by
        have hopen : ∀ᶠ q in 𝓝 (t, x), ContDiffAt ℝ 2 Φ q := hΦ2.eventually (by simp)
        exact ((continuous_const.prodMk continuous_id).continuousAt.eventually hopen).mono
          fun y hy ↦ hy.differentiableAt (by norm_num)
      filter_upwards [hdiff_ev] with y hy
      have hslice : (fun s ↦ Φ (s, y)) = Φ ∘ fun s ↦ (s, y) := rfl
      rw [hslice, ← fderiv_apply_one_eq_deriv]
      rw [(hy.hasFDerivAt.comp t (hasFDerivAt_prodMk_left t y)).fderiv]
      rfl
    have h_x_snd : fderiv ℝ (fun y ↦ fderiv ℝ Φ (t, y) (1, 0)) x w =
        fderiv ℝ (fderiv ℝ Φ) (t, x) (0, w) (1, 0) := by
      have hD : HasFDerivAt (fderiv ℝ Φ) (fderiv ℝ (fderiv ℝ Φ) (t, x)) (t, x) :=
        ((hΦ2.fderiv_right (m := (1 : ℕ)) (by norm_num)).differentiableAt one_ne_zero).hasFDerivAt
      have hcomp : HasFDerivAt (fun y ↦ fderiv ℝ Φ (t, y) (1, 0))
          ((ContinuousLinearMap.apply ℝ ℝ ((1 : ℝ), (0 : EuclideanSpace ℝ (Fin 3)))) ∘SL
            fderiv ℝ (fderiv ℝ Φ) (t, x) ∘SL
            ContinuousLinearMap.inr ℝ ℝ (EuclideanSpace ℝ (Fin 3))) x :=
        (ContinuousLinearMap.apply ℝ ℝ
          ((1 : ℝ), (0 : EuclideanSpace ℝ (Fin 3)))).hasFDerivAt.comp x
          (hD.comp x (hasFDerivAt_prodMk_right t x))
      rw [hcomp.fderiv]
      rfl
    have hsymm : fderiv ℝ (fderiv ℝ Φ) (t, x) (1, 0) (0, w) =
        fderiv ℝ (fderiv ℝ Φ) (t, x) (0, w) (1, 0) :=
      (hΦ2.isSymmSndFDerivAt (by simp)).eq (1, 0) (0, w)
    have h_grad_p : ⟪spatialGrad (sphericalWavePress P) t x, w⟫_ℝ =
        -P.ρ * fderiv ℝ (fderiv ℝ Φ) (t, x) (0, w) (1, 0) := by
      rw [spatialGrad_apply, real_inner_comm, inner_gradient_right]
      have hfun : sphericalWavePress P t = (-P.ρ) • fun y ↦ deriv (fun s ↦ Φ (s, y)) t := rfl
      rw [hfun, fderiv_const_smul_field]
      simp only [Pi.smul_apply, FunLike.coe_smul, smul_eq_mul, starRingEnd_apply, star_trivial,
        hev_x.fderiv_eq, h_x_snd]
    rw [h_inner_td, hev_t.deriv_eq, h_t_snd, hsymm, h_grad_p]
    simp only [starRingEnd_apply, star_trivial]
    ring
  · let r : ℝ := dist x sphericalWaveCenter
    let f := expNegInvGlue
    let c := P.soundSpeed
    have hf2 : ContDiff ℝ 2 f := expNegInvGlue.contDiff (n := 2)
    have hf_d1 : Differentiable ℝ f := hf2.differentiable (by norm_num)
    have hf_d2 : Differentiable ℝ (deriv f) := hf2.differentiable_deriv_two
    have hpot_t : ∀ s, sphericalWavePot P s x = f (c * s - r + 1) / r := fun _ ↦ rfl
    have h_d1 : ∀ s, deriv (fun τ ↦ sphericalWavePot P τ x) s =
        c * deriv f (c * s - r + 1) / r := by
      intro s
      have heq : (fun τ ↦ sphericalWavePot P τ x) = fun τ ↦ f (c * τ - r + 1) / r :=
        funext hpot_t
      rw [heq]
      have harg : HasDerivAt (fun τ : ℝ ↦ c * τ - r + 1) c s := by
        simpa using (((hasDerivAt_id s).const_mul c).sub_const r).add_const 1
      have hcomp : HasDerivAt (fun τ : ℝ ↦ f (c * τ - r + 1) / r)
          (deriv f (c * s - r + 1) * c / r) s :=
        ((hf_d1 _).hasDerivAt.comp s harg).div_const r
      rw [hcomp.deriv]
      ring
    have h_d2 : timeDeriv (sphericalWavePress P) t x =
        -P.ρ * (c ^ 2 * deriv (deriv f) (c * t - r + 1) / r) := by
      rw [timeDeriv_apply]
      have hfun : (fun s ↦ sphericalWavePress P s x) =
          fun s ↦ -P.ρ * (c * deriv f (c * s - r + 1) / r) := by
        ext s; simp [sphericalWavePress, h_d1 s]
      rw [hfun]
      have harg : HasDerivAt (fun s : ℝ ↦ c * s - r + 1) c t := by
        simpa using (((hasDerivAt_id t).const_mul c).sub_const r).add_const 1
      have hcomp : HasDerivAt (fun s : ℝ ↦ -P.ρ * (c * deriv f (c * s - r + 1) / r))
          (-P.ρ * (c * (deriv (deriv f) (c * t - r + 1) * c) / r)) t :=
        ((((hf_d2 _).hasDerivAt.comp t harg).const_mul c).div_const r).const_mul (-P.ρ)
      rw [hcomp.deriv]
      ring
    let h : ℝ → ℝ := fun ρ ↦ f (c * t - ρ + 1)
    have hh2 : ContDiff ℝ 2 h :=
      hf2.comp ((contDiff_const.sub contDiff_id).add contDiff_const)
    have hdiv_lap : spatialDiv (sphericalWaveVel P) t x =
        Δ (fun y ↦ h (dist y sphericalWaveCenter) / dist y sphericalWaveCenter) x := by
      have hvel : sphericalWaveVel P t =
          gradient (fun y ↦ h (dist y sphericalWaveCenter) / dist y sphericalWaveCenter) := rfl
      rw [spatialDiv_apply, hvel, TauCeti.PDE.pointwiseDiv_apply,
        TauCeti.laplacian_eq_trace_iteratedGradientChain_one,
        TauCeti.iteratedGradientChain_succ, TauCeti.iteratedGradientChain_zero]
    have h_lap_val : Δ (fun y ↦ h (dist y sphericalWaveCenter) / dist y sphericalWaveCenter) x =
        deriv (deriv h) r / r :=
      laplacian_radial_div_dist hx hh2
    have h_hd2 : deriv (deriv h) r = deriv (deriv f) (c * t - r + 1) := by
      have h1 : deriv h = fun ρ ↦ -deriv f (c * t - ρ + 1) := by
        ext ρ
        have harg : HasDerivAt (fun u : ℝ ↦ c * t - u + 1) (-1) ρ := by
          simpa using ((hasDerivAt_id ρ).const_sub (c * t)).add_const 1
        have hcmp : HasDerivAt (fun u : ℝ ↦ f (c * t - u + 1)) (deriv f (c * t - ρ + 1) * (-1)) ρ :=
          (hf_d1 _).hasDerivAt.comp ρ harg
        change deriv (fun u ↦ f (c * t - u + 1)) ρ = -deriv f (c * t - ρ + 1)
        rw [hcmp.deriv]; ring
      rw [h1]
      have harg : HasDerivAt (fun u : ℝ ↦ c * t - u + 1) (-1) r := by
        simpa using ((hasDerivAt_id r).const_sub (c * t)).add_const 1
      have hcmp : HasDerivAt (fun u : ℝ ↦ -deriv f (c * t - u + 1))
          (-(deriv (deriv f) (c * t - r + 1) * (-1))) r :=
        ((hf_d2 _).hasDerivAt.comp r harg).neg
      rw [hcmp.deriv]; ring
    rw [h_d2, hdiv_lap, h_lap_val, h_hd2, P.bulkMod_eq_ρ_mul_soundSpeed_sq]
    have hρ : P.ρ ≠ 0 := P.ρ_pos.ne'
    have hc : P.soundSpeed ≠ 0 := P.soundSpeed_pos.ne'
    dsimp only [c]
    field_simp
    ring

/-- The smooth 3D spherical wave `(sphericalWaveVel P, sphericalWavePress P, 0, src)`
solves the full coupled acoustic-gravity forward system `IsClassicalFwdAcousticGravity` on
`testOceanDomain` up to $T = 2 / c$. -/
theorem isClassicalFwdAcousticGravity_sphericalWave (P : AcousticGravityParams) :
    IsClassicalFwdAcousticGravity P testOceanDomain (2 / P.soundSpeed)
      (sphericalWaveVel P) (sphericalWavePress P) 0 (sphericalWaveBottomSrc P) := by
  have hbulk_dist : ∀ x ∈ testOceanDomain.bulk,
      x ≠ sphericalWaveCenter ∧ 1 < dist x sphericalWaveCenter := by
    intro x hx
    rw [mem_testOceanDomain_bulk] at hx
    have h2 : |x 2 - sphericalWaveCenter 2| ≤ dist x sphericalWaveCenter := by
      simpa [dist_eq_norm, Real.norm_eq_abs] using
        PiLp.norm_apply_le (x - sphericalWaveCenter) 2
    have hlt : 1 < |x 2 - sphericalWaveCenter 2| := by
      have hc2 : sphericalWaveCenter 2 = -1 := rfl
      rw [hc2, abs_of_pos (by linarith [hx.2.2.2.2.1])]
      linarith [hx.2.2.2.2.1]
    have h1 : 1 < dist x sphericalWaveCenter := hlt.trans_le h2
    exact ⟨dist_pos.mp (zero_lt_one.trans h1), h1⟩
  refine ⟨div_pos two_pos P.soundSpeed_pos, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro t _ x hx
    exact ((sphericalWave_contDiffAt_vel_press P t (hbulk_dist x hx).1).1.comp t
      (contDiffAt_id.prodMk contDiffAt_const)).differentiableAt (by simp)
  · intro t _ x hx
    exact ((sphericalWave_contDiffAt_vel_press P t (hbulk_dist x hx).1).2.comp t
      (contDiffAt_id.prodMk contDiffAt_const)).differentiableAt (by simp)
  · intro t _ x hx
    exact ((sphericalWave_contDiffAt_vel_press P t (hbulk_dist x hx).1).1.comp x
      (contDiffAt_const.prodMk contDiffAt_id)).differentiableAt (by simp)
  · intro t _ x hx
    exact ((sphericalWave_contDiffAt_vel_press P t (hbulk_dist x hx).1).2.comp x
      (contDiffAt_const.prodMk contDiffAt_id)).differentiableAt (by simp)
  · intro _ _ _ _
    exact differentiableAt_const 0
  · intro x hx
    exact sphericalWave_vanish_of_lt (by linarith [(hbulk_dist x hx).2])
  · intro _ _
    rfl
  · intro t _ x hx
    exact (sphericalWave_bulk_eqs P (hbulk_dist x hx).1).1
  · intro t _ x hx
    exact (sphericalWave_bulk_eqs P (hbulk_dist x hx).1).2
  · intro t ht x hx
    rw [mem_testOceanDomain_surface] at hx
    have hd : 5 ≤ dist x sphericalWaveCenter := by
      have h2 : |x 2 - sphericalWaveCenter 2| ≤ dist x sphericalWaveCenter := by
        simpa [dist_eq_norm, Real.norm_eq_abs] using
          PiLp.norm_apply_le (x - sphericalWaveCenter) 2
      have hc2 : sphericalWaveCenter 2 = -1 := rfl
      rw [hc2, hx.2.2.2.2] at h2
      simpa using (by norm_num : (5 : ℝ) ≤ |4 - (-1 : ℝ)|).trans h2
    have hct : P.soundSpeed * t < 2 := by
      have := mul_lt_mul_of_pos_left ht.2 P.soundSpeed_pos
      rwa [mul_div_cancel₀ _ P.soundSpeed_pos.ne'] at this
    have hp := (sphericalWave_vanish_of_lt (P := P) (t := t) (x := x) (by linarith)).2
    simp [hp]
  · intro t ht x hx
    rw [mem_testOceanDomain_surface] at hx
    have hd : 5 ≤ dist x sphericalWaveCenter := by
      have h2 : |x 2 - sphericalWaveCenter 2| ≤ dist x sphericalWaveCenter := by
        simpa [dist_eq_norm, Real.norm_eq_abs] using
          PiLp.norm_apply_le (x - sphericalWaveCenter) 2
      have hc2 : sphericalWaveCenter 2 = -1 := rfl
      rw [hc2, hx.2.2.2.2] at h2
      simpa using (by norm_num : (5 : ℝ) ≤ |4 - (-1 : ℝ)|).trans h2
    have hct : P.soundSpeed * t < 2 := by
      have := mul_lt_mul_of_pos_left ht.2 P.soundSpeed_pos
      rwa [mul_div_cancel₀ _ P.soundSpeed_pos.ne'] at this
    have hu := (sphericalWave_vanish_of_lt (P := P) (t := t) (x := x) (by linarith)).1
    simp [timeDeriv_apply, hu]
  · intro _ _ _ _
    rfl
  · intro t ht x hx
    rw [mem_testOceanDomain_absorbing] at hx
    have hd : 64 ≤ dist x sphericalWaveCenter := by
      have hle : ∀ i : Fin 3, |x i - sphericalWaveCenter i| ≤ dist x sphericalWaveCenter :=
        fun i ↦ by
          simpa [dist_eq_norm, Real.norm_eq_abs] using
            PiLp.norm_apply_le (x - sphericalWaveCenter) i
      have hc0 : sphericalWaveCenter 0 = 64 := rfl
      have hc1 : sphericalWaveCenter 1 = 64 := rfl
      rcases hx with ⟨h0 | h0, _⟩ | ⟨h1 | h1, _⟩
      · exact (by rw [hc0, h0]; norm_num : (64 : ℝ) ≤ |x 0 - sphericalWaveCenter 0|).trans (hle 0)
      · exact (by rw [hc0, h0]; norm_num : (64 : ℝ) ≤ |x 0 - sphericalWaveCenter 0|).trans (hle 0)
      · exact (by rw [hc1, h1]; norm_num : (64 : ℝ) ≤ |x 1 - sphericalWaveCenter 1|).trans (hle 1)
      · exact (by rw [hc1, h1]; norm_num : (64 : ℝ) ≤ |x 1 - sphericalWaveCenter 1|).trans (hle 1)
    have hct : P.soundSpeed * t < 2 := by
      have := mul_lt_mul_of_pos_left ht.2 P.soundSpeed_pos
      rwa [mul_div_cancel₀ _ P.soundSpeed_pos.ne'] at this
    have hvp := sphericalWave_vanish_of_lt (P := P) (t := t) (x := x) (by linarith)
    simp [hvp.1, hvp.2]

/-- The spherical wave witness has strictly nonzero bottom pressure at $(1/c, (64, 64, 0))$. -/
theorem sphericalWavePress_active (P : AcousticGravityParams) :
    sphericalWavePress P (1 / P.soundSpeed) (WithLp.toLp 2 ![64, 64, 0]) ≠ 0 := by
  let x₁ : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![64, 64, 0]
  have hd : dist x₁ sphericalWaveCenter = 1 := by
    have hdiff : x₁ - sphericalWaveCenter = EuclideanSpace.single 2 1 := by
      ext i; fin_cases i <;> simp [x₁, sphericalWaveCenter]
    rw [dist_eq_norm, hdiff]
    exact EuclideanSpace.orthonormal_single.norm_eq_one 2
  have hpot : (fun s ↦ sphericalWavePot P s x₁) =
      fun s ↦ expNegInvGlue (P.soundSpeed * s) := by
    ext s; simp [sphericalWavePot, hd]
  have hderiv : deriv (fun s ↦ sphericalWavePot P s x₁) (1 / P.soundSpeed) =
      P.soundSpeed * expNegInvGlue 1 := by
    rw [hpot]
    have harg : HasDerivAt (fun s : ℝ ↦ P.soundSpeed * s) P.soundSpeed (1 / P.soundSpeed) := by
      simpa using (hasDerivAt_id (1 / P.soundSpeed)).const_mul P.soundSpeed
    have hcomp : HasDerivAt (fun s : ℝ ↦ expNegInvGlue (P.soundSpeed * s))
        ((1⁻¹ ^ 2 * expNegInvGlue 1) * P.soundSpeed) (1 / P.soundSpeed) := by
      have h1 := (expNegInvGlue.hasDerivAt (P.soundSpeed * (1 / P.soundSpeed))).comp
        (1 / P.soundSpeed) harg
      rw [mul_div_cancel₀ _ P.soundSpeed_pos.ne'] at h1
      exact h1
    rw [hcomp.deriv]
    ring
  rw [sphericalWavePress, hderiv]
  have he1 : 0 < expNegInvGlue 1 := expNegInvGlue.pos_of_pos one_pos
  exact mul_ne_zero (neg_ne_zero.mpr P.ρ_pos.ne') (mul_ne_zero P.soundSpeed_pos.ne' he1.ne')

/-- The spherical wave witness has strictly nonzero seafloor forcing at $(1/c, (64, 64, 0))$. -/
theorem sphericalWaveBottomSrc_active (P : AcousticGravityParams) :
    sphericalWaveBottomSrc P (1 / P.soundSpeed) (WithLp.toLp 2 ![64, 64, 0]) ≠ 0 := by
  let x₁ : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![64, 64, 0]
  have hn : testOceanDomain.outwardNormal x₁ = -EuclideanSpace.single 2 (1 : ℝ) := by
    rw [outwardNormal_testOceanDomain_of_eq_zero rfl]
    ext j; simp; split_ifs <;> norm_num
  have hx_ne : x₁ ≠ sphericalWaveCenter := by
    intro h
    have h2 : x₁ 2 = sphericalWaveCenter 2 := congrArg (fun v ↦ v 2) h
    have hx2 : x₁ 2 = 0 := rfl
    have hc2 : sphericalWaveCenter 2 = -1 := rfl
    linarith
  have hdiff : DifferentiableAt ℝ (sphericalWavePot P (1 / P.soundSpeed)) x₁ :=
    ((contDiffAt_sphericalWavePot P (1 / P.soundSpeed) hx_ne).comp x₁
      (contDiffAt_const.prodMk contDiffAt_id)).differentiableAt (by simp)
  have hcurve : (fun s : ℝ ↦ sphericalWavePot P (1 / P.soundSpeed)
      (x₁ + s • EuclideanSpace.single 2 (1 : ℝ))) =ᶠ[𝓝 0]
      fun s ↦ expNegInvGlue (1 - s) / (1 + s) := by
    filter_upwards [Ioi_mem_nhds (by norm_num : (-1 : ℝ) < 0)] with s hs
    rw [mem_Ioi] at hs
    have hdist : dist (x₁ + s • EuclideanSpace.single 2 (1 : ℝ)) sphericalWaveCenter = 1 + s := by
      have hvec : (x₁ + s • EuclideanSpace.single 2 (1 : ℝ)) - sphericalWaveCenter =
          (1 + s) • EuclideanSpace.single 2 (1 : ℝ) := by
        ext i; fin_cases i <;> simp [x₁, sphericalWaveCenter]; ring
      rw [dist_eq_norm, hvec, norm_smul, Real.norm_eq_abs,
        EuclideanSpace.orthonormal_single.norm_eq_one 2, mul_one, abs_of_pos (by linarith)]
    simp only [sphericalWavePot, hdist]
    rw [mul_div_cancel₀ _ P.soundSpeed_pos.ne']
    ring_nf
  have hhd : HasDerivAt (fun s : ℝ ↦ expNegInvGlue (1 - s) / (1 + s))
      (-2 * expNegInvGlue 1) 0 := by
    have hnum : HasDerivAt (fun s : ℝ ↦ expNegInvGlue (1 - s)) (-expNegInvGlue 1) 0 := by
      have hsub : HasDerivAt (fun s : ℝ ↦ 1 - s) (-1) 0 := by
        simpa using (hasDerivAt_id (0 : ℝ)).const_sub 1
      have hcomp := (expNegInvGlue.hasDerivAt (1 - 0)).comp 0 hsub
      convert hcomp using 1
      · funext s; rfl
      · norm_num
    have hden : HasDerivAt (fun s : ℝ ↦ 1 + s) 1 0 := by
      simpa using (hasDerivAt_id (0 : ℝ)).const_add 1
    convert hnum.div hden (by norm_num : (1 : ℝ) + 0 ≠ 0) using 1
    ring_nf
  have hsrc_val : sphericalWaveBottomSrc P (1 / P.soundSpeed) x₁ = 2 * expNegInvGlue 1 := by
    rw [sphericalWaveBottomSrc, sphericalWaveVel, hn, inner_neg_right, real_inner_comm,
      inner_gradient_right]
    have hline : HasDerivAt (fun s : ℝ ↦ sphericalWavePot P (1 / P.soundSpeed)
        (x₁ + s • EuclideanSpace.single 2 (1 : ℝ)))
        (fderiv ℝ (sphericalWavePot P (1 / P.soundSpeed)) x₁
          (EuclideanSpace.single 2 (1 : ℝ))) 0 := by
      have hadd : HasDerivAt (fun s : ℝ ↦ x₁ + s • EuclideanSpace.single 2 (1 : ℝ))
          (EuclideanSpace.single 2 (1 : ℝ)) 0 := by
        simpa using ((hasDerivAt_id (0 : ℝ)).smul_const
          (EuclideanSpace.single (2 : Fin 3) (1 : ℝ))).const_add x₁
      have hdiff' : HasFDerivAt (sphericalWavePot P (1 / P.soundSpeed))
          (fderiv ℝ (sphericalWavePot P (1 / P.soundSpeed)) x₁)
          (x₁ + (0 : ℝ) • EuclideanSpace.single 2 (1 : ℝ)) := by
        simpa using hdiff.hasFDerivAt
      exact hdiff'.comp_hasDerivAt 0 hadd
    have hderiv_eq := (hline.congr_of_eventuallyEq hcurve.symm).unique hhd
    simp only [starRingEnd_apply, star_trivial] at *
    linarith
  rw [hsrc_val]
  exact mul_ne_zero two_ne_zero (expNegInvGlue.pos_of_pos one_pos).ne'

end SphericalWaveWitness

end Papers.arxiv_2501_14911
