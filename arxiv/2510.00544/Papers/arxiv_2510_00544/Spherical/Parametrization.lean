module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Muhittin Evren Aydin, Antonio Bueno, Rafael
   López, "Extension of a problem of Euler in $\mathbb{H}^2$ and in $\mathbb{S}^2$",
   arXiv:2510.00544, https://arxiv.org/abs/2510.00544. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2510_00544.Spherical.ConstCurvature
public import Papers.arxiv_2510_00544.Variational

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.Deriv.Inverse
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.ODE.ExistUnique
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts

/-!
# Spherical Stationary Curve Parametrizations and Admissible Domains

Formalizes Section 3.4 of `arXiv:2510.00544v1`: the conserved angular first integral
`sphFirstIntegral`, the reduced first- and second-order radial ODE along unit-speed `α`-stationary
curves in `Sphere2`, non-vanishing of the first integral and density of `{t ∈ I | deriv u t ≠ 0}`
for curves not of constant curvature (via ODE uniqueness), the explicit integral parametrization
and local inverse parametrization `t(u), v(u)`, and the complete trichotomy classifying the
admissible radial domain `sphAdmissibleDomain α c = {u ∈ (0, π) | c < u ^ α * sin u}` for
`α = -1`, `α > -1`, and `α < -1`.

## Main declarations

- `sphFirstIntegral`, `sphFirstIntegral_def`, `sphFirstIntegral_const_on`
- `sph_radial_ode_of_stationary`, `sphFirstIntegral_ne_zero_of_not_constCurvature`,
  `sph_deriv_u_ne_zero_dense_of_not_constCurvature`
- `sph_stationary_param_integrals`, `sph_stationary_param_inverse`
- `sphParamFunc`, `sphParamFunc_def`, `sphAdmissibleDomain`, `sphAdmissibleDomain_def`,
  `mem_sphAdmissibleDomain`, `sphParamFunc_sq_sub_pos_iff`, `hasDerivAt_sphParamFunc`,
  `tendsto_sphParamFunc_pi`
- `strictAntiOn_sphParamFunc_neg_one`, `tendsto_sphParamFunc_neg_one_zero`,
  `sphAdmissibleDomain_neg_one_of_lt_one`, `sphAdmissibleDomain_neg_one_of_ge_one`
- `tendsto_sphParamFunc_zero_of_gt_neg_one`, `existsUnique_critPt_sphParamFunc_of_gt_neg_one`,
  `sphAdmissibleDomain_of_gt_neg_one_lt`, `sphAdmissibleDomain_of_gt_neg_one_ge`
- `strictAntiOn_sphParamFunc_of_lt_neg_one`, `tendsto_sphParamFunc_zero_of_lt_neg_one`,
  `sphAdmissibleDomain_of_lt_neg_one`

## Source correspondence

Read against `stationary-curves-s2h2-submission.tex`
(`arXiv:2510.00544v1`):
- Section 3.4, Theorem `t36` (`\eqref{classif-s}`): `sphFirstIntegral`,
  `sphFirstIntegral_const_on`, `sph_radial_ode_of_stationary`,
  `sphFirstIntegral_ne_zero_of_not_constCurvature`,
  `sph_deriv_u_ne_zero_dense_of_not_constCurvature`, `sph_stationary_param_integrals`,
  `sph_stationary_param_inverse`.
- Section 3.4, admissible domain analysis (Cases 1–3, lines 667–688): `sphParamFunc`,
  `sphAdmissibleDomain`, `sphParamFunc_sq_sub_pos_iff`, `hasDerivAt_sphParamFunc`,
  `tendsto_sphParamFunc_pi`, `strictAntiOn_sphParamFunc_neg_one`,
  `tendsto_sphParamFunc_neg_one_zero`, `sphAdmissibleDomain_neg_one_of_lt_one`,
  `sphAdmissibleDomain_neg_one_of_ge_one`, `tendsto_sphParamFunc_zero_of_gt_neg_one`,
  `existsUnique_critPt_sphParamFunc_of_gt_neg_one`, `sphAdmissibleDomain_of_gt_neg_one_lt`,
  `sphAdmissibleDomain_of_gt_neg_one_ge`, `strictAntiOn_sphParamFunc_of_lt_neg_one`,
  `tendsto_sphParamFunc_zero_of_lt_neg_one`, `sphAdmissibleDomain_of_lt_neg_one`.
-/

public section

namespace Papers.arxiv_2510_00544

open Filter MeasureTheory Metric Set Topology
open scoped ContDiff Interval

/-! ### First integral, radial ODE, and non-constant-curvature locus -/

/-- Angular first integral `u(t) ^ α * Real.sin (u t) ^ 2 * deriv v t` along a polar-parametrized
curve in `Sphere2`. -/
noncomputable def sphFirstIntegral (α : ℝ) (u v : ℝ → ℝ) (t : ℝ) : ℝ :=
  u t ^ α * Real.sin (u t) ^ 2 * deriv v t

/-- Definitional unfolding of `sphFirstIntegral`. -/
theorem sphFirstIntegral_def (α : ℝ) (u v : ℝ → ℝ) (t : ℝ) :
    sphFirstIntegral α u v t = u t ^ α * Real.sin (u t) ^ 2 * deriv v t := by
  unfold sphFirstIntegral; rfl

private lemma polarSpeedSq_eq_one_of_sphSpeed {u v : ℝ → ℝ} {t : ℝ}
    (hu : DifferentiableAt ℝ u t) (hv : DifferentiableAt ℝ v t)
    (hunit : sphSpeed (fun s ↦ sphPsi (u s) (v s)) t = 1) :
    polarSpeedSq Real.sin (u t) (deriv u t) (deriv v t) = 1 := by
  rw [sphSpeed_sphPsi (fun _ ↦ rfl) hu hv] at hunit
  have hsq := congrArg (· ^ 2) hunit
  rw [Real.sq_sqrt (by positivity), one_pow] at hsq
  simpa [polarSpeedSq_def] using hsq

private lemma polarCurvatureBracket_eq_zero_of_sphStationary {α : ℝ} {u v : ℝ → ℝ} {I : Set ℝ}
    (hI_open : IsOpen I) (hu : ∀ t ∈ I, ContDiffAt ℝ 2 u t) (hv : ∀ t ∈ I, ContDiffAt ℝ 2 v t)
    (hu_mem : ∀ t ∈ I, u t ∈ Set.Ioo 0 Real.pi)
    (hunit : ∀ t ∈ I, sphSpeed (fun s ↦ sphPsi (u s) (v s)) t = 1)
    (hstat : IsSphericalStationary α (fun s ↦ sphPsi (u s) (v s)) I) {t : ℝ} (ht : t ∈ I) :
    polarCurvatureBracket α Real.sin Real.cos (u t) (deriv u t) (deriv (deriv u) t)
      (deriv v t) (deriv (deriv v) t) = 0 := by
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hI_open t ht
  set a : ℝ := t - ε / 2
  set b : ℝ := t + ε / 2
  have hab : a < b := by dsimp only [a, b]; linarith
  have hsub : Set.Icc a b ⊆ I := fun s hs ↦ hball <| by
    rw [Metric.mem_ball, Real.dist_eq, abs_sub_lt_iff]
    dsimp only [a, b] at hs; constructor <;> linarith [hs.1, hs.2]
  have ht_mem : t ∈ Set.Icc a b := ⟨by dsimp only [a]; linarith, by dsimp only [b]; linarith⟩
  have hOn := ((isSphericalStationary_def α _ I).mp hstat).2.2.2 a b hab hsub
  have hpol := isSphericalStationaryOn_imp_polar hOn (fun s hs ↦ hu s (hsub hs))
    (fun s hs ↦ hv s (hsub hs)) (fun s hs ↦ ⟨hu_mem s (hsub hs), rfl⟩)
  exact (isPolarStationary_iff_polarCurvatureBracket α hab Real.contDiff_sin Real.hasDerivAt_sin
    (fun s hs ↦ hu s (hsub hs)) (fun s hs ↦ hv s (hsub hs)) (fun s hs ↦ (hu_mem s (hsub hs)).1)
    (fun s hs ↦ Real.sin_pos_of_mem_Ioo (hu_mem s (hsub hs))) fun s hs ↦ by
      rw [polarSpeedSq_eq_one_of_sphSpeed ((hu s (hsub hs)).differentiableAt (by decide))
        ((hv s (hsub hs)).differentiableAt (by decide)) (hunit s (hsub hs))]
      exact zero_lt_one).mp hpol t ht_mem

/-- Constancy of the angular first integral `sphFirstIntegral α u v` on any convex open interval
`I` along a unit-speed `α`-stationary curve `t ↦ sphPsi (u t) (v t)`. -/
theorem sphFirstIntegral_const_on {α : ℝ} {u v : ℝ → ℝ} {I : Set ℝ} (hI : Convex ℝ I)
    (hI_open : IsOpen I) (hu : ∀ t ∈ I, ContDiffAt ℝ 2 u t) (hv : ∀ t ∈ I, ContDiffAt ℝ 2 v t)
    (hu_mem : ∀ t ∈ I, u t ∈ Set.Ioo 0 Real.pi)
    (hunit : ∀ t ∈ I, sphSpeed (fun s ↦ sphPsi (u s) (v s)) t = 1)
    (hstat : IsSphericalStationary α (fun s ↦ sphPsi (u s) (v s)) I)
    {t₁ t₂ : ℝ} (ht₁ : t₁ ∈ I) (ht₂ : t₂ ∈ I) :
    sphFirstIntegral α u v t₁ = sphFirstIntegral α u v t₂ :=
  polarFirstIntegral_const_on α hI (fun t _ ↦ Real.hasDerivAt_sin (u t)) hu hv
    (fun t ht ↦ (hu_mem t ht).1)
    (fun t ht ↦ polarSpeedSq_eq_one_of_sphSpeed ((hu t ht).differentiableAt (by decide))
      ((hv t ht).differentiableAt (by decide)) (hunit t ht))
    (fun t ht ↦ polarCurvatureBracket_eq_zero_of_sphStationary hI_open hu hv hu_mem hunit hstat ht)
    ht₁ ht₂

/-- Reduced angular derivative and first- and second-order radial ODEs along a unit-speed
`α`-stationary curve `t ↦ sphPsi (u t) (v t)` on an open interval `I`, given the first-integral
value `c₀ = sphFirstIntegral α u v t`. -/
theorem sph_radial_ode_of_stationary {α c₀ : ℝ} {u v : ℝ → ℝ} {I : Set ℝ}
    (hI_open : IsOpen I) (hu : ∀ t ∈ I, ContDiffAt ℝ 2 u t) (hv : ∀ t ∈ I, ContDiffAt ℝ 2 v t)
    (hu_mem : ∀ t ∈ I, u t ∈ Set.Ioo 0 Real.pi)
    (hunit : ∀ t ∈ I, sphSpeed (fun s ↦ sphPsi (u s) (v s)) t = 1)
    (hstat : IsSphericalStationary α (fun s ↦ sphPsi (u s) (v s)) I)
    {t : ℝ} (ht : t ∈ I) (hc₀ : sphFirstIntegral α u v t = c₀) :
    deriv v t = c₀ / (u t ^ α * Real.sin (u t) ^ 2) ∧
      deriv u t ^ 2 + c₀ ^ 2 / (u t ^ (2 * α) * Real.sin (u t) ^ 2) = 1 ∧
      deriv (deriv u) t = c₀ ^ 2 / (u t ^ (2 * α + 1) * Real.sin (u t) ^ 2) *
        (α + u t * Real.cot (u t)) := by
  have hu_t : 0 < u t := (hu_mem t ht).1
  have hsin_pos : 0 < Real.sin (u t) := Real.sin_pos_of_mem_Ioo (hu_mem t ht)
  have hden_ne : u t ^ α * Real.sin (u t) ^ 2 ≠ 0 :=
    mul_ne_zero (Real.rpow_pos_of_pos hu_t α).ne' (pow_ne_zero 2 hsin_pos.ne')
  have hdv : deriv v t = c₀ / (u t ^ α * Real.sin (u t) ^ 2) := by
    rw [eq_div_iff hden_ne, mul_comm]; exact hc₀
  have hspeed_ev : ∀ᶠ s in 𝓝 t, polarSpeedSq Real.sin (u s) (deriv u s) (deriv v s) = 1 :=
    Filter.eventually_of_mem (hI_open.mem_nhds ht) fun s hs ↦
      polarSpeedSq_eq_one_of_sphSpeed ((hu s hs).differentiableAt (by decide))
        ((hv s hs).differentiableAt (by decide)) (hunit s hs)
  have hode := polar_unitSpeed_ode_of_firstIntegral α c₀ hc₀ (Real.hasDerivAt_sin (u t))
    (hu t ht) (hv t ht) hu_t hsin_pos.ne' hspeed_ev
    (polarCurvatureBracket_eq_zero_of_sphStationary hI_open hu hv hu_mem hunit hstat ht)
  rw [← Real.cot_eq_cos_div_sin] at hode
  exact ⟨hdv, hode.1, hode.2⟩

/-- Along a unit-speed `α`-stationary curve on a convex open interval `I` that does not have
constant geodesic curvature, the conserved first integral `sphFirstIntegral α u v` never vanishes
on `I`. -/
theorem sphFirstIntegral_ne_zero_of_not_constCurvature {α : ℝ} {u v : ℝ → ℝ} {I : Set ℝ}
    (hI : Convex ℝ I) (hI_open : IsOpen I)
    (hu : ∀ t ∈ I, ContDiffAt ℝ 2 u t) (hv : ∀ t ∈ I, ContDiffAt ℝ 2 v t)
    (hu_mem : ∀ t ∈ I, u t ∈ Set.Ioo 0 Real.pi)
    (hunit : ∀ t ∈ I, sphSpeed (fun s ↦ sphPsi (u s) (v s)) t = 1)
    (hstat : IsSphericalStationary α (fun s ↦ sphPsi (u s) (v s)) I)
    (hnc : ¬ ∃ κ₀ : ℝ, ∀ t ∈ I, sphCurvature (fun s ↦ sphPsi (u s) (v s)) t = κ₀)
    {t : ℝ} (ht : t ∈ I) : sphFirstIntegral α u v t ≠ 0 := by
  intro hzero
  have hdv_zero : ∀ s ∈ I, deriv v s = 0 := fun s hs ↦ by
    have hfi : sphFirstIntegral α u v s = 0 :=
      (sphFirstIntegral_const_on hI hI_open hu hv hu_mem hunit hstat hs ht).trans hzero
    have hden_ne : u s ^ α * Real.sin (u s) ^ 2 ≠ 0 :=
      mul_ne_zero (Real.rpow_pos_of_pos (hu_mem s hs).1 α).ne'
        (pow_ne_zero 2 (Real.sin_pos_of_mem_Ioo (hu_mem s hs)).ne')
    exact (mul_eq_zero.mp hfi).resolve_left hden_ne
  apply hnc
  refine ⟨0, fun s hs ↦ ?_⟩
  have hd2v : deriv (deriv v) s = 0 := by
    have hev : deriv v =ᶠ[𝓝 s] fun _ ↦ (0 : ℝ) :=
      Filter.eventually_of_mem (hI_open.mem_nhds hs) fun r hr ↦ hdv_zero r hr
    rw [hev.deriv_eq, deriv_const]
  rw [sphCurvature_sphPsi_contDiff (fun _ ↦ rfl) (hu s hs) (hv s hs), hdv_zero s hs, hd2v]
  simp

private lemma sphRadialODE_rhs_contDiffAt (α c₀ : ℝ) {r : ℝ} (hr : r ∈ Set.Ioo 0 Real.pi) :
    ContDiffAt ℝ 1 (fun p : ℝ × ℝ ↦
      (p.2, c₀ ^ 2 / (p.1 ^ (2 * α + 1) * Real.sin p.1 ^ 2) *
        (α + p.1 * (Real.cos p.1 / Real.sin p.1)))) (r, (0 : ℝ)) := by
  have hfst : ContDiffAt ℝ 1 (fun p : ℝ × ℝ ↦ p.1) (r, (0 : ℝ)) := contDiff_fst.contDiffAt
  have hsnd : ContDiffAt ℝ 1 (fun p : ℝ × ℝ ↦ p.2) (r, (0 : ℝ)) := contDiff_snd.contDiffAt
  have hrpow : ContDiffAt ℝ 1 (fun p : ℝ × ℝ ↦ p.1 ^ (2 * α + 1)) (r, (0 : ℝ)) :=
    hfst.rpow_const_of_ne hr.1.ne'
  have hsin : ContDiffAt ℝ 1 (fun p : ℝ × ℝ ↦ Real.sin p.1) (r, (0 : ℝ)) :=
    (Real.contDiff_sin.comp contDiff_fst).contDiffAt
  have hcos : ContDiffAt ℝ 1 (fun p : ℝ × ℝ ↦ Real.cos p.1) (r, (0 : ℝ)) :=
    (Real.contDiff_cos.comp contDiff_fst).contDiffAt
  have hsin_ne : Real.sin r ≠ 0 := (Real.sin_pos_of_mem_Ioo hr).ne'
  have hden_ne : r ^ (2 * α + 1) * Real.sin r ^ 2 ≠ 0 :=
    mul_ne_zero (Real.rpow_pos_of_pos hr.1 _).ne' (pow_ne_zero 2 hsin_ne)
  have hmulcot : ContDiffAt ℝ 1
      (fun p : ℝ × ℝ ↦ α + p.1 * (Real.cos p.1 / Real.sin p.1)) (r, (0 : ℝ)) :=
    contDiffAt_const.add (hfst.mul (hcos.div hsin hsin_ne))
  exact hsnd.prodMk ((contDiffAt_const.div (hrpow.mul (hsin.pow 2)) hden_ne).mul hmulcot)

/-- Along a unit-speed `α`-stationary curve on a convex open interval `I` that does not have
constant geodesic curvature, the set `{t ∈ I | deriv u t ≠ 0}` is dense in `I`. -/
theorem sph_deriv_u_ne_zero_dense_of_not_constCurvature {α : ℝ} {u v : ℝ → ℝ} {I : Set ℝ}
    (hI : Convex ℝ I) (hI_open : IsOpen I)
    (hu : ∀ t ∈ I, ContDiffAt ℝ 2 u t) (hv : ∀ t ∈ I, ContDiffAt ℝ 2 v t)
    (hu_mem : ∀ t ∈ I, u t ∈ Set.Ioo 0 Real.pi)
    (hunit : ∀ t ∈ I, sphSpeed (fun s ↦ sphPsi (u s) (v s)) t = 1)
    (hstat : IsSphericalStationary α (fun s ↦ sphPsi (u s) (v s)) I)
    (hnc : ¬ ∃ κ₀ : ℝ, ∀ t ∈ I, sphCurvature (fun s ↦ sphPsi (u s) (v s)) t = κ₀) :
    I ⊆ closure {t ∈ I | deriv u t ≠ 0} := by
  intro t₀ ht₀
  by_contra hnot
  have hopen_c : IsOpen (I ∩ (closure {t ∈ I | deriv u t ≠ 0})ᶜ) :=
    hI_open.inter isClosed_closure.isOpen_compl
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hopen_c t₀ ⟨ht₀, hnot⟩
  have hball_I : Metric.ball t₀ ε ⊆ I := fun t ht ↦ (hball ht).1
  have hdu_ball : ∀ t ∈ Metric.ball t₀ ε, deriv u t = 0 := fun t ht ↦ by
    by_contra hne
    exact (hball ht).2 (subset_closure ⟨hball_I ht, hne⟩)
  set r : ℝ := u t₀
  have hr : r ∈ Set.Ioo 0 Real.pi := hu_mem t₀ ht₀
  have hu_t₀_zero : deriv u t₀ = 0 := hdu_ball t₀ (Metric.mem_ball_self hε)
  have hd2u_t₀ : deriv (deriv u) t₀ = 0 := by
    have hev : deriv u =ᶠ[𝓝 t₀] fun _ ↦ (0 : ℝ) :=
      Filter.eventually_of_mem (Metric.ball_mem_nhds t₀ hε) hdu_ball
    rw [hev.deriv_eq, deriv_const]
  set c₀ : ℝ := sphFirstIntegral α u v t₀
  have hc₀_ne : c₀ ≠ 0 :=
    sphFirstIntegral_ne_zero_of_not_constCurvature hI hI_open hu hv hu_mem hunit hstat hnc ht₀
  have hc₀_all : ∀ t ∈ I, sphFirstIntegral α u v t = c₀ := fun t ht ↦
    sphFirstIntegral_const_on hI hI_open hu hv hu_mem hunit hstat ht ht₀
  have hode_t₀ :=
    sph_radial_ode_of_stationary hI_open hu hv hu_mem hunit hstat ht₀ (hc₀_all t₀ ht₀)
  have hcrit : α + r * Real.cot r = 0 := by
    have hfac_ne : c₀ ^ 2 / (r ^ (2 * α + 1) * Real.sin r ^ 2) ≠ 0 :=
      div_ne_zero (pow_ne_zero 2 hc₀_ne)
        (mul_ne_zero (Real.rpow_pos_of_pos hr.1 _).ne'
          (pow_ne_zero 2 (Real.sin_pos_of_mem_Ioo hr).ne'))
    have h0 := hode_t₀.2.2
    rw [hd2u_t₀] at h0
    exact (mul_eq_zero.mp h0.symm).resolve_left hfac_ne
  let F : ℝ × ℝ → ℝ × ℝ := fun p ↦
    (p.2, c₀ ^ 2 / (p.1 ^ (2 * α + 1) * Real.sin p.1 ^ 2) *
      (α + p.1 * (Real.cos p.1 / Real.sin p.1)))
  have hF_eq : F (r, 0) = (0, 0) := by
    dsimp only [F]; rw [← Real.cot_eq_cos_div_sin, hcrit, mul_zero]
  obtain ⟨K, s, hs_nhds, hFlip⟩ := (sphRadialODE_rhs_contDiffAt α c₀ hr).exists_lipschitzOnWith
  let f : ℝ → ℝ × ℝ := fun t ↦ (u t, deriv u t)
  have hf_cont : ContinuousOn f I := fun t ht ↦
    ((hu t ht).continuousAt.prodMk
      ((hu t ht).derivWithin (by norm_num : (1 : ℕ∞ω) + 1 ≤ 2)).continuousAt).continuousWithinAt
  have hf_deriv : ∀ t ∈ I, HasDerivAt f (F (f t)) t := fun t ht ↦ by
    have hu1 : HasDerivAt u (deriv u t) t := ((hu t ht).differentiableAt (by decide)).hasDerivAt
    have hu2 : HasDerivAt (deriv u) (deriv (deriv u) t) t :=
      (((hu t ht).derivWithin (by norm_num : (1 : ℕ∞ω) + 1 ≤ 2)).differentiableAt
        (by decide)).hasDerivAt
    have hode := sph_radial_ode_of_stationary hI_open hu hv hu_mem hunit hstat ht (hc₀_all t ht)
    have hu2' : HasDerivAt (deriv u) (F (f t)).2 t := by
      dsimp only [F, f]
      rw [← Real.cot_eq_cos_div_sin, ← hode.2.2]
      exact hu2
    exact hu1.prodMk hu2'
  let S : Set ℝ := {t ∈ I | f t = (r, 0)}
  let T : Set ℝ := {t ∈ I | f t ≠ (r, 0)}
  have hS_open : IsOpen S := by
    rw [isOpen_iff_mem_nhds]; intro t₁ ht₁
    have hmem_s : ∀ᶠ t in 𝓝 t₁, f t ∈ s :=
      ((hf_cont t₁ ht₁.1).continuousAt (hI_open.mem_nhds ht₁.1)).eventually
        (by rw [ht₁.2]; exact hs_nhds)
    have hf_ev : ∀ᶠ t in 𝓝 t₁, HasDerivAt f (F (f t)) t ∧ f t ∈ s :=
      (Filter.eventually_of_mem (hI_open.mem_nhds ht₁.1) hf_deriv).and hmem_s
    have hg_ev : ∀ᶠ t in 𝓝 t₁,
        HasDerivAt (fun _ : ℝ ↦ (r, (0 : ℝ))) (F (r, (0 : ℝ))) t ∧ (r, (0 : ℝ)) ∈ s :=
      Filter.Eventually.of_forall fun t ↦ ⟨by rw [hF_eq]; exact hasDerivAt_const t _,
        mem_of_mem_nhds hs_nhds⟩
    have heq_ev : f =ᶠ[𝓝 t₁] fun _ : ℝ ↦ (r, (0 : ℝ)) :=
      ODE_solution_unique_of_eventually (v := fun _ p ↦ F p) (s := fun _ ↦ s) (K := K)
        (Filter.Eventually.of_forall fun _ ↦ hFlip) hf_ev hg_ev ht₁.2
    exact Filter.mem_of_superset (Filter.inter_mem (hI_open.mem_nhds ht₁.1) heq_ev)
      fun t ⟨htI, hft⟩ ↦ ⟨htI, hft⟩
  have hT_open : IsOpen T := by
    rw [isOpen_iff_mem_nhds]; intro t₁ ht₁
    have hne_ev : ∀ᶠ t in 𝓝 t₁, f t ≠ (r, 0) :=
      ((hf_cont t₁ ht₁.1).continuousAt (hI_open.mem_nhds ht₁.1)).eventually_ne ht₁.2
    exact Filter.mem_of_superset (Filter.inter_mem (hI_open.mem_nhds ht₁.1) hne_ev)
      fun t ⟨htI, hne⟩ ↦ ⟨htI, hne⟩
  have hIS : I ⊆ S := hI.isPreconnected.subset_left_of_subset_union hS_open hT_open
    (Set.disjoint_left.mpr fun t htS htT ↦ htT.2 htS.2)
    (fun t ht ↦ by by_cases h : f t = (r, 0) <;> [exact Or.inl ⟨ht, h⟩; exact Or.inr ⟨ht, h⟩])
    ⟨t₀, ht₀, ht₀, Prod.ext rfl hu_t₀_zero⟩
  have hu_const : ∀ t ∈ I, u t = r := fun t ht ↦ congrArg Prod.fst (hIS ht).2
  set v₁ : ℝ := c₀ / (r ^ α * Real.sin r ^ 2)
  have hdv_const : ∀ t ∈ I, deriv v t = v₁ := fun t ht ↦ by
    have hode := sph_radial_ode_of_stationary hI_open hu hv hu_mem hunit hstat ht (hc₀_all t ht)
    rw [hode.1, hu_const t ht]
  apply hnc
  refine ⟨-(v₁ * Real.cos r * (v₁ ^ 2 * Real.sin r ^ 2)), fun t ht ↦ ?_⟩
  have hdu_t : deriv u t = 0 := congrArg Prod.snd (hIS ht).2
  have hd2u_t : deriv (deriv u) t = 0 := by
    have hev : deriv u =ᶠ[𝓝 t] fun _ ↦ (0 : ℝ) :=
      Filter.eventually_of_mem (hI_open.mem_nhds ht) fun s hs ↦ congrArg Prod.snd (hIS hs).2
    rw [hev.deriv_eq, deriv_const]
  have hd2v_t : deriv (deriv v) t = 0 := by
    have hev : deriv v =ᶠ[𝓝 t] fun _ ↦ v₁ :=
      Filter.eventually_of_mem (hI_open.mem_nhds ht) hdv_const
    rw [hev.deriv_eq, deriv_const]
  rw [sphCurvature_sphPsi_contDiff (fun _ ↦ rfl) (hu t ht) (hv t ht), hu_const t ht, hdu_t,
    hd2u_t, hdv_const t ht, hd2v_t, hunit t ht]
  ring

/-! ### Explicit integral parametrization and local inverse parametrization -/

private lemma deriv_u_const_sign_on {u : ℝ → ℝ} {J : Set ℝ} (hJ : Convex ℝ J)
    (hcont : ContinuousOn (deriv u) J) (hdu_ne : ∀ t ∈ J, deriv u t ≠ 0) :
    (∀ t ∈ J, 0 < deriv u t) ∨ (∀ t ∈ J, deriv u t < 0) := by
  by_contra h; push Not at h
  obtain ⟨⟨t₁, ht₁, hle⟩, ⟨t₂, ht₂, hge⟩⟩ := h
  have h0_mem : (0 : ℝ) ∈ Set.uIcc (deriv u t₁) (deriv u t₂) := by
    rw [Set.uIcc_of_le (hle.trans hge)]; exact ⟨hle, hge⟩
  obtain ⟨s, hs, hs0⟩ := intermediate_value_uIcc
    (hcont.mono (hJ.ordConnected.uIcc_subset ht₁ ht₂)) h0_mem
  exact hdu_ne s (hJ.ordConnected.uIcc_subset ht₁ ht₂ hs) hs0

private lemma continuousAt_sph_param_integrands {α c s : ℝ} (hs : s ∈ Set.Ioo 0 Real.pi)
    (hrad : 0 < s ^ (2 * α) * Real.sin s ^ 2 - c ^ 2) :
    ContinuousAt (fun r : ℝ ↦ r ^ α * Real.sin r /
        Real.sqrt (r ^ (2 * α) * Real.sin r ^ 2 - c ^ 2)) s ∧
      ContinuousAt (fun r : ℝ ↦ c /
        (Real.sin r * Real.sqrt (r ^ (2 * α) * Real.sin r ^ 2 - c ^ 2))) s := by
  have hrα := Real.continuousAt_rpow_const s α (Or.inl hs.1.ne')
  have hr2α := Real.continuousAt_rpow_const s (2 * α) (Or.inl hs.1.ne')
  have hsn := Real.continuous_sin.continuousAt (x := s)
  have hsqrt := ((hr2α.mul (hsn.pow 2)).sub (continuousAt_const (y := c ^ 2))).sqrt
  have hsqrt_ne : Real.sqrt (s ^ (2 * α) * Real.sin s ^ 2 - c ^ 2) ≠ 0 :=
    (Real.sqrt_pos.mpr hrad).ne'
  exact ⟨(hrα.mul hsn).div hsqrt hsqrt_ne,
    continuousAt_const.div (hsn.mul hsqrt)
      (mul_ne_zero (Real.sin_pos_of_mem_Ioo hs).ne' hsqrt_ne)⟩

/-- Integral parametrization of non-constant-curvature unit-speed `α`-stationary curves in
`Sphere2`: there exist `c > 0` and a sign `σv ∈ {1, -1}` fixing `sphFirstIntegral α u v = σv * c`
on `I` such that on every convex subinterval `J ⊆ I` where `deriv u ≠ 0`, a sign `σu ∈ {1, -1}`
yields the explicit formulas for `deriv u`, `deriv v`, and the integral equations for `t` and `v`
in terms of `u`. -/
theorem sph_stationary_param_integrals {α : ℝ} {u v : ℝ → ℝ} {I : Set ℝ}
    (hI : Convex ℝ I) (hI_open : IsOpen I)
    (hu : ∀ t ∈ I, ContDiffAt ℝ 2 u t) (hv : ∀ t ∈ I, ContDiffAt ℝ 2 v t)
    (hu_mem : ∀ t ∈ I, u t ∈ Set.Ioo 0 Real.pi)
    (hunit : ∀ t ∈ I, sphSpeed (fun s ↦ sphPsi (u s) (v s)) t = 1)
    (hstat : IsSphericalStationary α (fun s ↦ sphPsi (u s) (v s)) I)
    (hnc : ¬ ∃ κ₀ : ℝ, ∀ t ∈ I, sphCurvature (fun s ↦ sphPsi (u s) (v s)) t = κ₀) :
    ∃ c σv : ℝ, 0 < c ∧ (σv = 1 ∨ σv = -1) ∧
      (∀ t ∈ I, sphFirstIntegral α u v t = σv * c) ∧
      ∀ J : Set ℝ, Convex ℝ J → J ⊆ I → (∀ t ∈ J, deriv u t ≠ 0) →
        ∃ σu : ℝ, (σu = 1 ∨ σu = -1) ∧
          (∀ t ∈ J, 0 < u t ^ (2 * α) * Real.sin (u t) ^ 2 - c ^ 2 ∧
            deriv u t = σu * Real.sqrt (u t ^ (2 * α) * Real.sin (u t) ^ 2 - c ^ 2) /
              (u t ^ α * Real.sin (u t)) ∧
            deriv v t = σv * c / (u t ^ α * Real.sin (u t) ^ 2)) ∧
          (∀ t₁ ∈ J, ∀ t₂ ∈ J,
            t₂ - t₁ = σu * ∫ s in u t₁..u t₂,
              s ^ α * Real.sin s / Real.sqrt (s ^ (2 * α) * Real.sin s ^ 2 - c ^ 2) ∧
            v t₂ - v t₁ = (σu * σv) * ∫ s in u t₁..u t₂,
              c / (Real.sin s * Real.sqrt (s ^ (2 * α) * Real.sin s ^ 2 - c ^ 2))) := by
  obtain ⟨t₀, ht₀⟩ : I.Nonempty := by by_contra h; exact hnc ⟨0, fun t ht ↦ absurd ⟨t, ht⟩ h⟩
  set c₀ : ℝ := sphFirstIntegral α u v t₀
  have hc₀_ne : c₀ ≠ 0 :=
    sphFirstIntegral_ne_zero_of_not_constCurvature hI hI_open hu hv hu_mem hunit hstat hnc ht₀
  set c : ℝ := |c₀|
  have hc_pos : 0 < c := abs_pos.mpr hc₀_ne
  obtain ⟨σv, hσv, hc₀_eq⟩ : ∃ σv : ℝ, (σv = 1 ∨ σv = -1) ∧ c₀ = σv * c := by
    rcases lt_or_gt_of_ne hc₀_ne with hneg | hpos
    · exact ⟨-1, Or.inr rfl, by rw [show c = -c₀ from abs_of_neg hneg]; ring⟩
    · exact ⟨1, Or.inl rfl, by rw [show c = c₀ from abs_of_pos hpos, one_mul]⟩
  have hσv_sq : σv ^ 2 = 1 := by rcases hσv with h | h <;> simp [h]
  have hfi : ∀ t ∈ I, sphFirstIntegral α u v t = σv * c := fun t ht ↦
    (sphFirstIntegral_const_on hI hI_open hu hv hu_mem hunit hstat ht ht₀).trans hc₀_eq
  refine ⟨c, σv, hc_pos, hσv, hfi, fun J hJ hJI hdu_ne ↦ ?_⟩
  have hdu_cont : ContinuousOn (deriv u) J := fun t ht ↦
    ((hu t (hJI ht)).derivWithin
      (by norm_num : (1 : ℕ∞ω) + 1 ≤ 2)).continuousAt.continuousWithinAt
  obtain ⟨σu, hσu, hdu_abs⟩ : ∃ σu : ℝ, (σu = 1 ∨ σu = -1) ∧
      ∀ t ∈ J, deriv u t = σu * |deriv u t| := by
    rcases deriv_u_const_sign_on hJ hdu_cont hdu_ne with hpos | hneg
    · exact ⟨1, Or.inl rfl, fun t ht ↦ by rw [one_mul, abs_of_pos (hpos t ht)]⟩
    · exact ⟨-1, Or.inr rfl, fun t ht ↦ by rw [abs_of_neg (hneg t ht)]; ring⟩
  have hpt : ∀ t ∈ J, 0 < u t ^ (2 * α) * Real.sin (u t) ^ 2 - c ^ 2 ∧
      deriv u t = σu * Real.sqrt (u t ^ (2 * α) * Real.sin (u t) ^ 2 - c ^ 2) /
        (u t ^ α * Real.sin (u t)) ∧
      deriv v t = σv * c / (u t ^ α * Real.sin (u t) ^ 2) := fun t ht ↦ by
    have htI : t ∈ I := hJI ht
    have hu_t : u t ∈ Set.Ioo 0 Real.pi := hu_mem t htI
    have hD_pos : 0 < u t ^ α * Real.sin (u t) :=
      mul_pos (Real.rpow_pos_of_pos hu_t.1 α) (Real.sin_pos_of_mem_Ioo hu_t)
    have hD_sq : (u t ^ α * Real.sin (u t)) ^ 2 = u t ^ (2 * α) * Real.sin (u t) ^ 2 := by
      rw [mul_pow, ← Real.rpow_two, ← Real.rpow_mul hu_t.1.le, mul_comm α 2]
    have hode := sph_radial_ode_of_stationary hI_open hu hv hu_mem hunit hstat htI (hfi t htI)
    have hsq_eq : deriv u t ^ 2 * (u t ^ α * Real.sin (u t)) ^ 2 =
        u t ^ (2 * α) * Real.sin (u t) ^ 2 - c ^ 2 := by
      have h1 := hode.2.1; rw [mul_pow, hσv_sq, one_mul, ← hD_sq] at h1
      have h2 := congrArg (· * (u t ^ α * Real.sin (u t)) ^ 2) h1
      rw [add_mul, div_mul_cancel₀ _ (pow_ne_zero 2 hD_pos.ne'), one_mul] at h2; linarith [hD_sq]
    have hrad : 0 < u t ^ (2 * α) * Real.sin (u t) ^ 2 - c ^ 2 := by
      rw [← hsq_eq]; exact mul_pos (sq_pos_of_ne_zero (hdu_ne t ht)) (sq_pos_of_pos hD_pos)
    have hsqrt : Real.sqrt (u t ^ (2 * α) * Real.sin (u t) ^ 2 - c ^ 2) =
        |deriv u t| * (u t ^ α * Real.sin (u t)) := by
      rw [← hsq_eq, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq_eq_abs, Real.sqrt_sq hD_pos.le]
    refine ⟨hrad, ?_, hode.1⟩
    rw [hsqrt, ← mul_assoc, mul_div_cancel_right₀ _ hD_pos.ne']
    exact hdu_abs t ht
  refine ⟨σu, hσu, hpt, fun t₁ ht₁ t₂ ht₂ ↦ ?_⟩
  have hsubJ : Set.uIcc t₁ t₂ ⊆ J := hJ.ordConnected.uIcc_subset ht₁ ht₂
  have hu_deriv : ∀ t ∈ Set.uIcc t₁ t₂, HasDerivAt u (deriv u t) t := fun t ht ↦
    ((hu t (hJI (hsubJ ht))).differentiableAt (by decide)).hasDerivAt
  let g₁ : ℝ → ℝ := fun s ↦
    s ^ α * Real.sin s / Real.sqrt (s ^ (2 * α) * Real.sin s ^ 2 - c ^ 2)
  let g₂ : ℝ → ℝ := fun s ↦
    c / (Real.sin s * Real.sqrt (s ^ (2 * α) * Real.sin s ^ 2 - c ^ 2))
  have hcov₁ := intervalIntegral.integral_comp_mul_deriv' hu_deriv (hdu_cont.mono hsubJ)
    (g := g₁) fun s ⟨t, ht, hs⟩ ↦ hs ▸ (continuousAt_sph_param_integrands
      (hu_mem t (hJI (hsubJ ht))) (hpt t (hsubJ ht)).1).1.continuousWithinAt
  have hcov₂ := intervalIntegral.integral_comp_mul_deriv' hu_deriv (hdu_cont.mono hsubJ)
    (g := g₂) fun s ⟨t, ht, hs⟩ ↦ hs ▸ (continuousAt_sph_param_integrands
      (hu_mem t (hJI (hsubJ ht))) (hpt t (hsubJ ht)).1).2.continuousWithinAt
  have halg : ∀ t ∈ Set.uIcc t₁ t₂, σu * ((g₁ ∘ u) t * deriv u t) = 1 ∧
      (σu * σv) * ((g₂ ∘ u) t * deriv u t) = deriv v t := fun t ht ↦ by
    obtain ⟨hrad, hdu_eq, hdv_eq⟩ := hpt t (hsubJ ht)
    have hu_t : u t ∈ Set.Ioo 0 Real.pi := hu_mem t (hJI (hsubJ ht))
    have hsn_ne : Real.sin (u t) ≠ 0 := (Real.sin_pos_of_mem_Ioo hu_t).ne'
    have huα_ne : u t ^ α ≠ 0 := (Real.rpow_pos_of_pos hu_t.1 α).ne'
    set R : ℝ := Real.sqrt (u t ^ (2 * α) * Real.sin (u t) ^ 2 - c ^ 2)
    have hR_ne : R ≠ 0 := (Real.sqrt_pos.mpr hrad).ne'
    simp only [Function.comp_apply, g₁, g₂, hdu_eq, hdv_eq]
    constructor
    · change σu * (u t ^ α * Real.sin (u t) / R * (σu * R / (u t ^ α * Real.sin (u t)))) = 1
      rcases hσu with rfl | rfl <;> field_simp [hsn_ne, huα_ne, hR_ne]
    · change σu * σv * (c / (Real.sin (u t) * R) * (σu * R / (u t ^ α * Real.sin (u t)))) =
        σv * c / (u t ^ α * Real.sin (u t) ^ 2)
      rcases hσu with rfl | rfl <;> field_simp [hsn_ne, huα_ne, hR_ne]
  constructor
  · rw [← hcov₁, ← intervalIntegral.integral_const_mul,
      intervalIntegral.integral_congr fun t ht ↦ (halg t ht).1, intervalIntegral.integral_const,
      smul_eq_mul, mul_one]
  · rw [← hcov₂, ← intervalIntegral.integral_const_mul,
      intervalIntegral.integral_congr fun t ht ↦ (halg t ht).2]
    have hv_deriv : ∀ t ∈ Set.uIcc t₁ t₂, HasDerivAt v (deriv v t) t := fun t ht ↦
      ((hv t (hJI (hsubJ ht))).differentiableAt (by decide)).hasDerivAt
    have hdv_cont : ContinuousOn (deriv v) (Set.uIcc t₁ t₂) := fun t ht ↦
      ((hv t (hJI (hsubJ ht))).derivWithin
        (by norm_num : (1 : ℕ∞ω) + 1 ≤ 2)).continuousAt.continuousWithinAt
    exact (intervalIntegral.integral_eq_sub_of_hasDerivAt hv_deriv
      hdv_cont.intervalIntegrable).symm

private lemma open_image_and_continuousAt_inv_of_strictMonoOn {f : ℝ → ℝ} {J : Set ℝ}
    (hJ_open : IsOpen J) (hf_cont : ContinuousOn f J) (hf_mono : StrictMonoOn f J) :
    ∃ g : ℝ → ℝ, IsOpen (f '' J) ∧ (∀ t ∈ J, g (f t) = t) ∧
      (∀ s ∈ f '' J, f (g s) = s ∧ g s ∈ J) ∧ ∀ s ∈ f '' J, ContinuousAt g s := by
  classical
  let g : ℝ → ℝ := fun s ↦ if h : s ∈ f '' J then h.choose else 0
  have hg_right : ∀ s ∈ f '' J, f (g s) = s ∧ g s ∈ J := fun s hs ↦ by
    dsimp only [g]; rw [dite_eq_left hs]; exact ⟨hs.choose_spec.2, hs.choose_spec.1⟩
  have hg_left : ∀ t ∈ J, g (f t) = t := fun t ht ↦ by
    have hmem : f t ∈ f '' J := ⟨t, ht, rfl⟩
    exact hf_mono.injOn (hg_right (f t) hmem).2 ht (hg_right (f t) hmem).1
  have hlocal : ∀ s ∈ f '' J, ∀ ε > 0,
      ∃ a b : ℝ, a < s ∧ s < b ∧ Set.Ioo a b ⊆ f '' J ∧
        ∀ s' ∈ Set.Ioo a b, g s' ∈ Metric.ball (g s) ε := fun s hs ε hε ↦ by
    set t : ℝ := g s
    have htJ : t ∈ J := (hg_right s hs).2
    have hft : f t = s := (hg_right s hs).1
    obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hJ_open t htJ
    set δ : ℝ := min (r / 2) (ε / 2)
    have hδ : 0 < δ := lt_min (half_pos hr) (half_pos hε)
    have hsub : Set.Icc (t - δ) (t + δ) ⊆ J := fun x hx ↦ hball <| by
      rw [Metric.mem_ball, Real.dist_eq, abs_sub_lt_iff]
      have hδr : δ ≤ r / 2 := min_le_left _ _
      constructor <;> linarith [hx.1, hx.2]
    have hlt_l : f (t - δ) < s := hft ▸ hf_mono (hsub ⟨le_rfl, by linarith⟩) htJ (by linarith)
    have hlt_r : s < f (t + δ) := hft ▸ hf_mono htJ (hsub ⟨by linarith, le_rfl⟩) (by linarith)
    have himg : Set.Ioo (f (t - δ)) (f (t + δ)) ⊆ f '' J := fun s' hs' ↦ by
      obtain ⟨x, hx, hfx⟩ := intermediate_value_Icc (by linarith : t - δ ≤ t + δ)
        (hf_cont.mono hsub) ⟨hs'.1.le, hs'.2.le⟩
      exact ⟨x, hsub hx, hfx⟩
    refine ⟨f (t - δ), f (t + δ), hlt_l, hlt_r, himg, fun s' hs' ↦ ?_⟩
    have hgs'_mem : g s' ∈ J := (hg_right s' (himg hs')).2
    have hfgs' : f (g s') = s' := (hg_right s' (himg hs')).1
    have h1 : t - δ < g s' := (hf_mono.lt_iff_lt (hsub ⟨le_rfl, by linarith⟩) hgs'_mem).mp
      (hfgs'.symm ▸ hs'.1)
    have h2 : g s' < t + δ := (hf_mono.lt_iff_lt hgs'_mem (hsub ⟨by linarith, le_rfl⟩)).mp
      (hfgs'.symm ▸ hs'.2)
    rw [Metric.mem_ball, Real.dist_eq, abs_sub_lt_iff]
    have hδε : δ ≤ ε / 2 := min_le_right _ _
    constructor <;> linarith
  refine ⟨g, ?_, hg_left, hg_right, ?_⟩
  · rw [isOpen_iff_mem_nhds]; intro s hs
    obtain ⟨a, b, ha, hb, himg, -⟩ := hlocal s hs 1 zero_lt_one
    exact Filter.mem_of_superset (Ioo_mem_nhds ha hb) himg
  · intro s hs
    rw [Metric.continuousAt_iff]; intro ε hε
    obtain ⟨a, b, ha, hb, -, hmaps⟩ := hlocal s hs ε hε
    obtain ⟨ρ, hρ, hρ_sub⟩ := Metric.mem_nhds_iff.mp (Ioo_mem_nhds ha hb)
    exact ⟨ρ, hρ, fun s' hs' ↦ hmaps s' (hρ_sub hs')⟩

/-- Local inverse parametrization `t(u), v(u)` on any open convex subinterval `J ⊆ I` where
`deriv u ≠ 0`: `u` is strictly monotone (or strictly antitone) onto the open interval `u '' J`
and admits a differentiable inverse `tOfU` satisfying the exact derivative and integral formulas
for `t(u)` and `v(u) = (v ∘ tOfU)(u)`. -/
theorem sph_stationary_param_inverse {α : ℝ} {u v : ℝ → ℝ} {I J : Set ℝ}
    (hI : Convex ℝ I) (hI_open : IsOpen I)
    (hu : ∀ t ∈ I, ContDiffAt ℝ 2 u t) (hv : ∀ t ∈ I, ContDiffAt ℝ 2 v t)
    (hu_mem : ∀ t ∈ I, u t ∈ Set.Ioo 0 Real.pi)
    (hunit : ∀ t ∈ I, sphSpeed (fun s ↦ sphPsi (u s) (v s)) t = 1)
    (hstat : IsSphericalStationary α (fun s ↦ sphPsi (u s) (v s)) I)
    (hnc : ¬ ∃ κ₀ : ℝ, ∀ t ∈ I, sphCurvature (fun s ↦ sphPsi (u s) (v s)) t = κ₀)
    (hJ : Convex ℝ J) (hJ_open : IsOpen J) (hJI : J ⊆ I)
    (hdu_ne : ∀ t ∈ J, deriv u t ≠ 0) :
    ∃ (c σv σu : ℝ) (tOfU : ℝ → ℝ), 0 < c ∧ (σv = 1 ∨ σv = -1) ∧ (σu = 1 ∨ σu = -1) ∧
      (∀ t ∈ I, sphFirstIntegral α u v t = σv * c) ∧
      ((σu = 1 ∧ StrictMonoOn u J) ∨ (σu = -1 ∧ StrictAntiOn u J)) ∧
      IsOpen (u '' J) ∧
      (∀ t ∈ J, tOfU (u t) = t ∧ (v ∘ tOfU) (u t) = v t) ∧
      (∀ s ∈ u '' J, u (tOfU s) = s ∧ tOfU s ∈ J) ∧
      (∀ s ∈ u '' J, 0 < s ^ (2 * α) * Real.sin s ^ 2 - c ^ 2) ∧
      (∀ s ∈ u '' J, HasDerivAt tOfU
        (σu * (s ^ α * Real.sin s / Real.sqrt (s ^ (2 * α) * Real.sin s ^ 2 - c ^ 2))) s) ∧
      (∀ s ∈ u '' J, HasDerivAt (v ∘ tOfU)
        ((σu * σv) * (c / (Real.sin s * Real.sqrt (s ^ (2 * α) * Real.sin s ^ 2 - c ^ 2)))) s) ∧
      (∀ u₁ ∈ u '' J, ∀ u₂ ∈ u '' J,
        tOfU u₂ - tOfU u₁ = σu * ∫ s in u₁..u₂,
          s ^ α * Real.sin s / Real.sqrt (s ^ (2 * α) * Real.sin s ^ 2 - c ^ 2) ∧
        (v ∘ tOfU) u₂ - (v ∘ tOfU) u₁ = (σu * σv) * ∫ s in u₁..u₂,
          c / (Real.sin s * Real.sqrt (s ^ (2 * α) * Real.sin s ^ 2 - c ^ 2))) := by
  obtain ⟨c, σv, hc_pos, hσv, hfi, hparam⟩ :=
    sph_stationary_param_integrals hI hI_open hu hv hu_mem hunit hstat hnc
  obtain ⟨σu, hσu, hpt, hint⟩ := hparam J hJ hJI hdu_ne
  have hu_cont : ContinuousOn u J := fun t ht ↦ (hu t (hJI ht)).continuousAt.continuousWithinAt
  have hmono_or : (σu = 1 ∧ StrictMonoOn u J) ∨ (σu = -1 ∧ StrictAntiOn u J) := by
    rcases hσu with rfl | rfl
    · left; refine ⟨rfl, strictMonoOn_of_deriv_pos hJ hu_cont fun t ht ↦ ?_⟩
      have htJ : t ∈ J := interior_subset ht
      obtain ⟨hrad, hdu_eq, -⟩ := hpt t htJ
      rw [hdu_eq, one_mul]
      exact div_pos (Real.sqrt_pos.mpr hrad)
        (mul_pos (Real.rpow_pos_of_pos (hu_mem t (hJI htJ)).1 α)
          (Real.sin_pos_of_mem_Ioo (hu_mem t (hJI htJ))))
    · right; refine ⟨rfl, strictAntiOn_of_deriv_neg hJ hu_cont fun t ht ↦ ?_⟩
      have htJ : t ∈ J := interior_subset ht
      obtain ⟨hrad, hdu_eq, -⟩ := hpt t htJ
      rw [hdu_eq, neg_one_mul, neg_div]
      exact neg_lt_zero.mpr <| div_pos (Real.sqrt_pos.mpr hrad)
        (mul_pos (Real.rpow_pos_of_pos (hu_mem t (hJI htJ)).1 α)
          (Real.sin_pos_of_mem_Ioo (hu_mem t (hJI htJ))))
  have hinv_data : ∃ tOfU : ℝ → ℝ, IsOpen (u '' J) ∧ (∀ t ∈ J, tOfU (u t) = t) ∧
      (∀ s ∈ u '' J, u (tOfU s) = s ∧ tOfU s ∈ J) ∧ ∀ s ∈ u '' J, ContinuousAt tOfU s := by
    rcases hmono_or with ⟨-, hmono⟩ | ⟨-, hanti⟩
    · exact open_image_and_continuousAt_inv_of_strictMonoOn hJ_open hu_cont hmono
    · obtain ⟨g', hopen', hleft', hright', hcont'⟩ :=
        open_image_and_continuousAt_inv_of_strictMonoOn hJ_open hu_cont.neg
          (fun a ha b hb hab ↦ neg_lt_neg (hanti ha hb hab))
      have himg_eq : u '' J = Neg.neg ⁻¹' ((fun t ↦ -u t) '' J) := by
        ext s; simp only [Set.mem_image, Set.mem_preimage]
        exact ⟨fun ⟨t, ht, h⟩ ↦ ⟨t, ht, by linarith⟩, fun ⟨t, ht, h⟩ ↦ ⟨t, ht, by linarith⟩⟩
      refine ⟨fun s ↦ g' (-s), himg_eq ▸ hopen'.preimage continuous_neg,
        fun t ht ↦ hleft' t ht, fun s hs ↦ ?_, fun s hs ↦ ?_⟩
      · have hs' : -s ∈ (fun t ↦ -u t) '' J := by rwa [himg_eq] at hs
        have h1 : -u (g' (-s)) = -s := (hright' (-s) hs').1
        exact ⟨by linarith, (hright' (-s) hs').2⟩
      · have hs' : -s ∈ (fun t ↦ -u t) '' J := by rwa [himg_eq] at hs
        exact (hcont' (-s) hs').comp continuous_neg.continuousAt
  obtain ⟨tOfU, hopen_uJ, hleft, hright, hcont_inv⟩ := hinv_data
  have htOfU_deriv : ∀ s ∈ u '' J, HasDerivAt tOfU
      (σu * (s ^ α * Real.sin s / Real.sqrt (s ^ (2 * α) * Real.sin s ^ 2 - c ^ 2))) s := by
    intro s hs
    obtain ⟨hust, htJ⟩ := hright s hs
    have hdu_has : HasDerivAt u (deriv u (tOfU s)) (tOfU s) :=
      ((hu (tOfU s) (hJI htJ)).differentiableAt (by decide)).hasDerivAt
    have hinv_d : HasDerivAt tOfU (deriv u (tOfU s))⁻¹ s :=
      hdu_has.of_local_left_inverse (hcont_inv s hs) (hdu_ne (tOfU s) htJ)
        (Filter.eventually_of_mem (hopen_uJ.mem_nhds hs) fun y hy ↦ (hright y hy).1)
    convert hinv_d using 1
    obtain ⟨hrad, hdu_eq, -⟩ := hpt (tOfU s) htJ
    rw [hust] at hdu_eq hrad
    set R : ℝ := Real.sqrt (s ^ (2 * α) * Real.sin s ^ 2 - c ^ 2)
    have hR_ne : R ≠ 0 := (Real.sqrt_pos.mpr hrad).ne'
    rw [hdu_eq, inv_div]
    rcases hσu with rfl | rfl <;> field_simp [hR_ne]
  refine ⟨c, σv, σu, tOfU, hc_pos, hσv, hσu, hfi, hmono_or, hopen_uJ,
    fun t ht ↦ ⟨hleft t ht, by simp [hleft t ht]⟩, hright,
    fun s hs ↦ by obtain ⟨hust, htJ⟩ := hright s hs; simpa [hust] using (hpt (tOfU s) htJ).1,
    htOfU_deriv, fun s hs ↦ ?_, fun u₁ hu₁ u₂ hu₂ ↦ ?_⟩
  · obtain ⟨hust, htJ⟩ := hright s hs
    have hv_d : HasDerivAt v (deriv v (tOfU s)) (tOfU s) :=
      ((hv (tOfU s) (hJI htJ)).differentiableAt (by decide)).hasDerivAt
    convert hv_d.comp s (htOfU_deriv s hs) using 1
    obtain ⟨hrad, -, hdv_eq⟩ := hpt (tOfU s) htJ
    have hs_mem : s ∈ Set.Ioo 0 Real.pi := hust ▸ hu_mem (tOfU s) (hJI htJ)
    have hsα_ne : s ^ α ≠ 0 := (Real.rpow_pos_of_pos hs_mem.1 α).ne'
    have hsn_ne : Real.sin s ≠ 0 := (Real.sin_pos_of_mem_Ioo hs_mem).ne'
    set R : ℝ := Real.sqrt (s ^ (2 * α) * Real.sin s ^ 2 - c ^ 2)
    have hR_ne : R ≠ 0 := (Real.sqrt_pos.mpr (hust ▸ hrad)).ne'
    rw [hust] at hdv_eq
    rw [hdv_eq]; field_simp [hsα_ne, hsn_ne, hR_ne]
  · obtain ⟨hu₁_eq, ht₁J⟩ := hright u₁ hu₁
    obtain ⟨hu₂_eq, ht₂J⟩ := hright u₂ hu₂
    simpa only [Function.comp_apply, hu₁_eq, hu₂_eq] using hint (tOfU u₁) ht₁J (tOfU u₂) ht₂J

/-! ### Admissible radial domain classification for `u ^ α * sin u > c` on `(0, π)` -/

/-- The radial admissibility function `f(u) = u ^ α * Real.sin u` for spherical stationary
curves. -/
noncomputable def sphParamFunc (α u : ℝ) : ℝ := u ^ α * Real.sin u

/-- Definitional unfolding of `sphParamFunc`. -/
theorem sphParamFunc_def (α u : ℝ) : sphParamFunc α u = u ^ α * Real.sin u := by
  unfold sphParamFunc; rfl

/-- Admissible radial domain `{u ∈ (0, π) | c < sphParamFunc α u}` where the spherical
parametrization radicand `u ^ (2 * α) * Real.sin u ^ 2 - c ^ 2` is strictly positive. -/
def sphAdmissibleDomain (α c : ℝ) : Set ℝ :=
  {u : ℝ | u ∈ Set.Ioo 0 Real.pi ∧ c < sphParamFunc α u}

/-- Definitional unfolding of `sphAdmissibleDomain`. -/
theorem sphAdmissibleDomain_def (α c : ℝ) :
    sphAdmissibleDomain α c = {u : ℝ | u ∈ Set.Ioo 0 Real.pi ∧ c < sphParamFunc α u} := by
  unfold sphAdmissibleDomain; rfl

/-- Membership characterization of `sphAdmissibleDomain`. -/
@[simp]
theorem mem_sphAdmissibleDomain {α c u : ℝ} :
    u ∈ sphAdmissibleDomain α c ↔ u ∈ Set.Ioo 0 Real.pi ∧ c < sphParamFunc α u := by
  rw [sphAdmissibleDomain_def]; rfl

/-- For `u ∈ (0, π)` and `c > 0`, positivity of the parametrization radicand
`u ^ (2 * α) * Real.sin u ^ 2 - c ^ 2` is equivalent to `u ∈ sphAdmissibleDomain α c`. -/
theorem sphParamFunc_sq_sub_pos_iff {α c u : ℝ} (hu : u ∈ Set.Ioo 0 Real.pi) (hc : 0 < c) :
    0 < u ^ (2 * α) * Real.sin u ^ 2 - c ^ 2 ↔ u ∈ sphAdmissibleDomain α c := by
  have hsq : u ^ (2 * α) * Real.sin u ^ 2 = sphParamFunc α u ^ 2 := by
    rw [sphParamFunc_def, mul_pow,
      (by rw [mul_comm, Real.rpow_mul hu.1.le, Real.rpow_two] : u ^ (2 * α) = (u ^ α) ^ 2)]
  have hf_pos : 0 < sphParamFunc α u :=
    mul_pos (Real.rpow_pos_of_pos hu.1 α) (Real.sin_pos_of_mem_Ioo hu)
  rw [hsq, mem_sphAdmissibleDomain, and_iff_right hu]
  constructor <;> (intro h; nlinarith)

/-- Derivative of `sphParamFunc α` at every `u > 0`. -/
theorem hasDerivAt_sphParamFunc (α : ℝ) {u : ℝ} (hu : 0 < u) :
    HasDerivAt (sphParamFunc α) (u ^ (α - 1) * (α * Real.sin u + u * Real.cos u)) u := by
  have h1 : HasDerivAt (fun s : ℝ ↦ s ^ α) (α * u ^ (α - 1)) u := by
    simpa using (hasDerivAt_id' u).rpow_const (p := α) (Or.inl hu.ne')
  have hmul : HasDerivAt (fun s : ℝ ↦ s ^ α * Real.sin s)
      ((α * u ^ (α - 1)) * Real.sin u + u ^ α * Real.cos u) u :=
    h1.fun_mul (Real.hasDerivAt_sin u)
  change HasDerivAt (fun s : ℝ ↦ s ^ α * Real.sin s) _ u
  convert hmul using 1
  rw [Real.rpow_sub_one hu.ne' α]; field_simp [hu.ne']

private lemma continuousOn_sphParamFunc_Ioi (α : ℝ) :
    ContinuousOn (sphParamFunc α) (Set.Ioi 0) := fun _ hu ↦
  (hasDerivAt_sphParamFunc α hu).continuousAt.continuousWithinAt

/-- Limit at `π-`: for every `α : ℝ`, `sphParamFunc α u = u ^ α * Real.sin u → 0` as `u → π-`. -/
theorem tendsto_sphParamFunc_pi (α : ℝ) : Tendsto (sphParamFunc α) (𝓝[<] Real.pi) (𝓝 0) := by
  have hc : ContinuousAt (sphParamFunc α) Real.pi :=
    (hasDerivAt_sphParamFunc α Real.pi_pos).continuousAt
  have h0 : sphParamFunc α Real.pi = 0 := by simp [sphParamFunc_def]
  rw [← h0]
  exact hc.tendsto.mono_left nhdsWithin_le_nhds

private lemma mul_cot_lt_one {u : ℝ} (hu : u ∈ Set.Ioo 0 Real.pi) : u * Real.cot u < 1 := by
  have hmem : -u * Real.cot u ∈ Set.Ioi (-1 : ℝ) := by
    rw [← range_neg_mul_cot_Ioo]; exact ⟨u, hu, rfl⟩
  rw [Set.mem_Ioi, neg_mul] at hmem; linarith

private lemma strictAntiOn_sphParamFunc_of_le_neg_one {α : ℝ} (hα : α ≤ -1) :
    StrictAntiOn (sphParamFunc α) (Set.Ioo 0 Real.pi) := by
  refine strictAntiOn_of_deriv_neg (convex_Ioo 0 Real.pi)
    ((continuousOn_sphParamFunc_Ioi α).mono fun _ hu ↦ hu.1) fun u hu ↦ ?_
  rw [interior_Ioo] at hu
  rw [(hasDerivAt_sphParamFunc α hu.1).deriv]
  have hmc : u * Real.cot u < 1 := mul_cot_lt_one hu
  have hsn : 0 < Real.sin u := Real.sin_pos_of_mem_Ioo hu
  have hterm : α * Real.sin u + u * Real.cos u < 0 := by
    rw [Real.cot_eq_cos_div_sin, mul_div_assoc', div_lt_iff₀ hsn] at hmc
    nlinarith
  exact mul_neg_of_pos_of_neg (Real.rpow_pos_of_pos hu.1 (α - 1)) hterm

/-- For `α = -1`, `sphParamFunc (-1)` is strictly decreasing on `(0, π)`. -/
theorem strictAntiOn_sphParamFunc_neg_one :
    StrictAntiOn (sphParamFunc (-1)) (Set.Ioo 0 Real.pi) :=
  strictAntiOn_sphParamFunc_of_le_neg_one le_rfl

/-- Limit at `0+` for `α = -1`: `u ^ (-1) * Real.sin u → 1` as `u → 0+`. -/
theorem tendsto_sphParamFunc_neg_one_zero : Tendsto (sphParamFunc (-1)) (𝓝[>] 0) (𝓝 1) := by
  have hslope : Tendsto (slope Real.sin 0) (𝓝[≠] 0) (𝓝 1) := by
    simpa [Real.cos_zero] using hasDerivAt_iff_tendsto_slope.mp (Real.hasDerivAt_sin 0)
  have hgt : Tendsto (slope Real.sin 0) (𝓝[>] 0) (𝓝 1) :=
    hslope.mono_left (nhdsWithin_mono 0 fun x hx ↦ ne_of_gt hx)
  refine hgt.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with u hu
  simp only [Set.mem_Ioi] at hu
  rw [slope_def_field, sphParamFunc_def, Real.rpow_neg_one, sub_zero, Real.sin_zero, sub_zero,
    div_eq_inv_mul]

private lemma existsUnique_admissible_of_strictAntiOn {α c : ℝ}
    (hanti : StrictAntiOn (sphParamFunc α) (Set.Ioo 0 Real.pi)) (hc : 0 < c)
    (ha : ∃ a ∈ Set.Ioo 0 Real.pi, c < sphParamFunc α a) :
    ∃! u₀ : ℝ, u₀ ∈ Set.Ioo 0 Real.pi ∧ sphParamFunc α u₀ = c ∧
      sphAdmissibleDomain α c = Set.Ioo 0 u₀ := by
  obtain ⟨a, ha_mem, ha_gt⟩ := ha
  have hpi0 : sphParamFunc α Real.pi = 0 := by simp [sphParamFunc_def]
  obtain ⟨u₀, hu₀_mem, hu₀_eq⟩ := intermediate_value_Icc' ha_mem.2.le
    ((continuousOn_sphParamFunc_Ioi α).mono fun s hs ↦ ha_mem.1.trans_le hs.1)
    ⟨by rw [hpi0]; exact hc.le, ha_gt.le⟩
  have hu₀_in : u₀ ∈ Set.Ioo 0 Real.pi :=
    ⟨ha_mem.1.trans_le hu₀_mem.1,
      lt_of_le_of_ne hu₀_mem.2 fun h ↦ by rw [h, hpi0] at hu₀_eq; linarith⟩
  have hdom : sphAdmissibleDomain α c = Set.Ioo 0 u₀ := by
    ext u; simp only [mem_sphAdmissibleDomain, Set.mem_Ioo]
    constructor
    · rintro ⟨hu, hlt⟩
      exact ⟨hu.1, (hanti.lt_iff_gt hu₀_in hu).mp (hu₀_eq.symm ▸ hlt)⟩
    · rintro ⟨hu0, hu_lt⟩
      have hu_in : u ∈ Set.Ioo 0 Real.pi := ⟨hu0, hu_lt.trans hu₀_in.2⟩
      exact ⟨hu_in, hu₀_eq ▸ hanti hu_in hu₀_in hu_lt⟩
  exact ⟨u₀, ⟨hu₀_in, hu₀_eq, hdom⟩, fun y ⟨hy_in, hy_eq, _⟩ ↦
    hanti.injOn hy_in hu₀_in (hy_eq.trans hu₀_eq.symm)⟩

/-- Case `α = -1`, `0 < c < 1`: there is a unique `u₀ ∈ (0, π)` with `sphParamFunc (-1) u₀ = c`,
and the admissible radial domain is `(0, u₀)`. -/
theorem sphAdmissibleDomain_neg_one_of_lt_one {c : ℝ} (hc0 : 0 < c) (hc1 : c < 1) :
    ∃! u₀ : ℝ, u₀ ∈ Set.Ioo 0 Real.pi ∧ sphParamFunc (-1) u₀ = c ∧
      sphAdmissibleDomain (-1) c = Set.Ioo 0 u₀ := by
  have hev : ∀ᶠ u in 𝓝[>] (0 : ℝ), u ∈ Set.Ioo 0 Real.pi ∧ c < sphParamFunc (-1) u :=
    Filter.inter_mem (Ioo_mem_nhdsGT Real.pi_pos)
      (tendsto_sphParamFunc_neg_one_zero.eventually (Ioi_mem_nhds hc1))
  exact existsUnique_admissible_of_strictAntiOn strictAntiOn_sphParamFunc_neg_one hc0 hev.exists

/-- Case `α = -1`, `c ≥ 1`: the admissible radial domain is empty. -/
theorem sphAdmissibleDomain_neg_one_of_ge_one {c : ℝ} (hc : 1 ≤ c) :
    sphAdmissibleDomain (-1) c = ∅ := by
  ext u; simp only [mem_sphAdmissibleDomain, Set.mem_empty_iff_false, iff_false, not_and]
  intro hu hlt
  have h1 : sphParamFunc (-1) u < 1 := by
    rw [sphParamFunc_def, Real.rpow_neg_one, ← div_eq_inv_mul, div_lt_one hu.1]
    exact Real.sin_lt hu.1
  linarith

/-- Limit at `0+` for `α > -1`: `u ^ α * Real.sin u → 0` as `u → 0+`. -/
theorem tendsto_sphParamFunc_zero_of_gt_neg_one {α : ℝ} (hα : -1 < α) :
    Tendsto (sphParamFunc α) (𝓝[>] 0) (𝓝 0) := by
  have hpow : Tendsto (fun u : ℝ ↦ u ^ (α + 1)) (𝓝[>] 0) (𝓝 0) := by
    have hc := (Real.continuousAt_rpow_const (0 : ℝ) (α + 1) (Or.inr (by linarith))).tendsto
    rw [Real.zero_rpow (by linarith)] at hc; exact hc.mono_left nhdsWithin_le_nhds
  have hmul := hpow.mul tendsto_sphParamFunc_neg_one_zero
  rw [zero_mul] at hmul
  refine hmul.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with u hu
  rw [sphParamFunc_def, sphParamFunc_def, ← mul_assoc, ← Real.rpow_add hu]; ring_nf

private lemma strictAntiOn_mul_cot_Ioo :
    StrictAntiOn (fun u : ℝ ↦ u * Real.cot u) (Set.Ioo 0 Real.pi) := by
  have hcont : ContinuousOn (fun u : ℝ ↦ u * Real.cot u) (Set.Ioo 0 Real.pi) := by
    simp_rw [Real.cot_eq_cos_div_sin]
    exact continuousOn_id.mul (Real.continuous_cos.continuousOn.div
      Real.continuous_sin.continuousOn fun u hu ↦ (Real.sin_pos_of_mem_Ioo hu).ne')
  refine strictAntiOn_of_deriv_neg (convex_Ioo 0 Real.pi) hcont fun u hu ↦ ?_
  rw [interior_Ioo] at hu
  have hsn : 0 < Real.sin u := Real.sin_pos_of_mem_Ioo hu
  have hsn_ne : Real.sin u ≠ 0 := hsn.ne'
  have hd : HasDerivAt (fun s : ℝ ↦ s * Real.cot s)
      ((Real.sin u * Real.cos u - u) / Real.sin u ^ 2) u := by
    have h1 := (hasDerivAt_id' u).fun_mul
      ((Real.hasDerivAt_cos u).fun_div (Real.hasDerivAt_sin u) hsn_ne)
    change HasDerivAt (fun s : ℝ ↦ s * Real.cot s) _ u
    simp only [Real.cot_eq_cos_div_sin]
    convert h1 using 1
    field_simp [hsn_ne]
    linear_combination u * Real.sin_sq_add_cos_sq u
  rw [hd.deriv]
  have hg : StrictAntiOn (fun s : ℝ ↦ Real.sin s * Real.cos s - s) (Set.Icc 0 u) := by
    refine strictAntiOn_of_deriv_neg (convex_Icc 0 u) (by fun_prop) fun s hs ↦ ?_
    rw [interior_Icc] at hs
    have hds : HasDerivAt (fun t : ℝ ↦ Real.sin t * Real.cos t - t)
        (-2 * Real.sin s ^ 2) s := by
      convert ((Real.hasDerivAt_sin s).fun_mul (Real.hasDerivAt_cos s)).fun_sub
        (hasDerivAt_id' s) using 1
      linarith [Real.sin_sq_add_cos_sq s]
    have hsn_s : 0 < Real.sin s := Real.sin_pos_of_mem_Ioo ⟨hs.1, hs.2.trans hu.2⟩
    rw [hds.deriv]; nlinarith [sq_pos_of_pos hsn_s]
  have hnum : Real.sin u * Real.cos u - u < 0 := by
    simpa using hg (Set.left_mem_Icc.mpr hu.1.le) (Set.right_mem_Icc.mpr hu.1.le) hu.1
  exact div_neg_of_neg_of_pos hnum (sq_pos_of_pos hsn)

private lemma sphCritPt_eq_neg_alpha {α ubar : ℝ} (hubar : ubar ∈ Set.Ioo 0 Real.pi)
    (hcrit : α * Real.sin ubar + ubar * Real.cos ubar = 0) : ubar * Real.cot ubar = -α := by
  rw [Real.cot_eq_cos_div_sin, mul_div_assoc', div_eq_iff (Real.sin_pos_of_mem_Ioo hubar).ne']
  linarith

private lemma sphParamFunc_critPt_mono {α ubar : ℝ} (hubar : ubar ∈ Set.Ioo 0 Real.pi)
    (hcrit : α * Real.sin ubar + ubar * Real.cos ubar = 0) :
    -1 < α ∧ deriv (sphParamFunc α) ubar = 0 ∧
      StrictMonoOn (sphParamFunc α) (Set.Ioc 0 ubar) ∧
      StrictAntiOn (sphParamFunc α) (Set.Ico ubar Real.pi) := by
  have hmc_eq : ubar * Real.cot ubar = -α := sphCritPt_eq_neg_alpha hubar hcrit
  have hα : -1 < α := by linarith [mul_cot_lt_one hubar]
  have hd0 : deriv (sphParamFunc α) ubar = 0 := by
    rw [(hasDerivAt_sphParamFunc α hubar.1).deriv, hcrit, mul_zero]
  have hmono : StrictMonoOn (sphParamFunc α) (Set.Ioc 0 ubar) := by
    refine strictMonoOn_of_deriv_pos (convex_Ioc 0 ubar)
      ((continuousOn_sphParamFunc_Ioi α).mono Set.Ioc_subset_Ioi_self) fun u hu ↦ ?_
    rw [interior_Ioc] at hu; rw [(hasDerivAt_sphParamFunc α hu.1).deriv]
    have hu_in : u ∈ Set.Ioo 0 Real.pi := ⟨hu.1, hu.2.trans hubar.2⟩
    have hgt : -α < u * Real.cot u := hmc_eq ▸ strictAntiOn_mul_cot_Ioo hu_in hubar hu.2
    rw [Real.cot_eq_cos_div_sin, mul_div_assoc', lt_div_iff₀ (Real.sin_pos_of_mem_Ioo hu_in)] at hgt
    exact mul_pos (Real.rpow_pos_of_pos hu.1 (α - 1)) (by linarith)
  have hanti : StrictAntiOn (sphParamFunc α) (Set.Ico ubar Real.pi) := by
    refine strictAntiOn_of_deriv_neg (convex_Ico ubar Real.pi)
      ((continuousOn_sphParamFunc_Ioi α).mono fun u hu ↦ hubar.1.trans_le hu.1) fun u hu ↦ ?_
    rw [interior_Ico] at hu; have hu_in : u ∈ Set.Ioo 0 Real.pi := ⟨hubar.1.trans hu.1, hu.2⟩
    rw [(hasDerivAt_sphParamFunc α hu_in.1).deriv]
    have hlt : u * Real.cot u < -α := hmc_eq ▸ strictAntiOn_mul_cot_Ioo hubar hu_in hu.1
    rw [Real.cot_eq_cos_div_sin, mul_div_assoc', div_lt_iff₀ (Real.sin_pos_of_mem_Ioo hu_in)] at hlt
    exact mul_neg_of_pos_of_neg (Real.rpow_pos_of_pos hu_in.1 (α - 1)) (by linarith)
  exact ⟨hα, hd0, hmono, hanti⟩

/-- Case `α > -1`: `sphParamFunc α` admits a unique critical point `ubar ∈ (0, π)`, solving
`α * Real.sin ubar + ubar * Real.cos ubar = 0`, at which `deriv (sphParamFunc α) ubar = 0`;
moreover `sphParamFunc α` is strictly increasing on `(0, ubar]` and strictly decreasing on
`[ubar, π)`. -/
theorem existsUnique_critPt_sphParamFunc_of_gt_neg_one {α : ℝ} (hα : -1 < α) :
    ∃! ubar : ℝ, ubar ∈ Set.Ioo 0 Real.pi ∧ α * Real.sin ubar + ubar * Real.cos ubar = 0 ∧
      deriv (sphParamFunc α) ubar = 0 ∧
      StrictMonoOn (sphParamFunc α) (Set.Ioc 0 ubar) ∧
      StrictAntiOn (sphParamFunc α) (Set.Ico ubar Real.pi) := by
  have hmem : α ∈ {β : ℝ | ∃ r ∈ Set.Ioo 0 Real.pi, β = -r * Real.cot r} := by
    rw [range_neg_mul_cot_Ioo]; exact hα
  obtain ⟨ubar, hubar, hα_eq⟩ := hmem
  have hcrit : α * Real.sin ubar + ubar * Real.cos ubar = 0 := by
    rw [hα_eq, Real.cot_eq_cos_div_sin]
    field_simp [(Real.sin_pos_of_mem_Ioo hubar).ne']
    ring
  obtain ⟨-, hd0, hmono, hanti⟩ := sphParamFunc_critPt_mono hubar hcrit
  refine ⟨ubar, ⟨hubar, hcrit, hd0, hmono, hanti⟩, fun y ⟨hy_in, hy_crit, _⟩ ↦ ?_⟩
  exact strictAntiOn_mul_cot_Ioo.injOn hy_in hubar
    ((sphCritPt_eq_neg_alpha hy_in hy_crit).trans (sphCritPt_eq_neg_alpha hubar hcrit).symm)

/-- Case `α > -1`, `0 < c < f(ubar)`: there exist unique solutions `u₁ ∈ (0, ubar)` and
`u₂ ∈ (ubar, π)` of `sphParamFunc α u = c`, and the admissible radial domain is the open interval
`(u₁, u₂)`. -/
theorem sphAdmissibleDomain_of_gt_neg_one_lt {α c ubar : ℝ} (hubar : ubar ∈ Set.Ioo 0 Real.pi)
    (hcrit : α * Real.sin ubar + ubar * Real.cos ubar = 0) (hc_pos : 0 < c)
    (hc_lt : c < sphParamFunc α ubar) :
    (∃! u₁ : ℝ, u₁ ∈ Set.Ioo 0 ubar ∧ sphParamFunc α u₁ = c) ∧
      (∃! u₂ : ℝ, u₂ ∈ Set.Ioo ubar Real.pi ∧ sphParamFunc α u₂ = c) ∧
      ∀ u₁ ∈ Set.Ioo 0 ubar, ∀ u₂ ∈ Set.Ioo ubar Real.pi,
        sphParamFunc α u₁ = c → sphParamFunc α u₂ = c →
          sphAdmissibleDomain α c = Set.Ioo u₁ u₂ := by
  obtain ⟨hα, -, hmono, hanti⟩ := sphParamFunc_critPt_mono hubar hcrit
  have hu₁_ex : ∃! u₁ : ℝ, u₁ ∈ Set.Ioo 0 ubar ∧ sphParamFunc α u₁ = c := by
    have hev : ∀ᶠ u in 𝓝[>] (0 : ℝ), u ∈ Set.Ioo 0 ubar ∧ sphParamFunc α u < c :=
      Filter.inter_mem (Ioo_mem_nhdsGT hubar.1)
        ((tendsto_sphParamFunc_zero_of_gt_neg_one hα).eventually (Iio_mem_nhds hc_pos))
    obtain ⟨a₁, ha₁_mem, ha₁_lt⟩ := hev.exists
    obtain ⟨u₁, hu₁_mem, hu₁_eq⟩ := intermediate_value_Icc ha₁_mem.2.le
      ((continuousOn_sphParamFunc_Ioi α).mono fun s hs ↦ ha₁_mem.1.trans_le hs.1)
      ⟨ha₁_lt.le, hc_lt.le⟩
    have hu₁_in : u₁ ∈ Set.Ioo 0 ubar :=
      ⟨ha₁_mem.1.trans_le hu₁_mem.1, lt_of_le_of_ne hu₁_mem.2 fun h ↦ by subst h; linarith⟩
    exact ⟨u₁, ⟨hu₁_in, hu₁_eq⟩, fun y ⟨hy_in, hy_eq⟩ ↦
      hmono.injOn ⟨hy_in.1, hy_in.2.le⟩ ⟨hu₁_in.1, hu₁_in.2.le⟩ (hy_eq.trans hu₁_eq.symm)⟩
  have hu₂_ex : ∃! u₂ : ℝ, u₂ ∈ Set.Ioo ubar Real.pi ∧ sphParamFunc α u₂ = c := by
    have hpi0 : sphParamFunc α Real.pi = 0 := by simp [sphParamFunc_def]
    obtain ⟨u₂, hu₂_mem, hu₂_eq⟩ := intermediate_value_Icc' hubar.2.le
      ((continuousOn_sphParamFunc_Ioi α).mono fun s hs ↦ hubar.1.trans_le hs.1)
      ⟨by rw [hpi0]; exact hc_pos.le, hc_lt.le⟩
    have hu₂_in : u₂ ∈ Set.Ioo ubar Real.pi :=
      ⟨lt_of_le_of_ne hu₂_mem.1 fun h ↦ by rw [← h] at hu₂_eq; linarith,
        lt_of_le_of_ne hu₂_mem.2 fun h ↦ by rw [h, hpi0] at hu₂_eq; linarith⟩
    exact ⟨u₂, ⟨hu₂_in, hu₂_eq⟩, fun y ⟨hy_in, hy_eq⟩ ↦
      hanti.injOn ⟨hy_in.1.le, hy_in.2⟩ ⟨hu₂_in.1.le, hu₂_in.2⟩ (hy_eq.trans hu₂_eq.symm)⟩
  refine ⟨hu₁_ex, hu₂_ex, fun u₁ hu₁ u₂ hu₂ hfu₁ hfu₂ ↦ ?_⟩
  ext u; simp only [mem_sphAdmissibleDomain, Set.mem_Ioo]
  constructor
  · rintro ⟨hu, hlt⟩
    rcases le_total u ubar with hle | hge
    · refine ⟨?_, hle.trans_lt hu₂.1⟩
      by_contra hle1; push Not at hle1
      linarith [hmono.monotoneOn ⟨hu.1, hle⟩ ⟨hu₁.1, hu₁.2.le⟩ hle1]
    · refine ⟨hu₁.2.trans_le hge, ?_⟩
      by_contra hge2; push Not at hge2
      linarith [hanti.antitoneOn ⟨hu₂.1.le, hu₂.2⟩ ⟨hge, hu.2⟩ hge2]
  · rintro ⟨hu1, hu2⟩
    refine ⟨⟨hu₁.1.trans hu1, hu2.trans hu₂.2⟩, ?_⟩
    rcases le_total u ubar with hle | hge
    · exact hfu₁ ▸ hmono ⟨hu₁.1, hu₁.2.le⟩ ⟨hu₁.1.trans hu1, hle⟩ hu1
    · exact hfu₂ ▸ hanti ⟨hge, hu2.trans hu₂.2⟩ ⟨hu₂.1.le, hu₂.2⟩ hu2

/-- Case `α > -1`, `c ≥ f(ubar)`: the admissible radial domain is empty. -/
theorem sphAdmissibleDomain_of_gt_neg_one_ge {α c ubar : ℝ} (hubar : ubar ∈ Set.Ioo 0 Real.pi)
    (hcrit : α * Real.sin ubar + ubar * Real.cos ubar = 0) (hc : sphParamFunc α ubar ≤ c) :
    sphAdmissibleDomain α c = ∅ := by
  obtain ⟨-, -, hmono, hanti⟩ := sphParamFunc_critPt_mono hubar hcrit
  ext u; simp only [mem_sphAdmissibleDomain, Set.mem_empty_iff_false, iff_false, not_and]
  intro hu hlt
  rcases le_total u ubar with hle | hge
  · linarith [hmono.monotoneOn ⟨hu.1, hle⟩ ⟨hubar.1, le_rfl⟩ hle]
  · linarith [hanti.antitoneOn ⟨le_rfl, hubar.2⟩ ⟨hge, hu.2⟩ hge]

/-- For `α < -1`, `sphParamFunc α` is strictly decreasing on `(0, π)`. -/
theorem strictAntiOn_sphParamFunc_of_lt_neg_one {α : ℝ} (hα : α < -1) :
    StrictAntiOn (sphParamFunc α) (Set.Ioo 0 Real.pi) :=
  strictAntiOn_sphParamFunc_of_le_neg_one hα.le

/-- Limit at `0+` for `α < -1`: `u ^ α * Real.sin u → +∞` as `u → 0+`. -/
theorem tendsto_sphParamFunc_zero_of_lt_neg_one {α : ℝ} (hα : α < -1) :
    Tendsto (sphParamFunc α) (𝓝[>] 0) atTop := by
  have hpos_exp : 0 < -(α + 1) := by linarith
  have hpow : Tendsto (fun u : ℝ ↦ u ^ (-(α + 1))) (𝓝[>] 0) (𝓝[>] 0) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨?_, Filter.eventually_of_mem self_mem_nhdsWithin fun u hu ↦ Real.rpow_pos_of_pos hu _⟩
    have hc := (Real.continuousAt_rpow_const (0 : ℝ) (-(α + 1)) (Or.inr hpos_exp.le)).tendsto
    rw [Real.zero_rpow hpos_exp.ne'] at hc; exact hc.mono_left nhdsWithin_le_nhds
  have hmul := Filter.Tendsto.atTop_mul_pos zero_lt_one hpow.inv_tendsto_nhdsGT_zero
    tendsto_sphParamFunc_neg_one_zero
  refine hmul.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with u hu
  rw [Pi.inv_apply, sphParamFunc_def, sphParamFunc_def, ← Real.rpow_neg hu.le, ← mul_assoc,
    ← Real.rpow_add hu]
  ring_nf

/-- Case `α < -1`, `c > 0`: there is a unique `u₀ ∈ (0, π)` with `sphParamFunc α u₀ = c`, and the
admissible radial domain is `(0, u₀)`. -/
theorem sphAdmissibleDomain_of_lt_neg_one {α c : ℝ} (hα : α < -1) (hc : 0 < c) :
    ∃! u₀ : ℝ, u₀ ∈ Set.Ioo 0 Real.pi ∧ sphParamFunc α u₀ = c ∧
      sphAdmissibleDomain α c = Set.Ioo 0 u₀ := by
  have hev : ∀ᶠ u in 𝓝[>] (0 : ℝ), u ∈ Set.Ioo 0 Real.pi ∧ c < sphParamFunc α u :=
    Filter.inter_mem (Ioo_mem_nhdsGT Real.pi_pos)
      ((tendsto_sphParamFunc_zero_of_lt_neg_one hα).eventually (eventually_gt_atTop c))
  exact existsUnique_admissible_of_strictAntiOn (strictAntiOn_sphParamFunc_of_lt_neg_one hα)
    hc hev.exists

end Papers.arxiv_2510_00544
