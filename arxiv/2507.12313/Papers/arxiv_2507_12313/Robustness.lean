module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Subhanker Howlader, Sayantan Mondal,
   Prasenjit Das, "Velocity Distribution and Diffusion of an Athermal Inertial Run-and-Tumble
   Particle in a Shear-Thickening Medium", arXiv:2507.12313 (v1),
   https://arxiv.org/abs/2507.12313v1, DOI: https://doi.org/10.1103/sy7f-7mn4. Public domain
   dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided
   without warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2507_12313/README.md.
-/

public import Papers.arxiv_2507_12313.SteadyState
public import Mathlib.Analysis.Asymptotics.AsymptoticEquivalent

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Group.Measure
import Mathlib.MeasureTheory.Integral.Bochner.FundThmCalculus
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# Robustness of Transitions in `W_s(v)` Under Cubic Shear-Thickening Drag

Analytical results for an athermal inertial run-and-tumble particle under cubic shear-thickening
viscous drag `f(v) = v³` (`arXiv:2507.12313v1`, Section 4, Eq. `apeqn41`): deterministic velocity
confinement to `[-sigma^(1/3), sigma^(1/3)]`, exact Fokker–Planck steady-state distribution
`W_s^{(3)}(v)` and unit normalization, near-boundary power-law asymptotics at `v → ±sigma^(1/3)`,
complete classification of the three boundary transition regimes (divergence, vertical-tangent
cusp, and horizontal tangent), and strict separation of the cubic transition curve
`lam = 3 * sigma^(2/3)` from the tangent-drag transition curve `lam = 1 + sigma²`.

## Main declarations

* `cubicMaxVelocity_pos`, `cubicMaxVelocity_cubed`, `cubicMaxVelocity_pow_six`,
  `sub_pow_six_pos_of_mem_Ioo`, `cubicDeterministicVelRHS_pos_state_zero`,
  `cubicDeterministicVelRHS_neg_state_zero`, `cubic_deterministic_velocity_confined`:
  deterministic attractors `±sigma^(1/3)` and positive invariance of
  `[-cubicMaxVelocity sigma, cubicMaxVelocity sigma]`.
* `cubicUnnormSteadyStateDist_pos`, `cubicUnnormSteadyStateDist_nonneg`,
  `cubicUnnormSteadyStateDist_even`, `cubicSteadyStateDist_even`,
  `cubicUnnormSteadyStateDist_hasDerivAt`, `cubicSteadyStateDist_hasDerivAt`,
  `cubicUnnormSteadyStateDist_integrableOn`, `cubicNormalizationConst_pos`,
  `integral_cubicSteadyStateDist_eq_one`: positivity, parity, steady-state Fokker–Planck ODE
  verification, integrability, and unit normalization of `W_s^{(3)}(v)`.
* `cubicBoundaryPrefactor`, `cubicBoundaryPrefactor_pos`, `cubicSteadyStateDist_asymp_right`,
  `cubicSteadyStateDist_deriv_asymp_right`, `cubicSteadyStateDist_asymp_left`,
  `cubicSteadyStateDist_deriv_asymp_left`, `cubic_transition_regimes`,
  `robustness_threshold_comparison`: universal near-boundary power-law transitions at
  `v → ±sigma^(1/3)` and comparison of the `sigma`–`lam` transition curves.

## Source correspondence

* `main.tex`, Section `sec4` (`apeqn41`):
  cubic shear-thickening Langevin equation `dv/dt = -v³ + η(t)`, maximum velocity
  `v_m = ±sigma^(1/3)`, universality of near-boundary transitions in `W_s(v)`, and dependence of
  the `sigma`–`lam` transition curve on the drag function `f(v)`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2507_12313

open MeasureTheory Set Filter Asymptotics
open scoped Topology

/-! ### Cubic shear-thickening deterministic velocity bounds -/

/-- Positivity of `cubicMaxVelocity sigma = sigma^(1/3)` when `0 < sigma`. -/
theorem cubicMaxVelocity_pos {sigma : ℝ} (hsigma : 0 < sigma) :
    0 < cubicMaxVelocity sigma := by
  rw [cubicMaxVelocity_def]
  exact Real.rpow_pos_of_pos hsigma _

/-- Cube identity `(cubicMaxVelocity sigma) ^ 3 = sigma` for `0 ≤ sigma`. -/
theorem cubicMaxVelocity_cubed {sigma : ℝ} (hsigma : 0 ≤ sigma) :
    (cubicMaxVelocity sigma) ^ 3 = sigma := by
  rw [cubicMaxVelocity_def, ← Real.rpow_natCast]
  calc Real.rpow (Real.rpow sigma (1 / 3 : ℝ)) ((3 : ℕ) : ℝ)
      = Real.rpow sigma ((1 / 3 : ℝ) * ((3 : ℕ) : ℝ)) := (Real.rpow_mul hsigma _ _).symm
    _ = Real.rpow sigma 1 := by norm_num
    _ = sigma := Real.rpow_one sigma

/-- Square identity `(cubicMaxVelocity sigma) ^ 2 = sigma ^ (2 / 3)` for `0 ≤ sigma`. -/
theorem cubicMaxVelocity_sq_eq_rpow {sigma : ℝ} (hsigma : 0 ≤ sigma) :
    (cubicMaxVelocity sigma) ^ 2 = Real.rpow sigma (2 / 3 : ℝ) := by
  rw [cubicMaxVelocity_def, ← Real.rpow_natCast]
  calc Real.rpow (Real.rpow sigma (1 / 3 : ℝ)) ((2 : ℕ) : ℝ)
      = Real.rpow sigma ((1 / 3 : ℝ) * ((2 : ℕ) : ℝ)) := (Real.rpow_mul hsigma _ _).symm
    _ = Real.rpow sigma (2 / 3 : ℝ) := by norm_num

/-- Sixth-power identity `(cubicMaxVelocity sigma) ^ 6 = sigma ^ 2` for `0 ≤ sigma`. -/
theorem cubicMaxVelocity_pow_six {sigma : ℝ} (hsigma : 0 ≤ sigma) :
    (cubicMaxVelocity sigma) ^ 6 = sigma ^ 2 := by
  have h3 : (cubicMaxVelocity sigma) ^ 3 = sigma := cubicMaxVelocity_cubed hsigma
  calc (cubicMaxVelocity sigma) ^ 6 = ((cubicMaxVelocity sigma) ^ 3) ^ 2 := by ring
    _ = sigma ^ 2 := by rw [h3]

/-- Positivity of `sigma ^ 2 - v ^ 6` on `(-cubicMaxVelocity sigma, cubicMaxVelocity sigma)`
for `0 < sigma`. -/
theorem sub_pow_six_pos_of_mem_Ioo {sigma v : ℝ} (hsigma : 0 < sigma)
    (hv : v ∈ Ioo (-cubicMaxVelocity sigma) (cubicMaxVelocity sigma)) :
    0 < sigma ^ 2 - v ^ 6 := by
  have habs : |v| < cubicMaxVelocity sigma := abs_lt.mpr hv
  have hpow : |v| ^ 6 < (cubicMaxVelocity sigma) ^ 6 :=
    pow_lt_pow_left₀ habs (abs_nonneg v) (by norm_num)
  have habs6 : |v| ^ 6 = v ^ 6 := by
    calc |v| ^ 6 = (|v| ^ 2) ^ 3 := by ring
      _ = (v ^ 2) ^ 3 := by rw [sq_abs]
      _ = v ^ 6 := by ring
  rw [habs6, cubicMaxVelocity_pow_six hsigma.le] at hpow
  linarith

/-- In the `+sigma` active force state (`σ = 1`), `v = cubicMaxVelocity sigma` is a fixed point
of the cubic deterministic velocity field `-v³ + σ * sigma`. -/
theorem cubicDeterministicVelRHS_pos_state_zero {sigma : ℝ} (hsigma : 0 ≤ sigma) :
    cubicDeterministicVelRHS sigma 1 (cubicMaxVelocity sigma) = 0 := by
  rw [cubicDeterministicVelRHS_def, cubicMaxVelocity_cubed hsigma]
  ring

/-- In the `-sigma` active force state (`σ = -1`), `v = -cubicMaxVelocity sigma` is a fixed point
of the cubic deterministic velocity field `-v³ + σ * sigma`. -/
theorem cubicDeterministicVelRHS_neg_state_zero {sigma : ℝ} (hsigma : 0 ≤ sigma) :
    cubicDeterministicVelRHS sigma (-1) (-cubicMaxVelocity sigma) = 0 := by
  rw [cubicDeterministicVelRHS_def]
  have hneg : (-cubicMaxVelocity sigma) ^ 3 = -((cubicMaxVelocity sigma) ^ 3) := by ring
  rw [hneg, cubicMaxVelocity_cubed hsigma]
  ring

private lemma cubic_confined_upper {sigma T : ℝ} (hsigma : 0 < sigma)
    {v η : ℝ → ℝ}
    (hv_cont : ContinuousOn v (Icc 0 T))
    (hv_deriv : ∀ t ∈ Ioo 0 T, HasDerivAt v (-(v t ^ 3) + η t) t)
    (hη_bound : ∀ t ∈ Ioo 0 T, η t ≤ sigma)
    (hv0 : v 0 ≤ cubicMaxVelocity sigma) :
    ∀ t ∈ Icc 0 T, v t ≤ cubicMaxVelocity sigma := by
  intro t ht
  by_contra hlt
  push Not at hlt
  let S : Set ℝ := {u ∈ Icc 0 t | v u ≤ cubicMaxVelocity sigma}
  have h0S : (0 : ℝ) ∈ S := ⟨⟨le_rfl, ht.1⟩, hv0⟩
  have hS_bdd : BddAbove S := ⟨t, fun u hu ↦ hu.1.2⟩
  let s : ℝ := sSup S
  have hs_ge0 : 0 ≤ s := le_csSup hS_bdd h0S
  have hs_let : s ≤ t := csSup_le ⟨0, h0S⟩ (fun u hu ↦ hu.1.2)
  have hsub_t : Icc 0 t ⊆ Icc 0 T := Icc_subset_Icc_right ht.2
  have hv_cont_t : ContinuousOn v (Icc 0 t) := hv_cont.mono hsub_t
  have hs_mem : s ∈ Icc 0 t := ⟨hs_ge0, hs_let⟩
  have hs_le : v s ≤ cubicMaxVelocity sigma := by
    by_contra hnot
    push Not at hnot
    have hnhds : ∀ᶠ u in nhdsWithin s (Icc 0 t), cubicMaxVelocity sigma < v u :=
      (hv_cont_t s hs_mem).eventually (lt_mem_nhds hnot)
    rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hnhds
    obtain ⟨δ, hδ_pos, hδ⟩ := hnhds
    obtain ⟨u, huS, hus⟩ := exists_lt_of_lt_csSup ⟨0, h0S⟩ (sub_lt_self s hδ_pos)
    have hu_le_s : u ≤ s := le_csSup hS_bdd huS
    have hdist : dist u s < δ := by
      rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr hu_le_s)]
      linarith
    have hgt := hδ hdist huS.1
    linarith [huS.2]
  have hs_lt_t : s < t := lt_of_le_of_ne hs_let (fun hst ↦ not_lt.mpr (hst ▸ hs_le) hlt)
  have hv_cont_st : ContinuousOn v (Icc s t) := hv_cont_t.mono (Icc_subset_Icc_left hs_ge0)
  obtain ⟨c, hc, hslope⟩ :=
    exists_hasDerivAt_eq_slope v (deriv v) hs_lt_t hv_cont_st
      (fun c hc ↦ (hv_deriv c ⟨lt_of_le_of_lt hs_ge0 hc.1,
        lt_of_lt_of_le hc.2 ht.2⟩).differentiableAt.hasDerivAt)
  have hc_0T : c ∈ Ioo 0 T := ⟨lt_of_le_of_lt hs_ge0 hc.1, lt_of_lt_of_le hc.2 ht.2⟩
  have hderiv_c : deriv v c = -(v c ^ 3) + η c := (hv_deriv c hc_0T).deriv
  have hvc_gt : cubicMaxVelocity sigma < v c := by
    by_contra hvc_le
    push Not at hvc_le
    have hcS : c ∈ S := ⟨⟨hc_0T.1.le, hc.2.le⟩, hvc_le⟩
    exact not_lt_of_ge (le_csSup hS_bdd hcS) hc.1
  have hcube_gt : sigma < v c ^ 3 := by
    have hpow := pow_lt_pow_left₀ hvc_gt (cubicMaxVelocity_pos hsigma).le (by norm_num : 3 ≠ 0)
    rwa [cubicMaxVelocity_cubed hsigma.le] at hpow
  have hderiv_neg : deriv v c < 0 := by
    linarith [hderiv_c, hcube_gt, hη_bound c hc_0T]
  have hslope_pos : 0 < (v t - v s) / (t - s) :=
    div_pos (sub_pos.mpr (lt_of_le_of_lt hs_le hlt)) (sub_pos.mpr hs_lt_t)
  linarith

/-- Positive invariance of `[-cubicMaxVelocity sigma, cubicMaxVelocity sigma]` under the cubic
shear-thickening velocity dynamics `dv/dt = -v³ + η(t)` with `|η(t)| ≤ sigma`. -/
theorem cubic_deterministic_velocity_confined {sigma T : ℝ} (hsigma : 0 < sigma)
    {v η : ℝ → ℝ}
    (hv_cont : ContinuousOn v (Icc 0 T))
    (hv_deriv : ∀ t ∈ Ioo 0 T, HasDerivAt v (-(v t ^ 3) + η t) t)
    (hη_bound : ∀ t ∈ Ioo 0 T, |η t| ≤ sigma)
    (hv0 : |v 0| ≤ cubicMaxVelocity sigma) :
    ∀ t ∈ Icc 0 T, |v t| ≤ cubicMaxVelocity sigma := by
  rw [abs_le] at hv0
  have hupper := cubic_confined_upper hsigma hv_cont hv_deriv
    (fun t ht ↦ (abs_le.mp (hη_bound t ht)).2) hv0.2
  have hneg_cont : ContinuousOn (fun t ↦ -v t) (Icc 0 T) := hv_cont.neg
  have hneg_deriv : ∀ t ∈ Ioo 0 T, HasDerivAt (fun s ↦ -v s) (-((-v t) ^ 3) + (-η t)) t := by
    intro t ht
    convert (hv_deriv t ht).neg using 1
    ring
  have hlower := cubic_confined_upper hsigma hneg_cont hneg_deriv
    (fun t ht ↦ by
      have h1 : -sigma ≤ η t := (abs_le.mp (hη_bound t ht)).1
      linarith)
    (by linarith [hv0.1])
  intro t ht
  rw [abs_le]
  exact ⟨by linarith [hlower t ht], hupper t ht⟩

/-! ### Partial-fraction splitting and factorized form of `W_s^{(3)}(v)` -/

/-- Evaluation of `cubicUnnormSteadyStateDist` inside
`(-cubicMaxVelocity sigma, cubicMaxVelocity sigma)`. -/
@[simp]
theorem cubicUnnormSteadyStateDist_of_mem {sigma lam v : ℝ}
    (hv : v ∈ Ioo (-cubicMaxVelocity sigma) (cubicMaxVelocity sigma)) :
    cubicUnnormSteadyStateDist sigma lam v =
      (1 / (sigma ^ 2 - v ^ 6)) *
        Real.exp (-2 * lam * ∫ s in (0 : ℝ)..v, s ^ 3 / (sigma ^ 2 - s ^ 6)) := by
  simp [cubicUnnormSteadyStateDist_def, hv]

/-- Evaluation of `cubicUnnormSteadyStateDist` outside
`(-cubicMaxVelocity sigma, cubicMaxVelocity sigma)`. -/
@[simp]
theorem cubicUnnormSteadyStateDist_of_not_mem {sigma lam v : ℝ}
    (hv : v ∉ Ioo (-cubicMaxVelocity sigma) (cubicMaxVelocity sigma)) :
    cubicUnnormSteadyStateDist sigma lam v = 0 := by
  simp [cubicUnnormSteadyStateDist_def, hv]

private noncomputable def cubicRegIntegrand (sigma s : ℝ) : ℝ :=
  let vm := cubicMaxVelocity sigma
  s * (s ^ 2 - vm ^ 2) / (3 * vm ^ 2 * (vm ^ 4 + vm ^ 2 * s ^ 2 + s ^ 4))

private lemma cubicRegIntegrand_denom_pos {sigma : ℝ} (hsigma : 0 < sigma) (s : ℝ) :
    0 < (cubicMaxVelocity sigma) ^ 4 +
      (cubicMaxVelocity sigma) ^ 2 * s ^ 2 + s ^ 4 := by
  have hvm : 0 < cubicMaxVelocity sigma := cubicMaxVelocity_pos hsigma
  positivity

private lemma cubicRegIntegrand_continuous {sigma : ℝ} (hsigma : 0 < sigma) :
    Continuous (cubicRegIntegrand sigma) := by
  unfold cubicRegIntegrand
  have hvm : cubicMaxVelocity sigma ≠ 0 := (cubicMaxVelocity_pos hsigma).ne'
  refine (continuous_id.mul ((continuous_id.pow 2).sub continuous_const)).div ?_ ?_
  · exact continuous_const.mul
      ((continuous_const.add (continuous_const.mul (continuous_id.pow 2))).add
        (continuous_id.pow 4))
  · intro s
    exact mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero 2 hvm))
      (cubicRegIntegrand_denom_pos hsigma s).ne'

private lemma cubic_partial_fraction {sigma s : ℝ} (hsigma : 0 < sigma)
    (hs : s ∈ Ioo (-cubicMaxVelocity sigma) (cubicMaxVelocity sigma)) :
    s ^ 3 / (sigma ^ 2 - s ^ 6) =
      s / (3 * (cubicMaxVelocity sigma) ^ 2 * ((cubicMaxVelocity sigma) ^ 2 - s ^ 2)) +
        cubicRegIntegrand sigma s := by
  let vm := cubicMaxVelocity sigma
  have hvm_ne : vm ≠ 0 := (cubicMaxVelocity_pos hsigma).ne'
  have hsub6 : 0 < sigma ^ 2 - s ^ 6 := sub_pow_six_pos_of_mem_Ioo hsigma hs
  have hsub6_fac : sigma ^ 2 - s ^ 6 = (vm ^ 2 - s ^ 2) * (vm ^ 4 + vm ^ 2 * s ^ 2 + s ^ 4) := by
    calc sigma ^ 2 - s ^ 6 = vm ^ 6 - s ^ 6 := by rw [cubicMaxVelocity_pow_six hsigma.le]
      _ = (vm ^ 2 - s ^ 2) * (vm ^ 4 + vm ^ 2 * s ^ 2 + s ^ 4) := by ring
  have hq_pos : 0 < vm ^ 4 + vm ^ 2 * s ^ 2 + s ^ 4 := cubicRegIntegrand_denom_pos hsigma s
  have hsub2_ne : vm ^ 2 - s ^ 2 ≠ 0 := by
    intro h0
    rw [hsub6_fac, h0, zero_mul] at hsub6
    exact lt_irrefl (0 : ℝ) hsub6
  have hq_ne : vm ^ 4 + vm ^ 2 * s ^ 2 + s ^ 4 ≠ 0 := hq_pos.ne'
  change s ^ 3 / (sigma ^ 2 - s ^ 6) =
    s / (3 * vm ^ 2 * (vm ^ 2 - s ^ 2)) +
      s * (s ^ 2 - vm ^ 2) / (3 * vm ^ 2 * (vm ^ 4 + vm ^ 2 * s ^ 2 + s ^ 4))
  rw [hsub6_fac, div_add_div _ _
    (mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero 2 hvm_ne)) hsub2_ne)
    (mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero 2 hvm_ne)) hq_ne)]
  have hnum : s * (3 * vm ^ 2 * (vm ^ 4 + vm ^ 2 * s ^ 2 + s ^ 4)) +
      3 * vm ^ 2 * (vm ^ 2 - s ^ 2) * (s * (s ^ 2 - vm ^ 2)) =
      s ^ 3 * (9 * vm ^ 4) := by ring
  have hden : 3 * vm ^ 2 * (vm ^ 2 - s ^ 2) * (3 * vm ^ 2 * (vm ^ 4 + vm ^ 2 * s ^ 2 + s ^ 4)) =
      (vm ^ 2 - s ^ 2) * (vm ^ 4 + vm ^ 2 * s ^ 2 + s ^ 4) * (9 * vm ^ 4) := by ring
  rw [hnum, hden, mul_div_mul_right _ _ (mul_ne_zero (by norm_num) (pow_ne_zero 4 hvm_ne))]

private lemma integral_cubic_singular_part {sigma v : ℝ} (hsigma : 0 < sigma)
    (hv : v ∈ Ioo (-cubicMaxVelocity sigma) (cubicMaxVelocity sigma)) :
    ∫ s in (0 : ℝ)..v,
      s / (3 * (cubicMaxVelocity sigma) ^ 2 * ((cubicMaxVelocity sigma) ^ 2 - s ^ 2)) =
        -(1 / (6 * (cubicMaxVelocity sigma) ^ 2)) *
          Real.log (((cubicMaxVelocity sigma) ^ 2 - v ^ 2) / (cubicMaxVelocity sigma) ^ 2) := by
  let vm := cubicMaxVelocity sigma
  have hvm_pos : 0 < vm := cubicMaxVelocity_pos hsigma
  have hvm_ne : vm ≠ 0 := hvm_pos.ne'
  let F : ℝ → ℝ := fun u ↦ -(1 / (6 * vm ^ 2)) * Real.log ((vm ^ 2 - u ^ 2) / vm ^ 2)
  have hF0 : F 0 = 0 := by
    simp [F, div_self (pow_ne_zero 2 hvm_ne)]
  have hsub2_pos : ∀ u ∈ Ioo (-vm) vm, 0 < vm ^ 2 - u ^ 2 := by
    intro u hu
    have habs : |u| < vm := abs_lt.mpr hu
    have hsq : u ^ 2 < vm ^ 2 := by nlinarith [abs_nonneg u, sq_abs u]
    linarith
  have hderiv : ∀ u ∈ Ioo (-vm) vm,
      HasDerivAt F (u / (3 * vm ^ 2 * (vm ^ 2 - u ^ 2))) u := by
    intro u hu
    have hsub := hsub2_pos u hu
    have harg_pos : 0 < (vm ^ 2 - u ^ 2) / vm ^ 2 := div_pos hsub (sq_pos_of_pos hvm_pos)
    have hu2 : HasDerivAt (fun x : ℝ ↦ x ^ 2) (2 * u) u := by
      convert (hasDerivAt_id u).pow 2 using 1
      · ext x; simp
      · simp
    have hnum : HasDerivAt (fun x : ℝ ↦ (vm ^ 2 - x ^ 2) / vm ^ 2) (-(2 * u) / vm ^ 2) u :=
      (hu2.const_sub (vm ^ 2)).div_const (vm ^ 2)
    have hlog := (hnum.log harg_pos.ne').const_mul (-(1 / (6 * vm ^ 2)))
    refine hlog.congr_deriv ?_
    field_simp [hvm_ne, hsub.ne']
    ring
  have hint_sub : uIcc 0 v ⊆ Ioo (-vm) vm := by
    intro x hx
    rw [mem_uIcc] at hx
    rcases hx with h1 | h2
    · exact ⟨lt_of_lt_of_le (neg_lt_zero.mpr hvm_pos) h1.1, lt_of_le_of_lt h1.2 hv.2⟩
    · exact ⟨lt_of_lt_of_le hv.1 h2.1, lt_of_le_of_lt h2.2 hvm_pos⟩
  have hcont : ContinuousOn (fun u ↦ u / (3 * vm ^ 2 * (vm ^ 2 - u ^ 2))) (uIcc 0 v) := by
    intro u hu
    have hu' := hint_sub hu
    refine ContinuousAt.continuousWithinAt ?_
    refine continuousAt_id.div ?_ ?_
    · exact continuousAt_const.mul (continuousAt_const.sub (continuousAt_id.pow 2))
    · exact mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero 2 hvm_ne)) (hsub2_pos u hu').ne'
  have hint := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun u hu ↦ hderiv u (hint_sub hu)) hcont.intervalIntegrable
  simpa [F, hF0] using hint

private lemma integral_cubic_split {sigma v : ℝ} (hsigma : 0 < sigma)
    (hv : v ∈ Ioo (-cubicMaxVelocity sigma) (cubicMaxVelocity sigma)) :
    ∫ s in (0 : ℝ)..v, s ^ 3 / (sigma ^ 2 - s ^ 6) =
      -(1 / (6 * (cubicMaxVelocity sigma) ^ 2)) *
        Real.log (((cubicMaxVelocity sigma) ^ 2 - v ^ 2) / (cubicMaxVelocity sigma) ^ 2) +
        ∫ s in (0 : ℝ)..v, cubicRegIntegrand sigma s := by
  let vm := cubicMaxVelocity sigma
  have hvm_pos : 0 < vm := cubicMaxVelocity_pos hsigma
  have hint_sub : uIcc 0 v ⊆ Ioo (-vm) vm := by
    intro x hx
    rw [mem_uIcc] at hx
    rcases hx with h1 | h2
    · exact ⟨lt_of_lt_of_le (neg_lt_zero.mpr hvm_pos) h1.1, lt_of_le_of_lt h1.2 hv.2⟩
    · exact ⟨lt_of_lt_of_le hv.1 h2.1, lt_of_le_of_lt h2.2 hvm_pos⟩
  have hcongr : EqOn (fun s ↦ s ^ 3 / (sigma ^ 2 - s ^ 6))
      (fun s ↦ s / (3 * vm ^ 2 * (vm ^ 2 - s ^ 2)) + cubicRegIntegrand sigma s) (uIcc 0 v) :=
    fun s hs ↦ cubic_partial_fraction hsigma (hint_sub hs)
  have hcont1 : ContinuousOn (fun s ↦ s / (3 * vm ^ 2 * (vm ^ 2 - s ^ 2))) (uIcc 0 v) := by
    intro s hs
    have hs' := hint_sub hs
    have habs : |s| < vm := abs_lt.mpr hs'
    have hsub2 : 0 < vm ^ 2 - s ^ 2 := by nlinarith [abs_nonneg s, sq_abs s]
    refine ContinuousAt.continuousWithinAt ?_
    refine continuousAt_id.div ?_ ?_
    · exact continuousAt_const.mul (continuousAt_const.sub (continuousAt_id.pow 2))
    · exact mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero 2 hvm_pos.ne')) hsub2.ne'
  have hcont2 : ContinuousOn (cubicRegIntegrand sigma) (uIcc 0 v) :=
    (cubicRegIntegrand_continuous hsigma).continuousOn
  rw [intervalIntegral.integral_congr hcongr,
    intervalIntegral.integral_add hcont1.intervalIntegrable hcont2.intervalIntegrable,
    integral_cubic_singular_part hsigma hv]

private noncomputable def cubicUnnormRegFactor (sigma lam v : ℝ) : ℝ :=
  let vm := cubicMaxVelocity sigma
  let α := cubicBoundaryExponent sigma lam
  ((vm + v) ^ (α - 1)) /
    (vm ^ (2 * α) * (vm ^ 4 + vm ^ 2 * v ^ 2 + v ^ 4)) *
      Real.exp (-2 * lam * ∫ s in (0 : ℝ)..v, cubicRegIntegrand sigma s)

private lemma cubicUnnormSteadyStateDist_eq_rpow_mul {sigma lam v : ℝ} (hsigma : 0 < sigma)
    (hv : v ∈ Ioo (-cubicMaxVelocity sigma) (cubicMaxVelocity sigma)) :
    cubicUnnormSteadyStateDist sigma lam v =
      (cubicMaxVelocity sigma - v) ^ (cubicBoundaryExponent sigma lam - 1) *
        cubicUnnormRegFactor sigma lam v := by
  let vm := cubicMaxVelocity sigma
  let α := cubicBoundaryExponent sigma lam
  have hvm_pos : 0 < vm := cubicMaxVelocity_pos hsigma
  have hvm_ne : vm ≠ 0 := hvm_pos.ne'
  have hsub_pos : 0 < vm - v := sub_pos.mpr hv.2
  have hadd_pos : 0 < vm + v := by linarith [hv.1]
  have hsub2_pos : 0 < vm ^ 2 - v ^ 2 := by
    have hfac : vm ^ 2 - v ^ 2 = (vm - v) * (vm + v) := by ring
    rw [hfac]
    exact mul_pos hsub_pos hadd_pos
  have hα_eq : α = lam / (3 * vm ^ 2) := by
    change cubicBoundaryExponent sigma lam = lam / (3 * vm ^ 2)
    rw [cubicBoundaryExponent_def, cubicMaxVelocity_sq_eq_rpow hsigma.le]
  rw [cubicUnnormSteadyStateDist_of_mem hv, integral_cubic_split hsigma hv]
  have hexp_arg : -2 * lam *
      (-(1 / (6 * vm ^ 2)) * Real.log ((vm ^ 2 - v ^ 2) / vm ^ 2) +
        ∫ s in (0 : ℝ)..v, cubicRegIntegrand sigma s) =
      α * Real.log ((vm ^ 2 - v ^ 2) / vm ^ 2) +
        (-2 * lam * ∫ s in (0 : ℝ)..v, cubicRegIntegrand sigma s) := by
    rw [hα_eq]
    field_simp [hvm_ne]
    ring
  rw [hexp_arg, Real.exp_add, mul_comm α,
    ← Real.rpow_def_of_pos (div_pos hsub2_pos (sq_pos_of_pos hvm_pos))]
  have hfac2 : (vm ^ 2 - v ^ 2) / vm ^ 2 = ((vm - v) * (vm + v)) * (vm ^ 2)⁻¹ := by
    rw [div_eq_mul_inv]
    ring
  rw [hfac2, Real.mul_rpow (mul_nonneg hsub_pos.le hadd_pos.le) (inv_nonneg.mpr (sq_nonneg vm)),
    Real.mul_rpow hsub_pos.le hadd_pos.le, Real.inv_rpow (sq_nonneg vm),
    ← Real.rpow_natCast vm 2, ← Real.rpow_mul hvm_pos.le]
  have hsig6 : sigma ^ 2 - v ^ 6 = (vm - v) * (vm + v) * (vm ^ 4 + vm ^ 2 * v ^ 2 + v ^ 4) := by
    calc sigma ^ 2 - v ^ 6 = vm ^ 6 - v ^ 6 := by rw [cubicMaxVelocity_pow_six hsigma.le]
      _ = (vm - v) * (vm + v) * (vm ^ 4 + vm ^ 2 * v ^ 2 + v ^ 4) := by ring
  rw [hsig6, one_div, mul_inv, mul_inv, ← Real.rpow_neg_one (vm - v),
    ← Real.rpow_neg_one (vm + v)]
  have h2α : (2 : ℕ) * α = 2 * α := by norm_num
  rw [h2α]
  have hp1 : (vm - v) ^ (-1 : ℝ) * (vm - v) ^ α = (vm - v) ^ (α - 1) := by
    rw [← Real.rpow_add hsub_pos]
    ring_nf
  have hp2 : (vm + v) ^ (-1 : ℝ) * (vm + v) ^ α = (vm + v) ^ (α - 1) := by
    rw [← Real.rpow_add hadd_pos]
    ring_nf
  change ((vm - v) ^ (-1 : ℝ) * (vm + v) ^ (-1 : ℝ) * (vm ^ 4 + vm ^ 2 * v ^ 2 + v ^ 4)⁻¹) *
        (((vm - v) ^ α * (vm + v) ^ α * (vm ^ (2 * α))⁻¹) *
          Real.exp (-2 * lam * ∫ s in (0 : ℝ)..v, cubicRegIntegrand sigma s)) =
      (vm - v) ^ (α - 1) *
        ((vm + v) ^ (α - 1) / (vm ^ (2 * α) * (vm ^ 4 + vm ^ 2 * v ^ 2 + v ^ 4)) *
          Real.exp (-2 * lam * ∫ s in (0 : ℝ)..v, cubicRegIntegrand sigma s))
  rw [div_eq_mul_inv, mul_inv]
  calc ((vm - v) ^ (-1 : ℝ) * (vm + v) ^ (-1 : ℝ) * (vm ^ 4 + vm ^ 2 * v ^ 2 + v ^ 4)⁻¹) *
        (((vm - v) ^ α * (vm + v) ^ α * (vm ^ (2 * α))⁻¹) *
          Real.exp (-2 * lam * ∫ s in (0 : ℝ)..v, cubicRegIntegrand sigma s))
      = ((vm - v) ^ (-1 : ℝ) * (vm - v) ^ α) *
          (((vm + v) ^ (-1 : ℝ) * (vm + v) ^ α) *
            ((vm ^ (2 * α))⁻¹ * (vm ^ 4 + vm ^ 2 * v ^ 2 + v ^ 4)⁻¹) *
              Real.exp (-2 * lam * ∫ s in (0 : ℝ)..v, cubicRegIntegrand sigma s)) := by ring
    _ = (vm - v) ^ (α - 1) *
          ((vm + v) ^ (α - 1) * ((vm ^ (2 * α))⁻¹ * (vm ^ 4 + vm ^ 2 * v ^ 2 + v ^ 4)⁻¹) *
            Real.exp (-2 * lam * ∫ s in (0 : ℝ)..v, cubicRegIntegrand sigma s)) := by
        rw [hp1, hp2]

private lemma cubicUnnormRegFactor_continuousOn_Icc {sigma lam : ℝ} (hsigma : 0 < sigma) :
    ContinuousOn (cubicUnnormRegFactor sigma lam)
      (Icc 0 (cubicMaxVelocity sigma)) := by
  let vm := cubicMaxVelocity sigma
  let α := cubicBoundaryExponent sigma lam
  have hvm_pos : 0 < vm := cubicMaxVelocity_pos hsigma
  have hInt_cont : Continuous (fun v : ℝ ↦ ∫ s in (0 : ℝ)..v, cubicRegIntegrand sigma s) := by
    refine continuous_iff_continuousAt.mpr fun v ↦ ?_
    exact (intervalIntegral.integral_hasDerivAt_right
      ((cubicRegIntegrand_continuous hsigma).intervalIntegrable 0 v)
      ((cubicRegIntegrand_continuous hsigma).stronglyMeasurableAtFilter _ _)
      (cubicRegIntegrand_continuous hsigma).continuousAt).continuousAt
  intro v hv
  have hadd_pos : 0 < vm + v := by linarith [hvm_pos, hv.1]
  have hq_pos : 0 < vm ^ 4 + vm ^ 2 * v ^ 2 + v ^ 4 := cubicRegIntegrand_denom_pos hsigma v
  have hvm_pow_ne : vm ^ (2 * α) ≠ 0 := (Real.rpow_pos_of_pos hvm_pos _).ne'
  refine ContinuousAt.continuousWithinAt ?_
  change ContinuousAt (fun u ↦
    ((vm + u) ^ (α - 1)) / (vm ^ (2 * α) * (vm ^ 4 + vm ^ 2 * u ^ 2 + u ^ 4)) *
      Real.exp (-2 * lam * ∫ s in (0 : ℝ)..u, cubicRegIntegrand sigma s)) v
  refine ContinuousAt.mul ?_ ?_
  · refine ContinuousAt.div ?_ ?_ (mul_ne_zero hvm_pow_ne hq_pos.ne')
    · exact (continuousAt_const.add continuousAt_id).rpow_const (Or.inl hadd_pos.ne')
    · exact continuousAt_const.mul
        ((continuousAt_const.add (continuousAt_const.mul (continuousAt_id.pow 2))).add
          (continuousAt_id.pow 4))
  · exact Real.continuous_exp.continuousAt.comp (continuousAt_const.mul hInt_cont.continuousAt)

private lemma cubicUnnormRegFactor_differentiableAt {sigma lam v : ℝ} (hsigma : 0 < sigma)
    (hadd : 0 < cubicMaxVelocity sigma + v) :
    DifferentiableAt ℝ (cubicUnnormRegFactor sigma lam) v := by
  let vm := cubicMaxVelocity sigma
  let α := cubicBoundaryExponent sigma lam
  have hvm_pos : 0 < vm := cubicMaxVelocity_pos hsigma
  have hvm_pow_ne : vm ^ (2 * α) ≠ 0 := (Real.rpow_pos_of_pos hvm_pos _).ne'
  have hq_pos : 0 < vm ^ 4 + vm ^ 2 * v ^ 2 + v ^ 4 := cubicRegIntegrand_denom_pos hsigma v
  have hInt_diff : DifferentiableAt ℝ
      (fun u : ℝ ↦ ∫ s in (0 : ℝ)..u, cubicRegIntegrand sigma s) v :=
    (intervalIntegral.integral_hasDerivAt_right
      ((cubicRegIntegrand_continuous hsigma).intervalIntegrable 0 v)
      ((cubicRegIntegrand_continuous hsigma).stronglyMeasurableAtFilter _ _)
      (cubicRegIntegrand_continuous hsigma).continuousAt).differentiableAt
  change DifferentiableAt ℝ (fun u ↦
    ((vm + u) ^ (α - 1)) / (vm ^ (2 * α) * (vm ^ 4 + vm ^ 2 * u ^ 2 + u ^ 4)) *
      Real.exp (-2 * lam * ∫ s in (0 : ℝ)..u, cubicRegIntegrand sigma s)) v
  refine DifferentiableAt.mul ?_ ?_
  · refine DifferentiableAt.div ?_ ?_ (mul_ne_zero hvm_pow_ne hq_pos.ne')
    · exact ((differentiableAt_const vm).add differentiableAt_id).rpow_const (Or.inl hadd.ne')
    · exact (differentiableAt_const _).mul
        (((differentiableAt_const _).add ((differentiableAt_const _).mul
          (differentiableAt_id.pow 2))).add (differentiableAt_id.pow 4))
  · exact ((differentiableAt_const (-2 * lam)).mul hInt_diff).exp

private lemma cubicUnnormRegFactor_deriv_continuousAt {sigma lam : ℝ} (hsigma : 0 < sigma) :
    DifferentiableAt ℝ (cubicUnnormRegFactor sigma lam) (cubicMaxVelocity sigma) ∧
      ContinuousAt (deriv (cubicUnnormRegFactor sigma lam)) (cubicMaxVelocity sigma) := by
  let vm := cubicMaxVelocity sigma
  let α := cubicBoundaryExponent sigma lam
  let c0 : ℝ := (vm ^ (2 * α))⁻¹
  let A : ℝ → ℝ := fun v ↦ (vm + v) ^ (α - 1)
  let A' : ℝ → ℝ := fun v ↦ (α - 1) * (vm + v) ^ (α - 2)
  let B : ℝ → ℝ := fun v ↦ (vm ^ 4 + vm ^ 2 * v ^ 2 + v ^ 4)⁻¹
  let B' : ℝ → ℝ := fun v ↦
    -(2 * vm ^ 2 * v + 4 * v ^ 3) / (vm ^ 4 + vm ^ 2 * v ^ 2 + v ^ 4) ^ 2
  let E : ℝ → ℝ := fun v ↦ Real.exp (-2 * lam * ∫ s in (0 : ℝ)..v, cubicRegIntegrand sigma s)
  let E' : ℝ → ℝ := fun v ↦ E v * (-2 * lam * cubicRegIntegrand sigma v)
  let H' : ℝ → ℝ := fun v ↦ c0 * ((A' v * B v + A v * B' v) * E v + A v * B v * E' v)
  have hvm_pos : 0 < vm := cubicMaxVelocity_pos hsigma
  have hInt_hasDeriv : ∀ v : ℝ,
      HasDerivAt (fun u : ℝ ↦ ∫ s in (0 : ℝ)..u, cubicRegIntegrand sigma s)
        (cubicRegIntegrand sigma v) v := fun v ↦
    intervalIntegral.integral_hasDerivAt_right
      ((cubicRegIntegrand_continuous hsigma).intervalIntegrable 0 v)
      ((cubicRegIntegrand_continuous hsigma).stronglyMeasurableAtFilter _ _)
      (cubicRegIntegrand_continuous hsigma).continuousAt
  have hHasDeriv_pos : ∀ v : ℝ, 0 < vm + v →
      HasDerivAt (cubicUnnormRegFactor sigma lam) (H' v) v := by
    intro v hadd
    have hA : HasDerivAt A (A' v) v := by
      have h1 : HasDerivAt (fun u : ℝ ↦ vm + u) 1 v := by
        simpa using (hasDerivAt_id v).const_add vm
      convert h1.rpow_const (p := α - 1) (Or.inl hadd.ne') using 1
      dsimp only [A']
      ring_nf
    have hq_pos : 0 < vm ^ 4 + vm ^ 2 * v ^ 2 + v ^ 4 := cubicRegIntegrand_denom_pos hsigma v
    have hB : HasDerivAt B (B' v) v := by
      have hv2 : HasDerivAt (fun u : ℝ ↦ u ^ 2) (2 * v) v := by
        convert (hasDerivAt_id v).pow 2 using 1
        · ext u; simp
        · simp
      have hv4 : HasDerivAt (fun u : ℝ ↦ u ^ 4) (4 * v ^ 3) v := by
        convert (hasDerivAt_id v).pow 4 using 1
        · ext u; simp
        · simp
      have hq : HasDerivAt (fun u : ℝ ↦ vm ^ 4 + vm ^ 2 * u ^ 2 + u ^ 4)
          (0 + vm ^ 2 * (2 * v) + 4 * v ^ 3) v :=
        ((hasDerivAt_const v (vm ^ 4)).add (hv2.const_mul (vm ^ 2))).add hv4
      convert hq.inv hq_pos.ne' using 1
      dsimp only [B']
      ring
    have hE : HasDerivAt E (E' v) v := by
      convert ((hInt_hasDeriv v).const_mul (-2 * lam)).exp using 1
    have hfun : cubicUnnormRegFactor sigma lam = fun u ↦ c0 * (A u * B u * E u) := by
      ext u
      change ((vm + u) ^ (α - 1)) / (vm ^ (2 * α) * (vm ^ 4 + vm ^ 2 * u ^ 2 + u ^ 4)) *
          Real.exp (-2 * lam * ∫ s in (0 : ℝ)..u, cubicRegIntegrand sigma s) =
        c0 * (A u * B u * E u)
      dsimp only [c0, A, B, E]
      rw [div_eq_mul_inv, mul_inv]
      ring
    rw [hfun]
    exact ((hA.mul hB).mul hE).const_mul c0
  have hvm_add : 0 < vm + vm := by linarith
  refine ⟨(hHasDeriv_pos vm hvm_add).differentiableAt, ?_⟩
  have heq_nhds : deriv (cubicUnnormRegFactor sigma lam) =ᶠ[nhds vm] H' := by
    filter_upwards [(isOpen_lt continuous_const (continuous_const.add continuous_id)).mem_nhds
      hvm_add] with v hv
    exact (hHasDeriv_pos v hv).deriv
  rw [continuousAt_congr heq_nhds]
  have hInt_cont : Continuous (fun u : ℝ ↦ ∫ s in (0 : ℝ)..u, cubicRegIntegrand sigma s) :=
    continuous_iff_continuousAt.mpr fun u ↦ (hInt_hasDeriv u).continuousAt
  have hA_cont : ContinuousAt A vm :=
    (continuousAt_const.add continuousAt_id).rpow_const (Or.inl hvm_add.ne')
  have hA'_cont : ContinuousAt A' vm :=
    continuousAt_const.mul
      ((continuousAt_const.add continuousAt_id).rpow_const (Or.inl hvm_add.ne'))
  have hB_cont : ContinuousAt B vm :=
    (((continuousAt_const.add (continuousAt_const.mul (continuousAt_id.pow 2))).add
      (continuousAt_id.pow 4))).inv₀ (cubicRegIntegrand_denom_pos hsigma vm).ne'
  have hB'_cont : ContinuousAt B' vm := by
    refine ContinuousAt.div ?_ ?_ (pow_ne_zero 2 (cubicRegIntegrand_denom_pos hsigma vm).ne')
    · exact ((continuousAt_const.mul continuousAt_id).add
        (continuousAt_const.mul (continuousAt_id.pow 3))).neg
    · exact (((continuousAt_const.add (continuousAt_const.mul (continuousAt_id.pow 2))).add
        (continuousAt_id.pow 4))).pow 2
  have hE_cont : ContinuousAt E vm :=
    Real.continuous_exp.continuousAt.comp (continuousAt_const.mul hInt_cont.continuousAt)
  have hE'_cont : ContinuousAt E' vm :=
    hE_cont.mul (continuousAt_const.mul (cubicRegIntegrand_continuous hsigma).continuousAt)
  exact continuousAt_const.mul
    (((hA'_cont.mul hB_cont).add (hA_cont.mul hB'_cont)).mul hE_cont |>.add
      ((hA_cont.mul hB_cont).mul hE'_cont))

/-! ### Positivity, parity, Fokker–Planck ODE, and normalization of `W_s^{(3)}(v)` -/

/-- Strict positivity of `cubicUnnormSteadyStateDist sigma lam v` on
`(-cubicMaxVelocity sigma, cubicMaxVelocity sigma)` for `0 < sigma`. -/
theorem cubicUnnormSteadyStateDist_pos {sigma lam v : ℝ} (hsigma : 0 < sigma)
    (hv : v ∈ Ioo (-cubicMaxVelocity sigma) (cubicMaxVelocity sigma)) :
    0 < cubicUnnormSteadyStateDist sigma lam v := by
  rw [cubicUnnormSteadyStateDist_of_mem hv]
  exact mul_pos (one_div_pos.mpr (sub_pow_six_pos_of_mem_Ioo hsigma hv)) (Real.exp_pos _)

/-- Nonnegativity of `cubicUnnormSteadyStateDist sigma lam v` on all of `ℝ` for `0 < sigma`. -/
theorem cubicUnnormSteadyStateDist_nonneg {sigma lam : ℝ} (hsigma : 0 < sigma) (v : ℝ) :
    0 ≤ cubicUnnormSteadyStateDist sigma lam v := by
  by_cases hv : v ∈ Ioo (-cubicMaxVelocity sigma) (cubicMaxVelocity sigma)
  · exact (cubicUnnormSteadyStateDist_pos hsigma hv).le
  · simp [hv]

/-- Even symmetry
`cubicUnnormSteadyStateDist sigma lam (-v) = cubicUnnormSteadyStateDist sigma lam v`. -/
theorem cubicUnnormSteadyStateDist_even (sigma lam v : ℝ) :
    cubicUnnormSteadyStateDist sigma lam (-v) = cubicUnnormSteadyStateDist sigma lam v := by
  by_cases hv : v ∈ Ioo (-cubicMaxVelocity sigma) (cubicMaxVelocity sigma)
  · have hneg : -v ∈ Ioo (-cubicMaxVelocity sigma) (cubicMaxVelocity sigma) :=
      ⟨by linarith [hv.2], by linarith [hv.1]⟩
    rw [cubicUnnormSteadyStateDist_of_mem hneg, cubicUnnormSteadyStateDist_of_mem hv]
    have hpow : (-v) ^ 6 = v ^ 6 := by ring
    have hint : ∫ s in (0 : ℝ)..(-v), s ^ 3 / (sigma ^ 2 - s ^ 6) =
        ∫ s in (0 : ℝ)..v, s ^ 3 / (sigma ^ 2 - s ^ 6) := by
      have hcomp := intervalIntegral.integral_comp_neg
        (fun s ↦ s ^ 3 / (sigma ^ 2 - s ^ 6)) (a := 0) (b := v)
      have hodd : (fun s ↦ (-s) ^ 3 / (sigma ^ 2 - (-s) ^ 6)) =
          fun s ↦ -(s ^ 3 / (sigma ^ 2 - s ^ 6)) := by
        ext s; ring
      rw [hodd, intervalIntegral.integral_neg, neg_zero,
        intervalIntegral.integral_symm 0 (-v)] at hcomp
      linarith
    rw [hpow, hint]
  · have hneg : -v ∉ Ioo (-cubicMaxVelocity sigma) (cubicMaxVelocity sigma) := fun h ↦
      hv ⟨by linarith [h.2], by linarith [h.1]⟩
    rw [cubicUnnormSteadyStateDist_of_not_mem hneg, cubicUnnormSteadyStateDist_of_not_mem hv]

/-- Even symmetry `cubicSteadyStateDist sigma lam (-v) = cubicSteadyStateDist sigma lam v`. -/
theorem cubicSteadyStateDist_even (sigma lam v : ℝ) :
    cubicSteadyStateDist sigma lam (-v) = cubicSteadyStateDist sigma lam v := by
  rw [cubicSteadyStateDist_def, cubicSteadyStateDist_def, cubicUnnormSteadyStateDist_even]

/-- Exact derivative of `cubicUnnormSteadyStateDist sigma lam` on
`(-cubicMaxVelocity sigma, cubicMaxVelocity sigma)`, verifying the steady-state Fokker–Planck
ODE `W_s'(v) = (2 * v³ / (sigma² - v⁶)) * (3 * v² - lam) * W_s(v)`. -/
theorem cubicUnnormSteadyStateDist_hasDerivAt {sigma lam v : ℝ} (hsigma : 0 < sigma)
    (hv : v ∈ Ioo (-cubicMaxVelocity sigma) (cubicMaxVelocity sigma)) :
    HasDerivAt (cubicUnnormSteadyStateDist sigma lam)
      ((2 * v ^ 3 / (sigma ^ 2 - v ^ 6)) * (3 * v ^ 2 - lam) *
        cubicUnnormSteadyStateDist sigma lam v) v := by
  let vm := cubicMaxVelocity sigma
  have hvm_pos : 0 < vm := cubicMaxVelocity_pos hsigma
  have hsub : 0 < sigma ^ 2 - v ^ 6 := sub_pow_six_pos_of_mem_Ioo hsigma hv
  let g : ℝ → ℝ := fun s ↦ s ^ 3 / (sigma ^ 2 - s ^ 6)
  have hg_cont : ContinuousOn g (Ioo (-vm) vm) := by
    intro s hs
    refine ContinuousAt.continuousWithinAt ?_
    exact (continuousAt_id.pow 3).div
      (continuousAt_const.sub (continuousAt_id.pow 6))
      (sub_pow_six_pos_of_mem_Ioo hsigma hs).ne'
  have hint_sub : uIcc 0 v ⊆ Ioo (-vm) vm := by
    intro x hx
    rw [mem_uIcc] at hx
    rcases hx with h1 | h2
    · exact ⟨lt_of_lt_of_le (neg_lt_zero.mpr hvm_pos) h1.1, lt_of_le_of_lt h1.2 hv.2⟩
    · exact ⟨lt_of_lt_of_le hv.1 h2.1, lt_of_le_of_lt h2.2 hvm_pos⟩
  have hInt_deriv : HasDerivAt (fun u ↦ ∫ s in (0 : ℝ)..u, g s) (g v) v :=
    intervalIntegral.integral_hasDerivAt_right
      ((hg_cont.mono hint_sub).intervalIntegrable)
      (hg_cont.stronglyMeasurableAtFilter isOpen_Ioo v hv)
      ((hg_cont v hv).continuousAt (isOpen_Ioo.mem_nhds hv))
  have hv6 : HasDerivAt (fun u : ℝ ↦ u ^ 6) (6 * v ^ 5) v := by
    convert (hasDerivAt_id v).pow 6 using 1
    · ext u; simp
    · simp
  have hinv : HasDerivAt (fun u ↦ 1 / (sigma ^ 2 - u ^ 6))
      (-(-(6 * v ^ 5)) / (sigma ^ 2 - v ^ 6) ^ 2) v := by
    have h1 := (hv6.const_sub (sigma ^ 2)).inv hsub.ne'
    convert h1 using 1
    ext u; simp [one_div]
  have hexp : HasDerivAt (fun u ↦ Real.exp (-2 * lam * ∫ s in (0 : ℝ)..u, g s))
      (Real.exp (-2 * lam * ∫ s in (0 : ℝ)..v, g s) * (-2 * lam * g v)) v :=
    (hInt_deriv.const_mul (-2 * lam)).exp
  have hprod := hinv.mul hexp
  have hnhds : cubicUnnormSteadyStateDist sigma lam =ᶠ[nhds v]
      fun u ↦ (1 / (sigma ^ 2 - u ^ 6)) * Real.exp (-2 * lam * ∫ s in (0 : ℝ)..u, g s) :=
    Filter.eventuallyEq_of_mem (isOpen_Ioo.mem_nhds hv)
      (fun _ hu ↦ cubicUnnormSteadyStateDist_of_mem hu)
  refine (hprod.congr_of_eventuallyEq hnhds).congr_deriv ?_
  rw [cubicUnnormSteadyStateDist_of_mem hv]
  dsimp only [g]
  have hsub_ne : sigma ^ 2 - v ^ 6 ≠ 0 := hsub.ne'
  field_simp [hsub_ne]
  ring

/-- Exact derivative of the normalized cubic steady-state velocity distribution
`cubicSteadyStateDist` on `(-cubicMaxVelocity sigma, cubicMaxVelocity sigma)`. -/
theorem cubicSteadyStateDist_hasDerivAt {sigma lam v : ℝ} (hsigma : 0 < sigma)
    (hv : v ∈ Ioo (-cubicMaxVelocity sigma) (cubicMaxVelocity sigma)) :
    HasDerivAt (cubicSteadyStateDist sigma lam)
      ((2 * v ^ 3 / (sigma ^ 2 - v ^ 6)) * (3 * v ^ 2 - lam) *
        cubicSteadyStateDist sigma lam v) v := by
  have hfun : cubicSteadyStateDist sigma lam =
      fun u ↦ cubicNormalizationConst sigma lam * cubicUnnormSteadyStateDist sigma lam u := by
    ext u; exact cubicSteadyStateDist_def sigma lam u
  rw [hfun]
  convert (cubicUnnormSteadyStateDist_hasDerivAt hsigma hv).const_mul
    (cubicNormalizationConst sigma lam) using 1
  ring

private lemma cubic_measurePreserving_sub_left (c : ℝ) :
    MeasurePreserving (fun v : ℝ ↦ c - v) volume volume := by
  refine ⟨measurable_const.sub measurable_id, ?_⟩
  symm
  refine Measure.ext_of_Ioc _ _ fun a b _ ↦ ?_
  rw [Measure.map_apply (by fun_prop) measurableSet_Ioc]
  have hpre : (fun v : ℝ ↦ c - v) ⁻¹' Ioc a b = Ico (c - b) (c - a) := by
    ext v
    simp only [mem_preimage, mem_Ioc, mem_Ico]
    constructor <;> intro h <;> exact ⟨by linarith [h.2], by linarith [h.1]⟩
  rw [hpre, Real.volume_Ico, Real.volume_Ioc]
  congr 1
  ring

private lemma cubicUnnormSteadyStateDist_integrableOn_half {sigma lam : ℝ}
    (hsigma : 0 < sigma) (hlam : 0 < lam) :
    IntegrableOn (cubicUnnormSteadyStateDist sigma lam) (Ioo 0 (cubicMaxVelocity sigma)) := by
  let vm := cubicMaxVelocity sigma
  let α := cubicBoundaryExponent sigma lam
  have hvm_pos : 0 < vm := cubicMaxVelocity_pos hsigma
  have hα_pos : 0 < α := div_pos hlam (mul_pos (by norm_num) (Real.rpow_pos_of_pos hsigma _))
  have haes : AEStronglyMeasurable (cubicUnnormSteadyStateDist sigma lam)
      (volume.restrict (Ioo 0 vm)) := by
    refine ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioo
    intro v hv
    have hv_sym : v ∈ Ioo (-vm) vm := ⟨lt_trans (neg_lt_zero.mpr hvm_pos) hv.1, hv.2⟩
    exact (cubicUnnormSteadyStateDist_hasDerivAt hsigma hv_sym).continuousAt.continuousWithinAt
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (cubicUnnormRegFactor_continuousOn_Icc (lam := lam) hsigma)
  have hrpow_id : IntegrableOn (fun y : ℝ ↦ y ^ (α - 1)) (Ioo 0 vm) :=
    (intervalIntegral.integrableOn_Ioo_rpow_iff hvm_pos).mpr (by linarith)
  have hmp : MeasurePreserving (fun v : ℝ ↦ vm - v) volume volume :=
    cubic_measurePreserving_sub_left vm
  have hpre : (fun v : ℝ ↦ vm - v) ⁻¹' Ioo 0 vm = Ioo 0 vm := by
    ext v
    simp only [mem_preimage, mem_Ioo]
    constructor <;> intro h <;> exact ⟨by linarith [h.2], by linarith [h.1]⟩
  have hrpow_shift : IntegrableOn (fun v : ℝ ↦ (vm - v) ^ (α - 1)) (Ioo 0 vm) := by
    have hcomp := hmp.integrableOn_comp_preimage (measurableEmbedding_subLeft _)
      (s := Ioo 0 vm) (f := fun y : ℝ ↦ y ^ (α - 1))
    rw [hpre] at hcomp
    exact hcomp.mpr hrpow_id
  refine (hrpow_shift.const_mul (max M 0)).mono' haes ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with v hv
  rw [Real.norm_of_nonneg (cubicUnnormSteadyStateDist_nonneg hsigma v)]
  have hv_sym : v ∈ Ioo (-vm) vm := ⟨lt_trans (neg_lt_zero.mpr hvm_pos) hv.1, hv.2⟩
  rw [cubicUnnormSteadyStateDist_eq_rpow_mul hsigma hv_sym]
  have hH_le : cubicUnnormRegFactor sigma lam v ≤ max M 0 :=
    le_trans (le_abs_self _) (le_trans (hM v ⟨hv.1.le, hv.2.le⟩) (le_max_left M 0))
  have hpow_nn : 0 ≤ (vm - v) ^ (α - 1) := Real.rpow_nonneg (sub_pos.mpr hv.2).le _
  calc (vm - v) ^ (α - 1) * cubicUnnormRegFactor sigma lam v
      ≤ (vm - v) ^ (α - 1) * max M 0 := mul_le_mul_of_nonneg_left hH_le hpow_nn
    _ = max M 0 * (vm - v) ^ (α - 1) := by ring

/-- Integrability of `cubicUnnormSteadyStateDist sigma lam` on
`(-cubicMaxVelocity sigma, cubicMaxVelocity sigma)` for all `0 < sigma` and `0 < lam`. -/
theorem cubicUnnormSteadyStateDist_integrableOn {sigma lam : ℝ}
    (hsigma : 0 < sigma) (hlam : 0 < lam) :
    IntegrableOn (cubicUnnormSteadyStateDist sigma lam)
      (Ioo (-cubicMaxVelocity sigma) (cubicMaxVelocity sigma)) := by
  let vm := cubicMaxVelocity sigma
  have hvm_pos : 0 < vm := cubicMaxVelocity_pos hsigma
  have hpos := cubicUnnormSteadyStateDist_integrableOn_half hsigma hlam
  have hmp : MeasurePreserving (fun v : ℝ ↦ (0 : ℝ) - v) volume volume :=
    cubic_measurePreserving_sub_left 0
  have hpre : (fun v : ℝ ↦ (0 : ℝ) - v) ⁻¹' Ioo 0 vm = Ioo (-vm) 0 := by
    ext v
    simp only [mem_preimage, mem_Ioo, zero_sub]
    constructor <;> intro h <;> exact ⟨by linarith [h.2], by linarith [h.1]⟩
  have hneg_comp : IntegrableOn (fun v ↦ cubicUnnormSteadyStateDist sigma lam ((0 : ℝ) - v))
      (Ioo (-vm) 0) := by
    have hcomp := hmp.integrableOn_comp_preimage (measurableEmbedding_subLeft 0)
      (s := Ioo 0 vm) (f := cubicUnnormSteadyStateDist sigma lam)
    rw [hpre] at hcomp
    exact hcomp.mpr hpos
  have hneg : IntegrableOn (cubicUnnormSteadyStateDist sigma lam) (Ioo (-vm) 0) :=
    hneg_comp.congr_fun (fun v _ ↦ by
      dsimp only; rw [zero_sub]; exact cubicUnnormSteadyStateDist_even sigma lam v)
      measurableSet_Ioo
  have hsplit : Ioo (-vm) vm = Ioo (-vm) 0 ∪ ({0} ∪ Ioo 0 vm) := by
    ext v
    simp only [mem_Ioo, mem_union, mem_singleton_iff]
    constructor
    · intro hv
      rcases lt_trichotomy v 0 with hlt | rfl | hgt
      · exact Or.inl ⟨hv.1, hlt⟩
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr ⟨hgt, hv.2⟩)
    · rintro (h1 | rfl | h2)
      · exact ⟨h1.1, lt_trans h1.2 hvm_pos⟩
      · exact ⟨neg_lt_zero.mpr hvm_pos, hvm_pos⟩
      · exact ⟨lt_trans (neg_lt_zero.mpr hvm_pos) h2.1, h2.2⟩
  rw [hsplit]
  exact hneg.union ((integrableOn_singleton (x := 0) (hx := by simp) (hfx := by simp)).union hpos)

/-- Positivity of the unnormalized integral of `cubicUnnormSteadyStateDist sigma lam` on
`(-cubicMaxVelocity sigma, cubicMaxVelocity sigma)` for all `0 < sigma` and `0 < lam`. -/
theorem integral_cubicUnnormSteadyStateDist_pos {sigma lam : ℝ}
    (hsigma : 0 < sigma) (hlam : 0 < lam) :
    0 < ∫ v in Ioo (-cubicMaxVelocity sigma) (cubicMaxVelocity sigma),
      cubicUnnormSteadyStateDist sigma lam v := by
  have hvm_pos : 0 < cubicMaxVelocity sigma := cubicMaxVelocity_pos hsigma
  have hint := cubicUnnormSteadyStateDist_integrableOn hsigma hlam
  rw [integral_pos_iff_support_of_nonneg_ae
    (Filter.Eventually.of_forall (cubicUnnormSteadyStateDist_nonneg hsigma)) hint,
    Measure.restrict_apply' measurableSet_Ioo]
  have hsub : Ioo (-cubicMaxVelocity sigma) (cubicMaxVelocity sigma) ⊆
      Function.support (cubicUnnormSteadyStateDist sigma lam) ∩
        Ioo (-cubicMaxVelocity sigma) (cubicMaxVelocity sigma) :=
    fun v hv ↦ ⟨(cubicUnnormSteadyStateDist_pos hsigma hv).ne', hv⟩
  have hmeas_pos : 0 < volume (Ioo (-cubicMaxVelocity sigma) (cubicMaxVelocity sigma)) := by
    rw [Real.volume_Ioo]
    simp [hvm_pos]
  exact lt_of_lt_of_le hmeas_pos (measure_mono hsub)

/-- Positivity of `cubicNormalizationConst sigma lam` for all `0 < sigma` and `0 < lam`. -/
theorem cubicNormalizationConst_pos {sigma lam : ℝ}
    (hsigma : 0 < sigma) (hlam : 0 < lam) :
    0 < cubicNormalizationConst sigma lam := by
  rw [cubicNormalizationConst_def]
  exact inv_pos.mpr (integral_cubicUnnormSteadyStateDist_pos hsigma hlam)

/-- Unit normalization `∫_{-v_m}^{v_m} W_s^{(3)}(v) dv = 1` for all `0 < sigma` and `0 < lam`. -/
theorem integral_cubicSteadyStateDist_eq_one {sigma lam : ℝ}
    (hsigma : 0 < sigma) (hlam : 0 < lam) :
    ∫ v in Ioo (-cubicMaxVelocity sigma) (cubicMaxVelocity sigma),
      cubicSteadyStateDist sigma lam v = 1 := by
  have hfun : (fun v ↦ cubicSteadyStateDist sigma lam v) =
      fun v ↦ cubicNormalizationConst sigma lam * cubicUnnormSteadyStateDist sigma lam v := by
    ext v; exact cubicSteadyStateDist_def sigma lam v
  rw [hfun, integral_const_mul, cubicNormalizationConst_def,
    inv_mul_cancel₀ (integral_cubicUnnormSteadyStateDist_pos hsigma hlam).ne']

/-! ### Near-boundary asymptotics, universal transition regimes, and threshold comparison -/

/-- Explicit positive near-boundary prefactor `c_3` in the asymptotic behavior
`W_s^{(3)}(v) ~ c_3 * (v_m - v) ^ (cubicBoundaryExponent sigma lam - 1)` as `v → v_m⁻`. -/
noncomputable def cubicBoundaryPrefactor (sigma lam : ℝ) : ℝ :=
  let vm := cubicMaxVelocity sigma
  let α := cubicBoundaryExponent sigma lam
  cubicNormalizationConst sigma lam *
    (((2 * vm) ^ (α - 1)) / (3 * vm ^ (2 * α + 4)) *
      Real.exp (-2 * lam * ∫ s in (0 : ℝ)..vm,
        s * (s ^ 2 - vm ^ 2) / (3 * vm ^ 2 * (vm ^ 4 + vm ^ 2 * s ^ 2 + s ^ 4))))

/-- Equation-defining unfolding lemma for `cubicBoundaryPrefactor`. -/
theorem cubicBoundaryPrefactor_def (sigma lam : ℝ) :
    cubicBoundaryPrefactor sigma lam =
      let vm := cubicMaxVelocity sigma
      let α := cubicBoundaryExponent sigma lam
      cubicNormalizationConst sigma lam *
        (((2 * vm) ^ (α - 1)) / (3 * vm ^ (2 * α + 4)) *
          Real.exp (-2 * lam * ∫ s in (0 : ℝ)..vm,
            s * (s ^ 2 - vm ^ 2) / (3 * vm ^ 2 * (vm ^ 4 + vm ^ 2 * s ^ 2 + s ^ 4)))) := by
  unfold cubicBoundaryPrefactor
  rfl

private lemma cubicBoundaryPrefactor_eq_mul_regFactor {sigma lam : ℝ} (hsigma : 0 < sigma) :
    cubicBoundaryPrefactor sigma lam =
      cubicNormalizationConst sigma lam *
        cubicUnnormRegFactor sigma lam (cubicMaxVelocity sigma) := by
  let vm := cubicMaxVelocity sigma
  let α := cubicBoundaryExponent sigma lam
  have hvm_pos : 0 < vm := cubicMaxVelocity_pos hsigma
  rw [cubicBoundaryPrefactor_def]
  change cubicNormalizationConst sigma lam *
      (((2 * vm) ^ (α - 1)) / (3 * vm ^ (2 * α + 4)) *
        Real.exp (-2 * lam * ∫ s in (0 : ℝ)..vm, cubicRegIntegrand sigma s)) =
    cubicNormalizationConst sigma lam *
      (((vm + vm) ^ (α - 1)) /
        (vm ^ (2 * α) * (vm ^ 4 + vm ^ 2 * vm ^ 2 + vm ^ 4)) *
          Real.exp (-2 * lam * ∫ s in (0 : ℝ)..vm, cubicRegIntegrand sigma s))
  congr 2
  have h2vm : vm + vm = 2 * vm := by ring
  have hpow4 : vm ^ 4 + vm ^ 2 * vm ^ 2 + vm ^ 4 = 3 * vm ^ ((4 : ℕ) : ℝ) := by
    rw [Real.rpow_natCast]
    ring
  rw [h2vm, hpow4, ← mul_assoc, mul_comm (vm ^ (2 * α)) 3, mul_assoc, ← Real.rpow_add hvm_pos]
  norm_num

/-- Positivity of `cubicBoundaryPrefactor sigma lam` for all `0 < sigma` and `0 < lam`. -/
theorem cubicBoundaryPrefactor_pos {sigma lam : ℝ} (hsigma : 0 < sigma) (hlam : 0 < lam) :
    0 < cubicBoundaryPrefactor sigma lam := by
  rw [cubicBoundaryPrefactor_def]
  have hvm_pos : 0 < cubicMaxVelocity sigma := cubicMaxVelocity_pos hsigma
  exact mul_pos (cubicNormalizationConst_pos hsigma hlam)
    (mul_pos
      (div_pos (Real.rpow_pos_of_pos (by linarith) _)
        (mul_pos (by norm_num) (Real.rpow_pos_of_pos hvm_pos _)))
      (Real.exp_pos _))

private lemma eventually_mem_Ioo_nhdsWithin_right {sigma : ℝ} (hsigma : 0 < sigma) :
    ∀ᶠ v in nhdsWithin (cubicMaxVelocity sigma) (Iio (cubicMaxVelocity sigma)),
      v ∈ Ioo (-cubicMaxVelocity sigma) (cubicMaxVelocity sigma) := by
  have hvm_pos : 0 < cubicMaxVelocity sigma := cubicMaxVelocity_pos hsigma
  filter_upwards [nhdsWithin_le_nhds (Ioi_mem_nhds (by linarith : -cubicMaxVelocity sigma <
    cubicMaxVelocity sigma)), self_mem_nhdsWithin] with v hv1 hv2
  exact ⟨hv1, hv2⟩

/-- Near-boundary power-law asymptotic equivalence
`cubicSteadyStateDist sigma lam v ~ c_3 * (v_m - v) ^ (cubicBoundaryExponent sigma lam - 1)` as
`v → v_m⁻`. -/
theorem cubicSteadyStateDist_asymp_right {sigma lam : ℝ} (hsigma : 0 < sigma) (hlam : 0 < lam) :
    (fun v ↦ cubicSteadyStateDist sigma lam v) ~[nhdsWithin (cubicMaxVelocity sigma)
      (Iio (cubicMaxVelocity sigma))]
    (fun v ↦ cubicBoundaryPrefactor sigma lam *
      (cubicMaxVelocity sigma - v) ^ (cubicBoundaryExponent sigma lam - 1)) := by
  have hc_pos : 0 < cubicBoundaryPrefactor sigma lam := cubicBoundaryPrefactor_pos hsigma hlam
  have h_eq : (fun v ↦ cubicSteadyStateDist sigma lam v) =ᶠ[nhdsWithin (cubicMaxVelocity sigma)
      (Iio (cubicMaxVelocity sigma))]
      fun v ↦ (cubicNormalizationConst sigma lam * cubicUnnormRegFactor sigma lam v) *
        (cubicMaxVelocity sigma - v) ^ (cubicBoundaryExponent sigma lam - 1) := by
    filter_upwards [eventually_mem_Ioo_nhdsWithin_right hsigma] with v hv
    rw [cubicSteadyStateDist_def, cubicUnnormSteadyStateDist_eq_rpow_mul hsigma hv]
    ring
  have hH_cont : ContinuousAt (cubicUnnormRegFactor sigma lam) (cubicMaxVelocity sigma) :=
    (cubicUnnormRegFactor_deriv_continuousAt hsigma (lam := lam)).1.continuousAt
  have hH_tendsto : Tendsto
      (fun v ↦ cubicNormalizationConst sigma lam * cubicUnnormRegFactor sigma lam v)
      (nhdsWithin (cubicMaxVelocity sigma) (Iio (cubicMaxVelocity sigma)))
      (nhds (cubicBoundaryPrefactor sigma lam)) := by
    rw [cubicBoundaryPrefactor_eq_mul_regFactor hsigma]
    exact (continuousAt_const.mul hH_cont).tendsto.mono_left nhdsWithin_le_nhds
  have hH_equiv : (fun v ↦ cubicNormalizationConst sigma lam * cubicUnnormRegFactor sigma lam v)
      ~[nhdsWithin (cubicMaxVelocity sigma) (Iio (cubicMaxVelocity sigma))]
      Function.const ℝ (cubicBoundaryPrefactor sigma lam) :=
    (isEquivalent_const_iff_tendsto hc_pos.ne').mpr hH_tendsto
  refine h_eq.trans_isEquivalent ?_
  exact hH_equiv.mul (IsEquivalent.refl
    (u := fun v ↦ (cubicMaxVelocity sigma - v) ^ (cubicBoundaryExponent sigma lam - 1)))

/-- Near-boundary power-law asymptotic equivalence for the derivative
`deriv (cubicSteadyStateDist sigma lam) v ~ -(α - 1) * c_3 * (v_m - v) ^ (α - 2)` as `v → v_m⁻`
whenever `lam ≠ 3 * sigma ^ (2 / 3)`. -/
theorem cubicSteadyStateDist_deriv_asymp_right {sigma lam : ℝ} (hsigma : 0 < sigma)
    (hlam : 0 < lam) (hne : lam ≠ 3 * Real.rpow sigma (2 / 3 : ℝ)) :
    (fun v ↦ deriv (cubicSteadyStateDist sigma lam) v) ~[nhdsWithin (cubicMaxVelocity sigma)
      (Iio (cubicMaxVelocity sigma))]
    (fun v ↦ -(cubicBoundaryExponent sigma lam - 1) * cubicBoundaryPrefactor sigma lam *
      (cubicMaxVelocity sigma - v) ^ (cubicBoundaryExponent sigma lam - 2)) := by
  have hc_pos : 0 < cubicBoundaryPrefactor sigma lam := cubicBoundaryPrefactor_pos hsigma hlam
  have hden_pos : 0 < 3 * Real.rpow sigma (2 / 3 : ℝ) :=
    mul_pos (by norm_num) (Real.rpow_pos_of_pos hsigma _)
  have hα_ne1 : cubicBoundaryExponent sigma lam ≠ 1 := by
    rw [cubicBoundaryExponent_def, ne_eq, div_eq_one_iff_eq hden_pos.ne']
    exact hne
  have hcoeff_ne : -(cubicBoundaryExponent sigma lam - 1) * cubicBoundaryPrefactor sigma lam ≠ 0 :=
    mul_ne_zero (neg_ne_zero.mpr (sub_ne_zero.mpr hα_ne1)) hc_pos.ne'
  have h_eq : (fun v ↦ deriv (cubicSteadyStateDist sigma lam) v) =ᶠ[nhdsWithin
      (cubicMaxVelocity sigma) (Iio (cubicMaxVelocity sigma))]
      fun v ↦ ((cubicMaxVelocity sigma - v) *
        (cubicNormalizationConst sigma lam * deriv (cubicUnnormRegFactor sigma lam) v) -
        (cubicBoundaryExponent sigma lam - 1) *
          (cubicNormalizationConst sigma lam * cubicUnnormRegFactor sigma lam v)) *
        (cubicMaxVelocity sigma - v) ^ (cubicBoundaryExponent sigma lam - 2) := by
    filter_upwards [eventually_mem_Ioo_nhdsWithin_right hsigma] with v hv
    have hsub_pos : 0 < cubicMaxVelocity sigma - v := sub_pos.mpr hv.2
    have hadd_pos : 0 < cubicMaxVelocity sigma + v := by linarith [hv.1]
    have hreg_diff : DifferentiableAt ℝ (cubicUnnormRegFactor sigma lam) v :=
      cubicUnnormRegFactor_differentiableAt hsigma hadd_pos
    have hH_deriv : HasDerivAt
        (fun u ↦ cubicNormalizationConst sigma lam * cubicUnnormRegFactor sigma lam u)
        (cubicNormalizationConst sigma lam * deriv (cubicUnnormRegFactor sigma lam) v) v :=
      hreg_diff.hasDerivAt.const_mul (cubicNormalizationConst sigma lam)
    have hpow_deriv : HasDerivAt
        (fun u ↦ (cubicMaxVelocity sigma - u) ^ (cubicBoundaryExponent sigma lam - 1))
        (-(cubicBoundaryExponent sigma lam - 1) *
          (cubicMaxVelocity sigma - v) ^ (cubicBoundaryExponent sigma lam - 2)) v := by
      have h1 : HasDerivAt (fun u : ℝ ↦ cubicMaxVelocity sigma - u) (-1) v := by
        simpa using (hasDerivAt_id v).const_sub (cubicMaxVelocity sigma)
      convert h1.rpow_const (p := cubicBoundaryExponent sigma lam - 1) (Or.inl hsub_pos.ne') using 1
      ring_nf
    have hprod := hH_deriv.mul hpow_deriv
    have hnhds : cubicSteadyStateDist sigma lam =ᶠ[nhds v]
        fun u ↦ (cubicNormalizationConst sigma lam * cubicUnnormRegFactor sigma lam u) *
          (cubicMaxVelocity sigma - u) ^ (cubicBoundaryExponent sigma lam - 1) := by
      filter_upwards [isOpen_Ioo.mem_nhds hv] with u hu
      rw [cubicSteadyStateDist_def, cubicUnnormSteadyStateDist_eq_rpow_mul hsigma hu]
      ring
    rw [(hprod.congr_of_eventuallyEq hnhds).deriv]
    have hpow_split : (cubicMaxVelocity sigma - v) ^ (cubicBoundaryExponent sigma lam - 1) =
        (cubicMaxVelocity sigma - v) *
          (cubicMaxVelocity sigma - v) ^ (cubicBoundaryExponent sigma lam - 2) := by
      calc (cubicMaxVelocity sigma - v) ^ (cubicBoundaryExponent sigma lam - 1)
          = (cubicMaxVelocity sigma - v) ^
              ((1 : ℝ) + (cubicBoundaryExponent sigma lam - 2)) := by ring_nf
        _ = (cubicMaxVelocity sigma - v) ^ (1 : ℝ) *
              (cubicMaxVelocity sigma - v) ^ (cubicBoundaryExponent sigma lam - 2) :=
            Real.rpow_add hsub_pos _ _
        _ = (cubicMaxVelocity sigma - v) *
              (cubicMaxVelocity sigma - v) ^ (cubicBoundaryExponent sigma lam - 2) := by
            rw [Real.rpow_one]
    rw [hpow_split]
    ring
  have hreg_props := cubicUnnormRegFactor_deriv_continuousAt hsigma (lam := lam)
  have hK_tendsto : Tendsto
      (fun v ↦ (cubicMaxVelocity sigma - v) *
        (cubicNormalizationConst sigma lam * deriv (cubicUnnormRegFactor sigma lam) v) -
        (cubicBoundaryExponent sigma lam - 1) *
          (cubicNormalizationConst sigma lam * cubicUnnormRegFactor sigma lam v))
      (nhdsWithin (cubicMaxVelocity sigma) (Iio (cubicMaxVelocity sigma)))
      (nhds (-(cubicBoundaryExponent sigma lam - 1) * cubicBoundaryPrefactor sigma lam)) := by
    have ht1 : Tendsto
        (fun v ↦ (cubicMaxVelocity sigma - v) *
          (cubicNormalizationConst sigma lam * deriv (cubicUnnormRegFactor sigma lam) v))
        (nhdsWithin (cubicMaxVelocity sigma) (Iio (cubicMaxVelocity sigma)))
        (nhds (0 * (cubicNormalizationConst sigma lam *
          deriv (cubicUnnormRegFactor sigma lam) (cubicMaxVelocity sigma)))) := by
      have hsub_t : Tendsto (fun v ↦ cubicMaxVelocity sigma - v)
          (nhdsWithin (cubicMaxVelocity sigma) (Iio (cubicMaxVelocity sigma))) (nhds 0) := by
        have h1 : Tendsto (fun v ↦ cubicMaxVelocity sigma - v)
            (nhds (cubicMaxVelocity sigma))
            (nhds (cubicMaxVelocity sigma - cubicMaxVelocity sigma)) :=
          (tendsto_const_nhds (x := cubicMaxVelocity sigma)).sub tendsto_id
        rw [sub_self] at h1
        exact h1.mono_left nhdsWithin_le_nhds
      exact hsub_t.mul ((continuousAt_const.mul hreg_props.2).tendsto.mono_left nhdsWithin_le_nhds)
    have ht2 : Tendsto
        (fun v ↦ (cubicBoundaryExponent sigma lam - 1) *
          (cubicNormalizationConst sigma lam * cubicUnnormRegFactor sigma lam v))
        (nhdsWithin (cubicMaxVelocity sigma) (Iio (cubicMaxVelocity sigma)))
        (nhds ((cubicBoundaryExponent sigma lam - 1) * cubicBoundaryPrefactor sigma lam)) := by
      have hH_t : Tendsto
          (fun v ↦ cubicNormalizationConst sigma lam * cubicUnnormRegFactor sigma lam v)
          (nhdsWithin (cubicMaxVelocity sigma) (Iio (cubicMaxVelocity sigma)))
          (nhds (cubicBoundaryPrefactor sigma lam)) := by
        rw [cubicBoundaryPrefactor_eq_mul_regFactor hsigma]
        exact (continuousAt_const.mul hreg_props.1.continuousAt).tendsto.mono_left
          nhdsWithin_le_nhds
      exact hH_t.const_mul (cubicBoundaryExponent sigma lam - 1)
    convert ht1.sub ht2 using 1
    rw [zero_mul, zero_sub, neg_mul]
  have hK_equiv :
      (fun v ↦ (cubicMaxVelocity sigma - v) *
        (cubicNormalizationConst sigma lam * deriv (cubicUnnormRegFactor sigma lam) v) -
        (cubicBoundaryExponent sigma lam - 1) *
          (cubicNormalizationConst sigma lam * cubicUnnormRegFactor sigma lam v))
      ~[nhdsWithin (cubicMaxVelocity sigma) (Iio (cubicMaxVelocity sigma))]
      Function.const ℝ (-(cubicBoundaryExponent sigma lam - 1) *
        cubicBoundaryPrefactor sigma lam) :=
    (isEquivalent_const_iff_tendsto hcoeff_ne).mpr hK_tendsto
  refine h_eq.trans_isEquivalent ?_
  exact hK_equiv.mul (IsEquivalent.refl
    (u := fun v ↦ (cubicMaxVelocity sigma - v) ^ (cubicBoundaryExponent sigma lam - 2)))

private lemma tendsto_sub_right_nhdsGT_zero (vm : ℝ) :
    Tendsto (fun v ↦ vm - v) (nhdsWithin vm (Iio vm)) (nhdsWithin 0 (Ioi 0)) := by
  refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
  · have h1 : Tendsto (fun v ↦ vm - v) (nhds vm) (nhds (vm - vm)) :=
      (tendsto_const_nhds (x := vm)).sub tendsto_id
    rw [sub_self] at h1
    exact h1.mono_left nhdsWithin_le_nhds
  · filter_upwards [self_mem_nhdsWithin] with v hv
    exact sub_pos.mpr hv

private lemma tendsto_neg_left_to_right (vm : ℝ) :
    Tendsto (fun v : ℝ ↦ -v) (nhdsWithin (-vm) (Ioi (-vm))) (nhdsWithin vm (Iio vm)) := by
  refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
  · simpa using ((continuousAt_neg (x := -vm)).tendsto.mono_left nhdsWithin_le_nhds)
  · filter_upwards [self_mem_nhdsWithin] with v hv
    change -v < vm
    linarith [show -vm < v from hv]

/-- Symmetric near-boundary power-law asymptotic equivalence at the left velocity bound
`cubicSteadyStateDist sigma lam v ~ c_3 * (v - (-v_m)) ^ (cubicBoundaryExponent sigma lam - 1)` as
`v → (-v_m)⁺`. -/
theorem cubicSteadyStateDist_asymp_left {sigma lam : ℝ} (hsigma : 0 < sigma) (hlam : 0 < lam) :
    (fun v ↦ cubicSteadyStateDist sigma lam v) ~[nhdsWithin (-cubicMaxVelocity sigma)
      (Ioi (-cubicMaxVelocity sigma))]
    (fun v ↦ cubicBoundaryPrefactor sigma lam *
      (v - (-cubicMaxVelocity sigma)) ^ (cubicBoundaryExponent sigma lam - 1)) := by
  have hcomp := (cubicSteadyStateDist_asymp_right hsigma hlam).comp_tendsto
    (tendsto_neg_left_to_right (cubicMaxVelocity sigma))
  refine (hcomp.congr_left ?_).congr_right ?_
  · exact Filter.EventuallyEq.of_eq (funext fun v ↦ cubicSteadyStateDist_even sigma lam v)
  · refine Filter.EventuallyEq.of_eq (funext fun v ↦ ?_)
    dsimp only [Function.comp_apply]
    ring_nf

private lemma deriv_cubicSteadyStateDist_even_neg (sigma lam v : ℝ) :
    deriv (cubicSteadyStateDist sigma lam) v = -deriv (cubicSteadyStateDist sigma lam) (-v) := by
  have hfun : (fun u ↦ cubicSteadyStateDist sigma lam (-u)) = cubicSteadyStateDist sigma lam :=
    funext (cubicSteadyStateDist_even sigma lam)
  conv_lhs => rw [← hfun]
  exact deriv_comp_neg (cubicSteadyStateDist sigma lam) v

/-- Symmetric near-boundary power-law asymptotic equivalence for the derivative at the left
velocity bound `deriv (cubicSteadyStateDist sigma lam) v ~ (α - 1) * c_3 * (v - (-v_m)) ^ (α - 2)`
as `v → (-v_m)⁺` whenever `lam ≠ 3 * sigma ^ (2 / 3)`. -/
theorem cubicSteadyStateDist_deriv_asymp_left {sigma lam : ℝ} (hsigma : 0 < sigma)
    (hlam : 0 < lam) (hne : lam ≠ 3 * Real.rpow sigma (2 / 3 : ℝ)) :
    (fun v ↦ deriv (cubicSteadyStateDist sigma lam) v) ~[nhdsWithin (-cubicMaxVelocity sigma)
      (Ioi (-cubicMaxVelocity sigma))]
    (fun v ↦ (cubicBoundaryExponent sigma lam - 1) * cubicBoundaryPrefactor sigma lam *
      (v - (-cubicMaxVelocity sigma)) ^ (cubicBoundaryExponent sigma lam - 2)) := by
  have hcomp := ((cubicSteadyStateDist_deriv_asymp_right hsigma hlam hne).comp_tendsto
    (tendsto_neg_left_to_right (cubicMaxVelocity sigma))).neg
  refine (hcomp.congr_left ?_).congr_right ?_
  · exact Filter.EventuallyEq.of_eq
      (funext fun v ↦ (deriv_cubicSteadyStateDist_even_neg sigma lam v).symm)
  · refine Filter.EventuallyEq.of_eq (funext fun v ↦ ?_)
    dsimp only [Function.comp_apply]
    ring_nf

private lemma tendsto_cubicSteadyStateDist_left_of_right {sigma lam : ℝ} {F : Filter ℝ}
    (hR : Tendsto (cubicSteadyStateDist sigma lam)
      (nhdsWithin (cubicMaxVelocity sigma) (Iio (cubicMaxVelocity sigma))) F) :
    Tendsto (cubicSteadyStateDist sigma lam)
      (nhdsWithin (-cubicMaxVelocity sigma) (Ioi (-cubicMaxVelocity sigma))) F := by
  refine (hR.comp (tendsto_neg_left_to_right (cubicMaxVelocity sigma))).congr fun v ↦ ?_
  exact cubicSteadyStateDist_even sigma lam v

private lemma cubic_transition_regime_diverge {sigma lam : ℝ} (hsigma : 0 < sigma)
    (hlam : 0 < lam) (hlt : lam < 3 * Real.rpow sigma (2 / 3 : ℝ)) :
    Tendsto (cubicSteadyStateDist sigma lam)
      (nhdsWithin (cubicMaxVelocity sigma) (Iio (cubicMaxVelocity sigma))) atTop ∧
    Tendsto (cubicSteadyStateDist sigma lam)
      (nhdsWithin (-cubicMaxVelocity sigma) (Ioi (-cubicMaxVelocity sigma))) atTop := by
  have hc_pos : 0 < cubicBoundaryPrefactor sigma lam := cubicBoundaryPrefactor_pos hsigma hlam
  have hden_pos : 0 < 3 * Real.rpow sigma (2 / 3 : ℝ) :=
    mul_pos (by norm_num) (Real.rpow_pos_of_pos hsigma _)
  have hp_neg : cubicBoundaryExponent sigma lam - 1 < 0 := by
    rw [cubicBoundaryExponent_def, sub_lt_zero, div_lt_one hden_pos]
    exact hlt
  have hpow_top : Tendsto
      (fun v ↦ cubicBoundaryPrefactor sigma lam *
        (cubicMaxVelocity sigma - v) ^ (cubicBoundaryExponent sigma lam - 1))
      (nhdsWithin (cubicMaxVelocity sigma) (Iio (cubicMaxVelocity sigma))) atTop :=
    Tendsto.const_mul_atTop hc_pos
      ((tendsto_rpow_neg_nhdsGT_zero hp_neg).comp
        (tendsto_sub_right_nhdsGT_zero (cubicMaxVelocity sigma)))
  have hR : Tendsto (cubicSteadyStateDist sigma lam)
      (nhdsWithin (cubicMaxVelocity sigma) (Iio (cubicMaxVelocity sigma))) atTop :=
    (cubicSteadyStateDist_asymp_right hsigma hlam).tendsto_atTop_iff.mpr hpow_top
  exact ⟨hR, tendsto_cubicSteadyStateDist_left_of_right hR⟩

private lemma cubic_transition_regime_cusp {sigma lam : ℝ} (hsigma : 0 < sigma)
    (hgt1 : 3 * Real.rpow sigma (2 / 3 : ℝ) < lam)
    (hlt2 : lam < 6 * Real.rpow sigma (2 / 3 : ℝ)) :
    Tendsto (cubicSteadyStateDist sigma lam)
      (nhdsWithin (cubicMaxVelocity sigma) (Iio (cubicMaxVelocity sigma))) (nhds 0) ∧
    Tendsto (cubicSteadyStateDist sigma lam)
      (nhdsWithin (-cubicMaxVelocity sigma) (Ioi (-cubicMaxVelocity sigma))) (nhds 0) ∧
    Tendsto (deriv (cubicSteadyStateDist sigma lam))
      (nhdsWithin (cubicMaxVelocity sigma) (Iio (cubicMaxVelocity sigma))) atBot ∧
    Tendsto (deriv (cubicSteadyStateDist sigma lam))
      (nhdsWithin (-cubicMaxVelocity sigma) (Ioi (-cubicMaxVelocity sigma))) atTop := by
  have hden_pos : 0 < 3 * Real.rpow sigma (2 / 3 : ℝ) :=
    mul_pos (by norm_num) (Real.rpow_pos_of_pos hsigma _)
  have hlam : 0 < lam := lt_trans hden_pos hgt1
  have hc_pos : 0 < cubicBoundaryPrefactor sigma lam := cubicBoundaryPrefactor_pos hsigma hlam
  have hp1_pos : 0 < cubicBoundaryExponent sigma lam - 1 := by
    rw [cubicBoundaryExponent_def, sub_pos, one_lt_div hden_pos]
    exact hgt1
  have hp2_neg : cubicBoundaryExponent sigma lam - 2 < 0 := by
    rw [cubicBoundaryExponent_def, sub_lt_zero, div_lt_iff₀ hden_pos]
    linarith
  have hsub0 : Tendsto (fun v ↦ cubicMaxVelocity sigma - v)
      (nhdsWithin (cubicMaxVelocity sigma) (Iio (cubicMaxVelocity sigma))) (nhds 0) :=
    (tendsto_sub_right_nhdsGT_zero (cubicMaxVelocity sigma)).mono_right nhdsWithin_le_nhds
  have hpow0 : Tendsto
      (fun v ↦ cubicBoundaryPrefactor sigma lam *
        (cubicMaxVelocity sigma - v) ^ (cubicBoundaryExponent sigma lam - 1))
      (nhdsWithin (cubicMaxVelocity sigma) (Iio (cubicMaxVelocity sigma))) (nhds 0) := by
    have h0 : Tendsto (fun y : ℝ ↦ y ^ (cubicBoundaryExponent sigma lam - 1))
        (nhds 0) (nhds ((0 : ℝ) ^ (cubicBoundaryExponent sigma lam - 1))) :=
      (Real.continuous_rpow_const hp1_pos.le).continuousAt
    rw [Real.zero_rpow hp1_pos.ne'] at h0
    simpa using (h0.comp hsub0).const_mul (cubicBoundaryPrefactor sigma lam)
  have hRW : Tendsto (cubicSteadyStateDist sigma lam)
      (nhdsWithin (cubicMaxVelocity sigma) (Iio (cubicMaxVelocity sigma))) (nhds 0) :=
    (cubicSteadyStateDist_asymp_right hsigma hlam).tendsto_nhds_iff.mpr hpow0
  have hcoeff_pos : 0 < (cubicBoundaryExponent sigma lam - 1) * cubicBoundaryPrefactor sigma lam :=
    mul_pos hp1_pos hc_pos
  have hpow_bot : Tendsto
      (fun v ↦ -(cubicBoundaryExponent sigma lam - 1) * cubicBoundaryPrefactor sigma lam *
        (cubicMaxVelocity sigma - v) ^ (cubicBoundaryExponent sigma lam - 2))
      (nhdsWithin (cubicMaxVelocity sigma) (Iio (cubicMaxVelocity sigma))) atBot := by
    have htop : Tendsto
        (fun v ↦ ((cubicBoundaryExponent sigma lam - 1) * cubicBoundaryPrefactor sigma lam) *
          (cubicMaxVelocity sigma - v) ^ (cubicBoundaryExponent sigma lam - 2))
        (nhdsWithin (cubicMaxVelocity sigma) (Iio (cubicMaxVelocity sigma))) atTop :=
      Tendsto.const_mul_atTop hcoeff_pos
        ((tendsto_rpow_neg_nhdsGT_zero hp2_neg).comp
          (tendsto_sub_right_nhdsGT_zero (cubicMaxVelocity sigma)))
    convert tendsto_neg_atTop_atBot.comp htop using 1
    ext v
    simp only [Function.comp_apply]
    ring
  have hRd : Tendsto (deriv (cubicSteadyStateDist sigma lam))
      (nhdsWithin (cubicMaxVelocity sigma) (Iio (cubicMaxVelocity sigma))) atBot :=
    (cubicSteadyStateDist_deriv_asymp_right hsigma hlam hgt1.ne').tendsto_atBot_iff.mpr hpow_bot
  have hLd : Tendsto (deriv (cubicSteadyStateDist sigma lam))
      (nhdsWithin (-cubicMaxVelocity sigma) (Ioi (-cubicMaxVelocity sigma))) atTop := by
    have hcomp := tendsto_neg_atBot_atTop.comp
      (hRd.comp (tendsto_neg_left_to_right (cubicMaxVelocity sigma)))
    refine hcomp.congr fun v ↦ ?_
    exact (deriv_cubicSteadyStateDist_even_neg sigma lam v).symm
  exact ⟨hRW, tendsto_cubicSteadyStateDist_left_of_right hRW, hRd, hLd⟩

private lemma cubic_transition_regime_horizontal {sigma lam : ℝ} (hsigma : 0 < sigma)
    (hgt2 : 6 * Real.rpow sigma (2 / 3 : ℝ) < lam) :
    Tendsto (cubicSteadyStateDist sigma lam)
      (nhdsWithin (cubicMaxVelocity sigma) (Iio (cubicMaxVelocity sigma))) (nhds 0) ∧
    Tendsto (cubicSteadyStateDist sigma lam)
      (nhdsWithin (-cubicMaxVelocity sigma) (Ioi (-cubicMaxVelocity sigma))) (nhds 0) ∧
    Tendsto (deriv (cubicSteadyStateDist sigma lam))
      (nhdsWithin (cubicMaxVelocity sigma) (Iio (cubicMaxVelocity sigma))) (nhds 0) ∧
    Tendsto (deriv (cubicSteadyStateDist sigma lam))
      (nhdsWithin (-cubicMaxVelocity sigma) (Ioi (-cubicMaxVelocity sigma))) (nhds 0) := by
  have hden_pos : 0 < 3 * Real.rpow sigma (2 / 3 : ℝ) :=
    mul_pos (by norm_num) (Real.rpow_pos_of_pos hsigma _)
  have hlam : 0 < lam := lt_trans (by linarith) hgt2
  have hp2_pos : 0 < cubicBoundaryExponent sigma lam - 2 := by
    rw [cubicBoundaryExponent_def, sub_pos, lt_div_iff₀ hden_pos]
    linarith
  have hp1_pos : 0 < cubicBoundaryExponent sigma lam - 1 := by linarith
  have hsub0 : Tendsto (fun v ↦ cubicMaxVelocity sigma - v)
      (nhdsWithin (cubicMaxVelocity sigma) (Iio (cubicMaxVelocity sigma))) (nhds 0) :=
    (tendsto_sub_right_nhdsGT_zero (cubicMaxVelocity sigma)).mono_right nhdsWithin_le_nhds
  have hpow0 : Tendsto
      (fun v ↦ cubicBoundaryPrefactor sigma lam *
        (cubicMaxVelocity sigma - v) ^ (cubicBoundaryExponent sigma lam - 1))
      (nhdsWithin (cubicMaxVelocity sigma) (Iio (cubicMaxVelocity sigma))) (nhds 0) := by
    have h0 : Tendsto (fun y : ℝ ↦ y ^ (cubicBoundaryExponent sigma lam - 1))
        (nhds 0) (nhds ((0 : ℝ) ^ (cubicBoundaryExponent sigma lam - 1))) :=
      (Real.continuous_rpow_const hp1_pos.le).continuousAt
    rw [Real.zero_rpow hp1_pos.ne'] at h0
    simpa using (h0.comp hsub0).const_mul (cubicBoundaryPrefactor sigma lam)
  have hRW : Tendsto (cubicSteadyStateDist sigma lam)
      (nhdsWithin (cubicMaxVelocity sigma) (Iio (cubicMaxVelocity sigma))) (nhds 0) :=
    (cubicSteadyStateDist_asymp_right hsigma hlam).tendsto_nhds_iff.mpr hpow0
  have hdpow0 : Tendsto
      (fun v ↦ -(cubicBoundaryExponent sigma lam - 1) * cubicBoundaryPrefactor sigma lam *
        (cubicMaxVelocity sigma - v) ^ (cubicBoundaryExponent sigma lam - 2))
      (nhdsWithin (cubicMaxVelocity sigma) (Iio (cubicMaxVelocity sigma))) (nhds 0) := by
    have h0 : Tendsto (fun y : ℝ ↦ y ^ (cubicBoundaryExponent sigma lam - 2))
        (nhds 0) (nhds ((0 : ℝ) ^ (cubicBoundaryExponent sigma lam - 2))) :=
      (Real.continuous_rpow_const hp2_pos.le).continuousAt
    rw [Real.zero_rpow hp2_pos.ne'] at h0
    simpa using (h0.comp hsub0).const_mul
      (-(cubicBoundaryExponent sigma lam - 1) * cubicBoundaryPrefactor sigma lam)
  have hne1 : lam ≠ 3 * Real.rpow sigma (2 / 3 : ℝ) := by linarith
  have hRd : Tendsto (deriv (cubicSteadyStateDist sigma lam))
      (nhdsWithin (cubicMaxVelocity sigma) (Iio (cubicMaxVelocity sigma))) (nhds 0) :=
    (cubicSteadyStateDist_deriv_asymp_right hsigma hlam hne1).tendsto_nhds_iff.mpr hdpow0
  have hLd : Tendsto (deriv (cubicSteadyStateDist sigma lam))
      (nhdsWithin (-cubicMaxVelocity sigma) (Ioi (-cubicMaxVelocity sigma))) (nhds 0) := by
    have hcomp := (hRd.comp (tendsto_neg_left_to_right (cubicMaxVelocity sigma))).neg
    rw [neg_zero] at hcomp
    refine hcomp.congr fun v ↦ ?_
    exact (deriv_cubicSteadyStateDist_even_neg sigma lam v).symm
  exact ⟨hRW, tendsto_cubicSteadyStateDist_left_of_right hRW, hRd, hLd⟩

/-- Complete classification of the three boundary transition regimes for `W_s^{(3)}(v)` at
`v → ±cubicMaxVelocity sigma` under cubic shear-thickening drag `f(v) = v³`. -/
theorem cubic_transition_regimes {sigma lam : ℝ} (hsigma : 0 < sigma) :
    ((0 < lam ∧ lam < 3 * Real.rpow sigma (2 / 3 : ℝ)) →
      Tendsto (cubicSteadyStateDist sigma lam)
        (nhdsWithin (cubicMaxVelocity sigma) (Iio (cubicMaxVelocity sigma))) atTop ∧
      Tendsto (cubicSteadyStateDist sigma lam)
        (nhdsWithin (-cubicMaxVelocity sigma) (Ioi (-cubicMaxVelocity sigma))) atTop) ∧
    ((3 * Real.rpow sigma (2 / 3 : ℝ) < lam ∧ lam < 6 * Real.rpow sigma (2 / 3 : ℝ)) →
      Tendsto (cubicSteadyStateDist sigma lam)
        (nhdsWithin (cubicMaxVelocity sigma) (Iio (cubicMaxVelocity sigma))) (nhds 0) ∧
      Tendsto (cubicSteadyStateDist sigma lam)
        (nhdsWithin (-cubicMaxVelocity sigma) (Ioi (-cubicMaxVelocity sigma))) (nhds 0) ∧
      Tendsto (deriv (cubicSteadyStateDist sigma lam))
        (nhdsWithin (cubicMaxVelocity sigma) (Iio (cubicMaxVelocity sigma))) atBot ∧
      Tendsto (deriv (cubicSteadyStateDist sigma lam))
        (nhdsWithin (-cubicMaxVelocity sigma) (Ioi (-cubicMaxVelocity sigma))) atTop) ∧
    (6 * Real.rpow sigma (2 / 3 : ℝ) < lam →
      Tendsto (cubicSteadyStateDist sigma lam)
        (nhdsWithin (cubicMaxVelocity sigma) (Iio (cubicMaxVelocity sigma))) (nhds 0) ∧
      Tendsto (cubicSteadyStateDist sigma lam)
        (nhdsWithin (-cubicMaxVelocity sigma) (Ioi (-cubicMaxVelocity sigma))) (nhds 0) ∧
      Tendsto (deriv (cubicSteadyStateDist sigma lam))
        (nhdsWithin (cubicMaxVelocity sigma) (Iio (cubicMaxVelocity sigma))) (nhds 0) ∧
      Tendsto (deriv (cubicSteadyStateDist sigma lam))
        (nhdsWithin (-cubicMaxVelocity sigma) (Ioi (-cubicMaxVelocity sigma))) (nhds 0)) :=
  ⟨fun h ↦ cubic_transition_regime_diverge hsigma h.1 h.2,
   fun h ↦ cubic_transition_regime_cusp hsigma h.1 h.2,
   fun h ↦ cubic_transition_regime_horizontal hsigma h⟩

/-- Strict distinction between the `sigma`–`lam` transition thresholds for cubic drag
`f(v) = v³` (`3 * sigma^(2/3)` and `6 * sigma^(2/3)`) and tangent drag `f(v) = tan(v)`
(`1 + sigma²` and `2 * (1 + sigma²)`), witnessed at `sigma = 1` and `sigma = 8`. -/
theorem robustness_threshold_comparison :
    (fun sigma : ℝ ↦ 3 * Real.rpow sigma (2 / 3 : ℝ)) ≠ (fun sigma : ℝ ↦ 1 + sigma ^ 2) ∧
      (fun sigma : ℝ ↦ 6 * Real.rpow sigma (2 / 3 : ℝ)) ≠ (fun sigma : ℝ ↦ 2 * (1 + sigma ^ 2)) ∧
      3 * Real.rpow (1 : ℝ) (2 / 3 : ℝ) = 3 ∧
      (1 : ℝ) + 1 ^ 2 = 2 ∧
      3 * Real.rpow (8 : ℝ) (2 / 3 : ℝ) = 12 ∧
      (1 : ℝ) + 8 ^ 2 = 65 := by
  have h1 : 3 * Real.rpow (1 : ℝ) (2 / 3 : ℝ) = 3 := by
    simp [Real.one_rpow]
  have h2 : (1 : ℝ) + 1 ^ 2 = 2 := by norm_num
  have h8_rpow : Real.rpow (8 : ℝ) (2 / 3 : ℝ) = 4 := by
    calc Real.rpow (8 : ℝ) (2 / 3 : ℝ)
        = Real.rpow (Real.rpow (2 : ℝ) 3) (2 / 3 : ℝ) := by norm_num
      _ = Real.rpow (2 : ℝ) (3 * (2 / 3 : ℝ)) :=
          (Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2) 3 (2 / 3 : ℝ)).symm
      _ = 4 := by norm_num
  have h3 : 3 * Real.rpow (8 : ℝ) (2 / 3 : ℝ) = 12 := by
    rw [h8_rpow]
    norm_num
  have h4 : (1 : ℝ) + 8 ^ 2 = 65 := by norm_num
  refine ⟨?_, ?_, h1, h2, h3, h4⟩
  · intro heq
    have hval := congr_fun heq 1
    linarith
  · intro heq
    have hval := congr_fun heq 1
    linarith

end Papers.arxiv_2507_12313
end
