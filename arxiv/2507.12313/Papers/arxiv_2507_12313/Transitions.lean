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
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Activity-Induced Transitions in the Steady-State Velocity Distribution

Critical-point classification, boundary power-law asymptotics near `±maxVelocity sigma`, and
complete phase-diagram classification across the four activity-induced transition regimes for the
steady-state velocity distribution `W_s(v)` (`arXiv:2507.12313v1`, Subsection 2b).

## Main declarations

* `steadyStateDist_deriv_eq_zero_iff`, `arctan_sqrt_sub_one_mem_Ioo`,
  `steadyStateDist_critical_points`: exact extrema equation `tan(u) - (1 / lam) tan(u) sec²(u) = 0`
  and complete classification of critical points in `(-maxVelocity sigma, maxVelocity sigma)`.
* `boundaryAsympConst`, `steadyStateDist_asymp_right`, `steadyStateDist_asymp_left`,
  `steadyStateDist_deriv_asymp_right`, `steadyStateDist_deriv_asymp_left`: exact power-law
  asymptotic equivalences for `W_s(v)` and `W_s'(v)` as `v → ±maxVelocity sigma`.
* `transition_regime_a`, `transition_regime_b`, `transition_regime_c`, `transition_regime_d`,
  `transition_thresholds_sigma_two`: complete classification of the four regimes
  `lam ≤ 1`, `1 < lam < 1 + sigma²`, `1 + sigma² < lam < 2(1 + sigma²)`, and
  `2(1 + sigma²) < lam`, together with threshold values at `sigma = 2`.

## Source correspondence

* `main.tex`, Subsection `2b` (`apeqn19`–`apeqn24`,
  regimes `(a)`–`(d)`): critical points of `W_s(v)`, boundary scaling of `W_s(v)` and `W_s'(v)`,
  and transitions at `lam = 1`, `lam = 1 + sigma²`, and `lam = 2(1 + sigma²)`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2507_12313

open Filter Set Asymptotics
open scoped Topology

/-! ### Extrema equation and critical-point classification -/

private lemma cos_ne_zero_of_mem_Ioo_maxVelocity {sigma u : ℝ}
    (hu : u ∈ Ioo (-maxVelocity sigma) (maxVelocity sigma)) :
    Real.cos u ≠ 0 :=
  (Real.cos_pos_of_mem_Ioo
    ⟨lt_trans (neg_half_pi_lt_neg_maxVelocity sigma) hu.1,
     lt_trans hu.2 (maxVelocity_lt_half_pi sigma)⟩).ne'

private lemma steadyStateDist_pos_of_mem_Ioo {sigma lam u : ℝ}
    (hsigma : 0 < sigma) (hlam : 0 < lam)
    (hu : u ∈ Ioo (-maxVelocity sigma) (maxVelocity sigma)) :
    0 < steadyStateDist sigma lam u := by
  rw [steadyStateDist_def]
  exact mul_pos (normalizationConst_pos hsigma hlam) (unnormSteadyStateDist_pos hu)

private lemma steadyStateDist_deriv_factored {sigma lam u : ℝ}
    (hsigma : 0 < sigma) (hlam : 0 < lam)
    (hu : u ∈ Ioo (-maxVelocity sigma) (maxVelocity sigma)) :
    ∃ C : ℝ, 0 < C ∧
      deriv (steadyStateDist sigma lam) u =
        C * Real.tan u * (Real.tan u ^ 2 - (lam - 1)) := by
  have hcos : Real.cos u ≠ 0 := cos_ne_zero_of_mem_Ioo_maxVelocity hu
  have hsub : 0 < sigma ^ 2 - Real.tan u ^ 2 := sub_tan_sq_pos_of_mem_Ioo hu
  have hWs : 0 < steadyStateDist sigma lam u := steadyStateDist_pos_of_mem_Ioo hsigma hlam hu
  have hsec : (Real.cos u ^ 2)⁻¹ = 1 + Real.tan u ^ 2 := by
    rw [Real.tan_eq_sin_div_cos, div_pow, one_add_div (pow_ne_zero 2 hcos),
      Real.cos_sq_add_sin_sq, one_div]
  refine ⟨(2 / (sigma ^ 2 - Real.tan u ^ 2)) * steadyStateDist sigma lam u,
    mul_pos (div_pos two_pos hsub) hWs, ?_⟩
  rw [(steadyStateDist_hasDerivAt hu).deriv, hsec]
  ring

/-- Extrema equation for the steady-state velocity distribution on
`(-maxVelocity sigma, maxVelocity sigma)`:
`W_s'(u) = 0 ↔ tan(u) - (1 / lam) * tan(u) * (cos(u)²)⁻¹ = 0`. -/
theorem steadyStateDist_deriv_eq_zero_iff {sigma lam u : ℝ}
    (hsigma : 0 < sigma) (hlam : 0 < lam)
    (hu : u ∈ Ioo (-maxVelocity sigma) (maxVelocity sigma)) :
    deriv (steadyStateDist sigma lam) u = 0 ↔
      Real.tan u - (1 / lam) * Real.tan u * (Real.cos u ^ 2)⁻¹ = 0 := by
  have hcos : Real.cos u ≠ 0 := cos_ne_zero_of_mem_Ioo_maxVelocity hu
  have hsub_ne : sigma ^ 2 - Real.tan u ^ 2 ≠ 0 := (sub_tan_sq_pos_of_mem_Ioo hu).ne'
  have hWs_ne : steadyStateDist sigma lam u ≠ 0 :=
    (steadyStateDist_pos_of_mem_Ioo hsigma hlam hu).ne'
  rw [(steadyStateDist_hasDerivAt hu).deriv]
  have hfac : (2 * Real.tan u / (sigma ^ 2 - Real.tan u ^ 2)) *
      ((Real.cos u ^ 2)⁻¹ - lam) * steadyStateDist sigma lam u =
      ((-2 * lam / (sigma ^ 2 - Real.tan u ^ 2)) * steadyStateDist sigma lam u) *
        (Real.tan u - (1 / lam) * Real.tan u * (Real.cos u ^ 2)⁻¹) := by
    field_simp [hlam.ne', hsub_ne]
    ring
  have hpref_ne : (-2 * lam / (sigma ^ 2 - Real.tan u ^ 2)) *
      steadyStateDist sigma lam u ≠ 0 := by
    refine mul_ne_zero (div_ne_zero ?_ hsub_ne) hWs_ne
    exact mul_ne_zero (by norm_num) hlam.ne'
  rw [hfac, mul_eq_zero]
  exact or_iff_right_of_imp (fun h ↦ False.elim (hpref_ne h))

/-- For `0 < sigma` and `1 < lam < 1 + sigma²`, the nonzero critical points
`±arctan(sqrt(lam - 1))` lie strictly inside `(-maxVelocity sigma, maxVelocity sigma)`. -/
theorem arctan_sqrt_sub_one_mem_Ioo {sigma lam : ℝ}
    (hsigma : 0 < sigma) (hlam_gt : 1 < lam) (hlam_lt : lam < 1 + sigma ^ 2) :
    0 < Real.arctan (Real.sqrt (lam - 1)) ∧
      Real.arctan (Real.sqrt (lam - 1)) ∈ Ioo (-maxVelocity sigma) (maxVelocity sigma) ∧
      -Real.arctan (Real.sqrt (lam - 1)) ∈ Ioo (-maxVelocity sigma) (maxVelocity sigma) := by
  have hsqrt_pos : 0 < Real.sqrt (lam - 1) := Real.sqrt_pos.mpr (by linarith)
  have hsqrt_lt : Real.sqrt (lam - 1) < sigma := by
    rw [Real.sqrt_lt' hsigma]
    linarith
  have hu1_pos : 0 < Real.arctan (Real.sqrt (lam - 1)) := Real.arctan_pos.mpr hsqrt_pos
  have hu1_lt : Real.arctan (Real.sqrt (lam - 1)) < maxVelocity sigma := by
    rw [maxVelocity_def]
    exact Real.arctan_strictMono hsqrt_lt
  have hvm_pos : 0 < maxVelocity sigma := maxVelocity_pos hsigma
  refine ⟨hu1_pos, ⟨by linarith, hu1_lt⟩, ⟨by linarith, by linarith⟩⟩

private lemma tan_eq_zero_iff_of_mem_Ioo {sigma u : ℝ}
    (hu : u ∈ Ioo (-maxVelocity sigma) (maxVelocity sigma)) :
    Real.tan u = 0 ↔ u = 0 := by
  have hu_lo : -(Real.pi / 2) < u := lt_trans (neg_half_pi_lt_neg_maxVelocity sigma) hu.1
  have hu_hi : u < Real.pi / 2 := lt_trans hu.2 (maxVelocity_lt_half_pi sigma)
  constructor
  · intro h
    have harc := congrArg Real.arctan h
    rw [Real.arctan_tan hu_lo hu_hi, Real.arctan_zero] at harc
    exact harc
  · rintro rfl
    exact Real.tan_zero

private lemma tan_sq_eq_sub_one_iff {sigma lam u : ℝ} (hlam : 1 < lam)
    (hu : u ∈ Ioo (-maxVelocity sigma) (maxVelocity sigma)) :
    Real.tan u ^ 2 = lam - 1 ↔
      u = Real.arctan (Real.sqrt (lam - 1)) ∨ u = -Real.arctan (Real.sqrt (lam - 1)) := by
  have hu_lo : -(Real.pi / 2) < u := lt_trans (neg_half_pi_lt_neg_maxVelocity sigma) hu.1
  have hu_hi : u < Real.pi / 2 := lt_trans hu.2 (maxVelocity_lt_half_pi sigma)
  have hsq : lam - 1 = Real.sqrt (lam - 1) ^ 2 := (Real.sq_sqrt (by linarith)).symm
  conv_lhs => rw [hsq]
  rw [sq_eq_sq_iff_eq_or_eq_neg]
  constructor
  · rintro (h1 | h2)
    · left
      have harc := congrArg Real.arctan h1
      rw [Real.arctan_tan hu_lo hu_hi] at harc
      exact harc
    · right
      have hneg : Real.tan (-u) = Real.sqrt (lam - 1) := by
        rw [Real.tan_neg, h2, neg_neg]
      have harc := congrArg Real.arctan hneg
      rw [Real.arctan_tan (by linarith) (by linarith)] at harc
      linarith
  · rintro (rfl | rfl)
    · left
      exact Real.tan_arctan _
    · right
      rw [Real.tan_neg, Real.tan_arctan]

/-- Complete classification of critical points of `steadyStateDist sigma lam` on
`(-maxVelocity sigma, maxVelocity sigma)` across all parameter regimes:
* for `lam ≤ 1`, `u = 0` is the unique critical point;
* for `1 < lam < 1 + sigma²`, the critical points are `0` and `±arctan(sqrt(lam - 1))`;
* for `1 + sigma² ≤ lam`, `u = 0` is the unique critical point. -/
theorem steadyStateDist_critical_points {sigma lam u : ℝ}
    (hsigma : 0 < sigma) (hlam : 0 < lam)
    (hu : u ∈ Ioo (-maxVelocity sigma) (maxVelocity sigma)) :
    (lam ≤ 1 → (deriv (steadyStateDist sigma lam) u = 0 ↔ u = 0)) ∧
    (1 < lam ∧ lam < 1 + sigma ^ 2 →
      (deriv (steadyStateDist sigma lam) u = 0 ↔
        u = 0 ∨ u = Real.arctan (Real.sqrt (lam - 1)) ∨
          u = -Real.arctan (Real.sqrt (lam - 1)))) ∧
    (1 + sigma ^ 2 ≤ lam → (deriv (steadyStateDist sigma lam) u = 0 ↔ u = 0)) := by
  obtain ⟨C, hC_pos, hderiv⟩ := steadyStateDist_deriv_factored hsigma hlam hu
  have hzero_iff : deriv (steadyStateDist sigma lam) u = 0 ↔
      u = 0 ∨ Real.tan u ^ 2 - (lam - 1) = 0 := by
    rw [hderiv, mul_eq_zero, mul_eq_zero, or_iff_right hC_pos.ne',
      tan_eq_zero_iff_of_mem_Ioo hu]
  refine ⟨?_, ?_, ?_⟩
  · intro hle
    rw [hzero_iff]
    refine or_iff_left_of_imp fun hquad ↦ ?_
    have htan_sq_zero : Real.tan u ^ 2 = 0 := by
      nlinarith [sq_nonneg (Real.tan u)]
    have htan_zero : Real.tan u = 0 := sq_eq_zero_iff.mp htan_sq_zero
    exact (tan_eq_zero_iff_of_mem_Ioo hu).mp htan_zero
  · rintro ⟨hgt, _⟩
    rw [hzero_iff, sub_eq_zero, tan_sq_eq_sub_one_iff hgt hu]
  · intro hge
    rw [hzero_iff]
    refine or_iff_left_of_imp fun hquad ↦ False.elim ?_
    have habs : |Real.tan u| < sigma := abs_tan_lt_of_mem_Ioo hu
    have htan_lt : Real.tan u ^ 2 < sigma ^ 2 := by
      nlinarith [abs_nonneg (Real.tan u), neg_abs_le (Real.tan u), le_abs_self (Real.tan u)]
    linarith

/-! ### Power-law boundary asymptotics near `±maxVelocity sigma` -/

/-- Prefactor `N * (2 * sigma)^(alpha - 1) / (1 + sigma²)` in the power-law boundary asymptotic
expansion of `steadyStateDist sigma lam` near `±maxVelocity sigma`, where
`alpha = boundaryExponent sigma lam`. -/
@[expose] noncomputable def boundaryAsympConst (sigma lam : ℝ) : ℝ :=
  normalizationConst sigma lam * (2 * sigma) ^ (boundaryExponent sigma lam - 1) /
    (1 + sigma ^ 2)

/-- Equation-defining unfolding lemma for `boundaryAsympConst`. -/
theorem boundaryAsympConst_def (sigma lam : ℝ) :
    boundaryAsympConst sigma lam =
      normalizationConst sigma lam * (2 * sigma) ^ (boundaryExponent sigma lam - 1) /
        (1 + sigma ^ 2) :=
  rfl

/-- Positivity of `boundaryAsympConst sigma lam` for `0 < sigma` and `0 < lam`. -/
theorem boundaryAsympConst_pos {sigma lam : ℝ} (hsigma : 0 < sigma) (hlam : 0 < lam) :
    0 < boundaryAsympConst sigma lam := by
  rw [boundaryAsympConst_def]
  exact div_pos
    (mul_pos (normalizationConst_pos hsigma hlam)
      (Real.rpow_pos_of_pos (by positivity) _))
    (by positivity)

private lemma tendsto_tan_nhdsWithin_maxVelocity {sigma : ℝ} :
    Tendsto Real.tan (nhdsWithin (maxVelocity sigma) (Iio (maxVelocity sigma)))
      (nhds sigma) := by
  have hcos : Real.cos (maxVelocity sigma) ≠ 0 :=
    (Real.cos_pos_of_mem_Ioo
      ⟨Real.neg_pi_div_two_lt_arctan sigma, Real.arctan_lt_pi_div_two sigma⟩).ne'
  simpa [tan_maxVelocity] using (Real.continuousAt_tan.mpr hcos).tendsto.mono_left
    nhdsWithin_le_nhds

private lemma tendsto_sub_tan_div_sub_maxVelocity {sigma : ℝ} :
    Tendsto (fun v ↦ (sigma - Real.tan v) / (maxVelocity sigma - v))
      (nhdsWithin (maxVelocity sigma) (Iio (maxVelocity sigma)))
      (nhds (1 + sigma ^ 2)) := by
  let vm := maxVelocity sigma
  have hcos : Real.cos vm ≠ 0 :=
    (Real.cos_pos_of_mem_Ioo
      ⟨Real.neg_pi_div_two_lt_arctan sigma, Real.arctan_lt_pi_div_two sigma⟩).ne'
  have hderiv : HasDerivAt Real.tan (1 + sigma ^ 2) vm := by
    have hd := Real.hasDerivAt_tan hcos
    have hsec : (1 : ℝ) / Real.cos vm ^ 2 = 1 + sigma ^ 2 := by
      have htan_vm : Real.tan vm = sigma := tan_maxVelocity sigma
      have h1 : 1 + Real.tan vm ^ 2 = 1 / Real.cos vm ^ 2 := by
        rw [Real.tan_eq_sin_div_cos, div_pow, one_add_div (pow_ne_zero 2 hcos),
          Real.cos_sq_add_sin_sq]
      rw [← h1, htan_vm]
    rwa [hsec] at hd
  have hslope := hasDerivAt_iff_tendsto_slope.mp hderiv
  have hmono : nhdsWithin vm (Iio vm) ≤ nhdsWithin vm {vm}ᶜ :=
    nhdsWithin_mono vm (fun _ hv ↦ ne_of_lt hv)
  refine (hslope.mono_left hmono).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with v hv
  have hne : v - vm ≠ 0 := sub_ne_zero.mpr (ne_of_lt hv)
  have hvm_ne : vm - v ≠ 0 := sub_ne_zero.mpr (ne_of_gt hv)
  rw [slope_def_field, tan_maxVelocity, div_eq_div_iff hne hvm_ne]
  ring

private lemma tendsto_steadyStateDist_ratio_right {sigma lam : ℝ}
    (hsigma : 0 < sigma) (hlam : 0 < lam) :
    Tendsto (fun v ↦ steadyStateDist sigma lam v /
        (boundaryAsympConst sigma lam *
          (maxVelocity sigma - v) ^ (boundaryExponent sigma lam - 1)))
      (nhdsWithin (maxVelocity sigma) (Iio (maxVelocity sigma)))
      (nhds 1) := by
  let vm := maxVelocity sigma
  let α := boundaryExponent sigma lam
  have hvm_pos : 0 < vm := maxVelocity_pos hsigma
  have hN_ne : normalizationConst sigma lam ≠ 0 := (normalizationConst_pos hsigma hlam).ne'
  have h2s_pos : 0 < 2 * sigma := by positivity
  have h1s_pos : 0 < 1 + sigma ^ 2 := by positivity
  have htan_lim := tendsto_tan_nhdsWithin_maxVelocity (sigma := sigma)
  have hslope_lim := tendsto_sub_tan_div_sub_maxVelocity (sigma := sigma)
  have hfac1 : Tendsto (fun v ↦ ((sigma - Real.tan v) / (vm - v)) ^ (α - 1))
      (nhdsWithin vm (Iio vm)) (nhds ((1 + sigma ^ 2) ^ (α - 1))) :=
    hslope_lim.rpow_const (Or.inl h1s_pos.ne')
  have hfac2_base : Tendsto (fun v ↦ (sigma + Real.tan v) / (2 * sigma))
      (nhdsWithin vm (Iio vm)) (nhds 1) := by
    have hlim : Tendsto (fun v ↦ (sigma + Real.tan v) / (2 * sigma))
        (nhdsWithin vm (Iio vm)) (nhds ((sigma + sigma) / (2 * sigma))) :=
      (tendsto_const_nhds.add htan_lim).div_const (2 * sigma)
    have h1 : (sigma + sigma) / (2 * sigma) = 1 := by
      field_simp [hsigma.ne']
      norm_num
    rwa [h1] at hlim
  have hfac2 : Tendsto (fun v ↦ ((sigma + Real.tan v) / (2 * sigma)) ^ (α - 1))
      (nhdsWithin vm (Iio vm)) (nhds 1) := by
    simpa [Real.one_rpow] using hfac2_base.rpow_const (Or.inl one_ne_zero)
  have hfac3_base : Tendsto (fun v ↦ 1 + Real.tan v ^ 2)
      (nhdsWithin vm (Iio vm)) (nhds (1 + sigma ^ 2)) :=
    tendsto_const_nhds.add (htan_lim.pow 2)
  have hfac3 : Tendsto (fun v ↦ (1 + sigma ^ 2) * (1 + Real.tan v ^ 2) ^ (-α))
      (nhdsWithin vm (Iio vm)) (nhds ((1 + sigma ^ 2) * (1 + sigma ^ 2) ^ (-α))) :=
    tendsto_const_nhds.mul (hfac3_base.rpow_const (Or.inl h1s_pos.ne'))
  have hprod : Tendsto (fun v ↦
      ((sigma - Real.tan v) / (vm - v)) ^ (α - 1) *
        ((sigma + Real.tan v) / (2 * sigma)) ^ (α - 1) *
        ((1 + sigma ^ 2) * (1 + Real.tan v ^ 2) ^ (-α)))
      (nhdsWithin vm (Iio vm))
      (nhds ((1 + sigma ^ 2) ^ (α - 1) * 1 * ((1 + sigma ^ 2) * (1 + sigma ^ 2) ^ (-α)))) :=
    (hfac1.mul hfac2).mul hfac3
  have hone : (1 + sigma ^ 2) ^ (α - 1) * 1 * ((1 + sigma ^ 2) * (1 + sigma ^ 2) ^ (-α)) = 1 := by
    have hpow : (1 + sigma ^ 2) ^ (α - 1) * ((1 + sigma ^ 2) * (1 + sigma ^ 2) ^ (-α)) =
        (1 + sigma ^ 2) ^ ((α - 1) + 1 + (-α)) := by
      nth_rw 2 [← Real.rpow_one (1 + sigma ^ 2)]
      rw [← mul_assoc, ← Real.rpow_add h1s_pos, ← Real.rpow_add h1s_pos]
    have hexp : (α - 1) + 1 + (-α) = 0 := by ring
    rw [mul_one, hpow, hexp, Real.rpow_zero]
  rw [hone] at hprod
  refine hprod.congr' ?_
  have hmem : Ioo 0 vm ∈ nhdsWithin vm (Iio vm) := by
    have hmem_inter := inter_mem_nhdsWithin (Iio vm) (Ioi_mem_nhds hvm_pos)
    have hset : Iio vm ∩ Ioi 0 = Ioo 0 vm := by
      ext x
      simp [and_comm]
    rwa [hset] at hmem_inter
  filter_upwards [hmem] with v hv
  have hv_sym : v ∈ Ioo (-vm) vm := ⟨lt_trans (neg_lt_zero.mpr hvm_pos) hv.1, hv.2⟩
  have hsub_pos : 0 < sigma ^ 2 - Real.tan v ^ 2 := sub_tan_sq_pos_of_mem_Ioo hv_sym
  have htan_nonneg : 0 ≤ Real.tan v :=
    Real.tan_nonneg_of_nonneg_of_le_pi_div_two hv.1.le
      (lt_trans hv.2 (maxVelocity_lt_half_pi sigma)).le
  have habs : |Real.tan v| < sigma := abs_tan_lt_of_mem_Ioo hv_sym
  have hsub1_pos : 0 < sigma - Real.tan v := by linarith [(abs_lt.mp habs).2]
  have hsub2_pos : 0 < sigma + Real.tan v := by linarith
  have hvm_sub_pos : 0 < vm - v := sub_pos.mpr hv.2
  have htan1_pos : 0 < 1 + Real.tan v ^ 2 := by positivity
  have hfac_sq : sigma ^ 2 - Real.tan v ^ 2 = (sigma - Real.tan v) * (sigma + Real.tan v) := by
    ring
  rw [steadyStateDist_def, boundaryAsympConst_def, unnormSteadyStateDist_of_mem hv_sym]
  change ((sigma - Real.tan v) / (vm - v)) ^ (α - 1) *
      ((sigma + Real.tan v) / (2 * sigma)) ^ (α - 1) *
      ((1 + sigma ^ 2) * (1 + Real.tan v ^ 2) ^ (-α)) =
    (normalizationConst sigma lam *
        ((1 / (sigma ^ 2 - Real.tan v ^ 2)) *
          ((sigma ^ 2 - Real.tan v ^ 2) / (1 + Real.tan v ^ 2)) ^ α)) /
      (normalizationConst sigma lam * (2 * sigma) ^ (α - 1) / (1 + sigma ^ 2) *
        (vm - v) ^ (α - 1))
  rw [Real.div_rpow hsub1_pos.le hvm_sub_pos.le, Real.div_rpow hsub2_pos.le h2s_pos.le,
    Real.div_rpow hsub_pos.le htan1_pos.le, hfac_sq,
    Real.mul_rpow hsub1_pos.le hsub2_pos.le, one_div, Real.rpow_neg htan1_pos.le]
  have hcombine : ((sigma - Real.tan v) * (sigma + Real.tan v))⁻¹ *
      ((sigma - Real.tan v) ^ α * (sigma + Real.tan v) ^ α / (1 + Real.tan v ^ 2) ^ α) =
      (sigma - Real.tan v) ^ (α - 1) * (sigma + Real.tan v) ^ (α - 1) *
        ((1 + Real.tan v ^ 2) ^ α)⁻¹ := by
    rw [div_eq_mul_inv, mul_inv, ← Real.rpow_neg_one, ← Real.rpow_neg_one]
    have h1 : (sigma - Real.tan v) ^ (-1 : ℝ) * (sigma - Real.tan v) ^ α =
        (sigma - Real.tan v) ^ (α - 1) := by
      rw [← Real.rpow_add hsub1_pos]
      ring_nf
    have h2 : (sigma + Real.tan v) ^ (-1 : ℝ) * (sigma + Real.tan v) ^ α =
        (sigma + Real.tan v) ^ (α - 1) := by
      rw [← Real.rpow_add hsub2_pos]
      ring_nf
    calc (sigma - Real.tan v) ^ (-1 : ℝ) * (sigma + Real.tan v) ^ (-1 : ℝ) *
          ((sigma - Real.tan v) ^ α * (sigma + Real.tan v) ^ α *
            ((1 + Real.tan v ^ 2) ^ α)⁻¹)
        = ((sigma - Real.tan v) ^ (-1 : ℝ) * (sigma - Real.tan v) ^ α) *
            ((sigma + Real.tan v) ^ (-1 : ℝ) * (sigma + Real.tan v) ^ α) *
            ((1 + Real.tan v ^ 2) ^ α)⁻¹ := by ring
      _ = (sigma - Real.tan v) ^ (α - 1) * (sigma + Real.tan v) ^ (α - 1) *
            ((1 + Real.tan v ^ 2) ^ α)⁻¹ := by rw [h1, h2]
  rw [hcombine]
  have hden1 : (vm - v) ^ (α - 1) ≠ 0 := (Real.rpow_pos_of_pos hvm_sub_pos _).ne'
  have hden2 : (2 * sigma) ^ (α - 1) ≠ 0 := (Real.rpow_pos_of_pos h2s_pos _).ne'
  field_simp [hN_ne, h1s_pos.ne', hden1, hden2]

private lemma tendsto_neg_nhdsWithin_left_to_right (vm : ℝ) :
    Tendsto (fun v : ℝ ↦ -v) (nhdsWithin (-vm) (Ioi (-vm))) (nhdsWithin vm (Iio vm)) := by
  refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
  · simpa using (continuous_neg.tendsto (-vm)).mono_left nhdsWithin_le_nhds
  · filter_upwards [self_mem_nhdsWithin] with v hv
    simp only [mem_Ioi] at hv
    simp only [mem_Iio]
    linarith

/-- Right-boundary power-law asymptotic equivalence:
`W_s(v) ~ boundaryAsympConst sigma lam * (maxVelocity sigma - v) ^ (boundaryExponent sigma lam - 1)`
as `v → (maxVelocity sigma)⁻`. -/
theorem steadyStateDist_asymp_right {sigma lam : ℝ}
    (hsigma : 0 < sigma) (hlam : 0 < lam) :
    steadyStateDist sigma lam
      ~[nhdsWithin (maxVelocity sigma) (Iio (maxVelocity sigma))]
      fun v ↦ boundaryAsympConst sigma lam *
        (maxVelocity sigma - v) ^ (boundaryExponent sigma lam - 1) :=
  isEquivalent_of_tendsto_one (tendsto_steadyStateDist_ratio_right hsigma hlam)

/-- Left-boundary power-law asymptotic equivalence:
`W_s(v) ~ boundaryAsympConst sigma lam * (v + maxVelocity sigma) ^ (boundaryExponent sigma lam - 1)`
as `v → (-maxVelocity sigma)⁺`. -/
theorem steadyStateDist_asymp_left {sigma lam : ℝ}
    (hsigma : 0 < sigma) (hlam : 0 < lam) :
    steadyStateDist sigma lam
      ~[nhdsWithin (-maxVelocity sigma) (Ioi (-maxVelocity sigma))]
      fun v ↦ boundaryAsympConst sigma lam *
        (v + maxVelocity sigma) ^ (boundaryExponent sigma lam - 1) := by
  have hcomp := (steadyStateDist_asymp_right hsigma hlam).comp_tendsto
    (tendsto_neg_nhdsWithin_left_to_right (maxVelocity sigma))
  refine (hcomp.congr_left ?_).congr_right ?_
  · filter_upwards with v
    exact steadyStateDist_even sigma lam v
  · filter_upwards with v
    simp only [Function.comp_apply, sub_neg_eq_add, add_comm]

/-- Right-boundary power-law asymptotic equivalence for `W_s'(v)` when `lam ≠ 1 + sigma²`:
`W_s'(v) ~ -(boundaryExponent sigma lam - 1) * boundaryAsympConst sigma lam *`
`(maxVelocity sigma - v) ^ (boundaryExponent sigma lam - 2)` as `v → (maxVelocity sigma)⁻`. -/
theorem steadyStateDist_deriv_asymp_right {sigma lam : ℝ}
    (hsigma : 0 < sigma) (hlam : 0 < lam) (hne : lam ≠ 1 + sigma ^ 2) :
    deriv (steadyStateDist sigma lam)
      ~[nhdsWithin (maxVelocity sigma) (Iio (maxVelocity sigma))]
      fun v ↦ -(boundaryExponent sigma lam - 1) * boundaryAsympConst sigma lam *
        (maxVelocity sigma - v) ^ (boundaryExponent sigma lam - 2) := by
  let vm := maxVelocity sigma
  let α := boundaryExponent sigma lam
  have hvm_pos : 0 < vm := maxVelocity_pos hsigma
  have h1s_pos : 0 < 1 + sigma ^ 2 := by positivity
  have hα_sub1_ne : -(α - 1) ≠ 0 := by
    intro h0
    apply hne
    have h1 : lam / (1 + sigma ^ 2) = 1 := by
      have : α = 1 := by linarith
      simpa [α, boundaryExponent_def] using this
    exact (div_eq_one_iff_eq h1s_pos.ne').mp h1
  have hC_ne : boundaryAsympConst sigma lam ≠ 0 := (boundaryAsympConst_pos hsigma hlam).ne'
  have htan_lim := tendsto_tan_nhdsWithin_maxVelocity (sigma := sigma)
  have hslope_lim := tendsto_sub_tan_div_sub_maxVelocity (sigma := sigma)
  have hfac_tan : Tendsto (fun v ↦ 2 * Real.tan v / (sigma + Real.tan v))
      (nhdsWithin vm (Iio vm)) (nhds 1) := by
    have hlim : Tendsto (fun v ↦ 2 * Real.tan v / (sigma + Real.tan v))
        (nhdsWithin vm (Iio vm)) (nhds (2 * sigma / (sigma + sigma))) :=
      (tendsto_const_nhds.mul htan_lim).div (tendsto_const_nhds.add htan_lim) (by positivity)
    have h1 : 2 * sigma / (sigma + sigma) = 1 := by
      field_simp [hsigma.ne']
      norm_num
    rwa [h1] at hlim
  have hfac_slope : Tendsto (fun v ↦ ((sigma - Real.tan v) / (vm - v))⁻¹)
      (nhdsWithin vm (Iio vm)) (nhds ((1 + sigma ^ 2)⁻¹)) :=
    hslope_lim.inv₀ h1s_pos.ne'
  have hfac_sec : Tendsto (fun v ↦ (1 + Real.tan v ^ 2) - lam)
      (nhdsWithin vm (Iio vm)) (nhds ((1 + sigma ^ 2) - lam)) :=
    (tendsto_const_nhds.add (htan_lim.pow 2)).sub tendsto_const_nhds
  have hpref_lim : Tendsto (fun v ↦
      ((2 * Real.tan v / (sigma + Real.tan v)) *
        ((sigma - Real.tan v) / (vm - v))⁻¹ *
        ((1 + Real.tan v ^ 2) - lam)) / (-(α - 1)))
      (nhdsWithin vm (Iio vm)) (nhds 1) := by
    have hlim := ((hfac_tan.mul hfac_slope).mul hfac_sec).div_const (-(α - 1))
    have h1 : (1 * (1 + sigma ^ 2)⁻¹ * ((1 + sigma ^ 2) - lam)) / (-(α - 1)) = 1 := by
      have hnum : 1 * (1 + sigma ^ 2)⁻¹ * ((1 + sigma ^ 2) - lam) = -(α - 1) := by
        change 1 * (1 + sigma ^ 2)⁻¹ * ((1 + sigma ^ 2) - lam) = -(lam / (1 + sigma ^ 2) - 1)
        field_simp [h1s_pos.ne']
        ring
      rw [hnum, div_self hα_sub1_ne]
    rwa [h1] at hlim
  have htot := (tendsto_steadyStateDist_ratio_right hsigma hlam).mul hpref_lim
  rw [mul_one] at htot
  refine isEquivalent_of_tendsto_one (htot.congr' ?_)
  have hmem : Ioo 0 vm ∈ nhdsWithin vm (Iio vm) := by
    have hmem_inter := inter_mem_nhdsWithin (Iio vm) (Ioi_mem_nhds hvm_pos)
    have hset : Iio vm ∩ Ioi 0 = Ioo 0 vm := by
      ext x
      simp [and_comm]
    rwa [hset] at hmem_inter
  filter_upwards [hmem] with v hv
  have hv_sym : v ∈ Ioo (-vm) vm := ⟨lt_trans (neg_lt_zero.mpr hvm_pos) hv.1, hv.2⟩
  have hcos : Real.cos v ≠ 0 := cos_ne_zero_of_mem_Ioo_maxVelocity hv_sym
  have hsub_ne : sigma ^ 2 - Real.tan v ^ 2 ≠ 0 := (sub_tan_sq_pos_of_mem_Ioo hv_sym).ne'
  have htan_nonneg : 0 ≤ Real.tan v :=
    Real.tan_nonneg_of_nonneg_of_le_pi_div_two hv.1.le
      (lt_trans hv.2 (maxVelocity_lt_half_pi sigma)).le
  have habs : |Real.tan v| < sigma := abs_tan_lt_of_mem_Ioo hv_sym
  have hsub1_ne : sigma - Real.tan v ≠ 0 := by linarith [(abs_lt.mp habs).2]
  have hsub2_ne : sigma + Real.tan v ≠ 0 := by linarith
  have hvm_sub_pos : 0 < vm - v := sub_pos.mpr hv.2
  have hsec : (Real.cos v ^ 2)⁻¹ = 1 + Real.tan v ^ 2 := by
    rw [Real.tan_eq_sin_div_cos, div_pow, one_add_div (pow_ne_zero 2 hcos),
      Real.cos_sq_add_sin_sq, one_div]
  have hfac_sq : sigma ^ 2 - Real.tan v ^ 2 = (sigma - Real.tan v) * (sigma + Real.tan v) := by
    ring
  have hrpow_split : (vm - v) ^ (α - 2) = (vm - v) ^ (α - 1) * (vm - v)⁻¹ := by
    rw [← Real.rpow_neg_one, ← Real.rpow_add hvm_sub_pos]
    ring_nf
  have hrpow1_ne : (vm - v) ^ (α - 1) ≠ 0 := (Real.rpow_pos_of_pos hvm_sub_pos _).ne'
  simp only [Pi.div_apply]
  rw [(steadyStateDist_hasDerivAt hv_sym).deriv, hsec, hrpow_split, hfac_sq]
  change (steadyStateDist sigma lam v /
      (boundaryAsympConst sigma lam * (vm - v) ^ (α - 1))) *
      (((2 * Real.tan v / (sigma + Real.tan v)) *
        ((sigma - Real.tan v) / (vm - v))⁻¹ *
        ((1 + Real.tan v ^ 2) - lam)) / (-(α - 1))) =
    ((2 * Real.tan v / ((sigma - Real.tan v) * (sigma + Real.tan v))) *
      ((1 + Real.tan v ^ 2) - lam) * steadyStateDist sigma lam v) /
      (-(α - 1) * boundaryAsympConst sigma lam * ((vm - v) ^ (α - 1) * (vm - v)⁻¹))
  field_simp [hα_sub1_ne, hC_ne, hrpow1_ne, hsub1_ne, hsub2_ne, hvm_sub_pos.ne']

private lemma steadyStateDist_deriv_odd {sigma lam v : ℝ}
    (hv : v ∈ Ioo (-maxVelocity sigma) (maxVelocity sigma)) :
    deriv (steadyStateDist sigma lam) v = -deriv (steadyStateDist sigma lam) (-v) := by
  have hneg_mem : -v ∈ Ioo (-maxVelocity sigma) (maxVelocity sigma) :=
    ⟨by linarith [hv.2], by linarith [hv.1]⟩
  have hcomp : HasDerivAt (fun x ↦ steadyStateDist sigma lam (-x))
      (deriv (steadyStateDist sigma lam) (-v) * (-1)) v := by
    have hd := (steadyStateDist_hasDerivAt (lam := lam) hneg_mem).differentiableAt.hasDerivAt
    exact hd.comp v (hasDerivAt_neg v)
  have heq : (fun x ↦ steadyStateDist sigma lam (-x)) = steadyStateDist sigma lam := by
    ext x
    exact steadyStateDist_even sigma lam x
  rw [heq] at hcomp
  linarith [hcomp.deriv]

/-- Left-boundary power-law asymptotic equivalence for `W_s'(v)` when `lam ≠ 1 + sigma²`:
`W_s'(v) ~ (boundaryExponent sigma lam - 1) * boundaryAsympConst sigma lam *`
`(v + maxVelocity sigma) ^ (boundaryExponent sigma lam - 2)` as `v → (-maxVelocity sigma)⁺`. -/
theorem steadyStateDist_deriv_asymp_left {sigma lam : ℝ}
    (hsigma : 0 < sigma) (hlam : 0 < lam) (hne : lam ≠ 1 + sigma ^ 2) :
    deriv (steadyStateDist sigma lam)
      ~[nhdsWithin (-maxVelocity sigma) (Ioi (-maxVelocity sigma))]
      fun v ↦ (boundaryExponent sigma lam - 1) * boundaryAsympConst sigma lam *
        (v + maxVelocity sigma) ^ (boundaryExponent sigma lam - 2) := by
  let vm := maxVelocity sigma
  have hvm_pos : 0 < vm := maxVelocity_pos hsigma
  have hcomp := ((steadyStateDist_deriv_asymp_right hsigma hlam hne).comp_tendsto
    (tendsto_neg_nhdsWithin_left_to_right vm)).neg
  have hmem : Ioo (-vm) 0 ∈ nhdsWithin (-vm) (Ioi (-vm)) :=
    inter_mem_nhdsWithin (Ioi (-vm)) (Iio_mem_nhds (neg_lt_zero.mpr hvm_pos))
  refine (hcomp.congr_left ?_).congr_right ?_
  · filter_upwards [hmem] with v hv
    have hv_sym : v ∈ Ioo (-vm) vm := ⟨hv.1, lt_trans hv.2 hvm_pos⟩
    simp only [Function.comp_apply]
    exact (steadyStateDist_deriv_odd hv_sym).symm
  · filter_upwards with _
    simp only [Function.comp_apply, sub_neg_eq_add, add_comm (maxVelocity sigma), neg_mul, neg_neg]

/-! ### Complete classification of activity-induced transition regimes -/

private lemma steadyStateDist_continuousOn_subset {sigma lam : ℝ} {D : Set ℝ}
    (hD : D ⊆ Ioo (-maxVelocity sigma) (maxVelocity sigma)) :
    ContinuousOn (steadyStateDist sigma lam) D := fun _ hv ↦
  (steadyStateDist_hasDerivAt (hD hv)).continuousAt.continuousWithinAt

private lemma tendsto_rpow_sub_maxVelocity_atTop {sigma p : ℝ} (hp : p < 0) :
    Tendsto (fun v : ℝ ↦ (maxVelocity sigma - v) ^ p)
      (nhdsWithin (maxVelocity sigma) (Iio (maxVelocity sigma))) atTop := by
  have hsub : Tendsto (fun v : ℝ ↦ maxVelocity sigma - v)
      (nhdsWithin (maxVelocity sigma) (Iio (maxVelocity sigma)))
      (nhdsWithin (0 : ℝ) (Ioi (0 : ℝ))) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · have hlim : Tendsto (fun v : ℝ ↦ maxVelocity sigma - v)
          (nhdsWithin (maxVelocity sigma) (Iio (maxVelocity sigma)))
          (nhds (maxVelocity sigma - maxVelocity sigma)) :=
        (tendsto_const_nhds.sub (tendsto_id (α := ℝ))).mono_left nhdsWithin_le_nhds
      rwa [sub_self] at hlim
    · filter_upwards [self_mem_nhdsWithin] with _ hv
      simp only [mem_Ioi, mem_Iio] at hv ⊢
      linarith
  exact (tendsto_rpow_neg_nhdsGT_zero hp).comp hsub

private lemma tendsto_rpow_add_maxVelocity_atTop {sigma p : ℝ} (hp : p < 0) :
    Tendsto (fun v : ℝ ↦ (v + maxVelocity sigma) ^ p)
      (nhdsWithin (-maxVelocity sigma) (Ioi (-maxVelocity sigma))) atTop := by
  have hadd : Tendsto (fun v : ℝ ↦ v + maxVelocity sigma)
      (nhdsWithin (-maxVelocity sigma) (Ioi (-maxVelocity sigma)))
      (nhdsWithin (0 : ℝ) (Ioi (0 : ℝ))) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · have hlim : Tendsto (fun v : ℝ ↦ v + maxVelocity sigma)
          (nhdsWithin (-maxVelocity sigma) (Ioi (-maxVelocity sigma)))
          (nhds (-maxVelocity sigma + maxVelocity sigma)) :=
        ((tendsto_id (α := ℝ)).add tendsto_const_nhds).mono_left nhdsWithin_le_nhds
      rwa [neg_add_cancel] at hlim
    · filter_upwards [self_mem_nhdsWithin] with _ hv
      simp only [mem_Ioi] at hv ⊢
      linarith
  exact (tendsto_rpow_neg_nhdsGT_zero hp).comp hadd

private lemma tendsto_rpow_sub_maxVelocity_zero {sigma p : ℝ} (hp : 0 < p) :
    Tendsto (fun v : ℝ ↦ (maxVelocity sigma - v) ^ p)
      (nhdsWithin (maxVelocity sigma) (Iio (maxVelocity sigma))) (nhds (0 : ℝ)) := by
  have hsub : Tendsto (fun v : ℝ ↦ maxVelocity sigma - v)
      (nhdsWithin (maxVelocity sigma) (Iio (maxVelocity sigma))) (nhds (0 : ℝ)) := by
    have hlim : Tendsto (fun v : ℝ ↦ maxVelocity sigma - v)
        (nhdsWithin (maxVelocity sigma) (Iio (maxVelocity sigma)))
        (nhds (maxVelocity sigma - maxVelocity sigma)) :=
      (tendsto_const_nhds.sub (tendsto_id (α := ℝ))).mono_left nhdsWithin_le_nhds
    rwa [sub_self] at hlim
  simpa [Real.zero_rpow hp.ne'] using hsub.rpow_const (Or.inr hp.le)

private lemma tendsto_rpow_add_maxVelocity_zero {sigma p : ℝ} (hp : 0 < p) :
    Tendsto (fun v : ℝ ↦ (v + maxVelocity sigma) ^ p)
      (nhdsWithin (-maxVelocity sigma) (Ioi (-maxVelocity sigma))) (nhds (0 : ℝ)) := by
  have hadd : Tendsto (fun v : ℝ ↦ v + maxVelocity sigma)
      (nhdsWithin (-maxVelocity sigma) (Ioi (-maxVelocity sigma))) (nhds (0 : ℝ)) := by
    have hlim : Tendsto (fun v : ℝ ↦ v + maxVelocity sigma)
        (nhdsWithin (-maxVelocity sigma) (Ioi (-maxVelocity sigma)))
        (nhds (-maxVelocity sigma + maxVelocity sigma)) :=
      ((tendsto_id (α := ℝ)).add tendsto_const_nhds).mono_left nhdsWithin_le_nhds
    rwa [neg_add_cancel] at hlim
  simpa [Real.zero_rpow hp.ne'] using hadd.rpow_const (Or.inr hp.le)

private lemma tendsto_steadyStateDist_atTop_of_lt {sigma lam : ℝ}
    (hsigma : 0 < sigma) (hlam : 0 < lam) (hlt : lam < 1 + sigma ^ 2) :
    Tendsto (steadyStateDist sigma lam)
      (nhdsWithin (maxVelocity sigma) (Iio (maxVelocity sigma))) atTop ∧
    Tendsto (steadyStateDist sigma lam)
      (nhdsWithin (-maxVelocity sigma) (Ioi (-maxVelocity sigma))) atTop := by
  have hC : 0 < boundaryAsympConst sigma lam := boundaryAsympConst_pos hsigma hlam
  have hp : boundaryExponent sigma lam - 1 < 0 := by
    rw [boundaryExponent_def, sub_lt_zero]
    exact (div_lt_one (by positivity)).mpr hlt
  refine ⟨?_, ?_⟩
  · exact (steadyStateDist_asymp_right hsigma hlam).symm.tendsto_atTop
      ((tendsto_rpow_sub_maxVelocity_atTop hp).const_mul_atTop hC)
  · exact (steadyStateDist_asymp_left hsigma hlam).symm.tendsto_atTop
      ((tendsto_rpow_add_maxVelocity_atTop hp).const_mul_atTop hC)

private lemma tendsto_steadyStateDist_zero_of_gt {sigma lam : ℝ}
    (hsigma : 0 < sigma) (hlam : 0 < lam) (hgt : 1 + sigma ^ 2 < lam) :
    Tendsto (steadyStateDist sigma lam)
      (nhdsWithin (maxVelocity sigma) (Iio (maxVelocity sigma))) (nhds 0) ∧
    Tendsto (steadyStateDist sigma lam)
      (nhdsWithin (-maxVelocity sigma) (Ioi (-maxVelocity sigma))) (nhds 0) := by
  have hp : 0 < boundaryExponent sigma lam - 1 := by
    rw [boundaryExponent_def]
    rw [sub_pos, one_lt_div (by positivity)]
    exact hgt
  refine ⟨?_, ?_⟩
  · have hlim : Tendsto (fun v ↦ boundaryAsympConst sigma lam *
        (maxVelocity sigma - v) ^ (boundaryExponent sigma lam - 1))
        (nhdsWithin (maxVelocity sigma) (Iio (maxVelocity sigma))) (nhds 0) := by
      simpa using (tendsto_rpow_sub_maxVelocity_zero hp).const_mul (boundaryAsympConst sigma lam)
    exact (steadyStateDist_asymp_right hsigma hlam).symm.tendsto_nhds hlim
  · have hlim : Tendsto (fun v ↦ boundaryAsympConst sigma lam *
        (v + maxVelocity sigma) ^ (boundaryExponent sigma lam - 1))
        (nhdsWithin (-maxVelocity sigma) (Ioi (-maxVelocity sigma))) (nhds 0) := by
      simpa using (tendsto_rpow_add_maxVelocity_zero hp).const_mul (boundaryAsympConst sigma lam)
    exact (steadyStateDist_asymp_left hsigma hlam).symm.tendsto_nhds hlim

private lemma strictGlobalMax_at_zero_of_gt {sigma lam : ℝ}
    (hsigma : 0 < sigma) (hlam : 0 < lam) (hgt : 1 + sigma ^ 2 < lam) :
    ∀ v ∈ Ioo (-maxVelocity sigma) (maxVelocity sigma), v ≠ 0 →
      steadyStateDist sigma lam v < steadyStateDist sigma lam 0 := by
  let vm := maxVelocity sigma
  have hvm_pos : 0 < vm := maxVelocity_pos hsigma
  have hanti : StrictAntiOn (steadyStateDist sigma lam) (Ico 0 vm) := by
    refine strictAntiOn_of_deriv_neg (convex_Ico 0 vm) (steadyStateDist_continuousOn_subset ?_) ?_
    · intro x hx
      exact ⟨lt_of_lt_of_le (neg_lt_zero.mpr hvm_pos) hx.1, hx.2⟩
    · intro x hx
      rw [interior_Ico] at hx
      have hx_sym : x ∈ Ioo (-vm) vm := ⟨lt_trans (neg_lt_zero.mpr hvm_pos) hx.1, hx.2⟩
      obtain ⟨C, hC_pos, hderiv⟩ := steadyStateDist_deriv_factored hsigma hlam hx_sym
      have htan_pos : 0 < Real.tan x :=
        Real.tan_pos_of_pos_of_lt_pi_div_two hx.1 (lt_trans hx.2 (maxVelocity_lt_half_pi sigma))
      have habs : |Real.tan x| < sigma := abs_tan_lt_of_mem_Ioo hx_sym
      have htan_lt : Real.tan x ^ 2 < sigma ^ 2 := by
        nlinarith [abs_nonneg (Real.tan x), neg_abs_le (Real.tan x), le_abs_self (Real.tan x)]
      rw [hderiv]
      exact mul_neg_of_pos_of_neg (mul_pos hC_pos htan_pos) (by linarith)
  intro v hv hv0
  rcases lt_trichotomy v 0 with hlt | rfl | hgt_v
  · have hneg_mem : -v ∈ Ico 0 vm := ⟨by linarith, by linarith [hv.1]⟩
    rw [← steadyStateDist_even sigma lam v]
    exact hanti ⟨le_rfl, hvm_pos⟩ hneg_mem (by linarith)
  · exact False.elim (hv0 rfl)
  · exact hanti ⟨le_rfl, hvm_pos⟩ ⟨hgt_v.le, hv.2⟩ hgt_v

/-- Activity-induced transition regime (a) (`0 < lam ≤ 1`):
1. `v = 0` is the unique critical point in `(-v_m, v_m)` and the strict global minimum;
2. `W_s(v) → +∞` as `v → ±v_m`. -/
theorem transition_regime_a {sigma lam : ℝ}
    (hsigma : 0 < sigma) (hlam : 0 < lam) (hle : lam ≤ 1) :
    ((∀ u ∈ Ioo (-maxVelocity sigma) (maxVelocity sigma),
        deriv (steadyStateDist sigma lam) u = 0 ↔ u = 0) ∧
      (∀ v ∈ Ioo (-maxVelocity sigma) (maxVelocity sigma), v ≠ 0 →
        steadyStateDist sigma lam 0 < steadyStateDist sigma lam v)) ∧
    (Tendsto (steadyStateDist sigma lam)
        (nhdsWithin (maxVelocity sigma) (Iio (maxVelocity sigma))) atTop ∧
      Tendsto (steadyStateDist sigma lam)
        (nhdsWithin (-maxVelocity sigma) (Ioi (-maxVelocity sigma))) atTop) := by
  let vm := maxVelocity sigma
  have hvm_pos : 0 < vm := maxVelocity_pos hsigma
  have hmono : StrictMonoOn (steadyStateDist sigma lam) (Ico 0 vm) := by
    refine strictMonoOn_of_deriv_pos (convex_Ico 0 vm) (steadyStateDist_continuousOn_subset ?_) ?_
    · intro x hx
      exact ⟨lt_of_lt_of_le (neg_lt_zero.mpr hvm_pos) hx.1, hx.2⟩
    · intro x hx
      rw [interior_Ico] at hx
      have hx_sym : x ∈ Ioo (-vm) vm := ⟨lt_trans (neg_lt_zero.mpr hvm_pos) hx.1, hx.2⟩
      obtain ⟨C, hC_pos, hderiv⟩ := steadyStateDist_deriv_factored hsigma hlam hx_sym
      have htan_pos : 0 < Real.tan x :=
        Real.tan_pos_of_pos_of_lt_pi_div_two hx.1 (lt_trans hx.2 (maxVelocity_lt_half_pi sigma))
      have hquad_pos : 0 < Real.tan x ^ 2 - (lam - 1) := by
        nlinarith [sq_pos_of_pos htan_pos]
      rw [hderiv]
      exact mul_pos (mul_pos hC_pos htan_pos) hquad_pos
  have hlt_thresh : lam < 1 + sigma ^ 2 := by nlinarith [sq_pos_of_pos hsigma]
  refine ⟨⟨fun u hu ↦ (steadyStateDist_critical_points hsigma hlam hu).1 hle, ?_⟩,
    tendsto_steadyStateDist_atTop_of_lt hsigma hlam hlt_thresh⟩
  intro v hv hv0
  rcases lt_trichotomy v 0 with hlt | rfl | hgt_v
  · have hneg_mem : -v ∈ Ico 0 vm := ⟨by linarith, by linarith [hv.1]⟩
    rw [← steadyStateDist_even sigma lam v]
    exact hmono ⟨le_rfl, hvm_pos⟩ hneg_mem (by linarith)
  · exact False.elim (hv0 rfl)
  · exact hmono ⟨le_rfl, hvm_pos⟩ ⟨hgt_v.le, hv.2⟩ hgt_v

/-- Activity-induced transition regime (b) (`1 < lam < 1 + sigma²`):
1. `v = 0` is a strict local maximum on `[-u₁, u₁]` where `u₁ = arctan(sqrt(lam - 1))`;
2. `u₁` and `-u₁` lie in `(-v_m, v_m)` and are the strict global minima on `(-v_m, v_m)`;
3. `W_s(v) → +∞` as `v → ±v_m`. -/
theorem transition_regime_b {sigma lam : ℝ}
    (hsigma : 0 < sigma) (hlam_gt : 1 < lam) (hlam_lt : lam < 1 + sigma ^ 2) :
    (∀ v ∈ Icc (-Real.arctan (Real.sqrt (lam - 1))) (Real.arctan (Real.sqrt (lam - 1))),
        v ≠ 0 → steadyStateDist sigma lam v < steadyStateDist sigma lam 0) ∧
    (Real.arctan (Real.sqrt (lam - 1)) ∈ Ioo (-maxVelocity sigma) (maxVelocity sigma) ∧
      -Real.arctan (Real.sqrt (lam - 1)) ∈ Ioo (-maxVelocity sigma) (maxVelocity sigma) ∧
      (∀ v ∈ Ioo (-maxVelocity sigma) (maxVelocity sigma),
        v ≠ Real.arctan (Real.sqrt (lam - 1)) →
        v ≠ -Real.arctan (Real.sqrt (lam - 1)) →
        steadyStateDist sigma lam (Real.arctan (Real.sqrt (lam - 1))) <
            steadyStateDist sigma lam v ∧
          steadyStateDist sigma lam (-Real.arctan (Real.sqrt (lam - 1))) <
            steadyStateDist sigma lam v)) ∧
    (Tendsto (steadyStateDist sigma lam)
        (nhdsWithin (maxVelocity sigma) (Iio (maxVelocity sigma))) atTop ∧
      Tendsto (steadyStateDist sigma lam)
        (nhdsWithin (-maxVelocity sigma) (Ioi (-maxVelocity sigma))) atTop) := by
  let vm := maxVelocity sigma
  let u1 := Real.arctan (Real.sqrt (lam - 1))
  have hlam_pos : 0 < lam := by linarith
  have hvm_pos : 0 < vm := maxVelocity_pos hsigma
  obtain ⟨hu1_pos, hu1_mem, hneg_u1_mem⟩ :=
    arctan_sqrt_sub_one_mem_Ioo hsigma hlam_gt hlam_lt
  have htan_u1 : Real.tan u1 = Real.sqrt (lam - 1) := Real.tan_arctan _
  have htan_u1_sq : Real.tan u1 ^ 2 = lam - 1 := by
    rw [htan_u1, Real.sq_sqrt (by linarith)]
  have hanti_inner : StrictAntiOn (steadyStateDist sigma lam) (Icc 0 u1) := by
    refine strictAntiOn_of_deriv_neg (convex_Icc 0 u1) (steadyStateDist_continuousOn_subset ?_) ?_
    · intro x hx
      exact ⟨lt_of_lt_of_le (neg_lt_zero.mpr hvm_pos) hx.1, lt_of_le_of_lt hx.2 hu1_mem.2⟩
    · intro x hx
      rw [interior_Icc] at hx
      have hx_sym : x ∈ Ioo (-vm) vm :=
        ⟨lt_trans (neg_lt_zero.mpr hvm_pos) hx.1, lt_trans hx.2 hu1_mem.2⟩
      obtain ⟨C, hC_pos, hderiv⟩ := steadyStateDist_deriv_factored hsigma hlam_pos hx_sym
      have htan_pos : 0 < Real.tan x :=
        Real.tan_pos_of_pos_of_lt_pi_div_two hx.1
          (lt_trans (lt_trans hx.2 hu1_mem.2) (maxVelocity_lt_half_pi sigma))
      have htan_lt : Real.tan x < Real.tan u1 :=
        Real.tan_lt_tan_of_lt_of_lt_pi_div_two
          (lt_trans (neg_half_pi_lt_neg_maxVelocity sigma) hx_sym.1)
          (lt_trans hu1_mem.2 (maxVelocity_lt_half_pi sigma)) hx.2
      have hsq_lt : Real.tan x ^ 2 < lam - 1 := by
        rw [← htan_u1_sq]
        nlinarith
      rw [hderiv]
      exact mul_neg_of_pos_of_neg (mul_pos hC_pos htan_pos) (by linarith)
  have hmono_outer : StrictMonoOn (steadyStateDist sigma lam) (Ico u1 vm) := by
    refine strictMonoOn_of_deriv_pos (convex_Ico u1 vm) (steadyStateDist_continuousOn_subset ?_) ?_
    · intro x hx
      exact ⟨lt_of_lt_of_le hu1_mem.1 hx.1, hx.2⟩
    · intro x hx
      rw [interior_Ico] at hx
      have hx_sym : x ∈ Ioo (-vm) vm := ⟨lt_trans hu1_mem.1 hx.1, hx.2⟩
      obtain ⟨C, hC_pos, hderiv⟩ := steadyStateDist_deriv_factored hsigma hlam_pos hx_sym
      have hx_pos : 0 < x := lt_trans hu1_pos hx.1
      have htan_pos : 0 < Real.tan x :=
        Real.tan_pos_of_pos_of_lt_pi_div_two hx_pos (lt_trans hx.2 (maxVelocity_lt_half_pi sigma))
      have htan_gt : Real.tan u1 < Real.tan x :=
        Real.tan_lt_tan_of_lt_of_lt_pi_div_two
          (lt_trans (neg_half_pi_lt_neg_maxVelocity sigma) hu1_mem.1)
          (lt_trans hx.2 (maxVelocity_lt_half_pi sigma)) hx.1
      have hsq_gt : lam - 1 < Real.tan x ^ 2 := by
        rw [← htan_u1_sq]
        nlinarith [le_of_lt htan_pos, Real.sqrt_nonneg (lam - 1)]
      rw [hderiv]
      exact mul_pos (mul_pos hC_pos htan_pos) (by linarith)
  have hu1_lt_zero : steadyStateDist sigma lam u1 < steadyStateDist sigma lam 0 :=
    hanti_inner ⟨le_rfl, hu1_pos.le⟩ ⟨hu1_pos.le, le_rfl⟩ hu1_pos
  have hpos_min : ∀ v ∈ Ioo 0 vm, v ≠ u1 →
      steadyStateDist sigma lam u1 < steadyStateDist sigma lam v := by
    intro v hv hne
    rcases lt_trichotomy v u1 with hlt | rfl | hgt
    · exact hanti_inner ⟨hv.1.le, hlt.le⟩ ⟨hu1_pos.le, le_rfl⟩ hlt
    · exact False.elim (hne rfl)
    · exact hmono_outer ⟨le_rfl, hu1_mem.2⟩ ⟨hgt.le, hv.2⟩ hgt
  refine ⟨?_, ⟨hu1_mem, hneg_u1_mem, ?_⟩,
    tendsto_steadyStateDist_atTop_of_lt hsigma hlam_pos hlam_lt⟩
  · intro v hv hv0
    rcases lt_trichotomy v 0 with hlt | rfl | hgt
    · rw [← steadyStateDist_even sigma lam v]
      exact hanti_inner ⟨le_rfl, hu1_pos.le⟩ ⟨by linarith, by linarith [hv.1]⟩ (by linarith)
    · exact False.elim (hv0 rfl)
    · exact hanti_inner ⟨le_rfl, hu1_pos.le⟩ ⟨hgt.le, hv.2⟩ hgt
  · intro v hv hne1 hne2
    have hmin_u1 : steadyStateDist sigma lam u1 < steadyStateDist sigma lam v := by
      rcases lt_trichotomy v 0 with hlt | rfl | hgt
      · rw [← steadyStateDist_even sigma lam v]
        exact hpos_min (-v) ⟨by linarith, by linarith [hv.1]⟩ (fun h ↦ hne2 (by linarith))
      · exact hu1_lt_zero
      · exact hpos_min v ⟨hgt, hv.2⟩ hne1
    refine ⟨hmin_u1, ?_⟩
    rw [steadyStateDist_even sigma lam u1]
    exact hmin_u1

/-- Activity-induced transition regime (c) (`1 + sigma² < lam < 2(1 + sigma²)`):
1. `v = 0` is the unique critical point and strict global maximum on `(-v_m, v_m)`;
2. `W_s(v) → 0` as `v → ±v_m`;
3. vertical-tangent cusp at the boundaries: `W_s'(v) → -∞` as `v → v_m⁻` and
   `W_s'(v) → +∞` as `v → (-v_m)⁺`. -/
theorem transition_regime_c {sigma lam : ℝ}
    (hsigma : 0 < sigma) (hlam_gt : 1 + sigma ^ 2 < lam)
    (hlam_lt : lam < 2 * (1 + sigma ^ 2)) :
    ((∀ u ∈ Ioo (-maxVelocity sigma) (maxVelocity sigma),
        deriv (steadyStateDist sigma lam) u = 0 ↔ u = 0) ∧
      (∀ v ∈ Ioo (-maxVelocity sigma) (maxVelocity sigma), v ≠ 0 →
        steadyStateDist sigma lam v < steadyStateDist sigma lam 0)) ∧
    (Tendsto (steadyStateDist sigma lam)
        (nhdsWithin (maxVelocity sigma) (Iio (maxVelocity sigma))) (nhds 0) ∧
      Tendsto (steadyStateDist sigma lam)
        (nhdsWithin (-maxVelocity sigma) (Ioi (-maxVelocity sigma))) (nhds 0)) ∧
    (Tendsto (deriv (steadyStateDist sigma lam))
        (nhdsWithin (maxVelocity sigma) (Iio (maxVelocity sigma))) atBot ∧
      Tendsto (deriv (steadyStateDist sigma lam))
        (nhdsWithin (-maxVelocity sigma) (Ioi (-maxVelocity sigma))) atTop) := by
  have hlam_pos : 0 < lam := by nlinarith [sq_pos_of_pos hsigma]
  have hne : lam ≠ 1 + sigma ^ 2 := hlam_gt.ne'
  have hC_pos : 0 < boundaryAsympConst sigma lam := boundaryAsympConst_pos hsigma hlam_pos
  have h1s_pos : 0 < 1 + sigma ^ 2 := by positivity
  have hα_sub1_pos : 0 < boundaryExponent sigma lam - 1 := by
    rw [boundaryExponent_def, sub_pos, one_lt_div h1s_pos]
    exact hlam_gt
  have hα_sub2_neg : boundaryExponent sigma lam - 2 < 0 := by
    rw [boundaryExponent_def, sub_lt_zero, div_lt_iff₀ h1s_pos]
    linarith
  refine ⟨⟨fun u hu ↦ (steadyStateDist_critical_points hsigma hlam_pos hu).2.2 hlam_gt.le,
      strictGlobalMax_at_zero_of_gt hsigma hlam_pos hlam_gt⟩,
    tendsto_steadyStateDist_zero_of_gt hsigma hlam_pos hlam_gt, ⟨?_, ?_⟩⟩
  · have hpref_neg : -(boundaryExponent sigma lam - 1) * boundaryAsympConst sigma lam < 0 :=
      mul_neg_of_neg_of_pos (neg_lt_zero.mpr hα_sub1_pos) hC_pos
    exact (steadyStateDist_deriv_asymp_right hsigma hlam_pos hne).symm.tendsto_atBot
      ((tendsto_rpow_sub_maxVelocity_atTop hα_sub2_neg).const_mul_atTop_of_neg hpref_neg)
  · have hpref_pos : 0 < (boundaryExponent sigma lam - 1) * boundaryAsympConst sigma lam :=
      mul_pos hα_sub1_pos hC_pos
    exact (steadyStateDist_deriv_asymp_left hsigma hlam_pos hne).symm.tendsto_atTop
      ((tendsto_rpow_add_maxVelocity_atTop hα_sub2_neg).const_mul_atTop hpref_pos)

/-- Activity-induced transition regime (d) (`2(1 + sigma²) < lam`):
1. `v = 0` is the unique critical point and strict global maximum on `(-v_m, v_m)`;
2. `W_s(v) → 0` as `v → ±v_m`;
3. horizontal tangent at the boundaries: `W_s'(v) → 0` as `v → ±v_m`. -/
theorem transition_regime_d {sigma lam : ℝ}
    (hsigma : 0 < sigma) (hlam_gt : 2 * (1 + sigma ^ 2) < lam) :
    ((∀ u ∈ Ioo (-maxVelocity sigma) (maxVelocity sigma),
        deriv (steadyStateDist sigma lam) u = 0 ↔ u = 0) ∧
      (∀ v ∈ Ioo (-maxVelocity sigma) (maxVelocity sigma), v ≠ 0 →
        steadyStateDist sigma lam v < steadyStateDist sigma lam 0)) ∧
    (Tendsto (steadyStateDist sigma lam)
        (nhdsWithin (maxVelocity sigma) (Iio (maxVelocity sigma))) (nhds 0) ∧
      Tendsto (steadyStateDist sigma lam)
        (nhdsWithin (-maxVelocity sigma) (Ioi (-maxVelocity sigma))) (nhds 0)) ∧
    (Tendsto (deriv (steadyStateDist sigma lam))
        (nhdsWithin (maxVelocity sigma) (Iio (maxVelocity sigma))) (nhds 0) ∧
      Tendsto (deriv (steadyStateDist sigma lam))
        (nhdsWithin (-maxVelocity sigma) (Ioi (-maxVelocity sigma))) (nhds 0)) := by
  have h1s_pos : 0 < 1 + sigma ^ 2 := by positivity
  have hgt1 : 1 + sigma ^ 2 < lam := by linarith
  have hlam_pos : 0 < lam := by linarith
  have hne : lam ≠ 1 + sigma ^ 2 := hgt1.ne'
  have hα_sub2_pos : 0 < boundaryExponent sigma lam - 2 := by
    rw [boundaryExponent_def, sub_pos, lt_div_iff₀ h1s_pos]
    linarith
  refine ⟨⟨fun u hu ↦ (steadyStateDist_critical_points hsigma hlam_pos hu).2.2 hgt1.le,
      strictGlobalMax_at_zero_of_gt hsigma hlam_pos hgt1⟩,
    tendsto_steadyStateDist_zero_of_gt hsigma hlam_pos hgt1, ⟨?_, ?_⟩⟩
  · have hlim : Tendsto (fun v ↦ -(boundaryExponent sigma lam - 1) *
        boundaryAsympConst sigma lam *
        (maxVelocity sigma - v) ^ (boundaryExponent sigma lam - 2))
        (nhdsWithin (maxVelocity sigma) (Iio (maxVelocity sigma))) (nhds 0) := by
      simpa using (tendsto_rpow_sub_maxVelocity_zero hα_sub2_pos).const_mul
        (-(boundaryExponent sigma lam - 1) * boundaryAsympConst sigma lam)
    exact (steadyStateDist_deriv_asymp_right hsigma hlam_pos hne).symm.tendsto_nhds hlim
  · have hlim : Tendsto (fun v ↦ (boundaryExponent sigma lam - 1) *
        boundaryAsympConst sigma lam *
        (v + maxVelocity sigma) ^ (boundaryExponent sigma lam - 2))
        (nhdsWithin (-maxVelocity sigma) (Ioi (-maxVelocity sigma))) (nhds 0) := by
      simpa using (tendsto_rpow_add_maxVelocity_zero hα_sub2_pos).const_mul
        ((boundaryExponent sigma lam - 1) * boundaryAsympConst sigma lam)
    exact (steadyStateDist_deriv_asymp_left hsigma hlam_pos hne).symm.tendsto_nhds hlim

/-- Explicit numerical evaluation of the three activity-induced transition thresholds at
`sigma = 2`: `lam₁ = 1`, `lam₂ = 1 + 2² = 5`, and `lam₃ = 2(1 + 2²) = 10`. -/
theorem transition_thresholds_sigma_two :
    (1 : ℝ) = 1 ∧ 1 + (2 : ℝ) ^ 2 = 5 ∧ 2 * (1 + (2 : ℝ) ^ 2) = 10 := by
  norm_num

end Papers.arxiv_2507_12313
end
