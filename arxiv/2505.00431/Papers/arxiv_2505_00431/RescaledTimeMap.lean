module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Julián López-Gómez, Eduardo
   Muñoz-Hernández, Fabio Zanolin, "Global multiplicity results in a Moore–Nehari type problem
   with a spectral parameter", arXiv:2505.00431, https://arxiv.org/abs/2505.00431, DOI:
   https://doi.org/10.1016/j.jde.2025.113628. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
import TauCeti.Analysis.SpecialFunctions.Integrals.Trigonometric.Basic

/-!
# Rescaled Nonlinear Half-Orbit Time Map (`LGMHZ_25`, Section 5)

Formalizes the rescaled nonlinear half-orbit time map `rescaledTimeMap`,
corresponding to $\phi(R, \theta) = \sqrt{\lambda}\,S_{\mathscr{N}}(\lambda, R, \theta)$ in
Section 5 (`LGMHZ_25.tex`, eq. (5.9) and Lemma `\ref{le5.1}` (i)).

## Main declarations

* `rescaledTimeDenom`, `rescaledTimeKernelIntegral`,
  `rescaledTimeMap`: the nonsingular trigonometric representation of
  $\phi(R, \theta)$ on $[0, \pi/2]$.
* `rescaledTimeMap_eq_integral_s` and
  `rescaledTimeMap_eq_integral_s_scaled`: exact equivalence with both forms of
  equation (5.9) for $\theta \in [0, \pi/2)$ and $R > 0$.
* `continuousOn_rescaledTimeMap`, `rescaledTimeMap_pos`,
  `strictAntiOn_rescaledTimeMap_radius`, `rescaledTimeMap_zero`,
  `rescaledTimeMap_lt_pi_sub_two_mul`,
  `tendsto_rescaledTimeMap_atTop`,
  `tendsto_rescaledTimeMap_zero_right`: joint continuity, positivity, strict radial
  monotonicity, and pointwise radial limits.

## Source correspondence

- `LGMHZ_25.tex`:
  - Section 5: `rescaledTimeMap`, `rescaledTimeMap_eq_integral_s`,
    `rescaledTimeMap_eq_integral_s_scaled`.
  - Lemma `\ref{le5.1}` (i)–(ii): `continuousOn_rescaledTimeMap`, `rescaledTimeMap_pos`,
    `strictAntiOn_rescaledTimeMap_radius`, `rescaledTimeMap_zero`,
    `rescaledTimeMap_lt_pi_sub_two_mul`, `tendsto_rescaledTimeMap_atTop`,
    `tendsto_rescaledTimeMap_zero_right`.

## Formalization Notes

None.
-/

@[expose] public section

open Filter MeasureTheory Set Topology
open scoped Interval Real

namespace Papers.arxiv_2505_00431

/-! ### 1. Definition and Equation (5.9) Equivalences -/

/-- The nonsingular trigonometric denominator
`1 - cos² θ sin² u + 2 R^(p-1) |cos θ|^(p+1) / (λ(p+1)) * (1 - sin^(p+1) u)`. -/
noncomputable def rescaledTimeDenom (p lam R θ u : ℝ) : ℝ :=
  1 - Real.cos θ ^ 2 * Real.sin u ^ 2 +
    2 * R ^ (p - 1) * |Real.cos θ| ^ (p + 1) / (lam * (p + 1)) * (1 - Real.sin u ^ (p + 1))

theorem rescaledTimeDenom_def (p lam R θ u : ℝ) :
    rescaledTimeDenom p lam R θ u =
      1 - Real.cos θ ^ 2 * Real.sin u ^ 2 +
        2 * R ^ (p - 1) * |Real.cos θ| ^ (p + 1) / (lam * (p + 1)) * (1 - Real.sin u ^ (p + 1)) :=
  rfl

/-- Unnormalized trigonometric integral factor
`J(R, θ) = ∫ u in 0..π/2, cos u / √(rescaledTimeDenom p lam R θ u)`. -/
noncomputable def rescaledTimeKernelIntegral (p lam R θ : ℝ) : ℝ :=
  ∫ u in (0 : ℝ)..Real.pi / 2, Real.cos u / Real.sqrt (rescaledTimeDenom p lam R θ u)

theorem rescaledTimeKernelIntegral_def (p lam R θ : ℝ) :
    rescaledTimeKernelIntegral p lam R θ =
      ∫ u in (0 : ℝ)..Real.pi / 2, Real.cos u / Real.sqrt (rescaledTimeDenom p lam R θ u) :=
  rfl

/-- The rescaled nonlinear half-orbit time map `φ(R, θ)`, represented via the nonsingular
trigonometric substitution `s = sin u` on `[0, π/2]`. It vanishes at `θ = π/2` (and whenever
`cos θ = 0`) and agrees with both algebraic integral forms for `0 < R` and `θ ∈ [0, π/2)`. -/
noncomputable def rescaledTimeMap (p lam R θ : ℝ) : ℝ :=
  2 * Real.cos θ * rescaledTimeKernelIntegral p lam R θ

theorem rescaledTimeMap_def (p lam R θ : ℝ) :
    rescaledTimeMap p lam R θ =
      2 * Real.cos θ *
        ∫ u in (0 : ℝ)..Real.pi / 2, Real.cos u / Real.sqrt (rescaledTimeDenom p lam R θ u) :=
  rfl

@[simp]
theorem rescaledTimeMap_eq_zero_of_cos_eq_zero (p lam R : ℝ) {θ : ℝ} (hθ : Real.cos θ = 0) :
    rescaledTimeMap p lam R θ = 0 := by
  simp [rescaledTimeMap_def, hθ]

theorem rescaledTimeMap_pi_div_two (p lam R : ℝ) :
    rescaledTimeMap p lam R (Real.pi / 2) = 0 :=
  rescaledTimeMap_eq_zero_of_cos_eq_zero p lam R Real.cos_pi_div_two

private lemma sin_nonneg_of_mem_Icc {u : ℝ} (hu : u ∈ Icc (0 : ℝ) (Real.pi / 2)) :
    0 ≤ Real.sin u :=
  Real.sin_nonneg_of_nonneg_of_le_pi hu.1 (hu.2.trans (by linarith [Real.pi_pos]))

theorem one_sub_sin_rpow_nonneg {p u : ℝ} (hp : 0 ≤ p)
    (hu : u ∈ Icc (0 : ℝ) (Real.pi / 2)) :
    0 ≤ 1 - Real.sin u ^ p := by
  have hs0 : 0 ≤ Real.sin u := sin_nonneg_of_mem_Icc hu
  have hs1 : Real.sin u ≤ 1 := Real.sin_le_one u
  have hpow : Real.sin u ^ p ≤ 1 := Real.rpow_le_one hs0 hs1 hp
  linarith

theorem rescaledTimeDenom_eq_sin_sq_add {p lam R θ u : ℝ} :
    rescaledTimeDenom p lam R θ u =
      Real.sin θ ^ 2 + Real.cos θ ^ 2 * Real.cos u ^ 2 +
        2 * R ^ (p - 1) * |Real.cos θ| ^ (p + 1) / (lam * (p + 1)) *
          (1 - Real.sin u ^ (p + 1)) := by
  rw [rescaledTimeDenom_def]
  have h1 := Real.sin_sq_add_cos_sq θ
  have h2 := Real.sin_sq_add_cos_sq u
  nlinarith

theorem rescaledTimeDenom_ge_sin_sq {p lam R θ u : ℝ} (hp : 1 < p) (hlam : 0 < lam)
    (hR : 0 ≤ R) (hu : u ∈ Icc (0 : ℝ) (Real.pi / 2)) :
    Real.sin θ ^ 2 ≤ rescaledTimeDenom p lam R θ u := by
  rw [rescaledTimeDenom_eq_sin_sq_add]
  have h1 : 0 ≤ Real.cos θ ^ 2 * Real.cos u ^ 2 := by positivity
  have h2 : 0 ≤ 2 * R ^ (p - 1) * |Real.cos θ| ^ (p + 1) / (lam * (p + 1)) *
      (1 - Real.sin u ^ (p + 1)) := by
    have hsub := one_sub_sin_rpow_nonneg (p := p + 1) (by linarith) hu
    have hRp : 0 ≤ R ^ (p - 1) := Real.rpow_nonneg hR _
    have hcp : 0 ≤ |Real.cos θ| ^ (p + 1) := Real.rpow_nonneg (abs_nonneg _) _
    positivity
  linarith

theorem rescaledTimeDenom_ge_cos_sq_mul {p lam R θ u : ℝ} (hp : 1 < p) (hlam : 0 < lam)
    (hR : 0 ≤ R) (hu : u ∈ Icc (0 : ℝ) (Real.pi / 2)) :
    Real.cos θ ^ 2 * Real.cos u ^ 2 ≤ rescaledTimeDenom p lam R θ u := by
  rw [rescaledTimeDenom_eq_sin_sq_add]
  have h1 : 0 ≤ Real.sin θ ^ 2 := sq_nonneg _
  have h2 : 0 ≤ 2 * R ^ (p - 1) * |Real.cos θ| ^ (p + 1) / (lam * (p + 1)) *
      (1 - Real.sin u ^ (p + 1)) := by
    have hsub := one_sub_sin_rpow_nonneg (p := p + 1) (by linarith) hu
    have hRp : 0 ≤ R ^ (p - 1) := Real.rpow_nonneg hR _
    have hcp : 0 ≤ |Real.cos θ| ^ (p + 1) := Real.rpow_nonneg (abs_nonneg _) _
    positivity
  linarith

theorem rescaledTimeDenom_pos_of_mem_Ico {p lam R θ u : ℝ} (hp : 1 < p) (hlam : 0 < lam)
    (hR : 0 ≤ R) (hθ : Real.cos θ ≠ 0 ∨ Real.sin θ ≠ 0) (hu : u ∈ Ico (0 : ℝ) (Real.pi / 2)) :
    0 < rescaledTimeDenom p lam R θ u := by
  have hu_icc : u ∈ Icc (0 : ℝ) (Real.pi / 2) := Ico_subset_Icc_self hu
  by_cases hs : Real.sin θ = 0
  · have hc : Real.cos θ ≠ 0 := by
      rcases hθ with h | h
      · exact h
      · exact absurd hs h
    have hcu : 0 < Real.cos u := Real.cos_pos_of_mem_Ioo
      ⟨by linarith [Real.pi_pos, hu.1], hu.2⟩
    exact lt_of_lt_of_le (mul_pos (sq_pos_of_ne_zero hc) (sq_pos_of_pos hcu))
      (rescaledTimeDenom_ge_cos_sq_mul hp hlam hR hu_icc)
  · exact lt_of_lt_of_le (sq_pos_of_ne_zero hs) (rescaledTimeDenom_ge_sin_sq hp hlam hR hu_icc)

theorem rescaledTimeDenom_pos_of_sin_ne_zero {p lam R θ u : ℝ} (hp : 1 < p) (hlam : 0 < lam)
    (hR : 0 ≤ R) (hθ : Real.sin θ ≠ 0) (hu : u ∈ Icc (0 : ℝ) (Real.pi / 2)) :
    0 < rescaledTimeDenom p lam R θ u :=
  lt_of_lt_of_le (sq_pos_of_ne_zero hθ) (rescaledTimeDenom_ge_sin_sq hp hlam hR hu)

theorem rescaledTime_integrand_bound {p lam R θ u : ℝ} (hp : 1 < p) (hlam : 0 < lam)
    (hR : 0 ≤ R) (hθc : 0 ≤ Real.cos θ) (hu : u ∈ Ioo (0 : ℝ) (Real.pi / 2)) :
    ‖2 * Real.cos θ * (Real.cos u / Real.sqrt (rescaledTimeDenom p lam R θ u))‖ ≤ 2 := by
  have hu_icc : u ∈ Icc (0 : ℝ) (Real.pi / 2) := Ioo_subset_Icc_self hu
  have hcu : 0 < Real.cos u := Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos, hu.1], hu.2⟩
  have hnonneg : 0 ≤
      2 * Real.cos θ * (Real.cos u / Real.sqrt (rescaledTimeDenom p lam R θ u)) := by
    positivity
  rw [Real.norm_of_nonneg hnonneg]
  by_cases hc : Real.cos θ = 0
  · simp [hc]
  · have hc_pos : 0 < Real.cos θ := lt_of_le_of_ne hθc (Ne.symm hc)
    have hden_ge := rescaledTimeDenom_ge_cos_sq_mul (p := p) (lam := lam) (R := R) (θ := θ)
      hp hlam hR hu_icc
    have hsqrt_ge : Real.cos θ * Real.cos u ≤ Real.sqrt (rescaledTimeDenom p lam R θ u) := by
      calc Real.cos θ * Real.cos u
          = Real.sqrt ((Real.cos θ * Real.cos u) ^ 2) :=
            (Real.sqrt_sq (mul_pos hc_pos hcu).le).symm
        _ = Real.sqrt (Real.cos θ ^ 2 * Real.cos u ^ 2) := by ring_nf
        _ ≤ Real.sqrt (rescaledTimeDenom p lam R θ u) := Real.sqrt_le_sqrt hden_ge
    have hsqrt_pos : 0 < Real.sqrt (rescaledTimeDenom p lam R θ u) :=
      lt_of_lt_of_le (mul_pos hc_pos hcu) hsqrt_ge
    rw [mul_div_assoc', mul_assoc, div_le_iff₀ hsqrt_pos]
    nlinarith

private lemma rescaledTime_integrand_eq_s_integrand {p lam R θ s : ℝ} (hθ : 0 < Real.cos θ) :
    2 * Real.cos θ / Real.sqrt (1 - Real.cos θ ^ 2 * s ^ 2 +
        2 * R ^ (p - 1) * |Real.cos θ| ^ (p + 1) / (lam * (p + 1)) * (1 - s ^ (p + 1))) =
      2 / Real.sqrt (1 / Real.cos θ ^ 2 - s ^ 2 +
        2 * R ^ (p - 1) * Real.cos θ ^ (p - 1) / (lam * (p + 1)) * (1 - s ^ (p + 1))) := by
  have hc2 : 0 < Real.cos θ ^ 2 := sq_pos_of_pos hθ
  have harg : 1 - Real.cos θ ^ 2 * s ^ 2 +
      2 * R ^ (p - 1) * |Real.cos θ| ^ (p + 1) / (lam * (p + 1)) * (1 - s ^ (p + 1)) =
      Real.cos θ ^ 2 * (1 / Real.cos θ ^ 2 - s ^ 2 +
        2 * R ^ (p - 1) * Real.cos θ ^ (p - 1) / (lam * (p + 1)) * (1 - s ^ (p + 1))) := by
    rw [abs_of_pos hθ]
    have hp1 : Real.cos θ ^ (p + 1) = Real.cos θ ^ 2 * Real.cos θ ^ (p - 1) := by
      rw [← Real.rpow_two (Real.cos θ), ← Real.rpow_add hθ]
      congr 1; ring
    rw [hp1]
    field_simp [hθ.ne']
  rw [harg, Real.sqrt_mul hc2.le, Real.sqrt_sq hθ.le]
  set D := Real.sqrt (1 / Real.cos θ ^ 2 - s ^ 2 +
    2 * R ^ (p - 1) * Real.cos θ ^ (p - 1) / (lam * (p + 1)) * (1 - s ^ (p + 1)))
  by_cases hden : D = 0
  · simp [hden]
  · rw [mul_comm (Real.cos θ) D, mul_div_mul_right _ _ hθ.ne']

/-- Equivalence of `rescaledTimeMap` with the unscaled algebraic integral on `[0, 1]` for
`θ ∈ [0, π/2)` (`0 < cos θ`). -/
theorem rescaledTimeMap_eq_integral_s {p lam R θ : ℝ} (hθ : 0 < Real.cos θ) :
    rescaledTimeMap p lam R θ =
      2 * ∫ s in (0 : ℝ)..1, 1 / Real.sqrt (1 / Real.cos θ ^ 2 - s ^ 2 +
        2 * R ^ (p - 1) * Real.cos θ ^ (p - 1) / (lam * (p + 1)) * (1 - s ^ (p + 1))) := by
  let g : ℝ → ℝ := fun s ↦ Real.sqrt (1 - s ^ 2) *
    (2 * Real.cos θ / Real.sqrt (1 - Real.cos θ ^ 2 * s ^ 2 +
      2 * R ^ (p - 1) * |Real.cos θ| ^ (p + 1) / (lam * (p + 1)) * (1 - s ^ (p + 1))))
  have hsub := TauCeti.integral_comp_sin_eq_integral_rpow (E := ℝ)
    (a := (0 : ℝ)) (b := Real.pi / 2)
    (by simp [abs_zero]; linarith [Real.pi_pos])
    (by rw [abs_of_pos Real.pi_div_two_pos]) g
  simp only [Real.sin_zero, Real.sin_pi_div_two] at hsub
  have hlhs : rescaledTimeMap p lam R θ = ∫ u in (0 : ℝ)..Real.pi / 2, g (Real.sin u) := by
    rw [rescaledTimeMap_def, ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr_uIoo (μ := volume) fun u hu ↦ ?_
    rw [uIoo_of_le Real.pi_div_two_pos.le] at hu
    have hcu : 0 ≤ Real.cos u := Real.cos_nonneg_of_mem_Icc
      ⟨by linarith [Real.pi_pos, hu.1], hu.2.le⟩
    dsimp only [g, rescaledTimeDenom]
    rw [← Real.cos_sq', Real.sqrt_sq hcu]
    ring
  have hrhs : (∫ s in (0 : ℝ)..1, (1 - s ^ 2) ^ (-1 / 2 : ℝ) • g s) =
      2 * ∫ s in (0 : ℝ)..1, 1 / Real.sqrt (1 / Real.cos θ ^ 2 - s ^ 2 +
        2 * R ^ (p - 1) * Real.cos θ ^ (p - 1) / (lam * (p + 1)) * (1 - s ^ (p + 1))) := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr_uIoo (μ := volume) fun s hs ↦ ?_
    rw [uIoo_of_le zero_le_one] at hs
    have hs2 : 0 < 1 - s ^ 2 := by nlinarith [hs.1, hs.2]
    rw [smul_eq_mul, neg_div, Real.rpow_neg hs2.le, ← Real.sqrt_eq_rpow]
    dsimp only [g]
    rw [← mul_assoc, inv_mul_cancel₀ (Real.sqrt_pos.mpr hs2).ne', one_mul,
      rescaledTime_integrand_eq_s_integrand hθ]
    ring
  exact hlhs.trans (hsub.trans hrhs)

/-- Equivalence of `rescaledTimeMap` with the `R^(-(p - 1)/2)`-factored algebraic integral on
`[0, 1]` for `0 < R` and `θ ∈ [0, π/2)` (`0 < cos θ`). -/
theorem rescaledTimeMap_eq_integral_s_scaled {p lam R θ : ℝ} (hR : 0 < R) (hθ : 0 < Real.cos θ) :
    rescaledTimeMap p lam R θ =
      2 * R ^ (-(p - 1) / 2) * ∫ s in (0 : ℝ)..1, 1 / Real.sqrt
        ((1 - s ^ 2 * Real.cos θ ^ 2) / (R ^ (p - 1) * Real.cos θ ^ 2) +
          2 * Real.cos θ ^ (p - 1) / (lam * (p + 1)) * (1 - s ^ (p + 1))) := by
  rw [rescaledTimeMap_eq_integral_s hθ, mul_assoc (2 : ℝ) (R ^ (-(p - 1) / 2))]
  congr 1
  rw [← intervalIntegral.integral_const_mul (r := R ^ (-(p - 1) / 2)) (f := fun s : ℝ ↦
      1 / Real.sqrt ((1 - s ^ 2 * Real.cos θ ^ 2) / (R ^ (p - 1) * Real.cos θ ^ 2) +
        2 * Real.cos θ ^ (p - 1) / (lam * (p + 1)) * (1 - s ^ (p + 1))))]
  refine intervalIntegral.integral_congr_uIoo (E := ℝ) (μ := volume) fun s _ ↦ ?_
  have hRp : 0 < R ^ (p - 1) := Real.rpow_pos_of_pos hR _
  have hRhalf : R ^ (-(p - 1) / 2) = (Real.sqrt (R ^ (p - 1)))⁻¹ := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_neg hRp.le, ← Real.rpow_mul hR.le]
    congr 1; ring
  have harg : 1 / Real.cos θ ^ 2 - s ^ 2 +
      2 * R ^ (p - 1) * Real.cos θ ^ (p - 1) / (lam * (p + 1)) * (1 - s ^ (p + 1)) =
      R ^ (p - 1) * ((1 - s ^ 2 * Real.cos θ ^ 2) / (R ^ (p - 1) * Real.cos θ ^ 2) +
        2 * Real.cos θ ^ (p - 1) / (lam * (p + 1)) * (1 - s ^ (p + 1))) := by
    have hc : Real.cos θ ≠ 0 := hθ.ne'
    field_simp [hc, hRp.ne']
  symm
  rw [hRhalf, harg, Real.sqrt_mul hRp.le]
  set D := Real.sqrt ((1 - s ^ 2 * Real.cos θ ^ 2) / (R ^ (p - 1) * Real.cos θ ^ 2) +
    2 * Real.cos θ ^ (p - 1) / (lam * (p + 1)) * (1 - s ^ (p + 1)))
  rw [one_div, one_div, mul_inv]

/-! ### 2. Continuity, Positivity, Monotonicity, and Radial Limits -/

theorem aesm_rescaledTime_integrand {p lam R θ : ℝ} (hp : 1 < p) (hlam : 0 < lam)
    (hR : 0 ≤ R) (hθ : θ ∈ Icc (0 : ℝ) (Real.pi / 2)) :
    AEStronglyMeasurable (fun u ↦
      2 * Real.cos θ * (Real.cos u / Real.sqrt (rescaledTimeDenom p lam R θ u)))
      (volume.restrict (Ι 0 (Real.pi / 2))) := by
  have hcont : ContinuousOn (fun u ↦
      2 * Real.cos θ * (Real.cos u / Real.sqrt (rescaledTimeDenom p lam R θ u)))
      (Ioo (0 : ℝ) (Real.pi / 2)) := by
    refine ContinuousOn.mul continuousOn_const
      (ContinuousOn.div Real.continuous_cos.continuousOn ?_
      fun u hu ↦ ?_)
    · refine ContinuousOn.sqrt (ContinuousOn.add (ContinuousOn.sub continuousOn_const
        (ContinuousOn.mul continuousOn_const (Real.continuous_sin.pow 2).continuousOn))
        (ContinuousOn.mul continuousOn_const (ContinuousOn.sub continuousOn_const ?_)))
      refine (Real.continuous_sin.continuousOn.rpow_const fun u hu ↦ ?_)
      right; linarith
    · have hpos : 0 < rescaledTimeDenom p lam R θ u := by
        refine rescaledTimeDenom_pos_of_mem_Ico hp hlam hR ?_ (Ioo_subset_Ico_self hu)
        by_cases h0 : θ = 0
        · left; simp [h0]
        · right; exact (Real.sin_pos_of_pos_of_lt_pi (lt_of_le_of_ne hθ.1 (Ne.symm h0))
            (hθ.2.trans_lt (by linarith [Real.pi_pos]))).ne'
      exact (Real.sqrt_pos.mpr hpos).ne'
  rw [uIoc_of_le Real.pi_div_two_pos.le, Measure.restrict_congr_set Ioo_ae_eq_Ioc.symm]
  exact hcont.aestronglyMeasurable measurableSet_Ioo

/-- Joint continuity of `(R, θ) ↦ rescaledTimeMap p lam R θ` on `[0, ∞) × [0, π/2]`
for `1 < p` and `0 < lam`. -/
theorem continuousOn_rescaledTimeMap {p lam : ℝ} (hp : 1 < p) (hlam : 0 < lam) :
    ContinuousOn (fun q : ℝ × ℝ ↦ rescaledTimeMap p lam q.1 q.2)
      (Ioi 0 ×ˢ Icc 0 (Real.pi / 2)) := by
  intro q hq
  let S : Set (ℝ × ℝ) := Ioi 0 ×ˢ Icc 0 (Real.pi / 2)
  have hF : (fun q : ℝ × ℝ ↦ rescaledTimeMap p lam q.1 q.2) =
      fun q : ℝ × ℝ ↦ ∫ u in (0 : ℝ)..Real.pi / 2,
        2 * Real.cos q.2 * (Real.cos u / Real.sqrt (rescaledTimeDenom p lam q.1 q.2 u)) := by
    ext q'
    rw [rescaledTimeMap_def, ← intervalIntegral.integral_const_mul]
  rw [hF]
  refine intervalIntegral.continuousWithinAt_of_dominated_interval (bound := fun _ ↦ (2 : ℝ)) ?_ ?_
    intervalIntegrable_const ?_
  · filter_upwards [self_mem_nhdsWithin] with q' hq'
    exact aesm_rescaledTime_integrand hp hlam hq'.1.le hq'.2
  · filter_upwards [self_mem_nhdsWithin] with q' hq'
    rw [← ae_restrict_iff' measurableSet_uIoc, uIoc_of_le Real.pi_div_two_pos.le,
      Measure.restrict_congr_set Ioo_ae_eq_Ioc.symm, ae_restrict_iff' measurableSet_Ioo]
    exact Eventually.of_forall fun u hu ↦
      rescaledTime_integrand_bound hp hlam hq'.1.le
        (Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos, hq'.2.1], hq'.2.2⟩) hu
  · rw [← ae_restrict_iff' measurableSet_uIoc, uIoc_of_le Real.pi_div_two_pos.le,
      Measure.restrict_congr_set Ioo_ae_eq_Ioc.symm, ae_restrict_iff' measurableSet_Ioo]
    refine Eventually.of_forall fun u hu ↦ ?_
    have hden_cont : ContinuousWithinAt (fun q' : ℝ × ℝ ↦ rescaledTimeDenom p lam q'.1 q'.2 u)
        S q := by
      refine ContinuousWithinAt.add (ContinuousWithinAt.sub continuousWithinAt_const ?_) ?_
      · exact ((Real.continuous_cos.comp continuous_snd).pow 2).continuousWithinAt.mul
          continuousWithinAt_const
      · refine ContinuousWithinAt.mul (ContinuousWithinAt.div ?_ continuousWithinAt_const
          (by positivity)) continuousWithinAt_const
        refine ContinuousWithinAt.mul (ContinuousWithinAt.const_mul ?_ _) ?_
        · exact (continuousAt_id.rpow_const (Or.inl hq.1.ne')).comp_continuousWithinAt
            continuous_fst.continuousWithinAt
        · exact ((Real.continuous_cos.comp continuous_snd).abs.continuousWithinAt).rpow_const
            (Or.inr (by linarith))
    have hden_pos : 0 < rescaledTimeDenom p lam q.1 q.2 u := by
      refine rescaledTimeDenom_pos_of_mem_Ico hp hlam hq.1.le ?_ (Ioo_subset_Ico_self hu)
      by_cases h0 : q.2 = 0
      · left; simp [h0]
      · right; exact (Real.sin_pos_of_pos_of_lt_pi (lt_of_le_of_ne hq.2.1 (Ne.symm h0))
          (hq.2.2.trans_lt (by linarith [Real.pi_pos]))).ne'
    refine ContinuousWithinAt.mul (continuousWithinAt_const.mul
      (Real.continuous_cos.comp continuous_snd).continuousWithinAt) ?_
    exact continuousWithinAt_const.div hden_cont.sqrt (Real.sqrt_pos.mpr hden_pos).ne'

theorem continuousOn_rescaledTimeMap_theta {p lam R : ℝ} (hp : 1 < p) (hlam : 0 < lam)
    (hR : 0 < R) :
    ContinuousOn (rescaledTimeMap p lam R) (Icc 0 (Real.pi / 2)) :=
  (continuousOn_rescaledTimeMap hp hlam).comp
    (continuous_const.prodMk continuous_id).continuousOn fun _ hθ ↦ ⟨hR, hθ⟩


theorem intervalIntegrable_rescaledTime_kernel {p lam R θ : ℝ} (hp : 1 < p) (hlam : 0 < lam)
    (hR : 0 ≤ R) (hθ : θ ∈ Icc (0 : ℝ) (Real.pi / 2)) :
    IntervalIntegrable (fun u ↦ Real.cos u / Real.sqrt (rescaledTimeDenom p lam R θ u))
      volume 0 (Real.pi / 2) := by
  have haesm : AEStronglyMeasurable
      (fun u ↦ Real.cos u / Real.sqrt (rescaledTimeDenom p lam R θ u))
      (volume.restrict (Ι 0 (Real.pi / 2))) := by
    have hcont : ContinuousOn
        (fun u ↦ Real.cos u / Real.sqrt (rescaledTimeDenom p lam R θ u))
        (Ioo (0 : ℝ) (Real.pi / 2)) := by
      refine ContinuousOn.div Real.continuous_cos.continuousOn ?_ fun u hu ↦ ?_
      · refine ContinuousOn.sqrt (ContinuousOn.add (ContinuousOn.sub continuousOn_const
          (ContinuousOn.mul continuousOn_const (Real.continuous_sin.pow 2).continuousOn))
          (ContinuousOn.mul continuousOn_const (ContinuousOn.sub continuousOn_const
            (Real.continuous_sin.continuousOn.rpow_const fun _ _ ↦ Or.inr (by linarith)))))
      · have hpos : 0 < rescaledTimeDenom p lam R θ u := by
          refine rescaledTimeDenom_pos_of_mem_Ico hp hlam hR ?_ (Ioo_subset_Ico_self hu)
          by_cases h0 : θ = 0
          · left; simp [h0]
          · right; exact (Real.sin_pos_of_pos_of_lt_pi (lt_of_le_of_ne hθ.1 (Ne.symm h0))
              (hθ.2.trans_lt (by linarith [Real.pi_pos]))).ne'
        exact (Real.sqrt_pos.mpr hpos).ne'
    rw [uIoc_of_le Real.pi_div_two_pos.le, Measure.restrict_congr_set Ioo_ae_eq_Ioc.symm]
    exact hcont.aestronglyMeasurable measurableSet_Ioo
  by_cases hc : Real.cos θ = 0
  · refine (intervalIntegrable_const (c := (1 : ℝ))).mono_fun' haesm
      (Eventually.of_forall fun u ↦ ?_)
    have hden1 : rescaledTimeDenom p lam R θ u = 1 := by
      rw [rescaledTimeDenom_def, hc]
      simp [show p + 1 ≠ 0 by linarith]
    dsimp only; rw [hden1, Real.sqrt_one, div_one, Real.norm_eq_abs]
    exact Real.abs_cos_le_one u
  · have hθc : 0 < Real.cos θ := lt_of_le_of_ne
      (Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos, hθ.1], hθ.2⟩) (Ne.symm hc)
    refine (intervalIntegrable_const (c := (Real.cos θ)⁻¹)).mono_fun' haesm ?_
    rw [uIoc_of_le Real.pi_div_two_pos.le, Measure.restrict_congr_set Ioo_ae_eq_Ioc.symm]
    refine (ae_restrict_iff' measurableSet_Ioo).mpr (Eventually.of_forall fun u hu ↦ ?_)
    dsimp only
    have hbd := rescaledTime_integrand_bound hp hlam hR hθc.le hu
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos two_pos, abs_of_pos hθc,
      ← Real.norm_eq_abs, mul_assoc] at hbd
    have hbd' : Real.cos θ * ‖Real.cos u / Real.sqrt (rescaledTimeDenom p lam R θ u)‖ ≤ 1 := by
      linarith
    simpa only [mul_one] using (le_inv_mul_iff₀ hθc).mpr hbd'

/-- Positivity of `rescaledTimeMap p lam R θ` for `1 < p`, `0 < lam`, `0 ≤ R`, and
`θ ∈ [0, π/2)`. -/
theorem rescaledTimeMap_pos {p lam R θ : ℝ} (hp : 1 < p) (hlam : 0 < lam)
    (hR : 0 ≤ R) (hθ : θ ∈ Ico (0 : ℝ) (Real.pi / 2)) :
    0 < rescaledTimeMap p lam R θ := by
  have hc_pos : 0 < Real.cos θ := Real.cos_pos_of_mem_Ioo
    ⟨by linarith [Real.pi_pos, hθ.1], hθ.2⟩
  have hθ_icc : θ ∈ Icc (0 : ℝ) (Real.pi / 2) := Ico_subset_Icc_self hθ
  have hint := intervalIntegrable_rescaledTime_kernel hp hlam hR hθ_icc
  rw [rescaledTimeMap_def]
  refine mul_pos (by positivity) ?_
  have hsplit := intervalIntegral.integral_add_adjacent_intervals (a := (0 : ℝ))
    (b := Real.pi / 4) (c := Real.pi / 2)
    (hint.mono_set (by rw [uIcc_of_le (by positivity), uIcc_of_le Real.pi_div_two_pos.le]
                       exact Icc_subset_Icc_right (by linarith [Real.pi_pos])))
    (hint.mono_set (by rw [uIcc_of_le (by linarith [Real.pi_pos]),
                           uIcc_of_le Real.pi_div_two_pos.le]
                       exact Icc_subset_Icc_left (by positivity)))
  have h1 : 0 < ∫ u in (0 : ℝ)..Real.pi / 4,
      Real.cos u / Real.sqrt (rescaledTimeDenom p lam R θ u) := by
    refine intervalIntegral.integral_pos (by positivity : (0 : ℝ) < Real.pi / 4) ?_ ?_ ?_
    · refine ContinuousOn.div Real.continuous_cos.continuousOn ?_ fun u hu ↦ ?_
      · refine ContinuousOn.sqrt (ContinuousOn.add (ContinuousOn.sub continuousOn_const
          (ContinuousOn.mul continuousOn_const (Real.continuous_sin.pow 2).continuousOn))
          (ContinuousOn.mul continuousOn_const (ContinuousOn.sub continuousOn_const
            (Real.continuous_sin.continuousOn.rpow_const fun _ _ ↦ Or.inr (by linarith)))))
      · have hpos : 0 < rescaledTimeDenom p lam R θ u :=
          rescaledTimeDenom_pos_of_mem_Ico hp hlam hR (Or.inl hc_pos.ne')
            ⟨hu.1, hu.2.trans_lt (by linarith [Real.pi_pos])⟩
        exact (Real.sqrt_pos.mpr hpos).ne'
    · intro u hu
      have hcu : 0 ≤ Real.cos u := Real.cos_nonneg_of_mem_Icc
        ⟨by linarith [Real.pi_pos, hu.1], hu.2.trans (by linarith [Real.pi_pos])⟩
      positivity
    · refine ⟨0, ⟨le_rfl, by positivity⟩, ?_⟩
      rw [Real.cos_zero]
      have hpos : 0 < rescaledTimeDenom p lam R θ 0 :=
        rescaledTimeDenom_pos_of_mem_Ico hp hlam hR (Or.inl hc_pos.ne')
          ⟨le_rfl, Real.pi_div_two_pos⟩
      positivity
  have h2 : 0 ≤ ∫ u in Real.pi / 4..Real.pi / 2,
      Real.cos u / Real.sqrt (rescaledTimeDenom p lam R θ u) := by
    refine intervalIntegral.integral_nonneg (by linarith [Real.pi_pos]) fun u hu ↦ ?_
    have hcu : 0 ≤ Real.cos u := Real.cos_nonneg_of_mem_Icc
      ⟨by linarith [Real.pi_pos, hu.1], hu.2⟩
    positivity
  linarith

private lemma rescaledTimeMap_radius_lt {p lam R₁ R₂ θ : ℝ} (hp : 1 < p) (hlam : 0 < lam)
    (hR₁ : 0 ≤ R₁) (hlt : R₁ < R₂) (hθ : θ ∈ Ico (0 : ℝ) (Real.pi / 2)) :
    rescaledTimeMap p lam R₂ θ < rescaledTimeMap p lam R₁ θ := by
  have hc_pos : 0 < Real.cos θ := Real.cos_pos_of_mem_Ioo
    ⟨by linarith [Real.pi_pos, hθ.1], hθ.2⟩
  have hθ_icc : θ ∈ Icc (0 : ℝ) (Real.pi / 2) := Ico_subset_Icc_self hθ
  have hI₁ := intervalIntegrable_rescaledTime_kernel hp hlam hR₁ hθ_icc
  have hI₂ := intervalIntegrable_rescaledTime_kernel hp hlam (hR₁.trans hlt.le) hθ_icc
  rw [rescaledTimeMap_def, rescaledTimeMap_def]
  refine mul_lt_mul_of_pos_left ?_ (by positivity)
  rw [← sub_pos, ← intervalIntegral.integral_sub hI₁ hI₂]
  have hsplit := intervalIntegral.integral_add_adjacent_intervals (a := (0 : ℝ))
    (b := Real.pi / 4) (c := Real.pi / 2)
    ((hI₁.sub hI₂).mono_set (by
      rw [uIcc_of_le (by positivity), uIcc_of_le Real.pi_div_two_pos.le]
      exact Icc_subset_Icc_right (by linarith [Real.pi_pos])))
    ((hI₁.sub hI₂).mono_set (by
      rw [uIcc_of_le (by linarith [Real.pi_pos]), uIcc_of_le Real.pi_div_two_pos.le]
      exact Icc_subset_Icc_left (by positivity)))
  have hle : ∀ u ∈ Ioc (0 : ℝ) (Real.pi / 2),
      0 ≤ Real.cos u / Real.sqrt (rescaledTimeDenom p lam R₁ θ u) -
        Real.cos u / Real.sqrt (rescaledTimeDenom p lam R₂ θ u) := by
    intro u hu
    rw [sub_nonneg]
    by_cases hu_pi : u = Real.pi / 2
    · subst hu_pi; simp
    · have hcu : 0 ≤ Real.cos u := Real.cos_nonneg_of_mem_Icc
        ⟨by linarith [Real.pi_pos, hu.1], hu.2⟩
      have hRp : R₁ ^ (p - 1) ≤ R₂ ^ (p - 1) :=
        Real.rpow_le_rpow hR₁ hlt.le (by linarith)
      have hden_le : rescaledTimeDenom p lam R₁ θ u ≤ rescaledTimeDenom p lam R₂ θ u := by
        rw [rescaledTimeDenom_def, rescaledTimeDenom_def]
        have hsub := one_sub_sin_rpow_nonneg (p := p + 1) (by linarith) (Ioc_subset_Icc_self hu)
        have hcp : 0 ≤ |Real.cos θ| ^ (p + 1) := Real.rpow_nonneg (abs_nonneg _) _
        gcongr
      have hpos1 : 0 < rescaledTimeDenom p lam R₁ θ u :=
        rescaledTimeDenom_pos_of_mem_Ico hp hlam hR₁ (Or.inl hc_pos.ne')
          ⟨hu.1.le, lt_of_le_of_ne hu.2 hu_pi⟩
      exact div_le_div_of_nonneg_left hcu (Real.sqrt_pos.mpr hpos1) (Real.sqrt_le_sqrt hden_le)
  have h1 : 0 < ∫ u in (0 : ℝ)..Real.pi / 4,
      (Real.cos u / Real.sqrt (rescaledTimeDenom p lam R₁ θ u) -
        Real.cos u / Real.sqrt (rescaledTimeDenom p lam R₂ θ u)) := by
    refine intervalIntegral.integral_pos (by positivity : (0 : ℝ) < Real.pi / 4) ?_ ?_ ?_
    · refine ContinuousOn.sub ?_ ?_
      · refine ContinuousOn.div Real.continuous_cos.continuousOn ?_ fun u hu ↦ ?_
        · refine ContinuousOn.sqrt (ContinuousOn.add (ContinuousOn.sub continuousOn_const
            (ContinuousOn.mul continuousOn_const (Real.continuous_sin.pow 2).continuousOn))
            (ContinuousOn.mul continuousOn_const (ContinuousOn.sub continuousOn_const
              (Real.continuous_sin.continuousOn.rpow_const fun _ _ ↦ Or.inr (by linarith)))))
        · exact (Real.sqrt_pos.mpr (rescaledTimeDenom_pos_of_mem_Ico hp hlam hR₁
            (Or.inl hc_pos.ne') ⟨hu.1, hu.2.trans_lt (by linarith [Real.pi_pos])⟩)).ne'
      · refine ContinuousOn.div Real.continuous_cos.continuousOn ?_ fun u hu ↦ ?_
        · refine ContinuousOn.sqrt (ContinuousOn.add (ContinuousOn.sub continuousOn_const
            (ContinuousOn.mul continuousOn_const (Real.continuous_sin.pow 2).continuousOn))
            (ContinuousOn.mul continuousOn_const (ContinuousOn.sub continuousOn_const
              (Real.continuous_sin.continuousOn.rpow_const fun _ _ ↦ Or.inr (by linarith)))))
        · exact (Real.sqrt_pos.mpr (rescaledTimeDenom_pos_of_mem_Ico hp hlam (hR₁.trans hlt.le)
            (Or.inl hc_pos.ne') ⟨hu.1, hu.2.trans_lt (by linarith [Real.pi_pos])⟩)).ne'
    · intro u hu
      exact hle u ⟨hu.1, hu.2.trans (by linarith [Real.pi_pos])⟩
    · refine ⟨0, ⟨le_rfl, by positivity⟩, ?_⟩
      rw [sub_pos, Real.cos_zero]
      have hpos1 : 0 < rescaledTimeDenom p lam R₁ θ 0 :=
        rescaledTimeDenom_pos_of_mem_Ico hp hlam hR₁ (Or.inl hc_pos.ne')
          ⟨le_rfl, Real.pi_div_two_pos⟩
      have hden_lt : rescaledTimeDenom p lam R₁ θ 0 < rescaledTimeDenom p lam R₂ θ 0 := by
        rw [rescaledTimeDenom_def, rescaledTimeDenom_def, Real.sin_zero]
        have hRp : R₁ ^ (p - 1) < R₂ ^ (p - 1) :=
          Real.rpow_lt_rpow hR₁ hlt (by linarith)
        have hcp : 0 < |Real.cos θ| ^ (p + 1) := Real.rpow_pos_of_pos (abs_pos.mpr hc_pos.ne') _
        have h0p : (0 : ℝ) ^ (p + 1) = 0 := Real.zero_rpow (by linarith)
        rw [h0p, sub_zero]
        gcongr
      exact div_lt_div_of_pos_left one_pos (Real.sqrt_pos.mpr hpos1)
        (Real.sqrt_lt_sqrt hpos1.le hden_lt)
  have h2 : 0 ≤ ∫ u in Real.pi / 4..Real.pi / 2,
      (Real.cos u / Real.sqrt (rescaledTimeDenom p lam R₁ θ u) -
        Real.cos u / Real.sqrt (rescaledTimeDenom p lam R₂ θ u)) :=
    intervalIntegral.integral_nonneg (by linarith [Real.pi_pos]) fun u hu ↦
      hle u ⟨lt_of_lt_of_le (by positivity) hu.1, hu.2⟩
  linarith

/-- Strict monotonicity (decreasing) of `R ↦ rescaledTimeMap p lam R θ` on `[0, ∞)` for
`1 < p`, `0 < lam`, and `θ ∈ [0, π/2)`. -/
theorem strictAntiOn_rescaledTimeMap_radius {p lam θ : ℝ} (hp : 1 < p) (hlam : 0 < lam)
    (hθ : θ ∈ Ico (0 : ℝ) (Real.pi / 2)) :
    StrictAntiOn (fun R ↦ rescaledTimeMap p lam R θ) (Ioi 0) :=
  fun _ hR₁ _ _ hlt ↦ rescaledTimeMap_radius_lt hp hlam hR₁.le hlt hθ

/-- Exact value of `rescaledTimeMap p lam 0 θ = π - 2θ` for `θ ∈ [0, π/2]`. -/
theorem rescaledTimeMap_zero {p lam θ : ℝ} (hp : 1 < p)
    (hθ : θ ∈ Icc (0 : ℝ) (Real.pi / 2)) :
    rescaledTimeMap p lam 0 θ = Real.pi - 2 * θ := by
  by_cases hθpi : θ = Real.pi / 2
  · subst hθpi; simp; ring
  · by_cases hθ0 : θ = 0
    · subst hθ0
      rw [rescaledTimeMap_def, Real.cos_zero, mul_one]
      have hcongr : (∫ u in (0 : ℝ)..Real.pi / 2,
          Real.cos u / Real.sqrt (rescaledTimeDenom p lam 0 0 u)) =
          ∫ _ in (0 : ℝ)..Real.pi / 2, (1 : ℝ) := by
        refine intervalIntegral.integral_congr_uIoo (μ := volume) fun u hu ↦ ?_
        rw [uIoo_of_le Real.pi_div_two_pos.le] at hu
        have hcu : 0 < Real.cos u :=
          Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos, hu.1], hu.2⟩
        have h0p : (0 : ℝ) ^ (p - 1) = 0 := Real.zero_rpow (by linarith)
        rw [rescaledTimeDenom_def, h0p]
        simp only [Real.cos_zero, one_pow, one_mul, mul_zero, zero_mul, zero_div, add_zero]
        rw [← Real.cos_sq', Real.sqrt_sq hcu.le, div_self hcu.ne']
      rw [hcongr]
      simp; ring
    · have hθ_pos : 0 < θ := lt_of_le_of_ne hθ.1 (Ne.symm hθ0)
      have hθ_lt : θ < Real.pi / 2 := lt_of_le_of_ne hθ.2 hθpi
      have hθc : 0 < Real.cos θ := Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hθ_lt⟩
      rw [rescaledTimeMap_eq_integral_s hθc]
      have h0p : (0 : ℝ) ^ (p - 1) = 0 := Real.zero_rpow (by linarith)
      simp only [h0p, mul_zero, zero_mul, zero_div, add_zero]
      have hden_pos : ∀ s ∈ Icc (0 : ℝ) 1, 0 < 1 / Real.cos θ ^ 2 - s ^ 2 := by
        intro s hs
        have hst : 0 < Real.sin θ ^ 2 := sq_pos_of_pos (Real.sin_pos_of_pos_of_lt_pi hθ_pos
          (hθ_lt.trans (by linarith [Real.pi_pos])))
        have hc2 : 0 < Real.cos θ ^ 2 := sq_pos_of_pos hθc
        have h1 : 1 - Real.cos θ ^ 2 * s ^ 2 ≥ Real.sin θ ^ 2 := by
          have hs2 : s ^ 2 ≤ 1 := by nlinarith [hs.1, hs.2]
          nlinarith [Real.sin_sq_add_cos_sq θ]
        have heq : 1 / Real.cos θ ^ 2 - s ^ 2 = (1 - Real.cos θ ^ 2 * s ^ 2) / Real.cos θ ^ 2 := by
          field_simp [hθc.ne']
        rw [heq]
        exact div_pos (lt_of_lt_of_le hst h1) hc2
      have hcont : ContinuousOn (fun s ↦ 1 / Real.sqrt (1 / Real.cos θ ^ 2 - s ^ 2)) (Icc 0 1) :=
        ContinuousOn.div continuousOn_const
          (ContinuousOn.sqrt (continuousOn_const.sub (continuousOn_id.pow 2)))
          fun s hs ↦ (Real.sqrt_pos.mpr (hden_pos s hs)).ne'
      have hderiv : ∀ s ∈ Icc (0 : ℝ) 1,
          HasDerivAt (fun x ↦ Real.arcsin (Real.cos θ * x))
            (1 / Real.sqrt (1 / Real.cos θ ^ 2 - s ^ 2)) s := by
        intro s hs
        have hc1 : Real.cos θ < 1 := by
          have hst : 0 < Real.sin θ ^ 2 := sq_pos_of_pos (Real.sin_pos_of_pos_of_lt_pi hθ_pos
            (hθ_lt.trans (by linarith [Real.pi_pos])))
          nlinarith [Real.sin_sq_add_cos_sq θ, hθc]
        have hs_lt : Real.cos θ * s < 1 := by nlinarith [hs.1, hs.2, hθc]
        have hs_gt : -1 < Real.cos θ * s := by
          have : 0 ≤ Real.cos θ * s := mul_nonneg hθc.le hs.1
          linarith
        have hcomp := (Real.hasDerivAt_arcsin (by linarith) hs_lt.ne).comp s
          ((hasDerivAt_id s).const_mul (Real.cos θ))
        refine hcomp.congr_deriv ?_
        have hsqrt : Real.sqrt (1 - (Real.cos θ * s) ^ 2) =
            Real.cos θ * Real.sqrt (1 / Real.cos θ ^ 2 - s ^ 2) := by
          have hsq : Real.cos θ ^ 2 * (1 / Real.cos θ ^ 2 - s ^ 2) = 1 - (Real.cos θ * s) ^ 2 := by
            field_simp [hθc.ne']
          rw [← hsq, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hθc.le]
        rw [mul_one, hsqrt]
        simp only [one_div, mul_inv]
        rw [mul_comm (Real.cos θ)⁻¹, mul_assoc, inv_mul_cancel₀ hθc.ne', mul_one]
      have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun s hs ↦ hderiv s (by simpa [uIcc_of_le zero_le_one] using hs))
        (hcont.intervalIntegrable_of_Icc zero_le_one)
      rw [hftc, mul_one, mul_zero, Real.arcsin_zero, sub_zero,
        Real.arcsin_eq_pi_div_two_sub_arccos,
        Real.arccos_cos hθ.1 (hθ.2.trans (by linarith [Real.pi_pos]))]
      ring

/-- Sharp upper bound `rescaledTimeMap p lam R θ < π - 2θ` for `1 < p`, `0 < lam`, `0 < R`,
and `θ ∈ [0, π/2)`. -/
theorem rescaledTimeMap_lt_pi_sub_two_mul {p lam R θ : ℝ} (hp : 1 < p) (hlam : 0 < lam)
    (hR : 0 < R) (hθ : θ ∈ Ico (0 : ℝ) (Real.pi / 2)) :
    rescaledTimeMap p lam R θ < Real.pi - 2 * θ := by
  rw [← rescaledTimeMap_zero (lam := lam) hp (Ico_subset_Icc_self hθ)]
  exact rescaledTimeMap_radius_lt hp hlam le_rfl hR hθ

/-- Pointwise limit `lim_{R → ∞} rescaledTimeMap p lam R θ = 0` for `1 < p`, `0 < lam`, and
`θ ∈ [0, π/2]`. -/
theorem tendsto_rescaledTimeMap_atTop {p lam θ : ℝ} (hp : 1 < p) (hlam : 0 < lam)
    (hθ : θ ∈ Icc (0 : ℝ) (Real.pi / 2)) :
    Tendsto (fun R ↦ rescaledTimeMap p lam R θ) atTop (𝓝 0) := by
  by_cases hc : Real.cos θ = 0
  · simp [hc]
  · have hθc : 0 < Real.cos θ := lt_of_le_of_ne
      (Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos, hθ.1], hθ.2⟩) (Ne.symm hc)
    have hF : (fun R ↦ rescaledTimeMap p lam R θ) =
        fun R ↦ ∫ u in (0 : ℝ)..Real.pi / 2,
          2 * Real.cos θ * (Real.cos u / Real.sqrt (rescaledTimeDenom p lam R θ u)) := by
      ext R
      rw [rescaledTimeMap_def, ← intervalIntegral.integral_const_mul]
    rw [hF]
    have hzero : (0 : ℝ) = ∫ _ in (0 : ℝ)..Real.pi / 2, (0 : ℝ) := by simp
    conv_rhs => rw [hzero]
    refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence (F := fun R u ↦
      2 * Real.cos θ * (Real.cos u / Real.sqrt (rescaledTimeDenom p lam R θ u)))
      (f := fun _ ↦ (0 : ℝ))
      (l := atTop) (μ := volume) (fun _ ↦ (2 : ℝ)) ?_ ?_ intervalIntegrable_const ?_
    · filter_upwards [eventually_ge_atTop (1 : ℝ)] with R hR
      exact aesm_rescaledTime_integrand hp hlam (by linarith) hθ
    · filter_upwards [eventually_ge_atTop (1 : ℝ)] with R hR
      rw [← ae_restrict_iff' measurableSet_uIoc, uIoc_of_le Real.pi_div_two_pos.le,
        Measure.restrict_congr_set Ioo_ae_eq_Ioc.symm, ae_restrict_iff' measurableSet_Ioo]
      exact Eventually.of_forall fun u hu ↦
        rescaledTime_integrand_bound hp hlam (by linarith) hθc.le hu
    · rw [← ae_restrict_iff' measurableSet_uIoc, uIoc_of_le Real.pi_div_two_pos.le,
        Measure.restrict_congr_set Ioo_ae_eq_Ioc.symm, ae_restrict_iff' measurableSet_Ioo]
      refine Eventually.of_forall fun u hu ↦ ?_
      have hsub : 0 < 1 - Real.sin u ^ (p + 1) := by
        have hs0 : 0 ≤ Real.sin u := sin_nonneg_of_mem_Icc (Ioo_subset_Icc_self hu)
        have hs1 : Real.sin u < 1 := by
          have hcu : 0 < Real.cos u :=
            Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos, hu.1], hu.2⟩
          nlinarith [Real.sin_sq_add_cos_sq u]
        have hpow : Real.sin u ^ (p + 1) < 1 := Real.rpow_lt_one hs0 hs1 (by linarith)
        linarith
      have hden_top : Tendsto (fun R ↦ rescaledTimeDenom p lam R θ u) atTop atTop := by
        simp only [rescaledTimeDenom_def]
        refine tendsto_const_nhds.add_atTop ?_
        have hRp : Tendsto (fun R : ℝ ↦ R ^ (p - 1)) atTop atTop :=
          tendsto_rpow_atTop (by linarith)
        have hcoeff : 0 < 2 * |Real.cos θ| ^ (p + 1) / (lam * (p + 1)) *
            (1 - Real.sin u ^ (p + 1)) := by
          have hcp : 0 < |Real.cos θ| ^ (p + 1) := Real.rpow_pos_of_pos (abs_pos.mpr hθc.ne') _
          positivity
        have heq : (fun R : ℝ ↦ 2 * R ^ (p - 1) * |Real.cos θ| ^ (p + 1) / (lam * (p + 1)) *
            (1 - Real.sin u ^ (p + 1))) =
            fun R : ℝ ↦ R ^ (p - 1) * (2 * |Real.cos θ| ^ (p + 1) / (lam * (p + 1)) *
              (1 - Real.sin u ^ (p + 1))) := by
          ext R; ring
        rw [heq]
        exact hRp.atTop_mul_const hcoeff
      have hsqrt_top : Tendsto (fun R ↦ Real.sqrt (rescaledTimeDenom p lam R θ u)) atTop
          atTop := by
        simp_rw [Real.sqrt_eq_rpow]
        exact (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 2)).comp hden_top
      have hdiv_zero : Tendsto (fun R ↦ Real.cos u / Real.sqrt (rescaledTimeDenom p lam R θ u))
          atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop hsqrt_top
      simpa using tendsto_const_nhds.mul hdiv_zero

/-- Pointwise limit `lim_{R → 0⁺} rescaledTimeMap p lam R θ = π - 2θ` for `1 < p`, `0 < lam`,
and `θ ∈ [0, π/2]`. -/
theorem tendsto_rescaledTimeMap_zero_right {p lam θ : ℝ} (hp : 1 < p) (hlam : 0 < lam)
    (hθ : θ ∈ Icc (0 : ℝ) (Real.pi / 2)) :
    Tendsto (fun R ↦ rescaledTimeMap p lam R θ) (𝓝[>] 0) (𝓝 (Real.pi - 2 * θ)) := by
  rw [← rescaledTimeMap_zero (lam := lam) hp hθ]
  have hF : (fun R ↦ rescaledTimeMap p lam R θ) =
      fun R ↦ ∫ u in (0 : ℝ)..Real.pi / 2,
        2 * Real.cos θ * (Real.cos u / Real.sqrt (rescaledTimeDenom p lam R θ u)) := by
    ext R
    rw [rescaledTimeMap_def, ← intervalIntegral.integral_const_mul]
  rw [hF, rescaledTimeMap_def, ← intervalIntegral.integral_const_mul]
  refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence (F := fun R u ↦
      2 * Real.cos θ * (Real.cos u / Real.sqrt (rescaledTimeDenom p lam R θ u)))
    (f := fun u ↦ 2 * Real.cos θ * (Real.cos u / Real.sqrt (rescaledTimeDenom p lam 0 θ u)))
    (l := 𝓝[>] (0 : ℝ)) (μ := volume) (fun _ ↦ (2 : ℝ)) ?_ ?_ intervalIntegrable_const ?_
  · filter_upwards [self_mem_nhdsWithin] with R hR
    exact aesm_rescaledTime_integrand hp hlam hR.le hθ
  · filter_upwards [self_mem_nhdsWithin] with R hR
    rw [← ae_restrict_iff' measurableSet_uIoc, uIoc_of_le Real.pi_div_two_pos.le,
      Measure.restrict_congr_set Ioo_ae_eq_Ioc.symm, ae_restrict_iff' measurableSet_Ioo]
    exact Eventually.of_forall fun u hu ↦
      rescaledTime_integrand_bound hp hlam hR.le
        (Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos, hθ.1], hθ.2⟩) hu
  · rw [← ae_restrict_iff' measurableSet_uIoc, uIoc_of_le Real.pi_div_two_pos.le,
      Measure.restrict_congr_set Ioo_ae_eq_Ioc.symm, ae_restrict_iff' measurableSet_Ioo]
    refine Eventually.of_forall fun u hu ↦ ?_
    have hden_cont : ContinuousWithinAt (fun R ↦ rescaledTimeDenom p lam R θ u) (Ioi 0) 0 := by
      simp only [rescaledTimeDenom_def]
      refine ContinuousWithinAt.add continuousWithinAt_const ?_
      refine ContinuousWithinAt.mul (ContinuousWithinAt.div ?_ continuousWithinAt_const
        (by positivity)) continuousWithinAt_const
      refine ContinuousWithinAt.mul (ContinuousWithinAt.const_mul ?_ _) continuousWithinAt_const
      exact (continuous_id.rpow_const fun _ ↦ Or.inr (by linarith)).continuousWithinAt
    have hden_pos : 0 < rescaledTimeDenom p lam 0 θ u := by
      refine rescaledTimeDenom_pos_of_mem_Ico hp hlam le_rfl ?_ (Ioo_subset_Ico_self hu)
      by_cases h0 : θ = 0
      · left; simp [h0]
      · right; exact (Real.sin_pos_of_pos_of_lt_pi (lt_of_le_of_ne hθ.1 (Ne.symm h0))
          (hθ.2.trans_lt (by linarith [Real.pi_pos]))).ne'
    exact ContinuousWithinAt.mul continuousWithinAt_const
      (continuousWithinAt_const.div hden_cont.sqrt (Real.sqrt_pos.mpr hden_pos).ne')



end Papers.arxiv_2505_00431
