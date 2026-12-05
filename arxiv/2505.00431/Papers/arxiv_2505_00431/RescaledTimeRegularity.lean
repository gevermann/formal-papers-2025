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

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Papers.arxiv_2505_00431.RescaledTimeMap

import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Sqrt
import TauCeti.Analysis.Calculus.ParametricIntegral.Basic
import TauCeti.Analysis.Complex.CauchyIntegralPolydisc
import TauCeti.Analysis.SpecialFunctions.Integrals.Trigonometric.Basic

/-!
# Smoothness, Analyticity, and Derivatives of `rescaledTimeMap` (`LGMHZ_25`, Lemma `\ref{le5.1}`)

Proves the regularity and differentiation claims of Lemma `\ref{le5.1}` in Section 5 of
`LGMHZ_25.tex`: the corrected $\theta$-derivative formula `(5.11)` on $(0, \pi/2)$
(`hasDerivAt_rescaledTimeMap_theta`), the boundary derivative `-2` at
$\theta = \pi/2$ (`hasDerivAt_rescaledTimeMap_pi_div_two`), joint $C^\infty$
smoothness on $(0, \infty) \times (0, \pi/2)$ (`contDiffOn_rescaledTimeMap`),
real-analyticity in $\theta$ on $(0, \pi/2)$
(`analyticOnNhd_rescaledTimeMap_theta`), and joint continuity of the nonsingular
$\theta$-derivative on $(0, \infty) \times (0, \pi/2]$.

## Main declarations

* `rescaledTimeMapDerivTheta`, `rescaledTimeMapDerivThetaTrig`:
  exact $\theta$-derivative on $(0, \pi/2)$ and its nonsingular trigonometric extension to
  $(0, \pi/2]$.
* `hasDerivAt_rescaledTimeMap_theta`,
  `hasDerivAt_rescaledTimeMap_pi_div_two`,
  `continuousOn_rescaledTimeMapDerivThetaTrig`.
* `contDiffOn_rescaledTimeMap`,
  `analyticOnNhd_rescaledTimeMap_theta`,
  `rescaledTimeMap_deriv_lt_source_eq_511`.

## Source correspondence

- `LGMHZ_25.tex`:
  - Lemma `\ref{le5.1}` (ii)–(iii) and eq. `(5.11)`.

## Formalization Notes

* Equation `(5.11)` in `LGMHZ_25.tex` prints an extraneous factor `2` on
  `(p - 1) * R ^ (p - 1) * cos θ ^ (p + 1) / (lam * (p + 1))`. The exact derivative is
  `rescaledTimeMapDerivTheta` without that factor of `2`, and
  `rescaledTimeMap_deriv_lt_source_eq_511` proves `deriv (rescaledTimeMap p lam R) θ` is strictly
  smaller than the printed `(5.11)` expression for all `1 < p`, `0 < lam`, `0 < R`, and
  `θ ∈ (0, π / 2)`.
-/

@[expose] public section

open Filter MeasureTheory Set Topology
open scoped Interval Real

namespace Papers.arxiv_2505_00431

/-- Explicit algebraic integral representation of the `θ`-derivative
`∂_θ (rescaledTimeMap p lam R θ)` on `(0, π/2)`. -/
noncomputable def rescaledTimeMapDerivTheta (p lam R θ : ℝ) : ℝ :=
  2 * Real.sin θ * ∫ s in (0 : ℝ)..1,
    ((p - 1) * R ^ (p - 1) * Real.cos θ ^ (p + 1) / (lam * (p + 1)) * (1 - s ^ (p + 1)) - 1) /
      (1 - Real.cos θ ^ 2 * s ^ 2 +
        2 * R ^ (p - 1) * Real.cos θ ^ (p + 1) / (lam * (p + 1)) * (1 - s ^ (p + 1))) ^
        (3 / 2 : ℝ)

theorem rescaledTimeMapDerivTheta_def (p lam R θ : ℝ) :
    rescaledTimeMapDerivTheta p lam R θ =
      2 * Real.sin θ * ∫ s in (0 : ℝ)..1,
        ((p - 1) * R ^ (p - 1) * Real.cos θ ^ (p + 1) / (lam * (p + 1)) * (1 - s ^ (p + 1)) - 1) /
          (1 - Real.cos θ ^ 2 * s ^ 2 +
            2 * R ^ (p - 1) * Real.cos θ ^ (p + 1) / (lam * (p + 1)) * (1 - s ^ (p + 1))) ^
            (3 / 2 : ℝ) :=
  rfl

/-- Nonsingular trigonometric representation of `∂_θ φ(R, θ)` on `(0, π/2]`, matching
`rescaledTimeMapDerivTheta` on `(0, π/2)` and evaluating to `-2` at `θ = π/2`. -/
noncomputable def rescaledTimeMapDerivThetaTrig (p lam R θ : ℝ) : ℝ :=
  2 * Real.sin θ * ∫ u in (0 : ℝ)..Real.pi / 2,
    Real.cos u *
      ((p - 1) * R ^ (p - 1) * |Real.cos θ| ^ (p + 1) / (lam * (p + 1)) *
        (1 - Real.sin u ^ (p + 1)) - 1) /
      (rescaledTimeDenom p lam R θ u) ^ (3 / 2 : ℝ)

theorem rescaledTimeMapDerivThetaTrig_def (p lam R θ : ℝ) :
    rescaledTimeMapDerivThetaTrig p lam R θ =
      2 * Real.sin θ * ∫ u in (0 : ℝ)..Real.pi / 2,
        Real.cos u *
          ((p - 1) * R ^ (p - 1) * |Real.cos θ| ^ (p + 1) / (lam * (p + 1)) *
            (1 - Real.sin u ^ (p + 1)) - 1) /
          (rescaledTimeDenom p lam R θ u) ^ (3 / 2 : ℝ) :=
  rfl

theorem rescaledTimeMapDerivThetaTrig_pi_div_two {p : ℝ} (hp : 1 < p) (lam R : ℝ) :
    rescaledTimeMapDerivThetaTrig p lam R (Real.pi / 2) = -2 := by
  rw [rescaledTimeMapDerivThetaTrig_def, Real.sin_pi_div_two, mul_one]
  have hp1 : p + 1 ≠ 0 := by linarith
  have hcongr : (∫ u in (0 : ℝ)..Real.pi / 2,
      Real.cos u *
        ((p - 1) * R ^ (p - 1) * |Real.cos (Real.pi / 2)| ^ (p + 1) / (lam * (p + 1)) *
          (1 - Real.sin u ^ (p + 1)) - 1) /
        (rescaledTimeDenom p lam R (Real.pi / 2) u) ^ (3 / 2 : ℝ)) =
      ∫ u in (0 : ℝ)..Real.pi / 2, -Real.cos u := by
    refine intervalIntegral.integral_congr_uIoo (μ := volume) fun u _ ↦ ?_
    have h0p : |(0 : ℝ)| ^ (p + 1) = 0 := by rw [abs_zero, Real.zero_rpow hp1]
    have hden1 : rescaledTimeDenom p lam R (Real.pi / 2) u = 1 := by
      rw [rescaledTimeDenom_def, Real.cos_pi_div_two, h0p]
      norm_num
    rw [Real.cos_pi_div_two, h0p, hden1]
    norm_num
  rw [hcongr, intervalIntegral.integral_neg, integral_cos, Real.sin_pi_div_two, Real.sin_zero]
  ring

theorem rescaledTimeMapDerivThetaTrig_eq_rescaledTimeMapDerivTheta {p lam R θ : ℝ}
    (hθ : θ ∈ Ioo (0 : ℝ) (Real.pi / 2)) :
    rescaledTimeMapDerivThetaTrig p lam R θ = rescaledTimeMapDerivTheta p lam R θ := by
  have hθc : 0 < Real.cos θ := Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos, hθ.1], hθ.2⟩
  let g : ℝ → ℝ := fun s ↦ Real.sqrt (1 - s ^ 2) *
    (((p - 1) * R ^ (p - 1) * |Real.cos θ| ^ (p + 1) / (lam * (p + 1)) * (1 - s ^ (p + 1)) - 1) /
      (1 - Real.cos θ ^ 2 * s ^ 2 +
        2 * R ^ (p - 1) * |Real.cos θ| ^ (p + 1) / (lam * (p + 1)) * (1 - s ^ (p + 1))) ^
          (3 / 2 : ℝ))
  have hsub := TauCeti.integral_comp_sin_eq_integral_rpow (E := ℝ)
    (a := (0 : ℝ)) (b := Real.pi / 2)
    (by simp [abs_zero]; linarith [Real.pi_pos])
    (by rw [abs_of_pos Real.pi_div_two_pos]) g
  simp only [Real.sin_zero, Real.sin_pi_div_two] at hsub
  rw [rescaledTimeMapDerivThetaTrig_def, rescaledTimeMapDerivTheta_def]
  congr 1
  have hlhs : (∫ u in (0 : ℝ)..Real.pi / 2,
      Real.cos u *
        ((p - 1) * R ^ (p - 1) * |Real.cos θ| ^ (p + 1) / (lam * (p + 1)) *
          (1 - Real.sin u ^ (p + 1)) - 1) /
        (rescaledTimeDenom p lam R θ u) ^ (3 / 2 : ℝ)) =
      ∫ u in (0 : ℝ)..Real.pi / 2, g (Real.sin u) := by
    refine intervalIntegral.integral_congr_uIoo (μ := volume) fun u hu ↦ ?_
    rw [uIoo_of_le Real.pi_div_two_pos.le] at hu
    have hcu : 0 ≤ Real.cos u := Real.cos_nonneg_of_mem_Icc
      ⟨by linarith [Real.pi_pos, hu.1], hu.2.le⟩
    dsimp only [g]; rw [rescaledTimeDenom_def]
    rw [← Real.cos_sq', Real.sqrt_sq hcu, mul_div_assoc]
  have hrhs : (∫ s in (0 : ℝ)..1, (1 - s ^ 2) ^ (-1 / 2 : ℝ) • g s) =
      ∫ s in (0 : ℝ)..1,
        ((p - 1) * R ^ (p - 1) * Real.cos θ ^ (p + 1) / (lam * (p + 1)) * (1 - s ^ (p + 1)) - 1) /
          (1 - Real.cos θ ^ 2 * s ^ 2 +
            2 * R ^ (p - 1) * Real.cos θ ^ (p + 1) / (lam * (p + 1)) * (1 - s ^ (p + 1))) ^
            (3 / 2 : ℝ) := by
    refine intervalIntegral.integral_congr_uIoo (μ := volume) fun s hs ↦ ?_
    rw [uIoo_of_le zero_le_one] at hs
    have hs2 : 0 < 1 - s ^ 2 := by nlinarith [hs.1, hs.2]
    rw [smul_eq_mul, neg_div, Real.rpow_neg hs2.le, ← Real.sqrt_eq_rpow]
    dsimp only [g]
    rw [← mul_assoc, inv_mul_cancel₀ (Real.sqrt_pos.mpr hs2).ne', one_mul, abs_of_pos hθc]
  exact hlhs.trans (hsub.trans hrhs)

private lemma rescaledTimeDenom_hasDerivAt_theta {p lam R θ u : ℝ} (hp : 1 < p)
    (hθc : 0 < Real.cos θ) :
    HasDerivAt (fun t ↦ rescaledTimeDenom p lam R t u)
      (2 * Real.cos θ * Real.sin θ * Real.sin u ^ 2 -
        2 * R ^ (p - 1) * Real.cos θ ^ p * Real.sin θ / lam * (1 - Real.sin u ^ (p + 1))) θ := by
  have hc_pos : ∀ᶠ t in 𝓝 θ, 0 < Real.cos t :=
    Real.continuous_cos.continuousAt.eventually (lt_mem_nhds hθc)
  have hpow : HasDerivAt (fun t ↦ |Real.cos t| ^ (p + 1))
      (-(p + 1) * Real.cos θ ^ p * Real.sin θ) θ := by
    have h_eq : (fun t ↦ |Real.cos t| ^ (p + 1)) =ᶠ[𝓝 θ] fun t ↦ Real.cos t ^ (p + 1) := by
      filter_upwards [hc_pos] with t ht
      rw [abs_of_pos ht]
    refine HasDerivAt.congr_of_eventuallyEq ?_ h_eq
    have hd := HasDerivAt.rpow_const (p := p + 1) (Real.hasDerivAt_cos θ) (Or.inl hθc.ne')
    refine hd.congr_deriv ?_
    have : p + 1 - 1 = p := by ring
    rw [this]
    ring
  have hcos2 : HasDerivAt (fun t ↦ 1 - Real.cos t ^ 2 * Real.sin u ^ 2)
      (2 * Real.cos θ * Real.sin θ * Real.sin u ^ 2) θ := by
    have hd := (((Real.hasDerivAt_cos θ).pow 2).mul_const (Real.sin u ^ 2)).const_sub 1
    refine hd.congr_deriv ?_
    ring
  have hterm2 := ((hpow.const_mul (2 * R ^ (p - 1))).div_const (lam * (p + 1))).mul_const
    (1 - Real.sin u ^ (p + 1))
  have hsum := hcos2.add hterm2
  refine hsum.congr_deriv ?_
  have hp1 : p + 1 ≠ 0 := by linarith
  field_simp [hp1]
  ring

private lemma rescaledTimeIntegrand_hasDerivAt_theta {p lam R θ u : ℝ} (hp : 1 < p)
    (hlam : 0 < lam)
    (hR : 0 ≤ R) (hθc : 0 < Real.cos θ) (hθs : Real.sin θ ≠ 0)
    (hu : u ∈ Icc (0 : ℝ) (Real.pi / 2)) :
    HasDerivAt
      (fun t ↦ 2 * Real.cos t * (Real.cos u / Real.sqrt (rescaledTimeDenom p lam R t u)))
      (2 * Real.sin θ * (Real.cos u *
        ((p - 1) * R ^ (p - 1) * |Real.cos θ| ^ (p + 1) / (lam * (p + 1)) *
          (1 - Real.sin u ^ (p + 1)) - 1) /
        (rescaledTimeDenom p lam R θ u) ^ (3 / 2 : ℝ))) θ := by
  have hden_pos : 0 < rescaledTimeDenom p lam R θ u :=
    rescaledTimeDenom_pos_of_sin_ne_zero hp hlam hR hθs hu
  have hden_deriv := rescaledTimeDenom_hasDerivAt_theta (lam := lam) (R := R) (u := u) hp hθc
  have hsqrt_deriv := hden_deriv.sqrt hden_pos.ne'
  have hdiv_deriv := (hasDerivAt_const θ (Real.cos u)).div hsqrt_deriv
    (Real.sqrt_pos.mpr hden_pos).ne'
  have hmul_deriv := ((Real.hasDerivAt_cos θ).const_mul 2).mul hdiv_deriv
  refine hmul_deriv.congr_deriv ?_
  have hS_pos : 0 < Real.sqrt (rescaledTimeDenom p lam R θ u) := Real.sqrt_pos.mpr hden_pos
  have hS_sq : Real.sqrt (rescaledTimeDenom p lam R θ u) ^ 2 = rescaledTimeDenom p lam R θ u :=
    Real.sq_sqrt hden_pos.le
  have hD_32 : (rescaledTimeDenom p lam R θ u) ^ (3 / 2 : ℝ) =
      rescaledTimeDenom p lam R θ u * Real.sqrt (rescaledTimeDenom p lam R θ u) := by
    have h32 : (3 / 2 : ℝ) = 1 + 1 / 2 := by norm_num
    rw [h32, Real.rpow_add hden_pos, Real.rpow_one, ← Real.sqrt_eq_rpow]
  have hcos_p1 : Real.cos θ * Real.cos θ ^ p = Real.cos θ ^ (p + 1) := by
    conv_lhs => arg 1; rw [← Real.rpow_one (Real.cos θ)]
    rw [← Real.rpow_add hθc, add_comm]
  have hp1 : p + 1 ≠ 0 := by linarith
  rw [hD_32, abs_of_pos hθc]
  simp only [Pi.div_apply, zero_mul, zero_sub, neg_div]
  rw [hS_sq]
  field_simp [hS_pos.ne', hden_pos.ne', hlam.ne', hp1]
  rw [rescaledTimeDenom_def, abs_of_pos hθc]
  field_simp [hlam.ne', hp1]
  rw [← hcos_p1]
  ring

private lemma continuous_rescaledTime_deriv_integrand {p lam R : ℝ} (hp : 1 < p) :
    Continuous (fun q : ℝ × ℝ ↦
      2 * Real.sin q.1 * (Real.cos q.2 *
        ((p - 1) * R ^ (p - 1) * |Real.cos q.1| ^ (p + 1) / (lam * (p + 1)) *
          (1 - Real.sin q.2 ^ (p + 1)) - 1))) := by
  refine (continuous_const.mul (Real.continuous_sin.comp continuous_fst)).mul ?_
  refine (Real.continuous_cos.comp continuous_snd).mul ?_
  refine Continuous.sub ?_ continuous_const
  refine Continuous.mul (Continuous.div_const (Continuous.mul continuous_const ?_) _)
    (Continuous.sub continuous_const ?_)
  · exact ((Real.continuous_cos.comp continuous_fst).abs).rpow_const fun _ ↦ Or.inr (by linarith)
  · exact (Real.continuous_sin.comp continuous_snd).rpow_const fun _ ↦ Or.inr (by linarith)

private lemma continuous_rescaledTimeDenom {p lam R : ℝ} (hp : 1 < p) :
    Continuous (fun q : ℝ × ℝ ↦ rescaledTimeDenom p lam R q.1 q.2) := by
  simp only [rescaledTimeDenom_def]
  refine Continuous.add (Continuous.sub continuous_const ?_) ?_
  · exact ((Real.continuous_cos.comp continuous_fst).pow 2).mul
      ((Real.continuous_sin.comp continuous_snd).pow 2)
  · refine Continuous.mul (Continuous.div_const (Continuous.mul continuous_const ?_) _)
      (Continuous.sub continuous_const ?_)
    · exact ((Real.continuous_cos.comp continuous_fst).abs).rpow_const fun _ ↦ Or.inr (by linarith)
    · exact (Real.continuous_sin.comp continuous_snd).rpow_const fun _ ↦ Or.inr (by linarith)

private lemma continuousOn_rescaledTime_deriv_integrand {p lam R a b : ℝ} (hp : 1 < p)
    (hlam : 0 < lam) (hR : 0 ≤ R) (ha : 0 < a) (hb : b < Real.pi / 2) :
    ContinuousOn (fun q : ℝ × ℝ ↦
      2 * Real.sin q.1 * (Real.cos q.2 *
        ((p - 1) * R ^ (p - 1) * |Real.cos q.1| ^ (p + 1) / (lam * (p + 1)) *
          (1 - Real.sin q.2 ^ (p + 1)) - 1) /
        (rescaledTimeDenom p lam R q.1 q.2) ^ (3 / 2 : ℝ)))
      (Icc a b ×ˢ Icc (0 : ℝ) (Real.pi / 2)) := by
  have hden_pos : ∀ q ∈ Icc a b ×ˢ Icc (0 : ℝ) (Real.pi / 2),
      0 < rescaledTimeDenom p lam R q.1 q.2 := fun q hq ↦
    rescaledTimeDenom_pos_of_sin_ne_zero hp hlam hR
      (Real.sin_pos_of_pos_of_lt_pi (lt_of_lt_of_le ha hq.1.1)
        ((hq.1.2.trans hb.le).trans_lt (by linarith [Real.pi_pos]))).ne' hq.2
  have hmul : ContinuousOn (fun q : ℝ × ℝ ↦
      (2 * Real.sin q.1 * (Real.cos q.2 *
        ((p - 1) * R ^ (p - 1) * |Real.cos q.1| ^ (p + 1) / (lam * (p + 1)) *
          (1 - Real.sin q.2 ^ (p + 1)) - 1))) /
        (rescaledTimeDenom p lam R q.1 q.2) ^ (3 / 2 : ℝ))
      (Icc a b ×ˢ Icc (0 : ℝ) (Real.pi / 2)) :=
    (continuous_rescaledTime_deriv_integrand hp).continuousOn.div
      ((continuous_rescaledTimeDenom hp).continuousOn.rpow_const fun q hq ↦
        Or.inl (hden_pos q hq).ne')
      fun q hq ↦ (Real.rpow_pos_of_pos (hden_pos q hq) _).ne'
  refine hmul.congr fun q _ ↦ ?_
  ring

private lemma intervalIntegrable_rescaledTimeMap {p lam R θ : ℝ} (hp : 1 < p) (hlam : 0 < lam)
    (hR : 0 ≤ R) (hθ : θ ∈ Icc (0 : ℝ) (Real.pi / 2)) :
    IntervalIntegrable (fun u ↦
      2 * Real.cos θ * (Real.cos u / Real.sqrt (rescaledTimeDenom p lam R θ u)))
      volume 0 (Real.pi / 2) :=
  (intervalIntegrable_rescaledTime_kernel hp hlam hR hθ).const_mul _

/-- Exact `θ`-derivative of `rescaledTimeMap p lam R` on `(0, π/2)` for `1 < p`, `0 < lam`,
and `0 ≤ R`. -/
private noncomputable def rescaledTimeIntegrand (p lam R t u : ℝ) : ℝ :=
  2 * Real.cos t * (Real.cos u / Real.sqrt (rescaledTimeDenom p lam R t u))

private noncomputable def rescaledTimeDerivIntegrand (p lam R t u : ℝ) : ℝ :=
  2 * Real.sin t * (Real.cos u *
    ((p - 1) * R ^ (p - 1) * |Real.cos t| ^ (p + 1) / (lam * (p + 1)) *
      (1 - Real.sin u ^ (p + 1)) - 1) /
    (rescaledTimeDenom p lam R t u) ^ (3 / 2 : ℝ))

theorem hasDerivAt_rescaledTimeMap_theta {p lam R θ : ℝ} (hp : 1 < p) (hlam : 0 < lam)
    (hR : 0 ≤ R) (hθ : θ ∈ Ioo (0 : ℝ) (Real.pi / 2)) :
    HasDerivAt (rescaledTimeMap p lam R) (rescaledTimeMapDerivTheta p lam R θ) θ := by
  have ha : 0 < θ / 2 := by linarith [hθ.1]
  have haθ : θ / 2 < θ := by linarith [hθ.1]
  have hθb : θ < (θ + Real.pi / 2) / 2 := by linarith [hθ.2]
  have hb : (θ + Real.pi / 2) / 2 < Real.pi / 2 := by linarith [hθ.2]
  have hF_eq : rescaledTimeMap p lam R =
      fun t ↦ ∫ u in (0 : ℝ)..Real.pi / 2, rescaledTimeIntegrand p lam R t u := by
    ext t
    rw [rescaledTimeMap_def, ← intervalIntegral.integral_const_mul]
    rfl
  have hF'_eq : rescaledTimeMapDerivThetaTrig p lam R θ =
      ∫ u in (0 : ℝ)..Real.pi / 2, rescaledTimeDerivIntegrand p lam R θ u := by
    rw [rescaledTimeMapDerivThetaTrig_def, ← intervalIntegral.integral_const_mul]
    rfl
  rw [hF_eq, ← rescaledTimeMapDerivThetaTrig_eq_rescaledTimeMapDerivTheta hθ, hF'_eq]
  have hs_mem : Ioo (θ / 2) ((θ + Real.pi / 2) / 2) ∈ 𝓝 θ := Ioo_mem_nhds haθ hθb
  have hcont_F' : ContinuousOn (fun q : ℝ × ℝ ↦ rescaledTimeDerivIntegrand p lam R q.1 q.2)
      (Icc (θ / 2) ((θ + Real.pi / 2) / 2) ×ˢ Icc (0 : ℝ) (Real.pi / 2)) :=
    continuousOn_rescaledTime_deriv_integrand (lam := lam) (R := R) hp hlam hR ha hb
  obtain ⟨C, hC⟩ :=
    ((isCompact_Icc.prod isCompact_Icc).image_of_continuousOn hcont_F'.norm).bddAbove
  have haesm_F : ∀ᶠ t in 𝓝 θ, AEStronglyMeasurable (rescaledTimeIntegrand p lam R t)
      (volume.restrict (Ι 0 (Real.pi / 2))) := by
    filter_upwards [hs_mem] with t ht
    exact aesm_rescaledTime_integrand hp hlam hR ⟨(ha.le.trans ht.1.le), (ht.2.le.trans hb.le)⟩
  have hInt_F : IntervalIntegrable (rescaledTimeIntegrand p lam R θ) volume 0 (Real.pi / 2) :=
    intervalIntegrable_rescaledTimeMap hp hlam hR (Ioo_subset_Icc_self hθ)
  have haesm_F' : AEStronglyMeasurable (rescaledTimeDerivIntegrand p lam R θ)
      (volume.restrict (Ι 0 (Real.pi / 2))) := by
    have hden_pos_θ : ∀ u ∈ Icc (0 : ℝ) (Real.pi / 2), 0 < rescaledTimeDenom p lam R θ u :=
      fun u hu ↦ rescaledTimeDenom_pos_of_sin_ne_zero hp hlam hR
        (Real.sin_pos_of_pos_of_lt_pi hθ.1 (hθ.2.trans (by linarith [Real.pi_pos]))).ne' hu
    have hcont_θ : ContinuousOn (rescaledTimeDerivIntegrand p lam R θ) (Icc 0 (Real.pi / 2)) := by
      refine ContinuousOn.mul continuousOn_const (ContinuousOn.div ?_ ?_ fun u hu ↦
        (Real.rpow_pos_of_pos (hden_pos_θ u hu) _).ne')
      · refine Real.continuous_cos.continuousOn.mul (ContinuousOn.sub (ContinuousOn.mul
          continuousOn_const (ContinuousOn.sub continuousOn_const ?_)) continuousOn_const)
        exact Real.continuous_sin.continuousOn.rpow_const fun _ _ ↦ Or.inr (by linarith)
      · exact ((continuous_rescaledTimeDenom hp).comp
          (continuous_const.prodMk continuous_id)).continuousOn.rpow_const
          fun u hu ↦ Or.inl (hden_pos_θ u hu).ne'
    rw [uIoc_of_le Real.pi_div_two_pos.le, Measure.restrict_congr_set Ioo_ae_eq_Ioc.symm]
    exact (hcont_θ.mono Ioo_subset_Icc_self).aestronglyMeasurable measurableSet_Ioo
  have hbound_F' : ∀ᵐ u ∂volume, u ∈ Ι (0 : ℝ) (Real.pi / 2) →
      ∀ t ∈ Ioo (θ / 2) ((θ + Real.pi / 2) / 2),
        ‖rescaledTimeDerivIntegrand p lam R t u‖ ≤ C := by
    refine Eventually.of_forall fun u hu t ht ↦ ?_
    rw [uIoc_of_le Real.pi_div_two_pos.le] at hu
    exact hC ⟨(t, u), ⟨Ioo_subset_Icc_self ht, Ioc_subset_Icc_self hu⟩, rfl⟩
  have hdiff_F : ∀ᵐ u ∂volume, u ∈ Ι (0 : ℝ) (Real.pi / 2) →
      ∀ t ∈ Ioo (θ / 2) ((θ + Real.pi / 2) / 2),
        HasDerivAt (fun x ↦ rescaledTimeIntegrand p lam R x u)
          (rescaledTimeDerivIntegrand p lam R t u) t := by
    refine Eventually.of_forall fun u hu t ht ↦ ?_
    rw [uIoc_of_le Real.pi_div_two_pos.le] at hu
    have ht_ioo : t ∈ Ioo 0 (Real.pi / 2) := ⟨ha.trans ht.1, ht.2.trans hb⟩
    have htc : 0 < Real.cos t :=
      Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos, ht_ioo.1], ht_ioo.2⟩
    have hts : Real.sin t ≠ 0 :=
      (Real.sin_pos_of_pos_of_lt_pi ht_ioo.1 (ht_ioo.2.trans (by linarith [Real.pi_pos]))).ne'
    exact rescaledTimeIntegrand_hasDerivAt_theta hp hlam hR htc hts (Ioc_subset_Icc_self hu)
  exact (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
    hs_mem haesm_F hInt_F haesm_F' hbound_F' intervalIntegrable_const hdiff_F).2


private lemma rescaledTimeMap_eq_subtype_integral (p lam R θ : ℝ) :
    rescaledTimeMap p lam R θ =
      ∫ u : Icc (0 : ℝ) (Real.pi / 2), Real.cos u.1 •
        (2 * Real.cos θ / Real.sqrt (1 - Real.cos θ ^ 2 * Real.sin u.1 ^ 2 +
          2 * R ^ (p - 1) * |Real.cos θ| ^ (p + 1) / (lam * (p + 1)) *
            (1 - Real.sin u.1 ^ (p + 1)))) ∂(Measure.comap Subtype.val volume) := by
  rw [rescaledTimeMap_def, ← intervalIntegral.integral_const_mul,
    intervalIntegral.integral_of_le Real.pi_div_two_pos.le,
    ← setIntegral_congr_set Ioc_ae_eq_Icc.symm,
    ← MeasureTheory.integral_subtype_comap measurableSet_Icc]
  congr 1; ext u
  rw [smul_eq_mul, rescaledTimeDenom_def]
  ring

private lemma isFiniteMeasure_comap_Icc :
    IsFiniteMeasure (Measure.comap Subtype.val (volume : Measure ℝ) :
      Measure (Icc (0 : ℝ) (Real.pi / 2))) := by
  have hvol : volume (Icc (0 : ℝ) (Real.pi / 2)) < ⊤ := by
    rw [Real.volume_Icc]; exact ENNReal.ofReal_lt_top
  have hmap : (Measure.comap Subtype.val (volume : Measure ℝ) :
      Measure (Icc (0 : ℝ) (Real.pi / 2))) univ = volume (Icc (0 : ℝ) (Real.pi / 2)) := by
    rw [Measure.comap_apply Subtype.val Subtype.val_injective
      (fun s hs ↦ (MeasurableEmbedding.subtype_coe measurableSet_Icc).measurableSet_image.mpr hs)
      _ MeasurableSet.univ, image_univ, Subtype.range_coe]
  exact ⟨by rw [hmap]; exact hvol⟩

/-- Joint `C^n` (for all `n : ℕ∞`) regularity of `(R, θ) ↦ rescaledTimeMap p lam R θ` on
`(0, ∞) × (0, π/2)` for `1 < p` and `0 < lam`. -/
theorem contDiffOn_rescaledTimeMap {p lam : ℝ} (hp : 1 < p) (hlam : 0 < lam) {n : ℕ∞} :
    ContDiffOn ℝ n (fun q : ℝ × ℝ ↦ rescaledTimeMap p lam q.1 q.2)
      (Ioi 0 ×ˢ Ioo 0 (Real.pi / 2)) := by
  let α := Icc (0 : ℝ) (Real.pi / 2)
  let μ : Measure α := Measure.comap Subtype.val volume
  let ι : α → ℝ × ℝ := fun u ↦ (Real.sin u.1 ^ 2, 1 - Real.sin u.1 ^ (p + 1))
  let g : α → ℝ := fun u ↦ Real.cos u.1
  let D : (ℝ × ℝ) × (ℝ × ℝ) → ℝ := fun (q, v) ↦
    1 - Real.cos q.2 ^ 2 * v.1 +
      2 * q.1 ^ (p - 1) * Real.cos q.2 ^ (p + 1) / (lam * (p + 1)) * v.2
  let F : (ℝ × ℝ) × (ℝ × ℝ) → ℝ := fun (q, v) ↦ 2 * Real.cos q.2 / Real.sqrt (D (q, v))
  let W : Set ((ℝ × ℝ) × (ℝ × ℝ)) := {x | 0 < x.1.1 ∧ 0 < Real.cos x.1.2 ∧ 0 < D x}
  have hD_cont : Continuous D := by
    refine Continuous.add (Continuous.sub continuous_const ?_) ?_
    · exact ((Real.continuous_cos.comp (continuous_snd.comp continuous_fst)).pow 2).mul
        (continuous_fst.comp continuous_snd)
    · refine Continuous.mul (Continuous.div_const (Continuous.mul (continuous_const.mul ?_) ?_) _)
        (continuous_snd.comp continuous_snd)
      · exact (continuous_fst.comp continuous_fst).rpow_const fun _ ↦ Or.inr (by linarith)
      · exact (Real.continuous_cos.comp (continuous_snd.comp continuous_fst)).rpow_const
          fun _ ↦ Or.inr (by linarith)
  have hW_open : IsOpen W :=
    (isOpen_lt continuous_const (continuous_fst.comp continuous_fst)).inter
      ((isOpen_lt continuous_const
          (Real.continuous_cos.comp (continuous_snd.comp continuous_fst))).inter
        (isOpen_lt continuous_const hD_cont))
  have hF_cd : ContDiffOn ℝ n F W := by
    refine ContDiffOn.div (contDiffOn_const.mul
        (Real.contDiff_cos.comp (contDiff_snd.comp contDiff_fst)).contDiffOn) ?_
      fun x hx ↦ (Real.sqrt_pos.mpr hx.2.2).ne'
    refine ContDiffOn.sqrt ?_ fun x hx ↦ hx.2.2.ne'
    refine ContDiffOn.add (ContDiffOn.sub contDiffOn_const ?_) ?_
    · exact (((Real.contDiff_cos.comp (contDiff_snd.comp contDiff_fst)).pow 2).contDiffOn.mul
        (contDiff_fst.comp contDiff_snd).contDiffOn)
    · have hnum_cd : ContDiffOn ℝ n (fun x : (ℝ × ℝ) × (ℝ × ℝ) ↦
          2 * x.1.1 ^ (p - 1) * Real.cos x.1.2 ^ (p + 1)) W :=
        (contDiffOn_const.mul (ContDiffOn.rpow_const_of_ne
          (contDiff_fst.comp contDiff_fst).contDiffOn fun x (hx : x ∈ W) ↦ hx.1.ne')).mul
          (ContDiffOn.rpow_const_of_ne
            (Real.contDiff_cos.comp (contDiff_snd.comp contDiff_fst)).contDiffOn
            fun x (hx : x ∈ W) ↦ hx.2.1.ne')
      exact (hnum_cd.div_const (lam * (p + 1))).mul (contDiff_snd.comp contDiff_snd).contDiffOn
  have hι_cont : Continuous ι := by
    refine Continuous.prodMk ((Real.continuous_sin.comp continuous_subtype_val).pow 2)
      (Continuous.sub continuous_const ?_)
    exact (Real.continuous_sin.comp continuous_subtype_val).rpow_const fun _ ↦ Or.inr (by linarith)
  have hg_int : Integrable g μ := by
    have := isFiniteMeasure_comap_Icc
    exact (Real.continuous_cos.comp continuous_subtype_val).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace g)
  have hmem : ∀ q ∈ Ioi (0 : ℝ) ×ˢ Ioo (0 : ℝ) (Real.pi / 2), ∀ u : α, (q, ι u) ∈ W := by
    intro q hq u
    have hqc : 0 < Real.cos q.2 :=
      Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos, hq.2.1], hq.2.2⟩
    have hqs : Real.sin q.2 ≠ 0 :=
      (Real.sin_pos_of_pos_of_lt_pi hq.2.1 (hq.2.2.trans (by linarith [Real.pi_pos]))).ne'
    have hden_pos : 0 < D (q, ι u) := by
      have h_eq : D (q, ι u) = rescaledTimeDenom p lam q.1 q.2 u.1 := by
        dsimp [D, ι]; rw [rescaledTimeDenom_def]
        rw [abs_of_pos hqc]
      rw [h_eq]
      exact rescaledTimeDenom_pos_of_sin_ne_zero hp hlam hq.1.le hqs u.2
    exact ⟨hq.1, hqc, hden_pos⟩
  have hcd := TauCeti.contDiffOn_integral_smul_of_contDiffOn (μ := μ) (g := g) (ι := ι)
    hg_int hι_cont hW_open hF_cd hmem
  refine hcd.congr fun q hq ↦ ?_
  have hqc : 0 < Real.cos q.2 :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos, hq.2.1], hq.2.2⟩
  rw [rescaledTimeMap_eq_subtype_integral]
  congr 1; ext u
  dsimp [g, F, D, ι]
  rw [abs_of_pos hqc]

/-- Real-analyticity of `θ ↦ rescaledTimeMap p lam R θ` on `(0, π/2)` for `1 < p`, `0 < lam`,
and `0 ≤ R`. -/
theorem analyticOnNhd_rescaledTimeMap_theta {p lam R : ℝ} (hp : 1 < p) (hlam : 0 < lam)
    (hR : 0 ≤ R) :
    AnalyticOnNhd ℝ (rescaledTimeMap p lam R) (Ioo 0 (Real.pi / 2)) := by
  intro θ₀ hθ₀
  have hθc : 0 < Real.cos θ₀ :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos, hθ₀.1], hθ₀.2⟩
  have hθs : Real.sin θ₀ ≠ 0 :=
    (Real.sin_pos_of_pos_of_lt_pi hθ₀.1 (hθ₀.2.trans (by linarith [Real.pi_pos]))).ne'
  let α := Icc (0 : ℝ) (Real.pi / 2)
  let μ : Measure α := Measure.comap Subtype.val volume
  let ι : α → ℂ × ℂ := fun u ↦
    (((Real.sin u.1 ^ 2 : ℝ) : ℂ), ((1 - Real.sin u.1 ^ (p + 1) : ℝ) : ℂ))
  let g : α → ℂ := fun u ↦ (Real.cos u.1 : ℂ)
  let f : ℂ × (ℂ × ℂ) → ℂ := fun (z, v) ↦
    2 * Complex.cos z /
      (1 - Complex.cos z ^ 2 * v.1 +
        ((2 * R ^ (p - 1) / (lam * (p + 1)) : ℝ) : ℂ) * Complex.cos z ^ ((p + 1 : ℝ) : ℂ) * v.2) ^
        ((1 / 2 : ℝ) : ℂ)
  have hι_cont : Continuous ι := by
    refine Continuous.prodMk
      (Complex.continuous_ofReal.comp ((Real.continuous_sin.comp continuous_subtype_val).pow 2))
      (Complex.continuous_ofReal.comp (Continuous.sub continuous_const ?_))
    exact (Real.continuous_sin.comp continuous_subtype_val).rpow_const fun _ ↦ Or.inr (by linarith)
  have hg_int : Integrable g μ := by
    have := isFiniteMeasure_comap_Icc
    exact (Complex.continuous_ofReal.comp
      (Real.continuous_cos.comp continuous_subtype_val)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace g)
  have hf_ana : ∀ v ∈ Set.range ι, AnalyticAt ℂ f ((θ₀ : ℂ), v) := by
    rintro v ⟨u, rfl⟩
    have hcos_mem : Complex.cos (θ₀ : ℂ) ∈ Complex.slitPlane := by
      rw [← Complex.ofReal_cos, Complex.ofReal_mem_slitPlane]
      exact hθc
    have hD_val :
        1 - Complex.cos (θ₀ : ℂ) ^ 2 * (ι u).1 +
          ((2 * R ^ (p - 1) / (lam * (p + 1)) : ℝ) : ℂ) *
            Complex.cos (θ₀ : ℂ) ^ ((p + 1 : ℝ) : ℂ) * (ι u).2 =
          ((rescaledTimeDenom p lam R θ₀ u.1 : ℝ) : ℂ) := by
      dsimp [ι]; rw [rescaledTimeDenom_def]
      rw [← Complex.ofReal_cos, ← Complex.ofReal_cpow hθc.le, abs_of_pos hθc]
      push_cast; ring
    have hD_pos : 0 < rescaledTimeDenom p lam R θ₀ u.1 :=
      rescaledTimeDenom_pos_of_sin_ne_zero hp hlam hR hθs u.2
    have hD_mem :
        1 - Complex.cos (θ₀ : ℂ) ^ 2 * (ι u).1 +
          ((2 * R ^ (p - 1) / (lam * (p + 1)) : ℝ) : ℂ) *
            Complex.cos (θ₀ : ℂ) ^ ((p + 1 : ℝ) : ℂ) * (ι u).2 ∈ Complex.slitPlane := by
      rw [hD_val, Complex.ofReal_mem_slitPlane]
      exact hD_pos
    have hD_ana : AnalyticAt ℂ (fun q : ℂ × (ℂ × ℂ) ↦
        1 - Complex.cos q.1 ^ 2 * q.2.1 +
          ((2 * R ^ (p - 1) / (lam * (p + 1)) : ℝ) : ℂ) *
            Complex.cos q.1 ^ ((p + 1 : ℝ) : ℂ) * q.2.2) ((θ₀ : ℂ), ι u) := by
      refine AnalyticAt.add (AnalyticAt.sub analyticAt_const ?_) ?_
      · exact ((Complex.analyticAt_cos.comp analyticAt_fst).pow 2).mul
          (analyticAt_fst.comp analyticAt_snd)
      · refine ((analyticAt_const.mul ((Complex.analyticAt_cos.comp analyticAt_fst).cpow
          analyticAt_const ?_)).mul (analyticAt_snd.comp analyticAt_snd))
        simpa using hcos_mem
    refine AnalyticAt.div (analyticAt_const.mul (Complex.analyticAt_cos.comp analyticAt_fst))
      (hD_ana.cpow analyticAt_const (by simpa using hD_mem)) ?_
    exact Complex.cpow_ne_zero_iff.mpr (Or.inl (Complex.slitPlane_ne_zero hD_mem))
  have hana_C : AnalyticAt ℂ (fun z : ℂ ↦ ∫ u : α, g u • f (z, ι u) ∂μ) (θ₀ : ℂ) :=
    TauCeti.analyticAt_integral_smul (isCompact_range hι_cont) hι_cont
      (Set.mem_range_self) hf_ana hg_int
  have hana_R : AnalyticAt ℝ (fun θ : ℝ ↦ (∫ u : α, g u • f ((θ : ℂ), ι u) ∂μ).re) θ₀ :=
    hana_C.re_ofReal
  refine hana_R.congr ?_
  filter_upwards [Ioo_mem_nhds hθ₀.1 hθ₀.2] with θ hθ
  have hθc' : 0 < Real.cos θ :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos, hθ.1], hθ.2⟩
  have hθs' : Real.sin θ ≠ 0 :=
    (Real.sin_pos_of_pos_of_lt_pi hθ.1 (hθ.2.trans (by linarith [Real.pi_pos]))).ne'
  have hD_val' : ∀ u : α,
      1 - Complex.cos (θ : ℂ) ^ 2 * (ι u).1 +
        ((2 * R ^ (p - 1) / (lam * (p + 1)) : ℝ) : ℂ) *
          Complex.cos (θ : ℂ) ^ ((p + 1 : ℝ) : ℂ) * (ι u).2 =
        ((rescaledTimeDenom p lam R θ u.1 : ℝ) : ℂ) := by
    intro u
    dsimp [ι]; rw [rescaledTimeDenom_def]
    rw [← Complex.ofReal_cos, ← Complex.ofReal_cpow hθc'.le, abs_of_pos hθc']
    push_cast; ring
  have hf_eq : ∀ u : α, f ((θ : ℂ), ι u) =
      (((2 * Real.cos θ / Real.sqrt (rescaledTimeDenom p lam R θ u.1)) : ℝ) : ℂ) := by
    intro u
    have hD_pos : 0 < rescaledTimeDenom p lam R θ u.1 :=
      rescaledTimeDenom_pos_of_sin_ne_zero hp hlam hR hθs' u.2
    dsimp [f]
    rw [hD_val' u, ← Complex.ofReal_cos, ← Complex.ofReal_cpow hD_pos.le,
      ← Real.sqrt_eq_rpow]
    push_cast; rfl
  have h_int_C : Integrable (fun u : α ↦ g u • f ((θ : ℂ), ι u)) μ := by
    have := isFiniteMeasure_comap_Icc
    have h_eq_fn : (fun u : α ↦ g u • f ((θ : ℂ), ι u)) =
        fun u : α ↦
          ((Real.cos u.1 *
            (2 * Real.cos θ / Real.sqrt (rescaledTimeDenom p lam R θ u.1)) : ℝ) : ℂ) := by
      ext u; rw [hf_eq u, smul_eq_mul]; dsimp [g]; push_cast; rfl
    rw [h_eq_fn]
    refine (Complex.continuous_ofReal.comp ?_).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
    have hden_u : Continuous (fun u : α ↦ rescaledTimeDenom p lam R θ u.1) := by
      simp only [rescaledTimeDenom_def]
      refine Continuous.add (Continuous.sub continuous_const (continuous_const.mul
        ((Real.continuous_sin.comp continuous_subtype_val).pow 2))) (continuous_const.mul
          (Continuous.sub continuous_const
            ((Real.continuous_sin.comp continuous_subtype_val).rpow_const
              fun _ ↦ Or.inr (by linarith))))
    exact (Real.continuous_cos.comp continuous_subtype_val).mul (Continuous.div continuous_const
      hden_u.sqrt fun u ↦ (Real.sqrt_pos.mpr
        (rescaledTimeDenom_pos_of_sin_ne_zero hp hlam hR hθs' u.2)).ne')
  have h_re_int : (∫ u : α, g u • f ((θ : ℂ), ι u) ∂μ).re =
      ∫ u : α, (g u • f ((θ : ℂ), ι u)).re ∂μ :=
    (Complex.reCLM.integral_comp_comm h_int_C).symm
  rw [h_re_int, rescaledTimeMap_eq_subtype_integral]
  dsimp only [μ, α]
  refine integral_congr_ae (Eventually.of_forall fun u ↦ ?_)
  dsimp only
  rw [hf_eq u, smul_eq_mul]
  dsimp only [g]
  rw [← Complex.ofReal_mul, Complex.ofReal_re, smul_eq_mul, rescaledTimeDenom_def]

/-- Exact `θ`-derivative of `rescaledTimeMap p lam R` at `θ = π/2` equals `-2` for `1 < p`,
`0 < lam`, and `0 ≤ R`. -/
theorem hasDerivAt_rescaledTimeMap_pi_div_two {p lam R : ℝ} (hp : 1 < p) (hlam : 0 < lam)
    (hR : 0 ≤ R) :
    HasDerivAt (rescaledTimeMap p lam R) (-2) (Real.pi / 2) := by
  have hJ_cont : ContinuousAt (rescaledTimeKernelIntegral p lam R) (Real.pi / 2) := by
    have hmem : Ioo (Real.pi / 4) (3 * Real.pi / 4) ∈ 𝓝 (Real.pi / 2) :=
      Ioo_mem_nhds (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])
    have hsin_sq_ge : ∀ t ∈ Ioo (Real.pi / 4) (3 * Real.pi / 4), (1 / 2 : ℝ) ≤ Real.sin t ^ 2 := by
      intro t ht
      have hsq : (Real.sqrt 2 / 2 : ℝ) ^ 2 = 1 / 2 := by
        rw [div_pow, Real.sq_sqrt (by norm_num)]; norm_num
      have hsin_ge : Real.sqrt 2 / 2 ≤ Real.sin t := by
        by_cases hle : t ≤ Real.pi / 2
        · rw [← Real.sin_pi_div_four]
          exact Real.strictMonoOn_sin.monotoneOn
            ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
            ⟨by linarith [Real.pi_pos, ht.1], hle⟩ ht.1.le
        · have hsym : Real.pi - t ∈ Icc (-(Real.pi / 2)) (Real.pi / 2) :=
            ⟨by linarith [ht.2, Real.pi_pos], by linarith [not_le.mp hle]⟩
          rw [← Real.sin_pi_sub t, ← Real.sin_pi_div_four]
          exact Real.strictMonoOn_sin.monotoneOn
            ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
            hsym (by linarith [ht.2])
      rw [← hsq]
      exact pow_le_pow_left₀ (by positivity) hsin_ge 2
    change ContinuousAt (fun t ↦ ∫ u in (0 : ℝ)..Real.pi / 2,
      Real.cos u / Real.sqrt (rescaledTimeDenom p lam R t u)) (Real.pi / 2)
    refine intervalIntegral.continuousAt_of_dominated_interval (bound := fun _ ↦ (2 : ℝ))
      ?_ ?_ intervalIntegrable_const ?_
    · filter_upwards [hmem] with t ht
      have hsin : Real.sin t ≠ 0 := by
        have hpos := hsin_sq_ge t ht
        intro h0; rw [h0] at hpos; norm_num at hpos
      have hcont : ContinuousOn (fun u ↦ Real.cos u / Real.sqrt (rescaledTimeDenom p lam R t u))
          (Icc 0 (Real.pi / 2)) := by
        refine ContinuousOn.div Real.continuous_cos.continuousOn ?_ fun u hu ↦
          (Real.sqrt_pos.mpr (rescaledTimeDenom_pos_of_sin_ne_zero hp hlam hR hsin hu)).ne'
        exact ((continuous_rescaledTimeDenom hp).comp
          (continuous_const.prodMk continuous_id)).continuousOn.sqrt
      rw [uIoc_of_le Real.pi_div_two_pos.le, Measure.restrict_congr_set Ioo_ae_eq_Ioc.symm]
      exact (hcont.mono Ioo_subset_Icc_self).aestronglyMeasurable measurableSet_Ioo
    · filter_upwards [hmem] with t ht
      rw [← ae_restrict_iff' measurableSet_uIoc, uIoc_of_le Real.pi_div_two_pos.le,
        ae_restrict_iff' measurableSet_Ioc]
      refine Eventually.of_forall fun u hu ↦ ?_
      have hden_ge : (1 / 2 : ℝ) ≤ rescaledTimeDenom p lam R t u :=
        (hsin_sq_ge t ht).trans (rescaledTimeDenom_ge_sin_sq hp hlam hR (Ioc_subset_Icc_self hu))
      have hsqrt_ge : (1 / 2 : ℝ) ≤ Real.sqrt (rescaledTimeDenom p lam R t u) := by
        have h14 : (1 / 4 : ℝ) ≤ rescaledTimeDenom p lam R t u := by linarith
        have := Real.sqrt_le_sqrt h14
        have hsq : Real.sqrt (1 / 4 : ℝ) = 1 / 2 := by
          rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 1 / 2)]; norm_num
        linarith
      rw [Real.norm_eq_abs, abs_div, abs_of_nonneg (Real.sqrt_nonneg _)]
      calc |Real.cos u| / Real.sqrt (rescaledTimeDenom p lam R t u)
          ≤ 1 / (1 / 2) := div_le_div₀ zero_le_one (Real.abs_cos_le_one u) (by norm_num) hsqrt_ge
        _ = 2 := by norm_num
    · rw [← ae_restrict_iff' measurableSet_uIoc, uIoc_of_le Real.pi_div_two_pos.le,
        ae_restrict_iff' measurableSet_Ioc]
      refine Eventually.of_forall fun u hu ↦ ?_
      have hden_pos : 0 < rescaledTimeDenom p lam R (Real.pi / 2) u :=
        rescaledTimeDenom_pos_of_sin_ne_zero hp hlam hR (by simp) (Ioc_subset_Icc_self hu)
      refine ContinuousAt.div continuousAt_const ?_ (Real.sqrt_pos.mpr hden_pos).ne'
      exact ((continuous_rescaledTimeDenom hp).comp
        (continuous_id.prodMk continuous_const)).continuousAt.sqrt
  have hJ_val : rescaledTimeKernelIntegral p lam R (Real.pi / 2) = 1 := by
    rw [rescaledTimeKernelIntegral_def]
    have hcongr : (∫ u in (0 : ℝ)..Real.pi / 2,
        Real.cos u / Real.sqrt (rescaledTimeDenom p lam R (Real.pi / 2) u)) =
        ∫ u in (0 : ℝ)..Real.pi / 2, Real.cos u := by
      refine intervalIntegral.integral_congr_uIoo (μ := volume) fun u _ ↦ ?_
      have h0p : |(0 : ℝ)| ^ (p + 1) = 0 := by rw [abs_zero, Real.zero_rpow (by linarith)]
      have hden1 : rescaledTimeDenom p lam R (Real.pi / 2) u = 1 := by
        rw [rescaledTimeDenom_def, Real.cos_pi_div_two, h0p]; norm_num
      rw [hden1, Real.sqrt_one, div_one]
    rw [hcongr, integral_cos, Real.sin_pi_div_two, Real.sin_zero, sub_zero]
  rw [hasDerivAt_iff_tendsto_slope_zero]
  have h_cos := ((Real.hasDerivAt_cos (Real.pi / 2)).const_mul 2).tendsto_slope_zero
  simp only [Real.cos_pi_div_two, Real.sin_pi_div_two, mul_zero, mul_neg, mul_one] at h_cos
  have h_slope_eq : (fun t ↦ t⁻¹ • (rescaledTimeMap p lam R (Real.pi / 2 + t) -
        rescaledTimeMap p lam R (Real.pi / 2))) =
      fun t ↦ (t⁻¹ • (2 * Real.cos (Real.pi / 2 + t) - 0)) *
        rescaledTimeKernelIntegral p lam R (Real.pi / 2 + t) := by
    ext t
    simp only [rescaledTimeMap_def, rescaledTimeKernelIntegral_def, Real.cos_pi_div_two,
      mul_zero, zero_mul, sub_zero, smul_eq_mul]
    ring
  rw [h_slope_eq]
  have hJ_lim : Tendsto (fun t ↦ rescaledTimeKernelIntegral p lam R (Real.pi / 2 + t)) (𝓝[≠] 0)
      (𝓝 1) := by
    rw [← hJ_val]
    have hcont0 : ContinuousAt (fun t ↦ rescaledTimeKernelIntegral p lam R (Real.pi / 2 + t)) 0 :=
      ContinuousAt.comp (g := rescaledTimeKernelIntegral p lam R) (f := fun t ↦ Real.pi / 2 + t)
        (by simpa using hJ_cont) (continuous_const.add continuous_id).continuousAt
    simpa using hcont0.tendsto.mono_left nhdsWithin_le_nhds
  simpa using h_cos.mul hJ_lim

theorem derivWithin_rescaledTimeMap_pi_div_two {p lam R : ℝ} (hp : 1 < p) (hlam : 0 < lam)
    (hR : 0 ≤ R) :
    derivWithin (rescaledTimeMap p lam R) (Icc 0 (Real.pi / 2)) (Real.pi / 2) = -2 := by
  have hud : UniqueDiffWithinAt ℝ (Icc (0 : ℝ) (Real.pi / 2)) (Real.pi / 2) :=
    (uniqueDiffOn_Icc Real.pi_div_two_pos) _ ⟨Real.pi_div_two_pos.le, le_rfl⟩
  exact (hasDerivAt_rescaledTimeMap_pi_div_two hp hlam hR).hasDerivWithinAt.derivWithin hud

private lemma continuous_rescaledTimeDerivIntegrand {p lam : ℝ} (hp : 1 < p) :
    Continuous (fun w : (ℝ × ℝ) × ℝ ↦
      2 * Real.sin w.1.2 * (Real.cos w.2 *
        ((p - 1) * w.1.1 ^ (p - 1) * |Real.cos w.1.2| ^ (p + 1) / (lam * (p + 1)) *
          (1 - Real.sin w.2 ^ (p + 1)) - 1))) := by
  refine (continuous_const.mul (Real.continuous_sin.comp (continuous_snd.comp continuous_fst))).mul
    ((Real.continuous_cos.comp continuous_snd).mul (Continuous.sub ?_ continuous_const))
  refine Continuous.mul (Continuous.div_const (Continuous.mul (continuous_const.mul ?_) ?_) _)
    (Continuous.sub continuous_const ?_)
  · exact (continuous_fst.comp continuous_fst).rpow_const fun _ ↦ Or.inr (by linarith)
  · exact ((Real.continuous_cos.comp (continuous_snd.comp continuous_fst)).abs).rpow_const
      fun _ ↦ Or.inr (by linarith)
  · exact (Real.continuous_sin.comp continuous_snd).rpow_const fun _ ↦ Or.inr (by linarith)

/-- Joint continuity of `(R, θ) ↦ rescaledTimeMapDerivThetaTrig p lam R θ` on
`(0, ∞) × (0, π/2]`. -/
theorem continuousOn_rescaledTimeMapDerivThetaTrig {p lam : ℝ} (hp : 1 < p) (hlam : 0 < lam) :
    ContinuousOn (fun q : ℝ × ℝ ↦ rescaledTimeMapDerivThetaTrig p lam q.1 q.2)
      (Ioi 0 ×ˢ Ioc 0 (Real.pi / 2)) := by
  intro q hq
  simp only [mem_prod, mem_Ioi, mem_Ioc] at hq
  let S : Set (ℝ × ℝ) := Ioi 0 ×ˢ Ioc 0 (Real.pi / 2)
  have ha : 0 < q.2 / 2 := by linarith [hq.2.1]
  have hB_mem : Icc (q.1 / 2) (q.1 + 1) ×ˢ Icc (q.2 / 2) (Real.pi / 2) ∈ 𝓝[S] q := by
    rw [mem_nhdsWithin_iff_exists_mem_nhds_inter]
    refine ⟨Ioo (q.1 / 2) (q.1 + 1) ×ˢ Ioo (q.2 / 2) (Real.pi / 2 + 1),
      (isOpen_Ioo.prod isOpen_Ioo).mem_nhds
        ⟨⟨by linarith [hq.1], by linarith⟩, ⟨by linarith [hq.2.1], by linarith [Real.pi_pos]⟩⟩,
      fun z hz ↦ ⟨⟨hz.1.1.1.le, hz.1.1.2.le⟩, ⟨hz.1.2.1.le, hz.2.2.2⟩⟩⟩
  have hden_pos : ∀ z ∈ Icc (q.1 / 2) (q.1 + 1) ×ˢ Icc (q.2 / 2) (Real.pi / 2),
      ∀ u ∈ Icc (0 : ℝ) (Real.pi / 2), 0 < rescaledTimeDenom p lam z.1 z.2 u := by
    intro z hz u hu
    refine rescaledTimeDenom_pos_of_sin_ne_zero hp hlam (by linarith [hq.1, hz.1.1]) ?_ hu
    exact (Real.sin_pos_of_pos_of_lt_pi (lt_of_lt_of_le ha hz.2.1)
      (hz.2.2.trans_lt (by linarith [Real.pi_pos]))).ne'
  have hG_eq : (fun z : ℝ × ℝ ↦ rescaledTimeMapDerivThetaTrig p lam z.1 z.2) =
      fun z : ℝ × ℝ ↦ ∫ u in (0 : ℝ)..Real.pi / 2, rescaledTimeDerivIntegrand p lam z.1 z.2 u := by
    ext z
    rw [rescaledTimeMapDerivThetaTrig_def, ← intervalIntegral.integral_const_mul]
    rfl
  rw [hG_eq]
  have hden_cont : Continuous (fun w : (ℝ × ℝ) × ℝ ↦ rescaledTimeDenom p lam w.1.1 w.1.2 w.2) := by
    simp only [rescaledTimeDenom_def]
    refine Continuous.add (Continuous.sub continuous_const ?_) ?_
    · exact ((Real.continuous_cos.comp (continuous_snd.comp continuous_fst)).pow 2).mul
        ((Real.continuous_sin.comp continuous_snd).pow 2)
    · refine Continuous.mul (Continuous.div_const (Continuous.mul (continuous_const.mul ?_) ?_) _)
        (Continuous.sub continuous_const ?_)
      · exact (continuous_fst.comp continuous_fst).rpow_const fun _ ↦ Or.inr (by linarith)
      · exact ((Real.continuous_cos.comp (continuous_snd.comp continuous_fst)).abs).rpow_const
          fun _ ↦ Or.inr (by linarith)
      · exact (Real.continuous_sin.comp continuous_snd).rpow_const fun _ ↦ Or.inr (by linarith)
  have hsin_a : 0 < Real.sin (q.2 / 2) :=
    Real.sin_pos_of_pos_of_lt_pi ha (by linarith [hq.2.2, Real.pi_pos])
  let C : ℝ := 2 * ((p - 1) * (q.1 + 1) ^ (p - 1) / (lam * (p + 1)) + 1) /
    (Real.sin (q.2 / 2) ^ 2) ^ (3 / 2 : ℝ)
  refine intervalIntegral.continuousWithinAt_of_dominated_interval (bound := fun _ ↦ C)
    ?_ ?_ intervalIntegrable_const ?_
  · filter_upwards [hB_mem] with z hz
    have hcont_z :
        ContinuousOn (rescaledTimeDerivIntegrand p lam z.1 z.2) (Icc 0 (Real.pi / 2)) := by
      have h1 : ContinuousOn (fun u ↦ 2 * Real.sin z.2 * (Real.cos u *
          ((p - 1) * z.1 ^ (p - 1) * |Real.cos z.2| ^ (p + 1) / (lam * (p + 1)) *
            (1 - Real.sin u ^ (p + 1)) - 1))) (Icc 0 (Real.pi / 2)) :=
        (continuous_rescaledTimeDerivIntegrand (lam := lam) hp).comp
          (continuous_const.prodMk continuous_id) |>.continuousOn
      have h2 : ContinuousOn (fun u ↦ (rescaledTimeDenom p lam z.1 z.2 u) ^ (3 / 2 : ℝ))
          (Icc 0 (Real.pi / 2)) :=
        (hden_cont.comp (continuous_const.prodMk continuous_id)).continuousOn.rpow_const
          fun u hu ↦ Or.inl (hden_pos z hz u hu).ne'
      exact (h1.div h2 fun u hu ↦ (Real.rpow_pos_of_pos (hden_pos z hz u hu) _).ne').congr
        fun u _ ↦ by dsimp [rescaledTimeDerivIntegrand]; ring
    rw [uIoc_of_le Real.pi_div_two_pos.le, Measure.restrict_congr_set Ioo_ae_eq_Ioc.symm]
    exact (hcont_z.mono Ioo_subset_Icc_self).aestronglyMeasurable measurableSet_Ioo
  · filter_upwards [hB_mem] with z hz
    rw [← ae_restrict_iff' measurableSet_uIoc, uIoc_of_le Real.pi_div_two_pos.le,
      ae_restrict_iff' measurableSet_Ioc]
    refine Eventually.of_forall fun u hu ↦ ?_
    have hu_icc := Ioc_subset_Icc_self hu
    have hz1_nn : 0 ≤ z.1 := by linarith [hq.1, hz.1.1]
    have hsin_le : Real.sin (q.2 / 2) ≤ Real.sin z.2 :=
      Real.strictMonoOn_sin.monotoneOn
        ⟨by linarith [Real.pi_pos], by linarith [hq.2.2, Real.pi_pos]⟩
        ⟨by linarith [hz.2.1, ha, Real.pi_pos], hz.2.2⟩ hz.2.1
    have hden_ge : Real.sin (q.2 / 2) ^ 2 ≤ rescaledTimeDenom p lam z.1 z.2 u :=
      (pow_le_pow_left₀ hsin_a.le hsin_le 2).trans
        (rescaledTimeDenom_ge_sin_sq hp hlam hz1_nn hu_icc)
    have hpow_ge : (Real.sin (q.2 / 2) ^ 2) ^ (3 / 2 : ℝ) ≤
        (rescaledTimeDenom p lam z.1 z.2 u) ^ (3 / 2 : ℝ) :=
      Real.rpow_le_rpow (sq_nonneg _) hden_ge (by norm_num)
    have hsub_le : |1 - Real.sin u ^ (p + 1)| ≤ 1 := by
      have h0 := one_sub_sin_rpow_nonneg (p := p + 1) (by linarith) hu_icc
      have h1 : 0 ≤ Real.sin u ^ (p + 1) :=
        Real.rpow_nonneg (Real.sin_nonneg_of_mem_Icc
          ⟨by linarith [Real.pi_pos, hu_icc.1], hu_icc.2.trans (by linarith [Real.pi_pos])⟩) _
      rw [abs_of_nonneg h0]; linarith
    have hnum_le :
        |2 * Real.sin z.2 * (Real.cos u *
          ((p - 1) * z.1 ^ (p - 1) * |Real.cos z.2| ^ (p + 1) / (lam * (p + 1)) *
            (1 - Real.sin u ^ (p + 1)) - 1))| ≤
          2 * ((p - 1) * (q.1 + 1) ^ (p - 1) / (lam * (p + 1)) + 1) := by
      have hRp : z.1 ^ (p - 1) ≤ (q.1 + 1) ^ (p - 1) :=
        Real.rpow_le_rpow hz1_nn hz.1.2 (by linarith)
      have hcp : |Real.cos z.2| ^ (p + 1) ≤ 1 :=
        Real.rpow_le_one (abs_nonneg _) (Real.abs_cos_le_one _) (by linarith)
      have hp1_nn : 0 ≤ p - 1 := by linarith
      have hq1_nn : 0 ≤ q.1 + 1 := by linarith
      have hterm : |(p - 1) * z.1 ^ (p - 1) * |Real.cos z.2| ^ (p + 1) / (lam * (p + 1)) *
          (1 - Real.sin u ^ (p + 1))| ≤ (p - 1) * (q.1 + 1) ^ (p - 1) / (lam * (p + 1)) := by
        have hnn : 0 ≤ (p - 1) * z.1 ^ (p - 1) * |Real.cos z.2| ^ (p + 1) / (lam * (p + 1)) := by
          positivity
        rw [abs_mul, abs_of_nonneg hnn]
        have hle1 : (p - 1) * z.1 ^ (p - 1) * |Real.cos z.2| ^ (p + 1) ≤
            (p - 1) * (q.1 + 1) ^ (p - 1) * 1 := by gcongr
        have hle2 : (p - 1) * z.1 ^ (p - 1) * |Real.cos z.2| ^ (p + 1) / (lam * (p + 1)) ≤
            (p - 1) * (q.1 + 1) ^ (p - 1) * 1 / (lam * (p + 1)) :=
          div_le_div_of_nonneg_right hle1 (by positivity)
        calc (p - 1) * z.1 ^ (p - 1) * |Real.cos z.2| ^ (p + 1) / (lam * (p + 1)) *
              |1 - Real.sin u ^ (p + 1)|
            ≤ ((p - 1) * (q.1 + 1) ^ (p - 1) * 1 / (lam * (p + 1))) * 1 :=
              mul_le_mul hle2 hsub_le (abs_nonneg _) (by positivity)
          _ = (p - 1) * (q.1 + 1) ^ (p - 1) / (lam * (p + 1)) := by ring
      have hdiff : |(p - 1) * z.1 ^ (p - 1) * |Real.cos z.2| ^ (p + 1) / (lam * (p + 1)) *
          (1 - Real.sin u ^ (p + 1)) - 1| ≤
          (p - 1) * (q.1 + 1) ^ (p - 1) / (lam * (p + 1)) + 1 :=
        (abs_sub _ _).trans (by simpa using add_le_add_right hterm 1)
      rw [abs_mul, abs_mul, abs_of_pos two_pos, abs_mul]
      calc 2 * |Real.sin z.2| * (|Real.cos u| *
            |(p - 1) * z.1 ^ (p - 1) * |Real.cos z.2| ^ (p + 1) / (lam * (p + 1)) *
              (1 - Real.sin u ^ (p + 1)) - 1|)
          ≤ 2 * 1 * (1 * ((p - 1) * (q.1 + 1) ^ (p - 1) / (lam * (p + 1)) + 1)) := by
            gcongr
            · exact Real.abs_sin_le_one _
            · exact Real.abs_cos_le_one _
        _ = 2 * ((p - 1) * (q.1 + 1) ^ (p - 1) / (lam * (p + 1)) + 1) := by ring
    dsimp only [rescaledTimeDerivIntegrand, C]
    rw [Real.norm_eq_abs, mul_div_assoc', abs_div,
      abs_of_nonneg (Real.rpow_nonneg (hden_pos z hz u hu_icc).le _)]
    exact div_le_div₀ ((abs_nonneg _).trans hnum_le) hnum_le
      (Real.rpow_pos_of_pos (sq_pos_of_pos hsin_a) _) hpow_ge
  · rw [← ae_restrict_iff' measurableSet_uIoc, uIoc_of_le Real.pi_div_two_pos.le,
      ae_restrict_iff' measurableSet_Ioc]
    refine Eventually.of_forall fun u hu ↦ ?_
    have hu_icc := Ioc_subset_Icc_self hu
    have hq_pos : 0 < rescaledTimeDenom p lam q.1 q.2 u :=
      rescaledTimeDenom_pos_of_sin_ne_zero hp hlam hq.1.le
        (Real.sin_pos_of_pos_of_lt_pi hq.2.1 (hq.2.2.trans_lt (by linarith [Real.pi_pos]))).ne'
        hu_icc
    have h_cont_at :
        ContinuousAt (fun z : ℝ × ℝ ↦ rescaledTimeDerivIntegrand p lam z.1 z.2 u) q := by
      have h1 : Continuous (fun z : ℝ × ℝ ↦ 2 * Real.sin z.2 * (Real.cos u *
          ((p - 1) * z.1 ^ (p - 1) * |Real.cos z.2| ^ (p + 1) / (lam * (p + 1)) *
            (1 - Real.sin u ^ (p + 1)) - 1))) :=
        (continuous_rescaledTimeDerivIntegrand (lam := lam) hp).comp
          (continuous_id.prodMk continuous_const)
      have h2 :
          ContinuousAt (fun z : ℝ × ℝ ↦ (rescaledTimeDenom p lam z.1 z.2 u) ^ (3 / 2 : ℝ)) q :=
        ((hden_cont.comp (continuous_id.prodMk continuous_const)).continuousAt).rpow_const
          (Or.inl hq_pos.ne')
      have hdiv := h1.continuousAt.div h2 (Real.rpow_pos_of_pos hq_pos _).ne'
      refine hdiv.congr (Eventually.of_forall fun z ↦ ?_)
      dsimp [rescaledTimeDerivIntegrand]; ring
    exact h_cont_at.continuousWithinAt

theorem continuousOn_deriv_rescaledTimeMap_theta {p lam R : ℝ} (hp : 1 < p) (hlam : 0 < lam)
    (hR : 0 < R) :
    ContinuousOn (deriv (rescaledTimeMap p lam R)) (Ioc 0 (Real.pi / 2)) := by
  have h_eq : EqOn (deriv (rescaledTimeMap p lam R)) (rescaledTimeMapDerivThetaTrig p lam R)
      (Ioc 0 (Real.pi / 2)) := by
    intro θ hθ
    by_cases hpi : θ = Real.pi / 2
    · subst hpi
      rw [(hasDerivAt_rescaledTimeMap_pi_div_two hp hlam hR.le).deriv,
        rescaledTimeMapDerivThetaTrig_pi_div_two hp lam R]
    · have hθ_ioo : θ ∈ Ioo 0 (Real.pi / 2) := ⟨hθ.1, lt_of_le_of_ne hθ.2 hpi⟩
      rw [(hasDerivAt_rescaledTimeMap_theta hp hlam hR.le hθ_ioo).deriv,
        rescaledTimeMapDerivThetaTrig_eq_rescaledTimeMapDerivTheta hθ_ioo]
  refine ContinuousOn.congr ?_ h_eq
  have h_comp : ContinuousOn
      ((fun q : ℝ × ℝ ↦ rescaledTimeMapDerivThetaTrig p lam q.1 q.2) ∘ fun θ : ℝ ↦ (R, θ))
      (Ioc 0 (Real.pi / 2)) :=
    (continuousOn_rescaledTimeMapDerivThetaTrig hp hlam).comp
      (continuous_const.prodMk continuous_id).continuousOn fun θ hθ ↦ ⟨hR, hθ⟩
  exact h_comp

/-- Disproof of the printed formula `(5.11)` in the source preprint: for all `1 < p`, `0 < lam`,
`0 < R`, and `θ ∈ (0, π / 2)`, `deriv (rescaledTimeMap p lam R) θ` is strictly smaller than the
printed formula in `(5.11)` (which carries an extraneous factor of `2` on the
`(p - 1) cos^(p + 1)(θ)` term). -/
theorem rescaledTimeMap_deriv_lt_source_eq_511 {p lam R θ : ℝ} (hp : 1 < p) (hlam : 0 < lam)
    (hR : 0 < R) (hθ : θ ∈ Ioo (0 : ℝ) (Real.pi / 2)) :
    let src :=
      2 * R ^ (-(p - 1) / 2) * Real.sin θ * ∫ s in (0 : ℝ)..1,
        (2 * (p - 1) * Real.cos θ ^ (p + 1) / (lam * (p + 1)) * (1 - s ^ (p + 1)) -
          R ^ (-(p - 1))) /
          ((1 - s ^ 2 * Real.cos θ ^ 2) / R ^ (p - 1) +
            2 * Real.cos θ ^ (p + 1) / (lam * (p + 1)) * (1 - s ^ (p + 1))) ^ (3 / 2 : ℝ)
    deriv (rescaledTimeMap p lam R) θ < src ∧
      deriv (rescaledTimeMap p lam R) θ ≠ src := by
  dsimp only
  have hsθ : 0 < Real.sin θ :=
    Real.sin_pos_of_pos_of_lt_pi hθ.1 (hθ.2.trans (by linarith [Real.pi_pos]))
  have hcθ : 0 < Real.cos θ :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos, hθ.1], hθ.2⟩
  have hRpow_pos : 0 < R ^ (p - 1) := Real.rpow_pos_of_pos hR _
  have hp1 : 0 < p + 1 := by linarith
  let D : ℝ → ℝ := fun s ↦ 1 - Real.cos θ ^ 2 * s ^ 2 +
    2 * R ^ (p - 1) * Real.cos θ ^ (p + 1) / (lam * (p + 1)) * (1 - s ^ (p + 1))
  have hD_pos : ∀ s ∈ Icc (0 : ℝ) 1, 0 < D s := fun s hs ↦ by
    have hs2 : s ^ 2 ≤ 1 := by nlinarith [hs.1, hs.2]
    have hsp : 0 ≤ 1 - s ^ (p + 1) := by
      have : s ^ (p + 1) ≤ 1 := Real.rpow_le_one hs.1 hs.2 hp1.le
      linarith
    have h1 : Real.sin θ ^ 2 ≤ 1 - Real.cos θ ^ 2 * s ^ 2 := by
      nlinarith [Real.sin_sq_add_cos_sq θ, sq_nonneg (Real.cos θ)]
    have h2 : 0 ≤ 2 * R ^ (p - 1) * Real.cos θ ^ (p + 1) / (lam * (p + 1)) *
        (1 - s ^ (p + 1)) := by positivity
    dsimp [D]; linarith [sq_pos_of_pos hsθ]
  have hD_cont : ContinuousOn D (Icc 0 1) :=
    (continuousOn_const.sub (continuousOn_const.mul (continuousOn_id.pow 2))).add
      (continuousOn_const.mul (continuousOn_const.sub
        (continuousOn_id.rpow_const fun _ _ ↦ Or.inr hp1.le)))
  let f₁ : ℝ → ℝ := fun s ↦
    ((p - 1) * R ^ (p - 1) * Real.cos θ ^ (p + 1) / (lam * (p + 1)) * (1 - s ^ (p + 1)) - 1) /
      D s ^ (3 / 2 : ℝ)
  let f₂ : ℝ → ℝ := fun s ↦ R ^ (-(p - 1) / 2) *
    ((2 * (p - 1) * Real.cos θ ^ (p + 1) / (lam * (p + 1)) * (1 - s ^ (p + 1)) -
      R ^ (-(p - 1))) /
      ((1 - s ^ 2 * Real.cos θ ^ 2) / R ^ (p - 1) +
        2 * Real.cos θ ^ (p + 1) / (lam * (p + 1)) * (1 - s ^ (p + 1))) ^ (3 / 2 : ℝ))
  let diff : ℝ → ℝ := fun s ↦
    ((p - 1) * R ^ (p - 1) * Real.cos θ ^ (p + 1) / (lam * (p + 1)) * (1 - s ^ (p + 1))) /
      D s ^ (3 / 2 : ℝ)
  have hf₂_eq : EqOn f₂ (fun s ↦ f₁ s + diff s) (Icc 0 1) := fun s hs ↦ by
    have hden_eq :
        (1 - s ^ 2 * Real.cos θ ^ 2) / R ^ (p - 1) +
          2 * Real.cos θ ^ (p + 1) / (lam * (p + 1)) * (1 - s ^ (p + 1)) =
          D s / R ^ (p - 1) := by
      dsimp [D]
      field_simp [hRpow_pos.ne', hp1.ne', hlam.ne']
    have hRmul : R ^ (-(p - 1) / 2) * (R ^ (p - 1)) ^ (3 / 2 : ℝ) = R ^ (p - 1) := by
      rw [← Real.rpow_mul hR.le, ← Real.rpow_add hR]
      congr 1; ring
    have hRinv : R ^ (p - 1) * R ^ (-(p - 1)) = 1 := by
      rw [← Real.rpow_add hR, add_neg_cancel, Real.rpow_zero]
    have hDne : D s ^ (3 / 2 : ℝ) ≠ 0 := (Real.rpow_pos_of_pos (hD_pos s hs) _).ne'
    dsimp only [f₂]
    rw [hden_eq, Real.div_rpow (hD_pos s hs).le hRpow_pos.le (3 / 2 : ℝ), div_div_eq_mul_div]
    dsimp [f₁, diff]
    calc R ^ (-(p - 1) / 2) *
          ((2 * (p - 1) * Real.cos θ ^ (p + 1) / (lam * (p + 1)) * (1 - s ^ (p + 1)) -
            R ^ (-(p - 1))) * (R ^ (p - 1)) ^ (3 / 2 : ℝ) / D s ^ (3 / 2 : ℝ))
        = (R ^ (-(p - 1) / 2) * (R ^ (p - 1)) ^ (3 / 2 : ℝ) *
            (2 * (p - 1) * Real.cos θ ^ (p + 1) / (lam * (p + 1)) * (1 - s ^ (p + 1))) -
            (R ^ (-(p - 1) / 2) * (R ^ (p - 1)) ^ (3 / 2 : ℝ)) * R ^ (-(p - 1))) /
            D s ^ (3 / 2 : ℝ) := by ring
      _ = (R ^ (p - 1) *
            (2 * (p - 1) * Real.cos θ ^ (p + 1) / (lam * (p + 1)) * (1 - s ^ (p + 1))) -
            R ^ (p - 1) * R ^ (-(p - 1))) / D s ^ (3 / 2 : ℝ) := by rw [hRmul]
      _ = (R ^ (p - 1) *
            (2 * (p - 1) * Real.cos θ ^ (p + 1) / (lam * (p + 1)) * (1 - s ^ (p + 1))) - 1) /
            D s ^ (3 / 2 : ℝ) := by rw [hRinv]
      _ = ((p - 1) * R ^ (p - 1) * Real.cos θ ^ (p + 1) / (lam * (p + 1)) * (1 - s ^ (p + 1)) -
            1) / D s ^ (3 / 2 : ℝ) +
          (p - 1) * R ^ (p - 1) * Real.cos θ ^ (p + 1) / (lam * (p + 1)) * (1 - s ^ (p + 1)) /
            D s ^ (3 / 2 : ℝ) := by
          field_simp [hDne, hlam.ne', hp1.ne']; ring
  have hdiff_cont : ContinuousOn diff (Icc 0 1) :=
    (continuousOn_const.mul (continuousOn_const.sub
      (continuousOn_id.rpow_const fun _ _ ↦ Or.inr hp1.le))).div
      (hD_cont.rpow_const fun s hs ↦ Or.inl (hD_pos s hs).ne')
      fun s hs ↦ (Real.rpow_pos_of_pos (hD_pos s hs) _).ne'
  have hf₁_cont : ContinuousOn f₁ (Icc 0 1) :=
    ((continuousOn_const.mul (continuousOn_const.sub
      (continuousOn_id.rpow_const fun _ _ ↦ Or.inr hp1.le))).sub continuousOn_const).div
      (hD_cont.rpow_const fun s hs ↦ Or.inl (hD_pos s hs).ne')
      fun s hs ↦ (Real.rpow_pos_of_pos (hD_pos s hs) _).ne'
  have hdiff_pos : 0 < ∫ s in (0 : ℝ)..1, diff s := by
    refine intervalIntegral.integral_pos zero_lt_one hdiff_cont (fun s hs ↦ ?_)
      ⟨0, ⟨le_rfl, zero_le_one⟩, ?_⟩
    · have hsp : 0 ≤ 1 - s ^ (p + 1) := by
        have : s ^ (p + 1) ≤ 1 := Real.rpow_le_one hs.1.le hs.2 hp1.le
        linarith
      dsimp [diff]
      exact div_nonneg (by positivity)
        (Real.rpow_pos_of_pos (hD_pos s (Ioc_subset_Icc_self hs)) _).le
    · dsimp [diff]
      rw [Real.zero_rpow hp1.ne', sub_zero, mul_one]
      exact div_pos (by positivity) (Real.rpow_pos_of_pos (hD_pos 0 ⟨le_rfl, zero_le_one⟩) _)
  have hint_eq :
      (∫ s in (0 : ℝ)..1,
        (2 * (p - 1) * Real.cos θ ^ (p + 1) / (lam * (p + 1)) * (1 - s ^ (p + 1)) -
          R ^ (-(p - 1))) /
          ((1 - s ^ 2 * Real.cos θ ^ 2) / R ^ (p - 1) +
            2 * Real.cos θ ^ (p + 1) / (lam * (p + 1)) * (1 - s ^ (p + 1))) ^ (3 / 2 : ℝ)) *
        R ^ (-(p - 1) / 2) =
        (∫ s in (0 : ℝ)..1, f₁ s) + ∫ s in (0 : ℝ)..1, diff s := by
    rw [← intervalIntegral.integral_mul_const]
    have hcongr : (∫ s in (0 : ℝ)..1,
        ((2 * (p - 1) * Real.cos θ ^ (p + 1) / (lam * (p + 1)) * (1 - s ^ (p + 1)) -
          R ^ (-(p - 1))) /
          ((1 - s ^ 2 * Real.cos θ ^ 2) / R ^ (p - 1) +
            2 * Real.cos θ ^ (p + 1) / (lam * (p + 1)) * (1 - s ^ (p + 1))) ^ (3 / 2 : ℝ)) *
          R ^ (-(p - 1) / 2)) = ∫ s in (0 : ℝ)..1, f₂ s :=
      intervalIntegral.integral_congr fun s _ ↦ by dsimp [f₂]; ring
    rw [hcongr, intervalIntegral.integral_congr (hf₂_eq.mono (by simp)),
      intervalIntegral.integral_add (hf₁_cont.intervalIntegrable_of_Icc zero_le_one)
        (hdiff_cont.intervalIntegrable_of_Icc zero_le_one)]
  have hderiv : deriv (rescaledTimeMap p lam R) θ = 2 * Real.sin θ * ∫ s in (0 : ℝ)..1, f₁ s := by
    rw [(hasDerivAt_rescaledTimeMap_theta hp hlam hR.le hθ).deriv, rescaledTimeMapDerivTheta_def]
  have hsrc :
      2 * R ^ (-(p - 1) / 2) * Real.sin θ * ∫ s in (0 : ℝ)..1,
        (2 * (p - 1) * Real.cos θ ^ (p + 1) / (lam * (p + 1)) * (1 - s ^ (p + 1)) -
          R ^ (-(p - 1))) /
          ((1 - s ^ 2 * Real.cos θ ^ 2) / R ^ (p - 1) +
            2 * Real.cos θ ^ (p + 1) / (lam * (p + 1)) * (1 - s ^ (p + 1))) ^ (3 / 2 : ℝ) =
        2 * Real.sin θ * ((∫ s in (0 : ℝ)..1, f₁ s) + ∫ s in (0 : ℝ)..1, diff s) := by
    calc 2 * R ^ (-(p - 1) / 2) * Real.sin θ * ∫ s in (0 : ℝ)..1,
          (2 * (p - 1) * Real.cos θ ^ (p + 1) / (lam * (p + 1)) * (1 - s ^ (p + 1)) -
            R ^ (-(p - 1))) /
            ((1 - s ^ 2 * Real.cos θ ^ 2) / R ^ (p - 1) +
              2 * Real.cos θ ^ (p + 1) / (lam * (p + 1)) * (1 - s ^ (p + 1))) ^ (3 / 2 : ℝ)
        = 2 * Real.sin θ * ((∫ s in (0 : ℝ)..1,
            (2 * (p - 1) * Real.cos θ ^ (p + 1) / (lam * (p + 1)) * (1 - s ^ (p + 1)) -
              R ^ (-(p - 1))) /
              ((1 - s ^ 2 * Real.cos θ ^ 2) / R ^ (p - 1) +
                2 * Real.cos θ ^ (p + 1) / (lam * (p + 1)) * (1 - s ^ (p + 1))) ^ (3 / 2 : ℝ)) *
            R ^ (-(p - 1) / 2)) := by ring
      _ = 2 * Real.sin θ * ((∫ s in (0 : ℝ)..1, f₁ s) + ∫ s in (0 : ℝ)..1, diff s) := by
          rw [hint_eq]
  have hlt : deriv (rescaledTimeMap p lam R) θ <
      2 * R ^ (-(p - 1) / 2) * Real.sin θ * ∫ s in (0 : ℝ)..1,
        (2 * (p - 1) * Real.cos θ ^ (p + 1) / (lam * (p + 1)) * (1 - s ^ (p + 1)) -
          R ^ (-(p - 1))) /
          ((1 - s ^ 2 * Real.cos θ ^ 2) / R ^ (p - 1) +
            2 * Real.cos θ ^ (p + 1) / (lam * (p + 1)) * (1 - s ^ (p + 1))) ^ (3 / 2 : ℝ) := by
    rw [hderiv, hsrc]
    nlinarith
  exact ⟨hlt, hlt.ne⟩

end Papers.arxiv_2505_00431
