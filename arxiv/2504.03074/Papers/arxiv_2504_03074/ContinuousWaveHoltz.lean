module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daniel Appelo, Jeffrey W. Banks, William D.
   Henshaw, Donald W. Schwendeman, "An Optimal O(N) Helmholtz Solver for Complex Geometry using
   WaveHoltz and Overset Grids", arXiv:2504.03074, https://arxiv.org/abs/2504.03074. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.SpecialFunctions.CosineFilter
public import Mathlib.Analysis.InnerProductSpace.Symmetric
public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Papers.arxiv_2504_03074.Defs

import PaperLib.Analysis.SpecialFunctions.Sinc
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Continuous WaveHoltz Filter Analysis and Convergence Rate

Continuous-in-space-and-time WaveHoltz fixed-point iteration analysis from `arXiv:2504.03074`
under standard Lean axioms: global bounds on `Real.cosineFilter`, the modal Helmholtz and forced
wave-equation ODE, the symmetric Hilbert-space WaveHoltz operator, the convergence rate theorem,
and an infinite-dimensional $\ell^2(\mathbb{N}, \mathbb{R})$ 1D Dirichlet Laplacian witness.

## Main declarations

* `cosineFilter_eq_sin_mul_corrected`, `cosineFilter_half_eq_sin_mul`,
  `cosineFilter_half_mem_Icc`, `abs_cosineFilter_half_lt_one`, `tendsto_cosineFilter_atTop`,
  `exists_isMaxOn_abs_cosineFilter_nat`: sine closed forms, global $[-1/2, 1]$ range and strict
  contraction $|\beta| < 1$ at $\alpha = 1/2$, decay at infinity, and spectral maximum attainment.
* `modalHelmholtzCoeff`, `modalWaveSol`, `modalWaveSol_ode`, `modalWaveSol_unique`,
  `modalWaveHoltzFilter_eq`, `modalWaveHoltzIter`, `modalWaveHoltzIter_sub_eq`: modal Helmholtz
  coefficients, unique modal forced wave solution, time-filter identity, and geometric decay.
* `waveHoltzLinOp`, `waveHoltzLinOp_repr_apply`, `waveHoltzLinOp_basis`,
  `waveHoltzLinOp_isSymmetric`, `waveHoltzLinOp_pow_repr_apply`, `waveHoltzAffineIter`,
  `waveHoltzAffineIter_sub_eq`, `waveHoltz_fpi_convergence_rate_of_isMax`,
  `waveHoltz_fpi_convergence_rate`, `waveHoltz_dirichlet1D_witness`: symmetric WaveHoltz
  operator, affine iteration, sharp convergence rate, and 1D Dirichlet Laplacian witness.

## Source correspondence

* `preliminaries.tex`: `modalHelmholtzCoeff`,
  `modalWaveSol`, `modalWaveSol_unique`, `modalWaveHoltzFilter_eq`.
* `continuousAnalysis.tex`: `cosineFilter_eq_sin_mul_corrected`,
  `cosineFilter_half_eq_sin_mul`, `abs_cosineFilter_half_lt_one`, `modalWaveHoltzIter`,
  `modalWaveHoltzIter_sub_eq`, `waveHoltz_fpi_convergence_rate_of_isMax`,
  `waveHoltz_fpi_convergence_rate`.
* `krylov.tex`:
  `cosineFilter_half_mem_Icc`, `waveHoltzLinOp`, `waveHoltzLinOp_isSymmetric`,
  `waveHoltzAffineIter`.
* `optimalScheme.tex`: `waveHoltz_dirichlet1D_witness`.

## Formalization Notes

In `continuousAnalysis.tex` (displayed sine form of $\beta$ after
`\label{eq:filterThreeSincs}`), the printed formula omits a factor of $2$ in the denominator
of the $\alpha$ term, writing $\alpha / \lambda$ instead of $\alpha / (2\lambda)$.
`cosineFilter_eq_sin_mul_corrected` proves the exact identity with $\alpha / (2\lambda)$.
-/

public section

namespace Papers.arxiv_2504_03074

open Filter Set
open scoped Topology InnerProductSpace

/-! ### Continuous cosine filter global properties -/

/-- Exact sine closed form of the continuous cosine filter at an integer number of periods,
with the $\alpha / (2\lambda)$ baseline term. -/
theorem cosineFilter_eq_sin_mul_corrected {ω : ℝ} {Np : ℕ} (hω : 0 < ω) (hNp : 1 ≤ Np)
    (α : ℝ) {lam : ℝ} (hlam0 : lam ≠ 0) (hlam1 : lam ≠ ω) (hlam2 : lam ≠ -ω) :
    Real.cosineFilter ω (waveHoltzFinalTime ω Np) α lam =
      (2 / waveHoltzFinalTime ω Np) * Real.sin (lam * waveHoltzFinalTime ω Np) *
        (lam / (lam ^ 2 - ω ^ 2) - α / (2 * lam)) := by
  set Tbar := waveHoltzFinalTime ω Np
  have hTbar : Tbar ≠ 0 := (waveHoltzFinalTime_pos hω hNp).ne'
  have hωT : ω * Tbar = 2 * Real.pi * Np := mul_waveHoltzFinalTime hω.ne' Np
  have h1 : ω - lam ≠ 0 := sub_ne_zero.mpr hlam1.symm
  have h2 : ω + lam ≠ 0 := fun h ↦ hlam2 (by linarith)
  have hsq_ne : lam ^ 2 - ω ^ 2 ≠ 0 := by
    rw [show lam ^ 2 - ω ^ 2 = -(ω - lam) * (ω + lam) by ring]
    exact mul_ne_zero (neg_ne_zero.mpr h1) h2
  have hsin_sub : Real.sin ((ω - lam) * Tbar) = -Real.sin (lam * Tbar) := by
    rw [show (ω - lam) * Tbar = -(lam * Tbar) + (Np : ℕ) * (2 * Real.pi) by linarith [hωT],
      Real.sin_add_nat_mul_two_pi, Real.sin_neg]
  have hsin_add : Real.sin ((ω + lam) * Tbar) = Real.sin (lam * Tbar) := by
    rw [show (ω + lam) * Tbar = lam * Tbar + (Np : ℕ) * (2 * Real.pi) by linarith [hωT],
      Real.sin_add_nat_mul_two_pi]
  rw [Real.cosineFilter_eq_sinc ω hTbar α lam, Real.sinc_of_ne_zero (mul_ne_zero h1 hTbar),
    Real.sinc_of_ne_zero (mul_ne_zero h2 hTbar), Real.sinc_of_ne_zero (mul_ne_zero hlam0 hTbar),
    hsin_sub, hsin_add]
  field_simp [hTbar, hlam0, h1, h2, hsq_ne]; ring

/-- Simplified sine closed form of the continuous cosine filter at $\alpha = 1/2$ in the
dimensionless variables $x = \lambda \bar{T}$ and $a = \omega \bar{T}$. -/
theorem cosineFilter_half_eq_sin_mul {ω : ℝ} {Np : ℕ} (hω : 0 < ω) (hNp : 1 ≤ Np)
    {lam : ℝ} (hlam0 : lam ≠ 0) (hlam1 : lam ≠ ω) (hlam2 : lam ≠ -ω) :
    Real.cosineFilter ω (waveHoltzFinalTime ω Np) (1 / 2) lam =
      Real.sin (lam * waveHoltzFinalTime ω Np) *
        (3 * (lam * waveHoltzFinalTime ω Np) ^ 2 + (ω * waveHoltzFinalTime ω Np) ^ 2) /
        (2 * (lam * waveHoltzFinalTime ω Np) *
          ((lam * waveHoltzFinalTime ω Np) ^ 2 - (ω * waveHoltzFinalTime ω Np) ^ 2)) := by
  rw [cosineFilter_eq_sin_mul_corrected hω hNp (1 / 2) hlam0 hlam1 hlam2]
  set Tbar := waveHoltzFinalTime ω Np
  have hTbar : Tbar ≠ 0 := (waveHoltzFinalTime_pos hω hNp).ne'
  have hsq_ne : lam ^ 2 - ω ^ 2 ≠ 0 := by
    rw [show lam ^ 2 - ω ^ 2 = (lam - ω) * (lam + ω) by ring]
    exact mul_ne_zero (sub_ne_zero.mpr hlam1) (fun h ↦ hlam2 (by linarith))
  have hsqT_ne : (lam * Tbar) ^ 2 - (ω * Tbar) ^ 2 ≠ 0 := by
    rw [show (lam * Tbar) ^ 2 - (ω * Tbar) ^ 2 = (lam ^ 2 - ω ^ 2) * Tbar ^ 2 by ring]
    exact mul_ne_zero hsq_ne (pow_ne_zero 2 hTbar)
  field_simp [hTbar, hlam0, hsq_ne, hsqT_ne]; ring

private lemma sin_div_le_one_sub_sq_div_pi_sq {x : ℝ} (hx0 : 0 ≤ x) (hxpi : x ≤ Real.pi) :
    Real.sin x ≤ x * (1 - x ^ 2 / Real.pi ^ 2) := by
  let f : ℝ → ℝ := fun t ↦ t * (1 - t ^ 2 / Real.pi ^ 2) - Real.sin t
  have hpi_pos : 0 < Real.pi := Real.pi_pos
  have hf1 : ∀ t, HasDerivAt f (1 - 3 * t ^ 2 / Real.pi ^ 2 - Real.cos t) t := fun t ↦ by
    have hpoly : HasDerivAt (fun s : ℝ ↦ s * (1 - s ^ 2 / Real.pi ^ 2))
        (1 - 3 * t ^ 2 / Real.pi ^ 2) t := by
      have h3 : HasDerivAt (fun s : ℝ ↦ s ^ 3 / Real.pi ^ 2) (3 * t ^ 2 / Real.pi ^ 2) t := by
        simpa using (hasDerivAt_pow 3 t).div_const (Real.pi ^ 2)
      rw [show (fun s : ℝ ↦ s * (1 - s ^ 2 / Real.pi ^ 2)) =
        fun s : ℝ ↦ s - s ^ 3 / Real.pi ^ 2 from funext fun s ↦ by ring]
      exact (hasDerivAt_id' t).fun_sub h3
    exact hpoly.fun_sub (Real.hasDerivAt_sin t)
  have hderiv_f : deriv f = fun t ↦ 1 - 3 * t ^ 2 / Real.pi ^ 2 - Real.cos t :=
    funext fun t ↦ (hf1 t).deriv
  have hf2 : ∀ t, HasDerivAt (deriv f) (Real.sin t - 6 * t / Real.pi ^ 2) t := fun t ↦ by
    rw [hderiv_f]
    have hsq : HasDerivAt (fun s : ℝ ↦ 3 * s ^ 2 / Real.pi ^ 2) (6 * t / Real.pi ^ 2) t := by
      convert ((hasDerivAt_pow 2 t).const_mul 3).div_const (Real.pi ^ 2) using 1; ring
    convert ((hasDerivAt_const t (1 : ℝ)).fun_sub hsq).fun_sub (Real.hasDerivAt_cos t) using 1
    ring
  have hf_diff : Differentiable ℝ f := fun t ↦ (hf1 t).differentiableAt
  have hdf_diff : Differentiable ℝ (deriv f) := fun t ↦ (hf2 t).differentiableAt
  have h6_lt : 6 / Real.pi ^ 2 < 1 :=
    (div_lt_one (sq_pos_of_pos hpi_pos)).mpr (by nlinarith [Real.pi_gt_three])
  obtain ⟨x₀, hx₀_mem, hx₀_eq⟩ := intermediate_value_Icc' hpi_pos.le
    Real.continuous_sinc.continuousOn
    (by rw [Real.sinc_pi, Real.sinc_zero]; exact ⟨by positivity, h6_lt.le⟩)
  have hx₀_pos : 0 < x₀ := lt_of_le_of_ne hx₀_mem.1 fun h ↦ by
    rw [← h, Real.sinc_zero] at hx₀_eq; linarith
  have hdf_mono : MonotoneOn (deriv f) (Icc 0 x₀) :=
    monotoneOn_of_deriv_nonneg (convex_Icc 0 x₀) hdf_diff.continuous.continuousOn
      hdf_diff.differentiableOn fun t ht ↦ by
        rw [interior_Icc] at ht; rw [(hf2 t).deriv]
        have hgt := Real.strictAntiOn_sinc_Icc ⟨ht.1.le, ht.2.le.trans hx₀_mem.2⟩ hx₀_mem ht.2
        rw [hx₀_eq, Real.sinc_of_ne_zero ht.1.ne', lt_div_iff₀ ht.1] at hgt
        linarith [show 6 / Real.pi ^ 2 * t = 6 * t / Real.pi ^ 2 by ring]
  have hf_nonneg_left : ∀ t ∈ Icc 0 x₀, 0 ≤ f t := by
    have hf_mono := monotoneOn_of_deriv_nonneg (convex_Icc 0 x₀) hf_diff.continuous.continuousOn
      hf_diff.differentiableOn fun t ht ↦ by
        rw [interior_Icc] at ht; rw [← (show deriv f 0 = 0 by rw [hderiv_f]; simp)]
        exact hdf_mono (left_mem_Icc.mpr hx₀_pos.le) ⟨ht.1.le, ht.2.le⟩ ht.1.le
    exact fun t ht ↦ by
      rw [← (show f 0 = 0 by simp [f])]; exact hf_mono (left_mem_Icc.mpr hx₀_pos.le) ht ht.1
  have hdf_anti : AntitoneOn (deriv f) (Icc x₀ Real.pi) :=
    antitoneOn_of_deriv_nonpos (convex_Icc x₀ Real.pi) hdf_diff.continuous.continuousOn
      hdf_diff.differentiableOn fun t ht ↦ by
        rw [interior_Icc] at ht; rw [(hf2 t).deriv]
        have ht_pos : 0 < t := hx₀_pos.trans ht.1
        have hlt := Real.strictAntiOn_sinc_Icc hx₀_mem ⟨ht_pos.le, ht.2.le⟩ ht.1
        rw [hx₀_eq, Real.sinc_of_ne_zero ht_pos.ne', div_lt_iff₀ ht_pos] at hlt
        linarith [show 6 / Real.pi ^ 2 * t = 6 * t / Real.pi ^ 2 by ring]
  have hf_nonneg : 0 ≤ f x := by
    rcases le_total x x₀ with hle | hge
    · exact hf_nonneg_left x ⟨hx0, hle⟩
    · by_contra hneg; push Not at hneg
      have hfx₀ := hf_nonneg_left x₀ (right_mem_Icc.mpr hx₀_pos.le)
      have hfpi : f Real.pi = 0 := by
        simp only [f, Real.sin_pi, sub_zero]; field_simp [Real.pi_ne_zero]; ring
      obtain ⟨c₀, hc₀, hc₀_eq⟩ := exists_deriv_eq_slope f
        (lt_of_le_of_ne hge fun h ↦ by subst h; linarith)
        hf_diff.continuous.continuousOn hf_diff.differentiableOn
      obtain ⟨c₁, hc₁, hc₁_eq⟩ := exists_deriv_eq_slope f
        (lt_of_le_of_ne hxpi fun h ↦ by subst h; linarith)
        hf_diff.continuous.continuousOn hf_diff.differentiableOn
      have hdc₀ : deriv f c₀ < 0 := by
        rw [hc₀_eq]; exact div_neg_of_neg_of_pos (by linarith) (by linarith [hc₀.1, hc₀.2])
      have hdc₁ : 0 < deriv f c₁ := by
        rw [hc₁_eq, hfpi]; exact div_pos (by linarith) (by linarith [hc₁.1, hc₁.2])
      linarith [hdf_anti ⟨hc₀.1.le, hc₀.2.le.trans hxpi⟩ ⟨hge.trans hc₁.1.le, hc₁.2.le⟩
        (hc₀.2.trans hc₁.1).le]
  linarith [show f x = x * (1 - x ^ 2 / Real.pi ^ 2) - Real.sin x from rfl]

private lemma sinc_le_one_sub_sq_div_pi_sq {u : ℝ} (hu : |u| ≤ Real.pi) :
    Real.sinc u ≤ 1 - u ^ 2 / Real.pi ^ 2 := by
  by_cases hu0 : u = 0
  · subst hu0; simp
  · have habs_pos : 0 < |u| := abs_pos.mpr hu0
    have hsinc_abs : Real.sinc u = Real.sinc |u| := by
      rcases le_total 0 u with h | h
      · rw [abs_of_nonneg h]
      · rw [abs_of_nonpos h, Real.sinc_neg]
    rw [hsinc_abs, Real.sinc_of_ne_zero habs_pos.ne', div_le_iff₀ habs_pos]
    simpa [mul_comm, sq_abs] using sin_div_le_one_sub_sq_div_pi_sq habs_pos.le hu

private lemma bounds_of_abs_lt_half {y : ℝ} (h : |y| < 1 / 2) : -1 / 2 ≤ y ∧ y < 1 := by
  have hlt := abs_lt.mp h; exact ⟨by linarith, by linarith⟩

private lemma cosineFilter_half_bounds_of_ne {ω : ℝ} {Np : ℕ} (hω : 0 < ω) (hNp : 1 ≤ Np)
    {lam : ℝ} (hlam : 0 ≤ lam) (hlam_ne : lam ≠ ω) :
    -1 / 2 ≤ Real.cosineFilter ω (waveHoltzFinalTime ω Np) (1 / 2) lam ∧
      Real.cosineFilter ω (waveHoltzFinalTime ω Np) (1 / 2) lam < 1 := by
  set Tbar := waveHoltzFinalTime ω Np
  have hTbar_pos : 0 < Tbar := waveHoltzFinalTime_pos hω hNp
  have hωT : ω * Tbar = 2 * Real.pi * Np := mul_waveHoltzFinalTime hω.ne' Np
  have hpi_pos : 0 < Real.pi := Real.pi_pos
  have hpi3 : (3 : ℝ) < Real.pi := Real.pi_gt_three
  have hNp_real : (1 : ℝ) ≤ Np := Nat.one_le_cast.mpr hNp
  by_cases hlam0 : lam = 0
  · rw [hlam0, Real.cosineFilter_zero_right ω hTbar_pos.ne' (1 / 2), hωT]
    have hsinc0 : Real.sinc (2 * Real.pi * (Np : ℝ)) = 0 := by
      rw [Real.sinc_of_ne_zero (by positivity),
        show 2 * Real.pi * (Np : ℝ) = ((2 * Np : ℕ) : ℝ) * Real.pi by push_cast; ring,
        Real.sin_nat_mul_pi, zero_div]
    rw [hsinc0]; norm_num
  set a := ω * Tbar
  set x := lam * Tbar
  have ha_ge : 2 * Real.pi ≤ a := by rw [show a = 2 * Real.pi * Np from hωT]; nlinarith
  have hx_pos : 0 < x := mul_pos (lt_of_le_of_ne hlam (Ne.symm hlam0)) hTbar_pos
  have hx_ne_a : x ≠ a := fun h ↦ hlam_ne (mul_right_cancel₀ hTbar_pos.ne' h)
  rw [show Real.cosineFilter ω Tbar (1 / 2) lam =
      Real.sin x * (3 * x ^ 2 + a ^ 2) / (2 * x * (x ^ 2 - a ^ 2)) from
    cosineFilter_half_eq_sin_mul hω hNp hlam0 hlam_ne (by linarith)]
  by_cases hx1 : x ≤ Real.pi
  · have hax : 0 < a ^ 2 - x ^ 2 := by nlinarith
    have hnum_nn : 0 ≤ 3 * x ^ 2 + a ^ 2 := by positivity
    refine ⟨?_, lt_of_le_of_lt (div_nonpos_of_nonneg_of_nonpos
      (mul_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi hx_pos.le hx1) hnum_nn)
      (by nlinarith)) one_pos⟩
    rw [show Real.sin x * (3 * x ^ 2 + a ^ 2) / (2 * x * (x ^ 2 - a ^ 2)) =
        -(Real.sin x * (3 * x ^ 2 + a ^ 2) / (2 * x * (a ^ 2 - x ^ 2))) by
      field_simp [hx_pos.ne', hax.ne', show x ^ 2 - a ^ 2 ≠ 0 by linarith]; ring]
    have hpoly : (1 - x ^ 2 / Real.pi ^ 2) * (3 * x ^ 2 + a ^ 2) ≤ a ^ 2 - x ^ 2 := by
      have h4 : 0 ≤ a ^ 2 - 4 * Real.pi ^ 2 := by nlinarith
      have hdiff : a ^ 2 - x ^ 2 - (1 - x ^ 2 / Real.pi ^ 2) * (3 * x ^ 2 + a ^ 2) =
          (x ^ 2 * (a ^ 2 - 4 * Real.pi ^ 2) + 3 * x ^ 4) / Real.pi ^ 2 := by
        field_simp [Real.pi_ne_zero]; ring
      linarith [show 0 ≤ (x ^ 2 * (a ^ 2 - 4 * Real.pi ^ 2) + 3 * x ^ 4) / Real.pi ^ 2 by
        positivity]
    have hfrac : Real.sin x * (3 * x ^ 2 + a ^ 2) / (2 * x * (a ^ 2 - x ^ 2)) ≤ 1 / 2 := by
      rw [div_le_iff₀ (by positivity)]
      calc Real.sin x * (3 * x ^ 2 + a ^ 2)
          ≤ x * (1 - x ^ 2 / Real.pi ^ 2) * (3 * x ^ 2 + a ^ 2) :=
        mul_le_mul_of_nonneg_right (sin_div_le_one_sub_sq_div_pi_sq hx_pos.le hx1) hnum_nn
        _ = x * ((1 - x ^ 2 / Real.pi ^ 2) * (3 * x ^ 2 + a ^ 2)) := by ring
        _ ≤ x * (a ^ 2 - x ^ 2) := mul_le_mul_of_nonneg_left hpoly hx_pos.le
        _ = 1 / 2 * (2 * x * (a ^ 2 - x ^ 2)) := by ring
    linarith
  push Not at hx1
  by_cases hx2 : x ≤ a - Real.pi
  · have hax_pos : 0 < a - x := by linarith
    have hapx_pos : 0 < a + x := by linarith
    have hsq_pos : 0 < a ^ 2 - x ^ 2 := by nlinarith
    have hfrac_pos : 0 < (3 * x ^ 2 + a ^ 2) / (2 * x * (a ^ 2 - x ^ 2)) :=
      div_pos (by positivity) (mul_pos (by positivity) hsq_pos)
    have hg_lt : (3 * x ^ 2 + a ^ 2) / (2 * x * (a ^ 2 - x ^ 2)) < 1 / 2 := by
      rw [show (3 * x ^ 2 + a ^ 2) / (2 * x * (a ^ 2 - x ^ 2)) =
          1 / (a - x) - 1 / (a + x) + 1 / (2 * x) by
        field_simp [hx_pos.ne', hax_pos.ne', hapx_pos.ne', hsq_pos.ne']; ring]
      have h1 := one_div_le_one_div_of_le hpi_pos (by linarith : Real.pi ≤ a - x)
      have h2 := one_div_le_one_div_of_le (by positivity) (by linarith : 2 * Real.pi ≤ 2 * x)
      have hsum : 1 / Real.pi + 1 / (2 * Real.pi) < 1 / 2 := by
        rw [show 1 / Real.pi + 1 / (2 * Real.pi) = 3 / (2 * Real.pi) by
          field_simp [Real.pi_ne_zero]; ring, div_lt_div_iff₀ (by positivity) two_pos]; linarith
      linarith [show (0 : ℝ) < 1 / (a + x) by positivity]
    refine bounds_of_abs_lt_half ?_
    rw [show Real.sin x * (3 * x ^ 2 + a ^ 2) / (2 * x * (x ^ 2 - a ^ 2)) =
        -(Real.sin x * ((3 * x ^ 2 + a ^ 2) / (2 * x * (a ^ 2 - x ^ 2)))) by
      field_simp [hx_pos.ne', hsq_pos.ne', show x ^ 2 - a ^ 2 ≠ 0 by linarith]; ring,
      abs_neg, abs_mul, abs_of_pos hfrac_pos]
    exact lt_of_le_of_lt (mul_le_of_le_one_left hfrac_pos.le (Real.abs_sin_le_one x)) hg_lt
  push Not at hx2
  by_cases hx3 : x ≤ a + Real.pi
  · set u := x - a
    have hu_ne : u ≠ 0 := sub_ne_zero.mpr hx_ne_a
    have hu_abs : |u| ≤ Real.pi := abs_le.mpr ⟨by linarith, by linarith⟩
    have h2au_pos : 0 < 2 * a + u := by linarith
    have hau_pos : 0 < a + u := by linarith
    have hden_ne : 2 * (a + u) * (2 * a + u) ≠ 0 := by positivity
    rw [show Real.sin x * (3 * x ^ 2 + a ^ 2) / (2 * x * (x ^ 2 - a ^ 2)) =
        Real.sinc u * (1 + u ^ 2 / (2 * (a + u) * (2 * a + u))) by
      rw [show Real.sin x = Real.sin u by
        rw [show x = u + (Np : ℕ) * (2 * Real.pi) by linarith [hωT],
          Real.sin_add_nat_mul_two_pi],
        Real.sinc_of_ne_zero hu_ne, one_add_div hden_ne, div_mul_div_comm,
        show x = a + u by ring]
      congr 1 <;> ring]
    have hsinc_nn : 0 ≤ Real.sinc u := Real.sinc_nonneg_of_abs_le_pi hu_abs
    have hfac_pos : 0 < 1 + u ^ 2 / (2 * (a + u) * (2 * a + u)) := by positivity
    refine ⟨by nlinarith, ?_⟩
    have hden_ge : 6 * Real.pi ^ 2 ≤ 2 * (a + u) * (2 * a + u) := by
      have : Real.pi ≤ a + u := by linarith
      have : 3 * Real.pi ≤ 2 * a + u := by linarith
      nlinarith
    have hfrac_le := div_le_div_of_nonneg_left (sq_nonneg u) (by positivity) hden_ge
    have h1sub_nn : 0 ≤ 1 - u ^ 2 / Real.pi ^ 2 := by
      rw [sub_nonneg, div_le_one (sq_pos_of_pos hpi_pos)]; nlinarith [abs_le.mp hu_abs]
    have hprod := mul_le_mul (sinc_le_one_sub_sq_div_pi_sq hu_abs)
      (add_le_add le_rfl hfrac_le) hfac_pos.le h1sub_nn
    set t := u ^ 2 / Real.pi ^ 2
    have ht_pos : 0 < t := div_pos (sq_pos_of_ne_zero hu_ne) (sq_pos_of_pos hpi_pos)
    have hlt1 : (1 - u ^ 2 / Real.pi ^ 2) * (1 + u ^ 2 / (6 * Real.pi ^ 2)) < 1 := by
      rw [show (1 - u ^ 2 / Real.pi ^ 2) * (1 + u ^ 2 / (6 * Real.pi ^ 2)) =
        (1 - t) * (1 + t / 6) by simp only [t]; ring]; nlinarith
    linarith
  · push Not at hx3
    have hxa_pos : 0 < x - a := by linarith
    have hxpa_pos : 0 < x + a := by linarith
    have hsq_pos : 0 < x ^ 2 - a ^ 2 := by nlinarith
    have hfrac_pos : 0 < (3 * x ^ 2 + a ^ 2) / (2 * x * (x ^ 2 - a ^ 2)) :=
      div_pos (by positivity) (mul_pos (by positivity) hsq_pos)
    have hg_lt : (3 * x ^ 2 + a ^ 2) / (2 * x * (x ^ 2 - a ^ 2)) < 1 / 2 := by
      rw [show (3 * x ^ 2 + a ^ 2) / (2 * x * (x ^ 2 - a ^ 2)) =
          1 / (x - a) + 1 / (x + a) - 1 / (2 * x) by
        field_simp [hx_pos.ne', hxa_pos.ne', hxpa_pos.ne', hsq_pos.ne']; ring]
      have h1 := one_div_le_one_div_of_le hpi_pos (by linarith : Real.pi ≤ x - a)
      have h2 := one_div_le_one_div_of_le (by positivity) (by linarith : 5 * Real.pi ≤ x + a)
      have hsum : 1 / Real.pi + 1 / (5 * Real.pi) < 1 / 2 := by
        rw [show 1 / Real.pi + 1 / (5 * Real.pi) = 6 / (5 * Real.pi) by
          field_simp [Real.pi_ne_zero]; ring, div_lt_div_iff₀ (by positivity) two_pos]; linarith
      linarith [show (0 : ℝ) < 1 / (2 * x) by positivity]
    refine bounds_of_abs_lt_half ?_
    rw [mul_div_assoc, abs_mul, abs_of_pos hfrac_pos]
    exact lt_of_le_of_lt (mul_le_of_le_one_left hfrac_pos.le (Real.abs_sin_le_one x)) hg_lt

/-- Global range of the continuous cosine filter at $\alpha = 1/2$: for every $\lambda \ge 0$,
$\beta(\lambda) \in [-1/2, 1]$. -/
theorem cosineFilter_half_mem_Icc {ω : ℝ} {Np : ℕ} (hω : 0 < ω) (hNp : 1 ≤ Np)
    {lam : ℝ} (hlam : 0 ≤ lam) :
    -1 / 2 ≤ Real.cosineFilter ω (waveHoltzFinalTime ω Np) (1 / 2) lam ∧
      Real.cosineFilter ω (waveHoltzFinalTime ω Np) (1 / 2) lam ≤ 1 := by
  by_cases h : lam = ω
  · rw [h, Real.cosineFilter_self_of_mul_eq_two_pi_mul_nat
      (Nat.lt_of_lt_of_le Nat.zero_lt_one hNp) (waveHoltzFinalTime_pos hω hNp).ne'
      (mul_waveHoltzFinalTime hω.ne' Np) (1 / 2)]; norm_num
  · have hb := cosineFilter_half_bounds_of_ne hω hNp hlam h; exact ⟨hb.1, hb.2.le⟩

/-- Strict contraction of the continuous cosine filter at $\alpha = 1/2$ away from resonance:
for every $\lambda \ge 0$ with $\lambda \neq \omega$, $|\beta(\lambda)| < 1$. -/
theorem abs_cosineFilter_half_lt_one {ω : ℝ} {Np : ℕ} (hω : 0 < ω) (hNp : 1 ≤ Np)
    {lam : ℝ} (hlam : 0 ≤ lam) (hlam_ne : lam ≠ ω) :
    |Real.cosineFilter ω (waveHoltzFinalTime ω Np) (1 / 2) lam| < 1 := by
  have hb := cosineFilter_half_bounds_of_ne hω hNp hlam hlam_ne
  exact abs_lt.mpr ⟨by linarith, hb.2⟩

private lemma tendsto_sinc_linear_atTop {a b : ℝ} (ha : a ≠ 0) :
    Tendsto (fun x : ℝ ↦ Real.sinc (a * x + b)) atTop (𝓝 0) := by
  have habs : Tendsto (fun x : ℝ ↦ |a * x + b|) atTop atTop := by
    refine tendsto_atTop_mono (f := fun x : ℝ ↦ |a| * x - |b|) (fun x ↦ ?_)
      ((tendsto_id.const_mul_atTop (abs_pos.mpr ha)).atTop_add tendsto_const_nhds)
    have h := abs_sub_abs_le_abs_sub (a * x) (-b)
    rw [sub_neg_eq_add, abs_neg, abs_mul] at h
    rcases le_total 0 x with hx | hx
    · rwa [abs_of_nonneg hx] at h
    · have : |a| * x ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (abs_nonneg a) hx
      linarith [abs_nonneg (a * x + b), abs_nonneg b]
  refine squeeze_zero_norm' ?_ (tendsto_inv_atTop_zero.comp habs)
  filter_upwards [habs.eventually_ge_atTop (1 : ℝ)] with x hx
  have hpos : 0 < |a * x + b| := by linarith
  rw [Real.norm_eq_abs, Real.sinc_of_ne_zero (abs_pos.mp hpos), abs_div, Function.comp_apply,
    inv_eq_one_div]
  exact div_le_div_of_nonneg_right (Real.abs_sin_le_one _) hpos.le

/-- Asymptotic decay of the continuous cosine filter: $\beta(\lambda) \to 0$ as
$\lambda \to +\infty$ for any nonzero integration horizon. -/
theorem tendsto_cosineFilter_atTop (ω : ℝ) {Tbar : ℝ} (hTbar : Tbar ≠ 0) (α : ℝ) :
    Tendsto (Real.cosineFilter ω Tbar α) atTop (𝓝 0) := by
  rw [show Real.cosineFilter ω Tbar α =
      fun μ ↦ Real.sinc ((-Tbar) * μ + ω * Tbar) + Real.sinc (Tbar * μ + ω * Tbar) -
        α * Real.sinc (Tbar * μ + 0) from funext fun μ ↦ by
    rw [Real.cosineFilter_eq_sinc ω hTbar α μ]; ring_nf]
  simpa using ((tendsto_sinc_linear_atTop (b := ω * Tbar) (neg_ne_zero.mpr hTbar)).add
    (tendsto_sinc_linear_atTop (b := ω * Tbar) hTbar)).sub
      ((tendsto_sinc_linear_atTop (b := 0) hTbar).const_mul α)

/-- Attainment of the maximum of $|\beta(\lambda_m)|$ along any sequence of eigenvalues
$\lambda_m \to +\infty$. -/
theorem exists_isMaxOn_abs_cosineFilter_nat {ω Tbar α : ℝ} (hTbar : Tbar ≠ 0)
    {lam : ℕ → ℝ} (hlam : Tendsto lam atTop atTop) :
    ∃ m₀ : ℕ, ∀ m : ℕ,
      |Real.cosineFilter ω Tbar α (lam m)| ≤ |Real.cosineFilter ω Tbar α (lam m₀)| := by
  let g : ℕ → ℝ := fun m ↦ |Real.cosineFilter ω Tbar α (lam m)|
  by_cases hall : ∀ m : ℕ, g m = 0
  · exact ⟨0, fun m ↦ show g m ≤ g 0 by rw [hall m, hall 0]⟩
  · push Not at hall
    obtain ⟨k, hk⟩ := hall
    have hgk_pos : 0 < g k := lt_of_le_of_ne (abs_nonneg _) (Ne.symm hk)
    have hlim : Tendsto g atTop (𝓝 0) := by
      simpa [g, abs_zero] using ((tendsto_cosineFilter_atTop ω hTbar α).comp hlam).abs
    obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp (hlim.eventually (Iio_mem_nhds hgk_pos))
    set M := max N (k + 1)
    have hkM : k ∈ Finset.range M :=
      Finset.mem_range.mpr (lt_of_lt_of_le (Nat.lt_succ_self k) (le_max_right N (k + 1)))
    obtain ⟨m₀, _, hm₀_max⟩ := Finset.exists_max_image (Finset.range M) g ⟨k, hkM⟩
    refine ⟨m₀, fun m ↦ ?_⟩
    by_cases hm : m < M
    · exact hm₀_max m (Finset.mem_range.mpr hm)
    · push Not at hm
      exact le_trans (hN m (le_trans (le_max_left N (k + 1)) hm)).le (hm₀_max k hkM)

/-! ### Continuous modal Helmholtz and wave-equation ODE -/

/-- Modal Helmholtz Fourier coefficient $\hat{u}_m = \hat{f}_m / (\omega^2 - \lambda_m^2)$. -/
noncomputable def modalHelmholtzCoeff (ω lam fHat : ℝ) : ℝ := fHat / (ω ^ 2 - lam ^ 2)

theorem modalHelmholtzCoeff_def :
    modalHelmholtzCoeff = fun ω lam fHat ↦ fHat / (ω ^ 2 - lam ^ 2) := by rfl

@[simp]
theorem modalHelmholtzCoeff_apply (ω lam fHat : ℝ) :
    modalHelmholtzCoeff ω lam fHat = fHat / (ω ^ 2 - lam ^ 2) := by rfl

/-- Exact modal solution $\hat{w}(t) = (\hat{v} - \hat{u})\cos(\lambda t) + \hat{u}\cos(\omega t)$
to the forced wave-equation initial-value problem. -/
noncomputable def modalWaveSol (ω lam vHat uHat t : ℝ) : ℝ :=
  (vHat - uHat) * Real.cos (lam * t) + uHat * Real.cos (ω * t)

theorem modalWaveSol_def :
    modalWaveSol =
      fun ω lam vHat uHat t ↦ (vHat - uHat) * Real.cos (lam * t) + uHat * Real.cos (ω * t) :=
  by rfl

@[simp]
theorem modalWaveSol_apply (ω lam vHat uHat t : ℝ) :
    modalWaveSol ω lam vHat uHat t =
      (vHat - uHat) * Real.cos (lam * t) + uHat * Real.cos (ω * t) := by rfl

/-- Initial position $\hat{w}(0) = \hat{v}$ of the modal wave solution. -/
theorem modalWaveSol_zero (ω lam vHat uHat : ℝ) : modalWaveSol ω lam vHat uHat 0 = vHat := by
  simp [modalWaveSol_apply]

/-- First time derivative of `modalWaveSol`. -/
theorem hasDerivAt_modalWaveSol (ω lam vHat uHat t : ℝ) :
    HasDerivAt (modalWaveSol ω lam vHat uHat)
      (-((vHat - uHat) * lam * Real.sin (lam * t) + uHat * ω * Real.sin (ω * t))) t := by
  have h1 : HasDerivAt (fun s : ℝ ↦ (vHat - uHat) * Real.cos (lam * s))
      (-((vHat - uHat) * lam * Real.sin (lam * t))) t := by
    convert (((hasDerivAt_id' t).const_mul lam).cos).const_mul (vHat - uHat) using 1; ring
  have h2 : HasDerivAt (fun s : ℝ ↦ uHat * Real.cos (ω * s))
      (-(uHat * ω * Real.sin (ω * t))) t := by
    convert (((hasDerivAt_id' t).const_mul ω).cos).const_mul uHat using 1; ring
  rw [show modalWaveSol ω lam vHat uHat =
      fun s ↦ (vHat - uHat) * Real.cos (lam * s) + uHat * Real.cos (ω * s) from
    funext (modalWaveSol_apply ω lam vHat uHat)]
  convert h1.fun_add h2 using 1; ring

/-- Initial velocity $\hat{w}'(0) = 0$ of the modal wave solution. -/
theorem deriv_modalWaveSol_zero (ω lam vHat uHat : ℝ) :
    deriv (modalWaveSol ω lam vHat uHat) 0 = 0 := by
  rw [(hasDerivAt_modalWaveSol ω lam vHat uHat 0).deriv]; simp

/-- Second time derivative of `modalWaveSol`. -/
theorem hasDerivAt_deriv_modalWaveSol (ω lam vHat uHat t : ℝ) :
    HasDerivAt (deriv (modalWaveSol ω lam vHat uHat))
      (-((vHat - uHat) * lam ^ 2 * Real.cos (lam * t) + uHat * ω ^ 2 * Real.cos (ω * t))) t := by
  rw [show deriv (modalWaveSol ω lam vHat uHat) =
      fun s ↦ -((vHat - uHat) * lam * Real.sin (lam * s) + uHat * ω * Real.sin (ω * s)) from
    funext fun s ↦ (hasDerivAt_modalWaveSol ω lam vHat uHat s).deriv]
  have h1 : HasDerivAt (fun s : ℝ ↦ (vHat - uHat) * lam * Real.sin (lam * s))
      ((vHat - uHat) * lam ^ 2 * Real.cos (lam * t)) t := by
    convert (((hasDerivAt_id' t).const_mul lam).sin).const_mul ((vHat - uHat) * lam) using 1; ring
  have h2 : HasDerivAt (fun s : ℝ ↦ uHat * ω * Real.sin (ω * s))
      (uHat * ω ^ 2 * Real.cos (ω * t)) t := by
    convert (((hasDerivAt_id' t).const_mul ω).sin).const_mul (uHat * ω) using 1; ring
  exact (h1.fun_add h2).neg

/-- `modalWaveSol` satisfies the forced modal wave ODE
$\hat{w}''(t) + \lambda^2 \hat{w}(t) = -\hat{f}\cos(\omega t)$ away from resonance. -/
theorem modalWaveSol_ode {ω lam : ℝ} (hlam1 : lam ≠ ω) (hlam2 : lam ≠ -ω) (vHat fHat t : ℝ) :
    deriv (deriv (modalWaveSol ω lam vHat (modalHelmholtzCoeff ω lam fHat))) t +
      lam ^ 2 * modalWaveSol ω lam vHat (modalHelmholtzCoeff ω lam fHat) t =
      -fHat * Real.cos (ω * t) := by
  have hden : ω ^ 2 - lam ^ 2 ≠ 0 := by
    rw [show ω ^ 2 - lam ^ 2 = (ω - lam) * (ω + lam) by ring]
    exact mul_ne_zero (sub_ne_zero.mpr hlam1.symm) (fun h ↦ hlam2 (by linarith))
  rw [(hasDerivAt_deriv_modalWaveSol ω lam vHat (modalHelmholtzCoeff ω lam fHat) t).deriv,
    modalWaveSol_apply, modalHelmholtzCoeff_apply]
  field_simp [hden]; ring

/-- Uniqueness of the modal forced wave-equation initial-value problem: any twice-differentiable
solution with $\hat{w}''(t) + \lambda^2 \hat{w}(t) = -\hat{f}\cos(\omega t)$, $\hat{w}(0) =
\hat{v}$, and $\hat{w}'(0) = 0$ equals `modalWaveSol`. -/
theorem modalWaveSol_unique {ω lam : ℝ} (hlam1 : lam ≠ ω) (hlam2 : lam ≠ -ω)
    (vHat fHat : ℝ) {w : ℝ → ℝ} (hw1 : Differentiable ℝ w) (hw2 : Differentiable ℝ (deriv w))
    (hode : ∀ t, deriv (deriv w) t + lam ^ 2 * w t = -fHat * Real.cos (ω * t))
    (h0 : w 0 = vHat) (hd0 : deriv w 0 = 0) :
    ∀ t, w t = modalWaveSol ω lam vHat (modalHelmholtzCoeff ω lam fHat) t := by
  let w₀ := modalWaveSol ω lam vHat (modalHelmholtzCoeff ω lam fHat)
  let y : ℝ → ℝ := fun t ↦ w t - w₀ t
  have hw₀1 : Differentiable ℝ w₀ := fun _ ↦ (hasDerivAt_modalWaveSol ..).differentiableAt
  have hw₀2 : Differentiable ℝ (deriv w₀) :=
    fun _ ↦ (hasDerivAt_deriv_modalWaveSol ..).differentiableAt
  have hy1 : Differentiable ℝ y := hw1.sub hw₀1
  have hdy : deriv y = fun t ↦ deriv w t - deriv w₀ t :=
    funext fun t ↦ ((hw1 t).hasDerivAt.fun_sub (hw₀1 t).hasDerivAt).deriv
  have hy2 : Differentiable ℝ (deriv y) := by rw [hdy]; exact hw2.sub hw₀2
  have hy_ode : ∀ t, deriv (deriv y) t + lam ^ 2 * y t = 0 := fun t ↦ by
    have hddy : deriv (deriv y) t = deriv (deriv w) t - deriv (deriv w₀) t := by
      rw [hdy]; exact ((hw2 t).hasDerivAt.fun_sub (hw₀2 t).hasDerivAt).deriv
    have h2 : deriv (deriv w₀) t + lam ^ 2 * w₀ t = -fHat * Real.cos (ω * t) :=
      modalWaveSol_ode hlam1 hlam2 vHat fHat t
    simp only [y, hddy]; linarith [hode t]
  have hy0 : y 0 = 0 := by simp [y, w₀, h0]
  have hdy0 : deriv y 0 = 0 := by rw [hdy]; simp [w₀, hd0, deriv_modalWaveSol_zero]
  suffices hy_zero : ∀ t, y t = 0 from fun t ↦ sub_eq_zero.mp (hy_zero t)
  by_cases hlam0 : lam = 0
  · have hdy_c : ∀ t, deriv y t = 0 := fun t ↦ by
      rw [is_const_of_deriv_eq_zero hy2 (fun s ↦ by simpa [hlam0] using hy_ode s) t 0, hdy0]
    exact fun t ↦ by rw [is_const_of_deriv_eq_zero hy1 hdy_c t 0, hy0]
  · let E : ℝ → ℝ := fun t ↦ (deriv y t) ^ 2 + lam ^ 2 * (y t) ^ 2
    have hE_deriv : ∀ t, HasDerivAt E 0 t := fun t ↦ by
      have h1 : HasDerivAt (fun s ↦ (deriv y s) ^ 2) (2 * deriv y t * deriv (deriv y) t) t := by
        convert (hy2 t).hasDerivAt.fun_pow 2 using 1; ring
      have h2 : HasDerivAt (fun s ↦ lam ^ 2 * (y s) ^ 2) (lam ^ 2 * (2 * y t * deriv y t)) t := by
        convert ((hy1 t).hasDerivAt.fun_pow 2).const_mul (lam ^ 2) using 1; ring
      convert h1.fun_add h2 using 1
      rw [show 2 * deriv y t * deriv (deriv y) t + lam ^ 2 * (2 * y t * deriv y t) =
        2 * deriv y t * (deriv (deriv y) t + lam ^ 2 * y t) by ring, hy_ode t, mul_zero]
    intro t
    have hEt : (deriv y t) ^ 2 + lam ^ 2 * (y t) ^ 2 = 0 := by
      change E t = 0
      rw [is_const_of_deriv_eq_zero (fun s ↦ (hE_deriv s).differentiableAt)
        (fun s ↦ (hE_deriv s).deriv) t 0]; simp [E, hy0, hdy0]
    have hsq : lam ^ 2 * (y t) ^ 2 = 0 := by
      linarith [sq_nonneg (deriv y t), mul_nonneg (sq_nonneg lam) (sq_nonneg (y t))]
    exact sq_eq_zero_iff.mp ((mul_eq_zero.mp hsq).resolve_left (pow_ne_zero 2 hlam0))

/-- Modal WaveHoltz time-filtering identity expressing one filtered wave solve in terms of
`Real.cosineFilter`. -/
theorem modalWaveHoltzFilter_eq (ω Tbar α lam vHat uHat : ℝ) :
    (2 / Tbar) * ∫ t in (0 : ℝ)..Tbar,
        (Real.cos (ω * t) - α / 2) * modalWaveSol ω lam vHat uHat t =
      (vHat - uHat) * Real.cosineFilter ω Tbar α lam +
        uHat * Real.cosineFilter ω Tbar α ω := by
  have hi : ∀ c : ℝ, IntervalIntegrable
      (fun t ↦ (Real.cos (ω * t) - α / 2) * Real.cos (c * t)) MeasureTheory.volume 0 Tbar :=
    fun c ↦ (by fun_prop : Continuous fun t ↦
      (Real.cos (ω * t) - α / 2) * Real.cos (c * t)).intervalIntegrable 0 Tbar
  simp_rw [show ∀ t : ℝ, (Real.cos (ω * t) - α / 2) * modalWaveSol ω lam vHat uHat t =
      (vHat - uHat) * ((Real.cos (ω * t) - α / 2) * Real.cos (lam * t)) +
        uHat * ((Real.cos (ω * t) - α / 2) * Real.cos (ω * t)) from
    fun t ↦ by rw [modalWaveSol_apply]; ring]
  rw [intervalIntegral.integral_add ((hi lam).const_mul _) ((hi ω).const_mul _),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    Real.cosineFilter_def, Real.cosineFilter_def]; ring

/-- Scalar modal WaveHoltz fixed-point iteration sequence $\hat{v}^{(k)}_m$. -/
noncomputable def modalWaveHoltzIter (ω Tbar α lam uHat v₀ : ℝ) : ℕ → ℝ
  | 0 => v₀
  | k + 1 =>
      (modalWaveHoltzIter ω Tbar α lam uHat v₀ k - uHat) * Real.cosineFilter ω Tbar α lam +
        uHat * Real.cosineFilter ω Tbar α ω

@[simp]
theorem modalWaveHoltzIter_zero (ω Tbar α lam uHat v₀ : ℝ) :
    modalWaveHoltzIter ω Tbar α lam uHat v₀ 0 = v₀ := by rfl

@[simp]
theorem modalWaveHoltzIter_succ (ω Tbar α lam uHat v₀ : ℝ) (k : ℕ) :
    modalWaveHoltzIter ω Tbar α lam uHat v₀ (k + 1) =
      (modalWaveHoltzIter ω Tbar α lam uHat v₀ k - uHat) * Real.cosineFilter ω Tbar α lam +
        uHat * Real.cosineFilter ω Tbar α ω := by rfl

/-- Each step of `modalWaveHoltzIter` equals the WaveHoltz time-filter integral applied to
`modalWaveSol`. -/
theorem modalWaveHoltzIter_succ_eq_filter (ω Tbar α lam uHat v₀ : ℝ) (k : ℕ) :
    modalWaveHoltzIter ω Tbar α lam uHat v₀ (k + 1) =
      (2 / Tbar) * ∫ t in (0 : ℝ)..Tbar,
        (Real.cos (ω * t) - α / 2) *
          modalWaveSol ω lam (modalWaveHoltzIter ω Tbar α lam uHat v₀ k) uHat t :=
  (modalWaveHoltzFilter_eq ω Tbar α lam (modalWaveHoltzIter ω Tbar α lam uHat v₀ k) uHat).symm

/-- Exact geometric error propagation for the modal WaveHoltz fixed-point iteration when
$\omega \bar{T} = 2\pi N_p$ with $N_p \ge 1$. -/
theorem modalWaveHoltzIter_sub_eq {ω Tbar : ℝ} {Np : ℕ} (hNp : 1 ≤ Np) (hTbar : Tbar ≠ 0)
    (hωT : ω * Tbar = 2 * Real.pi * Np) (α lam uHat v₀ : ℝ) (k : ℕ) :
    modalWaveHoltzIter ω Tbar α lam uHat v₀ k - uHat =
      Real.cosineFilter ω Tbar α lam ^ k * (v₀ - uHat) := by
  have hself := Real.cosineFilter_self_of_mul_eq_two_pi_mul_nat
    (Nat.lt_of_lt_of_le Nat.zero_lt_one hNp) hTbar hωT α
  induction k with
  | zero => simp
  | succ k ih =>
    rw [modalWaveHoltzIter_succ, hself, mul_one, add_sub_cancel_right, ih, pow_succ]; ring

/-! ### Hilbert-space WaveHoltz operator and convergence rate -/

section HilbertSpace

variable {ι : Type*} {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

private lemma l2_norm_le_mul_of_abs_le {x y : lp (fun _ : ι ↦ ℝ) 2} {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ m, |x m| ≤ C * |y m|) : ‖x‖ ≤ C * ‖y‖ := by
  have hmono : ‖x‖ ≤ ‖C • y‖ := lp.norm_mono (by norm_num : (2 : ENNReal) ≠ 0) fun m ↦ by
    change |x m| ≤ |(C • y) m|
    rw [lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, abs_mul, abs_of_nonneg hC]; exact h m
  calc ‖x‖ ≤ ‖C • y‖ := hmono
    _ = ‖C‖ * ‖y‖ := lp.norm_const_smul (by norm_num : (2 : ENNReal) ≠ 0) y
    _ = C * ‖y‖ := by rw [Real.norm_eq_abs, abs_of_nonneg hC]

private lemma memℓp_mul_of_bdd {d : ι → ℝ} {C : ℝ} (hC : 0 ≤ C) (hd : ∀ m, |d m| ≤ C)
    (f : lp (fun _ : ι ↦ ℝ) 2) : Memℓp (fun m ↦ d m * f m) 2 := by
  refine Memℓp.mono' ((lp.memℓp f).const_smul C) fun m ↦ ?_
  rw [Real.norm_eq_abs, abs_mul, Pi.smul_apply, smul_eq_mul, Real.norm_eq_abs,
    abs_mul, abs_of_nonneg hC]
  exact mul_le_mul_of_nonneg_right (hd m) (abs_nonneg (f m))

private noncomputable def l2DiagOp (d : ι → ℝ) (C : ℝ) (hC : 0 ≤ C) (hd : ∀ m, |d m| ≤ C) :
    lp (fun _ : ι ↦ ℝ) 2 →L[ℝ] lp (fun _ : ι ↦ ℝ) 2 :=
  LinearMap.mkContinuous
    { toFun := fun f ↦ ⟨fun m ↦ d m * f m, memℓp_mul_of_bdd hC hd f⟩
      map_add' := fun f g ↦ by ext m; change d m * (f m + g m) = d m * f m + d m * g m; ring
      map_smul' := fun c f ↦ by ext m; change d m * (c * f m) = c * (d m * f m); ring }
    C fun f ↦ l2_norm_le_mul_of_abs_le hC fun m ↦ by
      change |d m * f m| ≤ C * |f m|
      rw [abs_mul]; exact mul_le_mul_of_nonneg_right (hd m) (abs_nonneg _)

private lemma l2DiagOp_apply (d : ι → ℝ) (C : ℝ) (hC : 0 ≤ C) (hd : ∀ m, |d m| ≤ C)
    (f : lp (fun _ : ι ↦ ℝ) 2) (m : ι) : l2DiagOp d C hC hd f m = d m * f m := rfl

/-- Bounded linear WaveHoltz operator $S : H \to_L H$ acting diagonally in an orthonormal
Hilbert basis with eigenvalues $\beta(\lambda_m; \omega, \bar{T}, \alpha)$. -/
noncomputable def waveHoltzLinOp (b : HilbertBasis ι ℝ H) (ω Tbar α : ℝ) (lam : ι → ℝ) :
    H →L[ℝ] H :=
  b.repr.symm.toLinearIsometry.toContinuousLinearMap.comp
    ((l2DiagOp (fun m ↦ Real.cosineFilter ω Tbar α (lam m)) (2 + |α|) (by positivity)
      (fun m ↦ Real.abs_cosineFilter_le ω Tbar α (lam m))).comp
      b.repr.toLinearIsometry.toContinuousLinearMap)

/-- Diagonal action of `waveHoltzLinOp` in Hilbert-basis coordinates. -/
@[simp]
theorem waveHoltzLinOp_repr_apply (b : HilbertBasis ι ℝ H) (ω Tbar α : ℝ) (lam : ι → ℝ)
    (v : H) (m : ι) :
    b.repr (waveHoltzLinOp b ω Tbar α lam v) m =
      Real.cosineFilter ω Tbar α (lam m) * b.repr v m := by
  simp only [waveHoltzLinOp, ContinuousLinearMap.comp_apply,
    LinearIsometry.coe_toContinuousLinearMap, LinearIsometryEquiv.coe_toLinearIsometry,
    LinearIsometryEquiv.apply_symm_apply]
  exact l2DiagOp_apply _ _ _ _ (b.repr v) m

/-- Eigenvalue action of `waveHoltzLinOp` on each Hilbert-basis vector. -/
theorem waveHoltzLinOp_basis (b : HilbertBasis ι ℝ H) (ω Tbar α : ℝ) (lam : ι → ℝ) (m : ι) :
    waveHoltzLinOp b ω Tbar α lam (b m) = Real.cosineFilter ω Tbar α (lam m) • b m := by
  classical
  apply b.repr.injective; ext j
  rw [waveHoltzLinOp_repr_apply, map_smul, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul,
    b.repr_self, lp.single_apply, Pi.single_apply]
  split_ifs with h
  · subst h; ring
  · simp

/-- Symmetry of the WaveHoltz operator with respect to the real inner product. -/
theorem waveHoltzLinOp_isSymmetric (b : HilbertBasis ι ℝ H) (ω Tbar α : ℝ) (lam : ι → ℝ) :
    ∀ x y : H,
      ⟪waveHoltzLinOp b ω Tbar α lam x, y⟫_ℝ = ⟪x, waveHoltzLinOp b ω Tbar α lam y⟫_ℝ := by
  intro x y
  rw [← b.repr.inner_map_map (waveHoltzLinOp b ω Tbar α lam x) y,
    ← b.repr.inner_map_map x (waveHoltzLinOp b ω Tbar α lam y),
    lp.inner_eq_tsum, lp.inner_eq_tsum]
  refine tsum_congr fun m ↦ ?_
  simp only [waveHoltzLinOp_repr_apply, RCLike.inner_apply, conj_trivial]; ring

/-- `LinearMap.IsSymmetric` view of `waveHoltzLinOp`. -/
theorem waveHoltzLinOp_toLinearMap_isSymmetric (b : HilbertBasis ι ℝ H) (ω Tbar α : ℝ)
    (lam : ι → ℝ) : (waveHoltzLinOp b ω Tbar α lam).toLinearMap.IsSymmetric :=
  waveHoltzLinOp_isSymmetric b ω Tbar α lam

/-- Coordinate formula for powers of `waveHoltzLinOp`. -/
@[simp]
theorem waveHoltzLinOp_pow_repr_apply (b : HilbertBasis ι ℝ H) (ω Tbar α : ℝ) (lam : ι → ℝ)
    (k : ℕ) (v : H) (m : ι) :
    b.repr ((waveHoltzLinOp b ω Tbar α lam ^ k) v) m =
      Real.cosineFilter ω Tbar α (lam m) ^ k * b.repr v m := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply,
      waveHoltzLinOp_repr_apply, ih, pow_succ']; ring

/-- Action of powers of `waveHoltzLinOp` on each Hilbert-basis vector. -/
theorem waveHoltzLinOp_pow_basis (b : HilbertBasis ι ℝ H) (ω Tbar α : ℝ) (lam : ι → ℝ)
    (k : ℕ) (m : ι) :
    (waveHoltzLinOp b ω Tbar α lam ^ k) (b m) =
      Real.cosineFilter ω Tbar α (lam m) ^ k • b m := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply, ih, map_smul,
      waveHoltzLinOp_basis, smul_smul, mul_comm, ← pow_succ']

/-- Exact operator norm of `waveHoltzLinOp` when the filter modulus attains its maximum. -/
theorem waveHoltzLinOp_norm_eq (b : HilbertBasis ι ℝ H) (ω Tbar α : ℝ) (lam : ι → ℝ)
    {m₀ : ι} (hmax : ∀ m : ι, |Real.cosineFilter ω Tbar α (lam m)| ≤
      |Real.cosineFilter ω Tbar α (lam m₀)|) :
    ‖waveHoltzLinOp b ω Tbar α lam‖ = |Real.cosineFilter ω Tbar α (lam m₀)| := by
  set S := waveHoltzLinOp b ω Tbar α lam
  set μ := |Real.cosineFilter ω Tbar α (lam m₀)|
  refine le_antisymm ?_ ?_
  · refine ContinuousLinearMap.opNorm_le_bound S (abs_nonneg _) fun v ↦ ?_
    rw [← b.repr.norm_map (S v), ← b.repr.norm_map v]
    refine l2_norm_le_mul_of_abs_le (abs_nonneg _) fun m ↦ ?_
    rw [waveHoltzLinOp_repr_apply, abs_mul]
    exact mul_le_mul_of_nonneg_right (hmax m) (abs_nonneg _)
  · have hle := ContinuousLinearMap.le_opNorm S (b m₀)
    rwa [waveHoltzLinOp_basis, norm_smul, Real.norm_eq_abs, b.orthonormal.1 m₀, mul_one,
      mul_one] at hle

/-- Hilbert-space affine WaveHoltz fixed-point iteration $v^{(k+1)} = S v^{(k)} + (u - S u)$
with fixed point $u$. -/
noncomputable def waveHoltzAffineIter (b : HilbertBasis ι ℝ H) (ω Tbar α : ℝ) (lam : ι → ℝ)
    (u v₀ : H) : ℕ → H
  | 0 => v₀
  | k + 1 =>
      waveHoltzLinOp b ω Tbar α lam (waveHoltzAffineIter b ω Tbar α lam u v₀ k) +
        (u - waveHoltzLinOp b ω Tbar α lam u)

@[simp]
theorem waveHoltzAffineIter_zero (b : HilbertBasis ι ℝ H) (ω Tbar α : ℝ) (lam : ι → ℝ)
    (u v₀ : H) : waveHoltzAffineIter b ω Tbar α lam u v₀ 0 = v₀ := by rfl

@[simp]
theorem waveHoltzAffineIter_succ (b : HilbertBasis ι ℝ H) (ω Tbar α : ℝ) (lam : ι → ℝ)
    (u v₀ : H) (k : ℕ) :
    waveHoltzAffineIter b ω Tbar α lam u v₀ (k + 1) =
      waveHoltzLinOp b ω Tbar α lam (waveHoltzAffineIter b ω Tbar α lam u v₀ k) +
        (u - waveHoltzLinOp b ω Tbar α lam u) := by rfl

/-- Exact error propagation $v^{(k)} - u = S^k (v^{(0)} - u)$ for the Hilbert-space WaveHoltz
fixed-point iteration. -/
theorem waveHoltzAffineIter_sub_eq (b : HilbertBasis ι ℝ H) (ω Tbar α : ℝ) (lam : ι → ℝ)
    (u v₀ : H) (k : ℕ) :
    waveHoltzAffineIter b ω Tbar α lam u v₀ k - u =
      (waveHoltzLinOp b ω Tbar α lam ^ k) (v₀ - u) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [waveHoltzAffineIter_succ, pow_succ', ContinuousLinearMap.mul_def,
      ContinuousLinearMap.comp_apply, ← ih,
      show waveHoltzLinOp b ω Tbar α lam (waveHoltzAffineIter b ω Tbar α lam u v₀ k) +
        (u - waveHoltzLinOp b ω Tbar α lam u) - u =
        waveHoltzLinOp b ω Tbar α lam (waveHoltzAffineIter b ω Tbar α lam u v₀ k) -
          waveHoltzLinOp b ω Tbar α lam u by abel, ← map_sub]

/-- Coordinatewise agreement between `waveHoltzAffineIter` and `modalWaveHoltzIter` when
$\omega \bar{T} = 2\pi N_p$ with $N_p \ge 1$. -/
theorem waveHoltzAffineIter_repr_eq_modalWaveHoltzIter (b : HilbertBasis ι ℝ H)
    {ω Tbar : ℝ} {Np : ℕ} (hNp : 1 ≤ Np) (hTbar : Tbar ≠ 0)
    (hωT : ω * Tbar = 2 * Real.pi * Np) (α : ℝ) (lam : ι → ℝ) (u v₀ : H) (k : ℕ) (m : ι) :
    b.repr (waveHoltzAffineIter b ω Tbar α lam u v₀ k) m =
      modalWaveHoltzIter ω Tbar α (lam m) (b.repr u m) (b.repr v₀ m) k := by
  have hsub := congrArg (fun z ↦ b.repr z m) (waveHoltzAffineIter_sub_eq b ω Tbar α lam u v₀ k)
  rw [map_sub, lp.coeFn_sub, Pi.sub_apply, waveHoltzLinOp_pow_repr_apply, map_sub,
    lp.coeFn_sub, Pi.sub_apply] at hsub
  linarith [modalWaveHoltzIter_sub_eq hNp hTbar hωT α (lam m) (b.repr u m) (b.repr v₀ m) k]

/-- Convergence rate of the WaveHoltz fixed-point iteration for an arbitrary indexed spectrum
whose filter modulus attains a maximum strictly below $1$. -/
theorem waveHoltz_fpi_convergence_rate_of_isMax (b : HilbertBasis ι ℝ H)
    (ω Tbar α : ℝ) (lam : ι → ℝ) (u : H)
    (hmax : ∃ m₀ : ι,
      (∀ m : ι, |Real.cosineFilter ω Tbar α (lam m)| ≤
        |Real.cosineFilter ω Tbar α (lam m₀)|) ∧
      |Real.cosineFilter ω Tbar α (lam m₀)| < 1) :
    let μ := ⨆ m : ι, |Real.cosineFilter ω Tbar α (lam m)|
    (∃ m₀ : ι, μ = |Real.cosineFilter ω Tbar α (lam m₀)|) ∧
      (0 ≤ μ ∧ μ < 1) ∧
      ‖waveHoltzLinOp b ω Tbar α lam‖ = μ ∧
      (∀ v₀ k, ‖waveHoltzAffineIter b ω Tbar α lam u v₀ k - u‖ ≤ μ ^ k * ‖v₀ - u‖) ∧
      (∃ v₀ : H, v₀ ≠ u ∧
        ∀ k : ℕ, ‖waveHoltzAffineIter b ω Tbar α lam u v₀ k - u‖ = μ ^ k * ‖v₀ - u‖) ∧
      (∀ v₀ : H, Tendsto (waveHoltzAffineIter b ω Tbar α lam u v₀) atTop (𝓝 u)) := by
  obtain ⟨m₀, hm₀_max, hm₀_lt⟩ := hmax
  have : Nonempty ι := ⟨m₀⟩
  set S := waveHoltzLinOp b ω Tbar α lam
  set μ := ⨆ m : ι, |Real.cosineFilter ω Tbar α (lam m)|
  have hμ_eq : μ = |Real.cosineFilter ω Tbar α (lam m₀)| :=
    le_antisymm (ciSup_le hm₀_max)
      (le_ciSup ⟨|Real.cosineFilter ω Tbar α (lam m₀)|, forall_mem_range.mpr hm₀_max⟩ m₀)
  have hμ_nn : 0 ≤ μ := by rw [hμ_eq]; exact abs_nonneg _
  have hμ_lt : μ < 1 := by rwa [hμ_eq]
  have hnorm : ‖S‖ = μ := by rw [hμ_eq]; exact waveHoltzLinOp_norm_eq b ω Tbar α lam hm₀_max
  have hbound : ∀ v₀ k, ‖waveHoltzAffineIter b ω Tbar α lam u v₀ k - u‖ ≤ μ ^ k * ‖v₀ - u‖ := by
    intro v₀ k; rw [waveHoltzAffineIter_sub_eq]
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ', ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply]
      calc ‖S ((S ^ k) (v₀ - u))‖ ≤ ‖S‖ * ‖(S ^ k) (v₀ - u)‖ := ContinuousLinearMap.le_opNorm S _
        _ = μ * ‖(S ^ k) (v₀ - u)‖ := by rw [hnorm]
        _ ≤ μ * (μ ^ k * ‖v₀ - u‖) := mul_le_mul_of_nonneg_left ih hμ_nn
        _ = μ ^ (k + 1) * ‖v₀ - u‖ := by rw [pow_succ']; ring
  have hsharp : ∃ v₀ : H, v₀ ≠ u ∧
      ∀ k : ℕ, ‖waveHoltzAffineIter b ω Tbar α lam u v₀ k - u‖ = μ ^ k * ‖v₀ - u‖ := by
    refine ⟨u + b m₀, fun h ↦ ?_, fun k ↦ ?_⟩
    · have h0 : b m₀ = 0 := by simpa using congrArg (fun z ↦ z - u) h
      have h1 : ‖b m₀‖ = 1 := b.orthonormal.1 m₀
      rw [h0, norm_zero] at h1; norm_num at h1
    · rw [waveHoltzAffineIter_sub_eq, add_sub_cancel_left, waveHoltzLinOp_pow_basis,
        norm_smul, Real.norm_eq_abs, abs_pow, hμ_eq, b.orthonormal.1 m₀, mul_one]
  have htend : ∀ v₀ : H,
      Tendsto (waveHoltzAffineIter b ω Tbar α lam u v₀) atTop (𝓝 u) := fun v₀ ↦ by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero (fun _ ↦ norm_nonneg _) (hbound v₀) ?_
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hμ_nn hμ_lt).mul_const ‖v₀ - u‖
  exact ⟨⟨m₀, hμ_eq⟩, ⟨hμ_nn, hμ_lt⟩, hnorm, hbound, hsharp, htend⟩

/-- WaveHoltz fixed-point iteration convergence rate for an elliptic operator with nonnegative
eigenvalues $\lambda_m \to +\infty$ avoiding the carrier frequency $\omega$, at $\alpha = 1/2$. -/
theorem waveHoltz_fpi_convergence_rate (b : HilbertBasis ℕ ℝ H)
    {ω : ℝ} {Np : ℕ} (hω : 0 < ω) (hNp : 1 ≤ Np)
    {lam : ℕ → ℝ} (hlam_nonneg : ∀ m, 0 ≤ lam m) (hlam_ne : ∀ m, lam m ≠ ω)
    (hlam_tendsto : Tendsto lam atTop atTop) (u : H) :
    let Tbar := waveHoltzFinalTime ω Np
    let μ := ⨆ m : ℕ, |Real.cosineFilter ω Tbar (1 / 2) (lam m)|
    (∃ m₀ : ℕ, μ = |Real.cosineFilter ω Tbar (1 / 2) (lam m₀)|) ∧
      (0 ≤ μ ∧ μ < 1) ∧
      ‖waveHoltzLinOp b ω Tbar (1 / 2) lam‖ = μ ∧
      (∀ v₀ k, ‖waveHoltzAffineIter b ω Tbar (1 / 2) lam u v₀ k - u‖ ≤ μ ^ k * ‖v₀ - u‖) ∧
      (∃ v₀ : H, v₀ ≠ u ∧
        ∀ k : ℕ, ‖waveHoltzAffineIter b ω Tbar (1 / 2) lam u v₀ k - u‖ = μ ^ k * ‖v₀ - u‖) ∧
      (∀ v₀ : H, Tendsto (waveHoltzAffineIter b ω Tbar (1 / 2) lam u v₀) atTop (𝓝 u)) := by
  obtain ⟨m₀, hm₀⟩ := exists_isMaxOn_abs_cosineFilter_nat (ω := ω) (α := 1 / 2)
    (waveHoltzFinalTime_pos hω hNp).ne' hlam_tendsto
  exact waveHoltz_fpi_convergence_rate_of_isMax b ω (waveHoltzFinalTime ω Np) (1 / 2) lam u
    ⟨m₀, hm₀, abs_cosineFilter_half_lt_one hω hNp (hlam_nonneg m₀) (hlam_ne m₀)⟩

end HilbertSpace

/-! ### Intended-domain non-vacuity witness: 1D Dirichlet Laplacian on $[0, 2\pi]$ -/

/-- Non-vacuity witness instantiating `waveHoltz_fpi_convergence_rate` on infinite-dimensional
$\ell^2(\mathbb{N}, \mathbb{R})$ with the 1D Dirichlet Laplacian spectrum $\lambda_m = (m + 1)/2$
on $[0, 2\pi]$ at $\omega = 5/4$, $N_p = 1$, establishing a contraction rate $\mu \in (0, 1)$. -/
theorem waveHoltz_dirichlet1D_witness (u : lp (fun _ : ℕ ↦ ℝ) 2) :
    let b : HilbertBasis ℕ ℝ (lp (fun _ : ℕ ↦ ℝ) 2) :=
      HilbertBasis.ofRepr (LinearIsometryEquiv.refl ℝ _)
    let lam : ℕ → ℝ := fun m ↦ ((m + 1 : ℕ) : ℝ) / 2
    let Tbar := waveHoltzFinalTime (5 / 4) 1
    let μ := ⨆ m : ℕ, |Real.cosineFilter (5 / 4) Tbar (1 / 2) (lam m)|
    (0 < μ ∧ μ < 1) ∧
      ‖waveHoltzLinOp b (5 / 4) Tbar (1 / 2) lam‖ = μ ∧
      (∀ v₀ : lp (fun _ : ℕ ↦ ℝ) 2,
        Tendsto (waveHoltzAffineIter b (5 / 4) Tbar (1 / 2) lam u v₀) atTop (𝓝 u)) := by
  let b : HilbertBasis ℕ ℝ (lp (fun _ : ℕ ↦ ℝ) 2) :=
    HilbertBasis.ofRepr (LinearIsometryEquiv.refl ℝ _)
  let lam : ℕ → ℝ := fun m ↦ ((m + 1 : ℕ) : ℝ) / 2
  set Tbar := waveHoltzFinalTime (5 / 4) 1
  have hω : (0 : ℝ) < 5 / 4 := by norm_num
  have hNp : 1 ≤ (1 : ℕ) := le_rfl
  have hlam_ne : ∀ m : ℕ, lam m ≠ 5 / 4 := fun m hm ↦ by
    have hnat : 2 * (m + 1) = 5 := by
      exact_mod_cast (show (2 : ℝ) * ((m + 1 : ℕ) : ℝ) = 5 by simp only [lam] at hm; linarith)
    omega
  have hlam_tendsto : Tendsto lam atTop atTop := by
    have h1 := (tendsto_natCast_atTop_atTop (R := ℝ)).comp (tendsto_add_atTop_nat 1)
    simpa [lam, div_eq_mul_inv] using h1.atTop_mul_const (by norm_num : (0 : ℝ) < 2⁻¹)
  obtain ⟨_, ⟨_, hμ_lt⟩, hnorm, _, _, htend⟩ :=
    waveHoltz_fpi_convergence_rate b hω hNp (fun _ ↦ by positivity) hlam_ne hlam_tendsto u
  have hμ_pos : 0 < ⨆ m : ℕ, |Real.cosineFilter (5 / 4) Tbar (1 / 2) (lam m)| := by
    have hbdd : BddAbove (range fun m : ℕ ↦ |Real.cosineFilter (5 / 4) Tbar (1 / 2) (lam m)|) :=
      ⟨2 + |(1 / 2 : ℝ)|, forall_mem_range.mpr fun _ ↦ Real.abs_cosineFilter_le ..⟩
    have hle : |Real.cosineFilter (5 / 4) Tbar (1 / 2) 1| ≤
        ⨆ m : ℕ, |Real.cosineFilter (5 / 4) Tbar (1 / 2) (lam m)| := by
      simpa [lam] using le_ciSup hbdd 1
    have hβ1 := cosineFilter_half_eq_sin_mul hω hNp (lam := 1) (by norm_num) (by norm_num)
      (by norm_num)
    rw [show (1 : ℝ) * Tbar = 8 * Real.pi / 5 by simp [Tbar]; ring,
      show (5 / 4 : ℝ) * Tbar = 2 * Real.pi by simp [Tbar]; ring] at hβ1
    have hsin_neg : Real.sin (8 * Real.pi / 5) < 0 := by
      rw [show 8 * Real.pi / 5 = 2 * Real.pi - 2 * Real.pi / 5 by ring, Real.sin_two_pi_sub]
      linarith [Real.sin_pos_of_pos_of_lt_pi (by positivity)
        (by linarith [Real.pi_pos] : 2 * Real.pi / 5 < Real.pi)]
    have hpos1 : 0 < Real.cosineFilter (5 / 4) Tbar (1 / 2) 1 := by
      rw [hβ1]
      exact div_pos_of_neg_of_neg (mul_neg_of_neg_of_pos hsin_neg (by positivity))
        (mul_neg_of_pos_of_neg (by positivity) (by nlinarith [Real.pi_pos]))
    exact lt_of_lt_of_le (lt_of_lt_of_le hpos1 (le_abs_self _)) hle
  exact ⟨⟨hμ_pos, hμ_lt⟩, hnorm, htend⟩

end Papers.arxiv_2504_03074
