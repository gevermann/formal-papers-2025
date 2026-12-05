module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Liang Chen, "A Law of Emergence: Maximum
   Causal Power at the Mesoscale", arXiv:2508.12016 (v1), https://arxiv.org/abs/2508.12016.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2508_12016.GaussianChannel

import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Topology.Order.IntermediateValue

/-!
# The Middle-Scale Peak Theorem

This module formalizes the derivative analysis, locality-limited response decay, and the
Middle-Scale Peak Theorem (for the signal-to-noise lower bound, single-block `effectiveInfoBits`,
and spatially extended multi-block `perBlockEffectiveInfoBits` of the linear Gaussian channel,
including global uniqueness at a sign-change scale) from `arXiv:2508.12016v1` (see
`Papers.«arxiv-2508.12016».LocalResponseModel` for the canonical finite-range local-interaction
response profile):

1. **Derivative Factorization of the Signal-to-Noise Proxy**: For $f(\ell) = s(\ell)^2 \ell^d$ and
   $\ell > 0$,
   $$\frac{df}{d\ell} = 2 s(\ell) s'(\ell) \ell^d + s(\ell)^2 d \ell^{d-1}
   = s(\ell) \ell^{d-1} (2 \ell s'(\ell) + d s(\ell)),$$
   so when $s(\ell) > 0$, the sign of $f'(\ell)$ coincides with the sign of the derivative factor
   $g(\ell) = 2 \ell s'(\ell) + d s(\ell)$. Furthermore, under the normalized substitution
   $s(\ell) = h(\ell) \ell^{-d/2}$, the derivative of $s$ equals
   $h'(\ell) \ell^{-d/2} - (d/2) h(\ell) \ell^{-d/2 - 1}$ and the $+d s(\ell)$ term cancels
   identically to yield $g(\ell) = 2 h'(\ell) \ell^{1 - d/2}$.
2. **Locality-Limited Response Decay**: Any power-law response $s(\ell) = c \ell^{-\alpha}$ with
   decay exponent $\alpha > d / 2$ satisfies $s(\ell) = o(\ell^{-d/2})$ as $\ell \to \infty$, and
   any response satisfying $\lim_{\ell \to \infty} s(\ell) \ell^{d/2} = 0$ forces both
   $\lim_{\ell \to \infty} f(\ell) = 0$ and
   $\lim_{\ell \to \infty} \mathrm{mesoscaleEILowerBound}(C, d, s, \ell) = 0$.
3. **The Middle-Scale Peak Theorem**:
   - *Intermediate Value Theorem critical-point existence*: if $g(\ell_1) > 0$ at a small scale
     $\ell_1 > 0$ and $g(\ell_2) < 0$ at a large scale $\ell_2 > \ell_1$, then for any
     continuously differentiable positive response $s$ on $[\ell_1, \ell_2]$, there exists an
     interior mesoscale $\ell^* \in (\ell_1, \ell_2)$ with $g(\ell^*) = 0$ and $f'(\ell^*) = 0$.
   - *Extreme Value Theorem interior global maximum*: for any continuous response $s$ on
     $[\ell_0, \infty)$ ($\ell_0 > 0$) with small-scale noise-averaging gain (either
     $f(\ell_0) < f(\ell_1)$ for some $\ell_1 > \ell_0$, or $s(\ell_0) > 0$ and
     $2 \ell_0 s'(\ell_0) + d s(\ell_0) > 0$) and faster-than-$\ell^{-d/2}$ decay
     $\lim_{\ell \to \infty} s(\ell) \ell^{d/2} = 0$, both $f(\ell)$ and
     $\underline{\mathrm{EI}}(\ell) = \frac{1}{2}\log_2(1 + C s(\ell)^2 \ell^d)$ ($C > 0$)—and
     equivalently the actual `effectiveInfoBits` of `linearGaussianKernel` and multi-block
     `perBlockEffectiveInfoBits` of `productLinearGaussianKernel` under the continuous MaxEnt
     Gaussian interventions `gaussianReal 0 V₀.toNNReal` and
     `Measure.pi fun _ ↦ gaussianReal 0 V₀.toNNReal`—attain an interior global maximum at a
     mesoscale $\ell^* \in (\ell_0, \infty)$ strictly exceeding the boundary value at $\ell_0$ and
     the asymptotic limit $0$, with $f'(\ell^*) = 0$ and (when $s$ is differentiable at $\ell^*$)
     $2 \ell^* s'(\ell^*) + d s(\ell^*) = 0$.
   - *Strict global maximum from derivative-factor sign change*: whenever $s(\ell) > 0$ on
     $(0, \infty)$ with $g(\ell) > 0$ on $(0, \ell^*)$ and $g(\ell) < 0$ on $(\ell^*, \infty)$,
     `mesoscaleEILowerBound C d s`, `effectiveInfoBits`, and multi-block
     `perBlockEffectiveInfoBits` are strictly increasing on $(0, \ell^*]$, strictly decreasing on
     $[\ell^*, \infty)$, and uniquely maximized at $\ell^*$.

## Main declarations

- `Papers.«arxiv-2508.12016».snrDerivFactor`,
  `Papers.«arxiv-2508.12016».hasDerivAt_snrProxy`,
  `Papers.«arxiv-2508.12016».hasDerivAt_snrProxy_factored`,
  `Papers.«arxiv-2508.12016».snrProxy_deriv_pos_iff`,
  `Papers.«arxiv-2508.12016».snrProxy_deriv_neg_iff`,
  `Papers.«arxiv-2508.12016».snrProxy_deriv_eq_zero_iff`,
  `Papers.«arxiv-2508.12016».hasDerivAt_of_normalizedResponse`,
  `Papers.«arxiv-2508.12016».snrDerivFactor_of_normalizedResponse`
- `Papers.«arxiv-2508.12016».tendsto_powerLaw_mul_rpow_half_atTop`,
  `Papers.«arxiv-2508.12016».tendsto_snrProxy_atTop_zero_of_decay`,
  `Papers.«arxiv-2508.12016».tendsto_mesoscaleEILowerBound_atTop_zero_of_decay`
- `Papers.«arxiv-2508.12016».exists_interior_critical_point_snrProxy`,
  `Papers.«arxiv-2508.12016».exists_gt_snrProxy_lt_of_snrDerivFactor_pos`,
  `Papers.«arxiv-2508.12016».middle_scale_peak_snrProxy`,
  `Papers.«arxiv-2508.12016».middle_scale_peak_mesoscaleEILowerBound`,
  `Papers.«arxiv-2508.12016».middle_scale_peak_of_snrDerivFactor_pos`,
  `Papers.«arxiv-2508.12016».middle_scale_peak_effectiveInfoBits`,
  `Papers.«arxiv-2508.12016».middle_scale_peak_perBlockEffectiveInfoBits`,
  `Papers.«arxiv-2508.12016».strict_global_max_of_snrDerivFactor_sign_change`,
  `Papers.«arxiv-2508.12016».strict_global_max_effectiveInfoBits_of_snrDerivFactor_sign_change`,
  and (in `Papers.«arxiv-2508.12016»`)
  `strict_global_max_perBlockEffectiveInfoBits_of_snrDerivFactor_sign_change`

## Source correspondence

Corresponds to `main.tex` (`arXiv:2508.12016v1`):
- Section 3.2, Assumption A2 (line 139) and Appendix A, Lemma 2 (lines 296–298):
  `tendsto_powerLaw_mul_rpow_half_atTop`, `tendsto_snrProxy_atTop_zero_of_decay`,
  `tendsto_mesoscaleEILowerBound_atTop_zero_of_decay`.
- Section 3.3, Theorem 1 (lines 144–157) and Appendix A, Equation (5) and Proof of Theorem 1
  (lines 300–311): `snrDerivFactor`, `hasDerivAt_snrProxy`, `hasDerivAt_snrProxy_factored`,
  `snrProxy_deriv_pos_iff`, `snrProxy_deriv_neg_iff`, `snrProxy_deriv_eq_zero_iff`,
  `hasDerivAt_of_normalizedResponse`, `snrDerivFactor_of_normalizedResponse`,
  `exists_interior_critical_point_snrProxy`, `middle_scale_peak_snrProxy`,
  `middle_scale_peak_mesoscaleEILowerBound`, `middle_scale_peak_of_snrDerivFactor_pos`,
  `middle_scale_peak_effectiveInfoBits`, `middle_scale_peak_perBlockEffectiveInfoBits`,
  `strict_global_max_of_snrDerivFactor_sign_change`,
  `strict_global_max_effectiveInfoBits_of_snrDerivFactor_sign_change`,
  `strict_global_max_perBlockEffectiveInfoBits_of_snrDerivFactor_sign_change`.

## Formalization Notes

See `Papers/arxiv-2508.12016/README.md` (`## Formalization Notes`) and
`Papers.«arxiv-2508.12016».ModelsAndErrata` for the explicit small-scale coherence hypothesis from
Appendix A line 307 used in Theorem 1, the local-propagation response profile in Lemma 2, and the
Gaussian-input condition in Equation (3).
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped Topology

namespace Papers.arxiv_2508_12016

/-! ### Appendix A Equation (5): Derivative Factorization of the Signal-to-Noise Proxy -/

section DerivativeFactorization

/-- The derivative sign factor $g(\ell) = 2 \ell s'(\ell) + d s(\ell)$ governing the derivative
$\frac{df}{d\ell} = s(\ell) \ell^{d-1} g(\ell)$ of $f(\ell) = s(\ell)^2 \ell^d$. -/
def snrDerivFactor (d : ℝ) (s_l s'_l l : ℝ) : ℝ :=
  2 * l * s'_l + d * s_l

/-- Definitional unfolding of `snrDerivFactor`. -/
theorem snrDerivFactor_def (d : ℝ) (s_l s'_l l : ℝ) :
    snrDerivFactor d s_l s'_l l = 2 * l * s'_l + d * s_l := by
  rfl

@[simp, grind =]
theorem snrDerivFactor_apply (d : ℝ) (s_l s'_l l : ℝ) :
    snrDerivFactor d s_l s'_l l = 2 * l * s'_l + d * s_l := by
  rfl

/-- **Derivative of $f(\ell) = s(\ell)^2 \ell^d$ (Appendix A Equation 5, expanded form)**: for
$\ell > 0$ and `HasDerivAt s s'_l l`,
$\frac{df}{d\ell} = 2 s(\ell) s'_\ell \ell^d + s(\ell)^2 d \ell^{d-1}$. -/
theorem hasDerivAt_snrProxy (d : ℝ) {s : ℝ → ℝ} {s'_l l : ℝ} (hl : 0 < l)
    (hs : HasDerivAt s s'_l l) :
    HasDerivAt (snrProxy d s) (2 * s l * s'_l * l ^ d + s l ^ 2 * d * l ^ (d - 1)) l := by
  have hfun : snrProxy d s = fun x ↦ s x ^ 2 * x ^ d := by
    funext x; exact snrProxy_def d s x
  rw [hfun]
  have hs2 : HasDerivAt (fun x ↦ s x ^ 2) (2 * s l * s'_l) l := by
    have hsq : (fun x ↦ s x ^ 2) = fun x ↦ s x * s x := by funext x; ring
    rw [hsq]
    exact (hs.mul hs).congr_deriv (by ring)
  have hrpow : HasDerivAt (fun x : ℝ ↦ x ^ d) (d * l ^ (d - 1)) l :=
    Real.hasDerivAt_rpow_const (Or.inl hl.ne')
  exact (hs2.mul hrpow).congr_deriv (by ring)

/-- Algebraic factorization of the derivative of $f(\ell) = s(\ell)^2 \ell^d$ at $\ell > 0$:
$2 s_\ell s'_\ell \ell^d + s_\ell^2 d \ell^{d-1} =
s_\ell \ell^{d-1} (2 \ell s'_\ell + d s_\ell)$. -/
theorem snrProxy_deriv_eq_mul_snrDerivFactor (d s_l s'_l : ℝ) {l : ℝ} (hl : 0 < l) :
    2 * s_l * s'_l * l ^ d + s_l ^ 2 * d * l ^ (d - 1) =
      s_l * l ^ (d - 1) * snrDerivFactor d s_l s'_l l := by
  have hpow : l ^ d = l ^ (d - 1) * l := by
    rw [← Real.rpow_add_one hl.ne' (d - 1), sub_add_cancel]
  rw [hpow, snrDerivFactor_def]
  ring

/-- **Derivative of $f(\ell) = s(\ell)^2 \ell^d$ (Appendix A Equation 5, factored form)**: for
$\ell > 0$ and `HasDerivAt s s'_l l`,
$\frac{df}{d\ell} = s(\ell) \ell^{d-1} (2 \ell s'_\ell + d s(\ell))$. -/
theorem hasDerivAt_snrProxy_factored (d : ℝ) {s : ℝ → ℝ} {s'_l l : ℝ} (hl : 0 < l)
    (hs : HasDerivAt s s'_l l) :
    HasDerivAt (snrProxy d s) (s l * l ^ (d - 1) * snrDerivFactor d (s l) s'_l l) l :=
  (hasDerivAt_snrProxy d hl hs).congr_deriv
    (snrProxy_deriv_eq_mul_snrDerivFactor d (s l) s'_l hl)

/-- For $\ell > 0$ and $s(\ell) > 0$, the derivative of $f(\ell) = s(\ell)^2 \ell^d$ is strictly
positive if and only if $g(\ell) = 2 \ell s'_\ell + d s(\ell) > 0$. -/
theorem snrProxy_deriv_pos_iff (d : ℝ) {s_l s'_l l : ℝ} (hl : 0 < l) (hs_pos : 0 < s_l) :
    0 < s_l * l ^ (d - 1) * snrDerivFactor d s_l s'_l l ↔
      0 < snrDerivFactor d s_l s'_l l :=
  mul_pos_iff_of_pos_left (mul_pos hs_pos (Real.rpow_pos_of_pos hl (d - 1)))

/-- For $\ell > 0$ and $s(\ell) > 0$, the derivative of $f(\ell) = s(\ell)^2 \ell^d$ is strictly
negative if and only if $g(\ell) = 2 \ell s'_\ell + d s(\ell) < 0$. -/
theorem snrProxy_deriv_neg_iff (d : ℝ) {s_l s'_l l : ℝ} (hl : 0 < l) (hs_pos : 0 < s_l) :
    s_l * l ^ (d - 1) * snrDerivFactor d s_l s'_l l < 0 ↔
      snrDerivFactor d s_l s'_l l < 0 := by
  have hpre : 0 < s_l * l ^ (d - 1) := mul_pos hs_pos (Real.rpow_pos_of_pos hl (d - 1))
  exact ⟨fun h ↦ neg_of_mul_neg_right h hpre.le, fun h ↦ mul_neg_of_pos_of_neg hpre h⟩

/-- For $\ell > 0$ and $s(\ell) \ne 0$, the derivative of $f(\ell) = s(\ell)^2 \ell^d$ vanishes
if and only if $g(\ell) = 2 \ell s'_\ell + d s(\ell) = 0$. -/
theorem snrProxy_deriv_eq_zero_iff (d : ℝ) {s_l s'_l l : ℝ} (hl : 0 < l) (hs_ne : s_l ≠ 0) :
    s_l * l ^ (d - 1) * snrDerivFactor d s_l s'_l l = 0 ↔
      snrDerivFactor d s_l s'_l l = 0 := by
  have hpre : s_l * l ^ (d - 1) ≠ 0 :=
    mul_ne_zero hs_ne (Real.rpow_pos_of_pos hl (d - 1)).ne'
  exact mul_eq_zero_iff_left hpre

/-- **Normalized-response derivative formula (Appendix A line 308)**: writing
$s(\ell) = h(\ell) \ell^{-d/2}$ for $\ell > 0$ and `HasDerivAt h h'_l l`, the derivative of $s$ is
$s'(\ell) = h'_\ell \ell^{-d/2} - (d/2) h(\ell) \ell^{-d/2 - 1}$. -/
theorem hasDerivAt_of_normalizedResponse (d : ℝ) {h : ℝ → ℝ} {h'_l l : ℝ} (hl : 0 < l)
    (hh : HasDerivAt h h'_l l) :
    HasDerivAt (fun x ↦ h x * x ^ (-d / 2))
      (h'_l * l ^ (-d / 2) - (d / 2) * h l * l ^ (-d / 2 - 1)) l := by
  have hrpow : HasDerivAt (fun x : ℝ ↦ x ^ (-d / 2)) ((-d / 2) * l ^ (-d / 2 - 1)) l :=
    Real.hasDerivAt_rpow_const (Or.inl hl.ne')
  exact (hh.mul hrpow).congr_deriv (by ring)

/-- **Cancellation identity in $g(\ell)$ under $s(\ell) = h(\ell) \ell^{-d/2}$ (Appendix A line
308)**: substituting $s(\ell) = h(\ell) \ell^{-d/2}$ and
$s'(\ell) = h'_\ell \ell^{-d/2} - (d/2) h(\ell) \ell^{-d/2 - 1}$ into
$g(\ell) = 2 \ell s'(\ell) + d s(\ell)$ cancels the $\pm d h(\ell) \ell^{-d/2}$ terms and leaves
$g(\ell) = 2 h'_\ell \ell^{1 - d/2}$. -/
theorem snrDerivFactor_of_normalizedResponse (d h_l h'_l : ℝ) {l : ℝ} (hl : 0 < l) :
    snrDerivFactor d (h_l * l ^ (-d / 2))
        (h'_l * l ^ (-d / 2) - (d / 2) * h_l * l ^ (-d / 2 - 1)) l =
      2 * h'_l * l ^ (1 - d / 2) := by
  have h1 : l * l ^ (-d / 2 - 1) = l ^ (-d / 2) := by
    rw [mul_comm, ← Real.rpow_add_one hl.ne' (-d / 2 - 1), sub_add_cancel]
  have h2 : l * l ^ (-d / 2) = l ^ (1 - d / 2) := by
    rw [mul_comm, ← Real.rpow_add_one hl.ne' (-d / 2)]
    ring_nf
  rw [snrDerivFactor_def]
  calc 2 * l * (h'_l * l ^ (-d / 2) - d / 2 * h_l * l ^ (-d / 2 - 1)) +
        d * (h_l * l ^ (-d / 2))
      = 2 * h'_l * (l * l ^ (-d / 2)) - d * h_l * (l * l ^ (-d / 2 - 1)) +
          d * h_l * l ^ (-d / 2) := by ring
    _ = 2 * h'_l * l ^ (1 - d / 2) := by rw [h1, h2]; ring

end DerivativeFactorization

/-! ### Appendix A Lemma 2: Locality-Limited Response Decay -/

section LocalityLimitedResponse

/-- **Power-law locality-limited response decay (Appendix A Lemma 2)**: any power-law response
$s(\ell) = c \ell^{-\alpha}$ with decay exponent $\alpha > d / 2$ decays faster than $\ell^{-d/2}$,
i.e., $\lim_{\ell \to \infty} (c \ell^{-\alpha}) \ell^{d/2} = 0$. -/
theorem tendsto_powerLaw_mul_rpow_half_atTop (c d : ℝ) {α : ℝ} (hα : d / 2 < α) :
    Tendsto (fun l : ℝ ↦ (c * l ^ (-α)) * l ^ (d / 2)) atTop (nhds 0) := by
  have hdiff : 0 < α - d / 2 := sub_pos.mpr hα
  have hlim : Tendsto (fun l : ℝ ↦ c * l ^ (-(α - d / 2))) atTop (nhds 0) := by
    rw [← mul_zero c]
    exact (tendsto_rpow_neg_atTop hdiff).const_mul c
  refine hlim.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with l hl
  rw [mul_assoc, ← Real.rpow_add hl]
  ring_nf

/-- Whenever the response $s(\ell)$ decays faster than $\ell^{-d/2}$ as $\ell \to \infty$
($\lim_{\ell \to \infty} s(\ell) \ell^{d/2} = 0$), the signal-to-noise proxy
$f(\ell) = s(\ell)^2 \ell^d$ converges to $0$ as $\ell \to \infty$. -/
theorem tendsto_snrProxy_atTop_zero_of_decay {d : ℝ} {s : ℝ → ℝ}
    (hdecay : Tendsto (fun l : ℝ ↦ s l * l ^ (d / 2)) atTop (nhds 0)) :
    Tendsto (snrProxy d s) atTop (nhds 0) := by
  have hsq : Tendsto (fun l : ℝ ↦ (s l * l ^ (d / 2)) * (s l * l ^ (d / 2))) atTop (nhds 0) := by
    simpa using hdecay.mul hdecay
  refine hsq.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with l hl
  rw [snrProxy_def]
  have hrpow : l ^ (d / 2) * l ^ (d / 2) = l ^ d := by
    rw [← Real.rpow_add hl, add_halves]
  calc s l * l ^ (d / 2) * (s l * l ^ (d / 2))
      = s l ^ 2 * (l ^ (d / 2) * l ^ (d / 2)) := by ring
    _ = s l ^ 2 * l ^ d := by rw [hrpow]

/-- Whenever the response $s(\ell)$ decays faster than $\ell^{-d/2}$ as $\ell \to \infty$, the
per-block effective information lower bound
$\mathrm{mesoscaleEILowerBound}(C, d, s, \ell) = \frac{1}{2}\log_2(1 + C s(\ell)^2 \ell^d)$
converges to $0$ as $\ell \to \infty$. -/
theorem tendsto_mesoscaleEILowerBound_atTop_zero_of_decay (C : ℝ) {d : ℝ} {s : ℝ → ℝ}
    (hdecay : Tendsto (fun l : ℝ ↦ s l * l ^ (d / 2)) atTop (nhds 0)) :
    Tendsto (mesoscaleEILowerBound C d s) atTop (nhds 0) := by
  have hsnr := tendsto_snrProxy_atTop_zero_of_decay hdecay
  have hinner : Tendsto (fun l : ℝ ↦ 1 + C * snrProxy d s l) atTop (nhds 1) := by
    simpa using tendsto_const_nhds.add (hsnr.const_mul C)
  have hlog : Tendsto (fun l : ℝ ↦ Real.log (1 + C * snrProxy d s l)) atTop (nhds 0) := by
    have hcomp := (Real.continuousAt_log one_ne_zero).tendsto.comp hinner
    simpa [Function.comp_def, Real.log_one] using hcomp
  have htot : Tendsto
      (fun l : ℝ ↦ 2⁻¹ * (Real.log (1 + C * snrProxy d s l) / Real.log 2)) atTop (nhds 0) := by
    simpa using (hlog.div_const (Real.log 2)).const_mul (2⁻¹ : ℝ)
  have hfun : mesoscaleEILowerBound C d s =
      fun l ↦ 2⁻¹ * (Real.log (1 + C * snrProxy d s l) / Real.log 2) := by
    funext l
    rw [mesoscaleEILowerBound_def, Real.logb]
  rwa [hfun]

end LocalityLimitedResponse

/-! ### Section 3.3 & Appendix A Theorem 1: The Middle-Scale Peak Theorem -/

section MiddleScalePeakTheorem

/-- **Intermediate Value Theorem Interior Critical Point (Appendix A Proof of Theorem 1)**: if a
response function $s$ is differentiable on $[\ell_1, \ell_2] \subset (0, \infty)$ with continuous
derivative $s'$, satisfies $g(\ell_1) = 2 \ell_1 s'(\ell_1) + d s(\ell_1) > 0$ at small scale
$\ell_1$ and $g(\ell_2) = 2 \ell_2 s'(\ell_2) + d s(\ell_2) < 0$ at large scale $\ell_2 > \ell_1$,
then there exists an interior mesoscale $\ell^* \in (\ell_1, \ell_2)$ where
$g(\ell^*) = 2 \ell^* s'(\ell^*) + d s(\ell^*) = 0$ and
$\mathrm{deriv}\,(\mathrm{snrProxy}\,d\,s)\,\ell^* = 0$. -/
theorem exists_interior_critical_point_snrProxy (d : ℝ) {s s' : ℝ → ℝ} {l₁ l₂ : ℝ}
    (hl₁ : 0 < l₁) (hl₁₂ : l₁ < l₂)
    (hs_cont : ContinuousOn s (Icc l₁ l₂))
    (hs'_cont : ContinuousOn s' (Icc l₁ l₂))
    (hderiv : ∀ l ∈ Icc l₁ l₂, HasDerivAt s (s' l) l)
    (hg₁ : 0 < snrDerivFactor d (s l₁) (s' l₁) l₁)
    (hg₂ : snrDerivFactor d (s l₂) (s' l₂) l₂ < 0) :
    ∃ lStar ∈ Ioo l₁ l₂,
      snrDerivFactor d (s lStar) (s' lStar) lStar = 0 ∧
        deriv (snrProxy d s) lStar = 0 := by
  let g : ℝ → ℝ := fun l ↦ snrDerivFactor d (s l) (s' l) l
  have hg_cont : ContinuousOn g (Icc l₁ l₂) := by
    dsimp [g, snrDerivFactor]
    exact ((continuousOn_const.mul continuousOn_id).mul hs'_cont).add
      (continuousOn_const.mul hs_cont)
  have h0_mem : (0 : ℝ) ∈ Ioo (g l₂) (g l₁) := ⟨hg₂, hg₁⟩
  obtain ⟨lStar, hlStar_mem, hlStar_eq⟩ :=
    intermediate_value_Ioo' hl₁₂.le hg_cont h0_mem
  have hlStar_Icc : lStar ∈ Icc l₁ l₂ := Ioo_subset_Icc_self hlStar_mem
  have hlStar_pos : 0 < lStar := hl₁.trans hlStar_mem.1
  have hhd := hasDerivAt_snrProxy_factored d hlStar_pos (hderiv lStar hlStar_Icc)
  change snrDerivFactor d (s lStar) (s' lStar) lStar = 0 at hlStar_eq
  refine ⟨lStar, hlStar_mem, hlStar_eq, ?_⟩
  rw [hhd.deriv, hlStar_eq, mul_zero]

/-- If $s(\ell_0) > 0$, `HasDerivAt s s'₀ l₀` at $\ell_0 > 0$, and the small-scale coherence
condition $g(\ell_0) = 2 \ell_0 s'_0 + d s(\ell_0) > 0$ from Appendix A line 307 holds, then there
exists a scale $\ell_1 > \ell_0$ with
$\mathrm{snrProxy}\,d\,s\,\ell_0 < \mathrm{snrProxy}\,d\,s\,\ell_1$. -/
theorem exists_gt_snrProxy_lt_of_snrDerivFactor_pos (d : ℝ) {s : ℝ → ℝ} {s'₀ l₀ : ℝ}
    (hl₀ : 0 < l₀) (hs₀ : 0 < s l₀) (hd : HasDerivAt s s'₀ l₀)
    (hg₀ : 0 < snrDerivFactor d (s l₀) s'₀ l₀) :
    ∃ l₁ > l₀, snrProxy d s l₀ < snrProxy d s l₁ := by
  have hf_deriv := hasDerivAt_snrProxy_factored d hl₀ hd
  have hf'_pos : 0 < s l₀ * l₀ ^ (d - 1) * snrDerivFactor d (s l₀) s'₀ l₀ :=
    (snrProxy_deriv_pos_iff d hl₀ hs₀).mpr hg₀
  have hev1 : ∀ᶠ t in 𝓝[>] (0 : ℝ),
      0 < t⁻¹ • (snrProxy d s (l₀ + t) - snrProxy d s l₀) :=
    hf_deriv.tendsto_slope_zero_right.eventually (lt_mem_nhds hf'_pos)
  have hev2 : ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 < t := self_mem_nhdsWithin
  obtain ⟨t, ht_slope, ht_pos⟩ := (hev1.and hev2).exists
  rw [smul_eq_mul, mul_pos_iff_of_pos_left (inv_pos.mpr ht_pos), sub_pos] at ht_slope
  exact ⟨l₀ + t, lt_add_of_pos_right l₀ ht_pos, ht_slope⟩

/-- **Middle-Scale Peak Theorem for the Signal-to-Noise Proxy $f(\ell) = s(\ell)^2 \ell^d$**:
if $s$ is continuous on $[\ell_0, \infty)$ ($\ell_0 > 0$), decays faster than $\ell^{-d/2}$ as
$\ell \to \infty$ ($\lim_{\ell \to \infty} s(\ell) \ell^{d/2} = 0$), and exhibits small-scale
noise-averaging gain $\mathrm{snrProxy}\,d\,s\,\ell_0 < \mathrm{snrProxy}\,d\,s\,\ell_1$ at some
$\ell_1 > \ell_0$, then there exists an interior mesoscale $\ell^* > \ell_0$ that globally
maximizes $\mathrm{snrProxy}\,d\,s$ on $[\ell_0, \infty)$, strictly exceeds the boundary value at
$\ell_0$, and satisfies $\mathrm{deriv}\,(\mathrm{snrProxy}\,d\,s)\,\ell^* = 0$ (as well as
$2 \ell^* \mathrm{deriv}\,s\,\ell^* + d s(\ell^*) = 0$ whenever $s$ is differentiable at
$\ell^*$). -/
theorem middle_scale_peak_snrProxy (d : ℝ) {s : ℝ → ℝ} {l₀ : ℝ} (hl₀ : 0 < l₀)
    (hcont : ContinuousOn s (Ici l₀))
    (hgain : ∃ l₁ > l₀, snrProxy d s l₀ < snrProxy d s l₁)
    (hdecay : Tendsto (fun l : ℝ ↦ s l * l ^ (d / 2)) atTop (nhds 0)) :
    ∃ lStar > l₀,
      (∀ l ≥ l₀, snrProxy d s l ≤ snrProxy d s lStar) ∧
      snrProxy d s l₀ < snrProxy d s lStar ∧
      0 < snrProxy d s lStar ∧
      deriv (snrProxy d s) lStar = 0 ∧
      (DifferentiableAt ℝ s lStar →
        snrDerivFactor d (s lStar) (deriv s lStar) lStar = 0) := by
  obtain ⟨l₁, hl₁, hfl₁⟩ := hgain
  have hl₁_pos : 0 < l₁ := hl₀.trans hl₁
  have hfl₁_pos : 0 < snrProxy d s l₁ :=
    lt_of_le_of_lt (snrProxy_nonneg d s hl₀.le) hfl₁
  have hlim := tendsto_snrProxy_atTop_zero_of_decay hdecay
  obtain ⟨M, hM⟩ := eventually_atTop.mp (hlim.eventually (gt_mem_nhds hfl₁_pos))
  set B : ℝ := max (l₁ + 1) M
  have hl₁B : l₁ < B := (lt_add_one l₁).trans_le (le_max_left (l₁ + 1) M)
  have hl₀B : l₀ ≤ B := (hl₁.trans hl₁B).le
  have hMB : M ≤ B := le_max_right (l₁ + 1) M
  have hf_cont : ContinuousOn (snrProxy d s) (Ici l₀) := by
    have hfun : snrProxy d s = fun l ↦ s l ^ 2 * l ^ d := by
      funext l; exact snrProxy_def d s l
    rw [hfun]
    refine (hcont.pow 2).mul ?_
    exact fun l hl ↦
      (Real.continuousAt_rpow_const l d (Or.inl (hl₀.trans_le hl).ne')).continuousWithinAt
  obtain ⟨lStar, hlStar_Icc, hlStar_max⟩ :=
    isCompact_Icc.exists_isMaxOn ⟨l₀, left_mem_Icc.mpr hl₀B⟩
      (hf_cont.mono Icc_subset_Ici_self)
  have hl₁_Icc : l₁ ∈ Icc l₀ B := ⟨hl₁.le, hl₁B.le⟩
  have hfl₁_le : snrProxy d s l₁ ≤ snrProxy d s lStar := hlStar_max hl₁_Icc
  have hfl₀_lt : snrProxy d s l₀ < snrProxy d s lStar := hfl₁.trans_le hfl₁_le
  have hflStar_pos : 0 < snrProxy d s lStar := hfl₁_pos.trans_le hfl₁_le
  have hl₀_lt : l₀ < lStar :=
    lt_of_le_of_ne hlStar_Icc.1 fun h ↦ hfl₀_lt.ne (congrArg (snrProxy d s) h)
  have hfB_lt : snrProxy d s B < snrProxy d s lStar :=
    (hM B hMB).trans_le hfl₁_le
  have hlStar_lt_B : lStar < B :=
    lt_of_le_of_ne hlStar_Icc.2 fun h ↦ hfB_lt.ne (congrArg (snrProxy d s) h.symm)
  have hglobal : ∀ l ≥ l₀, snrProxy d s l ≤ snrProxy d s lStar := fun l hl ↦ by
    rcases le_or_gt l B with hlB | hBl
    · exact hlStar_max ⟨hl, hlB⟩
    · exact ((hM l (hMB.trans hBl.le)).trans_le hfl₁_le).le
  have hmaxOn : IsMaxOn (snrProxy d s) (Ici l₀) lStar := fun l hl ↦ hglobal l hl
  have hlocMax : IsLocalMax (snrProxy d s) lStar :=
    hmaxOn.isLocalMax (Ici_mem_nhds hl₀_lt)
  have hderiv_zero : deriv (snrProxy d s) lStar = 0 := hlocMax.deriv_eq_zero
  refine ⟨lStar, hl₀_lt, hglobal, hfl₀_lt, hflStar_pos, hderiv_zero, fun hdiff ↦ ?_⟩
  have hlStar_pos : 0 < lStar := hl₀.trans hl₀_lt
  have hs_lStar_ne : s lStar ≠ 0 := by
    intro h0
    have : snrProxy d s lStar = 0 := by simp [h0]
    exact hflStar_pos.ne' this
  have hfact := (hasDerivAt_snrProxy_factored d hlStar_pos hdiff.hasDerivAt).deriv
  rw [hderiv_zero] at hfact
  exact (snrProxy_deriv_eq_zero_iff d hlStar_pos hs_lStar_ne).mp hfact.symm

/-- **The Middle-Scale Peak Theorem for Per-Block Effective Information (Section 3.3 Theorem 1)**:
for any scale-independent signal-to-noise constant $C = V_0 / \sigma^2 > 0$, minimum scale
$\ell_0 > 0$, and continuous response function $s$ on $[\ell_0, \infty)$ that exhibits small-scale
noise-averaging gain ($\exists \ell_1 > \ell_0, f(\ell_0) < f(\ell_1)$) and decays faster than
$\ell^{-d/2}$ as $\ell \to \infty$ ($\lim_{\ell \to \infty} s(\ell) \ell^{d/2} = 0$), there exists
an interior mesoscale $\ell^* > \ell_0$ at which the per-block effective information lower bound
$\mathrm{mesoscaleEILowerBound}(C, d, s, \ell) = \frac{1}{2}\log_2(1 + C s(\ell)^2 \ell^d)$
attains its global maximum on $[\ell_0, \infty)$, strictly exceeds its small-scale value at
$\ell_0$, and has vanishing derivative $2 \ell^* s'(\ell^*) + d s(\ell^*) = 0$ whenever $s$ is
differentiable at $\ell^*$. -/
theorem middle_scale_peak_mesoscaleEILowerBound {C : ℝ} (hC : 0 < C) (d : ℝ) {s : ℝ → ℝ}
    {l₀ : ℝ} (hl₀ : 0 < l₀) (hcont : ContinuousOn s (Ici l₀))
    (hgain : ∃ l₁ > l₀, snrProxy d s l₀ < snrProxy d s l₁)
    (hdecay : Tendsto (fun l : ℝ ↦ s l * l ^ (d / 2)) atTop (nhds 0)) :
    ∃ lStar > l₀,
      (∀ l ≥ l₀, mesoscaleEILowerBound C d s l ≤ mesoscaleEILowerBound C d s lStar) ∧
      mesoscaleEILowerBound C d s l₀ < mesoscaleEILowerBound C d s lStar ∧
      0 < mesoscaleEILowerBound C d s lStar ∧
      deriv (snrProxy d s) lStar = 0 ∧
      (DifferentiableAt ℝ s lStar →
        snrDerivFactor d (s lStar) (deriv s lStar) lStar = 0) := by
  obtain ⟨lStar, hlStar_gt, hglobal, hlt, hpos, hderiv, hfactor⟩ :=
    middle_scale_peak_snrProxy d hl₀ hcont hgain hdecay
  have hlStar_pos : 0 < lStar := hl₀.trans hlStar_gt
  refine ⟨lStar, hlStar_gt, fun l hl ↦ ?_, ?_, ?_, hderiv, hfactor⟩
  · exact (mesoscaleEILowerBound_le_iff_snrProxy_le hC d s
      (hl₀.le.trans hl) hlStar_pos.le).mpr (hglobal l hl)
  · exact (mesoscaleEILowerBound_lt_iff_snrProxy_lt hC d s
      hl₀.le hlStar_pos.le).mpr hlt
  · rw [mesoscaleEILowerBound_def]
    refine mul_pos (by norm_num) (Real.logb_pos (by norm_num) ?_)
    linarith [mul_pos hC hpos]

/-- **Differential form of the Middle-Scale Peak Theorem (Appendix A Proof of Theorem 1)**:
if $s(\ell_0) > 0$, `HasDerivAt s s'₀ l₀` with $2 \ell_0 s'_0 + d s(\ell_0) > 0$ at small scale
$\ell_0 > 0$, $s$ is continuous on $[\ell_0, \infty)$, and
$\lim_{\ell \to \infty} s(\ell) \ell^{d/2} = 0$, then the per-block effective information lower
bound $\mathrm{mesoscaleEILowerBound}(C, d, s, \ell)$ ($C > 0$) attains an interior global maximum
at a mesoscale $\ell^* > \ell_0$ satisfying $2 \ell^* s'(\ell^*) + d s(\ell^*) = 0$ whenever $s$
is differentiable at $\ell^*$. -/
theorem middle_scale_peak_of_snrDerivFactor_pos {C : ℝ} (hC : 0 < C) (d : ℝ) {s : ℝ → ℝ}
    {s'₀ l₀ : ℝ} (hl₀ : 0 < l₀) (hs₀ : 0 < s l₀) (hd₀ : HasDerivAt s s'₀ l₀)
    (hg₀ : 0 < snrDerivFactor d (s l₀) s'₀ l₀)
    (hcont : ContinuousOn s (Ici l₀))
    (hdecay : Tendsto (fun l : ℝ ↦ s l * l ^ (d / 2)) atTop (nhds 0)) :
    ∃ lStar > l₀,
      (∀ l ≥ l₀, mesoscaleEILowerBound C d s l ≤ mesoscaleEILowerBound C d s lStar) ∧
      mesoscaleEILowerBound C d s l₀ < mesoscaleEILowerBound C d s lStar ∧
      0 < mesoscaleEILowerBound C d s lStar ∧
      deriv (snrProxy d s) lStar = 0 ∧
      (DifferentiableAt ℝ s lStar →
        snrDerivFactor d (s lStar) (deriv s lStar) lStar = 0) :=
  middle_scale_peak_mesoscaleEILowerBound hC d hl₀ hcont
    (exists_gt_snrProxy_lt_of_snrDerivFactor_pos d hl₀ hs₀ hd₀ hg₀) hdecay

/-- **End-to-End Middle-Scale Peak Theorem for Effective Information (Defs. 2–3 & Theorem 1)**:
for a continuous MaxEnt Gaussian intervention `gaussianReal 0 V₀.toNNReal` ($V_0 > 0$) and the
one-step linear Gaussian channel `linearGaussianKernel (s l) (noiseVariance σ d l).toNNReal` with
micro-noise scale $\sigma \ne 0$, whenever $s$ satisfies small-scale coherence
$2 \ell_0 s'_0 + d s(\ell_0) > 0$ at $\ell_0 > 0$ ($s(\ell_0) > 0$), continuity on
$[\ell_0, \infty)$, and decay $\lim_{\ell \to \infty} s(\ell) \ell^{d/2} = 0$, the actual
effective information `effectiveInfoBits` attains an interior global maximum on $[\ell_0, \infty)$
at a mesoscale $\ell^* > \ell_0$ strictly exceeding its boundary value at $\ell_0$ and the
asymptotic limit $0$, with $2 \ell^* s'(\ell^*) + d s(\ell^*) = 0$ whenever $s$ is differentiable
at $\ell^*$. -/
theorem middle_scale_peak_effectiveInfoBits {σ V₀ : ℝ} (hσ : σ ≠ 0) (hV₀ : 0 < V₀) (d : ℝ)
    {s : ℝ → ℝ} {s'₀ l₀ : ℝ} (hl₀ : 0 < l₀) (hs₀ : 0 < s l₀) (hd₀ : HasDerivAt s s'₀ l₀)
    (hg₀ : 0 < snrDerivFactor d (s l₀) s'₀ l₀)
    (hcont : ContinuousOn s (Ici l₀))
    (hdecay : Tendsto (fun l : ℝ ↦ s l * l ^ (d / 2)) atTop (nhds 0)) :
    let ei : ℝ → ℝ := fun l ↦
      effectiveInfoBits (linearGaussianKernel (s l) (noiseVariance σ d l).toNNReal) 1 id
        (gaussianReal 0 V₀.toNNReal)
    ∃ lStar > l₀,
      (∀ l ≥ l₀, ei l ≤ ei lStar) ∧
      ei l₀ < ei lStar ∧
      0 < ei lStar ∧
      deriv (snrProxy d s) lStar = 0 ∧
      (DifferentiableAt ℝ s lStar →
        snrDerivFactor d (s lStar) (deriv s lStar) lStar = 0) := by
  intro ei
  have hC : 0 < V₀ / σ ^ 2 := div_pos hV₀ (sq_pos_of_ne_zero hσ)
  obtain ⟨lStar, hlStar_gt, hglobal, hlt, hpos, hderiv, hfactor⟩ :=
    middle_scale_peak_of_snrDerivFactor_pos hC d hl₀ hs₀ hd₀ hg₀ hcont hdecay
  have hlStar_pos : 0 < lStar := hl₀.trans hlStar_gt
  have hei_eq : ∀ l > 0, ei l = mesoscaleEILowerBound (V₀ / σ ^ 2) d s l := fun l hl ↦
    effectiveInfoBits_linearGaussianKernel_noiseVariance hσ hV₀ s hl
  refine ⟨lStar, hlStar_gt, fun l hl ↦ ?_, ?_, ?_, hderiv, hfactor⟩
  · rw [hei_eq l (hl₀.trans_le hl), hei_eq lStar hlStar_pos]
    exact hglobal l hl
  · rw [hei_eq l₀ hl₀, hei_eq lStar hlStar_pos]
    exact hlt
  · rw [hei_eq lStar hlStar_pos]
    exact hpos

/-- **Strict Global Maximum from Derivative-Factor Sign Change (Theorem 1 Uniqueness)**:
if $s$ is continuous and strictly positive on $(0, \infty)$ with derivative $s'$ such that the
derivative factor $g(\ell) = 2 \ell s'(\ell) + d s(\ell)$ is strictly positive on $(0, \ell^*)$ and
strictly negative on $(\ell^*, \infty)$ for some $\ell^* > 0$, then for every $C > 0$ the
per-block effective information lower bound $\mathrm{mesoscaleEILowerBound}(C, d, s, \ell)$ is
strictly increasing on $(0, \ell^*]$, strictly decreasing on $[\ell^*, \infty)$, and uniquely
maximized on $(0, \infty)$ at $\ell^*$. -/
theorem strict_global_max_of_snrDerivFactor_sign_change {C d : ℝ} (hC : 0 < C) {s s' : ℝ → ℝ}
    {lStar : ℝ} (hlStar : 0 < lStar) (hcont : ContinuousOn s (Ioi 0))
    (hderiv : ∀ l > 0, HasDerivAt s (s' l) l) (hs_pos : ∀ l > 0, 0 < s l)
    (hpos_left : ∀ l ∈ Ioo 0 lStar, 0 < snrDerivFactor d (s l) (s' l) l)
    (hneg_right : ∀ l ∈ Ioi lStar, snrDerivFactor d (s l) (s' l) l < 0) :
    StrictMonoOn (mesoscaleEILowerBound C d s) (Ioc 0 lStar) ∧
      StrictAntiOn (mesoscaleEILowerBound C d s) (Ici lStar) ∧
      ∀ l > 0, l ≠ lStar →
        mesoscaleEILowerBound C d s l < mesoscaleEILowerBound C d s lStar := by
  have hf_cont : ContinuousOn (snrProxy d s) (Ioi 0) := by
    have hfun : snrProxy d s = fun l ↦ s l ^ 2 * l ^ d := by
      funext l; exact snrProxy_def d s l
    rw [hfun]
    refine (hcont.pow 2).mul ?_
    exact fun l hl ↦
      (Real.continuousAt_rpow_const l d (Or.inl (ne_of_gt hl))).continuousWithinAt
  have hf_mono : StrictMonoOn (snrProxy d s) (Ioc 0 lStar) := by
    refine strictMonoOn_of_deriv_pos (convex_Ioc 0 lStar)
      (hf_cont.mono Ioc_subset_Ioi_self) fun l hl ↦ ?_
    rw [interior_Ioc] at hl
    rw [(hasDerivAt_snrProxy_factored d hl.1 (hderiv l hl.1)).deriv]
    exact (snrProxy_deriv_pos_iff d hl.1 (hs_pos l hl.1)).mpr (hpos_left l hl)
  have hf_anti : StrictAntiOn (snrProxy d s) (Ici lStar) := by
    refine strictAntiOn_of_deriv_neg (convex_Ici lStar)
      (hf_cont.mono fun l (hl : lStar ≤ l) ↦ hlStar.trans_le hl) fun l hl ↦ ?_
    rw [interior_Ici] at hl
    have hl_pos : 0 < l := hlStar.trans hl
    rw [(hasDerivAt_snrProxy_factored d hl_pos (hderiv l hl_pos)).deriv]
    exact (snrProxy_deriv_neg_iff d hl_pos (hs_pos l hl_pos)).mpr (hneg_right l hl)
  have hEI_mono : StrictMonoOn (mesoscaleEILowerBound C d s) (Ioc 0 lStar) :=
    fun l₁ hl₁ l₂ hl₂ hlt ↦
      (mesoscaleEILowerBound_lt_iff_snrProxy_lt hC d s hl₁.1.le hl₂.1.le).mpr
        (hf_mono hl₁ hl₂ hlt)
  have hEI_anti : StrictAntiOn (mesoscaleEILowerBound C d s) (Ici lStar) :=
    fun l₁ (hl₁ : lStar ≤ l₁) l₂ (hl₂ : lStar ≤ l₂) hlt ↦
      (mesoscaleEILowerBound_lt_iff_snrProxy_lt hC d s
        (hlStar.le.trans hl₂) (hlStar.le.trans hl₁)).mpr
        (hf_anti hl₁ hl₂ hlt)
  refine ⟨hEI_mono, hEI_anti, fun l hl hne ↦ ?_⟩
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · exact hEI_mono ⟨hl, hlt.le⟩ ⟨hlStar, le_rfl⟩ hlt
  · exact hEI_anti le_rfl hgt.le hgt

/-- **Strict Global Maximum of Effective Information from Derivative-Factor Sign Change**:
under the hypotheses of `strict_global_max_of_snrDerivFactor_sign_change`, for any $\sigma \ne 0$
and $V_0 > 0$, the actual effective information `effectiveInfoBits` of the linear Gaussian channel
`linearGaussianKernel (s l) (noiseVariance σ d l).toNNReal` under `gaussianReal 0 V₀.toNNReal` is
strictly increasing on $(0, \ell^*]$, strictly decreasing on $[\ell^*, \infty)$, and uniquely
maximized on $(0, \infty)$ at $\ell^*$. -/
theorem strict_global_max_effectiveInfoBits_of_snrDerivFactor_sign_change {σ V₀ d : ℝ}
    (hσ : σ ≠ 0) (hV₀ : 0 < V₀) {s s' : ℝ → ℝ} {lStar : ℝ} (hlStar : 0 < lStar)
    (hcont : ContinuousOn s (Ioi 0))
    (hderiv : ∀ l > 0, HasDerivAt s (s' l) l) (hs_pos : ∀ l > 0, 0 < s l)
    (hpos_left : ∀ l ∈ Ioo 0 lStar, 0 < snrDerivFactor d (s l) (s' l) l)
    (hneg_right : ∀ l ∈ Ioi lStar, snrDerivFactor d (s l) (s' l) l < 0) :
    let ei : ℝ → ℝ := fun l ↦
      effectiveInfoBits (linearGaussianKernel (s l) (noiseVariance σ d l).toNNReal) 1 id
        (gaussianReal 0 V₀.toNNReal)
    StrictMonoOn ei (Ioc 0 lStar) ∧
      StrictAntiOn ei (Ici lStar) ∧
      ∀ l > 0, l ≠ lStar → ei l < ei lStar := by
  intro ei
  have hC : 0 < V₀ / σ ^ 2 := div_pos hV₀ (sq_pos_of_ne_zero hσ)
  obtain ⟨hEI_mono, hEI_anti, huniq⟩ :=
    strict_global_max_of_snrDerivFactor_sign_change hC hlStar hcont hderiv hs_pos
      hpos_left hneg_right
  have hei_eq : ∀ l > 0, ei l = mesoscaleEILowerBound (V₀ / σ ^ 2) d s l := fun l hl ↦
    effectiveInfoBits_linearGaussianKernel_noiseVariance hσ hV₀ s hl
  refine ⟨?_, ?_, fun l hl hne ↦ ?_⟩
  · intro l₁ hl₁ l₂ hl₂ hlt
    rw [hei_eq l₁ hl₁.1, hei_eq l₂ hl₂.1]
    exact hEI_mono hl₁ hl₂ hlt
  · intro l₁ (hl₁ : lStar ≤ l₁) l₂ (hl₂ : lStar ≤ l₂) hlt
    rw [hei_eq l₁ (hlStar.trans_le hl₁), hei_eq l₂ (hlStar.trans_le hl₂)]
    exact hEI_anti hl₁ hl₂ hlt
  · rw [hei_eq l hl, hei_eq lStar hlStar]
    exact huniq l hl hne

/-- **End-to-End Multi-Block Middle-Scale Peak Theorem for Per-Block Effective Information**:
for `0 < numBlocks`, i.i.d. centered Gaussian MaxEnt intervention
`Measure.pi fun _ ↦ gaussianReal 0 V₀.toNNReal` ($V_0 > 0$), and spatially extended product kernel
`productLinearGaussianKernel numBlocks (s l) (noiseVariance σ d l).toNNReal` ($\sigma \ne 0$),
whenever $s$ satisfies small-scale coherence $2 \ell_0 s'_0 + d s(\ell_0) > 0$ at $\ell_0 > 0$
($s(\ell_0) > 0$), continuity on $[\ell_0, \infty)$, and decay
$\lim_{\ell \to \infty} s(\ell) \ell^{d/2} = 0$, the multi-block `perBlockEffectiveInfoBits`
attains an interior global maximum on $[\ell_0, \infty)$ at a mesoscale $\ell^* > \ell_0$ strictly
exceeding its boundary value at $\ell_0$ and the asymptotic limit $0$, with
$2 \ell^* s'(\ell^*) + d s(\ell^*) = 0$ whenever $s$ is differentiable at $\ell^*$. -/
theorem middle_scale_peak_perBlockEffectiveInfoBits {numBlocks : ℕ} (hnum : 0 < numBlocks)
    {σ V₀ : ℝ} (hσ : σ ≠ 0) (hV₀ : 0 < V₀) (d : ℝ) {s : ℝ → ℝ} {s'₀ l₀ : ℝ} (hl₀ : 0 < l₀)
    (hs₀ : 0 < s l₀) (hd₀ : HasDerivAt s s'₀ l₀) (hg₀ : 0 < snrDerivFactor d (s l₀) s'₀ l₀)
    (hcont : ContinuousOn s (Ici l₀))
    (hdecay : Tendsto (fun l : ℝ ↦ s l * l ^ (d / 2)) atTop (nhds 0)) :
    let ei : ℝ → ℝ := fun l ↦
      perBlockEffectiveInfoBits numBlocks
        (productLinearGaussianKernel numBlocks (s l) (noiseVariance σ d l).toNNReal) 1 id
        (Measure.pi fun _ ↦ gaussianReal 0 V₀.toNNReal)
    ∃ lStar > l₀,
      (∀ l ≥ l₀, ei l ≤ ei lStar) ∧
      ei l₀ < ei lStar ∧
      0 < ei lStar ∧
      deriv (snrProxy d s) lStar = 0 ∧
      (DifferentiableAt ℝ s lStar →
        snrDerivFactor d (s lStar) (deriv s lStar) lStar = 0) := by
  intro ei
  have hC : 0 < V₀ / σ ^ 2 := div_pos hV₀ (sq_pos_of_ne_zero hσ)
  obtain ⟨lStar, hlStar_gt, hglobal, hlt, hpos, hderiv, hfactor⟩ :=
    middle_scale_peak_of_snrDerivFactor_pos hC d hl₀ hs₀ hd₀ hg₀ hcont hdecay
  have hlStar_pos : 0 < lStar := hl₀.trans hlStar_gt
  have hei_eq : ∀ l > 0, ei l = mesoscaleEILowerBound (V₀ / σ ^ 2) d s l := fun l hl ↦
    perBlockEffectiveInfoBits_productLinearGaussianKernel_noiseVariance hnum hσ hV₀ s hl
  refine ⟨lStar, hlStar_gt, fun l hl ↦ ?_, ?_, ?_, hderiv, hfactor⟩
  · rw [hei_eq l (hl₀.trans_le hl), hei_eq lStar hlStar_pos]
    exact hglobal l hl
  · rw [hei_eq l₀ hl₀, hei_eq lStar hlStar_pos]
    exact hlt
  · rw [hei_eq lStar hlStar_pos]
    exact hpos

/-- **Strict Global Maximum of Multi-Block Per-Block Effective Information from Derivative-Factor
Sign Change**: under the hypotheses of `strict_global_max_of_snrDerivFactor_sign_change`, for any
`0 < numBlocks`, $\sigma \ne 0$, and $V_0 > 0$, the multi-block `perBlockEffectiveInfoBits` of
`productLinearGaussianKernel numBlocks (s l) (noiseVariance σ d l).toNNReal` under
`Measure.pi fun _ ↦ gaussianReal 0 V₀.toNNReal` is strictly increasing on $(0, \ell^*]$, strictly
decreasing on $[\ell^*, \infty)$, and uniquely maximized on $(0, \infty)$ at $\ell^*$. -/
theorem strict_global_max_perBlockEffectiveInfoBits_of_snrDerivFactor_sign_change
    {numBlocks : ℕ} (hnum : 0 < numBlocks) {σ V₀ d : ℝ} (hσ : σ ≠ 0) (hV₀ : 0 < V₀)
    {s s' : ℝ → ℝ} {lStar : ℝ} (hlStar : 0 < lStar) (hcont : ContinuousOn s (Ioi 0))
    (hderiv : ∀ l > 0, HasDerivAt s (s' l) l) (hs_pos : ∀ l > 0, 0 < s l)
    (hpos_left : ∀ l ∈ Ioo 0 lStar, 0 < snrDerivFactor d (s l) (s' l) l)
    (hneg_right : ∀ l ∈ Ioi lStar, snrDerivFactor d (s l) (s' l) l < 0) :
    let ei : ℝ → ℝ := fun l ↦
      perBlockEffectiveInfoBits numBlocks
        (productLinearGaussianKernel numBlocks (s l) (noiseVariance σ d l).toNNReal) 1 id
        (Measure.pi fun _ ↦ gaussianReal 0 V₀.toNNReal)
    StrictMonoOn ei (Ioc 0 lStar) ∧
      StrictAntiOn ei (Ici lStar) ∧
      ∀ l > 0, l ≠ lStar → ei l < ei lStar := by
  intro ei
  have hC : 0 < V₀ / σ ^ 2 := div_pos hV₀ (sq_pos_of_ne_zero hσ)
  obtain ⟨hEI_mono, hEI_anti, huniq⟩ :=
    strict_global_max_of_snrDerivFactor_sign_change hC hlStar hcont hderiv hs_pos
      hpos_left hneg_right
  have hei_eq : ∀ l > 0, ei l = mesoscaleEILowerBound (V₀ / σ ^ 2) d s l := fun l hl ↦
    perBlockEffectiveInfoBits_productLinearGaussianKernel_noiseVariance hnum hσ hV₀ s hl
  refine ⟨?_, ?_, fun l hl hne ↦ ?_⟩
  · intro l₁ hl₁ l₂ hl₂ hlt
    rw [hei_eq l₁ hl₁.1, hei_eq l₂ hl₂.1]
    exact hEI_mono hl₁ hl₂ hlt
  · intro l₁ (hl₁ : lStar ≤ l₁) l₂ (hl₂ : lStar ≤ l₂) hlt
    rw [hei_eq l₁ (hlStar.trans_le hl₁), hei_eq l₂ (hlStar.trans_le hl₂)]
    exact hEI_anti hl₁ hl₂ hlt
  · rw [hei_eq l hl, hei_eq lStar hlStar]
    exact huniq l hl hne

end MiddleScalePeakTheorem

end Papers.arxiv_2508_12016

