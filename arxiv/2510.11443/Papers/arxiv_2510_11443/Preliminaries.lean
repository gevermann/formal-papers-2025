module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hajime Sato, Nagi Suzuki, Shingo Takeuchi,
   "Properties of generalized Jacobi elliptic functions with three parameters",
   arXiv:2510.11443, https://arxiv.org/abs/2510.11443. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.SpecialFunctions.GeneralizedSine
public import PaperLib.Analysis.SpecialFunctions.Hypergeometric.Gauss
public import Mathlib.Analysis.SpecialFunctions.OrdinaryHypergeometric
public import Mathlib.Probability.Distributions.Beta

import PaperLib.Analysis.SpecialFunctions.Hypergeometric.BetaEuler
import Mathlib.Analysis.Calculus.Deriv.Inverse
import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import TauCeti.Analysis.Analytic.Binomial
import TauCeti.Analysis.SpecialFunctions.Beta.Basic

/-!
# Preliminaries: Generalized Trigonometric Functions and Appell's $F_1$ Series

This module establishes the foundational definitions and analytic identities from Section 2
(`sec:preparation`) of Sato, Suzuki, and Takeuchi (`arXiv:2510.11443`):

* Conjugate exponent $s^* = s / (s - 1)$ (`conjExp`) and its reciprocal identities.
* Signed power function $\phi_\alpha(t) = |t|^{\alpha - 2} t$ (`signedPower`) and its global
  differentiability for $\alpha > 1$.
* Generalized two-parameter arcsine $F_{p,q}$, generalized half-period $\pi_{p,q} / 2$, and
  generalized sine and cosine $\sin_{p,q}, \cos_{p,q}$ on $[0, \pi_{p,q}/2]$ and extended to
  $\mathbb{R}$, together with their Beta-function representation, derivative identities, and
  compatibility bridge to `Real.piP`, `Real.sinP`, and `Real.cosP` when $p = q$.
* Appell's bivariate hypergeometric series of the first kind
  $F_1(\alpha; \beta, \beta'; \gamma; x, y)$, its specialization
  $F_1(\alpha; \beta, \beta'; \gamma; x, 0) = F(\alpha, \beta; \gamma; x)$, and its Euler-type
  integral representation on $[0, x]$ for $0 \le x < 1$ and $|y| < 1$.

## Main declarations

* `Papers.arxiv_2510_11443.conjExp`: conjugate exponent $s^* = s / (s - 1)$.
* `Papers.arxiv_2510_11443.signedPower`: signed power $\phi_\alpha(t) = |t|^{\alpha - 2} t$.
* `Papers.arxiv_2510_11443.arcsinPQ`, `Papers.arxiv_2510_11443.piPQ`,
  `Papers.arxiv_2510_11443.sinPQ`, `Papers.arxiv_2510_11443.cosPQ`: generalized two-parameter
  trigonometric functions.
* `Papers.arxiv_2510_11443.appellF1Coeff`, `Papers.arxiv_2510_11443.appellF1`: Appell's
  hypergeometric series of the first kind $F_1$.

## Source correspondence

* `arxiv_2024jacobi3para.tex` (`\label{sec:preparation}`,
  `arXiv:2510.11443`):
  - Conjugate exponent $s^*$: `conjExp`, `conjExp_gt_one`, `one_div_add_one_div_conjExp`,
    `conjExp_conjExp`.
  - Generalized trigonometric functions $F_{p,q}, \pi_{p,q}, \sin_{p,q}, \cos_{p,q}$ and
    `\label{eq:ev}`: `arcsinPQ`, `piPQ`, `piPQ_eq_beta`, `sinPQ`, `cosPQ`,
    `cosPQ_rpow_add_sinPQ_rpow`, `hasDerivAt_sinPQ`, `hasDerivAt_cosPQ`,
    `hasDerivAt_cosPQ_rpow_sub_one`.
  - Appell's hypergeometric series $F_1$: `appellF1Coeff`, `appellF1`,
    `appellF1_zero_right`, `integral_rpow_mul_one_sub_rpow_mul_one_sub_rpow_eq_appellF1`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2510_11443

open Filter MeasureTheory Polynomial Set
open scoped ENNReal Nat Real Topology

/-! ### 1. Conjugate Exponent and Signed Power -/

/-- The Hölder conjugate exponent $s^* = s / (s - 1)$ for $s \in \mathbb{R}$. -/
def conjExp (s : ℝ) : ℝ := s / (s - 1)

/-- Definitional expansion of `conjExp`. -/
theorem conjExp_def (s : ℝ) : conjExp s = s / (s - 1) := rfl

/-- If $s > 1$, then $s^* > 1$. -/
theorem conjExp_gt_one {s : ℝ} (hs : 1 < s) : 1 < conjExp s := by
  rw [conjExp_def, one_lt_div (sub_pos.mpr hs)]
  linarith

/-- If $s > 1$, then $s^* > 0$. -/
theorem conjExp_pos {s : ℝ} (hs : 1 < s) : 0 < conjExp s :=
  zero_lt_one.trans (conjExp_gt_one hs)

/-- Reciprocal identity $1 / s + 1 / s^* = 1$ for $s \ne 0$. -/
theorem one_div_add_one_div_conjExp {s : ℝ} (hs : s ≠ 0) :
    1 / s + 1 / conjExp s = 1 := by
  rw [conjExp_def]
  field_simp [hs]
  ring

/-- Expression $1 - 1 / s = 1 / s^*$ for $s \ne 0$. -/
theorem one_sub_one_div_eq_one_div_conjExp {s : ℝ} (hs : s ≠ 0) :
    1 - 1 / s = 1 / conjExp s := by
  linarith [one_div_add_one_div_conjExp hs]

/-- Expression $s - 1 = s / s^*$ for $s \ne 0$. -/
theorem sub_one_eq_div_conjExp {s : ℝ} (hs : s ≠ 0) :
    s - 1 = s / conjExp s := by
  rw [conjExp_def]
  field_simp [hs]

/-- Involution $(s^*)^* = s$ for $s \ne 1$. -/
theorem conjExp_conjExp {s : ℝ} (hs : s ≠ 1) : conjExp (conjExp s) = s := by
  have hs1 : s - 1 ≠ 0 := sub_ne_zero.mpr hs
  rw [conjExp_def, conjExp_def]
  field_simp [hs1]
  ring

/-- Self-conjugacy $2^* = 2$. -/
@[simp, grind =]
theorem conjExp_two : conjExp 2 = 2 := by
  rw [conjExp_def]
  norm_num

/-- Signed power function $\phi_\alpha(t) = |t|^{\alpha - 2} t$ for $t \ne 0$ and
$\phi_\alpha(0) = 0$. For $\alpha > 1$, this coincides with $\mathrm{sgn}(t) |t|^{\alpha - 1}$. -/
def signedPower (α t : ℝ) : ℝ :=
  if t = 0 then 0 else |t| ^ (α - 2) * t

/-- Definitional expansion of `signedPower`. -/
theorem signedPower_def (α t : ℝ) :
    signedPower α t = if t = 0 then 0 else |t| ^ (α - 2) * t := rfl

@[simp, grind =]
theorem signedPower_zero (α : ℝ) : signedPower α 0 = 0 := by
  simp [signedPower_def]

/-- For $t > 0$, $\phi_\alpha(t) = t^{\alpha - 1}$. -/
theorem signedPower_pos (α : ℝ) {t : ℝ} (ht : 0 < t) :
    signedPower α t = t ^ (α - 1) := by
  simp only [signedPower_def, ht.ne', ↓reduceIte, abs_of_pos ht]
  rw [← Real.rpow_add_one ht.ne']
  ring_nf

/-- For $t \ge 0$ and $\alpha > 1$, $\phi_\alpha(t) = t^{\alpha - 1}$. -/
theorem signedPower_of_nonneg {α t : ℝ} (hα : 1 < α) (ht : 0 ≤ t) :
    signedPower α t = t ^ (α - 1) := by
  rcases eq_or_lt_of_le ht with rfl | hpos
  · simp [Real.zero_rpow (sub_ne_zero.mpr hα.ne')]
  · exact signedPower_pos α hpos

/-- For $t < 0$, $\phi_\alpha(t) = -(-t)^{\alpha - 1}$. -/
theorem signedPower_of_neg (α : ℝ) {t : ℝ} (ht : t < 0) :
    signedPower α t = -((-t) ^ (α - 1)) := by
  simp only [signedPower_def, ht.ne, ↓reduceIte, abs_of_neg ht]
  have hpos : 0 < -t := neg_pos.mpr ht
  calc (-t) ^ (α - 2) * t = -((-t) ^ (α - 2) * (-t)) := by ring
    _ = -((-t) ^ (α - 1)) := by rw [← Real.rpow_add_one hpos.ne']; ring_nf

/-- Odd symmetry $\phi_\alpha(-t) = -\phi_\alpha(t)$. -/
@[simp, grind =]
theorem signedPower_neg (α t : ℝ) : signedPower α (-t) = -signedPower α t := by
  rcases lt_trichotomy t 0 with ht | rfl | ht
  · rw [signedPower_of_neg α ht, signedPower_pos α (neg_pos.mpr ht), neg_neg]
  · simp
  · rw [signedPower_of_neg α (neg_lt_zero.mpr ht), neg_neg, signedPower_pos α ht]

/-- At $\alpha = 2$, $\phi_2(t) = t$. -/
@[simp, grind =]
theorem signedPower_two (t : ℝ) : signedPower 2 t = t := by
  by_cases ht : t = 0
  · simp [ht]
  · simp [signedPower_def, ht]

/-- Product identity $\phi_\alpha(t) \cdot t = |t|^\alpha$ for $\alpha > 1$. -/
theorem signedPower_mul_self {α : ℝ} (hα : 1 < α) (t : ℝ) :
    signedPower α t * t = |t| ^ α := by
  rcases lt_trichotomy t 0 with ht | rfl | ht
  · rw [signedPower_of_neg α ht, abs_of_neg ht]
    have hpos : 0 < -t := neg_pos.mpr ht
    calc -((-t) ^ (α - 1)) * t = (-t) ^ (α - 1) * (-t) := by ring
      _ = (-t) ^ α := by rw [← Real.rpow_add_one hpos.ne']; ring_nf
  · simp [Real.zero_rpow (zero_lt_one.trans hα).ne']
  · rw [signedPower_pos α ht, abs_of_pos ht, ← Real.rpow_add_one ht.ne']
    ring_nf

/-- Inverse power identity $\phi_{s^*}(\phi_s(t)) = t$ for $s > 1$. -/
theorem signedPower_conjExp_signedPower {s : ℝ} (hs : 1 < s) (t : ℝ) :
    signedPower (conjExp s) (signedPower s t) = t := by
  have hs' : 1 < conjExp s := conjExp_gt_one hs
  have hprod : (s - 1) * (conjExp s - 1) = 1 := by
    rw [conjExp_def]
    have hs1 : s - 1 ≠ 0 := sub_ne_zero.mpr hs.ne'
    field_simp [hs1]
    ring
  rcases lt_trichotomy t 0 with ht | rfl | ht
  · rw [signedPower_of_neg s ht, signedPower_neg,
      signedPower_of_nonneg hs' (Real.rpow_nonneg (neg_pos.mpr ht).le _),
      ← Real.rpow_mul (neg_pos.mpr ht).le, hprod, Real.rpow_one, neg_neg]
  · simp
  · rw [signedPower_pos s ht,
      signedPower_of_nonneg hs' (Real.rpow_nonneg ht.le _),
      ← Real.rpow_mul ht.le, hprod, Real.rpow_one]

/-- Homogeneity $\phi_\alpha(c t) = c^{\alpha - 1} \phi_\alpha(t)$ for $\alpha > 1$ and
$c \ge 0$. -/
theorem signedPower_mul_of_nonneg {α c : ℝ} (hα : 1 < α) (hc : 0 ≤ c) (t : ℝ) :
    signedPower α (c * t) = c ^ (α - 1) * signedPower α t := by
  rcases eq_or_lt_of_le hc with rfl | hc_pos
  · simp [Real.zero_rpow (sub_ne_zero.mpr hα.ne')]
  · rcases lt_trichotomy t 0 with ht | rfl | ht
    · have hct : c * t < 0 := mul_neg_of_pos_of_neg hc_pos ht
      rw [signedPower_of_neg α hct, signedPower_of_neg α ht,
        show -(c * t) = c * (-t) by ring, Real.mul_rpow hc_pos.le (neg_pos.mpr ht).le]
      ring
    · simp
    · rw [signedPower_pos α (mul_pos hc_pos ht), signedPower_pos α ht,
        Real.mul_rpow hc_pos.le ht.le]

/-- For $\alpha > 1$, $t \mapsto |t|^\alpha$ has derivative $\alpha \phi_\alpha(s)$ everywhere. -/
theorem hasDerivAt_abs_rpow {α : ℝ} (hα : 1 < α) (s : ℝ) :
    HasDerivAt (fun t : ℝ ↦ |t| ^ α) (α * signedPower α s) s := by
  rcases lt_trichotomy s 0 with hs | rfl | hs
  · have hev : (fun t : ℝ ↦ |t| ^ α) =ᶠ[𝓝 s] (fun t : ℝ ↦ (-t) ^ α) := by
      filter_upwards [gt_mem_nhds hs] with t ht
      rw [abs_of_neg ht]
    have hneg : HasDerivAt (fun t : ℝ ↦ (-t) ^ α) (α * (-s) ^ (α - 1) * (-1)) s := by
      have h := ((hasDerivAt_id s).neg).rpow_const (p := α) (Or.inl (neg_pos.mpr hs).ne')
      exact h.congr_deriv (by simp only [Pi.neg_apply, id_eq]; ring)
    refine (hneg.congr_of_eventuallyEq hev).congr_deriv ?_
    rw [signedPower_of_neg α hs]
    ring
  · rw [signedPower_zero, mul_zero, hasDerivAt_iff_tendsto_slope]
    have hcont : ContinuousAt (fun t : ℝ ↦ |t| ^ (α - 1)) 0 :=
      continuousAt_id.abs.rpow_const (Or.inr (sub_pos.mpr hα).le)
    have htend : Tendsto (fun t : ℝ ↦ |t| ^ (α - 1)) (𝓝[≠] 0) (𝓝 0) := by
      simpa [Real.zero_rpow (sub_ne_zero.mpr hα.ne')] using
        hcont.tendsto.mono_left nhdsWithin_le_nhds
    refine squeeze_zero_norm' ?_ htend
    filter_upwards [self_mem_nhdsWithin] with t ht
    rw [mem_compl_singleton_iff] at ht
    have ht0 : 0 < |t| := abs_pos.mpr ht
    rw [slope_def_field, sub_zero, abs_zero, Real.zero_rpow (zero_lt_one.trans hα).ne', sub_zero,
      Real.norm_eq_abs, abs_div, abs_of_nonneg (Real.rpow_nonneg ht0.le _)]
    calc |t| ^ α / |t| = |t| ^ (α - 1 + 1) / |t| := by ring_nf
      _ = |t| ^ (α - 1) * |t| / |t| := by rw [Real.rpow_add_one ht0.ne']
      _ = |t| ^ (α - 1) := mul_div_cancel_right₀ _ ht0.ne'
      _ ≤ |t| ^ (α - 1) := le_rfl
  · have hev : (fun t : ℝ ↦ |t| ^ α) =ᶠ[𝓝 s] (fun t : ℝ ↦ t ^ α) := by
      filter_upwards [lt_mem_nhds hs] with t ht
      rw [abs_of_pos ht]
    have hpos : HasDerivAt (fun t : ℝ ↦ t ^ α) (α * s ^ (α - 1)) s :=
      ((hasDerivAt_id s).rpow_const (p := α) (Or.inl hs.ne')).congr_deriv (by simp [mul_comm])
    refine (hpos.congr_of_eventuallyEq hev).congr_deriv ?_
    rw [signedPower_pos α hs]

/-! ### 2. Generalized Two-Parameter Trigonometric Functions -/

/-- Generalized two-parameter arcsine $F_{p,q}(x) = \int_0^x (1 - |t|^q)^{-1/p}\,dt$, extending
oddly to $[-1, 1]$ and matching $\int_0^x (1 - t^q)^{-1/p}\,dt$ on $[0, 1]$. -/
def arcsinPQ (p q x : ℝ) : ℝ :=
  ∫ t in (0 : ℝ)..x, (1 - |t| ^ q) ^ (-(1 / p))

/-- Definitional expansion of `arcsinPQ`. -/
theorem arcsinPQ_def (p q x : ℝ) :
    arcsinPQ p q x = ∫ t in (0 : ℝ)..x, (1 - |t| ^ q) ^ (-(1 / p)) := rfl

/-- On $[0, 1]$, `arcsinPQ p q x` equals $\int_0^x (1 - t^q)^{-1/p}\,dt$. -/
theorem arcsinPQ_eq_integral_of_nonneg {p q x : ℝ} (hx : 0 ≤ x) :
    arcsinPQ p q x = ∫ t in (0 : ℝ)..x, (1 - t ^ q) ^ (-(1 / p)) := by
  rw [arcsinPQ_def]
  refine intervalIntegral.integral_congr fun t ht ↦ ?_
  rw [Set.uIcc_of_le hx] at ht
  rw [abs_of_nonneg ht.1]

@[simp, grind =]
theorem arcsinPQ_zero (p q : ℝ) : arcsinPQ p q 0 = 0 := by
  simp [arcsinPQ_def]

@[simp, grind =]
theorem arcsinPQ_neg (p q x : ℝ) : arcsinPQ p q (-x) = -arcsinPQ p q x := by
  rw [arcsinPQ_def, arcsinPQ_def]
  have h := intervalIntegral.integral_comp_neg (a := (0 : ℝ)) (b := x)
    (fun t : ℝ ↦ (1 - |t| ^ q) ^ (-(1 / p)))
  simp only [neg_zero, abs_neg] at h
  rw [intervalIntegral.integral_symm (-x) 0, h]

/-- Generalized constant $\pi_{p,q} = 2 F_{p,q}(1) = 2 \int_0^1 (1 - t^q)^{-1/p}\,dt$. -/
def piPQ (p q : ℝ) : ℝ := 2 * arcsinPQ p q 1

/-- Definitional expansion of `piPQ`. -/
theorem piPQ_def (p q : ℝ) : piPQ p q = 2 * arcsinPQ p q 1 := rfl

/-- Beta-function formula $\pi_{p,q} = \frac{2}{q} B\left(\frac{1}{p^*}, \frac{1}{q}\right)$ for
$p > 1$ and $q > 0$. -/
theorem piPQ_eq_beta {p q : ℝ} (hp : 1 < p) (hq : 0 < q) :
    piPQ p q = (2 / q) * ProbabilityTheory.beta (1 / conjExp p) (1 / q) := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hb : 0 < 1 - 1 / p := sub_pos.mpr ((div_lt_one hp0).mpr hp)
  have hbeta := TauCeti.integral_one_sub_rpow_rpow hq hb
  have hexp : (1 - 1 / p) - 1 = -(1 / p) := by ring
  rw [hexp] at hbeta
  rw [piPQ_def, arcsinPQ_eq_integral_of_nonneg zero_le_one, hbeta,
    one_sub_one_div_eq_one_div_conjExp hp0.ne', ProbabilityTheory.beta_comm]
  ring_nf

/-- Positivity $\pi_{p,q} > 0$ for $p > 1$ and $q > 0$. -/
theorem piPQ_pos {p q : ℝ} (hp : 1 < p) (hq : 0 < q) : 0 < piPQ p q := by
  rw [piPQ_eq_beta hp hq]
  exact mul_pos (div_pos two_pos hq)
    (ProbabilityTheory.beta_pos (one_div_pos.mpr (conjExp_pos hp)) (one_div_pos.mpr hq))

/-- Boundary value $\pi_{p, 1} = 2 p^*$ for $p > 1$. -/
theorem piPQ_one_right {p : ℝ} (hp : 1 < p) : piPQ p 1 = 2 * conjExp p := by
  rw [piPQ_eq_beta hp zero_lt_one, div_one, div_one,
    ProbabilityTheory.beta_one_right (one_div_pos.mpr (conjExp_pos hp)), one_div_one_div]

/-- Diagonal specialization $\pi_{p,p} = \pi_p$ for $p > 1$. -/
theorem piPQ_self_eq_piP {p : ℝ} (hp : 1 < p) : piPQ p p = Real.piP p := by
  have h := Real.piP_div_two_eq_integral hp
  rw [piPQ_def, arcsinPQ_eq_integral_of_nonneg zero_le_one, ← h]
  ring

/-- Interval integrability of $(1 - |t|^q)^{-1/p}$ on $[-1, 1]$ for $p > 1$ and $q > 0$. -/
private lemma intervalIntegrable_arcsinPQ_integrand {p q : ℝ} (hp : 1 < p) (hq : 0 < q) :
    IntervalIntegrable (fun t : ℝ ↦ (1 - |t| ^ q) ^ (-(1 / p))) volume (-1) 1 := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hb : 0 < 1 - 1 / p := sub_pos.mpr ((div_lt_one hp0).mpr hp)
  have h01_raw : IntervalIntegrable (fun t : ℝ ↦ (1 - t ^ q) ^ (-(1 / p))) volume 0 1 := by
    convert TauCeti.intervalIntegrable_one_sub_rpow_rpow hq hb using 1
    ext t; ring_nf
  have h01 : IntervalIntegrable (fun t : ℝ ↦ (1 - |t| ^ q) ^ (-(1 / p))) volume 0 1 := by
    refine h01_raw.congr fun t ht ↦ ?_
    rw [Set.uIoc_of_le zero_le_one] at ht
    rw [abs_of_pos ht.1]
  have hm10 : IntervalIntegrable (fun t : ℝ ↦ (1 - |t| ^ q) ^ (-(1 / p))) volume (-1) 0 := by
    have h := (h01.comp_sub_left 0).symm
    simpa only [zero_sub, abs_neg, sub_zero] using h
  exact hm10.trans h01

/-- Continuity of `arcsinPQ p q` on $[-1, 1]$ for $p > 1$ and $q > 0$. -/
theorem continuousOn_arcsinPQ {p q : ℝ} (hp : 1 < p) (hq : 0 < q) :
    ContinuousOn (arcsinPQ p q) (Set.Icc (-1) 1) := by
  have hI := intervalIntegrable_arcsinPQ_integrand hp hq
  have h0 : (0 : ℝ) ∈ Set.uIcc (-1 : ℝ) 1 := by rw [Set.uIcc_of_le (by norm_num)]; norm_num
  have hcont := intervalIntegral.continuousOn_primitive_interval' hI h0
  rw [Set.uIcc_of_le (by norm_num : (-1 : ℝ) ≤ 1)] at hcont
  simpa only [← arcsinPQ_def] using hcont

/-- Derivative of `arcsinPQ p q` on $(-1, 1)$ for $p > 1$ and $q > 0$. -/
theorem hasDerivAt_arcsinPQ {p q y : ℝ} (hp : 1 < p) (hq : 0 < q) (hy : y ∈ Set.Ioo (-1 : ℝ) 1) :
    HasDerivAt (arcsinPQ p q) ((1 - |y| ^ q) ^ (-(1 / p))) y := by
  have hI := intervalIntegrable_arcsinPQ_integrand hp hq
  have hint : IntervalIntegrable (fun t : ℝ ↦ (1 - |t| ^ q) ^ (-(1 / p))) volume 0 y := by
    refine hI.mono_set (Set.uIcc_subset_uIcc ?_ ?_) <;>
      rw [Set.uIcc_of_le (by norm_num : (-1 : ℝ) ≤ 1)]
    · norm_num
    · exact Set.Ioo_subset_Icc_self hy
  have hcontOn : ContinuousOn (fun t : ℝ ↦ (1 - |t| ^ q) ^ (-(1 / p))) (Set.Ioo (-1) 1) := by
    refine (continuousOn_const.sub (continuous_abs.continuousOn.rpow_const fun _ _ ↦
      Or.inr hq.le)).rpow_const fun t ht ↦ Or.inl ?_
    have habs : |t| < 1 := abs_lt.mpr ht
    have hpow : |t| ^ q < 1 := by
      calc |t| ^ q < 1 ^ q := Real.rpow_lt_rpow (abs_nonneg t) habs hq
        _ = 1 := Real.one_rpow q
    exact sub_ne_zero.mpr hpow.ne'
  have hcontAt : ContinuousAt (fun t : ℝ ↦ (1 - |t| ^ q) ^ (-(1 / p))) y :=
    hcontOn.continuousAt (Ioo_mem_nhds hy.1 hy.2)
  have hmeas : StronglyMeasurableAtFilter
      (fun t : ℝ ↦ (1 - |t| ^ q) ^ (-(1 / p))) (𝓝 y) volume :=
    hcontOn.stronglyMeasurableAtFilter isOpen_Ioo y hy
  simpa only [← arcsinPQ_def] using intervalIntegral.integral_hasDerivAt_right hint hmeas hcontAt

/-- Strict monotonicity of `arcsinPQ p q` on $[-1, 1]$ for $p > 1$ and $q > 0$. -/
theorem strictMonoOn_arcsinPQ {p q : ℝ} (hp : 1 < p) (hq : 0 < q) :
    StrictMonoOn (arcsinPQ p q) (Set.Icc (-1) 1) := by
  refine strictMonoOn_of_deriv_pos (convex_Icc (-1) 1) (continuousOn_arcsinPQ hp hq) fun y hy ↦ ?_
  rw [interior_Icc] at hy
  rw [(hasDerivAt_arcsinPQ hp hq hy).deriv]
  have habs : |y| < 1 := abs_lt.mpr hy
  have h1 : 0 < 1 - |y| ^ q := by
    have hpow : |y| ^ q < 1 := by
      calc |y| ^ q < 1 ^ q := Real.rpow_lt_rpow (abs_nonneg y) habs hq
        _ = 1 := Real.one_rpow q
    linarith
  exact Real.rpow_pos_of_pos h1 _

theorem arcsinPQ_one (p q : ℝ) : arcsinPQ p q 1 = piPQ p q / 2 := by
  rw [piPQ_def]; ring

theorem arcsinPQ_neg_one (p q : ℝ) : arcsinPQ p q (-1) = -(piPQ p q / 2) := by
  rw [arcsinPQ_neg, arcsinPQ_one]

/-- Bijectivity of `arcsinPQ p q` from $[-1, 1]$ onto $[-\pi_{p,q}/2, \pi_{p,q}/2]$. -/
theorem bijOn_arcsinPQ {p q : ℝ} (hp : 1 < p) (hq : 0 < q) :
    BijOn (arcsinPQ p q) (Set.Icc (-1) 1) (Set.Icc (-(piPQ p q / 2)) (piPQ p q / 2)) := by
  refine ⟨fun y hy ↦ ?_, (strictMonoOn_arcsinPQ hp hq).injOn, fun x hx ↦ ?_⟩
  · constructor
    · rw [← arcsinPQ_neg_one p q]
      exact (strictMonoOn_arcsinPQ hp hq).monotoneOn (by norm_num) hy hy.1
    · rw [← arcsinPQ_one p q]
      exact (strictMonoOn_arcsinPQ hp hq).monotoneOn hy (by norm_num) hy.2
  · have hx' : x ∈ Set.Icc (arcsinPQ p q (-1)) (arcsinPQ p q 1) := by
      rwa [arcsinPQ_neg_one p q, arcsinPQ_one p q]
    exact intermediate_value_Icc (by norm_num : (-1 : ℝ) ≤ 1) (continuousOn_arcsinPQ hp hq) hx'

/-- Triangle-wave fold of `x : ℝ` into `[-h, h]` for `0 < h`. -/
def periodFold (h x : ℝ) : ℝ :=
  (h / (π / 2)) * Real.arcsin (Real.sin ((π / 2) * x / h))

theorem periodFold_mem_Icc {h : ℝ} (hh : 0 < h) (x : ℝ) :
    periodFold h x ∈ Set.Icc (-h) h := by
  have hpos : 0 < h / (π / 2) := div_pos hh (by positivity)
  have hlo := Real.neg_pi_div_two_le_arcsin (Real.sin ((π / 2) * x / h))
  have hhi := Real.arcsin_le_pi_div_two (Real.sin ((π / 2) * x / h))
  constructor
  · calc -h = (h / (π / 2)) * (-(π / 2)) := by field_simp [Real.pi_ne_zero]
      _ ≤ periodFold h x := mul_le_mul_of_nonneg_left hlo hpos.le
  · calc periodFold h x ≤ (h / (π / 2)) * (π / 2) := mul_le_mul_of_nonneg_left hhi hpos.le
      _ = h := by field_simp [Real.pi_ne_zero]

theorem periodFold_of_mem_Icc {h x : ℝ} (hh : 0 < h) (hx : x ∈ Set.Icc (-h) h) :
    periodFold h x = x := by
  have hpos : 0 < (π / 2) / h := div_pos (by positivity) hh
  have hlo : -(π / 2) ≤ (π / 2) * x / h := by
    calc -(π / 2) = ((π / 2) / h) * (-h) := by field_simp [hh.ne']
      _ ≤ ((π / 2) / h) * x := mul_le_mul_of_nonneg_left hx.1 hpos.le
      _ = (π / 2) * x / h := by ring
  have hhi : (π / 2) * x / h ≤ π / 2 := by
    calc (π / 2) * x / h = ((π / 2) / h) * x := by ring
      _ ≤ ((π / 2) / h) * h := mul_le_mul_of_nonneg_left hx.2 hpos.le
      _ = π / 2 := by field_simp [hh.ne']
  rw [periodFold, Real.arcsin_sin hlo hhi]
  field_simp [hh.ne', Real.pi_ne_zero]

@[simp]
theorem periodFold_neg (h x : ℝ) : periodFold h (-x) = -periodFold h x := by
  simp [periodFold, mul_neg, neg_div]

theorem periodFold_add_two_mul {h : ℝ} (hh : 0 < h) (x : ℝ) :
    periodFold h (x + 2 * h) = -periodFold h x := by
  have harg : (π / 2) * (x + 2 * h) / h = (π / 2) * x / h + π := by
    field_simp [hh.ne']
  simp [periodFold, harg, Real.sin_add_pi]

/-- Order isomorphism `Set.Icc (-1) 1 ≃o Set.Icc (-(piPQ p q / 2)) (piPQ p q / 2)` given by
`arcsinPQ p q`. -/
private def arcsinPQOrderIso {p q : ℝ} (hp : 1 < p) (hq : 0 < q) :
    Set.Icc (-1 : ℝ) 1 ≃o Set.Icc (-(piPQ p q / 2)) (piPQ p q / 2) where
  toFun y := ⟨arcsinPQ p q y.1, (bijOn_arcsinPQ hp hq).mapsTo y.2⟩
  invFun u := ⟨Function.invFunOn (arcsinPQ p q) (Set.Icc (-1) 1) u.1,
    Function.invFunOn_mem ((bijOn_arcsinPQ hp hq).surjOn u.2)⟩
  left_inv y := Subtype.ext <|
    (bijOn_arcsinPQ hp hq).injOn
      (Function.invFunOn_mem ((bijOn_arcsinPQ hp hq).surjOn ((bijOn_arcsinPQ hp hq).mapsTo y.2)))
      y.2 (Function.invFunOn_eq ((bijOn_arcsinPQ hp hq).surjOn ((bijOn_arcsinPQ hp hq).mapsTo y.2)))
  right_inv u := Subtype.ext <| Function.invFunOn_eq ((bijOn_arcsinPQ hp hq).surjOn u.2)
  map_rel_iff' {y₁ y₂} := by
    change arcsinPQ p q y₁.1 ≤ arcsinPQ p q y₂.1 ↔ y₁.1 ≤ y₂.1
    exact (strictMonoOn_arcsinPQ hp hq).le_iff_le y₁.2 y₂.2

/-- Continuity of the principal inverse of `arcsinPQ p q` on `[-(piPQ p q / 2), piPQ p q / 2]`. -/
private lemma continuousOn_invFunOn_arcsinPQ {p q : ℝ} (hp : 1 < p) (hq : 0 < q) :
    ContinuousOn (Function.invFunOn (arcsinPQ p q) (Set.Icc (-1) 1))
      (Set.Icc (-(piPQ p q / 2)) (piPQ p q / 2)) := by
  rw [continuousOn_iff_continuous_domRestrict]
  exact continuous_subtype_val.comp (arcsinPQOrderIso hp hq).toHomeomorph.symm.continuous

/-- Generalized two-parameter sine $\sin_{p,q}(x)$, defined on $[0, \pi_{p,q}/2]$ as the inverse
of $F_{p,q}$ and extended to $\mathbb{R}$ as a $2\pi_{p,q}$-periodic odd function. -/
def sinPQ (p q x : ℝ) : ℝ :=
  Function.invFunOn (arcsinPQ p q) (Set.Icc (-1) 1) (periodFold (piPQ p q / 2) x)

/-- Generalized two-parameter cosine $\cos_{p,q}(x)$, agreeing with
$(1 - \sin_{p,q}^q x)^{1/p}$ on $[0, \pi_{p,q}/2]$ and extended to $\mathbb{R}$ as a
$2\pi_{p,q}$-periodic even function. -/
def cosPQ (p q x : ℝ) : ℝ :=
  (if Real.cos (π * x / piPQ p q) < 0 then -1 else 1) *
    (1 - |sinPQ p q x| ^ q) ^ (1 / p)

theorem arcsinPQ_sinPQ_of_mem_Icc {p q x : ℝ} (hp : 1 < p) (hq : 0 < q)
    (hx : x ∈ Set.Icc (-(piPQ p q / 2)) (piPQ p q / 2)) :
    arcsinPQ p q (sinPQ p q x) = x := by
  have hh : 0 < piPQ p q / 2 := half_pos (piPQ_pos hp hq)
  rw [sinPQ, periodFold_of_mem_Icc hh hx]
  exact Function.invFunOn_eq ((bijOn_arcsinPQ hp hq).surjOn hx)

theorem sinPQ_mem_Icc {p q : ℝ} (hp : 1 < p) (hq : 0 < q) (x : ℝ) :
    sinPQ p q x ∈ Set.Icc (-1 : ℝ) 1 := by
  have hh : 0 < piPQ p q / 2 := half_pos (piPQ_pos hp hq)
  exact Function.invFunOn_mem ((bijOn_arcsinPQ hp hq).surjOn (periodFold_mem_Icc hh x))

theorem sinPQ_arcsinPQ {p q y : ℝ} (hp : 1 < p) (hq : 0 < q) (hy : y ∈ Set.Icc (-1 : ℝ) 1) :
    sinPQ p q (arcsinPQ p q y) = y := by
  have hh : 0 < piPQ p q / 2 := half_pos (piPQ_pos hp hq)
  have hmem := (bijOn_arcsinPQ hp hq).mapsTo hy
  rw [sinPQ, periodFold_of_mem_Icc hh hmem]
  exact (bijOn_arcsinPQ hp hq).injOn
    (Function.invFunOn_mem ((bijOn_arcsinPQ hp hq).surjOn hmem)) hy
    (Function.invFunOn_eq ((bijOn_arcsinPQ hp hq).surjOn hmem))

@[simp]
theorem sinPQ_zero {p q : ℝ} (hp : 1 < p) (hq : 0 < q) : sinPQ p q 0 = 0 := by
  simpa using sinPQ_arcsinPQ hp hq (by norm_num : (0 : ℝ) ∈ Set.Icc (-1) 1)

theorem sinPQ_piPQ_div_two {p q : ℝ} (hp : 1 < p) (hq : 0 < q) :
    sinPQ p q (piPQ p q / 2) = 1 := by
  rw [← arcsinPQ_one p q]
  exact sinPQ_arcsinPQ hp hq (by norm_num)

theorem sinPQ_neg {p q : ℝ} (hp : 1 < p) (hq : 0 < q) (x : ℝ) :
    sinPQ p q (-x) = -sinPQ p q x := by
  have hh : 0 < piPQ p q / 2 := half_pos (piPQ_pos hp hq)
  have hx := sinPQ_mem_Icc hp hq x
  have hneg_mem : -sinPQ p q x ∈ Set.Icc (-1 : ℝ) 1 := ⟨by linarith [hx.2], by linarith [hx.1]⟩
  have h1 : arcsinPQ p q (sinPQ p q (-x)) = periodFold (piPQ p q / 2) (-x) :=
    Function.invFunOn_eq ((bijOn_arcsinPQ hp hq).surjOn (periodFold_mem_Icc hh (-x)))
  have h2 : arcsinPQ p q (-sinPQ p q x) = periodFold (piPQ p q / 2) (-x) := by
    rw [arcsinPQ_neg, periodFold_neg]
    congr 1
    exact Function.invFunOn_eq ((bijOn_arcsinPQ hp hq).surjOn (periodFold_mem_Icc hh x))
  exact (strictMonoOn_arcsinPQ hp hq).injOn
    (sinPQ_mem_Icc hp hq (-x)) hneg_mem (h1.trans h2.symm)

theorem sinPQ_add_piPQ {p q : ℝ} (hp : 1 < p) (hq : 0 < q) (x : ℝ) :
    sinPQ p q (x + piPQ p q) = -sinPQ p q x := by
  have hh : 0 < piPQ p q / 2 := half_pos (piPQ_pos hp hq)
  have hx := sinPQ_mem_Icc hp hq x
  have hneg_mem : -sinPQ p q x ∈ Set.Icc (-1 : ℝ) 1 := ⟨by linarith [hx.2], by linarith [hx.1]⟩
  have hsplit : x + piPQ p q = x + 2 * (piPQ p q / 2) := by ring
  have h1 : arcsinPQ p q (sinPQ p q (x + piPQ p q)) =
      periodFold (piPQ p q / 2) (x + piPQ p q) :=
    Function.invFunOn_eq ((bijOn_arcsinPQ hp hq).surjOn (periodFold_mem_Icc hh (x + piPQ p q)))
  have h2 : arcsinPQ p q (-sinPQ p q x) = periodFold (piPQ p q / 2) (x + piPQ p q) := by
    rw [arcsinPQ_neg, hsplit, periodFold_add_two_mul hh x]
    congr 1
    exact Function.invFunOn_eq ((bijOn_arcsinPQ hp hq).surjOn (periodFold_mem_Icc hh x))
  exact (strictMonoOn_arcsinPQ hp hq).injOn
    (sinPQ_mem_Icc hp hq (x + piPQ p q)) hneg_mem (h1.trans h2.symm)

theorem sinPQ_nonneg_of_mem_Icc {p q x : ℝ} (hp : 1 < p) (hq : 0 < q)
    (hx : x ∈ Set.Icc 0 (piPQ p q / 2)) : 0 ≤ sinPQ p q x := by
  have hh : 0 < piPQ p q / 2 := half_pos (piPQ_pos hp hq)
  rw [← sinPQ_zero hp hq,
    ← (strictMonoOn_arcsinPQ hp hq).le_iff_le
      (sinPQ_mem_Icc hp hq 0) (sinPQ_mem_Icc hp hq x),
    arcsinPQ_sinPQ_of_mem_Icc hp hq ⟨by linarith [hh], by linarith⟩,
    arcsinPQ_sinPQ_of_mem_Icc hp hq ⟨by linarith [hh, hx.1], hx.2⟩]
  exact hx.1

theorem sinPQ_pos_of_mem_Ioo {p q x : ℝ} (hp : 1 < p) (hq : 0 < q)
    (hx : x ∈ Set.Ioo 0 (piPQ p q / 2)) : 0 < sinPQ p q x := by
  have hh : 0 < piPQ p q / 2 := half_pos (piPQ_pos hp hq)
  rw [← sinPQ_zero hp hq,
    ← (strictMonoOn_arcsinPQ hp hq).lt_iff_lt
      (sinPQ_mem_Icc hp hq 0) (sinPQ_mem_Icc hp hq x),
    arcsinPQ_sinPQ_of_mem_Icc hp hq ⟨by linarith [hh], by linarith⟩,
    arcsinPQ_sinPQ_of_mem_Icc hp hq ⟨by linarith [hh, hx.1], hx.2.le⟩]
  exact hx.1

theorem sinPQ_lt_one_of_mem_Ioo {p q x : ℝ} (hp : 1 < p) (hq : 0 < q)
    (hx : x ∈ Set.Ioo 0 (piPQ p q / 2)) : sinPQ p q x < 1 := by
  have hh : 0 < piPQ p q / 2 := half_pos (piPQ_pos hp hq)
  rw [← sinPQ_piPQ_div_two hp hq,
    ← (strictMonoOn_arcsinPQ hp hq).lt_iff_lt
      (sinPQ_mem_Icc hp hq x) (sinPQ_mem_Icc hp hq (piPQ p q / 2)),
    arcsinPQ_sinPQ_of_mem_Icc hp hq ⟨by linarith [hh, hx.1], hx.2.le⟩,
    arcsinPQ_sinPQ_of_mem_Icc hp hq ⟨by linarith [hh], le_rfl⟩]
  exact hx.2

/-- On $[0, \pi_{p,q}/2]$, $\cos_{p,q} x = (1 - \sin_{p,q}^q x)^{1/p}$. -/
theorem cosPQ_eq_of_mem_Icc {p q x : ℝ} (hp : 1 < p) (hq : 0 < q)
    (hx : x ∈ Set.Icc 0 (piPQ p q / 2)) :
    cosPQ p q x = (1 - (sinPQ p q x) ^ q) ^ (1 / p) := by
  have hpi : 0 < piPQ p q := piPQ_pos hp hq
  have hsin : 0 ≤ sinPQ p q x := sinPQ_nonneg_of_mem_Icc hp hq hx
  rw [cosPQ, abs_of_nonneg hsin]
  rcases eq_or_lt_of_le hx.2 with rfl | hlt
  · have harg : π * (piPQ p q / 2) / piPQ p q = π / 2 := by
      field_simp [hpi.ne']
    have hcos : Real.cos (π * (piPQ p q / 2) / piPQ p q) = 0 := by
      rw [harg, Real.cos_pi_div_two]
    split_ifs with hlt_cos
    · linarith
    · exact one_mul _
  · have hnonneg : 0 ≤ π * x / piPQ p q := by positivity [hx.1]
    have hlt_arg : π * x / piPQ p q < π / 2 := by
      rw [div_lt_div_iff₀ hpi two_pos]
      nlinarith [Real.pi_pos]
    have hcos : 0 < Real.cos (π * x / piPQ p q) :=
      Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hlt_arg⟩
    split_ifs with hlt_cos
    · linarith
    · exact one_mul _

/-- Generalized Pythagorean identity $|\cos_{p,q} x|^p + |\sin_{p,q} x|^q = 1$ on $\mathbb{R}$. -/
theorem abs_cosPQ_rpow_add_abs_sinPQ_rpow {p q : ℝ} (hp : 1 < p) (hq : 0 < q) (x : ℝ) :
    |cosPQ p q x| ^ p + |sinPQ p q x| ^ q = 1 := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hs := sinPQ_mem_Icc hp hq x
  have hle : |sinPQ p q x| ^ q ≤ 1 := by
    calc |sinPQ p q x| ^ q ≤ 1 ^ q :=
          Real.rpow_le_rpow (abs_nonneg _) (abs_le.mpr hs) hq.le
      _ = 1 := Real.one_rpow q
  have hsub : 0 ≤ 1 - |sinPQ p q x| ^ q := sub_nonneg.mpr hle
  rw [cosPQ, abs_mul, abs_ite, abs_neg, abs_one, ite_self, one_mul,
    abs_of_nonneg (Real.rpow_nonneg hsub _), ← Real.rpow_mul hsub,
    one_div_mul_cancel hp0.ne', Real.rpow_one]
  ring

/-- Principal-interval Pythagorean identity $\cos_{p,q}^p x + \sin_{p,q}^q x = 1$ on
$[0, \pi_{p,q}/2]$. -/
theorem cosPQ_rpow_add_sinPQ_rpow {p q x : ℝ} (hp : 1 < p) (hq : 0 < q)
    (hx : x ∈ Set.Icc 0 (piPQ p q / 2)) :
    (cosPQ p q x) ^ p + (sinPQ p q x) ^ q = 1 := by
  have hsin := sinPQ_nonneg_of_mem_Icc hp hq hx
  have hcos : 0 ≤ cosPQ p q x := by
    rw [cosPQ_eq_of_mem_Icc hp hq hx]
    exact Real.rpow_nonneg (sub_nonneg.mpr (by
      calc (sinPQ p q x) ^ q ≤ 1 ^ q :=
            Real.rpow_le_rpow hsin (sinPQ_mem_Icc hp hq x).2 hq.le
        _ = 1 := Real.one_rpow q)) _
  have h := abs_cosPQ_rpow_add_abs_sinPQ_rpow hp hq x
  rwa [abs_of_nonneg hcos, abs_of_nonneg hsin] at h

theorem cosPQ_pos_of_mem_Ioo {p q x : ℝ} (hp : 1 < p) (hq : 0 < q)
    (hx : x ∈ Set.Ioo 0 (piPQ p q / 2)) : 0 < cosPQ p q x := by
  rw [cosPQ_eq_of_mem_Icc hp hq (Set.Ioo_subset_Icc_self hx)]
  have hsin0 := sinPQ_pos_of_mem_Ioo hp hq hx
  have hsin1 := sinPQ_lt_one_of_mem_Ioo hp hq hx
  have hpow : (sinPQ p q x) ^ q < 1 := by
    calc (sinPQ p q x) ^ q < 1 ^ q := Real.rpow_lt_rpow hsin0.le hsin1 hq
      _ = 1 := Real.one_rpow q
  exact Real.rpow_pos_of_pos (sub_pos.mpr hpow) _

/-- Derivative $(\sin_{p,q} x)' = \cos_{p,q} x$ on $(0, \pi_{p,q}/2)$. -/
theorem hasDerivAt_sinPQ {p q x : ℝ} (hp : 1 < p) (hq : 0 < q)
    (hx : x ∈ Set.Ioo 0 (piPQ p q / 2)) :
    HasDerivAt (sinPQ p q) (cosPQ p q x) x := by
  have hh : 0 < piPQ p q / 2 := half_pos (piPQ_pos hp hq)
  set y := sinPQ p q x
  have hy0 : 0 < y := sinPQ_pos_of_mem_Ioo hp hq hx
  have hy1 : y < 1 := sinPQ_lt_one_of_mem_Ioo hp hq hx
  have hy_mem : y ∈ Set.Ioo (-1 : ℝ) 1 := ⟨by linarith, hy1⟩
  have hsub_pos : 0 < 1 - y ^ q := by
    have : y ^ q < 1 := by
      calc y ^ q < 1 ^ q := Real.rpow_lt_rpow hy0.le hy1 hq
        _ = 1 := Real.one_rpow q
    linarith
  have hd_arc : HasDerivAt (arcsinPQ p q) ((1 - y ^ q) ^ (-(1 / p))) y := by
    simpa only [abs_of_pos hy0] using hasDerivAt_arcsinPQ hp hq hy_mem
  have hd_ne : ((1 - y ^ q) ^ (-(1 / p))) ≠ 0 := (Real.rpow_pos_of_pos hsub_pos _).ne'
  have hcont_at : ContinuousAt (sinPQ p q) x := by
    have hfold : Continuous (periodFold (piPQ p q / 2)) := by
      unfold periodFold; fun_prop
    have hcomp := (continuousOn_invFunOn_arcsinPQ hp hq).comp_continuous hfold
      (periodFold_mem_Icc hh)
    exact (hcomp.continuousAt : ContinuousAt _ x)
  have hfg : ∀ᶠ z in 𝓝 x, arcsinPQ p q (sinPQ p q z) = z := by
    have hneg_lt : -(piPQ p q / 2) < x := by linarith [hh, hx.1]
    filter_upwards [Icc_mem_nhds hneg_lt hx.2] with z hz
    exact arcsinPQ_sinPQ_of_mem_Icc hp hq hz
  have hinv := hd_arc.of_local_left_inverse hcont_at hd_ne hfg
  refine hinv.congr_deriv ?_
  rw [cosPQ_eq_of_mem_Icc hp hq (Set.Ioo_subset_Icc_self hx),
    Real.rpow_neg hsub_pos.le, inv_inv]

/-- Derivative $(\cos_{p,q} x)' = -\frac{q}{p} \sin_{p,q}^{q-1} x \cos_{p,q}^{2-p} x$ on
$(0, \pi_{p,q}/2)$. -/
theorem hasDerivAt_cosPQ {p q x : ℝ} (hp : 1 < p) (hq : 0 < q)
    (hx : x ∈ Set.Ioo 0 (piPQ p q / 2)) :
    HasDerivAt (cosPQ p q)
      (-(q / p) * (sinPQ p q x) ^ (q - 1) * (cosPQ p q x) ^ (2 - p)) x := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hsin0 : 0 < sinPQ p q x := sinPQ_pos_of_mem_Ioo hp hq hx
  have hsin1 : sinPQ p q x < 1 := sinPQ_lt_one_of_mem_Ioo hp hq hx
  have hsub_pos : 0 < 1 - (sinPQ p q x) ^ q := by
    have : (sinPQ p q x) ^ q < 1 := by
      calc (sinPQ p q x) ^ q < 1 ^ q := Real.rpow_lt_rpow hsin0.le hsin1 hq
        _ = 1 := Real.one_rpow q
    linarith
  have hev : cosPQ p q =ᶠ[𝓝 x] fun t ↦ (1 - (sinPQ p q t) ^ q) ^ (1 / p) := by
    filter_upwards [Icc_mem_nhds hx.1 hx.2] with t ht
    exact cosPQ_eq_of_mem_Icc hp hq ht
  have hd_sin : HasDerivAt (fun t ↦ (sinPQ p q t) ^ q)
      (cosPQ p q x * q * (sinPQ p q x) ^ (q - 1)) x :=
    (hasDerivAt_sinPQ hp hq hx).rpow_const (p := q) (Or.inl hsin0.ne')
  have hd_base : HasDerivAt (fun t ↦ 1 - (sinPQ p q t) ^ q)
      (-(cosPQ p q x * q * (sinPQ p q x) ^ (q - 1))) x :=
    hd_sin.const_sub 1
  have hd_pow : HasDerivAt (fun t ↦ (1 - (sinPQ p q t) ^ q) ^ (1 / p))
      (-(cosPQ p q x * q * (sinPQ p q x) ^ (q - 1)) * (1 / p) *
        (1 - (sinPQ p q x) ^ q) ^ (1 / p - 1)) x :=
    hd_base.rpow_const (p := 1 / p) (Or.inl hsub_pos.ne')
  refine (hd_pow.congr_of_eventuallyEq hev).congr_deriv ?_
  have hcos_eq : (1 - (sinPQ p q x) ^ q) ^ (1 / p) = cosPQ p q x :=
    (cosPQ_eq_of_mem_Icc hp hq (Set.Ioo_subset_Icc_self hx)).symm
  have hcos_pos : 0 < cosPQ p q x := cosPQ_pos_of_mem_Ioo hp hq hx
  have hpow1 : (1 - (sinPQ p q x) ^ q) ^ (1 / p - 1) = (cosPQ p q x) ^ (1 - p) := by
    calc (1 - (sinPQ p q x) ^ q) ^ (1 / p - 1)
        = ((1 - (sinPQ p q x) ^ q) ^ (1 / p)) ^ (1 - p) := by
          rw [← Real.rpow_mul hsub_pos.le]
          congr 1
          field_simp [hp0.ne']
      _ = (cosPQ p q x) ^ (1 - p) := by rw [hcos_eq]
  have hpow2 : (cosPQ p q x) ^ (1 - p) * cosPQ p q x = (cosPQ p q x) ^ (2 - p) := by
    calc (cosPQ p q x) ^ (1 - p) * cosPQ p q x
        = (cosPQ p q x) ^ (1 - p + 1) := by rw [Real.rpow_add_one hcos_pos.ne']
      _ = (cosPQ p q x) ^ (2 - p) := by ring_nf
  rw [hpow1]
  calc -(cosPQ p q x * q * (sinPQ p q x) ^ (q - 1)) * (1 / p) * (cosPQ p q x) ^ (1 - p)
      = -(q / p) * (sinPQ p q x) ^ (q - 1) * ((cosPQ p q x) ^ (1 - p) * cosPQ p q x) := by ring
    _ = -(q / p) * (sinPQ p q x) ^ (q - 1) * (cosPQ p q x) ^ (2 - p) := by rw [hpow2]

/-- Equation (2.1): $(\cos_{p,q}^{p-1} x)' = -\frac{q}{p^*} \sin_{p,q}^{q-1} x$ on
$(0, \pi_{p,q}/2)$. -/
theorem hasDerivAt_cosPQ_rpow_sub_one {p q x : ℝ} (hp : 1 < p) (hq : 0 < q)
    (hx : x ∈ Set.Ioo 0 (piPQ p q / 2)) :
    HasDerivAt (fun t ↦ (cosPQ p q t) ^ (p - 1))
      (-(q / conjExp p) * (sinPQ p q x) ^ (q - 1)) x := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hcos_pos : 0 < cosPQ p q x := cosPQ_pos_of_mem_Ioo hp hq hx
  have hd := (hasDerivAt_cosPQ hp hq hx).rpow_const (p := p - 1) (Or.inl hcos_pos.ne')
  refine hd.congr_deriv ?_
  have hpow : (cosPQ p q x) ^ (p - 1 - 1) * (cosPQ p q x) ^ (2 - p) = 1 := by
    rw [← Real.rpow_add hcos_pos]
    have hexp : p - 1 - 1 + (2 - p) = 0 := by ring
    rw [hexp, Real.rpow_zero]
  have hcoeff : (p - 1) * (q / p) = q / conjExp p := by
    rw [conjExp_def]
    have hp1 : p - 1 ≠ 0 := sub_ne_zero.mpr hp.ne'
    field_simp [hp0.ne', hp1]
  calc -(q / p) * (sinPQ p q x) ^ (q - 1) * (cosPQ p q x) ^ (2 - p) * (p - 1) *
        (cosPQ p q x) ^ (p - 1 - 1)
      = -((p - 1) * (q / p)) * (sinPQ p q x) ^ (q - 1) *
          ((cosPQ p q x) ^ (p - 1 - 1) * (cosPQ p q x) ^ (2 - p)) := by ring
    _ = -(q / conjExp p) * (sinPQ p q x) ^ (q - 1) := by rw [hcoeff, hpow, mul_one]

/-- Diagonal compatibility: $\sin_{p,p}(x) = \sin_p(x)$ for $p > 1$ and $x \in \mathbb{R}$. -/
theorem sinPQ_self_eq_sinP {p : ℝ} (hp : 1 < p) (x : ℝ) :
    sinPQ p p x = Real.sinP p x := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hpi : piPQ p p = Real.piP p := piPQ_self_eq_piP hp
  have hh : 0 < piPQ p p / 2 := half_pos (piPQ_pos hp hp0)
  have harc_eq : ∀ y : ℝ, arcsinPQ p p y = Real.arcsinP p y := fun y ↦ by
    rw [arcsinPQ_def, Real.arcsinP_def]
  have hu_pq : periodFold (piPQ p p / 2) x ∈
      Set.Icc (-(piPQ p p / 2)) (piPQ p p / 2) :=
    periodFold_mem_Icc hh x
  have hfold : (Real.piP p / π) * Real.arcsin (Real.sin (π * x / Real.piP p)) =
      periodFold (piPQ p p / 2) x := by
    rw [periodFold, hpi]
    field_simp [Real.pi_ne_zero]
  have hu_p : (Real.piP p / π) * Real.arcsin (Real.sin (π * x / Real.piP p)) ∈
      Set.Icc (-(Real.piP p / 2)) (Real.piP p / 2) := by
    rw [hfold, ← hpi]
    exact hu_pq
  have h1 : Real.arcsinP p (sinPQ p p x) = periodFold (piPQ p p / 2) x := by
    rw [← harc_eq]
    exact Function.invFunOn_eq ((bijOn_arcsinPQ hp hp0).surjOn hu_pq)
  have h2 : Real.arcsinP p (Real.sinP p x) = periodFold (piPQ p p / 2) x := by
    rw [Real.sinP_def, ← hfold]
    exact Function.invFunOn_eq ((Real.bijOn_arcsinP hp).surjOn hu_p)
  exact (Real.strictMonoOn_arcsinP hp).injOn
    (sinPQ_mem_Icc hp hp0 x)
    (abs_le.mp (Real.abs_sinP_le_one hp x)) (h1.trans h2.symm)

/-- Diagonal compatibility on $(0, \pi_p / 2)$: $\cos_{p,p}(x) = \cos_p(x)$ for $p > 1$. -/
theorem cosPQ_self_eq_cosP {p x : ℝ} (hp : 1 < p) (hx : x ∈ Set.Ioo 0 (Real.piP p / 2)) :
    cosPQ p p x = Real.cosP p x := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hx' : x ∈ Set.Ioo 0 (piPQ p p / 2) := by rwa [piPQ_self_eq_piP hp]
  have hd : HasDerivAt (Real.sinP p) (cosPQ p p x) x :=
    (hasDerivAt_sinPQ hp hp0 hx').congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun t ↦ (sinPQ_self_eq_sinP hp t).symm)
  rw [Real.cosP_def, hd.deriv]

end Papers.arxiv_2510_11443

