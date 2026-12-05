/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Conrad J. Burden, Robert C. Griffiths, "The
   Feller diffusion conditioned on a single ancestral founder", arXiv:2504.19428,
   https://arxiv.org/abs/2504.19428, DOI: https://doi.org/10.1016/j.tpb.2025.09.001. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Probability.Distributions.Exponential
public import Papers.arxiv_2504_19428.MuBeta
public import TauCeti.Analysis.SpecialFunctions.BesselI

import Mathlib.MeasureTheory.Integral.Lebesgue.Countable
import TauCeti.Probability.Distributions.Exponential.Basic

/-!
# Feller Branching Diffusion Generator and Poisson-Gamma Regular Transition Density

Formalizes the infinitesimal generator of the Feller branching diffusion, the Poisson-gamma mixture
terms $f_l(x_0, x; t)$, the regular transition density $f(x_0, x; t)$ on $(0, \infty)$, its
modified Bessel closed form, and gamma moment and Laplace integrals from Burden and Griffiths,
*The Feller diffusion conditioned on a single ancestral founder* (`arXiv:2504.19428`).

## Main declarations

* `Papers.«arxiv-2504.19428».fellerDiffGenerator`,
  `Papers.«arxiv-2504.19428».fellerDiffGenerator_def`: the Feller diffusion infinitesimal generator
  $\mathcal{L} u(x) = \frac{1}{2} x u''(x) + \alpha x u'(x)$.
* `Papers.«arxiv-2504.19428».fellerTerm`, `Papers.«arxiv-2504.19428».fellerRegularDensity`,
  `Papers.«arxiv-2504.19428».hasSum_fellerRegularDensity`,
  `Papers.«arxiv-2504.19428».fellerRegularDensity_eq_besselI`: the Poisson-gamma mixture components
  $f_l(x_0, x; t)$ and regular density $f(x_0, x; t)$ on $(0, \infty)$, together with the modified
  Bessel closed form in terms of `Real.besselI 1`.
* `Papers.«arxiv-2504.19428».integral_fellerRegularDensity_Ioi`,
  `Papers.«arxiv-2504.19428».integrableOn_exp_mul_fellerRegularDensity`,
  `Papers.«arxiv-2504.19428».lintegral_fellerRegularDensity_mul_exp`: survival-mass and Laplace
  integral evaluations on $(0, \infty)$.

## Source correspondence

* Section 2.1 (`\label{FellerGenerator}`, `\label{Poisson_Gamma}`, `\label{flDef}`):
  `fellerDiffGenerator`, `fellerTerm`, `fellerRegularDensity`,
  `integral_fellerRegularDensity_Ioi`.
* Appendix B (`\label{sec:Alternate_f}`, `\label{modBesselDensity}`):
  `hasSum_fellerTerm_bessel_core`, `hasSum_fellerRegularDensity`,
  `fellerRegularDensity_eq_besselI`.

## Formalization notes

None.
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set Topology
open scoped ENNReal NNReal Nat

namespace Papers.arxiv_2504_19428

/-! ### Generator of the Feller Branching Diffusion -/

/-- The infinitesimal generator of the Feller branching diffusion with drift $\alpha$:
$(\mathcal{L} u)(x) = \frac{1}{2} x u''(x) + \alpha x u'(x)$. -/
def fellerDiffGenerator (α : ℝ) (u : ℝ → ℝ) (x : ℝ) : ℝ :=
  (1 / 2) * x * deriv (deriv u) x + α * x * deriv u x

/-- Definitional unfolding of `fellerDiffGenerator`. -/
theorem fellerDiffGenerator_def (α : ℝ) (u : ℝ → ℝ) (x : ℝ) :
    fellerDiffGenerator α u x = (1 / 2) * x * deriv (deriv u) x + α * x * deriv u x :=
  (rfl)

/-! ### Poisson-Gamma Mixture Terms and Regular Transition Density -/

/-- The $l$-th Poisson-gamma mixture term $f_l(x_0, x; t)$ in the Feller transition density:
for $l \ge 1$ and $x \ge 0$,
$$f_l(x_0, x; t) = \frac{(x_0 \mu(t; \alpha))^l}{l!} e^{-x_0 \mu(t; \alpha)}
\frac{x^{l - 1} e^{-x / \beta(t; \alpha)}}{\beta(t; \alpha)^l (l - 1)!},$$
and $0$ otherwise. -/
def fellerTerm (α : ℝ) (l : ℕ) (x₀ x t : ℝ) : ℝ :=
  if 0 < l ∧ 0 ≤ x then
    (x₀ * fellerMu α t) ^ l / (l ! : ℝ) * Real.exp (-x₀ * fellerMu α t) *
      (x ^ (l - 1) * Real.exp (-x / fellerBeta α t) /
        (fellerBeta α t ^ l * ((l - 1)! : ℝ)))
  else 0

/-- Definitional unfolding of `fellerTerm`. -/
theorem fellerTerm_def (α : ℝ) (l : ℕ) (x₀ x t : ℝ) :
    fellerTerm α l x₀ x t =
      if 0 < l ∧ 0 ≤ x then
        (x₀ * fellerMu α t) ^ l / (l ! : ℝ) * Real.exp (-x₀ * fellerMu α t) *
          (x ^ (l - 1) * Real.exp (-x / fellerBeta α t) /
            (fellerBeta α t ^ l * ((l - 1)! : ℝ)))
      else 0 :=
  (rfl)

/-- Evaluation of `fellerTerm` for $l \ge 1$ and $x \ge 0$. -/
@[simp, grind =]
theorem fellerTerm_apply (α : ℝ) {l : ℕ} (hl : 1 ≤ l) (x₀ : ℝ) {x : ℝ} (hx : 0 ≤ x) (t : ℝ) :
    fellerTerm α l x₀ x t =
      (x₀ * fellerMu α t) ^ l / (l ! : ℝ) * Real.exp (-x₀ * fellerMu α t) *
        (x ^ (l - 1) * Real.exp (-x / fellerBeta α t) /
          (fellerBeta α t ^ l * ((l - 1)! : ℝ))) := by
  have hl0 : 0 < l := Nat.lt_of_lt_of_le Nat.zero_lt_one hl
  simp [fellerTerm_def, hl0, hx]

/-- `fellerTerm` vanishes at $l = 0$. -/
@[simp, grind =]
theorem fellerTerm_zero_index (α x₀ x t : ℝ) : fellerTerm α 0 x₀ x t = 0 := by
  simp [fellerTerm_def]

/-- `fellerTerm` vanishes for $x < 0$. -/
theorem fellerTerm_of_neg (α : ℝ) (l : ℕ) (x₀ : ℝ) {x : ℝ} (hx : x < 0) (t : ℝ) :
    fellerTerm α l x₀ x t = 0 := by
  simp [fellerTerm_def, not_le.mpr hx]

/-- `fellerTerm` vanishes at $x_0 = 0$. -/
@[simp, grind =]
theorem fellerTerm_zero_x0 (α : ℝ) (l : ℕ) (x t : ℝ) : fellerTerm α l 0 x t = 0 := by
  rw [fellerTerm_def]
  split_ifs with h
  · have hl : l ≠ 0 := h.1.ne'
    simp [zero_pow hl]
  · rfl

/-- Nonnegativity of `fellerTerm` for $x_0 \ge 0$ and $t > 0$. -/
theorem fellerTerm_nonneg (α : ℝ) (l : ℕ) {x₀ : ℝ} (hx₀ : 0 ≤ x₀) (x : ℝ) {t : ℝ} (ht : 0 < t) :
    0 ≤ fellerTerm α l x₀ x t := by
  rw [fellerTerm_def]
  split_ifs with h
  · have hmu := fellerMu_pos α ht
    have hbeta := fellerBeta_pos α ht
    have hx := h.2
    positivity
  · exact le_rfl

/-- Connection between `fellerTerm` and Mathlib's `gammaPDFReal`: for $l \ge 1$, $t > 0$, and
$x > 0$, `fellerTerm α l x₀ x t` equals the Poisson weight times `gammaPDFReal l (β(t; α))⁻¹ x`. -/
theorem fellerTerm_eq_poisson_mul_gammaPDFReal (α : ℝ) {l : ℕ} (hl : 1 ≤ l) (x₀ : ℝ) {x t : ℝ}
    (hx : 0 < x) (ht : 0 < t) :
    fellerTerm α l x₀ x t =
      Real.exp (-x₀ * fellerMu α t) * (x₀ * fellerMu α t) ^ l / (l ! : ℝ) *
        gammaPDFReal (l : ℝ) (fellerBeta α t)⁻¹ x := by
  rw [fellerTerm_apply α hl x₀ hx.le t, gammaPDFReal, ite_eq_left hx.le]
  have hbeta : 0 < fellerBeta α t := fellerBeta_pos α ht
  have hgam : Real.Gamma (l : ℝ) = ((l - 1)! : ℝ) := by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.pos_iff_ne_zero.mp hl)
    simpa [Nat.cast_add, Nat.cast_one] using Real.Gamma_nat_eq_factorial m
  have hpow1 : (fellerBeta α t)⁻¹ ^ (l : ℝ) = (fellerBeta α t ^ l)⁻¹ := by
    rw [Real.rpow_natCast, inv_pow]
  have hpow2 : x ^ ((l : ℝ) - 1) = x ^ (l - 1) := by
    rw [← Real.rpow_natCast]
    congr 1
    rw [Nat.cast_sub hl, Nat.cast_one]
  rw [hgam, hpow1, hpow2, ← div_eq_inv_mul, neg_div]
  ring

/-- Measurability of $x \mapsto f_l(x_0, x; t)$. -/
@[fun_prop]
theorem measurable_fellerTerm_x (α : ℝ) (l : ℕ) (x₀ t : ℝ) :
    Measurable (fun x ↦ fellerTerm α l x₀ x t) := by
  simp_rw [fellerTerm_def]
  by_cases hl : 0 < l
  · simp only [hl, true_and]
    refine Measurable.ite measurableSet_Ici ?_ measurable_const
    exact measurable_const.mul
      (((measurable_id.pow_const (l - 1)).mul
        (Real.measurable_exp.comp (measurable_id.neg.div_const _))).div_const _)
  · simp only [hl, false_and, ↓reduceIte]
    exact measurable_const

/-- The regular (absolutely continuous) part of the Feller transition density:
$f(x_0, x; t) = \sum_{l = 1}^\infty f_l(x_0, x; t)$. -/
def fellerRegularDensity (α x₀ x t : ℝ) : ℝ :=
  ∑' l : ℕ, fellerTerm α l x₀ x t

/-- Definitional unfolding of `fellerRegularDensity`. -/
theorem fellerRegularDensity_def (α x₀ x t : ℝ) :
    fellerRegularDensity α x₀ x t = ∑' l : ℕ, fellerTerm α l x₀ x t :=
  (rfl)

/-- `fellerRegularDensity` vanishes for $x < 0$. -/
theorem fellerRegularDensity_of_neg (α x₀ : ℝ) {x : ℝ} (hx : x < 0) (t : ℝ) :
    fellerRegularDensity α x₀ x t = 0 := by
  rw [fellerRegularDensity_def]
  simp [fellerTerm_of_neg α _ x₀ hx t]

/-- `fellerRegularDensity` vanishes at $x_0 = 0$. -/
@[simp, grind =]
theorem fellerRegularDensity_zero_x0 (α x t : ℝ) : fellerRegularDensity α 0 x t = 0 := by
  rw [fellerRegularDensity_def]
  simp

/-- Summation of the Poisson-gamma series with positive parameters $a, b, c > 0$ into a modified
Bessel function of the first kind of order $1$. -/
theorem hasSum_fellerTerm_bessel_core {a b c : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) :
    HasSum
      (fun l : ℕ ↦
        if 0 < l then
          a ^ l / (l ! : ℝ) * Real.exp (-a) *
            (b ^ (l - 1) * Real.exp (-b / c) / (c ^ l * ((l - 1)! : ℝ)))
        else 0)
      (Real.exp (-a - b / c) * Real.sqrt (a / (b * c)) *
        Real.besselI 1 (2 * Real.sqrt (b * a / c))) := by
  rw [← hasSum_nat_add_iff' 1]
  simp only [Finset.range_one, Finset.sum_singleton, lt_self_iff_false, ↓reduceIte, sub_zero,
    Nat.succ_pos, Nat.add_sub_cancel]
  have hB := (Real.hasSum_besselI_natCast 1 (2 * Real.sqrt (b * a / c))).mul_left
    (Real.exp (-a - b / c) * Real.sqrt (a / (b * c)))
  rw [Nat.cast_one] at hB
  refine hB.congr_fun fun j ↦ ?_
  have hhalf : 2 * Real.sqrt (b * a / c) / 2 = Real.sqrt (b * a / c) := by ring
  have hpow_even : Real.sqrt (b * a / c) ^ (2 * j + 1) =
      (b * a / c) ^ j * Real.sqrt (b * a / c) := by
    rw [pow_add, pow_one, pow_mul, Real.sq_sqrt (by positivity)]
  have hsqrt_prod : Real.sqrt (a / (b * c)) * Real.sqrt (b * a / c) = a / c := by
    rw [← Real.sqrt_mul (by positivity)]
    have hEq : a / (b * c) * (b * a / c) = (a / c) ^ 2 := by field_simp [hb.ne', hc.ne']
    rw [hEq, Real.sqrt_sq (by positivity)]
  have hexp : Real.exp (-a - b / c) = Real.exp (-a) * Real.exp (-b / c) := by
    rw [← Real.exp_add]; congr 1; ring
  have hmul_pow : (b * a / c) ^ j = b ^ j * a ^ j / c ^ j := by rw [div_pow, mul_pow]
  have hne1 : (j ! : ℝ) ≠ 0 := by positivity
  have hne2 : ((j + 1)! : ℝ) ≠ 0 := by positivity
  have hne3 : c ^ j ≠ 0 := by positivity
  rw [hhalf, hpow_even, hexp, hmul_pow]
  have hrearr :
      Real.exp (-a) * Real.exp (-b / c) * Real.sqrt (a / (b * c)) *
          (b ^ j * a ^ j / c ^ j * Real.sqrt (b * a / c) / ((j ! : ℝ) * ((j + 1)! : ℝ))) =
        Real.exp (-a) * Real.exp (-b / c) *
          (Real.sqrt (a / (b * c)) * Real.sqrt (b * a / c)) *
          (b ^ j * a ^ j / c ^ j / ((j ! : ℝ) * ((j + 1)! : ℝ))) := by ring
  rw [hrearr, hsqrt_prod, pow_succ, pow_succ]
  field_simp [hne1, hne2, hne3, hc.ne']

/-- `HasSum` evaluation of the Poisson-gamma series `fellerTerm` for $x_0, x, t > 0$ in terms of
the modified Bessel function $I_1$. -/
theorem hasSum_fellerRegularDensity (α : ℝ) {x₀ x t : ℝ} (hx₀ : 0 < x₀) (hx : 0 < x)
    (ht : 0 < t) :
    HasSum (fun l : ℕ ↦ fellerTerm α l x₀ x t)
      (Real.exp (-x₀ * fellerMu α t - x / fellerBeta α t) *
        Real.sqrt (x₀ * fellerMu α t / (x * fellerBeta α t)) *
        Real.besselI 1 (2 * Real.sqrt (x * (x₀ * fellerMu α t) / fellerBeta α t))) := by
  have ha : 0 < x₀ * fellerMu α t := mul_pos hx₀ (fellerMu_pos α ht)
  have hc : 0 < fellerBeta α t := fellerBeta_pos α ht
  have h := hasSum_fellerTerm_bessel_core ha hx hc
  have hneg : -(x₀ * fellerMu α t) = -x₀ * fellerMu α t := by ring
  rw [hneg] at h
  refine h.congr_fun fun l ↦ ?_
  rw [fellerTerm_def]
  by_cases hl : 0 < l
  · simp [hl, hx.le]
  · simp [hl]

/-- Modified Bessel representation of the regular Feller transition density for $x_0, x, t > 0$. -/
theorem fellerRegularDensity_eq_besselI (α : ℝ) {x₀ x t : ℝ} (hx₀ : 0 < x₀) (hx : 0 < x)
    (ht : 0 < t) :
    fellerRegularDensity α x₀ x t =
      Real.exp (-x₀ * fellerMu α t - x / fellerBeta α t) *
        Real.sqrt (x₀ * fellerMu α t / (x * fellerBeta α t)) *
        Real.besselI 1 (2 * Real.sqrt (x * x₀ * fellerMu α t / fellerBeta α t)) := by
  rw [fellerRegularDensity_def, (hasSum_fellerRegularDensity α hx₀ hx ht).tsum_eq]
  have harg : x * (x₀ * fellerMu α t) / fellerBeta α t =
      x * x₀ * fellerMu α t / fellerBeta α t := by ring
  rw [harg]

/-- Summability of `fellerTerm α · x₀ x t` for $x_0 \ge 0$, $x \in \mathbb{R}$, and $t > 0$. -/
theorem summable_fellerTerm (α : ℝ) {x₀ : ℝ} (hx₀ : 0 ≤ x₀) (x : ℝ) {t : ℝ} (ht : 0 < t) :
    Summable (fun l : ℕ ↦ fellerTerm α l x₀ x t) := by
  rcases hx₀.eq_or_lt with rfl | hx₀_pos
  · simp only [fellerTerm_zero_x0]
    exact summable_zero
  · rcases lt_trichotomy x 0 with hx_neg | rfl | hx_pos
    · simp only [fellerTerm_of_neg α _ x₀ hx_neg t]
      exact summable_zero
    · refine summable_of_ne_finset_zero (s := {1}) fun l hl ↦ ?_
      rw [Finset.mem_singleton] at hl
      rw [fellerTerm_def]
      split_ifs with h
      · have hsub : l - 1 ≠ 0 := by omega
        simp [zero_pow hsub]
      · rfl
    · exact (hasSum_fellerRegularDensity α hx₀_pos hx_pos ht).summable

/-- Nonnegativity of `fellerRegularDensity` for $x_0 \ge 0$ and $t > 0$. -/
theorem fellerRegularDensity_nonneg (α : ℝ) {x₀ : ℝ} (hx₀ : 0 ≤ x₀) (x : ℝ) {t : ℝ}
    (ht : 0 < t) : 0 ≤ fellerRegularDensity α x₀ x t :=
  tsum_nonneg fun l ↦ fellerTerm_nonneg α l hx₀ x ht

/-- Positivity of `fellerRegularDensity` for $x_0, x, t > 0$. -/
theorem fellerRegularDensity_pos (α : ℝ) {x₀ x t : ℝ} (hx₀ : 0 < x₀) (hx : 0 < x) (ht : 0 < t) :
    0 < fellerRegularDensity α x₀ x t := by
  rw [fellerRegularDensity_eq_besselI α hx₀ hx ht]
  have hmu := fellerMu_pos α ht
  have hbeta := fellerBeta_pos α ht
  have hB : 0 < Real.besselI 1 (2 * Real.sqrt (x * x₀ * fellerMu α t / fellerBeta α t)) :=
    Real.besselI_pos (by norm_num) (by positivity)
  positivity

/-- Measurability of $x \mapsto f(x_0, x; t)$. -/
@[fun_prop]
theorem measurable_fellerRegularDensity_x (α x₀ t : ℝ) :
    Measurable (fun x ↦ fellerRegularDensity α x₀ x t) := by
  simp_rw [fellerRegularDensity_def]
  exact Measurable.tsum fun l ↦ measurable_fellerTerm_x α l x₀ t

/-- Joint measurability of $(x_0, x) \mapsto f(x_0, x; t)$. -/
@[fun_prop]
theorem measurable_fellerRegularDensity_joint (α t : ℝ) :
    Measurable (fun p : ℝ × ℝ ↦ fellerRegularDensity α p.1 p.2 t) := by
  simp_rw [fellerRegularDensity_def]
  refine Measurable.tsum fun l ↦ ?_
  simp_rw [fellerTerm_def]
  by_cases hl : 0 < l
  · simp only [hl, true_and]
    refine Measurable.ite (measurableSet_Ici.preimage measurable_snd) ?_ measurable_const
    exact (((measurable_fst.mul measurable_const).pow_const l).div_const _ |>.mul
      (Real.measurable_exp.comp (measurable_fst.neg.mul measurable_const))).mul
      (((measurable_snd.pow_const (l - 1)).mul
        (Real.measurable_exp.comp (measurable_snd.neg.div_const _))).div_const _)
  · simp only [hl, false_and, ↓reduceIte]
    exact measurable_const

/-- Continuity of $x \mapsto f(x_0, x; t)$ on $(0, \infty)$ for $x_0 > 0, t > 0$. -/
theorem continuousOn_fellerRegularDensity_x (α : ℝ) {x₀ t : ℝ} (hx₀ : 0 < x₀) (ht : 0 < t) :
    ContinuousOn (fun x ↦ fellerRegularDensity α x₀ x t) (Set.Ioi 0) := by
  have hcont : ContinuousOn
      (fun x ↦ Real.exp (-x₀ * fellerMu α t - x / fellerBeta α t) *
        Real.sqrt (x₀ * fellerMu α t / (x * fellerBeta α t)) *
        Real.besselI 1 (2 * Real.sqrt (x * x₀ * fellerMu α t / fellerBeta α t)))
      (Set.Ioi 0) := by
    have h1 : ContinuousOn (fun x ↦ Real.exp (-x₀ * fellerMu α t - x / fellerBeta α t))
        (Set.Ioi 0) :=
      (Real.continuous_exp.comp (continuous_const.sub (continuous_id.div_const _))).continuousOn
    have h2 : ContinuousOn (fun x ↦ Real.sqrt (x₀ * fellerMu α t / (x * fellerBeta α t)))
        (Set.Ioi 0) := by
      refine Real.continuous_sqrt.comp_continuousOn ?_
      refine continuousOn_const.div (continuousOn_id.mul continuousOn_const) fun x hx ↦ ?_
      exact mul_ne_zero (ne_of_gt hx) (fellerBeta_ne_zero α ht)
    have h3 : ContinuousOn
        (fun x ↦ Real.besselI 1 (2 * Real.sqrt (x * x₀ * fellerMu α t / fellerBeta α t)))
        (Set.Ioi 0) := by
      have hB : Continuous (Real.besselI 1) := by simpa using Real.continuous_besselI_natCast 1
      exact (hB.comp (continuous_const.mul (Real.continuous_sqrt.comp
        (((continuous_id.mul continuous_const).mul continuous_const).div_const _)))).continuousOn
    exact (h1.mul h2).mul h3
  exact hcont.congr fun x hx ↦ fellerRegularDensity_eq_besselI α hx₀ hx ht

/-! ### Gamma Moment and Laplace Integrals on $(0, \infty)$ -/

/-- Integrability of $x^n e^{-r x}$ on $(0, \infty)$ for $r > 0$. -/
theorem integrableOn_pow_mul_exp_neg_Ioi (n : ℕ) {r : ℝ} (hr : 0 < r) :
    IntegrableOn (fun x : ℝ ↦ x ^ n * Real.exp (-(r * x))) (Set.Ioi 0) := by
  have h := (TauCeti.Probability.integrable_expMeasure_iff_integrableOn_Ioi hr
    (fun x : ℝ ↦ x ^ n)).mp (TauCeti.Probability.integrable_pow_expMeasure hr n)
  have hdiv : IntegrableOn (fun x : ℝ ↦ r⁻¹ * ((r * Real.exp (-(r * x))) • x ^ n)) (Set.Ioi 0) :=
    h.const_mul r⁻¹
  refine hdiv.congr_fun (fun x _ ↦ ?_) measurableSet_Ioi
  simp only [smul_eq_mul]
  field_simp [hr.ne']

/-- Exact evaluation of the gamma moment integral $\int_0^\infty x^n e^{-r x}\,dx = n! / r^{n+1}$
for $r > 0$. -/
theorem integral_pow_mul_exp_neg_Ioi (n : ℕ) {r : ℝ} (hr : 0 < r) :
    ∫ x in Set.Ioi (0 : ℝ), x ^ n * Real.exp (-(r * x)) = (n ! : ℝ) / r ^ (n + 1) := by
  have h := TauCeti.Probability.integral_pow_expMeasure hr n
  rw [TauCeti.Probability.integral_expMeasure_eq_integral_Ioi hr] at h
  have hcongr : ∫ x in Set.Ioi (0 : ℝ), (r * Real.exp (-(r * x))) • x ^ n =
      r * ∫ x in Set.Ioi (0 : ℝ), x ^ n * Real.exp (-(r * x)) := by
    rw [← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun x _ ↦ ?_
    simp only [smul_eq_mul]
    ring
  rw [hcongr] at h
  have hne : r ^ n ≠ 0 := by positivity
  rw [pow_succ']
  field_simp [hr.ne', hne]
  linarith [show r * (r ^ n * ∫ x in Set.Ioi (0 : ℝ), x ^ n * Real.exp (-(r * x))) = (n ! : ℝ) by
    have := congrArg (· * r ^ n) h
    field_simp [hne] at this
    linarith]

private lemma integral_fellerTerm_mul_exp (α : ℝ) {l : ℕ} (hl : 1 ≤ l) (x₀ : ℝ) {t θ : ℝ}
    (ht : 0 < t) (hθ : 0 ≤ θ) :
    ∫ x in Set.Ioi (0 : ℝ), Real.exp (-θ * x) * fellerTerm α l x₀ x t =
      Real.exp (-x₀ * fellerMu α t) *
        ((x₀ * fellerMu α t) / (1 + fellerBeta α t * θ)) ^ l / (l ! : ℝ) := by
  have hbeta := fellerBeta_pos α ht
  have hr : 0 < θ + (fellerBeta α t)⁻¹ := by positivity
  have hden : 1 + fellerBeta α t * θ ≠ 0 := by positivity
  have hcongr : Set.EqOn
      (fun x ↦ Real.exp (-θ * x) * fellerTerm α l x₀ x t)
      (fun x ↦ ((x₀ * fellerMu α t) ^ l / (l ! : ℝ) * Real.exp (-x₀ * fellerMu α t) /
        (fellerBeta α t ^ l * ((l - 1)! : ℝ))) *
          (x ^ (l - 1) * Real.exp (-((θ + (fellerBeta α t)⁻¹) * x))))
      (Set.Ioi 0) := by
    intro x hx
    dsimp only
    rw [fellerTerm_apply α hl x₀ (Set.mem_Ioi.mp hx).le t]
    have hexp : Real.exp (-θ * x) * Real.exp (-x / fellerBeta α t) =
        Real.exp (-((θ + (fellerBeta α t)⁻¹) * x)) := by
      rw [← Real.exp_add]; congr 1; field_simp [hbeta.ne']; ring
    calc
      Real.exp (-θ * x) *
          ((x₀ * fellerMu α t) ^ l / (l ! : ℝ) * Real.exp (-x₀ * fellerMu α t) *
            (x ^ (l - 1) * Real.exp (-x / fellerBeta α t) /
              (fellerBeta α t ^ l * ((l - 1)! : ℝ))))
        = (x₀ * fellerMu α t) ^ l / (l ! : ℝ) * Real.exp (-x₀ * fellerMu α t) /
            (fellerBeta α t ^ l * ((l - 1)! : ℝ)) *
            (x ^ (l - 1) * (Real.exp (-θ * x) * Real.exp (-x / fellerBeta α t))) := by ring
      _ = _ := by rw [hexp]
  rw [setIntegral_congr_fun measurableSet_Ioi hcongr, integral_const_mul,
    integral_pow_mul_exp_neg_Ioi (l - 1) hr, Nat.sub_add_cancel hl]
  have hprod : fellerBeta α t * (θ + (fellerBeta α t)⁻¹) = 1 + fellerBeta α t * θ := by
    field_simp [hbeta.ne']; ring
  have hfac : ((l - 1)! : ℝ) ≠ 0 := by positivity
  have hlfac : (l ! : ℝ) ≠ 0 := by positivity
  have hpow : fellerBeta α t ^ l * (θ + (fellerBeta α t)⁻¹) ^ l =
      (1 + fellerBeta α t * θ) ^ l := by rw [← mul_pow, hprod]
  rw [div_pow]
  have hpow_ne : (1 + fellerBeta α t * θ) ^ l ≠ 0 := pow_ne_zero l hden
  have hβl_ne : fellerBeta α t ^ l ≠ 0 := pow_ne_zero l hbeta.ne'
  have hrl_ne : (θ + (fellerBeta α t)⁻¹) ^ l ≠ 0 := pow_ne_zero l hr.ne'
  calc
    (x₀ * fellerMu α t) ^ l / (l ! : ℝ) * Real.exp (-x₀ * fellerMu α t) /
        (fellerBeta α t ^ l * ((l - 1)! : ℝ)) *
        (((l - 1)! : ℝ) / (θ + (fellerBeta α t)⁻¹) ^ l)
      = Real.exp (-x₀ * fellerMu α t) * (x₀ * fellerMu α t) ^ l /
          (fellerBeta α t ^ l * (θ + (fellerBeta α t)⁻¹) ^ l) / (l ! : ℝ) := by
        field_simp [hfac, hlfac, hβl_ne, hrl_ne]
    _ = Real.exp (-x₀ * fellerMu α t) * (x₀ * fellerMu α t) ^ l /
          (1 + fellerBeta α t * θ) ^ l / (l ! : ℝ) := by rw [hpow]
    _ = _ := by ring

private lemma lintegral_fellerTerm_mul_exp (α : ℝ) {l : ℕ} (hl : 1 ≤ l) {x₀ t θ : ℝ}
    (hx₀ : 0 ≤ x₀) (ht : 0 < t) (hθ : 0 ≤ θ) :
    ∫⁻ x in Set.Ioi (0 : ℝ), ENNReal.ofReal (Real.exp (-θ * x) * fellerTerm α l x₀ x t) =
      ENNReal.ofReal (Real.exp (-x₀ * fellerMu α t) *
        ((x₀ * fellerMu α t) / (1 + fellerBeta α t * θ)) ^ l / (l ! : ℝ)) := by
  have hbeta := fellerBeta_pos α ht
  have hr : 0 < θ + (fellerBeta α t)⁻¹ := by positivity
  have hint_base : IntegrableOn
      (fun x ↦ ((x₀ * fellerMu α t) ^ l / (l ! : ℝ) * Real.exp (-x₀ * fellerMu α t) /
        (fellerBeta α t ^ l * ((l - 1)! : ℝ))) *
          (x ^ (l - 1) * Real.exp (-((θ + (fellerBeta α t)⁻¹) * x)))) (Set.Ioi 0) :=
    (integrableOn_pow_mul_exp_neg_Ioi (l - 1) hr).const_mul _
  have hint : IntegrableOn (fun x ↦ Real.exp (-θ * x) * fellerTerm α l x₀ x t) (Set.Ioi 0) := by
    refine hint_base.congr_fun (fun x hx ↦ ?_) measurableSet_Ioi
    dsimp only
    rw [fellerTerm_apply α hl x₀ (Set.mem_Ioi.mp hx).le t]
    have hexp : Real.exp (-θ * x) * Real.exp (-x / fellerBeta α t) =
        Real.exp (-((θ + (fellerBeta α t)⁻¹) * x)) := by
      rw [← Real.exp_add]; congr 1; field_simp [hbeta.ne']; ring
    rw [← hexp]
    ring
  rw [← ofReal_integral_eq_lintegral_ofReal hint
    (ae_of_all _ fun x ↦ mul_nonneg (Real.exp_pos _).le (fellerTerm_nonneg α l hx₀ x ht))]
  rw [integral_fellerTerm_mul_exp α hl x₀ ht hθ]

/-- Lebesgue integral of $x \mapsto e^{-\theta x} f(x_0, x; t)$ over $(0, \infty)$ for $x_0 \ge 0$,
$t > 0$, and $\theta \ge 0$. -/
theorem lintegral_fellerRegularDensity_mul_exp (α : ℝ) {x₀ t θ : ℝ} (hx₀ : 0 ≤ x₀)
    (ht : 0 < t) (hθ : 0 ≤ θ) :
    ∫⁻ x in Set.Ioi (0 : ℝ),
        ENNReal.ofReal (Real.exp (-θ * x) * fellerRegularDensity α x₀ x t) =
      ENNReal.ofReal
        (Real.exp (-x₀ * fellerMu α t * fellerBeta α t * θ / (1 + fellerBeta α t * θ)) -
          Real.exp (-x₀ * fellerMu α t)) := by
  have hmu := fellerMu_pos α ht
  have hbeta := fellerBeta_pos α ht
  have hden : 0 < 1 + fellerBeta α t * θ := by positivity
  have hpt : ∀ x, ENNReal.ofReal (Real.exp (-θ * x) * fellerRegularDensity α x₀ x t) =
      ∑' l : ℕ, ENNReal.ofReal (Real.exp (-θ * x) * fellerTerm α l x₀ x t) := fun x ↦ by
    rw [fellerRegularDensity_def, ← tsum_mul_left]
    exact ENNReal.ofReal_tsum_of_nonneg
      (fun l ↦ mul_nonneg (Real.exp_pos _).le (fellerTerm_nonneg α l hx₀ x ht))
      ((summable_fellerTerm α hx₀ x ht).mul_left _)
  simp_rw [hpt]
  rw [lintegral_tsum (f := fun l x ↦ ENNReal.ofReal (Real.exp (-θ * x) * fellerTerm α l x₀ x t))
    fun l ↦ (ENNReal.measurable_ofReal.comp
      ((Real.measurable_exp.comp (measurable_const.mul measurable_id)).mul
        (measurable_fellerTerm_x α l x₀ t))).aemeasurable]
  have hterm : ∀ l : ℕ,
      ∫⁻ x in Set.Ioi (0 : ℝ), ENNReal.ofReal (Real.exp (-θ * x) * fellerTerm α l x₀ x t) =
        ENNReal.ofReal (if l = 0 then 0 else
          Real.exp (-x₀ * fellerMu α t) *
            ((x₀ * fellerMu α t) / (1 + fellerBeta α t * θ)) ^ l / (l ! : ℝ)) := by
    intro l
    cases l with
    | zero => simp
    | succ m =>
      simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte]
      exact lintegral_fellerTerm_mul_exp α (Nat.succ_le_succ (Nat.zero_le m)) hx₀ ht hθ
  simp_rw [hterm]
  have hsum : HasSum
      (fun l : ℕ ↦ if l = 0 then (0 : ℝ) else
        Real.exp (-x₀ * fellerMu α t) *
          ((x₀ * fellerMu α t) / (1 + fellerBeta α t * θ)) ^ l / (l ! : ℝ))
      (Real.exp (-x₀ * fellerMu α t * fellerBeta α t * θ / (1 + fellerBeta α t * θ)) -
        Real.exp (-x₀ * fellerMu α t)) := by
    let y : ℝ := (x₀ * fellerMu α t) / (1 + fellerBeta α t * θ)
    have hexp_sum : HasSum (fun n : ℕ ↦ Real.exp (-x₀ * fellerMu α t) * (y ^ n / (n ! : ℝ)))
        (Real.exp (-x₀ * fellerMu α t) * Real.exp y) := by
      have h := (NormedSpace.expSeries_div_hasSum_exp (𝔸 := ℝ) y).mul_left
        (Real.exp (-x₀ * fellerMu α t))
      simpa only [Real.exp_eq_exp_ℝ] using h
    rw [← hasSum_nat_add_iff' 1] at hexp_sum ⊢
    simp only [Finset.range_one, Finset.sum_singleton, ↓reduceIte, sub_zero, pow_zero,
      Nat.factorial_zero, Nat.cast_one, div_one, mul_one, Nat.add_eq_zero_iff, one_ne_zero,
      and_false] at hexp_sum ⊢
    have hval : Real.exp (-x₀ * fellerMu α t) * Real.exp y - Real.exp (-x₀ * fellerMu α t) =
        Real.exp (-x₀ * fellerMu α t * fellerBeta α t * θ / (1 + fellerBeta α t * θ)) -
          Real.exp (-x₀ * fellerMu α t) := by
      rw [← Real.exp_add]; congr 2; dsimp only [y]; field_simp [hden.ne']; ring
    rw [← hval]
    refine hexp_sum.congr_fun fun m ↦ ?_
    dsimp only [y]; ring
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun l ↦ by split_ifs <;> positivity) hsum.summable,
    hsum.tsum_eq]

/-- Integral of `fellerRegularDensity` over $(0, \infty)$ equals the survival probability
$1 - e^{-x_0 \mu(t; \alpha)}$. -/
theorem integral_fellerRegularDensity_Ioi (α : ℝ) {x₀ t : ℝ} (hx₀ : 0 ≤ x₀) (ht : 0 < t) :
    ∫ x in Set.Ioi (0 : ℝ), fellerRegularDensity α x₀ x t =
      1 - Real.exp (-x₀ * fellerMu α t) := by
  have hl := lintegral_fellerRegularDensity_mul_exp α hx₀ ht le_rfl
  simp only [neg_zero, zero_mul, Real.exp_zero, one_mul, mul_zero, zero_div, add_zero] at hl
  rw [integral_eq_lintegral_of_nonneg_ae
    (ae_of_all _ fun x ↦ fellerRegularDensity_nonneg α hx₀ x ht)
    (measurable_fellerRegularDensity_x α x₀ t).aestronglyMeasurable, hl,
    ENNReal.toReal_ofReal]
  have hmu := fellerMu_pos α ht
  have : -x₀ * fellerMu α t ≤ 0 := by nlinarith
  linarith [Real.exp_le_one_iff.mpr this]

/-- Integrability of $x \mapsto e^{-\theta x} f(x_0, x; t)$ on $(0, \infty)$ for $x_0 \ge 0$,
$t > 0$, $\theta \ge 0$. -/
theorem integrableOn_exp_mul_fellerRegularDensity (α : ℝ) {x₀ t θ : ℝ} (hx₀ : 0 ≤ x₀) (ht : 0 < t)
    (hθ : 0 ≤ θ) :
    IntegrableOn (fun x ↦ Real.exp (-θ * x) * fellerRegularDensity α x₀ x t) (Set.Ioi 0) := by
  refine ⟨((Real.measurable_exp.comp (measurable_const.mul measurable_id)).mul
    (measurable_fellerRegularDensity_x α x₀ t)).aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_eNorm]
  have hEq : ∀ x, ‖Real.exp (-θ * x) * fellerRegularDensity α x₀ x t‖ₑ =
      ENNReal.ofReal (Real.exp (-θ * x) * fellerRegularDensity α x₀ x t) := fun x ↦ by
    rw [Real.eNorm_eq_ofReal
      (mul_nonneg (Real.exp_pos _).le (fellerRegularDensity_nonneg α hx₀ x ht))]
  simp_rw [hEq]
  rw [lintegral_fellerRegularDensity_mul_exp α hx₀ ht hθ]
  exact ENNReal.ofReal_lt_top

end Papers.arxiv_2504_19428
