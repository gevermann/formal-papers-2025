module
/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Paulo M. Carvalho-Neto and Cesar E. T. Ledesma,
"There and Back Again: Revisiting the Failure of Concatenation in Mittag-Leffler Functions",
arXiv:2508.05788 (v1), https://arxiv.org/abs/2508.05788v1. Original paper copyright (c) 2025 the
author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See Papers/arxiv_2508_05788/README.md.
-/

public import PaperLib.Analysis.SpecialFunctions.MittagLeffler

import PaperLib.Analysis.FunctionalEquation.ExponentialCauchy
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral

/-!
# Absence of Semigroup Structure in Mittag-Leffler Functions

Formalizes Sections 1 and 2 of Paulo M. Carvalho-Neto and Cesar E. T. Ledesma,
*"There and Back Again: Revisiting the Failure of Concatenation in Mittag-Leffler Functions"*
(`arXiv:2508.05788v1`).

## Main declarations

- `Papers.arxiv_2508_05788.mittagLefflerOne_eq_tsum`,
  `Papers.arxiv_2508_05788.hasSum_mittagLefflerOne`,
  `Papers.arxiv_2508_05788.mittagLefflerOne_one_complex`,
  `Papers.arxiv_2508_05788.mittagLefflerOne_one_real`:
  series representation $E_\alpha(z) = \sum_{n=0}^\infty z^n / \Gamma(\alpha n + 1)$ and recovery
  of the exponential function at $\alpha = 1$.
- `Papers.arxiv_2508_05788.analyticOnNhd_mittagLeffler_self`,
  `Papers.arxiv_2508_05788.mittagLeffler_self_pos`,
  `Papers.arxiv_2508_05788.mittagLeffler_self_zero_eq_inv_gamma`,
  `Papers.arxiv_2508_05788.hasDerivAt_mittagLefflerOne_rpow_mul`,
  `Papers.arxiv_2508_05788.deriv_mittagLefflerOne_rpow_mul`:
  entire analyticity of $E_{\alpha, \alpha}$, positivity on $[0, \infty)$, origin value
  $E_{\alpha, \alpha}(0) = \Gamma(\alpha)^{-1}$, and the power-kernel derivative identity
  $\frac{\mathrm{d}}{\mathrm{d}t} E_\alpha(\lambda t^\alpha) =
  t^{\alpha - 1} \lambda E_{\alpha, \alpha}(\lambda t^\alpha)$ for $\alpha > 0$ and $t > 0$.
- `Papers.arxiv_2508_05788.mittagLeffler_self_zero_pos`,
  `Papers.arxiv_2508_05788.mittagLeffler_self_zero_eq_one_iff`,
  `Papers.arxiv_2508_05788.mittagLeffler_half_half_zero_ne_one`,
  `Papers.arxiv_2508_05788.not_forall_mittagLeffler_self_zero_eq_one`:
  strict positivity $E_{\alpha, \alpha}(0) > 0$ for $\alpha > 0$, exact condition
  $E_{\alpha, \alpha}(0) = 1 \iff \Gamma(\alpha) = 1$, concrete fractional counterexample
  $E_{1/2, 1/2}(0) \neq 1$, and universal disproof of $\forall \alpha > 0,\, E_{\alpha, \alpha}(0)
  = 1$.
- `Papers.arxiv_2508_05788.exists_eq_exp_mul_of_continuous_of_map_add`: continuous real
  solutions of $f(t + s) = f(t) f(s)$ with $f(0) = 1$ have the form
  $f(\tau) = \mathrm{e}^{\omega \tau}$.
- `Papers.arxiv_2508_05788.halfLineShiftExt`,
  `Papers.arxiv_2508_05788.halfLineShiftExt_continuousOn_and_eqOn`,
  `Papers.arxiv_2508_05788.halfLineGlobalExt`,
  `Papers.arxiv_2508_05788.continuous_halfLineGlobalExt`,
  `Papers.arxiv_2508_05788.halfLineGlobalExt_add`:
  shifted extensions $\psi_n(\tau) = f(\tau + n) / f(n)$ on $[-n, \infty)$ and canonical global
  continuous multiplicative extension $F : \mathbb{R} \to \mathbb{R}$ from $[0, \infty)$.
- `Papers.arxiv_2508_05788.mittagLefflerOne_mul_rpow_add_eq_mul_iff_of_mem_Ioo`,
  `Papers.arxiv_2508_05788.mittagLefflerOne_mul_rpow_add_eq_mul_iff`: sharp criteria showing
  that $t \mapsto E_\alpha(\lambda t^\alpha)$ satisfies concatenation on $[0, \infty)$ for
  $\alpha \in (0, 1)$ if and only if $\lambda = 0$, and for $\alpha \in (0, 1]$ if and only if
  $\alpha = 1$ or $\lambda = 0$.
- `Papers.arxiv_2508_05788.not_forall_mittagLefflerOne_half_neg_one_rpow_add_eq_mul`,
  `Papers.arxiv_2508_05788.not_forall_mittagLefflerOne_half_one_rpow_add_eq_mul`,
  `Papers.arxiv_2508_05788.mittagLefflerOne_one_neg_one_rpow_add_eq_mul`,
  `Papers.arxiv_2508_05788.exp_neg_halfLineShiftExt_witness`:
  concrete fractional failure witnesses at $\alpha = 1 / 2$ ($\lambda = -1$ and $\lambda = 1$),
  classical concatenation at $\alpha = 1$, $\lambda = -1$, and non-vacuity witness
  $f(t) = \mathrm{e}^{-t}$ for the exponential Cauchy and half-line extension hypotheses.

## Source correspondence

* `Arxiv.tex` (`arXiv:2508.05788v1`, Sections 1--2):
  - Section 1 (`Arxiv.tex` lines 76--80):
    `Papers.arxiv_2508_05788.mittagLefflerOne_eq_tsum`,
    `Papers.arxiv_2508_05788.hasSum_mittagLefflerOne`,
    `Papers.arxiv_2508_05788.mittagLefflerOne_one_complex`,
    `Papers.arxiv_2508_05788.mittagLefflerOne_one_real`.
  - `\label{202508041600}` (Proposition 1):
    `Papers.arxiv_2508_05788.analyticOnNhd_mittagLeffler_self`,
    `Papers.arxiv_2508_05788.mittagLeffler_self_pos`,
    `Papers.arxiv_2508_05788.mittagLeffler_self_zero_eq_inv_gamma`,
    `Papers.arxiv_2508_05788.hasDerivAt_mittagLefflerOne_rpow_mul`,
    `Papers.arxiv_2508_05788.deriv_mittagLefflerOne_rpow_mul`,
    `Papers.arxiv_2508_05788.mittagLeffler_self_zero_pos`,
    `Papers.arxiv_2508_05788.mittagLeffler_self_zero_eq_one_iff`,
    `Papers.arxiv_2508_05788.mittagLeffler_half_half_zero_ne_one`,
    `Papers.arxiv_2508_05788.not_forall_mittagLeffler_self_zero_eq_one`
    (alongside `Complex.analyticOnNhd_mittagLeffler` and `Real.mittagLeffler_pos`).
  - `\label{202508041539}` (Theorem 2):
    `Papers.arxiv_2508_05788.exists_eq_exp_mul_of_continuous_of_map_add`.
  - `\label{202508041515}` (Lemma 3) and global extension (`Arxiv.tex` lines 183--195):
    `Papers.arxiv_2508_05788.halfLineShiftExt`,
    `Papers.arxiv_2508_05788.halfLineShiftExt_def`,
    `Papers.arxiv_2508_05788.halfLineShiftExt_apply`,
    `Papers.arxiv_2508_05788.continuousOn_halfLineShiftExt`,
    `Papers.arxiv_2508_05788.halfLineShiftExt_eqOn_Ici_zero`,
    `Papers.arxiv_2508_05788.halfLineShiftExt_eqOn_of_lt`,
    `Papers.arxiv_2508_05788.halfLineShiftExt_eqOn_of_le`,
    `Papers.arxiv_2508_05788.halfLineShiftExt_continuousOn_and_eqOn`,
    `Papers.arxiv_2508_05788.halfLineGlobalExt`,
    `Papers.arxiv_2508_05788.halfLineGlobalExt_def`,
    `Papers.arxiv_2508_05788.halfLineGlobalExt_eq_halfLineShiftExt`,
    `Papers.arxiv_2508_05788.halfLineGlobalExt_eqOn_Ici_zero`,
    `Papers.arxiv_2508_05788.continuous_halfLineGlobalExt`,
    `Papers.arxiv_2508_05788.halfLineGlobalExt_zero`,
    `Papers.arxiv_2508_05788.halfLineGlobalExt_add`.
  - `\label{202508041619}` (Theorem 4):
    `Papers.arxiv_2508_05788.mittagLefflerOne_mul_rpow_add_eq_mul_iff_of_mem_Ioo`.
  - `\label{202508041638}` and `\label{202508041616}` (Corollary 5):
    `Papers.arxiv_2508_05788.mittagLefflerOne_mul_rpow_add_eq_mul_iff`.

## Formalization Notes

In `Arxiv.tex` (`arXiv:2508.05788v1`, Proposition 1, line 121), a
parenthetical remark states that the two-parameter Mittag-Leffler function $E_{\alpha, \alpha}$
satisfies $E_{\alpha, \alpha}(0) = 1$. By the series definition $E_{\alpha, \beta}(z) =
\sum_{n=0}^\infty z^n / \Gamma(\alpha n + \beta)$, the value at the origin is
$E_{\alpha, \alpha}(0) = \Gamma(\alpha)^{-1}$
(`Papers.arxiv_2508_05788.mittagLeffler_self_zero_eq_inv_gamma`, from `Real.mittagLeffler_zero`),
which equals $1$ if and only if $\Gamma(\alpha) = 1$
(`Papers.arxiv_2508_05788.mittagLeffler_self_zero_eq_one_iff`) and differs from $1$ for every
$\alpha \in (0, 1)$ (for example at $\alpha = 1 / 2$, where $E_{1/2, 1/2}(0) = \pi^{-1/2} \neq 1$,
`Papers.arxiv_2508_05788.mittagLeffler_half_half_zero_ne_one`, disproving the universal claim in
`Papers.arxiv_2508_05788.not_forall_mittagLeffler_self_zero_eq_one`). The proof of Theorem 4
(`\label{202508041619}`, lines 204--207) requires only that $E_{\alpha, \alpha}(0) > 0$
(`Papers.arxiv_2508_05788.mittagLeffler_self_zero_pos`) so that the denominator in
$\lim_{t \to 0^+} t^{1 - \alpha} \omega \mathrm{e}^{\omega t} /
E_{\alpha, \alpha}(\lambda t^\alpha) = 0$ is nonzero.
-/

public section

namespace Papers.arxiv_2508_05788

open Filter Set
open scoped Topology

/-! ### Series Definition and Classical Exponential Case -/

/-- Series expansion of the one-parameter Mittag-Leffler function
$E_\alpha(z) = \sum_{n=0}^\infty z^n / \Gamma(\alpha n + 1)$. -/
theorem mittagLefflerOne_eq_tsum (α z : ℂ) :
    Complex.mittagLefflerOne α z = ∑' n : ℕ, z ^ n / Complex.Gamma (α * n + 1) := by
  rw [Complex.mittagLefflerOne_def, Complex.mittagLeffler_def]

/-- For $\mathrm{Re}(\alpha) > 0$ and any $z \in \mathbb{C}$, the series
$\sum_{n=0}^\infty z^n / \Gamma(\alpha n + 1)$ converges to $E_\alpha(z)$. -/
theorem hasSum_mittagLefflerOne {α : ℂ} (hα : 0 < α.re) (z : ℂ) :
    HasSum (fun n : ℕ ↦ z ^ n / Complex.Gamma (α * n + 1)) (Complex.mittagLefflerOne α z) := by
  simpa only [Complex.mittagLefflerOne_def] using Complex.hasSum_mittagLeffler hα 1 z

/-- At $\alpha = 1$, the complex one-parameter Mittag-Leffler function coincides with the
exponential function: $E_1(z) = \mathrm{e}^z$. -/
theorem mittagLefflerOne_one_complex (z : ℂ) :
    Complex.mittagLefflerOne 1 z = Complex.exp z :=
  Complex.mittagLefflerOne_one z

/-- At $\alpha = 1$, the real one-parameter Mittag-Leffler function coincides with the
exponential function: $E_1(x) = \mathrm{e}^x$. -/
theorem mittagLefflerOne_one_real (x : ℝ) :
    Real.mittagLefflerOne 1 x = Real.exp x :=
  Real.mittagLefflerOne_one x

/-! ### Power-Kernel Derivative and Origin Properties of $E_{\alpha, \alpha}$ -/

/-- For $\alpha > 0$, the diagonal two-parameter Mittag-Leffler function
$z \mapsto E_{\alpha, \alpha}(z)$ is entire (analytic on all of $\mathbb{C}$). -/
theorem analyticOnNhd_mittagLeffler_self {α : ℝ} (hα : 0 < α) :
    AnalyticOnNhd ℂ (Complex.mittagLeffler α α) Set.univ :=
  Complex.analyticOnNhd_mittagLeffler (by simpa only [Complex.ofReal_re] using hα) α

/-- For $\alpha > 0$ and $t \ge 0$, the diagonal two-parameter Mittag-Leffler function is strictly
positive: $E_{\alpha, \alpha}(t) > 0$. -/
theorem mittagLeffler_self_pos {α t : ℝ} (hα : 0 < α) (ht : 0 ≤ t) :
    0 < Real.mittagLeffler α α t :=
  Real.mittagLeffler_pos hα hα ht

/-- For any $\alpha \in \mathbb{R}$, the origin value of the diagonal two-parameter Mittag-Leffler
function is $E_{\alpha, \alpha}(0) = \Gamma(\alpha)^{-1}$. -/
theorem mittagLeffler_self_zero_eq_inv_gamma (α : ℝ) :
    Real.mittagLeffler α α 0 = (Real.Gamma α)⁻¹ :=
  Real.mittagLeffler_zero α α

/-- For $\alpha > 0$, $\lambda \in \mathbb{R}$, and $t > 0$, the function
$s \mapsto E_\alpha(\lambda s^\alpha)$ has derivative
$t^{\alpha - 1} \lambda E_{\alpha, \alpha}(\lambda t^\alpha)$ at $t$. -/
theorem hasDerivAt_mittagLefflerOne_rpow_mul {α : ℝ} (hα : 0 < α) (l : ℝ) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (fun s : ℝ ↦ Real.mittagLefflerOne α (l * s ^ α))
      (t ^ (α - 1) * l * Real.mittagLeffler α α (l * t ^ α)) t := by
  refine (Real.hasDerivAt_mittagLefflerOne_mul_rpow hα l ht).congr_deriv ?_
  ring

/-- For $\alpha > 0$, $\lambda \in \mathbb{R}$, and $t > 0$,
$\frac{\mathrm{d}}{\mathrm{d}t} E_\alpha(\lambda t^\alpha) =
t^{\alpha - 1} \lambda E_{\alpha, \alpha}(\lambda t^\alpha)$. -/
theorem deriv_mittagLefflerOne_rpow_mul {α : ℝ} (hα : 0 < α) (l : ℝ) {t : ℝ} (ht : 0 < t) :
    deriv (fun s : ℝ ↦ Real.mittagLefflerOne α (l * s ^ α)) t =
      t ^ (α - 1) * l * Real.mittagLeffler α α (l * t ^ α) :=
  (hasDerivAt_mittagLefflerOne_rpow_mul hα l ht).deriv

/-- For $\alpha > 0$, the diagonal two-parameter Mittag-Leffler function is strictly positive at
the origin: $E_{\alpha, \alpha}(0) = \Gamma(\alpha)^{-1} > 0$. -/
theorem mittagLeffler_self_zero_pos {α : ℝ} (hα : 0 < α) :
    0 < Real.mittagLeffler α α 0 :=
  Real.mittagLeffler_pos hα hα le_rfl

/-- For any $\alpha \in \mathbb{R}$, the origin value $E_{\alpha, \alpha}(0)$ equals $1$ if and
only if $\Gamma(\alpha) = 1$. -/
theorem mittagLeffler_self_zero_eq_one_iff {α : ℝ} :
    Real.mittagLeffler α α 0 = 1 ↔ Real.Gamma α = 1 := by
  rw [Real.mittagLeffler_zero, inv_eq_one]

/-- Concrete fractional counterexample at $\alpha = 1 / 2 \in (0, 1)$:
$E_{1/2, 1/2}(0) = \pi^{-1/2} \neq 1$. -/
theorem mittagLeffler_half_half_zero_ne_one :
    Real.mittagLeffler (1 / 2) (1 / 2) 0 ≠ 1 := by
  rw [ne_eq, mittagLeffler_self_zero_eq_one_iff, Real.Gamma_one_half_eq]
  intro h
  have hsq : Real.sqrt Real.pi * Real.sqrt Real.pi = 1 * 1 := by rw [h]
  rw [Real.mul_self_sqrt Real.pi_nonneg, mul_one] at hsq
  linarith [Real.two_le_pi]

/-- Universal disproof of the parenthetical remark $E_{\alpha, \alpha}(0) = 1$ for all
$\alpha > 0$. -/
theorem not_forall_mittagLeffler_self_zero_eq_one :
    ¬ ∀ α : ℝ, 0 < α → Real.mittagLeffler α α 0 = 1 := fun h ↦
  mittagLeffler_half_half_zero_ne_one (h (1 / 2) (by norm_num))

/-! ### Continuous Real Exponential Cauchy Equation -/

/-- Every continuous function $f : \mathbb{R} \to \mathbb{R}$ satisfying $f(t + s) = f(t) f(s)$
for all $t, s \in \mathbb{R}$ and $f(0) = 1$ has the exponential form $f(\tau) =
\mathrm{e}^{\omega \tau}$ for some constant $\omega \in \mathbb{R}$. -/
theorem exists_eq_exp_mul_of_continuous_of_map_add {f : ℝ → ℝ}
    (hf_cont : Continuous f) (hf_add : ∀ t s : ℝ, f (t + s) = f t * f s)
    (hf_zero : f 0 = 1) :
    ∃ ω : ℝ, ∀ τ : ℝ, f τ = Real.exp (ω * τ) := by
  have hφ_cauchy : Complex.IsExponentialCauchy (fun t : ℝ ↦ (f t : ℂ)) := by
    rw [Complex.isExponentialCauchy_iff]
    intro s t
    rw [hf_add s t, Complex.ofReal_mul]
  have hφ_cont : Continuous (fun t : ℝ ↦ (f t : ℂ)) :=
    Complex.continuous_ofReal.comp hf_cont
  have hφ_zero : ((f 0 : ℝ) : ℂ) = 1 := by simp [hf_zero]
  obtain ⟨c, hc⟩ := hφ_cauchy.exists_eq_exp_of_continuous hφ_cont hφ_zero
  refine ⟨c.re, fun τ ↦ ?_⟩
  have hnonneg : 0 ≤ f τ := by
    have hsq : f τ = f (τ / 2) * f (τ / 2) := by
      simpa only [add_halves] using hf_add (τ / 2) (τ / 2)
    rw [hsq]
    exact mul_self_nonneg (f (τ / 2))
  have hnorm : ‖(f τ : ℂ)‖ = ‖Complex.exp (c * τ)‖ := congrArg (‖·‖) (hc τ)
  simp only [Complex.norm_real, Real.norm_of_nonneg hnonneg, Complex.norm_exp, Complex.mul_re,
    Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero] at hnorm
  exact hnorm

/-! ### Shifted and Global Multiplicative Extensions from $[0, \infty)$ to $\mathbb{R}$ -/

/-- Shifted extension $\psi_n(\tau) = f(\tau + n) / f(n)$ extending a positive multiplicative
half-line function $f : [0, \infty) \to \mathbb{R}$ to $[-n, \infty)$. -/
noncomputable def halfLineShiftExt (f : ℝ → ℝ) (n : ℕ) (τ : ℝ) : ℝ :=
  f (τ + n) / f n

/-- Definitional formula for `halfLineShiftExt`. -/
theorem halfLineShiftExt_def (f : ℝ → ℝ) (n : ℕ) (τ : ℝ) :
    halfLineShiftExt f n τ = f (τ + n) / f n := by
  rw [halfLineShiftExt]

/-- Evaluation rule for `halfLineShiftExt`. -/
@[simp]
theorem halfLineShiftExt_apply (f : ℝ → ℝ) (n : ℕ) (τ : ℝ) :
    halfLineShiftExt f n τ = f (τ + n) / f n := by
  rw [halfLineShiftExt]

/-- If $f$ is continuous on $[0, \infty)$ and $f(n) > 0$, then `halfLineShiftExt f n` is
continuous on $[-n, \infty)$. -/
theorem continuousOn_halfLineShiftExt {f : ℝ → ℝ} (hf_cont : ContinuousOn f (Set.Ici 0))
    (hf_pos : ∀ τ ∈ Set.Ici (0 : ℝ), 0 < f τ) (n : ℕ) :
    ContinuousOn (halfLineShiftExt f n) (Set.Ici (-(n : ℝ))) := by
  have hshift : MapsTo (fun τ : ℝ ↦ τ + (n : ℝ)) (Set.Ici (-(n : ℝ))) (Set.Ici 0) := by
    intro τ hτ
    rw [mem_Ici] at hτ ⊢
    linarith
  have hnum : ContinuousOn (fun τ : ℝ ↦ f (τ + n)) (Set.Ici (-(n : ℝ))) :=
    hf_cont.comp (continuous_id.add continuous_const).continuousOn hshift
  have hfn : f n ≠ 0 := (hf_pos n (Nat.cast_nonneg n)).ne'
  exact hnum.div continuousOn_const fun _ _ ↦ hfn

/-- On $[0, \infty)$, `halfLineShiftExt f n` coincides with $f$. -/
theorem halfLineShiftExt_eqOn_Ici_zero {f : ℝ → ℝ}
    (hf_pos : ∀ τ ∈ Set.Ici (0 : ℝ), 0 < f τ)
    (hf_mul : ∀ t ∈ Set.Ici (0 : ℝ), ∀ s ∈ Set.Ici (0 : ℝ), f (t + s) = f t * f s) (n : ℕ) :
    Set.EqOn (halfLineShiftExt f n) f (Set.Ici 0) := by
  intro τ hτ
  have hn : (n : ℝ) ∈ Set.Ici (0 : ℝ) := Nat.cast_nonneg n
  have hfn : f n ≠ 0 := (hf_pos n hn).ne'
  rw [halfLineShiftExt_apply, hf_mul τ hτ n hn, mul_div_cancel_right₀ (f τ) hfn]

/-- Compatibility of shifted extensions: for $m < n$, `halfLineShiftExt f n` agrees with
`halfLineShiftExt f m` on $[-m, \infty)$. -/
theorem halfLineShiftExt_eqOn_of_lt {f : ℝ → ℝ}
    (hf_pos : ∀ τ ∈ Set.Ici (0 : ℝ), 0 < f τ)
    (hf_mul : ∀ t ∈ Set.Ici (0 : ℝ), ∀ s ∈ Set.Ici (0 : ℝ), f (t + s) = f t * f s)
    {m n : ℕ} (hmn : m < n) :
    Set.EqOn (halfLineShiftExt f n) (halfLineShiftExt f m) (Set.Ici (-(m : ℝ))) := by
  intro τ hτ
  rw [mem_Ici] at hτ
  have hτm : τ + (m : ℝ) ∈ Set.Ici (0 : ℝ) := by
    rw [mem_Ici]
    linarith
  have hnm : (n : ℝ) - (m : ℝ) ∈ Set.Ici (0 : ℝ) := by
    rw [mem_Ici]
    have hle : (m : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hmn.le
    linarith
  have hm0 : (m : ℝ) ∈ Set.Ici (0 : ℝ) := Nat.cast_nonneg m
  have hfn_split : f n = f m * f ((n : ℝ) - (m : ℝ)) := by
    calc
      f n = f ((m : ℝ) + ((n : ℝ) - (m : ℝ))) := by ring_nf
      _ = f m * f ((n : ℝ) - (m : ℝ)) := hf_mul m hm0 ((n : ℝ) - (m : ℝ)) hnm
  have hnum_split : f (τ + n) = f (τ + m) * f ((n : ℝ) - (m : ℝ)) := by
    calc
      f (τ + n) = f ((τ + (m : ℝ)) + ((n : ℝ) - (m : ℝ))) := by ring_nf
      _ = f (τ + m) * f ((n : ℝ) - (m : ℝ)) := hf_mul (τ + m) hτm ((n : ℝ) - (m : ℝ)) hnm
  have hdiff_ne : f ((n : ℝ) - (m : ℝ)) ≠ 0 := (hf_pos ((n : ℝ) - (m : ℝ)) hnm).ne'
  rw [halfLineShiftExt_apply, halfLineShiftExt_apply, hnum_split, hfn_split,
    mul_div_mul_right _ _ hdiff_ne]

/-- Compatibility of shifted extensions for $m \le n$: `halfLineShiftExt f n` agrees with
`halfLineShiftExt f m` on $[-m, \infty)$. -/
theorem halfLineShiftExt_eqOn_of_le {f : ℝ → ℝ}
    (hf_pos : ∀ τ ∈ Set.Ici (0 : ℝ), 0 < f τ)
    (hf_mul : ∀ t ∈ Set.Ici (0 : ℝ), ∀ s ∈ Set.Ici (0 : ℝ), f (t + s) = f t * f s)
    {m n : ℕ} (hmn : m ≤ n) :
    Set.EqOn (halfLineShiftExt f n) (halfLineShiftExt f m) (Set.Ici (-(m : ℝ))) := by
  rcases hmn.eq_or_lt with rfl | hlt
  · exact Set.eqOn_refl _ _
  · exact halfLineShiftExt_eqOn_of_lt hf_pos hf_mul hlt

/-- For a continuous positive function $f : [0, \infty) \to \mathbb{R}$ satisfying
$f(t + s) = f(t) f(s)$ on $[0, \infty)$, each shifted map $\psi_n(\tau) = f(\tau + n) / f(n)$ is
continuous on $[-n, \infty)$ and agrees with $f$ on $[0, \infty)$, and whenever $m < n$, $\psi_n$
agrees with $\psi_m$ on $[-m, \infty)$. -/
theorem halfLineShiftExt_continuousOn_and_eqOn {f : ℝ → ℝ}
    (hf_cont : ContinuousOn f (Set.Ici 0))
    (hf_pos : ∀ τ ∈ Set.Ici (0 : ℝ), 0 < f τ)
    (hf_mul : ∀ t ∈ Set.Ici (0 : ℝ), ∀ s ∈ Set.Ici (0 : ℝ), f (t + s) = f t * f s) :
    (∀ n : ℕ, ContinuousOn (halfLineShiftExt f n) (Set.Ici (-(n : ℝ))) ∧
      Set.EqOn (halfLineShiftExt f n) f (Set.Ici 0)) ∧
    ∀ ⦃m n : ℕ⦄, m < n →
      Set.EqOn (halfLineShiftExt f n) (halfLineShiftExt f m) (Set.Ici (-(m : ℝ))) :=
  ⟨fun n ↦ ⟨continuousOn_halfLineShiftExt hf_cont hf_pos n,
      halfLineShiftExt_eqOn_Ici_zero hf_pos hf_mul n⟩,
    fun _ _ hmn ↦ halfLineShiftExt_eqOn_of_lt hf_pos hf_mul hmn⟩

/-- Canonical global extension $F : \mathbb{R} \to \mathbb{R}$ of a positive multiplicative
function $f$ on $[0, \infty)$, defined at $t \in \mathbb{R}$ by evaluating $\psi_{\lceil -t
\rceil_+}(t)$. -/
noncomputable def halfLineGlobalExt (f : ℝ → ℝ) (t : ℝ) : ℝ :=
  halfLineShiftExt f ⌈-t⌉₊ t

/-- Definitional formula for `halfLineGlobalExt`. -/
theorem halfLineGlobalExt_def (f : ℝ → ℝ) (t : ℝ) :
    halfLineGlobalExt f t = halfLineShiftExt f ⌈-t⌉₊ t := by
  rw [halfLineGlobalExt]

/-- Whenever $t \in [-n, \infty)$, the global extension `halfLineGlobalExt f t` equals
`halfLineShiftExt f n t`. -/
theorem halfLineGlobalExt_eq_halfLineShiftExt {f : ℝ → ℝ}
    (hf_pos : ∀ τ ∈ Set.Ici (0 : ℝ), 0 < f τ)
    (hf_mul : ∀ t ∈ Set.Ici (0 : ℝ), ∀ s ∈ Set.Ici (0 : ℝ), f (t + s) = f t * f s)
    (n : ℕ) {t : ℝ} (ht : t ∈ Set.Ici (-(n : ℝ))) :
    halfLineGlobalExt f t = halfLineShiftExt f n t := by
  rw [mem_Ici] at ht
  have hceil_le : ⌈-t⌉₊ ≤ n := Nat.ceil_le.mpr (by linarith)
  have ht_ceil : t ∈ Set.Ici (-(⌈-t⌉₊ : ℝ)) := by
    rw [mem_Ici]
    have hle : -t ≤ (⌈-t⌉₊ : ℝ) := Nat.le_ceil (-t)
    linarith
  rw [halfLineGlobalExt_def]
  exact (halfLineShiftExt_eqOn_of_le hf_pos hf_mul hceil_le ht_ceil).symm

/-- On $[0, \infty)$, the global extension `halfLineGlobalExt f` coincides with $f$. -/
theorem halfLineGlobalExt_eqOn_Ici_zero {f : ℝ → ℝ}
    (hf_pos : ∀ τ ∈ Set.Ici (0 : ℝ), 0 < f τ)
    (hf_mul : ∀ t ∈ Set.Ici (0 : ℝ), ∀ s ∈ Set.Ici (0 : ℝ), f (t + s) = f t * f s) :
    Set.EqOn (halfLineGlobalExt f) f (Set.Ici 0) := by
  intro t ht
  have ht0 : t ∈ Set.Ici (-((0 : ℕ) : ℝ)) := by simpa using ht
  rw [halfLineGlobalExt_eq_halfLineShiftExt hf_pos hf_mul 0 ht0]
  exact halfLineShiftExt_eqOn_Ici_zero hf_pos hf_mul 0 ht

/-- If $f$ is continuous and positive on $[0, \infty)$ and multiplicative on $[0, \infty)$, then
its global extension `halfLineGlobalExt f` is continuous on all of $\mathbb{R}$. -/
theorem continuous_halfLineGlobalExt {f : ℝ → ℝ}
    (hf_cont : ContinuousOn f (Set.Ici 0))
    (hf_pos : ∀ τ ∈ Set.Ici (0 : ℝ), 0 < f τ)
    (hf_mul : ∀ t ∈ Set.Ici (0 : ℝ), ∀ s ∈ Set.Ici (0 : ℝ), f (t + s) = f t * f s) :
    Continuous (halfLineGlobalExt f) := by
  rw [continuous_iff_continuousAt]
  intro t
  obtain ⟨n, hn⟩ := exists_nat_gt (-t)
  have ht_lt : -(n : ℝ) < t := by linarith
  have hnhds : Set.Ici (-(n : ℝ)) ∈ 𝓝 t := Ici_mem_nhds ht_lt
  have heq : halfLineGlobalExt f =ᶠ[𝓝 t] halfLineShiftExt f n := by
    filter_upwards [hnhds] with s hs
    exact halfLineGlobalExt_eq_halfLineShiftExt hf_pos hf_mul n hs
  exact ((continuousOn_halfLineShiftExt hf_cont hf_pos n).continuousAt hnhds).congr heq.symm

/-- At the origin, `halfLineGlobalExt f 0 = 1` for every positive multiplicative function $f$ on
$[0, \infty)$. -/
theorem halfLineGlobalExt_zero {f : ℝ → ℝ}
    (hf_pos : ∀ τ ∈ Set.Ici (0 : ℝ), 0 < f τ) :
    halfLineGlobalExt f 0 = 1 := by
  have hf0 : f 0 ≠ 0 := (hf_pos 0 (le_refl 0)).ne'
  simp [halfLineGlobalExt_def, hf0]

/-- The global extension `halfLineGlobalExt f` satisfies $F(t + s) = F(t) F(s)$ for all
$t, s \in \mathbb{R}$. -/
theorem halfLineGlobalExt_add {f : ℝ → ℝ}
    (hf_pos : ∀ τ ∈ Set.Ici (0 : ℝ), 0 < f τ)
    (hf_mul : ∀ t ∈ Set.Ici (0 : ℝ), ∀ s ∈ Set.Ici (0 : ℝ), f (t + s) = f t * f s)
    (t s : ℝ) :
    halfLineGlobalExt f (t + s) = halfLineGlobalExt f t * halfLineGlobalExt f s := by
  obtain ⟨n, hn⟩ := exists_nat_gt (max (-t) (-s))
  have htn : -(n : ℝ) ≤ t := by linarith [le_max_left (-t) (-s)]
  have hsn : -(n : ℝ) ≤ s := by linarith [le_max_right (-t) (-s)]
  have hts2n : -((2 * n : ℕ) : ℝ) ≤ t + s := by
    push_cast
    linarith
  have ht_pos : t + (n : ℝ) ∈ Set.Ici (0 : ℝ) := by
    rw [mem_Ici]
    linarith
  have hs_pos : s + (n : ℝ) ∈ Set.Ici (0 : ℝ) := by
    rw [mem_Ici]
    linarith
  have hn_pos : (n : ℝ) ∈ Set.Ici (0 : ℝ) := Nat.cast_nonneg n
  have hFt := halfLineGlobalExt_eq_halfLineShiftExt hf_pos hf_mul n htn
  have hFs := halfLineGlobalExt_eq_halfLineShiftExt hf_pos hf_mul n hsn
  have hFts := halfLineGlobalExt_eq_halfLineShiftExt hf_pos hf_mul (2 * n) hts2n
  rw [hFts, hFt, hFs, halfLineShiftExt_apply, halfLineShiftExt_apply, halfLineShiftExt_apply]
  have hnum : f (t + s + ((2 * n : ℕ) : ℝ)) = f (t + n) * f (s + n) := by
    have harg : t + s + ((2 * n : ℕ) : ℝ) = (t + (n : ℝ)) + (s + (n : ℝ)) := by
      push_cast
      ring
    rw [harg]
    exact hf_mul (t + n) ht_pos (s + n) hs_pos
  have hden : f ((2 * n : ℕ) : ℝ) = f n * f n := by
    have harg : ((2 * n : ℕ) : ℝ) = (n : ℝ) + (n : ℝ) := by
      push_cast
      ring
    rw [harg]
    exact hf_mul n hn_pos n hn_pos
  rw [hnum, hden, mul_div_mul_comm]

/-! ### Absence of Semigroup Structure for Mittag-Leffler Functions -/

/-- Any continuous function on $[0, \infty)$ with $g(0) = 1$ satisfying $g(t + s) = g(t) g(s)$ on
$[0, \infty)$ is strictly positive on $[0, \infty)$. -/
private lemma pos_of_continuousOn_of_zero_eq_one_of_mul {g : ℝ → ℝ}
    (hg_cont : ContinuousOn g (Set.Ici 0)) (hg_zero : g 0 = 1)
    (hg_mul : ∀ t ∈ Set.Ici (0 : ℝ), ∀ s ∈ Set.Ici (0 : ℝ), g (t + s) = g t * g s) :
    ∀ τ ∈ Set.Ici (0 : ℝ), 0 < g τ := by
  have hpow : ∀ (k : ℕ) {u : ℝ}, u ∈ Set.Ici (0 : ℝ) → g ((k : ℝ) * u) = g u ^ k := by
    intro k u hu
    induction k with
    | zero => simp [hg_zero]
    | succ k ih =>
      have hku : (k : ℝ) * u ∈ Set.Ici (0 : ℝ) := mul_nonneg (Nat.cast_nonneg k) hu
      have hstep : ((k + 1 : ℕ) : ℝ) * u = (k : ℝ) * u + u := by
        push_cast
        ring
      rw [hstep, hg_mul ((k : ℝ) * u) hku u hu, ih, pow_succ]
  have hcont0 : ContinuousWithinAt g (Set.Ici 0) 0 := hg_cont 0 (le_refl 0)
  rw [Metric.continuousWithinAt_iff] at hcont0
  obtain ⟨δ, hδ_pos, hδ⟩ := hcont0 (1 / 2) (by norm_num)
  intro τ hτ
  obtain ⟨m, hm⟩ := exists_nat_gt (τ / (δ / 2))
  let k : ℕ := m + 1
  have hk_pos : (0 : ℝ) < k := by positivity
  let u : ℝ := τ / k
  have hu_nonneg : 0 ≤ u := div_nonneg hτ hk_pos.le
  have hu_lt : u < δ := by
    have hlt : τ / (δ / 2) < k := hm.trans (by exact_mod_cast Nat.lt_succ_self m)
    rw [div_lt_iff₀ (half_pos hδ_pos)] at hlt
    have hu_le : u < δ / 2 := (div_lt_iff₀ hk_pos).mpr (by linarith)
    linarith
  have hdist : dist u 0 < δ := by
    rw [Real.dist_eq, sub_zero, abs_of_nonneg hu_nonneg]
    exact hu_lt
  have hgu_close := hδ hu_nonneg hdist
  rw [Real.dist_eq, hg_zero, abs_lt] at hgu_close
  have hgu_pos : 0 < g u := by linarith [hgu_close.1]
  have hku : (k : ℝ) * u = τ := mul_div_cancel₀ τ hk_pos.ne'
  rw [← hku, hpow k hu_nonneg]
  exact pow_pos hgu_pos k

/-- For any $\alpha \in (0, 1)$ and $\lambda \in \mathbb{R}$, the Mittag-Leffler power function
$f(t) = E_\alpha(\lambda t^\alpha)$ satisfies $f(t + s) = f(t) f(s)$ for all $t, s \in [0, \infty)$
if and only if $\lambda = 0$. -/
theorem mittagLefflerOne_mul_rpow_add_eq_mul_iff_of_mem_Ioo {α : ℝ}
    (hα : α ∈ Set.Ioo 0 1) (l : ℝ) :
    (∀ t ∈ Set.Ici (0 : ℝ), ∀ s ∈ Set.Ici (0 : ℝ),
      Real.mittagLefflerOne α (l * (t + s) ^ α) =
        Real.mittagLefflerOne α (l * t ^ α) * Real.mittagLefflerOne α (l * s ^ α)) ↔
      l = 0 := by
  refine ⟨fun hmul ↦ ?_, fun hl t _ s _ ↦ by simp [hl]⟩
  let f : ℝ → ℝ := fun t ↦ Real.mittagLefflerOne α (l * t ^ α)
  have hf_cont : ContinuousOn f (Set.Ici 0) := by
    have hrpow : ContinuousOn (fun t : ℝ ↦ l * t ^ α) (Set.Ici 0) :=
      continuousOn_const.mul (ContinuousOn.rpow_const continuousOn_id fun x _ ↦ Or.inr hα.1.le)
    exact (Real.contDiff_mittagLefflerOne hα.1).continuous.comp_continuousOn hrpow
  have hf_zero : f 0 = 1 := by
    simp [f, Real.zero_rpow hα.1.ne']
  have hf_pos : ∀ τ ∈ Set.Ici (0 : ℝ), 0 < f τ :=
    pos_of_continuousOn_of_zero_eq_one_of_mul hf_cont hf_zero hmul
  have hF_cont : Continuous (halfLineGlobalExt f) :=
    continuous_halfLineGlobalExt hf_cont hf_pos hmul
  have hF_add : ∀ t s : ℝ,
      halfLineGlobalExt f (t + s) = halfLineGlobalExt f t * halfLineGlobalExt f s :=
    halfLineGlobalExt_add hf_pos hmul
  have hF_zero : halfLineGlobalExt f 0 = 1 :=
    halfLineGlobalExt_zero hf_pos
  obtain ⟨ω, hω⟩ := exists_eq_exp_mul_of_continuous_of_map_add hF_cont hF_add hF_zero
  have hf_eq_exp : Set.EqOn f (fun t : ℝ ↦ Real.exp (ω * t)) (Set.Ici 0) := by
    intro t ht
    rw [← halfLineGlobalExt_eqOn_Ici_zero hf_pos hmul ht, hω t]
  have hprod_eq : ∀ t : ℝ, 0 < t →
      l * Real.mittagLeffler α α (l * t ^ α) = t ^ (1 - α) * ω * Real.exp (ω * t) := by
    intro t ht
    have hnhds : Set.Ici (0 : ℝ) ∈ 𝓝 t := Ici_mem_nhds ht
    have hev : f =ᶠ[𝓝 t] fun s : ℝ ↦ Real.exp (ω * s) :=
      Filter.eventuallyEq_iff_exists_mem.mpr ⟨Set.Ici 0, hnhds, hf_eq_exp⟩
    have hd_lhs : HasDerivAt f (t ^ (α - 1) * l * Real.mittagLeffler α α (l * t ^ α)) t :=
      hasDerivAt_mittagLefflerOne_rpow_mul hα.1 l ht
    have hd_rhs : HasDerivAt (fun s : ℝ ↦ Real.exp (ω * s)) (Real.exp (ω * t) * ω) t := by
      simpa only [id_eq, mul_one] using ((hasDerivAt_id t).const_mul ω).exp
    have hderiv_eq : t ^ (α - 1) * l * Real.mittagLeffler α α (l * t ^ α) =
        Real.exp (ω * t) * ω :=
      hd_lhs.unique (hd_rhs.congr_of_eventuallyEq hev)
    have hrpow_mul : t ^ (1 - α) * t ^ (α - 1) = 1 := by
      rw [← Real.rpow_add ht]
      norm_num
    calc
      l * Real.mittagLeffler α α (l * t ^ α)
          = (t ^ (1 - α) * t ^ (α - 1)) * (l * Real.mittagLeffler α α (l * t ^ α)) := by
            rw [hrpow_mul, one_mul]
      _ = t ^ (1 - α) * (t ^ (α - 1) * l * Real.mittagLeffler α α (l * t ^ α)) := by ring
      _ = t ^ (1 - α) * (Real.exp (ω * t) * ω) := by rw [hderiv_eq]
      _ = t ^ (1 - α) * ω * Real.exp (ω * t) := by ring
  have hrpow_tendsto : Tendsto (fun t : ℝ ↦ t ^ α) (𝓝[>] 0) (𝓝 0) := by
    have hcont : ContinuousAt (fun t : ℝ ↦ t ^ α) 0 :=
      Real.continuousAt_rpow_const 0 α (Or.inr hα.1.le)
    simpa only [Real.zero_rpow hα.1.ne'] using hcont.tendsto.mono_left nhdsWithin_le_nhds
  have harg_tendsto : Tendsto (fun t : ℝ ↦ l * t ^ α) (𝓝[>] 0) (𝓝 0) := by
    simpa only [mul_zero] using hrpow_tendsto.const_mul l
  have hml_tendsto : Tendsto (fun t : ℝ ↦ Real.mittagLeffler α α (l * t ^ α))
      (𝓝[>] 0) (𝓝 (Real.mittagLeffler α α 0)) :=
    ((Real.contDiff_mittagLeffler hα.1 α).continuous.tendsto 0).comp harg_tendsto
  have hlhs_tendsto : Tendsto (fun t : ℝ ↦ l * Real.mittagLeffler α α (l * t ^ α))
      (𝓝[>] 0) (𝓝 (l * Real.mittagLeffler α α 0)) :=
    hml_tendsto.const_mul l
  have h1sub_pos : 0 < 1 - α := sub_pos.mpr hα.2
  have hrpow1_tendsto : Tendsto (fun t : ℝ ↦ t ^ (1 - α)) (𝓝[>] 0) (𝓝 0) := by
    have hcont : ContinuousAt (fun t : ℝ ↦ t ^ (1 - α)) 0 :=
      Real.continuousAt_rpow_const 0 (1 - α) (Or.inr h1sub_pos.le)
    simpa only [Real.zero_rpow h1sub_pos.ne'] using hcont.tendsto.mono_left nhdsWithin_le_nhds
  have hexp_tendsto : Tendsto (fun t : ℝ ↦ Real.exp (ω * t)) (𝓝[>] 0) (𝓝 1) := by
    have hcont : Continuous (fun t : ℝ ↦ Real.exp (ω * t)) :=
      Real.continuous_exp.comp (continuous_const.mul continuous_id)
    simpa only [mul_zero, Real.exp_zero] using (hcont.tendsto 0).mono_left nhdsWithin_le_nhds
  have hrhs_tendsto : Tendsto (fun t : ℝ ↦ t ^ (1 - α) * ω * Real.exp (ω * t))
      (𝓝[>] 0) (𝓝 0) := by
    simpa only [zero_mul, mul_one] using (hrpow1_tendsto.mul_const ω).mul hexp_tendsto
  have hev_eq : (fun t : ℝ ↦ l * Real.mittagLeffler α α (l * t ^ α)) =ᶠ[𝓝[>] 0]
      fun t : ℝ ↦ t ^ (1 - α) * ω * Real.exp (ω * t) := by
    filter_upwards [self_mem_nhdsWithin] with t ht
    exact hprod_eq t ht
  have hlim_eq : l * Real.mittagLeffler α α 0 = 0 :=
    tendsto_nhds_unique (hlhs_tendsto.congr' hev_eq) hrhs_tendsto
  exact (mul_eq_zero.mp hlim_eq).resolve_right (mittagLeffler_self_zero_pos hα.1).ne'

/-- For any $\alpha \in (0, 1]$ and $\lambda \in \mathbb{R}$, the functional equation
$E_\alpha(\lambda (t + s)^\alpha) = E_\alpha(\lambda t^\alpha) E_\alpha(\lambda s^\alpha)$ holds
for all $t, s \in [0, \infty)$ if and only if either $\alpha = 1$ or $\lambda = 0$. -/
theorem mittagLefflerOne_mul_rpow_add_eq_mul_iff {α : ℝ}
    (hα : α ∈ Set.Ioc 0 1) (l : ℝ) :
    (∀ t ∈ Set.Ici (0 : ℝ), ∀ s ∈ Set.Ici (0 : ℝ),
      Real.mittagLefflerOne α (l * (t + s) ^ α) =
        Real.mittagLefflerOne α (l * t ^ α) * Real.mittagLefflerOne α (l * s ^ α)) ↔
      α = 1 ∨ l = 0 := by
  rcases hα.2.eq_or_lt with rfl | hlt
  · simp only [true_or, iff_true]
    intro t _ s _
    simp only [Real.rpow_one, Real.mittagLefflerOne_one, mul_add, Real.exp_add]
  · simp only [hlt.ne, false_or]
    exact mittagLefflerOne_mul_rpow_add_eq_mul_iff_of_mem_Ioo ⟨hα.1, hlt⟩ l

/-! ### Concrete Non-Vacuity and Sharpness Witnesses -/

/-- Concrete fractional failure witness at $\alpha = 1 / 2$ and $\lambda = -1$:
$t \mapsto E_{1/2}(-t^{1/2})$ fails to satisfy concatenation on $[0, \infty)$. -/
theorem not_forall_mittagLefflerOne_half_neg_one_rpow_add_eq_mul :
    ¬ ∀ t ∈ Set.Ici (0 : ℝ), ∀ s ∈ Set.Ici (0 : ℝ),
      Real.mittagLefflerOne (1 / 2) ((-1 : ℝ) * (t + s) ^ (1 / 2 : ℝ)) =
        Real.mittagLefflerOne (1 / 2) ((-1 : ℝ) * t ^ (1 / 2 : ℝ)) *
          Real.mittagLefflerOne (1 / 2) ((-1 : ℝ) * s ^ (1 / 2 : ℝ)) := by
  rw [mittagLefflerOne_mul_rpow_add_eq_mul_iff_of_mem_Ioo ⟨by norm_num, by norm_num⟩ (-1)]
  norm_num

/-- Concrete fractional failure witness at $\alpha = 1 / 2$ and $\lambda = 1$:
$t \mapsto E_{1/2}(t^{1/2})$ fails to satisfy concatenation on $[0, \infty)$. -/
theorem not_forall_mittagLefflerOne_half_one_rpow_add_eq_mul :
    ¬ ∀ t ∈ Set.Ici (0 : ℝ), ∀ s ∈ Set.Ici (0 : ℝ),
      Real.mittagLefflerOne (1 / 2) ((1 : ℝ) * (t + s) ^ (1 / 2 : ℝ)) =
        Real.mittagLefflerOne (1 / 2) ((1 : ℝ) * t ^ (1 / 2 : ℝ)) *
          Real.mittagLefflerOne (1 / 2) ((1 : ℝ) * s ^ (1 / 2 : ℝ)) := by
  rw [mittagLefflerOne_mul_rpow_add_eq_mul_iff_of_mem_Ioo ⟨by norm_num, by norm_num⟩ 1]
  norm_num

/-- Classical exponential witness at $\alpha = 1$ and $\lambda = -1$:
$t \mapsto E_1(-t^1) = \mathrm{e}^{-t}$ satisfies concatenation on $[0, \infty)$. -/
theorem mittagLefflerOne_one_neg_one_rpow_add_eq_mul :
    ∀ t ∈ Set.Ici (0 : ℝ), ∀ s ∈ Set.Ici (0 : ℝ),
      Real.mittagLefflerOne 1 ((-1 : ℝ) * (t + s) ^ (1 : ℝ)) =
        Real.mittagLefflerOne 1 ((-1 : ℝ) * t ^ (1 : ℝ)) *
          Real.mittagLefflerOne 1 ((-1 : ℝ) * s ^ (1 : ℝ)) :=
  (mittagLefflerOne_mul_rpow_add_eq_mul_iff ⟨zero_lt_one, le_rfl⟩ (-1)).mpr (Or.inl rfl)

/-- Non-constant, non-degenerate witness $f(t) = \mathrm{e}^{-t}$ jointly inhabiting the
hypotheses of the real exponential Cauchy theorem and the half-line extension lemmas. -/
theorem exp_neg_halfLineShiftExt_witness :
    let f : ℝ → ℝ := fun t ↦ Real.exp (-t)
    Continuous f ∧ ContinuousOn f (Set.Ici 0) ∧ (∀ τ ∈ Set.Ici (0 : ℝ), 0 < f τ) ∧ f 0 = 1 ∧
      (∀ t s : ℝ, f (t + s) = f t * f s) ∧
      (∀ t ∈ Set.Ici (0 : ℝ), ∀ s ∈ Set.Ici (0 : ℝ), f (t + s) = f t * f s) ∧ f 1 ≠ 1 := by
  intro f
  have hcont : Continuous f := Real.continuous_exp.comp continuous_neg
  have hadd : ∀ t s : ℝ, f (t + s) = f t * f s := fun t s ↦ by
    simp only [f, neg_add, Real.exp_add]
  refine ⟨hcont, hcont.continuousOn, fun τ _ ↦ Real.exp_pos (-τ), by simp [f], hadd,
    fun t _ s _ ↦ hadd t s, ?_⟩
  simp only [f, ne_eq, Real.exp_eq_one_iff]
  norm_num

end Papers.arxiv_2508_05788
