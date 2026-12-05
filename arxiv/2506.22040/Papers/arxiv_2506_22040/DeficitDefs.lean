/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jacek Jakimiuk, Colin Tang, Tomasz Tkocz,
   "Khinchin inequalities for uniforms on spheres with a deficit", arXiv:2506.22040,
   https://arxiv.org/abs/2506.22040, DOI: https://doi.org/10.1007/s00209-026-04016-5. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.Moments.SphericalKhinchin.IsotropicGaussian
public import PaperLib.Probability.Moments.SphericalKhinchin.RadialDerivative

/-!
# Deficit Constants, Pointwise Deficit, and Smooth Radial Derivatives

This module defines the explicit deficit constants $\beta_{p,d}$, $\kappa_{p,d}$, $c_{p,d}$, and
$\tilde{c}_{p,d}$, the diagonal $\ell_4$-deficit functional
$\delta(a) = \sum_{j=1}^n (1/n - a_j^2)^2$, the pointwise spherical-vs-Gaussian moment deficit
$D_p(a, v) = \mathbb{E}\|a Z + v\|^p - \mathbb{E}\|a \xi + v\|^p$, and the first and second radial
derivative formulas for smooth shifted spherical integrals.

## Main declarations

* `Papers.arxiv_2506_22040.sphericalBetaConst`,
  `Papers.arxiv_2506_22040.sphericalKappaConst`,
  `Papers.arxiv_2506_22040.sphericalMainDeficitConst`,
  `Papers.arxiv_2506_22040.sphericalDiagDeficitConst`: the explicit constants $\beta_{p,d}$,
  $\kappa_{p,d}$, $c_{p,d}$, and $\tilde{c}_{p,d}$, with unfolding, regime, and positivity lemmas.
* `Papers.arxiv_2506_22040.diagDeficit`,
  `Papers.arxiv_2506_22040.diagDeficit_eq_sum_pow_four_sub`: the diagonal deficit
  $\delta(a) = \sum_j (1/n - a_j^2)^2$ and its $\ell_4$-norm identity on the unit $\ell_2$-sphere.
* `Papers.arxiv_2506_22040.integral_norm_sq_uniformSphere`,
  `Papers.arxiv_2506_22040.integral_norm_sq_isotropicSphereGaussian_eq_one`: unit second-moment
  identities $\mathbb{E}\|\xi\|^2 = 1 = \mathbb{E}\|Z\|^2$ for the uniform spherical and isotropic
  spherical Gaussian distributions.
* `Papers.arxiv_2506_22040.sphericalGaussianDeficit`,
  `Papers.arxiv_2506_22040.sphericalGaussianDeficit_eq_hasLaw`,
  `Papers.arxiv_2506_22040.sphericalGaussianDeficit_eq_hasLaw_ambient`,
  `Papers.arxiv_2506_22040.sphericalGaussianDeficit_zero_left`,
  `Papers.arxiv_2506_22040.sphericalGaussianDeficit_neg_left`,
  `Papers.arxiv_2506_22040.sphericalGaussianDeficit_scale`,
  `Papers.arxiv_2506_22040.sphericalGaussianDeficit_two`: the pointwise deficit $D_p(a, v)$ and
  its symmetries, scaling homogeneity, and $p = 2$ vanishing.
* `Papers.arxiv_2506_22040.hasDerivAt_shiftedSphereIntegral_of_contDiff`,
  `Papers.arxiv_2506_22040.deriv_shiftedSphereIntegral_of_contDiff`,
  `Papers.arxiv_2506_22040.hasDerivAt_deriv_shiftedSphereIntegral_of_contDiff`,
  `Papers.arxiv_2506_22040.iteratedDeriv_two_shiftedSphereIntegral_of_contDiff`: first and
  second radial differentiability and derivative formulas for smooth shifted spherical integrals.

## Source correspondence

Corresponds to `khinchin-spheres-stab.tex` (`arXiv:2506.22040`):
* `\label{thm:main}` (constant $c_{p,d}$ and normalization
  $\mathbb{E}|Z|^2 = 1 = \mathbb{E}|\xi|^2$) —
  `Papers.arxiv_2506_22040.sphericalMainDeficitConst`,
  `Papers.arxiv_2506_22040.integral_norm_sq_uniformSphere`,
  `Papers.arxiv_2506_22040.integral_norm_sq_isotropicSphereGaussian_eq_one`.
* `\label{thm:main-diag}` (constant $\tilde{c}_{p,d}$) —
  `Papers.arxiv_2506_22040.sphericalDiagDeficitConst`.
* `\label{eq:def-deficit}` — `Papers.arxiv_2506_22040.sphericalGaussianDeficit`,
  `Papers.arxiv_2506_22040.sphericalGaussianDeficit_eq_hasLaw`,
  `Papers.arxiv_2506_22040.sphericalGaussianDeficit_eq_hasLaw_ambient`.
* `\label{lm:2nd-derivative}`, `\label{eq:f''}` —
  `Papers.arxiv_2506_22040.hasDerivAt_shiftedSphereIntegral_of_contDiff`,
  `Papers.arxiv_2506_22040.deriv_shiftedSphereIntegral_of_contDiff`,
  `Papers.arxiv_2506_22040.hasDerivAt_deriv_shiftedSphereIntegral_of_contDiff`,
  `Papers.arxiv_2506_22040.iteratedDeriv_two_shiftedSphereIntegral_of_contDiff`.
* `\label{eq:beta-def}` — `Papers.arxiv_2506_22040.sphericalBetaConst`.
* `\label{lm:Dp}` (constant $\kappa_{p,d}$) — `Papers.arxiv_2506_22040.sphericalKappaConst`.
* `\label{eq:delta-diag}` — `Papers.arxiv_2506_22040.diagDeficit`,
  `Papers.arxiv_2506_22040.diagDeficit_eq_sum_pow_four_sub`.

## Formalization Notes

None.
-/

public section

noncomputable section

open InnerProductSpace Laplacian MeasureTheory Metric Module ProbabilityTheory Set
open TauCeti.Probability
open scoped ENNReal NNReal RealInnerProductSpace Topology

namespace Papers.arxiv_2506_22040

/-! ### 1. Explicit Deficit Constants -/

section Constants

/-- The second-derivative prefactor
$\beta_{p,d} = \frac{p(p-2)(p+d-2)(p+d-4)}{4 d (d+2)}$. -/
def sphericalBetaConst (p : ℝ) (d : ℕ) : ℝ :=
  p * (p - 2) * (p + (d : ℝ) - 2) * (p + (d : ℝ) - 4) / (4 * (d : ℝ) * ((d : ℝ) + 2))

/-- Unfolding formula for `sphericalBetaConst`. -/
theorem sphericalBetaConst_def (p : ℝ) (d : ℕ) :
    sphericalBetaConst p d =
      p * (p - 2) * (p + (d : ℝ) - 2) * (p + (d : ℝ) - 4) / (4 * (d : ℝ) * ((d : ℝ) + 2)) := by
  rw [sphericalBetaConst]

@[simp, grind =]
theorem sphericalBetaConst_two (d : ℕ) : sphericalBetaConst 2 d = 0 := by
  simp [sphericalBetaConst_def]

@[simp, grind =]
theorem sphericalBetaConst_zero_left (d : ℕ) : sphericalBetaConst 0 d = 0 := by
  simp [sphericalBetaConst_def]

/-- For $d \ge 2$ and $p \ge 2$, $\beta_{p,d} \ge 0$. -/
theorem sphericalBetaConst_nonneg {p : ℝ} {d : ℕ} (hd : 2 ≤ d) (hp : 2 ≤ p) :
    0 ≤ sphericalBetaConst p d := by
  have hd_r : (2 : ℝ) ≤ d := by exact_mod_cast hd
  rw [sphericalBetaConst_def]
  have h1 : 0 ≤ p - 2 := by linarith
  have h2 : 0 ≤ p + (d : ℝ) - 2 := by linarith
  have h3 : 0 ≤ p + (d : ℝ) - 4 := by linarith
  positivity

/-- For $d \ge 2$ and $p > 2$, $\beta_{p,d} > 0$. -/
theorem sphericalBetaConst_pos {p : ℝ} {d : ℕ} (hd : 2 ≤ d) (hp : 2 < p) :
    0 < sphericalBetaConst p d := by
  have hd_r : (2 : ℝ) ≤ d := by exact_mod_cast hd
  rw [sphericalBetaConst_def]
  have h1 : 0 < p - 2 := by linarith
  have h2 : 0 < p + (d : ℝ) - 2 := by linarith
  have h3 : 0 < p + (d : ℝ) - 4 := by linarith
  positivity

/-- The pointwise deficit constant
$\kappa_{p,d} = \frac{p(p-2)(p+d-2)(p+d-4)}{4 d^2 (d+2)}$. -/
def sphericalKappaConst (p : ℝ) (d : ℕ) : ℝ :=
  p * (p - 2) * (p + (d : ℝ) - 2) * (p + (d : ℝ) - 4) / (4 * (d : ℝ) ^ 2 * ((d : ℝ) + 2))

/-- Unfolding formula for `sphericalKappaConst`. -/
theorem sphericalKappaConst_def (p : ℝ) (d : ℕ) :
    sphericalKappaConst p d =
      p * (p - 2) * (p + (d : ℝ) - 2) * (p + (d : ℝ) - 4) /
        (4 * (d : ℝ) ^ 2 * ((d : ℝ) + 2)) := by
  rw [sphericalKappaConst]

/-- Relation $\kappa_{p,d} = \beta_{p,d} / d$. -/
theorem sphericalKappaConst_eq_div (p : ℝ) (d : ℕ) :
    sphericalKappaConst p d = sphericalBetaConst p d / (d : ℝ) := by
  rw [sphericalKappaConst_def, sphericalBetaConst_def]
  by_cases hd : (d : ℝ) = 0
  · simp [hd]
  · field_simp

@[simp, grind =]
theorem sphericalKappaConst_two (d : ℕ) : sphericalKappaConst 2 d = 0 := by
  simp [sphericalKappaConst_def]

@[simp, grind =]
theorem sphericalKappaConst_zero_left (d : ℕ) : sphericalKappaConst 0 d = 0 := by
  simp [sphericalKappaConst_def]

/-- For $d \ge 2$ and $p \ge 2$, $\kappa_{p,d} \ge 0$. -/
theorem sphericalKappaConst_nonneg {p : ℝ} {d : ℕ} (hd : 2 ≤ d) (hp : 2 ≤ p) :
    0 ≤ sphericalKappaConst p d := by
  rw [sphericalKappaConst_eq_div]
  exact div_nonneg (sphericalBetaConst_nonneg hd hp) (Nat.cast_nonneg d)

/-- For $d \ge 2$ and $p > 2$, $\kappa_{p,d} > 0$. -/
theorem sphericalKappaConst_pos {p : ℝ} {d : ℕ} (hd : 2 ≤ d) (hp : 2 < p) :
    0 < sphericalKappaConst p d := by
  rw [sphericalKappaConst_eq_div]
  exact div_pos (sphericalBetaConst_pos hd hp) (by exact_mod_cast (by omega : 0 < d))

/-- The main spherical Khinchin deficit constant
$c_{p,d} = \frac{(p+d-2)(p+d-4)}{24 d^2 (d+2)} \cdot
\begin{cases} 3p(p-2), & p \le 4, \\ 1, & p > 4. \end{cases}$ -/
def sphericalMainDeficitConst (p : ℝ) (d : ℕ) : ℝ :=
  ((p + (d : ℝ) - 2) * (p + (d : ℝ) - 4) / (24 * (d : ℝ) ^ 2 * ((d : ℝ) + 2))) *
    if p ≤ 4 then 3 * p * (p - 2) else 1

/-- Unfolding formula for `sphericalMainDeficitConst`. -/
theorem sphericalMainDeficitConst_def (p : ℝ) (d : ℕ) :
    sphericalMainDeficitConst p d =
      ((p + (d : ℝ) - 2) * (p + (d : ℝ) - 4) / (24 * (d : ℝ) ^ 2 * ((d : ℝ) + 2))) *
        if p ≤ 4 then 3 * p * (p - 2) else 1 := by
  rw [sphericalMainDeficitConst]

@[simp, grind =]
theorem sphericalMainDeficitConst_two (d : ℕ) : sphericalMainDeficitConst 2 d = 0 := by
  simp only [sphericalMainDeficitConst_def, show (2 : ℝ) ≤ 4 by norm_num, ↓reduceIte]
  ring

/-- For $p \le 4$, $c_{p,d} = \kappa_{p,d} / 2$. -/
theorem sphericalMainDeficitConst_of_le_four {p : ℝ} (hp : p ≤ 4) (d : ℕ) :
    sphericalMainDeficitConst p d = sphericalKappaConst p d / 2 := by
  rcases eq_or_ne d 0 with rfl | hd
  · simp [sphericalMainDeficitConst_def, sphericalKappaConst_def]
  · have hd0 : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hd
    have hd2 : (d : ℝ) + 2 ≠ 0 := by positivity
    simp only [sphericalMainDeficitConst_def, sphericalKappaConst_def, hp, ↓reduceIte]
    field_simp
    ring

/-- For $p > 4$, $c_{p,d} = \frac{(p+d-2)(p+d-4)}{24 d^2 (d+2)}$. -/
theorem sphericalMainDeficitConst_of_four_lt {p : ℝ} (hp : 4 < p) (d : ℕ) :
    sphericalMainDeficitConst p d =
      (p + (d : ℝ) - 2) * (p + (d : ℝ) - 4) / (24 * (d : ℝ) ^ 2 * ((d : ℝ) + 2)) := by
  simp only [sphericalMainDeficitConst_def, not_le.mpr hp, ↓reduceIte, mul_one]

/-- For $d \ge 2$ and $p \ge 2$, $c_{p,d} \ge 0$. -/
theorem sphericalMainDeficitConst_nonneg {p : ℝ} {d : ℕ} (hd : 2 ≤ d) (hp : 2 ≤ p) :
    0 ≤ sphericalMainDeficitConst p d := by
  rcases le_or_gt p 4 with hp4 | hp4
  · rw [sphericalMainDeficitConst_of_le_four hp4]
    exact div_nonneg (sphericalKappaConst_nonneg hd hp) zero_le_two
  · rw [sphericalMainDeficitConst_of_four_lt hp4]
    have hd_r : (2 : ℝ) ≤ d := by exact_mod_cast hd
    have h1 : 0 ≤ p + (d : ℝ) - 2 := by linarith
    have h2 : 0 ≤ p + (d : ℝ) - 4 := by linarith
    positivity

/-- For $d \ge 2$ and $p > 2$, $c_{p,d} > 0$. -/
theorem sphericalMainDeficitConst_pos {p : ℝ} {d : ℕ} (hd : 2 ≤ d) (hp : 2 < p) :
    0 < sphericalMainDeficitConst p d := by
  rcases le_or_gt p 4 with hp4 | hp4
  · rw [sphericalMainDeficitConst_of_le_four hp4]
    exact half_pos (sphericalKappaConst_pos hd hp)
  · rw [sphericalMainDeficitConst_of_four_lt hp4]
    have hd_r : (2 : ℝ) ≤ d := by exact_mod_cast hd
    have h1 : 0 < p + (d : ℝ) - 2 := by linarith
    have h2 : 0 < p + (d : ℝ) - 4 := by linarith
    positivity

/-- The diagonal stability deficit constant
$\tilde{c}_{p,d} = \frac{p(p-2)}{4d} \cdot
\begin{cases} \frac{(p+d-2)(p+d-4)}{d(d+2)}, & p \le 4, \\ 0.385, & p > 4. \end{cases}$ -/
def sphericalDiagDeficitConst (p : ℝ) (d : ℕ) : ℝ :=
  (p * (p - 2) / (4 * (d : ℝ))) *
    if p ≤ 4 then (p + (d : ℝ) - 2) * (p + (d : ℝ) - 4) / ((d : ℝ) * ((d : ℝ) + 2)) else 0.385

/-- Unfolding formula for `sphericalDiagDeficitConst`. -/
theorem sphericalDiagDeficitConst_def (p : ℝ) (d : ℕ) :
    sphericalDiagDeficitConst p d =
      (p * (p - 2) / (4 * (d : ℝ))) *
        if p ≤ 4 then (p + (d : ℝ) - 2) * (p + (d : ℝ) - 4) / ((d : ℝ) * ((d : ℝ) + 2))
        else 0.385 := by
  rw [sphericalDiagDeficitConst]

@[simp, grind =]
theorem sphericalDiagDeficitConst_two (d : ℕ) : sphericalDiagDeficitConst 2 d = 0 := by
  simp [sphericalDiagDeficitConst_def]

/-- For $p \le 4$, $\tilde{c}_{p,d} = \beta_{p,d} / d = \kappa_{p,d}$. -/
theorem sphericalDiagDeficitConst_of_le_four {p : ℝ} (hp : p ≤ 4) (d : ℕ) :
    sphericalDiagDeficitConst p d = sphericalBetaConst p d / (d : ℝ) := by
  rcases eq_or_ne d 0 with rfl | hd
  · simp [sphericalDiagDeficitConst_def, sphericalBetaConst_def]
  · have hd0 : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hd
    have hd2 : (d : ℝ) + 2 ≠ 0 := by positivity
    simp only [sphericalDiagDeficitConst_def, sphericalBetaConst_def, hp, ↓reduceIte]
    field_simp

/-- For $p > 4$, $\tilde{c}_{p,d} = \frac{77}{100} \cdot \frac{p(p-2)}{8 d}$. -/
theorem sphericalDiagDeficitConst_of_four_lt {p : ℝ} (hp : 4 < p) (d : ℕ) :
    sphericalDiagDeficitConst p d = (77 / 100 : ℝ) * (p * (p - 2) / (8 * (d : ℝ))) := by
  simp only [sphericalDiagDeficitConst_def, not_le.mpr hp, ↓reduceIte]
  ring

/-- For $d \ge 2$ and $p \ge 2$, $\tilde{c}_{p,d} \ge 0$. -/
theorem sphericalDiagDeficitConst_nonneg {p : ℝ} {d : ℕ} (hd : 2 ≤ d) (hp : 2 ≤ p) :
    0 ≤ sphericalDiagDeficitConst p d := by
  rcases le_or_gt p 4 with hp4 | hp4
  · rw [sphericalDiagDeficitConst_of_le_four hp4]
    exact div_nonneg (sphericalBetaConst_nonneg hd hp) (Nat.cast_nonneg d)
  · rw [sphericalDiagDeficitConst_of_four_lt hp4]
    have h1 : 0 ≤ p - 2 := by linarith
    positivity

/-- For $d \ge 2$ and $p > 2$, $\tilde{c}_{p,d} > 0$. -/
theorem sphericalDiagDeficitConst_pos {p : ℝ} {d : ℕ} (hd : 2 ≤ d) (hp : 2 < p) :
    0 < sphericalDiagDeficitConst p d := by
  rcases le_or_gt p 4 with hp4 | hp4
  · rw [sphericalDiagDeficitConst_of_le_four hp4]
    exact div_pos (sphericalBetaConst_pos hd hp) (by exact_mod_cast (by omega : 0 < d))
  · rw [sphericalDiagDeficitConst_of_four_lt hp4]
    have hd_pos : (0 : ℝ) < d := by exact_mod_cast (by omega : 0 < d)
    have h1 : 0 < p - 2 := by linarith
    positivity

/-- The diagonal deficit functional $\delta(a) = \sum_{j=1}^n (1/n - a_j^2)^2$. -/
def diagDeficit {n : ℕ} (a : Fin n → ℝ) : ℝ :=
  ∑ j : Fin n, (1 / (n : ℝ) - a j ^ 2) ^ 2

/-- Unfolding formula for `diagDeficit`. -/
theorem diagDeficit_def {n : ℕ} (a : Fin n → ℝ) :
    diagDeficit a = ∑ j : Fin n, (1 / (n : ℝ) - a j ^ 2) ^ 2 := by
  rw [diagDeficit]

/-- Nonnegativity of `diagDeficit`. -/
theorem diagDeficit_nonneg {n : ℕ} (a : Fin n → ℝ) : 0 ≤ diagDeficit a := by
  rw [diagDeficit_def]
  exact Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

/-- Under the $\ell_2$-normalization $\sum_{j=1}^n a_j^2 = 1$ ($n \ge 1$), the diagonal deficit
equals $\sum_{j=1}^n a_j^4 - \frac{1}{n}$. -/
theorem diagDeficit_eq_sum_pow_four_sub {n : ℕ} (hn : 1 ≤ n) {a : Fin n → ℝ}
    (ha : ∑ j : Fin n, a j ^ 2 = 1) :
    diagDeficit a = (∑ j : Fin n, a j ^ 4) - 1 / (n : ℝ) := by
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  rw [diagDeficit_def]
  have hexp : ∀ j : Fin n,
      (1 / (n : ℝ) - a j ^ 2) ^ 2 = (1 / (n : ℝ)) ^ 2 - (2 / (n : ℝ)) * a j ^ 2 + a j ^ 4 := by
    intro j; ring
  simp_rw [hexp, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← Finset.mul_sum, ha]
  field_simp
  ring

/-- On the diagonal vector $a_j = 1/\sqrt{n}$ ($n \ge 1$), $\sum_{j=1}^n (1/\sqrt{n})^4 = 1/n$. -/
theorem sum_inv_sqrt_pow_four {n : ℕ} (hn : 1 ≤ n) :
    ∑ _j : Fin n, (1 / Real.sqrt (n : ℝ)) ^ 4 = 1 / (n : ℝ) := by
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, div_pow, one_pow,
    show (Real.sqrt (n : ℝ)) ^ 4 = ((Real.sqrt (n : ℝ)) ^ 2) ^ 2 by ring,
    Real.sq_sqrt hn_pos.le]
  field_simp

end Constants

/-! ### 2. Pointwise Spherical-vs-Gaussian Moment Deficit -/

section DeficitDef

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- The **pointwise spherical-vs-Gaussian moment deficit**
$D_p(a, v) = \int_E \|a z + v\|^p\,\mathrm{d}\gamma_{S(E)}(z) -
\int_{S(E)} \|a u + v\|^p\,\mathrm{d}\mu_{S(E)}(u)$, where $\gamma_{S(E)}$ is the isotropic
spherical Gaussian law `ProbabilityTheory.isotropicSphereGaussian E` and $\mu_{S(E)}$ is
`TauCeti.Probability.uniformSphereMeasure E`. -/
def sphericalGaussianDeficit (p a : ℝ) (v : E) : ℝ :=
  (∫ z : E, ‖a • z + v‖ ^ p ∂isotropicSphereGaussian E) -
    ∫ u : sphere (0 : E) 1, ‖a • (u : E) + v‖ ^ p ∂uniformSphereMeasure E

/-- Unfolding formula for `sphericalGaussianDeficit`. -/
theorem sphericalGaussianDeficit_def (p a : ℝ) (v : E) :
    sphericalGaussianDeficit p a v =
      (∫ z : E, ‖a • z + v‖ ^ p ∂isotropicSphereGaussian E) -
        ∫ u : sphere (0 : E) 1, ‖a • (u : E) + v‖ ^ p ∂uniformSphereMeasure E := by
  rw [sphericalGaussianDeficit]

/-- Random-variable formulation of `sphericalGaussianDeficit`: if $Z$ has law
`isotropicSphereGaussian E` and $\xi$ has law `uniformSphereMeasure E` under $P$, then
$\mathbb{E}\|a Z + v\|^p - \mathbb{E}\|a \xi + v\|^p = D_p(a, v)$. -/
theorem sphericalGaussianDeficit_eq_hasLaw {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {Z : Ω → E} {ξ : Ω → sphere (0 : E) 1}
    (hZ : HasLaw Z (isotropicSphereGaussian E) P)
    (hξ : HasLaw ξ (uniformSphereMeasure E) P) (p a : ℝ) (v : E) :
    (∫ ω, ‖a • Z ω + v‖ ^ p ∂P) - (∫ ω, ‖a • (ξ ω : E) + v‖ ^ p ∂P) =
      sphericalGaussianDeficit p a v := by
  have hfZ : AEStronglyMeasurable (fun z : E ↦ ‖a • z + v‖ ^ p) (isotropicSphereGaussian E) :=
    ((((continuous_const.smul continuous_id).add continuous_const).norm).measurable.pow_const p)
      |>.aestronglyMeasurable
  have hfξ : AEStronglyMeasurable (fun u : sphere (0 : E) 1 ↦ ‖a • (u : E) + v‖ ^ p)
      (uniformSphereMeasure E) :=
    ((((continuous_const.smul continuous_subtype_val).add
      continuous_const).norm).measurable.pow_const p).aestronglyMeasurable
  rw [sphericalGaussianDeficit_def, ← hZ.integral_comp hfZ, ← hξ.integral_comp hfξ]
  rfl

/-- Ambient random-variable formulation of `sphericalGaussianDeficit`: if $Z$ has law
`isotropicSphereGaussian E` and $\xi$ has law `uniformSphereAmbientMeasure E` under $P$, then
$\mathbb{E}\|a Z + v\|^p - \mathbb{E}\|a \xi + v\|^p = D_p(a, v)$. -/
theorem sphericalGaussianDeficit_eq_hasLaw_ambient {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {Z ξ : Ω → E}
    (hZ : HasLaw Z (isotropicSphereGaussian E) P)
    (hξ : HasLaw ξ (uniformSphereAmbientMeasure E) P) (p a : ℝ) (v : E) :
    (∫ ω, ‖a • Z ω + v‖ ^ p ∂P) - (∫ ω, ‖a • ξ ω + v‖ ^ p ∂P) =
      sphericalGaussianDeficit p a v := by
  have hfZ : AEStronglyMeasurable (fun z : E ↦ ‖a • z + v‖ ^ p) (isotropicSphereGaussian E) :=
    ((((continuous_const.smul continuous_id).add continuous_const).norm).measurable.pow_const p)
      |>.aestronglyMeasurable
  have hfξ : AEStronglyMeasurable (fun x : E ↦ ‖a • x + v‖ ^ p)
      (uniformSphereAmbientMeasure E) :=
    ((((continuous_const.smul continuous_id).add continuous_const).norm).measurable.pow_const p)
      |>.aestronglyMeasurable
  have h1 : (∫ ω, ‖a • Z ω + v‖ ^ p ∂P) =
      ∫ z : E, ‖a • z + v‖ ^ p ∂isotropicSphereGaussian E :=
    hZ.integral_comp hfZ
  have h2 : (∫ ω, ‖a • ξ ω + v‖ ^ p ∂P) =
      ∫ u : sphere (0 : E) 1, ‖a • (u : E) + v‖ ^ p ∂uniformSphereMeasure E := by
    have h2a : (∫ ω, ‖a • ξ ω + v‖ ^ p ∂P) =
        ∫ x : E, ‖a • x + v‖ ^ p ∂uniformSphereAmbientMeasure E :=
      hξ.integral_comp hfξ
    rw [h2a, uniformSphereAmbientMeasure_def, integral_map measurable_subtype_coe.aemeasurable]
    simpa [uniformSphereAmbientMeasure_def] using hfξ
  rw [sphericalGaussianDeficit_def, h1, h2]

/-- In positive dimension, $D_p(0, v) = 0$. -/
@[simp, grind =]
theorem sphericalGaussianDeficit_zero_left [Nontrivial E] (p : ℝ) (v : E) :
    sphericalGaussianDeficit p 0 v = 0 := by
  simp [sphericalGaussianDeficit_def]

/-- Sign symmetry in the scalar argument: $D_p(-a, v) = D_p(a, v)$. -/
@[simp]
theorem sphericalGaussianDeficit_neg_left (p a : ℝ) (v : E) :
    sphericalGaussianDeficit p (-a) v = sphericalGaussianDeficit p a v := by
  let negL : E ≃ₗᵢ[ℝ] E := LinearIsometryEquiv.neg ℝ
  let g : sphere (0 : E) 1 → sphere (0 : E) 1 := Subtype.map negL fun x hx ↦ by simpa using hx
  have hg : Measurable g := negL.continuous.measurable.subtype_map _
  have h1 : ∫ z : E, ‖(-a) • z + v‖ ^ p ∂isotropicSphereGaussian E =
      ∫ z : E, ‖a • z + v‖ ^ p ∂isotropicSphereGaussian E := by
    have hmeas : AEStronglyMeasurable (fun z : E ↦ ‖(-a) • z + v‖ ^ p)
        ((isotropicSphereGaussian E).map negL) :=
      ((((continuous_const.smul continuous_id).add continuous_const).norm).measurable.pow_const p)
        |>.aestronglyMeasurable
    conv_lhs =>
      rw [← map_linearIsometryEquiv_isotropicSphereGaussian (E := E) negL,
        integral_map negL.continuous.measurable.aemeasurable hmeas]
    refine integral_congr_ae (ae_of_all _ fun z ↦ ?_)
    simp [negL]
  have h2 : ∫ u : sphere (0 : E) 1, ‖(-a) • (u : E) + v‖ ^ p ∂uniformSphereMeasure E =
      ∫ u : sphere (0 : E) 1, ‖a • (u : E) + v‖ ^ p ∂uniformSphereMeasure E := by
    have hmeas : AEStronglyMeasurable (fun u : sphere (0 : E) 1 ↦ ‖(-a) • (u : E) + v‖ ^ p)
        ((uniformSphereMeasure E).map g) :=
      ((((continuous_const.smul continuous_subtype_val).add continuous_const).norm).measurable
        |>.pow_const p).aestronglyMeasurable
    conv_lhs =>
      rw [← negL.map_uniformSphereMeasure, integral_map hg.aemeasurable hmeas]
    refine integral_congr_ae (ae_of_all _ fun u ↦ ?_)
    have hgu : (g u : E) = -(u : E) := by
      dsimp only [g]
      rw [Subtype.map_coe]
      simp [negL]
    dsimp only
    rw [hgu, smul_neg, neg_smul, neg_neg]
  rw [sphericalGaussianDeficit_def, sphericalGaussianDeficit_def, h1, h2]

/-- Homogeneity of `sphericalGaussianDeficit`: for $a \neq 0$,
$D_p(a, v) = |a|^p D_p(1, a^{-1} v)$. -/
theorem sphericalGaussianDeficit_scale {a : ℝ} (ha : a ≠ 0) (p : ℝ) (v : E) :
    sphericalGaussianDeficit p a v = |a| ^ p * sphericalGaussianDeficit p 1 (a⁻¹ • v) := by
  have hpt : ∀ x : E, ‖a • x + v‖ ^ p = |a| ^ p * ‖(1 : ℝ) • x + a⁻¹ • v‖ ^ p := fun x ↦ by
    have hvec : a • x + v = a • ((1 : ℝ) • x + a⁻¹ • v) := by
      rw [smul_add, one_smul, smul_smul, mul_inv_cancel₀ ha, one_smul]
    rw [hvec, norm_smul, Real.norm_eq_abs, Real.mul_rpow (abs_nonneg a) (norm_nonneg _)]
  rw [sphericalGaussianDeficit_def, sphericalGaussianDeficit_def]
  simp_rw [hpt, integral_const_mul, mul_sub]

/-- In positive dimension, the quadratic deficit vanishes identically: $D_2(a, v) = 0$. -/
@[simp]
theorem sphericalGaussianDeficit_two [Nontrivial E] (a : ℝ) (v : E) :
    sphericalGaussianDeficit 2 a v = 0 := by
  have hexp : ∀ x : E, ‖a • x + v‖ ^ (2 : ℝ) = a ^ 2 * ‖x‖ ^ 2 + 2 * a * ⟪x, v⟫ + ‖v‖ ^ 2 := by
    intro x
    rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, norm_add_sq_real, norm_smul,
      Real.norm_eq_abs, mul_pow, sq_abs, real_inner_smul_left]
    ring
  have hG_sq : Integrable (fun z : E ↦ ‖z‖ ^ 2) (isotropicSphereGaussian E) := by
    have hd : (0 : ℝ) < finrank ℝ E := Nat.cast_pos.mpr finrank_pos
    simpa only [Real.rpow_two] using
      (integrable_rpow_norm_isotropicSphereGaussian_iff (E := E) (2 : ℝ)).mpr (by linarith)
  have hG_id : Integrable (fun z : E ↦ z) (isotropicSphereGaussian E) := by
    have hd : (0 : ℝ) < finrank ℝ E := Nat.cast_pos.mpr finrank_pos
    have h1 : Integrable (fun z : E ↦ ‖z‖) (isotropicSphereGaussian E) := by
      simpa only [Real.rpow_one] using
        (integrable_rpow_norm_isotropicSphereGaussian_iff (E := E) (1 : ℝ)).mpr (by linarith)
    exact Integrable.mono' h1 continuous_id.aestronglyMeasurable (ae_of_all _ fun _ ↦ le_rfl)
  have hG_in : Integrable (fun z : E ↦ ⟪z, v⟫) (isotropicSphereGaussian E) :=
    hG_id.inner_const v
  have hG_in_zero : ∫ z : E, ⟪z, v⟫ ∂isotropicSphereGaussian E = 0 := by
    have hcomm := (innerSL ℝ v).integral_comp_comm hG_id
    have hcomm' : ∫ z : E, ⟪v, z⟫ ∂isotropicSphereGaussian E = 0 := by
      simpa only [innerSL_apply_apply, integral_id_isotropicSphereGaussian, inner_zero_right]
        using hcomm
    simpa only [real_inner_comm v] using hcomm'
  have hG_eval : ∫ z : E, ‖a • z + v‖ ^ (2 : ℝ) ∂isotropicSphereGaussian E =
      a ^ 2 + ‖v‖ ^ 2 := by
    simp_rw [hexp]
    rw [integral_add ((hG_sq.const_mul (a ^ 2)).fun_add (hG_in.const_mul (2 * a)))
        (integrable_const _),
      integral_add (hG_sq.const_mul (a ^ 2)) (hG_in.const_mul (2 * a)),
      integral_const_mul, integral_const_mul, integral_norm_sq_isotropicSphereGaussian,
      hG_in_zero, integral_const, probReal_univ, smul_eq_mul]
    ring
  have hS_id : Integrable (fun u : sphere (0 : E) 1 ↦ (u : E)) (uniformSphereMeasure E) :=
    (memLp_coe_uniformSphereMeasure (E := E) 1).integrable le_rfl
  have hS_in : Integrable (fun u : sphere (0 : E) 1 ↦ ⟪(u : E), v⟫) (uniformSphereMeasure E) :=
    hS_id.inner_const v
  have hS_in_zero : ∫ u : sphere (0 : E) 1, ⟪(u : E), v⟫ ∂uniformSphereMeasure E = 0 := by
    have hcomm := (innerSL ℝ v).integral_comp_comm hS_id
    have hcomm' : ∫ u : sphere (0 : E) 1, ⟪v, (u : E)⟫ ∂uniformSphereMeasure E = 0 := by
      simpa only [innerSL_apply_apply, integral_coe_uniformSphereMeasure, inner_zero_right]
        using hcomm
    simpa only [real_inner_comm v] using hcomm'
  have hS_eval : ∫ u : sphere (0 : E) 1, ‖a • (u : E) + v‖ ^ (2 : ℝ) ∂uniformSphereMeasure E =
      a ^ 2 + ‖v‖ ^ 2 := by
    simp_rw [hexp, norm_eq_of_mem_sphere, one_pow, mul_one]
    rw [integral_add ((integrable_const (a ^ 2)).fun_add (hS_in.const_mul (2 * a)))
        (integrable_const _),
      integral_add (integrable_const (a ^ 2)) (hS_in.const_mul (2 * a)),
      integral_const_mul, hS_in_zero, integral_const, integral_const,
      probReal_univ, smul_eq_mul]
    ring
  rw [sphericalGaussianDeficit_def, hG_eval, hS_eval, sub_self]

/-- Unit second moment of the uniform spherical distribution: $\mathbb{E}\|\xi\|^2 = 1$. -/
theorem integral_norm_sq_uniformSphere [Nontrivial E] :
    ∫ u : sphere (0 : E) 1, ‖(u : E)‖ ^ 2 ∂uniformSphereMeasure E = 1 := by
  simp_rw [norm_eq_of_mem_sphere, one_pow]
  rw [integral_const, probReal_univ, smul_eq_mul, mul_one]

/-- Unit second moment of the isotropic spherical Gaussian distribution:
$\mathbb{E}\|Z\|^2 = 1$. -/
theorem integral_norm_sq_isotropicSphereGaussian_eq_one [Nontrivial E] :
    ∫ z : E, ‖z‖ ^ 2 ∂isotropicSphereGaussian E = 1 :=
  integral_norm_sq_isotropicSphereGaussian

end DeficitDef

/-! ### 3. Smooth Shifted Spherical Radial Derivatives -/

section SmoothRadialDerivatives

open scoped ContDiff

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [Nontrivial E]

/-- First radial differentiability of the unnormalized shifted spherical integral of a smooth
function $\Psi \in C^\infty(E)$: for $t > 0$,
$t \mapsto \int_{S(E)} \Psi(v + \sqrt{t}\,x)\,\mathrm{d}x$ has derivative
$\frac{1}{2} \int_{B(0, 1)} \Delta\Psi(v + \sqrt{t}\,x)\,\mathrm{d}x$. -/
theorem hasDerivAt_shiftedSphereIntegral_of_contDiff {Ψ : E → ℝ} (hΨ : ContDiff ℝ ∞ Ψ) (v : E)
    {t : ℝ} (ht : 0 < t) :
    HasDerivAt (fun s ↦ ∫ u : sphere (0 : E) 1, Ψ (v + Real.sqrt s • (u : E))
        ∂(volume : Measure E).toSphere)
      ((1 / 2) * ∫ x in ball (0 : E) 1, (Δ Ψ) (v + Real.sqrt t • x)) t :=
  hasDerivAt_integral_toSphere_shift_sqrt (hΨ.of_le (by simp)) v ht

/-- First radial derivative of the unnormalized shifted spherical integral of a smooth function
$\Psi \in C^\infty(E)$: for $t > 0$,
$\frac{\mathrm{d}}{\mathrm{d}t} \int_{S(E)} \Psi(v + \sqrt{t}\,x)\,\mathrm{d}x =
\frac{1}{2} \int_{B(0, 1)} \Delta\Psi(v + \sqrt{t}\,x)\,\mathrm{d}x$. -/
theorem deriv_shiftedSphereIntegral_of_contDiff {Ψ : E → ℝ} (hΨ : ContDiff ℝ ∞ Ψ) (v : E)
    {t : ℝ} (ht : 0 < t) :
    deriv (fun s ↦ ∫ u : sphere (0 : E) 1, Ψ (v + Real.sqrt s • (u : E))
        ∂(volume : Measure E).toSphere) t =
      (1 / 2) * ∫ x in ball (0 : E) 1, (Δ Ψ) (v + Real.sqrt t • x) :=
  deriv_integral_toSphere_shift_sqrt (hΨ.of_le (by simp)) v ht

/-- Second radial differentiability of the unnormalized shifted spherical integral of a smooth
function $\Psi \in C^\infty(E)$: for $t > 0$, the first radial derivative has derivative
$\frac{1}{4} \int_0^1 r^{d+1} \int_{B(0, 1)} \Delta\Delta\Psi(v + r\sqrt{t}\,x)\,\mathrm{d}x\,
\mathrm{d}r$. -/
theorem hasDerivAt_deriv_shiftedSphereIntegral_of_contDiff {Ψ : E → ℝ}
    (hΨ : ContDiff ℝ ∞ Ψ) (v : E) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (deriv fun s ↦ ∫ u : sphere (0 : E) 1, Ψ (v + Real.sqrt s • (u : E))
        ∂(volume : Measure E).toSphere)
      ((1 / 4) * ∫ r in Ioo (0 : ℝ) 1, r ^ (finrank ℝ E + 1) *
        ∫ x in ball (0 : E) 1, (Δ (Δ Ψ)) (v + (r * Real.sqrt t) • x)) t :=
  hasDerivAt_deriv_integral_toSphere_shift_sqrt (hΨ.of_le (by simp)) v ht

/-- Second radial derivative of the unnormalized shifted spherical integral of a smooth function
$\Psi \in C^\infty(E)$: for $t > 0$,
$\frac{\mathrm{d}^2}{\mathrm{d}t^2} \int_{S(E)} \Psi(v + \sqrt{t}\,x)\,\mathrm{d}x =
\frac{1}{4} \int_0^1 r^{d+1} \int_{B(0, 1)} \Delta\Delta\Psi(v + r\sqrt{t}\,x)\,\mathrm{d}x\,
\mathrm{d}r$. -/
theorem iteratedDeriv_two_shiftedSphereIntegral_of_contDiff {Ψ : E → ℝ} (hΨ : ContDiff ℝ ∞ Ψ)
    (v : E) {t : ℝ} (ht : 0 < t) :
    iteratedDeriv 2 (fun s ↦ ∫ u : sphere (0 : E) 1, Ψ (v + Real.sqrt s • (u : E))
        ∂(volume : Measure E).toSphere) t =
      (1 / 4) * ∫ r in Ioo (0 : ℝ) 1, r ^ (finrank ℝ E + 1) *
        ∫ x in ball (0 : E) 1, (Δ (Δ Ψ)) (v + (r * Real.sqrt t) • x) :=
  iteratedDeriv_two_integral_toSphere_shift_sqrt (hΨ.of_le (by simp)) v ht

end SmoothRadialDerivatives

end Papers.arxiv_2506_22040

end

end
