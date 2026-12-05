module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mateusz Dembny, Mikołaj Sierżęga,
   "Geometric aspects of the Harnack Inequality for a nonlocal heat equation", arXiv:2506.08187,
   https://arxiv.org/abs/2506.08187. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.FractionalEvolution.PoissonHeatEvolution
public import PaperLib.Analysis.FractionalEvolution.PoissonMeasureUniqueness
public import PaperLib.Analysis.PDE.FractionalHeat.Defs
public import Papers.arxiv_2506_08187.TwoDimSemicircle
public import Papers.arxiv_2506_08187.IntroHarnack

import PaperLib.Analysis.PDE.FractionalHeat.AbelPoisson
import PaperLib.Analysis.PDE.FractionalHeat.Widder

/-!
# Sharp One-Dimensional Fractional Harnack Bound and Semicircle Endpoints

Formalization of Section 1 (equation `(1.1)`, strong solutions, Theorem 1.3, equations
`(1.3)`–`(1.4)`) of Mateusz Dembny and Mikołaj Sierżęga,
*Geometric aspects of the Harnack Inequality for a nonlocal heat equation*, `arXiv:2506.08187v1`.

Using the canonical half-Laplacian heat evolution predicates
`TauCeti.PDE.IsClassicalFracHeatSolution1D`, `FractionalEvolution.IsFracHeatHalfSolutionOn`,
`FractionalEvolution.IsFracHeatHalfStrongSolutionOn`, and Poisson–Radon representations
`FractionalEvolution.poissonMeasureIntegral` (`IsPoissonMeasureRep`), this module establishes:
1. The exact algebraic link between the sharp 1D Harnack constants $C_*, C^*$ of Theorem 1.3 and
   the horizontal-axis semicircle intersection points $x_*, x^* = \alpha \mp r$, proving
   $C_* = (x_1 - x_*)/(x_2 - x_*)$, $C^* = (x_1 - x^*)/(x_2 - x^*)$, and
   $(t_2 / t_1) C_* = k(x_2 - x_*, t_2) / k(x_1 - x_*, t_1)$,
   $(t_2 / t_1) C^* = k(x_2 - x^*, t_2) / k(x_1 - x^*, t_1)$.
2. The pointwise Cauchy–Poisson kernel sandwich across all $y \in \mathbb{R}$, yielding the sharp
   double-sided Harnack inequality `(1.4)` and `(1.3)` for
   every positive classical solution on $S_T = \mathbb{R} \times (0, T)$ without a priori Poisson
   representation (`isClassicalFracHeatSolution1D_sharp_harnack`,
   `isFracHeatHalfSolutionOn_sharp_harnack`), via the Widder representation on sub-strips
   $\mathbb{R} \times [\tau, T)$ as $\tau \to 0^+$, as well as directly for Poisson-represented
   solutions and with sharpness equality on shifted fundamental solutions.
3. A compiling counterexample demonstrating that the prefactor $(t_1 / t_2)$ printed in `(1.3)`
   and line 181 must be $(t_2 / t_1)$ (matching `(1.4)`).

## Main declarations

* `Papers.arxiv_2506_08187.harnackKappa0`,
  `Papers.arxiv_2506_08187.harnackCStarLower`,
  `Papers.arxiv_2506_08187.harnackCStarUpper`: algebraic Harnack discriminant $\kappa_0$ and
  extremal ratios $C_*, C^*$.
* `Papers.arxiv_2506_08187.harnackExtremalPointLower`,
  `Papers.arxiv_2506_08187.harnackExtremalPointUpper`: horizontal-axis semicircle endpoints
  $x_*, x^*$ realizing the lower and upper extremal kernel ratios.
* `Papers.arxiv_2506_08187.harnackCStar_eq_endpoint_ratios`,
  `Papers.arxiv_2506_08187.harnackCStar_eq_kernel_ratios`: exact identities connecting
  $C_*, C^*$, $(x_1 - x_*)/(x_2 - x_*)$, and the Cauchy–Poisson heat kernel ratios.
* `Papers.arxiv_2506_08187.isClassicalFracHeatSolution1D_sharp_harnack`,
  `Papers.arxiv_2506_08187.isFracHeatHalfSolutionOn_sharp_harnack`:
  unconditional sharp double-sided Harnack inequality `(1.3)`–`(1.4)` for every positive
  classical solution of $\partial_t u + (-\Delta)^{1/2} u = 0$ on $S_T$.
* `Papers.arxiv_2506_08187.poissonMeasureIntegral_sharp_harnack`,
  `Papers.arxiv_2506_08187.isFracHeatHalfSolutionOn_sharp_harnack_of_isPoissonMeasureRep`:
  sharp double-sided Harnack inequality `(1.3)`–`(1.4)` for Poisson-represented classical
  solutions of $\partial_t u + (-\Delta)^{1/2} u = 0$ on $S_T$.

## Source correspondence

* `main.tex` (`arXiv:2506.08187v1`, Section 1):
  - Equation `(1.1)` (`\label{FH}`, lines 119–125) and strong-solution definition (lines 129–134)
    — `FractionalEvolution.IsFracHeatHalfSolutionOn`,
    `FractionalEvolution.IsFracHeatHalfStrongSolutionOn`,
    `FractionalEvolution.fracLaplacian1D_half_eq_tendsto_pv`.
  - Theorem 1.3 and equations `(1.3)`–`(1.4)` (`\label{FLY}`, lines 158–189) —
    `harnackKappa0`, `harnackCStarLower`, `harnackCStarUpper`,
    `harnackCStar_eq_endpoint_ratios`, `harnackCStar_eq_kernel_ratios`,
    `isClassicalFracHeatSolution1D_sharp_harnack`, `isFracHeatHalfSolutionOn_sharp_harnack`,
    `poissonMeasureIntegral_sharp_harnack`,
    `isFracHeatHalfSolutionOn_sharp_harnack_of_isPoissonMeasureRep`.

## Formalization notes

* In Theorem 1.3 (`(1.3)`, line 162, and line 181), the prefactor multiplying $C_*$ and $C^*$ is
  printed as $(t_1 / t_2)$ instead of $(t_2 / t_1)$ (whereas `(1.4)` on line 187 is exact), and
  the expressions for $C_*, C^*$ require $x_1 \neq x_2$. See
  `counterexample_misprinted_time_ratio_1d`.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2506_08187

open MeasureTheory ProbabilityTheory FractionalEvolution PaperLib.PDE Filter
open scoped Real Topology

/-! ### Algebraic Harnack constants and semicircle endpoints -/

/-- Discriminant $\kappa_0 = (|x_2 - x_1|^2 + |t_2 - t_1|^2)(|x_2 - x_1|^2 + |t_2 + t_1|^2)$
appearing in the sharp one-dimensional Harnack constants $C_*, C^*$. -/
def harnackKappa0 (x₁ t₁ x₂ t₂ : ℝ) : ℝ :=
  ((x₂ - x₁) ^ 2 + (t₂ - t₁) ^ 2) * ((x₂ - x₁) ^ 2 + (t₂ + t₁) ^ 2)

/-- Lower sharp Harnack ratio
$C_* = \frac{\sqrt{\kappa_0} - (t_2 - t_1)(t_2 + t_1) - |x_2 - x_1|^2}
{\sqrt{\kappa_0} - (t_2 - t_1)(t_2 + t_1) + |x_2 - x_1|^2}$. -/
def harnackCStarLower (x₁ t₁ x₂ t₂ : ℝ) : ℝ :=
  (Real.sqrt (harnackKappa0 x₁ t₁ x₂ t₂) - (t₂ - t₁) * (t₂ + t₁) - (x₂ - x₁) ^ 2) /
    (Real.sqrt (harnackKappa0 x₁ t₁ x₂ t₂) - (t₂ - t₁) * (t₂ + t₁) + (x₂ - x₁) ^ 2)

/-- Upper sharp Harnack ratio
$C^* = \frac{\sqrt{\kappa_0} + (t_2 - t_1)(t_2 + t_1) + |x_2 - x_1|^2}
{\sqrt{\kappa_0} + (t_2 - t_1)(t_2 + t_1) - |x_2 - x_1|^2}$. -/
def harnackCStarUpper (x₁ t₁ x₂ t₂ : ℝ) : ℝ :=
  (Real.sqrt (harnackKappa0 x₁ t₁ x₂ t₂) + (t₂ - t₁) * (t₂ + t₁) + (x₂ - x₁) ^ 2) /
    (Real.sqrt (harnackKappa0 x₁ t₁ x₂ t₂) + (t₂ - t₁) * (t₂ + t₁) - (x₂ - x₁) ^ 2)

/-- Horizontal-axis semicircle intersection $x_*$ attaining the lower extremal kernel ratio. -/
def harnackExtremalPointLower (x₁ t₁ x₂ t₂ : ℝ) : ℝ :=
  if x₁ < x₂ then semicircleLeftEndpoint2D x₁ t₁ x₂ t₂
  else semicircleRightEndpoint2D x₁ t₁ x₂ t₂

/-- Horizontal-axis semicircle intersection $x^*$ attaining the upper extremal kernel ratio. -/
def harnackExtremalPointUpper (x₁ t₁ x₂ t₂ : ℝ) : ℝ :=
  if x₁ < x₂ then semicircleRightEndpoint2D x₁ t₁ x₂ t₂
  else semicircleLeftEndpoint2D x₁ t₁ x₂ t₂

/-- Sum-of-squares expansion of $\kappa_0$ centered at $(x_1, t_1)$. -/
theorem harnackKappa0_eq_sq_add_left (x₁ t₁ x₂ t₂ : ℝ) :
    harnackKappa0 x₁ t₁ x₂ t₂ =
      ((x₂ - x₁) ^ 2 + t₂ ^ 2 - t₁ ^ 2) ^ 2 + 4 * t₁ ^ 2 * (x₂ - x₁) ^ 2 := by
  unfold harnackKappa0; ring

/-- Sum-of-squares expansion of $\kappa_0$ centered at $(x_2, t_2)$. -/
theorem harnackKappa0_eq_sq_add_right (x₁ t₁ x₂ t₂ : ℝ) :
    harnackKappa0 x₁ t₁ x₂ t₂ =
      ((x₂ - x₁) ^ 2 - (t₂ ^ 2 - t₁ ^ 2)) ^ 2 + 4 * t₂ ^ 2 * (x₂ - x₁) ^ 2 := by
  unfold harnackKappa0; ring

/-- Exact relation $\sqrt{\kappa_0} = 2 |x_1 - x_2| r$ connecting the algebraic discriminant
$\kappa_0$ to the semicircle radius $r$ whenever $x_1 \neq x_2$. -/
theorem sqrt_harnackKappa0_eq_two_abs_mul_radius {x₁ t₁ x₂ t₂ : ℝ} (hx : x₁ ≠ x₂) :
    Real.sqrt (harnackKappa0 x₁ t₁ x₂ t₂) =
      2 * |x₁ - x₂| * semicircleRadius2D x₁ t₁ x₂ t₂ := by
  have hne : 2 * (x₁ - x₂) ≠ 0 := mul_ne_zero two_ne_zero (sub_ne_zero.mpr hx)
  have hnonneg : 0 ≤ 2 * |x₁ - x₂| * semicircleRadius2D x₁ t₁ x₂ t₂ := by
    have hr : 0 ≤ semicircleRadius2D x₁ t₁ x₂ t₂ := Real.sqrt_nonneg _
    positivity
  rw [← Real.sqrt_sq hnonneg]
  congr 1
  rw [mul_pow, mul_pow, sq_abs, semicircleRadius2D_sq, semicircleCenter2D_def,
    harnackKappa0_eq_sq_add_left]
  field_simp [hne]
  ring

/-- The lower extremal endpoint $x_*$ lies strictly between $x_1$ and $x_2$ relative to the
semicircle: $(x_1 - x_*)(x_2 - x_*) > 0$ whenever $t_1, t_2 > 0$ and $x_1 \neq x_2$. -/
private lemma sub_extremal_signs {x₁ t₁ x₂ t₂ : ℝ} (ht₁ : 0 < t₁) (ht₂ : 0 < t₂)
    (hx : x₁ ≠ x₂) :
    (x₁ - semicircleLeftEndpoint2D x₁ t₁ x₂ t₂ > 0 ∧
      x₂ - semicircleLeftEndpoint2D x₁ t₁ x₂ t₂ > 0) ∧
    (x₁ - semicircleRightEndpoint2D x₁ t₁ x₂ t₂ < 0 ∧
      x₂ - semicircleRightEndpoint2D x₁ t₁ x₂ t₂ < 0) := by
  have hr_pos := semicircleRadius2D_pos (x₁ := x₁) (x₂ := x₂) (t₂ := t₂) ht₁
  have h1 := mem_semicircle2D_left x₁ t₁ x₂ t₂
  have h2 := mem_semicircle2D_right (t₁ := t₁) (t₂ := t₂) hx
  set α := semicircleCenter2D x₁ t₁ x₂ t₂
  set r := semicircleRadius2D x₁ t₁ x₂ t₂
  have hlt1 : |x₁ - α| < r := by
    have hsq : (x₁ - α) ^ 2 < r ^ 2 := by linarith [sq_pos_of_pos ht₁]
    nlinarith [abs_nonneg (x₁ - α), sq_abs (x₁ - α), hr_pos]
  have hlt2 : |x₂ - α| < r := by
    have hsq : (x₂ - α) ^ 2 < r ^ 2 := by linarith [sq_pos_of_pos ht₂]
    nlinarith [abs_nonneg (x₂ - α), sq_abs (x₂ - α), hr_pos]
  obtain ⟨ha1, hb1⟩ := abs_lt.mp hlt1
  obtain ⟨ha2, hb2⟩ := abs_lt.mp hlt2
  rw [semicircleLeftEndpoint2D_def, semicircleRightEndpoint2D_def]
  exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩

/-- **Endpoint ratio identities for $C_*$ and $C^*$**:
For all $t_1, t_2 \in \mathbb{R}$ and $x_1 \neq x_2$,
$$C_* = \frac{x_1 - x_*}{x_2 - x_*} \quad \text{and} \quad C^* = \frac{x_1 - x^*}{x_2 - x^*}.$$ -/
theorem harnackCStar_eq_endpoint_ratios {x₁ t₁ x₂ t₂ : ℝ} (hx : x₁ ≠ x₂) :
    harnackCStarLower x₁ t₁ x₂ t₂ =
        (x₁ - harnackExtremalPointLower x₁ t₁ x₂ t₂) /
          (x₂ - harnackExtremalPointLower x₁ t₁ x₂ t₂) ∧
      harnackCStarUpper x₁ t₁ x₂ t₂ =
        (x₁ - harnackExtremalPointUpper x₁ t₁ x₂ t₂) /
          (x₂ - harnackExtremalPointUpper x₁ t₁ x₂ t₂) := by
  have hsqrt := sqrt_harnackKappa0_eq_two_abs_mul_radius (t₁ := t₁) (t₂ := t₂) hx
  have hne : 2 * (x₁ - x₂) ≠ 0 := mul_ne_zero two_ne_zero (sub_ne_zero.mpr hx)
  have hne' : 2 * (x₂ - x₁) ≠ 0 := mul_ne_zero two_ne_zero (sub_ne_zero.mpr hx.symm)
  by_cases hlt : x₁ < x₂
  · have habs : |x₁ - x₂| = x₂ - x₁ := (abs_of_neg (sub_neg.mpr hlt)).trans (neg_sub _ _)
    rw [habs] at hsqrt
    simp only [harnackExtremalPointLower, harnackExtremalPointUpper, hlt, ↓reduceIte]
    refine ⟨?_, ?_⟩
    · rw [harnackCStarLower, hsqrt]
      conv_rhs => rw [← mul_div_mul_left _ _ hne']
      rw [semicircleLeftEndpoint2D_def, semicircleCenter2D_def]
      congr 1 <;> · field_simp [hne]; ring
    · rw [harnackCStarUpper, hsqrt]
      conv_rhs => rw [← mul_div_mul_left _ _ hne]
      rw [semicircleRightEndpoint2D_def, semicircleCenter2D_def]
      congr 1 <;> · field_simp [hne]; ring
  · have hgt : x₂ < x₁ := lt_of_le_of_ne (not_lt.mp hlt) hx.symm
    have habs : |x₁ - x₂| = x₁ - x₂ := abs_of_pos (sub_pos.mpr hgt)
    rw [habs] at hsqrt
    simp only [harnackExtremalPointLower, harnackExtremalPointUpper, hlt, ↓reduceIte]
    refine ⟨?_, ?_⟩
    · rw [harnackCStarLower, hsqrt]
      conv_rhs => rw [← mul_div_mul_left _ _ hne']
      rw [semicircleRightEndpoint2D_def, semicircleCenter2D_def]
      congr 1 <;> · field_simp [hne]; ring
    · rw [harnackCStarUpper, hsqrt]
      conv_rhs => rw [← mul_div_mul_left _ _ hne]
      rw [semicircleLeftEndpoint2D_def, semicircleCenter2D_def]
      congr 1 <;> · field_simp [hne]; ring

/-- **Kernel ratio evaluation at the semicircle endpoints**:
For all $t_1, t_2 > 0$ and $x_1 \neq x_2$,
$$\left(\frac{t_2}{t_1}\right) C_* = \frac{k(x_2 - x_*, t_2)}{k(x_1 - x_*, t_1)}
\quad \text{and} \quad
\left(\frac{t_2}{t_1}\right) C^* = \frac{k(x_2 - x^*, t_2)}{k(x_1 - x^*, t_1)}.$$ -/
theorem harnackCStar_eq_kernel_ratios {x₁ t₁ x₂ t₂ : ℝ} (ht₁ : 0 < t₁) (ht₂ : 0 < t₂)
    (hx : x₁ ≠ x₂) :
    (t₂ / t₁) * harnackCStarLower x₁ t₁ x₂ t₂ =
        cauchyPoissonHeatKernel t₂ (x₂ - harnackExtremalPointLower x₁ t₁ x₂ t₂) /
          cauchyPoissonHeatKernel t₁ (x₁ - harnackExtremalPointLower x₁ t₁ x₂ t₂) ∧
      (t₂ / t₁) * harnackCStarUpper x₁ t₁ x₂ t₂ =
        cauchyPoissonHeatKernel t₂ (x₂ - harnackExtremalPointUpper x₁ t₁ x₂ t₂) /
          cauchyPoissonHeatKernel t₁ (x₁ - harnackExtremalPointUpper x₁ t₁ x₂ t₂) := by
  obtain ⟨hcL, hcU⟩ := harnackCStar_eq_endpoint_ratios (t₁ := t₁) (t₂ := t₂) hx
  obtain ⟨⟨hl1, hl2⟩, ⟨hu1, hu2⟩⟩ := sub_extremal_signs ht₁ ht₂ hx
  have h1 := mem_semicircle2D_left x₁ t₁ x₂ t₂
  have h2 := mem_semicircle2D_right (t₁ := t₁) (t₂ := t₂) hx
  set α := semicircleCenter2D x₁ t₁ x₂ t₂
  set r := semicircleRadius2D x₁ t₁ x₂ t₂
  have hr_pos := semicircleRadius2D_pos (x₁ := x₁) (x₂ := x₂) (t₂ := t₂) ht₁
  have hr_ne : r ≠ 0 := hr_pos.ne'
  have hu2'' : -semicircleRightEndpoint2D x₁ t₁ x₂ t₂ + x₂ ≠ 0 := by linarith
  have hnegU1 : semicircleRightEndpoint2D x₁ t₁ x₂ t₂ - x₁ =
      -(x₁ - semicircleRightEndpoint2D x₁ t₁ x₂ t₂) := by ring
  have hnegU2 : semicircleRightEndpoint2D x₁ t₁ x₂ t₂ - x₂ =
      -(x₂ - semicircleRightEndpoint2D x₁ t₁ x₂ t₂) := by ring
  have hchordL1 : t₁ ^ 2 + (x₁ - semicircleLeftEndpoint2D x₁ t₁ x₂ t₂) ^ 2 =
      2 * r * (x₁ - semicircleLeftEndpoint2D x₁ t₁ x₂ t₂) := by
    rw [semicircleLeftEndpoint2D_def]; linear_combination h1
  have hchordL2 : t₂ ^ 2 + (x₂ - semicircleLeftEndpoint2D x₁ t₁ x₂ t₂) ^ 2 =
      2 * r * (x₂ - semicircleLeftEndpoint2D x₁ t₁ x₂ t₂) := by
    rw [semicircleLeftEndpoint2D_def]; linear_combination h2
  have hchordU1 : t₁ ^ 2 + (x₁ - semicircleRightEndpoint2D x₁ t₁ x₂ t₂) ^ 2 =
      2 * r * (semicircleRightEndpoint2D x₁ t₁ x₂ t₂ - x₁) := by
    rw [semicircleRightEndpoint2D_def]; linear_combination h1
  have hchordU2 : t₂ ^ 2 + (x₂ - semicircleRightEndpoint2D x₁ t₁ x₂ t₂) ^ 2 =
      2 * r * (semicircleRightEndpoint2D x₁ t₁ x₂ t₂ - x₂) := by
    rw [semicircleRightEndpoint2D_def]; linear_combination h2
  rw [hcL, hcU]
  by_cases hlt : x₁ < x₂
  · simp only [harnackExtremalPointLower, harnackExtremalPointUpper, hlt, ↓reduceIte]
    rw [cauchyPoissonHeatKernel_real_of_pos ht₂, cauchyPoissonHeatKernel_real_of_pos ht₁,
      cauchyPoissonHeatKernel_real_of_pos ht₂, cauchyPoissonHeatKernel_real_of_pos ht₁,
      hchordL1, hchordL2, hchordU1, hchordU2, hnegU1, hnegU2]
    refine ⟨?_, ?_⟩
    · field_simp [ht₁.ne', ht₂.ne', Real.pi_ne_zero, hr_ne, hl1.ne', hl2.ne']
    · field_simp [ht₁.ne', ht₂.ne', Real.pi_ne_zero, hr_ne, hu1.ne', hu2.ne', hu2'']
  · simp only [harnackExtremalPointLower, harnackExtremalPointUpper, hlt, ↓reduceIte]
    rw [cauchyPoissonHeatKernel_real_of_pos ht₂, cauchyPoissonHeatKernel_real_of_pos ht₁,
      cauchyPoissonHeatKernel_real_of_pos ht₂, cauchyPoissonHeatKernel_real_of_pos ht₁,
      hchordL1, hchordL2, hchordU1, hchordU2, hnegU1, hnegU2]
    refine ⟨?_, ?_⟩
    · field_simp [ht₁.ne', ht₂.ne', Real.pi_ne_zero, hr_ne, hu1.ne', hu2.ne', hu2'']
    · field_simp [ht₁.ne', ht₂.ne', Real.pi_ne_zero, hr_ne, hl1.ne', hl2.ne']

/-- **Pointwise Cauchy–Poisson kernel sandwich across all boundary points $y \in \mathbb{R}$**:
For all $t_1, t_2 > 0$, $x_1 \neq x_2$, and $y \in \mathbb{R}$,
$$\frac{k(x_2 - x_*, t_2)}{k(x_1 - x_*, t_1)} \le \frac{k(x_2 - y, t_2)}{k(x_1 - y, t_1)} \le
  \frac{k(x_2 - x^*, t_2)}{k(x_1 - x^*, t_1)}.$$ -/
theorem cauchyPoissonHeatKernel_ratio_sandwich {x₁ t₁ x₂ t₂ : ℝ}
    (ht₁ : 0 < t₁) (ht₂ : 0 < t₂) (hx : x₁ ≠ x₂) (y : ℝ) :
    let xLow := harnackExtremalPointLower x₁ t₁ x₂ t₂
    let xHigh := harnackExtremalPointUpper x₁ t₁ x₂ t₂
    cauchyPoissonHeatKernel t₂ (x₂ - xLow) / cauchyPoissonHeatKernel t₁ (x₁ - xLow) ≤
        cauchyPoissonHeatKernel t₂ (x₂ - y) / cauchyPoissonHeatKernel t₁ (x₁ - y) ∧
      cauchyPoissonHeatKernel t₂ (x₂ - y) / cauchyPoissonHeatKernel t₁ (x₁ - y) ≤
        cauchyPoissonHeatKernel t₂ (x₂ - xHigh) / cauchyPoissonHeatKernel t₁ (x₁ - xHigh) := by
  obtain ⟨⟨hl1, hl2⟩, ⟨hu1, hu2⟩⟩ := sub_extremal_signs ht₁ ht₂ hx
  have h1 := mem_semicircle2D_left x₁ t₁ x₂ t₂
  have h2 := mem_semicircle2D_right (t₁ := t₁) (t₂ := t₂) hx
  set α := semicircleCenter2D x₁ t₁ x₂ t₂
  set r := semicircleRadius2D x₁ t₁ x₂ t₂
  have hr_pos := semicircleRadius2D_pos (x₁ := x₁) (x₂ := x₂) (t₂ := t₂) ht₁
  have hr_ne : r ≠ 0 := hr_pos.ne'
  have hnegU1 : semicircleRightEndpoint2D x₁ t₁ x₂ t₂ - x₁ =
      -(x₁ - semicircleRightEndpoint2D x₁ t₁ x₂ t₂) := by ring
  have hnegU2 : semicircleRightEndpoint2D x₁ t₁ x₂ t₂ - x₂ =
      -(x₂ - semicircleRightEndpoint2D x₁ t₁ x₂ t₂) := by ring
  have hquadL : ∀ z : ℝ,
      (x₂ - semicircleLeftEndpoint2D x₁ t₁ x₂ t₂) * (t₁ ^ 2 + (x₁ - z) ^ 2) -
        (x₁ - semicircleLeftEndpoint2D x₁ t₁ x₂ t₂) * (t₂ ^ 2 + (x₂ - z) ^ 2) =
      (x₂ - x₁) * (z - semicircleLeftEndpoint2D x₁ t₁ x₂ t₂) ^ 2 := by
    intro z
    rw [semicircleLeftEndpoint2D_def]
    have ht1_eq : t₁ ^ 2 = r ^ 2 - (x₁ - α) ^ 2 := by linarith
    have ht2_eq : t₂ ^ 2 = r ^ 2 - (x₂ - α) ^ 2 := by linarith
    rw [ht1_eq, ht2_eq]
    ring
  have hquadU : ∀ z : ℝ,
      (x₁ - semicircleRightEndpoint2D x₁ t₁ x₂ t₂) * (t₂ ^ 2 + (x₂ - z) ^ 2) -
        (x₂ - semicircleRightEndpoint2D x₁ t₁ x₂ t₂) * (t₁ ^ 2 + (x₁ - z) ^ 2) =
      (x₁ - x₂) * (z - semicircleRightEndpoint2D x₁ t₁ x₂ t₂) ^ 2 := by
    intro z
    rw [semicircleRightEndpoint2D_def]
    have ht1_eq : t₁ ^ 2 = r ^ 2 - (x₁ - α) ^ 2 := by linarith
    have ht2_eq : t₂ ^ 2 = r ^ 2 - (x₂ - α) ^ 2 := by linarith
    rw [ht1_eq, ht2_eq]
    ring
  have hchordL1 : t₁ ^ 2 + (x₁ - semicircleLeftEndpoint2D x₁ t₁ x₂ t₂) ^ 2 =
      2 * r * (x₁ - semicircleLeftEndpoint2D x₁ t₁ x₂ t₂) := by
    rw [semicircleLeftEndpoint2D_def]; linear_combination h1
  have hchordL2 : t₂ ^ 2 + (x₂ - semicircleLeftEndpoint2D x₁ t₁ x₂ t₂) ^ 2 =
      2 * r * (x₂ - semicircleLeftEndpoint2D x₁ t₁ x₂ t₂) := by
    rw [semicircleLeftEndpoint2D_def]; linear_combination h2
  have hchordU1 : t₁ ^ 2 + (x₁ - semicircleRightEndpoint2D x₁ t₁ x₂ t₂) ^ 2 =
      2 * r * (semicircleRightEndpoint2D x₁ t₁ x₂ t₂ - x₁) := by
    rw [semicircleRightEndpoint2D_def]; linear_combination h1
  have hchordU2 : t₂ ^ 2 + (x₂ - semicircleRightEndpoint2D x₁ t₁ x₂ t₂) ^ 2 =
      2 * r * (semicircleRightEndpoint2D x₁ t₁ x₂ t₂ - x₂) := by
    rw [semicircleRightEndpoint2D_def]; linear_combination h2
  intro xLow xHigh
  by_cases hlt : x₁ < x₂
  · have hxLow_eq : xLow = semicircleLeftEndpoint2D x₁ t₁ x₂ t₂ := by
      dsimp [xLow, harnackExtremalPointLower]; simp only [hlt, ↓reduceIte]
    have hxHigh_eq : xHigh = semicircleRightEndpoint2D x₁ t₁ x₂ t₂ := by
      dsimp [xHigh, harnackExtremalPointUpper]; simp only [hlt, ↓reduceIte]
    rw [hxLow_eq, hxHigh_eq]
    refine ⟨?_, ?_⟩
    · rw [cauchyPoissonHeatKernel_real_of_pos ht₂, cauchyPoissonHeatKernel_real_of_pos ht₁,
        cauchyPoissonHeatKernel_real_of_pos ht₂, cauchyPoissonHeatKernel_real_of_pos ht₁,
        hchordL1, hchordL2]
      have hsimpL :
          t₂ / (Real.pi * (2 * r * (x₂ - semicircleLeftEndpoint2D x₁ t₁ x₂ t₂))) /
            (t₁ / (Real.pi * (2 * r * (x₁ - semicircleLeftEndpoint2D x₁ t₁ x₂ t₂)))) =
          (t₂ / t₁) * ((x₁ - semicircleLeftEndpoint2D x₁ t₁ x₂ t₂) /
            (x₂ - semicircleLeftEndpoint2D x₁ t₁ x₂ t₂)) := by
        field_simp [ht₁.ne', ht₂.ne', Real.pi_ne_zero, hr_ne, hl1.ne', hl2.ne']
      have hsimpY :
          t₂ / (Real.pi * (t₂ ^ 2 + (x₂ - y) ^ 2)) /
            (t₁ / (Real.pi * (t₁ ^ 2 + (x₁ - y) ^ 2))) =
          (t₂ / t₁) * ((t₁ ^ 2 + (x₁ - y) ^ 2) / (t₂ ^ 2 + (x₂ - y) ^ 2)) := by
        have hdenA : t₂ ^ 2 + (x₂ - y) ^ 2 ≠ 0 := by positivity
        have hdenB : t₁ ^ 2 + (x₁ - y) ^ 2 ≠ 0 := by positivity
        field_simp [ht₁.ne', ht₂.ne', Real.pi_ne_zero, hdenA, hdenB]
      rw [hsimpL, hsimpY]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      rw [div_le_div_iff₀ hl2 (by positivity)]
      have hnonneg : 0 ≤ (x₂ - x₁) * (y - semicircleLeftEndpoint2D x₁ t₁ x₂ t₂) ^ 2 :=
        mul_nonneg (sub_pos.mpr hlt).le (sq_nonneg _)
      linarith [hquadL y]
    · rw [cauchyPoissonHeatKernel_real_of_pos ht₂, cauchyPoissonHeatKernel_real_of_pos ht₁,
        cauchyPoissonHeatKernel_real_of_pos ht₂, cauchyPoissonHeatKernel_real_of_pos ht₁,
        hchordU1, hchordU2, hnegU1, hnegU2]
      have hsimpU :
          t₂ / (Real.pi * (2 * r * -(x₂ - semicircleRightEndpoint2D x₁ t₁ x₂ t₂))) /
            (t₁ / (Real.pi * (2 * r * -(x₁ - semicircleRightEndpoint2D x₁ t₁ x₂ t₂)))) =
          (t₂ / t₁) * ((x₁ - semicircleRightEndpoint2D x₁ t₁ x₂ t₂) /
            (x₂ - semicircleRightEndpoint2D x₁ t₁ x₂ t₂)) := by
        field_simp [ht₁.ne', ht₂.ne', Real.pi_ne_zero, hr_ne, hu1.ne', hu2.ne']
      have hsimpY :
          t₂ / (Real.pi * (t₂ ^ 2 + (x₂ - y) ^ 2)) /
            (t₁ / (Real.pi * (t₁ ^ 2 + (x₁ - y) ^ 2))) =
          (t₂ / t₁) * ((t₁ ^ 2 + (x₁ - y) ^ 2) / (t₂ ^ 2 + (x₂ - y) ^ 2)) := by
        have hdenA : t₂ ^ 2 + (x₂ - y) ^ 2 ≠ 0 := by positivity
        have hdenB : t₁ ^ 2 + (x₁ - y) ^ 2 ≠ 0 := by positivity
        field_simp [ht₁.ne', ht₂.ne', Real.pi_ne_zero, hdenA, hdenB]
      rw [hsimpU, hsimpY]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      have hdiff_le : (x₁ - semicircleRightEndpoint2D x₁ t₁ x₂ t₂) * (t₂ ^ 2 + (x₂ - y) ^ 2) ≤
          (x₂ - semicircleRightEndpoint2D x₁ t₁ x₂ t₂) * (t₁ ^ 2 + (x₁ - y) ^ 2) := by
        have hle0 : (x₁ - x₂) * (y - semicircleRightEndpoint2D x₁ t₁ x₂ t₂) ^ 2 ≤ 0 :=
          mul_nonpos_of_nonpos_of_nonneg (sub_neg.mpr hlt).le (sq_nonneg _)
        linarith [hquadU y]
      have h2_pos : 0 < -(x₂ - semicircleRightEndpoint2D x₁ t₁ x₂ t₂) := by linarith
      have h_eq1 : (x₁ - semicircleRightEndpoint2D x₁ t₁ x₂ t₂) /
          (x₂ - semicircleRightEndpoint2D x₁ t₁ x₂ t₂) =
          (-(x₁ - semicircleRightEndpoint2D x₁ t₁ x₂ t₂)) /
            (-(x₂ - semicircleRightEndpoint2D x₁ t₁ x₂ t₂)) := by
        rw [neg_div_neg_eq]
      rw [h_eq1, div_le_div_iff₀ (by positivity) h2_pos]
      linarith
  · have hgt : x₂ < x₁ := lt_of_le_of_ne (not_lt.mp hlt) hx.symm
    have hxLow_eq : xLow = semicircleRightEndpoint2D x₁ t₁ x₂ t₂ := by
      dsimp [xLow, harnackExtremalPointLower]; simp only [hlt, ↓reduceIte]
    have hxHigh_eq : xHigh = semicircleLeftEndpoint2D x₁ t₁ x₂ t₂ := by
      dsimp [xHigh, harnackExtremalPointUpper]; simp only [hlt, ↓reduceIte]
    rw [hxLow_eq, hxHigh_eq]
    refine ⟨?_, ?_⟩
    · rw [cauchyPoissonHeatKernel_real_of_pos ht₂, cauchyPoissonHeatKernel_real_of_pos ht₁,
        cauchyPoissonHeatKernel_real_of_pos ht₂, cauchyPoissonHeatKernel_real_of_pos ht₁,
        hchordU1, hchordU2, hnegU1, hnegU2]
      have hsimpU :
          t₂ / (Real.pi * (2 * r * -(x₂ - semicircleRightEndpoint2D x₁ t₁ x₂ t₂))) /
            (t₁ / (Real.pi * (2 * r * -(x₁ - semicircleRightEndpoint2D x₁ t₁ x₂ t₂)))) =
          (t₂ / t₁) * ((-(x₁ - semicircleRightEndpoint2D x₁ t₁ x₂ t₂)) /
            (-(x₂ - semicircleRightEndpoint2D x₁ t₁ x₂ t₂))) := by
        field_simp [ht₁.ne', ht₂.ne', Real.pi_ne_zero, hr_ne, hu1.ne', hu2.ne']
      have hsimpY :
          t₂ / (Real.pi * (t₂ ^ 2 + (x₂ - y) ^ 2)) /
            (t₁ / (Real.pi * (t₁ ^ 2 + (x₁ - y) ^ 2))) =
          (t₂ / t₁) * ((t₁ ^ 2 + (x₁ - y) ^ 2) / (t₂ ^ 2 + (x₂ - y) ^ 2)) := by
        have hdenA : t₂ ^ 2 + (x₂ - y) ^ 2 ≠ 0 := by positivity
        have hdenB : t₁ ^ 2 + (x₁ - y) ^ 2 ≠ 0 := by positivity
        field_simp [ht₁.ne', ht₂.ne', Real.pi_ne_zero, hdenA, hdenB]
      rw [hsimpU, hsimpY]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      rw [div_le_div_iff₀ (by linarith) (by positivity)]
      have hge0 : 0 ≤ (x₁ - x₂) * (y - semicircleRightEndpoint2D x₁ t₁ x₂ t₂) ^ 2 :=
        mul_nonneg (sub_pos.mpr hgt).le (sq_nonneg _)
      linarith [hquadU y]
    · rw [cauchyPoissonHeatKernel_real_of_pos ht₂, cauchyPoissonHeatKernel_real_of_pos ht₁,
        cauchyPoissonHeatKernel_real_of_pos ht₂, cauchyPoissonHeatKernel_real_of_pos ht₁,
        hchordL1, hchordL2]
      have hsimpL :
          t₂ / (Real.pi * (2 * r * (x₂ - semicircleLeftEndpoint2D x₁ t₁ x₂ t₂))) /
            (t₁ / (Real.pi * (2 * r * (x₁ - semicircleLeftEndpoint2D x₁ t₁ x₂ t₂)))) =
          (t₂ / t₁) * ((x₁ - semicircleLeftEndpoint2D x₁ t₁ x₂ t₂) /
            (x₂ - semicircleLeftEndpoint2D x₁ t₁ x₂ t₂)) := by
        field_simp [ht₁.ne', ht₂.ne', Real.pi_ne_zero, hr_ne, hl1.ne', hl2.ne']
      have hsimpY :
          t₂ / (Real.pi * (t₂ ^ 2 + (x₂ - y) ^ 2)) /
            (t₁ / (Real.pi * (t₁ ^ 2 + (x₁ - y) ^ 2))) =
          (t₂ / t₁) * ((t₁ ^ 2 + (x₁ - y) ^ 2) / (t₂ ^ 2 + (x₂ - y) ^ 2)) := by
        have hdenA : t₂ ^ 2 + (x₂ - y) ^ 2 ≠ 0 := by positivity
        have hdenB : t₁ ^ 2 + (x₁ - y) ^ 2 ≠ 0 := by positivity
        field_simp [ht₁.ne', ht₂.ne', Real.pi_ne_zero, hdenA, hdenB]
      rw [hsimpL, hsimpY]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      rw [div_le_div_iff₀ (by positivity) hl2]
      have hle0 : (x₂ - x₁) * (y - semicircleLeftEndpoint2D x₁ t₁ x₂ t₂) ^ 2 ≤ 0 :=
        mul_nonpos_of_nonpos_of_nonneg (sub_neg.mpr hgt).le (sq_nonneg _)
      linarith [hquadL y]

/-- The sharp double-sided one-dimensional fractional Harnack inequality `(1.3)`–`(1.4)`
comparing $u(x_2, t_2) / u(x_1, t_1)$ with both the algebraic bounds
$(t_2 / t_1) C_*, (t_2 / t_1) C^*$ and the extremal Cauchy–Poisson kernel ratios at
$x_*, x^*$. -/
abbrev SharpHarnackSandwich1D (u : ℝ → ℝ → ℝ) (x₁ t₁ x₂ t₂ : ℝ) : Prop :=
  (t₂ / t₁) * harnackCStarLower x₁ t₁ x₂ t₂ ≤ u x₂ t₂ / u x₁ t₁ ∧
    u x₂ t₂ / u x₁ t₁ ≤ (t₂ / t₁) * harnackCStarUpper x₁ t₁ x₂ t₂ ∧
    cauchyPoissonHeatKernel t₂ (x₂ - harnackExtremalPointLower x₁ t₁ x₂ t₂) /
        cauchyPoissonHeatKernel t₁ (x₁ - harnackExtremalPointLower x₁ t₁ x₂ t₂) ≤
      u x₂ t₂ / u x₁ t₁ ∧
    u x₂ t₂ / u x₁ t₁ ≤
      cauchyPoissonHeatKernel t₂ (x₂ - harnackExtremalPointUpper x₁ t₁ x₂ t₂) /
        cauchyPoissonHeatKernel t₁ (x₁ - harnackExtremalPointUpper x₁ t₁ x₂ t₂)

/-- Definitional unfolding of `SharpHarnackSandwich1D`. -/
theorem sharpHarnackSandwich1D_def (u : ℝ → ℝ → ℝ) (x₁ t₁ x₂ t₂ : ℝ) :
    SharpHarnackSandwich1D u x₁ t₁ x₂ t₂ =
      ((t₂ / t₁) * harnackCStarLower x₁ t₁ x₂ t₂ ≤ u x₂ t₂ / u x₁ t₁ ∧
        u x₂ t₂ / u x₁ t₁ ≤ (t₂ / t₁) * harnackCStarUpper x₁ t₁ x₂ t₂ ∧
        cauchyPoissonHeatKernel t₂ (x₂ - harnackExtremalPointLower x₁ t₁ x₂ t₂) /
            cauchyPoissonHeatKernel t₁ (x₁ - harnackExtremalPointLower x₁ t₁ x₂ t₂) ≤
          u x₂ t₂ / u x₁ t₁ ∧
        u x₂ t₂ / u x₁ t₁ ≤
          cauchyPoissonHeatKernel t₂ (x₂ - harnackExtremalPointUpper x₁ t₁ x₂ t₂) /
            cauchyPoissonHeatKernel t₁ (x₁ - harnackExtremalPointUpper x₁ t₁ x₂ t₂)) := rfl

/-- Equivalence form of `SharpHarnackSandwich1D`. -/
@[simp]
theorem sharpHarnackSandwich1D_iff (u : ℝ → ℝ → ℝ) (x₁ t₁ x₂ t₂ : ℝ) :
    SharpHarnackSandwich1D u x₁ t₁ x₂ t₂ ↔
      ((t₂ / t₁) * harnackCStarLower x₁ t₁ x₂ t₂ ≤ u x₂ t₂ / u x₁ t₁ ∧
        u x₂ t₂ / u x₁ t₁ ≤ (t₂ / t₁) * harnackCStarUpper x₁ t₁ x₂ t₂ ∧
        cauchyPoissonHeatKernel t₂ (x₂ - harnackExtremalPointLower x₁ t₁ x₂ t₂) /
            cauchyPoissonHeatKernel t₁ (x₁ - harnackExtremalPointLower x₁ t₁ x₂ t₂) ≤
          u x₂ t₂ / u x₁ t₁ ∧
        u x₂ t₂ / u x₁ t₁ ≤
          cauchyPoissonHeatKernel t₂ (x₂ - harnackExtremalPointUpper x₁ t₁ x₂ t₂) /
            cauchyPoissonHeatKernel t₁ (x₁ - harnackExtremalPointUpper x₁ t₁ x₂ t₂)) :=
  Iff.rfl

/-- **Sharp double-sided Harnack inequality for Poisson–Radon integrals (`(1.3)` and `(1.4)`)**:
For any nonzero Borel measure $\mu$ on $\mathbb{R}$ with finite $(1 + y^2)^{-1}$ moment,
any $t_1, t_2 > 0$, and any $x_1 \neq x_2$,
$$\left(\frac{t_2}{t_1}\right) C_*
  = \frac{k(x_2 - x_*, t_2)}{k(x_1 - x_*, t_1)}
  \le \frac{P_\mu(x_2, t_2)}{P_\mu(x_1, t_1)}
  \le \frac{k(x_2 - x^*, t_2)}{k(x_1 - x^*, t_1)}
  = \left(\frac{t_2}{t_1}\right) C^*.$$ -/
theorem poissonMeasureIntegral_sharp_harnack {μ : Measure ℝ}
    (hμ_ne : μ ≠ 0) (hμ_int : Integrable (fun y : ℝ ↦ (1 + y ^ 2)⁻¹) μ)
    {t₁ t₂ : ℝ} (ht₁ : 0 < t₁) (ht₂ : 0 < t₂) {x₁ x₂ : ℝ} (hx : x₁ ≠ x₂) :
    SharpHarnackSandwich1D (fun x t ↦ poissonMeasureIntegral μ t x) x₁ t₁ x₂ t₂ := by
  let xLow := harnackExtremalPointLower x₁ t₁ x₂ t₂
  let xHigh := harnackExtremalPointUpper x₁ t₁ x₂ t₂
  obtain ⟨hlow_eq, hhigh_eq⟩ := harnackCStar_eq_kernel_ratios ht₁ ht₂ hx
  have hP1 : 0 < poissonMeasureIntegral μ t₁ x₁ := poissonMeasureIntegral_pos hμ_ne hμ_int ht₁ x₁
  have hint1 : Integrable (fun y : ℝ ↦ cauchyPoissonHeatKernel t₁ (x₁ - y)) μ :=
    integrable_cauchyPoissonHeatKernel_sub hμ_int ht₁ x₁
  have hint2 : Integrable (fun y : ℝ ↦ cauchyPoissonHeatKernel t₂ (x₂ - y)) μ :=
    integrable_cauchyPoissonHeatKernel_sub hμ_int ht₂ x₂
  set cL := cauchyPoissonHeatKernel t₂ (x₂ - xLow) / cauchyPoissonHeatKernel t₁ (x₁ - xLow)
  set cU := cauchyPoissonHeatKernel t₂ (x₂ - xHigh) / cauchyPoissonHeatKernel t₁ (x₁ - xHigh)
  have hpt_lo : ∀ y : ℝ, cL * cauchyPoissonHeatKernel t₁ (x₁ - y) ≤
      cauchyPoissonHeatKernel t₂ (x₂ - y) := by
    intro y
    have hk1 : 0 < cauchyPoissonHeatKernel t₁ (x₁ - y) := cauchyPoissonHeatKernel_pos ht₁ (x₁ - y)
    exact (le_div_iff₀ hk1).mp (cauchyPoissonHeatKernel_ratio_sandwich ht₁ ht₂ hx y).1
  have hpt_hi : ∀ y : ℝ, cauchyPoissonHeatKernel t₂ (x₂ - y) ≤
      cU * cauchyPoissonHeatKernel t₁ (x₁ - y) := by
    intro y
    have hk1 : 0 < cauchyPoissonHeatKernel t₁ (x₁ - y) := cauchyPoissonHeatKernel_pos ht₁ (x₁ - y)
    exact (div_le_iff₀ hk1).mp (cauchyPoissonHeatKernel_ratio_sandwich ht₁ ht₂ hx y).2
  have hlo_int : cL * poissonMeasureIntegral μ t₁ x₁ ≤ poissonMeasureIntegral μ t₂ x₂ := by
    rw [poissonMeasureIntegral_def, poissonMeasureIntegral_def, ← integral_const_mul]
    exact integral_mono (hint1.const_mul cL) hint2 hpt_lo
  have hhi_int : poissonMeasureIntegral μ t₂ x₂ ≤ cU * poissonMeasureIntegral μ t₁ x₁ := by
    rw [poissonMeasureIntegral_def, poissonMeasureIntegral_def, ← integral_const_mul]
    exact integral_mono hint2 (hint1.const_mul cU) hpt_hi
  have hlo_div : cL ≤ poissonMeasureIntegral μ t₂ x₂ / poissonMeasureIntegral μ t₁ x₁ :=
    (le_div_iff₀ hP1).mpr hlo_int
  have hhi_div : poissonMeasureIntegral μ t₂ x₂ / poissonMeasureIntegral μ t₁ x₁ ≤ cU :=
    (div_le_iff₀ hP1).mpr hhi_int
  exact ⟨hlow_eq ▸ hlo_div, hhigh_eq ▸ hhi_div, hlo_div, hhi_div⟩

/-- **Theorem 1.3 (`(1.3)`–`(1.4)`) for positive classical solutions with Poisson–Radon
representation on $S_T = \mathbb{R} \times (0, T)$**:
If $u$ is a positive classical solution of $\partial_t u + (-\Delta)^{1/2} u = 0$ on $S_T$
represented by a Borel measure $\mu$ (`IsPoissonMeasureRep u T μ`), then for all
$0 < t_1, t_2 < T$ and $x_1 \neq x_2$, $u(x_2, t_2) / u(x_1, t_1)$ satisfies the sharp
double-sided Harnack inequality `(1.3)`–`(1.4)`. -/
theorem isFracHeatHalfSolutionOn_sharp_harnack_of_isPoissonMeasureRep
    {u : ℝ → ℝ → ℝ} {T : ℝ} {μ : Measure ℝ}
    (hrep : IsPoissonMeasureRep u T μ) (hpos : ∀ x : ℝ, ∀ t ∈ Set.Ioo 0 T, 0 < u x t)
    {t₁ t₂ : ℝ} (ht₁ : t₁ ∈ Set.Ioo 0 T) (ht₂ : t₂ ∈ Set.Ioo 0 T)
    {x₁ x₂ : ℝ} (hx : x₁ ≠ x₂) :
    SharpHarnackSandwich1D u x₁ t₁ x₂ t₂ := by
  have hμ_ne : μ ≠ 0 := by
    intro h0
    have hu1 := hpos x₁ t₁ ht₁
    rw [hrep.2.2 x₁ t₁ ht₁, h0, poissonMeasureIntegral_zero] at hu1
    exact lt_irrefl 0 hu1
  have hmain := poissonMeasureIntegral_sharp_harnack hμ_ne hrep.2.1 ht₁.1 ht₂.1 hx
  rw [sharpHarnackSandwich1D_iff] at hmain ⊢
  rw [← hrep.2.2 x₁ t₁ ht₁, ← hrep.2.2 x₂ t₂ ht₂] at hmain
  exact hmain

/-- **Theorem 1.3 (`(1.3)`–`(1.4)`) for every positive classical solution on
$S_T = \mathbb{R} \times (0, T)$**:
If $u$ is any positive classical solution of $\partial_t u + (-\Delta)^{1/2} u = 0$ on $S_T$
(`IsClassicalFracHeatSolution1D u T`), then for all $0 < t_1, t_2 < T$ and $x_1 \neq x_2$,
$u(x_2, t_2) / u(x_1, t_1)$ satisfies the sharp double-sided Harnack inequality `(1.3)`–`(1.4)`
without requiring an a priori Poisson–Radon measure representation. -/
theorem isClassicalFracHeatSolution1D_sharp_harnack {u : ℝ → ℝ → ℝ} {T : ℝ}
    (hu : IsClassicalFracHeatSolution1D u T)
    (hpos : ∀ x : ℝ, ∀ t ∈ Set.Ioo 0 T, 0 < u x t)
    {t₁ t₂ : ℝ} (ht₁ : t₁ ∈ Set.Ioo 0 T) (ht₂ : t₂ ∈ Set.Ioo 0 T)
    {x₁ x₂ : ℝ} (hx : x₁ ≠ x₂) :
    let xLow := harnackExtremalPointLower x₁ t₁ x₂ t₂
    let xHigh := harnackExtremalPointUpper x₁ t₁ x₂ t₂
    (t₂ / t₁) * harnackCStarLower x₁ t₁ x₂ t₂ ≤ u x₂ t₂ / u x₁ t₁ ∧
      u x₂ t₂ / u x₁ t₁ ≤ (t₂ / t₁) * harnackCStarUpper x₁ t₁ x₂ t₂ ∧
      cauchyPoissonHeatKernel t₂ (x₂ - xLow) / cauchyPoissonHeatKernel t₁ (x₁ - xLow) ≤
        u x₂ t₂ / u x₁ t₁ ∧
      u x₂ t₂ / u x₁ t₁ ≤
        cauchyPoissonHeatKernel t₂ (x₂ - xHigh) / cauchyPoissonHeatKernel t₁ (x₁ - xHigh) := by
  intro xLow xHigh
  obtain ⟨hlow_eq, hhigh_eq⟩ := harnackCStar_eq_kernel_ratios ht₁.1 ht₂.1 hx
  have htau_bound : ∀ τ ∈ Set.Ioo 0 (min t₁ t₂),
      ((t₂ - τ) / (t₁ - τ)) * harnackCStarLower x₁ (t₁ - τ) x₂ (t₂ - τ) ≤
          u x₂ t₂ / u x₁ t₁ ∧
        u x₂ t₂ / u x₁ t₁ ≤
          ((t₂ - τ) / (t₁ - τ)) * harnackCStarUpper x₁ (t₁ - τ) x₂ (t₂ - τ) := by
    intro τ hτ
    obtain ⟨hτ1, hτ2⟩ := lt_min_iff.mp hτ.2
    let s₁ : ℝ := t₁ - τ
    let s₂ : ℝ := t₂ - τ
    have hs₁ : 0 < s₁ := sub_pos.mpr hτ1
    have hs₂ : 0 < s₂ := sub_pos.mpr hτ2
    have hv : IsStrongFracHeatSolution1D u τ T := hu.isStrongFracHeatSolution1D hτ.1
    have hv_nn : ∀ z : ℝ, ∀ r ∈ Set.Ico τ T, 0 ≤ u z r := fun z r hr ↦
      (hpos z r ⟨lt_of_lt_of_le hτ.1 hr.1, hr.2⟩).le
    have hu1_eq : u x₁ t₁ = ∫ z, cauchyHeatKernel1D (x₁ - z) s₁ * u z τ :=
      eq_integral_cauchyHeatKernel1D_of_isStrongFracHeatSolution1D hv hv_nn x₁ ⟨hτ1, ht₁.2⟩
    have hu2_eq : u x₂ t₂ = ∫ z, cauchyHeatKernel1D (x₂ - z) s₂ * u z τ :=
      eq_integral_cauchyHeatKernel1D_of_isStrongFracHeatSolution1D hv hv_nn x₂ ⟨hτ2, ht₂.2⟩
    have hu1_int : Integrable (fun z ↦ cauchyHeatKernel1D (x₁ - z) s₁ * u z τ) volume :=
      integrable_cauchyHeatKernel1D_mul_of_isStrongFracHeatSolution1D hv hv_nn le_rfl hτ1
        ht₁.2 x₁
    have hu2_int : Integrable (fun z ↦ cauchyHeatKernel1D (x₂ - z) s₂ * u z τ) volume :=
      integrable_cauchyHeatKernel1D_mul_of_isStrongFracHeatSolution1D hv hv_nn le_rfl hτ2
        ht₂.2 x₂
    obtain ⟨hlow_τ, hhigh_τ⟩ := harnackCStar_eq_kernel_ratios (x₁ := x₁) (x₂ := x₂) hs₁ hs₂ hx
    let cL : ℝ := (s₂ / s₁) * harnackCStarLower x₁ s₁ x₂ s₂
    let cU : ℝ := (s₂ / s₁) * harnackCStarUpper x₁ s₁ x₂ s₂
    have hpt_lo : ∀ z : ℝ,
        cL * cauchyHeatKernel1D (x₁ - z) s₁ ≤ cauchyHeatKernel1D (x₂ - z) s₂ := by
      intro z
      rw [← cauchyPoissonHeatKernel_real_eq_cauchyHeatKernel1D hs₁.le (x₁ - z),
        ← cauchyPoissonHeatKernel_real_eq_cauchyHeatKernel1D hs₂.le (x₂ - z)]
      have hk1 : 0 < cauchyPoissonHeatKernel s₁ (x₁ - z) :=
        cauchyPoissonHeatKernel_pos hs₁ (x₁ - z)
      have hs := (cauchyPoissonHeatKernel_ratio_sandwich hs₁ hs₂ hx z).1
      rw [← hlow_τ] at hs
      exact (le_div_iff₀ hk1).mp hs
    have hpt_hi : ∀ z : ℝ,
        cauchyHeatKernel1D (x₂ - z) s₂ ≤ cU * cauchyHeatKernel1D (x₁ - z) s₁ := by
      intro z
      rw [← cauchyPoissonHeatKernel_real_eq_cauchyHeatKernel1D hs₁.le (x₁ - z),
        ← cauchyPoissonHeatKernel_real_eq_cauchyHeatKernel1D hs₂.le (x₂ - z)]
      have hk1 : 0 < cauchyPoissonHeatKernel s₁ (x₁ - z) :=
        cauchyPoissonHeatKernel_pos hs₁ (x₁ - z)
      have hs := (cauchyPoissonHeatKernel_ratio_sandwich hs₁ hs₂ hx z).2
      rw [← hhigh_τ] at hs
      exact (div_le_iff₀ hk1).mp hs
    have hτT : τ ∈ Set.Ico τ T := ⟨le_rfl, hτ1.trans ht₁.2⟩
    have hlo_int : cL * u x₁ t₁ ≤ u x₂ t₂ := by
      rw [hu1_eq, hu2_eq, ← integral_const_mul]
      refine integral_mono (hu1_int.const_mul cL) hu2_int fun z ↦ ?_
      simpa [mul_assoc] using mul_le_mul_of_nonneg_right (hpt_lo z) (hv_nn z τ hτT)
    have hhi_int : u x₂ t₂ ≤ cU * u x₁ t₁ := by
      rw [hu1_eq, hu2_eq, ← integral_const_mul]
      refine integral_mono hu2_int (hu1_int.const_mul cU) fun z ↦ ?_
      simpa [mul_assoc] using mul_le_mul_of_nonneg_right (hpt_hi z) (hv_nn z τ hτT)
    have hu1_pos : 0 < u x₁ t₁ := hpos x₁ t₁ ht₁
    exact ⟨(le_div_iff₀ hu1_pos).mpr hlo_int, (div_le_iff₀ hu1_pos).mpr hhi_int⟩
  have hdx_ne : x₂ - x₁ ≠ 0 := sub_ne_zero.mpr hx.symm
  have hkappa0_pos : 0 < harnackKappa0 x₁ t₁ x₂ t₂ := by
    unfold harnackKappa0
    positivity
  have hkappa_cont : Continuous (fun τ : ℝ ↦ harnackKappa0 x₁ (t₁ - τ) x₂ (t₂ - τ)) := by
    unfold harnackKappa0
    fun_prop
  have hsqrt_cont : Continuous (fun τ : ℝ ↦
      Real.sqrt (harnackKappa0 x₁ (t₁ - τ) x₂ (t₂ - τ))) := hkappa_cont.sqrt
  let denL : ℝ → ℝ := fun τ ↦
    Real.sqrt (harnackKappa0 x₁ (t₁ - τ) x₂ (t₂ - τ)) -
      ((t₂ - τ) - (t₁ - τ)) * ((t₂ - τ) + (t₁ - τ)) + (x₂ - x₁) ^ 2
  let denU : ℝ → ℝ := fun τ ↦
    Real.sqrt (harnackKappa0 x₁ (t₁ - τ) x₂ (t₂ - τ)) +
      ((t₂ - τ) - (t₁ - τ)) * ((t₂ - τ) + (t₁ - τ)) - (x₂ - x₁) ^ 2
  have hprod_ne : denL 0 * denU 0 ≠ 0 := by
    have hprod_eq : denL 0 * denU 0 = 4 * t₂ ^ 2 * (x₂ - x₁) ^ 2 := by
      dsimp only [denL, denU]
      rw [sub_zero, sub_zero]
      have hsq : Real.sqrt (harnackKappa0 x₁ t₁ x₂ t₂) ^ 2 = harnackKappa0 x₁ t₁ x₂ t₂ :=
        Real.sq_sqrt hkappa0_pos.le
      calc (Real.sqrt (harnackKappa0 x₁ t₁ x₂ t₂) - (t₂ - t₁) * (t₂ + t₁) + (x₂ - x₁) ^ 2) *
            (Real.sqrt (harnackKappa0 x₁ t₁ x₂ t₂) + (t₂ - t₁) * (t₂ + t₁) - (x₂ - x₁) ^ 2)
          = Real.sqrt (harnackKappa0 x₁ t₁ x₂ t₂) ^ 2 -
              ((t₂ - t₁) * (t₂ + t₁) - (x₂ - x₁) ^ 2) ^ 2 := by ring
        _ = harnackKappa0 x₁ t₁ x₂ t₂ - ((t₂ - t₁) * (t₂ + t₁) - (x₂ - x₁) ^ 2) ^ 2 := by rw [hsq]
        _ = 4 * t₂ ^ 2 * (x₂ - x₁) ^ 2 := by unfold harnackKappa0; ring
    rw [hprod_eq]
    have ht₂_ne : t₂ ≠ 0 := ht₂.1.ne'
    positivity
  have hdenL0 : denL 0 ≠ 0 := left_ne_zero_of_mul hprod_ne
  have hdenU0 : denU 0 ≠ 0 := right_ne_zero_of_mul hprod_ne
  have hratio_cont : ContinuousAt (fun τ : ℝ ↦ (t₂ - τ) / (t₁ - τ)) 0 := by
    fun_prop (disch := simp [ht₁.1.ne'])
  have hcL_cont : ContinuousAt (fun τ : ℝ ↦ harnackCStarLower x₁ (t₁ - τ) x₂ (t₂ - τ)) 0 := by
    unfold harnackCStarLower
    fun_prop (disch := simpa [denL] using hdenL0)
  have hcU_cont : ContinuousAt (fun τ : ℝ ↦ harnackCStarUpper x₁ (t₁ - τ) x₂ (t₂ - τ)) 0 := by
    unfold harnackCStarUpper
    fun_prop (disch := simpa [denU] using hdenU0)
  have hfL_tend : Tendsto
      (fun τ : ℝ ↦ ((t₂ - τ) / (t₁ - τ)) * harnackCStarLower x₁ (t₁ - τ) x₂ (t₂ - τ))
      (𝓝[>] 0) (𝓝 ((t₂ / t₁) * harnackCStarLower x₁ t₁ x₂ t₂)) := by
    simpa using (hratio_cont.fun_mul hcL_cont).tendsto.mono_left nhdsWithin_le_nhds
  have hfU_tend : Tendsto
      (fun τ : ℝ ↦ ((t₂ - τ) / (t₁ - τ)) * harnackCStarUpper x₁ (t₁ - τ) x₂ (t₂ - τ))
      (𝓝[>] 0) (𝓝 ((t₂ / t₁) * harnackCStarUpper x₁ t₁ x₂ t₂)) := by
    simpa using (hratio_cont.fun_mul hcU_cont).tendsto.mono_left nhdsWithin_le_nhds
  have hnhds : Set.Ioo (0 : ℝ) (min t₁ t₂) ∈ 𝓝[>] 0 := Ioo_mem_nhdsGT (lt_min ht₁.1 ht₂.1)
  have h_lo : (t₂ / t₁) * harnackCStarLower x₁ t₁ x₂ t₂ ≤ u x₂ t₂ / u x₁ t₁ :=
    le_of_tendsto hfL_tend (Filter.mem_of_superset hnhds fun τ hτ ↦ (htau_bound τ hτ).1)
  have h_hi : u x₂ t₂ / u x₁ t₁ ≤ (t₂ / t₁) * harnackCStarUpper x₁ t₁ x₂ t₂ :=
    ge_of_tendsto hfU_tend (Filter.mem_of_superset hnhds fun τ hτ ↦ (htau_bound τ hτ).2)
  exact ⟨h_lo, h_hi, hlow_eq ▸ h_lo, hhigh_eq ▸ h_hi⟩

/-- **Theorem 1.3 (`(1.3)`–`(1.4)`) for every positive classical solution on
`FractionalEvolution.IsFracHeatHalfSolutionOn`**:
If $u$ is any positive classical solution of $\partial_t u + (-\Delta)^{1/2} u = 0$ on $S_T$
(`IsFracHeatHalfSolutionOn u T`), then for all $0 < t_1, t_2 < T$ and $x_1 \neq x_2$,
$u(x_2, t_2) / u(x_1, t_1)$ satisfies the sharp double-sided Harnack inequality `(1.3)`–`(1.4)`
without requiring an a priori Poisson–Radon measure representation. -/
theorem isFracHeatHalfSolutionOn_sharp_harnack {u : ℝ → ℝ → ℝ} {T : ℝ}
    (hu : IsFracHeatHalfSolutionOn u T)
    (hpos : ∀ x : ℝ, ∀ t ∈ Set.Ioo 0 T, 0 < u x t)
    {t₁ t₂ : ℝ} (ht₁ : t₁ ∈ Set.Ioo 0 T) (ht₂ : t₂ ∈ Set.Ioo 0 T)
    {x₁ x₂ : ℝ} (hx : x₁ ≠ x₂) :
    SharpHarnackSandwich1D u x₁ t₁ x₂ t₂ :=
  isClassicalFracHeatSolution1D_sharp_harnack
    (isFracHeatHalfSolutionOn_to_isClassicalFracHeatSolution1D hu fun z s hs ↦ (hpos z s hs).le)
    hpos ht₁ ht₂ hx

/-- **Sharpness of `(1.4)` on fundamental solutions**:
For $u_*(x, t) = k(x - x_*, t)$ and $u^*(x, t) = k(x - x^*, t)$, both of which are positive
classical solutions of $\partial_t u + (-\Delta)^{1/2} u = 0$ on $S_T$ for every $T > 0$,
the lower and upper bounds in `(1.4)` hold with exact equality. -/
theorem sharp_harnack_attained_on_cauchyPoissonHeatKernel
    {x₁ t₁ x₂ t₂ T : ℝ} (ht₁ : 0 < t₁) (ht₂ : 0 < t₂) (hT : 0 < T) (hx : x₁ ≠ x₂) :
    let xLow := harnackExtremalPointLower x₁ t₁ x₂ t₂
    let xHigh := harnackExtremalPointUpper x₁ t₁ x₂ t₂
    let uLow : ℝ → ℝ → ℝ := fun x t ↦ cauchyPoissonHeatKernel t (x - xLow)
    let uHigh : ℝ → ℝ → ℝ := fun x t ↦ cauchyPoissonHeatKernel t (x - xHigh)
    IsFracHeatHalfSolutionOn uLow T ∧ IsFracHeatHalfSolutionOn uHigh T ∧
      IsClassicalFracHeatSolution1D uLow T ∧ IsClassicalFracHeatSolution1D uHigh T ∧
      (∀ x : ℝ, ∀ t ∈ Set.Ioo 0 T, 0 < uLow x t) ∧
      (∀ x : ℝ, ∀ t ∈ Set.Ioo 0 T, 0 < uHigh x t) ∧
      uLow x₂ t₂ / uLow x₁ t₁ = (t₂ / t₁) * harnackCStarLower x₁ t₁ x₂ t₂ ∧
      uHigh x₂ t₂ / uHigh x₁ t₁ = (t₂ / t₁) * harnackCStarUpper x₁ t₁ x₂ t₂ := by
  intro xLow xHigh uLow uHigh
  have hsolL : IsFracHeatHalfSolutionOn uLow T := by
    simpa [uLow] using isFracHeatHalfSolutionOn_cauchyPoissonHeatKernel xLow le_rfl hT
  have hsolU : IsFracHeatHalfSolutionOn uHigh T := by
    simpa [uHigh] using isFracHeatHalfSolutionOn_cauchyPoissonHeatKernel xHigh le_rfl hT
  have hposL : ∀ x : ℝ, ∀ t ∈ Set.Ioo 0 T, 0 < uLow x t := fun x t ht ↦
    cauchyPoissonHeatKernel_pos ht.1 (x - xLow)
  have hposU : ∀ x : ℝ, ∀ t ∈ Set.Ioo 0 T, 0 < uHigh x t := fun x t ht ↦
    cauchyPoissonHeatKernel_pos ht.1 (x - xHigh)
  have hclL : IsClassicalFracHeatSolution1D uLow T :=
    isFracHeatHalfSolutionOn_to_isClassicalFracHeatSolution1D hsolL fun z s hs ↦ (hposL z s hs).le
  have hclU : IsClassicalFracHeatSolution1D uHigh T :=
    isFracHeatHalfSolutionOn_to_isClassicalFracHeatSolution1D hsolU fun z s hs ↦ (hposU z s hs).le
  obtain ⟨hcL, hcU⟩ := harnackCStar_eq_kernel_ratios ht₁ ht₂ hx
  exact ⟨hsolL, hsolU, hclL, hclU, hposL, hposU, hcL.symm, hcU.symm⟩

/-- **Counterexample to the misprinted prefactor $(t_1 / t_2)$ in `(1.3)` (line 162)**:
At $(x_1, t_1) = (0, 1)$ and $(x_2, t_2) = (1, 2)$, for the positive classical solution
$u(x, t) = k(x - x^*, t)$ on $\mathbb{R} \times (0, 3)$, we have
$u(1, 2) / u(0, 1) = (t_2 / t_1) C^* = \frac{3 + \sqrt{5}}{2} >
  \frac{3 + \sqrt{5}}{8} = (t_1 / t_2) C^*$. -/
theorem counterexample_misprinted_time_ratio_1d :
    let x₁ : ℝ := 0
    let t₁ : ℝ := 1
    let x₂ : ℝ := 1
    let t₂ : ℝ := 2
    let xHigh := harnackExtremalPointUpper x₁ t₁ x₂ t₂
    let u : ℝ → ℝ → ℝ := fun x t ↦ cauchyPoissonHeatKernel t (x - xHigh)
    IsFracHeatHalfSolutionOn u 3 ∧
      IsClassicalFracHeatSolution1D u 3 ∧
      (∀ x : ℝ, ∀ t ∈ Set.Ioo (0 : ℝ) 3, 0 < u x t) ∧
      (t₁ / t₂) * harnackCStarUpper x₁ t₁ x₂ t₂ < u x₂ t₂ / u x₁ t₁ := by
  intro x₁ t₁ x₂ t₂ xHigh u
  have hx : x₁ ≠ x₂ := by norm_num [x₁, x₂]
  have hsol : IsFracHeatHalfSolutionOn u 3 := by
    simpa [u] using
      isFracHeatHalfSolutionOn_cauchyPoissonHeatKernel xHigh le_rfl (by norm_num : (0 : ℝ) < 3)
  have hpos : ∀ x : ℝ, ∀ t ∈ Set.Ioo (0 : ℝ) 3, 0 < u x t := fun x t ht ↦
    cauchyPoissonHeatKernel_pos ht.1 (x - xHigh)
  have hcl : IsClassicalFracHeatSolution1D u 3 :=
    isFracHeatHalfSolutionOn_to_isClassicalFracHeatSolution1D hsol fun z s hs ↦ (hpos z s hs).le
  obtain ⟨_, hcU⟩ := harnackCStar_eq_kernel_ratios (by norm_num : (0 : ℝ) < t₁)
    (by norm_num : (0 : ℝ) < t₂) hx
  have hcU_pos : 0 < harnackCStarUpper x₁ t₁ x₂ t₂ := by
    have hker_pos : 0 < cauchyPoissonHeatKernel t₂ (x₂ - xHigh) /
        cauchyPoissonHeatKernel t₁ (x₁ - xHigh) :=
      div_pos (cauchyPoissonHeatKernel_pos (by norm_num) _)
        (cauchyPoissonHeatKernel_pos (by norm_num) _)
    rw [← hcU] at hker_pos
    have ht_pos : (0 : ℝ) < t₂ / t₁ := by norm_num [t₁, t₂]
    exact pos_of_mul_pos_right hker_pos ht_pos.le
  refine ⟨hsol, hcl, hpos, ?_⟩
  change (t₁ / t₂) * harnackCStarUpper x₁ t₁ x₂ t₂ <
    cauchyPoissonHeatKernel t₂ (x₂ - xHigh) / cauchyPoissonHeatKernel t₁ (x₁ - xHigh)
  rw [← hcU]
  have hlt_ratio : (t₁ / t₂ : ℝ) < t₂ / t₁ := by norm_num [t₁, t₂]
  exact mul_lt_mul_of_pos_right hlt_ratio hcU_pos

/-- **Disproof of the misprinted universal $(t_1 / t_2)$ prefactor inequality in Theorem 1.3**
for both `IsClassicalFracHeatSolution1D` and `IsFracHeatHalfSolutionOn`: even under the
non-vertical guard $x_1 \neq x_2$, the printed upper bound
$u(x_2, t_2) / u(x_1, t_1) \le (t_1 / t_2) C^*$ fails for positive classical solutions on
$\mathbb{R} \times (0, T)$. -/
theorem not_theorem1_3_misprinted_time_ratio :
    (¬ ∀ (u : ℝ → ℝ → ℝ) (T : ℝ),
        IsClassicalFracHeatSolution1D u T →
        (∀ x : ℝ, ∀ t ∈ Set.Ioo 0 T, 0 < u x t) →
        ∀ {t₁ t₂ : ℝ}, t₁ ∈ Set.Ioo 0 T → t₂ ∈ Set.Ioo 0 T →
        ∀ {x₁ x₂ : ℝ}, x₁ ≠ x₂ →
        (t₁ / t₂) * harnackCStarLower x₁ t₁ x₂ t₂ ≤ u x₂ t₂ / u x₁ t₁ ∧
          u x₂ t₂ / u x₁ t₁ ≤ (t₁ / t₂) * harnackCStarUpper x₁ t₁ x₂ t₂) ∧
    (¬ ∀ (u : ℝ → ℝ → ℝ) (T : ℝ),
        IsFracHeatHalfSolutionOn u T →
        (∀ x : ℝ, ∀ t ∈ Set.Ioo 0 T, 0 < u x t) →
        ∀ {t₁ t₂ : ℝ}, t₁ ∈ Set.Ioo 0 T → t₂ ∈ Set.Ioo 0 T →
        ∀ {x₁ x₂ : ℝ}, x₁ ≠ x₂ →
        (t₁ / t₂) * harnackCStarLower x₁ t₁ x₂ t₂ ≤ u x₂ t₂ / u x₁ t₁ ∧
          u x₂ t₂ / u x₁ t₁ ≤ (t₁ / t₂) * harnackCStarUpper x₁ t₁ x₂ t₂) := by
  obtain ⟨hsol, hcl, hpos, hlt⟩ := counterexample_misprinted_time_ratio_1d
  have ht₁ : (1 : ℝ) ∈ Set.Ioo (0 : ℝ) 3 := by norm_num
  have ht₂ : (2 : ℝ) ∈ Set.Ioo (0 : ℝ) 3 := by norm_num
  have hx : (0 : ℝ) ≠ 1 := by norm_num
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · exact not_le_of_gt hlt (h _ 3 hcl hpos ht₁ ht₂ hx).2
  · exact not_le_of_gt hlt (h _ 3 hsol hpos ht₁ ht₂ hx).2

/-! ### Vertical boundary case $x_1 = x_2$ of Theorem 1.3 -/

/-- When $x_1 = x_2$ and $0 < t_1 < t_2$, the algebraic formula for $C^*$ evaluates to $1$,
the denominator of $C_*$ vanishes (so $C_*$ is indeterminate $0 / 0$), and no finite boundary
point $x^* \in \mathbb{R}$ attains the supremal kernel ratio $t_2 / t_1$. -/
theorem no_extremal_kernel_point_of_eq_x_ne_t {x₁ t₁ x₂ t₂ : ℝ}
    (ht₁ : 0 < t₁) (hlt : t₁ < t₂) (hx : x₁ = x₂) :
    harnackCStarUpper x₁ t₁ x₂ t₂ = 1 ∧
      Real.sqrt (harnackKappa0 x₁ t₁ x₂ t₂) - (t₂ - t₁) * (t₂ + t₁) + (x₂ - x₁) ^ 2 = 0 ∧
      ¬ ∃ xStar : ℝ,
        cauchyPoissonHeatKernel t₂ (x₂ - xStar) / cauchyPoissonHeatKernel t₁ (x₁ - xStar) =
          t₂ / t₁ := by
  subst hx
  have ht₂ : 0 < t₂ := ht₁.trans hlt
  have hprod_pos : 0 < (t₂ - t₁) * (t₂ + t₁) := mul_pos (sub_pos.mpr hlt) (add_pos ht₂ ht₁)
  have hsqrt : Real.sqrt (harnackKappa0 x₁ t₁ x₁ t₂) = (t₂ - t₁) * (t₂ + t₁) := by
    have hk : harnackKappa0 x₁ t₁ x₁ t₂ = ((t₂ - t₁) * (t₂ + t₁)) ^ 2 := by
      unfold harnackKappa0; ring
    rw [hk, Real.sqrt_sq hprod_pos.le]
  refine ⟨?_, ?_, ?_⟩
  · rw [harnackCStarUpper, hsqrt, sub_self, zero_pow two_ne_zero, add_zero, sub_zero]
    exact div_self (by linarith)
  · rw [hsqrt]
    ring
  · rintro ⟨xStar, hEq⟩
    rw [cauchyPoissonHeatKernel_real_of_pos ht₂, cauchyPoissonHeatKernel_real_of_pos ht₁] at hEq
    have hden₁ : 0 < t₁ ^ 2 + (x₁ - xStar) ^ 2 := by positivity
    have hden₂ : 0 < t₂ ^ 2 + (x₁ - xStar) ^ 2 := by positivity
    have hEq' : (t₂ / t₁) * ((t₁ ^ 2 + (x₁ - xStar) ^ 2) / (t₂ ^ 2 + (x₁ - xStar) ^ 2)) =
        t₂ / t₁ := by
      have hsimp : t₂ / (Real.pi * (t₂ ^ 2 + (x₁ - xStar) ^ 2)) /
            (t₁ / (Real.pi * (t₁ ^ 2 + (x₁ - xStar) ^ 2))) =
          (t₂ / t₁) * ((t₁ ^ 2 + (x₁ - xStar) ^ 2) / (t₂ ^ 2 + (x₁ - xStar) ^ 2)) := by
        field_simp [ht₁.ne', ht₂.ne', Real.pi_ne_zero, hden₁.ne', hden₂.ne']
      exact hsimp.symm.trans hEq
    have hrat_eq : (t₁ ^ 2 + (x₁ - xStar) ^ 2) / (t₂ ^ 2 + (x₁ - xStar) ^ 2) = 1 := by
      have hratio_ne : t₂ / t₁ ≠ 0 := (div_pos ht₂ ht₁).ne'
      exact mul_left_cancel₀ hratio_ne (by simpa using hEq')
    have hsq_eq : t₁ ^ 2 + (x₁ - xStar) ^ 2 = t₂ ^ 2 + (x₁ - xStar) ^ 2 :=
      (div_eq_one_iff_eq hden₂.ne').mp hrat_eq
    nlinarith

/-- Symmetric vertical boundary degeneracy when $x_1 = x_2$ and $0 < t_2 < t_1$:
$C_* = 1$, the denominator of $C^*$ vanishes (so $C^*$ is indeterminate $0 / 0$), and no finite
boundary point $x_* \in \mathbb{R}$ attains the infimal ratio $t_2 / t_1$ (equivalently, no
$x_* \in \mathbb{R}$ attains the reciprocal supremal ratio $t_1 / t_2$ for
$k(x_1 - x_*, t_1) / k(x_2 - x_*, t_2)$). -/
theorem no_extremal_kernel_point_of_eq_x_gt_t {x₁ t₁ x₂ t₂ : ℝ}
    (ht₂ : 0 < t₂) (hgt : t₂ < t₁) (hx : x₁ = x₂) :
    harnackCStarLower x₁ t₁ x₂ t₂ = 1 ∧
      Real.sqrt (harnackKappa0 x₁ t₁ x₂ t₂) + (t₂ - t₁) * (t₂ + t₁) - (x₂ - x₁) ^ 2 = 0 ∧
      (¬ ∃ xStar : ℝ,
        cauchyPoissonHeatKernel t₂ (x₂ - xStar) / cauchyPoissonHeatKernel t₁ (x₁ - xStar) =
          t₂ / t₁) ∧
      (¬ ∃ xStar : ℝ,
        cauchyPoissonHeatKernel t₁ (x₁ - xStar) / cauchyPoissonHeatKernel t₂ (x₂ - xStar) =
          t₁ / t₂) := by
  subst hx
  have ht₁ : 0 < t₁ := ht₂.trans hgt
  have hprod_pos : 0 < (t₁ - t₂) * (t₁ + t₂) := mul_pos (sub_pos.mpr hgt) (add_pos ht₁ ht₂)
  have hsqrt : Real.sqrt (harnackKappa0 x₁ t₁ x₁ t₂) = (t₁ - t₂) * (t₁ + t₂) := by
    have hk : harnackKappa0 x₁ t₁ x₁ t₂ = ((t₁ - t₂) * (t₁ + t₂)) ^ 2 := by
      unfold harnackKappa0; ring
    rw [hk, Real.sqrt_sq hprod_pos.le]
  have hno_recip : ¬ ∃ xStar : ℝ,
      cauchyPoissonHeatKernel t₁ (x₁ - xStar) / cauchyPoissonHeatKernel t₂ (x₁ - xStar) =
        t₁ / t₂ :=
    (no_extremal_kernel_point_of_eq_x_ne_t ht₂ hgt rfl).2.2
  refine ⟨?_, ?_, ?_, hno_recip⟩
  · rw [harnackCStarLower, hsqrt, sub_self, zero_pow two_ne_zero, sub_zero, add_zero]
    exact div_self (by nlinarith)
  · rw [hsqrt]
    ring
  · rintro ⟨xStar, hEq⟩
    apply hno_recip
    refine ⟨xStar, ?_⟩
    have hinv := congrArg Inv.inv hEq
    simpa [inv_div] using hinv

private lemma cauchyPoissonHeatKernel_vertical_ratio_sandwich {s₁ s₂ : ℝ}
    (hs₁ : 0 < s₁) (hs₂ : 0 < s₂) (x z : ℝ) :
    min (s₁ / s₂) (s₂ / s₁) ≤
        cauchyPoissonHeatKernel s₂ (x - z) / cauchyPoissonHeatKernel s₁ (x - z) ∧
      cauchyPoissonHeatKernel s₂ (x - z) / cauchyPoissonHeatKernel s₁ (x - z) ≤
        max (s₁ / s₂) (s₂ / s₁) := by
  rw [cauchyPoissonHeatKernel_real_of_pos hs₂, cauchyPoissonHeatKernel_real_of_pos hs₁]
  have hden₁ : 0 < s₁ ^ 2 + (x - z) ^ 2 := by positivity
  have hden₂ : 0 < s₂ ^ 2 + (x - z) ^ 2 := by positivity
  have hsimp : s₂ / (Real.pi * (s₂ ^ 2 + (x - z) ^ 2)) /
        (s₁ / (Real.pi * (s₁ ^ 2 + (x - z) ^ 2))) =
      (s₂ / s₁) * ((s₁ ^ 2 + (x - z) ^ 2) / (s₂ ^ 2 + (x - z) ^ 2)) := by
    field_simp [hs₁.ne', hs₂.ne', Real.pi_ne_zero, hden₁.ne', hden₂.ne']
  rw [hsimp]
  rcases le_total s₁ s₂ with hle | hle
  · have hratio_le : s₁ / s₂ ≤ s₂ / s₁ := by
      rw [div_le_div_iff₀ hs₂ hs₁]; nlinarith
    rw [min_eq_left hratio_le, max_eq_right hratio_le]
    refine ⟨?_, ?_⟩
    · have h1 : s₁ ^ 2 / s₂ ^ 2 ≤ (s₁ ^ 2 + (x - z) ^ 2) / (s₂ ^ 2 + (x - z) ^ 2) := by
        rw [div_le_div_iff₀ (sq_pos_of_pos hs₂) hden₂]
        have hdiff : (s₁ ^ 2 + (x - z) ^ 2) * s₂ ^ 2 - s₁ ^ 2 * (s₂ ^ 2 + (x - z) ^ 2) =
            (x - z) ^ 2 * (s₂ - s₁) * (s₂ + s₁) := by ring
        have hnn : 0 ≤ (x - z) ^ 2 * (s₂ - s₁) * (s₂ + s₁) :=
          mul_nonneg (mul_nonneg (sq_nonneg _) (sub_nonneg.mpr hle)) (by linarith)
        linarith
      have h2 := mul_le_mul_of_nonneg_left h1 (div_pos hs₂ hs₁).le
      have hmul : (s₂ / s₁) * (s₁ ^ 2 / s₂ ^ 2) = s₁ / s₂ := by
        field_simp [hs₁.ne', hs₂.ne']
      rwa [hmul] at h2
    · have h1 : (s₁ ^ 2 + (x - z) ^ 2) / (s₂ ^ 2 + (x - z) ^ 2) ≤ 1 := by
        rw [div_le_one hden₂]; nlinarith
      simpa using mul_le_mul_of_nonneg_left h1 (div_pos hs₂ hs₁).le
  · have hratio_le : s₂ / s₁ ≤ s₁ / s₂ := by
      rw [div_le_div_iff₀ hs₁ hs₂]; nlinarith
    rw [min_eq_right hratio_le, max_eq_left hratio_le]
    refine ⟨?_, ?_⟩
    · have h1 : 1 ≤ (s₁ ^ 2 + (x - z) ^ 2) / (s₂ ^ 2 + (x - z) ^ 2) := by
        rw [one_le_div hden₂]; nlinarith
      simpa using mul_le_mul_of_nonneg_left h1 (div_pos hs₂ hs₁).le
    · have h1 : (s₁ ^ 2 + (x - z) ^ 2) / (s₂ ^ 2 + (x - z) ^ 2) ≤ s₁ ^ 2 / s₂ ^ 2 := by
        rw [div_le_div_iff₀ hden₂ (sq_pos_of_pos hs₂)]
        have hdiff : s₁ ^ 2 * (s₂ ^ 2 + (x - z) ^ 2) - (s₁ ^ 2 + (x - z) ^ 2) * s₂ ^ 2 =
            (x - z) ^ 2 * (s₁ - s₂) * (s₁ + s₂) := by ring
        have hnn : 0 ≤ (x - z) ^ 2 * (s₁ - s₂) * (s₁ + s₂) :=
          mul_nonneg (mul_nonneg (sq_nonneg _) (sub_nonneg.mpr hle)) (by linarith)
        linarith
      have h2 := mul_le_mul_of_nonneg_left h1 (div_pos hs₂ hs₁).le
      have hmul : (s₂ / s₁) * (s₁ ^ 2 / s₂ ^ 2) = s₁ / s₂ := by
        field_simp [hs₁.ne', hs₂.ne']
      rwa [hmul] at h2

/-- **Vertical boundary case ($x_1 = x_2$) of Theorem 1.3**:
For every positive classical solution $u$ of $\partial_t u + (-\Delta)^{1/2} u = 0$ on
$S_T = \mathbb{R} \times (0, T)$, all $t_1, t_2 \in (0, T)$, and every $x \in \mathbb{R}$,
$$\min\!\left(\frac{t_1}{t_2}, \frac{t_2}{t_1}\right)
  \le \frac{u(x, t_2)}{u(x, t_1)}
  \le \max\!\left(\frac{t_1}{t_2}, \frac{t_2}{t_1}\right).$$ -/
theorem isClassicalFracHeatSolution1D_vertical_harnack {u : ℝ → ℝ → ℝ} {T : ℝ}
    (hu : IsClassicalFracHeatSolution1D u T)
    (hpos : ∀ x : ℝ, ∀ t ∈ Set.Ioo 0 T, 0 < u x t)
    {t₁ t₂ : ℝ} (ht₁ : t₁ ∈ Set.Ioo 0 T) (ht₂ : t₂ ∈ Set.Ioo 0 T) (x : ℝ) :
    min (t₁ / t₂) (t₂ / t₁) ≤ u x t₂ / u x t₁ ∧
      u x t₂ / u x t₁ ≤ max (t₁ / t₂) (t₂ / t₁) := by
  have htau_bound : ∀ τ ∈ Set.Ioo 0 (min t₁ t₂),
      min ((t₁ - τ) / (t₂ - τ)) ((t₂ - τ) / (t₁ - τ)) ≤ u x t₂ / u x t₁ ∧
        u x t₂ / u x t₁ ≤ max ((t₁ - τ) / (t₂ - τ)) ((t₂ - τ) / (t₁ - τ)) := by
    intro τ hτ
    obtain ⟨hτ1, hτ2⟩ := lt_min_iff.mp hτ.2
    let s₁ : ℝ := t₁ - τ
    let s₂ : ℝ := t₂ - τ
    have hs₁ : 0 < s₁ := sub_pos.mpr hτ1
    have hs₂ : 0 < s₂ := sub_pos.mpr hτ2
    have hv : IsStrongFracHeatSolution1D u τ T := hu.isStrongFracHeatSolution1D hτ.1
    have hv_nn : ∀ z : ℝ, ∀ r ∈ Set.Ico τ T, 0 ≤ u z r := fun z r hr ↦
      (hpos z r ⟨lt_of_lt_of_le hτ.1 hr.1, hr.2⟩).le
    have hu1_eq : u x t₁ = ∫ z, cauchyHeatKernel1D (x - z) s₁ * u z τ :=
      eq_integral_cauchyHeatKernel1D_of_isStrongFracHeatSolution1D hv hv_nn x ⟨hτ1, ht₁.2⟩
    have hu2_eq : u x t₂ = ∫ z, cauchyHeatKernel1D (x - z) s₂ * u z τ :=
      eq_integral_cauchyHeatKernel1D_of_isStrongFracHeatSolution1D hv hv_nn x ⟨hτ2, ht₂.2⟩
    have hu1_int : Integrable (fun z ↦ cauchyHeatKernel1D (x - z) s₁ * u z τ) volume :=
      integrable_cauchyHeatKernel1D_mul_of_isStrongFracHeatSolution1D hv hv_nn le_rfl hτ1
        ht₁.2 x
    have hu2_int : Integrable (fun z ↦ cauchyHeatKernel1D (x - z) s₂ * u z τ) volume :=
      integrable_cauchyHeatKernel1D_mul_of_isStrongFracHeatSolution1D hv hv_nn le_rfl hτ2
        ht₂.2 x
    let cL : ℝ := min (s₁ / s₂) (s₂ / s₁)
    let cU : ℝ := max (s₁ / s₂) (s₂ / s₁)
    have hpt_lo : ∀ z : ℝ,
        cL * cauchyHeatKernel1D (x - z) s₁ ≤ cauchyHeatKernel1D (x - z) s₂ := by
      intro z
      rw [← cauchyPoissonHeatKernel_real_eq_cauchyHeatKernel1D hs₁.le (x - z),
        ← cauchyPoissonHeatKernel_real_eq_cauchyHeatKernel1D hs₂.le (x - z)]
      have hk1 : 0 < cauchyPoissonHeatKernel s₁ (x - z) :=
        cauchyPoissonHeatKernel_pos hs₁ (x - z)
      exact (le_div_iff₀ hk1).mp (cauchyPoissonHeatKernel_vertical_ratio_sandwich hs₁ hs₂ x z).1
    have hpt_hi : ∀ z : ℝ,
        cauchyHeatKernel1D (x - z) s₂ ≤ cU * cauchyHeatKernel1D (x - z) s₁ := by
      intro z
      rw [← cauchyPoissonHeatKernel_real_eq_cauchyHeatKernel1D hs₁.le (x - z),
        ← cauchyPoissonHeatKernel_real_eq_cauchyHeatKernel1D hs₂.le (x - z)]
      have hk1 : 0 < cauchyPoissonHeatKernel s₁ (x - z) :=
        cauchyPoissonHeatKernel_pos hs₁ (x - z)
      exact (div_le_iff₀ hk1).mp (cauchyPoissonHeatKernel_vertical_ratio_sandwich hs₁ hs₂ x z).2
    have hτT : τ ∈ Set.Ico τ T := ⟨le_rfl, hτ1.trans ht₁.2⟩
    have hlo_int : cL * u x t₁ ≤ u x t₂ := by
      rw [hu1_eq, hu2_eq, ← integral_const_mul]
      refine integral_mono (hu1_int.const_mul cL) hu2_int fun z ↦ ?_
      simpa [mul_assoc] using mul_le_mul_of_nonneg_right (hpt_lo z) (hv_nn z τ hτT)
    have hhi_int : u x t₂ ≤ cU * u x t₁ := by
      rw [hu1_eq, hu2_eq, ← integral_const_mul]
      refine integral_mono hu2_int (hu1_int.const_mul cU) fun z ↦ ?_
      simpa [mul_assoc] using mul_le_mul_of_nonneg_right (hpt_hi z) (hv_nn z τ hτT)
    have hu1_pos : 0 < u x t₁ := hpos x t₁ ht₁
    exact ⟨(le_div_iff₀ hu1_pos).mpr hlo_int, (div_le_iff₀ hu1_pos).mpr hhi_int⟩
  have hr12_cont : ContinuousAt (fun τ : ℝ ↦ (t₁ - τ) / (t₂ - τ)) 0 := by
    fun_prop (disch := simp [ht₂.1.ne'])
  have hr21_cont : ContinuousAt (fun τ : ℝ ↦ (t₂ - τ) / (t₁ - τ)) 0 := by
    fun_prop (disch := simp [ht₁.1.ne'])
  have hmin_tend : Tendsto (fun τ : ℝ ↦ min ((t₁ - τ) / (t₂ - τ)) ((t₂ - τ) / (t₁ - τ)))
      (𝓝[>] 0) (𝓝 (min (t₁ / t₂) (t₂ / t₁))) := by
    simpa using (hr12_cont.tendsto.min hr21_cont.tendsto).mono_left nhdsWithin_le_nhds
  have hmax_tend : Tendsto (fun τ : ℝ ↦ max ((t₁ - τ) / (t₂ - τ)) ((t₂ - τ) / (t₁ - τ)))
      (𝓝[>] 0) (𝓝 (max (t₁ / t₂) (t₂ / t₁))) := by
    simpa using (hr12_cont.tendsto.max hr21_cont.tendsto).mono_left nhdsWithin_le_nhds
  have hnhds : Set.Ioo (0 : ℝ) (min t₁ t₂) ∈ 𝓝[>] 0 := Ioo_mem_nhdsGT (lt_min ht₁.1 ht₂.1)
  exact ⟨le_of_tendsto hmin_tend (Filter.mem_of_superset hnhds fun τ hτ ↦ (htau_bound τ hτ).1),
    ge_of_tendsto hmax_tend (Filter.mem_of_superset hnhds fun τ hτ ↦ (htau_bound τ hτ).2)⟩

end Papers.arxiv_2506_08187
