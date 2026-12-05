module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhiwen Xiong, Xu Xu, "Generalized circle
   patterns on surfaces with cusps", arXiv:2504.09172 (v1), https://arxiv.org/abs/2504.09172.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Convex.Deriv
public import Mathlib.Analysis.SpecialFunctions.Arcosh
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
public import Mathlib.LinearAlgebra.Matrix.Symmetric
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Analysis.SpecialFunctions.Arsinh
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
/-!
# Type `(1, 1, 0)` and Type `(1, 1, -1)` Generalized Hyperbolic Circle-Pattern Triangles

Single-triangle hyperbolic trigonometry, $u$-coordinate diffeomorphisms, boundary angle limits,
angle-variation Jacobians, single-edge variational potentials, and boundary nonlinearity for the
$(1, 1, 0)$ (cusp) and $(1, 1, -1)$ (hyper-ideal) generalized hyperbolic triangles of Guo–Luo and
Xiong–Xu.

## Main declarations

- `GeneralizedCirclePattern.cuspTriCoshLen`, `GeneralizedCirclePattern.cuspTriLen`,
  `GeneralizedCirclePattern.cuspTriCoshLenU`, `GeneralizedCirclePattern.cuspTriLenU`: edge-length
  cosines and lengths opposite generalized angle $\theta > 0$ in $r$- and $u$-coordinates.
- `GeneralizedCirclePattern.cuspTriCotLeftU`, `GeneralizedCirclePattern.cuspTriCotRightU`,
  `GeneralizedCirclePattern.cuspTriBetaLeftU`, `GeneralizedCirclePattern.cuspTriBetaRightU`,
  `GeneralizedCirclePattern.cuspTriBetaLeft`, `GeneralizedCirclePattern.cuspTriBetaRight`: inner
  angles $\beta_1, \beta_2 \in (0, \pi)$, $\beta_1 + \beta_2 < \pi$, and trig laws.
- `GeneralizedCirclePattern.tendsto_cuspTriBetaLeftU_zero_of_left`,
  `GeneralizedCirclePattern.exists_cuspTriBetaLeftU_lt_of_u_near_zero`,
  `GeneralizedCirclePattern.tendsto_cuspTriBetaLeftU_pi_of_atBot`,
  `GeneralizedCirclePattern.tendsto_cuspTriBetaRightU_zero_of_atBot`,
  `GeneralizedCirclePattern.tendsto_cuspTriBetaU_add_pi_of_atBot`: boundary limit regimes.
- `GeneralizedCirclePattern.cuspTriWeightU`, `GeneralizedCirclePattern.cuspTriJacobianU`,
  `GeneralizedCirclePattern.cuspTriPotentialU`: off-diagonal weight, negative-definite Jacobian,
  Glickenstein–Thomas proportionality, Fréchet derivatives, and strictly convex potential.
- `GeneralizedCirclePattern.hyperIdealTriCoshLen`, `GeneralizedCirclePattern.hyperIdealTriLen`,
  `GeneralizedCirclePattern.hyperIdealTriCosLeft`, `GeneralizedCirclePattern.hyperIdealTriCosRight`,
  `GeneralizedCirclePattern.hyperIdealTriBetaLeft`,
  `GeneralizedCirclePattern.hyperIdealTriBetaRight`: type $(1, 1, -1)$ triangle and nonlinear
  boundary curve in $(\beta_1, \beta_2) \in (0, \pi)^2$.

## Source correspondence

Corresponds to `20250412.tex`, Section 2 (lines 250–455) and the
single-edge barrier estimate in Section 3 (lines 666–672): Equations `\label{110cosbeta1}`,
`\label{110chl12}`, `\label{110shl12}`, `\label{110cotbeta1}`, `\label{110beta1}`,
`\label{110beta2}` (Section 1); Lemma `\label{limit 2}` (Section 2); Lemma
`\label{Lem: matrix negative 2}`, Lemma `\label{betaibetaj}`, `\label{equ:u3}`, `\label{equ:u4}`
(Section 3); Remark 2.5 (Section 4).

-/
@[expose] public section
open Filter MeasureTheory Set
open scoped Topology Interval
namespace Papers.arxiv_2504_09172
namespace GeneralizedCirclePattern
/-! ### 1. Type `(1, 1, 0)` Generalized Hyperbolic Triangle: Edge Lengths and Angles -/

/-- Hyperbolic cosine of $l_{12}$ opposite the type-$0$ generalized angle $\theta$ in a
$(1, 1, 0)$ generalized hyperbolic triangle:
$\cosh l_{12} = \frac{\theta^2}{2} e^{r_1 + r_2} + \cosh(r_1 - r_2)$. -/
noncomputable def cuspTriCoshLen (θ r₁ r₂ : ℝ) : ℝ :=
  (θ ^ 2 / 2) * Real.exp (r₁ + r₂) + Real.cosh (r₁ - r₂)
lemma cuspTriCoshLen_def (θ r₁ r₂ : ℝ) :
    cuspTriCoshLen θ r₁ r₂ = (θ ^ 2 / 2) * Real.exp (r₁ + r₂) + Real.cosh (r₁ - r₂) := rfl

/-- Generalized hyperbolic side length $l_{12} = \mathrm{arcosh}(\cosh l_{12})$. -/
noncomputable def cuspTriLen (θ r₁ r₂ : ℝ) : ℝ := Real.arcosh (cuspTriCoshLen θ r₁ r₂)
lemma cuspTriLen_def (θ r₁ r₂ : ℝ) : cuspTriLen θ r₁ r₂ = Real.arcosh (cuspTriCoshLen θ r₁ r₂) :=
  rfl

/-- Hyperbolic cosine of $l_{12}$ in $u$-coordinates ($u_i = -2 e^{-r_i} < 0$):
$\cosh l_{12} = \frac{2 \theta^2}{u_1 u_2} + \frac{1}{2}(u_1 / u_2 + u_2 / u_1)$. -/
noncomputable def cuspTriCoshLenU (θ u₁ u₂ : ℝ) : ℝ :=
  2 * θ ^ 2 / (u₁ * u₂) + (u₁ / u₂ + u₂ / u₁) / 2
lemma cuspTriCoshLenU_def (θ u₁ u₂ : ℝ) :
    cuspTriCoshLenU θ u₁ u₂ = 2 * θ ^ 2 / (u₁ * u₂) + (u₁ / u₂ + u₂ / u₁) / 2 := rfl

/-- Generalized hyperbolic side length $l_{12}$ in $u$-coordinates. -/
noncomputable def cuspTriLenU (θ u₁ u₂ : ℝ) : ℝ := Real.arcosh (cuspTriCoshLenU θ u₁ u₂)
lemma cuspTriLenU_def (θ u₁ u₂ : ℝ) :
    cuspTriLenU θ u₁ u₂ = Real.arcosh (cuspTriCoshLenU θ u₁ u₂) := rfl

/-- Symmetry of `cuspTriCoshLen` in `r₁` and `r₂`. -/
lemma cuspTriCoshLen_comm (θ r₁ r₂ : ℝ) : cuspTriCoshLen θ r₁ r₂ = cuspTriCoshLen θ r₂ r₁ := by
  rw [cuspTriCoshLen_def, cuspTriCoshLen_def, add_comm r₁ r₂, ← Real.cosh_neg, neg_sub]

/-- Symmetry of `cuspTriLen` in `r₁` and `r₂`. -/
lemma cuspTriLen_comm (θ r₁ r₂ : ℝ) : cuspTriLen θ r₁ r₂ = cuspTriLen θ r₂ r₁ := by
  rw [cuspTriLen_def, cuspTriLen_def, cuspTriCoshLen_comm]

/-- Symmetry of `cuspTriCoshLenU` in `u₁` and `u₂`. -/
lemma cuspTriCoshLenU_comm (θ u₁ u₂ : ℝ) : cuspTriCoshLenU θ u₁ u₂ = cuspTriCoshLenU θ u₂ u₁ := by
  rw [cuspTriCoshLenU_def, cuspTriCoshLenU_def, mul_comm u₁ u₂, add_comm (u₁ / u₂)]

/-- Symmetry of `cuspTriLenU` in `u₁` and `u₂`. -/
lemma cuspTriLenU_comm (θ u₁ u₂ : ℝ) : cuspTriLenU θ u₁ u₂ = cuspTriLenU θ u₂ u₁ := by
  rw [cuspTriLenU_def, cuspTriLenU_def, cuspTriCoshLenU_comm]

/-- For $\theta > 0$ and all $r_1, r_2 \in \mathbb{R}$, $\cosh l_{12} > 1$. -/
theorem one_lt_cuspTriCoshLen {θ : ℝ} (hθ : 0 < θ) (r₁ r₂ : ℝ) : 1 < cuspTriCoshLen θ r₁ r₂ := by
  rw [cuspTriCoshLen_def]
  linarith [Real.one_le_cosh (r₁ - r₂),
    show 0 < (θ ^ 2 / 2) * Real.exp (r₁ + r₂) by positivity]

/-- For $\theta > 0$ and all $r_1, r_2 \in \mathbb{R}$, $l_{12} > 0$. -/
theorem cuspTriLen_pos {θ : ℝ} (hθ : 0 < θ) (r₁ r₂ : ℝ) : 0 < cuspTriLen θ r₁ r₂ :=
  Real.arcosh_pos (one_lt_cuspTriCoshLen hθ r₁ r₂)

/-- Hyperbolic cosine law for `cuspTriLen`. -/
@[simp, grind =]
theorem cosh_cuspTriLen {θ : ℝ} (hθ : 0 < θ) (r₁ r₂ : ℝ) :
    Real.cosh (cuspTriLen θ r₁ r₂) = cuspTriCoshLen θ r₁ r₂ :=
  Real.cosh_arcosh (one_lt_cuspTriCoshLen hθ r₁ r₂).le

/-- Strict positivity $\sinh l_{12} > 0$ for $\theta > 0$. -/
theorem sinh_cuspTriLen_pos {θ : ℝ} (hθ : 0 < θ) (r₁ r₂ : ℝ) :
    0 < Real.sinh (cuspTriLen θ r₁ r₂) :=
  Real.sinh_pos_iff.mpr (cuspTriLen_pos hθ r₁ r₂)

/-- Exact equivalence of `cuspTriCoshLenU` and `cuspTriCoshLen` under $u_i = -2 e^{-r_i}$. -/
@[grind =]
theorem cuspTriCoshLenU_neg_two_mul_exp_neg (θ r₁ r₂ : ℝ) :
    cuspTriCoshLenU θ (-2 * Real.exp (-r₁)) (-2 * Real.exp (-r₂)) = cuspTriCoshLen θ r₁ r₂ := by
  rw [cuspTriCoshLenU_def, cuspTriCoshLen_def, Real.cosh_eq]
  have := Real.exp_ne_zero (-r₁); have := Real.exp_ne_zero (-r₂)
  have h12 : Real.exp (r₁ + r₂) = (Real.exp (-r₁) * Real.exp (-r₂))⁻¹ := by
    rw [← Real.exp_add, ← Real.exp_neg]; congr 1; ring
  have hs1 : Real.exp (r₁ - r₂) = Real.exp (-r₂) / Real.exp (-r₁) := by
    rw [← Real.exp_sub]; congr 1; ring
  have hs2 : Real.exp (-(r₁ - r₂)) = Real.exp (-r₁) / Real.exp (-r₂) := by
    rw [← Real.exp_sub]; congr 1; ring
  rw [h12, hs1, hs2]; field_simp; ring

/-- Exact equivalence of `cuspTriLenU` and `cuspTriLen` under $u_i = -2 e^{-r_i}$. -/
@[grind =]
theorem cuspTriLenU_neg_two_mul_exp_neg (θ r₁ r₂ : ℝ) :
    cuspTriLenU θ (-2 * Real.exp (-r₁)) (-2 * Real.exp (-r₂)) = cuspTriLen θ r₁ r₂ := by
  rw [cuspTriLenU_def, cuspTriLen_def, cuspTriCoshLenU_neg_two_mul_exp_neg]

/-- Uniform lower bound $\cosh l_{12} \ge 1 + \frac{2 \theta^2}{u_1 u_2}$ for $u_1, u_2 < 0$. -/
theorem cuspTriCoshLenU_ge_one_add (θ : ℝ) {u₁ u₂ : ℝ} (hu₁ : u₁ < 0) (hu₂ : u₂ < 0) :
    1 + 2 * θ ^ 2 / (u₁ * u₂) ≤ cuspTriCoshLenU θ u₁ u₂ := by
  rw [cuspTriCoshLenU_def]
  have hp : 0 < u₁ * u₂ := mul_pos_of_neg_of_neg hu₁ hu₂
  have hid : (u₁ / u₂ + u₂ / u₁) / 2 - 1 = (u₁ - u₂) ^ 2 / (2 * (u₁ * u₂)) := by
    have := hu₁.ne; have := hu₂.ne; field_simp; ring
  linarith [div_nonneg (sq_nonneg (u₁ - u₂)) (by positivity : 0 ≤ 2 * (u₁ * u₂))]

/-- For $\theta > 0$ and $u_1, u_2 < 0$, $\mathrm{cuspTriCoshLenU}\,\theta\,u_1\,u_2 > 1$. -/
theorem one_lt_cuspTriCoshLenU {θ u₁ u₂ : ℝ} (hθ : 0 < θ) (hu₁ : u₁ < 0) (hu₂ : u₂ < 0) :
    1 < cuspTriCoshLenU θ u₁ u₂ := by
  have hp : 0 < u₁ * u₂ := mul_pos_of_neg_of_neg hu₁ hu₂
  linarith [cuspTriCoshLenU_ge_one_add θ hu₁ hu₂, show 0 < 2 * θ ^ 2 / (u₁ * u₂) by positivity]

/-- For $\theta > 0$ and $u_1, u_2 < 0$, $\mathrm{cuspTriLenU}\,\theta\,u_1\,u_2 > 0$. -/
theorem cuspTriLenU_pos {θ u₁ u₂ : ℝ} (hθ : 0 < θ) (hu₁ : u₁ < 0) (hu₂ : u₂ < 0) :
    0 < cuspTriLenU θ u₁ u₂ :=
  Real.arcosh_pos (one_lt_cuspTriCoshLenU hθ hu₁ hu₂)

/-- Hyperbolic cosine identity for `cuspTriLenU` when $\theta > 0$, $u_1 < 0$, $u_2 < 0$. -/
@[simp, grind =]
theorem cosh_cuspTriLenU {θ u₁ u₂ : ℝ} (hθ : 0 < θ) (hu₁ : u₁ < 0) (hu₂ : u₂ < 0) :
    Real.cosh (cuspTriLenU θ u₁ u₂) = cuspTriCoshLenU θ u₁ u₂ :=
  Real.cosh_arcosh (one_lt_cuspTriCoshLenU hθ hu₁ hu₂).le

/-- Quantitative $r$-coordinate lower bound
$\cosh l_{12} \ge e^{r_1} \min(1, \theta^2) \cosh r_2$. -/
theorem cuspTriCoshLen_ge_exp_mul_min_mul_cosh (θ r₁ r₂ : ℝ) :
    Real.exp r₁ * min 1 (θ ^ 2) * Real.cosh r₂ ≤ cuspTriCoshLen θ r₁ r₂ := by
  rw [cuspTriCoshLen_def, Real.cosh_eq, Real.cosh_eq, Real.exp_add, sub_eq_add_neg, Real.exp_add]
  have hb1 := mul_le_mul_of_nonneg_right (min_le_right 1 (θ ^ 2))
    (mul_pos (Real.exp_pos r₁) (Real.exp_pos r₂)).le
  have hb2 := mul_le_mul_of_nonneg_right (min_le_left 1 (θ ^ 2))
    (mul_pos (Real.exp_pos r₁) (Real.exp_pos (-r₂))).le
  linarith [Real.exp_pos (-(r₁ + -r₂))]

/-- Cotangent formula for the left inner angle $\beta_1$ in $u$-coordinates. -/
noncomputable def cuspTriCotLeftU (θ u₁ u₂ : ℝ) : ℝ :=
  (-4 * θ ^ 2 - u₂ ^ 2 + u₁ ^ 2) / (4 * θ * u₁)

lemma cuspTriCotLeftU_def (θ u₁ u₂ : ℝ) :
    cuspTriCotLeftU θ u₁ u₂ = (-4 * θ ^ 2 - u₂ ^ 2 + u₁ ^ 2) / (4 * θ * u₁) := rfl

/-- Cotangent formula for the right inner angle $\beta_2$ in $u$-coordinates. -/
noncomputable def cuspTriCotRightU (θ u₁ u₂ : ℝ) : ℝ :=
  (-4 * θ ^ 2 - u₁ ^ 2 + u₂ ^ 2) / (4 * θ * u₂)

lemma cuspTriCotRightU_def (θ u₁ u₂ : ℝ) :
    cuspTriCotRightU θ u₁ u₂ = (-4 * θ ^ 2 - u₁ ^ 2 + u₂ ^ 2) / (4 * θ * u₂) := rfl

@[simp, grind =]
lemma cuspTriCotRightU_eq_leftU_swap (θ u₁ u₂ : ℝ) :
    cuspTriCotRightU θ u₁ u₂ = cuspTriCotLeftU θ u₂ u₁ := rfl

/-- Left inner angle $\beta_1 \in (0, \pi)$ in $u$-coordinates:
$\frac{\pi}{2} - \arctan(\cot \beta_1)$. -/
noncomputable def cuspTriBetaLeftU (θ u₁ u₂ : ℝ) : ℝ :=
  Real.pi / 2 - Real.arctan (cuspTriCotLeftU θ u₁ u₂)

lemma cuspTriBetaLeftU_def (θ u₁ u₂ : ℝ) :
    cuspTriBetaLeftU θ u₁ u₂ = Real.pi / 2 - Real.arctan (cuspTriCotLeftU θ u₁ u₂) := rfl

/-- Right inner angle $\beta_2 \in (0, \pi)$ in $u$-coordinates. -/
noncomputable def cuspTriBetaRightU (θ u₁ u₂ : ℝ) : ℝ :=
  Real.pi / 2 - Real.arctan (cuspTriCotRightU θ u₁ u₂)

lemma cuspTriBetaRightU_def (θ u₁ u₂ : ℝ) :
    cuspTriBetaRightU θ u₁ u₂ = Real.pi / 2 - Real.arctan (cuspTriCotRightU θ u₁ u₂) := rfl

/-- Symmetry $\beta_2(\theta, u_1, u_2) = \beta_1(\theta, u_2, u_1)$. -/
@[simp, grind =]
theorem cuspTriBetaRightU_eq_leftU_swap (θ u₁ u₂ : ℝ) :
    cuspTriBetaRightU θ u₁ u₂ = cuspTriBetaLeftU θ u₂ u₁ := rfl

/-- Left inner angle $\beta_1$ in $r$-coordinates via $u_i = -2 e^{-r_i}$. -/
noncomputable def cuspTriBetaLeft (θ r₁ r₂ : ℝ) : ℝ :=
  cuspTriBetaLeftU θ (-2 * Real.exp (-r₁)) (-2 * Real.exp (-r₂))

lemma cuspTriBetaLeft_def (θ r₁ r₂ : ℝ) :
    cuspTriBetaLeft θ r₁ r₂ =
      cuspTriBetaLeftU θ (-2 * Real.exp (-r₁)) (-2 * Real.exp (-r₂)) := rfl

/-- Right inner angle $\beta_2$ in $r$-coordinates. -/
noncomputable def cuspTriBetaRight (θ r₁ r₂ : ℝ) : ℝ := cuspTriBetaLeft θ r₂ r₁

lemma cuspTriBetaRight_def (θ r₁ r₂ : ℝ) : cuspTriBetaRight θ r₁ r₂ = cuspTriBetaLeft θ r₂ r₁ :=
  rfl

@[simp, grind =]
theorem cuspTriBetaRight_eq_rightU (θ r₁ r₂ : ℝ) :
    cuspTriBetaRight θ r₁ r₂ =
      cuspTriBetaRightU θ (-2 * Real.exp (-r₁)) (-2 * Real.exp (-r₂)) := rfl

private lemma pi_div_two_sub_arctan_mem_Ioo (x : ℝ) :
    Real.pi / 2 - Real.arctan x ∈ Ioo 0 Real.pi := by
  have h := Real.arctan_mem_Ioo x; constructor <;> linarith [h.1, h.2]

private lemma cot_pi_div_two_sub_arctan (x : ℝ) :
    Real.cot (Real.pi / 2 - Real.arctan x) = x := by
  rw [Real.cot_eq_cos_div_sin, Real.cos_pi_div_two_sub, Real.sin_pi_div_two_sub,
    ← Real.tan_eq_sin_div_cos, Real.tan_arctan]

/-- `cuspTriBetaLeftU θ u₁ u₂` lies strictly in `(0, π)`. -/
theorem cuspTriBetaLeftU_mem_Ioo (θ u₁ u₂ : ℝ) : cuspTriBetaLeftU θ u₁ u₂ ∈ Ioo 0 Real.pi :=
  pi_div_two_sub_arctan_mem_Ioo _

/-- `cuspTriBetaRightU θ u₁ u₂` lies strictly in `(0, π)`. -/
theorem cuspTriBetaRightU_mem_Ioo (θ u₁ u₂ : ℝ) : cuspTriBetaRightU θ u₁ u₂ ∈ Ioo 0 Real.pi :=
  pi_div_two_sub_arctan_mem_Ioo _

/-- `cuspTriBetaLeft θ r₁ r₂` lies strictly in `(0, π)`. -/
theorem cuspTriBetaLeft_mem_Ioo (θ r₁ r₂ : ℝ) : cuspTriBetaLeft θ r₁ r₂ ∈ Ioo 0 Real.pi :=
  cuspTriBetaLeftU_mem_Ioo _ _ _

/-- `cuspTriBetaRight θ r₁ r₂` lies strictly in `(0, π)`. -/
theorem cuspTriBetaRight_mem_Ioo (θ r₁ r₂ : ℝ) : cuspTriBetaRight θ r₁ r₂ ∈ Ioo 0 Real.pi :=
  cuspTriBetaLeft_mem_Ioo _ _ _

/-- Strict positivity `0 < cuspTriBetaLeftU θ u₁ u₂`. -/
theorem cuspTriBetaLeftU_pos (θ u₁ u₂ : ℝ) : 0 < cuspTriBetaLeftU θ u₁ u₂ :=
  (cuspTriBetaLeftU_mem_Ioo θ u₁ u₂).1

/-- Strict upper bound `cuspTriBetaLeftU θ u₁ u₂ < π`. -/
theorem cuspTriBetaLeftU_lt_pi (θ u₁ u₂ : ℝ) : cuspTriBetaLeftU θ u₁ u₂ < Real.pi :=
  (cuspTriBetaLeftU_mem_Ioo θ u₁ u₂).2

/-- Strict positivity `0 < cuspTriBetaRightU θ u₁ u₂`. -/
theorem cuspTriBetaRightU_pos (θ u₁ u₂ : ℝ) : 0 < cuspTriBetaRightU θ u₁ u₂ :=
  (cuspTriBetaRightU_mem_Ioo θ u₁ u₂).1

/-- Strict upper bound `cuspTriBetaRightU θ u₁ u₂ < π`. -/
theorem cuspTriBetaRightU_lt_pi (θ u₁ u₂ : ℝ) : cuspTriBetaRightU θ u₁ u₂ < Real.pi :=
  (cuspTriBetaRightU_mem_Ioo θ u₁ u₂).2

/-- Cotangent law for $\beta_1$ in $u$-coordinates. -/
@[simp, grind =]
theorem cot_cuspTriBetaLeftU (θ u₁ u₂ : ℝ) :
    Real.cot (cuspTriBetaLeftU θ u₁ u₂) = (-4 * θ ^ 2 - u₂ ^ 2 + u₁ ^ 2) / (4 * θ * u₁) :=
  cot_pi_div_two_sub_arctan _

/-- Cotangent law for $\beta_2$ in $u$-coordinates. -/
@[grind =]
theorem cot_cuspTriBetaRightU (θ u₁ u₂ : ℝ) :
    Real.cot (cuspTriBetaRightU θ u₁ u₂) = (-4 * θ ^ 2 - u₁ ^ 2 + u₂ ^ 2) / (4 * θ * u₂) :=
  cot_pi_div_two_sub_arctan _

private lemma cuspTriCotLeftU_neg_two_mul_exp_neg {θ : ℝ} (hθ : θ ≠ 0) (r₁ r₂ : ℝ) :
    cuspTriCotLeftU θ (-2 * Real.exp (-r₁)) (-2 * Real.exp (-r₂)) =
      (θ ^ 2 + Real.exp (-2 * r₂) - Real.exp (-2 * r₁)) / (2 * θ * Real.exp (-r₁)) := by
  rw [cuspTriCotLeftU_def]; have := Real.exp_ne_zero (-r₁)
  have hsq (x : ℝ) : Real.exp (-2 * x) = Real.exp (-x) ^ 2 := by
    rw [sq, ← Real.exp_add]; congr 1; ring
  rw [hsq r₁, hsq r₂]; field_simp; ring

/-- Cotangent law for $\beta_1$ in $r$-coordinates. -/
theorem cot_cuspTriBetaLeft {θ : ℝ} (hθ : 0 < θ) (r₁ r₂ : ℝ) :
    Real.cot (cuspTriBetaLeft θ r₁ r₂) =
      (θ ^ 2 + Real.exp (-2 * r₂) - Real.exp (-2 * r₁)) / (2 * θ * Real.exp (-r₁)) := by
  rw [cuspTriBetaLeft_def, cot_cuspTriBetaLeftU, ← cuspTriCotLeftU_def]
  exact cuspTriCotLeftU_neg_two_mul_exp_neg hθ.ne' r₁ r₂

/-- Cotangent law for $\beta_2$ in $r$-coordinates. -/
theorem cot_cuspTriBetaRight {θ : ℝ} (hθ : 0 < θ) (r₁ r₂ : ℝ) :
    Real.cot (cuspTriBetaRight θ r₁ r₂) =
      (θ ^ 2 + Real.exp (-2 * r₁) - Real.exp (-2 * r₂)) / (2 * θ * Real.exp (-r₂)) :=
  cot_cuspTriBetaLeft hθ r₂ r₁

private lemma cuspTriCotLeftU_add_rightU {θ u₁ u₂ : ℝ} (hθ : θ ≠ 0) (hu₁ : u₁ ≠ 0) (hu₂ : u₂ ≠ 0) :
    cuspTriCotLeftU θ u₁ u₂ + cuspTriCotRightU θ u₁ u₂ =
      (-(u₁ + u₂) * (4 * θ ^ 2 + (u₁ - u₂) ^ 2)) / (4 * θ * u₁ * u₂) := by
  rw [cuspTriCotLeftU_def, cuspTriCotRightU_def]; field_simp; ring

private lemma cuspTriCotLeftU_add_rightU_pos {θ u₁ u₂ : ℝ} (hθ : 0 < θ) (hu₁ : u₁ < 0)
    (hu₂ : u₂ < 0) : 0 < cuspTriCotLeftU θ u₁ u₂ + cuspTriCotRightU θ u₁ u₂ := by
  rw [cuspTriCotLeftU_add_rightU hθ.ne' hu₁.ne hu₂.ne,
    show 4 * θ * u₁ * u₂ = 4 * θ * (u₁ * u₂) by ring]
  have hp : 0 < u₁ * u₂ := mul_pos_of_neg_of_neg hu₁ hu₂
  exact div_pos (mul_pos (by linarith) (by positivity)) (by positivity)

/-- Hyperbolic angle-sum bound $\beta_1 + \beta_2 < \pi$ in $u$-coordinates. -/
theorem cuspTriBetaLeftU_add_rightU_lt_pi {θ u₁ u₂ : ℝ}
    (hθ : 0 < θ) (hu₁ : u₁ < 0) (hu₂ : u₂ < 0) :
    cuspTriBetaLeftU θ u₁ u₂ + cuspTriBetaRightU θ u₁ u₂ < Real.pi := by
  rw [cuspTriBetaLeftU_def, cuspTriBetaRightU_def]
  have harc : -Real.arctan (cuspTriCotRightU θ u₁ u₂) <
      Real.arctan (cuspTriCotLeftU θ u₁ u₂) := by
    rw [← Real.arctan_neg]
    exact Real.arctan_lt_arctan_iff.mpr (by linarith [cuspTriCotLeftU_add_rightU_pos hθ hu₁ hu₂])
  linarith

/-- Hyperbolic angle-sum bound $\beta_1 + \beta_2 < \pi$ in $r$-coordinates. -/
theorem cuspTriBetaLeft_add_right_lt_pi {θ : ℝ} (hθ : 0 < θ) (r₁ r₂ : ℝ) :
    cuspTriBetaLeft θ r₁ r₂ + cuspTriBetaRight θ r₁ r₂ < Real.pi :=
  cuspTriBetaLeftU_add_rightU_lt_pi hθ (by linarith [Real.exp_pos (-r₁)])
    (by linarith [Real.exp_pos (-r₂)])

private lemma cuspTri_pythagorean_u {θ u₁ u₂ : ℝ} (hu₁ : u₁ ≠ 0) (hu₂ : u₂ ≠ 0) :
    (4 * θ * u₁) ^ 2 + (-4 * θ ^ 2 - u₂ ^ 2 + u₁ ^ 2) ^ 2 =
      4 * u₁ ^ 2 * u₂ ^ 2 * (cuspTriCoshLenU θ u₁ u₂ ^ 2 - 1) := by
  rw [cuspTriCoshLenU_def]; field_simp; ring

private lemma one_add_cot_sq_cuspTriBetaLeft {θ : ℝ} (hθ : 0 < θ) (r₁ r₂ : ℝ) :
    Real.sqrt (1 + cuspTriCotLeftU θ (-2 * Real.exp (-r₁)) (-2 * Real.exp (-r₂)) ^ 2) =
      Real.exp (-r₂) * Real.sinh (cuspTriLen θ r₁ r₂) / θ := by
  set u₁ := -2 * Real.exp (-r₁); set u₂ := -2 * Real.exp (-r₂)
  have hu₁ : u₁ ≠ 0 := by dsimp [u₁]; linarith [Real.exp_pos (-r₁)]
  have hu₂ : u₂ ≠ 0 := by dsimp [u₂]; linarith [Real.exp_pos (-r₂)]
  have hsinh_pos := sinh_cuspTriLen_pos hθ r₁ r₂
  have hsinh_sq : cuspTriCoshLenU θ u₁ u₂ ^ 2 - 1 = Real.sinh (cuspTriLen θ r₁ r₂) ^ 2 := by
    rw [cuspTriCoshLenU_neg_two_mul_exp_neg]
    have hid := Real.cosh_sq_sub_sinh_sq (cuspTriLen θ r₁ r₂)
    rw [cosh_cuspTriLen hθ r₁ r₂] at hid; linarith
  rw [← Real.sqrt_sq (by positivity : 0 ≤ Real.exp (-r₂) * Real.sinh (cuspTriLen θ r₁ r₂) / θ)]
  congr 1; rw [cuspTriCotLeftU_def]
  have := hθ.ne'
  calc 1 + ((-4 * θ ^ 2 - u₂ ^ 2 + u₁ ^ 2) / (4 * θ * u₁)) ^ 2
      = ((4 * θ * u₁) ^ 2 + (-4 * θ ^ 2 - u₂ ^ 2 + u₁ ^ 2) ^ 2) / (4 * θ * u₁) ^ 2 := by field_simp
    _ = 4 * u₁ ^ 2 * u₂ ^ 2 * Real.sinh (cuspTriLen θ r₁ r₂) ^ 2 / (4 * θ * u₁) ^ 2 := by
        rw [cuspTri_pythagorean_u hu₁ hu₂, hsinh_sq]
    _ = (Real.exp (-r₂) * Real.sinh (cuspTriLen θ r₁ r₂) / θ) ^ 2 := by
        dsimp [u₁, u₂]; have := Real.exp_ne_zero (-r₁); field_simp; ring

/-- Sine of $\beta_1$ in $r$-coordinates: $\sin \beta_1 = \frac{\theta e^{r_2}}{\sinh l_{12}}$. -/
theorem sin_cuspTriBetaLeft {θ : ℝ} (hθ : 0 < θ) (r₁ r₂ : ℝ) :
    Real.sin (cuspTriBetaLeft θ r₁ r₂) = θ * Real.exp r₂ / Real.sinh (cuspTriLen θ r₁ r₂) := by
  rw [cuspTriBetaLeft_def, cuspTriBetaLeftU_def, Real.sin_pi_div_two_sub, Real.cos_arctan,
    one_add_cot_sq_cuspTriBetaLeft hθ r₁ r₂, Real.exp_neg]
  have := (sinh_cuspTriLen_pos hθ r₁ r₂).ne'; have := hθ.ne'; have := Real.exp_ne_zero r₂
  field_simp

/-- Sine of $\beta_2$ in $r$-coordinates: $\sin \beta_2 = \frac{\theta e^{r_1}}{\sinh l_{12}}$. -/
theorem sin_cuspTriBetaRight {θ : ℝ} (hθ : 0 < θ) (r₁ r₂ : ℝ) :
    Real.sin (cuspTriBetaRight θ r₁ r₂) = θ * Real.exp r₁ / Real.sinh (cuspTriLen θ r₁ r₂) := by
  rw [cuspTriBetaRight_def, sin_cuspTriBetaLeft hθ r₂ r₁, cuspTriLen_comm]

/-- Left hyperbolic sine law $\sinh l_{12} \sin \beta_1 = \theta e^{r_2}$. -/
theorem sinh_cuspTriLen_mul_sin_cuspTriBetaLeft {θ : ℝ} (hθ : 0 < θ) (r₁ r₂ : ℝ) :
    Real.sinh (cuspTriLen θ r₁ r₂) * Real.sin (cuspTriBetaLeft θ r₁ r₂) = θ * Real.exp r₂ := by
  rw [sin_cuspTriBetaLeft hθ r₁ r₂]
  exact mul_div_cancel₀ _ (sinh_cuspTriLen_pos hθ r₁ r₂).ne'

/-- Right hyperbolic sine law $\sinh l_{12} \sin \beta_2 = \theta e^{r_1}$. -/
theorem sinh_cuspTriLen_mul_sin_cuspTriBetaRight {θ : ℝ} (hθ : 0 < θ) (r₁ r₂ : ℝ) :
    Real.sinh (cuspTriLen θ r₁ r₂) * Real.sin (cuspTriBetaRight θ r₁ r₂) = θ * Real.exp r₁ := by
  rw [sin_cuspTriBetaRight hθ r₁ r₂]
  exact mul_div_cancel₀ _ (sinh_cuspTriLen_pos hθ r₁ r₂).ne'

/-- Hyperbolic sine law in quotient form. -/
theorem sinh_cuspTriLen_eq_div_sin {θ : ℝ} (hθ : 0 < θ) (r₁ r₂ : ℝ) :
    Real.sinh (cuspTriLen θ r₁ r₂) = θ * Real.exp r₂ / Real.sin (cuspTriBetaLeft θ r₁ r₂) ∧
      Real.sinh (cuspTriLen θ r₁ r₂) =
        θ * Real.exp r₁ / Real.sin (cuspTriBetaRight θ r₁ r₂) :=
  ⟨eq_div_of_mul_eq (Real.sin_pos_of_mem_Ioo (cuspTriBetaLeft_mem_Ioo θ r₁ r₂)).ne'
      (sinh_cuspTriLen_mul_sin_cuspTriBetaLeft hθ r₁ r₂),
    eq_div_of_mul_eq (Real.sin_pos_of_mem_Ioo (cuspTriBetaRight_mem_Ioo θ r₁ r₂)).ne'
      (sinh_cuspTriLen_mul_sin_cuspTriBetaRight hθ r₁ r₂)⟩

/-- Hyperbolic cosine law for $\beta_1$:
$\cos \beta_1 = \frac{-e^{r_2} + e^{r_1} \cosh l_{12}}{e^{r_1} \sinh l_{12}}$. -/
theorem cos_cuspTriBetaLeft {θ : ℝ} (hθ : 0 < θ) (r₁ r₂ : ℝ) :
    Real.cos (cuspTriBetaLeft θ r₁ r₂) =
      (-Real.exp r₂ + Real.exp r₁ * Real.cosh (cuspTriLen θ r₁ r₂)) /
        (Real.exp r₁ * Real.sinh (cuspTriLen θ r₁ r₂)) := by
  have hs1 := (Real.sin_pos_of_mem_Ioo (cuspTriBetaLeft_mem_Ioo θ r₁ r₂)).ne'
  have hcos : Real.cos (cuspTriBetaLeft θ r₁ r₂) =
      Real.cot (cuspTriBetaLeft θ r₁ r₂) * Real.sin (cuspTriBetaLeft θ r₁ r₂) := by
    rw [Real.cot_eq_cos_div_sin, div_mul_cancel₀ _ hs1]
  rw [hcos, cot_cuspTriBetaLeft hθ r₁ r₂, sin_cuspTriBetaLeft hθ r₁ r₂, cosh_cuspTriLen hθ r₁ r₂,
    cuspTriCoshLen_def, Real.cosh_eq]
  have := (sinh_cuspTriLen_pos hθ r₁ r₂).ne'; have := hθ.ne'
  have := Real.exp_ne_zero r₁; have := Real.exp_ne_zero r₂
  have hn2 (x : ℝ) : Real.exp (-2 * x) = (Real.exp x ^ 2)⁻¹ := by
    rw [show -2 * x = -(x + x) by ring, Real.exp_neg, Real.exp_add, sq]
  rw [Real.exp_neg r₁, hn2 r₁, hn2 r₂, Real.exp_add r₁ r₂, Real.exp_sub r₁ r₂,
    neg_sub, Real.exp_sub r₂ r₁]
  field_simp; ring

/-- Hyperbolic cosine law for $\beta_2$:
$\cos \beta_2 = \frac{-e^{r_1} + e^{r_2} \cosh l_{12}}{e^{r_2} \sinh l_{12}}$. -/
theorem cos_cuspTriBetaRight {θ : ℝ} (hθ : 0 < θ) (r₁ r₂ : ℝ) :
    Real.cos (cuspTriBetaRight θ r₁ r₂) =
      (-Real.exp r₁ + Real.exp r₂ * Real.cosh (cuspTriLen θ r₁ r₂)) /
        (Real.exp r₂ * Real.sinh (cuspTriLen θ r₁ r₂)) := by
  rw [cuspTriBetaRight_def, cos_cuspTriBetaLeft hθ r₂ r₁, cuspTriLen_comm]

/-! ### 2. Boundary Limits of Generalized Angles -/

private lemma tendsto_pi_div_two_sub_arctan_zero {α : Type*} {l : Filter α} {f : α → ℝ}
    (hf : Tendsto f l atTop) :
    Tendsto (fun n ↦ Real.pi / 2 - Real.arctan (f n)) l (𝓝 0) := by
  have h := (tendsto_nhdsWithin_iff.mp Real.tendsto_arctan_atTop).1.comp hf
  simpa [sub_self] using (tendsto_const_nhds (x := Real.pi / 2)).sub h

private lemma tendsto_pi_div_two_sub_arctan_pi {α : Type*} {l : Filter α} {f : α → ℝ}
    (hf : Tendsto f l atBot) :
    Tendsto (fun n ↦ Real.pi / 2 - Real.arctan (f n)) l (𝓝 Real.pi) := by
  have h := (tendsto_nhdsWithin_iff.mp Real.tendsto_arctan_atBot).1.comp hf
  simpa [show Real.pi / 2 - -(Real.pi / 2) = Real.pi by ring] using
    (tendsto_const_nhds (x := Real.pi / 2)).sub h

/-- Quantitative lower bound on `cuspTriCotLeftU` near $u_1 = 0^-$ uniform in $u_2$. -/
lemma cuspTriCotLeftU_ge_of_neg_theta_le {θ u₁ : ℝ} (hθ : 0 < θ) (hu₁_lo : -θ ≤ u₁)
    (hu₁_hi : u₁ < 0) (u₂ : ℝ) :
    3 * θ / (-4 * u₁) ≤ cuspTriCotLeftU θ u₁ u₂ := by
  rw [cuspTriCotLeftU_def]
  have hd : 0 < -4 * θ * u₁ := by nlinarith
  have hid : (-4 * θ ^ 2 - u₂ ^ 2 + u₁ ^ 2) / (4 * θ * u₁) =
      (4 * θ ^ 2 + u₂ ^ 2 - u₁ ^ 2) / (-4 * θ * u₁) := by
    have : 4 * θ * u₁ ≠ 0 := by nlinarith
    field_simp; ring
  rw [hid, show 3 * θ / (-4 * u₁) = 3 * θ ^ 2 / (-4 * θ * u₁) by
    have := hθ.ne'; have := hu₁_hi.ne; field_simp]
  exact div_le_div_of_nonneg_right (by nlinarith [sq_nonneg u₂]) hd.le

private lemma exists_cuspTriBetaLeftU_lt_of_u_near_zero_aux {θ : ℝ} (hθ : 0 < θ)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ c < 0, ∀ u₁ ∈ Ioo c 0, ∀ u₂ : ℝ, cuspTriBetaLeftU θ u₁ u₂ < ε := by
  obtain ⟨M, hM⟩ := eventually_atTop.mp
    ((tendsto_order.mp (tendsto_pi_div_two_sub_arctan_zero tendsto_id)).2 ε hε)
  let M' := max M 1
  have hM'_pos : 0 < M' := lt_of_lt_of_le zero_lt_one (le_max_right M 1)
  refine ⟨max (-θ) (-3 * θ / (4 * M')),
    max_lt (neg_lt_zero.mpr hθ) (div_neg_of_neg_of_pos (by linarith) (by positivity)),
    fun u₁ hu₁ u₂ ↦ hM _ (le_trans (le_max_left M 1) (le_trans ?_
      (cuspTriCotLeftU_ge_of_neg_theta_le hθ (le_trans (le_max_left _ _) hu₁.1.le) hu₁.2 u₂)))⟩
  rw [le_div_iff₀ (by linarith [hu₁.2])]
  linarith [(div_lt_iff₀ (by positivity : (0 : ℝ) < 4 * M')).mp
    (lt_of_le_of_lt (le_max_right _ _) hu₁.1)]

/-- Uniform boundary barrier near $u_1 = 0^-$ for `cuspTriBetaLeftU`. -/
theorem exists_cuspTriBetaLeftU_lt_of_u_near_zero {θ : ℝ} (hθ : 0 < θ) {ε : ℝ} (hε : 0 < ε) :
    ∃ c < 0, ∀ u₁ ∈ Ioo c 0, ∀ u₂ < 0, cuspTriBetaLeftU θ u₁ u₂ < ε := by
  obtain ⟨c, hc, hb⟩ := exists_cuspTriBetaLeftU_lt_of_u_near_zero_aux hθ hε
  exact ⟨c, hc, fun u₁ hu₁ u₂ _ ↦ hb u₁ hu₁ u₂⟩

/-- Symmetric uniform boundary barrier near $u_2 = 0^-$ for `cuspTriBetaRightU`. -/
theorem exists_cuspTriBetaRightU_lt_of_u_near_zero {θ : ℝ} (hθ : 0 < θ) {ε : ℝ} (hε : 0 < ε) :
    ∃ c < 0, ∀ u₂ ∈ Ioo c 0, ∀ u₁ < 0, cuspTriBetaRightU θ u₁ u₂ < ε := by
  obtain ⟨c, hc, hb⟩ := exists_cuspTriBetaLeftU_lt_of_u_near_zero hθ hε
  exact ⟨c, hc, fun u₂ hu₂ u₁ hu₁ ↦ hb u₂ hu₂ u₁ hu₁⟩

/-- Boundary limit $\beta_1 \to 0$ as $u_1 \to 0^-$, uniformly in $u_2$. -/
theorem tendsto_cuspTriBetaLeftU_zero_of_left {α : Type*} {l : Filter α} {θ : ℝ} (hθ : 0 < θ)
    {u₁ u₂ : α → ℝ} (hu₁_zero : Tendsto u₁ l (𝓝 0)) (hu₁_neg : ∀ᶠ n in l, u₁ n < 0) :
    Tendsto (fun n ↦ cuspTriBetaLeftU θ (u₁ n) (u₂ n)) l (𝓝 0) := by
  refine tendsto_order.mpr ⟨fun b hb ↦ Eventually.of_forall fun n ↦
      lt_trans hb (cuspTriBetaLeftU_pos θ (u₁ n) (u₂ n)), fun ε hε ↦ ?_⟩
  obtain ⟨c, hc_neg, hbound⟩ := exists_cuspTriBetaLeftU_lt_of_u_near_zero_aux hθ hε
  filter_upwards [(tendsto_order.mp hu₁_zero).1 c hc_neg, hu₁_neg] with n hcn hn_neg
  exact hbound (u₁ n) ⟨hcn, hn_neg⟩ (u₂ n)

/-- Symmetric boundary limit $\beta_2 \to 0$ as $u_2 \to 0^-$, uniformly in $u_1$. -/
theorem tendsto_cuspTriBetaRightU_zero_of_right {α : Type*} {l : Filter α} {θ : ℝ} (hθ : 0 < θ)
    {u₁ u₂ : α → ℝ} (hu₂_zero : Tendsto u₂ l (𝓝 0)) (hu₂_neg : ∀ᶠ n in l, u₂ n < 0) :
    Tendsto (fun n ↦ cuspTriBetaRightU θ (u₁ n) (u₂ n)) l (𝓝 0) :=
  tendsto_cuspTriBetaLeftU_zero_of_left hθ hu₂_zero hu₂_neg

/-- Boundary limit $\beta_1 \to \pi$ as $u_1 \to -\infty$ and $u_2 \to t$. -/
theorem tendsto_cuspTriBetaLeftU_pi_of_atBot {α : Type*} {l : Filter α} {θ t : ℝ} (hθ : 0 < θ)
    {u₁ u₂ : α → ℝ} (hu₁ : Tendsto u₁ l atBot) (hu₂ : Tendsto u₂ l (𝓝 t)) :
    Tendsto (fun n ↦ cuspTriBetaLeftU θ (u₁ n) (u₂ n)) l (𝓝 Real.pi) := by
  refine tendsto_pi_div_two_sub_arctan_pi ?_
  have hcot_eq : ∀ᶠ n in l, cuspTriCotLeftU θ (u₁ n) (u₂ n) =
      u₁ n / (4 * θ) - (4 * θ ^ 2 + u₂ n ^ 2) / (4 * θ * u₁ n) := by
    filter_upwards [hu₁.eventually_lt_atBot 0] with n hn
    rw [cuspTriCotLeftU_def]; have := hθ.ne'; have := hn.ne; field_simp; ring
  refine Tendsto.congr' (EventuallyEq.symm hcot_eq) ?_
  have ht2 : Tendsto (fun n ↦ (4 * θ ^ 2 + u₂ n ^ 2) / (4 * θ * u₁ n)) l (𝓝 0) := by
    have hnum : Tendsto (fun n ↦ 4 * θ ^ 2 + u₂ n ^ 2) l (𝓝 (4 * θ ^ 2 + t ^ 2)) :=
      tendsto_const_nhds.add (hu₂.pow 2)
    have hden : Tendsto (fun n ↦ (4 * θ * u₁ n)⁻¹) l (𝓝 0) :=
      tendsto_inv_atBot_zero.comp (hu₁.const_mul_atBot (by positivity))
    simpa [div_eq_mul_inv] using hnum.mul hden
  exact (hu₁.atBot_div_const (by positivity)).atBot_add (by simpa using ht2.neg)

/-- Boundary limit $\beta_2 \to 0$ as $u_1 \to -\infty$ and $u_2 \to t < 0$. -/
theorem tendsto_cuspTriBetaRightU_zero_of_atBot {α : Type*} {l : Filter α} {θ t : ℝ} (hθ : 0 < θ)
    (ht : t < 0) {u₁ u₂ : α → ℝ} (hu₁ : Tendsto u₁ l atBot) (hu₂ : Tendsto u₂ l (𝓝 t)) :
    Tendsto (fun n ↦ cuspTriBetaRightU θ (u₁ n) (u₂ n)) l (𝓝 0) := by
  refine tendsto_pi_div_two_sub_arctan_zero (tendsto_atTop.mpr fun B ↦ ?_)
  let K := max 1 (max B 0 * (-8 * θ * t) + 4 * t ^ 2)
  have hK_pos : 0 < K := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  filter_upwards [hu₁.eventually_lt_atBot (-Real.sqrt K),
    (tendsto_order.mp hu₂).2 (t / 2) (by linarith),
    (tendsto_order.mp hu₂).1 (2 * t) (by linarith)] with n hn1 hn2_hi hn2_lo
  rw [cuspTriCotRightU_def]
  have hd_pos : 0 < -4 * θ * u₂ n := by nlinarith
  have hid : (-4 * θ ^ 2 - u₁ n ^ 2 + u₂ n ^ 2) / (4 * θ * u₂ n) =
      (4 * θ ^ 2 + u₁ n ^ 2 - u₂ n ^ 2) / (-4 * θ * u₂ n) := by
    have : 4 * θ * u₂ n ≠ 0 := by nlinarith
    field_simp; ring
  rw [hid, le_div_iff₀ hd_pos]
  have hsq1 : K ≤ u₁ n ^ 2 := by
    have hle := pow_le_pow_left₀ (Real.sqrt_nonneg K) (by linarith : Real.sqrt K ≤ -u₁ n) 2
    rwa [Real.sq_sqrt hK_pos.le, neg_sq] at hle
  have hB_le : B * (-4 * θ * u₂ n) ≤ max B 0 * (-8 * θ * t) :=
    (mul_le_mul_of_nonneg_right (le_max_left B 0) hd_pos.le).trans
      (mul_le_mul_of_nonneg_left (by nlinarith) (le_max_right B 0))
  nlinarith [le_max_right 1 (max B 0 * (-8 * θ * t) + 4 * t ^ 2), sq_nonneg θ]

/-- Symmetric boundary limit $\beta_2 \to \pi$ as $u_2 \to -\infty$ and $u_1 \to t$. -/
theorem tendsto_cuspTriBetaRightU_pi_of_atBot {α : Type*} {l : Filter α} {θ t : ℝ} (hθ : 0 < θ)
    {u₁ u₂ : α → ℝ} (hu₁ : Tendsto u₁ l (𝓝 t)) (hu₂ : Tendsto u₂ l atBot) :
    Tendsto (fun n ↦ cuspTriBetaRightU θ (u₁ n) (u₂ n)) l (𝓝 Real.pi) :=
  tendsto_cuspTriBetaLeftU_pi_of_atBot hθ hu₂ hu₁

/-- Symmetric boundary limit $\beta_1 \to 0$ as $u_2 \to -\infty$ and $u_1 \to t < 0$. -/
theorem tendsto_cuspTriBetaLeftU_zero_of_atBot {α : Type*} {l : Filter α} {θ t : ℝ} (hθ : 0 < θ)
    (ht : t < 0) {u₁ u₂ : α → ℝ} (hu₁ : Tendsto u₁ l (𝓝 t)) (hu₂ : Tendsto u₂ l atBot) :
    Tendsto (fun n ↦ cuspTriBetaLeftU θ (u₁ n) (u₂ n)) l (𝓝 0) :=
  tendsto_cuspTriBetaRightU_zero_of_atBot hθ ht hu₂ hu₁

/-- Exact rational formula for $\cot(\beta_1 + \beta_2)$ on $\theta > 0$, $u_1 < 0$, $u_2 < 0$. -/
theorem cot_cuspTriBetaU_add {θ u₁ u₂ : ℝ} (hθ : 0 < θ) (hu₁ : u₁ < 0) (hu₂ : u₂ < 0) :
    Real.cot (cuspTriBetaLeftU θ u₁ u₂ + cuspTriBetaRightU θ u₁ u₂) =
      ((u₁ + u₂) ^ 2 * (u₁ - u₂) ^ 2 + 16 * θ ^ 2 * u₁ * u₂ - 16 * θ ^ 4) /
        (4 * θ * (u₁ + u₂) * (4 * θ ^ 2 + (u₁ - u₂) ^ 2)) := by
  set β₁ := cuspTriBetaLeftU θ u₁ u₂; set β₂ := cuspTriBetaRightU θ u₁ u₂
  have hs1 := (Real.sin_pos_of_mem_Ioo (cuspTriBetaLeftU_mem_Ioo θ u₁ u₂)).ne'
  have hs2 := (Real.sin_pos_of_mem_Ioo (cuspTriBetaRightU_mem_Ioo θ u₁ u₂)).ne'
  have hcot_add : Real.cot (β₁ + β₂) =
      (Real.cot β₁ * Real.cot β₂ - 1) / (Real.cot β₁ + Real.cot β₂) := by
    have hc1 : Real.cos β₁ = Real.cot β₁ * Real.sin β₁ := by
      rw [Real.cot_eq_cos_div_sin, div_mul_cancel₀ _ hs1]
    have hc2 : Real.cos β₂ = Real.cot β₂ * Real.sin β₂ := by
      rw [Real.cot_eq_cos_div_sin, div_mul_cancel₀ _ hs2]
    calc Real.cot (β₁ + β₂)
        = (Real.cot β₁ * Real.cot β₂ - 1) * (Real.sin β₁ * Real.sin β₂) /
            ((Real.cot β₁ + Real.cot β₂) * (Real.sin β₁ * Real.sin β₂)) := by
          rw [Real.cot_eq_cos_div_sin, Real.cos_add, Real.sin_add, hc1, hc2]; congr 1 <;> ring
      _ = (Real.cot β₁ * Real.cot β₂ - 1) / (Real.cot β₁ + Real.cot β₂) :=
          mul_div_mul_right _ _ (mul_ne_zero hs1 hs2)
  have hprod_sub : Real.cot β₁ * Real.cot β₂ - 1 =
      ((u₁ + u₂) ^ 2 * (u₁ - u₂) ^ 2 + 16 * θ ^ 2 * u₁ * u₂ - 16 * θ ^ 4) /
        (-(16 * θ ^ 2 * u₁ * u₂)) := by
    rw [cot_cuspTriBetaLeftU, cot_cuspTriBetaRightU]
    have := hθ.ne'; have := hu₁.ne; have := hu₂.ne; field_simp; ring
  have hsum_cot : Real.cot β₁ + Real.cot β₂ =
      (-(u₁ + u₂) * (4 * θ ^ 2 + (u₁ - u₂) ^ 2)) / (4 * θ * u₁ * u₂) := by
    rw [cot_cuspTriBetaLeftU, cot_cuspTriBetaRightU, ← cuspTriCotLeftU_def, ← cuspTriCotRightU_def]
    exact cuspTriCotLeftU_add_rightU hθ.ne' hu₁.ne hu₂.ne
  rw [hcot_add, hprod_sub, hsum_cot]
  have := hθ.ne'; have := hu₁.ne; have := hu₂.ne
  have : u₁ + u₂ ≠ 0 := by linarith
  have : 4 * θ ^ 2 + (u₁ - u₂) ^ 2 ≠ 0 := (by positivity : 0 < 4 * θ ^ 2 + (u₁ - u₂) ^ 2).ne'
  field_simp; ring

private lemma angle_eq_pi_div_two_sub_arctan_cot {x : ℝ} (hx : x ∈ Ioo 0 Real.pi) :
    x = Real.pi / 2 - Real.arctan (Real.cot x) := by
  have htan : Real.tan (Real.pi / 2 - x) = Real.cot x := by
    rw [Real.tan_eq_sin_div_cos, Real.sin_pi_div_two_sub, Real.cos_pi_div_two_sub,
      Real.cot_eq_cos_div_sin]
  have harc : Real.arctan (Real.cot x) = Real.pi / 2 - x := by
    rw [← htan, Real.arctan_tan (by linarith [hx.2]) (by linarith [hx.1])]
  linarith

/-- Boundary limit $\beta_1 + \beta_2 \to \pi$ when both $u_1 \to -\infty$ and $u_2 \to -\infty$. -/
theorem tendsto_cuspTriBetaU_add_pi_of_atBot {α : Type*} {l : Filter α} {θ : ℝ} (hθ : 0 < θ)
    {u₁ u₂ : α → ℝ} (hu₁ : Tendsto u₁ l atBot) (hu₂ : Tendsto u₂ l atBot) :
    Tendsto (fun n ↦ cuspTriBetaLeftU θ (u₁ n) (u₂ n) + cuspTriBetaRightU θ (u₁ n) (u₂ n))
      l (𝓝 Real.pi) := by
  have hev : ∀ᶠ n in l,
      cuspTriBetaLeftU θ (u₁ n) (u₂ n) + cuspTriBetaRightU θ (u₁ n) (u₂ n) =
        Real.pi / 2 - Real.arctan
          (Real.cot (cuspTriBetaLeftU θ (u₁ n) (u₂ n) + cuspTriBetaRightU θ (u₁ n) (u₂ n))) := by
    filter_upwards [hu₁.eventually_lt_atBot 0, hu₂.eventually_lt_atBot 0] with n hn1 hn2
    exact angle_eq_pi_div_two_sub_arctan_cot
      ⟨add_pos (cuspTriBetaLeftU_pos θ _ _) (cuspTriBetaRightU_pos θ _ _),
        cuspTriBetaLeftU_add_rightU_lt_pi hθ hn1 hn2⟩
  refine Tendsto.congr' (EventuallyEq.symm hev)
    (tendsto_pi_div_two_sub_arctan_pi (tendsto_atBot.mpr fun B ↦ ?_))
  let M := max (max 1 (4 * θ)) (8 * θ * (-B) + 8 * θ ^ 2 + 1)
  have hM1 : 1 ≤ M := le_trans (le_max_left 1 (4 * θ)) (le_max_left _ _)
  have hM_theta : 4 * θ ≤ M := le_trans (le_max_right 1 (4 * θ)) (le_max_left _ _)
  have hM_bound : 8 * θ * (-B) + 8 * θ ^ 2 + 1 ≤ M := le_max_right _ _
  have hM_pos : 0 < M := lt_of_lt_of_le zero_lt_one hM1
  filter_upwards [hu₁.eventually_lt_atBot (-M), hu₂.eventually_lt_atBot (-M)] with n hn1 hn2
  rw [cot_cuspTriBetaU_add hθ (lt_trans hn1 (neg_lt_zero.mpr hM_pos))
    (lt_trans hn2 (neg_lt_zero.mpr hM_pos))]
  set s := u₁ n + u₂ n; set d := 4 * θ ^ 2 + (u₁ n - u₂ n) ^ 2
  have hs_lt : s < -2 * M := by linarith
  have hd_pos : 0 < d := by positivity
  have hden_neg : 4 * θ * s * d < 0 :=
    mul_neg_of_neg_of_pos (mul_neg_of_pos_of_neg (by positivity) (by linarith)) hd_pos
  have hprod_ge : (-s) * (M / 2) ≤ u₁ n * u₂ n := by
    rw [show -s = -u₁ n + -u₂ n by ring]; nlinarith
  have hnum_pos_bound : 2 * M * (-s) * d - 16 * θ ^ 4 ≤
      s ^ 2 * (u₁ n - u₂ n) ^ 2 + 16 * θ ^ 2 * u₁ n * u₂ n - 16 * θ ^ 4 := by
    have ht1 := mul_le_mul_of_nonneg_right (by nlinarith : 2 * M * (-s) ≤ s ^ 2)
      (sq_nonneg (u₁ n - u₂ n))
    have ht2 := mul_le_mul_of_nonneg_left hprod_ge (by positivity : (0 : ℝ) ≤ 16 * θ ^ 2)
    dsimp only [d]; linarith
  rw [div_le_iff_of_neg hden_neg]
  have hd_ge : 4 * θ ^ 2 ≤ d := by dsimp only [d]; linarith [sq_nonneg (u₁ n - u₂ n)]
  have h16 : 16 * θ ^ 4 ≤ M * (-s) * d := by
    have hMs : 32 * θ ^ 2 ≤ M * (-s) := by nlinarith
    have := mul_le_mul hMs hd_ge (by positivity) (le_trans (by positivity) hMs)
    nlinarith
  have hmain : B * (4 * θ * s * d) ≤ M * (-s) * d := by
    have := mul_le_mul_of_nonneg_right (by nlinarith : -4 * θ * B ≤ M)
      (mul_pos (by linarith : 0 < -s) hd_pos).le
    linarith
  linarith

/-! ### 3. Angle-Variation Formulas, Negative-Definite Jacobian, and Potential -/

/-- Off-diagonal derivative weight $w = \frac{\partial \beta_1}{\partial u_2}
= \frac{\partial \beta_2}{\partial u_1}$ in $u$-coordinates. -/
noncomputable def cuspTriWeightU (θ u₁ u₂ : ℝ) : ℝ :=
  2 * θ / (u₁ * u₂ * (cuspTriCoshLenU θ u₁ u₂ ^ 2 - 1))

lemma cuspTriWeightU_def (θ u₁ u₂ : ℝ) :
    cuspTriWeightU θ u₁ u₂ = 2 * θ / (u₁ * u₂ * (cuspTriCoshLenU θ u₁ u₂ ^ 2 - 1)) := rfl

private lemma cuspTriWeightU_comm (θ u₁ u₂ : ℝ) :
    cuspTriWeightU θ u₁ u₂ = cuspTriWeightU θ u₂ u₁ := by
  rw [cuspTriWeightU_def, cuspTriWeightU_def, mul_comm u₁ u₂, cuspTriCoshLenU_comm]

/-- Rational-function expression for `cuspTriWeightU` on `(-∞, 0)²`. -/
lemma cuspTriWeightU_eq_rational {θ u₁ u₂ : ℝ} (hθ : 0 < θ) (hu₁ : u₁ < 0) (hu₂ : u₂ < 0) :
    cuspTriWeightU θ u₁ u₂ =
      8 * θ * u₁ * u₂ / ((4 * θ * u₁) ^ 2 + (-4 * θ ^ 2 - u₂ ^ 2 + u₁ ^ 2) ^ 2) := by
  rw [cuspTriWeightU_def, cuspTri_pythagorean_u hu₁.ne hu₂.ne]
  have := hu₁.ne; have := hu₂.ne
  have : cuspTriCoshLenU θ u₁ u₂ ^ 2 - 1 ≠ 0 := by nlinarith [one_lt_cuspTriCoshLenU hθ hu₁ hu₂]
  field_simp; ring

/-- Strict positivity of `cuspTriWeightU` on $\theta > 0$, $u_1 < 0$, $u_2 < 0$. -/
theorem cuspTriWeightU_pos {θ u₁ u₂ : ℝ} (hθ : 0 < θ) (hu₁ : u₁ < 0) (hu₂ : u₂ < 0) :
    0 < cuspTriWeightU θ u₁ u₂ := by
  rw [cuspTriWeightU_def]
  have hp : 0 < u₁ * u₂ := mul_pos_of_neg_of_neg hu₁ hu₂
  have hsq : 0 < cuspTriCoshLenU θ u₁ u₂ ^ 2 - 1 := by nlinarith [one_lt_cuspTriCoshLenU hθ hu₁ hu₂]
  positivity

/-- Representation of `cuspTriWeightU` in $r$-coordinates:
$w = \frac{\theta e^{r_1 + r_2}}{2 \sinh^2 l_{12}}$. -/
theorem cuspTriWeightU_neg_two_mul_exp_neg {θ : ℝ} (hθ : 0 < θ) (r₁ r₂ : ℝ) :
    cuspTriWeightU θ (-2 * Real.exp (-r₁)) (-2 * Real.exp (-r₂)) =
      θ * Real.exp (r₁ + r₂) / (2 * Real.sinh (cuspTriLen θ r₁ r₂) ^ 2) := by
  rw [cuspTriWeightU_def, cuspTriCoshLenU_neg_two_mul_exp_neg]
  have hsinh_sq : cuspTriCoshLen θ r₁ r₂ ^ 2 - 1 = Real.sinh (cuspTriLen θ r₁ r₂) ^ 2 := by
    have hid := Real.cosh_sq_sub_sinh_sq (cuspTriLen θ r₁ r₂)
    rw [cosh_cuspTriLen hθ r₁ r₂] at hid; linarith
  rw [hsinh_sq]
  have := (sinh_cuspTriLen_pos hθ r₁ r₂).ne'
  have := Real.exp_ne_zero (-r₁); have := Real.exp_ne_zero (-r₂)
  rw [show Real.exp (r₁ + r₂) = (Real.exp (-r₁) * Real.exp (-r₂))⁻¹ by
    rw [← Real.exp_add, ← Real.exp_neg]; congr 1; ring]
  field_simp

/-- Fréchet derivative of `(u₁, u₂) ↦ cuspTriBetaLeftU θ u₁ u₂` on $(-\infty, 0)^2$. -/
theorem hasFDerivAt_cuspTriBetaLeftU {θ : ℝ} (hθ : 0 < θ) {p : ℝ × ℝ}
    (hp₁ : p.1 < 0) (hp₂ : p.2 < 0) :
    HasFDerivAt (fun q : ℝ × ℝ ↦ cuspTriBetaLeftU θ q.1 q.2)
      ((-cuspTriCoshLenU θ p.1 p.2 * cuspTriWeightU θ p.1 p.2) •
          ContinuousLinearMap.fst ℝ ℝ ℝ +
        cuspTriWeightU θ p.1 p.2 • ContinuousLinearMap.snd ℝ ℝ ℝ) p := by
  set fst : ℝ × ℝ →L[ℝ] ℝ := ContinuousLinearMap.fst ℝ ℝ ℝ
  set snd : ℝ × ℝ →L[ℝ] ℝ := ContinuousLinearMap.snd ℝ ℝ ℝ
  have h1 : HasFDerivAt (fun q : ℝ × ℝ ↦ q.1) fst p := fst.hasFDerivAt
  have h2 : HasFDerivAt (fun q : ℝ × ℝ ↦ q.2) snd p := snd.hasFDerivAt
  have hnum : HasFDerivAt (fun q : ℝ × ℝ ↦ -4 * θ ^ 2 - q.2 ^ 2 + q.1 ^ 2)
      ((2 * p.1) • fst - (2 * p.2) • snd) p := by
    have hs : HasFDerivAt (fun q : ℝ × ℝ ↦ -4 * θ ^ 2 - q.2 * q.2 + q.1 * q.1) _ p :=
      ((hasFDerivAt_const (-4 * θ ^ 2) p).sub (h2.mul h2)).add (h1.mul h1)
    have hs' : HasFDerivAt (fun q : ℝ × ℝ ↦ -4 * θ ^ 2 - q.2 ^ 2 + q.1 ^ 2) _ p :=
      hs.congr_of_eventuallyEq (Eventually.of_forall fun q : ℝ × ℝ ↦ by dsimp only; ring)
    exact hs'.congr_fderiv (ContinuousLinearMap.ext fun v ↦ by simp [fst, snd]; ring)
  have hden_ne : 4 * θ * p.1 ≠ 0 := mul_ne_zero (by positivity) hp₁.ne
  have hcot_mul : HasFDerivAt
      (fun q : ℝ × ℝ ↦ (-4 * θ ^ 2 - q.2 ^ 2 + q.1 ^ 2) * (4 * θ * q.1)⁻¹) _ p :=
    hnum.mul ((hasDerivAt_inv hden_ne).comp_hasFDerivAt p (h1.const_mul (4 * θ)))
  have hcot : HasFDerivAt (fun q : ℝ × ℝ ↦ cuspTriCotLeftU θ q.1 q.2) _ p :=
    hcot_mul.congr_of_eventuallyEq
      (Eventually.of_forall fun q : ℝ × ℝ ↦ by simp only [cuspTriCotLeftU_def, div_eq_mul_inv])
  have harc := (Real.hasDerivAt_arctan (cuspTriCotLeftU θ p.1 p.2)).comp_hasFDerivAt p hcot
  have hbeta : HasFDerivAt (fun q : ℝ × ℝ ↦ cuspTriBetaLeftU θ q.1 q.2) _ p :=
    (hasFDerivAt_const (Real.pi / 2) p).sub harc
  refine hbeta.congr_fderiv (ContinuousLinearMap.ext fun v ↦ ?_)
  simp only [fst, snd, add_apply, sub_apply, smul_apply, neg_apply,
    ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', smul_eq_mul, zero_sub]
  rw [cuspTriWeightU_eq_rational hθ hp₁ hp₂, cuspTriCoshLenU_def, cuspTriCotLeftU_def]
  have := hθ.ne'; have := hp₁.ne; have := hp₂.ne
  have : (4 * θ * p.1) ^ 2 + (-4 * θ ^ 2 - p.2 ^ 2 + p.1 ^ 2) ^ 2 ≠ 0 := by
    have := sq_pos_of_ne_zero hden_ne; positivity
  field_simp; ring

/-- Fréchet derivative of `(u₁, u₂) ↦ cuspTriBetaRightU θ u₁ u₂` on $(-\infty, 0)^2$. -/
theorem hasFDerivAt_cuspTriBetaRightU {θ : ℝ} (hθ : 0 < θ) {p : ℝ × ℝ}
    (hp₁ : p.1 < 0) (hp₂ : p.2 < 0) :
    HasFDerivAt (fun q : ℝ × ℝ ↦ cuspTriBetaRightU θ q.1 q.2)
      (cuspTriWeightU θ p.1 p.2 • ContinuousLinearMap.fst ℝ ℝ ℝ +
        (-cuspTriCoshLenU θ p.1 p.2 * cuspTriWeightU θ p.1 p.2) •
          ContinuousLinearMap.snd ℝ ℝ ℝ) p := by
  let swapCLM : ℝ × ℝ →L[ℝ] ℝ × ℝ :=
    (ContinuousLinearMap.snd ℝ ℝ ℝ).prod (ContinuousLinearMap.fst ℝ ℝ ℝ)
  have hcomp : HasFDerivAt (fun q : ℝ × ℝ ↦ cuspTriBetaRightU θ q.1 q.2) _ p :=
    ((hasFDerivAt_cuspTriBetaLeftU hθ (p := (p.2, p.1)) hp₂ hp₁).comp p
      swapCLM.hasFDerivAt).congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ rfl)
  refine hcomp.congr_fderiv (ContinuousLinearMap.ext fun v ↦ ?_)
  simp only [swapCLM, ContinuousLinearMap.comp_apply, add_apply, smul_apply,
    ContinuousLinearMap.prod_apply, ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd',
    smul_eq_mul]
  rw [cuspTriCoshLenU_comm θ p.2 p.1, cuspTriWeightU_comm θ p.2 p.1]; ring

private lemma continuousOn_cuspTriWeightU_quadrant {θ : ℝ} (hθ : 0 < θ) :
    ContinuousOn (fun p : ℝ × ℝ ↦ cuspTriWeightU θ p.1 p.2) {p : ℝ × ℝ | p.1 < 0 ∧ p.2 < 0} := by
  let U := {p : ℝ × ℝ | p.1 < 0 ∧ p.2 < 0}
  have hn : ContinuousOn (fun p : ℝ × ℝ ↦ 8 * θ * p.1 * p.2) U :=
    (continuousOn_const.mul continuousOn_fst).mul continuousOn_snd
  have hd : ContinuousOn
      (fun p : ℝ × ℝ ↦ (4 * θ * p.1) ^ 2 + (-4 * θ ^ 2 - p.2 ^ 2 + p.1 ^ 2) ^ 2) U :=
    ((continuousOn_const.mul continuousOn_fst).pow 2).add
      (((continuousOn_const.sub (continuousOn_snd.pow 2)).add (continuousOn_fst.pow 2)).pow 2)
  refine (hn.div hd fun p hp ↦ ?_).congr fun p hp ↦ cuspTriWeightU_eq_rational hθ hp.1 hp.2
  have := sq_pos_of_ne_zero (mul_ne_zero (by positivity : 4 * θ ≠ 0) hp.1.ne); positivity

private lemma continuousOn_cuspTriCoshLenU_quadrant (θ : ℝ) :
    ContinuousOn (fun p : ℝ × ℝ ↦ cuspTriCoshLenU θ p.1 p.2)
      {p : ℝ × ℝ | p.1 < 0 ∧ p.2 < 0} := by
  have h1 : ContinuousOn (fun p : ℝ × ℝ ↦ 2 * θ ^ 2 / (p.1 * p.2))
      {p : ℝ × ℝ | p.1 < 0 ∧ p.2 < 0} :=
    continuousOn_const.div (continuousOn_fst.mul continuousOn_snd)
      fun _ hp ↦ mul_ne_zero hp.1.ne hp.2.ne
  have h2 : ContinuousOn (fun p : ℝ × ℝ ↦ p.1 / p.2) {p : ℝ × ℝ | p.1 < 0 ∧ p.2 < 0} :=
    continuousOn_fst.div continuousOn_snd fun _ hp ↦ hp.2.ne
  have h3 : ContinuousOn (fun p : ℝ × ℝ ↦ p.2 / p.1) {p : ℝ × ℝ | p.1 < 0 ∧ p.2 < 0} :=
    continuousOn_snd.div continuousOn_fst fun _ hp ↦ hp.1.ne
  exact h1.add ((h2.add h3).div_const 2)

/-- Continuous differentiability (`ContDiffOn ℝ 1`) of `(u₁, u₂) ↦ cuspTriBetaLeftU θ u₁ u₂` on
`{p | p.1 < 0 ∧ p.2 < 0}` for $\theta > 0$. -/
theorem contDiffOn_cuspTriBetaLeftU {θ : ℝ} (hθ : 0 < θ) :
    ContDiffOn ℝ 1 (fun p : ℝ × ℝ ↦ cuspTriBetaLeftU θ p.1 p.2)
      {p : ℝ × ℝ | p.1 < 0 ∧ p.2 < 0} := by
  have hopen : IsOpen {p : ℝ × ℝ | p.1 < 0 ∧ p.2 < 0} :=
    (isOpen_lt continuous_fst continuous_const).inter (isOpen_lt continuous_snd continuous_const)
  rw [show (1 : WithTop ℕ∞) = (0 : ℕ) + 1 from rfl, contDiffOn_succ_iff_fderiv_of_isOpen hopen]
  refine ⟨fun p hp ↦
    (hasFDerivAt_cuspTriBetaLeftU hθ hp.1 hp.2).differentiableAt.differentiableWithinAt,
    by simp, ?_⟩
  change ContDiffOn ℝ 0 _ _; rw [contDiffOn_zero]
  have hw := continuousOn_cuspTriWeightU_quadrant hθ
  have hc := continuousOn_cuspTriCoshLenU_quadrant θ
  exact (((hc.neg.mul hw).smul continuousOn_const).add (hw.smul continuousOn_const)).congr
    fun p hp ↦ (hasFDerivAt_cuspTriBetaLeftU hθ hp.1 hp.2).fderiv

/-- Continuous differentiability (`ContDiffOn ℝ 1`) of `(u₁, u₂) ↦ cuspTriBetaRightU θ u₁ u₂` on
`{p | p.1 < 0 ∧ p.2 < 0}` for $\theta > 0$. -/
theorem contDiffOn_cuspTriBetaRightU {θ : ℝ} (hθ : 0 < θ) :
    ContDiffOn ℝ 1 (fun p : ℝ × ℝ ↦ cuspTriBetaRightU θ p.1 p.2)
      {p : ℝ × ℝ | p.1 < 0 ∧ p.2 < 0} := by
  have hopen : IsOpen {p : ℝ × ℝ | p.1 < 0 ∧ p.2 < 0} :=
    (isOpen_lt continuous_fst continuous_const).inter (isOpen_lt continuous_snd continuous_const)
  rw [show (1 : WithTop ℕ∞) = (0 : ℕ) + 1 from rfl, contDiffOn_succ_iff_fderiv_of_isOpen hopen]
  refine ⟨fun p hp ↦
    (hasFDerivAt_cuspTriBetaRightU hθ hp.1 hp.2).differentiableAt.differentiableWithinAt,
    by simp, ?_⟩
  change ContDiffOn ℝ 0 _ _; rw [contDiffOn_zero]
  have hw := continuousOn_cuspTriWeightU_quadrant hθ
  have hc := continuousOn_cuspTriCoshLenU_quadrant θ
  exact ((hw.smul continuousOn_const).add ((hc.neg.mul hw).smul continuousOn_const)).congr
    fun p hp ↦ (hasFDerivAt_cuspTriBetaRightU hθ hp.1 hp.2).fderiv

/-- Partial derivative $\frac{\partial \beta_1}{\partial u_1} = -\cosh l_{12} \cdot w$. -/
theorem hasDerivAt_cuspTriBetaLeftU_left {θ u₁ u₂ : ℝ}
    (hθ : 0 < θ) (hu₁ : u₁ < 0) (hu₂ : u₂ < 0) :
    HasDerivAt (fun s ↦ cuspTriBetaLeftU θ s u₂)
      (-cuspTriCoshLenU θ u₁ u₂ * cuspTriWeightU θ u₁ u₂) u₁ := by
  have hf := ((hasFDerivAt_cuspTriBetaLeftU hθ (p := (u₁, u₂)) hu₁ hu₂).comp u₁
    (hasFDerivAt_prodMk_left u₁ u₂)).hasDerivAt
  exact (hf.congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ rfl)).congr_deriv (by simp)

/-- Partial derivative $\frac{\partial \beta_1}{\partial u_2} = w$. -/
theorem hasDerivAt_cuspTriBetaLeftU_right {θ u₁ u₂ : ℝ}
    (hθ : 0 < θ) (hu₁ : u₁ < 0) (hu₂ : u₂ < 0) :
    HasDerivAt (fun t ↦ cuspTriBetaLeftU θ u₁ t) (cuspTriWeightU θ u₁ u₂) u₂ := by
  have hf := ((hasFDerivAt_cuspTriBetaLeftU hθ (p := (u₁, u₂)) hu₁ hu₂).comp u₂
    (hasFDerivAt_prodMk_right u₁ u₂)).hasDerivAt
  exact (hf.congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ rfl)).congr_deriv (by simp)

/-- Partial derivative $\frac{\partial \beta_2}{\partial u_1} = w$. -/
theorem hasDerivAt_cuspTriBetaRightU_left {θ u₁ u₂ : ℝ}
    (hθ : 0 < θ) (hu₁ : u₁ < 0) (hu₂ : u₂ < 0) :
    HasDerivAt (fun s ↦ cuspTriBetaRightU θ s u₂) (cuspTriWeightU θ u₁ u₂) u₁ := by
  have hf := ((hasFDerivAt_cuspTriBetaRightU hθ (p := (u₁, u₂)) hu₁ hu₂).comp u₁
    (hasFDerivAt_prodMk_left u₁ u₂)).hasDerivAt
  exact (hf.congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ rfl)).congr_deriv (by simp)

/-- Partial derivative $\frac{\partial \beta_2}{\partial u_2} = -\cosh l_{12} \cdot w$. -/
theorem hasDerivAt_cuspTriBetaRightU_right {θ u₁ u₂ : ℝ}
    (hθ : 0 < θ) (hu₁ : u₁ < 0) (hu₂ : u₂ < 0) :
    HasDerivAt (fun t ↦ cuspTriBetaRightU θ u₁ t)
      (-cuspTriCoshLenU θ u₁ u₂ * cuspTriWeightU θ u₁ u₂) u₂ := by
  have hf := ((hasFDerivAt_cuspTriBetaRightU hθ (p := (u₁, u₂)) hu₁ hu₂).comp u₂
    (hasFDerivAt_prodMk_right u₁ u₂)).hasDerivAt
  exact (hf.congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ rfl)).congr_deriv (by simp)

/-- Symmetry of mixed angle derivatives: $\frac{\partial \beta_1}{\partial u_2}
= \frac{\partial \beta_2}{\partial u_1}$ on $(-\infty, 0)^2$. -/
theorem deriv_cuspTriBetaLeftU_right_eq_deriv_rightU_left {θ u₁ u₂ : ℝ}
    (hθ : 0 < θ) (hu₁ : u₁ < 0) (hu₂ : u₂ < 0) :
    deriv (fun t ↦ cuspTriBetaLeftU θ u₁ t) u₂ =
      deriv (fun s ↦ cuspTriBetaRightU θ s u₂) u₁ := by
  rw [(hasDerivAt_cuspTriBetaLeftU_right hθ hu₁ hu₂).deriv,
    (hasDerivAt_cuspTriBetaRightU_left hθ hu₁ hu₂).deriv]

/-- Left Glickenstein–Thomas variational formula:
$\frac{\partial \beta_1}{\partial u_1} = -\cosh l_{12} \frac{\partial \beta_1}{\partial u_2}$. -/
theorem deriv_cuspTriBetaLeftU_left_eq_neg_cosh_mul {θ u₁ u₂ : ℝ}
    (hθ : 0 < θ) (hu₁ : u₁ < 0) (hu₂ : u₂ < 0) :
    deriv (fun s ↦ cuspTriBetaLeftU θ s u₂) u₁ =
      -cuspTriCoshLenU θ u₁ u₂ * deriv (fun t ↦ cuspTriBetaLeftU θ u₁ t) u₂ := by
  rw [(hasDerivAt_cuspTriBetaLeftU_left hθ hu₁ hu₂).deriv,
    (hasDerivAt_cuspTriBetaLeftU_right hθ hu₁ hu₂).deriv]

/-- Right Glickenstein–Thomas variational formula:
$\frac{\partial \beta_2}{\partial u_2} = -\cosh l_{12} \frac{\partial \beta_2}{\partial u_1}$. -/
theorem deriv_cuspTriBetaRightU_right_eq_neg_cosh_mul {θ u₁ u₂ : ℝ}
    (hθ : 0 < θ) (hu₁ : u₁ < 0) (hu₂ : u₂ < 0) :
    deriv (fun t ↦ cuspTriBetaRightU θ u₁ t) u₂ =
      -cuspTriCoshLenU θ u₁ u₂ * deriv (fun s ↦ cuspTriBetaRightU θ s u₂) u₁ := by
  rw [(hasDerivAt_cuspTriBetaRightU_right hθ hu₁ hu₂).deriv,
    (hasDerivAt_cuspTriBetaRightU_left hθ hu₁ hu₂).deriv]

/-- Partial derivative of $\beta_1$ in $r_1$:
$\frac{\partial \beta_1}{\partial r_1} = -\frac{\theta e^{r_2} \cosh l_{12}}{\sinh^2 l_{12}}$. -/
theorem hasDerivAt_cuspTriBetaLeft_left {θ : ℝ} (hθ : 0 < θ) (r₁ r₂ : ℝ) :
    HasDerivAt (fun s ↦ cuspTriBetaLeft θ s r₂)
      (-θ * Real.exp r₂ * Real.cosh (cuspTriLen θ r₁ r₂) / Real.sinh (cuspTriLen θ r₁ r₂) ^ 2)
      r₁ := by
  have hu : HasDerivAt (fun s : ℝ ↦ -2 * Real.exp (-s)) (2 * Real.exp (-r₁)) r₁ :=
    (((Real.hasDerivAt_exp (-r₁)).comp r₁ (hasDerivAt_neg r₁)).const_mul (-2)).congr_deriv (by ring)
  have hu₁ : -2 * Real.exp (-r₁) < 0 := by linarith [Real.exp_pos (-r₁)]
  have hu₂ : -2 * Real.exp (-r₂) < 0 := by linarith [Real.exp_pos (-r₂)]
  refine (((hasDerivAt_cuspTriBetaLeftU_left hθ hu₁ hu₂).comp r₁ hu).congr_of_eventuallyEq
    (Eventually.of_forall fun _ ↦ rfl)).congr_deriv ?_
  rw [cuspTriCoshLenU_neg_two_mul_exp_neg, ← cosh_cuspTriLen hθ r₁ r₂,
    cuspTriWeightU_neg_two_mul_exp_neg hθ r₁ r₂]
  have := (sinh_cuspTriLen_pos hθ r₁ r₂).ne'
  rw [show Real.exp (r₁ + r₂) = Real.exp r₁ * Real.exp r₂ from Real.exp_add r₁ r₂, Real.exp_neg]
  have := Real.exp_ne_zero r₁; field_simp

/-- Partial derivative of $\beta_1$ in $r_2$:
$\frac{\partial \beta_1}{\partial r_2} = \frac{\theta e^{r_1}}{\sinh^2 l_{12}}$. -/
theorem hasDerivAt_cuspTriBetaLeft_right {θ : ℝ} (hθ : 0 < θ) (r₁ r₂ : ℝ) :
    HasDerivAt (fun t ↦ cuspTriBetaLeft θ r₁ t)
      (θ * Real.exp r₁ / Real.sinh (cuspTriLen θ r₁ r₂) ^ 2) r₂ := by
  have hu : HasDerivAt (fun t : ℝ ↦ -2 * Real.exp (-t)) (2 * Real.exp (-r₂)) r₂ :=
    (((Real.hasDerivAt_exp (-r₂)).comp r₂ (hasDerivAt_neg r₂)).const_mul (-2)).congr_deriv (by ring)
  have hu₁ : -2 * Real.exp (-r₁) < 0 := by linarith [Real.exp_pos (-r₁)]
  have hu₂ : -2 * Real.exp (-r₂) < 0 := by linarith [Real.exp_pos (-r₂)]
  refine (((hasDerivAt_cuspTriBetaLeftU_right hθ hu₁ hu₂).comp r₂ hu).congr_of_eventuallyEq
    (Eventually.of_forall fun _ ↦ rfl)).congr_deriv ?_
  rw [cuspTriWeightU_neg_two_mul_exp_neg hθ r₁ r₂, Real.exp_add r₁ r₂, Real.exp_neg]
  have := (sinh_cuspTriLen_pos hθ r₁ r₂).ne'; have := Real.exp_ne_zero r₂; field_simp

/-- The $2 \times 2$ single-edge angle-variation Jacobian
$J(\theta, u_1, u_2) = \frac{\partial(\beta_1, \beta_2)}{\partial(u_1, u_2)}$. -/
noncomputable def cuspTriJacobianU (θ u₁ u₂ : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦
    if i = j then -cuspTriCoshLenU θ u₁ u₂ * cuspTriWeightU θ u₁ u₂ else cuspTriWeightU θ u₁ u₂

lemma cuspTriJacobianU_def (θ u₁ u₂ : ℝ) :
    cuspTriJacobianU θ u₁ u₂ =
      Matrix.of fun i j ↦
        if i = j then -cuspTriCoshLenU θ u₁ u₂ * cuspTriWeightU θ u₁ u₂
        else cuspTriWeightU θ u₁ u₂ := rfl

@[simp, grind =] lemma cuspTriJacobianU_zero_zero (θ u₁ u₂ : ℝ) :
    cuspTriJacobianU θ u₁ u₂ 0 0 = -cuspTriCoshLenU θ u₁ u₂ * cuspTriWeightU θ u₁ u₂ := rfl

@[simp, grind =] lemma cuspTriJacobianU_zero_one (θ u₁ u₂ : ℝ) :
    cuspTriJacobianU θ u₁ u₂ 0 1 = cuspTriWeightU θ u₁ u₂ := rfl

@[simp, grind =] lemma cuspTriJacobianU_one_zero (θ u₁ u₂ : ℝ) :
    cuspTriJacobianU θ u₁ u₂ 1 0 = cuspTriWeightU θ u₁ u₂ := rfl

@[simp, grind =] lemma cuspTriJacobianU_one_one (θ u₁ u₂ : ℝ) :
    cuspTriJacobianU θ u₁ u₂ 1 1 = -cuspTriCoshLenU θ u₁ u₂ * cuspTriWeightU θ u₁ u₂ := rfl

/-- Symmetry of `cuspTriJacobianU`. -/
theorem cuspTriJacobianU_isSymm (θ u₁ u₂ : ℝ) : (cuspTriJacobianU θ u₁ u₂).IsSymm := by
  ext i j; fin_cases i <;> fin_cases j <;> rfl

private lemma cuspTriJacobianU_quadForm_eq (θ u₁ u₂ : ℝ) (v : Fin 2 → ℝ) :
    dotProduct v ((cuspTriJacobianU θ u₁ u₂).mulVec v) =
      -cuspTriWeightU θ u₁ u₂ *
        ((cuspTriCoshLenU θ u₁ u₂ - 1) * (v 0 ^ 2 + v 1 ^ 2) + (v 0 - v 1) ^ 2) := by
  simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_two, Fin.isValue, cuspTriJacobianU_zero_zero,
    cuspTriJacobianU_zero_one, cuspTriJacobianU_one_zero, cuspTriJacobianU_one_one]; ring

/-- Strict negative definiteness of `cuspTriJacobianU` on $(-\infty, 0)^2$. -/
theorem cuspTriJacobianU_negDef {θ u₁ u₂ : ℝ} (hθ : 0 < θ) (hu₁ : u₁ < 0) (hu₂ : u₂ < 0)
    {v : Fin 2 → ℝ} (hv : v ≠ 0) :
    dotProduct v ((cuspTriJacobianU θ u₁ u₂).mulVec v) < 0 := by
  rw [cuspTriJacobianU_quadForm_eq]
  have hw := cuspTriWeightU_pos hθ hu₁ hu₂
  have hc : 0 < cuspTriCoshLenU θ u₁ u₂ - 1 := sub_pos.mpr (one_lt_cuspTriCoshLenU hθ hu₁ hu₂)
  have hv_sq : 0 < v 0 ^ 2 + v 1 ^ 2 := by
    by_contra! hle
    have h0 : v 0 = 0 := by nlinarith [sq_nonneg (v 0), sq_nonneg (v 1)]
    have h1 : v 1 = 0 := by nlinarith [sq_nonneg (v 0), sq_nonneg (v 1)]
    exact hv (funext fun i ↦ by fin_cases i <;> assumption)
  nlinarith [add_pos_of_pos_of_nonneg (mul_pos hc hv_sq) (sq_nonneg (v 0 - v 1))]

/-- Single-edge variational potential $\mathcal{E}_e(u_1, u_2)
= \int_{-1}^{u_1} (-\beta_1(s, -1))\,\mathrm{d}s + \int_{-1}^{u_2} (-\beta_2(u_1, t))\,\mathrm{d}t$
on $(-\infty, 0)^2$. -/
noncomputable def cuspTriPotentialU (θ : ℝ) (p : ℝ × ℝ) : ℝ :=
  (∫ s in (-1 : ℝ)..p.1, -cuspTriBetaLeftU θ s (-1)) +
    (∫ t in (-1 : ℝ)..p.2, -cuspTriBetaRightU θ p.1 t)

lemma cuspTriPotentialU_def (θ : ℝ) (p : ℝ × ℝ) :
    cuspTriPotentialU θ p =
      (∫ s in (-1 : ℝ)..p.1, -cuspTriBetaLeftU θ s (-1)) +
        (∫ t in (-1 : ℝ)..p.2, -cuspTriBetaRightU θ p.1 t) := rfl

@[simp, grind =]
lemma cuspTriPotentialU_neg_one_neg_one (θ : ℝ) :
    cuspTriPotentialU θ (-1, -1) = 0 := by simp [cuspTriPotentialU_def]

private lemma uIcc_subset_Iio_zero {a b : ℝ} (ha : a < 0) (hb : b < 0) : uIcc a b ⊆ Iio 0 :=
  fun _ hx ↦ lt_of_le_of_lt hx.2 (max_lt ha hb)

private lemma continuousOn_neg_cuspTriWeightU {θ : ℝ} (hθ : 0 < θ) {S : Set (ℝ × ℝ)}
    (hS : ∀ q ∈ S, q.1 < 0 ∧ q.2 < 0) :
    ContinuousOn (fun q : ℝ × ℝ ↦ -cuspTriWeightU θ q.1 q.2) S :=
  (continuousOn_cuspTriWeightU_quadrant hθ).neg.mono hS

private lemma continuousOn_cuspTriBetaLeftU_slice {θ : ℝ} (hθ : 0 < θ) (y : ℝ) :
    ContinuousOn (fun x : ℝ ↦ -cuspTriBetaLeftU θ x y) (Iio 0) :=
  ((continuousOn_const.sub (Real.continuous_arctan.comp_continuousOn
    (((continuousOn_const.sub continuousOn_const).add (continuousOn_id.pow 2)).div
      (continuousOn_const.mul continuousOn_id) fun x (hx : x < 0) ↦
        mul_ne_zero (by positivity) hx.ne)))).neg

/-- Fréchet derivative of the single-edge potential `cuspTriPotentialU θ` on $(-\infty, 0)^2$:
$D\mathcal{E}_e(u_1, u_2) = (-\beta_1)\,\mathrm{d}u_1 + (-\beta_2)\,\mathrm{d}u_2$. -/
theorem hasFDerivAt_cuspTriPotentialU {θ : ℝ} (hθ : 0 < θ) {p : ℝ × ℝ}
    (hp₁ : p.1 < 0) (hp₂ : p.2 < 0) :
    HasFDerivAt (cuspTriPotentialU θ)
      ((-cuspTriBetaLeftU θ p.1 p.2) • ContinuousLinearMap.fst ℝ ℝ ℝ +
        (-cuspTriBetaRightU θ p.1 p.2) • ContinuousLinearMap.snd ℝ ℝ ℝ) p := by
  have hneg1 : (-1 : ℝ) < 0 := by norm_num
  let g : ℝ → ℝ → ℝ := fun x t ↦ -cuspTriBetaRightU θ x t
  have hcont_gp : ∀ x : ℝ, ContinuousOn (fun t : ℝ ↦ g x t) (Iio 0) :=
    fun x ↦ continuousOn_cuspTriBetaLeftU_slice hθ x
  have hcont1 := continuousOn_cuspTriBetaLeftU_slice hθ (-1)
  have hterm1 : HasFDerivAt (fun q : ℝ × ℝ ↦ ∫ s in (-1 : ℝ)..q.1, -cuspTriBetaLeftU θ s (-1))
      ((-cuspTriBetaLeftU θ p.1 (-1)) • ContinuousLinearMap.fst ℝ ℝ ℝ) p :=
    (intervalIntegral.integral_hasDerivAt_right
      ((hcont1.mono (uIcc_subset_Iio_zero hneg1 hp₁)).intervalIntegrable)
      (hcont1.stronglyMeasurableAtFilter isOpen_Iio p.1 hp₁)
      (hcont1.continuousAt (isOpen_Iio.mem_nhds hp₁))).comp_hasFDerivAt p
      (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt
  have huIcc_sub : uIcc (-1 : ℝ) p.2 ⊆ Iio 0 := uIcc_subset_Iio_zero hneg1 hp₂
  let s_box := Icc (3 / 2 * p.1) (1 / 2 * p.1)
  have hs_nhds : s_box ∈ 𝓝 p.1 := Icc_mem_nhds (by linarith) (by linarith)
  have hs_neg : ∀ x ∈ s_box, x < 0 := fun x hx ↦ by linarith [hx.2]
  obtain ⟨B₀, hB₀⟩ := (isCompact_Icc.prod isCompact_uIcc).exists_bound_of_continuousOn
    (continuousOn_neg_cuspTriWeightU hθ (S := s_box ×ˢ uIcc (-1) p.2)
      fun q hq ↦ ⟨hs_neg q.1 hq.1, huIcc_sub hq.2⟩)
  have hw_slice : ContinuousOn (fun t : ℝ ↦ -cuspTriWeightU θ p.1 t) (Iio 0) :=
    (continuousOn_cuspTriWeightU_quadrant hθ).neg.comp
      (continuous_const.prodMk continuous_id).continuousOn
      (show MapsTo (fun t : ℝ ↦ (p.1, t)) (Iio 0) {q | q.1 < 0 ∧ q.2 < 0} from
        fun _ ht ↦ ⟨hp₁, ht⟩)
  have hparam_deriv : HasDerivAt (fun x : ℝ ↦ ∫ t in (-1 : ℝ)..p.2, g x t)
      (-cuspTriBetaLeftU θ p.1 p.2 - -cuspTriBetaLeftU θ p.1 (-1)) p.1 := by
    have hint_w : IntervalIntegrable (fun t ↦ -cuspTriWeightU θ p.1 t) volume (-1) p.2 :=
      (hw_slice.mono huIcc_sub).intervalIntegrable
    have hdom := (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le hs_nhds
      (Eventually.of_forall fun x ↦
        ((hcont_gp x).mono (uIoc_subset_uIcc.trans huIcc_sub)).aestronglyMeasurable
          measurableSet_uIoc)
      (((hcont_gp p.1).mono huIcc_sub).intervalIntegrable)
      ((hw_slice.mono (uIoc_subset_uIcc.trans huIcc_sub)).aestronglyMeasurable measurableSet_uIoc)
      (Eventually.of_forall fun t ht x hx ↦ hB₀ (x, t) ⟨hx, uIoc_subset_uIcc ht⟩)
      (intervalIntegrable_const (μ := volume))
      (Eventually.of_forall fun t ht x hx ↦
        (hasDerivAt_cuspTriBetaRightU_left hθ (hs_neg x hx)
          (huIcc_sub (uIoc_subset_uIcc ht))).neg)).2
    exact hdom.congr_deriv (intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun t ht ↦ (hasDerivAt_cuspTriBetaLeftU_right hθ hp₁ (huIcc_sub ht)).neg) hint_w)
  have hterm2a : HasFDerivAt (fun q : ℝ × ℝ ↦ ∫ t in (-1 : ℝ)..p.2, g q.1 t)
      ((-cuspTriBetaLeftU θ p.1 p.2 - -cuspTriBetaLeftU θ p.1 (-1)) •
        ContinuousLinearMap.fst ℝ ℝ ℝ) p :=
    hparam_deriv.comp_hasFDerivAt p (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt
  have hterm2b_main : HasFDerivAt (fun q : ℝ × ℝ ↦ ∫ t in p.2..q.2, g p.1 t)
      (g p.1 p.2 • ContinuousLinearMap.snd ℝ ℝ ℝ) p :=
    (intervalIntegral.integral_hasDerivAt_right
      (((hcont_gp p.1).mono (uIcc_subset_Iio_zero hp₂ hp₂)).intervalIntegrable)
      ((hcont_gp p.1).stronglyMeasurableAtFilter isOpen_Iio p.2 hp₂)
      ((hcont_gp p.1).continuousAt (isOpen_Iio.mem_nhds hp₂))).comp_hasFDerivAt p
      (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt
  have hterm2b_rem : HasFDerivAt
      (fun q : ℝ × ℝ ↦ ∫ t in p.2..q.2, (g q.1 t - g p.1 t)) (0 : ℝ × ℝ →L[ℝ] ℝ) p := by
    rw [hasFDerivAt_iff_isLittleO_nhds_zero]; simp only [zero_apply, sub_zero]
    let K₂ := Icc (3 / 2 * p.2) (1 / 2 * p.2)
    have hp₂_mem : K₂ ∈ 𝓝 p.2 := Icc_mem_nhds (by linarith) (by linarith)
    have hK₂_neg : ∀ y ∈ K₂, y < 0 := fun y hy ↦ by linarith [hy.2]
    obtain ⟨C, hC⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn
      (continuousOn_neg_cuspTriWeightU hθ (S := s_box ×ˢ K₂)
        fun q hq ↦ ⟨hs_neg q.1 hq.1, hK₂_neg q.2 hq.2⟩)
    let L := max C 1
    have hL_pos : 0 < L := lt_of_lt_of_le zero_lt_one (le_max_right C 1)
    refine Asymptotics.isLittleO_iff.mpr fun ε hε ↦ ?_
    have hnhds0 : {h : ℝ × ℝ | p.1 + h.1 ∈ s_box ∧ p.2 + h.2 ∈ K₂ ∧ ‖h‖ ≤ ε / L} ∈
        𝓝 (0 : ℝ × ℝ) := by
      filter_upwards [(continuous_const.add continuous_fst).continuousAt.preimage_mem_nhds
          (by simpa using hs_nhds),
        (continuous_const.add continuous_snd).continuousAt.preimage_mem_nhds
          (by simpa using hp₂_mem),
        Metric.closedBall_mem_nhds (0 : ℝ × ℝ) (div_pos hε hL_pos)] with h hh1 hh2 hh3
      exact ⟨hh1, hh2, by simpa [Metric.mem_closedBall, dist_zero_right] using hh3⟩
    have hp_K1 : p.1 ∈ s_box := ⟨by linarith, by linarith⟩
    have hp_K2 : p.2 ∈ K₂ := ⟨by linarith, by linarith⟩
    filter_upwards [hnhds0] with h ⟨hh1, hh2, hh_norm⟩
    simp only [Prod.fst_add, Prod.snd_add, intervalIntegral.integral_same, sub_zero]
    have hint_bound : ∀ t ∈ Ι p.2 (p.2 + h.2), ‖g (p.1 + h.1) t - g p.1 t‖ ≤ L * ‖h.1‖ := by
      intro t ht
      have ht_K2 : t ∈ K₂ :=
        (convex_Icc _ _).ordConnected.uIcc_subset hp_K2 hh2 (uIoc_subset_uIcc ht)
      have hdiff : ∀ x ∈ s_box, HasDerivWithinAt (fun x ↦ g x t) (-cuspTriWeightU θ x t) s_box x :=
        fun x hx ↦ (hasDerivAt_cuspTriBetaRightU_left hθ (hs_neg x hx) (hK₂_neg t ht_K2)).neg
          |>.hasDerivWithinAt
      have hbnd : ∀ x ∈ s_box, ‖-cuspTriWeightU θ x t‖ ≤ L := fun x hx ↦
        (hC (x, t) ⟨hx, ht_K2⟩).trans (le_max_left C 1)
      simpa using Convex.norm_image_sub_le_of_norm_hasDerivWithin_le hdiff hbnd
        (convex_Icc _ _) hp_K1 hh1
    have hh2_le : |p.2 + h.2 - p.2| ≤ ‖h‖ := by
      rw [show p.2 + h.2 - p.2 = h.2 by ring, ← Real.norm_eq_abs]; exact norm_snd_le h
    calc ‖∫ t in p.2..(p.2 + h.2), (g (p.1 + h.1) t - g p.1 t)‖
        ≤ L * ‖h.1‖ * |p.2 + h.2 - p.2| := intervalIntegral.norm_integral_le_of_norm_le_const
          hint_bound
      _ ≤ (L * ‖h‖) * ‖h‖ := by
        have := mul_le_mul (mul_le_mul_of_nonneg_left (norm_fst_le h) hL_pos.le) hh2_le
          (abs_nonneg _) (mul_nonneg hL_pos.le (norm_nonneg h))
        linarith
      _ ≤ ε * ‖h‖ :=
        mul_le_mul_of_nonneg_right ((le_div_iff₀' hL_pos).mp hh_norm) (norm_nonneg h)
  have hcomb : HasFDerivAt (cuspTriPotentialU θ) _ p :=
    (hterm1.add (hterm2a.add (hterm2b_main.add hterm2b_rem))).congr_of_eventuallyEq (by
      have hopen : IsOpen {q : ℝ × ℝ | q.1 < 0 ∧ q.2 < 0} :=
        (isOpen_lt continuous_fst continuous_const).inter
          (isOpen_lt continuous_snd continuous_const)
      filter_upwards [hopen.mem_nhds ⟨hp₁, hp₂⟩] with q ⟨hq₁, hq₂⟩
      dsimp only [cuspTriPotentialU, Pi.add_apply]
      have hint_a : IntervalIntegrable (fun t ↦ g q.1 t) volume (-1) p.2 :=
        ((hcont_gp q.1).mono huIcc_sub).intervalIntegrable
      have hint_b : IntervalIntegrable (fun t ↦ g q.1 t) volume p.2 q.2 :=
        ((hcont_gp q.1).mono (uIcc_subset_Iio_zero hp₂ hq₂)).intervalIntegrable
      have hint_p : IntervalIntegrable (fun t ↦ g p.1 t) volume p.2 q.2 :=
        ((hcont_gp p.1).mono (uIcc_subset_Iio_zero hp₂ hq₂)).intervalIntegrable
      have hsplit1 := (intervalIntegral.integral_add_adjacent_intervals hint_a hint_b).symm
      have hsplit2 : (∫ t in p.2..q.2, g q.1 t) =
          (∫ t in p.2..q.2, g p.1 t) + ∫ t in p.2..q.2, (g q.1 t - g p.1 t) := by
        rw [← intervalIntegral.integral_add hint_p (hint_b.sub hint_p)]
        exact intervalIntegral.integral_congr fun t _ ↦ by ring
      dsimp only [g] at hsplit1 hsplit2 ⊢; rw [hsplit1, hsplit2])
  refine hcomb.congr_fderiv (ContinuousLinearMap.ext fun v ↦ ?_)
  simp only [g, add_apply, smul_apply, zero_apply,
    ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', smul_eq_mul]; ring

/-- Strict convexity of the single-edge potential `cuspTriPotentialU θ` on $(-\infty, 0)^2$. -/
theorem strictConvexOn_cuspTriPotentialU {θ : ℝ} (hθ : 0 < θ) :
    StrictConvexOn ℝ {p : ℝ × ℝ | p.1 < 0 ∧ p.2 < 0} (cuspTriPotentialU θ) := by
  have hconv : Convex ℝ {p : ℝ × ℝ | p.1 < 0 ∧ p.2 < 0} := fun x hx y hy a b ha hb hab ↦
    ⟨(convex_Iio (0 : ℝ)) hx.1 hy.1 ha hb hab, (convex_Iio (0 : ℝ)) hx.2 hy.2 ha hb hab⟩
  refine ⟨hconv, fun p hp q hq hpq a b ha hb hab ↦ ?_⟩
  let d : ℝ × ℝ := q - p
  let γ : ℝ → ℝ × ℝ := fun t ↦ p + t • d
  let φ : ℝ → ℝ := fun t ↦ cuspTriPotentialU θ (γ t)
  have hγ_mem : ∀ t ∈ Icc (0 : ℝ) 1, γ t ∈ {z : ℝ × ℝ | z.1 < 0 ∧ z.2 < 0} := fun t ht ↦ by
    have hlin : γ t = (1 - t) • p + t • q := by ext <;> simp [γ, d] <;> ring
    rw [hlin]; exact hconv hp hq (sub_nonneg.mpr ht.2) ht.1 (by ring)
  have hγ_deriv : ∀ t : ℝ, HasDerivAt γ d t := fun t ↦
    (((hasDerivAt_const t p.1).add ((hasDerivAt_id t).mul_const d.1)).congr_deriv (by ring)).prodMk
    (((hasDerivAt_const t p.2).add ((hasDerivAt_id t).mul_const d.2)).congr_deriv (by ring))
  let φ' : ℝ → ℝ := fun t ↦
    -cuspTriBetaLeftU θ (γ t).1 (γ t).2 * d.1 + -cuspTriBetaRightU θ (γ t).1 (γ t).2 * d.2
  have hφ_deriv : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt φ (φ' t) t := fun t ht ↦ by
    have hm := hγ_mem t ht
    exact (((hasFDerivAt_cuspTriPotentialU hθ hm.1 hm.2).comp_hasDerivAt t
      (hγ_deriv t)).congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ rfl)).congr_deriv
      (by simp [φ'])
  let v : Fin 2 → ℝ := ![d.1, d.2]
  have hv_ne : v ≠ 0 := fun hv0 ↦ hpq (by
    have h0 : d.1 = 0 := congr_fun hv0 0
    have h1 : d.2 = 0 := congr_fun hv0 1
    ext
    · linarith [show d.1 = q.1 - p.1 from rfl]
    · linarith [show d.2 = q.2 - p.2 from rfl])
  have hφ'_hasDeriv : ∀ t ∈ Icc (0 : ℝ) 1,
      HasDerivAt φ' (-dotProduct v ((cuspTriJacobianU θ (γ t).1 (γ t).2).mulVec v)) t := by
    intro t ht; have hm := hγ_mem t ht
    have hd1 := (hasFDerivAt_cuspTriBetaLeftU hθ hm.1 hm.2).comp_hasDerivAt t (hγ_deriv t)
    have hd2 := (hasFDerivAt_cuspTriBetaRightU hθ hm.1 hm.2).comp_hasDerivAt t (hγ_deriv t)
    refine (((hd1.neg.mul_const d.1).add (hd2.neg.mul_const d.2)).congr_of_eventuallyEq
      (Eventually.of_forall fun _ ↦ rfl)).congr_deriv ?_
    simp only [v, dotProduct, Matrix.mulVec, Fin.sum_univ_two, Fin.isValue,
      Matrix.cons_val_zero, Matrix.cons_val_one,
      cuspTriJacobianU_zero_zero, cuspTriJacobianU_zero_one,
      cuspTriJacobianU_one_zero, cuspTriJacobianU_one_one,
      add_apply, smul_apply, ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd',
      smul_eq_mul]; ring
  have hφ'_strictMono : StrictMonoOn φ' (Icc 0 1) := by
    refine strictMonoOn_of_deriv_pos (convex_Icc 0 1)
      (fun t ht ↦ (hφ'_hasDeriv t ht).continuousAt.continuousWithinAt) ?_
    rw [interior_Icc]; intro t ht
    rw [(hφ'_hasDeriv t (Ioo_subset_Icc_self ht)).deriv, neg_pos]
    have hm := hγ_mem t (Ioo_subset_Icc_self ht)
    exact cuspTriJacobianU_negDef hθ hm.1 hm.2 hv_ne
  have hφ_strictConv : StrictConvexOn ℝ (Icc 0 1) φ := by
    refine StrictMonoOn.strictConvexOn_of_deriv (convex_Icc 0 1)
      (fun t ht ↦ (hφ_deriv t ht).continuousAt.continuousWithinAt) ?_
    rw [interior_Icc]
    exact (hφ'_strictMono.mono Ioo_subset_Icc_self).congr
      fun t ht ↦ ((hφ_deriv t (Ioo_subset_Icc_self ht)).deriv).symm
  have hineq := hφ_strictConv.2 (left_mem_Icc.mpr zero_le_one) (right_mem_Icc.mpr zero_le_one)
    zero_ne_one ha hb hab
  have hγb : γ (a • (0 : ℝ) + b • (1 : ℝ)) = a • p + b • q := by
    have ha_eq : a = 1 - b := by linarith
    ext <;> simp [γ, d, ha_eq] <;> ring
  simpa only [φ, show γ 0 = p by simp [γ], show γ 1 = q by simp [γ, d], hγb] using hineq

/-! ### 4. Type `(1, 1, -1)` Generalized Hyperbolic Triangle & Nonlinear Boundary -/

/-- Hyperbolic cosine of $l_{12}$ opposite the hyper-ideal vertex of generalized angle $\theta > 0$
in a $(1, 1, -1)$ generalized hyperbolic triangle:
$\cosh l_{12} = \cosh r_1 \cosh r_2 \cosh \theta - \sinh r_1 \sinh r_2$. -/
noncomputable def hyperIdealTriCoshLen (θ r₁ r₂ : ℝ) : ℝ :=
  Real.cosh r₁ * Real.cosh r₂ * Real.cosh θ - Real.sinh r₁ * Real.sinh r₂

lemma hyperIdealTriCoshLen_def (θ r₁ r₂ : ℝ) :
    hyperIdealTriCoshLen θ r₁ r₂ =
      Real.cosh r₁ * Real.cosh r₂ * Real.cosh θ - Real.sinh r₁ * Real.sinh r₂ := rfl

/-- Generalized hyperbolic side length $l_{12}$ in a $(1, 1, -1)$ generalized triangle. -/
noncomputable def hyperIdealTriLen (θ r₁ r₂ : ℝ) : ℝ := Real.arcosh (hyperIdealTriCoshLen θ r₁ r₂)
lemma hyperIdealTriLen_def (θ r₁ r₂ : ℝ) :
    hyperIdealTriLen θ r₁ r₂ = Real.arcosh (hyperIdealTriCoshLen θ r₁ r₂) := rfl

/-- Symmetry of `hyperIdealTriCoshLen` in `r₁` and `r₂`. -/
lemma hyperIdealTriCoshLen_comm (θ r₁ r₂ : ℝ) :
    hyperIdealTriCoshLen θ r₁ r₂ = hyperIdealTriCoshLen θ r₂ r₁ := by
  rw [hyperIdealTriCoshLen_def, hyperIdealTriCoshLen_def]; ring

/-- Symmetry of `hyperIdealTriLen` in `r₁` and `r₂`. -/
lemma hyperIdealTriLen_comm (θ r₁ r₂ : ℝ) :
    hyperIdealTriLen θ r₁ r₂ = hyperIdealTriLen θ r₂ r₁ := by
  rw [hyperIdealTriLen_def, hyperIdealTriLen_def, hyperIdealTriCoshLen_comm]

private lemma hyperIdealTriCoshLen_eq_cosh_sub_add (θ r₁ r₂ : ℝ) :
    hyperIdealTriCoshLen θ r₁ r₂ =
      Real.cosh (r₁ - r₂) + Real.cosh r₁ * Real.cosh r₂ * (Real.cosh θ - 1) := by
  rw [hyperIdealTriCoshLen_def, Real.cosh_sub]; ring

/-- For $\theta > 0$ and all $r_1, r_2 \in \mathbb{R}$,
$\mathrm{hyperIdealTriCoshLen}\,\theta\,r_1\,r_2 > 1$. -/
theorem one_lt_hyperIdealTriCoshLen {θ : ℝ} (hθ : 0 < θ) (r₁ r₂ : ℝ) :
    1 < hyperIdealTriCoshLen θ r₁ r₂ := by
  rw [hyperIdealTriCoshLen_eq_cosh_sub_add]
  linarith [Real.one_le_cosh (r₁ - r₂), mul_pos (mul_pos (Real.cosh_pos r₁) (Real.cosh_pos r₂))
    (sub_pos.mpr (Real.one_lt_cosh.mpr hθ.ne'))]

/-- Strict positivity of `hyperIdealTriLen` for $\theta > 0$. -/
theorem hyperIdealTriLen_pos {θ : ℝ} (hθ : 0 < θ) (r₁ r₂ : ℝ) :
    0 < hyperIdealTriLen θ r₁ r₂ :=
  Real.arcosh_pos (one_lt_hyperIdealTriCoshLen hθ r₁ r₂)

/-- Hyperbolic cosine law for `hyperIdealTriLen` when $\theta > 0$. -/
@[simp, grind =]
theorem cosh_hyperIdealTriLen {θ : ℝ} (hθ : 0 < θ) (r₁ r₂ : ℝ) :
    Real.cosh (hyperIdealTriLen θ r₁ r₂) = hyperIdealTriCoshLen θ r₁ r₂ :=
  Real.cosh_arcosh (one_lt_hyperIdealTriCoshLen hθ r₁ r₂).le

/-- Cosine of the left inner angle $\beta_1$ in a $(1, 1, -1)$ generalized hyperbolic triangle. -/
noncomputable def hyperIdealTriCosLeft (θ r₁ r₂ : ℝ) : ℝ :=
  (Real.sinh r₁ * Real.cosh r₂ * Real.cosh θ - Real.cosh r₁ * Real.sinh r₂) /
    Real.sqrt (hyperIdealTriCoshLen θ r₁ r₂ ^ 2 - 1)
lemma hyperIdealTriCosLeft_def (θ r₁ r₂ : ℝ) :
    hyperIdealTriCosLeft θ r₁ r₂ =
      (Real.sinh r₁ * Real.cosh r₂ * Real.cosh θ - Real.cosh r₁ * Real.sinh r₂) /
        Real.sqrt (hyperIdealTriCoshLen θ r₁ r₂ ^ 2 - 1) := rfl

/-- Cosine of the right inner angle $\beta_2$ in a $(1, 1, -1)$ generalized hyperbolic triangle. -/
noncomputable def hyperIdealTriCosRight (θ r₁ r₂ : ℝ) : ℝ := hyperIdealTriCosLeft θ r₂ r₁
lemma hyperIdealTriCosRight_def (θ r₁ r₂ : ℝ) :
    hyperIdealTriCosRight θ r₁ r₂ = hyperIdealTriCosLeft θ r₂ r₁ := rfl

/-- Left inner angle $\beta_1 = \arccos(\mathrm{hyperIdealTriCosLeft}\,\theta\,r_1\,r_2)$. -/
noncomputable def hyperIdealTriBetaLeft (θ r₁ r₂ : ℝ) : ℝ :=
  Real.arccos (hyperIdealTriCosLeft θ r₁ r₂)
lemma hyperIdealTriBetaLeft_def (θ r₁ r₂ : ℝ) :
    hyperIdealTriBetaLeft θ r₁ r₂ = Real.arccos (hyperIdealTriCosLeft θ r₁ r₂) := rfl

/-- Right inner angle $\beta_2 = \arccos(\mathrm{hyperIdealTriCosRight}\,\theta\,r_1\,r_2)$. -/
noncomputable def hyperIdealTriBetaRight (θ r₁ r₂ : ℝ) : ℝ :=
  Real.arccos (hyperIdealTriCosRight θ r₁ r₂)
lemma hyperIdealTriBetaRight_def (θ r₁ r₂ : ℝ) :
    hyperIdealTriBetaRight θ r₁ r₂ = Real.arccos (hyperIdealTriCosRight θ r₁ r₂) := rfl

private lemma hyperIdealTri_pythagorean (θ r₁ r₂ : ℝ) :
    (hyperIdealTriCoshLen θ r₁ r₂ ^ 2 - 1) -
        (Real.sinh r₁ * Real.cosh r₂ * Real.cosh θ - Real.cosh r₁ * Real.sinh r₂) ^ 2 =
      Real.cosh r₂ ^ 2 * Real.sinh θ ^ 2 := by
  rw [hyperIdealTriCoshLen_def]
  linear_combination
    (Real.cosh r₂ ^ 2 * Real.cosh θ ^ 2 - Real.sinh r₂ ^ 2) * Real.cosh_sq_sub_sinh_sq r₁ +
      Real.cosh r₂ ^ 2 * Real.cosh_sq_sub_sinh_sq θ + Real.cosh_sq_sub_sinh_sq r₂

/-- Strict bound `|hyperIdealTriCosLeft θ r₁ r₂| < 1` for $\theta > 0$ and all $r_1, r_2$. -/
theorem abs_hyperIdealTriCosLeft_lt_one {θ : ℝ} (hθ : 0 < θ) (r₁ r₂ : ℝ) :
    |hyperIdealTriCosLeft θ r₁ r₂| < 1 := by
  rw [hyperIdealTriCosLeft_def]
  have hd : 0 < hyperIdealTriCoshLen θ r₁ r₂ ^ 2 - 1 :=
    by nlinarith [one_lt_hyperIdealTriCoshLen hθ r₁ r₂]
  have hsqrt : 0 < Real.sqrt (hyperIdealTriCoshLen θ r₁ r₂ ^ 2 - 1) := Real.sqrt_pos.mpr hd
  rw [abs_div, abs_of_pos hsqrt, div_lt_one hsqrt]
  have hrhs_pos : 0 < Real.cosh r₂ ^ 2 * Real.sinh θ ^ 2 :=
    mul_pos (sq_pos_of_pos (Real.cosh_pos r₂)) (sq_pos_of_pos (Real.sinh_pos_iff.mpr hθ))
  have hsq_lt : (Real.sinh r₁ * Real.cosh r₂ * Real.cosh θ - Real.cosh r₁ * Real.sinh r₂) ^ 2 <
      Real.sqrt (hyperIdealTriCoshLen θ r₁ r₂ ^ 2 - 1) ^ 2 := by
    rw [Real.sq_sqrt hd.le]; linarith [hyperIdealTri_pythagorean θ r₁ r₂]
  rwa [← abs_of_pos hsqrt, ← sq_lt_sq]

/-- Strict bound `|hyperIdealTriCosRight θ r₁ r₂| < 1` for $\theta > 0$. -/
theorem abs_hyperIdealTriCosRight_lt_one {θ : ℝ} (hθ : 0 < θ) (r₁ r₂ : ℝ) :
    |hyperIdealTriCosRight θ r₁ r₂| < 1 :=
  abs_hyperIdealTriCosLeft_lt_one hθ r₂ r₁

/-- `hyperIdealTriBetaLeft θ r₁ r₂` lies strictly in `(0, π)` for $\theta > 0$. -/
theorem hyperIdealTriBetaLeft_mem_Ioo {θ : ℝ} (hθ : 0 < θ) (r₁ r₂ : ℝ) :
    hyperIdealTriBetaLeft θ r₁ r₂ ∈ Ioo 0 Real.pi := by
  have habs := abs_lt.mp (abs_hyperIdealTriCosLeft_lt_one hθ r₁ r₂)
  exact ⟨Real.arccos_pos.mpr habs.2, Real.arccos_lt_pi.mpr habs.1⟩

/-- `hyperIdealTriBetaRight θ r₁ r₂` lies strictly in `(0, π)` for $\theta > 0$. -/
theorem hyperIdealTriBetaRight_mem_Ioo {θ : ℝ} (hθ : 0 < θ) (r₁ r₂ : ℝ) :
    hyperIdealTriBetaRight θ r₁ r₂ ∈ Ioo 0 Real.pi :=
  hyperIdealTriBetaLeft_mem_Ioo hθ r₂ r₁

@[simp, grind =]
theorem cos_hyperIdealTriBetaLeft {θ : ℝ} (hθ : 0 < θ) (r₁ r₂ : ℝ) :
    Real.cos (hyperIdealTriBetaLeft θ r₁ r₂) = hyperIdealTriCosLeft θ r₁ r₂ := by
  have habs := abs_lt.mp (abs_hyperIdealTriCosLeft_lt_one hθ r₁ r₂)
  exact Real.cos_arccos habs.1.le habs.2.le

@[simp, grind =]
theorem cos_hyperIdealTriBetaRight {θ : ℝ} (hθ : 0 < θ) (r₁ r₂ : ℝ) :
    Real.cos (hyperIdealTriBetaRight θ r₁ r₂) = hyperIdealTriCosRight θ r₁ r₂ :=
  cos_hyperIdealTriBetaLeft hθ r₂ r₁

/-- Exact value on the boundary $r_1 = 0$:
$\cos \beta_2(0, r_2) = -\cosh \theta \cos \beta_1(0, r_2)$. -/
theorem hyperIdealTriCosRight_zero_left (θ r₂ : ℝ) :
    hyperIdealTriCosRight θ 0 r₂ = -Real.cosh θ * hyperIdealTriCosLeft θ 0 r₂ := by
  rw [hyperIdealTriCosRight_def, hyperIdealTriCosLeft_def, hyperIdealTriCosLeft_def,
    hyperIdealTriCoshLen_comm θ r₂ 0]
  simp only [Real.sinh_zero, Real.cosh_zero, zero_mul, one_mul, mul_one, zero_sub]; ring

/-- Exact value on the boundary $r_2 = 0$:
$\cos \beta_2(r_1, 0) = -\cos \beta_1(r_1, 0) / \cosh \theta$. -/
theorem hyperIdealTriCosRight_zero_right (θ r₁ : ℝ) :
    hyperIdealTriCosRight θ r₁ 0 = -hyperIdealTriCosLeft θ r₁ 0 / Real.cosh θ := by
  have h := hyperIdealTriCosRight_zero_left θ r₁; have := (Real.cosh_pos θ).ne'
  rw [show hyperIdealTriCosLeft θ r₁ 0 = hyperIdealTriCosRight θ 0 r₁ from rfl,
    show hyperIdealTriCosRight θ r₁ 0 = hyperIdealTriCosLeft θ 0 r₁ from rfl, h]
  field_simp

/-- Continuity of `(r₁, r₂) ↦ hyperIdealTriCosLeft θ r₁ r₂` on `ℝ × ℝ` for $\theta > 0$. -/
theorem continuous_hyperIdealTriCosLeft {θ : ℝ} (hθ : 0 < θ) :
    Continuous (fun p : ℝ × ℝ ↦ hyperIdealTriCosLeft θ p.1 p.2) := by
  have hlen : Continuous (fun p : ℝ × ℝ ↦ hyperIdealTriCoshLen θ p.1 p.2) :=
    (((Real.continuous_cosh.comp continuous_fst).mul
      (Real.continuous_cosh.comp continuous_snd)).mul continuous_const).sub
      ((Real.continuous_sinh.comp continuous_fst).mul (Real.continuous_sinh.comp continuous_snd))
  have hnum : Continuous (fun p : ℝ × ℝ ↦
      Real.sinh p.1 * Real.cosh p.2 * Real.cosh θ - Real.cosh p.1 * Real.sinh p.2) :=
    (((Real.continuous_sinh.comp continuous_fst).mul
      (Real.continuous_cosh.comp continuous_snd)).mul continuous_const).sub
      ((Real.continuous_cosh.comp continuous_fst).mul (Real.continuous_sinh.comp continuous_snd))
  exact hnum.div ((hlen.pow 2 |>.sub continuous_const).sqrt) fun p ↦
    (Real.sqrt_pos.mpr (by nlinarith [one_lt_hyperIdealTriCoshLen hθ p.1 p.2])).ne'

/-- Boundary limit of $(\cos \beta_1, \cos \beta_2)$ as $r_1 \to 0$ and $r_2 \to c \in (0, +\infty)$
for a $(1, 1, -1)$ generalized hyperbolic triangle. -/
theorem tendsto_hyperIdealTri_cos_boundary_left {α : Type*} {l : Filter α} {θ c : ℝ}
    (hθ : 0 < θ) {r₁ r₂ : α → ℝ} (hr₁ : Tendsto r₁ l (𝓝 0)) (hr₂ : Tendsto r₂ l (𝓝 c)) :
    Tendsto (fun n ↦ Real.cos (hyperIdealTriBetaLeft θ (r₁ n) (r₂ n)))
        l (𝓝 (hyperIdealTriCosLeft θ 0 c)) ∧
      Tendsto (fun n ↦ Real.cos (hyperIdealTriBetaRight θ (r₁ n) (r₂ n)))
        l (𝓝 (-Real.cosh θ * hyperIdealTriCosLeft θ 0 c)) := by
  simp_rw [cos_hyperIdealTriBetaLeft hθ, cos_hyperIdealTriBetaRight hθ, hyperIdealTriCosRight_def]
  have h1 := ((continuous_hyperIdealTriCosLeft hθ).tendsto (0, c)).comp (hr₁.prodMk_nhds hr₂)
  have h2 := ((continuous_hyperIdealTriCosLeft hθ).tendsto (c, 0)).comp (hr₂.prodMk_nhds hr₁)
  rw [← hyperIdealTriCosRight_def, hyperIdealTriCosRight_zero_left] at h2
  exact ⟨h1, h2⟩

/-- Boundary limit of $(\cos \beta_1, \cos \beta_2)$ as $r_1 \to c \in (0, +\infty)$ and $r_2 \to 0$
for a $(1, 1, -1)$ generalized hyperbolic triangle. -/
theorem tendsto_hyperIdealTri_cos_boundary_right {α : Type*} {l : Filter α} {θ c : ℝ}
    (hθ : 0 < θ) {r₁ r₂ : α → ℝ} (hr₁ : Tendsto r₁ l (𝓝 c)) (hr₂ : Tendsto r₂ l (𝓝 0)) :
    Tendsto (fun n ↦ Real.cos (hyperIdealTriBetaLeft θ (r₁ n) (r₂ n)))
        l (𝓝 (hyperIdealTriCosLeft θ c 0)) ∧
      Tendsto (fun n ↦ Real.cos (hyperIdealTriBetaRight θ (r₁ n) (r₂ n)))
        l (𝓝 (-hyperIdealTriCosLeft θ c 0 / Real.cosh θ)) := by
  simp_rw [cos_hyperIdealTriBetaLeft hθ, cos_hyperIdealTriBetaRight hθ, hyperIdealTriCosRight_def]
  have h1 := ((continuous_hyperIdealTriCosLeft hθ).tendsto (c, 0)).comp (hr₁.prodMk_nhds hr₂)
  have h2 := ((continuous_hyperIdealTriCosLeft hθ).tendsto (0, c)).comp (hr₂.prodMk_nhds hr₁)
  rw [← hyperIdealTriCosRight_def, hyperIdealTriCosRight_zero_right] at h2
  exact ⟨h1, h2⟩

private lemma exists_boundary_cos_eq {θ s : ℝ} (hθ : 0 < θ)
    (hs_neg : -1 / Real.cosh θ < s) (hs_hi : s < 0) :
    ∃ r₂ > 0, hyperIdealTriCosLeft θ 0 r₂ = s := by
  have hcθ_pos : 0 < Real.cosh θ := Real.cosh_pos θ
  have hs_abs : s ^ 2 * Real.cosh θ ^ 2 < 1 := by
    have := (div_lt_iff₀ hcθ_pos).mp hs_neg; nlinarith [mul_pos (neg_pos.mpr hs_hi) hcθ_pos]
  let A := s ^ 2 * Real.sinh θ ^ 2 / (1 - s ^ 2 * Real.cosh θ ^ 2)
  have hden_pos : 0 < 1 - s ^ 2 * Real.cosh θ ^ 2 := sub_pos.mpr hs_abs
  have hA_pos : 0 < A := div_pos
    (mul_pos (sq_pos_of_ne_zero hs_hi.ne) (sq_pos_of_pos (Real.sinh_pos_iff.mpr hθ))) hden_pos
  let r₂ := Real.arsinh (Real.sqrt A)
  refine ⟨r₂, Real.arsinh_pos_iff.mpr (Real.sqrt_pos.mpr hA_pos), ?_⟩
  have hsinh_r : Real.sinh r₂ = Real.sqrt A := Real.sinh_arsinh _
  have hsinh_sq : Real.sinh r₂ ^ 2 = A := by rw [hsinh_r, Real.sq_sqrt hA_pos.le]
  have hcosh_sq : Real.cosh r₂ ^ 2 = 1 + A := by linarith [Real.cosh_sq_sub_sinh_sq r₂, hsinh_sq]
  have hlen_sq : hyperIdealTriCoshLen θ 0 r₂ ^ 2 - 1 =
      Real.sinh r₂ ^ 2 + Real.cosh r₂ ^ 2 * Real.sinh θ ^ 2 := by
    have h := hyperIdealTri_pythagorean θ 0 r₂; rw [Real.sinh_zero, Real.cosh_zero] at h; linarith
  have hrad_eq : hyperIdealTriCoshLen θ 0 r₂ ^ 2 - 1 = A / s ^ 2 := by
    rw [hlen_sq, hsinh_sq, hcosh_sq]
    have hcs : Real.cosh θ ^ 2 = 1 + Real.sinh θ ^ 2 := by linarith [Real.cosh_sq_sub_sinh_sq θ]
    dsimp only [A]; have := hden_pos.ne'; have := hs_hi.ne; field_simp; rw [hcs]; ring
  rw [hyperIdealTriCosLeft_def, Real.sinh_zero, Real.cosh_zero, hrad_eq, hsinh_r]
  rw [Real.sqrt_div hA_pos.le, show s ^ 2 = (-s) ^ 2 by ring, Real.sqrt_sq (neg_pos.mpr hs_hi).le]
  have := (Real.sqrt_pos.mpr hA_pos).ne'; have := hs_hi.ne; field_simp; ring

/-- For every $\theta > 0$, the $r_1 = 0, r_2 > 0$ boundary curve of $(\beta_1, \beta_2) \in
(0, \pi)^2$ for a type $(1, 1, -1)$ generalized hyperbolic triangle is genuinely nonlinear — no
nontrivial affine-linear relation $a \beta_1 + b \beta_2 = d$ ($(a, b) \ne (0, 0)$) holds along
$r_2 > 0$. -/
theorem not_exists_affine_hyperIdealTri_boundary {θ : ℝ} (hθ : 0 < θ) :
    ¬ ∃ a b d : ℝ, (a ≠ 0 ∨ b ≠ 0) ∧
      ∀ r₂ > 0, a * hyperIdealTriBetaLeft θ 0 r₂ + b * hyperIdealTriBetaRight θ 0 r₂ = d := by
  rintro ⟨a, b, d, hab, hline⟩
  have hcθ_gt : 1 < Real.cosh θ := Real.one_lt_cosh.mpr hθ.ne'
  have hcθ_pos : 0 < Real.cosh θ := Real.cosh_pos θ
  let I := Ioo (-1 / Real.cosh θ) 0
  let ψ : ℝ → ℝ := fun s ↦ a * Real.arccos s + b * Real.arccos (-Real.cosh θ * s)
  have hψ_const : ∀ s ∈ I, ψ s = d := fun s hs ↦ by
    obtain ⟨r₂, hr₂, rfl⟩ := exists_boundary_cos_eq hθ hs.1 hs.2
    have h := hline r₂ hr₂
    rwa [hyperIdealTriBetaLeft_def, hyperIdealTriBetaRight_def,
      hyperIdealTriCosRight_zero_left] at h
  have hψ_deriv_zero : ∀ s ∈ I,
      -a / Real.sqrt (1 - s ^ 2) +
        b * Real.cosh θ / Real.sqrt (1 - Real.cosh θ ^ 2 * s ^ 2) = 0 := by
    intro s hs
    have hs1 : -1 < s := lt_trans (by rw [lt_div_iff₀ hcθ_pos]; linarith) hs.1
    have hs2 : s < 1 := lt_trans hs.2 zero_lt_one
    have hcs1 : -1 < -Real.cosh θ * s := by nlinarith [hs.2]
    have hcs2 : -Real.cosh θ * s < 1 := by have := (div_lt_iff₀ hcθ_pos).mp hs.1; linarith
    have hd1 := (Real.hasDerivAt_arccos hs1.ne' hs2.ne).const_mul a
    have hd2 := ((Real.hasDerivAt_arccos hcs1.ne' hcs2.ne).comp s
      ((hasDerivAt_id s).const_mul (-Real.cosh θ))).const_mul b
    have hd_ψ : HasDerivAt ψ (-a / Real.sqrt (1 - s ^ 2) +
        b * Real.cosh θ / Real.sqrt (1 - Real.cosh θ ^ 2 * s ^ 2)) s :=
      (hd1.add hd2).congr_deriv (by
        rw [show (-Real.cosh θ * s) ^ 2 = Real.cosh θ ^ 2 * s ^ 2 by ring]; ring)
    have hev : ψ =ᶠ[𝓝 s] fun _ ↦ d := by
      filter_upwards [isOpen_Ioo.mem_nhds hs] with t ht using hψ_const t ht
    exact hd_ψ.unique ((hasDerivAt_const s d).congr_of_eventuallyEq hev)
  let s₁ := -1 / (2 * Real.cosh θ); let s₂ := -1 / (3 * Real.cosh θ)
  have hs₁_mem : s₁ ∈ I := ⟨by
      change -1 / Real.cosh θ < -1 / (2 * Real.cosh θ)
      rw [div_lt_div_iff₀ hcθ_pos (by positivity)]; linarith,
    div_neg_of_neg_of_pos (by norm_num) (by positivity)⟩
  have hs₂_mem : s₂ ∈ I := ⟨by
      change -1 / Real.cosh θ < -1 / (3 * Real.cosh θ)
      rw [div_lt_div_iff₀ hcθ_pos (by positivity)]; linarith,
    div_neg_of_neg_of_pos (by norm_num) (by positivity)⟩
  have hrel : ∀ s ∈ I, 0 < 1 - s ^ 2 → 0 < 1 - Real.cosh θ ^ 2 * s ^ 2 →
      a * Real.sqrt (1 - Real.cosh θ ^ 2 * s ^ 2) =
        b * Real.cosh θ * Real.sqrt (1 - s ^ 2) := fun s hs h1s hcs ↦ by
    have heq := hψ_deriv_zero s hs; rw [neg_div] at heq
    exact ((div_eq_div_iff (Real.sqrt_pos.mpr hcs).ne' (Real.sqrt_pos.mpr h1s).ne').mp
      (by linarith)).symm
  have h1_s1 : 0 < 1 - s₁ ^ 2 := by
    have : s₁ ^ 2 < 1 := by dsimp [s₁]; rw [div_pow, div_lt_one (by positivity)]; nlinarith
    linarith
  have h1_s2 : 0 < 1 - s₂ ^ 2 := by
    have : s₂ ^ 2 < 1 := by dsimp [s₂]; rw [div_pow, div_lt_one (by positivity)]; nlinarith
    linarith
  have hc_s1 : 1 - Real.cosh θ ^ 2 * s₁ ^ 2 = 3 / 4 := by
    dsimp [s₁]; have := hcθ_pos.ne'; field_simp; ring
  have hc_s2 : 1 - Real.cosh θ ^ 2 * s₂ ^ 2 = 8 / 9 := by
    dsimp [s₂]; have := hcθ_pos.ne'; field_simp; ring
  have hcs1_pos : 0 < 1 - Real.cosh θ ^ 2 * s₁ ^ 2 := by rw [hc_s1]; positivity
  have hcs2_pos : 0 < 1 - Real.cosh θ ^ 2 * s₂ ^ 2 := by rw [hc_s2]; positivity
  have hrel1 := hrel s₁ hs₁_mem h1_s1 hcs1_pos
  have hrel2 := hrel s₂ hs₂_mem h1_s2 hcs2_pos
  rcases eq_or_ne b 0 with rfl | hb_ne
  · simp only [zero_mul] at hrel1
    exact hab.elim (fun h ↦ h ((mul_eq_zero.mp hrel1).resolve_right
      (Real.sqrt_pos.mpr hcs1_pos).ne')) (fun h ↦ h rfl)
  · have hsq_rel1 : a ^ 2 * (3 / 4) = (b * Real.cosh θ) ^ 2 * (1 - s₁ ^ 2) := by
      have hsq := congr_arg (· ^ 2) hrel1
      rwa [mul_pow, Real.sq_sqrt hcs1_pos.le, hc_s1, mul_pow, Real.sq_sqrt h1_s1.le] at hsq
    have hsq_rel2 : a ^ 2 * (8 / 9) = (b * Real.cosh θ) ^ 2 * (1 - s₂ ^ 2) := by
      have hsq := congr_arg (· ^ 2) hrel2
      rwa [mul_pow, Real.sq_sqrt hcs2_pos.le, hc_s2, mul_pow, Real.sq_sqrt h1_s2.le] at hsq
    have hcross : (b * Real.cosh θ) ^ 2 *
        ((3 / 4) * (1 - s₂ ^ 2) - (8 / 9) * (1 - s₁ ^ 2)) = 0 := by
      have hsub : (8 / 9 : ℝ) * (a ^ 2 * (3 / 4)) - (3 / 4) * (a ^ 2 * (8 / 9)) = 0 := by ring
      rw [hsq_rel1, hsq_rel2] at hsub; linarith
    have hdiff_zero : (3 / 4 : ℝ) * (1 - s₂ ^ 2) - (8 / 9) * (1 - s₁ ^ 2) = 0 :=
      (mul_eq_zero.mp hcross).resolve_left (pow_ne_zero 2 (mul_ne_zero hb_ne hcθ_pos.ne'))
    dsimp [s₁, s₂] at hdiff_zero
    have hfalse : (3 / 4 : ℝ) * (1 - (-1 / (3 * Real.cosh θ)) ^ 2) -
        (8 / 9) * (1 - (-1 / (2 * Real.cosh θ)) ^ 2) =
        -5 / 36 * (1 - 1 / Real.cosh θ ^ 2) := by
      have := hcθ_pos.ne'; field_simp; ring
    rw [hfalse] at hdiff_zero
    have : 0 < 1 - 1 / Real.cosh θ ^ 2 := by rw [sub_pos, div_lt_one (by positivity)]; nlinarith
    nlinarith

end GeneralizedCirclePattern
end Papers.arxiv_2504_09172
