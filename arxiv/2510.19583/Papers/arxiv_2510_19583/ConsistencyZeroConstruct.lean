module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Subhrajyoty Roy, Abhik Ghosh, Ayanendranath
   Basu, "Robust Rank Estimation for Noisy Matrices", arXiv:2510.19583 (v1),
   https://arxiv.org/abs/2510.19583. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2510_19583.ConsistencyZeroRate

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.Probability.Independence.Integration
import Mathlib.Probability.Moments.Variance

/-!
# Rank-One Score Construction, Shift Bounds, and Row-0 Concentration Under Pure Noise

Constructs the explicit rank-one perturbation direction $(u, v)$ from row $0$ of a Gaussian
pure-noise matrix $E$, proves exact Gaussian moment formulas and uniform deterministic cubic and
MVT shift lower bounds for $\phi^\alpha$, establishes orthonormal-column and bilinear alignment
identities for $(u, v)$, and proves high-probability concentration for Frobenius noise energy and
row-$0$ score energy $S_v$.

## Main declarations

* `gaussScoreW`, `gaussScoreQ`, `gaussScoreW_const`, `gaussScoreC1`: score functions
  $\psi_\alpha(z) = z\phi(z)^\alpha$, centered quadratic score $q_\alpha(z)$, and normal moments.
* `gauss_rpow_sub_ge_cubic`, `abs_gauss_shift_rpow_diff_sub_one_le`: deterministic cubic-exponential
  lower bound on $\phi(z - \varepsilon)^\alpha - \phi(z)^\alpha$ and MVT shift sensitivity in $r$.
* `rowZeroEnergy`, `rowZeroUnitV`, `rowScoreY`, `rowScoreEnergy`, `rowScoreUnitU`, `rowScoreMatU`,
  `rowZeroMatV`: orthonormal rank-one singular vector pair built from row $0$ of $E$, with
  `rowScoreMatU_isOrthonormalCols`, `rowZeroMatV_isOrthonormalCols`, and
  `sum_gaussScoreW_mul_rowScoreUnitU_mul_rowZeroUnitV`.
* `prob_sum_sq_gt_two_mul_le`, `prob_rowZeroEnergy_lt_half_le`: non-asymptotic concentration bounds
  for $\sum_{i,j} E_{ij}^2$ and $S_v$ under i.i.d. standard Gaussian entries.
-/

public section

open scoped BigOperators ENNReal NNReal Topology
open Filter MeasureTheory ProbabilityTheory Real Set

namespace Papers.arxiv_2510_19583

/-! ## Score Functions and Standard Gaussian Moments -/

/-- Linear DPD score weight $\psi_\alpha(z) = \phi(z)^\alpha z$. -/
noncomputable def gaussScoreW (α z : ℝ) : ℝ := (gaussianPDFReal 0 1 z) ^ α * z

/-- Definitional unfolding of `gaussScoreW`. -/
theorem gaussScoreW_def (α z : ℝ) :
    gaussScoreW α z = (gaussianPDFReal 0 1 z) ^ α * z := by rfl

/-- Second moment constant $c_2(\alpha) = \mathbb{E}[\psi_\alpha(Z)^2] =
(2\pi)^{-\alpha}(1+2\alpha)^{-3/2}$. -/
noncomputable def gaussScoreW_const (α : ℝ) : ℝ :=
  (2 * Real.pi) ^ (-α) * (1 + 2 * α) ^ (-(3 : ℝ) / 2)

/-- Definitional unfolding of `gaussScoreW_const`. -/
theorem gaussScoreW_const_def (α : ℝ) :
    gaussScoreW_const α = (2 * Real.pi) ^ (-α) * (1 + 2 * α) ^ (-(3 : ℝ) / 2) := by rfl

/-- First-order normal scale penalty moment $c_1(\alpha) = C_\alpha^\phi =
(2\pi)^{-\alpha/2}(1+\alpha)^{-3/2}$. -/
noncomputable def gaussScoreC1 (α : ℝ) : ℝ :=
  (2 * Real.pi) ^ (-α / 2) * (1 + α) ^ (-(3 : ℝ) / 2)

/-- Definitional unfolding of `gaussScoreC1`. -/
theorem gaussScoreC1_def (α : ℝ) :
    gaussScoreC1 α = (2 * Real.pi) ^ (-α / 2) * (1 + α) ^ (-(3 : ℝ) / 2) := by rfl

/-- Centered quadratic residual score $q_\alpha(z) = (\frac{\alpha^2}{2} z^2 - \frac{\alpha}{2})
\phi(z)^\alpha + \frac{\alpha}{2} c_1(\alpha)$. -/
noncomputable def gaussScoreQ (α z : ℝ) : ℝ :=
  ((α ^ 2 / 2) * z ^ 2 - α / 2) * (gaussianPDFReal 0 1 z) ^ α + (α / 2) * gaussScoreC1 α

/-- Definitional unfolding of `gaussScoreQ`. -/
theorem gaussScoreQ_def (α z : ℝ) :
    gaussScoreQ α z =
      ((α ^ 2 / 2) * z ^ 2 - α / 2) * (gaussianPDFReal 0 1 z) ^ α +
        (α / 2) * gaussScoreC1 α := by rfl

/-- Positivity of $c_2(\alpha)$ for $\alpha > -1/2$. -/
theorem gaussScoreW_const_pos {α : ℝ} (hα : -1 / 2 < α) : 0 < gaussScoreW_const α := by
  have h12 : 0 < 1 + 2 * α := by linarith
  rw [gaussScoreW_const_def]; positivity

/-- Measurability of $z \mapsto \psi_\alpha(z)$. -/
theorem measurable_gaussScoreW (α : ℝ) : Measurable (gaussScoreW α) := by
  rw [show gaussScoreW α = fun z ↦ (gaussianPDFReal 0 1 z) ^ α * z from funext (gaussScoreW_def α)]
  exact ((continuous_gaussianPDFReal_zero_one.rpow_const fun _ ↦
    Or.inl (gaussianPDFReal_zero_one_pos _).ne').mul continuous_id).measurable

/-- Measurability of $z \mapsto q_\alpha(z)$. -/
theorem measurable_gaussScoreQ (α : ℝ) : Measurable (gaussScoreQ α) := by
  rw [show gaussScoreQ α = fun z ↦ ((α ^ 2 / 2) * z ^ 2 - α / 2) * (gaussianPDFReal 0 1 z) ^ α +
      (α / 2) * gaussScoreC1 α from funext (gaussScoreQ_def α)]
  exact ((((continuous_pow 2 |>.const_mul (α ^ 2 / 2)).sub continuous_const).mul
    (continuous_gaussianPDFReal_zero_one.rpow_const fun _ ↦
      Or.inl (gaussianPDFReal_zero_one_pos _).ne')).add continuous_const).measurable

/-- Ratio identity $c_2(\alpha) / c_1(\alpha) = (2\pi)^{-\alpha/2}
\left(\frac{1+\alpha}{1+2\alpha}\right)^{3/2}$. -/
theorem gaussScoreW_const_div_gaussScoreC1 {α : ℝ} (hα : -1 / 2 < α) :
    gaussScoreW_const α / gaussScoreC1 α =
      (2 * Real.pi) ^ (-α / 2) * ((1 + α) / (1 + 2 * α)) ^ ((3 : ℝ) / 2) := by
  have h1 : dpdPenaltyConst (gaussianPDFReal 0 1) (2 * α) = gaussScoreW_const α := by
    rw [dpdPenaltyConst_gaussianPDFReal (by linarith : -1 < 2 * α), gaussScoreW_const_def]
    congr 1; congr 1; ring
  have h2 : dpdPenaltyConst (gaussianPDFReal 0 1) α = gaussScoreC1 α :=
    dpdPenaltyConst_gaussianPDFReal (by linarith : -1 < α)
  rw [← h1, ← h2, dpdPenaltyConst_two_mul_div_gaussianPDFReal hα]

/-- Uniform bound $|\psi_\alpha(z)| \le (1 + 2/\alpha)(2\pi)^{-\alpha/2}$. -/
theorem abs_gaussScoreW_le {α : ℝ} (hα : 0 < α) (z : ℝ) :
    |gaussScoreW α z| ≤ (1 + 2 / α) * (2 * Real.pi) ^ (-α / 2) := by
  have hnn : 0 ≤ (gaussianPDFReal 0 1 z) ^ α :=
    Real.rpow_nonneg (gaussianPDFReal_zero_one_pos z).le _
  rw [gaussScoreW_def, abs_mul, abs_of_nonneg hnn, mul_comm]
  exact (abs_pow_mul_gaussianPDFReal_rpow_le hα z).2.1

/-- Uniform bound on $|q_\alpha(z)|$ over $z \in \mathbb{R}$. -/
theorem exists_bound_gaussScoreQ {α : ℝ} (hα : 0 < α) :
    ∃ M_Q : ℝ, 0 < M_Q ∧ ∀ z : ℝ, |gaussScoreQ α z| ≤ M_Q := by
  let P := (2 * Real.pi) ^ (-α / 2)
  let M_Q : ℝ := (3 * α / 2) * P + (α / 2) * gaussScoreC1 α
  refine ⟨M_Q, by dsimp [M_Q, P, gaussScoreC1]; positivity, fun z ↦ ?_⟩
  have h2pi : 0 ≤ 2 * Real.pi := by positivity
  have hphi_le : (gaussianPDFReal 0 1 z) ^ α ≤ P :=
    (Real.rpow_le_rpow (gaussianPDFReal_zero_one_pos z).le (gaussianPDFReal_zero_one_le_zero z)
      hα.le).trans_eq (by
        rw [gaussianPDFReal_zero_one_zero, ← Real.rpow_mul h2pi]; congr 1; ring)
  have h1 := (abs_pow_mul_gaussianPDFReal_rpow_le hα z).1
  have htri : |((α ^ 2 / 2) * z ^ 2 - α / 2) * (gaussianPDFReal 0 1 z) ^ α| ≤
      (α ^ 2 / 2) * (z ^ 2 * (gaussianPDFReal 0 1 z) ^ α) +
        (α / 2) * (gaussianPDFReal 0 1 z) ^ α := by
    have hp : 0 ≤ (gaussianPDFReal 0 1 z) ^ α :=
      Real.rpow_nonneg (gaussianPDFReal_zero_one_pos z).le _
    rw [abs_mul, abs_of_nonneg hp]
    have hsub : |(α ^ 2 / 2) * z ^ 2 - α / 2| ≤ (α ^ 2 / 2) * z ^ 2 + α / 2 :=
      (abs_sub _ _).trans_eq (by
        rw [abs_of_nonneg (by positivity : 0 ≤ (α ^ 2 / 2) * z ^ 2),
          abs_of_nonneg (by positivity : 0 ≤ α / 2)])
    exact (mul_le_mul_of_nonneg_right hsub hp).trans_eq (by ring)
  have hc1_nn : 0 ≤ (α / 2) * gaussScoreC1 α := by dsimp [gaussScoreC1]; positivity
  rw [gaussScoreQ_def]
  refine (abs_add_le _ _).trans ?_
  rw [abs_of_nonneg hc1_nn]
  have h2 : (α ^ 2 / 2) * (z ^ 2 * (gaussianPDFReal 0 1 z) ^ α) ≤
      (α ^ 2 / 2) * ((2 / α) * P) := mul_le_mul_of_nonneg_left h1 (by positivity)
  have h3 : (α / 2) * (gaussianPDFReal 0 1 z) ^ α ≤ (α / 2) * P :=
    mul_le_mul_of_nonneg_left hphi_le (by positivity)
  have heq : (α ^ 2 / 2) * ((2 / α) * P) + (α / 2) * P = (3 * α / 2) * P := by
    field_simp [hα.ne']; ring
  dsimp [M_Q]; linarith

/-- Centered first moment $\mathbb{E}[\psi_\alpha(Z)] = 0$. -/
theorem integral_gaussScoreW_eq_zero {α : ℝ} :
    ∫ z : ℝ, gaussScoreW α z * gaussianPDFReal 0 1 z = 0 := by
  let g : ℝ → ℝ := fun z ↦ gaussScoreW α z * gaussianPDFReal 0 1 z
  have hneg : ∀ z : ℝ, g (-z) = -g z := fun z ↦ by
    simp only [g, gaussScoreW_def, gaussianPDFReal_zero_one_neg]; ring
  have h_eq : ∫ z : ℝ, g (-z) = -∫ z : ℝ, g z := by
    simp_rw [hneg, integral_neg]
  have hzero : ∫ z : ℝ, g z = 0 := by linarith [integral_neg_eq_self g volume, h_eq]
  exact hzero

/-- Second moment $\mathbb{E}[\psi_\alpha(Z)^2] = c_2(\alpha)$. -/
theorem integral_gaussScoreW_sq_eq {α : ℝ} (hα : -1 / 2 < α) :
    ∫ z : ℝ, (gaussScoreW α z) ^ 2 * gaussianPDFReal 0 1 z = gaussScoreW_const α := by
  have hcongr : (fun z : ℝ ↦ (gaussScoreW α z) ^ 2 * gaussianPDFReal 0 1 z) =
      fun z : ℝ ↦ z ^ 2 * (gaussianPDFReal 0 1 z) ^ (1 + 2 * α) := funext fun z ↦ by
    have hpos := gaussianPDFReal_zero_one_pos z
    have hsq : ((gaussianPDFReal 0 1 z) ^ α) ^ 2 = (gaussianPDFReal 0 1 z) ^ (2 * α) := by
      rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul hpos.le]; congr 1; ring
    have hadd : (gaussianPDFReal 0 1 z) ^ (2 * α) * gaussianPDFReal 0 1 z =
        (gaussianPDFReal 0 1 z) ^ (1 + 2 * α) := by
      rw [add_comm, Real.rpow_add_one hpos.ne']
    rw [gaussScoreW_def, mul_pow, hsq]
    calc (gaussianPDFReal 0 1 z) ^ (2 * α) * z ^ 2 * gaussianPDFReal 0 1 z
        = z ^ 2 * ((gaussianPDFReal 0 1 z) ^ (2 * α) * gaussianPDFReal 0 1 z) := by ring
      _ = _ := by rw [hadd]
  rw [hcongr, integral_sq_mul_gaussianPDFReal_rpow (by linarith), gaussScoreW_const_def]
  congr 1; congr 1; ring

/-- Centered quadratic score expectation $\mathbb{E}[q_\alpha(Z)] = 0$. -/
theorem integral_gaussScoreQ_eq_zero {α : ℝ} (hα : -1 < α) :
    ∫ z : ℝ, gaussScoreQ α z * gaussianPDFReal 0 1 z = 0 := by
  have h1a : 0 < 1 + α := by linarith
  have hcongr : (fun z : ℝ ↦ gaussScoreQ α z * gaussianPDFReal 0 1 z) =
      fun z : ℝ ↦ ((α ^ 2 / 2) * (z ^ 2 * (gaussianPDFReal 0 1 z) ^ (1 + α)) -
        (α / 2) * (gaussianPDFReal 0 1 z) ^ (1 + α)) +
        ((α / 2) * gaussScoreC1 α) * gaussianPDFReal 0 1 z := funext fun z ↦ by
    have hadd : (gaussianPDFReal 0 1 z) ^ α * gaussianPDFReal 0 1 z =
        (gaussianPDFReal 0 1 z) ^ (1 + α) := by
      rw [add_comm, Real.rpow_add_one (gaussianPDFReal_zero_one_pos z).ne']
    rw [gaussScoreQ_def]
    calc (((α ^ 2 / 2) * z ^ 2 - α / 2) * (gaussianPDFReal 0 1 z) ^ α +
          (α / 2) * gaussScoreC1 α) * gaussianPDFReal 0 1 z
        = (α ^ 2 / 2) * (z ^ 2 * ((gaussianPDFReal 0 1 z) ^ α * gaussianPDFReal 0 1 z)) -
            (α / 2) * ((gaussianPDFReal 0 1 z) ^ α * gaussianPDFReal 0 1 z) +
            ((α / 2) * gaussScoreC1 α) * gaussianPDFReal 0 1 z := by ring
      _ = _ := by rw [hadd]
  have h0b : Integrable (fun z : ℝ ↦ (gaussianPDFReal 0 1 z) ^ (1 + α)) := by
    simpa using integrable_even_pow_mul_gaussianPDFReal_rpow 0 hα
  have h2b : Integrable (fun z : ℝ ↦ z ^ 2 * (gaussianPDFReal 0 1 z) ^ (1 + α)) := by
    simpa using integrable_even_pow_mul_gaussianPDFReal_rpow 1 hα
  have h0 := h0b.const_mul (α / 2)
  have h2 := h2b.const_mul (α ^ 2 / 2)
  have h1 := integrable_gaussianPDFReal_zero_one.const_mul ((α / 2) * gaussScoreC1 α)
  have h20 : Integrable (fun z : ℝ ↦ (α ^ 2 / 2) * (z ^ 2 * (gaussianPDFReal 0 1 z) ^ (1 + α)) -
      (α / 2) * (gaussianPDFReal 0 1 z) ^ (1 + α)) := h2.sub h0
  rw [hcongr, integral_add h20 h1, integral_sub h2 h0, integral_const_mul, integral_const_mul,
    integral_const_mul, integral_sq_mul_gaussianPDFReal_rpow hα,
    integral_gaussianPDFReal_rpow hα, integral_gaussianPDFReal_eq_one 0 one_ne_zero, mul_one,
    gaussScoreC1_def]
  have hrp : (1 + α) ^ (-(1 : ℝ) / 2) = (1 + α) * (1 + α) ^ (-(3 : ℝ) / 2) := by
    conv_lhs => rw [show (-(1 : ℝ) / 2 : ℝ) = 1 + (-(3 : ℝ) / 2) by norm_num,
      Real.rpow_one_add' h1a.le (by norm_num)]
  rw [hrp]; ring

/-! ## Deterministic Cubic-Exponential and MVT Shift Lower Bounds -/

/-- Exact cubic-exponential lower bound on $\phi(z - \varepsilon)^\alpha - \phi(z)^\alpha$ for all
$z, \varepsilon \in \mathbb{R}$, with uniform constants $C_3, C_4, C_5, C_6 \ge 0$ depending only on
$\alpha > 0$. -/
theorem gauss_rpow_sub_ge_cubic {α : ℝ} (hα : 0 < α) :
    ∃ C₃ C₄ C₅ C₆ : ℝ, 0 ≤ C₃ ∧ 0 ≤ C₄ ∧ 0 ≤ C₅ ∧ 0 ≤ C₆ ∧
      ∀ z ε : ℝ,
        α * gaussScoreW α z * ε + (gaussScoreQ α z - (α / 2) * gaussScoreC1 α) * ε ^ 2 -
          (C₃ * |ε| ^ 3 + C₄ * ε ^ 4 + C₅ * |ε| ^ 5 + C₆ * ε ^ 6) ≤
        (gaussianPDFReal 0 1 (z - ε)) ^ α - (gaussianPDFReal 0 1 z) ^ α := by
  let P := (2 * Real.pi) ^ (-α / 2)
  let C₃ : ℝ := (α ^ 2 / 2 * (1 + 2 / α) + α ^ 3 / 6 * (1 + (4 / α) ^ 2)) * P
  let C₄ : ℝ := (α ^ 2 / 8 + α ^ 3 / 4 * (2 / α)) * P
  let C₅ : ℝ := (α ^ 3 / 8 * (1 + 2 / α)) * P
  let C₆ : ℝ := (α ^ 3 / 48) * P
  refine ⟨C₃, C₄, C₅, C₆, by positivity, by positivity, by positivity, by positivity, fun z ε ↦ ?_⟩
  have h2pi : 0 < 2 * Real.pi := by positivity
  have hphi_nn : 0 ≤ (gaussianPDFReal 0 1 z) ^ α :=
    Real.rpow_nonneg (gaussianPDFReal_zero_one_pos z).le _
  have hphi_le : (gaussianPDFReal 0 1 z) ^ α ≤ P :=
    (Real.rpow_le_rpow (gaussianPDFReal_zero_one_pos z).le (gaussianPDFReal_zero_one_le_zero z)
      hα.le).trans_eq (by
        rw [gaussianPDFReal_zero_one_zero, ← Real.rpow_mul h2pi.le]; congr 1; ring)
  let t : ℝ := α * z * ε - (α / 2) * ε ^ 2
  have hshift : (gaussianPDFReal 0 1 (z - ε)) ^ α = (gaussianPDFReal 0 1 z) ^ α * Real.exp t := by
    have hrp (y : ℝ) : (gaussianPDFReal 0 1 y) ^ α = P * Real.exp (-(α / 2) * y ^ 2) := by
      rw [gaussianPDFReal_zero_one_eq, Real.mul_rpow (Real.rpow_nonneg h2pi.le _)
        (Real.exp_pos _).le, ← Real.rpow_mul h2pi.le, ← Real.exp_mul]
      congr 1 <;> congr 1 <;> ring
    rw [hrp (z - ε), hrp z, mul_assoc, ← Real.exp_add]
    congr 2; dsimp [t]; ring
  have hcub := mul_le_mul_of_nonneg_left (exp_sub_one_ge_cubic t) hphi_nn
  have hexp_ge : (gaussianPDFReal 0 1 z) ^ α * (t + t ^ 2 / 2 + t ^ 3 / 6) ≤
      (gaussianPDFReal 0 1 (z - ε)) ^ α - (gaussianPDFReal 0 1 z) ^ α := by
    rw [hshift]; linarith
  have hexpand : (gaussianPDFReal 0 1 z) ^ α * (t + t ^ 2 / 2 + t ^ 3 / 6) =
      α * gaussScoreW α z * ε + (gaussScoreQ α z - (α / 2) * gaussScoreC1 α) * ε ^ 2 +
      ((-(α ^ 2 / 2) * z + (α ^ 3 / 6) * z ^ 3) * (gaussianPDFReal 0 1 z) ^ α * ε ^ 3 +
       ((α ^ 2 / 8) - (α ^ 3 / 4) * z ^ 2) * (gaussianPDFReal 0 1 z) ^ α * ε ^ 4 +
       ((α ^ 3 / 8) * z) * (gaussianPDFReal 0 1 z) ^ α * ε ^ 5 -
       (α ^ 3 / 48) * (gaussianPDFReal 0 1 z) ^ α * ε ^ 6) := by
    dsimp [t]; rw [gaussScoreW_def, gaussScoreQ_def]; ring
  have hy := abs_pow_mul_gaussianPDFReal_rpow_le hα z
  have h3_bd : |(-(α ^ 2 / 2) * z + (α ^ 3 / 6) * z ^ 3) * (gaussianPDFReal 0 1 z) ^ α * ε ^ 3| ≤
      C₃ * |ε| ^ 3 := by
    rw [abs_mul, abs_mul, abs_of_nonneg hphi_nn, abs_pow]
    have hcoeff : |-(α ^ 2 / 2) * z + (α ^ 3 / 6) * z ^ 3| * (gaussianPDFReal 0 1 z) ^ α ≤ C₃ := by
      have ha : |-(α ^ 2 / 2) * z + (α ^ 3 / 6) * z ^ 3| ≤
          (α ^ 2 / 2) * |z| + (α ^ 3 / 6) * |z| ^ 3 := by
        refine (abs_add_le _ _).trans_eq ?_
        rw [abs_mul, abs_neg, abs_of_nonneg (by positivity : 0 ≤ α ^ 2 / 2),
          abs_mul, abs_of_nonneg (by positivity : 0 ≤ α ^ 3 / 6), abs_pow]
      calc |-(α ^ 2 / 2) * z + (α ^ 3 / 6) * z ^ 3| * (gaussianPDFReal 0 1 z) ^ α
          ≤ ((α ^ 2 / 2) * |z| + (α ^ 3 / 6) * |z| ^ 3) * (gaussianPDFReal 0 1 z) ^ α :=
            mul_le_mul_of_nonneg_right ha hphi_nn
        _ = (α ^ 2 / 2) * (|z| * (gaussianPDFReal 0 1 z) ^ α) +
              (α ^ 3 / 6) * (|z| ^ 3 * (gaussianPDFReal 0 1 z) ^ α) := by ring
        _ ≤ (α ^ 2 / 2) * ((1 + 2 / α) * P) + (α ^ 3 / 6) * ((1 + (4 / α) ^ 2) * P) :=
            add_le_add (mul_le_mul_of_nonneg_left hy.2.1 (by positivity))
              (mul_le_mul_of_nonneg_left hy.2.2.2 (by positivity))
        _ = C₃ := by dsimp [C₃]; ring
    exact mul_le_mul_of_nonneg_right hcoeff (by positivity)
  have h4_bd : |((α ^ 2 / 8) - (α ^ 3 / 4) * z ^ 2) * (gaussianPDFReal 0 1 z) ^ α * ε ^ 4| ≤
      C₄ * ε ^ 4 := by
    rw [abs_mul, abs_mul, abs_of_nonneg hphi_nn, abs_of_nonneg (by positivity : 0 ≤ ε ^ 4)]
    have hcoeff : |(α ^ 2 / 8) - (α ^ 3 / 4) * z ^ 2| * (gaussianPDFReal 0 1 z) ^ α ≤ C₄ := by
      have ha : |(α ^ 2 / 8) - (α ^ 3 / 4) * z ^ 2| ≤ α ^ 2 / 8 + (α ^ 3 / 4) * z ^ 2 := by
        refine (abs_sub _ _).trans_eq ?_
        rw [abs_of_nonneg (by positivity : 0 ≤ α ^ 2 / 8),
          abs_of_nonneg (by positivity : 0 ≤ (α ^ 3 / 4) * z ^ 2)]
      calc |(α ^ 2 / 8) - (α ^ 3 / 4) * z ^ 2| * (gaussianPDFReal 0 1 z) ^ α
          ≤ (α ^ 2 / 8 + (α ^ 3 / 4) * z ^ 2) * (gaussianPDFReal 0 1 z) ^ α :=
            mul_le_mul_of_nonneg_right ha hphi_nn
        _ = (α ^ 2 / 8) * (gaussianPDFReal 0 1 z) ^ α +
              (α ^ 3 / 4) * (z ^ 2 * (gaussianPDFReal 0 1 z) ^ α) := by ring
        _ ≤ (α ^ 2 / 8) * P + (α ^ 3 / 4) * ((2 / α) * P) :=
            add_le_add (mul_le_mul_of_nonneg_left hphi_le (by positivity))
              (mul_le_mul_of_nonneg_left hy.1 (by positivity))
        _ = C₄ := by dsimp [C₄]; ring
    exact mul_le_mul_of_nonneg_right hcoeff (by positivity)
  have h5_bd : |((α ^ 3 / 8) * z) * (gaussianPDFReal 0 1 z) ^ α * ε ^ 5| ≤ C₅ * |ε| ^ 5 := by
    rw [abs_mul, abs_mul, abs_of_nonneg hphi_nn, abs_pow, abs_mul,
      abs_of_nonneg (by positivity : 0 ≤ α ^ 3 / 8)]
    have hcoeff : (α ^ 3 / 8) * |z| * (gaussianPDFReal 0 1 z) ^ α ≤ C₅ := by
      rw [mul_assoc]; exact (mul_le_mul_of_nonneg_left hy.2.1 (by positivity)).trans_eq (by
        dsimp [C₅]; ring)
    exact mul_le_mul_of_nonneg_right hcoeff (by positivity)
  have h6_bd : |(α ^ 3 / 48) * (gaussianPDFReal 0 1 z) ^ α * ε ^ 6| ≤ C₆ * ε ^ 6 := by
    rw [abs_mul, abs_mul, abs_of_nonneg (by positivity : 0 ≤ α ^ 3 / 48), abs_of_nonneg hphi_nn,
      abs_of_nonneg (by positivity : 0 ≤ ε ^ 6)]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hphi_le (by positivity))
      (by positivity)
  rw [hexpand] at hexp_ge
  linarith [neg_le_of_abs_le h3_bd, neg_le_of_abs_le h4_bd, neg_le_of_abs_le h5_bd,
    le_of_abs_le h6_bd]

/-- Double mean-value theorem sensitivity bound on $(\phi(r z - \varepsilon)^\alpha -
\phi(r z)^\alpha) - (\phi(z - \varepsilon)^\alpha - \phi(z)^\alpha)$. -/
theorem abs_gauss_shift_rpow_diff_sub_one_le {α : ℝ} (hα : 0 < α) (r z ε : ℝ) :
    |((gaussianPDFReal 0 1 (r * z - ε)) ^ α - (gaussianPDFReal 0 1 (r * z)) ^ α) -
        ((gaussianPDFReal 0 1 (z - ε)) ^ α - (gaussianPDFReal 0 1 z) ^ α)| ≤
      3 * α * (2 * Real.pi) ^ (-α / 2) * |r - 1| * |z| * |ε| := by
  let P := (2 * Real.pi) ^ (-α / 2)
  let g : ℝ → ℝ := fun x ↦ -α * (x * (gaussianPDFReal 0 1 x) ^ α)
  have hd_phi (x : ℝ) : HasDerivAt (fun y : ℝ ↦ (gaussianPDFReal 0 1 y) ^ α) (g x) x := by
    have hrp := (Real.hasDerivAt_rpow_const
      (Or.inl (gaussianPDFReal_zero_one_pos x).ne') (p := α)).comp x
      (hasDerivAt_gaussianPDFReal_zero_one x)
    refine hrp.congr_deriv ?_
    have heq : (gaussianPDFReal 0 1 x) ^ (α - 1) * gaussianPDFReal 0 1 x =
        (gaussianPDFReal 0 1 x) ^ α := by
      conv_rhs => rw [show α = (α - 1) + 1 by ring,
        Real.rpow_add_one (gaussianPDFReal_zero_one_pos x).ne']
    rw [show α * (gaussianPDFReal 0 1 x) ^ (α - 1) * (-x * gaussianPDFReal 0 1 x) =
        -α * (x * ((gaussianPDFReal 0 1 x) ^ (α - 1) * gaussianPDFReal 0 1 x)) by ring, heq]
  have hd_g (x : ℝ) : HasDerivAt g (-α * (1 - α * x ^ 2) * (gaussianPDFReal 0 1 x) ^ α) x := by
    have hm := (hasDerivAt_id x).mul (hd_phi x)
    have hcm := hm.const_mul (-α)
    refine hcm.congr_deriv ?_
    dsimp [g]; ring
  have hg_bd (x : ℝ) : |-α * (1 - α * x ^ 2) * (gaussianPDFReal 0 1 x) ^ α| ≤ 3 * α * P := by
    have h2pi : 0 ≤ 2 * Real.pi := by positivity
    have hphi_nn : 0 ≤ (gaussianPDFReal 0 1 x) ^ α :=
      Real.rpow_nonneg (gaussianPDFReal_zero_one_pos x).le _
    have hphi_le : (gaussianPDFReal 0 1 x) ^ α ≤ P :=
      (Real.rpow_le_rpow (gaussianPDFReal_zero_one_pos x).le (gaussianPDFReal_zero_one_le_zero x)
        hα.le).trans_eq (by
          rw [gaussianPDFReal_zero_one_zero, ← Real.rpow_mul h2pi]; congr 1; ring)
    have h2 := (abs_pow_mul_gaussianPDFReal_rpow_le hα x).1
    rw [abs_mul, abs_mul, abs_neg, abs_of_pos hα, abs_of_nonneg hphi_nn]
    have h1x : |1 - α * x ^ 2| ≤ 1 + α * x ^ 2 := by
      refine (abs_sub _ _).trans_eq ?_
      rw [abs_one, abs_of_nonneg (by positivity : 0 ≤ α * x ^ 2)]
    calc α * |1 - α * x ^ 2| * (gaussianPDFReal 0 1 x) ^ α
        ≤ α * (1 + α * x ^ 2) * (gaussianPDFReal 0 1 x) ^ α :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h1x hα.le) hphi_nn
      _ = α * (gaussianPDFReal 0 1 x) ^ α + α ^ 2 * (x ^ 2 * (gaussianPDFReal 0 1 x) ^ α) := by
          ring
      _ ≤ α * P + α ^ 2 * ((2 / α) * P) :=
          add_le_add (mul_le_mul_of_nonneg_left hphi_le hα.le)
            (mul_le_mul_of_nonneg_left h2 (by positivity))
      _ = 3 * α * P := by field_simp [hα.ne']; ring
  have hg_lip (a b : ℝ) : |g a - g b| ≤ 3 * α * P * |a - b| := by
    have hseg {u v : ℝ} (huv : u ≤ v) : |g v - g u| ≤ 3 * α * P * (v - u) := by
      simpa only [Real.norm_eq_abs] using norm_image_sub_le_of_norm_deriv_le_segment'
        (fun x _ ↦ (hd_g x).hasDerivWithinAt)
        (fun x _ ↦ by rw [Real.norm_eq_abs]; exact hg_bd x) v ⟨huv, le_rfl⟩
    rcases le_total a b with h | h
    · rw [abs_sub_comm (g a), abs_sub_comm a, abs_of_nonneg (sub_nonneg.mpr h)]; exact hseg h
    · rw [abs_of_nonneg (sub_nonneg.mpr h)]; exact hseg h
  let F : ℝ → ℝ := fun u ↦
    (gaussianPDFReal 0 1 (u * z - ε)) ^ α - (gaussianPDFReal 0 1 (u * z)) ^ α
  let F' : ℝ → ℝ := fun u ↦ z * (g (u * z - ε) - g (u * z))
  have hd_F (u : ℝ) : HasDerivAt F (F' u) u := by
    have hlin1 : HasDerivAt (fun x : ℝ ↦ x * z - ε) z u := by
      simpa using ((hasDerivAt_id u).mul_const z).sub_const ε
    have hlin2 : HasDerivAt (fun x : ℝ ↦ x * z) z u := by
      simpa using (hasDerivAt_id u).mul_const z
    have hF : F = ((fun y : ℝ ↦ (gaussianPDFReal 0 1 y) ^ α) ∘ fun x : ℝ ↦ x * z - ε) -
        ((fun y : ℝ ↦ (gaussianPDFReal 0 1 y) ^ α) ∘ fun x : ℝ ↦ x * z) := rfl
    rw [hF]
    exact (((hd_phi (u * z - ε)).comp u hlin1).sub ((hd_phi (u * z)).comp u hlin2)).congr_deriv
      (by dsimp [F']; ring)
  have hF_bd (u : ℝ) : |F' u| ≤ 3 * α * P * |z| * |ε| := by
    dsimp [F']; rw [abs_mul]
    have hgl := hg_lip (u * z - ε) (u * z)
    rw [show (u * z - ε) - u * z = -ε by ring, abs_neg] at hgl
    calc |z| * |g (u * z - ε) - g (u * z)| ≤ |z| * (3 * α * P * |ε|) :=
          mul_le_mul_of_nonneg_left hgl (abs_nonneg z)
      _ = 3 * α * P * |z| * |ε| := by ring
  have hF_lip (u v : ℝ) : |F u - F v| ≤ (3 * α * P * |z| * |ε|) * |u - v| := by
    have hseg {a b : ℝ} (hab : a ≤ b) : |F b - F a| ≤ (3 * α * P * |z| * |ε|) * (b - a) := by
      simpa only [Real.norm_eq_abs] using norm_image_sub_le_of_norm_deriv_le_segment'
        (fun x _ ↦ (hd_F x).hasDerivWithinAt)
        (fun x _ ↦ by rw [Real.norm_eq_abs]; exact hF_bd x) b ⟨hab, le_rfl⟩
    rcases le_total u v with h | h
    · rw [abs_sub_comm (F u), abs_sub_comm u, abs_of_nonneg (sub_nonneg.mpr h)]; exact hseg h
    · rw [abs_of_nonneg (sub_nonneg.mpr h)]; exact hseg h
  simpa only [F, one_mul] using (hF_lip r 1).trans_eq (by ring)

/-! ## Explicit Row-0 Rank-One Construction and Orthonormality -/

/-- Row-$0$ squared score norm $S_v = \sum_{j=0}^{p-1} \psi_\alpha(E_{0j})^2$. -/
noncomputable def rowZeroEnergy {n p : ℕ} (α : ℝ) (E : Fin n → Fin p → ℝ) : ℝ :=
  if h : 0 < n then ∑ j : Fin p, (gaussScoreW α (E ⟨0, h⟩ j)) ^ 2 else 0

/-- Definitional evaluation of `rowZeroEnergy` when $0 < n$. -/
theorem rowZeroEnergy_eq {n p : ℕ} (hn : 0 < n) (α : ℝ) (E : Fin n → Fin p → ℝ) :
    rowZeroEnergy α E = ∑ j : Fin p, (gaussScoreW α (E ⟨0, hn⟩ j)) ^ 2 := by
  simp [rowZeroEnergy, hn]

/-- Unit column vector $v_j$ aligned with row $0$ of $\psi_\alpha(E)$. -/
noncomputable def rowZeroUnitV {n p : ℕ} (α : ℝ) (E : Fin n → Fin p → ℝ) (j : Fin p) : ℝ :=
  if h : 0 < n ∧ 0 < rowZeroEnergy α E then
    gaussScoreW α (E ⟨0, h.1⟩ j) / Real.sqrt (rowZeroEnergy α E)
  else if j.1 = 0 then 1 else 0

/-- Definitional unfolding of `rowZeroUnitV`. -/
theorem rowZeroUnitV_def {n p : ℕ} (α : ℝ) (E : Fin n → Fin p → ℝ) (j : Fin p) :
    rowZeroUnitV α E j =
      if h : 0 < n ∧ 0 < rowZeroEnergy α E then
        gaussScoreW α (E ⟨0, h.1⟩ j) / Real.sqrt (rowZeroEnergy α E)
      else if j.1 = 0 then 1 else 0 := by rfl

/-- Evaluation of `rowZeroUnitV` when $0 < n$ and $0 < S_v$. -/
theorem rowZeroUnitV_eq_of_pos {n p : ℕ} (hn : 0 < n) (α : ℝ) (E : Fin n → Fin p → ℝ)
    (hSv : 0 < rowZeroEnergy α E) (j : Fin p) :
    rowZeroUnitV α E j = gaussScoreW α (E ⟨0, hn⟩ j) / Real.sqrt (rowZeroEnergy α E) := by
  simp only [rowZeroUnitV, hn, hSv, and_self, ↓reduceDIte]

/-- Row-$i$ score projection $y_i = \sum_{j=0}^{p-1} \psi_\alpha(E_{ij}) v_j$ for $i \ne 0$,
and $y_0 = 0$. -/
noncomputable def rowScoreY {n p : ℕ} (α : ℝ) (E : Fin n → Fin p → ℝ) (i : Fin n) : ℝ :=
  if i.1 = 0 then 0 else ∑ j : Fin p, gaussScoreW α (E i j) * rowZeroUnitV α E j

/-- Definitional unfolding of `rowScoreY`. -/
theorem rowScoreY_def {n p : ℕ} (α : ℝ) (E : Fin n → Fin p → ℝ) (i : Fin n) :
    rowScoreY α E i =
      if i.1 = 0 then 0 else ∑ j : Fin p, gaussScoreW α (E i j) * rowZeroUnitV α E j := by rfl

/-- Vanishing of `rowScoreY` at row $0$. -/
theorem rowScoreY_zero {n p : ℕ} (α : ℝ) (E : Fin n → Fin p → ℝ) {i : Fin n} (hi0 : i.1 = 0) :
    rowScoreY α E i = 0 := by
  simp only [rowScoreY, hi0, ↓reduceIte]

/-- Evaluation of `rowScoreY` for $i \ne 0$. -/
theorem rowScoreY_ne_zero {n p : ℕ} (α : ℝ) (E : Fin n → Fin p → ℝ) {i : Fin n}
    (hi0 : i.1 ≠ 0) :
    rowScoreY α E i = ∑ j : Fin p, gaussScoreW α (E i j) * rowZeroUnitV α E j := by
  simp only [rowScoreY, hi0, ↓reduceIte]

/-- Squared norm $S_y = \sum_{i=1}^{n-1} y_i^2$. -/
noncomputable def rowScoreEnergy {n p : ℕ} (α : ℝ) (E : Fin n → Fin p → ℝ) : ℝ :=
  ∑ i : Fin n, (rowScoreY α E i) ^ 2

/-- Definitional unfolding of `rowScoreEnergy`. -/
theorem rowScoreEnergy_def {n p : ℕ} (α : ℝ) (E : Fin n → Fin p → ℝ) :
    rowScoreEnergy α E = ∑ i : Fin n, (rowScoreY α E i) ^ 2 := by rfl

/-- Unit left singular vector $u_i$ normalized from $y_i$ ($u_0 = 0$ whenever $S_y > 0$). -/
noncomputable def rowScoreUnitU {n p : ℕ} (α : ℝ) (E : Fin n → Fin p → ℝ) (i : Fin n) : ℝ :=
  if 0 < rowScoreEnergy α E then
    if i.1 = 0 then 0 else rowScoreY α E i / Real.sqrt (rowScoreEnergy α E)
  else if i.1 = 0 then 1 else 0

/-- Definitional unfolding of `rowScoreUnitU`. -/
theorem rowScoreUnitU_def {n p : ℕ} (α : ℝ) (E : Fin n → Fin p → ℝ) (i : Fin n) :
    rowScoreUnitU α E i =
      if 0 < rowScoreEnergy α E then
        if i.1 = 0 then 0 else rowScoreY α E i / Real.sqrt (rowScoreEnergy α E)
      else if i.1 = 0 then 1 else 0 := by rfl

/-- Evaluation of `rowScoreUnitU` at row $0$ when $0 < S_y$. -/
theorem rowScoreUnitU_zero_of_pos {n p : ℕ} (α : ℝ) (E : Fin n → Fin p → ℝ)
    (hSy : 0 < rowScoreEnergy α E) {i : Fin n} (hi0 : i.1 = 0) :
    rowScoreUnitU α E i = 0 := by
  simp only [rowScoreUnitU, hSy, hi0, ↓reduceIte]

/-- Evaluation of `rowScoreUnitU` at row $i \ne 0$ when $0 < S_y$. -/
theorem rowScoreUnitU_ne_zero_of_pos {n p : ℕ} (α : ℝ) (E : Fin n → Fin p → ℝ)
    (hSy : 0 < rowScoreEnergy α E) {i : Fin n} (hi0 : i.1 ≠ 0) :
    rowScoreUnitU α E i = rowScoreY α E i / Real.sqrt (rowScoreEnergy α E) := by
  simp only [rowScoreUnitU, hSy, hi0, ↓reduceIte]

/-- Single-column matrix `Matrix (Fin n) (Fin 1) ℝ` formed from `rowScoreUnitU`. -/
noncomputable def rowScoreMatU {n p : ℕ} (α : ℝ) (E : Fin n → Fin p → ℝ) :
    Matrix (Fin n) (Fin 1) ℝ :=
  Matrix.of fun i _ ↦ rowScoreUnitU α E i

/-- Entrywise evaluation of `rowScoreMatU`. -/
@[simp] theorem rowScoreMatU_apply {n p : ℕ} (α : ℝ) (E : Fin n → Fin p → ℝ)
    (i : Fin n) (k : Fin 1) : rowScoreMatU α E i k = rowScoreUnitU α E i := by
  simp only [rowScoreMatU, Matrix.of_apply]

/-- Single-column matrix `Matrix (Fin p) (Fin 1) ℝ` formed from `rowZeroUnitV`. -/
noncomputable def rowZeroMatV {n p : ℕ} (α : ℝ) (E : Fin n → Fin p → ℝ) :
    Matrix (Fin p) (Fin 1) ℝ :=
  Matrix.of fun j _ ↦ rowZeroUnitV α E j

/-- Entrywise evaluation of `rowZeroMatV`. -/
@[simp] theorem rowZeroMatV_apply {n p : ℕ} (α : ℝ) (E : Fin n → Fin p → ℝ)
    (j : Fin p) (k : Fin 1) : rowZeroMatV α E j k = rowZeroUnitV α E j := by
  simp only [rowZeroMatV, Matrix.of_apply]

/-- Whenever $p \ne 0$, `rowZeroUnitV` always has Euclidean norm $1$. -/
theorem sum_sq_rowZeroUnitV {n p : ℕ} (hp : p ≠ 0) (α : ℝ) (E : Fin n → Fin p → ℝ) :
    ∑ j : Fin p, (rowZeroUnitV α E j) ^ 2 = 1 := by
  by_cases h : 0 < n ∧ 0 < rowZeroEnergy α E
  · have hterm (j : Fin p) :
        (rowZeroUnitV α E j) ^ 2 = (gaussScoreW α (E ⟨0, h.1⟩ j)) ^ 2 / rowZeroEnergy α E := by
      simp only [rowZeroUnitV, h, and_self, ↓reduceDIte, div_pow, Real.sq_sqrt h.2.le]
    simp_rw [hterm, ← Finset.sum_div, ← rowZeroEnergy_eq h.1, div_self h.2.ne']
  · have hterm (j : Fin p) : (rowZeroUnitV α E j) ^ 2 = if j.1 = 0 then 1 else 0 := by
      dsimp only [rowZeroUnitV]; split_ifs <;> simp_all
    simp_rw [hterm]
    let j₀ : Fin p := ⟨0, Nat.pos_of_ne_zero hp⟩
    rw [Finset.sum_eq_single j₀ (fun j _ hj ↦ by
      have hv : j.1 ≠ 0 := fun hj0 ↦ hj (Fin.ext hj0)
      simp [hv]) (fun hm ↦ absurd (Finset.mem_univ j₀) hm)]
    simp [j₀]

/-- Whenever $n \ne 0$, `rowScoreUnitU` always has Euclidean norm $1$. -/
theorem sum_sq_rowScoreUnitU {n p : ℕ} (hn : n ≠ 0) (α : ℝ) (E : Fin n → Fin p → ℝ) :
    ∑ i : Fin n, (rowScoreUnitU α E i) ^ 2 = 1 := by
  by_cases h : 0 < rowScoreEnergy α E
  · have hzero (i : Fin n) :
        (rowScoreUnitU α E i) ^ 2 = (rowScoreY α E i) ^ 2 / rowScoreEnergy α E := by
      simp only [rowScoreUnitU, h, ↓reduceIte]
      split_ifs with hi
      · simp [rowScoreY, hi]
      · rw [div_pow, Real.sq_sqrt h.le]
    simp_rw [hzero, ← Finset.sum_div, ← rowScoreEnergy_def, div_self h.ne']
  · have hterm (i : Fin n) : (rowScoreUnitU α E i) ^ 2 = if i.1 = 0 then 1 else 0 := by
      simp only [rowScoreUnitU, h, ↓reduceIte]; split_ifs <;> norm_num
    simp_rw [hterm]
    let i₀ : Fin n := ⟨0, Nat.pos_of_ne_zero hn⟩
    rw [Finset.sum_eq_single i₀ (fun i _ hi ↦ by
      have hv : i.1 ≠ 0 := fun hi0 ↦ hi (Fin.ext hi0)
      simp [hv]) (fun hm ↦ absurd (Finset.mem_univ i₀) hm)]
    simp [i₀]

/-- `rowZeroMatV` always has orthonormal columns for $p \ne 0$. -/
theorem rowZeroMatV_isOrthonormalCols {n p : ℕ} (hp : p ≠ 0) (α : ℝ) (E : Fin n → Fin p → ℝ) :
    (rowZeroMatV α E).IsOrthonormalCols := by
  rw [Matrix.isOrthonormalCols_iff]; ext a b; fin_cases a; fin_cases b
  simpa only [rowZeroMatV, Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply, sq,
    Matrix.one_apply_eq] using sum_sq_rowZeroUnitV hp α E

/-- `rowScoreMatU` always has orthonormal columns for $n \ne 0$. -/
theorem rowScoreMatU_isOrthonormalCols {n p : ℕ} (hn : n ≠ 0) (α : ℝ) (E : Fin n → Fin p → ℝ) :
    (rowScoreMatU α E).IsOrthonormalCols := by
  rw [Matrix.isOrthonormalCols_iff]; ext a b; fin_cases a; fin_cases b
  simpa only [rowScoreMatU, Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply, sq,
    Matrix.one_apply_eq] using sum_sq_rowScoreUnitU hn α E

/-- On $0 < S_y$, the bilinear score alignment $\sum_{i,j} \psi_\alpha(E_{ij}) u_i v_j$ equals
$\sqrt{S_y}$. -/
theorem sum_gaussScoreW_mul_rowScoreUnitU_mul_rowZeroUnitV {n p : ℕ} (α : ℝ)
    (E : Fin n → Fin p → ℝ) (hSy : 0 < rowScoreEnergy α E) :
    ∑ i : Fin n, ∑ j : Fin p, gaussScoreW α (E i j) * rowScoreUnitU α E i * rowZeroUnitV α E j =
      Real.sqrt (rowScoreEnergy α E) := by
  have hrow (i : Fin n) :
      (∑ j : Fin p, gaussScoreW α (E i j) * rowScoreUnitU α E i * rowZeroUnitV α E j) =
        (rowScoreY α E i) ^ 2 / Real.sqrt (rowScoreEnergy α E) := by
    simp only [rowScoreUnitU, hSy, ↓reduceIte, rowScoreY]
    split_ifs with hi
    · simp
    · simp_rw [show ∀ j : Fin p, gaussScoreW α (E i j) *
          ((∑ j' : Fin p, gaussScoreW α (E i j') * rowZeroUnitV α E j') /
            Real.sqrt (rowScoreEnergy α E)) * rowZeroUnitV α E j =
          ((∑ j' : Fin p, gaussScoreW α (E i j') * rowZeroUnitV α E j') /
            Real.sqrt (rowScoreEnergy α E)) * (gaussScoreW α (E i j) * rowZeroUnitV α E j) from
        fun _ ↦ by ring, ← Finset.mul_sum]
      ring
  simp_rw [hrow, ← Finset.sum_div, ← rowScoreEnergy_def]
  rw [div_eq_iff (Real.sqrt_pos.mpr hSy).ne', Real.mul_self_sqrt hSy.le]

/-! ## Non-Asymptotic Gaussian Frobenius and Row-0 Energy Concentration -/

private lemma integrable_finsetSum_zero {Ω ι : Type*} [MeasurableSpace Ω] (s : Finset ι)
    {P : Measure Ω} {f : ι → Ω → ℝ} (hf : ∀ i ∈ s, Integrable (f i) P) :
    Integrable (fun ω ↦ ∑ i ∈ s, f i ω) P := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [show (fun ω ↦ ∑ i ∈ (∅ : Finset ι), f i ω) = (0 : Ω → ℝ) from
      funext fun _ ↦ Finset.sum_empty]
    exact integrable_zero Ω ℝ P
  | @insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma integral_finsetSum_zero {Ω ι : Type*} [MeasurableSpace Ω] (s : Finset ι)
    {P : Measure Ω} {f : ι → Ω → ℝ} (hf : ∀ i ∈ s, Integrable (f i) P) :
    ∫ ω, (∑ i ∈ s, f i ω) ∂P = ∑ i ∈ s, ∫ ω, f i ω ∂P := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    rw [integral_add (hf a (Finset.mem_insert_self a s))
      (integrable_finsetSum_zero s fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)),
      ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)]

/-- Tail bound $P(\sum_{i,j} E_{ij}^2 > 2 np) \le \frac{2}{np}$ for i.i.d. standard Gaussian
entries. -/
theorem prob_sum_sq_gt_two_mul_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {n p : ℕ} (hn : n ≠ 0) (hp : p ≠ 0)
    {E : Fin n × Fin p → Ω → ℝ} (hE_meas : ∀ idx, Measurable (E idx))
    (hindep : iIndepFun E P) (hlaw : ∀ idx, HasLaw (E idx) (gaussianReal 0 1) P) :
    P.real {ω | 2 * ((n : ℝ) * (p : ℝ)) < ∑ i : Fin n, ∑ j : Fin p, (E (i, j) ω) ^ 2} ≤
      2 / ((n : ℝ) * (p : ℝ)) := by
  have hμ : gaussianReal 0 1 =
      volume.withDensity fun x : ℝ ↦ ENNReal.ofReal (gaussianPDFReal 0 1 x) := by
    rw [gaussianReal_of_var_ne_zero 0 one_ne_zero, gaussianPDF_def]
  have hp_meas : Measurable fun x : ℝ ↦ ENNReal.ofReal (gaussianPDFReal 0 1 x) :=
    (measurable_gaussianPDFReal 0 1).ennreal_ofReal
  have hint_g2 : Integrable (fun z : ℝ ↦ z ^ 2) (gaussianReal 0 1) := by
    rw [hμ, integrable_withDensity_iff hp_meas (Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
    simpa [ENNReal.toReal_ofReal (gaussianPDFReal_zero_one_pos _).le] using
      integrable_even_pow_mul_gaussianPDFReal_rpow 1 (α := 0) (by norm_num)
  have hint_g4 : Integrable (fun z : ℝ ↦ z ^ 4) (gaussianReal 0 1) := by
    rw [hμ, integrable_withDensity_iff hp_meas (Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
    simpa [ENNReal.toReal_ofReal (gaussianPDFReal_zero_one_pos _).le] using
      integrable_even_pow_mul_gaussianPDFReal_rpow 2 (α := 0) (by norm_num)
  let Y : Fin n × Fin p → Ω → ℝ := fun idx ω ↦ (E idx ω) ^ 2 - 1
  have hY_meas (idx : Fin n × Fin p) : Measurable (Y idx) :=
    ((hE_meas idx).pow_const 2).sub measurable_const
  have hY_int (idx : Fin n × Fin p) : Integrable (Y idx) P :=
    ((hlaw idx).integrable_comp hint_g2).sub (integrable_const 1)
  have hY_mean (idx : Fin n × Fin p) : ∫ ω, Y idx ω ∂P = 0 := by
    change ∫ ω, ((fun z : ℝ ↦ z ^ 2 - 1) ∘ E idx) ω ∂P = 0
    rw [(hlaw idx).integral_comp
        (by fun_prop : Continuous fun z : ℝ ↦ z ^ 2 - 1).aestronglyMeasurable,
      hμ, integral_withDensity_eq_integral_toReal_smul hp_meas
        (Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
    have hcongr : (fun z : ℝ ↦ (ENNReal.ofReal (gaussianPDFReal 0 1 z)).toReal • (z ^ 2 - 1)) =
        fun z : ℝ ↦ z ^ 2 * gaussianPDFReal 0 1 z - gaussianPDFReal 0 1 z := funext fun z ↦ by
      rw [ENNReal.toReal_ofReal (gaussianPDFReal_zero_one_pos z).le, smul_eq_mul]; ring
    have hi2 : Integrable (fun z : ℝ ↦ z ^ 2 * gaussianPDFReal 0 1 z) := by
      simpa using integrable_even_pow_mul_gaussianPDFReal_rpow 1 (α := 0) (by norm_num)
    rw [hcongr, integral_sub hi2 integrable_gaussianPDFReal_zero_one]
    have h2 := integral_sq_mul_gaussianPDFReal_rpow (α := 0) (by norm_num)
    have h0 := integral_gaussianPDFReal_eq_one 0 one_ne_zero
    simp at h2; linarith
  have hY_sq_int (idx : Fin n × Fin p) : Integrable (fun ω ↦ (Y idx ω) ^ 2) P := by
    have heq : (fun ω ↦ (Y idx ω) ^ 2) = fun ω ↦ (E idx ω) ^ 4 - 2 * (E idx ω) ^ 2 + 1 :=
      funext fun ω ↦ by dsimp [Y]; ring
    rw [heq]
    exact (((hlaw idx).integrable_comp hint_g4).sub
      (((hlaw idx).integrable_comp hint_g2).const_mul 2)).add (integrable_const 1)
  have hY_sq_mean (idx : Fin n × Fin p) : ∫ ω, (Y idx ω) ^ 2 ∂P = 2 := by
    change ∫ ω, ((fun z : ℝ ↦ (z ^ 2 - 1) ^ 2) ∘ E idx) ω ∂P = 2
    rw [(hlaw idx).integral_comp
        (by fun_prop : Continuous fun z : ℝ ↦ (z ^ 2 - 1) ^ 2).aestronglyMeasurable,
      hμ, integral_withDensity_eq_integral_toReal_smul hp_meas
        (Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
    have hcongr :
        (fun z : ℝ ↦ (ENNReal.ofReal (gaussianPDFReal 0 1 z)).toReal • (z ^ 2 - 1) ^ 2) =
        fun z : ℝ ↦ (z ^ 4 * gaussianPDFReal 0 1 z -
          2 * (z ^ 2 * gaussianPDFReal 0 1 z)) + gaussianPDFReal 0 1 z := funext fun z ↦ by
      rw [ENNReal.toReal_ofReal (gaussianPDFReal_zero_one_pos z).le, smul_eq_mul]; ring
    have hi4 : Integrable (fun z : ℝ ↦ z ^ 4 * gaussianPDFReal 0 1 z) := by
      simpa using integrable_even_pow_mul_gaussianPDFReal_rpow 2 (α := 0) (by norm_num)
    have hi2 : Integrable (fun z : ℝ ↦ z ^ 2 * gaussianPDFReal 0 1 z) := by
      simpa using integrable_even_pow_mul_gaussianPDFReal_rpow 1 (α := 0) (by norm_num)
    have hi42 : Integrable (fun z : ℝ ↦ z ^ 4 * gaussianPDFReal 0 1 z -
        2 * (z ^ 2 * gaussianPDFReal 0 1 z)) := hi4.sub (hi2.const_mul 2)
    rw [hcongr, integral_add hi42 integrable_gaussianPDFReal_zero_one,
      integral_sub hi4 (hi2.const_mul 2), integral_const_mul]
    have h4 := integral_pow_four_mul_gaussianPDFReal_rpow (α := 0) (by norm_num)
    have h2 := integral_sq_mul_gaussianPDFReal_rpow (α := 0) (by norm_num)
    have h0 := integral_gaussianPDFReal_eq_one 0 one_ne_zero
    simp at h4 h2; linarith
  have hY_prod_int (a b : Fin n × Fin p) : Integrable (fun ω ↦ Y a ω * Y b ω) P :=
    ((hY_sq_int a).add (hY_sq_int b)).mono'
      (((hY_meas a).mul (hY_meas b)).aestronglyMeasurable) (Eventually.of_forall fun ω ↦ by
        rw [Real.norm_eq_abs, abs_mul]
        have h2 := two_mul_le_add_sq |Y a ω| |Y b ω|
        rw [sq_abs, sq_abs] at h2
        have hnn : 0 ≤ |Y a ω| * |Y b ω| := mul_nonneg (abs_nonneg _) (abs_nonneg _)
        change |Y a ω| * |Y b ω| ≤ (Y a ω) ^ 2 + (Y b ω) ^ 2
        linarith)
  have hY_off (a b : Fin n × Fin p) (hab : a ≠ b) : ∫ ω, Y a ω * Y b ω ∂P = 0 := by
    have hind : IndepFun (Y a) (Y b) P :=
      (hindep.comp (fun _ z ↦ z ^ 2 - 1)
        (fun _ ↦ ((continuous_pow 2).sub continuous_const).measurable)).indepFun hab
    rw [hind.integral_fun_mul_eq_mul_integral (hY_meas a).aestronglyMeasurable
        (hY_meas b).aestronglyMeasurable, hY_mean a, zero_mul]
  let S : Ω → ℝ := fun ω ↦ ∑ idx : Fin n × Fin p, Y idx ω
  have hS_sq_int : Integrable (fun ω ↦ (S ω) ^ 2) P := by
    have heq : (fun ω ↦ (S ω) ^ 2) =
        fun ω ↦ ∑ a : Fin n × Fin p, ∑ b : Fin n × Fin p, Y a ω * Y b ω := funext fun ω ↦ by
      dsimp [S]; rw [sq, Finset.sum_mul]
      exact Finset.sum_congr rfl fun a _ ↦ Finset.mul_sum _ _ _
    rw [heq]
    exact integrable_finsetSum_zero _ fun a _ ↦ integrable_finsetSum_zero _ fun b _ ↦
      hY_prod_int a b
  have hS_sq_mean : ∫ ω, (S ω) ^ 2 ∂P = 2 * ((n : ℝ) * (p : ℝ)) := by
    have heq : (fun ω ↦ (S ω) ^ 2) =
        fun ω ↦ ∑ a : Fin n × Fin p, ∑ b : Fin n × Fin p, Y a ω * Y b ω := funext fun ω ↦ by
      dsimp [S]; rw [sq, Finset.sum_mul]
      exact Finset.sum_congr rfl fun a _ ↦ Finset.mul_sum _ _ _
    rw [heq, integral_finsetSum_zero _ fun a _ ↦ integrable_finsetSum_zero _ fun b _ ↦
      hY_prod_int a b]
    simp_rw [integral_finsetSum_zero _ fun b _ ↦ hY_prod_int _ b]
    have hdiag (a : Fin n × Fin p) : (∑ b : Fin n × Fin p, ∫ ω, Y a ω * Y b ω ∂P) = 2 := by
      rw [Finset.sum_eq_single a (fun b _ hba ↦ hY_off a b hba.symm)
        (fun hm ↦ absurd (Finset.mem_univ a) hm)]
      simp_rw [← sq]; exact hY_sq_mean a
    simp_rw [hdiag, Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin,
      nsmul_eq_mul, Nat.cast_mul]
    ring
  have hnp : 0 < (n : ℝ) * (p : ℝ) :=
    mul_pos (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)) (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hp))
  have hsub : {ω | 2 * ((n : ℝ) * (p : ℝ)) < ∑ i : Fin n, ∑ j : Fin p, (E (i, j) ω) ^ 2} ⊆
      {ω | ((n : ℝ) * (p : ℝ)) ^ 2 ≤ (S ω) ^ 2} := by
    intro ω hω; rw [Set.mem_ofPred_eq] at hω ⊢
    have hS_eq : S ω = (∑ i : Fin n, ∑ j : Fin p, (E (i, j) ω) ^ 2) - (n : ℝ) * (p : ℝ) := by
      dsimp [S, Y]; rw [Finset.sum_sub_distrib, Fintype.sum_prod_type]
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin,
        nsmul_eq_mul, Nat.cast_mul]; ring
    have hge : (n : ℝ) * (p : ℝ) ≤ S ω := by linarith
    nlinarith [hnp]
  have hmk := mul_meas_ge_le_integral_of_nonneg (Eventually.of_forall fun ω ↦ sq_nonneg (S ω))
    hS_sq_int (((n : ℝ) * (p : ℝ)) ^ 2)
  rw [hS_sq_mean, mul_comm] at hmk
  have hnp2 : 0 < ((n : ℝ) * (p : ℝ)) ^ 2 := sq_pos_of_pos hnp
  have hreal : P.real {ω | ((n : ℝ) * (p : ℝ)) ^ 2 ≤ (S ω) ^ 2} ≤ 2 / ((n : ℝ) * (p : ℝ)) :=
    ((le_div_iff₀ hnp2).mpr hmk).trans_eq (by field_simp [hnp.ne'])
  exact (measureReal_mono hsub (measure_ne_top P _)).trans hreal

/-- Concentration bound for the row-$0$ energy $S_v \ge \frac{1}{2} p c_2(\alpha)$. -/
theorem prob_rowZeroEnergy_lt_half_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {n p : ℕ} (hn : n ≠ 0) (hp : p ≠ 0) {α : ℝ} (hα : 0 < α)
    {E : Fin n × Fin p → Ω → ℝ} (hindep : iIndepFun E P)
    (hlaw : ∀ idx, HasLaw (E idx) (gaussianReal 0 1) P) :
    let M_W := (1 + 2 / α) * (2 * Real.pi) ^ (-α / 2)
    let c₂ := gaussScoreW_const α
    P.real {ω | rowZeroEnergy α (fun i j ↦ E (i, j) ω) < (1 / 2 : ℝ) * (p : ℝ) * c₂} ≤
      4 * M_W ^ 4 / ((p : ℝ) * c₂ ^ 2) := by
  dsimp only
  let M_W := (1 + 2 / α) * (2 * Real.pi) ^ (-α / 2)
  let c₂ := gaussScoreW_const α
  have hc₂ : 0 < c₂ := by dsimp [c₂, gaussScoreW_const]; positivity
  have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hp)
  let i₀ : Fin n := ⟨0, Nat.pos_of_ne_zero hn⟩
  let g : Fin 1 × Fin p → Fin n × Fin p := fun idx ↦ (i₀, idx.2)
  have hg_inj : Function.Injective g := fun ⟨a₁, b₁⟩ ⟨a₂, b₂⟩ h ↦
    Prod.ext (Subsingleton.elim a₁ a₂) (Prod.ext_iff.mp h).2
  have hsub : {ω | rowZeroEnergy α (fun i j ↦ E (i, j) ω) < (1 / 2 : ℝ) * (p : ℝ) * c₂} ⊆
      {ω | c₂ / 2 ≤ |(1 / ((1 : ℝ) * (p : ℝ))) *
        (∑ i : Fin 1, ∑ j : Fin p, (gaussScoreW α (E (g (i, j)) ω)) ^ 2) - c₂|} := by
    intro ω hω; rw [Set.mem_ofPred_eq] at hω ⊢
    have heq : (1 / ((1 : ℝ) * (p : ℝ))) *
        (∑ i : Fin 1, ∑ j : Fin p, (gaussScoreW α (E (g (i, j)) ω)) ^ 2) =
        rowZeroEnergy α (fun i j ↦ E (i, j) ω) / (p : ℝ) := by
      rw [rowZeroEnergy_eq (Nat.pos_of_ne_zero hn), Fin.sum_univ_one]
      simp only [g, i₀, one_mul, one_div, inv_mul_eq_div]
    rw [heq]
    have hlt : rowZeroEnergy α (fun i j ↦ E (i, j) ω) / (p : ℝ) < (1 / 2 : ℝ) * c₂ := by
      rw [div_lt_iff₀ hp_pos]; linarith
    exact (by linarith : c₂ / 2 ≤ -(rowZeroEnergy α (fun i j ↦ E (i, j) ω) / (p : ℝ) - c₂)).trans
      (neg_le_abs _)
  have hmeas_w2 : Measurable fun z : ℝ ↦ (gaussScoreW α z) ^ 2 :=
    (((continuous_gaussianPDFReal_zero_one.rpow_const fun _ ↦
      Or.inl (gaussianPDFReal_zero_one_pos _).ne').mul continuous_id).pow 2).measurable
  have hbd_w2 : ∀ z : ℝ, |(gaussScoreW α z) ^ 2| ≤ M_W ^ 2 := fun z ↦ by
    rw [abs_of_nonneg (sq_nonneg _), ← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (abs_gaussScoreW_le hα z) 2
  have hcheb := avg_iid_chebyshev_bound 1 p one_ne_zero hp (hindep.precomp hg_inj)
    (fun idx ↦ hlaw (g idx)) hmeas_w2 hbd_w2 (integral_gaussScoreW_sq_eq (by linarith : -1 / 2 < α))
    (ε := c₂ / 2) (half_pos hc₂)
  rw [Nat.cast_one] at hcheb
  dsimp only [c₂] at hsub hcheb
  refine (measureReal_mono hsub (measure_ne_top P _)).trans (hcheb.trans_eq ?_)
  have h4 : (M_W ^ 2) ^ 2 = M_W ^ 4 := by ring
  rw [h4]
  change M_W ^ 4 / (1 * (p : ℝ) * (gaussScoreW_const α / 2) ^ 2) =
    4 * M_W ^ 4 / ((p : ℝ) * (gaussScoreW_const α) ^ 2)
  field_simp [hp_pos.ne', hc₂.ne']; ring

end Papers.arxiv_2510_19583
