module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
A. Felipe, M. Jaenada, P. Miranda, L. Pardo, "Robust tests for log-logistic models based on
minimum density power divergence estimators", arXiv:2503.14447 (v1),
https://arxiv.org/abs/2503.14447. Original paper copyright (c) 2025 the authors, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import PaperLib.Analysis.SpecialFunctions.Polygamma
public import TauCeti.Analysis.SpecialFunctions.Beta.Basic

import Mathlib.Analysis.Calculus.ParametricIntegral

/-!
# Log-Beta Integrals and Beta Parameter Derivatives

This module formalizes derivatives of Euler's beta function `ProbabilityTheory.beta` with respect
to its shape parameters and evaluates the first and second log-ratio beta integrals on `(0, 1)`
by differentiating Euler's beta integral under the integral sign. These identities underpin the
explicit Fisher-information and covariance matrices of the minimum density power divergence
estimator for the log-logistic distribution (`TestWaldLL.tex`,
Section 2).

## Main declarations

- **Beta parameter derivatives**: `hasDerivAt_beta_shift`,
  `hasDerivAt_beta_shift_deriv`, `hasDerivAt_beta_right`, `hasDerivAt_beta_left`.
- **Beta and log-beta integrals on `(0, 1)`**:
  `integrableOn_rpow_mul_one_sub_rpow_Ioo`, `integral_rpow_mul_one_sub_rpow_Ioo`,
  `integrableOn_log_ratio_mul_betaKernel`, `integrableOn_sq_log_ratio_mul_betaKernel`,
  `integral_log_ratio_mul_betaKernel`, `integral_sq_log_ratio_mul_betaKernel`.
- **Beta ratio and unit-parameter helper identities**:
  `beta_add_one_right`, `beta_add_one_add_one`,
  `beta_one_one`, `beta_one_two`, `beta_one_three`.

## Source correspondence

* `TestWaldLL.tex` (`arXiv:2503.14447v1`, Section `\label{sec:2}`,
  eqs. `\label{W1.1421}`): log-beta moments in `J_\tau^{22}`, `J_\tau^{12}`, and
  `\xi_\tau(\beta)`.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2503_14447

open MeasureTheory Set
open scoped Topology

/-! ### Beta parameter derivatives -/

private lemma add_natCast_ne_zero_of_pos {x : ℝ} (hx : 0 < x) (k : ℕ) : x + k ≠ 0 := by
  linarith [Nat.cast_nonneg (α := ℝ) k]

private lemma ne_neg_natCast_of_pos {x : ℝ} (hx : 0 < x) (m : ℕ) : x ≠ -(m : ℝ) := by
  linarith [Nat.cast_nonneg (α := ℝ) m]

private lemma hasDerivAt_gamma_of_pos {x : ℝ} (hx : 0 < x) :
    HasDerivAt Real.Gamma (Real.Gamma x * Real.digamma x) x := by
  have hd := (Real.differentiableAt_Gamma (ne_neg_natCast_of_pos hx)).hasDerivAt
  refine hd.congr_deriv ?_
  have hΓ : Real.Gamma x ≠ 0 := (Real.Gamma_pos_of_pos hx).ne'
  rw [Real.digamma_def, logDeriv_apply]
  field_simp

private lemma hasDerivAt_digamma_of_pos {x : ℝ} (hx : 0 < x) :
    HasDerivAt Real.digamma (Real.polygamma 1 x) x := by
  have hd := (Real.differentiableAt_polygamma 0 (add_natCast_ne_zero_of_pos hx)).hasDerivAt
  rw [funext Real.polygamma_zero] at hd
  rwa [Real.polygamma_one]

private lemma hasDerivAt_gamma_add_zero {a : ℝ} (ha : 0 < a) :
    HasDerivAt (fun s : ℝ ↦ Real.Gamma (a + s)) (Real.Gamma a * Real.digamma a) 0 := by
  have hadd : HasDerivAt (fun s : ℝ ↦ a + s) 1 0 :=
    ((hasDerivAt_id (0 : ℝ)).const_add a).congr_deriv (by simp)
  have hg := hasDerivAt_gamma_of_pos ha
  rw [show a = a + 0 by simp] at hg
  exact (hg.comp 0 hadd).congr_deriv (by simp)

private lemma hasDerivAt_gamma_sub_zero {b : ℝ} (hb : 0 < b) :
    HasDerivAt (fun s : ℝ ↦ Real.Gamma (b - s)) (-(Real.Gamma b * Real.digamma b)) 0 := by
  have hsub : HasDerivAt (fun s : ℝ ↦ b - s) (-1) 0 :=
    ((hasDerivAt_id (0 : ℝ)).const_sub b).congr_deriv (by simp)
  have hg := hasDerivAt_gamma_of_pos hb
  rw [show b = b - 0 by simp] at hg
  exact (hg.comp 0 hsub).congr_deriv (by simp)

/-- Derivative at `s = 0` of the shifted beta function `s ↦ Β(a + s, b - s)` for positive `a`
and `b`. -/
theorem hasDerivAt_beta_shift (a b : ℝ) (ha : 0 < a) (hb : 0 < b) :
    HasDerivAt (fun s ↦ ProbabilityTheory.beta (a + s) (b - s))
      (ProbabilityTheory.beta a b * (Real.digamma a - Real.digamma b)) 0 := by
  have h3 := ((hasDerivAt_gamma_add_zero ha).mul (hasDerivAt_gamma_sub_zero hb)).div_const
    (Real.Gamma (a + b))
  refine (h3.congr_of_eventuallyEq (Filter.Eventually.of_forall fun s ↦ ?_)).congr_deriv ?_
  · simp only [Pi.mul_apply, ProbabilityTheory.beta, add_add_sub_cancel]
  · simp only [add_zero, sub_zero]
    rw [ProbabilityTheory.beta]
    ring

/-- Second-order derivative formula at `s = 0` for
`s ↦ Β(a + s, b - s) * (ψ(a + s) - ψ(b - s))` when `a > 0` and `b > 0`. -/
theorem hasDerivAt_beta_shift_deriv (a b : ℝ) (ha : 0 < a) (hb : 0 < b) :
    HasDerivAt
      (fun s ↦ ProbabilityTheory.beta (a + s) (b - s) *
        (Real.digamma (a + s) - Real.digamma (b - s)))
      (ProbabilityTheory.beta a b *
        ((Real.digamma a - Real.digamma b) ^ 2 + Real.polygamma 1 a + Real.polygamma 1 b))
      0 := by
  have h1 := hasDerivAt_beta_shift a b ha hb
  have hd1 : HasDerivAt (fun s : ℝ ↦ Real.digamma (a + s)) (Real.polygamma 1 a) 0 := by
    have hg := hasDerivAt_digamma_of_pos ha
    rw [show a = a + 0 by simp] at hg
    exact (hg.comp 0 ((hasDerivAt_id (0 : ℝ)).const_add a)).congr_deriv (by simp)
  have hd2 : HasDerivAt (fun s : ℝ ↦ Real.digamma (b - s)) (-Real.polygamma 1 b) 0 := by
    have hg := hasDerivAt_digamma_of_pos hb
    rw [show b = b - 0 by simp] at hg
    exact (hg.comp 0 ((hasDerivAt_id (0 : ℝ)).const_sub b)).congr_deriv (by simp)
  refine ((h1.mul (hd1.sub hd2)).congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun _ ↦ rfl)).congr_deriv ?_
  simp only [Pi.sub_apply, add_zero, sub_zero]
  ring

/-- Partial derivative of `ProbabilityTheory.beta` with respect to its second argument at
positive `(a, b)`. -/
theorem hasDerivAt_beta_right (a b : ℝ) (ha : 0 < a) (hb : 0 < b) :
    HasDerivAt (fun y ↦ ProbabilityTheory.beta a y)
      (ProbabilityTheory.beta a b * (Real.digamma b - Real.digamma (a + b))) b := by
  have hab : 0 < a + b := add_pos ha hb
  have h1 := hasDerivAt_gamma_of_pos hb
  have h2 : HasDerivAt (fun y : ℝ ↦ Real.Gamma (a + y))
      (Real.Gamma (a + b) * Real.digamma (a + b)) b := by
    have hadd : HasDerivAt (fun y : ℝ ↦ a + y) 1 b := (hasDerivAt_id b).const_add a
    exact ((hasDerivAt_gamma_of_pos hab).comp b hadd).congr_deriv (by simp)
  have hq := (h1.div h2 (Real.Gamma_pos_of_pos hab).ne').const_mul (Real.Gamma a)
  refine (hq.congr_of_eventuallyEq (Filter.Eventually.of_forall fun y ↦ ?_)).congr_deriv ?_
  · simp only [Pi.div_apply, ProbabilityTheory.beta, mul_div_assoc]
  · have hΓ : Real.Gamma (a + b) ≠ 0 := (Real.Gamma_pos_of_pos hab).ne'
    simp only [ProbabilityTheory.beta]
    field_simp

/-- Partial derivative of `ProbabilityTheory.beta` with respect to its first argument at
positive `(a, b)`. -/
theorem hasDerivAt_beta_left (a b : ℝ) (ha : 0 < a) (hb : 0 < b) :
    HasDerivAt (fun x ↦ ProbabilityTheory.beta x b)
      (ProbabilityTheory.beta a b * (Real.digamma a - Real.digamma (a + b))) a := by
  have h := hasDerivAt_beta_right b a hb ha
  simp_rw [ProbabilityTheory.beta_comm b] at h
  simpa [ProbabilityTheory.beta_comm b a, add_comm b a] using h

/-! ### Log-beta integrability and integral evaluations on `(0, 1)` -/

/-- The beta kernel `t ^ (a - 1) * (1 - t) ^ (b - 1)` is integrable on `(0, 1)` for `a > 0` and
`b > 0`. -/
theorem integrableOn_rpow_mul_one_sub_rpow_Ioo {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    MeasureTheory.IntegrableOn (fun t : ℝ ↦ t ^ (a - 1) * (1 - t) ^ (b - 1)) (Set.Ioo 0 1) :=
  TauCeti.integrableOn_rpow_mul_one_sub_rpow_iff.2 ⟨ha, hb⟩

/-- Euler's beta integral over the open unit interval `(0, 1)` for positive `a` and `b`. -/
theorem integral_rpow_mul_one_sub_rpow_Ioo {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    ∫ t in Set.Ioo (0 : ℝ) 1, t ^ (a - 1) * (1 - t) ^ (b - 1) = ProbabilityTheory.beta a b := by
  rw [setIntegral_congr_set Ioo_ae_eq_Ioc,
    ← intervalIntegral.integral_of_le (zero_le_one : (0 : ℝ) ≤ 1)]
  exact TauCeti.integral_rpow_mul_one_sub_rpow ha hb

private lemma abs_log_le_inv_mul_rpow_neg {x ε : ℝ} (hx0 : 0 < x) (hx1 : x ≤ 1) (hε : 0 < ε) :
    |Real.log x| ≤ ε⁻¹ * x ^ (-ε) := by
  have h := (Real.abs_log_mul_self_rpow_lt x ε hx0 hx1 hε).le
  have hxp : 0 < x ^ ε := Real.rpow_pos_of_pos hx0 ε
  rw [abs_mul, abs_of_pos hxp, ← le_div_iff₀ hxp, one_div, div_eq_mul_inv,
    ← Real.rpow_neg hx0.le] at h
  exact h

private lemma one_le_rpow_neg_of_mem_Ioo {u ε : ℝ} (hu : u ∈ Set.Ioo (0 : ℝ) 1) (hε : 0 < ε) :
    1 ≤ u ^ (-ε) := by
  rw [Real.rpow_neg_eq_inv_rpow, ← one_div]
  exact Real.one_le_rpow ((one_le_div hu.1).mpr hu.2.le) hε.le

private lemma abs_log_div_one_sub_le {t ε : ℝ} (ht : t ∈ Set.Ioo (0 : ℝ) 1) (hε : 0 < ε) :
    |Real.log (t / (1 - t))| ≤ 2 * ε⁻¹ * (t ^ (-ε) * (1 - t) ^ (-ε)) := by
  have ht0 : 0 < t := ht.1
  have h1t0 : 0 < 1 - t := sub_pos.mpr ht.2
  have h1t : 1 - t ∈ Set.Ioo (0 : ℝ) 1 := ⟨h1t0, by linarith [ht.1]⟩
  have hlt : |Real.log t| ≤ ε⁻¹ * t ^ (-ε) := abs_log_le_inv_mul_rpow_neg ht0 ht.2.le hε
  have hl1t : |Real.log (1 - t)| ≤ ε⁻¹ * (1 - t) ^ (-ε) :=
    abs_log_le_inv_mul_rpow_neg h1t0 (by linarith [ht.1]) hε
  have h1 : 1 ≤ t ^ (-ε) := one_le_rpow_neg_of_mem_Ioo ht hε
  have h2 : 1 ≤ (1 - t) ^ (-ε) := one_le_rpow_neg_of_mem_Ioo h1t hε
  have hp1 : 0 ≤ t ^ (-ε) := Real.rpow_nonneg ht0.le _
  have hp2 : 0 ≤ (1 - t) ^ (-ε) := Real.rpow_nonneg h1t0.le _
  rw [Real.log_div ht0.ne' h1t0.ne']
  calc
    |Real.log t - Real.log (1 - t)|
      ≤ |Real.log t| + |Real.log (1 - t)| := abs_sub _ _
    _ ≤ ε⁻¹ * t ^ (-ε) + ε⁻¹ * (1 - t) ^ (-ε) := add_le_add hlt hl1t
    _ ≤ ε⁻¹ * (t ^ (-ε) * (1 - t) ^ (-ε)) + ε⁻¹ * (t ^ (-ε) * (1 - t) ^ (-ε)) := by
        gcongr
        · exact le_mul_of_one_le_right hp1 h2
        · exact le_mul_of_one_le_left hp2 h1
    _ = 2 * ε⁻¹ * (t ^ (-ε) * (1 - t) ^ (-ε)) := by ring

private lemma sq_log_div_one_sub_le {t ε : ℝ} (ht : t ∈ Set.Ioo (0 : ℝ) 1) (hε : 0 < ε) :
    (Real.log (t / (1 - t))) ^ 2 ≤ 4 * ((ε / 2)⁻¹) ^ 2 * (t ^ (-ε) * (1 - t) ^ (-ε)) := by
  have ht0 : 0 < t := ht.1
  have h1t0 : 0 < 1 - t := sub_pos.mpr ht.2
  have h1t : 1 - t ∈ Set.Ioo (0 : ℝ) 1 := ⟨h1t0, by linarith [ht.1]⟩
  have hε2 : 0 < ε / 2 := half_pos hε
  have hlt : |Real.log t| ≤ (ε / 2)⁻¹ * t ^ (-(ε / 2)) :=
    abs_log_le_inv_mul_rpow_neg ht0 ht.2.le hε2
  have hl1t : |Real.log (1 - t)| ≤ (ε / 2)⁻¹ * (1 - t) ^ (-(ε / 2)) :=
    abs_log_le_inv_mul_rpow_neg h1t0 (by linarith [ht.1]) hε2
  have hsq1 : (Real.log t) ^ 2 ≤ ((ε / 2)⁻¹) ^ 2 * t ^ (-ε) := by
    have hpow := pow_le_pow_left₀ (abs_nonneg _) hlt 2
    rw [sq_abs, mul_pow, ← Real.rpow_mul_natCast ht0.le] at hpow
    simpa [show -(ε / 2) * (2 : ℕ) = -ε by push_cast; ring] using hpow
  have hsq2 : (Real.log (1 - t)) ^ 2 ≤ ((ε / 2)⁻¹) ^ 2 * (1 - t) ^ (-ε) := by
    have hpow := pow_le_pow_left₀ (abs_nonneg _) hl1t 2
    rw [sq_abs, mul_pow, ← Real.rpow_mul_natCast h1t0.le] at hpow
    simpa [show -(ε / 2) * (2 : ℕ) = -ε by push_cast; ring] using hpow
  have h1 : 1 ≤ t ^ (-ε) := one_le_rpow_neg_of_mem_Ioo ht hε
  have h2 : 1 ≤ (1 - t) ^ (-ε) := one_le_rpow_neg_of_mem_Ioo h1t hε
  have hp1 : 0 ≤ t ^ (-ε) := Real.rpow_nonneg ht0.le _
  have hp2 : 0 ≤ (1 - t) ^ (-ε) := Real.rpow_nonneg h1t0.le _
  rw [Real.log_div ht0.ne' h1t0.ne']
  calc
    (Real.log t - Real.log (1 - t)) ^ 2
      ≤ 2 * ((Real.log t) ^ 2 + (Real.log (1 - t)) ^ 2) := by
        nlinarith [sq_nonneg (Real.log t + Real.log (1 - t))]
    _ ≤ 2 * (((ε / 2)⁻¹) ^ 2 * t ^ (-ε) + ((ε / 2)⁻¹) ^ 2 * (1 - t) ^ (-ε)) := by gcongr
    _ ≤ 2 * (((ε / 2)⁻¹) ^ 2 * (t ^ (-ε) * (1 - t) ^ (-ε)) +
          ((ε / 2)⁻¹) ^ 2 * (t ^ (-ε) * (1 - t) ^ (-ε))) := by
        gcongr
        · exact le_mul_of_one_le_right hp1 h2
        · exact le_mul_of_one_le_left hp2 h1
    _ = 4 * ((ε / 2)⁻¹) ^ 2 * (t ^ (-ε) * (1 - t) ^ (-ε)) := by ring

private lemma betaKernel_le_of_mem_ball {a b δ s t : ℝ} (hs : s ∈ Metric.ball (0 : ℝ) δ)
    (ht : t ∈ Set.Ioo (0 : ℝ) 1) :
    t ^ (a + s - 1) * (1 - t) ^ (b - s - 1) ≤ t ^ (a - δ - 1) * (1 - t) ^ (b - δ - 1) := by
  rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs, abs_lt] at hs
  have ht1 : t ^ (a + s - 1) ≤ t ^ (a - δ - 1) :=
    Real.rpow_le_rpow_of_exponent_ge ht.1 ht.2.le (by linarith)
  have h1t0 : 0 < 1 - t := sub_pos.mpr ht.2
  have h1t1 : (1 - t) ^ (b - s - 1) ≤ (1 - t) ^ (b - δ - 1) :=
    Real.rpow_le_rpow_of_exponent_ge h1t0 (by linarith [ht.1]) (by linarith)
  exact mul_le_mul ht1 h1t1 (Real.rpow_nonneg h1t0.le _) (Real.rpow_nonneg ht.1.le _)

private lemma hasDerivAt_betaKernel_shift (a b s : ℝ) {t : ℝ} (ht : t ∈ Set.Ioo (0 : ℝ) 1) :
    HasDerivAt (fun u : ℝ ↦ t ^ (a + u - 1) * (1 - t) ^ (b - u - 1))
      (Real.log (t / (1 - t)) * t ^ (a + s - 1) * (1 - t) ^ (b - s - 1)) s := by
  have ht0 : 0 < t := ht.1
  have h1t0 : 0 < 1 - t := sub_pos.mpr ht.2
  have h1 : HasDerivAt (fun u : ℝ ↦ t ^ (a + u - 1))
      (Real.log t * 1 * t ^ (a + s - 1)) s :=
    (((hasDerivAt_id s).const_add a).sub_const 1).const_rpow ht0
  have h2 : HasDerivAt (fun u : ℝ ↦ (1 - t) ^ (b - u - 1))
      (Real.log (1 - t) * (-1) * (1 - t) ^ (b - s - 1)) s :=
    (((hasDerivAt_id s).const_sub b).sub_const 1).const_rpow h1t0
  refine (h1.mul h2).congr_deriv ?_
  rw [Real.log_div ht0.ne' h1t0.ne']
  ring

private lemma leibniz_first_order {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    MeasureTheory.IntegrableOn
        (fun t : ℝ ↦ Real.log (t / (1 - t)) * t ^ (a - 1) * (1 - t) ^ (b - 1)) (Set.Ioo 0 1) ∧
      HasDerivAt (fun s : ℝ ↦ ∫ t in Set.Ioo (0 : ℝ) 1, t ^ (a + s - 1) * (1 - t) ^ (b - s - 1))
        (∫ t in Set.Ioo (0 : ℝ) 1, Real.log (t / (1 - t)) * t ^ (a - 1) * (1 - t) ^ (b - 1))
        0 := by
  let δ : ℝ := min a b / 4
  have hδ : 0 < δ := div_pos (lt_min ha hb) (by norm_num)
  have ha2δ : 0 < a - 2 * δ := by
    dsimp only [δ]; linarith [min_le_left a b]
  have hb2δ : 0 < b - 2 * δ := by
    dsimp only [δ]; linarith [min_le_right a b]
  let F : ℝ → ℝ → ℝ := fun s t ↦ t ^ (a + s - 1) * (1 - t) ^ (b - s - 1)
  let F' : ℝ → ℝ → ℝ :=
    fun s t ↦ Real.log (t / (1 - t)) * t ^ (a + s - 1) * (1 - t) ^ (b - s - 1)
  let bound : ℝ → ℝ := fun t ↦ 2 * δ⁻¹ * (t ^ (a - 2 * δ - 1) * (1 - t) ^ (b - 2 * δ - 1))
  have hF_meas : ∀ᶠ s in 𝓝 (0 : ℝ),
      AEStronglyMeasurable (F s) (volume.restrict (Set.Ioo (0 : ℝ) 1)) :=
    Filter.Eventually.of_forall fun s ↦ Measurable.aestronglyMeasurable (by fun_prop)
  have hF_int : Integrable (F 0) (volume.restrict (Set.Ioo (0 : ℝ) 1)) := by
    simpa [F] using (integrableOn_rpow_mul_one_sub_rpow_Ioo ha hb).integrable
  have hF'_meas : AEStronglyMeasurable (F' 0) (volume.restrict (Set.Ioo (0 : ℝ) 1)) :=
    Measurable.aestronglyMeasurable (by fun_prop)
  have hbound_int : Integrable bound (volume.restrict (Set.Ioo (0 : ℝ) 1)) :=
    (integrableOn_rpow_mul_one_sub_rpow_Ioo ha2δ hb2δ).integrable.const_mul (2 * δ⁻¹)
  have h_bound : ∀ᵐ t ∂(volume.restrict (Set.Ioo (0 : ℝ) 1)),
      ∀ s ∈ Metric.ball (0 : ℝ) δ, ‖F' s t‖ ≤ bound t := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht s hs
    have ht0 : 0 < t := ht.1
    have h1t0 : 0 < 1 - t := sub_pos.mpr ht.2
    have hlog := abs_log_div_one_sub_le ht hδ
    have hker := betaKernel_le_of_mem_ball (a := a) (b := b) hs ht
    have hpow1 : t ^ (-δ) * t ^ (a - δ - 1) = t ^ (a - 2 * δ - 1) := by
      rw [← Real.rpow_add ht0]
      congr 1
      ring
    have hpow2 : (1 - t) ^ (-δ) * (1 - t) ^ (b - δ - 1) = (1 - t) ^ (b - 2 * δ - 1) := by
      rw [← Real.rpow_add h1t0]
      congr 1
      ring
    have hker_nn : 0 ≤ t ^ (a + s - 1) * (1 - t) ^ (b - s - 1) :=
      mul_nonneg (Real.rpow_nonneg ht0.le _) (Real.rpow_nonneg h1t0.le _)
    rw [Real.norm_eq_abs]
    calc
      |F' s t| = |Real.log (t / (1 - t))| * (t ^ (a + s - 1) * (1 - t) ^ (b - s - 1)) := by
        simp only [F', mul_assoc, abs_mul, abs_of_nonneg hker_nn]
      _ ≤ (2 * δ⁻¹ * (t ^ (-δ) * (1 - t) ^ (-δ))) *
            (t ^ (a - δ - 1) * (1 - t) ^ (b - δ - 1)) :=
          mul_le_mul hlog hker hker_nn (by positivity)
      _ = 2 * δ⁻¹ * ((t ^ (-δ) * t ^ (a - δ - 1)) *
            ((1 - t) ^ (-δ) * (1 - t) ^ (b - δ - 1))) := by ring
      _ = bound t := by rw [hpow1, hpow2]
  have h_diff : ∀ᵐ t ∂(volume.restrict (Set.Ioo (0 : ℝ) 1)),
      ∀ s ∈ Metric.ball (0 : ℝ) δ, HasDerivAt (F · t) (F' s t) s := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht s _
    exact hasDerivAt_betaKernel_shift a b s ht
  have key := hasDerivAt_integral_of_dominated_loc_of_deriv_le (Metric.ball_mem_nhds 0 hδ)
    hF_meas hF_int hF'_meas h_bound hbound_int h_diff
  refine ⟨?_, ?_⟩
  · simpa [IntegrableOn, F'] using key.1
  · simpa [F, F'] using key.2

/-- Integrability on `(0, 1)` of the first log-ratio beta integrand
`log (t / (1 - t)) * t ^ (a - 1) * (1 - t) ^ (b - 1)` for `a > 0` and `b > 0`. -/
theorem integrableOn_log_ratio_mul_betaKernel {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    MeasureTheory.IntegrableOn
      (fun t : ℝ ↦ Real.log (t / (1 - t)) * t ^ (a - 1) * (1 - t) ^ (b - 1)) (Set.Ioo 0 1) :=
  (leibniz_first_order ha hb).1

/-- Exact evaluation of the first log-ratio beta integral on `(0, 1)`:
`∫ t in (0, 1), log (t / (1 - t)) * t ^ (a - 1) * (1 - t) ^ (b - 1) = Β(a, b) * (ψ(a) - ψ(b))`.
-/
theorem integral_log_ratio_mul_betaKernel {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    ∫ t in Set.Ioo (0 : ℝ) 1, Real.log (t / (1 - t)) * t ^ (a - 1) * (1 - t) ^ (b - 1) =
      ProbabilityTheory.beta a b * (Real.digamma a - Real.digamma b) := by
  let δ : ℝ := min a b / 4
  have hδ : 0 < δ := div_pos (lt_min ha hb) (by norm_num)
  have hev : (fun s : ℝ ↦ ProbabilityTheory.beta (a + s) (b - s)) =ᶠ[𝓝 0]
      fun s : ℝ ↦ ∫ t in Set.Ioo (0 : ℝ) 1, t ^ (a + s - 1) * (1 - t) ^ (b - s - 1) := by
    filter_upwards [Metric.ball_mem_nhds (0 : ℝ) hδ] with s hs
    rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs, abs_lt] at hs
    have has : 0 < a + s := by dsimp only [δ] at hs; linarith [min_le_left a b]
    have hbs : 0 < b - s := by dsimp only [δ] at hs; linarith [min_le_right a b]
    exact (integral_rpow_mul_one_sub_rpow_Ioo has hbs).symm
  exact ((leibniz_first_order ha hb).2.congr_of_eventuallyEq hev).unique
    (hasDerivAt_beta_shift a b ha hb)

private lemma leibniz_second_order {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    MeasureTheory.IntegrableOn
        (fun t : ℝ ↦ (Real.log (t / (1 - t))) ^ 2 * t ^ (a - 1) * (1 - t) ^ (b - 1))
        (Set.Ioo 0 1) ∧
      HasDerivAt
        (fun s : ℝ ↦ ∫ t in Set.Ioo (0 : ℝ) 1,
          Real.log (t / (1 - t)) * t ^ (a + s - 1) * (1 - t) ^ (b - s - 1))
        (∫ t in Set.Ioo (0 : ℝ) 1,
          (Real.log (t / (1 - t))) ^ 2 * t ^ (a - 1) * (1 - t) ^ (b - 1))
        0 := by
  let δ : ℝ := min a b / 4
  have hδ : 0 < δ := div_pos (lt_min ha hb) (by norm_num)
  have ha2δ : 0 < a - 2 * δ := by
    dsimp only [δ]; linarith [min_le_left a b]
  have hb2δ : 0 < b - 2 * δ := by
    dsimp only [δ]; linarith [min_le_right a b]
  let F : ℝ → ℝ → ℝ :=
    fun s t ↦ Real.log (t / (1 - t)) * t ^ (a + s - 1) * (1 - t) ^ (b - s - 1)
  let F' : ℝ → ℝ → ℝ :=
    fun s t ↦ (Real.log (t / (1 - t))) ^ 2 * t ^ (a + s - 1) * (1 - t) ^ (b - s - 1)
  let bound : ℝ → ℝ :=
    fun t ↦ 4 * ((δ / 2)⁻¹) ^ 2 * (t ^ (a - 2 * δ - 1) * (1 - t) ^ (b - 2 * δ - 1))
  have hF_meas : ∀ᶠ s in 𝓝 (0 : ℝ),
      AEStronglyMeasurable (F s) (volume.restrict (Set.Ioo (0 : ℝ) 1)) :=
    Filter.Eventually.of_forall fun s ↦ Measurable.aestronglyMeasurable (by fun_prop)
  have hF_int : Integrable (F 0) (volume.restrict (Set.Ioo (0 : ℝ) 1)) := by
    simpa [F] using (integrableOn_log_ratio_mul_betaKernel ha hb).integrable
  have hF'_meas : AEStronglyMeasurable (F' 0) (volume.restrict (Set.Ioo (0 : ℝ) 1)) :=
    Measurable.aestronglyMeasurable (by fun_prop)
  have hbound_int : Integrable bound (volume.restrict (Set.Ioo (0 : ℝ) 1)) :=
    (integrableOn_rpow_mul_one_sub_rpow_Ioo ha2δ hb2δ).integrable.const_mul (4 * ((δ / 2)⁻¹) ^ 2)
  have h_bound : ∀ᵐ t ∂(volume.restrict (Set.Ioo (0 : ℝ) 1)),
      ∀ s ∈ Metric.ball (0 : ℝ) δ, ‖F' s t‖ ≤ bound t := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht s hs
    have ht0 : 0 < t := ht.1
    have h1t0 : 0 < 1 - t := sub_pos.mpr ht.2
    have hlog := sq_log_div_one_sub_le ht hδ
    have hker := betaKernel_le_of_mem_ball (a := a) (b := b) hs ht
    have hpow1 : t ^ (-δ) * t ^ (a - δ - 1) = t ^ (a - 2 * δ - 1) := by
      rw [← Real.rpow_add ht0]
      congr 1
      ring
    have hpow2 : (1 - t) ^ (-δ) * (1 - t) ^ (b - δ - 1) = (1 - t) ^ (b - 2 * δ - 1) := by
      rw [← Real.rpow_add h1t0]
      congr 1
      ring
    have hker_nn : 0 ≤ t ^ (a + s - 1) * (1 - t) ^ (b - s - 1) :=
      mul_nonneg (Real.rpow_nonneg ht0.le _) (Real.rpow_nonneg h1t0.le _)
    have hf'_nn : 0 ≤ F' s t := by
      dsimp only [F']
      rw [mul_assoc]
      exact mul_nonneg (sq_nonneg _) hker_nn
    rw [Real.norm_eq_abs, abs_of_nonneg hf'_nn]
    calc
      F' s t = (Real.log (t / (1 - t))) ^ 2 * (t ^ (a + s - 1) * (1 - t) ^ (b - s - 1)) := by
        simp only [F', mul_assoc]
      _ ≤ (4 * ((δ / 2)⁻¹) ^ 2 * (t ^ (-δ) * (1 - t) ^ (-δ))) *
            (t ^ (a - δ - 1) * (1 - t) ^ (b - δ - 1)) :=
          mul_le_mul hlog hker hker_nn (by positivity)
      _ = 4 * ((δ / 2)⁻¹) ^ 2 * ((t ^ (-δ) * t ^ (a - δ - 1)) *
            ((1 - t) ^ (-δ) * (1 - t) ^ (b - δ - 1))) := by ring
      _ = bound t := by rw [hpow1, hpow2]
  have h_diff : ∀ᵐ t ∂(volume.restrict (Set.Ioo (0 : ℝ) 1)),
      ∀ s ∈ Metric.ball (0 : ℝ) δ, HasDerivAt (F · t) (F' s t) s := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht s _
    have h0 := (hasDerivAt_betaKernel_shift a b s ht).const_mul (Real.log (t / (1 - t)))
    refine (h0.congr_of_eventuallyEq (Filter.Eventually.of_forall fun u ↦ ?_)).congr_deriv ?_
    · dsimp only [F]; ring
    · dsimp only [F']; ring
  have key := hasDerivAt_integral_of_dominated_loc_of_deriv_le (Metric.ball_mem_nhds 0 hδ)
    hF_meas hF_int hF'_meas h_bound hbound_int h_diff
  refine ⟨?_, ?_⟩
  · simpa [IntegrableOn, F'] using key.1
  · simpa [F, F'] using key.2

/-- Integrability on `(0, 1)` of the second log-ratio beta integrand
`(log (t / (1 - t))) ^ 2 * t ^ (a - 1) * (1 - t) ^ (b - 1)` for `a > 0` and `b > 0`. -/
theorem integrableOn_sq_log_ratio_mul_betaKernel {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    MeasureTheory.IntegrableOn
      (fun t : ℝ ↦ (Real.log (t / (1 - t))) ^ 2 * t ^ (a - 1) * (1 - t) ^ (b - 1))
      (Set.Ioo 0 1) :=
  (leibniz_second_order ha hb).1

/-- Exact evaluation of the second log-ratio beta integral on `(0, 1)`:
`∫ t in (0, 1), (log (t / (1 - t))) ^ 2 * t ^ (a - 1) * (1 - t) ^ (b - 1) =
  Β(a, b) * ((ψ(a) - ψ(b)) ^ 2 + ψ'(a) + ψ'(b))`. -/
theorem integral_sq_log_ratio_mul_betaKernel {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    ∫ t in Set.Ioo (0 : ℝ) 1,
        (Real.log (t / (1 - t))) ^ 2 * t ^ (a - 1) * (1 - t) ^ (b - 1) =
      ProbabilityTheory.beta a b *
        ((Real.digamma a - Real.digamma b) ^ 2 + Real.polygamma 1 a + Real.polygamma 1 b) := by
  let δ : ℝ := min a b / 4
  have hδ : 0 < δ := div_pos (lt_min ha hb) (by norm_num)
  have hev : (fun s : ℝ ↦ ProbabilityTheory.beta (a + s) (b - s) *
        (Real.digamma (a + s) - Real.digamma (b - s))) =ᶠ[𝓝 0]
      fun s : ℝ ↦ ∫ t in Set.Ioo (0 : ℝ) 1,
        Real.log (t / (1 - t)) * t ^ (a + s - 1) * (1 - t) ^ (b - s - 1) := by
    filter_upwards [Metric.ball_mem_nhds (0 : ℝ) hδ] with s hs
    rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs, abs_lt] at hs
    have has : 0 < a + s := by dsimp only [δ] at hs; linarith [min_le_left a b]
    have hbs : 0 < b - s := by dsimp only [δ] at hs; linarith [min_le_right a b]
    exact (integral_log_ratio_mul_betaKernel has hbs).symm
  exact ((leibniz_second_order ha hb).2.congr_of_eventuallyEq hev).unique
    (hasDerivAt_beta_shift_deriv a b ha hb)

/-! ### Beta ratio and special-value helpers -/

/-- The unit step of `ProbabilityTheory.beta` in its second argument when `a > 0` and `b > 0`. -/
theorem beta_add_one_right (a b : ℝ) (ha : 0 < a) (hb : 0 < b) :
    ProbabilityTheory.beta a (b + 1) = b / (a + b) * ProbabilityTheory.beta a b := by
  rw [ProbabilityTheory.beta_comm a (b + 1),
    ProbabilityTheory.beta_add_one_left hb.ne' (by linarith),
    ProbabilityTheory.beta_comm b a, add_comm b a]

/-- Shifting both arguments of `ProbabilityTheory.beta` by `1` when `a > 0` and `b > 0`. -/
theorem beta_add_one_add_one (a b : ℝ) (ha : 0 < a) (hb : 0 < b) :
    ProbabilityTheory.beta (a + 1) (b + 1) =
      a * b / ((a + b) * (a + b + 1)) * ProbabilityTheory.beta a b := by
  have hab : a + b ≠ 0 := by linarith
  have hab1 : a + b + 1 ≠ 0 := by linarith
  rw [ProbabilityTheory.beta_add_one_left ha.ne' (by linarith), beta_add_one_right a b ha hb]
  field_simp
  ring

/-- The beta value `Β(1, 1) = 1`. -/
theorem beta_one_one : ProbabilityTheory.beta 1 1 = 1 := by
  simp

/-- The beta value `Β(1, 2) = 1 / 2`. -/
theorem beta_one_two : ProbabilityTheory.beta 1 2 = 1 / 2 := by
  simp

/-- The beta value `Β(1, 3) = 1 / 3`. -/
theorem beta_one_three : ProbabilityTheory.beta 1 3 = 1 / 3 := by
  simp

end Papers.arxiv_2503_14447

end
