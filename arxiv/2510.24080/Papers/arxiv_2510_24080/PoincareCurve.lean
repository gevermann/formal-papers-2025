module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Johannes Hagel, "Integrable nonlinear
   oscillators with polynomial invariants: construction, Poincare geometry, and an analytic
   stability boundary", arXiv:2510.24080, https://arxiv.org/abs/2510.24080v1. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Convex.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Topology.Compactness.Compact
public import Mathlib.Topology.Connected.Basic

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.Topology.Order.IntermediateValue

/-!
# Quadratic Invariant, Poincaré Section Curves, and Critical Potential Geometry

Formalization under standard Lean axioms of the explicit `m = 2` quadratic invariant, exact
conservation along trajectories, Courant–Snyder / Ermakov completion-of-the-square normal form,
stroboscopic Poincaré section curves, cubic discriminant threshold, trapping well geometry, and
concrete parameter benchmarks from Sections 2.3, 2.4, and 3 of Johannes Hagel, *Integrable
nonlinear oscillators with polynomial invariants: construction, Poincaré geometry, and an analytic
stability boundary* (`arXiv:2510.24080v1`).

## Main declarations

- **Envelope, coupling, and quadratic invariant**:
  `Papers.arxiv_2510_24080.quadEnvelope`, `Papers.arxiv_2510_24080.quadCoupling`,
  `Papers.arxiv_2510_24080.modAmplitude`, `Papers.arxiv_2510_24080.hagelInvariant`,
  derivative formulas (`deriv_quadEnvelope`, `deriv_deriv_quadEnvelope`,
  `deriv_deriv_deriv_quadEnvelope`), envelope bounds (`sub_modAmplitude_le_quadEnvelope`,
  `quadEnvelope_le_add_modAmplitude`, `quadEnvelope_pos`), conservation laws on intervals and on
  `ℝ` (`hasDerivWithinAt_hagelInvariant`, `hasDerivAt_hagelInvariant`,
  `hagelInvariant_eq_on_convex`, `hagelInvariant_eq_initial`), and completion-of-the-square
  identities (`quadEnvelope_ermakov_identity`, `hagelInvariant_eq_sq_add_cubic`,
  `hagelInvariant_eq_sq_add_stroboscopicCubic`).
- **Stroboscopic Poincaré section for `C = 0`**:
  `Papers.arxiv_2510_24080.stroboscopicTime`,
  `Papers.arxiv_2510_24080.poincareMomentumBranch`,
  `Papers.arxiv_2510_24080.hagelInvariant_at_stroboscopicTime_zero`, and
  `Papers.arxiv_2510_24080.poincare_curve_iff_momentumBranch`.
- **Phase shift, cubic discriminant, critical threshold, and trapping well**:
  `Papers.arxiv_2510_24080.exists_phase_quadEnvelope`,
  `Papers.arxiv_2510_24080.shiftedStroboscopicTime`,
  `Papers.arxiv_2510_24080.stroboscopicCubic`,
  `Papers.arxiv_2510_24080.criticalIntegral`,
  `Papers.arxiv_2510_24080.criticalAmplitude`,
  `Papers.arxiv_2510_24080.saddleAmplitude`,
  `Papers.arxiv_2510_24080.stroboscopicCubicDiscriminant`,
  critical factorization (`stroboscopicCubic_sub_criticalIntegral`), discriminant characterization
  (`stroboscopicCubic_has_repeated_root_iff`, `stroboscopicCubicDiscriminant_eq_zero_iff`),
  intermediate-value barrier (`mem_Ioo_of_stroboscopicCubic_le_on`,
  `lt_and_lt_of_stroboscopicCubic_le`), compact subcritical well vs. unbounded supercritical
  admissible set (`exists_compact_well_of_lt_criticalIntegral`,
  `admissibleSet_eq_Iic_of_criticalIntegral_lt`), and concrete benchmark bounds.

## Source correspondence

- Section 2.3, equations (2.35)–(2.36): `quadEnvelope`, `quadCoupling`, `hagelInvariant`,
  `hasDerivAt_hagelInvariant`, `hagelInvariant_eq_initial`, `hagelInvariant_eq_sq_add_cubic`.
- Section 2.4, equations (2.37)–(2.38): `stroboscopicTime`,
  `hagelInvariant_at_stroboscopicTime_zero`, `poincareMomentumBranch`,
  `poincare_curve_iff_momentumBranch`.
- Section 3, equations (3.1)–(3.5): `exists_phase_quadEnvelope`, `shiftedStroboscopicTime`,
  `hagelInvariant_at_shiftedStroboscopicTime`, `stroboscopicCubic`,
  `hagelInvariant_zero_eq_stroboscopicCubic`, `hagelInvariant_shiftedZero_eq_stroboscopicCubic`,
  `criticalIntegral`, `criticalIntegral_eq_corrected_middle`, `criticalAmplitude`,
  `saddleAmplitude`, `stroboscopicCubic_sub_criticalIntegral`, `lt_and_lt_of_stroboscopicCubic_le`,
  `criticalAmplitude_benchmark_eq`, `criticalAmplitude_benchmark_123_gt`,
  `criticalAmplitude_benchmark_123_lt`, `criticalAmplitude_benchmark_140_gt`,
  `criticalAmplitude_benchmark_140_lt`.

## Formalization Notes

Two display-level notation points in Section 3 of `arXiv:2510.24080v1` are paired with both exact
repaired identities and concrete counterexamples:
1. The middle display of equation (3.3) prints `((2/3)(A + R)^(-3/2))^2` rather than
   `((2/3)(A + R)^(-3/2))^(-2)`, while the right-hand side `(1/3) ω^6 (A^2 - R^2)^3` is the exact
   critical value (`criticalIntegral_eq_corrected_middle`, `middle_expr_3_3_ne_criticalIntegral`).
2. For `C ≠ 0`, `t = 0` is not a peak of `A + R cos(2 ω t - φ)`, so `I(z_0, 0, 0)` evaluates the
   initial cubic with `B` in `A ± B` (`hagelInvariant_zero_time`) rather than `R = √(B^2 + C^2)`
   (`hagelInvariant_zero_ne_stroboscopicCubic_of_C_ne_zero`), whereas at the phase-aligned peak
   `t_0 = φ / (2 ω)` it equals equation (3.2) with `R`
   (`hagelInvariant_shiftedZero_eq_stroboscopicCubic`).
-/

@[expose] public section

namespace Papers.arxiv_2510_24080

/-! ### 1. Envelope, Coupling, Quadratic Invariant, and Conservation -/

/-- Three-parameter trigonometric envelope `α_2(t) = A + B cos(2 ω t) + C sin(2 ω t)`. -/
noncomputable def quadEnvelope (ω A B C t : ℝ) : ℝ :=
  A + B * Real.cos (2 * ω * t) + C * Real.sin (2 * ω * t)

theorem quadEnvelope_def (ω A B C : ℝ) :
    quadEnvelope ω A B C = fun t ↦ A + B * Real.cos (2 * ω * t) + C * Real.sin (2 * ω * t) := rfl

@[simp, grind =] theorem quadEnvelope_apply (ω A B C t : ℝ) :
    quadEnvelope ω A B C t = A + B * Real.cos (2 * ω * t) + C * Real.sin (2 * ω * t) := rfl

/-- Time-dependent quadratic-nonlinearity coupling `g(t) = α_2(t)^(-5/2)`. -/
noncomputable def quadCoupling (ω A B C t : ℝ) : ℝ :=
  (quadEnvelope ω A B C t) ^ (-(5 / 2 : ℝ))

theorem quadCoupling_def (ω A B C : ℝ) :
    quadCoupling ω A B C = fun t ↦ (quadEnvelope ω A B C t) ^ (-(5 / 2 : ℝ)) := rfl

@[simp, grind =] theorem quadCoupling_apply (ω A B C t : ℝ) :
    quadCoupling ω A B C t = (quadEnvelope ω A B C t) ^ (-(5 / 2 : ℝ)) := rfl

/-- Resultant modulation amplitude `R = √(B^2 + C^2)` of the trigonometric envelope. -/
noncomputable def modAmplitude (B C : ℝ) : ℝ := Real.sqrt (B ^ 2 + C ^ 2)

theorem modAmplitude_def (B : ℝ) : modAmplitude B = fun C ↦ Real.sqrt (B ^ 2 + C ^ 2) := rfl

@[simp, grind =] theorem modAmplitude_apply (B C : ℝ) :
    modAmplitude B C = Real.sqrt (B ^ 2 + C ^ 2) := rfl

/-- Quadratic-in-momentum first integral `I(z, p, t)` for `z'' + ω^2 z + α_2(t)^(-5/2) z^2 = 0`. -/
noncomputable def hagelInvariant (ω A B C z p t : ℝ) : ℝ :=
  quadEnvelope ω A B C t * p ^ 2 - deriv (quadEnvelope ω A B C) t * z * p +
    (ω ^ 2 * quadEnvelope ω A B C t + (1 / 2 : ℝ) * deriv (deriv (quadEnvelope ω A B C)) t) *
      z ^ 2 + (2 / 3 : ℝ) * quadEnvelope ω A B C t * quadCoupling ω A B C t * z ^ 3

theorem hagelInvariant_def (ω A B C z p : ℝ) :
    hagelInvariant ω A B C z p = fun t ↦
      quadEnvelope ω A B C t * p ^ 2 - deriv (quadEnvelope ω A B C) t * z * p +
        (ω ^ 2 * quadEnvelope ω A B C t + (1 / 2 : ℝ) * deriv (deriv (quadEnvelope ω A B C)) t) *
          z ^ 2 + (2 / 3 : ℝ) * quadEnvelope ω A B C t * quadCoupling ω A B C t * z ^ 3 := rfl

@[simp, grind =] theorem hagelInvariant_apply (ω A B C z p t : ℝ) :
    hagelInvariant ω A B C z p t =
      quadEnvelope ω A B C t * p ^ 2 - deriv (quadEnvelope ω A B C) t * z * p +
        (ω ^ 2 * quadEnvelope ω A B C t + (1 / 2 : ℝ) * deriv (deriv (quadEnvelope ω A B C)) t) *
          z ^ 2 + (2 / 3 : ℝ) * quadEnvelope ω A B C t * quadCoupling ω A B C t * z ^ 3 := rfl

/-- Continuity of `quadEnvelope ω A B C`. -/
theorem continuous_quadEnvelope (ω A B C : ℝ) : Continuous (quadEnvelope ω A B C) := by
  rw [quadEnvelope_def]; fun_prop

/-- Explicit `HasDerivAt` formula for `quadEnvelope ω A B C`. -/
theorem hasDerivAt_quadEnvelope (ω A B C t : ℝ) :
    HasDerivAt (quadEnvelope ω A B C)
      (-2 * ω * B * Real.sin (2 * ω * t) + 2 * ω * C * Real.cos (2 * ω * t)) t := by
  have hlin : HasDerivAt (fun s : ℝ ↦ 2 * ω * s) (2 * ω) t := by
    simpa [mul_one] using (hasDerivAt_id t).const_mul (2 * ω)
  rw [quadEnvelope_def]
  convert (((hasDerivAt_const t A).fun_add ((hlin.cos).const_mul B)).fun_add
    ((hlin.sin).const_mul C)) using 1
  ring

/-- First time derivative of `quadEnvelope ω A B C`. -/
theorem deriv_quadEnvelope (ω A B C t : ℝ) :
    deriv (quadEnvelope ω A B C) t =
      -2 * ω * B * Real.sin (2 * ω * t) + 2 * ω * C * Real.cos (2 * ω * t) :=
  (hasDerivAt_quadEnvelope ω A B C t).deriv

/-- Explicit `HasDerivAt` formula for `deriv (quadEnvelope ω A B C)`. -/
theorem hasDerivAt_deriv_quadEnvelope (ω A B C t : ℝ) :
    HasDerivAt (deriv (quadEnvelope ω A B C))
      (-4 * ω ^ 2 * (B * Real.cos (2 * ω * t) + C * Real.sin (2 * ω * t))) t := by
  rw [funext (deriv_quadEnvelope ω A B C)]
  have hlin : HasDerivAt (fun s : ℝ ↦ 2 * ω * s) (2 * ω) t := by
    simpa [mul_one] using (hasDerivAt_id t).const_mul (2 * ω)
  convert ((hlin.sin).const_mul (-2 * ω * B)).fun_add ((hlin.cos).const_mul (2 * ω * C)) using 1
  ring

/-- Second time derivative of `quadEnvelope ω A B C`. -/
theorem deriv_deriv_quadEnvelope (ω A B C t : ℝ) :
    deriv (deriv (quadEnvelope ω A B C)) t =
      -4 * ω ^ 2 * (B * Real.cos (2 * ω * t) + C * Real.sin (2 * ω * t)) :=
  (hasDerivAt_deriv_quadEnvelope ω A B C t).deriv

/-- Third-order harmonic ODE `α_2''' + 4 ω^2 α_2' = 0` in `HasDerivAt` form. -/
theorem hasDerivAt_deriv_deriv_quadEnvelope (ω A B C t : ℝ) :
    HasDerivAt (deriv (deriv (quadEnvelope ω A B C)))
      (-4 * ω ^ 2 * deriv (quadEnvelope ω A B C) t) t := by
  rw [funext (deriv_deriv_quadEnvelope ω A B C), deriv_quadEnvelope]
  have hlin : HasDerivAt (fun s : ℝ ↦ 2 * ω * s) (2 * ω) t := by
    simpa [mul_one] using (hasDerivAt_id t).const_mul (2 * ω)
  convert (((hlin.cos).const_mul B).fun_add ((hlin.sin).const_mul C)).const_mul (-4 * ω ^ 2) using 1
  ring

/-- Third time derivative of `quadEnvelope ω A B C`, satisfying `α_2''' = -4 ω^2 α_2'`. -/
theorem deriv_deriv_deriv_quadEnvelope (ω A B C t : ℝ) :
    deriv (deriv (deriv (quadEnvelope ω A B C))) t = -4 * ω ^ 2 * deriv (quadEnvelope ω A B C) t :=
  (hasDerivAt_deriv_deriv_quadEnvelope ω A B C t).deriv

/-- Nonnegativity of `modAmplitude B C`. -/
theorem modAmplitude_nonneg (B C : ℝ) : 0 ≤ modAmplitude B C := Real.sqrt_nonneg _

/-- Square of `modAmplitude B C`. -/
theorem sq_modAmplitude (B C : ℝ) : modAmplitude B C ^ 2 = B ^ 2 + C ^ 2 :=
  Real.sq_sqrt (by positivity)

/-- Evaluation of `modAmplitude B 0` as `|B|`. -/
theorem modAmplitude_zero_right (B : ℝ) : modAmplitude B 0 = |B| := by
  simp [modAmplitude_apply, Real.sqrt_sq_eq_abs]

/-- Evaluation of `modAmplitude B 0` for nonnegative `B`. -/
theorem modAmplitude_zero_right_of_nonneg {B : ℝ} (hB : 0 ≤ B) : modAmplitude B 0 = B := by
  rw [modAmplitude_zero_right, abs_of_nonneg hB]

private lemma abs_trig_combination_le_modAmplitude (B C θ : ℝ) :
    |B * Real.cos θ + C * Real.sin θ| ≤ modAmplitude B C := by
  have hid : (B * Real.cos θ + C * Real.sin θ) ^ 2 +
      (-B * Real.sin θ + C * Real.cos θ) ^ 2 = modAmplitude B C ^ 2 := by
    rw [sq_modAmplitude]
    linear_combination (B ^ 2 + C ^ 2) * Real.cos_sq_add_sin_sq θ
  have hsq : (B * Real.cos θ + C * Real.sin θ) ^ 2 ≤ modAmplitude B C ^ 2 := by
    nlinarith [sq_nonneg (-B * Real.sin θ + C * Real.cos θ)]
  exact abs_le.mpr (abs_le_of_sq_le_sq' hsq (modAmplitude_nonneg B C))

/-- Sharp lower bound `A - √(B^2 + C^2) ≤ α_2(t)` on `quadEnvelope`. -/
theorem sub_modAmplitude_le_quadEnvelope (ω A B C t : ℝ) :
    A - modAmplitude B C ≤ quadEnvelope ω A B C t := by
  rw [quadEnvelope_apply]
  linarith [(abs_le.mp (abs_trig_combination_le_modAmplitude B C (2 * ω * t))).1]

/-- Sharp upper bound `α_2(t) ≤ A + √(B^2 + C^2)` on `quadEnvelope`. -/
theorem quadEnvelope_le_add_modAmplitude (ω A B C t : ℝ) :
    quadEnvelope ω A B C t ≤ A + modAmplitude B C := by
  rw [quadEnvelope_apply]
  linarith [(abs_le.mp (abs_trig_combination_le_modAmplitude B C (2 * ω * t))).2]

/-- Strict positivity `0 < α_2(t)` everywhere when `√(B^2 + C^2) < A`. -/
theorem quadEnvelope_pos {ω A B C : ℝ} (hA : modAmplitude B C < A) (t : ℝ) :
    0 < quadEnvelope ω A B C t := by linarith [sub_modAmplitude_le_quadEnvelope ω A B C t]

/-- Strict positivity `0 < g(t)` everywhere when `√(B^2 + C^2) < A`. -/
theorem quadCoupling_pos {ω A B C : ℝ} (hA : modAmplitude B C < A) (t : ℝ) :
    0 < quadCoupling ω A B C t := Real.rpow_pos_of_pos (quadEnvelope_pos hA t) _

/-- Continuity of `quadCoupling ω A B C` when `√(B^2 + C^2) < A`. -/
theorem continuous_quadCoupling {ω A B C : ℝ} (hA : modAmplitude B C < A) :
    Continuous (quadCoupling ω A B C) :=
  (continuous_quadEnvelope ω A B C).rpow_const fun t ↦ Or.inl (quadEnvelope_pos hA t).ne'

/-- Product simplification `α_2(t) g(t) = α_2(t)^(-3/2)` whenever `0 < α_2(t)`. -/
theorem quadEnvelope_mul_quadCoupling {ω A B C t : ℝ} (hα : 0 < quadEnvelope ω A B C t) :
    quadEnvelope ω A B C t * quadCoupling ω A B C t =
      (quadEnvelope ω A B C t) ^ (-(3 / 2 : ℝ)) := by
  rw [quadCoupling_apply, ← Real.rpow_one_add' hα.le (by norm_num)]; norm_num

/-- Time derivative of `√(α_2(t))` whenever `0 < α_2(t)`. -/
theorem hasDerivAt_sqrt_quadEnvelope {ω A B C t : ℝ} (hα : 0 < quadEnvelope ω A B C t) :
    HasDerivAt (fun s ↦ Real.sqrt (quadEnvelope ω A B C s))
      (deriv (quadEnvelope ω A B C) t / (2 * Real.sqrt (quadEnvelope ω A B C t))) t := by
  have hbase : HasDerivAt (quadEnvelope ω A B C) (deriv (quadEnvelope ω A B C) t) t := by
    rw [deriv_quadEnvelope]; exact hasDerivAt_quadEnvelope ω A B C t
  exact hbase.sqrt hα.ne'

private lemma hasDerivAt_envelope_mul_coupling {ω A B C t : ℝ}
    (hα : 0 < quadEnvelope ω A B C t) :
    HasDerivAt (fun s ↦ (2 / 3 : ℝ) * quadEnvelope ω A B C s * quadCoupling ω A B C s)
      (-quadCoupling ω A B C t * deriv (quadEnvelope ω A B C) t) t := by
  have hopen : IsOpen {s : ℝ | 0 < quadEnvelope ω A B C s} :=
    isOpen_lt continuous_const (continuous_quadEnvelope ω A B C)
  have hev : (fun s ↦ (2 / 3 : ℝ) * quadEnvelope ω A B C s * quadCoupling ω A B C s) =ᶠ[nhds t]
      (fun s ↦ (2 / 3 : ℝ) * (quadEnvelope ω A B C s) ^ (-(3 / 2 : ℝ))) := by
    filter_upwards [hopen.mem_nhds hα] with s hs; rw [mul_assoc, quadEnvelope_mul_quadCoupling hs]
  have hbase : HasDerivAt (quadEnvelope ω A B C) (deriv (quadEnvelope ω A B C) t) t := by
    rw [deriv_quadEnvelope]; exact hasDerivAt_quadEnvelope ω A B C t
  refine (((hbase.rpow_const (p := -(3 / 2 : ℝ)) (Or.inl hα.ne')).const_mul
    (2 / 3 : ℝ)).congr_of_eventuallyEq hev).congr_deriv ?_
  rw [show -(3 / 2 : ℝ) - 1 = -(5 / 2 : ℝ) by norm_num, ← quadCoupling_apply]; ring

/-- Local `HasDerivWithinAt` conservation law: along any curve `(z, p)` on `s` satisfying `z' = p`
and `p' = -ω^2 z - g(t) z^2` within `s` at `t` with `0 < α_2(t)`, `hagelInvariant` has zero
derivative within `s` at `t`. -/
theorem hasDerivWithinAt_hagelInvariant {ω A B C : ℝ} {z p : ℝ → ℝ} {s : Set ℝ} {t : ℝ}
    (hα : 0 < quadEnvelope ω A B C t) (hz : HasDerivWithinAt z (p t) s t)
    (hp : HasDerivWithinAt p (-ω ^ 2 * z t - quadCoupling ω A B C t * z t ^ 2) s t) :
    HasDerivWithinAt (fun τ ↦ hagelInvariant ω A B C (z τ) (p τ) τ) 0 s t := by
  have hα1 : HasDerivWithinAt (quadEnvelope ω A B C) (deriv (quadEnvelope ω A B C) t) s t := by
    rw [deriv_quadEnvelope]; exact (hasDerivAt_quadEnvelope ω A B C t).hasDerivWithinAt
  have hα2 : HasDerivWithinAt (deriv (quadEnvelope ω A B C))
      (deriv (deriv (quadEnvelope ω A B C)) t) s t := by
    rw [deriv_deriv_quadEnvelope]; exact (hasDerivAt_deriv_quadEnvelope ω A B C t).hasDerivWithinAt
  have hα3 := (hasDerivAt_deriv_deriv_quadEnvelope ω A B C t).hasDerivWithinAt (s := s)
  have hαg := (hasDerivAt_envelope_mul_coupling hα).hasDerivWithinAt (s := s)
  have ht3 := ((hα1.const_mul (ω ^ 2)).fun_add (hα3.const_mul (1 / 2 : ℝ))).fun_mul (hz.fun_pow 2)
  refine ((((hα1.fun_mul (hp.fun_pow 2)).fun_sub ((hα2.fun_mul hz).fun_mul hp)).fun_add
    ht3).fun_add (hαg.fun_mul (hz.fun_pow 3))).congr_deriv ?_
  ring

/-- Pointwise `HasDerivAt` conservation law for phase trajectories `(z, p)` when `R < A`. -/
theorem hasDerivAt_hagelInvariant {ω A B C : ℝ} {z p : ℝ → ℝ} {t : ℝ}
    (hA : modAmplitude B C < A) (hz : HasDerivAt z (p t) t)
    (hp : HasDerivAt p (-ω ^ 2 * z t - quadCoupling ω A B C t * z t ^ 2) t) :
    HasDerivAt (fun τ ↦ hagelInvariant ω A B C (z τ) (p τ) τ) 0 t := by
  rw [← hasDerivWithinAt_univ]
  exact hasDerivWithinAt_hagelInvariant (quadEnvelope_pos hA t)
    hz.hasDerivWithinAt hp.hasDerivWithinAt

/-- Pointwise `HasDerivAt` conservation law for solutions of `z'' + ω^2 z + g(t) z^2 = 0`. -/
theorem hasDerivAt_hagelInvariant_deriv {ω A B C : ℝ} {z : ℝ → ℝ} {t : ℝ}
    (hA : modAmplitude B C < A) (hz : DifferentiableAt ℝ z t)
    (hz' : DifferentiableAt ℝ (deriv z) t)
    (hode : deriv (deriv z) t + ω ^ 2 * z t + quadCoupling ω A B C t * z t ^ 2 = 0) :
    HasDerivAt (fun τ ↦ hagelInvariant ω A B C (z τ) (deriv z τ) τ) 0 t := by
  have hdd : deriv (deriv z) t = -ω ^ 2 * z t - quadCoupling ω A B C t * z t ^ 2 := by linarith
  exact hasDerivAt_hagelInvariant hA hz.hasDerivAt (hdd ▸ hz'.hasDerivAt)

/-- Exact constancy of `hagelInvariant` on any convex time set `I`. -/
theorem hagelInvariant_eq_on_convex {ω A B C : ℝ} {z p : ℝ → ℝ} {I : Set ℝ}
    (hA : modAmplitude B C < A) (hI : Convex ℝ I) (hz : ∀ t ∈ I, HasDerivWithinAt z (p t) I t)
    (hp : ∀ t ∈ I, HasDerivWithinAt p (-ω ^ 2 * z t - quadCoupling ω A B C t * z t ^ 2) I t)
    {t t₀ : ℝ} (ht : t ∈ I) (ht₀ : t₀ ∈ I) :
    hagelInvariant ω A B C (z t) (p t) t = hagelInvariant ω A B C (z t₀) (p t₀) t₀ := by
  have hzero : ∀ τ ∈ I,
      HasDerivWithinAt (fun s ↦ hagelInvariant ω A B C (z s) (p s) s) 0 I τ :=
    fun τ hτ ↦ hasDerivWithinAt_hagelInvariant (quadEnvelope_pos hA τ) (hz τ hτ) (hp τ hτ)
  have hnorm := hI.norm_image_sub_le_of_norm_hasDerivWithin_le hzero (C := 0)
    (fun _ _ ↦ by simp) ht₀ ht
  rwa [zero_mul, norm_le_zero_iff, sub_eq_zero] at hnorm

/-- Exact constancy of `hagelInvariant` on any convex set `I` for second-order solutions `z`. -/
theorem hagelInvariant_eq_on_convex_deriv {ω A B C : ℝ} {z : ℝ → ℝ} {I : Set ℝ}
    (hA : modAmplitude B C < A) (hI : Convex ℝ I)
    (hz : ∀ t ∈ I, DifferentiableAt ℝ z t) (hz' : ∀ t ∈ I, DifferentiableAt ℝ (deriv z) t)
    (hode : ∀ t ∈ I, deriv (deriv z) t + ω ^ 2 * z t + quadCoupling ω A B C t * z t ^ 2 = 0)
    {t t₀ : ℝ} (ht : t ∈ I) (ht₀ : t₀ ∈ I) :
    hagelInvariant ω A B C (z t) (deriv z t) t = hagelInvariant ω A B C (z t₀) (deriv z t₀) t₀ := by
  refine hagelInvariant_eq_on_convex hA hI
    (fun τ hτ ↦ (hz τ hτ).hasDerivAt.hasDerivWithinAt) (fun τ hτ ↦ ?_) ht ht₀
  have hdd : deriv (deriv z) τ = -ω ^ 2 * z τ - quadCoupling ω A B C τ * z τ ^ 2 := by
    linarith [hode τ hτ]
  exact (hdd ▸ (hz' τ hτ).hasDerivAt).hasDerivWithinAt

/-- Local constancy of `hagelInvariant` on `Set.Ioo a b`. -/
theorem hagelInvariant_eq_on_Ioo {ω A B C a b : ℝ} {z : ℝ → ℝ} (hA : modAmplitude B C < A)
    (hz : ∀ t ∈ Set.Ioo a b, DifferentiableAt ℝ z t)
    (hz' : ∀ t ∈ Set.Ioo a b, DifferentiableAt ℝ (deriv z) t)
    (hode : ∀ t ∈ Set.Ioo a b,
      deriv (deriv z) t + ω ^ 2 * z t + quadCoupling ω A B C t * z t ^ 2 = 0)
    {t t₀ : ℝ} (ht : t ∈ Set.Ioo a b) (ht₀ : t₀ ∈ Set.Ioo a b) :
    hagelInvariant ω A B C (z t) (deriv z t) t = hagelInvariant ω A B C (z t₀) (deriv z t₀) t₀ :=
  hagelInvariant_eq_on_convex_deriv hA (convex_Ioo a b) hz hz' hode ht ht₀

/-- Local constancy of `hagelInvariant` on `Set.Ico a b`. -/
theorem hagelInvariant_eq_on_Ico {ω A B C a b : ℝ} {z p : ℝ → ℝ} (hA : modAmplitude B C < A)
    (hz : ∀ t ∈ Set.Ico a b, HasDerivWithinAt z (p t) (Set.Ico a b) t)
    (hp : ∀ t ∈ Set.Ico a b,
      HasDerivWithinAt p (-ω ^ 2 * z t - quadCoupling ω A B C t * z t ^ 2) (Set.Ico a b) t)
    {t t₀ : ℝ} (ht : t ∈ Set.Ico a b) (ht₀ : t₀ ∈ Set.Ico a b) :
    hagelInvariant ω A B C (z t) (p t) t = hagelInvariant ω A B C (z t₀) (p t₀) t₀ :=
  hagelInvariant_eq_on_convex hA (convex_Ico a b) hz hp ht ht₀

/-- Forward-ray constancy of `hagelInvariant` on `Set.Ici t₀`. -/
theorem hagelInvariant_eq_on_Ici {ω A B C t₀ : ℝ} {z p : ℝ → ℝ} (hA : modAmplitude B C < A)
    (hz : ∀ t ∈ Set.Ici t₀, HasDerivWithinAt z (p t) (Set.Ici t₀) t)
    (hp : ∀ t ∈ Set.Ici t₀,
      HasDerivWithinAt p (-ω ^ 2 * z t - quadCoupling ω A B C t * z t ^ 2) (Set.Ici t₀) t)
    {t : ℝ} (ht : t ∈ Set.Ici t₀) :
    hagelInvariant ω A B C (z t) (p t) t = hagelInvariant ω A B C (z t₀) (p t₀) t₀ :=
  hagelInvariant_eq_on_convex hA (convex_Ici t₀) hz hp ht (Set.mem_Ici.mpr le_rfl)

/-- Global conservation of `hagelInvariant` on `ℝ` relative to `t = 0`. -/
theorem hagelInvariant_eq_initial {ω A B C : ℝ} {z : ℝ → ℝ}
    (hA : modAmplitude B C < A) (hz : Differentiable ℝ z) (hz' : Differentiable ℝ (deriv z))
    (hode : ∀ t, deriv (deriv z) t + ω ^ 2 * z t + quadCoupling ω A B C t * z t ^ 2 = 0)
    (t : ℝ) :
    hagelInvariant ω A B C (z t) (deriv z t) t = hagelInvariant ω A B C (z 0) (deriv z 0) 0 :=
  hagelInvariant_eq_on_convex_deriv hA convex_univ (fun τ _ ↦ hz τ) (fun τ _ ↦ hz' τ)
    (fun τ _ ↦ hode τ) (Set.mem_univ t) (Set.mem_univ 0)

/-- Algebraic Ermakov–Courant–Snyder identity for `quadEnvelope`:
`α_2(t) (ω^2 α_2(t) + (1/2) α_2''(t)) - (1/4) α_2'(t)^2 = ω^2 (A^2 - (B^2 + C^2))`. -/
theorem quadEnvelope_ermakov_identity (ω A B C t : ℝ) :
    quadEnvelope ω A B C t *
        (ω ^ 2 * quadEnvelope ω A B C t + (1 / 2 : ℝ) * deriv (deriv (quadEnvelope ω A B C)) t) -
      (1 / 4 : ℝ) * deriv (quadEnvelope ω A B C) t ^ 2 =
      ω ^ 2 * (A ^ 2 - (B ^ 2 + C ^ 2)) := by
  rw [quadEnvelope_apply, deriv_quadEnvelope, deriv_deriv_quadEnvelope]
  linear_combination -ω ^ 2 * (B ^ 2 + C ^ 2) * Real.cos_sq_add_sin_sq (2 * ω * t)

/-- Pointwise completion-of-the-square identity for `hagelInvariant` whenever `0 < α_2(t)`. -/
theorem hagelInvariant_eq_sq_add_cubic_of_pos {ω A B C z p t : ℝ}
    (hα : 0 < quadEnvelope ω A B C t) :
    hagelInvariant ω A B C z p t =
      (Real.sqrt (quadEnvelope ω A B C t) * p -
          deriv (quadEnvelope ω A B C) t / (2 * Real.sqrt (quadEnvelope ω A B C t)) * z) ^ 2 +
        ω ^ 2 * (A ^ 2 - (B ^ 2 + C ^ 2)) * (z / Real.sqrt (quadEnvelope ω A B C t)) ^ 2 +
        (2 / 3 : ℝ) * (z / Real.sqrt (quadEnvelope ω A B C t)) ^ 3 := by
  set α := quadEnvelope ω A B C t
  have hs_ne : Real.sqrt α ≠ 0 := (Real.sqrt_pos.mpr hα).ne'
  have hs_sq : Real.sqrt α ^ 2 = α := Real.sq_sqrt hα.le
  have hkin : (Real.sqrt α * p - deriv (quadEnvelope ω A B C) t / (2 * Real.sqrt α) * z) ^ 2 =
      α * p ^ 2 - deriv (quadEnvelope ω A B C) t * z * p +
        deriv (quadEnvelope ω A B C) t ^ 2 / (4 * α) * z ^ 2 := by
    calc (Real.sqrt α * p - deriv (quadEnvelope ω A B C) t / (2 * Real.sqrt α) * z) ^ 2
        = Real.sqrt α ^ 2 * p ^ 2 -
            2 * Real.sqrt α * (deriv (quadEnvelope ω A B C) t / (2 * Real.sqrt α)) * z * p +
            deriv (quadEnvelope ω A B C) t ^ 2 / (4 * Real.sqrt α ^ 2) * z ^ 2 := by ring
      _ = _ := by rw [hs_sq]; field_simp [hs_ne]
  have hquad : deriv (quadEnvelope ω A B C) t ^ 2 / (4 * α) +
      ω ^ 2 * (A ^ 2 - (B ^ 2 + C ^ 2)) / α =
      ω ^ 2 * α + (1 / 2 : ℝ) * deriv (deriv (quadEnvelope ω A B C)) t := by
    have herm : α * (ω ^ 2 * α + (1 / 2 : ℝ) * deriv (deriv (quadEnvelope ω A B C)) t) -
        (1 / 4 : ℝ) * deriv (quadEnvelope ω A B C) t ^ 2 = ω ^ 2 * (A ^ 2 - (B ^ 2 + C ^ 2)) :=
      quadEnvelope_ermakov_identity ω A B C t
    field_simp [hα.ne']; linarith
  have hcub : (z / Real.sqrt α) ^ 3 = α * quadCoupling ω A B C t * z ^ 3 := by
    have hc1 : α * quadCoupling ω A B C t * Real.sqrt α ^ 3 = 1 := by
      rw [quadEnvelope_mul_quadCoupling hα, Real.sqrt_eq_rpow,
        ← Real.rpow_natCast (α ^ (1 / 2 : ℝ)) 3, ← Real.rpow_mul hα.le, ← Real.rpow_add hα]
      norm_num
    rw [div_pow, div_eq_iff (pow_ne_zero 3 hs_ne)]; linear_combination -z ^ 3 * hc1
  rw [hkin, div_pow z (Real.sqrt α) 2, hs_sq, hcub, hagelInvariant_apply]
  change α * p ^ 2 - deriv (quadEnvelope ω A B C) t * z * p +
      (ω ^ 2 * α + (1 / 2 : ℝ) * deriv (deriv (quadEnvelope ω A B C)) t) * z ^ 2 +
      (2 / 3 : ℝ) * α * quadCoupling ω A B C t * z ^ 3 = _
  linear_combination -z ^ 2 * hquad

/-- Completion-of-the-square / scaled-coordinate identity for `hagelInvariant` when `R < A`. -/
theorem hagelInvariant_eq_sq_add_cubic {ω A B C : ℝ} (hA : modAmplitude B C < A) (z p t : ℝ) :
    hagelInvariant ω A B C z p t =
      (Real.sqrt (quadEnvelope ω A B C t) * p -
          deriv (quadEnvelope ω A B C) t / (2 * Real.sqrt (quadEnvelope ω A B C t)) * z) ^ 2 +
        ω ^ 2 * (A ^ 2 - (B ^ 2 + C ^ 2)) * (z / Real.sqrt (quadEnvelope ω A B C t)) ^ 2 +
        (2 / 3 : ℝ) * (z / Real.sqrt (quadEnvelope ω A B C t)) ^ 3 :=
  hagelInvariant_eq_sq_add_cubic_of_pos (quadEnvelope_pos hA t)

/-! ### 2. Poincaré Section at `t_k = k π / ω` for `C = 0` -/

/-- Stroboscopic sampling time `t_k = k π / ω` for integer section index `k`. -/
noncomputable def stroboscopicTime (ω : ℝ) (k : ℤ) : ℝ := (k : ℝ) * Real.pi / ω

theorem stroboscopicTime_def (ω : ℝ) : stroboscopicTime ω = fun k : ℤ ↦ (k : ℝ) * Real.pi / ω := rfl

@[simp, grind =] theorem stroboscopicTime_apply (ω : ℝ) (k : ℤ) :
    stroboscopicTime ω k = (k : ℝ) * Real.pi / ω := rfl

theorem stroboscopicTime_zero_index (ω : ℝ) : stroboscopicTime ω 0 = 0 := by
  simp [stroboscopicTime_apply]

private lemma two_mul_freq_stroboscopicTime {ω : ℝ} (hω : ω ≠ 0) (k : ℤ) :
    2 * ω * stroboscopicTime ω k = (k : ℝ) * (2 * Real.pi) := by
  rw [stroboscopicTime_apply]; field_simp [hω]

/-- Evaluation `α_2(t_k) = A + B` when `C = 0` and `ω ≠ 0`. -/
theorem quadEnvelope_stroboscopicTime_zero {ω A B : ℝ} (hω : ω ≠ 0) (k : ℤ) :
    quadEnvelope ω A B 0 (stroboscopicTime ω k) = A + B := by
  rw [quadEnvelope_apply, two_mul_freq_stroboscopicTime hω k, Real.cos_int_mul_two_pi]; ring

/-- Vanishing derivative `α_2'(t_k) = 0` when `C = 0` and `ω ≠ 0`. -/
theorem deriv_quadEnvelope_stroboscopicTime_zero {ω A B : ℝ} (hω : ω ≠ 0) (k : ℤ) :
    deriv (quadEnvelope ω A B 0) (stroboscopicTime ω k) = 0 := by
  rw [deriv_quadEnvelope, two_mul_freq_stroboscopicTime hω k,
    show Real.sin ((k : ℝ) * (2 * Real.pi)) = 0 by simpa using Real.sin_add_int_mul_two_pi 0 k]
  ring

/-- Second derivative `α_2''(t_k) = -4 ω^2 B` when `C = 0` and `ω ≠ 0`. -/
theorem deriv_deriv_quadEnvelope_stroboscopicTime_zero {ω A B : ℝ} (hω : ω ≠ 0) (k : ℤ) :
    deriv (deriv (quadEnvelope ω A B 0)) (stroboscopicTime ω k) = -4 * ω ^ 2 * B := by
  rw [deriv_deriv_quadEnvelope, two_mul_freq_stroboscopicTime hω k, Real.cos_int_mul_two_pi]; ring

/-- Explicit stroboscopic Poincaré section invariant at `t_k = k π / ω` for `C = 0`, `ω ≠ 0`, and
`0 < A + B`. -/
theorem hagelInvariant_at_stroboscopicTime_zero {ω A B : ℝ} (hω : ω ≠ 0) (hAB : 0 < A + B)
    (z p : ℝ) (k : ℤ) :
    hagelInvariant ω A B 0 z p (stroboscopicTime ω k) =
      (A + B) * p ^ 2 + ω ^ 2 * (A - B) * z ^ 2 +
        (2 / 3 : ℝ) * (A + B) ^ (-(3 / 2 : ℝ)) * z ^ 3 := by
  have hαpos : 0 < quadEnvelope ω A B 0 (stroboscopicTime ω k) := by
    rwa [quadEnvelope_stroboscopicTime_zero hω k]
  rw [hagelInvariant_apply, mul_assoc ((2 / 3 : ℝ)) (quadEnvelope ω A B 0 (stroboscopicTime ω k)),
    quadEnvelope_mul_quadCoupling hαpos, quadEnvelope_stroboscopicTime_zero hω k,
    deriv_quadEnvelope_stroboscopicTime_zero hω k,
    deriv_deriv_quadEnvelope_stroboscopicTime_zero hω k]
  ring

/-- Nonnegative momentum branch `p_+(z)` of the stroboscopic Poincaré curve for `C = 0`. -/
noncomputable def poincareMomentumBranch (ω A B I₀ z : ℝ) : ℝ :=
  Real.sqrt
    ((I₀ - ω ^ 2 * (A - B) * z ^ 2 - (2 / 3 : ℝ) * (A + B) ^ (-(3 / 2 : ℝ)) * z ^ 3) / (A + B))

theorem poincareMomentumBranch_def (ω A B I₀ : ℝ) :
    poincareMomentumBranch ω A B I₀ = fun z ↦ Real.sqrt
      ((I₀ - ω ^ 2 * (A - B) * z ^ 2 - (2 / 3 : ℝ) * (A + B) ^ (-(3 / 2 : ℝ)) * z ^ 3) /
        (A + B)) := rfl

@[simp, grind =] theorem poincareMomentumBranch_apply (ω A B I₀ z : ℝ) :
    poincareMomentumBranch ω A B I₀ z = Real.sqrt
      ((I₀ - ω ^ 2 * (A - B) * z ^ 2 - (2 / 3 : ℝ) * (A + B) ^ (-(3 / 2 : ℝ)) * z ^ 3) /
        (A + B)) := rfl

/-- Nonnegativity of `poincareMomentumBranch`. -/
theorem poincareMomentumBranch_nonneg (ω A B I₀ z : ℝ) : 0 ≤ poincareMomentumBranch ω A B I₀ z :=
  Real.sqrt_nonneg _

/-- Explicit two-branch resolution `p = ± p_+(z)` of the stroboscopic algebraic curve for
`0 < A + B`. -/
theorem poincare_curve_iff_momentumBranch {ω A B I₀ z p : ℝ} (hAB : 0 < A + B) :
    (A + B) * p ^ 2 + ω ^ 2 * (A - B) * z ^ 2 +
        (2 / 3 : ℝ) * (A + B) ^ (-(3 / 2 : ℝ)) * z ^ 3 = I₀ ↔
      0 ≤ I₀ - ω ^ 2 * (A - B) * z ^ 2 - (2 / 3 : ℝ) * (A + B) ^ (-(3 / 2 : ℝ)) * z ^ 3 ∧
        (p = poincareMomentumBranch ω A B I₀ z ∨ p = -poincareMomentumBranch ω A B I₀ z) := by
  set N := I₀ - ω ^ 2 * (A - B) * z ^ 2 - (2 / 3 : ℝ) * (A + B) ^ (-(3 / 2 : ℝ)) * z ^ 3
  constructor
  · intro heq
    have hp2 : (A + B) * p ^ 2 = N := by dsimp [N]; linarith
    have hN : 0 ≤ N := by rw [← hp2]; positivity
    have hpsq : p ^ 2 = poincareMomentumBranch ω A B I₀ z ^ 2 := by
      rw [poincareMomentumBranch_apply, Real.sq_sqrt (div_nonneg hN hAB.le), eq_div_iff hAB.ne',
        mul_comm]
      exact hp2
    exact ⟨hN, sq_eq_sq_iff_eq_or_eq_neg.mp hpsq⟩
  · rintro ⟨hN, rfl | rfl⟩ <;>
      simp [poincareMomentumBranch_apply, Real.sq_sqrt (div_nonneg hN hAB.le),
        mul_div_cancel₀ _ hAB.ne', N] <;> ring

/-! ### 3. General Phase Representation & Shifted Stroboscopic Section -/

/-- Existence of a phase angle `φ` representing `(B, C) = R (cos φ, sin φ)` and rewriting the
envelope as `A + R cos(2 ω t - φ)`. -/
theorem exists_phase_quadEnvelope (ω A B C : ℝ) :
    ∃ φ : ℝ, (Real.cos φ * modAmplitude B C = B ∧ Real.sin φ * modAmplitude B C = C) ∧
      ∀ t, quadEnvelope ω A B C t = A + modAmplitude B C * Real.cos (2 * ω * t - φ) := by
  set R := modAmplitude B C
  have hR_nonneg : 0 ≤ R := modAmplitude_nonneg B C
  have hR_sq : R ^ 2 = B ^ 2 + C ^ 2 := sq_modAmplitude B C
  suffices hpolar : ∃ φ : ℝ, Real.cos φ * R = B ∧ Real.sin φ * R = C from
    let ⟨φ, hcos, hsin⟩ := hpolar
    ⟨φ, ⟨hcos, hsin⟩, fun t ↦ by
      rw [quadEnvelope_apply, Real.cos_sub]
      linear_combination -Real.cos (2 * ω * t) * hcos - Real.sin (2 * ω * t) * hsin⟩
  rcases hR_nonneg.eq_or_lt with hR0 | hR_pos
  · exact ⟨0, by simp [← hR0, show B = 0 by nlinarith], by simp [← hR0, show C = 0 by nlinarith]⟩
  · let θ := Real.arccos (B / R)
    have habsB := abs_le_of_sq_le_sq' (show B ^ 2 ≤ R ^ 2 by nlinarith [sq_nonneg C]) hR_nonneg
    have hcosθ : Real.cos θ * R = B := by
      rw [Real.cos_arccos ((le_div_iff₀ hR_pos).mpr (by linarith [habsB.1]))
        ((div_le_iff₀ hR_pos).mpr (by linarith [habsB.2])), div_mul_cancel₀ _ hR_pos.ne']
    have hsinθ : Real.sin θ * R = |C| := by
      rw [Real.sin_arccos, show 1 - (B / R) ^ 2 = (|C| / R) ^ 2 by
        rw [div_pow, div_pow, sq_abs]; field_simp [hR_pos.ne']; linarith,
        Real.sqrt_sq (div_nonneg (abs_nonneg C) hR_pos.le), div_mul_cancel₀ _ hR_pos.ne']
    by_cases hC : 0 ≤ C
    · exact ⟨θ, hcosθ, by rwa [abs_of_nonneg hC] at hsinθ⟩
    · push Not at hC
      exact ⟨-θ, by rwa [Real.cos_neg],
        by rw [Real.sin_neg, neg_mul, hsinθ, abs_of_neg hC, neg_neg]⟩

/-- Phase-shifted cosine representation `α_2(t) = A + R cos(2 ω t - φ)`. -/
theorem quadEnvelope_eq_cos_sub {ω A B C φ : ℝ}
    (hcos : Real.cos φ * modAmplitude B C = B) (hsin : Real.sin φ * modAmplitude B C = C)
    (t : ℝ) : quadEnvelope ω A B C t = A + modAmplitude B C * Real.cos (2 * ω * t - φ) := by
  rw [quadEnvelope_apply, Real.cos_sub]
  linear_combination -Real.cos (2 * ω * t) * hcos - Real.sin (2 * ω * t) * hsin

/-- Phase-shifted sine representation `α_2'(t) = -2 ω R sin(2 ω t - φ)`. -/
theorem deriv_quadEnvelope_eq_sin_sub {ω A B C φ : ℝ}
    (hcos : Real.cos φ * modAmplitude B C = B) (hsin : Real.sin φ * modAmplitude B C = C)
    (t : ℝ) : deriv (quadEnvelope ω A B C) t =
      -2 * ω * modAmplitude B C * Real.sin (2 * ω * t - φ) := by
  rw [deriv_quadEnvelope, Real.sin_sub]
  linear_combination 2 * ω * Real.sin (2 * ω * t) * hcos - 2 * ω * Real.cos (2 * ω * t) * hsin

/-- Phase-shifted cosine representation `α_2''(t) = -4 ω^2 R cos(2 ω t - φ)`. -/
theorem deriv_deriv_quadEnvelope_eq_cos_sub {ω A B C φ : ℝ}
    (hcos : Real.cos φ * modAmplitude B C = B) (hsin : Real.sin φ * modAmplitude B C = C)
    (t : ℝ) : deriv (deriv (quadEnvelope ω A B C)) t =
      -4 * ω ^ 2 * modAmplitude B C * Real.cos (2 * ω * t - φ) := by
  rw [deriv_deriv_quadEnvelope, Real.cos_sub]
  linear_combination
    4 * ω ^ 2 * Real.cos (2 * ω * t) * hcos + 4 * ω ^ 2 * Real.sin (2 * ω * t) * hsin

/-- Phase-aligned stroboscopic sampling time `t_k(φ) = (φ / 2 + k π) / ω`. -/
noncomputable def shiftedStroboscopicTime (ω φ : ℝ) (k : ℤ) : ℝ := (φ / 2 + (k : ℝ) * Real.pi) / ω

theorem shiftedStroboscopicTime_def (ω φ : ℝ) :
    shiftedStroboscopicTime ω φ = fun k : ℤ ↦ (φ / 2 + (k : ℝ) * Real.pi) / ω := rfl

@[simp, grind =] theorem shiftedStroboscopicTime_apply (ω φ : ℝ) (k : ℤ) :
    shiftedStroboscopicTime ω φ k = (φ / 2 + (k : ℝ) * Real.pi) / ω := rfl

theorem shiftedStroboscopicTime_zero_phase (ω : ℝ) (k : ℤ) :
    shiftedStroboscopicTime ω 0 k = stroboscopicTime ω k := by
  simp [shiftedStroboscopicTime_apply, stroboscopicTime_apply]

private lemma arg_shiftedStroboscopicTime {ω φ : ℝ} (hω : ω ≠ 0) (k : ℤ) :
    2 * ω * shiftedStroboscopicTime ω φ k - φ = (k : ℝ) * (2 * Real.pi) := by
  rw [shiftedStroboscopicTime_apply]; field_simp [hω]; ring

/-- Envelope peak value `α_2(t_k(φ)) = A + R` at the shifted stroboscopic times. -/
theorem quadEnvelope_shiftedStroboscopicTime {ω A B C φ : ℝ} (hω : ω ≠ 0)
    (hcos : Real.cos φ * modAmplitude B C = B) (hsin : Real.sin φ * modAmplitude B C = C)
    (k : ℤ) : quadEnvelope ω A B C (shiftedStroboscopicTime ω φ k) = A + modAmplitude B C := by
  rw [quadEnvelope_eq_cos_sub hcos hsin, arg_shiftedStroboscopicTime hω k,
    Real.cos_int_mul_two_pi, mul_one]

/-- Vanishing first derivative `α_2'(t_k(φ)) = 0` at the shifted stroboscopic times. -/
theorem deriv_quadEnvelope_shiftedStroboscopicTime {ω A B C φ : ℝ} (hω : ω ≠ 0)
    (hcos : Real.cos φ * modAmplitude B C = B) (hsin : Real.sin φ * modAmplitude B C = C)
    (k : ℤ) : deriv (quadEnvelope ω A B C) (shiftedStroboscopicTime ω φ k) = 0 := by
  rw [deriv_quadEnvelope_eq_sin_sub hcos hsin, arg_shiftedStroboscopicTime hω k,
    show Real.sin ((k : ℝ) * (2 * Real.pi)) = 0 by simpa using Real.sin_add_int_mul_two_pi 0 k,
    mul_zero]

/-- Second derivative `α_2''(t_k(φ)) = -4 ω^2 R` at the shifted stroboscopic times. -/
theorem deriv_deriv_quadEnvelope_shiftedStroboscopicTime {ω A B C φ : ℝ} (hω : ω ≠ 0)
    (hcos : Real.cos φ * modAmplitude B C = B) (hsin : Real.sin φ * modAmplitude B C = C)
    (k : ℤ) : deriv (deriv (quadEnvelope ω A B C)) (shiftedStroboscopicTime ω φ k) =
      -4 * ω ^ 2 * modAmplitude B C := by
  rw [deriv_deriv_quadEnvelope_eq_cos_sub hcos hsin, arg_shiftedStroboscopicTime hω k,
    Real.cos_int_mul_two_pi, mul_one]

/-- General phase-aligned stroboscopic Poincaré invariant formula at `shiftedStroboscopicTime`. -/
theorem hagelInvariant_at_shiftedStroboscopicTime {ω A B C φ : ℝ}
    (hω : ω ≠ 0) (hAR : 0 < A + modAmplitude B C)
    (hcos : Real.cos φ * modAmplitude B C = B) (hsin : Real.sin φ * modAmplitude B C = C)
    (z p : ℝ) (k : ℤ) :
    hagelInvariant ω A B C z p (shiftedStroboscopicTime ω φ k) =
      (A + modAmplitude B C) * p ^ 2 + ω ^ 2 * (A - modAmplitude B C) * z ^ 2 +
        (2 / 3 : ℝ) * (A + modAmplitude B C) ^ (-(3 / 2 : ℝ)) * z ^ 3 := by
  have hαpos : 0 < quadEnvelope ω A B C (shiftedStroboscopicTime ω φ k) := by
    rwa [quadEnvelope_shiftedStroboscopicTime hω hcos hsin k]
  rw [hagelInvariant_apply,
    mul_assoc ((2 / 3 : ℝ)) (quadEnvelope ω A B C (shiftedStroboscopicTime ω φ k)),
    quadEnvelope_mul_quadCoupling hαpos, quadEnvelope_shiftedStroboscopicTime hω hcos hsin k,
    deriv_quadEnvelope_shiftedStroboscopicTime hω hcos hsin k,
    deriv_deriv_quadEnvelope_shiftedStroboscopicTime hω hcos hsin k]
  ring

/-! ### 4. Stroboscopic Potential Cubic, Initial Integral, and `C ≠ 0` Phase Discrepancy -/

/-- Effective stroboscopic potential cubic `V(z) = ω^2 (A - R) z^2 + (2/3) (A + R)^(-3/2) z^3`. -/
noncomputable def stroboscopicCubic (ω A R z : ℝ) : ℝ :=
  ω ^ 2 * (A - R) * z ^ 2 + (2 / 3 : ℝ) * (A + R) ^ (-(3 / 2 : ℝ)) * z ^ 3

theorem stroboscopicCubic_def (ω A R : ℝ) : stroboscopicCubic ω A R =
    fun z ↦ ω ^ 2 * (A - R) * z ^ 2 + (2 / 3 : ℝ) * (A + R) ^ (-(3 / 2 : ℝ)) * z ^ 3 := rfl

@[simp, grind =] theorem stroboscopicCubic_apply (ω A R z : ℝ) : stroboscopicCubic ω A R z =
    ω ^ 2 * (A - R) * z ^ 2 + (2 / 3 : ℝ) * (A + R) ^ (-(3 / 2 : ℝ)) * z ^ 3 := rfl

theorem stroboscopicCubic_zero (ω A R : ℝ) : stroboscopicCubic ω A R 0 = 0 := by
  simp [stroboscopicCubic_apply]

/-- Scaling relation `V(√(A + R) u) = ω^2 (A^2 - R^2) u^2 + (2/3) u^3` for `0 < A + R`. -/
theorem stroboscopicCubic_sqrt_mul {ω A R : ℝ} (hAR : 0 < A + R) (u : ℝ) :
    stroboscopicCubic ω A R (Real.sqrt (A + R) * u) =
      ω ^ 2 * (A ^ 2 - R ^ 2) * u ^ 2 + (2 / 3 : ℝ) * u ^ 3 := by
  have hcube : (A + R) ^ (-(3 / 2 : ℝ)) * Real.sqrt (A + R) ^ 3 = 1 := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast ((A + R) ^ (1 / 2 : ℝ)) 3, ← Real.rpow_mul hAR.le,
      ← Real.rpow_add hAR]
    norm_num
  rw [stroboscopicCubic_apply]
  linear_combination ω ^ 2 * (A - R) * u ^ 2 * Real.sq_sqrt hAR.le +
    (2 / 3 : ℝ) * u ^ 3 * hcube

/-- Continuous-time bridge between `hagelInvariant` and `stroboscopicCubic` when `R < A`. -/
theorem hagelInvariant_eq_sq_add_stroboscopicCubic {ω A B C : ℝ} (hA : modAmplitude B C < A)
    (z p t : ℝ) :
    hagelInvariant ω A B C z p t =
      (Real.sqrt (quadEnvelope ω A B C t) * p -
          deriv (quadEnvelope ω A B C) t / (2 * Real.sqrt (quadEnvelope ω A B C t)) * z) ^ 2 +
        stroboscopicCubic ω A (modAmplitude B C)
          (Real.sqrt (A + modAmplitude B C) / Real.sqrt (quadEnvelope ω A B C t) * z) := by
  have hAR : 0 < A + modAmplitude B C := by linarith [modAmplitude_nonneg B C]
  rw [show Real.sqrt (A + modAmplitude B C) / Real.sqrt (quadEnvelope ω A B C t) * z =
      Real.sqrt (A + modAmplitude B C) * (z / Real.sqrt (quadEnvelope ω A B C t)) by ring,
    stroboscopicCubic_sqrt_mul hAR, sq_modAmplitude, hagelInvariant_eq_sq_add_cubic hA]
  ring

/-- Global continuous-time potential bound `stroboscopicCubic ≤ hagelInvariant` when `R < A`. -/
theorem stroboscopicCubic_scaled_le_hagelInvariant {ω A B C : ℝ} (hA : modAmplitude B C < A)
    (z p t : ℝ) :
    stroboscopicCubic ω A (modAmplitude B C)
        (Real.sqrt (A + modAmplitude B C) / Real.sqrt (quadEnvelope ω A B C t) * z) ≤
      hagelInvariant ω A B C z p t := by
  rw [hagelInvariant_eq_sq_add_stroboscopicCubic hA]
  linarith [sq_nonneg (Real.sqrt (quadEnvelope ω A B C t) * p -
    deriv (quadEnvelope ω A B C) t / (2 * Real.sqrt (quadEnvelope ω A B C t)) * z)]

/-- Exact value of `hagelInvariant` at `t = 0` with `p = 0` whenever `0 < A + B`. -/
theorem hagelInvariant_zero_time {ω A B C : ℝ} (hAB : 0 < A + B) (z₀ : ℝ) :
    hagelInvariant ω A B C z₀ 0 0 =
      ω ^ 2 * (A - B) * z₀ ^ 2 + (2 / 3 : ℝ) * (A + B) ^ (-(3 / 2 : ℝ)) * z₀ ^ 3 := by
  have hα0 : quadEnvelope ω A B C 0 = A + B := by simp [quadEnvelope_apply]
  have hdd0 : deriv (deriv (quadEnvelope ω A B C)) 0 = -4 * ω ^ 2 * B := by
    simp [deriv_deriv_quadEnvelope]
  rw [hagelInvariant_apply, mul_assoc ((2 / 3 : ℝ)) (quadEnvelope ω A B C 0),
    quadEnvelope_mul_quadCoupling (hα0.symm ▸ hAB), hα0, hdd0]
  ring

/-- When `C = 0`, `0 ≤ B`, and `0 < A + B`, `I(z_0, 0, 0) = stroboscopicCubic ω A R z_0`. -/
theorem hagelInvariant_zero_eq_stroboscopicCubic {ω A B : ℝ}
    (hB : 0 ≤ B) (hAB : 0 < A + B) (z₀ : ℝ) :
    hagelInvariant ω A B 0 z₀ 0 0 = stroboscopicCubic ω A (modAmplitude B 0) z₀ := by
  rw [hagelInvariant_zero_time hAB, modAmplitude_zero_right_of_nonneg hB, stroboscopicCubic_apply]

/-- At the phase-aligned peak `t_0 = shiftedStroboscopicTime ω φ 0` with `p = 0`,
`hagelInvariant` equals `stroboscopicCubic ω A (modAmplitude B C) z_0` for arbitrary `(B, C)`. -/
theorem hagelInvariant_shiftedZero_eq_stroboscopicCubic {ω A B C φ : ℝ}
    (hω : ω ≠ 0) (hAR : 0 < A + modAmplitude B C)
    (hcos : Real.cos φ * modAmplitude B C = B) (hsin : Real.sin φ * modAmplitude B C = C)
    (z₀ : ℝ) :
    hagelInvariant ω A B C z₀ 0 (shiftedStroboscopicTime ω φ 0) =
      stroboscopicCubic ω A (modAmplitude B C) z₀ := by
  rw [hagelInvariant_at_shiftedStroboscopicTime hω hAR hcos hsin z₀ 0 0, stroboscopicCubic_apply]
  ring

/-- Phase-mismatch inequality when `C ≠ 0`: for `ω ≠ 0`, `R < A`, `C ≠ 0`, and `0 < z_0`,
`stroboscopicCubic ω A R z_0 < hagelInvariant ω A B C z_0 0 0`. -/
theorem stroboscopicCubic_lt_hagelInvariant_zero_of_C_ne_zero {ω A B C z₀ : ℝ}
    (hω : ω ≠ 0) (hA : modAmplitude B C < A) (hC : C ≠ 0) (hz₀ : 0 < z₀) :
    stroboscopicCubic ω A (modAmplitude B C) z₀ < hagelInvariant ω A B C z₀ 0 0 := by
  set R := modAmplitude B C
  have hR_nonneg : 0 ≤ R := modAmplitude_nonneg B C
  have hB_lt_R : B < R := by
    have hlt_sq : B ^ 2 < R ^ 2 := by rw [sq_modAmplitude]; linarith [sq_pos_of_ne_zero hC]
    nlinarith
  have hAB_pos : 0 < A + B := by
    have hle_sq : B ^ 2 ≤ R ^ 2 := by rw [sq_modAmplitude]; nlinarith [sq_nonneg C]
    linarith [(abs_le_of_sq_le_sq' hle_sq hR_nonneg).1]
  have hrpow_lt := Real.rpow_lt_rpow_of_neg hAB_pos (by linarith : A + B < A + R)
    (by norm_num : -(3 / 2 : ℝ) < 0)
  have hquad := mul_pos (mul_pos (sq_pos_of_ne_zero hω) (sq_pos_of_pos hz₀)) (sub_pos.mpr hB_lt_R)
  have hcub : (2 / 3 : ℝ) * (A + R) ^ (-(3 / 2 : ℝ)) * z₀ ^ 3 <
      (2 / 3 : ℝ) * (A + B) ^ (-(3 / 2 : ℝ)) * z₀ ^ 3 := by nlinarith [pow_pos hz₀ 3]
  rw [hagelInvariant_zero_time hAB_pos, stroboscopicCubic_apply]; linarith

/-- Concrete non-equality witness at `(ω, A, B, C, z_0) = (7/5, 13/10, 0, 9/10, 1)` showing that
for `C ≠ 0`, `hagelInvariant ω A B C z_0 0 0` does not equal `stroboscopicCubic` with `R`. -/
theorem hagelInvariant_zero_ne_stroboscopicCubic_of_C_ne_zero :
    hagelInvariant (7 / 5) (13 / 10) 0 (9 / 10) 1 0 0 ≠
      stroboscopicCubic (7 / 5) (13 / 10) (modAmplitude 0 (9 / 10)) 1 := by
  have hmod : modAmplitude 0 (9 / 10) < 13 / 10 := by
    rw [modAmplitude_apply, show (0 : ℝ) ^ 2 + (9 / 10 : ℝ) ^ 2 = (9 / 10 : ℝ) ^ 2 by norm_num,
      Real.sqrt_sq (by norm_num)]
    norm_num
  exact (stroboscopicCubic_lt_hagelInvariant_zero_of_C_ne_zero
    (by norm_num) hmod (by norm_num) (by norm_num)).ne'

/-! ### 5. Critical Integral, Critical Amplitude, Discriminant, and Trapping Well -/

/-- Critical invariant level `I_{0,crit} = (1/3) ω^6 (A^2 - R^2)^3`. -/
noncomputable def criticalIntegral (ω A R : ℝ) : ℝ := (1 / 3 : ℝ) * ω ^ 6 * (A ^ 2 - R ^ 2) ^ 3

theorem criticalIntegral_def (ω A : ℝ) :
    criticalIntegral ω A = fun R ↦ (1 / 3 : ℝ) * ω ^ 6 * (A ^ 2 - R ^ 2) ^ 3 := rfl

@[simp, grind =] theorem criticalIntegral_apply (ω A R : ℝ) :
    criticalIntegral ω A R = (1 / 3 : ℝ) * ω ^ 6 * (A ^ 2 - R ^ 2) ^ 3 := rfl

/-- Positive critical initial amplitude `z_{crit}(ω) = (ω^2 / 2) (A - R) (A + R)^(3/2)`. -/
noncomputable def criticalAmplitude (ω A R : ℝ) : ℝ := ω ^ 2 / 2 * (A - R) * (A + R) ^ (3 / 2 : ℝ)

theorem criticalAmplitude_def (ω A : ℝ) :
    criticalAmplitude ω A = fun R ↦ ω ^ 2 / 2 * (A - R) * (A + R) ^ (3 / 2 : ℝ) := rfl

@[simp, grind =] theorem criticalAmplitude_apply (ω A R : ℝ) :
    criticalAmplitude ω A R = ω ^ 2 / 2 * (A - R) * (A + R) ^ (3 / 2 : ℝ) := rfl

/-- Negative saddle root `z_{min}(ω) = -2 z_{crit}(ω) = -ω^2 (A - R) (A + R)^(3/2)`. -/
noncomputable def saddleAmplitude (ω A R : ℝ) : ℝ := -2 * criticalAmplitude ω A R

theorem saddleAmplitude_def (ω A : ℝ) :
    saddleAmplitude ω A = fun R ↦ -2 * criticalAmplitude ω A R := rfl

@[simp, grind =] theorem saddleAmplitude_apply (ω A R : ℝ) :
    saddleAmplitude ω A R = -2 * criticalAmplitude ω A R := rfl

/-- Expanded formula `saddleAmplitude ω A R = -ω^2 (A - R) (A + R)^(3/2)`. -/
theorem saddleAmplitude_eq (ω A R : ℝ) :
    saddleAmplitude ω A R = -ω ^ 2 * (A - R) * (A + R) ^ (3 / 2 : ℝ) := by
  rw [saddleAmplitude_apply, criticalAmplitude_apply]; ring

/-- Square of `criticalAmplitude` as a polynomial in `(ω, A, R)` when `0 ≤ A + R`. -/
theorem sq_criticalAmplitude {ω A R : ℝ} (hAR : 0 ≤ A + R) :
    criticalAmplitude ω A R ^ 2 = (ω ^ 2 / 2 * (A - R)) ^ 2 * (A + R) ^ 3 := by
  rw [criticalAmplitude_apply, mul_pow, ← Real.rpow_natCast ((A + R) ^ (3 / 2 : ℝ)) 2,
    ← Real.rpow_mul hAR]
  norm_num

/-- Strict positivity of `criticalIntegral ω A R` for `0 < ω`, `0 ≤ R`, and `R < A`. -/
theorem criticalIntegral_pos {ω A R : ℝ} (hω : 0 < ω) (hR : 0 ≤ R) (hRA : R < A) :
    0 < criticalIntegral ω A R := by
  rw [criticalIntegral_apply]
  have hdiff : 0 < A ^ 2 - R ^ 2 := by nlinarith
  positivity

/-- Strict positivity of `criticalAmplitude ω A R` for `0 < ω`, `0 ≤ R`, and `R < A`. -/
theorem criticalAmplitude_pos {ω A R : ℝ} (hω : 0 < ω) (hR : 0 ≤ R) (hRA : R < A) :
    0 < criticalAmplitude ω A R := by
  rw [criticalAmplitude_apply]
  have hsub : 0 < A - R := by linarith
  have hrpow : 0 < (A + R) ^ (3 / 2 : ℝ) := Real.rpow_pos_of_pos (by linarith) _
  positivity

/-- Strict negativity of `saddleAmplitude ω A R` for `0 < ω`, `0 ≤ R`, and `R < A`. -/
theorem saddleAmplitude_neg {ω A R : ℝ} (hω : 0 < ω) (hR : 0 ≤ R) (hRA : R < A) :
    saddleAmplitude ω A R < 0 := by
  rw [saddleAmplitude_apply]; linarith [criticalAmplitude_pos hω hR hRA]

/-- Strict ordering `saddleAmplitude ω A R < criticalAmplitude ω A R` for `0 < ω`, `0 ≤ R`,
`R < A`. -/
theorem saddleAmplitude_lt_criticalAmplitude {ω A R : ℝ}
    (hω : 0 < ω) (hR : 0 ≤ R) (hRA : R < A) :
    saddleAmplitude ω A R < criticalAmplitude ω A R := by
  linarith [saddleAmplitude_neg hω hR hRA, criticalAmplitude_pos hω hR hRA]

/-- Repaired middle step of the critical-integral derivation with exponent `-2` on the cubic
coefficient `(2/3)(A + R)^(-3/2)`. -/
theorem criticalIntegral_eq_corrected_middle {ω A R : ℝ} (hR : 0 ≤ R) (hRA : R < A) :
    (4 / 27 : ℝ) * (ω ^ 2 * (A - R)) ^ 3 *
        ((2 / 3 : ℝ) * (A + R) ^ (-(3 / 2 : ℝ))) ^ (-2 : ℤ) = criticalIntegral ω A R := by
  have hAR : 0 < A + R := by linarith
  have hr2 : ((A + R) ^ (-(3 / 2 : ℝ))) ^ (2 : ℕ) = ((A + R) ^ 3)⁻¹ := by
    rw [← Real.rpow_natCast ((A + R) ^ (-(3 / 2 : ℝ))) 2, ← Real.rpow_mul hAR.le,
      show -(3 / 2 : ℝ) * (2 : ℕ) = -(3 : ℝ) by norm_num, Real.rpow_neg hAR.le]
    norm_cast
  have hzpow : ((2 / 3 : ℝ) * (A + R) ^ (-(3 / 2 : ℝ))) ^ (-2 : ℤ) = (9 / 4 : ℝ) * (A + R) ^ 3 := by
    rw [zpow_neg, zpow_ofNat, mul_pow, hr2]; field_simp [hAR.ne']; ring
  rw [hzpow, criticalIntegral_apply]; ring

/-- Concrete witness at `(ω, A, R) = (1, 13/10, 9/10)` showing that with exponent `+2` instead of
`-2`, `(4/27) [ω^2(A - R)]^3 ((2/3)(A + R)^(-3/2))^2 ≠ criticalIntegral ω A R`. -/
theorem middle_expr_3_3_ne_criticalIntegral :
    (4 / 27 : ℝ) * ((1 : ℝ) ^ 2 * ((13 / 10 : ℝ) - 9 / 10)) ^ 3 *
        ((2 / 3 : ℝ) * ((13 / 10 : ℝ) + 9 / 10) ^ (-(3 / 2 : ℝ))) ^ 2 ≠
      criticalIntegral 1 (13 / 10) (9 / 10) := by
  have hr2 : ((11 / 5 : ℝ) ^ (-(3 / 2 : ℝ))) ^ (2 : ℕ) = (5 / 11 : ℝ) ^ 3 := by
    rw [← Real.rpow_natCast ((11 / 5 : ℝ) ^ (-(3 / 2 : ℝ))) 2,
      ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 11 / 5),
      show -(3 / 2 : ℝ) * (2 : ℕ) = -(3 : ℝ) by norm_num,
      Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 11 / 5)]
    norm_num
  rw [show (13 / 10 : ℝ) + 9 / 10 = 11 / 5 by norm_num, mul_pow (2 / 3 : ℝ), hr2,
    criticalIntegral_apply]
  norm_num

/-- Exact polynomial factorization of `stroboscopicCubic ω A R z - criticalIntegral ω A R` as
`(2/3)(A + R)^(-3/2) (z - z_{min})^2 (z - z_{crit})` for `0 < A + R`. -/
theorem stroboscopicCubic_sub_criticalIntegral {ω A R : ℝ} (hAR : 0 < A + R) (z : ℝ) :
    stroboscopicCubic ω A R z - criticalIntegral ω A R =
      (2 / 3 : ℝ) * (A + R) ^ (-(3 / 2 : ℝ)) * (z - saddleAmplitude ω A R) ^ 2 *
        (z - criticalAmplitude ω A R) := by
  set κ := (A + R) ^ (3 / 2 : ℝ)
  have hκ_inv : (A + R) ^ (-(3 / 2 : ℝ)) * κ = 1 := by
    dsimp [κ]; rw [← Real.rpow_add hAR]; norm_num
  have hκ_sq : κ ^ 2 = (A + R) ^ 3 := by
    dsimp [κ]; rw [← Real.rpow_natCast ((A + R) ^ (3 / 2 : ℝ)) 2, ← Real.rpow_mul hAR.le]; norm_num
  rw [stroboscopicCubic_apply, criticalIntegral_apply, saddleAmplitude_apply,
    criticalAmplitude_apply]
  change ω ^ 2 * (A - R) * z ^ 2 + (2 / 3 : ℝ) * (A + R) ^ (-(3 / 2 : ℝ)) * z ^ 3 -
      (1 / 3 : ℝ) * ω ^ 6 * (A ^ 2 - R ^ 2) ^ 3 =
    (2 / 3 : ℝ) * (A + R) ^ (-(3 / 2 : ℝ)) * (z - -2 * (ω ^ 2 / 2 * (A - R) * κ)) ^ 2 *
      (z - ω ^ 2 / 2 * (A - R) * κ)
  linear_combination
    (-ω ^ 2 * (A - R) * z ^ 2 + (1 / 3 : ℝ) * ω ^ 6 * (A - R) ^ 3 * κ ^ 2) * hκ_inv +
      (1 / 3 : ℝ) * ω ^ 6 * (A - R) ^ 3 * hκ_sq

/-- Zero-level factorization `V(z) = (2/3)(A + R)^(-3/2) z^2 (z - (3/2) z_{min})`. -/
theorem stroboscopicCubic_eq_mul_sq {ω A R : ℝ} (hAR : 0 < A + R) (z : ℝ) :
    stroboscopicCubic ω A R z =
      (2 / 3 : ℝ) * (A + R) ^ (-(3 / 2 : ℝ)) * z ^ 2 *
        (z - (3 / 2 : ℝ) * saddleAmplitude ω A R) := by
  have hκ_inv : (A + R) ^ (-(3 / 2 : ℝ)) * (A + R) ^ (3 / 2 : ℝ) = 1 := by
    rw [← Real.rpow_add hAR]; norm_num
  rw [stroboscopicCubic_apply, saddleAmplitude_eq]
  linear_combination -ω ^ 2 * (A - R) * z ^ 2 * hκ_inv

/-- Evaluation `V(z_{min}) = I_{0,crit}` at the negative saddle root. -/
theorem stroboscopicCubic_saddleAmplitude {ω A R : ℝ} (hAR : 0 < A + R) :
    stroboscopicCubic ω A R (saddleAmplitude ω A R) = criticalIntegral ω A R := by
  have hfac := stroboscopicCubic_sub_criticalIntegral (ω := ω) hAR (saddleAmplitude ω A R)
  linarith [show (saddleAmplitude ω A R - saddleAmplitude ω A R) ^ 2 = 0 by ring]

/-- Evaluation `V(z_{crit}) = I_{0,crit}` at the positive critical amplitude. -/
theorem stroboscopicCubic_criticalAmplitude {ω A R : ℝ} (hAR : 0 < A + R) :
    stroboscopicCubic ω A R (criticalAmplitude ω A R) = criticalIntegral ω A R := by
  have hfac := stroboscopicCubic_sub_criticalIntegral (ω := ω) hAR (criticalAmplitude ω A R)
  rw [sub_self, mul_zero] at hfac; linarith

/-- Explicit `HasDerivAt` formula for `stroboscopicCubic ω A R`. -/
theorem hasDerivAt_stroboscopicCubic (ω A R z : ℝ) :
    HasDerivAt (stroboscopicCubic ω A R)
      (2 * ω ^ 2 * (A - R) * z + 2 * (A + R) ^ (-(3 / 2 : ℝ)) * z ^ 2) z := by
  rw [stroboscopicCubic_def]
  convert ((hasDerivAt_pow 2 z).const_mul (ω ^ 2 * (A - R))).fun_add
    ((hasDerivAt_pow 3 z).const_mul ((2 / 3 : ℝ) * (A + R) ^ (-(3 / 2 : ℝ)))) using 1
  ring

/-- Factored derivative `V'(z) = 2 (A + R)^(-3/2) z (z - z_{min})` for `0 < A + R`. -/
theorem deriv_stroboscopicCubic {ω A R : ℝ} (hAR : 0 < A + R) (z : ℝ) :
    deriv (stroboscopicCubic ω A R) z =
      2 * (A + R) ^ (-(3 / 2 : ℝ)) * z * (z - saddleAmplitude ω A R) := by
  rw [(hasDerivAt_stroboscopicCubic ω A R z).deriv, saddleAmplitude_eq]
  have hκ_inv : (A + R) ^ (-(3 / 2 : ℝ)) * (A + R) ^ (3 / 2 : ℝ) = 1 := by
    rw [← Real.rpow_add hAR]; norm_num
  linear_combination -2 * ω ^ 2 * (A - R) * z * hκ_inv

/-- Critical points of `stroboscopicCubic ω A R` for `0 < A + R`: `V'(z) = 0` iff `z = 0` or
`z = saddleAmplitude ω A R`. -/
theorem deriv_stroboscopicCubic_eq_zero_iff {ω A R z : ℝ} (hAR : 0 < A + R) :
    deriv (stroboscopicCubic ω A R) z = 0 ↔ z = 0 ∨ z = saddleAmplitude ω A R := by
  rw [deriv_stroboscopicCubic hAR, mul_assoc,
    mul_eq_zero_iff_left (mul_ne_zero two_ne_zero (Real.rpow_pos_of_pos hAR _).ne'),
    mul_eq_zero, sub_eq_zero]

/-- Classical cubic discriminant `Δ = -4 b^3 d - 27 a^2 d^2` of
`stroboscopicCubic ω A R z - I_0`. -/
noncomputable def stroboscopicCubicDiscriminant (ω A R I₀ : ℝ) : ℝ :=
  4 * (ω ^ 2 * (A - R)) ^ 3 * I₀ - 27 * ((2 / 3 : ℝ) * (A + R) ^ (-(3 / 2 : ℝ))) ^ 2 * I₀ ^ 2

theorem stroboscopicCubicDiscriminant_def (ω A R : ℝ) :
    stroboscopicCubicDiscriminant ω A R = fun I₀ ↦
      4 * (ω ^ 2 * (A - R)) ^ 3 * I₀ -
        27 * ((2 / 3 : ℝ) * (A + R) ^ (-(3 / 2 : ℝ))) ^ 2 * I₀ ^ 2 := rfl

@[simp, grind =] theorem stroboscopicCubicDiscriminant_apply (ω A R I₀ : ℝ) :
    stroboscopicCubicDiscriminant ω A R I₀ =
      4 * (ω ^ 2 * (A - R)) ^ 3 * I₀ -
        27 * ((2 / 3 : ℝ) * (A + R) ^ (-(3 / 2 : ℝ))) ^ 2 * I₀ ^ 2 := rfl

/-- Repeated real-root characterization for `P(z) = stroboscopicCubic ω A R z - I_0`: for
`0 < A + R`, `P` has a repeated real root iff `I_0 = 0` or `I_0 = criticalIntegral ω A R`. -/
theorem stroboscopicCubic_has_repeated_root_iff {ω A R I₀ : ℝ} (hAR : 0 < A + R) :
    (∃ z : ℝ, stroboscopicCubic ω A R z - I₀ = 0 ∧
        deriv (fun w ↦ stroboscopicCubic ω A R w - I₀) z = 0) ↔
      I₀ = 0 ∨ I₀ = criticalIntegral ω A R := by
  have hderiv : ∀ z, deriv (fun w ↦ stroboscopicCubic ω A R w - I₀) z =
      deriv (stroboscopicCubic ω A R) z := fun z ↦
    ((hasDerivAt_stroboscopicCubic ω A R z).sub_const I₀).deriv.trans
      (hasDerivAt_stroboscopicCubic ω A R z).deriv.symm
  simp_rw [hderiv, deriv_stroboscopicCubic_eq_zero_iff hAR, sub_eq_zero]
  exact ⟨fun ⟨_, hzI, h⟩ ↦ h.imp (fun h0 ↦ by rw [← hzI, h0, stroboscopicCubic_zero])
      (fun hs ↦ by rw [← hzI, hs, stroboscopicCubic_saddleAmplitude hAR]),
    fun h ↦ h.elim (fun h0 ↦ ⟨0, h0 ▸ stroboscopicCubic_zero ω A R, Or.inl rfl⟩)
      (fun hc ↦ ⟨_, hc ▸ stroboscopicCubic_saddleAmplitude hAR, Or.inr rfl⟩)⟩

/-- Vanishing of `stroboscopicCubicDiscriminant ω A R I_0` iff `I_0 = 0` or
`I_0 = criticalIntegral ω A R` whenever `0 ≤ R` and `R < A`. -/
theorem stroboscopicCubicDiscriminant_eq_zero_iff {ω A R I₀ : ℝ} (hR : 0 ≤ R) (hRA : R < A) :
    stroboscopicCubicDiscriminant ω A R I₀ = 0 ↔ I₀ = 0 ∨ I₀ = criticalIntegral ω A R := by
  have hAR : 0 < A + R := by linarith
  set a := (2 / 3 : ℝ) * (A + R) ^ (-(3 / 2 : ℝ))
  have ha_ne : a ≠ 0 := mul_ne_zero (by norm_num) (Real.rpow_pos_of_pos hAR _).ne'
  have hcrit : 4 * (ω ^ 2 * (A - R)) ^ 3 = 27 * a ^ 2 * criticalIntegral ω A R := by
    rw [← criticalIntegral_eq_corrected_middle hR hRA]; dsimp [a]; rw [zpow_neg]; field_simp [ha_ne]
  rw [stroboscopicCubicDiscriminant_apply]
  change 4 * (ω ^ 2 * (A - R)) ^ 3 * I₀ - 27 * a ^ 2 * I₀ ^ 2 = 0 ↔ _
  rw [hcrit, show 27 * a ^ 2 * criticalIntegral ω A R * I₀ - 27 * a ^ 2 * I₀ ^ 2 =
      -27 * a ^ 2 * (I₀ * (I₀ - criticalIntegral ω A R)) by ring,
    mul_eq_zero_iff_left (mul_ne_zero (by norm_num) (pow_ne_zero 2 ha_ne)), mul_eq_zero,
    sub_eq_zero]

/-- Roots of `stroboscopicCubic ω A R z_0 = criticalIntegral ω A R` for `0 < A + R`. -/
theorem stroboscopicCubic_eq_criticalIntegral_iff {ω A R z₀ : ℝ} (hAR : 0 < A + R) :
    stroboscopicCubic ω A R z₀ = criticalIntegral ω A R ↔
      z₀ = criticalAmplitude ω A R ∨ z₀ = saddleAmplitude ω A R := by
  rw [← sub_eq_zero, stroboscopicCubic_sub_criticalIntegral hAR,
    mul_assoc ((2 / 3 : ℝ) * (A + R) ^ (-(3 / 2 : ℝ))),
    mul_eq_zero_iff_left (mul_ne_zero (by norm_num) (Real.rpow_pos_of_pos hAR _).ne'),
    mul_eq_zero, sq_eq_zero_iff, sub_eq_zero, sub_eq_zero, or_comm]

/-- Unique positive root `criticalAmplitude ω A R` of `V(z_0) = criticalIntegral ω A R`. -/
theorem stroboscopicCubic_eq_criticalIntegral_iff_of_pos {ω A R z₀ : ℝ}
    (hω : 0 < ω) (hR : 0 ≤ R) (hRA : R < A) :
    (0 < z₀ ∧ stroboscopicCubic ω A R z₀ = criticalIntegral ω A R) ↔
      z₀ = criticalAmplitude ω A R := by
  rw [stroboscopicCubic_eq_criticalIntegral_iff (by linarith)]
  refine ⟨?_, fun h ↦ ⟨h ▸ criticalAmplitude_pos hω hR hRA, Or.inl h⟩⟩
  rintro ⟨hz₀, rfl | rfl⟩; · rfl
  exfalso; linarith [saddleAmplitude_neg hω hR hRA]

/-- Strict subcritical characterization `V(z) < I_{0,crit} ↔ z < z_{crit} ∧ z ≠ z_{min}`. -/
theorem stroboscopicCubic_lt_criticalIntegral_iff {ω A R z : ℝ} (hAR : 0 < A + R) :
    stroboscopicCubic ω A R z < criticalIntegral ω A R ↔
      z < criticalAmplitude ω A R ∧ z ≠ saddleAmplitude ω A R := by
  rw [← sub_lt_zero, stroboscopicCubic_sub_criticalIntegral hAR]
  have hc : 0 < (2 / 3 : ℝ) * (A + R) ^ (-(3 / 2 : ℝ)) := by
    positivity [Real.rpow_pos_of_pos hAR (-(3 / 2 : ℝ))]
  constructor
  · intro hlt
    have hne : z ≠ saddleAmplitude ω A R := by rintro rfl; simp at hlt
    have hsq := mul_pos hc (sq_pos_of_ne_zero (sub_ne_zero.mpr hne))
    exact ⟨sub_lt_zero.mp (by nlinarith), hne⟩
  · rintro ⟨hz, hne⟩
    exact mul_neg_of_pos_of_neg (mul_pos hc (sq_pos_of_ne_zero (sub_ne_zero.mpr hne)))
      (sub_lt_zero.mpr hz)

/-- Non-strict subcritical characterization `V(z) ≤ I_{0,crit} ↔ z ≤ z_{crit}` for `0 < ω`,
`0 ≤ R`, `R < A`. -/
theorem stroboscopicCubic_le_criticalIntegral_iff {ω A R z : ℝ}
    (hω : 0 < ω) (hR : 0 ≤ R) (hRA : R < A) :
    stroboscopicCubic ω A R z ≤ criticalIntegral ω A R ↔ z ≤ criticalAmplitude ω A R := by
  have hAR : 0 < A + R := by linarith
  rw [← sub_nonpos, stroboscopicCubic_sub_criticalIntegral hAR]
  have hc : 0 < (2 / 3 : ℝ) * (A + R) ^ (-(3 / 2 : ℝ)) := by
    positivity [Real.rpow_pos_of_pos hAR (-(3 / 2 : ℝ))]
  refine ⟨fun hle ↦ ?_, fun hle ↦
    mul_nonpos_of_nonneg_of_nonpos (mul_nonneg hc.le (sq_nonneg _)) (sub_nonpos.mpr hle)⟩
  by_contra hgt; push Not at hgt
  have hs := (saddleAmplitude_lt_criticalAmplitude hω hR hRA).trans hgt
  linarith [mul_pos (mul_pos hc (sq_pos_of_pos (sub_pos.mpr hs))) (sub_pos.mpr hgt)]

/-- Supercritical characterization `I_{0,crit} < V(z) ↔ z_{crit} < z` for `0 < ω`, `0 ≤ R`,
`R < A`. -/
theorem criticalIntegral_lt_stroboscopicCubic_iff {ω A R z : ℝ}
    (hω : 0 < ω) (hR : 0 ≤ R) (hRA : R < A) :
    criticalIntegral ω A R < stroboscopicCubic ω A R z ↔ criticalAmplitude ω A R < z := by
  rw [← not_le, stroboscopicCubic_le_criticalIntegral_iff hω hR hRA, not_le]

/-- Inside `(saddleAmplitude ω A R, criticalAmplitude ω A R)`, `stroboscopicCubic ω A R` is
nonnegative and strictly below `criticalIntegral ω A R`. -/
theorem stroboscopicCubic_bounds_of_mem_Ioo {ω A R z₀ : ℝ}
    (hω : 0 < ω) (hR : 0 ≤ R) (hRA : R < A)
    (hz₀ : z₀ ∈ Set.Ioo (saddleAmplitude ω A R) (criticalAmplitude ω A R)) :
    0 ≤ stroboscopicCubic ω A R z₀ ∧ stroboscopicCubic ω A R z₀ < criticalIntegral ω A R := by
  have hAR : 0 < A + R := by linarith
  refine ⟨?_, (stroboscopicCubic_lt_criticalIntegral_iff hAR).mpr ⟨hz₀.2, hz₀.1.ne'⟩⟩
  rw [stroboscopicCubic_eq_mul_sq hAR]
  have hc : 0 ≤ (2 / 3 : ℝ) * (A + R) ^ (-(3 / 2 : ℝ)) * z₀ ^ 2 := by
    positivity [Real.rpow_pos_of_pos hAR (-(3 / 2 : ℝ))]
  exact mul_nonneg hc (by linarith [hz₀.1, saddleAmplitude_neg hω hR hRA])

/-- Intermediate-value trapping barrier on any preconnected set `S`: if `I_0 < I_{0,crit}`, a
continuous curve `z` on `S` satisfies `V(z t) ≤ I_0` on `S`, and `z_{min} ≤ z t_0` at some
`t_0 ∈ S`, then `z t ∈ (z_{min}, z_{crit})` for all `t ∈ S`. -/
theorem mem_Ioo_of_stroboscopicCubic_le_on {ω A R I₀ : ℝ} {z : ℝ → ℝ} {S : Set ℝ} {t₀ : ℝ}
    (hR : 0 ≤ R) (hRA : R < A) (hI₀ : I₀ < criticalIntegral ω A R)
    (hS : IsPreconnected S) (hz : ContinuousOn z S)
    (hle : ∀ t ∈ S, stroboscopicCubic ω A R (z t) ≤ I₀)
    (ht₀ : t₀ ∈ S) (hsad : saddleAmplitude ω A R ≤ z t₀) :
    ∀ t ∈ S, z t ∈ Set.Ioo (saddleAmplitude ω A R) (criticalAmplitude ω A R) := by
  have hpt : ∀ t ∈ S, z t < criticalAmplitude ω A R ∧ z t ≠ saddleAmplitude ω A R := fun t ht ↦
    (stroboscopicCubic_lt_criticalIntegral_iff (by linarith)).mp ((hle t ht).trans_lt hI₀)
  intro t ht; refine ⟨?_, (hpt t ht).1⟩
  by_contra hle_sad; push Not at hle_sad
  obtain ⟨s, hsS, hzs⟩ :=
    (hS.image z hz).Icc_subset ⟨t, ht, rfl⟩ ⟨t₀, ht₀, rfl⟩ ⟨hle_sad, hsad⟩
  exact (hpt s hsS).2 hzs

/-- Global intermediate-value barrier lemma on `ℝ` for continuous curves below `I_{0,crit}`. -/
theorem lt_and_lt_of_stroboscopicCubic_le {ω A R I₀ : ℝ} {z : ℝ → ℝ} {t₀ : ℝ}
    (hR : 0 ≤ R) (hRA : R < A) (hI₀ : I₀ < criticalIntegral ω A R) (hz : Continuous z)
    (hle : ∀ t, stroboscopicCubic ω A R (z t) ≤ I₀)
    (hsad : saddleAmplitude ω A R ≤ z t₀) (t : ℝ) :
    saddleAmplitude ω A R < z t ∧ z t < criticalAmplitude ω A R :=
  mem_Ioo_of_stroboscopicCubic_le_on hR hRA hI₀ isPreconnected_univ hz.continuousOn
    (fun s _ ↦ hle s) (Set.mem_univ t₀) hsad t (Set.mem_univ t)

private lemma continuous_stroboscopicCubic (ω A R : ℝ) : Continuous (stroboscopicCubic ω A R) := by
  rw [stroboscopicCubic_def]; fun_prop

/-- Strict monotonicity of `stroboscopicCubic ω A R` on `(-∞, saddleAmplitude ω A R]`. -/
theorem strictMonoOn_stroboscopicCubic_Iic {ω A R : ℝ}
    (hω : 0 < ω) (hR : 0 ≤ R) (hRA : R < A) :
    StrictMonoOn (stroboscopicCubic ω A R) (Set.Iic (saddleAmplitude ω A R)) := by
  have hAR : 0 < A + R := by linarith
  refine strictMonoOn_of_deriv_pos (convex_Iic _)
    (continuous_stroboscopicCubic ω A R).continuousOn fun z hz ↦ ?_
  rw [interior_Iic] at hz
  rw [deriv_stroboscopicCubic hAR]
  have hc : 0 < 2 * (A + R) ^ (-(3 / 2 : ℝ)) := by
    positivity [Real.rpow_pos_of_pos hAR (-(3 / 2 : ℝ))]
  simpa [mul_assoc] using
    mul_pos hc (mul_pos_of_neg_of_neg (hz.trans (saddleAmplitude_neg hω hR hRA)) (sub_neg.mpr hz))

/-- Strict antitone behavior of `stroboscopicCubic ω A R` on `[saddleAmplitude ω A R, 0]`. -/
theorem strictAntiOn_stroboscopicCubic_Icc {ω A R : ℝ} (hR : 0 ≤ R) (hRA : R < A) :
    StrictAntiOn (stroboscopicCubic ω A R) (Set.Icc (saddleAmplitude ω A R) 0) := by
  have hAR : 0 < A + R := by linarith
  refine strictAntiOn_of_deriv_neg (convex_Icc _ _)
    (continuous_stroboscopicCubic ω A R).continuousOn fun z hz ↦ ?_
  rw [interior_Icc] at hz; rw [deriv_stroboscopicCubic hAR]
  have hc : 0 < 2 * (A + R) ^ (-(3 / 2 : ℝ)) := by
    positivity [Real.rpow_pos_of_pos hAR (-(3 / 2 : ℝ))]
  simpa [mul_assoc] using mul_neg_of_pos_of_neg hc (mul_neg_of_neg_of_pos hz.2 (sub_pos.mpr hz.1))

/-- Strict monotonicity of `stroboscopicCubic ω A R` on `[0, ∞)`. -/
theorem strictMonoOn_stroboscopicCubic_Ici {ω A R : ℝ}
    (hω : 0 < ω) (hR : 0 ≤ R) (hRA : R < A) :
    StrictMonoOn (stroboscopicCubic ω A R) (Set.Ici 0) := by
  have hAR : 0 < A + R := by linarith
  refine strictMonoOn_of_deriv_pos (convex_Ici 0)
    (continuous_stroboscopicCubic ω A R).continuousOn fun z hz ↦ ?_
  rw [interior_Ici] at hz; rw [deriv_stroboscopicCubic hAR]
  have hc : 0 < 2 * (A + R) ^ (-(3 / 2 : ℝ)) := by
    positivity [Real.rpow_pos_of_pos hAR (-(3 / 2 : ℝ))]
  simpa [mul_assoc] using
    mul_pos hc (mul_pos hz (sub_pos.mpr ((saddleAmplitude_neg hω hR hRA).trans hz)))

/-- Supercritical opening of `{z | stroboscopicCubic ω A R z ≤ I_0}` as `(-∞, z_max]`. -/
theorem admissibleSet_eq_Iic_of_criticalIntegral_lt {ω A R I₀ : ℝ}
    (hω : 0 < ω) (hR : 0 ≤ R) (hRA : R < A) (hI₀ : criticalIntegral ω A R < I₀) :
    ∃ z_max > criticalAmplitude ω A R,
      stroboscopicCubic ω A R z_max = I₀ ∧
      {z : ℝ | stroboscopicCubic ω A R z ≤ I₀} = Set.Iic z_max ∧
      Set.Iic (saddleAmplitude ω A R) ⊆ {z : ℝ | stroboscopicCubic ω A R z ≤ I₀} ∧
      ¬ BddBelow {z : ℝ | stroboscopicCubic ω A R z ≤ I₀} := by
  have hAR : 0 < A + R := by linarith
  set a := (2 / 3 : ℝ) * (A + R) ^ (-(3 / 2 : ℝ))
  have ha_pos : 0 < a := by dsimp [a]; positivity [Real.rpow_pos_of_pos hAR (-(3 / 2 : ℝ))]
  let M := max (criticalAmplitude ω A R) (max 1 (I₀ / a))
  have h1_le_M : 1 ≤ M := (le_max_left 1 (I₀ / a)).trans (le_max_right _ _)
  have hM_ge : I₀ ≤ stroboscopicCubic ω A R M := by
    rw [stroboscopicCubic_apply]; change I₀ ≤ ω ^ 2 * (A - R) * M ^ 2 + a * M ^ 3
    have hq_nonneg : 0 ≤ ω ^ 2 * (A - R) * M ^ 2 :=
      mul_nonneg (mul_nonneg (sq_nonneg _) (by linarith)) (sq_nonneg _)
    have haM : I₀ ≤ a * M :=
      (div_le_iff₀' ha_pos).mp ((le_max_right 1 (I₀ / a)).trans (le_max_right _ _))
    have hM3 : M ≤ M ^ 3 := by
      have hM2 : 1 ≤ M ^ 2 := by nlinarith
      nlinarith
    linarith [mul_le_mul_of_nonneg_left hM3 ha_pos.le]
  have hc_val := stroboscopicCubic_criticalAmplitude (ω := ω) hAR
  obtain ⟨z_max, ⟨hz_ge, _⟩, hz_eq⟩ :=
    intermediate_value_Icc (le_max_left _ _) (continuous_stroboscopicCubic ω A R).continuousOn
      ⟨hc_val ▸ hI₀.le, hM_ge⟩
  have hz_gt : criticalAmplitude ω A R < z_max :=
    hz_ge.lt_of_ne fun heq ↦ hI₀.ne (by rw [← hc_val, heq, hz_eq])
  have hmono := strictMonoOn_stroboscopicCubic_Ici (ω := ω) hω hR hRA
  have hc_pos := criticalAmplitude_pos hω hR hRA
  have hset : {z : ℝ | stroboscopicCubic ω A R z ≤ I₀} = Set.Iic z_max := by
    ext z; simp only [Set.mem_ofPred_eq, Set.mem_Iic]
    refine ⟨fun hle ↦ ?_, fun hle ↦ ?_⟩
    · by_contra hgt; push Not at hgt
      linarith [hz_eq ▸ hmono (hc_pos.trans hz_gt).le (hc_pos.trans (hz_gt.trans hgt)).le hgt]
    · by_cases hzc : z ≤ criticalAmplitude ω A R
      · exact ((stroboscopicCubic_le_criticalIntegral_iff hω hR hRA).mpr hzc).trans hI₀.le
      · push Not at hzc
        exact hz_eq ▸ hmono.monotoneOn (hc_pos.trans hzc).le (hc_pos.trans hz_gt).le hle
  refine ⟨z_max, hz_gt, hz_eq, hset, ?_, ?_⟩
  · rw [hset]
    exact Set.Iic_subset_Iic.mpr
      ((saddleAmplitude_lt_criticalAmplitude hω hR hRA).le.trans hz_gt.le)
  · rw [hset]; rintro ⟨b, hb⟩
    have hb_mem : b - 1 ∈ Set.Iic z_max :=
      Set.mem_Iic.mpr (by linarith [hb (Set.mem_Iic.mpr le_rfl)])
    linarith [hb hb_mem]

/-- Subcritical compact trapping component `[z_left, z_right] ⊆ (z_{min}, z_{crit})` containing `0`
for `0 ≤ I_0 < criticalIntegral ω A R`. -/
theorem exists_compact_well_of_lt_criticalIntegral {ω A R I₀ : ℝ}
    (hω : 0 < ω) (hR : 0 ≤ R) (hRA : R < A)
    (hI₀_nonneg : 0 ≤ I₀) (hI₀_lt : I₀ < criticalIntegral ω A R) :
    ∃ z_left z_right : ℝ,
      saddleAmplitude ω A R < z_left ∧ z_left ≤ 0 ∧
      0 ≤ z_right ∧ z_right < criticalAmplitude ω A R ∧
      stroboscopicCubic ω A R z_left = I₀ ∧ stroboscopicCubic ω A R z_right = I₀ ∧
      connectedComponentIn {z : ℝ | stroboscopicCubic ω A R z ≤ I₀} 0 =
        Set.Icc z_left z_right ∧
      IsCompact (Set.Icc z_left z_right) ∧
      Set.Icc z_left z_right ⊆ Set.Ioo (saddleAmplitude ω A R) (criticalAmplitude ω A R) := by
  have hAR : 0 < A + R := by linarith
  have hs_neg := saddleAmplitude_neg hω hR hRA
  have hc_pos := criticalAmplitude_pos hω hR hRA
  have hs_val := stroboscopicCubic_saddleAmplitude (ω := ω) hAR
  have hc_val := stroboscopicCubic_criticalAmplitude (ω := ω) hAR
  obtain ⟨z_left, ⟨hzl_ge, hzl_le0⟩, hzl_eq⟩ :=
    intermediate_value_Icc' hs_neg.le (continuous_stroboscopicCubic ω A R).continuousOn
      ⟨(stroboscopicCubic_zero ω A R).symm ▸ hI₀_nonneg, hs_val ▸ hI₀_lt.le⟩
  have hzl_gt : saddleAmplitude ω A R < z_left :=
    hzl_ge.lt_of_ne fun heq ↦ hI₀_lt.ne (by rw [← hs_val, heq, hzl_eq])
  obtain ⟨z_right, ⟨hzr_ge0, hzr_le⟩, hzr_eq⟩ :=
    intermediate_value_Icc hc_pos.le (continuous_stroboscopicCubic ω A R).continuousOn
      ⟨(stroboscopicCubic_zero ω A R).symm ▸ hI₀_nonneg, hc_val ▸ hI₀_lt.le⟩
  have hzr_lt : z_right < criticalAmplitude ω A R :=
    hzr_le.lt_of_ne fun heq ↦ hI₀_lt.ne (by rw [← hc_val, ← heq, hzr_eq])
  have hanti := strictAntiOn_stroboscopicCubic_Icc (ω := ω) hR hRA
  have hmono := strictMonoOn_stroboscopicCubic_Ici (ω := ω) hω hR hRA
  have hIcc_sub_adm : Set.Icc z_left z_right ⊆ {z : ℝ | stroboscopicCubic ω A R z ≤ I₀} := by
    intro z ⟨hzl, hzr⟩; simp only [Set.mem_ofPred_eq]
    by_cases hz0 : z ≤ 0
    · exact hzl_eq ▸ hanti.antitoneOn ⟨hzl_gt.le, hzl_le0⟩ ⟨hzl_gt.le.trans hzl, hz0⟩ hzl
    · push Not at hz0; exact hzr_eq ▸ hmono.monotoneOn hz0.le hzr_ge0 hzr
  have hcomp_eq : connectedComponentIn {z : ℝ | stroboscopicCubic ω A R z ≤ I₀} 0 =
      Set.Icc z_left z_right := by
    refine Set.Subset.antisymm ?_
      (isPreconnected_Icc.subset_connectedComponentIn ⟨hzl_le0, hzr_ge0⟩ hIcc_sub_adm)
    intro z hz
    have h0_adm : (0 : ℝ) ∈ {w : ℝ | stroboscopicCubic ω A R w ≤ I₀} := by simp [hI₀_nonneg]
    have hz_in_Ioo : z ∈ Set.Ioo (saddleAmplitude ω A R) (criticalAmplitude ω A R) :=
      mem_Ioo_of_stroboscopicCubic_le_on hR hRA hI₀_lt isPreconnected_connectedComponentIn
        continuousOn_id (fun _ hw ↦ connectedComponentIn_subset _ _ hw)
        (mem_connectedComponentIn h0_adm) hs_neg.le z hz
    have hz_adm : stroboscopicCubic ω A R z ≤ I₀ := connectedComponentIn_subset _ _ hz
    refine ⟨?_, ?_⟩
    · by_contra hlt_l; push Not at hlt_l
      have hgt := hanti ⟨hz_in_Ioo.1.le, (hlt_l.trans_le hzl_le0).le⟩ ⟨hzl_gt.le, hzl_le0⟩ hlt_l
      linarith
    · by_contra hgt_r; push Not at hgt_r
      have hgt := hmono hzr_ge0 (hzr_ge0.trans hgt_r.le) hgt_r
      linarith
  exact ⟨z_left, z_right, hzl_gt, hzl_le0, hzr_ge0, hzr_lt, hzl_eq, hzr_eq, hcomp_eq,
    isCompact_Icc, fun z ⟨hl, hr⟩ ↦ ⟨hzl_gt.trans_le hl, hr.trans_lt hzr_lt⟩⟩

/-! ### 6. Concrete Parameter Benchmarks (`A = 1.3`, `B = 0.9`, `C = 0`) -/

/-- Resultant modulation amplitude `modAmplitude (9/10) 0 = 9/10` for the benchmark parameters. -/
theorem modAmplitude_benchmark : modAmplitude (9 / 10) 0 = 9 / 10 :=
  modAmplitude_zero_right_of_nonneg (by norm_num)

/-- Envelope positivity threshold `modAmplitude (9/10) 0 < 13/10` for `A = 1.3`, `B = 0.9`,
`C = 0`. -/
theorem modAmplitude_benchmark_lt : modAmplitude (9 / 10) 0 < 13 / 10 := by
  rw [modAmplitude_benchmark]; norm_num

/-- Explicit critical amplitude formula for `A = 13/10`, `R = 9/10`. -/
theorem criticalAmplitude_benchmark_eq (ω : ℝ) :
    criticalAmplitude ω (13 / 10) (9 / 10) =
      (1 / 2 : ℝ) * ω ^ 2 * (4 / 10 : ℝ) * (22 / 10 : ℝ) ^ (3 / 2 : ℝ) := by
  rw [criticalAmplitude_apply, show (13 / 10 : ℝ) - 9 / 10 = 4 / 10 by norm_num,
    show (13 / 10 : ℝ) + 9 / 10 = 22 / 10 by norm_num]
  ring

/-- Lower numerical bound `0.98 < z_{crit}(1.23)` for `A = 1.3`, `R = 0.9`, `ω = 1.23`. -/
theorem criticalAmplitude_benchmark_123_gt :
    (98 / 100 : ℝ) < criticalAmplitude (123 / 100) (13 / 10) (9 / 10) := by
  have hpos := criticalAmplitude_pos (ω := 123 / 100) (A := 13 / 10) (R := 9 / 10)
    (by norm_num) (by norm_num) (by norm_num)
  have hsq : (98 / 100 : ℝ) ^ 2 < criticalAmplitude (123 / 100) (13 / 10) (9 / 10) ^ 2 := by
    rw [sq_criticalAmplitude (by norm_num)]; norm_num
  nlinarith

/-- Upper numerical bound `z_{crit}(1.23) < 1` for `A = 1.3`, `R = 0.9`, `ω = 1.23`. -/
theorem criticalAmplitude_benchmark_123_lt :
    criticalAmplitude (123 / 100) (13 / 10) (9 / 10) < 1 := by
  have hpos := criticalAmplitude_pos (ω := 123 / 100) (A := 13 / 10) (R := 9 / 10)
    (by norm_num) (by norm_num) (by norm_num)
  have hsq : criticalAmplitude (123 / 100) (13 / 10) (9 / 10) ^ 2 < (1 : ℝ) ^ 2 := by
    rw [sq_criticalAmplitude (by norm_num)]; norm_num
  nlinarith

/-- Verification that `z_0 = 0.35 < z_{crit}(1.23)` for `A = 1.3`, `R = 0.9`. -/
theorem initial_035_lt_criticalAmplitude_benchmark_123 :
    (35 / 100 : ℝ) < criticalAmplitude (123 / 100) (13 / 10) (9 / 10) := by
  linarith [criticalAmplitude_benchmark_123_gt]

/-- Lower numerical bound `1.2 < z_{crit}(1.4)` for `A = 1.3`, `R = 0.9`, `ω = 1.4`. -/
theorem criticalAmplitude_benchmark_140_gt :
    (12 / 10 : ℝ) < criticalAmplitude (14 / 10) (13 / 10) (9 / 10) := by
  have hpos := criticalAmplitude_pos (ω := 14 / 10) (A := 13 / 10) (R := 9 / 10)
    (by norm_num) (by norm_num) (by norm_num)
  have hsq : (12 / 10 : ℝ) ^ 2 < criticalAmplitude (14 / 10) (13 / 10) (9 / 10) ^ 2 := by
    rw [sq_criticalAmplitude (by norm_num)]; norm_num
  nlinarith

/-- Upper numerical bound `z_{crit}(1.4) < 1.4` for `A = 1.3`, `R = 0.9`, `ω = 1.4`. -/
theorem criticalAmplitude_benchmark_140_lt :
    criticalAmplitude (14 / 10) (13 / 10) (9 / 10) < (14 / 10 : ℝ) := by
  have hpos := criticalAmplitude_pos (ω := 14 / 10) (A := 13 / 10) (R := 9 / 10)
    (by norm_num) (by norm_num) (by norm_num)
  have hsq : criticalAmplitude (14 / 10) (13 / 10) (9 / 10) ^ 2 < (14 / 10 : ℝ) ^ 2 := by
    rw [sq_criticalAmplitude (by norm_num)]; norm_num
  nlinarith

end Papers.arxiv_2510_24080
