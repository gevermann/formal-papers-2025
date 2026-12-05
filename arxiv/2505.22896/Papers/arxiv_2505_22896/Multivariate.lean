module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: R. D. George, C. Vignat, "Exploring
   Integration by Differentiation", arXiv:2505.22896, https://arxiv.org/abs/2505.22896. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Complex.Log
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.MeasureTheory.Constructions.HaarToSphere
public import Papers.arxiv_2505_22896.Basic

import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.ZPow
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import TauCeti.Analysis.Contour.WorkedExamples.HalfDisc.SineIntegral
import TauCeti.MeasureTheory.Integral.Exp.Decay
import TauCeti.MeasureTheory.Integral.RpowLaplace
import TauCeti.MeasureTheory.Measure.Lebesgue.VolumeOfBalls

/-!
# Multivariate Integration by Differentiation and Rotational Invariance

Formalizes Section 4 (Extension to the Multivariate Case) of R. D. George and C. Vignat,
"Exploring Integration by Differentiation" (`arXiv:2505.22896`,
`paper2.tex:387-473`):

1. **Tensorization (`paper2.tex:391-420`)**:
   - Bivariate operator `pseudoDiffOp₂` and `\eqref{bidimensional}` (`paper2.tex:396`).
   - `n`-dimensional coordinate iterated derivatives `coordIteratedDeriv`, `pseudoDiffOpPi`, the
     orthant evaluation (`paper2.tex:402`), arbitrary measurable `I : Set (Fin n → ℝ)` Laplace
     differentiation (`paper2.tex:414`), and the `u → 0` limit (`paper2.tex:419`).
2. **Rotational invariance (`paper2.tex:422-470`)**:
   - Scaling `∫ exp (-(u * ‖x‖)) = u ^ (-n) * ∫ exp (-‖y‖)` (`paper2.tex:434`), full-space
     evaluation `2 * π^(n/2) * Γ(n) / Γ(n/2)` (`paper2.tex:442-444`), and Prudnikov (3.3.2.1)
     radial reduction on closed balls (`paper2.tex:469`).
   - Radial integration by differentiation (`paper2.tex:448, 452`) and the radial sinc integral
     `I_n = lim_{r → ∞} ∫_{‖x‖ ≤ r} sin ‖x‖ / ‖x‖^n = π^(n/2 + 1) / Γ(n/2)` (`paper2.tex:455-465`)
     via both radial ball truncation and Laplace regularization.

## Main declarations

* `Papers.«arxiv-2505.22896».pseudoDiffOp₂`,
  `Papers.«arxiv-2505.22896».pseudoDiffOp₂_laplace_Ioi_Ioi`
* `Papers.«arxiv-2505.22896».coordIteratedDeriv`,
  `Papers.«arxiv-2505.22896».pseudoDiffOpPi`,
  `Papers.«arxiv-2505.22896».pseudoDiffOpPi_laplace_orthant`,
  `Papers.«arxiv-2505.22896».pseudoDiffOpPi_laplace_set`,
  `Papers.«arxiv-2505.22896».tendsto_pseudoDiffOpPi_laplace_set`,
  `Papers.«arxiv-2505.22896».neBot_nhdsWithin_pi_Ioo_zero`
* `Papers.«arxiv-2505.22896».integral_exp_neg_mul_norm_eq_zpow`,
  `Papers.«arxiv-2505.22896».integral_exp_neg_norm`,
  `Papers.«arxiv-2505.22896».integral_closedBall_radial_sq`
* `Papers.«arxiv-2505.22896».pseudoDiffOp_radial_laplace`,
  `Papers.«arxiv-2505.22896».tendsto_radial_laplace_nhdsGT_zero`
* `Papers.«arxiv-2505.22896».radialSincIntegral`,
  `Papers.«arxiv-2505.22896».tendsto_integral_closedBall_sin_div_norm_pow`,
  `Papers.«arxiv-2505.22896».radialSincIntegral_eq`,
  `Papers.«arxiv-2505.22896».integral_sin_div_norm_pow_mul_exp_neg_mul_norm`,
  `Papers.«arxiv-2505.22896».tendsto_integral_sin_div_norm_pow_mul_exp_neg_mul_norm`

## Source correspondence

* `paper2.tex` Section 4 (`L387-473`), `\label{bidimensional}` (`L395`).
-/

public section

namespace Papers.arxiv_2505_22896

open Filter MeasureTheory Set Topology
open scoped BigOperators ENNReal Nat

/-! ### Section 4.1: Tensorization -/

section Tensorization

private lemma iteratedDeriv_inv_eq (n : ℕ) {x : ℝ} (hx : x ≠ 0) :
    iteratedDeriv n (fun u : ℝ ↦ u⁻¹) x = (-1 : ℝ) ^ n * (n ! : ℝ) / x ^ (n + 1) := by
  induction n generalizing x with
  | zero => simp
  | succ n ih =>
    rw [iteratedDeriv_succ]
    have hcongr : iteratedDeriv n (fun u : ℝ ↦ u⁻¹) =ᶠ[𝓝 x]
        fun u : ℝ ↦ (-1 : ℝ) ^ n * (n ! : ℝ) / u ^ (n + 1) :=
      (eventually_ne_nhds hx).mono fun u hu ↦ ih hu
    rw [hcongr.deriv_eq]
    have hd_pow : HasDerivAt (fun u : ℝ ↦ u ^ (n + 1)) (((n + 1 : ℕ) : ℝ) * x ^ n) x := by
      simpa using hasDerivAt_pow (n + 1) x
    have hd_inv :=
      (hd_pow.fun_inv (pow_ne_zero (n + 1) hx)).const_mul ((-1 : ℝ) ^ n * (n ! : ℝ))
    have heq : (fun u : ℝ ↦ (-1 : ℝ) ^ n * (n ! : ℝ) / u ^ (n + 1)) =
        fun u : ℝ ↦ (-1 : ℝ) ^ n * (n ! : ℝ) * (u ^ (n + 1))⁻¹ := by ext u; rw [div_eq_mul_inv]
    rw [heq, hd_inv.deriv, Nat.factorial_succ, Nat.cast_mul, pow_succ' (-1 : ℝ) n]
    field_simp [hx]; ring

private lemma neg_one_pow_sum_mul_prod_neg {n : ℕ} (α : Fin n → ℕ) (x : Fin n → ℝ) :
    (-1 : ℝ) ^ (∑ i : Fin n, α i) * ∏ i : Fin n, (-x i) ^ α i = ∏ i : Fin n, x i ^ α i := by
  rw [← Finset.prod_pow_eq_pow_sum, ← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun i _ ↦ by rw [← mul_pow]; simp

/-- Bivariate power-series pseudo-differential operator `f(-∂_u, -∂_v) Φ(u, v)` associated to
double power-series coefficients `c : ℕ → ℕ → ℝ`. -/
noncomputable def pseudoDiffOp₂ (c : ℕ → ℕ → ℝ) (Φ : ℝ → ℝ → ℝ) (u v : ℝ) : ℝ :=
  ∑' p : ℕ × ℕ, c p.1 p.2 *
    ((-1 : ℝ) ^ (p.1 + p.2) * iteratedDeriv p.1 (fun s ↦ iteratedDeriv p.2 (fun t ↦ Φ s t) v) u)

theorem pseudoDiffOp₂_def (c : ℕ → ℕ → ℝ) (Φ : ℝ → ℝ → ℝ) :
    pseudoDiffOp₂ c Φ = fun u v ↦ ∑' p : ℕ × ℕ, c p.1 p.2 *
      ((-1 : ℝ) ^ (p.1 + p.2) *
        iteratedDeriv p.1 (fun s ↦ iteratedDeriv p.2 (fun t ↦ Φ s t) v) u) := by rfl

@[simp]
theorem pseudoDiffOp₂_apply (c : ℕ → ℕ → ℝ) (Φ : ℝ → ℝ → ℝ) (u v : ℝ) :
    pseudoDiffOp₂ c Φ u v = ∑' p : ℕ × ℕ, c p.1 p.2 *
      ((-1 : ℝ) ^ (p.1 + p.2) *
        iteratedDeriv p.1 (fun s ↦ iteratedDeriv p.2 (fun t ↦ Φ s t) v) u) := by rfl

/-- Bivariate eigenfunction identity: for `f(x, y) = ∑' p, c p.1 p.2 * x^p.1 * y^p.2`,
`f(-∂_u, -∂_v)(e^{-(u x + v y)}) = f(x, y) e^{-(u x + v y)}`. -/
theorem pseudoDiffOp₂_exp_neg_mul {c : ℕ → ℕ → ℝ} {x y val : ℝ}
    (hc : HasSum (fun p : ℕ × ℕ ↦ c p.1 p.2 * x ^ p.1 * y ^ p.2) val) (u v : ℝ) :
    pseudoDiffOp₂ c (fun s t ↦ Real.exp (-(s * x + t * y))) u v =
      val * Real.exp (-(u * x + v * y)) := by
  rw [pseudoDiffOp₂_apply]
  refine ((hc.mul_right (Real.exp (-(u * x + v * y)))).congr_fun fun p ↦ ?_).tsum_eq
  have hinner : (fun s : ℝ ↦ iteratedDeriv p.2 (fun t ↦ Real.exp (-(s * x + t * y))) v) =
      fun s : ℝ ↦ ((-y) ^ p.2 * Real.exp (-(v * y))) * Real.exp (-(s * x)) := by
    ext s
    have hsplit : (fun t : ℝ ↦ Real.exp (-(s * x + t * y))) =
        fun t : ℝ ↦ Real.exp (-(s * x)) * Real.exp (-(t * y)) := by
      ext t; rw [← Real.exp_add]; congr 1; ring
    rw [hsplit, iteratedDeriv_const_mul_field, iteratedDeriv_exp_neg_mul]; ring
  rw [hinner, iteratedDeriv_const_mul_field, iteratedDeriv_exp_neg_mul]
  have h1 : (-1 : ℝ) ^ (p.1 + p.2) * ((-x) ^ p.1 * (-y) ^ p.2) = x ^ p.1 * y ^ p.2 := by
    rw [pow_add, show (-x) ^ p.1 = (-1 : ℝ) ^ p.1 * x ^ p.1 by rw [← mul_pow]; ring,
      show (-y) ^ p.2 = (-1 : ℝ) ^ p.2 * y ^ p.2 by rw [← mul_pow]; ring]
    have hsq1 : (-1 : ℝ) ^ p.1 * (-1 : ℝ) ^ p.1 = 1 := by rw [← mul_pow]; norm_num
    have hsq2 : (-1 : ℝ) ^ p.2 * (-1 : ℝ) ^ p.2 = 1 := by rw [← mul_pow]; norm_num
    calc (-1 : ℝ) ^ p.1 * (-1 : ℝ) ^ p.2 * ((-1 : ℝ) ^ p.1 * x ^ p.1 * ((-1 : ℝ) ^ p.2 * y ^ p.2))
        = ((-1 : ℝ) ^ p.1 * (-1 : ℝ) ^ p.1) * ((-1 : ℝ) ^ p.2 * (-1 : ℝ) ^ p.2) *
            (x ^ p.1 * y ^ p.2) := by ring
      _ = x ^ p.1 * y ^ p.2 := by rw [hsq1, hsq2]; ring
  have hexp : Real.exp (-(u * x + v * y)) = Real.exp (-(u * x)) * Real.exp (-(v * y)) := by
    rw [← Real.exp_add]; congr 1; ring
  calc c p.1 p.2 * ((-1 : ℝ) ^ (p.1 + p.2) *
          (((-y) ^ p.2 * Real.exp (-(v * y))) * ((-x) ^ p.1 * Real.exp (-(u * x)))))
      = c p.1 p.2 * ((-1 : ℝ) ^ (p.1 + p.2) * ((-x) ^ p.1 * (-y) ^ p.2)) *
          (Real.exp (-(u * x)) * Real.exp (-(v * y))) := by ring
    _ = c p.1 p.2 * x ^ p.1 * y ^ p.2 * Real.exp (-(u * x + v * y)) := by rw [h1, ← hexp]; ring

/-- Bivariate integration by differentiation `\eqref{bidimensional}` (`paper2.tex:396`). -/
theorem pseudoDiffOp₂_laplace_Ioi_Ioi {c : ℕ → ℕ → ℝ} {u v : ℝ} (hu : 0 < u) (hv : 0 < v)
    (habs : Summable fun p : ℕ × ℕ ↦
      |c p.1 p.2| * (p.1 ! : ℝ) * (p.2 ! : ℝ) / (u ^ (p.1 + 1) * v ^ (p.2 + 1))) :
    ∫ x in Ioi (0 : ℝ), ∫ y in Ioi (0 : ℝ),
        (∑' p : ℕ × ℕ, c p.1 p.2 * x ^ p.1 * y ^ p.2) * Real.exp (-(u * x + v * y)) =
      pseudoDiffOp₂ c (fun s t ↦ (s * t)⁻¹) u v := by
  have hy_sumnorm (x : ℝ) (hx : 0 < x) : Summable fun p : ℕ × ℕ ↦
      ∫ y in Ioi (0 : ℝ), ‖c p.1 p.2 * x ^ p.1 * y ^ p.2 * Real.exp (-(u * x + v * y))‖ := by
    refine Summable.of_nonneg_of_le (fun p ↦ integral_nonneg fun _ ↦ norm_nonneg _)
      (fun p ↦ ?_) (habs.mul_left u)
    have heq : EqOn (fun y : ℝ ↦ ‖c p.1 p.2 * x ^ p.1 * y ^ p.2 * Real.exp (-(u * x + v * y))‖)
        (fun y : ℝ ↦ (|c p.1 p.2| * x ^ p.1 * Real.exp (-(u * x))) *
          (y ^ p.2 * Real.exp (-(v * y)))) (Ioi 0) := fun y hy ↦ by
      dsimp only
      rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_mul, abs_of_nonneg (pow_nonneg hx.le _),
        abs_of_nonneg (pow_nonneg (mem_Ioi.mp hy).le _), abs_of_pos (Real.exp_pos _),
        neg_add, Real.exp_add]; ring
    rw [setIntegral_congr_fun measurableSet_Ioi heq, integral_const_mul,
      TauCeti.integral_pow_mul_exp_neg_mul_Ioi p.2 hv]
    have hexp_sum : HasSum (fun k : ℕ ↦ (u * x) ^ k / (k ! : ℝ)) (Real.exp (u * x)) := by
      rw [Real.exp_eq_exp_ℝ]
      exact NormedSpace.expSeries_div_hasSum_exp (u * x)
    have hpow_le : (u * x) ^ p.1 / (p.1 ! : ℝ) ≤ Real.exp (u * x) :=
      le_hasSum hexp_sum p.1 fun k _ ↦ by positivity
    have hxp : x ^ p.1 * Real.exp (-(u * x)) ≤ (p.1 ! : ℝ) / u ^ p.1 := by
      have h1 : (u * x) ^ p.1 / (p.1 ! : ℝ) * Real.exp (-(u * x)) ≤ 1 :=
        (mul_le_mul_of_nonneg_right hpow_le (Real.exp_pos _).le).trans_eq
          (by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero])
      have h2 : (u * x) ^ p.1 * Real.exp (-(u * x)) ≤ (p.1 ! : ℝ) := by
        rwa [div_mul_eq_mul_div, div_le_one (by positivity : (0 : ℝ) < p.1 !)] at h1
      rw [mul_pow] at h2; rw [le_div_iff₀ (pow_pos hu p.1)]; linarith
    calc |c p.1 p.2| * x ^ p.1 * Real.exp (-(u * x)) * ((p.2 ! : ℝ) / v ^ (p.2 + 1))
        ≤ |c p.1 p.2| * ((p.1 ! : ℝ) / u ^ p.1) * ((p.2 ! : ℝ) / v ^ (p.2 + 1)) := by
          rw [mul_assoc |c p.1 p.2| (x ^ p.1)]
          exact mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hxp (abs_nonneg _)) (by positivity)
      _ = u * (|c p.1 p.2| * (p.1 ! : ℝ) * (p.2 ! : ℝ) / (u ^ (p.1 + 1) * v ^ (p.2 + 1))) := by
          rw [pow_succ]; field_simp [hu.ne', hv.ne']; ring
  have hinner_eval : EqOn
      (fun x : ℝ ↦ ∫ y in Ioi (0 : ℝ),
        (∑' p : ℕ × ℕ, c p.1 p.2 * x ^ p.1 * y ^ p.2) * Real.exp (-(u * x + v * y)))
      (fun x : ℝ ↦ ∑' p : ℕ × ℕ,
        c p.1 p.2 * x ^ p.1 * Real.exp (-(u * x)) * ((p.2 ! : ℝ) / v ^ (p.2 + 1)))
      (Ioi 0) := fun x hx ↦ by
    dsimp only
    have hint_y (p : ℕ × ℕ) : IntegrableOn
        (fun y : ℝ ↦ c p.1 p.2 * x ^ p.1 * y ^ p.2 * Real.exp (-(u * x + v * y))) (Ioi 0) :=
      ((TauCeti.integrableOn_pow_mul_exp_neg_mul_Ioi p.2 hv).const_mul
        (c p.1 p.2 * x ^ p.1 * Real.exp (-(u * x)))).congr
        (.of_forall fun y ↦ by dsimp only; rw [neg_add, Real.exp_add]; ring)
    have heq : (fun y : ℝ ↦
        (∑' p : ℕ × ℕ, c p.1 p.2 * x ^ p.1 * y ^ p.2) * Real.exp (-(u * x + v * y))) =
        fun y : ℝ ↦ ∑' p : ℕ × ℕ,
          c p.1 p.2 * x ^ p.1 * y ^ p.2 * Real.exp (-(u * x + v * y)) := by
      ext y; rw [← tsum_mul_right]
    rw [heq, (MeasureTheory.integral_tsum_of_summable_integral_norm hint_y (hy_sumnorm x hx)).symm]
    refine tsum_congr fun p ↦ ?_
    have hsplit : EqOn (fun y : ℝ ↦ c p.1 p.2 * x ^ p.1 * y ^ p.2 * Real.exp (-(u * x + v * y)))
        (fun y : ℝ ↦ (c p.1 p.2 * x ^ p.1 * Real.exp (-(u * x))) *
          (y ^ p.2 * Real.exp (-(v * y)))) (Ioi 0) := fun y _ ↦ by
      dsimp only; rw [neg_add, Real.exp_add]; ring
    rw [setIntegral_congr_fun measurableSet_Ioi hsplit, integral_const_mul,
      TauCeti.integral_pow_mul_exp_neg_mul_Ioi p.2 hv]
  have hint_x (p : ℕ × ℕ) : IntegrableOn
      (fun x : ℝ ↦ c p.1 p.2 * x ^ p.1 * Real.exp (-(u * x)) * ((p.2 ! : ℝ) / v ^ (p.2 + 1)))
      (Ioi 0) :=
    ((TauCeti.integrableOn_pow_mul_exp_neg_mul_Ioi p.1 hu).const_mul
      (c p.1 p.2 * ((p.2 ! : ℝ) / v ^ (p.2 + 1)))).congr (.of_forall fun x ↦ by dsimp only; ring)
  have hx_sumnorm : Summable fun p : ℕ × ℕ ↦ ∫ x in Ioi (0 : ℝ),
      ‖c p.1 p.2 * x ^ p.1 * Real.exp (-(u * x)) * ((p.2 ! : ℝ) / v ^ (p.2 + 1))‖ := by
    refine habs.congr fun p ↦ ?_
    have heq : EqOn
        (fun x : ℝ ↦ ‖c p.1 p.2 * x ^ p.1 * Real.exp (-(u * x)) * ((p.2 ! : ℝ) / v ^ (p.2 + 1))‖)
        (fun x : ℝ ↦ (|c p.1 p.2| * ((p.2 ! : ℝ) / v ^ (p.2 + 1))) *
          (x ^ p.1 * Real.exp (-(u * x)))) (Ioi 0) := fun x hx ↦ by
      dsimp only
      rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_mul,
        abs_of_nonneg (pow_nonneg (mem_Ioi.mp hx).le _), abs_of_pos (Real.exp_pos _),
        abs_of_pos (by positivity : (0 : ℝ) < (p.2 ! : ℝ) / v ^ (p.2 + 1))]; ring
    rw [setIntegral_congr_fun measurableSet_Ioi heq, integral_const_mul,
      TauCeti.integral_pow_mul_exp_neg_mul_Ioi p.1 hu]; ring
  rw [setIntegral_congr_fun measurableSet_Ioi hinner_eval,
    (MeasureTheory.integral_tsum_of_summable_integral_norm hint_x hx_sumnorm).symm,
    pseudoDiffOp₂_apply]
  refine tsum_congr fun p ↦ ?_
  have heq : EqOn
      (fun x : ℝ ↦ c p.1 p.2 * x ^ p.1 * Real.exp (-(u * x)) * ((p.2 ! : ℝ) / v ^ (p.2 + 1)))
      (fun x : ℝ ↦ (c p.1 p.2 * ((p.2 ! : ℝ) / v ^ (p.2 + 1))) *
        (x ^ p.1 * Real.exp (-(u * x)))) (Ioi 0) := fun x _ ↦ by dsimp only; ring
  rw [setIntegral_congr_fun measurableSet_Ioi heq, integral_const_mul,
    TauCeti.integral_pow_mul_exp_neg_mul_Ioi p.1 hu]
  have hinner : (fun s : ℝ ↦ iteratedDeriv p.2 (fun t : ℝ ↦ (s * t)⁻¹) v) =
      fun s : ℝ ↦ ((-1 : ℝ) ^ p.2 * (p.2 ! : ℝ) / v ^ (p.2 + 1)) * s⁻¹ := by
    ext s
    have hst : (fun t : ℝ ↦ (s * t)⁻¹) = fun t : ℝ ↦ s⁻¹ * t⁻¹ := by ext t; rw [mul_inv]
    rw [hst, iteratedDeriv_const_mul_field, iteratedDeriv_inv_eq p.2 hv.ne']; ring
  rw [hinner, iteratedDeriv_const_mul_field, iteratedDeriv_inv_eq p.1 hu.ne']
  have h1 : (-1 : ℝ) ^ (p.1 + p.2) * ((-1 : ℝ) ^ p.1 * (-1 : ℝ) ^ p.2) = 1 := by
    rw [pow_add, show (-1 : ℝ) ^ p.1 * (-1 : ℝ) ^ p.2 * ((-1 : ℝ) ^ p.1 * (-1 : ℝ) ^ p.2) =
      ((-1 : ℝ) ^ p.1 * (-1 : ℝ) ^ p.1) * ((-1 : ℝ) ^ p.2 * (-1 : ℝ) ^ p.2) by ring,
      ← mul_pow, ← mul_pow]; norm_num
  calc c p.1 p.2 * ((p.2 ! : ℝ) / v ^ (p.2 + 1)) * ((p.1 ! : ℝ) / u ^ (p.1 + 1))
      = c p.1 p.2 * (((-1 : ℝ) ^ (p.1 + p.2) * ((-1 : ℝ) ^ p.1 * (-1 : ℝ) ^ p.2)) *
          (((p.1 ! : ℝ) / u ^ (p.1 + 1)) * ((p.2 ! : ℝ) / v ^ (p.2 + 1)))) := by rw [h1]; ring
    _ = c p.1 p.2 * ((-1 : ℝ) ^ (p.1 + p.2) * (((-1 : ℝ) ^ p.2 * (p.2 ! : ℝ) / v ^ (p.2 + 1)) *
          ((-1 : ℝ) ^ p.1 * (p.1 ! : ℝ) / u ^ (p.1 + 1)))) := by ring

/-- Sequential iterated partial derivative `∂_{u_0}^{α_0} ⋯ ∂_{u_{k-1}}^{α_{k-1}} Φ(u)`. -/
noncomputable def coordPartialDeriv {n : ℕ} :
    ℕ → (Fin n → ℕ) → ((Fin n → ℝ) → ℝ) → (Fin n → ℝ) → ℝ
  | 0, _, Φ, u => Φ u
  | k + 1, α, Φ, u =>
      if h : k < n then
        let i : Fin n := ⟨k, h⟩
        iteratedDeriv (α i) (fun t : ℝ ↦ coordPartialDeriv k α Φ (Function.update u i t)) (u i)
      else
        coordPartialDeriv k α Φ u

/-- Mixed coordinate iterated derivative `∂_{u_0}^{α_0} ⋯ ∂_{u_{n-1}}^{α_{n-1}} Φ(u)`. -/
noncomputable def coordIteratedDeriv {n : ℕ} (α : Fin n → ℕ) (Φ : (Fin n → ℝ) → ℝ)
    (u : Fin n → ℝ) : ℝ :=
  coordPartialDeriv n α Φ u

theorem coordIteratedDeriv_def {n : ℕ} (α : Fin n → ℕ) (Φ : (Fin n → ℝ) → ℝ) :
    coordIteratedDeriv α Φ = coordPartialDeriv n α Φ := by rfl

@[simp]
theorem coordIteratedDeriv_apply {n : ℕ} (α : Fin n → ℕ) (Φ : (Fin n → ℝ) → ℝ)
    (u : Fin n → ℝ) :
    coordIteratedDeriv α Φ u = coordPartialDeriv n α Φ u := by rfl

/-- Multivariate power-series pseudo-differential operator `f(-∂_{u_1}, …, -∂_{u_n}) Φ(u)`. -/
noncomputable def pseudoDiffOpPi {n : ℕ} (c : (Fin n → ℕ) → ℝ) (Φ : (Fin n → ℝ) → ℝ)
    (u : Fin n → ℝ) : ℝ :=
  ∑' α : Fin n → ℕ, c α * ((-1 : ℝ) ^ (∑ i : Fin n, α i) * coordIteratedDeriv α Φ u)

theorem pseudoDiffOpPi_def {n : ℕ} (c : (Fin n → ℕ) → ℝ) (Φ : (Fin n → ℝ) → ℝ) :
    pseudoDiffOpPi c Φ = fun u ↦
      ∑' α : Fin n → ℕ, c α * ((-1 : ℝ) ^ (∑ i : Fin n, α i) * coordIteratedDeriv α Φ u) := by rfl

@[simp]
theorem pseudoDiffOpPi_apply {n : ℕ} (c : (Fin n → ℕ) → ℝ) (Φ : (Fin n → ℝ) → ℝ)
    (u : Fin n → ℝ) :
    pseudoDiffOpPi c Φ u =
      ∑' α : Fin n → ℕ, c α * ((-1 : ℝ) ^ (∑ i : Fin n, α i) * coordIteratedDeriv α Φ u) := by rfl

private lemma coordPartialDeriv_eqOn_of_open {n : ℕ} {U : Set (Fin n → ℝ)} (hU : IsOpen U)
    {Φ Ψ : (Fin n → ℝ) → ℝ} (h : EqOn Φ Ψ U) (α : Fin n → ℕ) (k : ℕ) :
    EqOn (coordPartialDeriv k α Φ) (coordPartialDeriv k α Ψ) U := by
  induction k with
  | zero => exact h
  | succ k ih =>
    intro u hu; simp only [coordPartialDeriv]
    split_ifs with hk
    · set i : Fin n := ⟨k, hk⟩
      have hcont : ContinuousAt (fun t : ℝ ↦ Function.update u i t) (u i) := by
        rw [continuousAt_pi]
        intro j; by_cases hj : j = i
        · subst hj; simp only [Function.update_self]; fun_prop
        · simp only [Function.update_of_ne hj]; exact continuousAt_const
      have hmem : ∀ᶠ t in 𝓝 (u i), Function.update u i t ∈ U := by
        rw [ContinuousAt, Function.update_eq_self] at hcont
        exact hcont.eventually (hU.mem_nhds hu)
      exact Filter.EventuallyEq.iteratedDeriv_eq (α i)
        (by filter_upwards [hmem] with t ht; exact ih ht)
    · exact ih hu

/-- Local congruence for `pseudoDiffOpPi` on open sets. -/
theorem pseudoDiffOpPi_congr_of_open {n : ℕ} (c : (Fin n → ℕ) → ℝ) {U : Set (Fin n → ℝ)}
    (hU : IsOpen U) {Φ Ψ : (Fin n → ℝ) → ℝ} (h : EqOn Φ Ψ U) {u : Fin n → ℝ} (hu : u ∈ U) :
    pseudoDiffOpPi c Φ u = pseudoDiffOpPi c Ψ u := by
  simp only [pseudoDiffOpPi_apply, coordIteratedDeriv_apply]
  exact tsum_congr fun α ↦ by rw [coordPartialDeriv_eqOn_of_open hU h α n hu]

private lemma coordPartialDeriv_prod {n : ℕ} (α : Fin n → ℕ) (g : Fin n → ℝ → ℝ)
    (k : ℕ) (u : Fin n → ℝ) :
    coordPartialDeriv k α (fun w ↦ ∏ j : Fin n, g j (w j)) u =
      ∏ j : Fin n, if (j : ℕ) < k then iteratedDeriv (α j) (g j) (u j) else g j (u j) := by
  induction k generalizing u with
  | zero => simp [coordPartialDeriv]
  | succ k ih =>
    simp only [coordPartialDeriv]
    split_ifs with hk
    · set i : Fin n := ⟨k, hk⟩
      have heq : (fun t : ℝ ↦ coordPartialDeriv k α (fun w ↦ ∏ j : Fin n, g j (w j))
          (Function.update u i t)) =
          fun t : ℝ ↦ (∏ j ∈ Finset.univ.erase i,
            if (j : ℕ) < k then iteratedDeriv (α j) (g j) (u j) else g j (u j)) * g i t := by
        ext t
        rw [ih (Function.update u i t), ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
        have hnot : ¬ ((i : ℕ) < k) := by simp [i]
        simp only [hnot, ite_false, Function.update_self]
        rw [mul_comm (g i t)]
        refine congrArg (· * g i t) (Finset.prod_congr rfl fun j hj ↦ ?_)
        rw [Function.update_of_ne (Finset.mem_erase.mp hj).1]
      rw [heq, iteratedDeriv_const_mul_field,
        ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
      have hlt : (i : ℕ) < k + 1 := by simp [i]
      simp only [hlt, ite_true]
      rw [mul_comm (iteratedDeriv (α i) (g i) (u i))]
      refine congrArg (· * iteratedDeriv (α i) (g i) (u i)) (Finset.prod_congr rfl fun j hj ↦ ?_)
      have hne : (j : ℕ) ≠ k := fun h ↦ (Finset.mem_erase.mp hj).1 (Fin.ext h)
      have hiff : (j : ℕ) < k ↔ (j : ℕ) < k + 1 := by omega
      simp [hiff]
    · rw [ih u]
      exact Finset.prod_congr rfl fun j _ ↦ by
        have hj : (j : ℕ) < k := lt_of_lt_of_le j.isLt (Nat.le_of_not_lt hk)
        have hj' : (j : ℕ) < k + 1 := Nat.lt_succ_of_lt hj
        simp [hj, hj']

/-- Product formula for `coordIteratedDeriv` on separable functions `∏ j, g j (w j)`. -/
theorem coordIteratedDeriv_prod {n : ℕ} (α : Fin n → ℕ) (g : Fin n → ℝ → ℝ) (u : Fin n → ℝ) :
    coordIteratedDeriv α (fun w ↦ ∏ j : Fin n, g j (w j)) u =
      ∏ j : Fin n, iteratedDeriv (α j) (g j) (u j) := by
  rw [coordIteratedDeriv_apply, coordPartialDeriv_prod]
  exact Finset.prod_congr rfl fun j _ ↦ by simp [j.isLt]

/-- Multivariate eigenfunction identity (`paper2.tex:402`). -/
theorem pseudoDiffOpPi_exp_neg_sum {n : ℕ} {c : (Fin n → ℕ) → ℝ} {x : Fin n → ℝ} {val : ℝ}
    (hc : HasSum (fun α : Fin n → ℕ ↦ c α * ∏ i : Fin n, x i ^ α i) val) (u : Fin n → ℝ) :
    pseudoDiffOpPi c (fun w ↦ Real.exp (-(∑ i : Fin n, w i * x i))) u =
      val * Real.exp (-(∑ i : Fin n, u i * x i)) := by
  rw [pseudoDiffOpPi_apply]
  refine ((hc.mul_right (Real.exp (-(∑ i : Fin n, u i * x i)))).congr_fun fun α ↦ ?_).tsum_eq
  have hsplit : (fun w : Fin n → ℝ ↦ Real.exp (-(∑ i : Fin n, w i * x i))) =
      fun w ↦ ∏ i : Fin n, Real.exp (-(w i * x i)) := by
    ext w; rw [← Finset.sum_neg_distrib, Real.exp_sum]
  rw [hsplit, coordIteratedDeriv_prod α (fun i t ↦ Real.exp (-(t * x i))) u]
  have hprod : (∏ i : Fin n, iteratedDeriv (α i) (fun t : ℝ ↦ Real.exp (-(t * x i))) (u i)) =
      (∏ i : Fin n, (-x i) ^ α i) * Real.exp (-(∑ i : Fin n, u i * x i)) := by
    calc (∏ i : Fin n, iteratedDeriv (α i) (fun t : ℝ ↦ Real.exp (-(t * x i))) (u i))
        = ∏ i : Fin n, ((-x i) ^ α i * Real.exp (-(u i * x i))) :=
          Finset.prod_congr rfl fun i _ ↦ iteratedDeriv_exp_neg_mul (α i) (u i) (x i)
      _ = (∏ i : Fin n, (-x i) ^ α i) * Real.exp (-(∑ i : Fin n, u i * x i)) := by
          rw [Finset.prod_mul_distrib, ← Real.exp_sum, Finset.sum_neg_distrib]
  rw [hprod, ← mul_assoc ((-1 : ℝ) ^ (∑ i : Fin n, α i)), neg_one_pow_sum_mul_prod_neg]; ring

/-- `n`-variable orthant integration by differentiation (`paper2.tex:402`). -/
theorem pseudoDiffOpPi_laplace_orthant {n : ℕ} {c : (Fin n → ℕ) → ℝ} {u : Fin n → ℝ}
    (hu : ∀ i : Fin n, 0 < u i)
    (habs : Summable fun α : Fin n → ℕ ↦
      |c α| * ∏ i : Fin n, ((α i)! : ℝ) / u i ^ (α i + 1)) :
    ∫ x in Set.univ.pi (fun _ : Fin n ↦ Ioi (0 : ℝ)),
        (∑' α : Fin n → ℕ, c α * ∏ i : Fin n, x i ^ α i) *
          Real.exp (-(∑ i : Fin n, u i * x i)) =
      pseudoDiffOpPi c (fun w : Fin n → ℝ ↦ ∏ i : Fin n, (w i)⁻¹) u := by
  let O : Set (Fin n → ℝ) := Set.univ.pi (fun _ : Fin n ↦ Ioi (0 : ℝ))
  let μ : (i : Fin n) → Measure ℝ := fun _ ↦ volume.restrict (Ioi (0 : ℝ))
  have hμ : (volume : Measure (Fin n → ℝ)).restrict O = Measure.pi μ := by
    rw [MeasureTheory.volume_pi]
    exact Measure.restrict_pi_pi (fun _ : Fin n ↦ (volume : Measure ℝ)) _
  have hint (α : Fin n → ℕ) : IntegrableOn
      (fun x : Fin n → ℝ ↦ c α * (∏ i : Fin n, x i ^ α i) *
        Real.exp (-(∑ i : Fin n, u i * x i))) O := by
    rw [IntegrableOn, hμ]
    refine ((Integrable.fin_nat_prod fun i ↦
      TauCeti.integrableOn_pow_mul_exp_neg_mul_Ioi (α i) (hu i)).const_mul (c α)).congr
      (.of_forall fun x ↦ ?_)
    dsimp only
    rw [mul_assoc (c α), Finset.prod_mul_distrib, ← Real.exp_sum, Finset.sum_neg_distrib]
  have heval (α : Fin n → ℕ) :
      ∫ x in O, (∏ i : Fin n, x i ^ α i) * Real.exp (-(∑ i : Fin n, u i * x i)) =
        ∏ i : Fin n, ((α i)! : ℝ) / u i ^ (α i + 1) := by
    have hfun : EqOn
        (fun x : Fin n → ℝ ↦ (∏ i : Fin n, x i ^ α i) * Real.exp (-(∑ i : Fin n, u i * x i)))
        (fun x : Fin n → ℝ ↦ ∏ i : Fin n, (x i ^ α i * Real.exp (-(u i * x i)))) O :=
      fun x _ ↦ by
        dsimp only; rw [← Finset.sum_neg_distrib, Real.exp_sum, ← Finset.prod_mul_distrib]
    rw [setIntegral_congr_fun (MeasurableSet.univ_pi fun _ ↦ measurableSet_Ioi) hfun]
    change ∫ x : Fin n → ℝ, ∏ i : Fin n, (x i ^ α i * Real.exp (-(u i * x i)))
      ∂((volume : Measure (Fin n → ℝ)).restrict O) = _
    rw [hμ, MeasureTheory.integral_fin_nat_prod_eq_prod (fun i t ↦ t ^ α i * Real.exp (-(u i * t)))]
    exact Finset.prod_congr rfl fun i _ ↦ TauCeti.integral_pow_mul_exp_neg_mul_Ioi (α i) (hu i)
  have hsumnorm : Summable fun α : Fin n → ℕ ↦
      ∫ x in O, ‖c α * (∏ i : Fin n, x i ^ α i) * Real.exp (-(∑ i : Fin n, u i * x i))‖ := by
    refine habs.congr fun α ↦ ?_
    have heq : EqOn
        (fun x : Fin n → ℝ ↦ ‖c α * (∏ i : Fin n, x i ^ α i) *
          Real.exp (-(∑ i : Fin n, u i * x i))‖)
        (fun x : Fin n → ℝ ↦ |c α| * ((∏ i : Fin n, x i ^ α i) *
          Real.exp (-(∑ i : Fin n, u i * x i)))) O := fun x hx ↦ by
      dsimp only
      have hx0 : ∀ i, 0 < x i := fun i ↦ mem_Ioi.mp (hx i (mem_univ i))
      rw [Real.norm_eq_abs, abs_mul, abs_mul,
        abs_of_nonneg (Finset.prod_nonneg fun i _ ↦ pow_nonneg (hx0 i).le _),
        abs_of_pos (Real.exp_pos _)]; ring
    rw [setIntegral_congr_fun (MeasurableSet.univ_pi fun _ ↦ measurableSet_Ioi) heq,
      integral_const_mul, heval α]
  have hcongr : (fun x : Fin n → ℝ ↦
      (∑' α : Fin n → ℕ, c α * ∏ i : Fin n, x i ^ α i) *
        Real.exp (-(∑ i : Fin n, u i * x i))) =
      fun x : Fin n → ℝ ↦ ∑' α : Fin n → ℕ,
        c α * (∏ i : Fin n, x i ^ α i) * Real.exp (-(∑ i : Fin n, u i * x i)) := by
    ext x; rw [← tsum_mul_right]
  rw [hcongr, (MeasureTheory.integral_tsum_of_summable_integral_norm hint hsumnorm).symm,
    pseudoDiffOpPi_apply]
  refine tsum_congr fun α ↦ ?_
  have heq : EqOn
      (fun x : Fin n → ℝ ↦ c α * (∏ i : Fin n, x i ^ α i) * Real.exp (-(∑ i : Fin n, u i * x i)))
      (fun x : Fin n → ℝ ↦ c α * ((∏ i : Fin n, x i ^ α i) * Real.exp (-(∑ i : Fin n, u i * x i))))
      O := fun x _ ↦ by dsimp only; ring
  rw [setIntegral_congr_fun (MeasurableSet.univ_pi fun _ ↦ measurableSet_Ioi) heq,
    integral_const_mul, heval α, coordIteratedDeriv_prod]
  have hprod_deriv : (∏ i : Fin n, iteratedDeriv (α i) (fun s : ℝ ↦ s⁻¹) (u i)) =
      (-1 : ℝ) ^ (∑ i : Fin n, α i) * ∏ i : Fin n, ((α i)! : ℝ) / u i ^ (α i + 1) := by
    calc (∏ i : Fin n, iteratedDeriv (α i) (fun s : ℝ ↦ s⁻¹) (u i))
        = ∏ i : Fin n, ((-1 : ℝ) ^ α i * (((α i)! : ℝ) / u i ^ (α i + 1))) :=
          Finset.prod_congr rfl fun i _ ↦ by rw [iteratedDeriv_inv_eq (α i) (hu i).ne']; ring
      _ = (-1 : ℝ) ^ (∑ i : Fin n, α i) * ∏ i : Fin n, ((α i)! : ℝ) / u i ^ (α i + 1) := by
          rw [Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]
  rw [hprod_deriv]
  have hsq : (-1 : ℝ) ^ (∑ i : Fin n, α i) * (-1 : ℝ) ^ (∑ i : Fin n, α i) = 1 := by
    rw [← mul_pow]; norm_num
  calc c α * ∏ i : Fin n, ((α i)! : ℝ) / u i ^ (α i + 1)
      = c α * (1 * ∏ i : Fin n, ((α i)! : ℝ) / u i ^ (α i + 1)) := by ring
    _ = c α * (((-1 : ℝ) ^ (∑ i : Fin n, α i) * (-1 : ℝ) ^ (∑ i : Fin n, α i)) *
          ∏ i : Fin n, ((α i)! : ℝ) / u i ^ (α i + 1)) := by rw [hsq]
    _ = c α * ((-1 : ℝ) ^ (∑ i : Fin n, α i) * ((-1 : ℝ) ^ (∑ i : Fin n, α i) *
          ∏ i : Fin n, ((α i)! : ℝ) / u i ^ (α i + 1))) := by ring

private noncomputable def coordPref {n : ℕ} (k : ℕ) (α : Fin n → ℕ) (x : Fin n → ℝ) : ℝ :=
  ∏ j : Fin n, if (j : ℕ) < k then (-x j) ^ α j else 1

private lemma prod_update_ite {n k m : ℕ} (hk : k < n) (α : Fin n → ℕ) (f : Fin n → ℕ → ℝ)
    (hf0 : ∀ j : Fin n, f j 0 = 1) :
    (∏ j : Fin n, f j (Function.update
        (fun j : Fin n ↦ if (j : ℕ) < k then α j else 0) ⟨k, hk⟩ m j)) =
      f ⟨k, hk⟩ m * ∏ j : Fin n, if (j : ℕ) < k then f j (α j) else f j 0 := by
  set i : Fin n := ⟨k, hk⟩
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
  have hprod2 := (Finset.mul_prod_erase Finset.univ
    (fun j : Fin n ↦ if (j : ℕ) < k then f j (α j) else f j 0) (Finset.mem_univ i)).symm
  have hnot : ¬ ((i : ℕ) < k) := by simp [i]
  simp only [hnot, ite_false] at hprod2
  rw [hf0 i, one_mul] at hprod2
  simp only [Function.update_self]
  have htail : (∏ j ∈ Finset.univ.erase i, f j (Function.update
      (fun j : Fin n ↦ if (j : ℕ) < k then α j else 0) i m j)) =
      ∏ j ∈ Finset.univ.erase i, if (j : ℕ) < k then f j (α j) else f j 0 :=
    Finset.prod_congr rfl fun j hj ↦ by
      rw [Function.update_of_ne (Finset.mem_erase.mp hj).1]; split_ifs <;> rfl
  rw [htail, ← hprod2]

private lemma sum_update_mul_eq {n : ℕ} (u x : Fin n → ℝ) (i : Fin n) (t : ℝ) :
    ∑ j : Fin n, (Function.update u i t) j * x j =
      t * x i + ∑ j ∈ Finset.univ.erase i, u j * x j := by
  rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i), Function.update_self]
  exact congrArg (_ + ·) (Finset.sum_congr rfl fun j hj ↦ by
    rw [Function.update_of_ne (Finset.mem_erase.mp hj).1])

private lemma iteratedDeriv_update_setIntegral_exp_neg_sum {n : ℕ} {I : Set (Fin n → ℝ)}
    (hI : MeasurableSet I) (i : Fin n) {H : (Fin n → ℝ) → ℝ} {t₀ ε : ℝ}
    (hint : ∀ m : ℕ, ∀ t ∈ Metric.ball t₀ ε,
      IntegrableOn (fun x : Fin n → ℝ ↦ (x i) ^ m * Real.exp (-(t * x i)) * H x) I)
    (hdom : ∀ m : ℕ, ∃ B : (Fin n → ℝ) → ℝ, IntegrableOn B I ∧
      ∀ t ∈ Metric.ball t₀ ε, ∀ x ∈ I,
        ‖(-x i) ^ (m + 1) * Real.exp (-(t * x i)) * H x‖ ≤ B x)
    (m : ℕ) :
    ∀ t ∈ Metric.ball t₀ ε,
      iteratedDeriv m (fun s : ℝ ↦ ∫ x in I, Real.exp (-(s * x i)) * H x) t =
        ∫ x in I, (-x i) ^ m * Real.exp (-(t * x i)) * H x := by
  induction m with
  | zero => intro t _; simp
  | succ m ih =>
    intro t ht; rw [iteratedDeriv_succ]
    obtain ⟨B, hBint, hBbound⟩ := hdom m
    have hball : Metric.ball t₀ ε ∈ 𝓝 t := Metric.isOpen_ball.mem_nhds ht
    have hF_meas : ∀ᶠ s in 𝓝 t,
        AEStronglyMeasurable (fun x : Fin n → ℝ ↦ (-x i) ^ m * Real.exp (-(s * x i)) * H x)
          (volume.restrict I) :=
      Filter.Eventually.mono hball fun s hs ↦
        ((hint m s hs).const_mul ((-1 : ℝ) ^ m)).aestronglyMeasurable.congr (.of_forall fun x ↦ by
          dsimp only; rw [show (-x i) ^ m = (-1 : ℝ) ^ m * (x i) ^ m by rw [← mul_pow]; ring]; ring)
    have hF_int : Integrable (fun x : Fin n → ℝ ↦ (-x i) ^ m * Real.exp (-(t * x i)) * H x)
        (volume.restrict I) :=
      ((hint m t ht).const_mul ((-1 : ℝ) ^ m)).congr (.of_forall fun x ↦ by
        dsimp only; rw [show (-x i) ^ m = (-1 : ℝ) ^ m * (x i) ^ m by rw [← mul_pow]; ring]; ring)
    have hF'_meas : AEStronglyMeasurable
        (fun x : Fin n → ℝ ↦ (-x i) ^ (m + 1) * Real.exp (-(t * x i)) * H x)
        (volume.restrict I) :=
      ((hint (m + 1) t ht).aestronglyMeasurable.const_mul ((-1 : ℝ) ^ (m + 1))).congr
        (.of_forall fun x ↦ by
          dsimp only; rw [show (-x i) ^ (m + 1) = (-1 : ℝ) ^ (m + 1) * (x i) ^ (m + 1) by
            rw [← mul_pow]; ring]; ring)
    have h_bound : ∀ᵐ x ∂(volume.restrict I), ∀ s ∈ Metric.ball t₀ ε,
        ‖(-x i) ^ (m + 1) * Real.exp (-(s * x i)) * H x‖ ≤ B x := by
      filter_upwards [ae_restrict_mem hI] with x hx s hs; exact hBbound s hs x hx
    have h_diff : ∀ᵐ x ∂(volume.restrict I), ∀ s ∈ Metric.ball t₀ ε,
        HasDerivAt (fun r : ℝ ↦ (-x i) ^ m * Real.exp (-(r * x i)) * H x)
          ((-x i) ^ (m + 1) * Real.exp (-(s * x i)) * H x) s := by
      refine .of_forall fun x s _ ↦ ?_
      have hd : HasDerivAt (fun r : ℝ ↦ Real.exp (-(r * x i)))
          (Real.exp (-(s * x i)) * (-x i)) s := by
        simpa [neg_mul] using ((hasDerivAt_id s).mul_const (x i)).neg.exp
      convert (hd.const_mul ((-x i) ^ m)).mul_const (H x) using 1
      rw [pow_succ]; ring
    have hd_int := hasDerivAt_integral_of_dominated_loc_of_deriv_le hball hF_meas hF_int hF'_meas
      h_bound hBint h_diff
    have hev : (fun s : ℝ ↦ ∫ x in I, (-x i) ^ m * Real.exp (-(s * x i)) * H x) =ᶠ[𝓝 t]
        iteratedDeriv m (fun s : ℝ ↦ ∫ x in I, Real.exp (-(s * x i)) * H x) :=
      Filter.Eventually.mono hball fun s hs ↦ (ih s hs).symm
    exact (hd_int.2.congr_of_eventuallyEq hev.symm).deriv

/-- Differentiating under the integral sign for multivariate Laplace integrals over a measurable
set `I : Set (Fin n → ℝ)`. -/
theorem coordIteratedDeriv_setIntegral_exp_neg_sum {n : ℕ} {I : Set (Fin n → ℝ)}
    (hI : MeasurableSet I) {U : Set (Fin n → ℝ)}
    (hint : ∀ β : Fin n → ℕ, ∀ w ∈ U,
      IntegrableOn (fun x : Fin n → ℝ ↦
        (∏ j : Fin n, x j ^ β j) * Real.exp (-(∑ j : Fin n, w j * x j))) I)
    (hdom : ∀ u₀ ∈ U, ∃ ε > 0, Metric.ball u₀ ε ⊆ U ∧
      ∀ β : Fin n → ℕ, ∃ B : (Fin n → ℝ) → ℝ, IntegrableOn B I ∧
        ∀ w ∈ Metric.ball u₀ ε, ∀ x ∈ I,
          ‖(∏ j : Fin n, (-x j) ^ β j) * Real.exp (-(∑ j : Fin n, w j * x j))‖ ≤ B x)
    (α : Fin n → ℕ) :
    ∀ u ∈ U,
      coordIteratedDeriv α (fun w : Fin n → ℝ ↦ ∫ x in I, Real.exp (-(∑ j : Fin n, w j * x j))) u =
        ∫ x in I, (∏ j : Fin n, (-x j) ^ α j) * Real.exp (-(∑ j : Fin n, u j * x j)) := by
  have hrec : ∀ k : ℕ, ∀ u ∈ U,
      coordPartialDeriv k α
        (fun w : Fin n → ℝ ↦ ∫ x in I, Real.exp (-(∑ j : Fin n, w j * x j))) u =
        ∫ x in I, coordPref k α x * Real.exp (-(∑ j : Fin n, u j * x j)) := by
    intro k; induction k with
    | zero => intro u _; simp [coordPartialDeriv, coordPref]
    | succ k ih =>
      intro u hu; simp only [coordPartialDeriv]
      split_ifs with hk
      · set i : Fin n := ⟨k, hk⟩
        obtain ⟨ε, hε, hball_sub, hB⟩ := hdom u hu
        let H : (Fin n → ℝ) → ℝ := fun x ↦
          coordPref k α x * Real.exp (-(∑ j ∈ Finset.univ.erase i, u j * x j))
        have hupdate_mem : ∀ t ∈ Metric.ball (u i) ε, Function.update u i t ∈ Metric.ball u ε := by
          intro t ht; rw [Metric.mem_ball, dist_pi_lt_iff hε]
          intro j; by_cases hji : j = i
          · subst hji; simpa [Real.dist_eq] using ht
          · simp [Function.update_of_ne hji, hε]
        have heq_nhds : (fun t : ℝ ↦ coordPartialDeriv k α
            (fun w : Fin n → ℝ ↦ ∫ x in I, Real.exp (-(∑ j : Fin n, w j * x j)))
            (Function.update u i t)) =ᶠ[𝓝 (u i)]
            fun t : ℝ ↦ ∫ x in I, Real.exp (-(t * x i)) * H x := by
          filter_upwards [Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hε)] with t ht
          rw [ih (Function.update u i t) (hball_sub (hupdate_mem t ht))]
          exact setIntegral_congr_fun hI fun x _ ↦ by
            dsimp only [H]; rw [sum_update_mul_eq, neg_add, Real.exp_add]; ring
        have hint_H : ∀ m : ℕ, ∀ t ∈ Metric.ball (u i) ε,
            IntegrableOn (fun x : Fin n → ℝ ↦ (x i) ^ m * Real.exp (-(t * x i)) * H x) I := by
          intro m t ht
          let β : Fin n → ℕ := Function.update (fun j : Fin n ↦ if (j : ℕ) < k then α j else 0) i m
          have hsign : (fun x : Fin n → ℝ ↦ (x i) ^ m * Real.exp (-(t * x i)) * H x) =
              fun x : Fin n → ℝ ↦ (-1 : ℝ) ^ (∑ j : Fin n, if (j : ℕ) < k then α j else 0) *
                ((∏ j : Fin n, x j ^ β j) *
                  Real.exp (-(∑ j : Fin n, (Function.update u i t) j * x j))) := by
            ext x; dsimp only [H]
            have hpos := prod_update_ite hk α (fun j d ↦ x j ^ d) (fun _ ↦ pow_zero _) (m := m)
            have hcp : coordPref k α x =
                (-1 : ℝ) ^ (∑ j : Fin n, if (j : ℕ) < k then α j else 0) *
                  ∏ j : Fin n, if (j : ℕ) < k then x j ^ α j else 1 := by
              simp only [coordPref, ← Finset.prod_pow_eq_pow_sum, ← Finset.prod_mul_distrib]
              exact Finset.prod_congr rfl fun j _ ↦ by
                split_ifs
                · rw [← mul_pow]; simp
                · simp
            simp only [pow_zero] at hpos
            rw [sum_update_mul_eq, neg_add, Real.exp_add, hpos, hcp]; ring
          rw [hsign]
          exact (hint β (Function.update u i t) (hball_sub (hupdate_mem t ht))).const_mul _
        have hdom_H : ∀ m : ℕ, ∃ B : (Fin n → ℝ) → ℝ, IntegrableOn B I ∧
            ∀ t ∈ Metric.ball (u i) ε, ∀ x ∈ I,
              ‖(-x i) ^ (m + 1) * Real.exp (-(t * x i)) * H x‖ ≤ B x := by
          intro m
          let β : Fin n → ℕ :=
            Function.update (fun j : Fin n ↦ if (j : ℕ) < k then α j else 0) i (m + 1)
          obtain ⟨B, hBint, hBbound⟩ := hB β
          refine ⟨B, hBint, fun t ht x hx ↦ ?_⟩
          have heq_norm : (-x i) ^ (m + 1) * Real.exp (-(t * x i)) * H x =
              (∏ j : Fin n, (-x j) ^ β j) *
                Real.exp (-(∑ j : Fin n, (Function.update u i t) j * x j)) := by
            dsimp only [H]
            have hneg :=
              prod_update_ite hk α (fun j d ↦ (-x j) ^ d) (fun _ ↦ pow_zero _) (m := m + 1)
            simp only [pow_zero] at hneg
            rw [sum_update_mul_eq, neg_add, Real.exp_add, hneg]; simp [coordPref, i]; ring
          rw [heq_norm]
          exact hBbound (Function.update u i t) (hupdate_mem t ht) x hx
        rw [heq_nhds.iteratedDeriv_eq (α i),
          iteratedDeriv_update_setIntegral_exp_neg_sum hI i hint_H hdom_H (α i) (u i)
            (Metric.mem_ball_self hε)]
        refine setIntegral_congr_fun hI fun x _ ↦ ?_
        have hsum : ∑ j : Fin n, u j * x j = u i * x i + ∑ j ∈ Finset.univ.erase i, u j * x j :=
          (Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i)).symm
        have hpref_succ : coordPref (k + 1) α x = (-x i) ^ α i * coordPref k α x := by
          have h1 :=
            prod_update_ite hk α (fun j d ↦ (-x j) ^ d) (fun _ ↦ pow_zero _) (m := α i)
          simp only [pow_zero] at h1
          have h2 : coordPref (k + 1) α x = ∏ j : Fin n, (-x j) ^
              Function.update (fun j : Fin n ↦ if (j : ℕ) < k then α j else 0) i (α i) j :=
            Finset.prod_congr rfl fun j _ ↦ by
              by_cases hji : j = i
              · subst hji; simp [i]
              · have hne : (j : ℕ) ≠ k := fun h ↦ hji (Fin.ext h)
                have hiff : (j : ℕ) < k + 1 ↔ (j : ℕ) < k := by omega
                simp [Function.update_of_ne hji, hiff]
          rw [h2, h1]; rfl
        dsimp only [H]; rw [hsum, neg_add, Real.exp_add, hpref_succ]; ring
      · rw [ih u hu]
        refine setIntegral_congr_fun hI fun x _ ↦ ?_
        simp only [coordPref]; congr 1
        refine Finset.prod_congr rfl fun j _ ↦ ?_
        have hj : (j : ℕ) < k := lt_of_lt_of_le j.isLt (Nat.le_of_not_lt hk)
        have hj' : (j : ℕ) < k + 1 := Nat.lt_succ_of_lt hj
        simp [hj, hj']
  intro u hu
  rw [coordIteratedDeriv_apply, hrec n u hu]
  refine setIntegral_congr_fun hI fun x _ ↦ ?_
  have hp : coordPref n α x = ∏ j : Fin n, (-x j) ^ α j := by
    simp only [coordPref]; exact Finset.prod_congr rfl fun j _ ↦ by simp [j.isLt]
  rw [hp]

/-- General multivariate integration by differentiation over an arbitrary measurable set
`I : Set (Fin n → ℝ)` (`paper2.tex:414`). -/
theorem pseudoDiffOpPi_laplace_set {n : ℕ} {I : Set (Fin n → ℝ)} (hI : MeasurableSet I)
    {c : (Fin n → ℕ) → ℝ} {u : Fin n → ℝ}
    (hint : ∀ α : Fin n → ℕ, IntegrableOn
      (fun x : Fin n → ℝ ↦ c α * (∏ i : Fin n, x i ^ α i) *
        Real.exp (-(∑ i : Fin n, u i * x i))) I)
    (hsumnorm : Summable fun α : Fin n → ℕ ↦ ∫ x in I,
      ‖c α * (∏ i : Fin n, x i ^ α i) * Real.exp (-(∑ i : Fin n, u i * x i))‖)
    (hderiv : ∀ α : Fin n → ℕ,
      coordIteratedDeriv α (fun w : Fin n → ℝ ↦ ∫ x in I, Real.exp (-(∑ i : Fin n, w i * x i))) u =
        ∫ x in I, (∏ i : Fin n, (-x i) ^ α i) * Real.exp (-(∑ i : Fin n, u i * x i))) :
    ∫ x in I, (∑' α : Fin n → ℕ, c α * ∏ i : Fin n, x i ^ α i) *
        Real.exp (-(∑ i : Fin n, u i * x i)) =
      pseudoDiffOpPi c (fun w : Fin n → ℝ ↦ ∫ x in I, Real.exp (-(∑ i : Fin n, w i * x i))) u := by
  have htsum : (∫ x in I, ∑' α : Fin n → ℕ,
      c α * (∏ i : Fin n, x i ^ α i) * Real.exp (-(∑ i : Fin n, u i * x i))) =
      ∑' α : Fin n → ℕ, ∫ x in I,
        c α * (∏ i : Fin n, x i ^ α i) * Real.exp (-(∑ i : Fin n, u i * x i)) :=
    (MeasureTheory.integral_tsum_of_summable_integral_norm hint hsumnorm).symm
  have hcongr1 : (fun x : Fin n → ℝ ↦
      (∑' α : Fin n → ℕ, c α * ∏ i : Fin n, x i ^ α i) *
        Real.exp (-(∑ i : Fin n, u i * x i))) =
      fun x : Fin n → ℝ ↦ ∑' α : Fin n → ℕ,
        c α * (∏ i : Fin n, x i ^ α i) * Real.exp (-(∑ i : Fin n, u i * x i)) := by
    ext x; rw [← tsum_mul_right]
  rw [hcongr1, htsum, pseudoDiffOpPi_apply]
  refine tsum_congr fun α ↦ ?_
  rw [hderiv α, ← integral_const_mul, ← integral_const_mul]
  refine setIntegral_congr_fun hI fun x _ ↦ ?_
  rw [← mul_assoc ((-1 : ℝ) ^ (∑ i : Fin n, α i)), neg_one_pow_sum_mul_prod_neg]; ring

/-- Dominated-convergence `u → 0` limit for multivariate Laplace integrals on subsets of `[0, ∞)^n`
(`paper2.tex:419`). -/
theorem tendsto_laplace_set_nhdsWithin_zero {n : ℕ} {I : Set (Fin n → ℝ)} (hI : MeasurableSet I)
    (hI_sub : I ⊆ Set.univ.pi (fun _ : Fin n ↦ Ici (0 : ℝ))) {f : (Fin n → ℝ) → ℝ}
    (hf : IntegrableOn f I) :
    Tendsto (fun u : Fin n → ℝ ↦ ∫ x in I, f x * Real.exp (-(∑ i : Fin n, u i * x i)))
      (𝓝[Set.univ.pi (fun _ : Fin n ↦ Ioi (0 : ℝ))] 0) (𝓝 (∫ x in I, f x)) := by
  refine MeasureTheory.tendsto_integral_filter_of_dominated_convergence (fun x ↦ ‖f x‖)
    ?_ ?_ hf.norm ?_
  · filter_upwards [self_mem_nhdsWithin] with u _
    exact hf.aestronglyMeasurable.mul (Continuous.aestronglyMeasurable (by fun_prop))
  · filter_upwards [self_mem_nhdsWithin] with u hu
    filter_upwards [ae_restrict_mem hI] with x hx
    have hsum_nonneg : 0 ≤ ∑ i : Fin n, u i * x i := Finset.sum_nonneg fun i _ ↦
      mul_nonneg (mem_Ioi.mp (hu i (mem_univ i))).le (mem_Ici.mp ((hI_sub hx) i (mem_univ i)))
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _), Real.norm_eq_abs]
    exact mul_le_of_le_one_right (abs_nonneg _)
      (Real.exp_le_one_iff.mpr (neg_nonpos.mpr hsum_nonneg))
  · filter_upwards with x
    simpa using (tendsto_const_nhds (x := f x)).mul
      (((Real.continuous_exp.comp (show Continuous fun u : Fin n → ℝ ↦
        -(∑ i : Fin n, u i * x i) by fun_prop)).tendsto 0).mono_left nhdsWithin_le_nhds)

/-- Multivariate `u → 0` limit for the pseudo-differential operator formulation (`paper2.tex:419`)
over the punctured orthant neighborhood `(0, δ)^n`. -/
theorem tendsto_pseudoDiffOpPi_laplace_set {n : ℕ} {I : Set (Fin n → ℝ)} (hI : MeasurableSet I)
    (hI_sub : I ⊆ Set.univ.pi (fun _ : Fin n ↦ Ici (0 : ℝ))) {c : (Fin n → ℕ) → ℝ} {δ : ℝ}
    (hδ : 0 < δ)
    (hf : IntegrableOn (fun x : Fin n → ℝ ↦ ∑' α : Fin n → ℕ, c α * ∏ i : Fin n, x i ^ α i) I)
    (hint : ∀ β : Fin n → ℕ, ∀ w ∈ Set.univ.pi (fun _ : Fin n ↦ Ioo (0 : ℝ) δ),
      IntegrableOn (fun x : Fin n → ℝ ↦
        (∏ j : Fin n, x j ^ β j) * Real.exp (-(∑ j : Fin n, w j * x j))) I)
    (hsumnorm : ∀ u ∈ Set.univ.pi (fun _ : Fin n ↦ Ioo (0 : ℝ) δ),
      Summable fun α : Fin n → ℕ ↦ ∫ x in I,
        ‖c α * (∏ i : Fin n, x i ^ α i) * Real.exp (-(∑ i : Fin n, u i * x i))‖) :
    Tendsto
      (fun u : Fin n → ℝ ↦
        pseudoDiffOpPi c (fun w : Fin n → ℝ ↦ ∫ x in I, Real.exp (-(∑ i : Fin n, w i * x i))) u)
      (𝓝[Set.univ.pi (fun _ : Fin n ↦ Ioo (0 : ℝ) δ)] 0)
      (𝓝 (∫ x in I, ∑' α : Fin n → ℕ, c α * ∏ i : Fin n, x i ^ α i)) := by
  let U : Set (Fin n → ℝ) := Set.univ.pi (fun _ : Fin n ↦ Ioo (0 : ℝ) δ)
  have hU_sub : U ⊆ Set.univ.pi (fun _ : Fin n ↦ Ioi (0 : ℝ)) :=
    fun u hu i _ ↦ mem_Ioi.mpr (hu i (mem_univ i)).1
  have hdom : ∀ u₀ ∈ U, ∃ ε > 0, Metric.ball u₀ ε ⊆ U ∧
      ∀ β : Fin n → ℕ, ∃ B : (Fin n → ℝ) → ℝ, IntegrableOn B I ∧
        ∀ w ∈ Metric.ball u₀ ε, ∀ x ∈ I,
          ‖(∏ j : Fin n, (-x j) ^ β j) * Real.exp (-(∑ j : Fin n, w j * x j))‖ ≤ B x := by
    intro u₀ hu₀
    rcases isEmpty_or_nonempty (Fin n) with hEmpty | hNonempty
    · refine ⟨1, one_pos, fun w _ i _ ↦ hEmpty.elim i, fun β ↦ ⟨fun x ↦
          (∏ j : Fin n, x j ^ β j) * Real.exp (-(∑ j : Fin n, u₀ j * x j)),
        hint β u₀ hu₀, fun w _ x _ ↦ ?_⟩⟩
      have hw : w = u₀ := Subsingleton.elim w u₀
      dsimp only
      simp [hw, Finset.univ_eq_empty]
    · have hne : (Finset.univ : Finset (Fin n)).Nonempty := Finset.univ_nonempty
      let r : Fin n → ℝ := fun j ↦ min (u₀ j / 2) ((δ - u₀ j) / 2)
      have hr_pos : ∀ j : Fin n, 0 < r j := fun j ↦
        lt_min (half_pos (hu₀ j (mem_univ j)).1) (half_pos (sub_pos.mpr (hu₀ j (mem_univ j)).2))
      let ε : ℝ := Finset.univ.inf' hne r
      have hε : 0 < ε := (Finset.lt_inf'_iff hne).mpr fun j _ ↦ hr_pos j
      have hball_sub : Metric.ball u₀ ε ⊆ U := by
        intro w hw j _
        have hj : dist (w j) (u₀ j) < r j :=
          lt_of_le_of_lt (dist_le_pi_dist w u₀ j)
            (lt_of_lt_of_le (Metric.mem_ball.mp hw) (Finset.inf'_le r (Finset.mem_univ j)))
        rw [Real.dist_eq, abs_lt] at hj
        have h1 : u₀ j / 2 < w j := by linarith [hj.1, min_le_left (u₀ j / 2) ((δ - u₀ j) / 2)]
        have h2 : w j < δ := by linarith [hj.2, min_le_right (u₀ j / 2) ((δ - u₀ j) / 2),
          (hu₀ j (mem_univ j)).2]
        exact ⟨lt_trans (half_pos (hu₀ j (mem_univ j)).1) h1, h2⟩
      let w₀ : Fin n → ℝ := fun j ↦ u₀ j / 2
      have hw₀ : w₀ ∈ U := fun j _ ↦
        ⟨half_pos (hu₀ j (mem_univ j)).1,
          by dsimp only [w₀]; linarith [(hu₀ j (mem_univ j)).1, (hu₀ j (mem_univ j)).2]⟩
      refine ⟨ε, hε, hball_sub, fun β ↦ ⟨fun x ↦
          (∏ j : Fin n, x j ^ β j) * Real.exp (-(∑ j : Fin n, w₀ j * x j)),
        hint β w₀ hw₀, fun w hw x hx ↦ ?_⟩⟩
      have hle_w : ∀ j : Fin n, w₀ j ≤ w j := fun j ↦ by
        have hj : dist (w j) (u₀ j) < r j :=
          lt_of_le_of_lt (dist_le_pi_dist w u₀ j)
            (lt_of_lt_of_le (Metric.mem_ball.mp hw) (Finset.inf'_le r (Finset.mem_univ j)))
        rw [Real.dist_eq, abs_lt] at hj
        dsimp only [w₀]; linarith [hj.1, min_le_left (u₀ j / 2) ((δ - u₀ j) / 2)]
      have hx_nn : ∀ j : Fin n, 0 ≤ x j := fun j ↦ mem_Ici.mp (hI_sub hx j (mem_univ j))
      have hsum_le : ∑ j : Fin n, w₀ j * x j ≤ ∑ j : Fin n, w j * x j :=
        Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_right (hle_w j) (hx_nn j)
      have hprod_eq : |∏ j : Fin n, (-x j) ^ β j| = ∏ j : Fin n, x j ^ β j := by
        rw [Finset.abs_prod]
        exact Finset.prod_congr rfl fun j _ ↦ by rw [abs_pow, abs_neg, abs_of_nonneg (hx_nn j)]
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _), hprod_eq]
      exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (neg_le_neg hsum_le))
        (Finset.prod_nonneg fun j _ ↦ pow_nonneg (hx_nn j) _)
  have hderiv := coordIteratedDeriv_setIntegral_exp_neg_sum hI hint hdom
  refine ((tendsto_laplace_set_nhdsWithin_zero hI hI_sub hf).mono_left
    (nhdsWithin_mono 0 hU_sub)).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with u hu
  have hint_c : ∀ α : Fin n → ℕ, IntegrableOn
      (fun x : Fin n → ℝ ↦ c α * (∏ i : Fin n, x i ^ α i) *
        Real.exp (-(∑ i : Fin n, u i * x i))) I := fun α ↦ by
    have hmul : (fun x : Fin n → ℝ ↦ c α * (∏ i : Fin n, x i ^ α i) *
          Real.exp (-(∑ i : Fin n, u i * x i))) =
        fun x : Fin n → ℝ ↦ c α * ((∏ i : Fin n, x i ^ α i) *
          Real.exp (-(∑ i : Fin n, u i * x i))) := by ext x; ring
    rw [hmul]; exact (hint α u hu).const_mul (c α)
  exact pseudoDiffOpPi_laplace_set hI hint_c (hsumnorm u hu) (fun α ↦ hderiv α u hu)

/-- The punctured orthant box `(0, δ)^n` accumulates at `0` for all `n : ℕ` and `0 < δ`,
confirming `tendsto_pseudoDiffOpPi_laplace_set` is never vacuously trivial. -/
theorem neBot_nhdsWithin_pi_Ioo_zero (n : ℕ) {δ : ℝ} (hδ : 0 < δ) :
    (𝓝[Set.univ.pi (fun _ : Fin n ↦ Ioo (0 : ℝ) δ)] (0 : Fin n → ℝ)).NeBot := by
  rw [← mem_closure_iff_nhdsWithin_neBot, Metric.mem_closure_iff]
  intro ε hε
  let t : ℝ := min (ε / 2) (δ / 2)
  have ht_pos : 0 < t := lt_min (half_pos hε) (half_pos hδ)
  refine ⟨fun _ ↦ t, fun _ _ ↦ ⟨ht_pos, lt_of_le_of_lt (min_le_right _ _) (half_lt_self hδ)⟩, ?_⟩
  rw [dist_pi_lt_iff hε]
  intro i; rw [Real.dist_eq, Pi.zero_apply, zero_sub, abs_neg, abs_of_pos ht_pos]
  exact lt_of_le_of_lt (min_le_left _ _) (half_lt_self hε)

end Tensorization

/-! ### Section 4.2: Rotational Invariance -/

section RotationalInvariance

/-- Scaling identity for radial exponential integrals (`paper2.tex:434`):
for `0 < u`, `∫ x : ℝⁿ, exp (-(u * ‖x‖)) = u ^ (-n) * ∫ y : ℝⁿ, exp (-‖y‖)`. -/
theorem integral_exp_neg_mul_norm_eq_zpow (n : ℕ) {u : ℝ} (hu : 0 < u) :
    ∫ x : EuclideanSpace ℝ (Fin n), Real.exp (-(u * ‖x‖)) =
      u ^ (-(n : ℤ)) * ∫ y : EuclideanSpace ℝ (Fin n), Real.exp (-‖y‖) := by
  have h : (fun x : EuclideanSpace ℝ (Fin n) ↦ Real.exp (-(u * ‖x‖))) =
      fun x ↦ Real.exp (-‖u • x‖) := by
    ext x; rw [norm_smul, Real.norm_of_nonneg hu.le]
  rw [h, Measure.integral_comp_smul_of_nonneg (μ := volume)
      (f := fun y : EuclideanSpace ℝ (Fin n) ↦ Real.exp (-‖y‖)) (hR := hu.le),
    finrank_euclideanSpace_fin, smul_eq_mul, zpow_neg, zpow_natCast]

private lemma natCast_mul_volume_real_unitBall {n : ℕ} (hn : 0 < n) :
    (n : ℝ) * volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1) =
      2 * Real.pi ^ ((n : ℝ) / 2) / Real.Gamma ((n : ℝ) / 2) := by
  have hnh : 0 < (n : ℝ) / 2 := div_pos (Nat.cast_pos.mpr hn) two_pos
  have hΓ : Real.Gamma ((n : ℝ) / 2) ≠ 0 := (Real.Gamma_pos_of_pos hnh).ne'
  rw [TauCeti.volume_real_unitBall, finrank_euclideanSpace_fin, Real.Gamma_add_one hnh.ne']
  field_simp [hΓ, (Nat.cast_pos.mpr hn).ne']

private lemma nontrivial_euclideanSpace_of_pos {n : ℕ} (hn : 0 < n) :
    Nontrivial (EuclideanSpace ℝ (Fin n)) :=
  ⟨⟨EuclideanSpace.single ⟨0, hn⟩ (1 : ℝ), 0, fun h ↦ by
    have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin n) ↦ v ⟨0, hn⟩) h
    simp at h0⟩⟩

/-- Surface measure of the unit sphere `S^{n-1}` in `EuclideanSpace ℝ (Fin n)` (`n ≥ 1`). -/
theorem toSphere_real_euclideanSpace_univ {n : ℕ} (hn : 0 < n) :
    (volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere.real Set.univ =
      2 * Real.pi ^ ((n : ℝ) / 2) / Real.Gamma ((n : ℝ) / 2) := by
  have := nontrivial_euclideanSpace_of_pos hn
  rw [Measure.toSphere_real_apply_univ, finrank_euclideanSpace_fin,
    natCast_mul_volume_real_unitBall hn]

/-- Full-space exponential norm integral (`paper2.tex:442-444`):
for `n ≥ 1`, `∫ y : ℝⁿ, exp (-‖y‖) = 2 * π ^ (n / 2) * Γ(n) / Γ(n / 2)`. -/
theorem integral_exp_neg_norm {n : ℕ} (hn : 0 < n) :
    ∫ y : EuclideanSpace ℝ (Fin n), Real.exp (-‖y‖) =
      2 * Real.pi ^ ((n : ℝ) / 2) * Real.Gamma n / Real.Gamma ((n : ℝ) / 2) := by
  have := nontrivial_euclideanSpace_of_pos hn
  rw [MeasureTheory.integral_fun_norm_addHaar (μ := volume) (fun t : ℝ ↦ Real.exp (-t)),
    finrank_euclideanSpace_fin, nsmul_eq_mul, smul_eq_mul, ← mul_assoc,
    natCast_mul_volume_real_unitBall hn]
  have hint : (∫ t in Ioi (0 : ℝ), t ^ (n - 1) • Real.exp (-t)) = ((n - 1)! : ℝ) := by
    simpa [smul_eq_mul, one_mul, one_pow] using
      TauCeti.integral_pow_mul_exp_neg_mul_Ioi (n - 1) one_pos
  have hΓ : Real.Gamma (n : ℝ) = ((n - 1)! : ℝ) := by
    conv_lhs => rw [← Nat.sub_add_cancel hn]
    rw [Nat.cast_add, Nat.cast_one, Real.Gamma_nat_eq_factorial]
  rw [hint, hΓ]; ring

/-- Polar-coordinate reduction for radial functions on `EuclideanSpace ℝ (Fin n)` (`n ≥ 1`). -/
theorem integral_radial_eq {n : ℕ} (hn : 0 < n) (g : ℝ → ℝ) :
    ∫ x : EuclideanSpace ℝ (Fin n), g ‖x‖ =
      (2 * Real.pi ^ ((n : ℝ) / 2) / Real.Gamma ((n : ℝ) / 2)) *
        ∫ t in Ioi (0 : ℝ), t ^ (n - 1) * g t := by
  have := nontrivial_euclideanSpace_of_pos hn
  rw [MeasureTheory.integral_fun_norm_addHaar (μ := volume) g, finrank_euclideanSpace_fin,
    nsmul_eq_mul, smul_eq_mul, ← mul_assoc, natCast_mul_volume_real_unitBall hn]
  simp only [smul_eq_mul]

/-- Closed-ball integrability equivalence for radial functions (`n ≥ 1`). -/
theorem integrableOn_closedBall_norm_iff {n : ℕ} (hn : 0 < n) {r : ℝ} (f : ℝ → ℝ) :
    IntegrableOn (fun x : EuclideanSpace ℝ (Fin n) ↦ f ‖x‖) (Metric.closedBall 0 r) ↔
      IntegrableOn (fun t : ℝ ↦ t ^ (n - 1) * f t) (Ioo 0 r) := by
  have := nontrivial_euclideanSpace_of_pos hn
  have hsphere : volume (Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) r) = 0 :=
    Measure.addHaar_sphere volume 0 r
  rw [← Metric.ball_union_sphere, integrableOn_union,
    and_iff_left (by simp [IntegrableOn, Measure.restrict_eq_zero.mpr hsphere]),
    MeasureTheory.integrableOn_fun_norm_addHaar, finrank_euclideanSpace_fin]
  simp only [smul_eq_mul]

/-- Prudnikov (3.3.2.1) radial reduction on closed balls (`paper2.tex:469`), for `g ‖x‖`. -/
theorem integral_closedBall_radial {n : ℕ} (hn : 0 < n) {r : ℝ} (hr : 0 ≤ r) (g : ℝ → ℝ) :
    ∫ x in Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) r, g ‖x‖ =
      (2 * Real.pi ^ ((n : ℝ) / 2) / Real.Gamma ((n : ℝ) / 2)) *
        ∫ t in (0 : ℝ)..r, t ^ (n - 1) * g t := by
  rw [← integral_indicator measurableSet_closedBall]
  have hind : (fun x : EuclideanSpace ℝ (Fin n) ↦ (Metric.closedBall 0 r).indicator (g ‖·‖) x) =
      fun x ↦ (Iic r).indicator g ‖x‖ := by
    ext x; simp only [indicator, Metric.mem_closedBall, dist_zero_right, mem_Iic]
  rw [hind, integral_radial_eq hn ((Iic r).indicator g)]
  congr 1
  have hmul : (fun t : ℝ ↦ t ^ (n - 1) * (Iic r).indicator g t) =
      (Iic r).indicator (fun t : ℝ ↦ t ^ (n - 1) * g t) := by
    ext t; by_cases ht : t ≤ r <;> simp [ht]
  rw [hmul, setIntegral_indicator measurableSet_Iic, Ioi_inter_Iic,
    intervalIntegral.integral_of_le hr]

/-- Prudnikov (3.3.2.1) radial reduction on closed balls (`paper2.tex:469`), in the squared-norm
form `f (‖x‖ ^ 2)`. -/
theorem integral_closedBall_radial_sq {n : ℕ} (hn : 0 < n) {r : ℝ} (hr : 0 ≤ r) (f : ℝ → ℝ) :
    ∫ x in Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) r, f (‖x‖ ^ 2) =
      (2 * Real.pi ^ ((n : ℝ) / 2) / Real.Gamma ((n : ℝ) / 2)) *
        ∫ t in (0 : ℝ)..r, t ^ (n - 1) * f (t ^ 2) :=
  integral_closedBall_radial hn hr (fun t ↦ f (t ^ 2))

private lemma iteratedDeriv_zpow_neg {n : ℕ} (hn : 0 < n) (k : ℕ) {u : ℝ} (hu : u ≠ 0) :
    iteratedDeriv k (fun w : ℝ ↦ w ^ (-(n : ℤ))) u =
      (-1 : ℝ) ^ k * (((k + n - 1)! : ℝ) / ((n - 1)! : ℝ)) * u ^ (-((k + n : ℕ) : ℤ)) := by
  induction k generalizing u with
  | zero =>
    have hfac : ((n - 1)! : ℝ) ≠ 0 := by positivity
    simp [zpow_neg, hfac]
  | succ k ih =>
    rw [iteratedDeriv_succ]
    have hcongr : iteratedDeriv k (fun w : ℝ ↦ w ^ (-(n : ℤ))) =ᶠ[𝓝 u] fun w : ℝ ↦
        (-1 : ℝ) ^ k * (((k + n - 1)! : ℝ) / ((n - 1)! : ℝ)) * w ^ (-((k + n : ℕ) : ℤ)) :=
      (eventually_ne_nhds hu).mono fun w hw ↦ ih hw
    rw [hcongr.deriv_eq]
    have hd := ((hasDerivAt_zpow (-((k + n : ℕ) : ℤ)) u (Or.inl hu)).const_mul
      ((-1 : ℝ) ^ k * (((k + n - 1)! : ℝ) / ((n - 1)! : ℝ))))
    rw [hd.deriv]
    have hidx : k + n = (k + n - 1) + 1 := by omega
    have hfac : ((k + 1 + n - 1)! : ℝ) = ((k + n : ℕ) : ℝ) * ((k + n - 1)! : ℝ) := by
      have hkn : k + 1 + n - 1 = (k + n - 1) + 1 := by omega
      rw [hkn, Nat.factorial_succ, Nat.cast_mul, ← hidx]
    have hexp : (-((k + n : ℕ) : ℤ) - 1) = -((k + 1 + n : ℕ) : ℤ) := by omega
    rw [hexp, hfac, pow_succ' (-1 : ℝ) k]; simp only [Int.cast_neg, Int.cast_natCast]; ring

/-- Rotationally invariant integration by differentiation (`paper2.tex:448`). -/
theorem pseudoDiffOp_radial_laplace {n : ℕ} (hn : 0 < n) {c : ℕ → ℝ} {u : ℝ} (hu : 0 < u)
    (habs : Summable fun k : ℕ ↦ |c k| * ((k + n - 1)! : ℝ) / u ^ (k + n)) :
    ∫ x : EuclideanSpace ℝ (Fin n), (∑' k : ℕ, c k * ‖x‖ ^ k) * Real.exp (-(u * ‖x‖)) =
      (2 * Real.pi ^ ((n : ℝ) / 2) * Real.Gamma n / Real.Gamma ((n : ℝ) / 2)) *
        pseudoDiffOp c (fun w : ℝ ↦ w ^ (-(n : ℤ))) u := by
  rw [integral_radial_eq hn (fun t ↦ (∑' k : ℕ, c k * t ^ k) * Real.exp (-(u * t)))]
  have hcongr : (∫ t in Ioi (0 : ℝ),
      t ^ (n - 1) * ((∑' k : ℕ, c k * t ^ k) * Real.exp (-(u * t)))) =
      ∫ t in Ioi (0 : ℝ), (∑' k : ℕ, c k * t ^ k) * Real.exp (-(u * t)) * t ^ (n - 1) :=
    setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ by ring
  have hint_all : ∀ m : ℕ, ∀ w ∈ Metric.ball u (u / 2),
      IntegrableOn (fun t : ℝ ↦ t ^ m * Real.exp (-(w * t)) * t ^ (n - 1)) (Ioi 0) := by
    intro m w hw
    have hw0 : 0 < w := by
      have : |w - u| < u / 2 := by simpa [Real.dist_eq] using hw
      linarith [(abs_lt.mp this).1]
    refine (TauCeti.integrableOn_pow_mul_exp_neg_mul_Ioi (m + (n - 1)) hw0).congr
      (.of_forall fun t ↦ by dsimp only; rw [pow_add]; ring)
  have hdom : ∀ m : ℕ, ∃ B : ℝ → ℝ, IntegrableOn B (Ioi 0) ∧
      ∀ w ∈ Metric.ball u (u / 2), ∀ t ∈ Ioi 0,
        ‖(-t) ^ (m + 1) * Real.exp (-(w * t)) * t ^ (n - 1)‖ ≤ B t := fun m ↦ by
    refine ⟨fun t ↦ t ^ (m + 1 + (n - 1)) * Real.exp (-((u / 2) * t)),
      TauCeti.integrableOn_pow_mul_exp_neg_mul_Ioi _ (half_pos hu), fun w hw t ht ↦ ?_⟩
    have ht0 : 0 < t := mem_Ioi.mp ht
    have hw_gt : u / 2 < w := by
      have : |w - u| < u / 2 := by simpa [Real.dist_eq] using hw
      linarith [(abs_lt.mp this).1]
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_pow, abs_neg, abs_of_pos ht0,
      abs_of_pos (Real.exp_pos _), abs_of_nonneg (pow_nonneg ht0.le _)]
    have hexp : Real.exp (-(w * t)) ≤ Real.exp (-((u / 2) * t)) :=
      Real.exp_le_exp.mpr (by nlinarith [ht0.le])
    calc t ^ (m + 1) * Real.exp (-(w * t)) * t ^ (n - 1)
        = t ^ (m + 1) * t ^ (n - 1) * Real.exp (-(w * t)) := by ring
      _ ≤ t ^ (m + 1) * t ^ (n - 1) * Real.exp (-((u / 2) * t)) := by gcongr
      _ = t ^ (m + 1 + (n - 1)) * Real.exp (-((u / 2) * t)) := by
          rw [pow_add t (m + 1) (n - 1)]
  have hderiv := iteratedDeriv_setIntegral_exp_neg_mul measurableSet_Ioi hint_all hdom
  have hint_c (k : ℕ) :
      IntegrableOn (fun t : ℝ ↦ c k * t ^ k * Real.exp (-(u * t)) * t ^ (n - 1)) (Ioi 0) :=
    ((TauCeti.integrableOn_pow_mul_exp_neg_mul_Ioi (k + (n - 1)) hu).const_mul (c k)).congr
      (.of_forall fun t ↦ by dsimp only; rw [pow_add]; ring)
  have hsumnorm : Summable fun k : ℕ ↦
      ∫ t in Ioi (0 : ℝ), ‖c k * t ^ k * Real.exp (-(u * t)) * t ^ (n - 1)‖ := by
    refine habs.congr fun k ↦ ?_
    have heq : EqOn (fun t : ℝ ↦ ‖c k * t ^ k * Real.exp (-(u * t)) * t ^ (n - 1)‖)
        (fun t : ℝ ↦ |c k| * (t ^ (k + n - 1) * Real.exp (-(u * t)))) (Ioi 0) := fun t ht ↦ by
      have ht0 : 0 < t := mem_Ioi.mp ht
      have hkn : k + (n - 1) = k + n - 1 := by omega
      dsimp only
      rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_mul, abs_of_nonneg (pow_nonneg ht0.le _),
        abs_of_pos (Real.exp_pos _), abs_of_nonneg (pow_nonneg ht0.le _), ← hkn, pow_add]; ring
    rw [setIntegral_congr_fun measurableSet_Ioi heq, integral_const_mul,
      TauCeti.integral_pow_mul_exp_neg_mul_Ioi (k + n - 1) hu, show k + n - 1 + 1 = k + n by omega]
    ring
  have hlap := pseudoDiffOp_laplace_set measurableSet_Ioi hint_c hsumnorm
    (fun k ↦ hderiv k u (Metric.mem_ball_self (half_pos hu)))
  have hev : (fun w : ℝ ↦ ∫ t in Ioi (0 : ℝ), Real.exp (-(w * t)) * t ^ (n - 1)) =ᶠ[𝓝 u]
      fun w : ℝ ↦ ((n - 1)! : ℝ) * w ^ (-(n : ℤ)) := by
    filter_upwards [Ioi_mem_nhds hu] with w hw
    have hw_eq : (∫ t in Ioi (0 : ℝ), Real.exp (-(w * t)) * t ^ (n - 1)) =
        ∫ t in Ioi (0 : ℝ), t ^ (n - 1) * Real.exp (-(w * t)) :=
      setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ by ring
    rw [hw_eq, TauCeti.integral_pow_mul_exp_neg_mul_Ioi (n - 1) hw,
      show n - 1 + 1 = n by omega, div_eq_mul_inv, zpow_neg, zpow_natCast, mul_comm]
  have hΓ : Real.Gamma (n : ℝ) = ((n - 1)! : ℝ) := by
    conv_lhs => rw [← Nat.sub_add_cancel hn]
    rw [Nat.cast_add, Nat.cast_one, Real.Gamma_nat_eq_factorial]
  rw [hcongr, hlap, pseudoDiffOp_congr_eventuallyEq (c := c) hev]
  simp only [pseudoDiffOp_apply, iteratedDeriv_const_mul_field, smul_eq_mul]
  rw [hΓ]
  have hpull : (∑' k : ℕ, c k * ((-1 : ℝ) ^ k * (((n - 1)! : ℝ) *
      iteratedDeriv k (fun w ↦ w ^ (-(n : ℤ))) u))) =
      ((n - 1)! : ℝ) * ∑' k : ℕ, c k * ((-1 : ℝ) ^ k *
        iteratedDeriv k (fun w ↦ w ^ (-(n : ℤ))) u) := by
    rw [← tsum_mul_left]
    exact tsum_congr fun k ↦ by ring
  rw [hpull]; ring

/-- Operator form of radial integration by differentiation (`paper2.tex:429`):
`∫ x, f ‖x‖ e^{-u‖x‖} = f(-∂_u) ∫ x, e^{-u‖x‖}`. -/
theorem pseudoDiffOp_radial_laplace_integral {n : ℕ} (hn : 0 < n) {c : ℕ → ℝ} {u : ℝ} (hu : 0 < u)
    (habs : Summable fun k : ℕ ↦ |c k| * ((k + n - 1)! : ℝ) / u ^ (k + n)) :
    ∫ x : EuclideanSpace ℝ (Fin n), (∑' k : ℕ, c k * ‖x‖ ^ k) * Real.exp (-(u * ‖x‖)) =
      pseudoDiffOp c (fun w : ℝ ↦ ∫ x : EuclideanSpace ℝ (Fin n), Real.exp (-(w * ‖x‖))) u := by
  rw [pseudoDiffOp_radial_laplace hn hu habs]
  have hev : (fun w : ℝ ↦ ∫ x : EuclideanSpace ℝ (Fin n), Real.exp (-(w * ‖x‖))) =ᶠ[𝓝 u]
      fun w : ℝ ↦ (2 * Real.pi ^ ((n : ℝ) / 2) * Real.Gamma n / Real.Gamma ((n : ℝ) / 2)) *
        w ^ (-(n : ℤ)) := by
    filter_upwards [Ioi_mem_nhds hu] with w hw
    rw [integral_exp_neg_mul_norm_eq_zpow n hw, integral_exp_neg_norm hn, mul_comm]
  rw [pseudoDiffOp_congr_eventuallyEq (c := c) hev]
  simp only [pseudoDiffOp_apply, iteratedDeriv_const_mul_field, smul_eq_mul]
  let M : ℝ := 2 * Real.pi ^ ((n : ℝ) / 2) * Real.Gamma n / Real.Gamma ((n : ℝ) / 2)
  have hpull : (∑' k : ℕ, c k * ((-1 : ℝ) ^ k *
      (M * iteratedDeriv k (fun w ↦ w ^ (-(n : ℤ))) u))) =
      M * ∑' k : ℕ, c k * ((-1 : ℝ) ^ k * iteratedDeriv k (fun w ↦ w ^ (-(n : ℤ))) u) := by
    rw [← tsum_mul_left]
    exact tsum_congr fun k ↦ by ring
  exact hpull.symm

/-- Dominated-convergence `u → 0⁺` limit for radial Laplace integrals (`paper2.tex:452`). -/
theorem tendsto_radial_laplace_nhdsGT_zero {n : ℕ} {f : ℝ → ℝ}
    (hf : Integrable (fun x : EuclideanSpace ℝ (Fin n) ↦ f ‖x‖)) :
    Tendsto (fun u : ℝ ↦ ∫ x : EuclideanSpace ℝ (Fin n), f ‖x‖ * Real.exp (-(u * ‖x‖)))
      (𝓝[>] 0) (𝓝 (∫ x : EuclideanSpace ℝ (Fin n), f ‖x‖)) := by
  refine MeasureTheory.tendsto_integral_filter_of_dominated_convergence (fun x ↦ ‖f ‖x‖‖)
    ?_ ?_ hf.norm ?_
  · filter_upwards [self_mem_nhdsWithin] with u _
    exact hf.aestronglyMeasurable.mul (Continuous.aestronglyMeasurable (by fun_prop))
  · filter_upwards [self_mem_nhdsWithin] with u hu
    filter_upwards with x
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _), Real.norm_eq_abs]
    exact mul_le_of_le_one_right (abs_nonneg _)
      (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg (mem_Ioi.mp hu).le (norm_nonneg x))))
  · filter_upwards with x
    simpa using (tendsto_const_nhds (x := f ‖x‖)).mul
      (((Real.continuous_exp.comp (show Continuous fun u : ℝ ↦ -(u * ‖x‖) by
        fun_prop)).tendsto 0).mono_left nhdsWithin_le_nhds)

/-- Radial `u → 0⁺` operator limit (`paper2.tex:452`). -/
theorem tendsto_pseudoDiffOp_radial_laplace_nhdsGT_zero {n : ℕ} (hn : 0 < n) {c : ℕ → ℝ} {δ : ℝ}
    (hδ : 0 < δ)
    (hf : Integrable (fun x : EuclideanSpace ℝ (Fin n) ↦ ∑' k : ℕ, c k * ‖x‖ ^ k))
    (habs : ∀ u ∈ Ioo 0 δ, Summable fun k : ℕ ↦ |c k| * ((k + n - 1)! : ℝ) / u ^ (k + n)) :
    Tendsto (fun u : ℝ ↦ (2 * Real.pi ^ ((n : ℝ) / 2) * Real.Gamma n / Real.Gamma ((n : ℝ) / 2)) *
        pseudoDiffOp c (fun w : ℝ ↦ w ^ (-(n : ℤ))) u) (𝓝[>] 0)
      (𝓝 (∫ x : EuclideanSpace ℝ (Fin n), ∑' k : ℕ, c k * ‖x‖ ^ k)) := by
  refine (tendsto_radial_laplace_nhdsGT_zero (f := fun t ↦ ∑' k : ℕ, c k * t ^ k) hf).congr' ?_
  filter_upwards [Ioo_mem_nhdsGT hδ] with u hu
  exact pseudoDiffOp_radial_laplace hn hu.1 (habs u hu)

/-- Radial sinc integral `I_n = lim_{r → ∞} ∫_{‖x‖ ≤ r} sin ‖x‖ / ‖x‖^n dx` (`paper2.tex:456`). -/
noncomputable def radialSincIntegral (n : ℕ) : ℝ :=
  limUnder atTop fun r : ℝ ↦
    ∫ x in Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) r, Real.sin ‖x‖ / ‖x‖ ^ n

theorem radialSincIntegral_def (n : ℕ) :
    radialSincIntegral n = limUnder atTop fun r : ℝ ↦
      ∫ x in Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) r, Real.sin ‖x‖ / ‖x‖ ^ n := by rfl

/-- Convergence and value of the truncated ball integrals for `I_n` (`paper2.tex:464, 469`). -/
theorem tendsto_integral_closedBall_sin_div_norm_pow {n : ℕ} (hn : 0 < n) :
    Tendsto (fun r : ℝ ↦
        ∫ x in Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) r, Real.sin ‖x‖ / ‖x‖ ^ n)
      atTop (𝓝 (Real.pi ^ ((n : ℝ) / 2 + 1) / Real.Gamma ((n : ℝ) / 2))) := by
  have hev : (fun r : ℝ ↦
      ∫ x in Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) r, Real.sin ‖x‖ / ‖x‖ ^ n) =ᶠ[atTop]
      fun r : ℝ ↦ (2 * Real.pi ^ ((n : ℝ) / 2) / Real.Gamma ((n : ℝ) / 2)) *
        ∫ t in (0 : ℝ)..r, Real.sin t / t := by
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with r hr
    rw [integral_closedBall_radial hn hr (fun t ↦ Real.sin t / t ^ n)]
    congr 1
    rw [intervalIntegral.integral_of_le hr, intervalIntegral.integral_of_le hr]
    refine setIntegral_congr_fun measurableSet_Ioc fun t ht ↦ ?_
    have ht0 : 0 < t := ht.1
    have htn : t ^ n = t ^ (n - 1) * t := by
      rw [← pow_succ, Nat.sub_add_cancel hn]
    rw [htn]; field_simp [ht0.ne']
  have hlim : Tendsto (fun r : ℝ ↦
      (2 * Real.pi ^ ((n : ℝ) / 2) / Real.Gamma ((n : ℝ) / 2)) *
        ∫ t in (0 : ℝ)..r, Real.sin t / t) atTop
      (𝓝 ((2 * Real.pi ^ ((n : ℝ) / 2) / Real.Gamma ((n : ℝ) / 2)) * (Real.pi / 2))) :=
    TauCeti.Contour.tendsto_integral_sin_div_atTop.const_mul _
  have hval : (2 * Real.pi ^ ((n : ℝ) / 2) / Real.Gamma ((n : ℝ) / 2)) * (Real.pi / 2) =
      Real.pi ^ ((n : ℝ) / 2 + 1) / Real.Gamma ((n : ℝ) / 2) := by
    rw [Real.rpow_add Real.pi_pos, Real.rpow_one]; ring
  rw [hval] at hlim
  exact hlim.congr' hev.symm

/-- Closed-form evaluation `I_n = π^(n/2 + 1) / Γ(n/2)` for `n ≥ 1` (`paper2.tex:464`). -/
theorem radialSincIntegral_eq {n : ℕ} (hn : 0 < n) :
    radialSincIntegral n = Real.pi ^ ((n : ℝ) / 2 + 1) / Real.Gamma ((n : ℝ) / 2) :=
  (tendsto_integral_closedBall_sin_div_norm_pow hn).limUnder_eq

private lemma complex_log_sub_div_two_I {u : ℝ} (hu : 0 < u) :
    (Complex.log ((u : ℂ) + Complex.I) - Complex.log ((u : ℂ) - Complex.I)) / (2 * Complex.I) =
      ((Real.pi / 2 - Real.arctan u : ℝ) : ℂ) := by
  let z : ℂ := (u : ℂ) + Complex.I
  have hconj : (u : ℂ) - Complex.I = starRingEnd ℂ z := by apply Complex.ext <;> simp [z]
  have hz_re : 0 < z.re := by simpa [z] using hu
  have hz_ne : z ≠ 0 := fun h ↦ hz_re.ne' (congrArg Complex.re h)
  have hnorm_gt : 1 < ‖z‖ := by
    rw [← Real.sqrt_sq (norm_nonneg z), ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    have : 1 < z.re * z.re + z.im * z.im := by simp [z]; nlinarith
    exact Real.lt_sqrt_of_sq_lt (by simpa using this)
  have harg_mem : z.arg ∈ Ioo (-(Real.pi / 2)) (Real.pi / 2) := by
    rw [Complex.arg_of_re_nonneg hz_re.le]
    have hlt1 : z.im / ‖z‖ < 1 := by
      rw [show z.im = 1 by simp [z]]
      exact (div_lt_one (zero_lt_one.trans hnorm_gt)).mpr hnorm_gt
    have hgt_neg1 : -1 < z.im / ‖z‖ := by
      have : 0 < z.im / ‖z‖ := by rw [show z.im = 1 by simp [z]]; positivity
      linarith
    exact ⟨Real.neg_pi_div_two_lt_arcsin.mpr hgt_neg1, Real.arcsin_lt_pi_div_two.mpr hlt1⟩
  have htan : Real.tan z.arg = u⁻¹ := by simp [Complex.tan_arg, z, one_div]
  have harg_eq : z.arg = Real.pi / 2 - Real.arctan u := by
    rw [← Real.arctan_inv_of_pos hu, Real.arctan_eq_of_tan_eq htan harg_mem]
  have harg_ne_pi : z.arg ≠ Real.pi := by linarith [harg_mem.2, Real.pi_pos]
  have hlog_sub : Complex.log z - Complex.log (starRingEnd ℂ z) =
      (2 * z.arg : ℝ) * Complex.I := by
    apply Complex.ext
    · simp [Complex.log_re]
    · simp [Complex.log_im, Complex.arg_conj, harg_ne_pi]; ring
  rw [hconj, hlog_sub, ← harg_eq]
  have hI : (2 * Complex.I : ℂ) ≠ 0 := by simp [Complex.I_ne_zero]
  push_cast; field_simp [hI]

/-- Half-line Laplace transform of `sin t / t` for `u > 0`: `∫_0^∞ (sin t / t) e^{-u t} dt =
π / 2 - arctan u`. -/
theorem integral_Ioi_sin_div_mul_exp_neg_mul {u : ℝ} (hu : 0 < u) :
    ∫ t in Ioi (0 : ℝ), (Real.sin t / t) * Real.exp (-(u * t)) = Real.pi / 2 - Real.arctan u := by
  let F : ℝ → ℝ := fun w ↦ ∫ t in Ioi (0 : ℝ), (Real.sin t / t) * Real.exp (-(w * t))
  let G : ℝ → ℝ := fun w ↦ F w - (Real.pi / 2 - Real.arctan w)
  have hint (w : ℝ) (hw : 0 < w) :
      IntegrableOn (fun t : ℝ ↦ (Real.sin t / t) * Real.exp (-(w * t))) (Ioi 0) := by
    refine (TauCeti.integrableOn_pow_mul_exp_neg_mul_Ioi 0 hw).mono' (by fun_prop) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have ht0 : 0 < t := mem_Ioi.mp ht
    simp only [Real.norm_eq_abs, pow_zero, one_mul, abs_mul, abs_of_pos (Real.exp_pos _)]
    refine mul_le_of_le_one_left (Real.exp_pos _).le ?_
    rw [abs_div, abs_of_pos ht0, div_le_one ht0]
    exact (Real.abs_sin_le_abs (x := t)).trans_eq (abs_of_pos ht0)
  have hderiv : ∀ w ∈ Ioi (0 : ℝ), HasDerivAt G 0 w := by
    intro w hw
    have hw0 : 0 < w := mem_Ioi.mp hw
    have hball : Metric.ball w (w / 2) ∈ 𝓝 w :=
      Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self (half_pos hw0))
    have hF_meas : ∀ᶠ s in 𝓝 w,
        AEStronglyMeasurable (fun t : ℝ ↦ (Real.sin t / t) * Real.exp (-(s * t)))
          (volume.restrict (Ioi 0)) :=
      Filter.Eventually.mono hball fun s hs ↦ by
        have hs0 : 0 < s := by
          have : |s - w| < w / 2 := by simpa [Real.dist_eq] using hs
          linarith [(abs_lt.mp this).1]
        exact (hint s hs0).aestronglyMeasurable
    have hF'_meas : AEStronglyMeasurable
        (fun t : ℝ ↦ -(Real.sin t * Real.exp (-(w * t)))) (volume.restrict (Ioi 0)) :=
      Continuous.aestronglyMeasurable (by fun_prop)
    have h_bound : ∀ᵐ t ∂(volume.restrict (Ioi 0)), ∀ s ∈ Metric.ball w (w / 2),
        ‖-(Real.sin t * Real.exp (-(s * t)))‖ ≤ Real.exp (-((w / 2) * t)) := by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht s hs
      have ht0 : 0 < t := mem_Ioi.mp ht
      have hs_gt : w / 2 < s := by
        have : |s - w| < w / 2 := by simpa [Real.dist_eq] using hs
        linarith [(abs_lt.mp this).1]
      rw [norm_neg, Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
      exact (mul_le_of_le_one_left (Real.exp_pos _).le (Real.abs_sin_le_one t)).trans
        (Real.exp_le_exp.mpr (by nlinarith [ht0.le]))
    have h_diff : ∀ᵐ t ∂(volume.restrict (Ioi 0)), ∀ s ∈ Metric.ball w (w / 2),
        HasDerivAt (fun r : ℝ ↦ (Real.sin t / t) * Real.exp (-(r * t)))
          (-(Real.sin t * Real.exp (-(s * t)))) s := by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht s _
      have ht0 : 0 < t := mem_Ioi.mp ht
      have hd : HasDerivAt (fun r : ℝ ↦ Real.exp (-(r * t))) (Real.exp (-(s * t)) * (-t)) s := by
        simpa [neg_mul] using ((hasDerivAt_id s).mul_const t).neg.exp
      convert hd.const_mul (Real.sin t / t) using 1
      field_simp [ht0.ne']
    have hdF := (hasDerivAt_integral_of_dominated_loc_of_deriv_le hball hF_meas (hint w hw0)
      hF'_meas h_bound
      (by simpa only [IntegrableOn, pow_zero, one_mul] using
        TauCeti.integrableOn_pow_mul_exp_neg_mul_Ioi 0 (half_pos hw0))
      h_diff).2
    have heval_deriv : (∫ t in Ioi (0 : ℝ), -(Real.sin t * Real.exp (-(w * t)))) =
        -(1 / (1 + w ^ 2)) := by
      rw [integral_neg]
      have h1 : (∫ t in Ioi (0 : ℝ), Real.sin t * Real.exp (-(w * t))) =
          ∫ t in Ioi (0 : ℝ), Real.exp (-(t * w)) * Real.sin t :=
        setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ by rw [mul_comm w t, mul_comm]
      rw [h1, TauCeti.integral_Ioi_exp_neg_mul_mul_sin hw0]
    rw [heval_deriv] at hdF
    have hd_atan :
        HasDerivAt (fun r : ℝ ↦ Real.pi / 2 - Real.arctan r) (-(1 / (1 + w ^ 2))) w := by
      convert (hasDerivAt_const w (Real.pi / 2)).sub (Real.hasDerivAt_arctan w) using 1; ring
    convert hdF.sub hd_atan using 1
    ring
  obtain ⟨C, hC⟩ := isOpen_Ioi.exists_is_const_of_deriv_eq_zero isPreconnected_Ioi
    (fun w hw ↦ (hderiv w hw).differentiableAt.differentiableWithinAt)
    (fun w hw ↦ (hderiv w hw).deriv)
  have hF_lim : Tendsto F atTop (𝓝 0) := by
    refine squeeze_zero_norm' (eventually_ge_atTop (1 : ℝ) |>.mono fun w hw ↦ ?_)
      tendsto_inv_atTop_zero
    have hw0 : 0 < w := zero_lt_one.trans_le hw
    calc ‖F w‖ ≤ ∫ t in Ioi (0 : ℝ), ‖(Real.sin t / t) * Real.exp (-(w * t))‖ :=
          norm_integral_le_integral_norm _
      _ ≤ ∫ t in Ioi (0 : ℝ), Real.exp (-(w * t)) := by
          refine setIntegral_mono_on (hint w hw0).norm
            (by simpa using TauCeti.integrableOn_pow_mul_exp_neg_mul_Ioi 0 hw0)
            measurableSet_Ioi fun t ht ↦ ?_
          have ht0 : 0 < t := mem_Ioi.mp ht
          rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
          refine mul_le_of_le_one_left (Real.exp_pos _).le ?_
          rw [abs_div, abs_of_pos ht0, div_le_one ht0]
          exact (Real.abs_sin_le_abs (x := t)).trans_eq (abs_of_pos ht0)
      _ = w⁻¹ := by
          simpa [pow_zero, one_mul, pow_one, one_div] using
            TauCeti.integral_pow_mul_exp_neg_mul_Ioi 0 hw0
  have hG_lim : Tendsto G atTop (𝓝 0) := by
    have hatan : Tendsto (fun w : ℝ ↦ Real.pi / 2 - Real.arctan w) atTop (𝓝 0) := by
      simpa using (tendsto_const_nhds (x := Real.pi / 2)).sub
        (Real.tendsto_arctan_atTop.mono_right nhdsWithin_le_nhds)
    simpa using hF_lim.sub hatan
  have hC0 : C = 0 := tendsto_nhds_unique
    (tendsto_const_nhds.congr' (eventually_gt_atTop 0 |>.mono fun w hw ↦ (hC w hw).symm)) hG_lim
  have hGu := hC u (mem_Ioi.mpr hu)
  rw [hC0] at hGu
  dsimp only [G] at hGu
  linarith

/-- Laplace-regularized radial sinc integral (`paper2.tex:458-464`). -/
theorem integral_sin_div_norm_pow_mul_exp_neg_mul_norm {n : ℕ} (hn : 0 < n) {u : ℝ} (hu : 0 < u) :
    ∫ x : EuclideanSpace ℝ (Fin n), (Real.sin ‖x‖ / ‖x‖ ^ n) * Real.exp (-(u * ‖x‖)) =
      (2 * Real.pi ^ ((n : ℝ) / 2) * ((n - 1)! : ℝ) / Real.Gamma ((n : ℝ) / 2)) *
        ((((n - 1)! : ℝ)⁻¹ : ℂ) *
          (Complex.log ((u : ℂ) + Complex.I) - Complex.log ((u : ℂ) - Complex.I)) /
          (2 * Complex.I)).re := by
  rw [integral_radial_eq hn (fun t ↦ (Real.sin t / t ^ n) * Real.exp (-(u * t)))]
  have hcongr : (∫ t in Ioi (0 : ℝ), t ^ (n - 1) * ((Real.sin t / t ^ n) * Real.exp (-(u * t)))) =
      ∫ t in Ioi (0 : ℝ), (Real.sin t / t) * Real.exp (-(u * t)) := by
    refine setIntegral_congr_fun measurableSet_Ioi fun t ht ↦ ?_
    have ht0 : 0 < t := mem_Ioi.mp ht
    have htn : t ^ n = t ^ (n - 1) * t := by rw [← pow_succ, Nat.sub_add_cancel hn]
    rw [htn]; field_simp [ht0.ne']
  rw [hcongr, integral_Ioi_sin_div_mul_exp_neg_mul hu,
    show (((n - 1)! : ℝ)⁻¹ : ℂ) *
        (Complex.log ((u : ℂ) + Complex.I) - Complex.log ((u : ℂ) - Complex.I)) /
        (2 * Complex.I) =
      (((n - 1)! : ℝ)⁻¹ : ℂ) *
        ((Complex.log ((u : ℂ) + Complex.I) - Complex.log ((u : ℂ) - Complex.I)) /
        (2 * Complex.I)) by ring,
    complex_log_sub_div_two_I hu, ← Complex.ofReal_inv, ← Complex.ofReal_mul, Complex.ofReal_re]
  have hfac : ((n - 1)! : ℝ) ≠ 0 := by positivity
  field_simp [hfac]

/-- `u → 0⁺` limit of the Laplace-regularized radial sinc integral (`paper2.tex:460-464`). -/
theorem tendsto_integral_sin_div_norm_pow_mul_exp_neg_mul_norm {n : ℕ} (hn : 0 < n) :
    Tendsto (fun u : ℝ ↦
        ∫ x : EuclideanSpace ℝ (Fin n), (Real.sin ‖x‖ / ‖x‖ ^ n) * Real.exp (-(u * ‖x‖)))
      (𝓝[>] 0) (𝓝 (Real.pi ^ ((n : ℝ) / 2 + 1) / Real.Gamma ((n : ℝ) / 2))) := by
  have heq : EqOn
      (fun u : ℝ ↦
        ∫ x : EuclideanSpace ℝ (Fin n), (Real.sin ‖x‖ / ‖x‖ ^ n) * Real.exp (-(u * ‖x‖)))
      (fun u : ℝ ↦ (2 * Real.pi ^ ((n : ℝ) / 2) / Real.Gamma ((n : ℝ) / 2)) *
        (Real.pi / 2 - Real.arctan u)) (Ioi 0) := fun u hu ↦ by
    have h := integral_sin_div_norm_pow_mul_exp_neg_mul_norm hn hu
    rw [show (((n - 1)! : ℝ)⁻¹ : ℂ) *
          (Complex.log ((u : ℂ) + Complex.I) - Complex.log ((u : ℂ) - Complex.I)) /
          (2 * Complex.I) =
        (((n - 1)! : ℝ)⁻¹ : ℂ) *
          ((Complex.log ((u : ℂ) + Complex.I) - Complex.log ((u : ℂ) - Complex.I)) /
          (2 * Complex.I)) by ring,
      complex_log_sub_div_two_I hu, ← Complex.ofReal_inv,
      ← Complex.ofReal_mul, Complex.ofReal_re] at h
    have hfac : ((n - 1)! : ℝ) ≠ 0 := by positivity
    dsimp only; rw [h]; field_simp [hfac]
  have hlim : Tendsto (fun u : ℝ ↦
      (2 * Real.pi ^ ((n : ℝ) / 2) / Real.Gamma ((n : ℝ) / 2)) *
        (Real.pi / 2 - Real.arctan u)) (𝓝[>] 0)
      (𝓝 ((2 * Real.pi ^ ((n : ℝ) / 2) / Real.Gamma ((n : ℝ) / 2)) * (Real.pi / 2))) := by
    refine Tendsto.const_mul _ ?_
    simpa using (tendsto_const_nhds (x := Real.pi / 2)).sub
      ((Real.continuous_arctan.tendsto 0).mono_left nhdsWithin_le_nhds)
  have hval : (2 * Real.pi ^ ((n : ℝ) / 2) / Real.Gamma ((n : ℝ) / 2)) * (Real.pi / 2) =
      Real.pi ^ ((n : ℝ) / 2 + 1) / Real.Gamma ((n : ℝ) / 2) := by
    rw [Real.rpow_add Real.pi_pos, Real.rpow_one]; ring
  rw [hval] at hlim
  exact hlim.congr' (by filter_upwards [self_mem_nhdsWithin] with u hu; exact (heq hu).symm)

/-- Antiderivative identity explaining
`(-∂_u)^{-(n-1)}(u^{-n}) = (n-1)!⁻¹ u⁻¹` (`paper2.tex:458-460`). -/
theorem iteratedDeriv_inv_factorial_eq_zpow {n : ℕ} (hn : 0 < n) {u : ℝ} (hu : u ≠ 0) :
    (-1 : ℝ) ^ (n - 1) * iteratedDeriv (n - 1) (fun w : ℝ ↦ ((n - 1)! : ℝ)⁻¹ * w⁻¹) u =
      u ^ (-(n : ℤ)) := by
  rw [iteratedDeriv_const_mul_field, iteratedDeriv_inv_eq (n - 1) hu, Nat.sub_add_cancel hn]
  have hsq : (-1 : ℝ) ^ (n - 1) * (-1 : ℝ) ^ (n - 1) = 1 := by rw [← mul_pow]; norm_num
  have hfac : ((n - 1)! : ℝ) ≠ 0 := by positivity
  rw [zpow_neg, zpow_natCast]
  calc (-1 : ℝ) ^ (n - 1) * (((n - 1)! : ℝ)⁻¹ * ((-1 : ℝ) ^ (n - 1) * ((n - 1)! : ℝ) / u ^ n))
      = ((-1 : ℝ) ^ (n - 1) * (-1 : ℝ) ^ (n - 1)) * (((n - 1)! : ℝ)⁻¹ * ((n - 1)! : ℝ)) / u ^ n :=
        by ring
    _ = (u ^ n)⁻¹ := by rw [hsq, inv_mul_cancel₀ hfac, one_mul, ← inv_eq_one_div]

end RotationalInvariance

end Papers.arxiv_2505_22896
